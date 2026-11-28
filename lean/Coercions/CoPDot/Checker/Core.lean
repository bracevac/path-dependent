import Coercions.CoPDot.Core.Review.Absorbed

/-!
# M3: a proof-producing surface checker for the absorbed judgment

Every function returns `Option` of a derivation of `STyA` (or of `SSubA`, `SDefsA`, `TreeTy`,
`JSub`): an acceptance is a derivation, by construction.  Recursion is on a fuel argument.

* **Seal inference** (`treeOf`): a type member is sealed when it lies on a cycle of
  self-selections, the top-level conjuncts `z.A'` of the definitions.  Its claim is
  `L..⊤`, where `L` is the intersection of the conjuncts that are not self-selections, over every
  member that it reaches.  Nested stored literals get their own trees, as kids.
* **Publication** (`publish`): an initializer literal is published at `μ(z. T ∧ C)`, with `T` the
  precise body and `C` the claims of its tree as records (nested ones as field records).
* **Literals** (`litCheck`): `ty_new_pub` with the inferred tree.  The definitions are checked
  with its claims; the tree in justification mode (`jsub`); the requested type at the allocation
  variable, in ordinary mode (`checkPath`).  A stored literal is opened (`ty_def_open`).
* **Ordinary mode**: `types` (the types of a path: its declaration, unfolded and projected, and its
  fields), `typMems`, `checkPath` (goal-directed), `sub` (algorithmic subtyping with a list of open
  goals that cuts loops; a singleton is below the types of its path), `checkTm`, `inferTm`.
* **Avoiding mode** (`nexpand`, `ntypes`, `ntypMems`, `nsub`, `ncheckPath`): the same search
  over `NPath`/`NSub`, where an avoided variable has no type.  It gives `μ`-to-`μ` subtyping
  (`subtyp_mu`), and `μ(z. X) <: T` through `μ(z. T↑)` and `subtyp_mu_elim`.
* **Strengthening** (`strTy`, `unRen`): a `let` has an inferred type when the type of its body
  does not mention the bound variable; the candidate is checked against the body type by
  decidable equality.
-/

namespace CoPDot.Checker

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSourceW
open CoPDot.CoreReview (STyA SDefA SDefsA SSubA)

deriving instance DecidableEq for SealSourceW.SDecl

/-! ## Utilities -/

def firstSome {α β : Type} : List α → (α → Option β) → Option β
  | [], _ => none
  | a :: as, f => match f a with
    | some b => some b
    | none => firstSome as f

/-- A derivation for every element of a list, from one per element. -/
def allOf {α : Type} [DecidableEq α] {P : α → Type} :
    (I : List α) → ((e : α) → Option (P e)) → Option ((e : α) → e ∈ I → P e)
  | [], _ => some (fun _ h => nomatch h)
  | e :: I, f => do
      let pe ← f e
      let rest ← allOf I f
      some (fun e' h => if he : e' = e then he ▸ pe else rest e' ((List.mem_cons.mp h).resolve_left he))

/-! ## Seal inference -/

/-- The top-level conjuncts of a type. -/
def conj {s : Sig} : Ty s → List (Ty s)
  | .and T U => conj T ++ conj U
  | T => [T]

/-- The members that a definition selects on the self, at the top. -/
def selfSels {s : Sig} (V : Ty (s,x)) : List Label :=
  (conj V).filterMap fun
    | .sel (.var .here) A => some A
    | _ => none

/-- The conjuncts that are not self-selections. -/
def nonSelf {s : Sig} (V : Ty (s,x)) : List (Ty (s,x)) :=
  (conj V).filter fun
    | .sel (.var .here) _ => false
    | _ => true

/-- The type member definitions of a literal. -/
def typDefs {s : Sig} : Defs s → List (Label × Ty s)
  | .nil => []
  | .cons ds (.typ A V) => typDefs ds ++ [(A, V)]
  | .cons ds _ => typDefs ds

def defOf {s : Sig} (ds : Defs s) (A : Label) : Option (Ty s) :=
  match ds.get A with
  | some (.typ _ V) => some V
  | _ => none

/-- One step of reachability through self-selections. -/
def step {s : Sig} (ds : Defs (s,x)) (R : List Label) : List Label :=
  R ++ (R.flatMap fun A => match defOf ds A with
    | some V => (selfSels V).filter (fun B => B ∉ R)
    | none => [])

/-- The members reached from `R`, after `k` steps. -/
def reachN {s : Sig} (ds : Defs (s,x)) : Nat → List Label → List Label
  | 0, R => R
  | k+1, R => reachN ds k (step ds R)

def reach {s : Sig} (ds : Defs (s,x)) (A : Label) : List Label :=
  reachN ds ((typDefs ds).length + 1) [A]

/-- A member lies on a cycle of self-selections. -/
def cyclic {s : Sig} (ds : Defs (s,x)) (A : Label) : Bool :=
  match defOf ds A with
  | some V => A ∈ reachN ds ((typDefs ds).length + 1) (selfSels V)
  | none => false

def mkConj {s : Sig} : List (Ty s) → Ty s
  | [] => .top
  | [T] => T
  | T :: Ts => .and T (mkConj Ts)

/-- The lower bound of a sealed member. -/
def lowerOf {s : Sig} (ds : Defs (s,x)) (A : Label) : Ty (s,x) :=
  mkConj ((reach ds A).flatMap fun B => match defOf ds B with
    | some V => nonSelf V
    | none => [])

/-- The declarations of the sealed members of a literal. -/
def declsOf {s : Sig} (ds : Defs (s,x)) : List (SDecl (s,x)) :=
  ((typDefs ds).filter fun p => cyclic ds p.1).map fun p => ⟨p.1, p.2, lowerOf ds p.1, .top⟩

/-- The trees of the stored literals of `ds`, the empty ones left out, by `rec`. -/
def kidsWith {t : Sig} (rec : Defs (t,x) → STree t) : Defs t → STrees t
  | .nil => .nil
  | .cons ds (.trm b (.defv (.new _ ds'))) =>
      if (rec ds').flat = [] then kidsWith rec ds else .cons (kidsWith rec ds) b (rec ds')
  | .cons ds _ => kidsWith rec ds

/-- **The inferred tree** of a literal with definitions `ds`. -/
def treeOf {s : Sig} : Nat → Defs (s,x) → STree s
  | 0, _ => .node [] .nil
  | k+1, ds => .node (declsOf ds) (kidsWith (treeOf k) ds)

/-- The claims of a flattened tree, as types: a record for each declaration, under fields. -/
def claimTy {s : Sig} (f : List Label × SDecl (s,x)) : Ty (s,x) :=
  f.1.foldr (fun b acc => .rcd (.trm b acc)) (.rcd (.typ f.2.A f.2.L f.2.U))

/-- **The published type** of a literal. -/
def publish {s : Sig} (T : Ty (s,x)) (M : STree s) : Ty s :=
  match M.flat with
  | [] => .mu T
  | L => .mu (.and T (mkConj (L.map claimTy)))

/-! ## Ordinary mode -/

section
variable {s : Sig}

/-- The field `a` of a typed path. -/
def fieldOf {G : Ctx s} {Δ : SCl s} {p : Path s} (a : Label) :
    (Σ T, STyA G Δ (.path p) T) → Option (Σ T, STyA G Δ (.path (p.sel a)) T)
  | ⟨.rcd (.trm b U), d⟩ => if h : b = a then some ⟨U, by subst h; exact .ty_new_elim d⟩ else none
  | _ => none

mutual
/-- Unfolding, projection and upper bounds of a typed path; `seen` cuts repetitions. -/
def expand (G : Ctx s) (Δ : SCl s) : Nat → (p : Path s) → List (Ty s) →
    (Σ T, STyA G Δ (.path p) T) → List (Σ T, STyA G Δ (.path p) T)
  | 0, _, _, x => [x]
  | n+1, p, seen, ⟨T, d⟩ =>
    if T ∈ seen then [] else
    ⟨T, d⟩ :: match T, d with
    | .mu _, d => expand G Δ n p (T :: seen) ⟨_, .ty_rec_elim d⟩
    | .and _ _, d => expand G Δ n p (T :: seen) ⟨_, .ty_sub d .subtyp_and11⟩ ++
        expand G Δ n p (T :: seen) ⟨_, .ty_sub d .subtyp_and12⟩
    | .sel q A, d => (typMems G Δ n q A).flatMap fun ⟨_, U, dm⟩ =>
        expand G Δ n p (T :: seen) ⟨U, .ty_sub d (.subtyp_sel1 dm)⟩
    | _, _ => []
/-- **The types of a path**: its declaration and its fields, expanded. -/
def types (G : Ctx s) (Δ : SCl s) : Nat → (p : Path s) → List (Σ T, STyA G Δ (.path p) T)
  | 0, _ => []
  | n+1, .var y => expand G Δ n (.var y) [] ⟨_, .ty_var rfl⟩
  | n+1, .sel p a => ((types G Δ n p).filterMap (fieldOf a)).flatMap (expand G Δ n (p.sel a) [])
/-- The type-member records of a path: its claims and the records among its types. -/
def typMems (G : Ctx s) (Δ : SCl s) : Nat → (p : Path s) → (A : Label) →
    List (Σ L U, STyA G Δ (.path p) (.rcd (.typ A L U)))
  | 0, _, _ => []
  | n+1, p, A =>
    (match h : Δ p A with
      | some (L, U) => [⟨L, U, .ty_claim h⟩]
      | none => []) ++
    (types G Δ n p).filterMap fun
      | ⟨.rcd (.typ B L U), d⟩ => if h : B = A then some ⟨L, U, by subst h; exact d⟩ else none
      | _ => none
end

/-- The function types of a path. -/
def funs (G : Ctx s) (Δ : SCl s) (n : Nat) (p : Path s) :
    List (Σ S U, STyA G Δ (.path p) (.all S U)) :=
  (types G Δ n p).filterMap fun
    | ⟨.all S U, d⟩ => some ⟨S, U, d⟩
    | _ => none

end

/-! ## Avoiding mode -/

section
variable {s : Sig}

def nfieldOf {G : Ctx s} {Δ : SCl s} {a : Av s} {p : Path s} (b : Label) :
    (Σ T, NPath G Δ a p T) → Option (Σ T, NPath G Δ a (p.sel b) T)
  | ⟨.rcd (.trm b' U), d⟩ => if h : b' = b then some ⟨U, by subst h; exact .new_elim d⟩ else none
  | _ => none

mutual
/-- Unfolding, projection and upper bounds of a path in avoiding mode. -/
def nexpand (G : Ctx s) (Δ : SCl s) (a : Av s) : Nat → (p : Path s) → List (Ty s) →
    (Σ T, NPath G Δ a p T) → List (Σ T, NPath G Δ a p T)
  | 0, _, _, x => [x]
  | n+1, p, seen, ⟨T, d⟩ =>
    if T ∈ seen then [] else
    ⟨T, d⟩ :: match T, d with
    | .mu _, d => nexpand G Δ a n p (T :: seen) ⟨_, .rec_elim d⟩
    | .and _ _, d => nexpand G Δ a n p (T :: seen) ⟨_, .sub d .and11⟩ ++
        nexpand G Δ a n p (T :: seen) ⟨_, .sub d .and12⟩
    | .sel q A, d => (ntypMems G Δ a n q A).flatMap fun ⟨_, U, dm⟩ =>
        nexpand G Δ a n p (T :: seen) ⟨U, .sub d (.sel1 dm)⟩
    | _, _ => []
/-- The types of a path in avoiding mode: an avoided variable has none. -/
def ntypes (G : Ctx s) (Δ : SCl s) (a : Av s) : Nat → (p : Path s) → List (Σ T, NPath G Δ a p T)
  | 0, _ => []
  | n+1, .var y => if h : a y = false then nexpand G Δ a n (.var y) [] ⟨_, .var h rfl⟩ else []
  | n+1, .sel p b => ((ntypes G Δ a n p).filterMap (nfieldOf b)).flatMap (nexpand G Δ a n (p.sel b) [])
def ntypMems (G : Ctx s) (Δ : SCl s) (a : Av s) : Nat → (p : Path s) → (A : Label) →
    List (Σ L U, NPath G Δ a p (.rcd (.typ A L U)))
  | 0, _, _ => []
  | n+1, p, A =>
    (match h : Δ p A with
      | some (L, U) => [⟨L, U, .claim h⟩]
      | none => []) ++
    (ntypes G Δ a n p).filterMap fun
      | ⟨.rcd (.typ B L U), d⟩ => if h : B = A then some ⟨L, U, by subst h; exact d⟩ else none
      | _ => none
end

end

mutual
/-- **Algorithmic subtyping in avoiding mode**, with the open goals `vis`. -/
def nsub {s : Sig} (G : Ctx s) (Δ : SCl s) (a : Av s) : Nat → List (Ty s × Ty s) →
    (S T : Ty s) → Option (NSub G Δ a S T)
  | 0, _, _, _ => none
  | n+1, vis, S, T =>
    if h : S = T then some (h ▸ .refl) else
    if (S, T) ∈ vis then none else
    let vis' := (S, T) :: vis
    let structural : Option (NSub G Δ a S T) :=
      match S, T with
      | _, .top => some .top
      | .bot, _ => some .bot
      | S, .and T₁ T₂ => do
          let c₁ ← nsub G Δ a n vis' S T₁
          let c₂ ← nsub G Δ a n vis' S T₂
          some (.and2 c₁ c₂)
      | .or S₁ S₂, T => do
          let c₁ ← nsub G Δ a n vis' S₁ T
          let c₂ ← nsub G Δ a n vis' S₂ T
          some (.or_elim c₁ c₂)
      | .rcd (.trm b S'), .rcd (.trm b' T') =>
          if hb : b = b' then do
            let c ← nsub G Δ a n vis' S' T'
            some (by subst hb; exact .fld c)
          else none
      | .rcd (.typ A L U), .rcd (.typ B L' U') =>
          if hb : A = B then do
            let c₁ ← nsub G Δ a n vis' L' L
            let c₂ ← nsub G Δ a n vis' U U'
            some (by subst hb; exact .typ c₁ c₂)
          else none
      | .all S₁ T₁, .all S₂ T₂ => do
          let c₁ ← nsub G Δ a n vis' S₂ S₁
          let c₂ ← nsub (G.cons S₂) Δ.lift a.lift n [] T₁ T₂
          some (.all c₁ c₂)
      | .mu X, .mu Y => (nsub (G.consSelf X) Δ.lift a.self n [] X Y).map .mu
      | .mu X, T => (nsub (G.consSelf X) Δ.lift a.self n [] X T.weaken).map
          fun c => .trans (.mu c) .mu_elim
      | .sngl p, T => (ncheckPath G Δ a n p T).map .sngl_self
      | _, _ => none
    match structural with
    | some c => some c
    | none =>
      let andL : Option (NSub G Δ a S T) := match S with
        | .and S₁ S₂ =>
            match nsub G Δ a n vis' S₁ T with
            | some c => some (.trans .and11 c)
            | none => (nsub G Δ a n vis' S₂ T).map (.trans .and12 ·)
        | _ => none
      match andL with
      | some c => some c
      | none =>
        let orR : Option (NSub G Δ a S T) := match T with
          | .or T₁ T₂ =>
              match nsub G Δ a n vis' S T₁ with
              | some c => some (.trans c .or1)
              | none => (nsub G Δ a n vis' S T₂).map (.trans · .or2)
          | _ => none
        match orR with
        | some c => some c
        | none =>
          let selR : Option (NSub G Δ a S T) := match T with
            | .sel q A => firstSome (ntypMems G Δ a n q A) fun ⟨L, _, d⟩ =>
                (nsub G Δ a n vis' S L).map (.trans · (.sel2 d))
            | _ => none
          match selR with
          | some c => some c
          | none => match S with
            | .sel p A => firstSome (ntypMems G Δ a n p A) fun ⟨_, U, d⟩ =>
                (nsub G Δ a n vis' U T).map (.trans (.sel1 d) ·)
            | _ => none
/-- Goal-directed path typing in avoiding mode. -/
def ncheckPath {s : Sig} (G : Ctx s) (Δ : SCl s) (a : Av s) : Nat → (p : Path s) → (T : Ty s) →
    Option (NPath G Δ a p T)
  | 0, _, _ => none
  | n+1, p, T =>
    let byTypes : Unit → Option (NPath G Δ a p T) := fun _ =>
      firstSome (ntypes G Δ a n p) fun ⟨T₀, d⟩ => (nsub G Δ a n [] T₀ T).map (.sub d ·)
    let structural : Option (NPath G Δ a p T) :=
      match T with
      | .and T₁ T₂ => do
          let d₁ ← ncheckPath G Δ a n p T₁
          let d₂ ← ncheckPath G Δ a n p T₂
          some (.and_intro d₁ d₂)
      | .mu T' => (ncheckPath G Δ a n p (T'.substPath p)).map .rec_intro
      | .rcd (.trm b U) => (ncheckPath G Δ a n (p.sel b) U).map .rcd_intro
      | .rcd (.typ A L U) => firstSome (ntypMems G Δ a n p A) fun ⟨L', U', d⟩ => do
          let c₁ ← nsub G Δ a n [] L L'
          let c₂ ← nsub G Δ a n [] U' U
          some (.sub d (.typ c₁ c₂))
      | .sngl q => if h : p = q then
          match ntypes G Δ a n p with
          | ⟨_, d⟩ :: _ => some (by subst h; exact .sngl_refl d)
          | [] => none
        else none
      | _ => none
    match structural with
    | some d => some d
    | none => byTypes ()
end

mutual
/-- **Algorithmic subtyping**, with the open goals `vis`. -/
def sub {s : Sig} (G : Ctx s) (Δ : SCl s) : Nat → List (Ty s × Ty s) → (S T : Ty s) →
    Option (SSubA G Δ S T)
  | 0, _, _, _ => none
  | n+1, vis, S, T =>
    if h : S = T then some (h ▸ .subtyp_refl) else
    if (S, T) ∈ vis then none else
    let vis' := (S, T) :: vis
    let structural : Option (SSubA G Δ S T) :=
      match S, T with
      | _, .top => some .subtyp_top
      | .bot, _ => some .subtyp_bot
      | S, .and T₁ T₂ => do
          let c₁ ← sub G Δ n vis' S T₁
          let c₂ ← sub G Δ n vis' S T₂
          some (.subtyp_and2 c₁ c₂)
      | .or S₁ S₂, T => do
          let c₁ ← sub G Δ n vis' S₁ T
          let c₂ ← sub G Δ n vis' S₂ T
          some (.subtyp_or_elim c₁ c₂)
      | .rcd (.trm a S'), .rcd (.trm b T') =>
          if hb : a = b then do
            let c ← sub G Δ n vis' S' T'
            some (by subst hb; exact .subtyp_fld c)
          else none
      | .rcd (.typ A L U), .rcd (.typ B L' U') =>
          if hb : A = B then do
            let c₁ ← sub G Δ n vis' L' L
            let c₂ ← sub G Δ n vis' U U'
            some (by subst hb; exact .subtyp_typ c₁ c₂)
          else none
      | .all S₁ T₁, .all S₂ T₂ => do
          let c₁ ← sub G Δ n vis' S₂ S₁
          let c₂ ← sub (G.cons S₂) Δ.lift n [] T₁ T₂
          some (.subtyp_all c₁ c₂)
      | .mu X, .mu Y => (nsub (G.consSelf X) Δ.lift Av.none.self n [] X Y).map .subtyp_mu
      | .mu X, T => (nsub (G.consSelf X) Δ.lift Av.none.self n [] X T.weaken).map
          fun c => .subtyp_trans (.subtyp_mu c) .subtyp_mu_elim
      | .sngl p, T => (checkPath G Δ n p T).map .subtyp_sngl_self
      | _, _ => none
    match structural with
    | some c => some c
    | none =>
      let andL : Option (SSubA G Δ S T) := match S with
        | .and S₁ S₂ =>
            match sub G Δ n vis' S₁ T with
            | some c => some (.subtyp_trans .subtyp_and11 c)
            | none => (sub G Δ n vis' S₂ T).map (.subtyp_trans .subtyp_and12 ·)
        | _ => none
      match andL with
      | some c => some c
      | none =>
        let orR : Option (SSubA G Δ S T) := match T with
          | .or T₁ T₂ =>
              match sub G Δ n vis' S T₁ with
              | some c => some (.subtyp_trans c .subtyp_or1)
              | none => (sub G Δ n vis' S T₂).map (.subtyp_trans · .subtyp_or2)
          | _ => none
        match orR with
        | some c => some c
        | none =>
          let selR : Option (SSubA G Δ S T) := match T with
            | .sel q A => firstSome (typMems G Δ n q A) fun ⟨L, _, d⟩ =>
                (sub G Δ n vis' S L).map (.subtyp_trans · (.subtyp_sel2 d))
            | _ => none
          match selR with
          | some c => some c
          | none => match S with
            | .sel p A => firstSome (typMems G Δ n p A) fun ⟨_, U, d⟩ =>
                (sub G Δ n vis' U T).map (.subtyp_trans (.subtyp_sel1 d) ·)
            | _ => none

/-- **Goal-directed path typing.** -/
def checkPath {s : Sig} (G : Ctx s) (Δ : SCl s) : Nat → (p : Path s) → (T : Ty s) →
    Option (STyA G Δ (.path p) T)
  | 0, _, _ => none
  | n+1, p, T =>
    let byTypes : Unit → Option (STyA G Δ (.path p) T) := fun _ =>
      firstSome (types G Δ n p) fun ⟨T₀, d⟩ => (sub G Δ n [] T₀ T).map (.ty_sub d ·)
    let structural : Option (STyA G Δ (.path p) T) :=
      match T with
      | .top => match types G Δ n p with
        | ⟨_, d⟩ :: _ => some (.ty_sub d .subtyp_top)
        | [] => none
      | .and T₁ T₂ => do
          let d₁ ← checkPath G Δ n p T₁
          let d₂ ← checkPath G Δ n p T₂
          some (.ty_and_intro d₁ d₂)
      | .mu T' => (checkPath G Δ n p (T'.substPath p)).map .ty_rec_intro
      | .rcd (.trm a U) => (checkPath G Δ n (p.sel a) U).map .ty_rcd_intro
      | .rcd (.typ A L U) => firstSome (typMems G Δ n p A) fun ⟨L', U', d⟩ => do
          let c₁ ← sub G Δ n [] L L'
          let c₂ ← sub G Δ n [] U' U
          some (.ty_sub d (.subtyp_typ c₁ c₂))
      | .sngl q => if h : p = q then
          match types G Δ n p with
          | ⟨_, d⟩ :: _ => some (by subst h; exact .ty_sngl_refl d)
          | [] => none
        else none
      | _ => none
    match structural with
    | some d => some d
    | none => byTypes ()
end

/-! ## Justification mode -/

section
variable {s : Sig}

/-- The type-member records of the allocation root, from its declared type. -/
def rootMems (n : Nat) (G : Ctx s) (Δ : SCl s) (y : BVar s .var) (A : Label) :
    Nat → (T : Ty s) → JPath n G Δ (.var y) T → List (Σ L U, JPath n G Δ (.var y) (.rcd (.typ A L U)))
  | 0, _, _ => []
  | k+1, .rcd (.typ B L U), d => if h : B = A then [⟨L, U, by subst h; exact d⟩] else []
  | k+1, .and T₁ T₂, d => rootMems n G Δ y A k T₁ (.sub d .and11) ++ rootMems n G Δ y A k T₂ (.sub d .and12)
  | _, _, _ => []

/-- **Subtyping in justification mode**, for lower obligations: intersections, the suspended
injection of a claim, and the lower bound of a root member. -/
def jsub (n : Nat) (G : Ctx s) (Δ : SCl s) : Nat → (S T : Ty s) → Option (JSub n G Δ S T)
  | 0, _, _ => none
  | k+1, S, T =>
    if h : S = T then some (h ▸ .refl) else
    match T with
    | .top => some .top
    | .and T₁ T₂ => do
        let c₁ ← jsub n G Δ k S T₁
        let c₂ ← jsub n G Δ k S T₂
        some (.and2 c₁ c₂)
    | T =>
      let andL : Option (JSub n G Δ S T) := match S with
        | .and S₁ S₂ => match jsub n G Δ k S₁ T with
          | some c => some (.trans .and11 c)
          | none => (jsub n G Δ k S₂ T).map (.trans .and12 ·)
        | _ => none
      match andL with
      | some c => some c
      | none => match T with
        | .sel l A =>
            let byClaim : Option (JSub n G Δ S (.sel l A)) := match h : Δ l A with
              | some (L, _) => (jsub n G Δ k S L).map (.trans · (.inj h))
              | none => none
            match byClaim with
            | some c => some c
            | none => match l with
              | .var y => if hy : level y = n then
                  firstSome (rootMems n G Δ y A k _ (.root hy rfl)) fun ⟨L, _, d⟩ =>
                    (jsub n G Δ k S L).map (.trans · (.sel2 d))
                else none
              | _ => none
        | _ => none

end

mutual
/-- **The tree in justification mode.** -/
def checkTree (n : Nat) : Nat → {s : Sig} → (G : Ctx s) → (Δ : SCl s) → (T : Ty (s,x)) →
    (ds : Defs (s,x)) → (M : STree s) → Option (TreeTy n G Δ T ds M)
  | 0, _, _, _, _, _, _ => none
  | k+1, _, G, Δ, T, ds, .node I kids =>
    if hg : ∀ e ∈ I, ds.get e.A = some (.typ e.A e.V) then
    if hd : ((STree.flat (.node I kids)).map fkey).Nodup then do
      let lo ← allOf I fun e => jsub n (G.consSelf T) (Δ.cons (claims (STree.flat (.node I kids)))) k e.L e.V
      let up ← allOf I fun e => jsub n (G.consSelf T) (Δ.cons (claims (STree.flat (.node I kids)))) k e.V e.U
      let ks ← checkKids n k (G.consSelf T) (Δ.cons (claims (STree.flat (.node I kids)))) ds kids
      some (.node hg hd lo up ks)
    else none else none
def checkKids (n : Nat) : Nat → {t : Sig} → (G : Ctx t) → (Δ : SCl t) → (ds : Defs t) →
    (ks : STrees t) → Option (KidsTy n G Δ ds ks)
  | _, _, _, _, _, .nil => some .nil
  | 0, _, _, _, _, .cons _ _ _ => none
  | k+1, _, G, Δ, ds, .cons ks b M =>
    match h : ds.get b with
    | some (.trm b' (.defv (.new T' ds'))) =>
        if hb : b' = b then do
          let a ← checkKids n k G Δ ds ks
          let m ← checkTree n k G Δ T' ds' M
          some (.cons a (by rw [h, hb]) m)
        else none
    | _ => none
end

/-! ## Strengthening -/

/-- A partial renaming of variables. -/
def PRen (s₁ s₂ : Sig) : Type := BVar s₁ .var → Option (BVar s₂ .var)

def PRen.lift {s₁ s₂ : Sig} (π : PRen s₁ s₂) : PRen (s₁,x) (s₂,x) := fun
  | .here => some .here
  | .there y => (π y).map .there

/-- The inverse of the weakening: the newest variable has no image. -/
def unRen {s : Sig} : PRen (s,x) s := fun
  | .here => none
  | .there y => some y

def strPath {s₁ s₂ : Sig} (π : PRen s₁ s₂) : Path s₁ → Option (Path s₂)
  | .var y => (π y).map .var
  | .sel p a => (strPath π p).map (·.sel a)

mutual
def strTy {s₁ s₂ : Sig} (π : PRen s₁ s₂) : Ty s₁ → Option (Ty s₂)
  | .top => some .top
  | .bot => some .bot
  | .rcd D => (strDec π D).map .rcd
  | .and T U => do some (.and (← strTy π T) (← strTy π U))
  | .or T U => do some (.or (← strTy π T) (← strTy π U))
  | .sel p A => (strPath π p).map (.sel · A)
  | .mu T => (strTy π.lift T).map .mu
  | .all S T => do some (.all (← strTy π S) (← strTy π.lift T))
  | .sngl p => (strPath π p).map .sngl
def strDec {s₁ s₂ : Sig} (π : PRen s₁ s₂) : Dec s₁ → Option (Dec s₂)
  | .typ A S U => do some (.typ A (← strTy π S) (← strTy π U))
  | .trm a T => (strTy π T).map (.trm a)
end

/-! ## Terms, definitions and literals -/

mutual
/-- **Checking a term at a type.** -/
def checkTm {s : Sig} (G : Ctx s) (Δ : SCl s) : Nat → (t : Tm s) → (T : Ty s) →
    Option (STyA G Δ t T)
  | 0, _, _ => none
  | n+1, .path p, T => checkPath G Δ n p T
  | n+1, .app p q, T => firstSome (funs G Δ n p) fun ⟨S, U, d⟩ => do
      let dq ← checkPath G Δ n q S
      let c ← sub G Δ n [] (U.substPath q) T
      some (.ty_sub (.ty_all_elim d dq) c)
  | n+1, .lett t u, T => do
      let ⟨T₁, d₁⟩ ← inferTm G Δ n t
      let d₂ ← checkTm (G.cons T₁) Δ.lift n u T.weaken
      some (.ty_let d₁ d₂)
  | n+1, .val (.lam S b), .all S' T' => do
      let d ← checkTm (G.cons S) Δ.lift n b T'
      if h : S = S' then some (by subst h; exact .ty_all_intro d) else do
        let c ← sub G Δ n [] S' S
        some (.ty_sub (.ty_all_intro d) (.subtyp_all c .subtyp_refl))
  | n+1, .val (.lam S b), T => do
      let ⟨U, d⟩ ← inferTm G Δ n (.val (.lam S b))
      let c ← sub G Δ n [] U T
      some (.ty_sub d c)
  | n+1, .val (.new T₀ ds), V => litCheck G Δ n T₀ ds V
/-- **Inferring a type**: paths, applications, functions, literals, and `let`s whose body type
does not mention the bound variable. -/
def inferTm {s : Sig} (G : Ctx s) (Δ : SCl s) : Nat → (t : Tm s) → Option (Σ T, STyA G Δ t T)
  | 0, _ => none
  | n+1, .path p => (types G Δ n p).head?
  | n+1, .app p q => firstSome (funs G Δ n p) fun ⟨S, _, d⟩ =>
      (checkPath G Δ n q S).map fun dq => ⟨_, .ty_all_elim d dq⟩
  | n+1, .lett t u => do
      let ⟨T₁, d₁⟩ ← inferTm G Δ n t
      let ⟨U', d₂⟩ ← inferTm (G.cons T₁) Δ.lift n u
      let U ← strTy unRen U'
      if h : U.weaken = U' then some ⟨U, .ty_let d₁ (by rw [h]; exact d₂)⟩ else none
  | n+1, .val (.lam S b) => (inferTm (G.cons S) Δ.lift n b).map fun ⟨_, d⟩ => ⟨_, .ty_all_intro d⟩
  | n+1, .val (.new T₀ ds) =>
      let V := publish T₀ (treeOf n ds)
      (litCheck G Δ n T₀ ds V).map fun d => ⟨V, d⟩
/-- **A literal**: `ty_new_pub` with the inferred tree. -/
def litCheck {s : Sig} (G : Ctx s) (Δ : SCl s) : Nat → (T₀ : Ty (s,x)) → (ds : Defs (s,x)) →
    (V : Ty s) → Option (STyA G Δ (.val (.new T₀ ds)) V)
  | 0, _, _, _ => none
  | n+1, T₀, ds, V =>
    let M := treeOf n ds
    do
      let dds ← checkDefs (G.consSelf T₀) (Δ.cons (claims M.flat)) n (.var .here) ds T₀
      let dt ← checkTree s.length n G Δ T₀ ds M
      let cert ← checkPath (G.cons (.mu T₀)) (Δ.cons (claims M.flat)) n (.var .here) V.weaken
      some (.ty_new_pub M dds dt cert)
/-- **Definitions**, against the left-nested intersection of their declarations. -/
def checkDefs {s : Sig} (G : Ctx s) (Δ : SCl s) : Nat → (r : Path s) → (ds : Defs s) →
    (T : Ty s) → Option (SDefsA G Δ r ds T)
  | 0, _, _, _ => none
  | _+1, _, .nil, .top => some .ty_defs_nil
  | n+1, r, .cons .nil d, .rcd D => (checkDef G Δ n r d D).map .ty_defs_one
  | n+1, r, .cons ds d, .and T (.rcd D) => do
      let a ← checkDefs G Δ n r ds T
      let b ← checkDef G Δ n r d D
      if h : ds.get d.label = none then some (.ty_defs_cons a b h) else none
  | _+1, _, _, _ => none
/-- **A definition.**  A stored literal is opened at its path. -/
def checkDef {s : Sig} (G : Ctx s) (Δ : SCl s) : Nat → (r : Path s) → (d : Def s) → (D : Dec s) →
    Option (SDefA G Δ r d D)
  | 0, _, _, _ => none
  | _+1, _, .typ A V, .typ A' L U =>
      if h : A = A' ∧ V = L ∧ V = U then
        some (by obtain ⟨rfl, rfl, rfl⟩ := h; exact .ty_def_typ)
      else none
  | n+1, _, .trm b (.defv (.lam S t)), .trm b' (.all U V) =>
      if h : b = b' then
        (checkTm G Δ n (.val (.lam S t)) (.all U V)).map fun d => by subst h; exact .ty_def_all d
      else none
  | n+1, _, .trm b (.defp q), .trm b' (.sngl q') =>
      if h : b = b' ∧ q = q' then
        match types G Δ n q with
        | ⟨_, d⟩ :: _ => some (by obtain ⟨rfl, rfl⟩ := h; exact .ty_def_path d)
        | [] => none
      else none
  | n+1, r, .trm b (.defv (.new T ds)), .trm b' (.mu T') =>
      if h : b = b' ∧ T = T' then
        if ht : (Ty.mu T).tight = true then
          (checkDefs G Δ n (r.sel b) (ds.substPath (r.sel b)) (T.substPath (r.sel b))).map
            fun d => by obtain ⟨rfl, rfl⟩ := h; exact .ty_def_open ht d
        else none
      else none
  | _+1, _, _, _ => none
end

/-! ## The checker -/

inductive Outcome where
  | accept
  | reject
  deriving DecidableEq, Repr

/-- **The checker**: a closed term at a closed type, at the empty claim environment. -/
def check (fuel : Nat) (t : Tm []) (T : Ty []) : Outcome :=
  match checkTm .nil SCl.empty fuel t T with
  | some _ => .accept
  | none => .reject

/-- **Soundness**: an acceptance is a derivation. -/
theorem check_sound {fuel : Nat} {t : Tm []} {T : Ty []} (h : check fuel t T = .accept) :
    Nonempty (STyA .nil SCl.empty t T) := by
  unfold check at h
  split at h
  · rename_i d _; exact ⟨d⟩
  · cases h

end CoPDot.Checker
