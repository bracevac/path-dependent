import Coercions.CoPDot.PDot.Typing

/-!
# The accepted source typing with member claims at variables (GDOT-8 to GDOT-10), as a reference

A copy of the accepted `probes/guarded-recursive/SealSource/Rules.lean`
(sha256 42807d8dad2eb3d5fc0e3ee04a3cfd1fc876621f1f40e781dcd44954327c5c1e).
**The only change is the namespace**, `SealSourceOld` for `SealSource`, in the two lines that open
and close it; the text of every declaration is the accepted one.  The judgments of this file are
the frozen source rules: claims at variables, a list of declarations at a root literal.  They are
here so that `SealSource/Translate.lean` can state that every derivation of them is a derivation
of the extended judgment of `SealSource/Rules.lean`.  The header below is the accepted one.

# Source typing with member claims (GDOT-8, new)

A source typing discipline over the pinned pDOT syntax.  Terms, types, definitions and reduction
are the pinned ones.  Nothing in this module mentions coercions, evidence, annotated terms, seal
tables or admissibility: the judgments are defined by their own rules, over source syntax and
source derivations only.  Its one import is the pinned source typing.  The annotation theorem is
in `SealSource/Elab.lean`.

* `SCl s`, a **claim environment**: for a variable and a type-member label, at most one pair of
  bounds.  Bounds only.  `SCl.lift` is the environment under a new variable with no entry;
  `SCl.cons Δ N` is `Δ` under a new variable whose entries are `N`.
* `SDecl`, an interface declaration `A : L..U as V`, and `iface I`, the entries of a list of
  declarations.  An interface is a parameter of a derivation, not syntax of a term.
* `JPath`, `JSub`: **justification mode**, the restricted path typing and subtyping in which the
  two subtypings of a declaration are derived.  They live in a scope with a newest variable, the
  self of the literal.  A variable is typed only at the self (`self`); an outer variable enters
  only through its claim (`claim`); an upper bound is projected only at a path whose root is not
  the self (`sel1`); the lower bound of an own member is injected (`inj`); there is no rule for
  function types.
* `STy`, `SDef`, `SDefs`, `SSub`: the four pDOT judgments with a claim environment.  Every pDOT
  rule is a rule, with the environment passed to the premises and lifted under binders.  Two rules
  are new: `ty_claim`, the use of a permission, and `ty_let_seal`, its introduction at a `let`
  whose initializer is a literal.  A nested literal has two rules.  `ty_def_new` is pDOT's, with
  the body **opened** at the path of the field and typed by pDOT's `DefsTy`; it serves the
  embedding.  `ty_def_new_fresh` (GDOT-9) types the body **un-opened**, under a fresh self, by
  the extended rules: claims and sealed `let`s are available inside nested literals, at any
  depth.  It is an alternative sufficient rule; nothing says the opened rule generalizes.
* `Av`, `NPath`, `NSub` (GDOT-10): **avoiding mode**, path typing and subtyping that do not read
  the variables of a set as evidence, and `SSub.subtyp_mu`, **subtyping between recursive types**,
  whose premise is a derivation in avoiding mode at the set of the bound self.  The mode is a
  judgment of its own, defined before the four main ones: a predicate computed from a derivation
  of `SSub` could not occur in a constructor of `SSub`.
* `embed`, `embedSub`, `embedDef`, `embedDefs`: **every pDOT derivation is a derivation of the new
  judgment**, at every claim environment.
-/

namespace SealSourceOld

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub Repl)

/-- A claim environment: bounds of sealed type members, by variable and label. -/
def SCl (s : Sig) : Type := BVar s .var → Label → Option (Ty s × Ty s)

/-- No claim. -/
def SCl.empty : SCl s := fun _ _ => none

/-- Under a new variable with the entries `N`. -/
def SCl.cons (Δ : SCl s) (N : Label → Option (Ty (s,x) × Ty (s,x))) : SCl (s,x) := fun
  | .here, A => N A
  | .there y, A => (Δ y A).map (fun b => (b.1.weaken, b.2.weaken))

/-- Under a new variable with no entry. -/
def SCl.lift (Δ : SCl s) : SCl (s,x) := Δ.cons (fun _ => none)

/-- An interface declaration `A : L..U as V`: the claimed bounds of the member `A`, and the
definition `V` that the literal gives it. -/
structure SDecl (s : Sig) where
  A : Label
  V : Ty s
  L : Ty s
  U : Ty s

/-- The entries of an interface: the first declaration at a label. -/
def iface : List (SDecl s) → Label → Option (Ty s × Ty s)
  | [], _ => none
  | e :: I, A => if e.A = A then some (e.L, e.U) else iface I A

/-! ## Justification mode -/

mutual
/-- `Γ; Δ ⊢ⱼ p : T`, path typing in justification mode, under the self `.here`. -/
inductive JPath : Ctx (s,x) → SCl (s,x) → Path (s,x) → Ty (s,x) → Type where
  /-- J-Self: the self, at its declared type. -/
  | self : G.lookup .here = T → JPath G Δ (.var .here) T
  /-- J-Claim: an **outer** variable, at a claim.  Not available at the self. -/
  | claim {y : BVar s .var} : Δ (.there y) A = some (L, U) →
      JPath G Δ (.var (.there y)) (.rcd (.typ A L U))
  | new_elim : JPath G Δ p (.rcd (.trm a T)) → JPath G Δ (p.sel a) T
  | rcd_intro : JPath G Δ (p.sel a) T → JPath G Δ p (.rcd (.trm a T))
  | sngl : JPath G Δ p (.sngl q) → JPath G Δ q T → JPath G Δ p T
  | path_elim : JPath G Δ p (.sngl q) → JPath G Δ (q.sel a) T →
      JPath G Δ (p.sel a) (.sngl (q.sel a))
  | rec_intro : JPath G Δ p (T.substPath p) → JPath G Δ p (.mu T)
  | rec_elim : JPath G Δ p (.mu T) → JPath G Δ p (T.substPath p)
  | and_intro : JPath G Δ p T → JPath G Δ p U → JPath G Δ p (.and T U)
  | sub : JPath G Δ p T → JSub G Δ T U → JPath G Δ p U
/-- `Γ; Δ ⊢ⱼ S <: T`, subtyping in justification mode. -/
inductive JSub : Ctx (s,x) → SCl (s,x) → Ty (s,x) → Ty (s,x) → Type where
  | top : JSub G Δ T .top
  | bot : JSub G Δ .bot T
  | refl : JSub G Δ T T
  | trans : JSub G Δ S T → JSub G Δ T U → JSub G Δ S U
  | and11 : JSub G Δ (.and T U) T
  | and12 : JSub G Δ (.and T U) U
  | and2 : JSub G Δ S T → JSub G Δ S U → JSub G Δ S (.and T U)
  | fld : JSub G Δ T U → JSub G Δ (.rcd (.trm a T)) (.rcd (.trm a U))
  | typ : JSub G Δ S₂ S₁ → JSub G Δ T₁ T₂ →
      JSub G Δ (.rcd (.typ A S₁ T₁)) (.rcd (.typ A S₂ T₂))
  | sngl_pq : JPath G Δ p (.sngl q) → JPath G Δ q U → Repl p q T T' → JSub G Δ T T'
  | sngl_qp : JPath G Δ p (.sngl q) → JPath G Δ q U → Repl q p T T' → JSub G Δ T T'
  /-- J-Sel2: a lower bound, at any path. -/
  | sel2 : JPath G Δ p (.rcd (.typ A S T)) → JSub G Δ S (.sel p A)
  /-- J-Sel1: an upper bound, **at a path whose root is not the self**. -/
  | sel1 {y : BVar s .var} : JPath G Δ p (.rcd (.typ A S T)) → p.root = .there y →
      JSub G Δ (.sel p A) T
  /-- J-Inj: the lower bound of an own member of the self. -/
  | inj : Δ .here A = some (L, U) → JSub G Δ L (.sel (.var .here) A)
end

/-! ## Avoiding mode (GDOT-10)

Path typing and subtyping that do not **read** the variables of a set `a` as evidence.  It is
the certificate of the rule for recursive types: `subtyp_mu` below, and `NSub.mu` here.  The
rules are all the pDOT rules for paths and subtyping, the claim rule and the rule for recursive
types.  Only `var` has a condition.  Types and paths may name an avoided variable freely. -/

/-- A set of variables of a scope. -/
def Av (s : Sig) : Type := BVar s .var → Bool

/-- The empty set. -/
def Av.none : Av s := fun _ => false

/-- Under a binder whose variable is **not** avoided: an avoided `z` becomes `there z`. -/
def Av.lift (a : Av s) : Av (s,x) := fun
  | .here => false
  | .there y => a y

/-- Under a binder whose variable **is** avoided: the self of a recursive type. -/
def Av.self (a : Av s) : Av (s,x) := fun
  | .here => true
  | .there y => a y

mutual
/-- `Γ; Δ ⊢ⁿ p : T`, avoiding `a`. -/
inductive NPath : Ctx s → SCl s → Av s → Path s → Ty s → Type where
  /-- **A variable is read only if it is not avoided.**  The one rule with a condition. -/
  | var : a x = false → G.lookup x = T → NPath G Δ a (.var x) T
  /-- A claim is not an evidence variable: no condition. -/
  | claim : Δ x A = some (L, U) → NPath G Δ a (.var x) (.rcd (.typ A L U))
  | new_elim : NPath G Δ a p (.rcd (.trm b T)) → NPath G Δ a (p.sel b) T
  | rcd_intro : NPath G Δ a (p.sel b) T → NPath G Δ a p (.rcd (.trm b T))
  | sngl : NPath G Δ a p (.sngl q) → NPath G Δ a q T → NPath G Δ a p T
  | path_elim : NPath G Δ a p (.sngl q) → NPath G Δ a (q.sel b) T →
      NPath G Δ a (p.sel b) (.sngl (q.sel b))
  | rec_intro : NPath G Δ a p (T.substPath p) → NPath G Δ a p (.mu T)
  | rec_elim : NPath G Δ a p (.mu T) → NPath G Δ a p (T.substPath p)
  | and_intro : NPath G Δ a p T → NPath G Δ a p U → NPath G Δ a p (.and T U)
  | sub : NPath G Δ a p T → NSub G Δ a T U → NPath G Δ a p U
/-- `Γ; Δ ⊢ⁿ S <: T`, avoiding `a`. -/
inductive NSub : Ctx s → SCl s → Av s → Ty s → Ty s → Type where
  | top : NSub G Δ a T .top
  | bot : NSub G Δ a .bot T
  | refl : NSub G Δ a T T
  | trans : NSub G Δ a S T → NSub G Δ a T U → NSub G Δ a S U
  | and11 : NSub G Δ a (.and T U) T
  | and12 : NSub G Δ a (.and T U) U
  | and2 : NSub G Δ a S T → NSub G Δ a S U → NSub G Δ a S (.and T U)
  | fld : NSub G Δ a T U → NSub G Δ a (.rcd (.trm b T)) (.rcd (.trm b U))
  | typ : NSub G Δ a S₂ S₁ → NSub G Δ a T₁ T₂ →
      NSub G Δ a (.rcd (.typ A S₁ T₁)) (.rcd (.typ A S₂ T₂))
  | sngl_pq : NPath G Δ a p (.sngl q) → NPath G Δ a q U → Repl p q T T' → NSub G Δ a T T'
  | sngl_qp : NPath G Δ a p (.sngl q) → NPath G Δ a q U → Repl q p T T' → NSub G Δ a T T'
  | sel2 : NPath G Δ a p (.rcd (.typ A S T)) → NSub G Δ a S (.sel p A)
  | sel1 : NPath G Δ a p (.rcd (.typ A S T)) → NSub G Δ a (.sel p A) T
  /-- Function types: the codomain under the argument, **which may be read**; the avoided
  variables are shifted. -/
  | all : NSub G Δ a S₂ S₁ → NSub (G.cons S₂) Δ.lift a.lift T₁ T₂ →
      NSub G Δ a (.all S₁ T₁) (.all S₂ T₂)
  /-- Recursive types, nested: the body avoids the outer variables **and** its own self. -/
  | mu : NSub (G.consSelf T) Δ.lift a.self T U → NSub G Δ a (.mu T) (.mu U)
end

/-! ## The four judgments with a claim environment -/

mutual
/-- `Γ; Δ ⊢ t : T`. -/
inductive STy : Ctx s → SCl s → Tm s → Ty s → Type where
  | ty_var : G.lookup x = T → STy G Δ (.path (.var x)) T
  | ty_all_intro : STy (G.cons S) Δ.lift t U → STy G Δ (.val (.lam S t)) (.all S U)
  | ty_all_elim : STy G Δ (.path p) (.all S T) → STy G Δ (.path q) S →
      STy G Δ (.app p q) (T.substPath q)
  /-- An unsealed literal: its self has no claim. -/
  | ty_new_intro : SDefs (G.consSelf T) Δ.lift (.var .here) ds T →
      STy G Δ (.val (.new T ds)) (.mu T)
  | ty_new_elim : STy G Δ (.path p) (.rcd (.trm a T)) → STy G Δ (.path (p.sel a)) T
  | ty_rcd_intro : STy G Δ (.path (p.sel a)) T → STy G Δ (.path p) (.rcd (.trm a T))
  /-- The ordinary `let`: the bound variable has no claim, whatever the initializer. -/
  | ty_let : STy G Δ t T → STy (G.cons T) Δ.lift u U.weaken → STy G Δ (.lett t u) U
  | ty_sngl : STy G Δ (.path p) (.sngl q) → STy G Δ (.path q) T → STy G Δ (.path p) T
  | ty_path_elim : STy G Δ (.path p) (.sngl q) → STy G Δ (.path (q.sel a)) T →
      STy G Δ (.path (p.sel a)) (.sngl (q.sel a))
  | ty_rec_intro : STy G Δ (.path p) (T.substPath p) → STy G Δ (.path p) (.mu T)
  | ty_rec_elim : STy G Δ (.path p) (.mu T) → STy G Δ (.path p) (T.substPath p)
  | ty_and_intro : STy G Δ (.path p) T → STy G Δ (.path p) U → STy G Δ (.path p) (.and T U)
  | ty_sub : STy G Δ t T → SSub G Δ T U → STy G Δ t U
  /-- **S-Claim**: a variable has the member bounds that the environment records for it. -/
  | ty_claim : Δ x A = some (L, U) → STy G Δ (.path (.var x)) (.rcd (.typ A L U))
  /-- **S-LetSeal**: a `let` whose initializer is a literal, with an interface `I`.  The literal
  keeps its precise type `μ(z. T)`, and the bound variable has it.  The definitions are typed
  under the self with the interface as the self's claims.  Each declaration names a type member
  defined in the literal, with that definition, and its two bounds are justified in justification
  mode.  The body is typed with the interface as the claims of the bound variable. -/
  | ty_let_seal (I : List (SDecl (s,x))) :
      SDefs (G.consSelf T) (Δ.cons (iface I)) (.var .here) ds T →
      (I.map (·.A)).Nodup →
      (∀ e, e ∈ I → ds.get e.A = some (.typ e.A e.V)) →
      (∀ e, e ∈ I → JSub (G.consSelf T) (Δ.cons (iface I)) e.L e.V) →
      (∀ e, e ∈ I → JSub (G.consSelf T) (Δ.cons (iface I)) e.V e.U) →
      STy (G.cons (.mu T)) (Δ.cons (iface I)) u U.weaken →
      STy G Δ (.lett (.val (.new T ds)) u) U
/-- `Γ; Δ ⊢[r] d : D`. -/
inductive SDef : Ctx s → SCl s → Path s → Def s → Dec s → Type where
  | ty_def_typ : SDef G Δ r (.typ A T) (.typ A T T)
  | ty_def_all : STy G Δ (.val (.lam T t)) (.all U V) →
      SDef G Δ r (.trm b (.defv (.lam T t))) (.trm b (.all U V))
  /-- A nested literal, opened, as in pDOT: its opened body is typed **by the pDOT rules**.  This
  rule is kept for the embedding of pDOT derivations.  The new rules inside a nested literal go
  through `ty_def_new_fresh`. -/
  | ty_def_new : (Ty.mu T).tight = true →
      DefsTy G (r.sel b) (ds.substPath (r.sel b)) (T.substPath (r.sel b)) →
      SDef G Δ r (.trm b (.defv (.new T ds))) (.trm b (.mu T))
  | ty_def_path : STy G Δ (.path q) T → SDef G Δ r (.trm b (.defp q)) (.trm b (.sngl q))
  /-- **A nested literal, un-opened** (GDOT-9): its body is typed under a fresh self at the
  precise type `T`, by the extended rules, as `ty_new_intro` types a root literal.  The nested
  self has no claim; the claims of the enclosing scope are kept through the lift.  The body may
  use claims and may contain sealed `let`s, at any depth. -/
  | ty_def_new_fresh : (Ty.mu T).tight = true →
      SDefs (G.consSelf T) Δ.lift (.var .here) ds T →
      SDef G Δ r (.trm b (.defv (.new T ds))) (.trm b (.mu T))
/-- `Γ; Δ ⊢[r] ds :: T`. -/
inductive SDefs : Ctx s → SCl s → Path s → Defs s → Ty s → Type where
  | ty_defs_one : SDef G Δ r d D → SDefs G Δ r (.cons .nil d) (.rcd D)
  | ty_defs_cons : SDefs G Δ r ds T → SDef G Δ r d D → ds.hasnt d.label →
      SDefs G Δ r (.cons ds d) (.and T (.rcd D))
/-- `Γ; Δ ⊢ S <: T`. -/
inductive SSub : Ctx s → SCl s → Ty s → Ty s → Type where
  | subtyp_top : SSub G Δ T .top
  | subtyp_bot : SSub G Δ .bot T
  | subtyp_refl : SSub G Δ T T
  | subtyp_trans : SSub G Δ S T → SSub G Δ T U → SSub G Δ S U
  | subtyp_and11 : SSub G Δ (.and T U) T
  | subtyp_and12 : SSub G Δ (.and T U) U
  | subtyp_and2 : SSub G Δ S T → SSub G Δ S U → SSub G Δ S (.and T U)
  | subtyp_fld : SSub G Δ T U → SSub G Δ (.rcd (.trm a T)) (.rcd (.trm a U))
  | subtyp_typ : SSub G Δ S₂ S₁ → SSub G Δ T₁ T₂ →
      SSub G Δ (.rcd (.typ A S₁ T₁)) (.rcd (.typ A S₂ T₂))
  | subtyp_sngl_pq : STy G Δ (.path p) (.sngl q) → STy G Δ (.path q) U → Repl p q T T' →
      SSub G Δ T T'
  | subtyp_sngl_qp : STy G Δ (.path p) (.sngl q) → STy G Δ (.path q) U → Repl q p T T' →
      SSub G Δ T T'
  | subtyp_sel2 : STy G Δ (.path p) (.rcd (.typ A S T)) → SSub G Δ S (.sel p A)
  | subtyp_sel1 : STy G Δ (.path p) (.rcd (.typ A S T)) → SSub G Δ (.sel p A) T
  | subtyp_all : SSub G Δ S₂ S₁ → SSub (G.cons S₂) Δ.lift T₁ T₂ →
      SSub G Δ (.all S₁ T₁) (.all S₂ T₂)
  /-- **S-Mu** (GDOT-10): subtyping between recursive types.  The bodies are compared under the
  self at the precise source body, in avoiding mode at the set of that self alone: the
  derivation does not read the self as evidence.  The self has no claim; older claims are kept
  through the lift. -/
  | subtyp_mu : NSub (G.consSelf T) Δ.lift Av.none.self T U → SSub G Δ (.mu T) (.mu U)
end

/-! ## Every pDOT derivation is a derivation of the new judgment -/

mutual
/-- The embedding of a term derivation, at every claim environment. -/
def embed {s : Sig} {G : Ctx s} {t : Tm s} {T : Ty s} : HasTy G t T → (Δ : SCl s) → STy G Δ t T
  | .ty_var h, _ => .ty_var h
  | .ty_all_intro d, Δ => .ty_all_intro (embed d Δ.lift)
  | .ty_all_elim d₁ d₂, Δ => .ty_all_elim (embed d₁ Δ) (embed d₂ Δ)
  | .ty_new_intro d, Δ => .ty_new_intro (embedDefs d Δ.lift)
  | .ty_new_elim d, Δ => .ty_new_elim (embed d Δ)
  | .ty_rcd_intro d, Δ => .ty_rcd_intro (embed d Δ)
  | .ty_let d₁ d₂, Δ => .ty_let (embed d₁ Δ) (embed d₂ Δ.lift)
  | .ty_sngl d₁ d₂, Δ => .ty_sngl (embed d₁ Δ) (embed d₂ Δ)
  | .ty_path_elim d₁ d₂, Δ => .ty_path_elim (embed d₁ Δ) (embed d₂ Δ)
  | .ty_rec_intro d, Δ => .ty_rec_intro (embed d Δ)
  | .ty_rec_elim d, Δ => .ty_rec_elim (embed d Δ)
  | .ty_and_intro d₁ d₂, Δ => .ty_and_intro (embed d₁ Δ) (embed d₂ Δ)
  | .ty_sub d₁ d₂, Δ => .ty_sub (embed d₁ Δ) (embedSub d₂ Δ)
def embedSub {s : Sig} {G : Ctx s} {S T : Ty s} : Sub G S T → (Δ : SCl s) → SSub G Δ S T
  | .subtyp_top, _ => .subtyp_top
  | .subtyp_bot, _ => .subtyp_bot
  | .subtyp_refl, _ => .subtyp_refl
  | .subtyp_trans d₁ d₂, Δ => .subtyp_trans (embedSub d₁ Δ) (embedSub d₂ Δ)
  | .subtyp_and11, _ => .subtyp_and11
  | .subtyp_and12, _ => .subtyp_and12
  | .subtyp_and2 d₁ d₂, Δ => .subtyp_and2 (embedSub d₁ Δ) (embedSub d₂ Δ)
  | .subtyp_fld d, Δ => .subtyp_fld (embedSub d Δ)
  | .subtyp_typ d₁ d₂, Δ => .subtyp_typ (embedSub d₁ Δ) (embedSub d₂ Δ)
  | .subtyp_sngl_pq d₁ d₂ r, Δ => .subtyp_sngl_pq (embed d₁ Δ) (embed d₂ Δ) r
  | .subtyp_sngl_qp d₁ d₂ r, Δ => .subtyp_sngl_qp (embed d₁ Δ) (embed d₂ Δ) r
  | .subtyp_sel2 d, Δ => .subtyp_sel2 (embed d Δ)
  | .subtyp_sel1 d, Δ => .subtyp_sel1 (embed d Δ)
  | .subtyp_all d₁ d₂, Δ => .subtyp_all (embedSub d₁ Δ) (embedSub d₂ Δ.lift)
def embedDef {s : Sig} {G : Ctx s} {r : Path s} {d : Def s} {D : Dec s} :
    DefTy G r d D → (Δ : SCl s) → SDef G Δ r d D
  | .ty_def_typ, _ => .ty_def_typ
  | .ty_def_all d, Δ => .ty_def_all (embed d Δ)
  | .ty_def_new ht d, _ => .ty_def_new ht d
  | .ty_def_path d, Δ => .ty_def_path (embed d Δ)
def embedDefs {s : Sig} {G : Ctx s} {r : Path s} {ds : Defs s} {T : Ty s} :
    DefsTy G r ds T → (Δ : SCl s) → SDefs G Δ r ds T
  | .ty_defs_one d, Δ => .ty_defs_one (embedDef d Δ)
  | .ty_defs_cons d₁ d₂ h, Δ => .ty_defs_cons (embedDefs d₁ Δ) (embedDef d₂ Δ) h
end

/-- **Every pDOT typing is a typing of the new judgment**, at every claim environment. -/
theorem embedding {s : Sig} {G : Ctx s} {t : Tm s} {T : Ty s} (d : HasTy G t T) (Δ : SCl s) :
    Nonempty (STy G Δ t T) := ⟨embed d Δ⟩

theorem embedding_sub {s : Sig} {G : Ctx s} {S T : Ty s} (d : Sub G S T) (Δ : SCl s) :
    Nonempty (SSub G Δ S T) := ⟨embedSub d Δ⟩

theorem embedding_defs {s : Sig} {G : Ctx s} {r : Path s} {ds : Defs s} {T : Ty s}
    (d : DefsTy G r ds T) (Δ : SCl s) : Nonempty (SDefs G Δ r ds T) := ⟨embedDefs d Δ⟩

end SealSourceOld
