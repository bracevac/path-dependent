import Coercions.CoPDot.Core.PathRules

/-!
# Query for GDOT-80-R1: the candidate with self-independent recursive-type elimination

Not a module of a project.  **Generated** by a scratch script from the frozen GDOT-79-R1 scaffold
`OptV.lean` (the copy in `option-query/`, sha256 `2f235a02eccff1e35ebea92769ff785c18dba3b9c962cd65c3815e4735e8eae1`, whose declarations are those of the
reviewed baseline; its header comment carries the correction of GDOT-80).

**Copy.**  Every section of `OptV.lean` except the two additions to the pinned syntax `PDotU`
(replacement, plain typing), which are imported unchanged; the candidate namespaces renamed,
`XU` to `XW` (`CoPDotProbeW`, `CoPDotAnnW`, `CoPDotEvalW`, `CoPDotStoreW`, `SealPathsW`,
`SealStoreW`, `LocSealsW`, `NestedStoreW`, `CoPDotMachW`, `SealSourceW`, `OpenedRecW`), and the
target block `OptV.STyv`, `SDefv`, `SDefsv`, `SSubv` to `OptW.STyw`, `SDefw`, `SDefsw`, `SSubw`.
The type and term syntax is the candidate's, `PDotU`, unchanged.

**The design**, 10 edits, each marked **Added (GDOT-80-R1)**:

* the target rule `SSubw.subtyp_mu_elim : SSubw G Δ (.mu T.weaken) T`, the erasure of the pinned
  `iMu_Stp` (`typing/subtyping.v:128-129`); the body is the weakening of `T`, so it does not
  mention the self;
* its avoiding-mode counterpart `NSub.mu_elim : NSub G Δ a (.mu T.weaken) T`, which reads no
  variable;
* the coercion `Co.unmu`, with `CTy.unmu : CTy J Γ .unmu (.mu T.weaken) T`; its cases in
  `rename`, `esubst` (both `.unmu`), `Avoids`, `Backed`, `coBelow` (all `True`), `coSize` (1),
  `coCh` (0);
* the evaluation step `StepK.app_unmu : StepK K Ξ (.app (.ret w) .unmu) (.ret w)`.

Unchanged in text: the evidence, the views and their typing, the states and their typing, the
wrappers, the store, seal and machine invariants, erasure.  `option-design.md` section 15 gives
the account.
-/

/-! # From `CoPDotProbe.Relation` -/

namespace CoPDotProbeW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)


/-- A relation on the paths of one scope. -/
abbrev PRel (s : Sig) : Type := Path s → Path s → Prop


namespace PRel


/-- `J↑`, the relation under one more binder. -/
inductive lift {s : Sig} (J : PRel s) : PRel (s,x) where
  | refl (p : Path (s,x)) : lift J p p
  | weaken {p q : Path s} : J p q → lift J p.weaken q.weaken


end PRel


end CoPDotProbeW


/-! # From `CoPDotProbe.Conversion` -/

namespace CoPDotProbeW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec)

/-- `S ≈_J T`. -/
inductive Conv : {s : Sig} → PRel s → Ty s → Ty s → Prop where
  | top {s : Sig} {J : PRel s} : Conv J .top .top
  | bot {s : Sig} {J : PRel s} : Conv J .bot .bot
  | typ {s : Sig} {J : PRel s} {A : Label} {S S' U U' : Ty s} :
      Conv J S S' → Conv J U U' → Conv J (.rcd (.typ A S U)) (.rcd (.typ A S' U'))
  | trm {s : Sig} {J : PRel s} {a : Label} {T T' : Ty s} :
      Conv J T T' → Conv J (.rcd (.trm a T)) (.rcd (.trm a T'))
  | and {s : Sig} {J : PRel s} {T T' U U' : Ty s} :
      Conv J T T' → Conv J U U' → Conv J (.and T U) (.and T' U')
  /-- **Added**: congruence under a union. -/
  | or {s : Sig} {J : PRel s} {T T' U U' : Ty s} :
      Conv J T T' → Conv J U U' → Conv J (.or T U) (.or T' U')
  | sel {s : Sig} {J : PRel s} {p q : Path s} {A : Label} :
      J p q → Conv J (.sel p A) (.sel q A)
  | mu {s : Sig} {J : PRel s} {T T' : Ty (s,x)} :
      Conv J.lift T T' → Conv J (.mu T) (.mu T')
  | all {s : Sig} {J : PRel s} {S S' : Ty s} {T T' : Ty (s,x)} :
      Conv J S S' → Conv J.lift T T' → Conv J (.all S T) (.all S' T')
  | sngl {s : Sig} {J : PRel s} {p q : Path s} :
      J p q → Conv J (.sngl p) (.sngl q)


namespace Conv


end Conv


namespace Conv


end Conv


end CoPDotProbeW


/-! # From `CoPDotAnn.Evidence` -/

namespace CoPDotAnnW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

mutual
/-- Path evidence, one former per path rule of `Source.HasTy`. -/
inductive PEv : Sig → Type where
  | var : BVar s .var → PEv s
  | sel : PEv s → Label → PEv s
  | fldI : Path s → Label → PEv s → PEv s
  | sngl : PEv s → PEv s → PEv s
  | selS : PEv s → Label → PEv s → PEv s
  | fold : Ty (s,x) → PEv s → PEv s
  | unfold : PEv s → PEv s
  | both : PEv s → PEv s → PEv s
  /-- **Added** (`iP_Sngl_Refl`): a path at its own singleton, from evidence of the path. -/
  | srefl : PEv s → PEv s
  | cast : PEv s → Co s → PEv s
  /-- A sealed type member, as evidence (GDOT-4): the object at the path has the member `A` with
  the two claimed bounds.  The claim is carried in the syntax.  It is backed by a seal table and
  not by a typing premise. -/
  | sld : Path s → Label → Ty s → Ty s → PEv s
/-- Coercions, one former per rule of `Source.Sub`.  `all c d` binds the argument in `d`; `rp` and
`rq` carry the hole type, which binds the hole variable. -/
inductive Co : Sig → Type where
  | id : Co s
  | top : Co s
  | bot : Co s
  | seq : Co s → Co s → Co s
  | p1 : Co s
  | p2 : Co s
  | pair : Co s → Co s → Co s
  | fld : Label → Co s → Co s
  | typ : Label → Co s → Co s → Co s
  | all : Co s → Co (s,x) → Co s
  | dn : PEv s → Label → Co s
  | up : PEv s → Label → Co s
  | rp : PEv s → PEv s → Ty (s,x) → Co s
  | rq : PEv s → PEv s → Ty (s,x) → Co s
  /-- **Added** (`iStp_Or1`, `iStp_Or2`): the injections into a union. -/
  | inl : Co s
  | inr : Co s
  /-- **Added** (`iOr_Stp`): out of a union, by one coercion per side. -/
  | case : Co s → Co s → Co s
  /-- **Added** (`iSngl_Stp_Self`): a singleton below the type of its path; the evidence of the
  path at that type is carried. -/
  | sself : PEv s → Co s
  /-- **Added (GDOT-80-R1)** (`iMu_Stp`): out of a recursive type whose body does not mention its self. -/
  | unmu : Co s
  /-- A coercion between two recursive types, from a coercion between their bodies.  The body
  lives under the self binder of the two types. -/
  | mu : Co (s,x) → Co s
  /-- The injection into a sealed type member (GDOT-4), with its claimed lower bound.  It is
  suspended when it runs. -/
  | dnS : Path s → Label → Ty s → Co s
end

/-- The path that evidence types. -/
def PEv.path : PEv s → Path s
  | .var y => .var y
  | .sel P a => .sel P.path a
  | .fldI p _ _ => p
  | .sngl P _ => P.path
  | .selS P a _ => .sel P.path a
  | .fold _ P => P.path
  | .unfold P => P.path
  | .both P _ => P.path
  | .srefl P => P.path
  | .cast P _ => P.path
  | .sld p _ _ _ => p


mutual
def PEv.rename : PEv s₁ → Rename s₁ s₂ → PEv s₂
  | .var y, ρ => .var (ρ.var y)
  | .sel P a, ρ => .sel (P.rename ρ) a
  | .fldI p a Q, ρ => .fldI (p.rename ρ) a (Q.rename ρ)
  | .sngl P Q, ρ => .sngl (P.rename ρ) (Q.rename ρ)
  | .selS P a Q, ρ => .selS (P.rename ρ) a (Q.rename ρ)
  | .fold T P, ρ => .fold (T.rename ρ.lift) (P.rename ρ)
  | .unfold P, ρ => .unfold (P.rename ρ)
  | .both P Q, ρ => .both (P.rename ρ) (Q.rename ρ)
  | .srefl P, ρ => .srefl (P.rename ρ)
  | .cast P c, ρ => .cast (P.rename ρ) (c.rename ρ)
  | .sld p A L U, ρ => .sld (p.rename ρ) A (L.rename ρ) (U.rename ρ)
def Co.rename : Co s₁ → Rename s₁ s₂ → Co s₂
  | .id, _ => .id
  | .top, _ => .top
  | .bot, _ => .bot
  | .seq c d, ρ => .seq (c.rename ρ) (d.rename ρ)
  | .p1, _ => .p1
  | .p2, _ => .p2
  | .pair c d, ρ => .pair (c.rename ρ) (d.rename ρ)
  | .fld a c, ρ => .fld a (c.rename ρ)
  | .typ A c d, ρ => .typ A (c.rename ρ) (d.rename ρ)
  | .all c d, ρ => .all (c.rename ρ) (d.rename ρ.lift)
  | .dn R A, ρ => .dn (R.rename ρ) A
  | .up R A, ρ => .up (R.rename ρ) A
  | .rp P Q H, ρ => .rp (P.rename ρ) (Q.rename ρ) (H.rename ρ.lift)
  | .rq P Q H, ρ => .rq (P.rename ρ) (Q.rename ρ) (H.rename ρ.lift)
  | .inl, _ => .inl
  | .unmu, _ => .unmu  -- **Added (GDOT-80-R1)**
  | .inr, _ => .inr
  | .case c d, ρ => .case (c.rename ρ) (d.rename ρ)
  | .sself P, ρ => .sself (P.rename ρ)
  | .mu c, ρ => .mu (c.rename ρ.lift)
  | .dnS p A L, ρ => .dnS (p.rename ρ) A (L.rename ρ)
end

def PEv.weaken (P : PEv s) : PEv (s,x) := P.rename Rename.succ

def Co.weaken (c : Co s) : Co (s,x) := c.rename Rename.succ


/-- An evidence substitution: path evidence for each variable. -/
structure ESub (s₁ s₂ : Sig) where
  var : BVar s₁ .var → PEv s₂


namespace ESub


/-- The path substitution an evidence substitution induces.  It acts on types and source paths. -/
def paths (θ : ESub s₁ s₂) : PathSubst s₁ s₂ := ⟨fun y => (θ.var y).path⟩


/-- Under one binder: the new variable goes to itself, the others are weakened. -/
def lift (θ : ESub s₁ s₂) : ESub (s₁,x) (s₂,x) where
  var := fun
    | .here => .var .here
    | .there y => (θ.var y).weaken


/-- Substitute the innermost variable by evidence `Q`, and nothing else. -/
def one (Q : PEv s) : ESub (s,x) s where
  var := fun
    | .here => Q
    | .there y => .var y


end ESub


mutual
def PEv.esubst : PEv s₁ → ESub s₁ s₂ → PEv s₂
  | .var y, θ => θ.var y
  | .sel P a, θ => .sel (P.esubst θ) a
  | .fldI p a Q, θ => .fldI (p.subst θ.paths) a (Q.esubst θ)
  | .sngl P Q, θ => .sngl (P.esubst θ) (Q.esubst θ)
  | .selS P a Q, θ => .selS (P.esubst θ) a (Q.esubst θ)
  | .fold T P, θ => .fold (T.subst θ.paths.lift) (P.esubst θ)
  | .unfold P, θ => .unfold (P.esubst θ)
  | .both P Q, θ => .both (P.esubst θ) (Q.esubst θ)
  | .srefl P, θ => .srefl (P.esubst θ)
  | .cast P c, θ => .cast (P.esubst θ) (c.esubst θ)
  | .sld p A L U, θ => .sld (p.subst θ.paths) A (L.subst θ.paths) (U.subst θ.paths)
def Co.esubst : Co s₁ → ESub s₁ s₂ → Co s₂
  | .id, _ => .id
  | .top, _ => .top
  | .bot, _ => .bot
  | .seq c d, θ => .seq (c.esubst θ) (d.esubst θ)
  | .p1, _ => .p1
  | .p2, _ => .p2
  | .pair c d, θ => .pair (c.esubst θ) (d.esubst θ)
  | .fld a c, θ => .fld a (c.esubst θ)
  | .typ A c d, θ => .typ A (c.esubst θ) (d.esubst θ)
  | .all c d, θ => .all (c.esubst θ) (d.esubst θ.lift)
  | .dn R A, θ => .dn (R.esubst θ) A
  | .up R A, θ => .up (R.esubst θ) A
  | .rp P Q H, θ => .rp (P.esubst θ) (Q.esubst θ) (H.subst θ.paths.lift)
  | .rq P Q H, θ => .rq (P.esubst θ) (Q.esubst θ) (H.subst θ.paths.lift)
  | .inl, _ => .inl
  | .unmu, _ => .unmu  -- **Added (GDOT-80-R1)**
  | .inr, _ => .inr
  | .case c d, θ => .case (c.esubst θ) (d.esubst θ)
  | .sself P, θ => .sself (P.esubst θ)
  | .mu c, θ => .mu (c.esubst θ.lift)
  | .dnS p A L, θ => .dnS (p.subst θ.paths) A (L.subst θ.paths)
end

end CoPDotAnnW


/-! # From `CoPDotAnn.Occurs` -/

namespace CoPDotAnnW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

mutual
/-- `P.Avoids z`: the variable `z` does not occur as evidence in `P`. -/
def PEv.Avoids : PEv s → BVar s .var → Prop
  | .var y, z => y ≠ z
  | .sel P _, z => P.Avoids z
  | .fldI _ _ Q, z => Q.Avoids z
  | .sngl P Q, z => P.Avoids z ∧ Q.Avoids z
  | .selS P _ Q, z => P.Avoids z ∧ Q.Avoids z
  | .fold _ P, z => P.Avoids z
  | .unfold P, z => P.Avoids z
  | .both P Q, z => P.Avoids z ∧ Q.Avoids z
  | .srefl P, z => P.Avoids z
  | .cast P c, z => P.Avoids z ∧ c.Avoids z
  -- GDOT-4: a sealed claim holds a path and two types, no evidence
  | .sld _ _ _ _, _ => True
/-- `c.Avoids z`: the variable `z` does not occur as evidence in `c`.  In the codomain of `all`
the variable is `there z`. -/
def Co.Avoids : Co s → BVar s .var → Prop
  | .id, _ => True
  | .top, _ => True
  | .bot, _ => True
  | .seq c d, z => c.Avoids z ∧ d.Avoids z
  | .p1, _ => True
  | .p2, _ => True
  | .pair c d, z => c.Avoids z ∧ d.Avoids z
  | .fld _ c, z => c.Avoids z
  | .typ _ c d, z => c.Avoids z ∧ d.Avoids z
  | .all c d, z => c.Avoids z ∧ d.Avoids (.there z)
  | .dn R _, z => R.Avoids z
  | .up R _, z => R.Avoids z
  | .rp P Q _, z => P.Avoids z ∧ Q.Avoids z
  | .rq P Q _, z => P.Avoids z ∧ Q.Avoids z
  | .inl, _ => True
  | .unmu, _ => True  -- **Added (GDOT-80-R1)**
  | .inr, _ => True
  | .case c d, z => c.Avoids z ∧ d.Avoids z
  | .sself P, z => P.Avoids z
  | .mu c, z => c.Avoids (.there z)
  -- GDOT-4: a suspended injection holds a path and a type, no evidence.  Whether it reads a
  -- seal is decided by `Backed` (`CoPDotEvalW/Seals.lean`), not by this predicate
  | .dnS _ _ _, _ => True
end

/-- The body of a coercion between recursive types does not read the self. -/
abbrev NoSelf {s : Sig} (c : Co (s,x)) : Prop := c.Avoids .here


/-- A representative of a path as evidence: the chain of selections on its root variable.  It is
not typed, and nothing below asks that it be. -/
def ofPath {s : Sig} : Path s → PEv s
  | .var y => .var y
  | .sel p a => .sel (ofPath p) a


/-- **Path instantiation** of a coercion: the innermost variable is replaced by the path `l`. -/
def Co.inst {s : Sig} (c : Co (s,x)) (l : Path s) : Co s :=
  c.esubst (ESub.one (ofPath l))


end CoPDotAnnW


/-! # From `CoPDotAnn.Terms` -/

namespace CoPDotAnnW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs)

/-- A member seal of a root literal, in the scope under the literal's self: the type member `A`,
its definition `V`, the claimed bounds `L..U`, and the two coercions that justify them,
`c : L <: V` and `d : V <: U`.  Nothing here is typed. -/
structure ASeal (s : Sig) where
  A : Label
  V : Ty s
  L : Ty s
  U : Ty s
  c : Co s
  d : Co s


def ASeal.rename (e : ASeal s₁) (ρ : Rename s₁ s₂) : ASeal s₂ :=
  ⟨e.A, e.V.rename ρ, e.L.rename ρ, e.U.rename ρ, e.c.rename ρ, e.d.rename ρ⟩


def ASeal.esubst (e : ASeal s₁) (θ : ESub s₁ s₂) : ASeal s₂ :=
  ⟨e.A, e.V.subst θ.paths, e.L.subst θ.paths, e.U.subst θ.paths, e.c.esubst θ, e.d.esubst θ⟩


end CoPDotAnnW


namespace NestedStoreW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open CoPDotAnnW (ASeal ESub)

mutual
/-- The seal metadata of a literal whose outer scope is `s`: the seals of the literal, in the
scope of its self, and the metadata of its nested literals. -/
inductive Meta : Sig → Type where
  | node : List (ASeal (s,x)) → Metas (s,x) → Meta s
/-- The metadata of the nested literals of a literal, by field label, newest last. -/
inductive Metas : Sig → Type where
  | nil : Metas s
  | cons : Metas s → Label → Meta s → Metas s
end

/-- No seal anywhere. -/
def Meta.empty : Meta s := .node [] .nil


mutual
/-- A renaming of the outer scope, in metadata (GDOT-15: structural). -/
def Meta.rename (ρ : Rename s₁ s₂) : Meta s₁ → Meta s₂
  | .node ss kids => .node (ss.map (·.rename ρ.lift)) (Metas.rename ρ.lift kids)
def Metas.rename (ρ : Rename t₁ t₂) : Metas t₁ → Metas t₂
  | .nil => .nil
  | .cons ks b M => .cons (Metas.rename ρ ks) b (Meta.rename ρ M)
end

mutual
/-- The substitution of the outer scope, in metadata. -/
def Meta.esubst (θ : ESub s₁ s₂) : Meta s₁ → Meta s₂
  | .node ss kids => .node (ss.map (·.esubst θ.lift)) (Metas.esubst θ.lift kids)
def Metas.esubst (θ : ESub t₁ t₂) : Metas t₁ → Metas t₂
  | .nil => .nil
  | .cons ks b M => .cons (Metas.esubst θ ks) b (Meta.esubst θ M)
end

end NestedStoreW


namespace CoPDotAnnW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs)

mutual
/-- Annotated terms. -/
inductive ATm : Sig → Type where
  | path : Path s → PEv s → ATm s
  | val : AVal s → Co s → ATm s
  | app : Path s → PEv s → Path s → PEv s → ATm s
  | lett : ATm s → ATm (s,x) → ATm s
  | cast : ATm s → Co s → ATm s
  /-- GDOT-5: a **sealed literal** under a coercion, `ν(z : T) ds sealed M`.  It erases to the
  literal without the seals.  *Changed for GDOT-15:* the term carries the seal metadata `M` of
  its whole literal tree (`NestedStoreW.Meta`), the nested literals included; it carried a list of
  seals of the root literal.  The root-only case is `Meta.root ss`, and no seal is `Meta.empty`.
  Values, and with them stored values, carry no seal: the metadata of a stored literal are beside
  it in the store.

  *Changed for GDOT-20:* the last component is **a certificate**: path evidence `Q` for the
  variable the literal will be allocated at, in the scope with that variable.  It was a coercion
  `c` out of the precise recursive type of the literal; that form is the derived constructor
  `ATm.valSc`, with `Q = cast (var here) c.weaken`. -/
  | valS : Ty (s,x) → ADefs (s,x) → NestedStoreW.Meta s → PEv (s,x) → ATm s
/-- Annotated values. -/
inductive AVal : Sig → Type where
  | new : Ty (s,x) → ADefs (s,x) → AVal s
  | lam : Ty s → ATm (s,x) → AVal s
/-- Annotated definitions: a type member, a path field with evidence for its target, a lambda field
with its cast, a nested literal with the witness for its own path. -/
inductive ADef : Sig → Type where
  | typ : Label → Ty s → ADef s
  | path : Label → Path s → PEv s → ADef s
  | lam : Label → Ty s → ATm (s,x) → Co s → ADef s
  | new : Label → Ty (s,x) → ADefs (s,x) → PEv s → ADef s
inductive ADefs : Sig → Type where
  | nil : ADefs s
  | cons : ADefs s → ADef s → ADefs s
end

mutual
def ATm.erase : ATm s → Tm s
  | .path p _ => .path p
  | .val v _ => .val v.erase
  | .app p _ q _ => .app p q
  | .lett t u => .lett t.erase u.erase
  | .cast t _ => t.erase                         -- a cast is evidence only
  | .valS T ds _ _ => .val (.new T ds.erase)     -- the seals are evidence only
def AVal.erase : AVal s → Val s
  | .new T ds => .new T ds.erase
  | .lam S t => .lam S t.erase
def ADef.erase : ADef s → Def s
  | .typ A U => .typ A U
  | .path a q _ => .trm a (.defp q)
  | .lam a S t _ => .trm a (.defv (.lam S t.erase))
  | .new a T ds _ => .trm a (.defv (.new T ds.erase))
def ADefs.erase : ADefs s → Defs s
  | .nil => .nil
  | .cons ds d => .cons ds.erase d.erase
end

mutual
def ATm.rename : ATm s₁ → Rename s₁ s₂ → ATm s₂
  | .path p P, ρ => .path (p.rename ρ) (P.rename ρ)
  | .val v c, ρ => .val (v.rename ρ) (c.rename ρ)
  | .app p P q Q, ρ => .app (p.rename ρ) (P.rename ρ) (q.rename ρ) (Q.rename ρ)
  | .lett t u, ρ => .lett (t.rename ρ) (u.rename ρ.lift)
  | .cast t c, ρ => .cast (t.rename ρ) (c.rename ρ)
  | .valS T ds M Q, ρ =>
      .valS (T.rename ρ.lift) (ds.rename ρ.lift) (NestedStoreW.Meta.rename ρ M) (Q.rename ρ.lift)
def AVal.rename : AVal s₁ → Rename s₁ s₂ → AVal s₂
  | .new T ds, ρ => .new (T.rename ρ.lift) (ds.rename ρ.lift)
  | .lam S t, ρ => .lam (S.rename ρ) (t.rename ρ.lift)
def ADef.rename : ADef s₁ → Rename s₁ s₂ → ADef s₂
  | .typ A U, ρ => .typ A (U.rename ρ)
  | .path a q Q, ρ => .path a (q.rename ρ) (Q.rename ρ)
  | .lam a S t c, ρ => .lam a (S.rename ρ) (t.rename ρ.lift) (c.rename ρ)
  | .new a T ds P, ρ => .new a (T.rename ρ.lift) (ds.rename ρ.lift) (P.rename ρ)
def ADefs.rename : ADefs s₁ → Rename s₁ s₂ → ADefs s₂
  | .nil, _ => .nil
  | .cons ds d, ρ => .cons (ds.rename ρ) (d.rename ρ)
end

mutual
def ATm.esubst : ATm s₁ → ESub s₁ s₂ → ATm s₂
  | .path p P, θ => .path (p.subst θ.paths) (P.esubst θ)
  | .val v c, θ => .val (v.esubst θ) (c.esubst θ)
  | .app p P q Q, θ => .app (p.subst θ.paths) (P.esubst θ) (q.subst θ.paths) (Q.esubst θ)
  | .lett t u, θ => .lett (t.esubst θ) (u.esubst θ.lift)
  | .cast t c, θ => .cast (t.esubst θ) (c.esubst θ)
  | .valS T ds M Q, θ =>
      .valS (T.subst θ.paths.lift) (ds.esubst θ.lift) (NestedStoreW.Meta.esubst θ M)
        (Q.esubst θ.lift)
def AVal.esubst : AVal s₁ → ESub s₁ s₂ → AVal s₂
  | .new T ds, θ => .new (T.subst θ.paths.lift) (ds.esubst θ.lift)
  | .lam S t, θ => .lam (S.subst θ.paths) (t.esubst θ.lift)
def ADef.esubst : ADef s₁ → ESub s₁ s₂ → ADef s₂
  | .typ A U, θ => .typ A (U.subst θ.paths)
  | .path a q Q, θ => .path a (q.subst θ.paths) (Q.esubst θ)
  | .lam a S t c, θ => .lam a (S.subst θ.paths) (t.esubst θ.lift) (c.esubst θ)
  | .new a T ds P, θ => .new a (T.subst θ.paths.lift) (ds.esubst θ.lift) (P.esubst θ)
def ADefs.esubst : ADefs s₁ → ESub s₁ s₂ → ADefs s₂
  | .nil, _ => .nil
  | .cons ds d, θ => .cons (ds.esubst θ) (d.esubst θ)
end

end CoPDotAnnW


namespace CoPDotStoreW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open CoPDotAnnW (ADef ADefs)

/-- The label of an annotated definition. -/
def ADef.label : ADef s → Label
  | .typ A _ => A
  | .path a _ _ => a
  | .lam a _ _ _ => a
  | .new a _ _ _ => a


/-- The newest definition at a label, as the source's `Defs.get`. -/
def ADefs.get? : ADefs s → Label → Option (ADef s)
  | .nil, _ => none
  | .cons ds d, l => if ADef.label d = l then some d else ADefs.get? ds l


end CoPDotStoreW


/-! # From `CoPDotAnn.Typing` -/

namespace CoPDotAnnW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs)

open CoPDotProbeW (PRel Conv)

mutual
/-- `J; Γ ⊢ᵖ P : T`.  It types the path `P.path`. -/
inductive PTy : {s : Sig} → PRel s → Ctx s → PEv s → Ty s → Prop where
  /-- P-Var (`ty_var`). -/
  | var {s : Sig} {J : PRel s} {Γ : Ctx s} {y : BVar s .var} : PTy J Γ (.var y) (Γ.lookup y)
  /-- P-Sel (`ty_new_elim`). -/
  | sel {s : Sig} {J : PRel s} {Γ : Ctx s} {P : PEv s} {a : Label} {T : Ty s} :
      PTy J Γ P (.rcd (.trm a T)) → PTy J Γ (.sel P a) T
  /-- P-FldI (`ty_rcd_intro`). -/
  | fldI {s : Sig} {J : PRel s} {Γ : Ctx s} {p : Path s} {a : Label} {Q : PEv s} {T : Ty s} :
      PTy J Γ Q T → Q.path = p.sel a → PTy J Γ (.fldI p a Q) (.rcd (.trm a T))
  /-- P-Sngl (`ty_sngl`). -/
  | sngl {s : Sig} {J : PRel s} {Γ : Ctx s} {P Q : PEv s} {q : Path s} {T : Ty s} :
      PTy J Γ P (.sngl q) → PTy J Γ Q T → Q.path = q → PTy J Γ (.sngl P Q) T
  /-- P-SelS (`ty_path_elim`). -/
  | selS {s : Sig} {J : PRel s} {Γ : Ctx s} {P Q : PEv s} {q : Path s} {a : Label} {T : Ty s} :
      PTy J Γ P (.sngl q) → PTy J Γ Q T → Q.path = q.sel a →
      PTy J Γ (.selS P a Q) (.sngl (q.sel a))
  /-- P-Fold (`ty_rec_intro`). -/
  | fold {s : Sig} {J : PRel s} {Γ : Ctx s} {P : PEv s} {T : Ty (s,x)} :
      PTy J Γ P (T.substPath P.path) → PTy J Γ (.fold T P) (.mu T)
  /-- P-Unfold (`ty_rec_elim`). -/
  | unfold {s : Sig} {J : PRel s} {Γ : Ctx s} {P : PEv s} {T : Ty (s,x)} :
      PTy J Γ P (.mu T) → PTy J Γ (.unfold P) (T.substPath P.path)
  /-- P-Both (`ty_and_intro`). -/
  | both {s : Sig} {J : PRel s} {Γ : Ctx s} {P Q : PEv s} {T U : Ty s} :
      PTy J Γ P T → PTy J Γ Q U → Q.path = P.path → PTy J Γ (.both P Q) (.and T U)
  /-- **Added** P-SRefl (`iP_Sngl_Refl`): a typed path at its own singleton. -/
  | srefl {s : Sig} {J : PRel s} {Γ : Ctx s} {P : PEv s} {T : Ty s} :
      PTy J Γ P T → PTy J Γ (.srefl P) (.sngl P.path)
  /-- P-Cast (`ty_sub` on a path). -/
  | cast {s : Sig} {J : PRel s} {Γ : Ctx s} {P : PEv s} {c : Co s} {S T : Ty s} :
      PTy J Γ P S → CTy J Γ c S T → PTy J Γ (.cast P c) T
  /-- P-Conv. -/
  | conv {s : Sig} {J : PRel s} {Γ : Ctx s} {P : PEv s} {T' T : Ty s} :
      PTy J Γ P T' → Conv J T' T → PTy J Γ P T
  /-- P-Sld (GDOT-4): a sealed claim has the type it carries.  The rule has no premise: that the
  claim is backed by a seal is a separate predicate (`Backed`, `CoPDotEvalW/Seals.lean`), and every theorem
  about evaluation takes it as a hypothesis. -/
  | sld {s : Sig} {J : PRel s} {Γ : Ctx s} {p : Path s} {A : Label} {L U : Ty s} :
      PTy J Γ (.sld p A L U) (.rcd (.typ A L U))
/-- `J; Γ ⊢ c : S <: T`. -/
inductive CTy : {s : Sig} → PRel s → Ctx s → Co s → Ty s → Ty s → Prop where
  | id {s : Sig} {J : PRel s} {Γ : Ctx s} {T : Ty s} : CTy J Γ .id T T
  | top {s : Sig} {J : PRel s} {Γ : Ctx s} {T : Ty s} : CTy J Γ .top T .top
  | bot {s : Sig} {J : PRel s} {Γ : Ctx s} {T : Ty s} : CTy J Γ .bot .bot T
  | seq {s : Sig} {J : PRel s} {Γ : Ctx s} {c d : Co s} {S M T : Ty s} :
      CTy J Γ c S M → CTy J Γ d M T → CTy J Γ (.seq c d) S T
  | p1 {s : Sig} {J : PRel s} {Γ : Ctx s} {T U : Ty s} : CTy J Γ .p1 (.and T U) T
  | p2 {s : Sig} {J : PRel s} {Γ : Ctx s} {T U : Ty s} : CTy J Γ .p2 (.and T U) U
  | pair {s : Sig} {J : PRel s} {Γ : Ctx s} {c d : Co s} {S T U : Ty s} :
      CTy J Γ c S T → CTy J Γ d S U → CTy J Γ (.pair c d) S (.and T U)
  | fld {s : Sig} {J : PRel s} {Γ : Ctx s} {c : Co s} {a : Label} {T U : Ty s} :
      CTy J Γ c T U → CTy J Γ (.fld a c) (.rcd (.trm a T)) (.rcd (.trm a U))
  | typ {s : Sig} {J : PRel s} {Γ : Ctx s} {c d : Co s} {A : Label} {S₁ S₂ T₁ T₂ : Ty s} :
      CTy J Γ c S₂ S₁ → CTy J Γ d T₁ T₂ →
      CTy J Γ (.typ A c d) (.rcd (.typ A S₁ T₁)) (.rcd (.typ A S₂ T₂))
  /-- C-All: the codomain coercion is typed under the new domain, at `J↑`. -/
  | all {s : Sig} {J : PRel s} {Γ : Ctx s} {c : Co s} {d : Co (s,x)} {S₁ S₂ : Ty s}
      {T₁ T₂ : Ty (s,x)} :
      CTy J Γ c S₂ S₁ → CTy J.lift (Γ.cons S₂) d T₁ T₂ →
      CTy J Γ (.all c d) (.all S₁ T₁) (.all S₂ T₂)
  | dn {s : Sig} {J : PRel s} {Γ : Ctx s} {R : PEv s} {A : Label} {S T : Ty s} :
      PTy J Γ R (.rcd (.typ A S T)) → CTy J Γ (.dn R A) S (.sel R.path A)
  | up {s : Sig} {J : PRel s} {Γ : Ctx s} {R : PEv s} {A : Label} {S T : Ty s} :
      PTy J Γ R (.rcd (.typ A S T)) → CTy J Γ (.up R A) (.sel R.path A) T
  /-- C-Rp (`subtyp_sngl_pq`), with the hole of the replacement. -/
  | rp {s : Sig} {J : PRel s} {Γ : Ctx s} {P Q : PEv s} {q : Path s} {U : Ty s} {H : Ty (s,x)} :
      PTy J Γ P (.sngl q) → PTy J Γ Q U → Q.path = q →
      CTy J Γ (.rp P Q H) (H.substPath P.path) (H.substPath q)
  /-- C-Rq (`subtyp_sngl_qp`). -/
  | rq {s : Sig} {J : PRel s} {Γ : Ctx s} {P Q : PEv s} {q : Path s} {U : Ty s} {H : Ty (s,x)} :
      PTy J Γ P (.sngl q) → PTy J Γ Q U → Q.path = q →
      CTy J Γ (.rq P Q H) (H.substPath q) (H.substPath P.path)
  /-- **Added** C-Inl, C-Inr (`iStp_Or1`, `iStp_Or2`). -/
  | inl {s : Sig} {J : PRel s} {Γ : Ctx s} {T U : Ty s} : CTy J Γ .inl T (.or T U)
  | inr {s : Sig} {J : PRel s} {Γ : Ctx s} {T U : Ty s} : CTy J Γ .inr U (.or T U)
  /-- **Added** C-Case (`iOr_Stp`). -/
  | case {s : Sig} {J : PRel s} {Γ : Ctx s} {c d : Co s} {T U V : Ty s} :
      CTy J Γ c T V → CTy J Γ d U V → CTy J Γ (.case c d) (.or T U) V
  /-- **Added** C-SSelf (`iSngl_Stp_Self`): from the singleton of a typed path to its type. -/
  | sself {s : Sig} {J : PRel s} {Γ : Ctx s} {P : PEv s} {T : Ty s} :
      PTy J Γ P T → CTy J Γ (.sself P) (.sngl P.path) T
  /-- **Added (GDOT-80-R1)** C-Unmu (`iMu_Stp`): a recursive type whose body is the weakening of `T` is below `T`. -/
  | unmu {s : Sig} {J : PRel s} {Γ : Ctx s} {T : Ty s} : CTy J Γ .unmu (.mu T.weaken) T
  /-- C-Mu: a coercion between two recursive types from a coercion between their bodies.  The
  body is typed under the self at the source body, at `J↑`, and does not read the self as
  evidence (`NoSelf`).  The body is itself a coercion of this calculus and may contain `mu`. -/
  | mu {s : Sig} {J : PRel s} {Γ : Ctx s} {c : Co (s,x)} {T₁ T₂ : Ty (s,x)} :
      CTy J.lift (Γ.consSelf T₁) c T₁ T₂ → NoSelf c → CTy J Γ (.mu c) (.mu T₁) (.mu T₂)
  /-- C-Conv. -/
  | conv {s : Sig} {J : PRel s} {Γ : Ctx s} {c : Co s} {S S' T' T : Ty s} :
      CTy J Γ c S' T' → Conv J S S' → Conv J T' T → CTy J Γ c S T
  /-- C-DnS (GDOT-4): the suspended injection goes from the lower bound it carries to the
  selection at its path.  No premise, as for `P-Sld`. -/
  | dnS {s : Sig} {J : PRel s} {Γ : Ctx s} {p : Path s} {A : Label} {L : Ty s} :
      CTy J Γ (.dnS p A L) L (.sel p A)
end

end CoPDotAnnW


namespace NestedStoreW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW (ASeal ADef ADefs PEv Co CTy)

open CoPDotStoreW (ADefs.get?)

mutual
/-- **Typing of metadata.**  The two coercions of each seal are typed under the self of their
literal, over the context of the enclosing selves, against the definition the seal records. -/
inductive MetaTy : {s : Sig} → PRel s → Ctx s → Ty (s,x) → ADefs (s,x) → Meta s → Prop where
  | node {s : Sig} {J : PRel s} {Γ : Ctx s} {T : Ty (s,x)} {ds : ADefs (s,x)}
      {ss : List (ASeal (s,x))} {kids : Metas (s,x)} :
      (∀ e, e ∈ ss → CTy J.lift (Γ.consSelf T) e.c e.L e.V ∧ CTy J.lift (Γ.consSelf T) e.d e.V e.U) →
      MetasTy J.lift (Γ.consSelf T) ds kids →
      MetaTy J Γ T ds (.node ss kids)
inductive MetasTy : {t : Sig} → PRel t → Ctx t → ADefs t → Metas t → Prop where
  | nil {t : Sig} {J : PRel t} {Γ : Ctx t} {ds : ADefs t} : MetasTy J Γ ds .nil
  | cons {t : Sig} {J : PRel t} {Γ : Ctx t} {ds : ADefs t} {ks : Metas t} {b : Label}
      {M : Meta t} {T' : Ty (t,x)} {ds' : ADefs (t,x)} {P : PEv t} :
      MetasTy J Γ ds ks → ADefs.get? ds b = some (.new b T' ds' P) → MetaTy J Γ T' ds' M →
      MetasTy J Γ ds (.cons ks b M)
end

end NestedStoreW


namespace CoPDotAnnW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs)

open CoPDotProbeW (PRel Conv)

mutual
/-- `J; Γ ⊢ t : T`. -/
inductive TTy : {s : Sig} → PRel s → Ctx s → ATm s → Ty s → Prop where
  /-- T-Path: the source path is the path of the evidence. -/
  | path {s : Sig} {J : PRel s} {Γ : Ctx s} {p : Path s} {P : PEv s} {T : Ty s} :
      PTy J Γ P T → P.path = p → TTy J Γ (.path p P) T
  /-- T-App (`ty_all_elim`). -/
  | app {s : Sig} {J : PRel s} {Γ : Ctx s} {p q : Path s} {P Q : PEv s} {S : Ty s}
      {T : Ty (s,x)} :
      PTy J Γ P (.all S T) → P.path = p → PTy J Γ Q S → Q.path = q →
      TTy J Γ (.app p P q Q) (T.substPath q)
  /-- T-Let (`ty_let`): the body under the new variable, at `J↑`. -/
  | lett {s : Sig} {J : PRel s} {Γ : Ctx s} {t : ATm s} {u : ATm (s,x)} {T U : Ty s} :
      TTy J Γ t T → TTy J.lift (Γ.cons T) u U.weaken → TTy J Γ (.lett t u) U
  /-- T-Val: a value at its exact type, under a coercion. -/
  | val {s : Sig} {J : PRel s} {Γ : Ctx s} {v : AVal s} {c : Co s} {V T : Ty s} :
      VTy J Γ v V → CTy J Γ c V T → TTy J Γ (.val v c) T
  /-- T-Cast (`ty_sub` on a term that is not a path or a value). -/
  | cast {s : Sig} {J : PRel s} {Γ : Ctx s} {t : ATm s} {c : Co s} {S T : Ty s} :
      TTy J Γ t S → CTy J Γ c S T → TTy J Γ (.cast t c) T
  /-- T-ValS (GDOT-5; GDOT-15): a sealed literal under a coercion.  The literal is typed exactly,
  by V-New.  **Its metadata are typed** (`NestedStoreW.MetaTy`): the two coercions of every seal of
  the tree are typed under the self of their literal and the selves of the enclosing literals, at
  the lifted relation, against the definition the seal records.  *Changed for GDOT-15:* the rule
  had the two typings of each seal of a list at the root; that is the case `Meta.root ss`.  That
  each seal names a definition of its literal, coherence, the restriction on evidence variables,
  the rank and backing need no context and are the admissibility conditions of
  `SealStoreW/Static.lean`; typing alone does not make a sealed literal admissible.

  *Changed for GDOT-20:* **the literal carries a certificate** `Q`, path evidence for the
  variable `x` it will be allocated at, typed over the context with `x` at the precise
  recursive type of the literal, at the lifted relation.  The type of the term is the type `V`
  that `Q` gives `x`; it is an ordinary type.  The rule had a coercion `c` from `μ(z. T)` to the
  type of the term; that is the case `Q = cast x c↑` (`TTy.valSc`, `CoPDotStoreW/Corollaries.lean`). -/
  | valS {s : Sig} {J : PRel s} {Γ : Ctx s} {T : Ty (s,x)} {ds : ADefs (s,x)}
      {M : NestedStoreW.Meta s} {Q : PEv (s,x)} {V : Ty s} :
      VTy J Γ (.new T ds) (.mu T) →
      NestedStoreW.MetaTy J Γ T ds M →
      PTy J.lift (Γ.cons (.mu T)) Q V.weaken →
      Q.path = .var .here →
      TTy J Γ (.valS T ds M Q) V
/-- `J; Γ ⊢ᵥ v : T`, exact. -/
inductive VTy : {s : Sig} → PRel s → Ctx s → AVal s → Ty s → Prop where
  /-- V-Lam (`ty_all_intro`). -/
  | lam {s : Sig} {J : PRel s} {Γ : Ctx s} {S : Ty s} {t : ATm (s,x)} {T : Ty (s,x)} :
      TTy J.lift (Γ.cons S) t T → VTy J Γ (.lam S t) (.all S T)
  /-- V-New (`ty_new_intro`): the definitions under the self binder, at the annotation. -/
  | new {s : Sig} {J : PRel s} {Γ : Ctx s} {T : Ty (s,x)} {ds : ADefs (s,x)} :
      DsTy J.lift (Γ.consSelf T) (.var .here) ds T → VTy J Γ (.new T ds) (.mu T)
/-- `J; Γ ⊢[r] d : D`, exact. -/
inductive DTy : {s : Sig} → PRel s → Ctx s → Path s → ADef s → Dec s → Prop where
  /-- D-Typ (`ty_def_typ`). -/
  | typ {s : Sig} {J : PRel s} {Γ : Ctx s} {r : Path s} {A : Label} {T : Ty s} :
      DTy J Γ r (.typ A T) (.typ A T T)
  /-- D-All (`ty_def_all`): the lambda at its own type, and the stored cast into the declared
  type.  The cast is any coercion between the two function types. -/
  | lam {s : Sig} {J : PRel s} {Γ : Ctx s} {r : Path s} {b : Label} {S : Ty s} {t : ATm (s,x)}
      {T₀ : Ty (s,x)} {c : Co s} {U : Ty s} {V : Ty (s,x)} :
      VTy J Γ (.lam S t) (.all S T₀) → CTy J Γ c (.all S T₀) (.all U V) →
      DTy J Γ r (.lam b S t c) (.trm b (.all U V))
  /-- D-New (`ty_def_new`): tightness of the un-opened type, the witness typed at it with the
  path `r.b`, and the stored body typed after the witness is substituted for the nested self. -/
  | new {s : Sig} {J : PRel s} {Γ : Ctx s} {r : Path s} {b : Label} {T : Ty (s,x)}
      {ds : ADefs (s,x)} {P : PEv s} :
      (Ty.mu T).tight = true → PTy J Γ P (.mu T) → P.path = r.sel b →
      DsTy J Γ (r.sel b) (ds.esubst (ESub.one P)) (T.substPath (r.sel b)) →
      DTy J Γ r (.new b T ds P) (.trm b (.mu T))
  /-- D-Path (`ty_def_path`). -/
  | path {s : Sig} {J : PRel s} {Γ : Ctx s} {r : Path s} {b : Label} {q : Path s} {Q : PEv s}
      {T : Ty s} :
      PTy J Γ Q T → Q.path = q → DTy J Γ r (.path b q Q) (.trm b (.sngl q))
/-- `J; Γ ⊢[r] ds :: T`, exact. -/
inductive DsTy : {s : Sig} → PRel s → Ctx s → Path s → ADefs s → Ty s → Prop where
  /-- **Candidate** (GDOT-77): the empty list of definitions, at `⊤`.  The artifact's `iD_Nil`. -/
  | nil {s : Sig} {J : PRel s} {Γ : Ctx s} {r : Path s} : DsTy J Γ r .nil .top
  /-- D-One (`ty_defs_one`). -/
  | one {s : Sig} {J : PRel s} {Γ : Ctx s} {r : Path s} {d : ADef s} {D : Dec s} :
      DTy J Γ r d D → DsTy J Γ r (.cons .nil d) (.rcd D)
  /-- D-Cons (`ty_defs_cons`).  The label condition is the source's, on the erasures. -/
  | cons {s : Sig} {J : PRel s} {Γ : Ctx s} {r : Path s} {ds : ADefs s} {d : ADef s} {T : Ty s}
      {D : Dec s} :
      DsTy J Γ r ds T → DTy J Γ r d D → ds.erase.hasnt d.erase.label →
      DsTy J Γ r (.cons ds d) (.and T (.rcd D))
end

end CoPDotAnnW


/-! # From `CoPDotEval.Shape` -/

namespace CoPDotEvalW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW (PEv Co ESub PTy CTy TTy VTy DTy DsTy ATm AVal ADef ADefs)

/-- The label of a declaration. -/
def decLabel {s : Sig} : Dec s → Label
  | .typ A _ _ => A
  | .trm a _ => a


/-- The labels declared by an intersection of declarations. -/
def recLabels {s : Sig} : Ty s → List Label
  | .rcd D => [decLabel D]
  | .and T U => recLabels T ++ recLabels U
  | _ => []


mutual
/-- A record shape. -/
inductive Shape : {s : Sig} → Ty s → Prop where
  /-- **Candidate** (GDOT-77): the empty record, the shape of an empty definition list. -/
  | top {s : Sig} : Shape (.top : Ty s)
  | one {s : Sig} {D : Dec s} : DShape D → Shape (.rcd D)
  | and {s : Sig} {T U : Ty s} : Shape T → Shape U →
      (∀ l, l ∈ recLabels T → l ∈ recLabels U → False) → Shape (.and T U)
/-- The declarations of a record shape. -/
inductive DShape : {s : Sig} → Dec s → Prop where
  | typ {s : Sig} {A : Label} {U : Ty s} : DShape (.typ A U U)
  | sngl {s : Sig} {a : Label} {q : Path s} : DShape (.trm a (.sngl q))
  | all {s : Sig} {a : Label} {S : Ty s} {T : Ty (s,x)} : DShape (.trm a (.all S T))
  | mu {s : Sig} {a : Label} {T : Ty (s,x)} : Shape T → DShape (.trm a (.mu T))
end

/-- The head of a location type. -/
inductive LocHead : {s : Sig} → Ty s → Prop where
  | mu {s : Sig} {T : Ty (s,x)} : LocHead (.mu T)
  | all {s : Sig} {S : Ty s} {T : Ty (s,x)} : LocHead (.all S T)


/-- The declared type of a location: a function type, or `μ` of a record shape. -/
inductive LocTy : {s : Sig} → Ty s → Prop where
  | all {s : Sig} {S : Ty s} {T : Ty (s,x)} : LocTy (.all S T)
  | mu {s : Sig} {T : Ty (s,x)} : Shape T → LocTy (.mu T)


/-- The shape condition on a context: every variable is declared at a location type. -/
def WF {s : Sig} (Γ : Ctx s) : Prop := ∀ y : BVar s .var, LocTy (Γ.lookup y)


/-- `C` is a sub-intersection of `T`. -/
inductive SubInt : {s : Sig} → Ty s → Ty s → Prop where
  | refl {s : Sig} {T : Ty s} : SubInt T T
  | left {s : Sig} {C T U : Ty s} : SubInt C T → SubInt C (.and T U)
  | right {s : Sig} {C T U : Ty s} : SubInt C U → SubInt C (.and T U)


/-- The declaration `D` is a component of the intersection `T`. -/
abbrev Comp {s : Sig} (D : Dec s) (T : Ty s) : Prop := SubInt (.rcd D) T


end CoPDotEvalW


/-! # From `CoPDotEval.Lookup` -/

namespace CoPDotEvalW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

/-- `Γ ⊢ l loc : D`. -/
inductive Loc {s : Sig} (Γ : Ctx s) : Path s → Ty s → Prop where
  | var (y : BVar s .var) : Loc Γ (.var y) (Γ.lookup y)
  | fld {l : Path s} {T : Ty (s,x)} {b : Label} {D : Ty s} :
      Loc Γ l (.mu T) → Comp (.trm b D) (T.substPath l) → LocHead D → Loc Γ (l.sel b) D


/-- `Γ ⊢ p ⤳ p'`, one lookup step. -/
inductive LStep {s : Sig} (Γ : Ctx s) : Path s → Path s → Prop where
  | alias {l : Path s} {T : Ty (s,x)} {a : Label} {q : Path s} :
      Loc Γ l (.mu T) → Comp (.trm a (.sngl q)) (T.substPath l) → LStep Γ (l.sel a) q
  | pre {p p' : Path s} (a : Label) : LStep Γ p p' → LStep Γ (p.sel a) (p'.sel a)


/-- `Γ ⊢ p ⤳* q`. -/
inductive LSteps {s : Sig} (Γ : Ctx s) : Path s → Path s → Prop where
  | refl (p : Path s) : LSteps Γ p p
  | step {p q r : Path s} : LStep Γ p q → LSteps Γ q r → LSteps Γ p r


/-- `p ⋈ q`: the two lookups meet. -/
def Joinable {s : Sig} (Γ : Ctx s) : PRel s := fun p q => ∃ r, LSteps Γ p r ∧ LSteps Γ q r


/-- Every location the lookup of `p` reaches is declared at `μ` of a type with a field `a`.
Vacuous when the lookup of `p` does not end at a location. -/
def FieldOK {s : Sig} (Γ : Ctx s) (p : Path s) (a : Label) : Prop :=
  ∀ (l : Path s) (D : Ty s), LSteps Γ p l → Loc Γ l D →
    ∃ (T : Ty (s,x)) (X : Ty s), D = .mu T ∧ Comp (.trm a X) (T.substPath l)


/-- A path is live when each of its field steps is `FieldOK`. -/
inductive Live {s : Sig} (Γ : Ctx s) : Path s → Prop where
  | var (y : BVar s .var) : Live Γ (.var y)
  | sel {p : Path s} {a : Label} : Live Γ p → FieldOK Γ p a → Live Γ (p.sel a)


end CoPDotEvalW


/-! # From `CoPDotEval.Resolution` -/

namespace CoPDotEvalW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

/-- One resolution step at the subject `p`. -/
inductive Res {s : Sig} (Γ : Ctx s) (p : Path s) : Ty s → Ty s → Prop where
  | mu {T : Ty (s,x)} : Res Γ p (.mu T) (T.substPath p)
  | sel {q l : Path s} {T : Ty (s,x)} {A : Label} {U : Ty s} :
      LSteps Γ q l → Loc Γ l (.mu T) → Comp (.typ A U U) (T.substPath l) →
      Res Γ p (.sel q A) U


/-- `T ↠ C` at the subject `p`: conversions and resolution steps. -/
inductive ResStar {s : Sig} (Γ : Ctx s) (p : Path s) : Ty s → Ty s → Prop where
  | refl {T C : Ty s} : Conv (Joinable Γ) T C → ResStar Γ p T C
  | step {T T' M C : Ty s} :
      Conv (Joinable Γ) T T' → Res Γ p T' M → ResStar Γ p M C → ResStar Γ p T C


end CoPDotEvalW


/-! # From `CoPDotEval.Seals` -/

namespace CoPDotEvalW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotAnnW (PEv Co)

/-- The seal of one type member. -/
structure MemSeal (s : Sig) where
  L : Ty s
  U : Ty s
  c : Co s
  d : Co s


def MemSeal.rename (m : MemSeal s₁) (ρ : Rename s₁ s₂) : MemSeal s₂ :=
  ⟨m.L.rename ρ, m.U.rename ρ, m.c.rename ρ, m.d.rename ρ⟩


/-- A seal table: for an anchor path and a label, at most one seal (GDOT-13: the key is a path). -/
def SealTab (s : Sig) : Type := Path s → Label → Option (MemSeal s)


/-- The table with no seal. -/
def SealTab.empty : SealTab s := fun _ _ => none


/-- The path of the smaller scope that weakens to `l`; none when `l` is rooted at the bound
variable (GDOT-13). -/
def strengthen : Path (s,x) → Option (Path s)
  | .var .here => none
  | .var (.there y) => some (.var y)
  | .sel p a => (strengthen p).map (·.sel a)


/-- Under a binder (GDOT-13: by strengthening of the key). -/
def SealTab.lift (Ξ : SealTab s) : SealTab (s,x) := fun l A =>
  (strengthen l).bind fun l₀ => (Ξ l₀ A).map fun m => m.rename Rename.succ


end CoPDotEvalW


namespace CoPDotAnnW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotEvalW (SealTab MemSeal)

mutual
/-- Every sealed claim in the evidence is backed by the table. -/
def PEv.Backed : PEv s → SealTab s → Prop
  | .var _, _ => True
  | .sel P _, Ξ => PEv.Backed P Ξ
  | .fldI _ _ Q, Ξ => PEv.Backed Q Ξ
  | .sngl P Q, Ξ => PEv.Backed P Ξ ∧ PEv.Backed Q Ξ
  | .selS P _ Q, Ξ => PEv.Backed P Ξ ∧ PEv.Backed Q Ξ
  | .fold _ P, Ξ => PEv.Backed P Ξ
  | .unfold P, Ξ => PEv.Backed P Ξ
  | .both P Q, Ξ => PEv.Backed P Ξ ∧ PEv.Backed Q Ξ
  | .srefl P, Ξ => PEv.Backed P Ξ
  | .cast P c, Ξ => PEv.Backed P Ξ ∧ Co.Backed c Ξ
  | .sld p A L U, Ξ => ∃ m, Ξ p A = some m ∧ m.L = L ∧ m.U = U
/-- Every sealed claim in the coercion is backed by the table. -/
def Co.Backed : Co s → SealTab s → Prop
  | .id, _ => True
  | .top, _ => True
  | .bot, _ => True
  | .seq c d, Ξ => Co.Backed c Ξ ∧ Co.Backed d Ξ
  | .p1, _ => True
  | .p2, _ => True
  | .pair c d, Ξ => Co.Backed c Ξ ∧ Co.Backed d Ξ
  | .fld _ c, Ξ => Co.Backed c Ξ
  | .typ _ c d, Ξ => Co.Backed c Ξ ∧ Co.Backed d Ξ
  | .all c d, Ξ => Co.Backed c Ξ ∧ Co.Backed d Ξ.lift
  | .dn R _, Ξ => PEv.Backed R Ξ
  | .up R _, Ξ => PEv.Backed R Ξ
  | .rp P Q _, Ξ => PEv.Backed P Ξ ∧ PEv.Backed Q Ξ
  | .rq P Q _, Ξ => PEv.Backed P Ξ ∧ PEv.Backed Q Ξ
  | .inl, _ => True
  | .unmu, _ => True  -- **Added (GDOT-80-R1)**
  | .inr, _ => True
  | .case c d, Ξ => Co.Backed c Ξ ∧ Co.Backed d Ξ
  | .sself P, Ξ => PEv.Backed P Ξ
  | .mu c, Ξ => Co.Backed c Ξ.lift
  | .dnS p A L, Ξ => ∃ m, Ξ p A = some m ∧ m.L = L
end

end CoPDotAnnW


/-! # From `CoPDotEval.Views` -/

namespace CoPDotEvalW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW (PEv Co PTy CTy)

/-- The structural wrappers. -/
inductive Wrap : Sig → Type where
  | pair : Co s → Co s → Wrap s
  | fld : Label → Co s → Wrap s
  | typ : Label → Co s → Co s → Wrap s
  | all : Co s → Co (s,x) → Wrap s
  /-- **Added**: a view injected into a union, on the left or on the right. -/
  | inl : Wrap s
  | inr : Wrap s


/-- The coercion a wrapper stands for. -/
def Wrap.co : Wrap s → Co s
  | .pair c d => .pair c d
  | .fld a c => .fld a c
  | .typ A c d => .typ A c d
  | .all c d => .all c d
  | .inl => .inl
  | .inr => .inr


/-- Ordinary views. -/
inductive View : Sig → Type where
  | bare : Path s → View s
  | wrap : Wrap s → View s → View s
  | both : View s → View s → View s
  | fldI : Path s → Label → View s → View s
  /-- A suspension (GDOT-4): the view injected into the type member `A` of the **anchor** `l`,
  not yet run.  Since GDOT-13 the anchor is a path, the literal location of the object whose seal
  justifies the suspension; before, it was a root variable.  The anchor is a label of the
  suspension: it is not the subject, and no transport of the view changes it. -/
  | inj : Path s → Label → View s → View s


/-- The subject of a view. -/
def View.path : View s → Path s
  | .bare p => p
  | .wrap _ w => w.path
  | .both w _ => w.path
  | .fldI p _ _ => p
  | .inj _ _ w => w.path


/-- Transport to another subject. -/
def View.repath : View s → Path s → View s
  | .bare _, p => .bare p
  | .wrap k w, p => .wrap k (w.repath p)
  | .both w₁ w₂, p => .both (w₁.repath p) (w₂.repath p)
  | .fldI _ a w, p => .fldI p a (w.repath (p.sel a))
  | .inj y A w, p => .inj y A (w.repath p)


/-- `Γ; Ξ ⊨ w : T`, run-time typing of a view, over a context and a seal table.

Two changes from the accepted rules (GDOT-4).  `V-Top` asks that the view be typed at some type,
where the accepted rule asked only that it be well formed: a suspension must not be typed with an
untyped payload.  `V-Inj` is new. -/
inductive VwTy {s : Sig} (Γ : Ctx s) (Ξ : SealTab s) : View s → Ty s → Prop where
  /-- V-Loc: the subject reaches a location, and `T` resolves to its declared type. -/
  | loc {p l : Path s} {D T : Ty s} :
      LSteps Γ p l → Loc Γ l D → ResStar Γ p T D → VwTy Γ Ξ (.bare p) T
  /-- V-Comp: the subject reaches a `μ` location, and `T` resolves to a sub-intersection of its
  opened type. -/
  | comp {p l : Path s} {R : Ty (s,x)} {C T : Ty s} :
      LSteps Γ p l → Loc Γ l (.mu R) → SubInt C (R.substPath l) → ResStar Γ p T C →
      VwTy Γ Ξ (.bare p) T
  /-- V-Sngl: `T` resolves to the singleton of a path that the subject joins; the subject is
  live. -/
  | sngl {p q : Path s} {T : Ty s} :
      ResStar Γ p T (.sngl q) → Joinable Γ p q → Live Γ p → VwTy Γ Ξ (.bare p) T
  /-- V-Top: a typed view, at a type that resolves to `⊤`. -/
  | top {w : View s} {S T : Ty s} :
      VwTy Γ Ξ w S → ResStar Γ w.path T .top → VwTy Γ Ξ w T
  /-- V-Wrap. -/
  | wrap {k : Wrap s} {w : View s} {S N T : Ty s} :
      VwTy Γ Ξ w S → CTy (Joinable Γ) Γ k.co S N → ResStar Γ w.path T N → VwTy Γ Ξ (.wrap k w) T
  /-- V-Both. -/
  | both {w₁ w₂ : View s} {T₁ T₂ T : Ty s} :
      VwTy Γ Ξ w₁ T₁ → VwTy Γ Ξ w₂ T₂ → w₂.path = w₁.path → ResStar Γ w₁.path T (.and T₁ T₂) →
      VwTy Γ Ξ (.both w₁ w₂) T
  /-- V-FldI. -/
  | fldI {p : Path s} {a : Label} {w : View s} {T' T : Ty s} :
      VwTy Γ Ξ w T' → w.path = p.sel a → ResStar Γ p T (.rcd (.trm a T')) →
      VwTy Γ Ξ (.fldI p a w) T
  /-- V-Inj (GDOT-4; anchor at a path since GDOT-13): a suspension labelled by the anchor `l` and
  the member `A`.  The payload is a view at the claimed lower bound of the seal, and `T` resolves
  to the selection `l.A` **at the anchor**.  The subject of the payload is not constrained: it is
  the subject of the view. -/
  | inj {l : Path s} {A : Label} {w : View s} {m : MemSeal s} {T : Ty s} :
      Ξ l A = some m → VwTy Γ Ξ w m.L → ResStar Γ w.path T (.sel l A) →
      VwTy Γ Ξ (.inj l A w) T


end CoPDotEvalW


/-! # From `CoPDotEval.Canon` -/

namespace CoPDotEvalW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW (PEv Co PTy CTy)

section


variable {s : Sig} {Γ : Ctx s} {Ξ : SealTab s}

end


end CoPDotEvalW


/-! # From `CoPDotEval.Eval` -/

namespace CoPDotEvalW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW (PEv Co PTy CTy)

/-- Evaluation states. -/
inductive St : Sig → Type where
  | ret : View s → St s
  | sel : St s → Label → St s
  | fldI : Path s → Label → St s → St s
  | sngl : St s → St s → St s
  | selS : St s → Label → St s → St s
  | fold : St s → St s
  | unfold : St s → St s
  | both : St s → St s → St s
  /-- **Added**: singleton reflexivity, its evidence being evaluated. -/
  | srefl : St s → St s
  | app : St s → Co s → St s
  | dn : St s → Label → St s → St s
  | up : St s → Label → St s → St s
  | rp : St s → St s → St s
  | rq : St s → St s → St s
  /-- A sealed claim before it is fetched (GDOT-4). -/
  | sld : Path s → Label → St s


/-- The subject of a state. -/
def St.path : St s → Path s
  | .ret w => w.path
  | .sel e a => .sel e.path a
  | .fldI p _ _ => p
  | .sngl e _ => e.path
  | .selS e a _ => .sel e.path a
  | .fold e => e.path
  | .unfold e => e.path
  | .both e _ => e.path
  | .srefl e => e.path
  | .app e _ => e.path
  | .dn e _ _ => e.path
  | .up e _ _ => e.path
  | .rp e _ => e.path
  | .rq e _ => e.path
  | .sld p _ => p


/-- The state of path evidence. -/
def compile : PEv s → St s
  | .var y => .ret (.bare (.var y))
  | .sel P a => .sel (compile P) a
  | .fldI p a Q => .fldI p a (compile Q)
  | .sngl P Q => .sngl (compile P) (compile Q)
  | .selS P a Q => .selS (compile P) a (compile Q)
  | .fold _ P => .fold (compile P)
  | .unfold P => .unfold (compile P)
  | .both P Q => .both (compile P) (compile Q)
  | .srefl P => .srefl (compile P)
  | .cast P c => .app (compile P) c
  | .sld p A _ _ => .sld p A


mutual
def evSize : PEv s → Nat
  | .var _ => 0
  | .sel P _ => evSize P + 1
  | .fldI _ _ Q => evSize Q + 2
  | .sngl P Q => evSize P + evSize Q + 1
  | .selS P _ Q => evSize P + evSize Q + 1
  | .fold _ P => evSize P + 1
  | .unfold P => evSize P + 1
  | .both P Q => evSize P + evSize Q + 2
  | .srefl P => evSize P + 1
  | .cast P c => evSize P + coSize c
  | .sld _ _ _ _ => 1
def coSize : Co s → Nat
  | .id => 1
  | .top => 1
  | .bot => 1
  | .seq c d => coSize c + coSize d + 1
  | .p1 => 1
  | .p2 => 1
  | .pair c d => coSize c + coSize d + 2
  | .fld _ c => coSize c + 2
  | .typ _ c d => coSize c + coSize d + 2
  | .all c d => coSize c + coSize d + 2
  | .dn R _ => evSize R + 2
  | .up R _ => evSize R + 2
  | .rp P _ _ => evSize P + 2
  | .rq P _ _ => evSize P + 2
  | .inl => 1
  | .unmu => 1  -- **Added (GDOT-80-R1)**
  | .inr => 1
  | .case c d => coSize c + coSize d + 1
  | .sself P => evSize P + 2
  | .mu c => coSize c + 3
  | .dnS _ _ _ => 2
end

/-- The weight of a wrapper: the size of its coercion, less one. -/
def Wrap.weight : Wrap s → Nat
  | .pair c d => coSize c + coSize d + 1
  | .fld _ c => coSize c + 1
  | .typ _ c d => coSize c + coSize d + 1
  | .all c d => coSize c + coSize d + 1
  | .inl => 0
  | .inr => 0


def View.weight : View s → Nat
  | .bare _ => 0
  | .wrap k w => k.weight + w.weight
  | .both w₁ w₂ => w₁.weight + w₂.weight + 1
  | .fldI _ _ w => w.weight + 1
  | .inj _ _ w => w.weight + 1


/-- The measure of a state. -/
def St.m : St s → Nat
  | .ret w => w.weight
  | .sel e _ => e.m + 1
  | .fldI _ _ e => e.m + 2
  | .sngl e f => e.m + f.m + 1
  | .selS e _ f => e.m + f.m + 1
  | .fold e => e.m + 1
  | .unfold e => e.m + 1
  | .both e f => e.m + f.m + 2
  | .srefl e => e.m + 1
  | .app e c => e.m + coSize c
  | .dn e _ f => e.m + f.m + 1
  | .up e _ f => e.m + f.m + 1
  | .rp e f => e.m + f.m + 1
  | .rq e f => e.m + f.m + 1
  | .sld _ _ => 1


/-- **The lookup facts the evaluator reads** (GDOT-6): where a path leads, and which paths are
locations.  The step relation takes them as a parameter, so that the same rules can be read over
a typing context (`Lk.ofCtx`, below, used by every theorem of the evidence layer) and over a
concrete store (`Lk.ofStore`, `CoPDotMachW/Runtime.lean`, used by the machine). -/
structure Lk (s : Sig) where
  steps : Path s → Path s → Prop
  loc : Path s → Prop


/-- The lookup facts of a context: the accepted lookup, and the accepted locations. -/
@[reducible] def Lk.ofCtx (Γ : Ctx s) : Lk s := ⟨LSteps Γ, fun l => ∃ D, Loc Γ l D⟩


/-- One step of the evaluator, over lookup facts and a seal table (GDOT-4; over `Lk` since GDOT-6).
`Step Γ Ξ`, below, is this relation at the lookup facts of the context `Γ`: the relation of the
accepted evidence layer, with the same rules.

The accepted evaluator read neither.  Two rules read the seal table: `sld` fetches a seal, and
`up_force` takes its lower coercion.  Two rules read the context: `up_force` and `up_skip` ask
where the path of the evidence leads.  Two accepted rules, `sel_fldI` and `app_p2_both`, get the
well-formedness of their view as a premise, so that every step keeps the subject (`Step.path`,
`Measure.lean`) with no typing hypothesis. -/
inductive StepK {s : Sig} (K : Lk s) (Ξ : SealTab s) : St s → St s → Prop where
  -- congruences
  | sel_c {e e' : St s} {a : Label} : StepK K Ξ e e' → StepK K Ξ (.sel e a) (.sel e' a)
  | fldI_c {e e' : St s} {p : Path s} {a : Label} : StepK K Ξ e e' → StepK K Ξ (.fldI p a e) (.fldI p a e')
  | sngl_l {e e' f : St s} : StepK K Ξ e e' → StepK K Ξ (.sngl e f) (.sngl e' f)
  | sngl_r {e f f' : St s} : StepK K Ξ f f' → StepK K Ξ (.sngl e f) (.sngl e f')
  | selS_l {e e' f : St s} {a : Label} : StepK K Ξ e e' → StepK K Ξ (.selS e a f) (.selS e' a f)
  | selS_r {e f f' : St s} {a : Label} : StepK K Ξ f f' → StepK K Ξ (.selS e a f) (.selS e a f')
  | fold_c {e e' : St s} : StepK K Ξ e e' → StepK K Ξ (.fold e) (.fold e')
  | unfold_c {e e' : St s} : StepK K Ξ e e' → StepK K Ξ (.unfold e) (.unfold e')
  | both_l {e e' f : St s} : StepK K Ξ e e' → StepK K Ξ (.both e f) (.both e' f)
  | both_r {e f f' : St s} : StepK K Ξ f f' → StepK K Ξ (.both e f) (.both e f')
  /-- **Added**: congruence for singleton reflexivity. -/
  | srefl_c {e e' : St s} : StepK K Ξ e e' → StepK K Ξ (.srefl e) (.srefl e')
  | app_c {e e' : St s} {c : Co s} : StepK K Ξ e e' → StepK K Ξ (.app e c) (.app e' c)
  | dn_l {e e' f : St s} {A : Label} : StepK K Ξ e e' → StepK K Ξ (.dn e A f) (.dn e' A f)
  | dn_r {e f f' : St s} {A : Label} : StepK K Ξ f f' → StepK K Ξ (.dn e A f) (.dn e A f')
  | up_l {e e' f : St s} {A : Label} : StepK K Ξ e e' → StepK K Ξ (.up e A f) (.up e' A f)
  | up_r {e f f' : St s} {A : Label} : StepK K Ξ f f' → StepK K Ξ (.up e A f) (.up e A f')
  | rp_l {e e' f : St s} : StepK K Ξ e e' → StepK K Ξ (.rp e f) (.rp e' f)
  | rp_r {e f f' : St s} : StepK K Ξ f f' → StepK K Ξ (.rp e f) (.rp e f')
  | rq_l {e e' f : St s} : StepK K Ξ e e' → StepK K Ξ (.rq e f) (.rq e' f)
  | rq_r {e f f' : St s} : StepK K Ξ f f' → StepK K Ξ (.rq e f) (.rq e f')
  -- selection
  | sel_bare {p : Path s} {a : Label} : StepK K Ξ (.sel (.ret (.bare p)) a) (.ret (.bare (p.sel a)))
  | sel_fld {a : Label} {c : Co s} {w : View s} :
      StepK K Ξ (.sel (.ret (.wrap (.fld a c) w)) a) (.app (.sel (.ret w) a) c)
  | sel_fldI {p : Path s} {a : Label} {w : View s} : w.path = p.sel a →
      StepK K Ξ (.sel (.ret (.fldI p a w)) a) (.ret w)
  -- the other formers of path evidence
  | fldI_ret {p : Path s} {a : Label} {w : View s} :
      StepK K Ξ (.fldI p a (.ret w)) (.ret (.fldI p a w))
  | sngl_ret {p : Path s} {w : View s} :
      StepK K Ξ (.sngl (.ret (.bare p)) (.ret w)) (.ret (w.repath p))
  | selS_ret {p : Path s} {a : Label} {w : View s} :
      StepK K Ξ (.selS (.ret (.bare p)) a (.ret w)) (.ret (.bare (p.sel a)))
  | fold_ret {w : View s} : StepK K Ξ (.fold (.ret w)) (.ret w)
  | unfold_ret {w : View s} : StepK K Ξ (.unfold (.ret w)) (.ret w)
  | both_ret {w₁ w₂ : View s} : StepK K Ξ (.both (.ret w₁) (.ret w₂)) (.ret (.both w₁ w₂))
  /-- **Added**: singleton reflexivity returns the bare subject of the evaluated evidence. -/
  | srefl_ret {w : View s} : StepK K Ξ (.srefl (.ret w)) (.ret (.bare w.path))
  -- coercions
  | app_id {w : View s} : StepK K Ξ (.app (.ret w) .id) (.ret w)
  | app_top {w : View s} : StepK K Ξ (.app (.ret w) .top) (.ret w)
  | app_seq {w : View s} {c d : Co s} :
      StepK K Ξ (.app (.ret w) (.seq c d)) (.app (.app (.ret w) c) d)
  | app_p1_pair {c d : Co s} {w : View s} :
      StepK K Ξ (.app (.ret (.wrap (.pair c d) w)) .p1) (.app (.ret w) c)
  | app_p2_pair {c d : Co s} {w : View s} :
      StepK K Ξ (.app (.ret (.wrap (.pair c d) w)) .p2) (.app (.ret w) d)
  | app_p1_both {w₁ w₂ : View s} : StepK K Ξ (.app (.ret (.both w₁ w₂)) .p1) (.ret w₁)
  | app_p2_both {w₁ w₂ : View s} : w₂.path = w₁.path →
      StepK K Ξ (.app (.ret (.both w₁ w₂)) .p2) (.ret w₂)
  | app_p1_bare {p : Path s} : StepK K Ξ (.app (.ret (.bare p)) .p1) (.ret (.bare p))
  | app_p2_bare {p : Path s} : StepK K Ξ (.app (.ret (.bare p)) .p2) (.ret (.bare p))
  | app_pair {w : View s} {c d : Co s} :
      StepK K Ξ (.app (.ret w) (.pair c d)) (.ret (.wrap (.pair c d) w))
  | app_fld {w : View s} {a : Label} {c : Co s} :
      StepK K Ξ (.app (.ret w) (.fld a c)) (.ret (.wrap (.fld a c) w))
  | app_typ {w : View s} {A : Label} {c d : Co s} :
      StepK K Ξ (.app (.ret w) (.typ A c d)) (.ret (.wrap (.typ A c d) w))
  | app_all {w : View s} {c : Co s} {d : Co (s,x)} :
      StepK K Ξ (.app (.ret w) (.all c d)) (.ret (.wrap (.all c d) w))
  -- **added**: unions.  An injection wraps the view; the elimination dispatches on the wrapper.
  | app_inl {w : View s} : StepK K Ξ (.app (.ret w) .inl) (.ret (.wrap .inl w))
  | app_inr {w : View s} : StepK K Ξ (.app (.ret w) .inr) (.ret (.wrap .inr w))
  | app_case_inl {w : View s} {c d : Co s} :
      StepK K Ξ (.app (.ret (.wrap .inl w)) (.case c d)) (.app (.ret w) c)
  | app_case_inr {w : View s} {c d : Co s} :
      StepK K Ξ (.app (.ret (.wrap .inr w)) (.case c d)) (.app (.ret w) d)
  -- **added**: the singleton coercion.  Its evidence is evaluated and the view is moved to the
  -- subject, by the accepted rule `sngl_ret` of `ty_sngl`
  | app_sself {w : View s} {P : PEv s} :
      StepK K Ξ (.app (.ret w) (.sself P)) (.sngl (.ret w) (compile P))
  -- **Added (GDOT-80-R1)**: the elimination keeps the view; a view at `μ(z. T↑)` is a view at `T` (`fwd_mu`)
  | app_unmu {w : View s} : StepK K Ξ (.app (.ret w) .unmu) (.ret w)
  -- bounds
  | app_dn {w : View s} {R : PEv s} {A : Label} :
      StepK K Ξ (.app (.ret w) (.dn R A)) (.dn (.ret w) A (compile R))
  | app_up {w : View s} {R : PEv s} {A : Label} :
      StepK K Ξ (.app (.ret w) (.up R A)) (.up (.ret w) A (compile R))
  | dn_typ {w w' : View s} {A : Label} {c d : Co s} :
      StepK K Ξ (.dn (.ret w) A (.ret (.wrap (.typ A c d) w'))) (.dn (.app (.ret w) c) A (.ret w'))
  | dn_bare {w : View s} {A : Label} {r : Path s} :
      StepK K Ξ (.dn (.ret w) A (.ret (.bare r))) (.ret w)
  | up_typ {w w' : View s} {A : Label} {c d : Co s} :
      StepK K Ξ (.up (.ret w) A (.ret (.wrap (.typ A c d) w'))) (.app (.up (.ret w) A (.ret w')) d)
  /-- The accepted rule, for a subject that is not a suspension at the label `A`. -/
  | up_bare {w : View s} {A : Label} {r : Path s} : (∀ l w₀, w ≠ .inj l A w₀) →
      StepK K Ξ (.up (.ret w) A (.ret (.bare r))) (.ret w)
  /-- **Force** (GDOT-4; anchor at a path since GDOT-13).  The subject is a suspension labelled
  `(l, A)` and the path of the evidence leads to the anchor `l`: the lower coercion of the seal
  **of that anchor** is applied to the payload, once.  The premise is about where the path leads,
  not about its syntax, its root or its label. -/
  | up_force {l : Path s} {A : Label} {w₀ : View s} {r : Path s} {m : MemSeal s} :
      K.steps r l → Ξ l A = some m →
      StepK K Ξ (.up (.ret (.inj l A w₀)) A (.ret (.bare r))) (.app (.ret w₀) m.c)
  /-- **Skip** (GDOT-4; GDOT-13).  The subject is a suspension labelled `(l, A)` and the path of
  the evidence leads to a location `l'` that is not the anchor `l`: another object, possibly
  under the same root, whose member happens to be defined through `l.A`.  No computation. -/
  | up_skip {l : Path s} {A : Label} {w₀ : View s} {r l' : Path s} :
      K.steps r l' → K.loc l' → l' ≠ l →
      StepK K Ξ (.up (.ret (.inj l A w₀)) A (.ret (.bare r))) (.ret (.inj l A w₀))
  -- replacement
  | app_rp {w : View s} {P Q : PEv s} {H : Ty (s,x)} :
      StepK K Ξ (.app (.ret w) (.rp P Q H)) (.rp (.ret w) (compile P))
  | app_rq {w : View s} {P Q : PEv s} {H : Ty (s,x)} :
      StepK K Ξ (.app (.ret w) (.rq P Q H)) (.rq (.ret w) (compile P))
  | rp_ret {w w' : View s} : StepK K Ξ (.rp (.ret w) (.ret w')) (.ret w)
  | rq_ret {w w' : View s} : StepK K Ξ (.rq (.ret w) (.ret w')) (.ret w)
  -- a coercion between recursive types (probe 9): the body, which does not read the self, is
  -- instantiated at the path of the view and run between an unfolding and a folding
  | app_mu {w : View s} {c : Co (s,x)} : CoPDotAnnW.NoSelf c →
      StepK K Ξ (.app (.ret w) (.mu c)) (.fold (.app (.unfold (.ret w)) (c.inst w.path)))
  -- sealed members (GDOT-4)
  /-- The injection at a sealed anchor is suspended.  Nothing is fetched. -/
  | app_dnS {w : View s} {l : Path s} {A : Label} {L : Ty s} :
      StepK K Ξ (.app (.ret w) (.dnS l A L)) (.ret (.inj l A w))
  /-- A sealed claim is fetched: the seal, as a wrapper over the anchor. -/
  | sld {l : Path s} {A : Label} {m : MemSeal s} : Ξ l A = some m →
      StepK K Ξ (.sld l A) (.ret (.wrap (.typ A m.c m.d) (.bare l)))


/-- **The accepted step relation**, over a context: `StepK` at the lookup facts of the context. -/
abbrev Step {s : Sig} (Γ : Ctx s) (Ξ : SealTab s) : St s → St s → Prop := StepK (Lk.ofCtx Γ) Ξ


/-- Zero or more steps. -/
inductive Steps {s : Sig} (Γ : Ctx s) (Ξ : SealTab s) : St s → St s → Prop where
  | refl (e : St s) : Steps Γ Ξ e e
  | step {e e' e'' : St s} : Step Γ Ξ e e' → Steps Γ Ξ e' e'' → Steps Γ Ξ e e''


/-- `Γ ⊨ e : T`. -/
inductive EvTy {s : Sig} (Γ : Ctx s) (Ξ : SealTab s) : St s → Ty s → Prop where
  | ret {w : View s} {T : Ty s} : VwTy Γ Ξ w T → EvTy Γ Ξ (.ret w) T
  | sel {e : St s} {a : Label} {T₀ T : Ty s} :
      EvTy Γ Ξ e (.rcd (.trm a T₀)) → Conv (Joinable Γ) T₀ T → EvTy Γ Ξ (.sel e a) T
  | fldI {p : Path s} {a : Label} {e : St s} {T₀ T : Ty s} :
      EvTy Γ Ξ e T₀ → e.path = p.sel a → Conv (Joinable Γ) (.rcd (.trm a T₀)) T →
      EvTy Γ Ξ (.fldI p a e) T
  | sngl {e f : St s} {q : Path s} {T₀ T : Ty s} :
      EvTy Γ Ξ e (.sngl q) → EvTy Γ Ξ f T₀ → f.path = q → Conv (Joinable Γ) T₀ T →
      EvTy Γ Ξ (.sngl e f) T
  | selS {e f : St s} {q : Path s} {a : Label} {T₀ T : Ty s} :
      EvTy Γ Ξ e (.sngl q) → EvTy Γ Ξ f T₀ → f.path = q.sel a →
      Conv (Joinable Γ) (.sngl (q.sel a)) T → EvTy Γ Ξ (.selS e a f) T
  | fold {e : St s} {T₀ : Ty (s,x)} {T : Ty s} :
      EvTy Γ Ξ e (T₀.substPath e.path) → Conv (Joinable Γ) (.mu T₀) T → EvTy Γ Ξ (.fold e) T
  | unfold {e : St s} {T₀ : Ty (s,x)} {T : Ty s} :
      EvTy Γ Ξ e (.mu T₀) → Conv (Joinable Γ) (T₀.substPath e.path) T → EvTy Γ Ξ (.unfold e) T
  | both {e f : St s} {T₁ T₂ T : Ty s} :
      EvTy Γ Ξ e T₁ → EvTy Γ Ξ f T₂ → f.path = e.path → Conv (Joinable Γ) (.and T₁ T₂) T →
      EvTy Γ Ξ (.both e f) T
  /-- **Added**: singleton reflexivity at the subject of the evidence. -/
  | srefl {e : St s} {T₀ T : Ty s} :
      EvTy Γ Ξ e T₀ → Conv (Joinable Γ) (.sngl e.path) T → EvTy Γ Ξ (.srefl e) T
  | app {e : St s} {c : Co s} {S T : Ty s} :
      EvTy Γ Ξ e S → CTy (Joinable Γ) Γ c S T → EvTy Γ Ξ (.app e c) T
  | dn {e f : St s} {A : Label} {S₀ T₀ T : Ty s} :
      EvTy Γ Ξ e S₀ → EvTy Γ Ξ f (.rcd (.typ A S₀ T₀)) → Conv (Joinable Γ) (.sel f.path A) T →
      EvTy Γ Ξ (.dn e A f) T
  | up {e f : St s} {A : Label} {S₀ T₀ T : Ty s} :
      EvTy Γ Ξ e (.sel f.path A) → EvTy Γ Ξ f (.rcd (.typ A S₀ T₀)) → Conv (Joinable Γ) T₀ T →
      EvTy Γ Ξ (.up e A f) T
  | rp {e f : St s} {q : Path s} {H : Ty (s,x)} {T : Ty s} :
      EvTy Γ Ξ e (H.substPath f.path) → EvTy Γ Ξ f (.sngl q) →
      Conv (Joinable Γ) (H.substPath q) T → EvTy Γ Ξ (.rp e f) T
  | rq {e f : St s} {q : Path s} {H : Ty (s,x)} {T : Ty s} :
      EvTy Γ Ξ e (H.substPath q) → EvTy Γ Ξ f (.sngl q) →
      Conv (Joinable Γ) (H.substPath f.path) T → EvTy Γ Ξ (.rq e f) T
  /-- A sealed claim at an anchor, at the bounds of its seal (GDOT-4; GDOT-13). -/
  | sld {l : Path s} {A : Label} {m : MemSeal s} {T : Ty s} :
      Ξ l A = some m → Conv (Joinable Γ) (.rcd (.typ A m.L m.U)) T → EvTy Γ Ξ (.sld l A) T


end CoPDotEvalW


/-! # From `CoPDotEval.Backed` -/

namespace CoPDotEvalW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW (PEv Co PTy CTy ESub ofPath)

def View.Backed : View s → SealTab s → Prop
  | .bare _, _ => True
  | .wrap k w, Ξ => k.co.Backed Ξ ∧ View.Backed w Ξ
  | .both w₁ w₂, Ξ => View.Backed w₁ Ξ ∧ View.Backed w₂ Ξ
  | .fldI _ _ w, Ξ => View.Backed w Ξ
  | .inj _ _ w, Ξ => View.Backed w Ξ


def St.Backed : St s → SealTab s → Prop
  | .ret w, Ξ => w.Backed Ξ
  | .sel e _, Ξ => St.Backed e Ξ
  | .fldI _ _ e, Ξ => St.Backed e Ξ
  | .sngl e f, Ξ => St.Backed e Ξ ∧ St.Backed f Ξ
  | .selS e _ f, Ξ => St.Backed e Ξ ∧ St.Backed f Ξ
  | .fold e, Ξ => St.Backed e Ξ
  | .unfold e, Ξ => St.Backed e Ξ
  | .both e f, Ξ => St.Backed e Ξ ∧ St.Backed f Ξ
  | .srefl e, Ξ => St.Backed e Ξ
  | .app e c, Ξ => St.Backed e Ξ ∧ c.Backed Ξ
  | .dn e _ f, Ξ => St.Backed e Ξ ∧ St.Backed f Ξ
  | .up e _ f, Ξ => St.Backed e Ξ ∧ St.Backed f Ξ
  | .rp e f, Ξ => St.Backed e Ξ ∧ St.Backed f Ξ
  | .rq e f, Ξ => St.Backed e Ξ ∧ St.Backed f Ξ
  | .sld _ _, _ => True


/-- **The store invariant for seals.** -/
structure SealInv {s : Sig} (Γ : Ctx s) (Ξ : SealTab s) : Prop where
  /-- the anchor is a literal location, the member exists in its opened type, and the two
  coercions are typed against the member's definition -/
  typed : ∀ (l : Path s) (A : Label) (m : MemSeal s), Ξ l A = some m →
      ∃ (R : Ty (s,x)) (V : Ty s), Loc Γ l (.mu R) ∧
        Comp (.typ A V V) (R.substPath l) ∧
        CTy (Joinable Γ) Γ m.c m.L V ∧ CTy (Joinable Γ) Γ m.d V m.U
  /-- the two coercions are backed by the table they are in -/
  backed : ∀ (l : Path s) (A : Label) (m : MemSeal s), Ξ l A = some m →
      m.c.Backed Ξ ∧ m.d.Backed Ξ


end CoPDotEvalW


/-! # From `CoPDotEval.Measure` -/

namespace CoPDotEvalW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW (PEv Co PTy CTy ESub ofPath)

/-- The level of a variable: the number of binders below it. -/
def lvl : {s : Sig} → {k : Kind} → BVar s k → Nat
  | _, _, .here (s := s) => s.length
  | _, _, .there y => lvl y


mutual
def evCh (φ : Nat → Nat) : PEv s → Nat
  | .var _ => 0
  | .sel P _ => evCh φ P
  | .fldI _ _ Q => evCh φ Q
  | .sngl P Q => evCh φ P + evCh φ Q
  | .selS P _ Q => evCh φ P + evCh φ Q
  | .fold _ P => evCh φ P
  | .unfold P => evCh φ P
  | .both P Q => evCh φ P + evCh φ Q
  | .srefl P => evCh φ P
  | .cast P c => evCh φ P + coCh φ c
  | .sld p _ _ _ => φ (lvl p.root)
def coCh (φ : Nat → Nat) : Co s → Nat
  | .id => 0
  | .top => 0
  | .bot => 0
  | .seq c d => coCh φ c + coCh φ d
  | .p1 => 0
  | .p2 => 0
  | .pair c d => coCh φ c + coCh φ d
  | .fld _ c => coCh φ c
  | .typ _ c d => coCh φ c + coCh φ d
  | .all c d => coCh φ c + coCh φ d
  | .dn R _ => evCh φ R
  | .up R _ => evCh φ R + φ (lvl R.path.root)
  | .rp P _ _ => evCh φ P
  | .rq P _ _ => evCh φ P
  | .inl => 0
  | .inr => 0
  | .unmu => 0  -- **Added (GDOT-80-R1)**
  | .case c d => coCh φ c + coCh φ d
  | .sself P => evCh φ P
  | .mu c => coCh φ c
  | .dnS _ _ _ => 0
end

def View.ch (φ : Nat → Nat) : View s → Nat
  | .bare _ => 0
  | .wrap k w => coCh φ k.co + View.ch φ w
  | .both w₁ w₂ => View.ch φ w₁ + View.ch φ w₂
  | .fldI _ _ w => View.ch φ w
  | .inj _ _ w => View.ch φ w


def St.ch (φ : Nat → Nat) : St s → Nat
  | .ret w => w.ch φ
  | .sel e _ => St.ch φ e
  | .fldI _ _ e => St.ch φ e
  | .sngl e f => St.ch φ e + St.ch φ f
  | .selS e _ f => St.ch φ e + St.ch φ f
  | .fold e => St.ch φ e
  | .unfold e => St.ch φ e
  | .both e f => St.ch φ e + St.ch φ f
  | .srefl e => St.ch φ e
  | .app e c => St.ch φ e + coCh φ c
  | .dn e _ f => St.ch φ e + St.ch φ f
  | .up e _ f => St.ch φ e + St.ch φ f + φ (lvl f.path.root)
  | .rp e f => St.ch φ e + St.ch φ f
  | .rq e f => St.ch φ e + St.ch φ f
  | .sld p _ => φ (lvl p.root)


/-- An alias step from a location leads to a path whose root is not newer. -/
def Local (Γ : Ctx s) : Prop :=
  ∀ (l : Path s) (T : Ty (s,x)) (a : Label) (q : Path s),
    Loc Γ l (.mu T) → Comp (.trm a (.sngl q)) (T.substPath l) → lvl q.root ≤ lvl l.root


/-- `φ` is monotone in the level and pays, at every sealed member, for the two coercions of the
seal: their accepted size and their charge. -/
structure Potential (Ξ : SealTab s) (φ : Nat → Nat) : Prop where
  mono : ∀ {a b : Nat}, a ≤ b → φ a ≤ φ b
  pays : ∀ (l : Path s) (A : Label) (m : MemSeal s), Ξ l A = some m →
      coSize m.c + coSize m.d + coCh φ m.c + coCh φ m.d + 2 ≤ φ (lvl l.root)


end CoPDotEvalW


/-! # From `CoPDotEval.Normal` -/

namespace CoPDotEvalW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW (PEv Co PTy CTy)

/-- The store hypotheses of evaluation. -/
structure Sealed {s : Sig} (Γ : Ctx s) (Ξ : SealTab s) : Prop where
  wf : WF Γ
  inv : SealInv Γ Ξ
  pot : ∃ φ : Nat → Nat, Potential Ξ φ


section

variable {s : Sig} {Γ : Ctx s} {Ξ : SealTab s}

end


end CoPDotEvalW


/-! # From `CoPDotStore.Corollaries` -/

namespace CoPDotStoreW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW

section OfId


variable {s : Sig} {J J' : PRel s} {Γ Γ' : Ctx s}

end OfId


section Mono


variable {s : Sig} {J J' : PRel s} {Γ : Ctx s}

end Mono


/-- The newest variable under the cast `c`, weakened.  The identity on paths. -/
def ESub.narrow {s : Sig} (c : Co s) : ESub (s,x) (s,x) where
  var := fun
    | .here => .cast (.var .here) c.weaken
    | .there y => .var (.there y)


/-- The newest variable replaced by evidence for itself; the other variables are kept. -/
def ESub.repl {s : Sig} (Q : PEv (s,x)) : ESub (s,x) (s,x) where
  var := fun
    | .here => Q
    | .there y => .var (.there y)


/-- The self goes to `unfold (var x)`, every other variable to itself. -/
def ESub.openRoot {s : Sig} : ESub (s,x) (s,x) where
  var := fun
    | .here => .unfold (.var .here)
    | .there y => .var (.there y)


end CoPDotStoreW


/-! # From `SealPaths.Rank` -/

namespace SealPathsW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW (PEv Co PTy CTy ESub)

open CoPDotEvalW

mutual
def evBelow (n : Nat) : PEv s → Prop
  | .var _ => True
  | .sel P _ => evBelow n P
  | .fldI _ _ Q => evBelow n Q
  | .sngl P Q => evBelow n P ∧ evBelow n Q
  | .selS P _ Q => evBelow n P ∧ evBelow n Q
  | .fold _ P => evBelow n P
  | .unfold P => evBelow n P
  | .both P Q => evBelow n P ∧ evBelow n Q
  | .srefl P => evBelow n P
  | .cast P c => evBelow n P ∧ coBelow n c
  | .sld p _ _ _ => lvl p.root < n
def coBelow (n : Nat) : Co s → Prop
  | .id => True
  | .top => True
  | .bot => True
  | .seq c d => coBelow n c ∧ coBelow n d
  | .p1 => True
  | .p2 => True
  | .pair c d => coBelow n c ∧ coBelow n d
  | .fld _ c => coBelow n c
  | .typ _ c d => coBelow n c ∧ coBelow n d
  | .all _ _ => False
  | .dn R _ => evBelow n R
  | .up R _ => lvl R.path.root < n ∧ evBelow n R
  | .rp P Q _ => evBelow n P ∧ evBelow n Q
  | .rq P Q _ => evBelow n P ∧ evBelow n Q
  | .inl => True
  | .inr => True
  | .unmu => True  -- **Added (GDOT-80-R1)**: it fetches nothing
  | .case c d => coBelow n c ∧ coBelow n d
  | .sself P => evBelow n P
  | .mu _ => False
  | .dnS _ _ _ => True
end

end SealPathsW


/-! # From `SealPaths.Alloc` -/

namespace SealPathsW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW (PEv Co PTy CTy ESub)

open CoPDotEvalW

open CoPDotStoreW (ESub.openRoot)

/-- The table of the extended store (GDOT-13: anchors at paths).  At a path rooted at the new
variable, the seals `N`; at a weakened path, the old seal, weakened.  `N` is read only at paths
rooted at the new variable. -/
def consTab (Ξ : SealTab s) (N : Path (s,x) → Label → Option (MemSeal (s,x))) : SealTab (s,x) :=
  fun l A =>
    match strengthen l with
    | none => N l A
    | some l₀ => (Ξ l₀ A).map fun m => m.rename Rename.succ


end SealPathsW


/-! # From `CoPDotStore.Store` -/

namespace CoPDotStoreW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs Store)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW

open CoPDotEvalW (Shape DShape LocHead LocTy WF SubInt Comp Loc LStep LSteps Joinable)

/-- Stores of annotated values, newest binding last. -/
inductive AStore : Sig → Type where
  | nil : AStore []
  | cons : AStore s → AVal s → AStore (s,x)


/-- The value of a root variable, in the scope of the whole store. -/
def AStore.get : AStore s → BVar s .var → AVal s
  | .cons _ v, .here => v.rename Rename.succ
  | .cons σ _, .there y => (σ.get y).rename Rename.succ


/-- The source store. -/
def AStore.erase : AStore s → Store s
  | .nil => .nil
  | .cons σ v => .cons σ.erase v.erase


end CoPDotStoreW


/-! # From `SealStore.Tables` -/

namespace CoPDotAnnW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotEvalW (SealTab MemSeal)

open CoPDotStoreW (ESub.openRoot)

/-- The table entry of a seal: its bounds, and its two coercions opened at the root. -/
def ASeal.mem (e : ASeal (s,x)) : MemSeal (s,x) :=
  ⟨e.L, e.U, e.c.esubst ESub.openRoot, e.d.esubst ESub.openRoot⟩


end CoPDotAnnW


namespace SealStoreW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW

open CoPDotEvalW

open CoPDotStoreW (ESub.openRoot ESub.narrow)

open SealPathsW

end SealStoreW


/-! # From `LocSeals.Finite` -/

namespace LocSealsW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW (PEv Co PTy CTy ESub)

open CoPDotEvalW

open SealPathsW

/-- An entry of a finite table: an anchor, a label, a seal. -/
structure Entry (s : Sig) where
  l : Path s
  A : Label
  m : MemSeal s


/-- The table of a list of entries: the first entry at the key. -/
def listTab : List (Entry s) → Path s → Label → Option (MemSeal s)
  | [], _, _ => none
  | e :: es, l, A => if e.l = l ∧ e.A = A then some e.m else listTab es l A


end LocSealsW


/-! # From `NestedStore.Meta` -/

namespace NestedStoreW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW

open CoPDotEvalW

open CoPDotStoreW (ADefs.get?)

open SealPathsW

open SealStoreW

open LocSealsW

/-- Path instantiation of a seal: its self is replaced by the path `p`. -/
def instSeal (e : ASeal (s,x)) (p : Path s) : ASeal s := e.esubst (ESub.one (ofPath p))


/-- The path `p.b₁.….b_k`. -/
def selPath (p : Path s) : List Label → Path s
  | [] => p
  | b :: fs => selPath (p.sel b) fs


mutual
/-- **Flattening.**  The seals of the tree, each with the fields that lead to its literal, in the
scope of the root self. -/
def Meta.flat : Meta s → List (List Label × ASeal (s,x))
  | .node ss kids => ss.map (fun e => ([], e)) ++ Metas.flatWith (.var .here) kids
/-- The flattened seals of the nested literals of a literal whose self is at the path `p`. -/
def Metas.flatWith (p : Path t) : Metas t → List (List Label × ASeal t)
  | .nil => []
  | .cons ks b M =>
      Metas.flatWith p ks
        ++ (Meta.flat M).map (fun f => (b :: f.1, instSeal f.2 (p.sel b)))
end

/-- Only the variable of level `n` occurs as evidence. -/
def OnlyRoot (n : Nat) (c : Co s) : Prop := ∀ y : BVar s .var, lvl y ≠ n → c.Avoids y


/-- **Coherence on full keys**: two entries with the same fields and the same label are equal.
An entry may be repeated; conflicting entries at one key are excluded. -/
def KeyCoh (L : List (List Label × ASeal t)) : Prop :=
  ∀ f g, f ∈ L → g ∈ L → f.1 = g.1 → f.2.A = g.2.A → f.2 = g.2


mutual
/-- **The context-free conditions on the metadata of a literal** with definitions `ds`.  `n` is
the length of the old scope. -/
inductive MetaOk (n : Nat) : {s : Sig} → ADefs (s,x) → Meta s → Prop where
  | node {s : Sig} {ds : ADefs (s,x)} {ss : List (ASeal (s,x))} {kids : Metas (s,x)} :
      (∀ e, e ∈ ss → ADefs.get? ds e.A = some (.typ e.A e.V)) →
      (∀ e, e ∈ ss → coBelow n e.c ∧ coBelow n e.d) →
      (∀ e, e ∈ ss → OnlyRoot n e.c ∧ OnlyRoot n e.d) →
      KeyCoh (Meta.flat (.node ss kids)) →
      MetasOk n ds kids →
      MetaOk n ds (.node ss kids)
/-- The same for the nested literals: each is at a field that `ds` gives a literal. -/
inductive MetasOk (n : Nat) : {t : Sig} → ADefs t → Metas t → Prop where
  | nil {t : Sig} {ds : ADefs t} : MetasOk n ds .nil
  | cons {t : Sig} {ds : ADefs t} {ks : Metas t} {b : Label} {M : Meta t} {T' : Ty (t,x)}
      {ds' : ADefs (t,x)} {P : PEv t} :
      MetasOk n ds ks → ADefs.get? ds b = some (.new b T' ds' P) → MetaOk n ds' M →
      MetasOk n ds (.cons ks b M)
end

end NestedStoreW


/-! # From `NestedStore.Collect` -/

namespace NestedStoreW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW

open CoPDotEvalW

open SealPathsW

open SealStoreW

open LocSealsW

/-- The table entry of a flattened seal: at the path of its literal from the root variable, the
seal opened at the root. -/
def entryOf (f : List Label × ASeal (s,x)) : Entry (s,x) :=
  ⟨selPath (.var .here) f.1, f.2.A, f.2.mem⟩


/-- The entries of a flattened list. -/
def entries (L : List (List Label × ASeal (s,x))) : List (Entry (s,x)) := L.map entryOf


/-- **The collected table** of a flattened list. -/
def flatTab (L : List (List Label × ASeal (s,x))) : Path (s,x) → Label → Option (MemSeal (s,x)) :=
  listTab (entries L)


mutual
/-- **Backing of metadata**, over the table `Ξ` of the enclosing scope. -/
inductive MetaBacked : {s : Sig} → SealTab s → Meta s → Prop where
  | node {s : Sig} {Ξ : SealTab s} {ss : List (ASeal (s,x))} {kids : Metas (s,x)} :
      (∀ e, e ∈ ss →
        e.c.Backed (consTab Ξ (flatTab (Meta.flat (.node ss kids)))) ∧
        e.d.Backed (consTab Ξ (flatTab (Meta.flat (.node ss kids))))) →
      MetasBacked (consTab Ξ (flatTab (Meta.flat (.node ss kids)))) kids →
      MetaBacked Ξ (.node ss kids)
inductive MetasBacked : {t : Sig} → SealTab t → Metas t → Prop where
  | nil {t : Sig} {Ξ : SealTab t} : MetasBacked Ξ .nil
  | cons {t : Sig} {Ξ : SealTab t} {ks : Metas t} {b : Label} {M : Meta t} :
      MetasBacked Ξ ks → MetaBacked Ξ M → MetasBacked Ξ (.cons ks b M)
end

end NestedStoreW


/-! # From `SealStore.Static` -/

namespace SealStoreW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotEvalW (SealTab MemSeal)

open CoPDotAnnW

open NestedStoreW (flatTab)

/-- **The table a `let` gives its bound variable**, keyed by a full path: the collected table of
the literal tree when the initializer is a sealed literal, no entry otherwise. -/
def bound : ATm s → Path (s,x) → Label → Option (MemSeal (s,x))
  | .valS _ _ M _ => flatTab M.flat
  | .path _ _ => fun _ _ => none
  | .val _ _ => fun _ _ => none
  | .app _ _ _ _ => fun _ _ => none
  | .lett _ _ => fun _ _ => none
  | .cast _ _ => fun _ _ => none


end SealStoreW


namespace CoPDotAnnW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotEvalW (SealTab MemSeal)

open SealPathsW (consTab)

open SealStoreW (bound)

open NestedStoreW (flatTab MetaOk MetaBacked)

mutual
/-- Backing of a term. -/
def ATm.Backed : ATm s → SealTab s → Prop
  | .path _ P, Ξ => P.Backed Ξ
  | .val v c, Ξ => AVal.Backed v Ξ ∧ c.Backed Ξ
  | .app _ P _ Q, Ξ => P.Backed Ξ ∧ Q.Backed Ξ
  -- the bound variable has the collected table of a sealed literal, no entry otherwise
  | .lett t u, Ξ => ATm.Backed t Ξ ∧ ATm.Backed u (consTab Ξ (bound t))
  | .cast t c, Ξ => ATm.Backed t Ξ ∧ c.Backed Ξ
  -- a sealed literal: its definitions see the collected table of its tree at the self; its
  -- metadata satisfy the context-free conditions and are backed
  -- GDOT-20: the certificate is backed by the same table as the definitions
  | .valS _ ds M Q, Ξ =>
      ADefs.Backed ds (consTab Ξ (flatTab M.flat)) ∧ MetaOk s.length ds M ∧ MetaBacked Ξ M ∧
      Q.Backed (consTab Ξ (flatTab M.flat))
/-- Backing of a value.  The self of an unsealed literal and the parameter of a function have no
seal. -/
def AVal.Backed : AVal s → SealTab s → Prop
  | .new _ ds, Ξ => ADefs.Backed ds Ξ.lift
  | .lam _ t, Ξ => ATm.Backed t Ξ.lift
/-- Backing of a definition.  A method body is under its parameter; a nested literal is under its
own self, which has no seal. -/
def ADef.Backed : ADef s → SealTab s → Prop
  | .typ _ _, _ => True
  | .path _ _ Q, Ξ => Q.Backed Ξ
  | .lam _ _ t c, Ξ => ATm.Backed t Ξ.lift ∧ c.Backed Ξ
  | .new _ _ ds P, Ξ => ADefs.Backed ds Ξ.lift ∧ P.Backed Ξ
def ADefs.Backed : ADefs s → SealTab s → Prop
  | .nil, _ => True
  | .cons ds d, Ξ => ADefs.Backed ds Ξ ∧ ADef.Backed d Ξ
end

end CoPDotAnnW


namespace SealStoreW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW

open CoPDotEvalW

open CoPDotStoreW (ESub.openRoot ESub.narrow)

open SealPathsW

open NestedStoreW

/-- **A term is admissible** over a relation, a context and a seal table: it is typed and backed.
Neither alone is the judgment. -/
def Adm (J : PRel s) (Γ : Ctx s) (Ξ : SealTab s) (t : ATm s) (T : Ty s) : Prop :=
  TTy J Γ t T ∧ t.Backed Ξ


end SealStoreW


/-! # From `CoPDotStore.Open` -/

namespace CoPDotStoreW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs Store)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW

open CoPDotEvalW (Shape DShape LocHead LocTy WF SubInt Comp Loc LStep LSteps Joinable decLabel)

/-- `LitAt σ l T ds W`: the literal at `l`, with its self image. -/
inductive LitAt {s : Sig} (σ : AStore s) : Path s → Ty (s,x) → ADefs (s,x) → PEv s → Prop where
  /-- A root literal.  Its self opens with `unfold (var y)`. -/
  | root {y : BVar s .var} {T : Ty (s,x)} {ds : ADefs (s,x)} :
      σ.get y = .new T ds → LitAt σ (.var y) T ds (.unfold (.var y))
  /-- A nested literal, read from the opened definitions of the enclosing one. -/
  | nested {l : Path s} {T : Ty (s,x)} {ds : ADefs (s,x)} {W : PEv s} {b : Label}
      {T' : Ty (s,x)} {ds' : ADefs (s,x)} {P' : PEv s} :
      LitAt σ l T ds W → ADefs.get? (ds.esubst (ESub.one W)) b = some (.new b T' ds' P') →
      LitAt σ (l.sel b) T' ds' P'


/-- `LamAt σ l S t oc`: the lambda at `l`, with the stored coercion of a lambda field. -/
inductive LamAt {s : Sig} (σ : AStore s) : Path s → Ty s → ATm (s,x) → Option (Co s) → Prop where
  | root {y : BVar s .var} {S : Ty s} {t : ATm (s,x)} :
      σ.get y = .lam S t → LamAt σ (.var y) S t none
  | field {l : Path s} {T : Ty (s,x)} {ds : ADefs (s,x)} {W : PEv s} {b : Label} {S : Ty s}
      {t : ATm (s,x)} {c : Co s} :
      LitAt σ l T ds W → ADefs.get? (ds.esubst (ESub.one W)) b = some (.lam b S t c) →
      LamAt σ (l.sel b) S t (some c)


end CoPDotStoreW


/-! # From `NestedStore.Store` -/

namespace NestedStoreW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW

open CoPDotEvalW

open CoPDotStoreW (AStore LitAt LamAt ADefs.get? ESub.openRoot ESub.narrow ESub.repl)

open SealPathsW

open SealStoreW

open LocSealsW

/-- Stores of annotated values with the seal metadata of their literal trees, newest last. -/
inductive NStore : Sig → Type where
  | nil : NStore []
  | cons : NStore s → AVal s → Meta s → NStore (s,x)


/-- The store of the accepted development: the metadata are forgotten. -/
def NStore.plain : NStore s → AStore s
  | .nil => .nil
  | .cons σ v _ => .cons σ.plain v


/-- **The seal table of a store, collected from the metadata of its entries.** -/
def NStore.seals : NStore s → SealTab s
  | .nil => SealTab.empty
  | .cons σ _ M => consTab σ.seals (flatTab M.flat)


/-- **The static conditions of an entry**, over the context and the table of the store before
it. -/
def EntryOk (Γ : Ctx s) (Ξ : SealTab s) : AVal s → Meta s → Prop
  | .new T ds, M =>
      MetaTy (Joinable Γ) Γ T ds M ∧ MetaOk s.length ds M ∧ MetaBacked Ξ M ∧
        ds.Backed (consTab Ξ (flatTab M.flat))
  | .lam _ t, M => M = Meta.empty ∧ t.Backed Ξ.lift


/-- `σ : Γ`, admissibly. -/
inductive NStoreTy : {s : Sig} → NStore s → Ctx s → Prop where
  | nil : NStoreTy .nil .nil
  | cons {s : Sig} {σ : NStore s} {Γ : Ctx s} {v : AVal s} {V : Ty s} {M : Meta s} :
      NStoreTy σ Γ → VTy (Joinable Γ) Γ v V → EntryOk Γ σ.seals v M →
      NStoreTy (σ.cons v M) (Γ.cons V)


section

variable {σ : NStore s} {Γ : Ctx s}

end


end NestedStoreW


/-! # From `CoPDotMach.Raw` -/

namespace CoPDotMachW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW

open CoPDotEvalW

open CoPDotStoreW (AStore LitAt LamAt)

/-- `σ; Γ ⊨° w : T`, typing of a view read in the raw phase. -/
inductive VwTyR {s : Sig} (σ : AStore s) (Γ : Ctx s) (Ξ : SealTab s) : View s → Ty s → Prop where
  /-- V-Raw: the lambda field that the subject reaches, at the lambda's own type. -/
  | raw {p l : Path s} {S : Ty s} {t : ATm (s,x)} {c : Co s} {T₀ : Ty (s,x)} {T : Ty s} :
      LSteps Γ p l → LamAt σ l S t (some c) → VTy (Joinable Γ) Γ (.lam S t) (.all S T₀) →
      ResStar Γ p T (.all S T₀) → VwTyR σ Γ Ξ (.bare p) T
  /-- V-Top, for a raw-**typed** view (GDOT-6). -/
  | top {w : View s} {S T : Ty s} : VwTyR σ Γ Ξ w S → ResStar Γ w.path T .top → VwTyR σ Γ Ξ w T
  /-- V-Wrap. -/
  | wrap {k : Wrap s} {w : View s} {S N T : Ty s} :
      VwTyR σ Γ Ξ w S → CTy (Joinable Γ) Γ k.co S N → ResStar Γ w.path T N →
      VwTyR σ Γ Ξ (.wrap k w) T
  /-- V-Inj (GDOT-6; GDOT-15): a raw view injected into `l.A` and suspended, for an anchor `l` at
  any path.  The payload is raw-typed at the claimed lower bound of the seal of `(l, A)`. -/
  | inj {l : Path s} {A : Label} {w : View s} {m : MemSeal s} {T : Ty s} :
      Ξ l A = some m → VwTyR σ Γ Ξ w m.L → ResStar Γ w.path T (.sel l A) →
      VwTyR σ Γ Ξ (.inj l A w) T


/-- `σ; Γ ⊨° e : T`, typing of a state whose subject position is raw. -/
inductive EvTyR {s : Sig} (σ : AStore s) (Γ : Ctx s) (Ξ : SealTab s) : St s → Ty s → Prop where
  | ret {w : View s} {T : Ty s} : VwTyR σ Γ Ξ w T → EvTyR σ Γ Ξ (.ret w) T
  | app {e : St s} {c : Co s} {S T : Ty s} :
      EvTyR σ Γ Ξ e S → CTy (Joinable Γ) Γ c S T → EvTyR σ Γ Ξ (.app e c) T
  | dn {e f : St s} {A : Label} {S₀ T₀ T : Ty s} :
      EvTyR σ Γ Ξ e S₀ → EvTy Γ Ξ f (.rcd (.typ A S₀ T₀)) → Conv (Joinable Γ) (.sel f.path A) T →
      EvTyR σ Γ Ξ (.dn e A f) T
  | up {e f : St s} {A : Label} {S₀ T₀ T : Ty s} :
      EvTyR σ Γ Ξ e (.sel f.path A) → EvTy Γ Ξ f (.rcd (.typ A S₀ T₀)) → Conv (Joinable Γ) T₀ T →
      EvTyR σ Γ Ξ (.up e A f) T
  | rp {e f : St s} {q : Path s} {H : Ty (s,x)} {T : Ty s} :
      EvTyR σ Γ Ξ e (H.substPath f.path) → EvTy Γ Ξ f (.sngl q) →
      Conv (Joinable Γ) (H.substPath q) T → EvTyR σ Γ Ξ (.rp e f) T
  | rq {e f : St s} {q : Path s} {H : Ty (s,x)} {T : Ty s} :
      EvTyR σ Γ Ξ e (H.substPath q) → EvTy Γ Ξ f (.sngl q) →
      Conv (Joinable Γ) (H.substPath f.path) T → EvTyR σ Γ Ξ (.rq e f) T
  /-- Folding a raw subject (probe 9).  The step for `mu` runs its body between an unfolding and
  a folding of the subject, so the raw phase needs both formers.  The rules are those of ordinary
  state typing with the subject position raw. -/
  | fold {e : St s} {T₀ : Ty (s,x)} {T : Ty s} :
      EvTyR σ Γ Ξ e (T₀.substPath e.path) → Conv (Joinable Γ) (.mu T₀) T → EvTyR σ Γ Ξ (.fold e) T
  /-- Unfolding a raw subject (probe 9). -/
  | unfold {e : St s} {T₀ : Ty (s,x)} {T : Ty s} :
      EvTyR σ Γ Ξ e (.mu T₀) → Conv (Joinable Γ) (T₀.substPath e.path) T →
      EvTyR σ Γ Ξ (.unfold e) T


section


variable {s : Sig} {σ : AStore s} {Γ : Ctx s} {Ξ : SealTab s}

end


end CoPDotMachW


/-! # From `CoPDotMach.Runtime` -/

namespace CoPDotMachW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Lookups)

open CoPDotAnnW

open CoPDotEvalW

open CoPDotStoreW (AStore)

open SealStoreW

open NestedStoreW

/-- The lookup facts of a concrete store, by the source's lookup in its erasure. -/
def _root_.CoPDotEvalW.Lk.ofStore (σ : AStore s) : Lk s where
  steps := fun p q => Lookups σ.erase (.defp p) (.defp q)
  loc := fun l => ∃ v', PDotU.LStep σ.erase (.defp l) (.defv v')


/-- **The runtime evidence step** of a sealed store: lookup facts and seals are read from the
store. -/
abbrev SStep (σ : NStore s) : St s → St s → Prop := StepK (Lk.ofStore σ.plain) σ.seals


end CoPDotMachW


/-! # From `CoPDotMach.Machine` -/

namespace CoPDotMachW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Lookups)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW

open CoPDotEvalW

open CoPDotStoreW (AStore LitAt LamAt ESub.narrow ESub.repl)

open SealPathsW

open SealStoreW

open NestedStoreW

/-- Frames. -/
inductive Frame : Sig → Type where
  | lett : ATm (s,x) → Frame s
  | co : Co s → Frame s


def Frame.rename : Frame s₁ → Rename s₁ s₂ → Frame s₂
  | .lett u, ρ => .lett (u.rename ρ.lift)
  | .co c, ρ => .co (c.rename ρ)


/-- A continuation, weakened past a new store variable. -/
def weakenK (K : List (Frame s)) : List (Frame (s,x)) := K.map (·.rename Rename.succ)


/-- The running component. -/
inductive Run : Sig → Type where
  | tm : ATm s → Run s
  | app : Path s → St s → Path s → PEv s → Run s
  | appR : Path s → St s → Path s → PEv s → Run s


/-- Configurations over the scope `s`, with a store that carries seal metadata. -/
structure Cfg (s : Sig) where
  σ : NStore s
  K : List (Frame s)
  r : Run s


/-- A term that is not a sealed literal. -/
def Unsealed : ATm s → Prop
  | .valS _ _ _ _ => False
  | .path _ _ => True
  | .val _ _ => True
  | .app _ _ _ _ => True
  | .lett _ _ => True
  | .cast _ _ => True


/-- Administrative steps. -/
inductive AStep {s : Sig} : Cfg s → Cfg s → Prop where
  /-- A `let` of a term that is not a sealed literal is focused.  Its frame gives the binder no
  seal. -/
  | lett {σ : NStore s} {K : List (Frame s)} {t : ATm s} {u : ATm (s,x)} :
      Unsealed t → AStep ⟨σ, K, .tm (.lett t u)⟩ ⟨σ, .lett u :: K, .tm t⟩
  | cast {σ : NStore s} {K : List (Frame s)} {t : ATm s} {c : Co s} :
      AStep ⟨σ, K, .tm (.cast t c)⟩ ⟨σ, .co c :: K, .tm t⟩
  | coPath {σ : NStore s} {K : List (Frame s)} {c : Co s} {p : Path s} {P : PEv s} :
      AStep ⟨σ, .co c :: K, .tm (.path p P)⟩ ⟨σ, K, .tm (.path p (.cast P c))⟩
  | coVal {σ : NStore s} {K : List (Frame s)} {d : Co s} {v : AVal s} {c : Co s} :
      AStep ⟨σ, .co d :: K, .tm (.val v c)⟩ ⟨σ, K, .tm (.val v (.seq c d))⟩
  /-- A pending coercion is composed into the certificate of a sealed literal: the allocation
  variable under `Q`, then under the weakened coercion.  The metadata of the whole literal tree
  stay with the literal.  (GDOT-20: it was composed with the coercion of the literal.) -/
  | coValS {σ : NStore s} {K : List (Frame s)} {d : Co s} {T : Ty (s,x)} {ds : ADefs (s,x)}
      {M : Meta s} {Q : PEv (s,x)} :
      AStep ⟨σ, .co d :: K, .tm (.valS T ds M Q)⟩ ⟨σ, K, .tm (.valS T ds M (.cast Q d.weaken))⟩
  | focus {σ : NStore s} {K : List (Frame s)} {p q : Path s} {P Q : PEv s} :
      AStep ⟨σ, K, .tm (.app p P q Q)⟩ ⟨σ, K, .app p (compile P) q Q⟩
  /-- One **runtime** evidence step of the head, ordinary phase. -/
  | ev {σ : NStore s} {K : List (Frame s)} {p q : Path s} {e e' : St s} {Q : PEv s} :
      SStep σ e e' → AStep ⟨σ, K, .app p e q Q⟩ ⟨σ, K, .app p e' q Q⟩
  /-- One runtime evidence step of the head, raw phase. -/
  | evR {σ : NStore s} {K : List (Frame s)} {p q : Path s} {e e' : St s} {Q : PEv s} :
      SStep σ e e' → AStep ⟨σ, K, .appR p e q Q⟩ ⟨σ, K, .appR p e' q Q⟩
  | peel {σ : NStore s} {K : List (Frame s)} {p q : Path s} {c : Co s} {d : Co (s,x)}
      {w : View s} {Q : PEv s} :
      AStep ⟨σ, K, .app p (.ret (.wrap (.all c d) w)) q Q⟩
        ⟨σ, .co (d.esubst (ESub.one Q)) :: K, .app p (.ret w) q (.cast Q c)⟩
  | peelR {σ : NStore s} {K : List (Frame s)} {p q : Path s} {c : Co s} {d : Co (s,x)}
      {w : View s} {Q : PEv s} :
      AStep ⟨σ, K, .appR p (.ret (.wrap (.all c d) w)) q Q⟩
        ⟨σ, .co (d.esubst (ESub.one Q)) :: K, .appR p (.ret w) q (.cast Q c)⟩
  | opn {σ : NStore s} {K : List (Frame s)} {p p' q l : Path s} {Q : PEv s} {S : Ty s}
      {t : ATm (s,x)} {c : Co s} :
      Lookups σ.plain.erase (.defp p) (.defp l) → LamAt σ.plain l S t (some c) →
      AStep ⟨σ, K, .app p (.ret (.bare p')) q Q⟩ ⟨σ, K, .appR p (.app (.ret (.bare p')) c) q Q⟩


/-- Real steps, with the renaming of the store. -/
inductive RStep : {s s' : Sig} → Cfg s → Cfg s' → Rename s s' → Prop where
  /-- Allocation of an unsealed value.  Its entry has empty metadata. -/
  | letVal {s : Sig} {σ : NStore s} {K : List (Frame s)} {u : ATm (s,x)} {v : AVal s}
      {c : Co s} :
      RStep ⟨σ, .lett u :: K, .tm (.val v c)⟩
        ⟨σ.cons v Meta.empty, weakenK K, .tm (u.esubst (ESub.narrow c))⟩ Rename.succ
  /-- **Allocation of a sealed literal that arrives at a frame.**  The store entry is the literal
  with the metadata the term carried, of its whole tree; the frame's body gets no claim.
  (GDOT-20: the body gets the certificate of the literal for its variable; the certificate is
  not stored.) -/
  | letValS {s : Sig} {σ : NStore s} {K : List (Frame s)} {u : ATm (s,x)} {T : Ty (s,x)}
      {ds : ADefs (s,x)} {M : Meta s} {Q : PEv (s,x)} :
      RStep ⟨σ, .lett u :: K, .tm (.valS T ds M Q)⟩
        ⟨σ.cons (.new T ds) M, weakenK K, .tm (u.esubst (ESub.repl Q))⟩ Rename.succ
  /-- **Allocation by a direct `let` of a sealed literal.**  The body was checked with the
  collected table of the literal tree at the variable and at the paths of its nested literals. -/
  | letS {s : Sig} {σ : NStore s} {K : List (Frame s)} {u : ATm (s,x)} {T : Ty (s,x)}
      {ds : ADefs (s,x)} {M : Meta s} {Q : PEv (s,x)} :
      RStep ⟨σ, K, .tm (.lett (.valS T ds M Q) u)⟩
        ⟨σ.cons (.new T ds) M, weakenK K, .tm (u.esubst (ESub.repl Q))⟩ Rename.succ
  | letPath {s : Sig} {σ : NStore s} {K : List (Frame s)} {u : ATm (s,x)} {p : Path s}
      {P : PEv s} :
      RStep ⟨σ, .lett u :: K, .tm (.path p P)⟩ ⟨σ, K, .tm (u.esubst (ESub.one P))⟩ Rename.id
  | app {s : Sig} {σ : NStore s} {K : List (Frame s)} {p p' q l : Path s} {Q : PEv s}
      {S : Ty s} {t : ATm (s,x)} :
      Lookups σ.plain.erase (.defp p) (.defp l) → LamAt σ.plain l S t none →
      RStep ⟨σ, K, .app p (.ret (.bare p')) q Q⟩ ⟨σ, K, .tm (t.esubst (ESub.one Q))⟩ Rename.id
  | appFld {s : Sig} {σ : NStore s} {K : List (Frame s)} {p p' q l : Path s} {Q : PEv s}
      {S : Ty s} {t : ATm (s,x)} {c : Co s} :
      Lookups σ.plain.erase (.defp p) (.defp l) → LamAt σ.plain l S t (some c) →
      RStep ⟨σ, K, .appR p (.ret (.bare p')) q Q⟩ ⟨σ, K, .tm (t.esubst (ESub.one Q))⟩ Rename.id


/-- Machine steps. -/
inductive MStep : {s s' : Sig} → Cfg s → Cfg s' → Rename s s' → Prop where
  | adm {s : Sig} {c c' : Cfg s} : AStep c c' → MStep c c' Rename.id
  | real {s s' : Sig} {c : Cfg s} {c' : Cfg s'} {ρ : Rename s s'} : RStep c c' ρ → MStep c c' ρ


/-- Final configurations: a path, a value or a sealed literal, with nothing left to do. -/
inductive Final {s : Sig} : Cfg s → Prop where
  | path {σ : NStore s} {p : Path s} {P : PEv s} : Final ⟨σ, [], .tm (.path p P)⟩
  | val {σ : NStore s} {v : AVal s} {c : Co s} : Final ⟨σ, [], .tm (.val v c)⟩
  | valS {σ : NStore s} {T : Ty (s,x)} {ds : ADefs (s,x)} {M : Meta s} {Q : PEv (s,x)} :
      Final ⟨σ, [], .tm (.valS T ds M Q)⟩


/-- Zero or more machine steps, with the composed renaming. -/
inductive MSteps : {s s' : Sig} → Cfg s → Cfg s' → Rename s s' → Prop where
  | refl {s : Sig} {c : Cfg s} : MSteps c c Rename.id
  | step {s s' s'' : Sig} {c : Cfg s} {c' : Cfg s'} {c'' : Cfg s''} {ρ : Rename s s'}
      {ρ' : Rename s' s''} : MStep c c' ρ → MSteps c' c'' ρ' → MSteps c c'' (ρ.comp ρ')


/-- `Γ ⊢ K : T ⇒ A`. -/
inductive KTy {s : Sig} (Γ : Ctx s) : List (Frame s) → Ty s → Ty s → Prop where
  | nil {T A : Ty s} : Conv (Joinable Γ) T A → KTy Γ [] T A
  | lett {u : ATm (s,x)} {K : List (Frame s)} {T T' U A : Ty s} :
      Conv (Joinable Γ) T T' → TTy (Joinable Γ).lift (Γ.cons T') u U.weaken → KTy Γ K U A →
      KTy Γ (.lett u :: K) T A
  | co {c : Co s} {K : List (Frame s)} {T U A : Ty s} :
      CTy (Joinable Γ) Γ c T U → KTy Γ K U A → KTy Γ (.co c :: K) T A


/-- **Backing of a continuation.**  The body of a `let` frame is backed with its binder
unsealed; a pending coercion is backed. -/
def KBacked (Ξ : SealTab s) : List (Frame s) → Prop
  | [] => True
  | .lett u :: K => u.Backed Ξ.lift ∧ KBacked Ξ K
  | .co c :: K => c.Backed Ξ ∧ KBacked Ξ K


/-- `σ; Γ; Ξ ⊢ r : T`.  The head of `app` is typed in the ordinary phase, the head of `appR` in
the raw phase. -/
inductive RunTy {s : Sig} (σ : AStore s) (Γ : Ctx s) (Ξ : SealTab s) : Run s → Ty s → Prop where
  | tm {t : ATm s} {T : Ty s} : TTy (Joinable Γ) Γ t T → RunTy σ Γ Ξ (.tm t) T
  | app {p q : Path s} {e : St s} {Q : PEv s} {S : Ty s} {U : Ty (s,x)} :
      EvTy Γ Ξ e (.all S U) → e.path = p → PTy (Joinable Γ) Γ Q S → Q.path = q →
      RunTy σ Γ Ξ (.app p e q Q) (U.substPath q)
  | appR {p q : Path s} {e : St s} {Q : PEv s} {S : Ty s} {U : Ty (s,x)} :
      EvTyR σ Γ Ξ e (.all S U) → e.path = p → PTy (Joinable Γ) Γ Q S → Q.path = q →
      RunTy σ Γ Ξ (.appR p e q Q) (U.substPath q)


/-- Backing of the running component: the term, or the head state and the argument evidence. -/
def RunBacked (Ξ : SealTab s) : Run s → Prop
  | .tm t => t.Backed Ξ
  | .app _ e _ Q => e.Backed Ξ ∧ Q.Backed Ξ
  | .appR _ e _ Q => e.Backed Ξ ∧ Q.Backed Ξ


/-- **The invariant.**  The store is admissibly typed; the running component and the continuation
are typed, at one type, and backed by the table read from the store.  `A` is the answer type, in
the scope of the configuration. -/
inductive Ok : {s : Sig} → Cfg s → Ty s → Prop where
  | intro {s : Sig} {σ : NStore s} {K : List (Frame s)} {r : Run s} {Γ : Ctx s} {T A : Ty s} :
      NStoreTy σ Γ → RunTy σ.plain Γ σ.seals r T → RunBacked σ.seals r → KTy Γ K T A →
      KBacked σ.seals K → Ok ⟨σ, K, r⟩ A


/-- The initial configuration of a closed term. -/
def Cfg.init (t : ATm []) : Cfg [] := ⟨.nil, [], .tm t⟩


end CoPDotMachW


/-! # From `CoPDotMach.Erase` -/

namespace CoPDotMachW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Store Lookups Conf Red)

open CoPDotAnnW

open CoPDotEvalW

open CoPDotStoreW (AStore LitAt LamAt)

open SealStoreW

open NestedStoreW

def Run.erase : Run s → Tm s
  | .tm t => t.erase
  | .app p _ q _ => .app p q
  | .appR p _ q _ => .app p q


/-- The erased bodies of the `let` frames, innermost first. -/
def eraseK : List (Frame s) → List (Tm (s,x))
  | [] => []
  | .lett u :: K => u.erase :: eraseK K
  | .co _ :: K => eraseK K


/-- The term in its frames. -/
def plug : List (Tm (s,x)) → Tm s → Tm s
  | [], t => t
  | u :: L, t => plug L (.lett t u)


/-- The source configuration of a machine configuration. -/
def Cfg.erase (c : Cfg s) : Conf := ⟨s, c.σ.plain.erase, plug (eraseK c.K) c.r.erase⟩


end CoPDotMachW


/-! # From `CoPDotMach.Admin` -/

namespace CoPDotMachW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Lookups)

open CoPDotAnnW

open CoPDotEvalW

open SealStoreW

open NestedStoreW

end CoPDotMachW


/-! # From `CoPDotBridge.Lift` -/

namespace CoPDotBridge


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Store Lookups Conf Red Reds NormForm PathSafe)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW

open CoPDotEvalW (Joinable WF SealTab)

open CoPDotStoreW (AStore)

open CoPDotMachW

open SealStoreW

open NestedStoreW

end CoPDotBridge


/-! # From `SealSource.Rules` -/

namespace SealSourceW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub Repl)

/-- A claim environment: bounds of sealed type members, by anchor path and label. -/
def SCl (s : Sig) : Type := Path s → Label → Option (Ty s × Ty s)


/-- No claim. -/
def SCl.empty : SCl s := fun _ _ => none


/-- The path of the outer scope whose weakening is `l`; none when `l` is rooted at the new
variable. -/
def unweaken : Path (s,x) → Option (Path s)
  | .var .here => none
  | .var (.there y) => some (.var y)
  | .sel p a => (unweaken p).map (·.sel a)


/-- Under a new variable, with the entries `N` at the paths rooted at it.  The older entries are
kept, weakened, at the weakened paths. -/
def SCl.cons (Δ : SCl s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) : SCl (s,x) :=
  fun l A =>
    match unweaken l with
    | none => N l A
    | some l₀ => (Δ l₀ A).map (fun b => (b.1.weaken, b.2.weaken))


/-- Under a new variable with no entry. -/
def SCl.lift (Δ : SCl s) : SCl (s,x) := Δ.cons (fun _ _ => none)


/-- The level of a variable: the number of variables of its scope that are older. -/
def level : {s : Sig} → {k : Kind} → BVar s k → Nat
  | _, _, .here (s := s) => s.length
  | _, _, .there y => level y


/-- An interface declaration `A : L..U as V`: the claimed bounds of the member `A`, and the
definition `V` that the literal gives it. -/
structure SDecl (s : Sig) where
  A : Label
  V : Ty s
  L : Ty s
  U : Ty s


mutual
/-- The interface tree of a literal whose outer scope is `s`: its declarations, under its self,
and the trees of literals stored in it. -/
inductive STree : Sig → Type where
  | node : List (SDecl (s,x)) → STrees (s,x) → STree s
/-- The trees of the literals stored in a literal, by field label, newest last. -/
inductive STrees : Sig → Type where
  | nil : STrees s
  | cons : STrees s → Label → STree s → STrees s
end

/-- A declaration with its self replaced by the path `p`. -/
def instDecl (e : SDecl (s,x)) (p : Path s) : SDecl s :=
  ⟨e.A, e.V.substPath p, e.L.substPath p, e.U.substPath p⟩


/-- The path `p.b₁.….b_k`. -/
def fieldPath (p : Path s) : List Label → Path s
  | [] => p
  | b :: fs => fieldPath (p.sel b) fs


mutual
/-- **Flattening.**  The declarations of the tree, each with the fields that lead to its literal,
in the scope of the root self. -/
def STree.flat : STree s → List (List Label × SDecl (s,x))
  | .node I kids => I.map (fun e => ([], e)) ++ STrees.flatWith (.var .here) kids
/-- The flattened declarations of the literals stored in a literal whose self is at `p`. -/
def STrees.flatWith (p : Path t) : STrees t → List (List Label × SDecl t)
  | .nil => []
  | .cons ks b M =>
      STrees.flatWith p ks
        ++ (STree.flat M).map (fun f => (b :: f.1, instDecl f.2 (p.sel b)))
end

/-- The key of a flattened declaration: its fields and its label. -/
def fkey (f : List Label × SDecl t) : List Label × Label := (f.1, f.2.A)


/-- **The claims of a flattened list**, under the self of the root: at the path of each
declaration's literal and its label, its bounds.  The first declaration at a key. -/
def claims : List (List Label × SDecl (s,x)) → Path (s,x) → Label →
    Option (Ty (s,x) × Ty (s,x))
  | [], _, _ => none
  | f :: L, l, A =>
      if fieldPath (.var .here) f.1 = l ∧ f.2.A = A then some (f.2.L, f.2.U) else claims L l A


mutual
/-- `Γ; Δ ⊢ⱼⁿ p : T`, path typing in justification mode at the allocation root of level `n`. -/
inductive JPath (n : Nat) : Ctx s → SCl s → Path s → Ty s → Type where
  /-- J-Root: **the allocation root**, at its declared type.  No other variable is read. -/
  | root : level y = n → G.lookup y = T → JPath n G Δ (.var y) T
  /-- J-Claim: a claim is fetched **at a path rooted below the allocation boundary**. -/
  | claim : Δ l A = some (L, U) → level l.root < n → JPath n G Δ l (.rcd (.typ A L U))
  | new_elim : JPath n G Δ p (.rcd (.trm a T)) → JPath n G Δ (p.sel a) T
  | rcd_intro : JPath n G Δ (p.sel a) T → JPath n G Δ p (.rcd (.trm a T))
  | sngl : JPath n G Δ p (.sngl q) → JPath n G Δ q T → JPath n G Δ p T
  | path_elim : JPath n G Δ p (.sngl q) → JPath n G Δ (q.sel a) T →
      JPath n G Δ (p.sel a) (.sngl (q.sel a))
  | rec_intro : JPath n G Δ p (T.substPath p) → JPath n G Δ p (.mu T)
  | rec_elim : JPath n G Δ p (.mu T) → JPath n G Δ p (T.substPath p)
  | and_intro : JPath n G Δ p T → JPath n G Δ p U → JPath n G Δ p (.and T U)
  | sub : JPath n G Δ p T → JSub n G Δ T U → JPath n G Δ p U
/-- `Γ; Δ ⊢ⱼⁿ S <: T`, subtyping in justification mode. -/
inductive JSub (n : Nat) : Ctx s → SCl s → Ty s → Ty s → Type where
  | top : JSub n G Δ T .top
  | bot : JSub n G Δ .bot T
  | refl : JSub n G Δ T T
  | trans : JSub n G Δ S T → JSub n G Δ T U → JSub n G Δ S U
  | and11 : JSub n G Δ (.and T U) T
  | and12 : JSub n G Δ (.and T U) U
  | and2 : JSub n G Δ S T → JSub n G Δ S U → JSub n G Δ S (.and T U)
  | fld : JSub n G Δ T U → JSub n G Δ (.rcd (.trm a T)) (.rcd (.trm a U))
  | typ : JSub n G Δ S₂ S₁ → JSub n G Δ T₁ T₂ →
      JSub n G Δ (.rcd (.typ A S₁ T₁)) (.rcd (.typ A S₂ T₂))
  | sngl_pq : JPath n G Δ p (.sngl q) → JPath n G Δ q U → Repl p q T T' → JSub n G Δ T T'
  | sngl_qp : JPath n G Δ p (.sngl q) → JPath n G Δ q U → Repl q p T T' → JSub n G Δ T T'
  /-- J-Sel2: a lower bound, at any path. -/
  | sel2 : JPath n G Δ p (.rcd (.typ A S T)) → JSub n G Δ S (.sel p A)
  /-- J-Sel1: an upper bound, **at a path rooted below the allocation boundary**. -/
  | sel1 : JPath n G Δ p (.rcd (.typ A S T)) → level p.root < n → JSub n G Δ (.sel p A) T
  /-- J-Inj: the lower bound of a claimed member, at its anchor.  The claim is not fetched: this
  is how a declaration of the tree, at any node, justifies its own lower bound. -/
  | inj : Δ l A = some (L, U) → JSub n G Δ L (.sel l A)
end

mutual
/-- `TreeTy n Γ Δ T ds M`: the tree `M` fits the literal `ν(z : T) ds`, at the allocation root of
level `n`. -/
inductive TreeTy (n : Nat) : {s : Sig} → Ctx s → SCl s → Ty (s,x) → Defs (s,x) → STree s →
    Type where
  | node {s : Sig} {G : Ctx s} {Δ : SCl s} {T : Ty (s,x)} {ds : Defs (s,x)}
      {I : List (SDecl (s,x))} {kids : STrees (s,x)} :
      -- each declaration names a type member that this literal defines, with its definition
      (∀ e, e ∈ I → ds.get e.A = some (.typ e.A e.V)) →
      -- no two declarations of the flattened node have the same fields and label
      ((STree.flat (.node I kids)).map fkey).Nodup →
      -- the two bounds, in the environment with the claims of this node's subtree at its self
      (∀ e, e ∈ I →
        JSub n (G.consSelf T) (Δ.cons (claims (STree.flat (.node I kids)))) e.L e.V) →
      (∀ e, e ∈ I →
        JSub n (G.consSelf T) (Δ.cons (claims (STree.flat (.node I kids)))) e.V e.U) →
      KidsTy n (G.consSelf T) (Δ.cons (claims (STree.flat (.node I kids)))) ds kids →
      TreeTy n G Δ T ds (.node I kids)
/-- The children: each at a field whose definition is a literal. -/
inductive KidsTy (n : Nat) : {t : Sig} → Ctx t → SCl t → Defs t → STrees t → Type where
  | nil {t : Sig} {G : Ctx t} {Δ : SCl t} {ds : Defs t} : KidsTy n G Δ ds .nil
  | cons {t : Sig} {G : Ctx t} {Δ : SCl t} {ds : Defs t} {ks : STrees t} {b : Label}
      {M : STree t} {T' : Ty (t,x)} {ds' : Defs (t,x)} :
      KidsTy n G Δ ds ks → ds.get b = some (.trm b (.defv (.new T' ds'))) →
      TreeTy n G Δ T' ds' M → KidsTy n G Δ ds (.cons ks b M)
end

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
  /-- A claim is not an evidence variable: no condition.  (GDOT-17: at any anchor path.) -/
  | claim : Δ l A = some (L, U) → NPath G Δ a l (.rcd (.typ A L U))
  | new_elim : NPath G Δ a p (.rcd (.trm b T)) → NPath G Δ a (p.sel b) T
  | rcd_intro : NPath G Δ a (p.sel b) T → NPath G Δ a p (.rcd (.trm b T))
  | sngl : NPath G Δ a p (.sngl q) → NPath G Δ a q T → NPath G Δ a p T
  | path_elim : NPath G Δ a p (.sngl q) → NPath G Δ a (q.sel b) T →
      NPath G Δ a (p.sel b) (.sngl (q.sel b))
  | rec_intro : NPath G Δ a p (T.substPath p) → NPath G Δ a p (.mu T)
  | rec_elim : NPath G Δ a p (.mu T) → NPath G Δ a p (T.substPath p)
  | and_intro : NPath G Δ a p T → NPath G Δ a p U → NPath G Δ a p (.and T U)
  /-- **Added** (`iP_Sngl_Refl`). -/
  | sngl_refl : NPath G Δ a p T → NPath G Δ a p (.sngl p)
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
  /-- **Added** (`iStp_Or1`, `iStp_Or2`, `iOr_Stp`, `iSngl_Stp_Self`).  The singleton rule reads its
  path through `NPath`, so it respects the avoided variables. -/
  | or1 : NSub G Δ a T (.or T U)
  | or2 : NSub G Δ a U (.or T U)
  | or_elim : NSub G Δ a T V → NSub G Δ a U V → NSub G Δ a (.or T U) V
  | sngl_self : NPath G Δ a p T → NSub G Δ a (.sngl p) T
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
  /-- **Added (GDOT-80-R1)** (`iMu_Stp`): a self-independent recursive type is below its body.  It reads no
  variable. -/
  | mu_elim : NSub G Δ a (.mu T.weaken) T
end

end SealSourceW


/-! # From `SealSource.Elab` -/

namespace SealSourceW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub Repl Conf Reds NormForm PathSafe)

open CoPDotProbeW (PRel Conv)

open CoPDotAnnW

open CoPDotEvalW (SealTab MemSeal lvl strengthen)

open CoPDotStoreW (ESub.openRoot)

open CoPDotMachW


open SealPathsW

open SealStoreW

open NestedStoreW (Meta Metas MetaTy MetasTy MetaOk MetasOk MetaBacked MetasBacked OnlyRoot KeyCoh flatTab instSeal selPath)

open LocSealsW (listTab)

/-- Every claim is an entry of the table, at the same path, with the same bounds. -/
def Matches {s : Sig} (Δ : SCl s) (Ξ : SealTab s) : Prop :=
  ∀ (l : Path s) (A : Label) (L U : Ty s), Δ l A = some (L, U) →
    ∃ m, Ξ l A = some m ∧ m.L = L ∧ m.U = U


namespace BAnnot


end BAnnot


end SealSourceW


/-! # From `OpenedRec.Rules` -/

namespace OpenedRecW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub Repl)

open SealSourceW

mutual
/-- `G; Δ ⊢F t : T`. -/
inductive FTy : Ctx s → SCl s → Tm s → Ty s → Type where
  | ty_var : G.lookup x = T → FTy G Δ (.path (.var x)) T
  | ty_all_intro : FTy (G.cons S) Δ.lift t U → FTy G Δ (.val (.lam S t)) (.all S U)
  | ty_all_elim : FTy G Δ (.path p) (.all S T) → FTy G Δ (.path q) S →
      FTy G Δ (.app p q) (T.substPath q)
  /-- An ordinary literal: its self has no claim. -/
  | ty_new_intro : FDefs (G.consSelf T) Δ.lift (.var .here) ds T →
      FTy G Δ (.val (.new T ds)) (.mu T)
  | ty_new_elim : FTy G Δ (.path p) (.rcd (.trm a T)) → FTy G Δ (.path (p.sel a)) T
  | ty_rcd_intro : FTy G Δ (.path (p.sel a)) T → FTy G Δ (.path p) (.rcd (.trm a T))
  /-- The ordinary `let`: the bound variable has no claim. -/
  | ty_let : FTy G Δ t T → FTy (G.cons T) Δ.lift u U.weaken → FTy G Δ (.lett t u) U
  | ty_sngl : FTy G Δ (.path p) (.sngl q) → FTy G Δ (.path q) T → FTy G Δ (.path p) T
  | ty_path_elim : FTy G Δ (.path p) (.sngl q) → FTy G Δ (.path (q.sel a)) T →
      FTy G Δ (.path (p.sel a)) (.sngl (q.sel a))
  | ty_rec_intro : FTy G Δ (.path p) (T.substPath p) → FTy G Δ (.path p) (.mu T)
  | ty_rec_elim : FTy G Δ (.path p) (.mu T) → FTy G Δ (.path p) (T.substPath p)
  | ty_and_intro : FTy G Δ (.path p) T → FTy G Δ (.path p) U → FTy G Δ (.path p) (.and T U)
  | ty_sub : FTy G Δ t T → FSub G Δ T U → FTy G Δ t U
  /-- The use of a claim of the environment. -/
  | ty_claim : Δ l A = some (L, U) → FTy G Δ (.path l) (.rcd (.typ A L U))
/-- `G; Δ ⊢F[r] d : D`. -/
inductive FDef : Ctx s → SCl s → Path s → Def s → Dec s → Type where
  | ty_def_typ : FDef G Δ r (.typ A T) (.typ A T T)
  | ty_def_all : FTy G Δ (.val (.lam T t)) (.all U V) →
      FDef G Δ r (.trm b (.defv (.lam T t))) (.trm b (.all U V))
  /-- **A stored literal, opened**: its body, opened at its path, is typed **in this
  judgment**. -/
  | ty_def_open : (Ty.mu T).tight = true →
      FDefs G Δ (r.sel b) (ds.substPath (r.sel b)) (T.substPath (r.sel b)) →
      FDef G Δ r (.trm b (.defv (.new T ds))) (.trm b (.mu T))
  | ty_def_path : FTy G Δ (.path q) T → FDef G Δ r (.trm b (.defp q)) (.trm b (.sngl q))
  /-- A stored literal, un-opened: its body under a fresh self, which has no claim. -/
  | ty_def_new_fresh : (Ty.mu T).tight = true →
      FDefs (G.consSelf T) Δ.lift (.var .here) ds T →
      FDef G Δ r (.trm b (.defv (.new T ds))) (.trm b (.mu T))
/-- `G; Δ ⊢F[r] ds :: T`. -/
inductive FDefs : Ctx s → SCl s → Path s → Defs s → Ty s → Type where
  | ty_defs_one : FDef G Δ r d D → FDefs G Δ r (.cons .nil d) (.rcd D)
  | ty_defs_cons : FDefs G Δ r ds T → FDef G Δ r d D → ds.hasnt d.label →
      FDefs G Δ r (.cons ds d) (.and T (.rcd D))
/-- `G; Δ ⊢F S <: T`. -/
inductive FSub : Ctx s → SCl s → Ty s → Ty s → Type where
  | subtyp_top : FSub G Δ T .top
  | subtyp_bot : FSub G Δ .bot T
  | subtyp_refl : FSub G Δ T T
  | subtyp_trans : FSub G Δ S T → FSub G Δ T U → FSub G Δ S U
  | subtyp_and11 : FSub G Δ (.and T U) T
  | subtyp_and12 : FSub G Δ (.and T U) U
  | subtyp_and2 : FSub G Δ S T → FSub G Δ S U → FSub G Δ S (.and T U)
  | subtyp_fld : FSub G Δ T U → FSub G Δ (.rcd (.trm a T)) (.rcd (.trm a U))
  | subtyp_typ : FSub G Δ S₂ S₁ → FSub G Δ T₁ T₂ →
      FSub G Δ (.rcd (.typ A S₁ T₁)) (.rcd (.typ A S₂ T₂))
  | subtyp_sngl_pq : FTy G Δ (.path p) (.sngl q) → FTy G Δ (.path q) U → Repl p q T T' →
      FSub G Δ T T'
  | subtyp_sngl_qp : FTy G Δ (.path p) (.sngl q) → FTy G Δ (.path q) U → Repl q p T T' →
      FSub G Δ T T'
  | subtyp_sel2 : FTy G Δ (.path p) (.rcd (.typ A S T)) → FSub G Δ S (.sel p A)
  | subtyp_sel1 : FTy G Δ (.path p) (.rcd (.typ A S T)) → FSub G Δ (.sel p A) T
  | subtyp_all : FSub G Δ S₂ S₁ → FSub (G.cons S₂) Δ.lift T₁ T₂ →
      FSub G Δ (.all S₁ T₁) (.all S₂ T₂)
  /-- Recursive types: the accepted premise in avoiding mode, unchanged. -/
  | subtyp_mu : NSub (G.consSelf T) Δ.lift Av.none.self T U → FSub G Δ (.mu T) (.mu U)
end

end OpenedRecW


/-! # From `EmptyObj.Candidate` -/

namespace OptW


open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

open PDotU (Ty Dec Ctx Tm Val Def Defs Rhs HasTy DefTy DefsTy Sub Repl Conf Reds NormForm PathSafe Store)

open CoPDotProbeW (PRel)

open CoPDotAnnW

open CoPDotEvalW (SealTab)

open CoPDotMachW


open SealPathsW

open SealStoreW

open SealSourceW

open OpenedRecW (FTy FSub FDef FDefs)

mutual
/-- `Γ; Δ ⊢ t : T`. -/
inductive STyw : Ctx s → SCl s → Tm s → Ty s → Type where
  | ty_var : G.lookup x = T → STyw G Δ (.path (.var x)) T
  | ty_all_intro : STyw (G.cons S) Δ.lift t U → STyw G Δ (.val (.lam S t)) (.all S U)
  | ty_all_elim : STyw G Δ (.path p) (.all S T) → STyw G Δ (.path q) S →
      STyw G Δ (.app p q) (T.substPath q)
  /-- An unsealed literal: its self has no claim. -/
  | ty_new_intro : SDefsw (G.consSelf T) Δ.lift (.var .here) ds T →
      STyw G Δ (.val (.new T ds)) (.mu T)
  | ty_new_elim : STyw G Δ (.path p) (.rcd (.trm a T)) → STyw G Δ (.path (p.sel a)) T
  | ty_rcd_intro : STyw G Δ (.path (p.sel a)) T → STyw G Δ (.path p) (.rcd (.trm a T))
  /-- The ordinary `let`: the bound variable has no claim, whatever the initializer. -/
  | ty_let : STyw G Δ t T → STyw (G.cons T) Δ.lift u U.weaken → STyw G Δ (.lett t u) U
  | ty_sngl : STyw G Δ (.path p) (.sngl q) → STyw G Δ (.path q) T → STyw G Δ (.path p) T
  | ty_path_elim : STyw G Δ (.path p) (.sngl q) → STyw G Δ (.path (q.sel a)) T →
      STyw G Δ (.path (p.sel a)) (.sngl (q.sel a))
  | ty_rec_intro : STyw G Δ (.path p) (T.substPath p) → STyw G Δ (.path p) (.mu T)
  | ty_rec_elim : STyw G Δ (.path p) (.mu T) → STyw G Δ (.path p) (T.substPath p)
  | ty_and_intro : STyw G Δ (.path p) T → STyw G Δ (.path p) U → STyw G Δ (.path p) (.and T U)
  /-- **Added** (`iP_Sngl_Refl`, erased): a typed path at its own singleton. -/
  | ty_sngl_refl : STyw G Δ (.path p) T → STyw G Δ (.path p) (.sngl p)
  | ty_sub : STyw G Δ t T → SSubw G Δ T U → STyw G Δ t U
  /-- **S-Claim** (GDOT-17: at a path): an anchor path has the member bounds that the environment
  records for it. -/
  | ty_claim : Δ l A = some (L, U) → STyw G Δ (.path l) (.rcd (.typ A L U))
  /-- **S-LetTree** (GDOT-17): a `let` whose initializer is **syntactically** a literal, with an
  interface tree `M` for the literal and the literals directly stored in it.  The literal keeps
  its precise type `μ(z. T)`, and the bound variable has it.

  * The definitions of the root literal are typed under its self with the claims collected from
    the whole tree: at the self and at the paths `z.b₁.….b_k` of the nested literals.  A nested
    literal among them is typed by `ty_def_new` or by `ty_def_new_fresh`, as before: **its own
    self has no claim**, and it may use the claims of the tree at paths from the root self.
  * `TreeTy` checks the tree against the definitions and derives the two bounds of every
    declaration in justification mode, at the level of the root self: the length of the scope.
  * The continuation is typed with the same collected claims under the bound variable.

  The rule that it replaces, for a list of declarations at the root, is the case `STree.root I`
  (`SealSourceW/Translate.lean`). -/
  | ty_let_tree (M : STree s) :
      SDefsw (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T →
      TreeTy s.length G Δ T ds M →
      STyw (G.cons (.mu T)) (Δ.cons (claims M.flat)) u U.weaken →
      STyw G Δ (.lett (.val (.new T ds)) u) U
  /-- **S-NewPub** (GDOT-21): a literal with an interface tree `M`, **in any term position**, at
  **any type `V` that the variable of its allocation has**.

  * The first two premises are the first two premises of `ty_let_tree`: the definitions of the
    root literal are typed under its self, at the precise type `T`, with the claims collected
    from the whole tree; and `TreeTy` checks the tree against the definitions at the level of the
    root self, the length of the scope.
  * The third premise is **an ordinary derivation of this judgment for a path**: the variable
    `x` that the literal will be allocated at, declared at the precise recursive type `μ(z. T)`,
    with the claims of the tree at `x` and at the paths `x.b₁.….b_k`, has the type `V`.  It is
    the judgment that the continuation of `ty_let_tree` would use for its bound variable.  The
    self of the definitions (`G.consSelf T`) and the allocation variable (`G.cons (μ T)`) are
    different binders.  The premise mentions no evidence, no coercion, no table and no run.
  * **No claim leaves the literal.**  The conclusion is in `Δ`.  A binder that later receives
    this value is the binder of an ordinary `let`, of a function or of a recursive type, and
    those use `Δ.lift`: the receiver has the type `V`, and no claim.

  The rule of GDOT-18, at the precise type, is the case `V = μ(z. T)` with the variable rule
  (`STyw.ty_new_tree` below). -/
  | ty_new_pub (M : STree s) :
      SDefsw (G.consSelf T) (Δ.cons (claims M.flat)) (.var .here) ds T →
      TreeTy s.length G Δ T ds M →
      STyw (G.cons (.mu T)) (Δ.cons (claims M.flat)) (.path (.var .here)) V.weaken →
      STyw G Δ (.val (.new T ds)) V
/-- `Γ; Δ ⊢[r] d : D`. -/
inductive SDefw : Ctx s → SCl s → Path s → Def s → Dec s → Type where
  | ty_def_typ : SDefw G Δ r (.typ A T) (.typ A T T)
  | ty_def_all : STyw G Δ (.val (.lam T t)) (.all U V) →
      SDefw G Δ r (.trm b (.defv (.lam T t))) (.trm b (.all U V))
  /-- A nested literal, opened, as in pDOT: its opened body is typed **by the pDOT rules**.  This
  rule is kept for the embedding of pDOT derivations.  The new rules inside a nested literal go
  through `ty_def_new_fresh`. -/
  | ty_def_new : (Ty.mu T).tight = true →
      DefsTy G (r.sel b) (ds.substPath (r.sel b)) (T.substPath (r.sel b)) →
      SDefw G Δ r (.trm b (.defv (.new T ds))) (.trm b (.mu T))
  | ty_def_path : STyw G Δ (.path q) T → SDefw G Δ r (.trm b (.defp q)) (.trm b (.sngl q))
  /-- **A nested literal, un-opened** (GDOT-9): its body is typed under a fresh self at the
  precise type `T`, by the extended rules, as `ty_new_intro` types a root literal.  The nested
  self has no claim; the claims of the enclosing scope are kept through the lift.  The body may
  use claims and may contain sealed `let`s, at any depth. -/
  | ty_def_new_fresh : (Ty.mu T).tight = true →
      SDefsw (G.consSelf T) Δ.lift (.var .here) ds T →
      SDefw G Δ r (.trm b (.defv (.new T ds))) (.trm b (.mu T))
  /-- **The added rule** (GDOT-73): a stored literal, opened, with its opened body typed **in
  the frozen fragment** `OpenedRecW.FDefs`.  It is the constructor
  `OpenedAlloc.GDef.ty_def_open`, in this judgment. -/
  | ty_def_open : (Ty.mu T).tight = true →
      FDefs G Δ (r.sel b) (ds.substPath (r.sel b)) (T.substPath (r.sel b)) →
      SDefw G Δ r (.trm b (.defv (.new T ds))) (.trm b (.mu T))
/-- `Γ; Δ ⊢[r] ds :: T`. -/
inductive SDefsw : Ctx s → SCl s → Path s → Defs s → Ty s → Type where
  /-- **The added rule** (GDOT-77, candidate): the empty list of definitions, at `⊤`.  The
  artifact's `iD_Nil`.  The pinned pDOT judgment `DefsTy`, the accepted `SDefs` and `SDefso` and
  the frozen fragment `FDefs` have no such rule. -/
  | ty_defs_nil : SDefsw G Δ r .nil .top
  | ty_defs_one : SDefw G Δ r d D → SDefsw G Δ r (.cons .nil d) (.rcd D)
  | ty_defs_cons : SDefsw G Δ r ds T → SDefw G Δ r d D → ds.hasnt d.label →
      SDefsw G Δ r (.cons ds d) (.and T (.rcd D))
/-- `Γ; Δ ⊢ S <: T`. -/
inductive SSubw : Ctx s → SCl s → Ty s → Ty s → Type where
  | subtyp_top : SSubw G Δ T .top
  | subtyp_bot : SSubw G Δ .bot T
  | subtyp_refl : SSubw G Δ T T
  | subtyp_trans : SSubw G Δ S T → SSubw G Δ T U → SSubw G Δ S U
  | subtyp_and11 : SSubw G Δ (.and T U) T
  | subtyp_and12 : SSubw G Δ (.and T U) U
  | subtyp_and2 : SSubw G Δ S T → SSubw G Δ S U → SSubw G Δ S (.and T U)
  /-- **Added** (`iStp_Or1`, `iStp_Or2`, `iOr_Stp`, `iSngl_Stp_Self`, erased). -/
  | subtyp_or1 : SSubw G Δ T (.or T U)
  | subtyp_or2 : SSubw G Δ U (.or T U)
  | subtyp_or_elim : SSubw G Δ T V → SSubw G Δ U V → SSubw G Δ (.or T U) V
  | subtyp_sngl_self : STyw G Δ (.path p) T → SSubw G Δ (.sngl p) T
  | subtyp_fld : SSubw G Δ T U → SSubw G Δ (.rcd (.trm a T)) (.rcd (.trm a U))
  | subtyp_typ : SSubw G Δ S₂ S₁ → SSubw G Δ T₁ T₂ →
      SSubw G Δ (.rcd (.typ A S₁ T₁)) (.rcd (.typ A S₂ T₂))
  | subtyp_sngl_pq : STyw G Δ (.path p) (.sngl q) → STyw G Δ (.path q) U → Repl p q T T' →
      SSubw G Δ T T'
  | subtyp_sngl_qp : STyw G Δ (.path p) (.sngl q) → STyw G Δ (.path q) U → Repl q p T T' →
      SSubw G Δ T T'
  | subtyp_sel2 : STyw G Δ (.path p) (.rcd (.typ A S T)) → SSubw G Δ S (.sel p A)
  | subtyp_sel1 : STyw G Δ (.path p) (.rcd (.typ A S T)) → SSubw G Δ (.sel p A) T
  | subtyp_all : SSubw G Δ S₂ S₁ → SSubw (G.cons S₂) Δ.lift T₁ T₂ →
      SSubw G Δ (.all S₁ T₁) (.all S₂ T₂)
  /-- **S-Mu** (GDOT-10): subtyping between recursive types.  The bodies are compared under the
  self at the precise source body, in avoiding mode at the set of that self alone: the
  derivation does not read the self as evidence.  The self has no claim; older claims are kept
  through the lift. -/
  | subtyp_mu : NSub (G.consSelf T) Δ.lift Av.none.self T U → SSubw G Δ (.mu T) (.mu U)
  /-- **Added (GDOT-80-R1)** (`iMu_Stp`, erased): a self-independent recursive type is below its body. -/
  | subtyp_mu_elim : SSubw G Δ (.mu T.weaken) T
end

end OptW
