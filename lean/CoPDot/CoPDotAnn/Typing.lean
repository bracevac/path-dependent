import CoPDotAnn.Reskel
import CoPDotAnn.Occurs

/-!
# The static rules of `design.md` section 3, with the alias relation of section 5.3

Six judgments in one mutual block.

* `PTy J Γ P T`, `J; Γ ⊢ᵖ P : T`: one rule per path rule of `Source.HasTy`, and `P-Conv`.
* `CTy J Γ c S T`, `J; Γ ⊢ c : S <: T`: one rule per rule of `Source.Sub`, and `C-Conv`.
* `TTy J Γ t T`, `VTy J Γ v T`: terms and values.  A term rule asks that the source path beside
  each piece of evidence be the path of the evidence.
* `DTy J Γ r d D`, `DsTy J Γ r ds T`: definitions, indexed by the path `r` of the literal.

Every rule that extends the context types its premise at `J↑`: `C-All`, `T-Let`, `V-Lam`, `V-New`.
`V-New` binds the self by `consSelf`, at the annotation itself.

Value and definition typing are exact: they have no conversion rule.  `D-New` is the rule the probe
is about.  It has the source's tightness premise on the un-opened `μ(w. T)`, a typing of the stored
witness `P` at that type with path `r.b`, and types the stored body after `[w := P]`.  The stored
body itself is not typed.

The restrictions of `P-Conv`/`C-Conv` are probe 1's `Conv`, imported unchanged.
-/

namespace CoPDotAnn

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open CoPDotProbe (PRel Conv)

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
  /-- P-Cast (`ty_sub` on a path). -/
  | cast {s : Sig} {J : PRel s} {Γ : Ctx s} {P : PEv s} {c : Co s} {S T : Ty s} :
      PTy J Γ P S → CTy J Γ c S T → PTy J Γ (.cast P c) T
  /-- P-Conv. -/
  | conv {s : Sig} {J : PRel s} {Γ : Ctx s} {P : PEv s} {T' T : Ty s} :
      PTy J Γ P T' → Conv J T' T → PTy J Γ P T
  /-- P-Sld (GDOT-4): a sealed claim has the type it carries.  The rule has no premise: that the
  claim is backed by a seal is a separate predicate (`Backed`, `CoPDotEval/Seals.lean`), and every theorem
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

end CoPDotAnn

/-! ## Typing of seal metadata (GDOT-14; moved here for GDOT-15)

`NestedStore.MetaTy` and `MetasTy`, with the names and rules of GDOT-14.  They are below the
typing of terms because the rule for a sealed literal term (`T-ValS`) now asks its metadata to be
typed.  For that the one mutual block of the six judgments is split in two: path evidence and
coercions first, which do not mention terms, then the metadata, then terms, values and
definitions. -/

namespace NestedStore

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx)
open CoPDotProbe (PRel Conv)
open CoPDotAnn (ASeal ADef ADefs PEv Co CTy)
open CoPDotStore (ADefs.get?)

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

end NestedStore

namespace CoPDotAnn

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open CoPDotProbe (PRel Conv)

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
  by V-New.  **Its metadata are typed** (`NestedStore.MetaTy`): the two coercions of every seal of
  the tree are typed under the self of their literal and the selves of the enclosing literals, at
  the lifted relation, against the definition the seal records.  *Changed for GDOT-15:* the rule
  had the two typings of each seal of a list at the root; that is the case `Meta.root ss`.  That
  each seal names a definition of its literal, coherence, the restriction on evidence variables,
  the rank and backing need no context and are the admissibility conditions of
  `SealStore/Static.lean`; typing alone does not make a sealed literal admissible.

  *Changed for GDOT-20:* **the literal carries a certificate** `Q`, path evidence for the
  variable `x` it will be allocated at, typed over the context with `x` at the precise
  recursive type of the literal, at the lifted relation.  The type of the term is the type `V`
  that `Q` gives `x`; it is an ordinary type.  The rule had a coercion `c` from `μ(z. T)` to the
  type of the term; that is the case `Q = cast x c↑` (`TTy.valSc`, `CoPDotStore/Corollaries.lean`). -/
  | valS {s : Sig} {J : PRel s} {Γ : Ctx s} {T : Ty (s,x)} {ds : ADefs (s,x)}
      {M : NestedStore.Meta s} {Q : PEv (s,x)} {V : Ty s} :
      VTy J Γ (.new T ds) (.mu T) →
      NestedStore.MetaTy J Γ T ds M →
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

end CoPDotAnn
