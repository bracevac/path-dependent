import Coercions.Direct.CoPDotFix.Types

/-!
# CoPDot-Fix Core: direct view-based pDOT + union types + productive/sealed recursive coercions

Lifts `CoDotFix` (Tier 2: `Co.fix` + `Co.boxDown` + `Wrap.sealed`) to full pDOT + union types
(`Ty.or`, `Co.{inl, inr, case}`, `Wrap.{inl, inr}`, arbitrary paths `p.a.b`, nested literals,
singleton aliases `p.type`, `Repl`, and subject-free `Co.mu`) — strictly constructive (`[propext, Quot.sound]`).
-/

namespace CoPDotFix

open Paths.FCdot (Kind Sig BVar Rename Label Path PathSubst)

theorem band_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

/-! ## 1. Records, store contexts, and functional-graph confluence (`AliasEq`) -/

def labels : Ty s → List Label
  | .rcd (.typ A _ _) => [A]
  | .rcd (.trm a _) => [a]
  | .and S T => labels S ++ labels T
  | _ => []

inductive Record : {s : Sig} → Ty s → Prop where
  | typ : Record (.rcd (.typ A T T))
  | fld : Record (.rcd (.trm a T))
  | and : Record S → Record T → (∀ ℓ, ℓ ∈ labels S → ℓ ∉ labels T) → Record (.and S T)

def member : Ty s → Label → Option (Ty s)
  | .rcd (.typ B T _), A => if A = B then some T else none
  | .and S T, A => (member T A).or (member S A)
  | _, _ => none

def fieldMember : Ty s → Label → Option (Ty s)
  | .rcd (.trm b T), a => if a = b then some T else none
  | .and S T, a => (fieldMember T a).or (fieldMember S a)
  | _, _ => none

inductive Comp : {s : Sig} → Ty s → Ty s → Prop where
  | refl : Comp T T
  | left : Comp S C → Comp (.and S T) C
  | right : Comp T C → Comp (.and S T) C

structure Ctx (s : Sig) where
  lookup : BVar s .var → Ty s
  bare : BVar s .var → Bool

def Ctx.empty : Ctx [] where
  lookup x := nomatch x
  bare x := nomatch x

def Ctx.cons (Γ : Ctx s) (T : Ty s) (isBare : Bool := false) : Ctx (s,x) where
  lookup
    | .here => T.weaken
    | .there y => (Γ.lookup y).weaken
  bare
    | .here => isBare
    | .there y => Γ.bare y

/-- Self-referential binding `Γ, z :ˢ T` (for `ν(z : T) ds`), marked bare. -/
def Ctx.consSelf (Γ : Ctx s) (T : Ty (s,x)) (isBare : Bool := true) : Ctx (s,x) where
  lookup
    | .here => T
    | .there y => (Γ.lookup y).weaken
  bare
    | .here => isBare
    | .there y => Γ.bare y

/-- Canonical literal-node lookup in `Γ`: returns `some (.mu T0)` or `some (.all S T)` for
store variables and nested literal fields (`defv`), and `none` for alias fields (`defp`) or
non-node paths. -/
def Ctx.nodeTy (Γ : Ctx s) : Path s → Option (Ty s)
  | .var x =>
      match Γ.lookup x with
      | .mu T0 => some (.mu T0)
      | .all S T => some (.all S T)
      | _ => none
  | .sel p a =>
      match Γ.nodeTy p with
      | some (.mu T0) =>
          match fieldMember (T0.substPath p) a with
          | some (.mu T1) => some (.mu T1)
          | some (.all S T1) => some (.all S T1)
          | _ => none
      | _ => none

/-- Definition-based bare path check: root must be bare and every step enters a concrete nested
object literal (`defv (.new ...)`). -/
def Ctx.barePath (Γ : Ctx s) : Path s → Bool
  | .var x => Γ.bare x
  | .sel p a =>
      if Γ.barePath p then
        match Γ.nodeTy p with
        | some (.mu T0) =>
            match fieldMember (T0.substPath p) a with
            | some (.mu _) => true
            | _ => false
        | _ => false
      else false

/-- One deterministic alias step in `Γ` (`defp q` fields, with `.sel` congruence). -/
inductive AliasStep (Γ : Ctx s) : Path s → Path s → Prop where
  | base : Γ.nodeTy p = some (.mu T0) →
      fieldMember (T0.substPath p) a = some (.sngl q) →
      AliasStep Γ (.sel p a) q
  | sel : AliasStep Γ p p' → AliasStep Γ (.sel p a) (.sel p' a)

/-- Reflexive-transitive alias reduction `p ⤳* q`. -/
inductive AliasStar (Γ : Ctx s) : Path s → Path s → Prop where
  | refl : AliasStar Γ p p
  | step : AliasStep Γ p q → AliasStar Γ q r → AliasStar Γ p r

/-- Symmetric-transitive equivalence closure of `AliasStep` (`p ≃ q`). -/
inductive AliasEq (Γ : Ctx s) : Path s → Path s → Prop where
  | refl : AliasEq Γ p p
  | step : AliasStep Γ p q → AliasEq Γ p q
  | symm : AliasEq Γ p q → AliasEq Γ q p
  | trans : AliasEq Γ p q → AliasEq Γ q r → AliasEq Γ p r

theorem nodeTy_no_aliasStep {Γ : Ctx s} :
    ∀ {p : Path s} {U : Ty s} {q : Path s}, Γ.nodeTy p = some U → ¬ AliasStep Γ p q
  | .var _, _, _, _, h => nomatch h
  | .sel p0 a, U, q, hn, h => by
      cases h with
      | base hn0 hf =>
          simp only [Ctx.nodeTy, hn0, hf] at hn
          cases hn
      | sel h0 =>
          simp only [Ctx.nodeTy] at hn
          cases hnp : Γ.nodeTy p0 with
          | none => rw [hnp] at hn; cases hn
          | some U0 => exact nodeTy_no_aliasStep hnp h0

theorem AliasStep.det {Γ : Ctx s} :
    ∀ {p q1 q2 : Path s}, AliasStep Γ p q1 → AliasStep Γ p q2 → q1 = q2
  | _, _, _, .base hn1 hf1, .base hn2 hf2 => by
      rw [hn1] at hn2; cases hn2; rw [hf1] at hf2; cases hf2; rfl
  | _, _, _, .base hn1 _, .sel h2 => (nodeTy_no_aliasStep hn1 h2).elim
  | _, _, _, .sel h1, .base hn2 _ => (nodeTy_no_aliasStep hn2 h1).elim
  | _, _, _, .sel h1, .sel h2 => congrArg (fun p => Path.sel p _) (AliasStep.det h1 h2)

theorem AliasStar.trans {Γ : Ctx s} {p q r : Path s}
    (h1 : AliasStar Γ p q) (h2 : AliasStar Γ q r) : AliasStar Γ p r := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact .step hs (ih h2)

theorem AliasStar.sel {Γ : Ctx s} {p q : Path s} (h : AliasStar Γ p q) (a : Label) :
    AliasStar Γ (.sel p a) (.sel q a) := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.sel hs) ih

theorem AliasStar.of_node {Γ : Ctx s} {r p : Path s} {U : Ty s}
    (hn : Γ.nodeTy r = some U) (hs : AliasStar Γ r p) : r = p := by
  cases hs with
  | refl => rfl
  | step h _ => exact (nodeTy_no_aliasStep hn h).elim

theorem AliasStar.det_node {Γ : Ctx s} {p r1 r2 : Path s} {U1 U2 : Ty s}
    (h1 : AliasStar Γ p r1) (h2 : AliasStar Γ p r2)
    (hn1 : Γ.nodeTy r1 = some U1) (hn2 : Γ.nodeTy r2 = some U2) : r1 = r2 := by
  induction h1 with
  | refl => exact AliasStar.of_node hn1 h2
  | step hs1 _ ih =>
      cases h2 with
      | refl => exact (nodeTy_no_aliasStep hn2 hs1).elim
      | step hs2 h2' =>
          cases AliasStep.det hs1 hs2
          exact ih h2' hn1

/-- **Functional-graph confluence (constructive):** equivalent paths reach the exact same
canonical literal node `r` — even when the store contains cyclic aliases `x = { a = x.a }`. -/
theorem AliasEq.reaches_node_iff {Γ : Ctx s} {p q r : Path s} {U : Ty s}
    (heq : AliasEq Γ p q) (hn : Γ.nodeTy r = some U) :
    AliasStar Γ p r ↔ AliasStar Γ q r := by
  induction heq with
  | refl => exact Iff.rfl
  | step hs =>
      refine ⟨fun hp => ?_, fun hq => .step hs hq⟩
      cases hp with
      | refl => exact (nodeTy_no_aliasStep hn hs).elim
      | step hs' hr => cases AliasStep.det hs hs'; exact hr
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem AliasEq.node_eq {Γ : Ctx s} {r1 r2 : Path s} {U1 U2 : Ty s}
    (heq : AliasEq Γ r1 r2) (hn1 : Γ.nodeTy r1 = some U1) (hn2 : Γ.nodeTy r2 = some U2) :
    r1 = r2 :=
  AliasStar.of_node hn1 ((heq.reaches_node_iff hn2).mpr .refl)

theorem AliasEq.sel {Γ : Ctx s} {p q : Path s} (h : AliasEq Γ p q) (a : Label) :
    AliasEq Γ (.sel p a) (.sel q a) := by
  induction h with
  | refl => exact .refl
  | step hs => exact .step (.sel hs)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem AliasEq.ext {Γ : Ctx s} {p q : Path s} (h : AliasEq Γ p q) (bs : List Label) :
    AliasEq Γ (p.ext bs) (q.ext bs) := by
  induction bs generalizing p q with
  | nil => exact h
  | cons a bs ih => exact ih (h.sel a)

theorem AliasEq.of_star {Γ : Ctx s} {p q : Path s} (h : AliasStar Γ p q) : AliasEq Γ p q := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .trans (.step hs) ih

/-! ## 2. Coercions `Co` and Path Evidence `PathCo` -/

mutual

inductive Co : Sig → Nat → Type where
  | id : Co s n
  | top : Co s n
  | bot : Co s n
  | seq : Co s n → Co s n → Co s n
  | unfold : Co s n
  | unfoldFree : Co s n
  | fold : Co s n
  | andL : Co s n → Co s n
  | andR : Co s n → Co s n
  | pair : Co s n → Co s n → Co s n
  | inl : Co s n → Co s n
  | inr : Co s n → Co s n
  | case : Co s n → Co s n → Co s n
  | distL : Co s n
  | fld : Label → Co s n → Co s n
  | typ : Label → Co s n → Co s n → Co s n
  | all : Co s n → Co (s,x) n → Co s n
  | mu : Co (s,x) n → Co s n
  | up : PathCo s n → Label → Co s n
  | down : PathCo s n → Label → Co s n
  | boxDown : PathCo s n → Label → Co s n → Co s n
  | convSel : Bool → PathCo s n → Path s → List Label → Label → Co s n
  | convSngl : Bool → PathCo s n → Path s → List Label → Co s n
  | cvar : Fin n → Co s n
  | fix : Co s (n + 1) → Co s n

inductive PathCo : Sig → Nat → Type where
  | var : BVar s .var → PathCo s n
  | sel : PathCo s n → Label → PathCo s n
  | fldI : Path s → Label → PathCo s n → PathCo s n
  | sngl : PathCo s n → PathCo s n → PathCo s n
  | selS : PathCo s n → Label → PathCo s 0 → PathCo s n
  | both : PathCo s n → PathCo s n → PathCo s n
  | cast : PathCo s n → Co s n → PathCo s n

end

def PathCo.path : PathCo s n → Path s
  | .var x => .var x
  | .sel P a => .sel P.path a
  | .fldI p _ _ => p
  | .sngl P _ => P.path
  | .selS P a _ => .sel P.path a
  | .both P _ => P.path
  | .cast P _ => P.path

/-! ### Renaming, root-avoidance, path substitution, and recursion-variable substitution -/

mutual

def Co.rename : Co s1 n → Rename s1 s2 → Co s2 n
  | .id, _ => .id
  | .top, _ => .top
  | .bot, _ => .bot
  | .seq c d, ρ => .seq (c.rename ρ) (d.rename ρ)
  | .unfold, _ => .unfold
  | .unfoldFree, _ => .unfoldFree
  | .fold, _ => .fold
  | .andL c, ρ => .andL (c.rename ρ)
  | .andR c, ρ => .andR (c.rename ρ)
  | .pair c d, ρ => .pair (c.rename ρ) (d.rename ρ)
  | .inl c, ρ => .inl (c.rename ρ)
  | .inr c, ρ => .inr (c.rename ρ)
  | .case c d, ρ => .case (c.rename ρ) (d.rename ρ)
  | .distL, _ => .distL
  | .fld a c, ρ => .fld a (c.rename ρ)
  | .typ A c d, ρ => .typ A (c.rename ρ) (d.rename ρ)
  | .all c d, ρ => .all (c.rename ρ) (d.rename ρ.lift)
  | .mu c, ρ => .mu (c.rename ρ.lift)
  | .up P A, ρ => .up (P.rename ρ) A
  | .down P A, ρ => .down (P.rename ρ) A
  | .boxDown P A c, ρ => .boxDown (P.rename ρ) A (c.rename ρ)
  | .convSel dir P q bs A, ρ => .convSel dir (P.rename ρ) (q.rename ρ) bs A
  | .convSngl dir P q bs, ρ => .convSngl dir (P.rename ρ) (q.rename ρ) bs
  | .cvar i, _ => .cvar i
  | .fix c, ρ => .fix (c.rename ρ)

def PathCo.rename : PathCo s1 n → Rename s1 s2 → PathCo s2 n
  | .var x, ρ => .var (ρ.var x)
  | .sel P a, ρ => .sel (P.rename ρ) a
  | .fldI p a Q, ρ => .fldI (p.rename ρ) a (Q.rename ρ)
  | .sngl P Q, ρ => .sngl (P.rename ρ) (Q.rename ρ)
  | .selS P a Q, ρ => .selS (P.rename ρ) a (Q.rename ρ)
  | .both P Q, ρ => .both (P.rename ρ) (Q.rename ρ)
  | .cast P c, ρ => .cast (P.rename ρ) (c.rename ρ)

end

def Co.weaken (c : Co s n) : Co (s,x) n := c.rename Rename.succ
def PathCo.weaken (P : PathCo s n) : PathCo (s,x) n := P.rename Rename.succ

def liftAllow (ok : BVar s .var → Bool) : BVar (s,x) .var → Bool
  | .here => true
  | .there y => ok y

def liftCoerced (b : BVar s .var → Bool) : BVar (s,x) .var → Bool
  | .here => false
  | .there y => b y

def blockHere : BVar (s,x) .var → Bool
  | .here => false
  | .there _ => true

def blockHereAnd (ok : BVar s .var → Bool) : BVar (s,x) .var → Bool
  | .here => false
  | .there y => ok y

mutual

def Co.okRoots (ok : BVar s .var → Bool) : Co s n → Bool
  | .id | .top | .bot | .unfold | .unfoldFree | .fold | .distL | .cvar _ => true
  | .seq c d | .pair c d | .case c d | .typ _ c d => c.okRoots ok && d.okRoots ok
  | .andL c | .andR c | .inl c | .inr c | .fld _ c | .fix c => c.okRoots ok
  | .all c d => c.okRoots ok && d.okRoots (liftAllow ok)
  | .mu c => c.okRoots (liftAllow ok)
  | .up P _ | .down P _ => P.okRoots ok
  | .boxDown P _ c => P.okRoots ok && c.okRoots ok
  | .convSel _ P _ _ _ | .convSngl _ P _ _ => P.okRoots ok

def PathCo.okRoots (ok : BVar s .var → Bool) : PathCo s n → Bool
  | .var x => ok x
  | .sel P _ | .fldI _ _ P => P.okRoots ok
  | .sngl P Q | .selS P _ Q | .both P Q => P.okRoots ok && Q.okRoots ok
  | .cast P c => P.okRoots ok && c.okRoots ok

end

def PathCo.ofPath : Path s → PathCo s n
  | .var y => .var y
  | .sel p a => .sel (ofPath p) a

mutual

def Co.psubst : Co s1 n → PathSubst s1 s2 → Co s2 n
  | .id, _ => .id
  | .top, _ => .top
  | .bot, _ => .bot
  | .seq c d, σ => .seq (c.psubst σ) (d.psubst σ)
  | .unfold, _ => .unfold
  | .unfoldFree, _ => .unfoldFree
  | .fold, _ => .fold
  | .andL c, σ => .andL (c.psubst σ)
  | .andR c, σ => .andR (c.psubst σ)
  | .pair c d, σ => .pair (c.psubst σ) (d.psubst σ)
  | .inl c, σ => .inl (c.psubst σ)
  | .inr c, σ => .inr (c.psubst σ)
  | .case c d, σ => .case (c.psubst σ) (d.psubst σ)
  | .distL, _ => .distL
  | .fld a c, σ => .fld a (c.psubst σ)
  | .typ A c d, σ => .typ A (c.psubst σ) (d.psubst σ)
  | .all c d, σ => .all (c.psubst σ) (d.psubst σ.lift)
  | .mu c, σ => .mu (c.psubst σ.lift)
  | .up P A, σ => .up (P.psubst σ) A
  | .down P A, σ => .down (P.psubst σ) A
  | .boxDown P A c, σ => .boxDown (P.psubst σ) A (c.psubst σ)
  | .convSel dir P q bs A, σ => .convSel dir (P.psubst σ) (q.subst σ) bs A
  | .convSngl dir P q bs, σ => .convSngl dir (P.psubst σ) (q.subst σ) bs
  | .cvar i, _ => .cvar i
  | .fix c, σ => .fix (c.psubst σ)

def PathCo.psubst : PathCo s1 n → PathSubst s1 s2 → PathCo s2 n
  | .var x, σ => PathCo.ofPath (σ.var x)
  | .sel P a, σ => .sel (P.psubst σ) a
  | .fldI p a Q, σ => .fldI (p.subst σ) a (Q.psubst σ)
  | .sngl P Q, σ => .sngl (P.psubst σ) (Q.psubst σ)
  | .selS P a Q, σ => .selS (P.psubst σ) a (Q.psubst σ)
  | .both P Q, σ => .both (P.psubst σ) (Q.psubst σ)
  | .cast P c, σ => .cast (P.psubst σ) (c.psubst σ)

end

def liftFin (f : Fin n1 → Fin n2) : Fin (n1 + 1) → Fin (n2 + 1) :=
  Fin.cases 0 (fun i => (f i).succ)

mutual

def Co.crename : Co s n1 → (Fin n1 → Fin n2) → Co s n2
  | .id, _ => .id
  | .top, _ => .top
  | .bot, _ => .bot
  | .seq c d, f => .seq (c.crename f) (d.crename f)
  | .unfold, _ => .unfold
  | .unfoldFree, _ => .unfoldFree
  | .fold, _ => .fold
  | .andL c, f => .andL (c.crename f)
  | .andR c, f => .andR (c.crename f)
  | .pair c d, f => .pair (c.crename f) (d.crename f)
  | .inl c, f => .inl (c.crename f)
  | .inr c, f => .inr (c.crename f)
  | .case c d, f => .case (c.crename f) (d.crename f)
  | .distL, _ => .distL
  | .fld a c, f => .fld a (c.crename f)
  | .typ A c d, f => .typ A (c.crename f) (d.crename f)
  | .all c d, f => .all (c.crename f) (d.crename f)
  | .mu c, f => .mu (c.crename f)
  | .up P A, f => .up (P.crename f) A
  | .down P A, f => .down (P.crename f) A
  | .boxDown P A c, f => .boxDown (P.crename f) A (c.crename f)
  | .convSel dir P q bs A, f => .convSel dir (P.crename f) q bs A
  | .convSngl dir P q bs, f => .convSngl dir (P.crename f) q bs
  | .cvar i, f => .cvar (f i)
  | .fix c, f => .fix (c.crename (liftFin f))

def PathCo.crename : PathCo s n1 → (Fin n1 → Fin n2) → PathCo s n2
  | .var x, _ => .var x
  | .sel P a, f => .sel (P.crename f) a
  | .fldI p a Q, f => .fldI p a (Q.crename f)
  | .sngl P Q, f => .sngl (P.crename f) (Q.crename f)
  | .selS P a Q, f => .selS (P.crename f) a Q
  | .both P Q, f => .both (P.crename f) (Q.crename f)
  | .cast P c, f => .cast (P.crename f) (c.crename f)

end

def Co.cweaken (c : Co s n) : Co s (n + 1) := c.crename Fin.succ
def PathCo.cweaken (P : PathCo s n) : PathCo s (n + 1) := P.crename Fin.succ

def liftCoSub (f : Fin n1 → Co s n2) : Fin (n1 + 1) → Co s (n2 + 1) :=
  Fin.cases (.cvar 0) (fun i => (f i).cweaken)

mutual

def Co.csubstCo : Co s n1 → (Fin n1 → Co s n2) → Co s n2
  | .id, _ => .id
  | .top, _ => .top
  | .bot, _ => .bot
  | .seq c d, f => .seq (c.csubstCo f) (d.csubstCo f)
  | .unfold, _ => .unfold
  | .unfoldFree, _ => .unfoldFree
  | .fold, _ => .fold
  | .andL c, f => .andL (c.csubstCo f)
  | .andR c, f => .andR (c.csubstCo f)
  | .pair c d, f => .pair (c.csubstCo f) (d.csubstCo f)
  | .inl c, f => .inl (c.csubstCo f)
  | .inr c, f => .inr (c.csubstCo f)
  | .case c d, f => .case (c.csubstCo f) (d.csubstCo f)
  | .distL, _ => .distL
  | .fld a c, f => .fld a (c.csubstCo f)
  | .typ A c d, f => .typ A (c.csubstCo f) (d.csubstCo f)
  | .all c d, f => .all (c.csubstCo f) (d.csubstCo (fun i => (f i).weaken))
  | .mu c, f => .mu (c.csubstCo (fun i => (f i).weaken))
  | .up P A, f => .up (P.csubstCo f) A
  | .down P A, f => .down (P.csubstCo f) A
  | .boxDown P A c, f => .boxDown (P.csubstCo f) A (c.csubstCo f)
  | .convSel dir P q bs A, f => .convSel dir (P.csubstCo f) q bs A
  | .convSngl dir P q bs, f => .convSngl dir (P.csubstCo f) q bs
  | .cvar i, f => f i
  | .fix c, f => .fix (c.csubstCo (liftCoSub f))

def PathCo.csubstCo : PathCo s n1 → (Fin n1 → Co s n2) → PathCo s n2
  | .var x, _ => .var x
  | .sel P a, f => .sel (P.csubstCo f) a
  | .fldI p a Q, f => .fldI p a (Q.csubstCo f)
  | .sngl P Q, f => .sngl (P.csubstCo f) (Q.csubstCo f)
  | .selS P a Q, f => .selS (P.csubstCo f) a Q
  | .both P Q, f => .both (P.csubstCo f) (Q.csubstCo f)
  | .cast P c, f => .cast (P.csubstCo f) (c.csubstCo f)

end

def Co.subst0 (c : Co s (n + 1)) (d : Co s n) : Co s n :=
  c.csubstCo (Fin.cases d Co.cvar)

/-! ## 3. Productivity guards (`PureK`/`ProdSpine` with bareness `b`, and erased `SpineSafe`) -/

mutual

def PureK (b : BVar s .var → Bool) : Co s n → Bool
  | .id | .top | .bot | .unfold | .unfoldFree | .fold => true
  | .seq c d | .pair c d | .case c d => PureK b c && PureK b d
  | .all c d => PureK b c && PureK (liftCoerced b) d
  | .andL c | .andR c | .inl c | .inr c | .fld _ c => PureK b c
  | .mu c => PureK (liftCoerced b) c
  | .up P _ | .down P _ | .convSel _ P _ _ _ | .convSngl _ P _ _ => PurePath b P
  | .distL | .typ _ _ _ | .boxDown _ _ _ | .cvar _ | .fix _ => false

def PurePath (b : BVar s .var → Bool) : PathCo s n → Bool
  | .var x => b x
  | .sel P _ | .fldI _ _ P | .selS P _ _ => PurePath b P
  | .sngl P Q | .both P Q => PurePath b P && PurePath b Q
  | .cast P c => PurePath b P && PureK b c

end

abbrev PureK0 (c : Co s n) : Bool := PureK (fun _ => true) c
abbrev PurePath0 (P : PathCo s n) : Bool := PurePath (fun _ => true) P

mutual

def ProdSpine (b : BVar s .var → Bool) : Co s n → Bool
  | .id | .top | .bot | .unfold | .unfoldFree | .fold => true
  | .seq c d => ProdSpine b c && ProdSpine b d
  | .pair c d => ProdPair b c && ProdPair b d
  | .inl c | .inr c | .fld _ c => ProdPair b c
  | .all c d => ProdValid b c && ProdValid (liftCoerced b) d
  | .mu c => ProdSpine (liftCoerced b) c
  | .down P _ | .convSel _ P _ _ _ | .convSngl _ P _ _ => PurePath b P
  | .boxDown P _ c => PurePath b P && ProdPair b c
  | .fix c => ProdSpine b c
  | .cvar _ | .andL _ | .andR _ | .case _ _ | .distL | .typ _ _ _ | .up _ _ => false

def ProdPair (b : BVar s .var → Bool) : Co s n → Bool
  | .id | .top | .bot | .unfold | .unfoldFree | .fold | .cvar _ => true
  | .seq c d | .pair c d => ProdPair b c && ProdPair b d
  | .inl c | .inr c | .fld _ c => ProdPair b c
  | .all c d => ProdValid b c && ProdValid (liftCoerced b) d
  | .mu c => ProdPair (liftCoerced b) c
  | .down P _ | .convSel _ P _ _ _ | .convSngl _ P _ _ => PurePath b P
  | .boxDown P _ c => PurePath b P && ProdPair b c
  | .fix c => ProdSpine b c
  | .andL _ | .andR _ | .case _ _ | .distL | .typ _ _ _ | .up _ _ => false

def ProdValid (b : BVar s .var → Bool) : Co s n → Bool
  | .id | .top | .bot | .unfold | .unfoldFree | .fold | .distL | .cvar _ => true
  | .seq c d | .pair c d | .case c d | .typ _ c d => ProdValid b c && ProdValid b d
  | .all c d => ProdValid b c && ProdValid (liftCoerced b) d
  | .andL c | .andR c | .inl c | .inr c | .fld _ c => ProdValid b c
  | .mu c => ProdValid (liftCoerced b) c
  | .up P _ | .down P _ | .convSel _ P _ _ _ | .convSngl _ P _ _ => ProdValidPath b P
  | .boxDown P _ c => ProdValidPath b P && ProdValid b c
  | .fix c => ProdSpine b c

def ProdValidPath (b : BVar s .var → Bool) : PathCo s n → Bool
  | .var _ => true
  | .sel P _ | .fldI _ _ P | .selS P _ _ => ProdValidPath b P
  | .sngl P Q | .both P Q => ProdValidPath b P && ProdValidPath b Q
  | .cast P c => ProdValidPath b P && ProdValid b c

end

abbrev SpineSafe (c : Co s n) : Bool := ProdSpine (fun _ => true) c
abbrev UnderPair (c : Co s n) : Bool := ProdPair (fun _ => true) c
abbrev ValidCo (c : Co s n) : Bool := ProdValid (fun _ => true) c
abbrev ValidPath (P : PathCo s n) : Bool := ProdValidPath (fun _ => true) P

/-! ## 4. Static Coercion Typing (`CoTy` and `PathCoTy`) -/

abbrev CoEnv (s : Sig) (n : Nat) : Type := Fin n → Option (Path s) × Ty s × Ty s

def CoEnv.empty : CoEnv s 0 := Fin.elim0
def CoEnv.cons (Φ : CoEnv s n) (e : Option (Path s) × Ty s × Ty s) : CoEnv s (n + 1) :=
  Fin.cases e Φ
def CoEnv.rename (Φ : CoEnv s1 n) (ρ : Rename s1 s2) : CoEnv s2 n :=
  fun i => let (o, S, T) := Φ i; (o.map (·.rename ρ), S.rename ρ, T.rename ρ)
def CoEnv.weaken (Φ : CoEnv s n) : CoEnv (s,x) n := Φ.rename Rename.succ

mutual

inductive CoTy : {s : Sig} → {n : Nat} → Ctx s → CoEnv s n → Option (Path s) →
    Co s n → Ty s → Ty s → Prop where
  | id : CoTy Γ Φ o .id S S
  | top : CoTy Γ Φ o .top S .top
  | bot : CoTy Γ Φ o .bot .bot T
  | seq : CoTy Γ Φ o c S T → CoTy Γ Φ o d T U → CoTy Γ Φ o (.seq c d) S U
  | unfold : CoTy Γ Φ (some p) .unfold (.mu T) (T.substPath p)
  | unfoldFree : CoTy Γ Φ o .unfoldFree (.mu T.weaken) T
  | fold : CoTy Γ Φ (some p) .fold (T.substPath p) (.mu T)
  | andL : CoTy Γ Φ o c S T → CoTy Γ Φ o (.andL c) (.and S U) T
  | andR : CoTy Γ Φ o c U T → CoTy Γ Φ o (.andR c) (.and S U) T
  | pair : CoTy Γ Φ o c S T → CoTy Γ Φ o d S U → CoTy Γ Φ o (.pair c d) S (.and T U)
  | inl : CoTy Γ Φ o c S T → CoTy Γ Φ o (.inl c) S (.or T U)
  | inr : CoTy Γ Φ o c S U → CoTy Γ Φ o (.inr c) S (.or T U)
  | case : CoTy Γ Φ o c S1 T → CoTy Γ Φ o d S2 T → CoTy Γ Φ o (.case c d) (.or S1 S2) T
  | distL : CoTy Γ Φ o .distL (.and (.or S1 S2) U) (.or (.and S1 U) (.and S2 U))
  | fld {s n} {Γ : Ctx s} {Φ : CoEnv s n} {o : Option (Path s)} {a : Label} {c : Co s n} {T U : Ty s} :
      CoTy Γ Φ (o.map (fun p => Path.sel p a)) c T U →
      CoTy Γ Φ o (.fld a c) (.rcd (.trm a T)) (.rcd (.trm a U))
  | typ : CoTy Γ Φ none c S2 S1 → CoTy Γ Φ none d T1 T2 →
      CoTy Γ Φ o (.typ A c d) (.rcd (.typ A S1 T1)) (.rcd (.typ A S2 T2))
  | all : CoTy Γ Φ none c S2 S1 → CoTy (Γ.cons S2 false) Φ.weaken none d T1 T2 →
      CoTy Γ Φ o (.all c d) (.all S1 T1) (.all S2 T2)
  | mu : c.okRoots blockHere = true →
      CoTy (Γ.cons .top false) Φ.weaken none c S T →
      CoTy Γ Φ o (.mu c) (.mu S) (.mu T)
  | up : PathCoTy Γ Φ P (.rcd (.typ A S T)) →
      CoTy Γ Φ o (.up P A) (.sel P.path A) T
  | down : PathCoTy Γ Φ P (.rcd (.typ A S T)) →
      CoTy Γ Φ o (.down P A) S (.sel P.path A)
  | boxDown : PathCoTy Γ Φ P (.rcd (.typ A S T)) → CoTy Γ Φ o c S' S →
      CoTy Γ Φ o (.boxDown P A c) S' (.sel P.path A)
  | convSelF : PathCoTy Γ Φ P (.sngl q) →
      CoTy Γ Φ o (.convSel true P q bs A) (.sel (P.path.ext bs) A) (.sel (q.ext bs) A)
  | convSelB : PathCoTy Γ Φ P (.sngl q) →
      CoTy Γ Φ o (.convSel false P q bs A) (.sel (q.ext bs) A) (.sel (P.path.ext bs) A)
  | convSnglF : PathCoTy Γ Φ P (.sngl q) →
      CoTy Γ Φ o (.convSngl true P q bs) (.sngl (P.path.ext bs)) (.sngl (q.ext bs))
  | convSnglB : PathCoTy Γ Φ P (.sngl q) →
      CoTy Γ Φ o (.convSngl false P q bs) (.sngl (q.ext bs)) (.sngl (P.path.ext bs))
  | cvar : Φ i = (o', S, T) → (o' = none ∨ o' = o) → CoTy Γ Φ o (.cvar i) S T
  | fix : ProdSpine Γ.bare c = true →
      CoTy Γ (Φ.cons (o', S, T)) o' c S T → (o' = none ∨ o' = o) →
      CoTy Γ Φ o (.fix c) S T

inductive PathCoTy : {s : Sig} → {n : Nat} → Ctx s → CoEnv s n → PathCo s n → Ty s → Prop where
  | var : PathCoTy Γ Φ (.var x) (Γ.lookup x)
  | sel : PathCoTy Γ Φ P (.rcd (.trm a T)) → PathCoTy Γ Φ (.sel P a) T
  | fldI : PathCoTy Γ Φ Q T → Q.path = .sel p a → PathCoTy Γ Φ (.fldI p a Q) (.rcd (.trm a T))
  | sngl : PathCoTy Γ Φ P (.sngl Q.path) → PathCoTy Γ Φ Q T → PathCoTy Γ Φ (.sngl P Q) T
  | selS : PathCoTy Γ Φ P (.sngl q) → PathCoTy Γ CoEnv.empty Q U → Q.path = .sel q a →
      PathCoTy Γ Φ (.selS P a Q) (.sngl (.sel q a))
  | both : PathCoTy Γ Φ P T → PathCoTy Γ Φ Q U → P.path = Q.path →
      PathCoTy Γ Φ (.both P Q) (.and T U)
  | cast : PathCoTy Γ Φ P S → CoTy Γ Φ (some P.path) c S T → PathCoTy Γ Φ (.cast P c) T

end

/-! ## 5. Views, `Ev`, `StoreOracle`, and `Step` -/

mutual

inductive Wrap (s : Sig) : Type where
  | fld : Label → Co s 0 → Wrap s
  | typ : Label → Co s 0 → Co s 0 → Wrap s
  | all : Co s 0 → Co (s,x) 0 → Wrap s
  | pair : Co s 0 → Co s 0 → Wrap s
  | inl : Co s 0 → Wrap s
  | inr : Co s 0 → Wrap s
  | sealed : Path s → Label → Co s 0 → Wrap s

inductive View (s : Sig) : Type where
  | bare : Path s → View s
  | wrap : Wrap s → View s → View s
  | both : View s → View s → View s
  | fldI : Path s → Label → View s → View s

end

def View.loc : View s → Path s
  | .bare p => p
  | .wrap _ w => w.loc
  | .both w1 _ => w1.loc
  | .fldI p _ _ => p

def View.notPair : View s → Prop
  | .wrap (.pair _ _) _ => False
  | .both _ _ => False
  | _ => True

def View.notSealed (y : Path s) (A : Label) : View s → Prop
  | .wrap (.sealed y' A' _) _ => ¬ (y' = y ∧ A' = A)
  | _ => True

inductive Ev (s : Sig) : Type where
  | ret : View s → Ev s
  | app : Ev s → Co s 0 → Ev s
  | proj : Ev s → Label → Ev s
  | fldI : Path s → Label → Ev s → Ev s
  | sngl : Ev s → Ev s → Ev s
  | selS : Ev s → Label → Ev s
  | both : Ev s → Ev s → Ev s
  | up : Ev s → Label → Ev s → Ev s
  | down : Ev s → Label → Ev s → Ev s
  | box : Ev s → Label → Co s 0 → Ev s → Ev s
  | conv : Ev s → Ev s → Ev s
  | distL : Ev s → Ev s → Ev s

def PathCo.toEv : PathCo s 0 → Ev s
  | .var x => .ret (.bare (.var x))
  | .sel P a => .proj P.toEv a
  | .fldI p a Q => .fldI p a Q.toEv
  | .sngl P Q => .sngl P.toEv Q.toEv
  | .selS P a _ => .selS P.toEv a
  | .both P Q => .both P.toEv Q.toEv
  | .cast P c => .app P.toEv c

/-- Store oracle read by `Step`:
- `D_typ r A`: canonical literal node `r` defines type member `A`.
- `D_fld r a`: canonical literal node `r` defines term field `a`. -/
structure StoreOracle (s : Sig) where
  D_typ : Path s → Label → Prop
  D_fld : Path s → Label → Prop

inductive Step (O : StoreOracle s) : Ev s → Ev s → Prop where
  | appCtx : Step O e e' → Step O (.app e c) (.app e' c)
  | projCtx : Step O e e' → Step O (.proj e a) (.proj e' a)
  | fldICtx : Step O e e' → Step O (.fldI p a e) (.fldI p a e')
  | snglL : Step O e1 e1' → Step O (.sngl e1 e2) (.sngl e1' e2)
  | selSCtx : Step O e e' → Step O (.selS e a) (.selS e' a)
  | bothL : Step O e1 e1' → Step O (.both e1 e2) (.both e1' e2)
  | bothR : Step O e2 e2' → Step O (.both (.ret w1) e2) (.both (.ret w1) e2')
  | upSubj : Step O e e' → Step O (.up e A ev) (.up e' A ev)
  | upEv : Step O ev ev' → Step O (.up (.ret w) A ev) (.up (.ret w) A ev')
  | downSubj : Step O e e' → Step O (.down e A ev) (.down e' A ev)
  | downEv : Step O ev ev' → Step O (.down (.ret w) A ev) (.down (.ret w) A ev')
  | boxSubj : Step O e e' → Step O (.box e A c ev) (.box e' A c ev)
  | boxEv : Step O ev ev' → Step O (.box (.ret w) A c ev) (.box (.ret w) A c ev')
  | convSubj : Step O e e' → Step O (.conv e ev) (.conv e' ev)
  | convEv : Step O ev ev' → Step O (.conv (.ret w) ev) (.conv (.ret w) ev')
  | distLCtx : Step O e1 e1' → Step O (.distL e1 e2) (.distL e1' e2)
  | id : Step O (.app (.ret w) .id) (.ret w)
  | top : Step O (.app (.ret w) .top) (.ret (.bare w.loc))
  | unfold : Step O (.app (.ret w) .unfold) (.ret w)
  | unfoldFree : Step O (.app (.ret w) .unfoldFree) (.ret w)
  | fold : Step O (.app (.ret w) .fold) (.ret w)
  | seq : Step O (.app (.ret w) (.seq c d)) (.app (.app (.ret w) c) d)
  | andLPair : Step O (.app (.ret (.wrap (.pair c1 c2) w)) (.andL c)) (.app (.app (.ret w) c1) c)
  | andLBoth : Step O (.app (.ret (.both w1 w2)) (.andL c)) (.app (.ret w1) c)
  | andLOther : w.notPair → Step O (.app (.ret w) (.andL c)) (.app (.ret w) c)
  | andRPair : Step O (.app (.ret (.wrap (.pair c1 c2) w)) (.andR c)) (.app (.app (.ret w) c2) c)
  | andRBoth : Step O (.app (.ret (.both w1 w2)) (.andR c)) (.app (.ret w2) c)
  | andROther : w.notPair → Step O (.app (.ret w) (.andR c)) (.app (.ret w) c)
  | pair : Step O (.app (.ret w) (.pair c d)) (.ret (.wrap (.pair c d) w))
  | inl : Step O (.app (.ret w) (.inl c)) (.ret (.wrap (.inl c) w))
  | inr : Step O (.app (.ret w) (.inr c)) (.ret (.wrap (.inr c) w))
  | caseInl : Step O (.app (.ret (.wrap (.inl c) w)) (.case c1 c2)) (.app (.app (.ret w) c) c1)
  | caseInr : Step O (.app (.ret (.wrap (.inr c) w)) (.case c1 c2)) (.app (.app (.ret w) c) c2)
  | distLPair : Step O (.app (.ret (.wrap (.pair c1 c2) w)) .distL)
      (.distL (.app (.ret w) c1) (.app (.ret w) c2))
  | distLBoth : Step O (.app (.ret (.both w1 w2)) .distL) (.distL (.ret w1) (.ret w2))
  | distLInl : Step O (.distL (.ret (.wrap (.inl c) w1)) e2)
      (.app (.both (.app (.ret w1) c) e2) (.inl .id))
  | distLInr : Step O (.distL (.ret (.wrap (.inr c) w1)) e2)
      (.app (.both (.app (.ret w1) c) e2) (.inr .id))
  | fld : Step O (.app (.ret w) (.fld a c)) (.ret (.wrap (.fld a c) w))
  | typ : Step O (.app (.ret w) (.typ A c d)) (.ret (.wrap (.typ A c d) w))
  | all : Step O (.app (.ret w) (.all c d)) (.ret (.wrap (.all c d) w))
  | mu : c.okRoots blockHere = true →
      Step O (.app (.ret w) (.mu c))
        (.app (.app (.ret w) (c.psubst (PathSubst.one w.loc))) .fold)
  | projFld : Step O (.proj (.ret (.wrap (.fld a c) w)) a) (.app (.proj (.ret w) a) c)
  | projFldI : Step O (.proj (.ret (.fldI p a w)) a) (.ret w)
  | projObj : O.D_fld p a → Step O (.proj (.ret (.bare p)) a) (.ret (.bare (.sel p a)))
  | fldIDone : Step O (.fldI p a (.ret w)) (.ret (.fldI p a w))
  | snglDone : Step O (.sngl (.ret (.bare p)) e2) e2
  | selSDone : Step O (.selS (.ret (.bare p)) a) (.ret (.bare (.sel p a)))
  | bothDone : Step O (.both (.ret w1) (.ret w2)) (.ret (.both w1 w2))
  | upStart : Step O (.app (.ret w) (.up P A)) (.up (.ret w) A P.toEv)
  | downStart : Step O (.app (.ret w) (.down P A)) (.down (.ret w) A P.toEv)
  | boxStart : Step O (.app (.ret w) (.boxDown P A c)) (.box (.ret w) A c P.toEv)
  | convSelStart : Step O (.app (.ret w) (.convSel dir P q bs A)) (.conv (.ret w) P.toEv)
  | convSnglStart : Step O (.app (.ret w) (.convSngl dir P q bs)) (.conv (.ret w) P.toEv)
  | upSeal : O.D_typ y A →
      Step O (.up (.ret (.wrap (.sealed y A c) w)) A (.ret (.bare y))) (.app (.ret w) c)
  | upObj : O.D_typ y A → w.notSealed y A →
      Step O (.up (.ret w) A (.ret (.bare y))) (.ret w)
  | upTyp : Step O (.up (.ret w) A (.ret (.wrap (.typ A c d) w')))
      (.app (.up (.ret w) A (.ret w')) d)
  | downObj : O.D_typ y A → Step O (.down (.ret w) A (.ret (.bare y))) (.ret w)
  | downTyp : Step O (.down (.ret w) A (.ret (.wrap (.typ A c d) w')))
      (.down (.app (.ret w) c) A (.ret w'))
  | boxObj : O.D_typ y A →
      Step O (.box (.ret w) A c (.ret (.bare y))) (.ret (.wrap (.sealed y A c) w))
  | boxTyp : Step O (.box (.ret w) A c (.ret (.wrap (.typ A c' d') w')))
      (.box (.ret w) A (.seq c c') (.ret w'))
  | convDone : Step O (.conv (.ret w) (.ret (.bare y))) (.ret w)
  | fix : SpineSafe c = true →
      Step O (.app (.ret w) (.fix c)) (.app (.ret w) (c.subst0 (.fix c)))

end CoPDotFix
