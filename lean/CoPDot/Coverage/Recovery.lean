import Coverage.Image

/-!
# The observable source, the relation `⇝`, the readback and `≈` (GDOT-67, new)

Definitions only.  `coverage-contract.md` 3.3.  Everything here is on syntax.  Nothing mentions
a typing judgment, a context or a derivation.

* `GTm.eraseSkip`: the transcription of the artifact's `erase_tm` (`drop_skips.v:11-60`) on the
  fragment: every `skip` is deleted; types are kept as they are.
* `GTm.down`, the contract's `e↓`: every type definition `tysyn T` becomes
  `tysyn (embed T.erase)`; everything else is kept.  `GTm.noSkip`: no `skip`.
  `GTy.noLater`, `GTm.plainDefs`: no `later` in a type; no `later` inside a type-definition body.
* `IsPathTm`: a path term, `path2tm p`.
* `Tr`, `TrDs`, `TrD`: **the relation `⇝`** on terms, definition lists and definitions.  Its
  rules are (V) `path`, (λ) `lam`, (ν) `obj`, (@) `app`, (let) `lett`, (π) `proj`; the
  annotations `S`, `T` of a function and of a literal are arbitrary; `App`, `Proj` are the
  functions of `Coverage/Image.lean`.  It has no rule for `skip`.
* `back`, `backV`, `backDs`, `backD`, `backR`: **the readback**.  It forgets annotations, reads
  a `let` as a β-redex, keeps the order of a definition list, and returns a type definition
  without `later`.
* `Eqv`, `EqvDs`, `EqvD`: **the equivalence `≈`**: reflexivity, symmetry, transitivity, the
  congruences for function values, objects, applications and projections, and the four naming
  equations `n1` to `n4`, each with its side condition and with the weakening of the part that
  moves under the new binder.  There is no congruence for `skip`: the contract states `≈` for
  terms with no `skip`.  It contains no β-step and no other replacement.
-/

namespace Coverage

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit

/-! ## What of the source is observed -/

mutual
/-- The artifact's `erase_tm` on the fragment: `skip` is deleted. -/
def GTm.eraseSkip : GTm s → GTm s
  | .tv v => .tv v.eraseSkip
  | .app e₁ e₂ => .app e₁.eraseSkip e₂.eraseSkip
  | .proj e l => .proj e.eraseSkip l
  | .skip e => e.eraseSkip
def GVl.eraseSkip : GVl s → GVl s
  | .var x => .var x
  | .abs e => .abs e.eraseSkip
  | .obj ds => .obj ds.eraseSkip
def GDm.eraseSkip : GDm s → GDm s
  | .tysyn T => .tysyn T
  | .fn e => .fn e.eraseSkip
  | .ob ds => .ob ds.eraseSkip
  | .pt p => .pt p
def GDms.eraseSkip : GDms s → GDms s
  | .nil => .nil
  | .cons l d ds => .cons l d.eraseSkip ds.eraseSkip
end

mutual
/-- **`e↓`**: the laters inside type-definition bodies are erased; everything else is kept. -/
def GTm.down : GTm s → GTm s
  | .tv v => .tv v.down
  | .app e₁ e₂ => .app e₁.down e₂.down
  | .proj e l => .proj e.down l
  | .skip e => .skip e.down
def GVl.down : GVl s → GVl s
  | .var x => .var x
  | .abs e => .abs e.down
  | .obj ds => .obj ds.down
def GDm.down : GDm s → GDm s
  | .tysyn T => .tysyn (embed T.erase)
  | .fn e => .fn e.down
  | .ob ds => .ob ds.down
  | .pt p => .pt p
def GDms.down : GDms s → GDms s
  | .nil => .nil
  | .cons l d ds => .cons l d.down ds.down
end

mutual
/-- No `skip`. -/
def GTm.noSkip : GTm s → Bool
  | .tv v => v.noSkip
  | .app e₁ e₂ => e₁.noSkip && e₂.noSkip
  | .proj e _ => e.noSkip
  | .skip _ => false
def GVl.noSkip : GVl s → Bool
  | .var _ => true
  | .abs e => e.noSkip
  | .obj ds => ds.noSkip
def GDm.noSkip : GDm s → Bool
  | .tysyn _ => true
  | .fn e => e.noSkip
  | .ob ds => ds.noSkip
  | .pt _ => true
def GDms.noSkip : GDms s → Bool
  | .nil => true
  | .cons _ d ds => d.noSkip && ds.noSkip
end

mutual
/-- No `later` in a type. -/
def GTy.noLater : GTy s → Bool
  | .top => true
  | .bot => true
  | .rcd D => GDec.noLater D
  | .and T U => GTy.noLater T && GTy.noLater U
  | .sel _ _ => true
  | .mu T => GTy.noLater T
  | .all S T => GTy.noLater S && GTy.noLater T
  | .sngl _ => true
  | .later _ => false
def GDec.noLater : GDec s → Bool
  | .typ _ S U => GTy.noLater S && GTy.noLater U
  | .trm _ T => GTy.noLater T
end

mutual
/-- No `later` inside a type-definition body. -/
def GTm.plainDefs : GTm s → Bool
  | .tv v => v.plainDefs
  | .app e₁ e₂ => e₁.plainDefs && e₂.plainDefs
  | .proj e _ => e.plainDefs
  | .skip e => e.plainDefs
def GVl.plainDefs : GVl s → Bool
  | .var _ => true
  | .abs e => e.plainDefs
  | .obj ds => ds.plainDefs
def GDm.plainDefs : GDm s → Bool
  | .tysyn T => GTy.noLater T
  | .fn e => e.plainDefs
  | .ob ds => ds.plainDefs
  | .pt _ => true
def GDms.plainDefs : GDms s → Bool
  | .nil => true
  | .cons _ d ds => d.plainDefs && ds.plainDefs
end

/-- A path term: a term `path2tm p`. -/
def IsPathTm (e : GTm s) : Prop := ∃ p : Path s, e = path2tm p

/-! ## The relation `⇝` -/

mutual
/-- **`e ⇝ t`**: `t` is an ANF form of `e` with annotations.  No rule for `skip`. -/
inductive Tr : {s : Sig} → GTm s → Tm s → Prop where
  /-- (V) -/
  | path {s : Sig} {p : Path s} : Tr (path2tm p) (.path p)
  /-- (λ), for any annotation `S`. -/
  | lam {s : Sig} {e : GTm (s,x)} {t : Tm (s,x)} {S : Ty s} :
      Tr e t → Tr (.tv (.abs e)) (.val (.lam S t))
  /-- (ν), for any annotation `T`. -/
  | obj {s : Sig} {ds : GDms (s,x)} {L : List (Def (s,x))} {T : Ty (s,x)} :
      TrDs ds L → Tr (.tv (.obj ds)) (.val (.new T (toDefs L)))
  /-- (@) -/
  | app {s : Sig} {e₁ e₂ : GTm s} {t₁ t₂ : Tm s} :
      Tr e₁ t₁ → Tr e₂ t₂ → Tr (.app e₁ e₂) (App t₁ t₂)
  /-- (let) -/
  | lett {s : Sig} {e : GTm s} {t : Tm s} {u : GTm (s,x)} {u' : Tm (s,x)} :
      Tr e t → Tr u u' → Tr (.app (.tv (.abs u)) e) (.lett t u')
  /-- (π) -/
  | proj {s : Sig} {e : GTm s} {t : Tm s} {a : Label} : Tr e t → Tr (.proj e a) (Proj t a)
/-- Definition lists, member by member, in order: the gDOT list against the list whose `toDefs`
has the first definition oldest. -/
inductive TrDs : {s : Sig} → GDms s → List (Def s) → Prop where
  | nil {s : Sig} : TrDs (.nil : GDms s) []
  | cons {s : Sig} {l : Label} {d : GDm s} {d' : Def s} {ds : GDms s} {L : List (Def s)} :
      TrD l d d' → TrDs ds L → TrDs (.cons l d ds) (d' :: L)
/-- Definitions. -/
inductive TrD : {s : Sig} → Label → GDm s → Def s → Prop where
  | tysyn {s : Sig} {A : Label} {T : GTy s} : TrD A (.tysyn T) (.typ A T.erase)
  | fn {s : Sig} {a : Label} {e : GTm (s,x)} {t : Tm (s,x)} {S : Ty s} :
      Tr e t → TrD a (.fn e) (.trm a (.defv (.lam S t)))
  | ob {s : Sig} {a : Label} {ds : GDms (s,x)} {L : List (Def (s,x))} {T : Ty (s,x)} :
      TrDs ds L → TrD a (.ob ds) (.trm a (.defv (.new T (toDefs L))))
  | pt {s : Sig} {a : Label} {p : Path s} : TrD a (.pt p) (.trm a (.defp p))
end

/-! ## The readback -/

/-- A definition at the end of a list. -/
def GDms.snoc : GDms s → Label → GDm s → GDms s
  | .nil, l, d => .cons l d .nil
  | .cons l' d' ds, l, d => .cons l' d' (ds.snoc l d)

/-- A value as a definition: `dpt (pv v)`. -/
def GVl.toDm : GVl s → GDm s
  | .var x => .pt (.var x)
  | .abs e => .fn e
  | .obj ds => .ob ds

mutual
/-- **The readback** of a term of the pinned syntax. -/
def back : Tm s → GTm s
  | .path p => path2tm p
  | .app p q => .app (path2tm p) (path2tm q)
  | .lett t u => .app (.tv (.abs (back u))) (back t)
  | .val v => .tv (backV v)
def backV : Val s → GVl s
  | .lam _ t => .abs (back t)
  | .new _ ds => .obj (backDs ds)
def backD : Def s → GDm s
  | .typ _ V => .tysyn (embed V)
  | .trm _ r => backR r
/-- The order is kept: the oldest definition first. -/
def backDs : Defs s → GDms s
  | .nil => .nil
  | .cons ds d => (backDs ds).snoc d.label (backD d)
def backR : Rhs s → GDm s
  | .defp p => .pt p
  | .defv v => (backV v).toDm
end

/-! ## The equivalence `≈` -/

mutual
/-- **`e₁ ≈ e₂`**: equal up to naming a subterm of an application or of a projection by a
β-redex. -/
inductive Eqv : {s : Sig} → GTm s → GTm s → Prop where
  | refl {s : Sig} {e : GTm s} : Eqv e e
  | symm {s : Sig} {e₁ e₂ : GTm s} : Eqv e₁ e₂ → Eqv e₂ e₁
  | trans {s : Sig} {e₁ e₂ e₃ : GTm s} : Eqv e₁ e₂ → Eqv e₂ e₃ → Eqv e₁ e₃
  | abs {s : Sig} {e₁ e₂ : GTm (s,x)} : Eqv e₁ e₂ → Eqv (.tv (.abs e₁)) (.tv (.abs e₂))
  | obj {s : Sig} {ds₁ ds₂ : GDms (s,x)} :
      EqvDs ds₁ ds₂ → Eqv (.tv (.obj ds₁)) (.tv (.obj ds₂))
  | app {s : Sig} {e₁ e₁' e₂ e₂' : GTm s} :
      Eqv e₁ e₁' → Eqv e₂ e₂' → Eqv (.app e₁ e₂) (.app e₁' e₂')
  | proj {s : Sig} {e e' : GTm s} {a : Label} : Eqv e e' → Eqv (.proj e a) (.proj e' a)
  /-- (N1): the function of an application at a path is named. -/
  | n1 {s : Sig} {e₁ : GTm s} {p : Path s} : ¬ IsPathTm e₁ →
      Eqv (.app e₁ (path2tm p))
        (.app (.tv (.abs (.app (.tv (.var .here)) (path2tm p.weaken)))) e₁)
  /-- (N2): the argument of an application of a path is named. -/
  | n2 {s : Sig} {e₂ : GTm s} {p : Path s} : ¬ IsPathTm e₂ →
      Eqv (.app (path2tm p) e₂)
        (.app (.tv (.abs (.app (path2tm p.weaken) (.tv (.var .here))))) e₂)
  /-- (N3): both parts of an application are named; `.there .here` is the outer new variable. -/
  | n3 {s : Sig} {e₁ e₂ : GTm s} : ¬ IsPathTm e₁ → ¬ IsPathTm e₂ →
      Eqv (.app e₁ e₂)
        (.app (.tv (.abs (.app
          (.tv (.abs (.app (.tv (.var (.there .here))) (.tv (.var .here))))) e₂.weaken))) e₁)
  /-- (N4): the subject of a projection is named. -/
  | n4 {s : Sig} {e : GTm s} {a : Label} : ¬ IsPathTm e →
      Eqv (.proj e a) (.app (.tv (.abs (.proj (.tv (.var .here)) a))) e)
/-- `≈` on definition lists: the same labels in the same order. -/
inductive EqvDs : {s : Sig} → GDms s → GDms s → Prop where
  | nil {s : Sig} : EqvDs (.nil : GDms s) .nil
  | cons {s : Sig} {l : Label} {d₁ d₂ : GDm s} {ds₁ ds₂ : GDms s} :
      EqvD d₁ d₂ → EqvDs ds₁ ds₂ → EqvDs (.cons l d₁ ds₁) (.cons l d₂ ds₂)
/-- `≈` on definitions.  A type definition and a path are related to themselves only. -/
inductive EqvD : {s : Sig} → GDm s → GDm s → Prop where
  | tysyn {s : Sig} {T : GTy s} : EqvD (.tysyn T) (.tysyn T)
  | fn {s : Sig} {e₁ e₂ : GTm (s,x)} : Eqv e₁ e₂ → EqvD (.fn e₁) (.fn e₂)
  | ob {s : Sig} {ds₁ ds₂ : GDms (s,x)} : EqvDs ds₁ ds₂ → EqvD (.ob ds₁) (.ob ds₂)
  | pt {s : Sig} {p : Path s} : EqvD (.pt p) (.pt p)
end

end Coverage
