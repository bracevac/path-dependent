import OpenedFragment.Elab

/-!
# The local clause of the pilot rule, for the fragment (GDOT-36, new)

The pilot rule of GDOT-35 (`OpenedPilot/Rule.lean`, accepted, unchanged) types a stored literal
from its opened definitions in the accepted extended judgment.  Its elaboration obligation
`Clause` was proved there for an annotation of the premise with no sealed literal term
(`pilot_def_noS`): a condition on an annotation, supplied by the caller.

Here the condition is on the **source derivation** of the premise, and the annotation is
produced.

* `fragment_opened`: **the opened premise, elaborated.**  For a derivation of the opened premise
  with no tree introduction, with the parameters of the accepted `selab_def` (alias relation,
  typed plain index evidence with its path equation, typed plain coercion into the
  declaration): one annotation of the opened definitions, at the unfolded witness for `r.b`,
  that is typed, erases exactly, has no sealed literal term, and is backed by every table that
  matches `Δ`.
* `fragment_clause`: **`Clause` from tightness and a derivation of the opened premise with no
  tree introduction.**  Its premises are on the source side.  No annotation and no property of
  an annotation is asked of the caller.
* `pdefTF`, `pdef_clause`: the same, stated on a derivation of the pilot judgment: the
  restriction of the pilot to premises with no tree introduction.
* `plitTF`, `plit_elab`: **the enclosing literal**, through the accepted `plit_of_clause`: typed
  at its recursive type, with exact erasure, backed by every table that matches the claims.

The accepted source judgment is unchanged: nothing puts a conclusion of the pilot into `SDef`,
and there is no judgment that contains the rule recursively.  The local substitution case of
GDOT-35 (`pilot_subst`) stays as it was: it transports the pilot conclusion from a transported
premise, and it does not say that the transported premise is in the fragment.
-/

namespace OpenedFragment

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open CoPDotProbe (PRel Conv)
open CoPDotAnn
open CoPDotEval (SealTab MemSeal)
open SealSource
open OpenedPilot

/-- **The opened premise, elaborated**: one annotation with the four properties, chosen before
the table. -/
theorem fragment_opened {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {b : Label}
    {T : Ty (s,x)} {ds : Defs (s,x)}
    (d : SDefs G Δ (r.sel b) (ds.substPath (r.sel b)) (T.substPath (r.sel b))) (hd : defsTF d)
    (J : PRel s) {R : PEv s} {X : Ty s} {c : Co s} (hR : PTy J G R X) (hr : R.path = r)
    (hc : CTy J G c X (.rcd (.trm b (.mu T)))) (hRp : evPlain R) (hcp : coPlain c) :
    ∃ D : ADefs s,
      DsTy J G (r.sel b) D (T.substPath (r.sel b)) ∧ D.erase = ds.substPath (r.sel b) ∧
      defsNoS D ∧ ∀ Ξ, Matches Δ Ξ → D.Backed Ξ := by
  have hP : PTy J G (.sel (.cast R c) b) (.mu T) := .sel (.cast hR hc)
  have hpath : (PEv.sel (.cast R c) b).path = r.sel b := by simp only [PEv.path, hr]
  have hU := PTy.unfold hP
  rw [hpath] at hU
  exact fselab_defs d hd J hU hpath .id
    (show evPlain (.unfold (.sel (.cast R c) b)) from ⟨hRp, hcp⟩) trivial

/-- **The local clause of the pilot rule, from the source side.**  For a tight type and a
derivation of the opened premise with no tree introduction, the elaboration obligation of the
pilot rule holds. -/
theorem fragment_clause {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {b : Label}
    {T : Ty (s,x)} {ds : Defs (s,x)} (ht : (Ty.mu T).tight = true)
    (d : SDefs G Δ (r.sel b) (ds.substPath (r.sel b)) (T.substPath (r.sel b)))
    (hd : defsTF d) :
    Clause G Δ r (.trm b (.defv (.new T ds))) (.trm b (.mu T)) := by
  intro J R X c hR hr hc hRp hcp
  obtain ⟨D, hD, he, hn, hb⟩ := fragment_opened d hd J hR hr hc hRp hcp
  exact pilot_def_noS ht hR hr hc hRp hcp hD he hn hb

/-- A derivation of the pilot judgment whose opened premise has no tree introduction. -/
def pdefTF {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {dd : Def s} {D : Dec s} :
    PDef G Δ r dd D → Prop
  | .opened _ d => defsTF d

/-- **The restriction of the pilot**: a pilot derivation whose opened premise has no tree
introduction satisfies its elaboration obligation. -/
theorem pdef_clause {s : Sig} {G : Ctx s} {Δ : SCl s} {r : Path s} {dd : Def s} {D : Dec s}
    (p : PDef G Δ r dd D) (hp : pdefTF p) : Clause G Δ r dd D := by
  match p, hp with
  | .opened ht d, hd => exact fragment_clause ht d hd

/-- The enclosing literal of such a pilot definition. -/
def plitTF {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s} : PLit G Δ t T → Prop
  | .lit p => pdefTF p

/-- **The enclosing literal has an annotation**: typed at its recursive type, with exact
erasure, backed by every table that matches the claims. -/
theorem plit_elab {s : Sig} {G : Ctx s} {Δ : SCl s} {t : Tm s} {T : Ty s}
    (p : PLit G Δ t T) (hp : plitTF p) (J : PRel s) :
    ∃ a : ATm s, TTy J G a T ∧ a.erase = t ∧ ∀ Ξ, Matches Δ Ξ → a.Backed Ξ := by
  match p, hp with
  | .lit q, hq => exact plit_of_clause J (pdef_clause q hq)

end OpenedFragment
