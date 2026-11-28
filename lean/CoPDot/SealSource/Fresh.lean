import SealStore.Static
import CoPDotStore.Substitution

/-!
# A nested literal from a body typed under a fresh self (GDOT-9)

The accepted `D-New` types a nested literal by its **opened** body: the stored body with the
literal's witness `P : μ(w. T)` substituted for the nested self.  A body annotated under a fresh
self is typed at the precise `T` and uses the self as evidence at `T`; what it needs in place of
the self is `unfold P`.  So the body that is stored is the fresh-self annotation composed with
`ESub.openRoot`, which sends the self to `unfold (var here)`:

```
(ds.esubst openRoot).esubst (one P)  =  ds.esubst (one (unfold P))
```

* `openRoot_one`, `defs_openRoot_one`: that equation.
* `sub_empty_self`: the substitution `one (unfold P)` is typed from the **empty** alias relation
  under `Γ, w :ˢ T` into any relation `J` over `Γ`.  The fresh body is annotated at the empty
  relation; no reflexivity of `J` is needed.
* `new_fresh`: `D-New` for the stored body `ds.esubst openRoot`, from tightness, the witness and
  a typing of `ds` under the fresh self.  `D-New` itself is unchanged.
* `stored_body_backed`, `stored_body_erase`: the adjustment keeps backing by the same table and
  the erasure.

No seal metadata is reconstructed: the fresh-self annotation is already un-opened.

Provenance: the six statements and their proofs are Codex's, from
`notes-gdot/audits/GDOT8NestedOpening.lean`, where they were checked against the accepted
`probes/guarded-source/`.  They are copied here with the namespace changed.
-/

namespace SealSource

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm)
open CoPDotProbe (PRel)
open CoPDotAnn CoPDotStore CoPDotEval SealPaths SealStore

/-- A stored nested body must unfold its own witness before using the precise self. -/
theorem openRoot_one {s : Sig} (P : PEv s) :
    (ESub.openRoot : ESub (s,x) (s,x)).comp (ESub.one P) = ESub.one (.unfold P) := by
  apply ESub.ext
  intro y
  cases y <;> rfl

theorem defs_openRoot_one {s : Sig} (ds : ADefs (s,x)) (P : PEv s) :
    (ds.esubst ESub.openRoot).esubst (ESub.one P) = ds.esubst (ESub.one (.unfold P)) := by
  rw [ADefs.esubst_esubst, openRoot_one]

/-- The opening substitution is typed from the empty alias relation: no reflexivity of `J`. -/
theorem sub_empty_self {s : Sig} {J : PRel s} {G : Ctx s} {T : Ty (s,x)} {P : PEv s}
    (hP : PTy J G P (.mu T)) :
    SubTyped (ESub.one (.unfold P)) (fun _ _ => False) (G.consSelf T) J G where
  var := by
    intro y
    cases y with
    | here =>
        show PTy J G (.unfold P) (T.subst (ESub.one (.unfold P)).paths)
        rw [ESub.one_paths]
        exact PTy.unfold hP
    | there y =>
        show PTy J G (.var y) ((G.lookup y).weaken.subst (ESub.one (.unfold P)).paths)
        rw [ESub.one_paths]
        change PTy J G (.var y) ((G.lookup y).weaken.substPath P.path)
        rw [Ty.weaken_substPath]
        exact .var
  rel := fun _ _ h => False.elim h

/-- **`D-New` from a body typed under a fresh self.**  The stored body is the fresh-self body
adjusted by `openRoot`. -/
theorem new_fresh {s : Sig} {J : PRel s} {G : Ctx s} {r : Path s} {b : Label}
    {T : Ty (s,x)} {ds : ADefs (s,x)} {P : PEv s}
    (ht : (Ty.mu T).tight = true) (hP : PTy J G P (.mu T)) (hp : P.path = r.sel b)
    (hds : DsTy (fun _ _ => False) (G.consSelf T) (.var .here) ds T) :
    DTy J G r (.new b T (ds.esubst ESub.openRoot) P) (.trm b (.mu T)) := by
  apply DTy.new ht hP hp
  rw [defs_openRoot_one]
  have h := hds.esubst (sub_empty_self hP)
  rw [ESub.one_paths] at h
  change DsTy J G P.path (ds.esubst (ESub.one (.unfold P))) (T.substPath P.path) at h
  rw [hp] at h
  exact h

/-- The adjustment keeps backing by the same table. -/
theorem stored_body_backed {s : Sig} {ds : ADefs (s,x)} {Ξ : SealTab (s,x)}
    (h : ds.Backed Ξ) : (ds.esubst ESub.openRoot).Backed Ξ :=
  defsBacked_esubst ds (sealSub_openRoot Ξ) h

/-- The adjustment keeps the erasure. -/
theorem stored_body_erase {s : Sig} (ds : ADefs (s,x)) :
    (ds.esubst ESub.openRoot).erase = ds.erase := by
  rw [ADefs.erase_esubst, ESub.openRoot_paths, PDot.Source.Defs.subst_ofRename,
    PDot.Source.Defs.rename_id]

end SealSource
