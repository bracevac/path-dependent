import AllocSubst.Instances

/-!
# Weakening, narrowing and the allocation variable, for the outer judgments (GDOT-41, new)

Three structural facts about the accepted outer judgments `GTy`, `GSub`, `GDef`, `GDefs`
(`OpenedAlloc/Rules.lean`, unchanged).  **Each is an instance of the accepted theorem on path
substitution** of GDOT-40 (`AllocSubst.sb_gty` and its companions): no new induction over the
rules.

* **Weakening** (`gweaken`, `gweakenSub`, `gweakenDefs`, `gweakenSelf`, `gweakenSubSelf`): the
  substitution is the weakening renaming.  The image of a variable is the variable, at its
  weakened declaration (`gctx_wk`, `gctx_wkSelf`); an older claim is found at its weakened path,
  whatever the new variable claims (`clSub_wk`).  So the target environment may carry **any
  claims at the new variable**: this is what a store uses when a later allocation adds the claims
  of a tree.
* **Narrowing** (`gnarrowCore`, `gnarrow`): the substitution is the identity.  The image of the
  newest variable is itself, at the old declaration by subsumption (`gctx_narrow`); the claims
  are unchanged (`clSub_id`).
* **A precise self as the allocation variable** (`gselfVar`, `gselfVarDefs`): the identity
  again.  The self at `T` becomes the variable at `μ(z. T)`, read by unfolding
  (`gctx_selfVar`); the claims are unchanged.

Nothing here is a rule.  Nothing is assumed about a term beyond its derivation.
-/

namespace OuterStore

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Repl)
open SealSource
open SrcWeaken (old_claims)
open SrcSubst (ClSub)
open RelBounds (open_lift)
open OpenedRec
open OpenedAlloc
open AllocSubst

/-- The weakening renaming, as a path substitution. -/
abbrev wkS {s : Sig} : PathSubst s (s,x) := PathSubst.ofRename (Rename.succ (k := .var))

/-- The identity, as a path substitution. -/
abbrev idS {s : Sig} : PathSubst s s := PathSubst.ofRename Rename.id

/-! ## Syntax under the two substitutions -/

theorem ty_wk (T : Ty s) : T.subst wkS = T.weaken := PDot.Source.Ty.subst_ofRename T _

theorem tm_wk (e : Tm s) : e.subst wkS = e.weaken := PDot.Source.Tm.subst_ofRename e _

theorem defs_wk (ds : Defs s) : ds.subst wkS = ds.weaken := PDot.Source.Defs.subst_ofRename ds _

theorem path_wk (p : Path s) : p.subst wkS = p.weaken := Path.subst_ofRename p _

theorem ty_id (T : Ty s) : T.subst idS = T := PDot.Source.Ty.subst_ofRename_id T

theorem tm_id (e : Tm s) : e.subst idS = e := by
  rw [PDot.Source.Tm.subst_ofRename, PDot.Source.Tm.rename_id]

theorem defs_id (ds : Defs s) : ds.subst idS = ds := by
  rw [PDot.Source.Defs.subst_ofRename, PDot.Source.Defs.rename_id]

theorem path_id (p : Path s) : p.subst idS = p := by
  rw [Path.subst_ofRename, Path.rename_id]

/-- A subtyping derivation at equal types. -/
def gsubCast {s : Sig} {G : Ctx s} {Δ : SCl s} {S S' U U' : Ty s} (e₁ : S = S') (e₂ : U = U')
    (h : GSub G Δ S U) : GSub G Δ S' U' := e₁ ▸ e₂ ▸ h

/-- A definitions derivation at equal indices. -/
def gdefsCast {s : Sig} {G : Ctx s} {Δ : SCl s} {r r' : Path s} {ds ds' : Defs s} {T T' : Ty s}
    (e₀ : r = r') (e₁ : ds = ds') (e₂ : T = T') (h : GDefs G Δ r ds T) : GDefs G Δ r' ds' T' :=
  e₀ ▸ e₁ ▸ e₂ ▸ h

/-! ## Weakening -/

section
variable {s : Sig} {G : Ctx s} {Δ : SCl s}

/-- **The images under weakening, past a variable binder**: each variable, at its weakened
declaration, in any claim environment. -/
def gctx_wk (G : Ctx s) (W : Ty s) (Δ' : SCl (s,x)) : GCtxSub wkS G (G.cons W) Δ' := fun y =>
  gretype (ty_wk (G.lookup y)).symm (.ty_var rfl)

/-- **The images under weakening, past a precise self.** -/
def gctx_wkSelf (G : Ctx s) (T : Ty (s,x)) (Δ' : SCl (s,x)) :
    GCtxSub wkS G (G.consSelf T) Δ' := fun y =>
  gretype (ty_wk (G.lookup y)).symm (.ty_var rfl)

/-- **Claims under weakening**: an older claim is found at its weakened path with its weakened
bounds, whatever the new variable claims. -/
theorem clSub_wk (Δ : SCl s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) :
    ClSub wkS Δ (Δ.cons N) := by
  intro p A L U h
  rw [path_wk, ty_wk, ty_wk]
  have e := old_claims Δ N p A
  rw [h] at e
  exact e

/-- **Weakening of a term typing**, past a variable with any declaration and any claims. -/
def gweaken (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) {e : Tm s}
    {U : Ty s} (d : GTy G Δ e U) : GTy (G.cons W) (Δ.cons N) e.weaken U.weaken :=
  gtm_cast (tm_wk e) (ty_wk U) (sb_gty d wkS (gctx_wk G W _) (clSub_wk Δ N))

/-- **Weakening of subtyping.** -/
def gweakenSub (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x))) {S U : Ty s}
    (d : GSub G Δ S U) : GSub (G.cons W) (Δ.cons N) S.weaken U.weaken :=
  gsubCast (ty_wk S) (ty_wk U) (sb_gsub d wkS (gctx_wk G W _) (clSub_wk Δ N))

/-- **Weakening of a definition list.** -/
def gweakenDefs (W : Ty s) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {r : Path s} {ds : Defs s} {T : Ty s} (d : GDefs G Δ r ds T) :
    GDefs (G.cons W) (Δ.cons N) r.weaken ds.weaken T.weaken :=
  gdefsCast (path_wk r) (defs_wk ds) (ty_wk T)
    (sb_gdefs d wkS (gctx_wk G W _) (clSub_wk Δ N))

/-- **Weakening of a term typing past a precise self.** -/
def gweakenSelf (T : Ty (s,x)) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {e : Tm s} {U : Ty s} (d : GTy G Δ e U) : GTy (G.consSelf T) (Δ.cons N) e.weaken U.weaken :=
  gtm_cast (tm_wk e) (ty_wk U) (sb_gty d wkS (gctx_wkSelf G T _) (clSub_wk Δ N))

/-- **Weakening of subtyping past a precise self.** -/
def gweakenSubSelf (T : Ty (s,x)) (N : Path (s,x) → Label → Option (Ty (s,x) × Ty (s,x)))
    {S U : Ty s} (d : GSub G Δ S U) : GSub (G.consSelf T) (Δ.cons N) S.weaken U.weaken :=
  gsubCast (ty_wk S) (ty_wk U) (sb_gsub d wkS (gctx_wkSelf G T _) (clSub_wk Δ N))

end

/-! ## Narrowing -/

section
variable {s : Sig} {G : Ctx s}

/-- **Claims under the identity.** -/
theorem clSub_id (Δ : SCl s) : ClSub idS Δ Δ := by
  intro p A L U h
  rw [path_id, ty_id, ty_id]
  exact h

/-- **The images under the identity, from a declaration to a smaller one**: the newest variable
has the old declaration by subsumption. -/
def gctx_narrow {S S' : Ty s} {Δ' : SCl (s,x)}
    (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) : GCtxSub idS (G.cons S) (G.cons S') Δ' :=
  fun y =>
    match y with
    | .here => gretype (ty_id _).symm (.ty_sub (.ty_var rfl) hs)
    | .there _ => gretype (ty_id _).symm (.ty_var rfl)

/-- **Narrowing of a term typing**, in any claim environment of the extended scope. -/
def gnarrowCore {S S' : Ty s} {Δ' : SCl (s,x)} {e : Tm (s,x)} {U : Ty (s,x)}
    (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) (d : GTy (G.cons S) Δ' e U) :
    GTy (G.cons S') Δ' e U :=
  gtm_cast (tm_id e) (ty_id U) (sb_gty d idS (gctx_narrow hs) (clSub_id Δ'))

/-- **Narrowing of subtyping.** -/
def gnarrowSubCore {S S' : Ty s} {Δ' : SCl (s,x)} {T U : Ty (s,x)}
    (hs : GSub (G.cons S') Δ' S'.weaken S.weaken) (d : GSub (G.cons S) Δ' T U) :
    GSub (G.cons S') Δ' T U :=
  gsubCast (ty_id T) (ty_id U) (sb_gsub d idS (gctx_narrow hs) (clSub_id Δ'))

/-- **Narrowing under a parameter**: the comparison is in the outer scope. -/
def gnarrow {Δ : SCl s} {S S' : Ty s} {e : Tm (s,x)} {U : Ty (s,x)} (hs : GSub G Δ S' S)
    (d : GTy (G.cons S) Δ.lift e U) : GTy (G.cons S') Δ.lift e U :=
  gnarrowCore (gweakenSub S' (fun _ _ => none) hs) d

/-- **Narrowing of subtyping under a parameter.** -/
def gnarrowSub {Δ : SCl s} {S S' : Ty s} {T U : Ty (s,x)} (hs : GSub G Δ S' S)
    (d : GSub (G.cons S) Δ.lift T U) : GSub (G.cons S') Δ.lift T U :=
  gnarrowSubCore (gweakenSub S' (fun _ _ => none) hs) d

end

/-! ## A precise self as the allocation variable -/

section
variable {s : Sig} {G : Ctx s} {T : Ty (s,x)} {Δ' : SCl (s,x)}

/-- **The images under the identity, from a precise self to the allocation variable**: the
variable is at `μ(z. T)`, and its unfolding at itself is `T`. -/
def gctx_selfVar (G : Ctx s) (T : Ty (s,x)) (Δ' : SCl (s,x)) :
    GCtxSub idS (G.consSelf T) (G.cons (.mu T)) Δ' := fun y =>
  match y with
  | .here =>
      gretype ((open_lift T).trans (ty_id T).symm)
        (.ty_rec_elim (T := T.rename (Rename.succ (k := .var)).lift) (.ty_var rfl))
  | .there _ => gretype (ty_id _).symm (.ty_var rfl)

/-- **A term typed under a precise self is typed under the allocation variable.** -/
def gselfVar {e : Tm (s,x)} {U : Ty (s,x)} (d : GTy (G.consSelf T) Δ' e U) :
    GTy (G.cons (.mu T)) Δ' e U :=
  gtm_cast (tm_id e) (ty_id U) (sb_gty d idS (gctx_selfVar G T Δ') (clSub_id Δ'))

/-- **Definitions typed under a precise self are typed under the allocation variable.** -/
def gselfVarDefs {r : Path (s,x)} {ds : Defs (s,x)} {W : Ty (s,x)}
    (d : GDefs (G.consSelf T) Δ' r ds W) : GDefs (G.cons (.mu T)) Δ' r ds W :=
  gdefsCast (path_id r) (defs_id ds) (ty_id W)
    (sb_gdefs d idS (gctx_selfVar G T Δ') (clSub_id Δ'))

end

end OuterStore
