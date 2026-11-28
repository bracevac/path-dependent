import CovProof.Instances
import CovAnd.Contracts

/-!
# Completed structural maps and example derivations of the extended fragment (GDOT-70, new)

**Nothing here proves a general coverage contract.**  What is complete in this module:

* `inclusion : Inclusion` and `sourceFidelity : SourceFidelity`, from the structural maps of
  `CovAnd/Include.lean` and the forgetting maps of `CovAnd/Marked.lean`.
* `c1gNPa`, `c1gNSa`, `c1gJa`, `r1a`, `r2a`, `r2₀a`: the contracts whose types are the frozen
  types, by the accepted inhabitants of `probes/coverage-proof/`.
* **The two frozen example derivations**, through the inclusion: `D_cyc_a`, `D_ret_a`, with
  their exact images (`D_cyc_a_img`, `D_ret_a_img`) and the same gDOT terms and types.  The
  maps `cycTyped`, …, `retRecovered` give their typing, safety and recovery **from** inhabitants
  of the general contracts of the extended fragment; none is supplied.
* **The list witness**: `D_list_a : F1atop .nil Bench.LW.progE Bench.LW.R0`, with
  `D_list_a_img : D_list_a.img = ListIface.prog` by `rfl`, and `listWitness : ListWitness`.
  The derivation is the one of `Bench/ListWitness.lean`: its pieces without hypothesis are
  transported by the inclusion, and the two judgments that were hypotheses there are derived by
  the added rule from the two chains of each, transported:

  ```lean
  OSpa.and (incOSp (cellX ..)) (incOSp (cellY ..))     -- the cell that cons returns
  OSpa.and (incOSp (nilX ..)) (incOSp (nilY ..))       -- the argument lists.nil
  ```

  No hypothesis: `Bench.LW.CellHyp` and `Bench.LW.NilHyp`, which are about the frozen class
  O⁺ and have no derivation, are not used.

The list witness is one derivation of the extended fragment.  It says nothing about the frozen
contract `GDOT69.ListMembership`, which stays open, and it does not show that the extended
fragment has more program images than the frozen one.
-/

namespace CovAnd

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs)
open SealSource
open RuleAudit
open Coverage
open Coverage.Instances (ctxStrip_refl cyc_e ret_e D_cyc D_ret D_cyc_img D_ret_img)
open ListIface (LA LList LBool LT lIsEmpty lHead lTail lNil lCons lTrue lFalse lLoop up)
open Bench.LW

/-! ## Inclusion and source fidelity -/

/-- **The frozen fragment is included in the extended one**, with the same images. -/
def inclusion : Inclusion where
  op := incOP
  os := incOS
  osp := incOSp
  f1 := incF1
  mems := incMems
  img := incF1_img
  decs := incMems_decs
  defs := incMems_defs

/-- **Every derivation of the extended fragment forgets to a transcribed derivation.** -/
def sourceFidelity : SourceFidelity where
  op := OPa.forget
  os := OSa.forget
  osp := OSpa.forget
  f1 := F1a.forget
  mems := Memsa.forget

/-! ## The contracts whose types are the frozen types -/

def c1gNPa : C1gNPa := CovProof.c1gNP
def c1gNSa : C1gNSa := CovProof.c1gNS
def c1gJa : C1gJa := CovProof.c1gJ
theorem r1a : R1a := CovProof.r1
theorem r2a : R2a := CovProof.r2
theorem r2₀a : R2₀a := CovProof.r2₀

/-! ## The two frozen example derivations, through the inclusion -/

/-- The derivation of the cyclic-method program, in the extended fragment: the same gDOT term
and type. -/
def D_cyc_a : F1atop GCtx.nil cyc_e .top := incF1 D_cyc

/-- The derivation of the nested returned cyclic object, in the extended fragment. -/
def D_ret_a : F1atop GCtx.nil ret_e .top := incF1 D_ret

/-- **Its image is the accepted cyclic-method program.** -/
theorem D_cyc_a_img : D_cyc_a.img = SealSourceOld.Examples.cyc_prog :=
  (incF1_img D_cyc).trans D_cyc_img

/-- **Its image is the accepted program of the nested returned cyclic object.** -/
theorem D_ret_a_img : D_ret_a.img = NestedValues.Interface.ret_prog :=
  (incF1_img D_ret).trans D_ret_img

/-- It forgets to the transcribed derivation of the frozen one. -/
theorem D_cyc_a_forget : D_cyc_a.forget = D_cyc.forget := incF1_forget D_cyc

theorem D_ret_a_forget : D_ret_a.forget = D_ret.forget := incF1_forget D_ret

/-! ### From the general contracts of the extended fragment

Complete maps; no general contract is supplied. -/

def cycTyped (c1 : C1a) (Δ : SCl []) : STy Ctx.nil Δ SealSourceOld.Examples.cyc_prog .top :=
  D_cyc_a_img ▸ c1 GCtx.nil _ _ D_cyc_a Δ

def retTyped (c1 : C1a) (Δ : SCl []) : STy Ctx.nil Δ NestedValues.Interface.ret_prog .top :=
  D_ret_a_img ▸ c1 GCtx.nil _ _ D_ret_a Δ

theorem cycSafe (c3 : C3a) : SafeImage SealSourceOld.Examples.cyc_prog .top := by
  rw [← D_cyc_a_img]
  exact c3 _ _ D_cyc_a

theorem retSafe (c3 : C3a) : SafeImage NestedValues.Interface.ret_prog .top := by
  rw [← D_ret_a_img]
  exact c3 _ _ D_ret_a

theorem cycTr (c2 : C2a) : Tr cyc_e SealSourceOld.Examples.cyc_prog := by
  rw [← D_cyc_a_img]
  exact c2 _ _ _ _ _ D_cyc_a

theorem retTr (c2 : C2a) : Tr ret_e NestedValues.Interface.ret_prog := by
  rw [← D_ret_a_img]
  exact c2 _ _ _ _ _ D_ret_a

/-- Recovery without erasure: neither term has a `skip` or a later inside a type definition. -/
theorem cycRecovered (c2 : C2a) : Eqv (back SealSourceOld.Examples.cyc_prog) cyc_e :=
  CovProof.r2₀ cyc_e _ rfl (cycTr c2)

theorem retRecovered (c2 : C2a) : Eqv (back NestedValues.Interface.ret_prog) ret_e :=
  CovProof.r2₀ ret_e _ rfl (retTr c2)

/-! ## The list witness -/

section
variable {t : Sig}

/-- The body of `cons`: the cell at the intersection, by the added rule. -/
def consBodyA (Γ : GCtx t) (u : Av (((t,x),x),x)) (hb : u (.there (.there .here)) = false)
    (hl : u (.there .here) = false) (Θ : GCl (((t,x),x),x)) :
    F1a (((Γ.cons (.mu gBoolC)).consSelf gModC).cons gTParam) u Θ consE (gCons1 p1 p0) :=
  .lam (ctxStrip_refl _)
    (.lam (ctxStrip_refl _)
      (.obj (T := gCellC) (I := []) (ks := .nil)
        (incMems (cellMems _ Γ gModC _ _ hb rfl rfl rfl _ _))
        (.and (incOSp (cellX Γ _ hl _)) (incOSp (cellY Γ gModC _ _)))))

/-- The definitions of the list module. -/
def modMemsA (n : Nat) (Γ : GCtx t) (ud ub : Av ((t,x),x)) (hb : ub (.there .here) = false)
    (hl : ub .here = false) (ΘO ΘJ : GCl ((t,x),x)) :
    Memsa n ((Γ.cons (.mu gBoolC)).consSelf (.later gModC)) ud ub ΘO ΘJ modDms gModC []
      modKids :=
  .plain (A := LList) (V := gBody bq lq) (L := gBody bq lq) (U := .later (gBody bq lq))
    .addLater .refl
    (.stored (b := lNil) (T' := gNilC) (T'' := .mu gNilC) (I' := []) (ks' := .nil)
      (incMems (nilMems n Γ (.later gModC) _ _ ((CovProof.keep_there _ ub _).trans hb) _ _))
      (.ofO .refl)
      (.fn (a := lCons) (Γ' := (Γ.cons (.mu gBoolC)).consSelf gModC) (T₁ := gTParam)
        (T₂ := gCons1 p1 p0) (.consSelf (ctxStrip_refl _) .later)
        (consBodyA Γ ub.lift hb hl ΘO.lift)
        .refl .nil rfl)
      rfl)
    rfl

/-- `let xs = c2 lists.nil in xs.head e`: the argument at the intersection, by the added
rule. -/
def d4A (Γ : GCtx t) (u : Av ((((((t,x),x),x),x),x),x))
    (hl : u (.there (.there (.there (.there .here)))) = false)
    (hu : u (.there (.there (.there .here))) = false)
    (he : u (.there (.there .here)) = false) (hc : u .here = false)
    (Θ : GCl ((((((t,x),x),x),x),x),x)) : F1a (G6 Γ) u Θ rest4E R0 :=
  .lett (T₁ := gListOf p4 (.sel p3 LT)) (T₂ := R0) (ctxStrip_refl _)
    (incF1 (d5 Γ u.lift hl hu he rfl Θ.lift))
    (.appP (T₁ := gListOf p4 (.sel p3 LT)) (T₂ := gListOf (up p4) (.sel (up p3) LT))
      (p₂ := p4.sel lNil) (.path (p := p0) (.var hc rfl))
      (.isub (.and (incOSp (nilX Γ u hl Θ)) (incOSp (nilY Γ u Θ)))
        (incOP (nil_path Γ u hl Θ))))

def d3A (Γ : GCtx t) (u : Av (((((t,x),x),x),x),x))
    (hl : u (.there (.there (.there .here))) = false) (hu : u (.there (.there .here)) = false)
    (he : u (.there .here) = false) (hc : u .here = false) (Θ : GCl (((((t,x),x),x),x),x)) :
    F1a (G5 Γ) u Θ rest3E R0 :=
  .lett (T₁ := gCons2 p3 p2) (T₂ := R0) (ctxStrip_refl _)
    (d4A Γ u.lift hl hu he rfl Θ.lift)
    (.appP (T₁ := .sel p2 LT) (T₂ := (gCons2 p3 p2).weaken) (p₂ := p1)
      (.path (p := p0) (.var hc rfl))
      (.isub (.ofO (.stpSel (incOP (u_T _ u Θ _ hu rfl)))) (.var he rfl)))

def d2A (Γ : GCtx t) (u : Av ((((t,x),x),x),x)) (hl : u (.there (.there .here)) = false)
    (hu : u (.there .here) = false) (he : u .here = false) (Θ : GCl ((((t,x),x),x),x)) :
    F1a (G4 Γ) u Θ rest2E R0 :=
  .lett (T₁ := gCons1 p2 p1) (T₂ := R0) (ctxStrip_refl _)
    (d3A Γ u.lift hl hu he rfl Θ.lift)
    (.appP (T₁ := gTParam) (T₂ := gCons1 (up p2) p0) (p₂ := p1)
      (.path (p := p2.sel lCons)
        (.fldE (.isub (.ofO (.trans .and2 (.trans .and2 .and1)))
          (.muE (T := gModAt (up p3) p0) (.var hl rfl)))))
      (.isub (.ofO (.typ .bot .top)) (incOP (u_T _ u Θ _ hu rfl))))

def d1A (Γ : GCtx t) (u : Av (((t,x),x),x)) (hl : u (.there .here) = false)
    (hu : u .here = false) (Θ : GCl (((t,x),x),x)) : F1a (G3 Γ) u Θ rest1E R0 :=
  .lett (T₁ := gElt) (T₂ := R0) (ctxStrip_refl _)
    (d2A Γ u.lift hl hu rfl Θ.lift)
    (.lam (T₁ := .top) (T₂ := .top) (ctxStrip_refl _) (.path (p := p0) (.var rfl rfl)))

/-- The client. -/
def d0A (Γ : GCtx t) (u : Av ((t,x),x)) (hl : u .here = false) (Θ : GCl ((t,x),x)) :
    F1a (G2 Γ) u Θ clientE R0 :=
  .letobj (T := gTArgC) (I := []) (ks := .nil) (T₂ := R0) (incMems (targMems _ _ _ _ _ _))
    (ctxStrip_refl _) (d1A Γ u.lift hl rfl _)

end

/-- **The derivation of the list client in the extended fragment**, at the gDOT term and type
of GDOT-69.  No hypothesis.  Every type member is plain: the sealings are empty. -/
def D_list_a : F1atop GCtx.nil progE R0 :=
  .letobj (T := gBoolC) (I := []) (ks := .nil) (T₂ := R0) (incMems (boolMems _ .nil _ _ _ _))
    .nil
    (.letobj (T := gModC) (I := []) (ks := modKids) (T₂ := R0)
      (modMemsA _ .nil _ _ rfl rfl _ _) (ctxStrip_refl _) (d0A .nil _ rfl _))

/-- **Its image is the accepted list client.** -/
theorem D_list_a_img : D_list_a.img = ListIface.prog := rfl

/-- **The exact list witness.** -/
def listWitness : ListWitness := ⟨D_list_a, D_list_a_img, rfl⟩

/-- The transcribed derivation of the list witness. -/
def D_list_a_forget : GTyp GCtx.nil progE R0 := D_list_a.forget

end CovAnd
