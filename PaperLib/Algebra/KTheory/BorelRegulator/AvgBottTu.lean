/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.AvgPoincare

import all PaperLib.Algebra.KTheory.BorelRegulator.BottTuDescent
import all PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Averaged Equivariant Bott–Tu Primitive `btPrimitiveAvg`

Constructs under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`AvgPoincare` and `BottTuForms`, the `C¹` `congElem`-invariant averaged Bott–Tu primitive
`btPrimitiveAvg` and proves its telescoping exterior derivative formula
`mextDeriv_btPrimitiveAvg`.
-/

public noncomputable section

open AffineMap Bundle Filter Function Matrix MeasureTheory Metric Module NumberField Set Topology
open PaperLib.Algebra.KTheory.BorelRegulator.AvgPoincare
open PaperLib.Algebra.KTheory.BorelRegulator.BorelStableCohomology
open PaperLib.Algebra.KTheory.BorelRegulator.BottTuDescent
open PaperLib.Algebra.KTheory.BorelRegulator.BottTuForms
open PaperLib.Algebra.KTheory.BorelRegulator.CartanCoframe
open PaperLib.Algebra.KTheory.BorelRegulator.CartanPoincareGrowth
open PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open PaperLib.Algebra.KTheory.BorelRegulator.GardingEvalLift
open PaperLib.Algebra.KTheory.BorelRegulator.PosDefPolar
open PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiCechComplex
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiConvexCover
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiPartitionUnity
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift
open PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace
open PaperLib.Algebra.KTheory.VoronoiTorsion.VoronoiStarNerve
open TauCeti
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold Matrix MatrixGroups
  Matrix.Norms.L2Operator NNReal NumberField Pointwise unitInterval
open scoped PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open scoped PaperLib.Algebra.KTheory.BorelRegulator.GardingRep
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open scoped PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace

attribute [local instance] Matrix.l2OpNormedAlgebraReal

namespace PaperLib.Algebra.KTheory.BorelRegulator.AvgBottTu

/-! ### 1. Averaged Bott–Tu Homotopy `btPrimitiveAvg` -/

section AveragedPrimitive

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

private def btLayerAvgAmb (hN : 1 ≤ N) {m : ℕ}
    (ω₀ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ)
    (p d : ℕ) (h : p + d = m) (x : ArchHermSpace F₀ N) :
    ArchHermSpace F₀ N [⋀^Fin m]→L[ℝ] ℝ :=
  ∑' S : Fin (p + 1) → VoronoiFace F₀ N,
    voronoiPoUCone F₀ hN (S 0) x •
      altDomCongr (finCongr h)
        ((wedgeOneAlt p fun i ↦ poUDerivAmb hN (S i.succ) x).wedge
          (btFormAvg ω₀ p d h S x))

/-- Ambient averaged Bott–Tu primitive `Θ_avg = ∑ btSign p • Θ_p` (`\label{def:br-abt-prim}`). -/
private def btPrimitiveAvgAmb (hN : 1 ≤ N) {m : ℕ}
    (ω₀ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ)
    (x : ArchHermSpace F₀ N) : ArchHermSpace F₀ N [⋀^Fin m]→L[ℝ] ℝ :=
  ∑ p : Fin (m + 1), btSign p.1 • btLayerAvgAmb hN ω₀ p.1 (m - p.1) (by omega) x

/-- Manifold averaged Bott–Tu primitive `btPrimitiveAvg` on `ArchPosCone F₀ N`
(`\label{def:br-abt-prim}`). -/
def btPrimitiveAvg (hN : 1 ≤ N) {m : ℕ}
    (ω₀ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ) :
    RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ m :=
  fun P ↦ btPrimitiveAvgAmb hN ω₀ P.1

private theorem btLayerAvgAmb_eq_finset_sum (hN : 1 ≤ N) {m : ℕ}
    (ω₀ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ)
    (p d : ℕ) (h : p + d = m) {x : ArchHermSpace F₀ N} {F : Finset (VoronoiFace F₀ N)}
    (hvan : ∀ S : VoronoiFace F₀ N, S ∉ F →
      voronoiPoUCone F₀ hN S x = 0 ∧ poUDerivAmb hN S x = 0) :
    btLayerAvgAmb hN ω₀ p d h x =
      ∑ S ∈ (Fintype.piFinset fun _ : Fin (p + 1) ↦ F),
        voronoiPoUCone F₀ hN (S 0) x •
          altDomCongr (finCongr h)
            ((wedgeOneAlt p fun i ↦ poUDerivAmb hN (S i.succ) x).wedge
              (btFormAvg ω₀ p d h S x)) := by
  refine tsum_eq_sum fun S hS ↦ ?_
  rw [Fintype.mem_piFinset] at hS; push Not at hS
  obtain ⟨j, hj⟩ := hS
  refine Fin.cases ?_ (fun i ↦ ?_) j hj
  · intro h0; rw [(hvan (S 0) h0).1, zero_smul]
  · intro hi
    have h0 : wedgeOneAlt p (fun k ↦ poUDerivAmb hN (S k.succ) x) = 0 := by
      have h1 := sum_wedgeOneAlt_eq_zero (s := ({()} : Finset Unit)) i
        (fun _ k ↦ poUDerivAmb hN (S k.succ) x) (fun _ _ _ _ ↦ rfl)
        (by simp [(hvan (S i.succ) hi).2])
      simpa using h1
    have hz : altDomCongr (finCongr h)
        (0 : ArchHermSpace F₀ N [⋀^Fin (p + d)]→L[ℝ] ℝ) = 0 := by ext v; rfl
    rw [h0, ContinuousAlternatingMap.wedge_zero_left, hz, smul_zero]

/-- `C¹` regularity of `btPrimitiveAvg hN ω₀` (`\label{prop:br-abt-prim}`). -/
theorem isSmoothForm_btPrimitiveAvg (hN : 1 ≤ N) {m : ℕ}
    {ω₀ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hω_cd : ContDiffOn ℝ 1 ω₀ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    (hω_cl : ∀ y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)), extDeriv ω₀ y = 0)
    (hω_inv : ∀ (p : CongProdGroup F₀ N) (y : ArchHermSpace F₀ N),
      y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) →
        (ω₀ (congProdHermAct p y)).compContinuousLinearMap (congProdHermAct p) = ω₀ y) :
    IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 (btPrimitiveAvg hN ω₀) := by
  refine (isSmoothForm_opens_iff (ω₀ := btPrimitiveAvgAmb hN ω₀) (fun _ ↦ rfl)).mpr ?_
  refine ContDiffOn.sum fun p _ ↦ (contDiffOn_const (c := btSign p.1)).smul ?_
  intro x₀ hx₀
  obtain ⟨V, F, hV_open, hx₀V, hV_sub, hvan, _, _⟩ :=
    voronoiCover_locallyFinite_cone hN ⟨x₀, hx₀⟩
  obtain ⟨hcd_p, _, _⟩ := btFormAvg_spec hN hω_cd hω_cl hω_inv p.1 (m - p.1) (by omega)
  have hsum_cd : ContDiffOn ℝ 1
      (fun x ↦ ∑ S ∈ (Fintype.piFinset fun _ : Fin (p.1 + 1) ↦ F),
        voronoiPoUCone F₀ hN (S 0) x •
          altDomCongr (finCongr (show p.1 + (m - p.1) = m by omega))
            ((wedgeOneAlt p.1 fun i ↦ poUDerivAmb hN (S i.succ) x).wedge
              (btFormAvg ω₀ p.1 (m - p.1) (by omega) S x)))
      (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
    ContDiffOn.sum fun S _ ↦ ((voronoiPoUCone_contDiffOn hN (S 0)).of_le (by norm_num)).smul
      ((altDomCongrLIE (E := ArchHermSpace F₀ N) (F := ℝ)
        (finCongr (show p.1 + (m - p.1) = m by omega)))
        |>.toContinuousLinearEquiv.toContinuousLinearMap
        |>.contDiff.comp_contDiffOn
          (contDiffOn_flatWedge_gen (fun i ↦ contDiffOn_poUDerivAmb hN (S i.succ)) (hcd_p S)))
  refine ((hsum_cd.mono hV_sub).congr fun x hx ↦
    btLayerAvgAmb_eq_finset_sum hN ω₀ p.1 (m - p.1) (by omega)
      (fun S hS ↦ ⟨(hvan x hx S hS).1, (hvan x hx S hS).2.1⟩)).contDiffWithinAt hx₀V
    |>.mono_of_mem_nhdsWithin (nhdsWithin_le_nhds (hV_open.mem_nhds hx₀V))

/-- `congElem F₀ N`-invariance of `btPrimitiveAvg hN ω₀` (`\label{prop:br-abt-prim}`). -/
theorem mpullback_btPrimitiveAvg_cong (hN : 1 ≤ N) {m : ℕ}
    {ω₀ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hω_cd : ContDiffOn ℝ 1 ω₀ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    (hω_cl : ∀ y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)), extDeriv ω₀ y = 0)
    (hω_inv : ∀ (p : CongProdGroup F₀ N) (y : ArchHermSpace F₀ N),
      y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) →
        (ω₀ (congProdHermAct p y)).compContinuousLinearMap (congProdHermAct p) = ω₀ y)
    (γ : congElem F₀ N) :
    TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
        (archConeAct (archEmbed F₀ N γ.1.1)) (btPrimitiveAvg hN ω₀) =
      btPrimitiveAvg hN ω₀ := by
  let g := archEmbed F₀ N γ.1.1
  let pγ := congProdIncl F₀ N γ
  have hact_eq : congProdHermAct pγ = archHermAct g := by
    refine ContinuousLinearMap.ext fun H ↦ ?_
    change archHermScaleCLM (unitScaleReal 1) (unitScaleCpx 1) (archHermAct g H) = _
    exact Prod.ext (funext fun w ↦ by simp [archHermScaleCLM_fst])
      (funext fun w ↦ by simp [archHermScaleCLM_snd])
  funext P; ext v
  rw [TauCeti.mpullback_apply]
  have hmf : (fun i : Fin m ↦ mfderiv 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
      (archConeAct g) P (v i)) = fun i ↦ archHermAct g (v i) := funext fun i ↦
    mfderiv_openSubmanifold_apply (f := archConeAct g) (fun _ ↦ rfl)
      (archHermAct g).hasFDerivAt (v i)
  change btPrimitiveAvgAmb hN ω₀ (archConeAct g P).1
      (fun i ↦ mfderiv 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
        (archConeAct g) P (v i)) = btPrimitiveAvgAmb hN ω₀ P.1 v
  rw [hmf]
  suffices h : (btPrimitiveAvgAmb hN ω₀ (archConeAct g P).1).compContinuousLinearMap
      (archHermAct g) = btPrimitiveAvgAmb hN ω₀ P.1 from
    congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin m]→L[ℝ] ℝ ↦ α v) h
  unfold btPrimitiveAvgAmb
  rw [← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
  congr 1
  obtain ⟨_, _, heq_p⟩ := btFormAvg_spec hN hω_cd hω_cl hω_inv p.1 (m - p.1) (by omega)
  obtain ⟨_, F, _, hPV, _, hvanP, _, _⟩ := voronoiCover_locallyFinite_cone hN P
  obtain ⟨_, Fg, _, hgPV, _, hvanPg, _, _⟩ :=
    voronoiCover_locallyFinite_cone hN (archConeAct g P)
  classical
  let Ftot : Finset (VoronoiFace F₀ N) := F ∪ Fg.image (fun S ↦ pγ⁻¹ • S)
  let Fgtot : Finset (VoronoiFace F₀ N) := Ftot.image (fun S ↦ pγ • S)
  have hvan1 : ∀ S, S ∉ Ftot → voronoiPoUCone F₀ hN S P.1 = 0 ∧ poUDerivAmb hN S P.1 = 0 :=
    fun S hS ↦
      let h := hvanP P.1 hPV S (fun hF ↦ hS (Finset.mem_union_left _ hF))
      ⟨h.1, h.2.1⟩
  have hvan2 : ∀ S, S ∉ Fgtot →
      voronoiPoUCone F₀ hN S (archConeAct g P).1 = 0 ∧
        poUDerivAmb hN S (archConeAct g P).1 = 0 := fun S hS ↦
    let h := hvanPg (archConeAct g P).1 hgPV S fun hFg ↦ hS (Finset.mem_image.mpr
      ⟨pγ⁻¹ • S, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hFg), smul_inv_smul _ _⟩)
    ⟨h.1, h.2.1⟩
  rw [btLayerAvgAmb_eq_finset_sum hN ω₀ p.1 (m - p.1) (by omega) hvan2,
    btLayerAvgAmb_eq_finset_sum hN ω₀ p.1 (m - p.1) (by omega) hvan1,
    ← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, map_sum]
  refine Finset.sum_bij (fun S _ ↦ fun i ↦ pγ⁻¹ • S i)
    (fun S hS ↦ Fintype.mem_piFinset.mpr fun i ↦ by
      obtain ⟨T, hT, hTS⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp hS i)
      rwa [← hTS, inv_smul_smul])
    (fun S₁ _ S₂ _ h ↦ funext fun i ↦ by
      have hi := congrFun h i
      simpa using congrArg (pγ • ·) hi)
    (fun S hS ↦ ⟨fun i ↦ pγ • S i, Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_image_of_mem _ (Fintype.mem_piFinset.mp hS i),
      funext fun i ↦ inv_smul_smul _ _⟩)
    fun S _ ↦ ?_
  rw [map_smul, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
  have hSmul : (fun i ↦ pγ • (pγ⁻¹ • S i)) = S := funext fun i ↦ smul_inv_smul _ _
  have hpoU : voronoiPoUCone F₀ hN (S 0) (archConeAct g P).1 =
      voronoiPoUCone F₀ hN (pγ⁻¹ • S 0) P.1 := by
    have h := voronoiPoUCone_archEmbed hN γ (pγ⁻¹ • S 0) P.1
    simpa [pγ, g, smul_inv_smul] using h
  rw [hpoU]; congr 1
  ext w
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, altDomCongr_apply,
    altDomCongr_apply, Function.comp_assoc,
    ← ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ← ContinuousAlternatingMap.wedge_compContinuousLinearMap, wedgeOneAlt_compCLM]
  refine congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin (p.1 + (m - p.1))]→L[ℝ] ℝ ↦
    α (w ∘ finCongr (by omega))) (congrArg₂ ContinuousAlternatingMap.wedge ?_ ?_)
  · exact congrArg (wedgeOneAlt p.1) (funext fun i ↦ by
      ext u
      let uT : Fin 1 → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) P := u
      have h1 := congrArg (fun η : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ 1 ↦
        η P uT) (mpullback_poUDeriv hN γ (pγ⁻¹ • S i.succ))
      rw [TauCeti.mpullback_apply, poUDeriv_eq_amb, poUDeriv_eq_amb] at h1
      have harg : (fun j : Fin 1 ↦ mfderiv 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
          (archConeAct g) P (uT j)) = fun j ↦ archHermAct g (u j) := funext fun j ↦
        mfderiv_openSubmanifold_apply (f := archConeAct g) (fun _ ↦ rfl)
          (archHermAct g).hasFDerivAt (u j)
      change (poUDerivAmb hN (S i.succ) (archConeAct g P).1) (fun j ↦ archHermAct g (u j)) =
        poUDerivAmb hN (pγ⁻¹ • S i.succ) P.1 u
      have hS : congProdIncl F₀ N γ • (pγ⁻¹ • S i.succ) = S i.succ := smul_inv_smul pγ _
      rw [hS] at h1; rwa [← harg])
  · have hb := heq_p pγ (fun i ↦ pγ⁻¹ • S i) P.1 P.2
    rw [hSmul, hact_eq] at hb
    exact hb

private def btAformAvg (hN : 1 ≤ N) {m : ℕ}
    (ω₀ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ)
    (F : Finset (VoronoiFace F₀ N)) (P : ArchPosCone F₀ N)
    (k : ℕ) (hk : k ≤ m + 1) : ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ :=
  match k with
  | 0 => ω₀ P.1
  | p + 1 =>
      ∑ S ∈ (Fintype.piFinset fun _ : Fin (p + 1) ↦ F),
        altDomCongr (finCongr (by omega))
          ((wedgeOneAlt (p + 1) fun i ↦ poUDerivAmb hN (S i) P.1).wedge
            (btFormAvg ω₀ p (m - p) (by omega) S P.1))

private theorem btAformAvg_top_eq_cechForm (hN : 1 ≤ N) {m : ℕ}
    {ω₀ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hω_cd : ContDiffOn ℝ 1 ω₀ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    (hω_cl : ∀ y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)), extDeriv ω₀ y = 0)
    (hω_inv : ∀ (p : CongProdGroup F₀ N) (y : ArchHermSpace F₀ N),
      y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) →
        (ω₀ (congProdHermAct p y)).compContinuousLinearMap (congProdHermAct p) = ω₀ y)
    (F : Finset (VoronoiFace F₀ N)) (P : ArchPosCone F₀ N)
    (hvan : ∀ S : VoronoiFace F₀ N, S ∉ F →
      voronoiPoUCone F₀ hN S P.1 = 0 ∧ poUDerivAmb hN S P.1 = 0)
    (hsum1 : ∑ S ∈ F, voronoiPoUCone F₀ hN S P.1 = 1)
    (hsum0 : ∑ S ∈ F, poUDerivAmb hN S P.1 = 0)
    (v : Fin (m + 1) → ArchHermSpace F₀ N) :
    btAformAvg hN ω₀ F P (m + 1) le_rfl v = cechFormAmb hN (btConstAvg ω₀) P.1 v := by
  let finM : Finset (Fin (m + 1) → VoronoiFace F₀ N) := Fintype.piFinset fun _ ↦ F
  let finM1 : Finset (Fin (m + 2) → VoronoiFace F₀ N) := Fintype.piFinset fun _ ↦ F
  rw [cechFormAmb_eq_finset_sum hN (btConstAvg ω₀) hvan, ContinuousAlternatingMap.sum_apply]
  have hconst_val : ∀ T : Fin (m + 2) → VoronoiFace F₀ N,
      btConstAvg ω₀ T = ∑ j : Fin (m + 2), (-1 : ℝ) ^ (j : ℕ) *
        btFormAvg ω₀ m 0 (Nat.add_zero m) (T ∘ j.succAbove) P.1 0 := fun T ↦ by
    have h := congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin 0]→L[ℝ] ℝ ↦ α 0)
      (cechDiffForm_btFormAvg_top_const hN hω_cd hω_cl hω_inv T P)
    change (∑ j : Fin (m + 2), (-1 : ℝ) ^ (j : ℕ) •
      btFormAvg ω₀ m 0 (Nat.add_zero m) (T ∘ j.succAbove) P.1) 0 = _ at h
    simpa [ContinuousAlternatingMap.constOfIsEmpty_apply] using h.symm
  simp_rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hconst_val, Finset.sum_mul]
  rw [Finset.sum_comm, Fin.sum_univ_succ]
  have htail_zero : ∀ j : Fin (m + 1),
      ∑ T ∈ finM1, (-1 : ℝ) ^ (j.succ : ℕ) *
        btFormAvg ω₀ m 0 (Nat.add_zero m) (T ∘ j.succ.succAbove) P.1 0 *
        voronoiPoUCone F₀ hN (T 0) P.1 *
        wedgeOneAlt (m + 1) (fun i ↦ poUDerivAmb hN (T i.succ) P.1) v = 0 := fun j ↦ by
    let eJ := finInsertEquiv (α := VoronoiFace F₀ N) j.succ
    have hbij : ∑ T ∈ finM1, (-1 : ℝ) ^ (j.succ : ℕ) *
          btFormAvg ω₀ m 0 (Nat.add_zero m) (T ∘ j.succ.succAbove) P.1 0 *
          voronoiPoUCone F₀ hN (T 0) P.1 *
          wedgeOneAlt (m + 1) (fun i ↦ poUDerivAmb hN (T i.succ) P.1) v =
        ∑ S ∈ finM, ∑ X ∈ F, (-1 : ℝ) ^ (j.succ : ℕ) *
          btFormAvg ω₀ m 0 (Nat.add_zero m) S P.1 0 * voronoiPoUCone F₀ hN (S 0) P.1 *
          wedgeOneAlt (m + 1)
            (fun i ↦ poUDerivAmb hN ((j.succ.insertNth (α := fun _ ↦ VoronoiFace F₀ N) X S)
              i.succ) P.1) v := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun T _ ↦ eJ T)
        (fun T hT ↦ by
          rw [Fintype.mem_piFinset] at hT
          exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ hT _, hT j.succ⟩)
        (fun _ _ _ _ h ↦ eJ.injective h)
        (fun p hp ↦ ⟨eJ.symm p, by
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
          rw [Fintype.mem_piFinset] at h1 ⊢
          intro i; refine Fin.succAboveCases j.succ ?_ (fun k ↦ ?_) i
          · rw [show eJ.symm p j.succ = p.2 from
              Fin.insertNth_apply_same (α := fun _ ↦ VoronoiFace F₀ N) j.succ p.2 p.1]; exact h2
          · rw [show eJ.symm p (j.succ.succAbove k) = p.1 k from
              Fin.insertNth_apply_succAbove (α := fun _ ↦ VoronoiFace F₀ N) j.succ p.2 p.1 k]
            exact h1 k, eJ.apply_symm_apply p⟩)
        fun T _ ↦ by
          have h0 : (eJ T).1 0 = T 0 :=
            congrArg T (Fin.succAbove_of_castSucc_lt j.succ 0 (Fin.succ_pos j))
          have hins : j.succ.insertNth (α := fun _ ↦ VoronoiFace F₀ N) (eJ T).2 (eJ T).1 = T :=
            eJ.left_inv T
          rw [h0, hins]; rfl
    rw [hbij]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    rw [← Finset.mul_sum]
    have hsw : ∑ X ∈ F, wedgeOneAlt (m + 1)
        (fun i ↦ poUDerivAmb hN ((j.succ.insertNth (α := fun _ ↦ VoronoiFace F₀ N) X S)
          i.succ) P.1) = 0 := by
      refine sum_wedgeOneAlt_eq_zero F j
        (fun X i ↦ poUDerivAmb hN ((j.succ.insertNth (α := fun _ ↦ VoronoiFace F₀ N) X S)
          i.succ) P.1) ?_ ?_
      · intro i hi X Y
        have hne : i.succ ≠ j.succ := fun h ↦ hi (Fin.succ_injective _ h)
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
        rw [← hk, Fin.insertNth_apply_succAbove (α := fun _ ↦ VoronoiFace F₀ N),
          Fin.insertNth_apply_succAbove (α := fun _ ↦ VoronoiFace F₀ N)]
      · simp_rw [Fin.insertNth_apply_same (α := fun _ ↦ VoronoiFace F₀ N)]; exact hsum0
    have hv0 := congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ ↦ α v) hsw
    rw [ContinuousAlternatingMap.sum_apply] at hv0
    change (∑ X ∈ F, wedgeOneAlt (m + 1) _ v) = 0 at hv0
    rw [hv0, mul_zero]
  rw [Finset.sum_eq_zero (fun j _ ↦ htail_zero j), add_zero]
  let e0 : (Fin (m + 2) → VoronoiFace F₀ N) ≃
      (Fin (m + 1) → VoronoiFace F₀ N) × VoronoiFace F₀ N :=
    { toFun := fun T ↦ (fun i ↦ T i.succ, T 0), invFun := fun p ↦ Fin.cons p.2 p.1
      left_inv := fun T ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      right_inv := fun p ↦ Prod.ext (funext fun _ ↦ rfl) rfl }
  have hbij0 : ∑ T ∈ finM1, (-1 : ℝ) ^ ((0 : Fin (m + 2)) : ℕ) *
        btFormAvg ω₀ m 0 (Nat.add_zero m) (T ∘ (0 : Fin (m + 2)).succAbove) P.1 0 *
        voronoiPoUCone F₀ hN (T 0) P.1 *
        wedgeOneAlt (m + 1) (fun i ↦ poUDerivAmb hN (T i.succ) P.1) v =
      ∑ S ∈ finM, (∑ X ∈ F, voronoiPoUCone F₀ hN X P.1) *
        (btFormAvg ω₀ m 0 (Nat.add_zero m) S P.1 0 *
          wedgeOneAlt (m + 1) (fun i ↦ poUDerivAmb hN (S i) P.1) v) := by
    simp_rw [Finset.sum_mul]; rw [← Finset.sum_product']
    refine Finset.sum_bij (fun T _ ↦ e0 T)
      (fun T hT ↦ by
        rw [Fintype.mem_piFinset] at hT
        exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ hT _, hT 0⟩)
      (fun _ _ _ _ h ↦ e0.injective h)
      (fun p hp ↦ ⟨e0.symm p, by
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
        rw [Fintype.mem_piFinset] at h1 ⊢
        intro i; exact Fin.cases h2 (fun k ↦ h1 k) i, e0.apply_symm_apply p⟩)
      fun T _ ↦ by
        have hcomp : T ∘ (0 : Fin (m + 2)).succAbove = fun i ↦ T i.succ :=
          funext fun i ↦ by simp [Fin.succAbove_zero]
        simp only [e0, Fin.val_zero, pow_zero, one_mul, Equiv.coe_fn_mk, hcomp]; ring
  rw [hbij0]
  change (∑ S ∈ finM, altDomCongr (finCongr (by omega))
      ((wedgeOneAlt (m + 1) fun i ↦ poUDerivAmb hN (S i) P.1).wedge
        (btFormAvg ω₀ m (m - m) (by omega) S P.1))) v = _
  rw [ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [hsum1, one_mul, altDomCongr_apply, ContinuousAlternatingMap.wedge_def]
  have hzero_r : ∀ (k : ℕ) (hk : k = 0) (hm : m + k = m) (h2 : m + 1 + k = m + 1),
      (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (wedgeOneAlt (m + 1) fun i ↦ poUDerivAmb hN (S i) P.1)
        (btFormAvg ω₀ m k hm S P.1)) (v ∘ finCongr h2) =
      (wedgeOneAlt (m + 1) fun i ↦ poUDerivAmb hN (S i) P.1) v *
        btFormAvg ω₀ m 0 (Nat.add_zero m) S P.1 0 := by
    rintro _ rfl _ _
    rw [ContinuousAlternatingMap.pairedWedge_apply_zero_right]
    simp only [ContinuousLinearMap.mul_apply']; congr 1
  rw [hzero_r (m - m) (Nat.sub_self m) (by omega) (by omega), mul_comm]

private theorem mextDeriv_btLayerTerm_eq (hN : 1 ≤ N) {m r : ℕ} (hrd : r + (m - r) = m)
    {ω₀ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hcd_r : ∀ (S : Fin (r + 1) → VoronoiFace F₀ N),
      ContDiffOn ℝ 1 (btFormAvg ω₀ r (m - r) hrd S)
        (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    (P : ArchPosCone F₀ N) (S : Fin (r + 1) → VoronoiFace F₀ N)
    (v : Fin (m + 1) → ArchHermSpace F₀ N) :
    let v' : Fin (r + (m - r) + 1) → ArchHermSpace F₀ N :=
      v ∘ Fin.cast (show r + (m - r) + 1 = m + 1 by omega)
    let vT : Fin (r + (m - r) + 1) → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) P := v'
    let term : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ (r + (m - r)) :=
      fun Q ↦ voronoiPoUCone F₀ hN (S 0) Q.1 •
        ((wedgeOneForms r fun i ↦ poUDeriv hN (S i.succ)).wedge
          (fun R : ArchPosCone F₀ N ↦ btFormAvg ω₀ r (m - r) hrd S R.1)) Q
    mextDeriv term P vT =
      altDomCongr (finCongr (show r + 1 + (m - r) = m + 1 by omega))
        ((wedgeOneAlt (r + 1) fun i ↦ poUDerivAmb hN (S i) P.1).wedge
          (btFormAvg ω₀ r (m - r) hrd S P.1)) v +
      (-1 : ℝ) ^ r * voronoiPoUCone F₀ hN (S 0) P.1 *
        ((wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) P.1).wedge
          (extDeriv (btFormAvg ω₀ r (m - r) hrd S) P.1))
            (v' ∘ Fin.cast (show r + ((m - r) + 1) = r + (m - r) + 1 by omega)) := by
  intro v' vT term
  let Wform : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ r :=
    wedgeOneForms r fun i ↦ poUDeriv hN (S i.succ)
  let Bform : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ (m - r) :=
    fun Q ↦ btFormAvg ω₀ r (m - r) hrd S Q.1
  have hW_eval : ∀ Q : ArchPosCone F₀ N, ∀ u : Fin r → ArchHermSpace F₀ N,
      (Wform Q : ArchHermSpace F₀ N [⋀^Fin r]→L[ℝ] ℝ) u =
        wedgeOneAlt r (fun i ↦ poUDerivAmb hN (S i.succ) Q.1) u := fun Q u ↦ by
    dsimp only [Wform]; rw [wedgeOneForms_apply]
    exact congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin r]→L[ℝ] ℝ ↦ α u)
      (congrArg (wedgeOneAlt r) (funext fun i ↦ poUDeriv_eq_amb hN (S i.succ) Q))
  have hW_sm : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 Wform :=
    (isSmoothForm_opens_iff (ω₀ := fun x ↦ wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) x)
      (fun Q ↦ by ext u; exact hW_eval Q u)).mpr
      (contDiffOn_wedgeOneAlt fun i ↦ contDiffOn_poUDerivAmb hN (S i.succ))
  have hB_sm : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 Bform :=
    (isSmoothForm_opens_iff (ω₀ := btFormAvg ω₀ r (m - r) hrd S) (fun _ ↦ rfl)).mpr (hcd_r S)
  have hWB_eq : ∀ Q : ArchPosCone F₀ N,
      (Wform.wedge Bform Q : ArchHermSpace F₀ N [⋀^Fin (r + (m - r))]→L[ℝ] ℝ) =
        (wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) Q.1).wedge
          (btFormAvg ω₀ r (m - r) hrd S Q.1) := fun Q ↦
    roughForm_wedge_eq_alt_wedge Wform Bform Q _ _ (hW_eval Q) (fun _ ↦ rfl)
  have hWB_sm : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 (Wform.wedge Bform) :=
    (isSmoothForm_opens_iff (ω₀ := fun x ↦ (wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) x)
      |>.wedge (btFormAvg ω₀ r (m - r) hrd S x)) hWB_eq).mpr
      (contDiffOn_flatWedge_gen (fun i ↦ contDiffOn_poUDerivAmb hN (S i.succ)) (hcd_r S))
  have hf_md : MDifferentiableAt 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ℝ)
      (fun Q : ArchPosCone F₀ N ↦ voronoiPoUCone F₀ hN (S 0) Q.1) P :=
    (((voronoiPoUCone_contDiffOn hN (S 0)).contDiffAt
      ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2)).differentiableAt
        (by norm_num)).mdifferentiableAt.comp P
      ((contMDiff_subtype_val (n := 1)).contMDiffAt.mdifferentiableAt one_ne_zero)
  have hterm_r : term = fun Q ↦ voronoiPoUCone F₀ hN (S 0) Q.1 • Wform.wedge Bform Q := rfl
  rw [hterm_r, mextDeriv_fun_smul hf_md (hWB_sm.contMDiff P |>.mdifferentiableAt one_ne_zero)]
  congr 1
  · have hleft := roughForm_wedge_eq_alt_wedge
      (mextDeriv (RoughForm.ofFunction 𝓘(ℝ, ArchHermSpace F₀ N)
        fun Q : ArchPosCone F₀ N ↦ voronoiPoUCone F₀ hN (S 0) Q.1))
      (Wform.wedge Bform) P (poUDerivAmb hN (S 0) P.1)
      ((wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) P.1).wedge
        (btFormAvg ω₀ r (m - r) hrd S P.1))
      (fun u ↦ congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin 1]→L[ℝ] ℝ ↦ α u)
        (poUDeriv_eq_amb hN (S 0) P))
      (fun u ↦ congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin (r + (m - r))]→L[ℝ] ℝ ↦ α u)
        (hWB_eq P))
    let vT1 : Fin (1 + (r + (m - r))) → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) P :=
      vT ∘ Fin.cast (show 1 + (r + (m - r)) = r + (m - r) + 1 by omega)
    have hval : ((mextDeriv (RoughForm.ofFunction 𝓘(ℝ, ArchHermSpace F₀ N)
          fun Q : ArchPosCone F₀ N ↦ voronoiPoUCone F₀ hN (S 0) Q.1)).wedge
            (Wform.wedge Bform) P) vT1 =
        ((poUDerivAmb hN (S 0) P.1).wedge
          ((wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) P.1).wedge
            (btFormAvg ω₀ r (m - r) hrd S P.1)))
          (v' ∘ Fin.cast (show 1 + (r + (m - r)) = r + (m - r) + 1 by omega)) :=
      congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin (1 + (r + (m - r)))]→L[ℝ] ℝ ↦
        α (v' ∘ Fin.cast (show 1 + (r + (m - r)) = r + (m - r) + 1 by omega))) hleft
    change ((mextDeriv (RoughForm.ofFunction 𝓘(ℝ, ArchHermSpace F₀ N)
        fun Q : ArchPosCone F₀ N ↦ voronoiPoUCone F₀ hN (S 0) Q.1)).wedge
          (Wform.wedge Bform) P) vT1 = _
    rw [hval]
    have hcons : Fin.cons (poUDerivAmb hN (S 0) P.1)
        (fun i : Fin r ↦ poUDerivAmb hN (S i.succ) P.1) =
        fun i : Fin (r + 1) ↦ poUDerivAmb hN (S i) P.1 :=
      funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    have hv' : v' ∘ Fin.cast (show 1 + (r + (m - r)) = r + (m - r) + 1 by omega) =
        v ∘ Fin.cast (show 1 + (r + (m - r)) = m + 1 by omega) :=
      funext fun i ↦ by simp [v', Function.comp_apply]
    rw [hv', wedge_poUDeriv_assoc hrd, hcons]
  · have hW_cl : mextDeriv Wform = 0 :=
      mextDeriv_wedgeOneForms_eq_zero (fun i ↦ isSmoothForm_poUDeriv hN (S i.succ))
        (fun i ↦ mextDeriv_poUDeriv hN (S i.succ))
    rw [mextDeriv_wedge (hW_sm.contMDiff P |>.mdifferentiableAt one_ne_zero)
      (hB_sm.contMDiff P |>.mdifferentiableAt one_ne_zero), hW_cl]
    let vT2 : Fin (r + 1 + (m - r)) → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) P :=
      vT ∘ Fin.cast (show r + 1 + (m - r) = r + (m - r) + 1 by omega)
    let vT3 : Fin (r + ((m - r) + 1)) → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) P :=
      vT ∘ Fin.cast (show r + ((m - r) + 1) = r + (m - r) + 1 by omega)
    have h0 : RoughForm.wedge
        (0 : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ (r + 1))
        Bform P vT2 = 0 := by rw [RoughForm.wedge_apply]; simp
    change voronoiPoUCone F₀ hN (S 0) P.1 * (RoughForm.wedge
        (0 : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ (r + 1)) Bform P vT2 +
        (-1 : ℝ) ^ r * (Wform.wedge (mextDeriv Bform) P) vT3) = _
    rw [h0, zero_add]
    have hdB : mextDeriv Bform P = extDeriv (btFormAvg ω₀ r (m - r) hrd S) P.1 :=
      mextDeriv_opens_eq_extDeriv (fun _ ↦ rfl) P
    have hright := roughForm_wedge_eq_alt_wedge Wform (mextDeriv Bform) P
      (wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) P.1)
      (extDeriv (btFormAvg ω₀ r (m - r) hrd S) P.1) (hW_eval P)
      (fun u ↦ congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin ((m - r) + 1)]→L[ℝ] ℝ ↦ α u) hdB)
    have hval : (Wform.wedge (mextDeriv Bform) P) vT3 =
        ((wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) P.1).wedge
          (extDeriv (btFormAvg ω₀ r (m - r) hrd S) P.1))
          (v' ∘ Fin.cast (show r + ((m - r) + 1) = r + (m - r) + 1 by omega)) :=
      congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin (r + ((m - r) + 1))]→L[ℝ] ℝ ↦
        α (v' ∘ Fin.cast (show r + ((m - r) + 1) = r + (m - r) + 1 by omega))) hright
    change voronoiPoUCone F₀ hN (S 0) P.1 * ((-1 : ℝ) ^ r * (Wform.wedge (mextDeriv Bform) P) vT3)
      = _
    rw [hval]; ring

private theorem btLayerAvg_succ_cech_sum_eq (hN : 1 ≤ N) {m r' : ℕ} (hr : r' + 1 ≤ m)
    {ω₀ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hrd : r' + 1 + (m - (r' + 1)) = m)
    (hd_r : ∀ (S : Fin (r' + 2) → VoronoiFace F₀ N),
      ∀ x ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)),
        extDeriv (btFormAvg ω₀ (r' + 1) (m - (r' + 1)) hrd S) x =
          cechDiffForm (btFormAvg ω₀ r' ((m - (r' + 1)) + 1) (by omega)) S x)
    {F : Finset (VoronoiFace F₀ N)} (P : ArchPosCone F₀ N)
    (hsum1 : ∑ S ∈ F, voronoiPoUCone F₀ hN S P.1 = 1)
    (hsum0 : ∑ S ∈ F, poUDerivAmb hN S P.1 = 0)
    (v : Fin (m + 1) → ArchHermSpace F₀ N) :
    let v' : Fin (r' + 1 + (m - (r' + 1)) + 1) → ArchHermSpace F₀ N :=
      v ∘ Fin.cast (show r' + 1 + (m - (r' + 1)) + 1 = m + 1 by omega)
    ∑ S ∈ (Fintype.piFinset fun _ : Fin (r' + 2) ↦ F), voronoiPoUCone F₀ hN (S 0) P.1 *
        ((wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN (S i.succ) P.1).wedge
          (extDeriv (btFormAvg ω₀ (r' + 1) (m - (r' + 1)) hrd S) P.1))
            (v' ∘ Fin.cast (show r' + 1 + ((m - (r' + 1)) + 1) =
              r' + 1 + (m - (r' + 1)) + 1 by omega)) =
      btAformAvg hN ω₀ F P (r' + 1) (by omega) v := by
  intro v'
  let finR : Finset (Fin (r' + 2) → VoronoiFace F₀ N) := Fintype.piFinset fun _ ↦ F
  let finR' : Finset (Fin (r' + 1) → VoronoiFace F₀ N) := Fintype.piFinset fun _ ↦ F
  have hrew : ∀ S ∈ finR, voronoiPoUCone F₀ hN (S 0) P.1 *
      ((wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN (S i.succ) P.1).wedge
        (extDeriv (btFormAvg ω₀ (r' + 1) (m - (r' + 1)) hrd S) P.1))
          (v' ∘ Fin.cast (show r' + 1 + ((m - (r' + 1)) + 1) =
            r' + 1 + (m - (r' + 1)) + 1 by omega)) =
      ∑ j : Fin (r' + 2), (-1 : ℝ) ^ (j : ℕ) * voronoiPoUCone F₀ hN (S 0) P.1 *
        ((wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN (S i.succ) P.1).wedge
          (btFormAvg ω₀ r' ((m - (r' + 1)) + 1) (by omega) (S ∘ j.succAbove) P.1))
            (v' ∘ Fin.cast (show r' + 1 + ((m - (r' + 1)) + 1) =
              r' + 1 + (m - (r' + 1)) + 1 by omega)) := fun S _ ↦ by
    rw [hd_r S P.1 P.2]
    have hlin := map_sum (flatWedgeCLM (r' + 1) ((m - (r' + 1)) + 1)
      (wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN (S i.succ) P.1))
      (fun j : Fin (r' + 2) ↦ (-1 : ℝ) ^ (j : ℕ) •
        btFormAvg ω₀ r' ((m - (r' + 1)) + 1) (by omega) (S ∘ j.succAbove) P.1) Finset.univ
    have hval := congrArg (fun α :
        ArchHermSpace F₀ N [⋀^Fin (r' + 1 + ((m - (r' + 1)) + 1))]→L[ℝ] ℝ ↦
        α (v' ∘ Fin.cast (show r' + 1 + ((m - (r' + 1)) + 1) =
          r' + 1 + (m - (r' + 1)) + 1 by omega))) hlin
    change voronoiPoUCone F₀ hN (S 0) P.1 *
        (flatWedgeCLM (r' + 1) ((m - (r' + 1)) + 1)
          (wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN (S i.succ) P.1)
          (∑ j : Fin (r' + 2), (-1 : ℝ) ^ (j : ℕ) •
            btFormAvg ω₀ r' ((m - (r' + 1)) + 1) (by omega) (S ∘ j.succAbove) P.1)) _ = _
    rw [hval, ContinuousAlternatingMap.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    change voronoiPoUCone F₀ hN (S 0) P.1 * ((-1 : ℝ) ^ (j : ℕ) *
      ((wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN (S i.succ) P.1).wedge
        (btFormAvg ω₀ r' ((m - (r' + 1)) + 1) (by omega) (S ∘ j.succAbove) P.1)) _) = _
    ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm, Fin.sum_univ_succ]
  have htail : ∀ j : Fin (r' + 1),
      ∑ T ∈ finR, (-1 : ℝ) ^ (j.succ : ℕ) * voronoiPoUCone F₀ hN (T 0) P.1 *
        ((wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN (T i.succ) P.1).wedge
          (btFormAvg ω₀ r' ((m - (r' + 1)) + 1) (by omega) (T ∘ j.succ.succAbove) P.1))
            (v' ∘ Fin.cast (show r' + 1 + ((m - (r' + 1)) + 1) =
              r' + 1 + (m - (r' + 1)) + 1 by omega)) = 0 := fun j ↦ by
    let eJ := finInsertEquiv (α := VoronoiFace F₀ N) j.succ
    have hbij : ∑ T ∈ finR, (-1 : ℝ) ^ (j.succ : ℕ) * voronoiPoUCone F₀ hN (T 0) P.1 *
          ((wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN (T i.succ) P.1).wedge
            (btFormAvg ω₀ r' ((m - (r' + 1)) + 1) (by omega) (T ∘ j.succ.succAbove) P.1))
              (v' ∘ Fin.cast (show r' + 1 + ((m - (r' + 1)) + 1) =
                r' + 1 + (m - (r' + 1)) + 1 by omega)) =
        ∑ S ∈ finR', ∑ X ∈ F, (-1 : ℝ) ^ (j.succ : ℕ) * voronoiPoUCone F₀ hN (S 0) P.1 *
          ((wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN
              ((j.succ.insertNth (α := fun _ ↦ VoronoiFace F₀ N) X S) i.succ) P.1).wedge
            (btFormAvg ω₀ r' ((m - (r' + 1)) + 1) (by omega) S P.1))
              (v' ∘ Fin.cast (show r' + 1 + ((m - (r' + 1)) + 1) =
                r' + 1 + (m - (r' + 1)) + 1 by omega)) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun T _ ↦ eJ T)
        (fun T hT ↦ by
          rw [Fintype.mem_piFinset] at hT
          exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ hT _, hT j.succ⟩)
        (fun _ _ _ _ h ↦ eJ.injective h)
        (fun p hp ↦ ⟨eJ.symm p, by
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
          rw [Fintype.mem_piFinset] at h1 ⊢
          intro i; refine Fin.succAboveCases j.succ ?_ (fun k ↦ ?_) i
          · rw [show eJ.symm p j.succ = p.2 from
              Fin.insertNth_apply_same (α := fun _ ↦ VoronoiFace F₀ N) j.succ p.2 p.1]; exact h2
          · rw [show eJ.symm p (j.succ.succAbove k) = p.1 k from
              Fin.insertNth_apply_succAbove (α := fun _ ↦ VoronoiFace F₀ N) j.succ p.2 p.1 k]
            exact h1 k, eJ.apply_symm_apply p⟩)
        fun T _ ↦ by
          have h0 : (eJ T).1 0 = T 0 :=
            congrArg T (Fin.succAbove_of_castSucc_lt j.succ 0 (Fin.succ_pos j))
          have hins : j.succ.insertNth (α := fun _ ↦ VoronoiFace F₀ N) (eJ T).2 (eJ T).1 = T :=
            eJ.left_inv T
          rw [h0, hins]; rfl
    rw [hbij]; refine Finset.sum_eq_zero fun S _ ↦ ?_; rw [← Finset.mul_sum]
    have hsw : ∑ X ∈ F, wedgeOneAlt (r' + 1) (fun i ↦ poUDerivAmb hN
        ((j.succ.insertNth (α := fun _ ↦ VoronoiFace F₀ N) X S) i.succ) P.1) = 0 := by
      refine sum_wedgeOneAlt_eq_zero F j (fun X i ↦ poUDerivAmb hN
        ((j.succ.insertNth (α := fun _ ↦ VoronoiFace F₀ N) X S) i.succ) P.1) ?_ ?_
      · intro i hi X Y
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (fun h ↦ hi (Fin.succ_injective _ h))
        rw [← hk, Fin.insertNth_apply_succAbove (α := fun _ ↦ VoronoiFace F₀ N),
          Fin.insertNth_apply_succAbove (α := fun _ ↦ VoronoiFace F₀ N)]
      · simp_rw [Fin.insertNth_apply_same (α := fun _ ↦ VoronoiFace F₀ N)]; exact hsum0
    let L := (flatWedgeCLM (E := ArchHermSpace F₀ N) (r' + 1) ((m - (r' + 1)) + 1)).flip
      (btFormAvg ω₀ r' ((m - (r' + 1)) + 1) (by omega) S P.1)
    have hws : ∑ X ∈ F, L (wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN
        ((j.succ.insertNth (α := fun _ ↦ VoronoiFace F₀ N) X S) i.succ) P.1) = 0 := by
      rw [← map_sum L _ F, hsw, map_zero]
    have hv0 := congrArg (fun α :
        ArchHermSpace F₀ N [⋀^Fin (r' + 1 + ((m - (r' + 1)) + 1))]→L[ℝ] ℝ ↦
        α (v' ∘ Fin.cast (show r' + 1 + ((m - (r' + 1)) + 1) =
          r' + 1 + (m - (r' + 1)) + 1 by omega))) hws
    rw [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.coe_zero,
      Pi.zero_apply] at hv0
    change ∑ a ∈ F, ((wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN
        ((j.succ.insertNth (α := fun _ ↦ VoronoiFace F₀ N) a S) i.succ) P.1).wedge
      (btFormAvg ω₀ r' ((m - (r' + 1)) + 1) (by omega) S P.1))
        (v' ∘ Fin.cast (show r' + 1 + ((m - (r' + 1)) + 1) =
          r' + 1 + (m - (r' + 1)) + 1 by omega)) = 0 at hv0
    rw [hv0, mul_zero]
  rw [Finset.sum_eq_zero (fun j _ ↦ htail j), add_zero]
  let e0 : (Fin (r' + 2) → VoronoiFace F₀ N) ≃
      (Fin (r' + 1) → VoronoiFace F₀ N) × VoronoiFace F₀ N :=
    { toFun := fun T ↦ (fun i ↦ T i.succ, T 0), invFun := fun p ↦ Fin.cons p.2 p.1
      left_inv := fun T ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      right_inv := fun p ↦ Prod.ext (funext fun _ ↦ rfl) rfl }
  have hbij0 : ∑ T ∈ finR, (-1 : ℝ) ^ ((0 : Fin (r' + 2)) : ℕ) *
        voronoiPoUCone F₀ hN (T 0) P.1 *
        ((wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN (T i.succ) P.1).wedge
          (btFormAvg ω₀ r' ((m - (r' + 1)) + 1) (by omega)
            (T ∘ (0 : Fin (r' + 2)).succAbove) P.1))
            (v' ∘ Fin.cast (show r' + 1 + ((m - (r' + 1)) + 1) =
              r' + 1 + (m - (r' + 1)) + 1 by omega)) =
      ∑ S ∈ finR', (∑ X ∈ F, voronoiPoUCone F₀ hN X P.1) *
        ((wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN (S i) P.1).wedge
          (btFormAvg ω₀ r' ((m - (r' + 1)) + 1) (by omega) S P.1))
            (v' ∘ Fin.cast (show r' + 1 + ((m - (r' + 1)) + 1) =
              r' + 1 + (m - (r' + 1)) + 1 by omega)) := by
    simp_rw [Finset.sum_mul]; rw [← Finset.sum_product']
    refine Finset.sum_bij (fun T _ ↦ e0 T)
      (fun T hT ↦ by
        rw [Fintype.mem_piFinset] at hT
        exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ hT _, hT 0⟩)
      (fun _ _ _ _ h ↦ e0.injective h)
      (fun p hp ↦ ⟨e0.symm p, by
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
        rw [Fintype.mem_piFinset] at h1 ⊢
        intro i; exact Fin.cases h2 (fun k ↦ h1 k) i, e0.apply_symm_apply p⟩)
      fun T _ ↦ by
        have hcomp : T ∘ (0 : Fin (r' + 2)).succAbove = fun i ↦ T i.succ :=
          funext fun i ↦ by simp [Fin.succAbove_zero]
        simp only [e0, Fin.val_zero, pow_zero, one_mul, Equiv.coe_fn_mk, hcomp]
  rw [hbij0]; change _ = (∑ S ∈ finR', altDomCongr (finCongr (by omega))
    ((wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN (S i) P.1).wedge
      (btFormAvg ω₀ r' (m - r') (by omega) S P.1))) v
  rw [ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [hsum1, one_mul, altDomCongr_apply]
  have hsub_eq : m - (r' + 1) + 1 = m - r' := by omega
  have htr : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (h1 : r' + d₁ = m) (h2 : r' + d₂ = m)
      (h3 : r' + 1 + d₁ = r' + 1 + (m - (r' + 1)) + 1) (h4 : r' + 1 + d₂ = m + 1),
      ((wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN (S i) P.1).wedge
          (btFormAvg ω₀ r' d₁ h1 S P.1)) (v' ∘ Fin.cast h3) =
        ((wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN (S i) P.1).wedge
          (btFormAvg ω₀ r' d₂ h2 S P.1)) (v ∘ finCongr h4) := by
    rintro _ _ rfl _ _ _ _; congr 1
  exact htr _ _ hsub_eq (by omega) (by omega) (by omega) (by omega)

private theorem extDeriv_btLayerAvg_eq (hN : 1 ≤ N) {m r : ℕ} (hr : r ≤ m)
    {ω₀ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hω_cd : ContDiffOn ℝ 1 ω₀ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    (hω_cl : ∀ y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)), extDeriv ω₀ y = 0)
    (hω_inv : ∀ (p : CongProdGroup F₀ N) (y : ArchHermSpace F₀ N),
      y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) →
        (ω₀ (congProdHermAct p y)).compContinuousLinearMap (congProdHermAct p) = ω₀ y)
    {V : Set (ArchHermSpace F₀ N)} {F : Finset (VoronoiFace F₀ N)} (P : ArchPosCone F₀ N)
    (hV_open : IsOpen V) (hPV : P.1 ∈ V)
    (hvan : ∀ x ∈ V, ∀ S : VoronoiFace F₀ N, S ∉ F →
      voronoiPoUCone F₀ hN S x = 0 ∧ poUDerivAmb hN S x = 0)
    (hsum1 : ∑ S ∈ F, voronoiPoUCone F₀ hN S P.1 = 1)
    (hsum0 : ∑ S ∈ F, poUDerivAmb hN S P.1 = 0)
    (v : Fin (m + 1) → ArchHermSpace F₀ N) :
    extDeriv (btLayerAvgAmb hN ω₀ r (m - r) (by omega)) P.1 v =
      btAformAvg hN ω₀ F P (r + 1) (by omega) v +
        (-1 : ℝ) ^ r * btAformAvg hN ω₀ F P r (by omega) v := by
  have hrd : r + (m - r) = m := by omega
  obtain ⟨hcd_r, hd_r, _⟩ := btFormAvg_spec hN hω_cd hω_cl hω_inv r (m - r) hrd
  let finR : Finset (Fin (r + 1) → VoronoiFace F₀ N) := Fintype.piFinset fun _ ↦ F
  let v' : Fin (r + (m - r) + 1) → ArchHermSpace F₀ N :=
    v ∘ Fin.cast (show r + (m - r) + 1 = m + 1 by omega)
  let vT : Fin (r + (m - r) + 1) → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) P := v'
  let termR (S : Fin (r + 1) → VoronoiFace F₀ N) :
      RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ (r + (m - r)) :=
    fun Q ↦ voronoiPoUCone F₀ hN (S 0) Q.1 •
      ((wedgeOneForms r fun i ↦ poUDeriv hN (S i.succ)).wedge
        (fun R : ArchPosCone F₀ N ↦ btFormAvg ω₀ r (m - r) hrd S R.1)) Q
  have hterm_sm : ∀ S ∈ finR, IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 (termR S) := fun S _ ↦ by
    refine (isSmoothForm_opens_iff (ω₀ := fun x ↦ voronoiPoUCone F₀ hN (S 0) x •
        (wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) x).wedge
          (btFormAvg ω₀ r (m - r) hrd S x)) fun Q ↦ ?_).mpr ?_
    · have hW : (wedgeOneForms r (fun i ↦ poUDeriv hN (S i.succ)) Q :
          ArchHermSpace F₀ N [⋀^Fin r]→L[ℝ] ℝ) =
          wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) Q.1 := by
        ext w; rw [wedgeOneForms_apply]; simp_rw [poUDeriv_eq_amb]
      dsimp only [termR]; congr 1
      exact roughForm_wedge_eq_alt_wedge _ _ Q _ _
        (fun u ↦ congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin r]→L[ℝ] ℝ ↦ α u) hW) (fun _ ↦ rfl)
    · exact contDiffOn_smul_flatWedge_gen ((voronoiPoUCone_contDiffOn hN (S 0)).of_le (by norm_num))
        (fun i ↦ contDiffOn_poUDerivAmb hN (S i.succ)) (hcd_r S)
  have hdom_d : extDeriv (btLayerAvgAmb hN ω₀ r (m - r) hrd) P.1 v =
      mextDeriv (∑ S ∈ finR, termR S) P vT := by
    let domL := (altDomCongrLIE (E := ArchHermSpace F₀ N) (F := ℝ)
      (finCongr hrd)).toContinuousLinearEquiv.toContinuousLinearMap
    let sumF : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (r + (m - r))]→L[ℝ] ℝ :=
      fun x ↦ ∑ S ∈ finR, voronoiPoUCone F₀ hN (S 0) x •
        (wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) x).wedge
          (btFormAvg ω₀ r (m - r) hrd S x)
    have hev : btLayerAvgAmb hN ω₀ r (m - r) hrd =ᶠ[𝓝 P.1] (domL ∘ sumF) := by
      filter_upwards [hV_open.mem_nhds hPV] with x hx
      rw [btLayerAvgAmb_eq_finset_sum hN ω₀ r (m - r) hrd (hvan x hx)]
      dsimp only [Function.comp_apply, sumF]; rw [map_sum]
      exact Finset.sum_congr rfl fun S _ ↦ (map_smul domL _ _).symm
    rw [hev.extDeriv_eq]
    have hdiff_sum : DifferentiableAt ℝ sumF P.1 := by
      have hcd_s : ContDiffOn ℝ 1 sumF (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
        ContDiffOn.sum fun S _ ↦ contDiffOn_smul_flatWedge_gen
          ((voronoiPoUCone_contDiffOn hN (S 0)).of_le (by norm_num))
          (fun i ↦ contDiffOn_poUDerivAmb hN (S i.succ)) (hcd_r S)
      exact (hcd_s.contDiffAt ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2)).differentiableAt
        one_ne_zero
    have hfd_comp := (domL.hasFDerivAt.comp P.1 hdiff_sum.hasFDerivAt).fderiv
    have hsum_eq : ∀ Q : ArchPosCone F₀ N, (∑ S ∈ finR, termR S) Q = sumF Q.1 := fun Q ↦ by
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hW : (wedgeOneForms r (fun i ↦ poUDeriv hN (S i.succ)) Q :
          ArchHermSpace F₀ N [⋀^Fin r]→L[ℝ] ℝ) =
          wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) Q.1 := by
        ext w; rw [wedgeOneForms_apply]; simp_rw [poUDeriv_eq_amb]
      dsimp only [termR]; congr 1
      exact roughForm_wedge_eq_alt_wedge _ _ Q _ _
        (fun u ↦ congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin r]→L[ℝ] ℝ ↦ α u) hW) (fun _ ↦ rfl)
    rw [extDeriv, hfd_comp, mextDeriv_opens_eq_extDeriv (ω₀ := sumF) hsum_eq P, extDeriv]
    change ContinuousAlternatingMap.alternatizeUncurryFin (domL.comp (fderiv ℝ sumF P.1)) v =
      ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ sumF P.1) v'
    simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousLinearMap.comp_apply]
    refine Finset.sum_bij (fun i _ ↦ i.cast (show m + 1 = r + (m - r) + 1 by omega))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨j.cast (show r + (m - r) + 1 = m + 1 by omega), Finset.mem_univ _,
        Fin.ext (by simp)⟩)
      fun i _ ↦ ?_
    simp only [Fin.val_cast]; congr 1
    change domL (fderiv ℝ sumF P.1 (v i)) (i.removeNth v) =
      fderiv ℝ sumF P.1 (v' (Fin.cast _ i)) ((Fin.cast _ i).removeNth v')
    have hi_eq : v' (Fin.cast (show m + 1 = r + (m - r) + 1 by omega) i) = v i := by
      dsimp only [v', Function.comp_apply]; congr 1
    rw [hi_eq]; change (fderiv ℝ sumF P.1 (v i)) ((i.removeNth v) ∘ finCongr hrd) = _
    congr 1; funext j; simp only [v', Function.comp_apply, finCongr_apply, Fin.removeNth]
    refine congrArg v (Fin.ext ?_); simp only [Fin.val_cast, Fin.succAbove]
    by_cases hji : (j : ℕ) < (i : ℕ)
    · have h1 : (Fin.cast (show r + (m - r) = m by omega) j).castSucc < i := hji
      have h2 : j.castSucc < Fin.cast (show m + 1 = r + (m - r) + 1 by omega) i := hji
      simp [h1, h2]
    · have h1 : ¬ (Fin.cast (show r + (m - r) = m by omega) j).castSucc < i := hji
      have h2 : ¬ j.castSucc < Fin.cast (show m + 1 = r + (m - r) + 1 by omega) i := hji
      simp [h1, h2]
  rw [hdom_d, mextDeriv_sum termR finR hterm_sm, Finset.sum_apply,
    ContinuousAlternatingMap.sum_apply]
  have hterm_eq : ∀ S ∈ finR, mextDeriv (termR S) P vT =
      altDomCongr (finCongr (show r + 1 + (m - r) = m + 1 by omega))
        ((wedgeOneAlt (r + 1) fun i ↦ poUDerivAmb hN (S i) P.1).wedge
          (btFormAvg ω₀ r (m - r) hrd S P.1)) v +
      (-1 : ℝ) ^ r * voronoiPoUCone F₀ hN (S 0) P.1 *
        ((wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) P.1).wedge
          (extDeriv (btFormAvg ω₀ r (m - r) hrd S) P.1))
            (v' ∘ Fin.cast (show r + ((m - r) + 1) = r + (m - r) + 1 by omega)) := fun S _ ↦
    mextDeriv_btLayerTerm_eq hN hrd hcd_r P S v
  rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib]
  congr 1
  · unfold btAformAvg
    rw [ContinuousAlternatingMap.sum_apply]
  · have hfac : ∑ S ∈ finR, (-1 : ℝ) ^ r * voronoiPoUCone F₀ hN (S 0) P.1 *
          ((wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) P.1).wedge
            (extDeriv (btFormAvg ω₀ r (m - r) hrd S) P.1))
              (v' ∘ Fin.cast (show r + ((m - r) + 1) = r + (m - r) + 1 by omega)) =
        (-1 : ℝ) ^ r * ∑ S ∈ finR, voronoiPoUCone F₀ hN (S 0) P.1 *
          ((wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) P.1).wedge
            (extDeriv (btFormAvg ω₀ r (m - r) hrd S) P.1))
              (v' ∘ Fin.cast (show r + ((m - r) + 1) = r + (m - r) + 1 by omega)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfac]; congr 1
    clear hdom_d hterm_eq hfac hterm_sm termR
    rcases r with _ | r'
    · have hterm0 : ∀ S ∈ finR, voronoiPoUCone F₀ hN (S 0) P.1 *
          ((wedgeOneAlt 0 fun i ↦ poUDerivAmb hN (S i.succ) P.1).wedge
            (extDeriv (btFormAvg ω₀ 0 (m - 0) hrd S) P.1))
              (v' ∘ Fin.cast (show 0 + ((m - 0) + 1) = 0 + (m - 0) + 1 by omega)) =
          voronoiPoUCone F₀ hN (S 0) P.1 * ω₀ P.1 v := fun S _ ↦ by
        have hw0 : wedgeOneAlt 0 (fun i ↦ poUDerivAmb hN (S i.succ) P.1) =
            ContinuousAlternatingMap.constOfIsEmpty ℝ (ArchHermSpace F₀ N) (Fin 0) (1 : ℝ) := rfl
        congr 1; rw [hd_r S P.1 P.2, ContinuousAlternatingMap.wedge_def,
          ContinuousAlternatingMap.pairedWedge_apply_zero_left]
        simp only [hw0, ContinuousAlternatingMap.constOfIsEmpty_apply,
          ContinuousLinearMap.mul_apply', one_mul, altDomCongr_apply]; congr 1
      rw [Finset.sum_congr rfl hterm0, ← Finset.sum_mul]
      have hbij : ∑ S ∈ finR, voronoiPoUCone F₀ hN (S 0) P.1 =
          ∑ X ∈ F, voronoiPoUCone F₀ hN X P.1 :=
        Finset.sum_bij (fun S _ ↦ S 0) (fun S hS ↦ Fintype.mem_piFinset.mp hS 0)
          (fun _ _ _ _ h ↦ funext fun i ↦ by fin_cases i; exact h)
          (fun X hX ↦ ⟨fun _ ↦ X, Fintype.mem_piFinset.mpr fun _ ↦ hX, rfl⟩) fun _ _ ↦ rfl
      rw [hbij, hsum1, one_mul]; rfl
    · exact btLayerAvg_succ_cech_sum_eq hN hr hrd hd_r P hsum1 hsum0 v

/-- **Exact Averaged Bott–Tu Homotopy Identity**:
`mextDeriv (btPrimitiveAvg hN ω₀) = ω₀ + btSign m • cechForm hN (btConstAvg ω₀)`
(`\label{thm:br-abt-homotopy}`). -/
theorem mextDeriv_btPrimitiveAvg (hN : 1 ≤ N) {m : ℕ}
    {ω₀ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hω_cd : ContDiffOn ℝ 1 ω₀ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    (hω_cl : ∀ y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)), extDeriv ω₀ y = 0)
    (hω_inv : ∀ (p : CongProdGroup F₀ N) (y : ArchHermSpace F₀ N),
      y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) →
        (ω₀ (congProdHermAct p y)).compContinuousLinearMap (congProdHermAct p) = ω₀ y) :
    mextDeriv (btPrimitiveAvg hN ω₀) =
      @HAdd.hAdd (RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ (m + 1)) _ _ _
        (fun P : ArchPosCone F₀ N ↦ ω₀ P.1)
        (btSign m • cechForm hN (btConstAvg ω₀)) := by
  funext P; ext v
  let v0 : Fin (m + 1) → ArchHermSpace F₀ N := v
  obtain ⟨V, F, hV_open, hPV, _, hvan, hsum1, hsum0⟩ :=
    voronoiCover_locallyFinite_cone hN P
  have hlayer_diff : ∀ p : Fin (m + 1),
      DifferentiableAt ℝ (fun x ↦ btSign p.1 • btLayerAvgAmb hN ω₀ p.1 (m - p.1) (by omega) x)
        P.1 := fun p ↦ by
    obtain ⟨hcd_p, _, _⟩ := btFormAvg_spec hN hω_cd hω_cl hω_inv p.1 (m - p.1) (by omega)
    have hsum_cd : ContDiffOn ℝ 1
        (fun x ↦ ∑ S ∈ (Fintype.piFinset fun _ : Fin (p.1 + 1) ↦ F),
          voronoiPoUCone F₀ hN (S 0) x •
            altDomCongr (finCongr (show p.1 + (m - p.1) = m by omega))
              ((wedgeOneAlt p.1 fun i ↦ poUDerivAmb hN (S i.succ) x).wedge
                (btFormAvg ω₀ p.1 (m - p.1) (by omega) S x)))
        (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
      ContDiffOn.sum fun S _ ↦ ((voronoiPoUCone_contDiffOn hN (S 0)).of_le (by norm_num)).smul
        ((altDomCongrLIE (E := ArchHermSpace F₀ N) (F := ℝ)
          (finCongr (show p.1 + (m - p.1) = m by omega))).toContinuousLinearEquiv
            |>.toContinuousLinearMap.contDiff.comp_contDiffOn
              (contDiffOn_flatWedge_gen (fun i ↦ contDiffOn_poUDerivAmb hN (S i.succ)) (hcd_p S)))
    have hdiff_l : DifferentiableAt ℝ (btLayerAvgAmb hN ω₀ p.1 (m - p.1) (by omega)) P.1 :=
      ((hsum_cd.contDiffAt ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2)).differentiableAt
        one_ne_zero).congr_of_eventuallyEq (Filter.eventually_of_mem (hV_open.mem_nhds hPV)
          fun x hx ↦ btLayerAvgAmb_eq_finset_sum hN ω₀ p.1 (m - p.1) (by omega)
            (fun S hS ↦ ⟨(hvan x hx S hS).1, (hvan x hx S hS).2.1⟩))
    exact hdiff_l.const_smul (btSign p.1)
  have hm_eq : (mextDeriv (btPrimitiveAvg hN ω₀) P v : ℝ) =
      ∑ p : Fin (m + 1), btSign p.1 *
        extDeriv (btLayerAvgAmb hN ω₀ p.1 (m - p.1) (by omega)) P.1 v0 := by
    have h1 := congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ ↦ α v0)
      (mextDeriv_opens_eq_extDeriv (ω₀ := btPrimitiveAvgAmb hN ω₀)
        (show ∀ Q : ArchPosCone F₀ N, btPrimitiveAvg hN ω₀ Q = btPrimitiveAvgAmb hN ω₀ Q.1 from
          fun _ ↦ rfl) P)
    refine h1.trans ?_
    have hsum_fd : HasFDerivAt (btPrimitiveAvgAmb hN ω₀)
        (∑ p : Fin (m + 1), fderiv ℝ (fun x ↦ btSign p.1 •
          btLayerAvgAmb hN ω₀ p.1 (m - p.1) (by omega) x) P.1) P.1 :=
      HasFDerivAt.fun_sum fun p _ ↦ (hlayer_diff p).hasFDerivAt
    rw [extDeriv, hsum_fd.fderiv]
    change (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (ArchHermSpace F₀ N) ℝ
        (∑ p : Fin (m + 1), fderiv ℝ (fun x ↦ btSign p.1 •
          btLayerAvgAmb hN ω₀ p.1 (m - p.1) (by omega) x) P.1)) v0 = _
    rw [map_sum, ContinuousAlternatingMap.sum_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change extDeriv (btSign p.1 • btLayerAvgAmb hN ω₀ p.1 (m - p.1) (by omega)) P.1 v0 = _
    rw [extDeriv_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  let A (p : ℕ) : ℝ := if hp : p ≤ m + 1 then btAformAvg hN ω₀ F P p hp v0 else 0
  have hA_eq : ∀ (p : ℕ) (hp : p ≤ m + 1), A p = btAformAvg hN ω₀ F P p hp v0 :=
    fun p hp ↦ by dsimp only [A]; split_ifs; rfl
  have htel : ∀ k : ℕ,
      ∑ p ∈ Finset.range (k + 1), btSign p * (A (p + 1) + (-1 : ℝ) ^ p * A p) =
        A 0 + btSign k * A (k + 1) := by
    intro k
    induction k with
    | zero =>
        have h0 : btSign 0 = 1 := rfl
        simp [h0]; ring
    | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have hc := btSign_cancel k
        have hstep : btSign k * A (k + 1) +
            btSign (k + 1) * (A (k + 2) + (-1 : ℝ) ^ (k + 1) * A (k + 1)) =
            (btSign k + (-1 : ℝ) ^ (k + 1) * btSign (k + 1)) * A (k + 1) +
            btSign (k + 1) * A (k + 2) := by ring
        rw [add_assoc, hstep, hc, zero_mul, zero_add]
  have hsum_eq : ∑ p : Fin (m + 1), btSign p.1 *
        extDeriv (btLayerAvgAmb hN ω₀ p.1 (m - p.1) (by omega)) P.1 v0 =
      ω₀ P.1 v0 + btSign m * cechFormAmb hN (btConstAvg ω₀) P.1 v0 := by
    have hrew : ∀ p : Fin (m + 1), btSign p.1 *
        extDeriv (btLayerAvgAmb hN ω₀ p.1 (m - p.1) (by omega)) P.1 v0 =
        btSign p.1 * (A (p.1 + 1) + (-1 : ℝ) ^ p.1 * A p.1) := fun p ↦ by
      rw [extDeriv_btLayerAvg_eq hN (Nat.lt_succ_iff.mp p.2) hω_cd hω_cl hω_inv P hV_open hPV
        (fun x hx S hS ↦ ⟨(hvan x hx S hS).1, (hvan x hx S hS).2.1⟩)
        (hsum1 P.1 hPV) (hsum0 P.1 hPV) v0,
        hA_eq (p.1 + 1) (by omega), hA_eq p.1 (by omega)]
    simp_rw [hrew]
    have hfin : ∑ p : Fin (m + 1), btSign p.1 * (A (p.1 + 1) + (-1 : ℝ) ^ p.1 * A p.1) =
        ∑ p ∈ Finset.range (m + 1), btSign p * (A (p + 1) + (-1 : ℝ) ^ p * A p) := by
      refine Finset.sum_bij (fun p _ ↦ p.1) (fun p _ ↦ Finset.mem_range.mpr p.2)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun n hn ↦ ⟨⟨n, Finset.mem_range.mp hn⟩, Finset.mem_univ _,
          rfl⟩) fun _ _ ↦ rfl
    rw [hfin, htel m, hA_eq 0 (by omega), hA_eq (m + 1) le_rfl,
      btAformAvg_top_eq_cechForm hN hω_cd hω_cl hω_inv F P
        (fun S hS ↦ ⟨(hvan P.1 hPV S hS).1, (hvan P.1 hPV S hS).2.1⟩)
        (hsum1 P.1 hPV) (hsum0 P.1 hPV) v0]; rfl
  change (mextDeriv (btPrimitiveAvg hN ω₀) P v : ℝ) =
    ω₀ P.1 v0 + btSign m * cechFormAmb hN (btConstAvg ω₀) P.1 v0
  exact hm_eq.trans hsum_eq

end AveragedPrimitive


/-! ### 2. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness over `ℚ` at rank `12` exercising `isSmoothForm_btPrimitiveAvg`
(`\label{prop:br-abt-ground}`). -/
theorem ground_avg_bott_tu (φ : InvCartanForm ℚ 12 2) :
    let hN : (1 : ℕ) ≤ 12 := by omega
    IsSmoothForm 𝓘(ℝ, ArchHermSpace ℚ 12) 1
      (btPrimitiveAvg hN (piNormFormAmb (invSmoothFormAmb φ))) := by
  intro hN
  have hω_cd : ContDiffOn ℝ 1 (piNormFormAmb (invSmoothFormAmb φ))
      (archPosConeOpens ℚ 12 : Set (ArchHermSpace ℚ 12)) := by
    have hsm := isSmoothForm_piNormForm hN ((invSmoothForm φ).isSmoothForm.of_le (by simp))
    exact (isSmoothForm_opens_iff (ω₀ := piNormFormAmb (invSmoothFormAmb φ))
      (fun P ↦ piNormForm_eq_amb hN (invSmoothFormAmb_eq φ) P)).mp hsm
  have hω_cl : ∀ y ∈ (archPosConeOpens ℚ 12 : Set (ArchHermSpace ℚ 12)),
      extDeriv (piNormFormAmb (invSmoothFormAmb φ)) y = 0 := fun y hy ↦ by
    have h1 := mextDeriv_opens_eq_extDeriv (ω₀ := piNormFormAmb (invSmoothFormAmb φ))
      (show ∀ P : ArchPosCone ℚ 12,
        piNormForm hN (invSmoothForm φ).1 P = piNormFormAmb (invSmoothFormAmb φ) P.1 from
          fun P ↦ piNormForm_eq_amb hN (invSmoothFormAmb_eq φ) P) ⟨y, hy⟩
    have hcl : mextDeriv (piNormForm hN (invSmoothForm φ).1) = 0 :=
      ((invSmoothForm φ).isSmoothForm.of_le (by simp)).mextDeriv_mpullback_eq_zero
        ((TauCeti.mextDerivₗ_apply 𝓘(ℝ, ArchHermSpace ℚ 12) 2 (invSmoothForm φ)).symm.trans
          (congrArg Subtype.val (mextDerivₗ_invSmoothForm_eq_zero φ)))
        ((CartanCoframe.contMDiff_piNorm hN).of_le (by simp))
    let P0 : ArchPosCone ℚ 12 := ⟨y, hy⟩
    have hcl_pt : mextDeriv (piNormForm hN (invSmoothForm φ).1) P0 = 0 := congrFun hcl P0
    ext v
    have hv := congrArg (fun α : ArchHermSpace ℚ 12 [⋀^Fin (2 + 1)]→L[ℝ] ℝ ↦ α v) h1
    let vT : Fin (2 + 1) → TangentSpace 𝓘(ℝ, ArchHermSpace ℚ 12) P0 := v
    have hv0 := congrArg (fun α : TangentSpace 𝓘(ℝ, ArchHermSpace ℚ 12) P0
      [⋀^Fin (2 + 1)]→L[ℝ] Bundle.Trivial (ArchPosCone ℚ 12) ℝ P0 ↦ (α vT : ℝ)) hcl_pt
    exact hv.symm.trans hv0
  have hω_inv : ∀ (g : CongProdGroup ℚ 12) (y : ArchHermSpace ℚ 12),
      y ∈ (archPosConeOpens ℚ 12 : Set (ArchHermSpace ℚ 12)) →
        (piNormFormAmb (invSmoothFormAmb φ) (congProdHermAct g y)).compContinuousLinearMap
          (congProdHermAct g) = piNormFormAmb (invSmoothFormAmb φ) y := fun g y hy ↦
    piNormFormAmb_congProd_inv hN (fun γ P ↦ by
      ext v
      let vT : Fin 2 → TangentSpace 𝓘(ℝ, ArchHermSpace ℚ 12) P := v
      have hmp := congrArg
        (fun η : SmoothForm 𝓘(ℝ, ArchHermSpace ℚ 12) (ArchPosCone ℚ 12) ℝ 2 ↦ η.1 P vT)
        (mpullback_archConeAct_invSmoothForm (archEmbed ℚ 12 γ.1.1) φ)
      have hmf : ∀ i, mfderiv 𝓘(ℝ, ArchHermSpace ℚ 12) 𝓘(ℝ, ArchHermSpace ℚ 12)
          (archConeAct (archEmbed ℚ 12 γ.1.1)) P (v i) =
          archHermAct (archEmbed ℚ 12 γ.1.1) (v i) := fun i ↦
        mfderiv_openSubmanifold_apply (f := archConeAct (archEmbed ℚ 12 γ.1.1)) (fun _ ↦ rfl)
          (archHermAct (archEmbed ℚ 12 γ.1.1)).hasFDerivAt (v i)
      rw [SmoothForm.coe_mpullback, TauCeti.mpullback_apply] at hmp
      simp only [vT, hmf, invSmoothFormAmb_eq] at hmp
      exact hmp) g ⟨y, hy⟩
  exact isSmoothForm_btPrimitiveAvg hN hω_cd hω_cl hω_inv

end PaperLib.Algebra.KTheory.BorelRegulator.AvgBottTu

end
