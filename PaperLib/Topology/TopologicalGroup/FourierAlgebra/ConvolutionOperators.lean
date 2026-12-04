/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.TopologicalGroup.FourierAlgebra.Basic
public import PaperLib.Topology.TopologicalGroup.FourierAlgebra.PointwiseProduct
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Regular Representations, Convolution Operators, and Approximate Identities in `A(G)`

This module develops the foundational `L²(G, μ)` operator calculus and approximate identity
machinery on any locally compact Hausdorff Borel topological group `G` equipped with a regular
left Haar measure `μ` (without assuming `SecondCountableTopology G` or `SigmaFinite μ`), under
standard Lean axioms:

1. **Unimodular inversion invariance**: `isInvInvariant_of_isMulRightInvariant` proves
   `μ.IsInvInvariant` from `μ.IsHaarMeasure`, `μ.Regular`, and `μ.IsMulRightInvariant`.
2. **Regular and conjugation involutions**: `invLp`, `rightRegular`, `conjLp`, and `invConj` on
   `Lp ℂ 2 μ`.
3. **Convolution algebra and pairing bound**: `ccStar`, `ccConv`, `leftConvOp`, `rightConvOp`,
   adjoint and multiplicative homomorphisms, and `norm_integral_cc_mul_le`.
4. **Approximate identity net**: `exists_approxId_nhds` and `L²` convergence of right/left
   convolutions against compactly supported symmetric Dirac nets.

## References

- R. Godement, *Les fonctions de type positif et la théorie des groupes*, Trans. Amer. Math. Soc.
  **63** (1948), 1–84, doi:10.1090/s0002-9947-1948-0023243-1.
- P. Eymard, *L'algèbre de Fourier d'un groupe localement compact*, Bull. Soc. Math. France **92**
  (1964), 181–236, doi:10.24033/bsmf.1607.
- E. Kaniuth and A. T.-M. Lau, *Fourier and Fourier-Stieltjes Algebras on Locally Compact Groups*,
  Mathematical Surveys and Monographs, vol. 231, Amer. Math. Soc., 2018,
  doi:10.1090/surv/231.
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped CompactlySupported ComplexConjugate ENNReal InnerProductSpace NNReal Pointwise
open scoped ZeroAtInfty

namespace PaperLib.TopologicalGroup.FourierAlgebra

/-! ### Section 1: Inversion invariance of regular unimodular Haar measures -/

section InvInvariant

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Every regular left Haar measure `μ` that is also right-invariant (`μ.IsMulRightInvariant`)
is inversion-invariant (`μ.IsInvInvariant`). -/
theorem isInvInvariant_of_isMulRightInvariant
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] [μ.IsMulRightInvariant] :
    μ.IsInvInvariant := by
  have hleft : μ.inv.IsMulLeftInvariant := ⟨fun g ↦ by
    rw [Measure.inv_def, Measure.map_map (continuous_const_mul g).measurable
      continuous_inv.measurable]
    have hcomp : (fun x : G ↦ g * x) ∘ Inv.inv = Inv.inv ∘ (fun x : G ↦ x * g⁻¹) := by
      funext x; simp [mul_inv_rev]
    rw [hcomp, ← Measure.map_map continuous_inv.measurable (continuous_mul_const g⁻¹).measurable,
      Measure.IsMulRightInvariant.map_mul_right_eq_self g⁻¹]⟩
  have hreg : μ.inv.Regular := Measure.Regular.inv
  have hfin : IsFiniteMeasureOnCompacts μ.inv := ⟨fun K hK ↦ by
    rw [Measure.inv_apply]; exact hK.inv.measure_lt_top⟩
  have hsmul : μ.inv = μ.inv.haarScalarFactor μ • μ :=
    Measure.isMulLeftInvariant_eq_smul_of_regular μ.inv μ
  obtain ⟨V, hV_comp, hV_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let K : Set G := V ∩ V⁻¹
  have hK_comp : IsCompact K := hV_comp.inter hV_comp.inv
  have hV_inv_nhds : V⁻¹ ∈ 𝓝 (1 : G) := by
    have hpre : Inv.inv ⁻¹' V ∈ 𝓝 (1 : G)⁻¹ :=
      continuousAt_inv.preimage_mem_nhds (by simpa using hV_nhds)
    simpa using hpre
  obtain ⟨U, hUK, hU_open, h1U⟩ := mem_nhds_iff.mp (Filter.inter_mem hV_nhds hV_inv_nhds)
  have hK_pos : 0 < μ K := (hU_open.measure_pos μ ⟨1, h1U⟩).trans_le (measure_mono hUK)
  have hK_inv : K⁻¹ = K := by ext x; simp [K, and_comm]
  have hinvK : μ.inv K = μ K := by rw [Measure.inv_apply, hK_inv]
  have hsmulK := congrArg (fun ν : Measure G ↦ ν K) hsmul
  rw [hinvK, FunLike.coe_smul, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul] at hsmulK
  have hmul : (μ.inv.haarScalarFactor μ : ℝ≥0∞) * μ K = 1 * μ K := by
    simpa [one_mul] using hsmulK.symm
  have hc1 : (μ.inv.haarScalarFactor μ : ℝ≥0∞) = 1 :=
    (ENNReal.mul_left_inj hK_pos.ne' hK_comp.measure_lt_top.ne).mp hmul
  have hc1' : μ.inv.haarScalarFactor μ = 1 :=
    NNReal.coe_injective (by simpa using congrArg ENNReal.toReal hc1)
  exact ⟨by rw [hsmul, hc1', one_smul]⟩

end InvInvariant

/-! ### Section 2: Unitary involutions and right regular representation on `L²(G, μ)` -/

section RegularOps

section InvAndRight

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G)

/-- Unitary inversion involution `(invLp μ ξ)(x) = ξ(x⁻¹)` on `Lp ℂ 2 μ`. -/
noncomputable def invLp [μ.IsInvInvariant] : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  let L := Lp.compMeasurePreservingₗᵢ ℂ Inv.inv (Measure.measurePreserving_inv μ)
  have hinv (ξ : Lp ℂ 2 μ) : L (L ξ) = ξ := by
    refine Lp.ext ?_
    have h1 := Lp.coeFn_compMeasurePreserving (L ξ) (Measure.measurePreserving_inv μ)
    have h2 := (Measure.measurePreserving_inv μ).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving ξ (Measure.measurePreserving_inv μ))
    filter_upwards [h1, h2] with x hx1 hx2
    simp only [Function.comp_apply, inv_inv] at hx2
    exact hx1.trans hx2
  { toLinearEquiv :=
      { toLinearMap := L.toLinearMap
        invFun := L
        left_inv := hinv
        right_inv := hinv }
    norm_map' := L.norm_map }

theorem coeFn_invLp [μ.IsInvInvariant] (ξ : Lp ℂ 2 μ) :
    (invLp μ ξ : G → ℂ) =ᵐ[μ] fun x : G ↦ ξ x⁻¹ :=
  Lp.coeFn_compMeasurePreserving ξ (Measure.measurePreserving_inv μ)

@[simp]
theorem invLp_invLp [μ.IsInvInvariant] (ξ : Lp ℂ 2 μ) : invLp μ (invLp μ ξ) = ξ :=
  (invLp μ).left_inv ξ

/-- Unitary right regular representation `(rightRegular μ g ξ)(x) = ξ(x * g)` on `Lp ℂ 2 μ`. -/
noncomputable def rightRegular [μ.IsMulRightInvariant] (g : G) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  let L := Lp.compMeasurePreservingₗᵢ ℂ (fun x : G ↦ x * g)
    (MeasureTheory.measurePreserving_mul_right μ g)
  let R := Lp.compMeasurePreservingₗᵢ ℂ (fun x : G ↦ x * g⁻¹)
    (MeasureTheory.measurePreserving_mul_right μ g⁻¹)
  have hLR (ξ : Lp ℂ 2 μ) : R (L ξ) = ξ := by
    refine Lp.ext ?_
    have h1 := Lp.coeFn_compMeasurePreserving (L ξ)
      (MeasureTheory.measurePreserving_mul_right μ g⁻¹)
    have h2 :=
      (MeasureTheory.measurePreserving_mul_right μ g⁻¹).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving ξ (MeasureTheory.measurePreserving_mul_right μ g))
    filter_upwards [h1, h2] with x hx1 hx2
    simp only [Function.comp_apply, inv_mul_cancel_right] at hx2
    exact hx1.trans hx2
  have hRL (ξ : Lp ℂ 2 μ) : L (R ξ) = ξ := by
    refine Lp.ext ?_
    have h1 := Lp.coeFn_compMeasurePreserving (R ξ) (MeasureTheory.measurePreserving_mul_right μ g)
    have h2 := (MeasureTheory.measurePreserving_mul_right μ g).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving ξ (MeasureTheory.measurePreserving_mul_right μ g⁻¹))
    filter_upwards [h1, h2] with x hx1 hx2
    simp only [Function.comp_apply, mul_inv_cancel_right] at hx2
    exact hx1.trans hx2
  { toLinearEquiv :=
      { toLinearMap := L.toLinearMap
        invFun := R
        left_inv := hLR
        right_inv := hRL }
    norm_map' := L.norm_map }

theorem coeFn_rightRegular [μ.IsMulRightInvariant] (g : G) (ξ : Lp ℂ 2 μ) :
    (rightRegular μ g ξ : G → ℂ) =ᵐ[μ] fun x : G ↦ ξ (x * g) :=
  Lp.coeFn_compMeasurePreserving ξ (MeasureTheory.measurePreserving_mul_right μ g)

theorem rightRegular_mul [μ.IsMulRightInvariant] (g h : G) (ξ : Lp ℂ 2 μ) :
    rightRegular μ (g * h) ξ = rightRegular μ g (rightRegular μ h ξ) := by
  refine Lp.ext ?_
  have h1 := coeFn_rightRegular μ (g * h) ξ
  have h2 := coeFn_rightRegular μ g (rightRegular μ h ξ)
  have h3 := (MeasureTheory.measurePreserving_mul_right μ g).quasiMeasurePreserving.ae_eq_comp
    (coeFn_rightRegular μ h ξ)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  simp only [Function.comp_apply] at hx3; rw [hx1, hx2, hx3, mul_assoc]

@[simp]
theorem rightRegular_one [μ.IsMulRightInvariant] (ξ : Lp ℂ 2 μ) : rightRegular μ 1 ξ = ξ := by
  refine Lp.ext ?_; filter_upwards [coeFn_rightRegular μ 1 ξ] with x hx; rw [hx, mul_one]

@[simp]
theorem rightRegular_symm_eq [μ.IsMulRightInvariant] (g : G) :
    (rightRegular μ g).symm = rightRegular μ g⁻¹ := by
  refine LinearIsometryEquiv.ext fun ξ ↦ (rightRegular μ g).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply, ← rightRegular_mul, mul_inv_cancel, rightRegular_one]

theorem invLp_rightRegular [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    (g : G) (ξ : Lp ℂ 2 μ) :
    invLp μ (rightRegular μ g ξ) = μ.leftRegular ℂ ℂ 2 g (invLp μ ξ) := by
  refine Lp.ext ?_
  have h1 := coeFn_invLp μ (rightRegular μ g ξ)
  have h2 := (Measure.measurePreserving_inv μ).quasiMeasurePreserving.ae_eq_comp
    (coeFn_rightRegular μ g ξ)
  have h3 := μ.coeFn_leftRegular (𝕜 := ℂ) (E := ℂ) (p := 2) g (invLp μ ξ)
  have h4 := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp (coeFn_invLp μ ξ)
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  simp only [Function.comp_apply] at hx2 hx4
  rw [hx1, hx2, hx3, hx4, mul_inv_rev, inv_inv]

theorem continuous_rightRegular_apply [LocallyCompactSpace G] [μ.IsHaarMeasure] [μ.Regular]
    [μ.IsMulRightInvariant] [μ.IsInvInvariant] (ξ : Lp ℂ 2 μ) :
    Continuous (fun g : G ↦ rightRegular μ g ξ) := by
  have heq : (fun g : G ↦ rightRegular μ g ξ) =
      fun g : G ↦ invLp μ (μ.leftRegular ℂ ℂ 2 g (invLp μ ξ)) := funext fun g ↦ by
    have h := congrArg (invLp μ) (invLp_rightRegular μ g ξ)
    rwa [invLp_invLp] at h
  rw [heq]
  exact (invLp μ).continuous.comp
    (MeasureTheory.Measure.continuous_leftRegular_apply μ (𝕜 := ℂ) (E := ℂ) (p := 2)
      (by norm_num) (invLp μ ξ))

end InvAndRight

section ConjAndInvConj

/-- Pointwise complex conjugation on `Lp ℂ 2 μ`. -/
noncomputable def conjLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (ξ : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.compLp ξ

theorem coeFn_conjLp {α : Type*} [MeasurableSpace α] {μ : Measure α} (ξ : Lp ℂ 2 μ) :
    (conjLp ξ : α → ℂ) =ᵐ[μ] fun x ↦ starRingEnd ℂ (ξ x) :=
  (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.coeFn_compLp ξ

@[simp]
theorem conjLp_conjLp {α : Type*} [MeasurableSpace α] {μ : Measure α} (ξ : Lp ℂ 2 μ) :
    conjLp (conjLp ξ) = ξ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_conjLp (conjLp ξ), coeFn_conjLp ξ] with x h1 h2
  rw [h1, h2, starRingEnd_self_apply]

theorem conjLp_add {α : Type*} [MeasurableSpace α] {μ : Measure α} (ξ₁ ξ₂ : Lp ℂ 2 μ) :
    conjLp (ξ₁ + ξ₂) = conjLp ξ₁ + conjLp ξ₂ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_conjLp (ξ₁ + ξ₂), Lp.coeFn_add ξ₁ ξ₂,
    Lp.coeFn_add (conjLp ξ₁) (conjLp ξ₂), coeFn_conjLp ξ₁, coeFn_conjLp ξ₂]
    with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, map_add, h3, Pi.add_apply, h4, h5]

theorem conjLp_smul {α : Type*} [MeasurableSpace α] {μ : Measure α} (c : ℂ) (ξ : Lp ℂ 2 μ) :
    conjLp (c • ξ) = starRingEnd ℂ c • conjLp ξ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_conjLp (c • ξ), Lp.coeFn_smul c ξ,
    Lp.coeFn_smul (starRingEnd ℂ c) (conjLp ξ), coeFn_conjLp ξ] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, map_mul, h3, Pi.smul_apply, smul_eq_mul, h4]

theorem conjLp_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} (ξ₁ ξ₂ : Lp ℂ 2 μ) :
    conjLp (ξ₁ - ξ₂) = conjLp ξ₁ - conjLp ξ₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, conjLp_add, ← neg_one_smul ℂ ξ₂, conjLp_smul,
    map_neg, map_one, neg_one_smul]

@[simp]
theorem norm_conjLp {α : Type*} [MeasurableSpace α] {μ : Measure α} (ξ : Lp ℂ 2 μ) :
    ‖conjLp ξ‖ = ‖ξ‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [coeFn_conjLp ξ] with x hx; rw [hx, RCLike.norm_conj]

theorem inner_conjLp {α : Type*} [MeasurableSpace α] {μ : Measure α} (ξ η : Lp ℂ 2 μ) :
    ⟪conjLp ξ, conjLp η⟫_ℂ = ⟪η, ξ⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_conjLp ξ, coeFn_conjLp η] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, starRingEnd_self_apply, mul_comm]

theorem continuous_conjLp {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    Continuous (conjLp (μ := μ)) := by
  rw [continuous_iff_continuousAt]; intro ξ₀; rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨ε, hε, fun {ξ} hξ ↦ ?_⟩
  rw [dist_eq_norm, ← conjLp_sub, norm_conjLp]; simpa [dist_eq_norm] using hξ

/-- Real-linear isometric conjugation operator on `Lp ℂ 2 μ`. -/
noncomputable def conjLpRealCLM {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := conjLp, map_add' := conjLp_add
      map_smul' := fun r ξ ↦ by
        have h1 : r • ξ = (r : ℂ) • ξ := (Complex.coe_smul r ξ).symm
        have h2 : r • conjLp ξ = (r : ℂ) • conjLp ξ := (Complex.coe_smul r (conjLp ξ)).symm
        simp only [RingHom.id_apply]
        rw [h1, h2, conjLp_smul, Complex.conj_ofReal] }
    1 fun ξ ↦ by change ‖conjLp ξ‖ ≤ 1 * ‖ξ‖; rw [one_mul, norm_conjLp]

theorem conjLp_leftRegular {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant] (g : G)
    (ξ : Lp ℂ 2 μ) : conjLp (μ.leftRegular ℂ ℂ 2 g ξ) = μ.leftRegular ℂ ℂ 2 g (conjLp ξ) := by
  refine Lp.ext ?_
  have h1 := coeFn_conjLp (μ.leftRegular ℂ ℂ 2 g ξ)
  have h2 := μ.coeFn_leftRegular (𝕜 := ℂ) (E := ℂ) (p := 2) g ξ
  have h3 := μ.coeFn_leftRegular (𝕜 := ℂ) (E := ℂ) (p := 2) g (conjLp ξ)
  have h4 := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp (coeFn_conjLp ξ)
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  simp only [Function.comp_apply] at hx4; rw [hx1, hx2, hx3, hx4]

theorem rightRegular_comm_leftRegular {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (g h : G) (ξ : Lp ℂ 2 μ) :
    rightRegular μ g (μ.leftRegular ℂ ℂ 2 h ξ) = μ.leftRegular ℂ ℂ 2 h (rightRegular μ g ξ) := by
  refine Lp.ext ?_
  have h1 := coeFn_rightRegular μ g (μ.leftRegular ℂ ℂ 2 h ξ)
  have h2 := (MeasureTheory.measurePreserving_mul_right μ g).quasiMeasurePreserving.ae_eq_comp
    (μ.coeFn_leftRegular (𝕜 := ℂ) (E := ℂ) (p := 2) h ξ)
  have h3 := μ.coeFn_leftRegular (𝕜 := ℂ) (E := ℂ) (p := 2) h (rightRegular μ g ξ)
  have h4 := (measurePreserving_mul_left μ h⁻¹).quasiMeasurePreserving.ae_eq_comp
    (coeFn_rightRegular μ g ξ)
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  simp only [Function.comp_apply] at hx2 hx4; rw [hx1, hx2, hx3, hx4, mul_assoc]

/-- Tomita–Takesaki anti-unitary involution `(invConj μ ξ)(x) = conj (ξ x⁻¹)` on `Lp ℂ 2 μ`. -/
noncomputable def invConj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsInvInvariant]
    (ξ : Lp ℂ 2 μ) : Lp ℂ 2 μ := conjLp (invLp μ ξ)

theorem coeFn_invConj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsInvInvariant]
    (ξ : Lp ℂ 2 μ) : (invConj μ ξ : G → ℂ) =ᵐ[μ] fun x ↦ starRingEnd ℂ (ξ x⁻¹) := by
  filter_upwards [coeFn_conjLp (invLp μ ξ), coeFn_invLp μ ξ] with x h1 h2; rw [invConj, h1, h2]

@[simp]
theorem invConj_invConj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsInvInvariant]
    (ξ : Lp ℂ 2 μ) : invConj μ (invConj μ ξ) = ξ := by
  refine Lp.ext ?_
  have h1 := coeFn_invConj μ (invConj μ ξ)
  have h2 := (Measure.measurePreserving_inv μ).quasiMeasurePreserving.ae_eq_comp
    (coeFn_invConj μ ξ)
  filter_upwards [h1, h2] with x hx1 hx2
  simp only [Function.comp_apply] at hx2; rw [hx1, hx2, starRingEnd_self_apply, inv_inv]

theorem invConj_add {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsInvInvariant]
    (ξ₁ ξ₂ : Lp ℂ 2 μ) : invConj μ (ξ₁ + ξ₂) = invConj μ ξ₁ + invConj μ ξ₂ := by
  simp only [invConj, map_add, conjLp_add]

theorem invConj_smul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsInvInvariant]
    (c : ℂ) (ξ : Lp ℂ 2 μ) : invConj μ (c • ξ) = starRingEnd ℂ c • invConj μ ξ := by
  simp only [invConj, map_smul, conjLp_smul]

theorem invConj_sub {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsInvInvariant]
    (ξ₁ ξ₂ : Lp ℂ 2 μ) : invConj μ (ξ₁ - ξ₂) = invConj μ ξ₁ - invConj μ ξ₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, invConj_add, ← neg_one_smul ℂ ξ₂, invConj_smul,
    map_neg, map_one, neg_one_smul]

theorem inner_invConj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsInvInvariant]
    (ξ η : Lp ℂ 2 μ) : ⟪invConj μ ξ, invConj μ η⟫_ℂ = ⟪η, ξ⟫_ℂ := by
  simp only [invConj, inner_conjLp, (invLp μ).inner_map_map]

theorem continuous_invConj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsInvInvariant] : Continuous (invConj μ) := (continuous_conjLp μ).comp (invLp μ).continuous

theorem invLp_eq_conjLp_of_invConj_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsInvInvariant] {ξ : Lp ℂ 2 μ} (h : invConj μ ξ = ξ) :
    invLp μ ξ = conjLp ξ := by
  have h1 := congrArg conjLp h
  simpa [invConj, conjLp_conjLp] using h1

end ConjAndInvConj

end RegularOps

/-! ### Section 3: Convolution operators on `C_c(G, ℂ)` and Fourier algebra pairing bound -/

section ConvolutionOps

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Involution `f^*(x) = conj (f x⁻¹)` on `CompactlySupportedContinuousMap G ℂ`. -/
noncomputable def ccStar (f : C_c(G, ℂ)) : C_c(G, ℂ) where
  toFun x := starRingEnd ℂ (f x⁻¹)
  continuous_toFun := Complex.continuous_conj.comp (f.continuous.comp continuous_inv)
  hasCompactSupport' :=
    (f.hasCompactSupport.comp_homeomorph (Homeomorph.inv G)).comp_left (map_zero _)

@[simp]
theorem ccStar_apply (f : C_c(G, ℂ)) (x : G) : ccStar f x = starRingEnd ℂ (f x⁻¹) := by rfl

/-- Pointwise complex conjugation on `CompactlySupportedContinuousMap X ℂ`. -/
noncomputable def ccConj {X : Type*} [TopologicalSpace X] (f : C_c(X, ℂ)) : C_c(X, ℂ) where
  toFun x := starRingEnd ℂ (f x)
  continuous_toFun := Complex.continuous_conj.comp f.continuous
  hasCompactSupport' := f.hasCompactSupport.comp_left (map_zero _)

@[simp]
theorem ccConj_apply {X : Type*} [TopologicalSpace X] (f : C_c(X, ℂ)) (x : X) :
    ccConj f x = starRingEnd ℂ (f x) := by rfl

section ConvOperators

variable [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

/-- Convolution `(f₁ * f₂)(x) = ∫ y, f₁ y * f₂ (y⁻¹ * x) ∂μ` on `C_c(G, ℂ)`. -/
noncomputable def ccConv (f₁ f₂ : C_c(G, ℂ)) : C_c(G, ℂ) where
  toFun x := ∫ y, f₁ y * f₂ (y⁻¹ * x) ∂μ
  continuous_toFun := by
    refine continuous_integral_of_compact_support μ f₁.hasCompactSupport ?_ fun x y hy ↦ ?_
    · exact (f₁.continuous.comp continuous_snd).mul
        (f₂.continuous.comp ((continuous_snd.inv).mul continuous_fst))
    · simp [image_eq_zero_of_notMem_tsupport hy]
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact
      (f₁.hasCompactSupport.mul f₂.hasCompactSupport) fun x hx ↦ ?_
    by_contra hnot; apply hx
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases h1 : f₁ y = 0
    · simp [h1]
    · have h2 : f₂ (y⁻¹ * x) = 0 := by
        by_contra hne
        exact hnot ⟨y, subset_tsupport _ h1, y⁻¹ * x, subset_tsupport _ hne, by simp⟩
      simp [h2]

@[simp]
theorem ccConv_apply (f₁ f₂ : C_c(G, ℂ)) (x : G) :
    ccConv μ f₁ f₂ x = ∫ y, f₁ y * f₂ (y⁻¹ * x) ∂μ := by rfl

end ConvOperators

variable [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

private theorem integrable_leftConvIntegrand (f : C_c(G, ℂ)) (ξ : Lp ℂ 2 μ) :
    Integrable (fun y : G ↦ f y • (μ.leftRegular ℂ ℂ 2 y ξ)) μ :=
  (f.continuous.smul (MeasureTheory.Measure.continuous_leftRegular_apply μ (𝕜 := ℂ) (E := ℂ)
    (p := 2) (by norm_num) ξ)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport fun _ hy ↦
      subset_tsupport _ fun h0 ↦ hy (by simp [h0]))

/-- Left regular integrated convolution operator `ξ ↦ ∫ y, f y • λ(y) ξ ∂μ` on `Lp ℂ 2 μ`. -/
noncomputable def leftConvOp (f : C_c(G, ℂ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ∫ y, f y • (μ.leftRegular ℂ ℂ 2 y ξ) ∂μ
      map_add' := fun ξ₁ ξ₂ ↦ by
        simp_rw [map_add, smul_add]
        exact integral_add (integrable_leftConvIntegrand μ f ξ₁)
          (integrable_leftConvIntegrand μ f ξ₂)
      map_smul' := fun c ξ ↦ by
        simp only [RingHom.id_apply]; simp_rw [map_smul, smul_comm (f _) c, ← integral_smul] }
    (∫ y, ‖f y‖ ∂μ)
    fun ξ ↦ by
      change ‖∫ y, f y • (μ.leftRegular ℂ ℂ 2 y ξ) ∂μ‖ ≤ (∫ y, ‖f y‖ ∂μ) * ‖ξ‖
      calc ‖∫ y, f y • (μ.leftRegular ℂ ℂ 2 y ξ) ∂μ‖
          ≤ ∫ y, ‖f y • (μ.leftRegular ℂ ℂ 2 y ξ)‖ ∂μ := norm_integral_le_integral_norm _
        _ = ∫ y, ‖f y‖ * ‖ξ‖ ∂μ := integral_congr_ae (Eventually.of_forall fun y ↦ by
            dsimp only; rw [norm_smul, MeasureTheory.Measure.norm_leftRegular_apply])
        _ = (∫ y, ‖f y‖ ∂μ) * ‖ξ‖ := integral_mul_const _ _

theorem leftConvOp_apply (f : C_c(G, ℂ)) (ξ : Lp ℂ 2 μ) :
    leftConvOp μ f ξ = ∫ y, f y • (μ.leftRegular ℂ ℂ 2 y ξ) ∂μ := by rfl

theorem norm_leftConvOp_le (f : C_c(G, ℂ)) : ‖leftConvOp μ f‖ ≤ ∫ y, ‖f y‖ ∂μ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ norm_nonneg _) _

private theorem integrable_rightConvIntegrand [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    (f : C_c(G, ℂ)) (ξ : Lp ℂ 2 μ) :
    Integrable (fun y : G ↦ f y • (rightRegular μ y⁻¹ ξ)) μ :=
  (f.continuous.smul ((continuous_rightRegular_apply μ ξ).comp
    continuous_inv)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport fun _ hy ↦
      subset_tsupport _ fun h0 ↦ hy (by simp [h0]))

/-- Right regular integrated convolution operator `ξ ↦ ∫ y, f y • ρ(y⁻¹) ξ ∂μ` on `Lp ℂ 2 μ`. -/
noncomputable def rightConvOp [μ.IsMulRightInvariant] [μ.IsInvInvariant] (f : C_c(G, ℂ)) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ∫ y, f y • (rightRegular μ y⁻¹ ξ) ∂μ
      map_add' := fun ξ₁ ξ₂ ↦ by
        simp_rw [map_add, smul_add]
        exact integral_add (integrable_rightConvIntegrand μ f ξ₁)
          (integrable_rightConvIntegrand μ f ξ₂)
      map_smul' := fun c ξ ↦ by
        simp only [RingHom.id_apply]; simp_rw [map_smul, smul_comm (f _) c, ← integral_smul] }
    (∫ y, ‖f y‖ ∂μ)
    fun ξ ↦ by
      change ‖∫ y, f y • (rightRegular μ y⁻¹ ξ) ∂μ‖ ≤ (∫ y, ‖f y‖ ∂μ) * ‖ξ‖
      calc ‖∫ y, f y • (rightRegular μ y⁻¹ ξ) ∂μ‖
          ≤ ∫ y, ‖f y • (rightRegular μ y⁻¹ ξ)‖ ∂μ := norm_integral_le_integral_norm _
        _ = ∫ y, ‖f y‖ * ‖ξ‖ ∂μ := integral_congr_ae (Eventually.of_forall fun y ↦ by
            dsimp only; rw [norm_smul, LinearIsometryEquiv.norm_map])
        _ = (∫ y, ‖f y‖ ∂μ) * ‖ξ‖ := integral_mul_const _ _

theorem rightConvOp_apply [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    (f : C_c(G, ℂ)) (ξ : Lp ℂ 2 μ) :
    rightConvOp μ f ξ = ∫ y, f y • (rightRegular μ y⁻¹ ξ) ∂μ := by rfl

theorem norm_rightConvOp_le [μ.IsMulRightInvariant] [μ.IsInvInvariant] (f : C_c(G, ℂ)) :
    ‖rightConvOp μ f‖ ≤ ∫ y, ‖f y‖ ∂μ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ norm_nonneg _) _

theorem leftConvOp_add (f₁ f₂ : C_c(G, ℂ)) :
    leftConvOp μ (f₁ + f₂) = leftConvOp μ f₁ + leftConvOp μ f₂ := by
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  simp only [add_apply, leftConvOp_apply, CompactlySupportedContinuousMap.coe_add, Pi.add_apply,
    add_smul]
  exact integral_add (integrable_leftConvIntegrand μ f₁ ξ) (integrable_leftConvIntegrand μ f₂ ξ)

theorem leftConvOp_smul (c : ℂ) (f : C_c(G, ℂ)) :
    leftConvOp μ (c • f) = c • leftConvOp μ f := by
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  simp only [smul_apply, leftConvOp_apply]
  have hcoe : (fun y : G ↦ (c • f) y • (μ.leftRegular ℂ ℂ 2 y ξ)) =
      fun y : G ↦ c • (f y • (μ.leftRegular ℂ ℂ 2 y ξ)) := funext fun y ↦ by
    change (c * f y) • _ = _; rw [mul_smul]
  rw [hcoe, integral_smul]

theorem leftConvOp_sum {ι : Type*} (s : Finset ι) (f : ι → C_c(G, ℂ)) :
    leftConvOp μ (∑ i ∈ s, f i) = ∑ i ∈ s, leftConvOp μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ContinuousLinearMap.ext fun ξ ↦ by simp [leftConvOp_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, leftConvOp_add, ih]

theorem inner_leftConvOp (f : C_c(G, ℂ)) (ξ η : Lp ℂ 2 μ) :
    ⟪η, leftConvOp μ f ξ⟫_ℂ = ∫ y, f y * ⟪η, μ.leftRegular ℂ ℂ 2 y ξ⟫_ℂ ∂μ := by
  rw [leftConvOp_apply]
  have hcomm := (innerSL ℂ η).integral_comp_comm (integrable_leftConvIntegrand μ f ξ)
  change (innerSL ℂ η) (∫ y, f y • (μ.leftRegular ℂ ℂ 2 y ξ) ∂μ) = _
  rw [← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  change ⟪η, f y • (μ.leftRegular ℂ ℂ 2 y ξ)⟫_ℂ = _; rw [inner_smul_right]

omit [LocallyCompactSpace G] [μ.Regular] in
theorem inner_ccToLp_rightRegular [μ.IsMulRightInvariant]
    (f h : C_c(G, ℂ)) (g : G) :
    ⟪ccToLp μ h, rightRegular μ g (ccToLp μ f)⟫_ℂ =
      ∫ x, starRingEnd ℂ (h x) * f (x * g) ∂μ := by
  rw [L2.inner_def]
  have hshift := (MeasureTheory.measurePreserving_mul_right μ g).quasiMeasurePreserving.ae_eq_comp
    (ccToLp_coeFn μ f)
  refine integral_congr_ae ?_
  filter_upwards [ccToLp_coeFn μ h, coeFn_rightRegular μ g (ccToLp μ f), hshift]
    with x hx1 hx2 hx3
  simp only [Function.comp_apply] at hx3; rw [hx1, hx2.trans hx3, RCLike.inner_apply, mul_comm]

theorem lp_eq_of_inner_ccToLp_eq {a b : Lp ℂ 2 μ}
    (h : ∀ k : C_c(G, ℂ), ⟪ccToLp μ k, a⟫_ℂ = ⟪ccToLp μ k, b⟫_ℂ) : a = b := by
  suffices h0 : ∀ ξ : Lp ℂ 2 μ, ⟪ξ, a - b⟫_ℂ = 0 by
    have h1 := h0 (a - b); rw [inner_self_eq_zero] at h1; exact sub_eq_zero.mp h1
  intro ξ
  refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    (norm_nonneg (⟪ξ, a - b⟫_ℂ)))
  rw [zero_add]
  let M : ℝ := ‖a - b‖ + 1; have hM : 0 < M := by positivity
  obtain ⟨k, hk⟩ := exists_cc_norm_sub_lt (μ := μ) ξ (div_pos hε hM)
  have hkab : ⟪ccToLp μ k, a - b⟫_ℂ = 0 := by rw [inner_sub_right, h k, sub_self]
  calc ‖⟪ξ, a - b⟫_ℂ‖ = ‖⟪ξ - ccToLp μ k, a - b⟫_ℂ‖ := by rw [inner_sub_left, hkab, sub_zero]
    _ ≤ ‖ξ - ccToLp μ k‖ * ‖a - b‖ := norm_inner_le_norm _ _
    _ ≤ (ε / M) * ‖a - b‖ := mul_le_mul_of_nonneg_right hk.le (norm_nonneg _)
    _ < (ε / M) * M := mul_lt_mul_of_pos_left (by dsimp only [M]; linarith) (div_pos hε hM)
    _ = ε := div_mul_cancel₀ _ hM.ne'

theorem leftConvOp_ccToLp [T2Space G] (f h : C_c(G, ℂ)) :
    leftConvOp μ f (ccToLp μ h) = ccToLp μ (ccConv μ f h) := by
  refine lp_eq_of_inner_ccToLp_eq μ fun k ↦ ?_
  rw [inner_leftConvOp]
  have hinner : ∀ y : G, ⟪ccToLp μ k, μ.leftRegular ℂ ℂ 2 y (ccToLp μ h)⟫_ℂ =
      ∫ x, starRingEnd ℂ (k x) * h (y⁻¹ * x) ∂μ := fun y ↦ by
    rw [← coeff_apply]; exact cc_leftRegularCoeff_eq_integral μ h k y
  simp_rw [hinner, ← integral_const_mul]
  let F : G → G → ℂ := fun y x ↦ f y * (starRingEnd ℂ (k x) * h (y⁻¹ * x))
  have hF_cont : Continuous (Function.uncurry F) :=
    (f.continuous.comp continuous_fst).mul
      ((Complex.continuous_conj.comp (k.continuous.comp continuous_snd)).mul
        (h.continuous.comp (continuous_fst.inv.mul continuous_snd)))
  have hF_supp : ∀ y x, y ∉ tsupport (f : G → ℂ) ∨ x ∉ tsupport (k : G → ℂ) → F y x = 0 := by
    rintro y x (hy | hx) <;> simp [F, image_eq_zero_of_notMem_tsupport (by assumption)]
  rw [integral_integral_swap_of_compact_support μ μ f.hasCompactSupport k.hasCompactSupport
    hF_cont hF_supp]
  have hinner_x : ∀ x : G, ∫ y, F y x ∂μ = starRingEnd ℂ (k x) * ccConv μ f h x := fun x ↦ by
    have hrew : (fun y : G ↦ F y x) = fun y : G ↦ starRingEnd ℂ (k x) * (f y * h (y⁻¹ * x)) :=
      funext fun y ↦ by simp only [F]; ring
    rw [hrew, integral_const_mul, ccConv_apply]
  simp_rw [hinner_x]
  rw [L2.inner_def]
  refine (integral_congr_ae ?_).symm
  filter_upwards [ccToLp_coeFn μ k, ccToLp_coeFn μ (ccConv μ f h)] with x hx1 hx2
  rw [hx1, hx2, RCLike.inner_apply, mul_comm]

theorem rightConvOp_ccToLp [T2Space G] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    (h f : C_c(G, ℂ)) : rightConvOp μ h (ccToLp μ f) = ccToLp μ (ccConv μ f h) := by
  refine lp_eq_of_inner_ccToLp_eq μ fun k ↦ ?_
  rw [rightConvOp_apply]
  have hcomm := (innerSL ℂ (ccToLp μ k)).integral_comp_comm
    (integrable_rightConvIntegrand μ h (ccToLp μ f))
  have h1 : ⟪ccToLp μ k, ∫ y, h y • rightRegular μ y⁻¹ (ccToLp μ f) ∂μ⟫_ℂ =
      ∫ y, h y * ⟪ccToLp μ k, rightRegular μ y⁻¹ (ccToLp μ f)⟫_ℂ ∂μ := by
    change (innerSL ℂ (ccToLp μ k)) (∫ y, h y • rightRegular μ y⁻¹ (ccToLp μ f) ∂μ) = _
    rw [← hcomm]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    change ⟪ccToLp μ k, h y • rightRegular μ y⁻¹ (ccToLp μ f)⟫_ℂ = _; rw [inner_smul_right]
  rw [h1]
  simp_rw [inner_ccToLp_rightRegular μ f k, ← integral_const_mul]
  let F : G → G → ℂ := fun y x ↦ h y * (starRingEnd ℂ (k x) * f (x * y⁻¹))
  have hF_cont : Continuous (Function.uncurry F) :=
    (h.continuous.comp continuous_fst).mul
      ((Complex.continuous_conj.comp (k.continuous.comp continuous_snd)).mul
        (f.continuous.comp (continuous_snd.mul continuous_fst.inv)))
  have hF_supp : ∀ y x, y ∉ tsupport (h : G → ℂ) ∨ x ∉ tsupport (k : G → ℂ) → F y x = 0 := by
    rintro y x (hy | hx) <;> simp [F, image_eq_zero_of_notMem_tsupport (by assumption)]
  rw [integral_integral_swap_of_compact_support μ μ h.hasCompactSupport k.hasCompactSupport
    hF_cont hF_supp]
  have hinner_x : ∀ x : G, ∫ y, F y x ∂μ = starRingEnd ℂ (k x) * ccConv μ f h x := fun x ↦ by
    have hrew : (fun y : G ↦ F y x) = fun y : G ↦ starRingEnd ℂ (k x) * (h y * f (x * y⁻¹)) :=
      funext fun y ↦ by simp only [F]; ring
    rw [hrew, integral_const_mul, ccConv_apply]
    congr 1
    calc ∫ y, h y * f (x * y⁻¹) ∂μ
        = ∫ w, h w⁻¹ * f (x * w) ∂μ := by
          simpa [inv_inv] using
            (MeasureTheory.integral_inv_eq_self (fun w : G ↦ h w⁻¹ * f (x * w)) μ)
      _ = ∫ y, h (y⁻¹ * x) * f y ∂μ := by
          have hml := MeasureTheory.integral_mul_left_eq_self
            (fun w : G ↦ h w⁻¹ * f (x * w)) x⁻¹ (μ := μ)
          rw [← hml]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          simp [mul_inv_rev]
      _ = ∫ y, f y * h (y⁻¹ * x) ∂μ := by simp_rw [mul_comm]
  simp_rw [hinner_x]
  rw [L2.inner_def]
  refine (integral_congr_ae ?_).symm
  filter_upwards [ccToLp_coeFn μ k, ccToLp_coeFn μ (ccConv μ f h)] with x hx1 hx2
  rw [hx1, hx2, RCLike.inner_apply, mul_comm]

theorem leftConvOp_adjoint [μ.IsInvInvariant] (f : C_c(G, ℂ)) :
    (leftConvOp μ f).adjoint = leftConvOp μ (ccStar f) := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro ξ η
  have h1 : ⟪leftConvOp μ (ccStar f) ξ, η⟫_ℂ = starRingEnd ℂ ⟪η, leftConvOp μ (ccStar f) ξ⟫_ℂ :=
    (inner_conj_symm _ _).symm
  rw [h1, inner_leftConvOp, inner_leftConvOp, ← integral_conj]
  calc ∫ y, starRingEnd ℂ (ccStar f y * ⟪η, μ.leftRegular ℂ ℂ 2 y ξ⟫_ℂ) ∂μ
      = ∫ y, f y⁻¹ * ⟪μ.leftRegular ℂ ℂ 2 y ξ, η⟫_ℂ ∂μ :=
        integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp only; rw [map_mul, ccStar_apply, starRingEnd_self_apply, inner_conj_symm])
    _ = ∫ y, f y * ⟪μ.leftRegular ℂ ℂ 2 y⁻¹ ξ, η⟫_ℂ ∂μ := by
        simpa [inv_inv] using (MeasureTheory.integral_inv_eq_self
          (fun y : G ↦ f y * ⟪μ.leftRegular ℂ ℂ 2 y⁻¹ ξ, η⟫_ℂ) μ)
    _ = ∫ y, f y * ⟪ξ, μ.leftRegular ℂ ℂ 2 y η⟫_ℂ ∂μ :=
        integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp only; congr 1
          have hunit := (MeasureTheory.Measure.isUnitary_leftRegular
            (μ := μ) (𝕜 := ℂ) (E := ℂ)).inner_map_map y (μ.leftRegular ℂ ℂ 2 y⁻¹ ξ) η
          have hcancel : μ.leftRegular ℂ ℂ 2 y (μ.leftRegular ℂ ℂ 2 y⁻¹ ξ) = ξ :=
            Representation.self_inv_apply (μ.leftRegular ℂ ℂ 2).toRepresentation y ξ
          rw [hcancel] at hunit; exact hunit.symm)

theorem rightConvOp_adjoint [μ.IsMulRightInvariant] [μ.IsInvInvariant] (f : C_c(G, ℂ)) :
    (rightConvOp μ f).adjoint = rightConvOp μ (ccStar f) := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro ξ η
  have h1 : ⟪rightConvOp μ (ccStar f) ξ, η⟫_ℂ = starRingEnd ℂ ⟪η, rightConvOp μ (ccStar f) ξ⟫_ℂ :=
    (inner_conj_symm _ _).symm
  have hinner (h : C_c(G, ℂ)) (a b : Lp ℂ 2 μ) :
      ⟪b, rightConvOp μ h a⟫_ℂ = ∫ y, h y * ⟪b, rightRegular μ y⁻¹ a⟫_ℂ ∂μ := by
    rw [rightConvOp_apply]
    have hc := (innerSL ℂ b).integral_comp_comm (integrable_rightConvIntegrand μ h a)
    change (innerSL ℂ b) (∫ y, h y • rightRegular μ y⁻¹ a ∂μ) = _; rw [← hc]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    change ⟪b, h y • rightRegular μ y⁻¹ a⟫_ℂ = _; rw [inner_smul_right]
  rw [h1, hinner, hinner, ← integral_conj]
  calc ∫ y, starRingEnd ℂ (ccStar f y * ⟪η, rightRegular μ y⁻¹ ξ⟫_ℂ) ∂μ
      = ∫ y, f y⁻¹ * ⟪rightRegular μ y⁻¹ ξ, η⟫_ℂ ∂μ :=
        integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp only; rw [map_mul, ccStar_apply, starRingEnd_self_apply, inner_conj_symm])
    _ = ∫ y, f y * ⟪rightRegular μ y ξ, η⟫_ℂ ∂μ := by
        simpa [inv_inv] using (MeasureTheory.integral_inv_eq_self
          (fun y : G ↦ f y * ⟪rightRegular μ y ξ, η⟫_ℂ) μ)
    _ = ∫ y, f y * ⟪ξ, rightRegular μ y⁻¹ η⟫_ℂ ∂μ :=
        integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp only; congr 1
          have hunit := (rightRegular μ y⁻¹).inner_map_map (rightRegular μ y ξ) η
          have hcancel : rightRegular μ y⁻¹ (rightRegular μ y ξ) = ξ := by
            rw [← rightRegular_mul, inv_mul_cancel, rightRegular_one]
          rw [hcancel] at hunit; exact hunit.symm)

theorem rightRegular_comp_leftConvOp [μ.IsMulRightInvariant]
    (g : G) (f : C_c(G, ℂ)) (ξ : Lp ℂ 2 μ) :
    rightRegular μ g (leftConvOp μ f ξ) = leftConvOp μ f (rightRegular μ g ξ) := by
  rw [leftConvOp_apply, leftConvOp_apply]
  let L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := (rightRegular μ g).toLinearIsometry.toContinuousLinearMap
  have hc := L.integral_comp_comm (integrable_leftConvIntegrand μ f ξ)
  change L (∫ y, f y • μ.leftRegular ℂ ℂ 2 y ξ ∂μ) = _; rw [← hc]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  change rightRegular μ g (f y • μ.leftRegular ℂ ℂ 2 y ξ) =
    f y • μ.leftRegular ℂ ℂ 2 y (rightRegular μ g ξ)
  rw [LinearIsometryEquiv.map_smul, rightRegular_comm_leftRegular]

omit [LocallyCompactSpace G] [μ.Regular] in
theorem ccConv_assoc [T2Space G] (f₁ f₂ f₃ : C_c(G, ℂ)) :
    ccConv μ (ccConv μ f₁ f₂) f₃ = ccConv μ f₁ (ccConv μ f₂ f₃) := by
  ext x; simp only [ccConv_apply]; simp_rw [← integral_mul_const]
  let F : G → G → ℂ := fun z y ↦ (f₁ y * f₂ (y⁻¹ * z)) * f₃ (z⁻¹ * x)
  have hF_cont : Continuous (Function.uncurry F) :=
    ((f₁.continuous.comp continuous_snd).mul
      (f₂.continuous.comp (continuous_snd.inv.mul continuous_fst))).mul
      (f₃.continuous.comp (continuous_fst.inv.mul continuous_const))
  have hF_supp : ∀ z y, z ∉ tsupport (f₁ : G → ℂ) * tsupport (f₂ : G → ℂ) ∨
      y ∉ tsupport (f₁ : G → ℂ) → F z y = 0 := by
    rintro z y (hz | hy)
    · by_cases h1 : f₁ y = 0
      · simp [F, h1]
      · have h2 : f₂ (y⁻¹ * z) = 0 := by
          by_contra hne; exact hz ⟨y, subset_tsupport _ h1, y⁻¹ * z, subset_tsupport _ hne, by simp⟩
        simp [F, h2]
    · simp [F, image_eq_zero_of_notMem_tsupport hy]
  rw [integral_integral_swap_of_compact_support μ μ
    (f₁.hasCompactSupport.mul f₂.hasCompactSupport) f₁.hasCompactSupport hF_cont hF_supp]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have hrew : (fun z : G ↦ F z y) = fun z : G ↦ f₁ y * (f₂ (y⁻¹ * z) * f₃ (z⁻¹ * x)) :=
    funext fun z ↦ by simp only [F]; ring
  change (∫ z, F z y ∂μ) = _; rw [hrew, integral_const_mul]; congr 1
  have hml := MeasureTheory.integral_mul_left_eq_self
    (fun z : G ↦ f₂ (y⁻¹ * z) * f₃ (z⁻¹ * x)) y (μ := μ)
  rw [← hml]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only; rw [inv_mul_cancel_left, mul_inv_rev, mul_assoc]

theorem leftConvOp_comp_leftConvOp [T2Space G] (f₁ f₂ : C_c(G, ℂ)) :
    (leftConvOp μ f₁).comp (leftConvOp μ f₂) = leftConvOp μ (ccConv μ f₁ f₂) := by
  refine ContinuousLinearMap.ext fun ξ ↦ sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (norm_nonneg _)))
  rw [zero_add]
  let M : ℝ := ‖(leftConvOp μ f₁).comp (leftConvOp μ f₂)‖ + ‖leftConvOp μ (ccConv μ f₁ f₂)‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨h, hh⟩ := exists_cc_norm_sub_lt (μ := μ) ξ (div_pos hε hM)
  have heq : (leftConvOp μ f₁) ((leftConvOp μ f₂) (ccToLp μ h)) =
      leftConvOp μ (ccConv μ f₁ f₂) (ccToLp μ h) := by
    rw [leftConvOp_ccToLp, leftConvOp_ccToLp, leftConvOp_ccToLp, ccConv_assoc]
  have hsplit : ((leftConvOp μ f₁).comp (leftConvOp μ f₂)) ξ - leftConvOp μ (ccConv μ f₁ f₂) ξ =
      ((leftConvOp μ f₁).comp (leftConvOp μ f₂) - leftConvOp μ (ccConv μ f₁ f₂))
        (ξ - ccToLp μ h) := by
    simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub, heq]; abel
  rw [hsplit]
  have hnorm_le : ‖(leftConvOp μ f₁).comp (leftConvOp μ f₂) - leftConvOp μ (ccConv μ f₁ f₂)‖ ≤ M :=
    (norm_sub_le _ _).trans (by dsimp only [M]; linarith)
  calc ‖((leftConvOp μ f₁).comp (leftConvOp μ f₂) - leftConvOp μ (ccConv μ f₁ f₂))
        (ξ - ccToLp μ h)‖
      ≤ ‖(leftConvOp μ f₁).comp (leftConvOp μ f₂) - leftConvOp μ (ccConv μ f₁ f₂)‖ *
        ‖ξ - ccToLp μ h‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ M * ‖ξ - ccToLp μ h‖ := mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hh hM
    _ = ε := mul_div_cancel₀ _ hM.ne'

/-- Pointwise conjugation operator `T ↦ conjLp ∘ T ∘ conjLp` on `Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν`. -/
noncomputable def conjOp {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ conjLp (T (conjLp ξ))
      map_add' := fun ξ₁ ξ₂ ↦ by rw [conjLp_add, map_add, conjLp_add]
      map_smul' := fun c ξ ↦ by
        simp only [RingHom.id_apply, conjLp_smul, map_smul, starRingEnd_self_apply] }
    ‖T‖ fun ξ ↦ by
      change ‖conjLp (T (conjLp ξ))‖ ≤ ‖T‖ * ‖ξ‖
      rw [norm_conjLp]; exact (T.le_opNorm _).trans_eq (by rw [norm_conjLp])

theorem conjOp_apply {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (ξ : Lp ℂ 2 ν) :
    conjOp ν T ξ = conjLp (T (conjLp ξ)) := by rfl

@[simp]
theorem norm_conjOp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) : ‖conjOp ν T‖ = ‖T‖ := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _) ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (conjOp ν T)) fun ξ ↦ ?_
  have h := (conjOp ν T).le_opNorm (conjLp ξ)
  rwa [conjOp_apply, conjLp_conjLp, norm_conjLp, norm_conjLp] at h

theorem continuous_conjOp {α : Type*} [MeasurableSpace α] (ν : Measure α) :
    Continuous (conjOp ν) := by
  rw [continuous_iff_continuousAt]; intro T₀; rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨ε, hε, fun {T} hT ↦ ?_⟩
  have hsub : conjOp ν T - conjOp ν T₀ = conjOp ν (T - T₀) := ContinuousLinearMap.ext fun ξ ↦ by
    simp only [sub_apply, conjOp_apply, conjLp_sub]
  rw [dist_eq_norm, hsub, norm_conjOp]; simpa [dist_eq_norm] using hT

theorem conjOp_leftConvOp (f : C_c(G, ℂ)) :
    conjOp μ (leftConvOp μ f) = leftConvOp μ (ccConj f) := by
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  rw [conjOp_apply, leftConvOp_apply, leftConvOp_apply]
  have hc := (conjLpRealCLM μ).integral_comp_comm (integrable_leftConvIntegrand μ f (conjLp ξ))
  have h1 : conjLp (∫ y, f y • μ.leftRegular ℂ ℂ 2 y (conjLp ξ) ∂μ) =
      ∫ y, conjLpRealCLM μ (f y • μ.leftRegular ℂ ℂ 2 y (conjLp ξ)) ∂μ := hc.symm
  rw [h1]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  change conjLp (f y • μ.leftRegular ℂ ℂ 2 y (conjLp ξ)) = ccConj f y • μ.leftRegular ℂ ℂ 2 y ξ
  rw [conjLp_smul, ← conjLp_leftRegular, conjLp_conjLp, ccConj_apply]

/-- **Fourier algebra pairing bound**: for `f : C_c(G, ℂ)` and `u : FourierAlgebra G μ`,
`‖∫ y, f y * u y ∂μ‖ ≤ ‖leftConvOp μ f‖ * ‖u‖`. -/
theorem norm_integral_cc_mul_le (f : C_c(G, ℂ)) (u : FourierAlgebra G μ) :
    ‖∫ y, f y * u y ∂μ‖ ≤ ‖leftConvOp μ f‖ * ‖u‖ := by
  let pairC0 : C₀(G, ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ ∫ y, f y * v y ∂μ
        map_add' := fun v₁ v₂ ↦ by
          have hint (w : C₀(G, ℂ)) : Integrable (fun y ↦ f y * w y) μ :=
            (f.continuous.mul w.continuous).integrable_of_hasCompactSupport
              (HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport fun y hy ↦
                subset_tsupport _ fun h0 ↦ hy (by simp [h0]))
          simp_rw [FunLike.coe_add, Pi.add_apply, mul_add]; exact integral_add (hint v₁) (hint v₂)
        map_smul' := fun c v ↦ by
          simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
            mul_left_comm, ← integral_const_mul] }
      (∫ y, ‖f y‖ ∂μ)
      fun v ↦ by
        change ‖∫ y, f y * v y ∂μ‖ ≤ (∫ y, ‖f y‖ ∂μ) * ‖v‖
        have hint1 : Integrable (fun y ↦ ‖f y * v y‖) μ :=
          (f.continuous.mul v.continuous).norm.integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport fun y hy ↦
              subset_tsupport _ fun h0 ↦ hy (by simp [h0]))
        have hint2 : Integrable (fun y ↦ ‖f y‖ * ‖v‖) μ :=
          (f.continuous.norm.mul_const ‖v‖).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport fun y hy ↦
              subset_tsupport _ fun h0 ↦ hy (by simp [h0]))
        calc ‖∫ y, f y * v y ∂μ‖ ≤ ∫ y, ‖f y * v y‖ ∂μ := norm_integral_le_integral_norm _
          _ ≤ ∫ y, ‖f y‖ * ‖v‖ ∂μ := integral_mono hint1 hint2 fun y ↦ by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_left
                ((_root_.ZeroAtInftyContinuousMap.norm_le (norm_nonneg v)).mp le_rfl y)
                (norm_nonneg _)
          _ = (∫ y, ‖f y‖ ∂μ) * ‖v‖ := integral_mul_const _ _
  let d := ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ)
  let B : Lp ℂ 2 μ →L[ℂ] ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun ξ ↦
          LinearMap.mkContinuous
            { toFun := fun η' ↦ ⟪d.symm η', leftConvOp μ f ξ⟫_ℂ
              map_add' := fun η₁' η₂' ↦ by rw [map_add, inner_add_left]
              map_smul' := fun c η' ↦ by
                simp only [RingHom.id_apply, map_smulₛₗ, inner_smul_left,
                  starRingEnd_self_apply, smul_eq_mul] }
            (‖leftConvOp μ f‖ * ‖ξ‖)
            fun η' ↦ by
              change ‖⟪d.symm η', leftConvOp μ f ξ⟫_ℂ‖ ≤ (‖leftConvOp μ f‖ * ‖ξ‖) * ‖η'‖
              calc ‖⟪d.symm η', leftConvOp μ f ξ⟫_ℂ‖
                  ≤ ‖d.symm η'‖ * ‖leftConvOp μ f ξ‖ := norm_inner_le_norm _ _
                _ ≤ ‖η'‖ * (‖leftConvOp μ f‖ * ‖ξ‖) := by
                    rw [d.symm.norm_map]
                    exact mul_le_mul_of_nonneg_left ((leftConvOp μ f).le_opNorm ξ) (norm_nonneg _)
                _ = (‖leftConvOp μ f‖ * ‖ξ‖) * ‖η'‖ := by ring
        map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
          simp [map_add, inner_add_right]
        map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
          simp [map_smul, inner_smul_right] }
      ‖leftConvOp μ f‖
      (fun ξ ↦ LinearMap.mkContinuous_norm_le _ (by positivity) fun η' ↦ by
        change ‖⟪d.symm η', leftConvOp μ f ξ⟫_ℂ‖ ≤ (‖leftConvOp μ f‖ * ‖ξ‖) * ‖η'‖
        calc ‖⟪d.symm η', leftConvOp μ f ξ⟫_ℂ‖
            ≤ ‖d.symm η'‖ * ‖leftConvOp μ f ξ‖ := norm_inner_le_norm _ _
          _ ≤ ‖η'‖ * (‖leftConvOp μ f‖ * ‖ξ‖) := by
              rw [d.symm.norm_map]
              exact mul_le_mul_of_nonneg_left ((leftConvOp μ f).le_opNorm ξ) (norm_nonneg _)
          _ = (‖leftConvOp μ f‖ * ‖ξ‖) * ‖η'‖ := by ring)
  let Φ := TauCeti.CompletedProjectiveTensor.liftIsometry ℂ (Lp ℂ 2 μ)
    (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ)) ℂ B
  have hΦ_norm : ‖Φ‖ ≤ ‖leftConvOp μ f‖ := by
    change ‖(TauCeti.CompletedProjectiveTensor.liftIsometry ℂ (Lp ℂ 2 μ)
      (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ)) ℂ) B‖ ≤ ‖leftConvOp μ f‖
    rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
  have hcomp : pairC0.comp (fourierCoeffMap μ) = Φ := by
    apply TauCeti.CompletedProjectiveTensor.continuousLinearMap_ext
    intro ξ η'; let η : Lp ℂ 2 μ := d.symm η'; rw [← d.apply_symm_apply η']
    rw [ContinuousLinearMap.comp_apply]
    have htmul : ((⟨ξ ⊗ₜ[ℂ] d η⟩ : TauCeti.ProjectiveTensor ℂ (Lp ℂ 2 μ)
        (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) :
          TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
            (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) =
        TauCeti.CompletedProjectiveTensor.tmulL ξ (d η) :=
      (TauCeti.CompletedProjectiveTensor.tmulL_apply ξ (d η)).symm
    change pairC0 (fourierCoeffMap μ _) = Φ _
    rw [htmul]
    have hlhs : pairC0 (fourierCoeffMap μ (TauCeti.CompletedProjectiveTensor.tmulL ξ (d η))) =
        ∫ y, f y * ⟪η, μ.leftRegular ℂ ℂ 2 y ξ⟫_ℂ ∂μ := by
      change ∫ y, f y * fourierCoeffMap μ (TauCeti.CompletedProjectiveTensor.tmulL ξ (d η)) y ∂μ = _
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only [d]
      rw [fourierCoeffMap_tmul]
    have hrhs : Φ (TauCeti.CompletedProjectiveTensor.tmulL ξ (d η)) = ⟪η, leftConvOp μ f ξ⟫_ℂ := by
      rw [TauCeti.CompletedProjectiveTensor.tmulL_apply,
        TauCeti.CompletedProjectiveTensor.liftIsometry_coe,
        TauCeti.ProjectiveTensor.liftIsometry_apply_tmul]
      change ⟪d.symm (d η), leftConvOp μ f ξ⟫_ℂ = _; rw [d.symm_apply_apply]
    rw [hlhs, hrhs, inner_leftConvOp]
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let δ : ℝ := ε / (‖leftConvOp μ f‖ + 1); have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨x, hx_eq, hx_lt⟩ :=
    Submodule.Quotient.norm_mk_lt (FourierAlgebra.quotientIsometryEquiv u) hδ
  have hxu : fourierCoeffMap μ x = u.toC0 := by
    have hu_eq : FourierAlgebra.mkQuotient x = u := FourierAlgebra.quotientIsometryEquiv.injective
      ((FourierAlgebra.quotientIsometryEquiv_mkQuotient (μ := μ) x).trans hx_eq)
    simpa [FourierAlgebra.toC0_mkQuotient] using congrArg FourierAlgebra.toC0 hu_eq
  have hx_norm : ‖x‖ < ‖u‖ + δ := by
    rw [FourierAlgebra.quotientIsometryEquiv.norm_map] at hx_lt; linarith
  have heval : ∫ y, f y * u y ∂μ = Φ x := by
    simpa [ContinuousLinearMap.comp_apply, pairC0, hxu] using congrArg (fun F ↦ F x) hcomp
  rw [heval]
  calc ‖Φ x‖ ≤ ‖Φ‖ * ‖x‖ := Φ.le_opNorm x
    _ ≤ ‖leftConvOp μ f‖ * ‖x‖ := mul_le_mul_of_nonneg_right hΦ_norm (norm_nonneg _)
    _ ≤ ‖leftConvOp μ f‖ * (‖u‖ + δ) := mul_le_mul_of_nonneg_left hx_norm.le (norm_nonneg _)
    _ < ‖leftConvOp μ f‖ * ‖u‖ + ε := by
        have hlt : ‖leftConvOp μ f‖ * δ < ε := by
          dsimp only [δ]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < ‖leftConvOp μ f‖ + 1)]
          nlinarith [norm_nonneg (leftConvOp μ f)]
        linarith

theorem norm_inner_sub_inner_le_of_mem_closure
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T ∈ closure (Set.range (leftConvOp μ)))
    (η₁ η₂ : Lp ℂ 2 μ) :
    ‖⟪η₁, T η₁⟫_ℂ - ⟪η₂, T η₂⟫_ℂ‖ ≤ ‖T‖ * ‖coeff μ η₁ η₁ - coeff μ η₂ η₂‖ := by
  have hrange : ∀ f : C_c(G, ℂ),
      ‖⟪η₁, leftConvOp μ f η₁⟫_ℂ - ⟪η₂, leftConvOp μ f η₂⟫_ℂ‖ ≤
        ‖leftConvOp μ f‖ * ‖coeff μ η₁ η₁ - coeff μ η₂ η₂‖ := fun f ↦ by
    have hpair (η : Lp ℂ 2 μ) : ⟪η, leftConvOp μ f η⟫_ℂ = ∫ y, f y * (coeff μ η η y) ∂μ := by
      rw [inner_leftConvOp]; simp_rw [coeff_apply]
    have hint (η : Lp ℂ 2 μ) : Integrable (fun y ↦ f y * (coeff μ η η y)) μ :=
      (f.continuous.mul (coeff μ η η).toC0.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport fun y hy ↦
          subset_tsupport _ fun h0 ↦ hy (by simp [h0]))
    rw [hpair η₁, hpair η₂, ← integral_sub (hint η₁) (hint η₂)]
    have hsub : (fun y : G ↦ f y * (coeff μ η₁ η₁ y) - f y * (coeff μ η₂ η₂ y)) =
        fun y : G ↦ f y * (coeff μ η₁ η₁ - coeff μ η₂ η₂) y := funext fun y ↦ by
      change f y * coeff μ η₁ η₁ y - f y * coeff μ η₂ η₂ y =
        f y * ((coeff μ η₁ η₁ - coeff μ η₂ η₂).toC0 y)
      rw [toC0_sub]; change _ = f y * (coeff μ η₁ η₁ y - coeff μ η₂ η₂ y); ring
    rw [hsub]; exact norm_integral_cc_mul_le μ f (coeff μ η₁ η₁ - coeff μ η₂ η₂)
  let Φ : (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) → ℝ := fun A ↦
    ‖⟪η₁, A η₁⟫_ℂ - ⟪η₂, A η₂⟫_ℂ‖ - ‖A‖ * ‖coeff μ η₁ η₁ - coeff μ η₂ η₂‖
  have hΦ_cont : Continuous Φ :=
    ((continuous_const.inner (continuous_eval_const η₁)).sub
      (continuous_const.inner (continuous_eval_const η₂))).norm.sub
      (continuous_norm.mul continuous_const)
  have hΦ_le : Φ T ≤ 0 := (closure_minimal (by rintro _ ⟨f, rfl⟩; exact sub_nonpos.mpr (hrange f))
    (isClosed_le hΦ_cont continuous_const)) hT
  exact sub_nonpos.mp hΦ_le

end ConvolutionOps

/-! ### Section 4: Approximate identity net in `C_c(G, ℂ)` -/

section ApproxId

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

/-- Existence of a symmetric nonnegative normalized approximate identity function `e ∈ C_c(G, ℂ)`
supported inside any prescribed neighborhood `U ∈ 𝓝 (1 : G)`. -/
theorem exists_approxId_nhds (U : Set G) (hU : U ∈ 𝓝 (1 : G)) :
    ∃ e : C_c(G, ℂ),
      (∀ x, 0 ≤ (e x).re ∧ (e x).im = 0) ∧ (∀ x, e x⁻¹ = e x) ∧
      ∫ x, (e x).re ∂μ = 1 ∧ tsupport (e : G → ℂ) ⊆ U := by
  have hU_symm : U ∩ U⁻¹ ∈ 𝓝 (1 : G) := Filter.inter_mem hU (by
    have hpre : Inv.inv ⁻¹' U ∈ 𝓝 (1 : G)⁻¹ :=
      continuousAt_inv.preimage_mem_nhds (by simpa using hU)
    simpa using hpre)
  obtain ⟨W₀, hW₀_sub, hW₀_open, h1W₀⟩ := mem_nhds_iff.mp hU_symm
  obtain ⟨K, hK_comp, h1K_int, hK_sub⟩ := exists_compact_subset hW₀_open h1W₀
  have hK_sub' : K ⊆ U ∩ U⁻¹ := hK_sub.trans hW₀_sub
  obtain ⟨φ, hφ_one, hφ_zero, -, hφ_Icc⟩ := exists_continuous_one_zero_of_isCompact (X := G)
    (s := {(1 : G)}) (t := (interior K)ᶜ) isCompact_singleton isOpen_interior.isClosed_compl
    (by simp [h1K_int])
  let ψ : C_c(G, ℝ) :=
    ⟨⟨fun x ↦ φ x + φ x⁻¹, φ.continuous.add (φ.continuous.comp continuous_inv)⟩,
      HasCompactSupport.of_support_subset_isCompact (hK_comp.union hK_comp.inv) fun x hx ↦ by
        by_contra hnot; apply hx
        have hx1 : φ x = 0 := hφ_zero fun hxW ↦ hnot (Or.inl (interior_subset hxW))
        have hx2 : φ x⁻¹ = 0 := hφ_zero fun hxW ↦
          hnot (Or.inr (Set.mem_inv.mpr (interior_subset hxW)))
        simp [hx1, hx2]⟩
  have hψ_nn : ∀ x, 0 ≤ ψ x := fun x ↦ add_nonneg (hφ_Icc x).1 (hφ_Icc x⁻¹).1
  have hψ_one : ψ 1 = 2 := by
    have h1 := hφ_one (Set.mem_singleton 1); change φ 1 + φ 1⁻¹ = 2; rw [inv_one, h1]; norm_num
  have hψ_int_pos : 0 < ∫ x, ψ x ∂μ := integral_pos_of_integrable_nonneg_ne_zero (x := (1 : G))
    ψ.continuous (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport) hψ_nn
    (by rw [hψ_one]; norm_num)
  let I : ℝ := ∫ x, ψ x ∂μ
  let e : C_c(G, ℂ) :=
    ⟨⟨fun x ↦ ((I⁻¹ * ψ x : ℝ) : ℂ),
        Complex.continuous_ofReal.comp (continuous_const.mul ψ.continuous)⟩,
      HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun _ hx ↦
        subset_tsupport _ fun h0 ↦ hx (by simp [h0])⟩
  refine ⟨e, fun x ↦ ⟨mul_nonneg (inv_nonneg.mpr hψ_int_pos.le) (hψ_nn x), rfl⟩,
    fun x ↦ ?_, ?_, ?_⟩
  · change ((I⁻¹ * (φ x⁻¹ + φ (x⁻¹)⁻¹) : ℝ) : ℂ) = ((I⁻¹ * (φ x + φ x⁻¹) : ℝ) : ℂ)
    rw [inv_inv, add_comm (φ x⁻¹)]
  · change ∫ x, I⁻¹ * ψ x ∂μ = 1; rw [integral_const_mul, inv_mul_cancel₀ hψ_int_pos.ne']
  · refine (closure_minimal (fun x hx ↦ ?_) (hK_comp.union hK_comp.inv).isClosed).trans ?_
    · by_contra hnot
      have hx1 : φ x = 0 := hφ_zero fun hxW ↦ hnot (Set.mem_union_left _ (interior_subset hxW))
      have hx2 : φ x⁻¹ = 0 := hφ_zero fun hxW ↦
        hnot (Set.mem_union_right _ (Set.mem_inv.mpr (interior_subset hxW)))
      apply hx; change ((I⁻¹ * (φ x + φ x⁻¹) : ℝ) : ℂ) = 0; simp [hx1, hx2]
    · exact Set.union_subset (fun _ hx ↦ (hK_sub' hx).1) fun _ hx ↦ by
        simpa using (hK_sub' (Set.mem_inv.mp hx)).2

omit [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [μ.IsHaarMeasure] in
lemma exists_open_nhds_one_left_unif (φ : C_c(G, ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ (∀ v ∈ V, v⁻¹ ∈ V) ∧
      ∀ a b : G, a⁻¹ * b ∈ V → ‖φ a - φ b‖ < δ := by
  let K : Set G := tsupport (φ : G → ℂ)
  have hloc (x : G) : ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧
      ∀ y ∈ x • (U * U), ‖φ y - φ x‖ < δ / 2 := by
    have hmem : {z : G | ‖φ (x * z) - φ x‖ < δ / 2} ∈ 𝓝 (1 : G) :=
      (isOpen_lt ((φ.continuous.comp (continuous_const_mul x)).sub continuous_const).norm
        continuous_const).mem_nhds (by simp [hδ])
    have hprod : (fun p : G × G ↦ p.1 * p.2) ⁻¹' {z : G | ‖φ (x * z) - φ x‖ < δ / 2} ∈
        𝓝 ((1 : G), (1 : G)) := continuous_mul.continuousAt.preimage_mem_nhds (by simpa using hmem)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hprod
    rcases hprod with ⟨A, hA, B, hB, hAB⟩
    obtain ⟨U₀, hU₀_sub, hU₀_open, h1U₀⟩ := mem_nhds_iff.mp (Filter.inter_mem hA hB)
    refine ⟨U₀, hU₀_open, h1U₀, fun y hy ↦ ?_⟩
    rcases Set.mem_smul_set.mp hy with ⟨z, hz, rfl⟩
    rcases Set.mem_mul.mp hz with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    have hpair : (u₁, u₂) ∈ A ×ˢ B := ⟨(hU₀_sub hu₁).1, (hU₀_sub hu₂).2⟩
    simpa [smul_eq_mul] using hAB hpair
  choose U hU_open h1U hU_lt using hloc
  obtain ⟨s, -, hs_fin, hs_cov⟩ := φ.hasCompactSupport.elim_finite_subcover_image
    (fun x _ ↦ (hU_open x).smul x) fun x hx ↦ Set.mem_iUnion₂.mpr ⟨x, hx, ⟨1, h1U x, by simp⟩⟩
  let V : Set G := (⋂ x ∈ s, U x) ∩ (⋂ x ∈ s, (U x)⁻¹)
  refine ⟨V, (hs_fin.isOpen_biInter fun x _ ↦ hU_open x).inter
      (hs_fin.isOpen_biInter fun x _ ↦ (hU_open x).inv),
    ⟨Set.mem_iInter₂.mpr fun x _ ↦ h1U x,
      Set.mem_iInter₂.mpr fun x _ ↦ by simpa using h1U x⟩,
    fun v hv ↦ ⟨Set.mem_iInter₂.mpr fun x hx ↦ by simpa using Set.mem_iInter₂.mp hv.2 x hx,
      Set.mem_iInter₂.mpr fun x hx ↦ by simpa using Set.mem_iInter₂.mp hv.1 x hx⟩,
    fun a b hab ↦ ?_⟩
  by_cases ha : a ∈ K
  · obtain ⟨x, hxs, hax⟩ := Set.mem_iUnion₂.mp (hs_cov ha)
    rcases Set.mem_smul_set.mp hax with ⟨u, hu, rfl⟩
    simp only [smul_eq_mul] at *
    have h1 : ‖φ (x * u) - φ x‖ < δ / 2 :=
      hU_lt x (x * u) ⟨u * 1, Set.mul_mem_mul hu (h1U x), by simp [smul_eq_mul]⟩
    have h2 : ‖φ b - φ x‖ < δ / 2 := by
      have hb : b = x * (u * ((x * u)⁻¹ * b)) := by group
      exact hU_lt x b ⟨u * ((x * u)⁻¹ * b), Set.mul_mem_mul hu (Set.mem_iInter₂.mp hab.1 x hxs),
        by simpa [smul_eq_mul] using hb.symm⟩
    calc ‖φ (x * u) - φ b‖ = ‖(φ (x * u) - φ x) - (φ b - φ x)‖ := by ring_nf
      _ ≤ ‖φ (x * u) - φ x‖ + ‖φ b - φ x‖ := norm_sub_le _ _
      _ < δ := by linarith
  · by_cases hb : b ∈ K
    · obtain ⟨x, hxs, hbx⟩ := Set.mem_iUnion₂.mp (hs_cov hb)
      rcases Set.mem_smul_set.mp hbx with ⟨u, hu, rfl⟩
      simp only [smul_eq_mul] at *
      have hba : (x * u)⁻¹ * a ∈ U x := by
        have hinv := Set.mem_iInter₂.mp hab.2 x hxs
        simpa [mul_inv_rev, mul_assoc] using hinv
      have h1 : ‖φ (x * u) - φ x‖ < δ / 2 :=
        hU_lt x (x * u) ⟨u * 1, Set.mul_mem_mul hu (h1U x), by simp [smul_eq_mul]⟩
      have h2 : ‖φ a - φ x‖ < δ / 2 := by
        have ha' : a = x * (u * ((x * u)⁻¹ * a)) := by group
        exact hU_lt x a ⟨u * ((x * u)⁻¹ * a), Set.mul_mem_mul hu hba,
          by simpa [smul_eq_mul] using ha'.symm⟩
      calc ‖φ a - φ (x * u)‖ = ‖(φ a - φ x) - (φ (x * u) - φ x)‖ := by ring_nf
        _ ≤ ‖φ a - φ x‖ + ‖φ (x * u) - φ x‖ := norm_sub_le _ _
        _ < δ := by linarith
    · simp [image_eq_zero_of_notMem_tsupport ha, image_eq_zero_of_notMem_tsupport hb, hδ]

omit [LocallyCompactSpace G] in
theorem ccConv_sub_norm_le_of_approxId
    (q e : C_c(G, ℂ)) {U : Set G}
    (he_nn : ∀ x, 0 ≤ (e x).re ∧ (e x).im = 0) (he_symm : ∀ x, e x⁻¹ = e x)
    (he_int : ∫ x, (e x).re ∂μ = 1) (he_supp : tsupport (e : G → ℂ) ⊆ U)
    {δ : ℝ} (hδ : ∀ a b : G, a⁻¹ * b ∈ U → ‖q a - q b‖ ≤ δ) (x : G) :
    ‖ccConv μ q e x - q x‖ ≤ δ := by
  have h1 : ccConv μ q e x = ∫ z, q (x * z) * e z ∂μ := by
    rw [ccConv_apply, ← MeasureTheory.integral_mul_left_eq_self (fun y : G ↦ q y * e (y⁻¹ * x)) x]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp [mul_inv_rev, mul_assoc, he_symm z]
  have hnorm_e (z : G) : ‖e z‖ = (e z).re := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, (he_nn z).2, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq (he_nn z).1]
  have hint (h : G → ℂ) (hc : Continuous h) : Integrable (fun z ↦ h z * e z) μ :=
    (hc.mul e.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact e.hasCompactSupport fun _ hz ↦
        subset_tsupport _ fun h0 ↦ hz (by simp [h0]))
  have h2 : q x = ∫ z, q x * e z ∂μ := by
    have hint_re : Integrable (fun z ↦ (e z).re) μ :=
      (Complex.continuous_re.comp e.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact e.hasCompactSupport fun _ hz ↦
          subset_tsupport _ fun h0 ↦ hz (by simp [h0]))
    have hec : ∫ z, e z ∂μ = 1 := by
      have he_eq : ∫ z, e z ∂μ = ∫ z, Complex.ofRealCLM (e z).re ∂μ :=
        integral_congr_ae (Eventually.of_forall fun z ↦ Complex.ext rfl (he_nn z).2)
      rw [he_eq, Complex.ofRealCLM.integral_comp_comm hint_re]
      change ((∫ z, (e z).re ∂μ : ℝ) : ℂ) = 1; rw [he_int]; simp
    rw [integral_const_mul, hec, mul_one]
  rw [h1, h2, ← integral_sub (hint (fun z ↦ q (x * z)) (q.continuous.comp (continuous_const_mul x)))
    (hint (fun _ ↦ q x) continuous_const)]
  have hint_n : Integrable (fun z ↦ ‖q (x * z) - q x‖ * (e z).re) μ := by
    have hc : Continuous (fun z ↦ ‖q (x * z) - q x‖ * (e z).re) :=
      ((q.continuous.comp (continuous_const_mul x)).sub continuous_const).norm.mul
        (Complex.continuous_re.comp e.continuous)
    exact hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact e.hasCompactSupport fun _ hz ↦
        subset_tsupport _ fun h0 ↦ hz (by simp [h0]))
  have hint_r : Integrable (fun z ↦ δ * (e z).re) μ :=
    (continuous_const.mul (Complex.continuous_re.comp e.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact e.hasCompactSupport fun _ hz ↦
        subset_tsupport _ fun h0 ↦ hz (by simp [h0]))
  calc ‖∫ z, (q (x * z) * e z - q x * e z) ∂μ‖
      ≤ ∫ z, ‖q (x * z) * e z - q x * e z‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ z, ‖q (x * z) - q x‖ * (e z).re ∂μ := integral_congr_ae (Eventually.of_forall fun z ↦ by
        dsimp only; rw [← sub_mul, norm_mul, hnorm_e z])
    _ ≤ ∫ z, δ * (e z).re ∂μ := integral_mono hint_n hint_r fun z ↦ by
        by_cases hz : z ∈ tsupport (e : G → ℂ)
        · exact mul_le_mul_of_nonneg_right
            (by rw [norm_sub_rev]; exact hδ x (x * z) (by simpa using he_supp hz)) (he_nn z).1
        · simp [image_eq_zero_of_notMem_tsupport hz]
    _ = δ := by rw [integral_const_mul, he_int, mul_one]

theorem exists_nhds_ccConv_norm_sub_lt
    (q : C_c(G, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : G), ∀ e : C_c(G, ℂ),
      (∀ x, 0 ≤ (e x).re ∧ (e x).im = 0) → (∀ x, e x⁻¹ = e x) →
      ∫ x, (e x).re ∂μ = 1 → tsupport (e : G → ℂ) ⊆ U →
      ‖ccToLp μ (ccConv μ q e) - ccToLp μ q‖ < ε := by
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let M : ℝ := Real.sqrt (μ (tsupport (q : G → ℂ) * K)).toReal + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := ε / (2 * M); have hδ_pos : 0 < δ := div_pos hε (by positivity)
  obtain ⟨V, hV_open, h1V, -, hV_unif⟩ := exists_open_nhds_one_left_unif q hδ_pos
  refine ⟨V ∩ K, Filter.inter_mem (hV_open.mem_nhds h1V) hK_nhds,
    fun e he_nn he_symm he_int he_supp ↦ ?_⟩
  have hpt : ∀ x, ‖ccConv μ q e x - q x‖ ≤ δ := fun x ↦
    ccConv_sub_norm_le_of_approxId μ q e he_nn he_symm he_int
      (he_supp.trans Set.inter_subset_left) (fun a b hab ↦ (hV_unif a b hab).le) x
  have htsupp : tsupport ((ccConv μ q e - q : C_c(G, ℂ)) : G → ℂ) ⊆
      tsupport (q : G → ℂ) * K := by
    have h1 : tsupport (q : G → ℂ) ⊆ tsupport (q : G → ℂ) * K := fun x hx ↦
      ⟨x, hx, 1, mem_of_mem_nhds hK_nhds, mul_one x⟩
    have h2 : tsupport (ccConv μ q e : G → ℂ) ⊆ tsupport (q : G → ℂ) * K := by
      refine closure_minimal (fun x hx ↦ ?_) (q.hasCompactSupport.mul hK_comp).isClosed
      by_contra hnot; apply hx; refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ tsupport (q : G → ℂ)
      · exact by simp [image_eq_zero_of_notMem_tsupport
          (fun hm ↦ hnot ⟨y, hy, y⁻¹ * x, (he_supp hm).2, by simp⟩)]
      · simp [image_eq_zero_of_notMem_tsupport hy]
    exact (tsupport_sub (f := (ccConv μ q e : G → ℂ)) (g := (q : G → ℂ))).trans
      (Set.union_subset h2 h1)
  have hsq : ‖ccToLp μ (ccConv μ q e) - ccToLp μ q‖ ^ 2 ≤
      δ ^ 2 * (μ (tsupport (q : G → ℂ) * K)).toReal := by
    rw [ccToLp_sub, cc_lp_norm_sq_eq_integral]
    have hS_comp : IsCompact (tsupport (q : G → ℂ) * K) := q.hasCompactSupport.mul hK_comp
    have hint : Integrable (fun x ↦ ‖(ccConv μ q e - q) x‖ ^ 2) μ :=
      ((ccConv μ q e - q).continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (ccConv μ q e - q).hasCompactSupport
          fun _ hx ↦ subset_tsupport _ fun h0 ↦ hx (by
            change ‖(ccConv μ q e - q) _‖ ^ 2 = 0; rw [h0, norm_zero, zero_pow two_ne_zero]))
    calc ∫ x, ‖(ccConv μ q e - q) x‖ ^ 2 ∂μ
        = ∫ x in tsupport (q : G → ℂ) * K, ‖(ccConv μ q e - q) x‖ ^ 2 ∂μ :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            have h0 : (ccConv μ q e - q) x = 0 :=
              image_eq_zero_of_notMem_tsupport fun hm ↦ hx (htsupp hm)
            change ‖(ccConv μ q e - q) x‖ ^ 2 = 0; rw [h0, norm_zero, zero_pow two_ne_zero]).symm
      _ ≤ ∫ _ in tsupport (q : G → ℂ) * K, δ ^ 2 ∂μ :=
          setIntegral_mono_on hint.integrableOn
            (integrableOn_const hS_comp.measure_lt_top.ne eNorm_ne_top)
            hS_comp.measurableSet fun x _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hpt x) 2
      _ = δ ^ 2 * (μ (tsupport (q : G → ℂ) * K)).toReal := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
  have hbd : δ ^ 2 * (μ (tsupport (q : G → ℂ) * K)).toReal < ε ^ 2 := by
    have hlt1 : (μ (tsupport (q : G → ℂ) * K)).toReal < M ^ 2 := by
      have hsq' := Real.sq_sqrt (ENNReal.toReal_nonneg : 0 ≤ (μ (tsupport (q : G → ℂ) * K)).toReal)
      dsimp only [M]; nlinarith [Real.sqrt_nonneg (μ (tsupport (q : G → ℂ) * K)).toReal]
    have hEq : δ ^ 2 * M ^ 2 = (ε / 2) ^ 2 := by dsimp only [δ]; field_simp [hM_pos.ne']
    linarith [mul_lt_mul_of_pos_left hlt1 (sq_pos_of_pos hδ_pos), hEq, sq_pos_of_pos hε]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (hsq.trans_lt hbd)

theorem exists_nhds_rightConvOp_norm_sub_lt [μ.Regular] [μ.IsMulRightInvariant]
    [μ.IsInvInvariant] (z : Lp ℂ 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : G), ∀ e : C_c(G, ℂ),
      (∀ x, 0 ≤ (e x).re ∧ (e x).im = 0) → (∀ x, e x⁻¹ = e x) →
      ∫ x, (e x).re ∂μ = 1 → tsupport (e : G → ℂ) ⊆ U →
      ‖rightConvOp μ e z - z‖ < ε := by
  obtain ⟨h, hh⟩ := exists_cc_norm_sub_lt (μ := μ) z (by positivity : 0 < ε / 3)
  obtain ⟨U, hU, hconv⟩ := exists_nhds_ccConv_norm_sub_lt μ h (by positivity : 0 < ε / 3)
  refine ⟨U, hU, fun e he_nn he_symm he_int he_supp ↦ ?_⟩
  have hnorm_e : ‖rightConvOp μ e‖ ≤ 1 := (norm_rightConvOp_le μ e).trans_eq (by
    have hrew : (fun y : G ↦ ‖e y‖) = fun y : G ↦ (e y).re := funext fun y ↦ by
      rw [Complex.norm_eq_sqrt_sq_add_sq, (he_nn y).2, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq (he_nn y).1]
    rw [hrew, he_int])
  have hsplit : rightConvOp μ e z - z =
      rightConvOp μ e (z - ccToLp μ h) + (rightConvOp μ e (ccToLp μ h) - ccToLp μ h) +
        (ccToLp μ h - z) := by rw [map_sub]; abel
  have h1 : ‖rightConvOp μ e (z - ccToLp μ h)‖ < ε / 3 :=
    ((rightConvOp μ e).le_opNorm _).trans_lt (by nlinarith [norm_nonneg (z - ccToLp μ h)])
  have h2 : ‖rightConvOp μ e (ccToLp μ h) - ccToLp μ h‖ < ε / 3 := by
    rw [rightConvOp_ccToLp]; exact hconv e he_nn he_symm he_int he_supp
  have h3 : ‖ccToLp μ h - z‖ < ε / 3 := by rwa [norm_sub_rev]
  calc ‖rightConvOp μ e z - z‖
      ≤ ‖rightConvOp μ e (z - ccToLp μ h) + (rightConvOp μ e (ccToLp μ h) - ccToLp μ h)‖ +
          ‖ccToLp μ h - z‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ ‖rightConvOp μ e (z - ccToLp μ h)‖ + ‖rightConvOp μ e (ccToLp μ h) - ccToLp μ h‖ +
          ‖ccToLp μ h - z‖ := by gcongr; exact norm_add_le _ _
    _ < ε := by linarith

end ApproxId

end PaperLib.TopologicalGroup.FourierAlgebra
