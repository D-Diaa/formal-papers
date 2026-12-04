/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2_1P3.ModulatedGroup
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2_1P3.PaleyWiener
public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Slice

/-!
# Modulated LCA Group Paley–Wiener Splitting, Decay Bounds, and Derivative Evaluation

This module formalizes **Corollary 9.2.1.6** and **Corollary 9.2.1.7** for any Hausdorff locally
compact `ℝ>0`-modulated abelian group `M : ModulatedLCAGroup G`.

## Main results

1. **Character slices (`modulatedCharacterSlice`)**: For every continuous unitary character
   `ω : M.kernel →ₜ* Circle`, left-leg Hilbert tensor contraction with `kernelCharConjL2 M ω`
   produces a contractive operator `W_b^{2N, 2}(G) →L[ℂ] W_b^{2N, 2}(ℝ>0)` evaluating a.e. to
   `t ↦ ∫ g : M.kernel, (ω g : ℂ) * φ (τ t * g) dμ₁(g)` (`coeFn_modulatedCharacterSlice`).
2. **Corollary 9.2.1.6 (`modulatedMellinUpper_paleyWiener_splitting`)**: For `a > 1`, `b : ℝ`,
   `N : ℕ`, `φ ∈ W_b^{2N, 2}(G)`, and `ω : M.kernel →ₜ* Circle`:
   - `modulatedMellinUpper M a ω φ` is holomorphic on `ℂ_{<b}` with all derivatives `0 ≤ m ≤ N`
     square-integrable on every vertical line `Re s = c < b`;
   - canonical splitting `(9.2.1.24)` `M(φ)(s, ω) = u₁(s) + u₂(s)` for `s.re < b`, with
     `u₁ ∈ H^{2N, 2}(ℂ_{<b})`, `u₂` entire in `H^{2N, 2}(ℂ_{>b})`, and quantitative decay
     bound `(9.2.1.23)`.
3. **Corollary 9.2.1.7 (`modulatedMellinEvalCLM`, `modulatedSpectralEvalCLM`)**: Continuous
   derivative evaluation functionals `δ_{(z, ω)}^{(m)}` (`z ∈ ℂ_{<b}`, `0 ≤ m ≤ N`) satisfying
   the double-integral formula `(9.2.1.25)` (`modulatedSpectralEvalCLM_apply_mellin`), uniquely
   determined on the Hilbert tensor product (`eq_modulatedSpectralEvalCLM_of_forall_mellin`), and
   independent of the choice of continuous homomorphic section `τ` for continuous quasi-characters
   (`modulatedSpectralEvalCLM_eq_doubleIntegral_of_section`).
4. **Concrete non-vacuity witness (`exists_nonzero_eval_circleProdPosReal`)**: Explicit nonzero
   evaluation on `Circle × ℝ≥0ˣ` with nontrivial character `ω(z, 1) = z`.
-/

public section

open MeasureTheory Set Filter Complex Topology
open scoped ENNReal NNReal InnerProductSpace TensorProduct

namespace MeasureTheory

section Corollaries9216And9217

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- A continuous unitary character `ω : M.kernel →ₜ* Circle` viewed as an `L²(M.kernel, μ₁)`
element via its conjugate `g ↦ (starRingEnd ℂ) (ω g : ℂ)`. -/
noncomputable def kernelCharConjL2 (M : ModulatedLCAGroup G) (ω : M.kernel →ₜ* Circle) :
    Lp ℂ 2 M.kernelHaar :=
  (MemLp.of_bound
    (Complex.continuous_conj.comp (continuous_subtype_val.comp ω.continuous)).aestronglyMeasurable
    1 (ae_of_all _ fun g ↦ by
      change ‖(starRingEnd ℂ) (ω g : ℂ)‖ ≤ 1
      rw [RCLike.norm_conj, Circle.norm_coe])).toLp _

/-- Almost-everywhere evaluation of `kernelCharConjL2 M ω`. -/
theorem coeFn_kernelCharConjL2 (M : ModulatedLCAGroup G) (ω : M.kernel →ₜ* Circle) :
    (kernelCharConjL2 M ω : M.kernel → ℂ) =ᵐ[M.kernelHaar]
      fun g ↦ (starRingEnd ℂ) (ω g : ℂ) :=
  MemLp.coeFn_toLp _

/-- `kernelCharConjL2 M ω` has unit norm in `L²(M.kernel, μ₁)`. -/
@[simp]
theorem norm_kernelCharConjL2 (M : ModulatedLCAGroup G) (ω : M.kernel →ₜ* Circle) :
    ‖kernelCharConjL2 M ω‖ = 1 := by
  have hsq : ‖kernelCharConjL2 M ω‖ ^ 2 = 1 := by
    have hin : ⟪kernelCharConjL2 M ω, kernelCharConjL2 M ω⟫_ℂ = 1 := by
      rw [L2.inner_def]
      have hae : (fun g : M.kernel ↦ inner ℂ (kernelCharConjL2 M ω g) (kernelCharConjL2 M ω g))
          =ᵐ[M.kernelHaar] fun _ ↦ (1 : ℂ) := by
        filter_upwards [coeFn_kernelCharConjL2 M ω] with g hg
        rw [hg, RCLike.inner_apply, Complex.conj_conj, mul_comm, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Circle.norm_coe]
        norm_num
      rw [integral_congr_ae hae, integral_const, Measure.real_def, measure_univ,
        ENNReal.toReal_one, one_smul]
    rw [inner_self_eq_norm_sq_to_K] at hin
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using hin)
  nlinarith [norm_nonneg (kernelCharConjL2 M ω)]

/-- The `ω`-isotypic slice `modulatedCharacterSlice M b N ω : W_b^{2N, 2}(G) →L[ℂ] W_b^{2N, 2}(ℝ>0)`
sending `φ` to `t ↦ ∫ g : M.kernel, (ω g : ℂ) * φ (τ t * g) dμ₁(g)`, constructed cleanly by
left-leg Hilbert tensor contraction with `kernelCharConjL2 M ω`. -/
noncomputable def modulatedCharacterSlice (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    (ω : M.kernel →ₜ* Circle) :
    ModulatedBLineSobolevL2 M b N →L[ℂ] BLineSobolevL2 b N :=
  (HilbertTensor.tmulRight ℂ (kernelCharConjL2 M ω)).adjoint ∘L
    (modulatedBLineTensorEquiv M b N).toLinearIsometry.toContinuousLinearMap

/-- Norm contraction bound `‖modulatedCharacterSlice M b N ω‖ ≤ 1`. -/
theorem norm_modulatedCharacterSlice_le (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    (ω : M.kernel →ₜ* Circle) :
    ‖modulatedCharacterSlice M b N ω‖ ≤ 1 := by
  refine ((HilbertTensor.tmulRight ℂ (kernelCharConjL2 M ω)).adjoint.opNorm_comp_le _).trans ?_
  have hadj :
      ‖(HilbertTensor.tmulRight ℂ (kernelCharConjL2 M ω) :
        BLineSobolevL2 b N →L[ℂ]
          HilbertTensor ℂ (Lp ℂ 2 M.kernelHaar) (BLineSobolevL2 b N)).adjoint‖ =
      ‖(HilbertTensor.tmulRight ℂ (kernelCharConjL2 M ω) :
        BLineSobolevL2 b N →L[ℂ]
          HilbertTensor ℂ (Lp ℂ 2 M.kernelHaar) (BLineSobolevL2 b N))‖ :=
    LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint _
  rw [hadj]
  have h1 :
      ‖(HilbertTensor.tmulRight ℂ (kernelCharConjL2 M ω) :
        BLineSobolevL2 b N →L[ℂ]
          HilbertTensor ℂ (Lp ℂ 2 M.kernelHaar) (BLineSobolevL2 b N))‖ ≤ 1 := by
    simpa [norm_kernelCharConjL2 M ω] using
      HilbertTensor.norm_tmulRight_le (𝕜 := ℂ) (E := Lp ℂ 2 M.kernelHaar) (F := BLineSobolevL2 b N)
        (kernelCharConjL2 M ω)
  have h2 : ‖(modulatedBLineTensorEquiv M b N).toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
    (modulatedBLineTensorEquiv M b N).toLinearIsometry.norm_toContinuousLinearMap_le
  exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

/-- Action of `modulatedCharacterSlice` on an elementary tensor `f ⊗ u`:
`modulatedCharacterSlice M b N ω (e.symm (f ⊗ u)) = (∫ g, ω(g) f(g) dμ₁(g)) • u`. -/
theorem modulatedCharacterSlice_symm_tmul (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    (ω : M.kernel →ₜ* Circle) (f : Lp ℂ 2 M.kernelHaar) (u : BLineSobolevL2 b N) :
    modulatedCharacterSlice M b N ω
        ((modulatedBLineTensorEquiv M b N).symm (HilbertTensor.tmul ℂ f u)) =
      (∫ g : M.kernel, (ω g : ℂ) * f g ∂M.kernelHaar) • u := by
  refine ext_inner_left ℂ fun v ↦ ?_
  simp only [modulatedCharacterSlice, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.adjoint_inner_right,
    HilbertTensor.tmulRight_apply, HilbertTensor.inner_tmul, inner_smul_right]
  congr 1
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_kernelCharConjL2 M ω] with g hg
  rw [hg, RCLike.inner_apply, Complex.conj_conj, mul_comm]

/-- Almost-everywhere integral formula for `modulatedCharacterSlice` on any `φ ∈ W_b^{2N, 2}(G)`:
for `bLineSobolevMeasure b N`-a.e. `t : ℝ`,
`modulatedCharacterSlice M b N ω φ t =`
`∫ g : M.kernel, (ω g : ℂ) * φ (τ(posRealOfReal t) * g) dμ₁(g)`. -/
theorem coeFn_modulatedCharacterSlice (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    (ω : M.kernel →ₜ* Circle) (φ : ModulatedBLineSobolevL2 M b N) :
    (modulatedCharacterSlice M b N ω φ : ℝ → ℂ) =ᵐ[bLineSobolevMeasure b N]
      fun t : ℝ ↦ ∫ g : M.kernel, (ω g : ℂ) * φ (M.sectionHom (posRealOfReal t) * (g : G))
        ∂M.kernelHaar := by
  let ψ : Lp ℂ 2 ((M.kernelHaar).prod (bLineSobolevMeasurePos b N)) :=
    Lp.compMeasurePreserving M.splitting.symm (M.measurePreserving_splitting_symm b N) φ
  have hψ_ae : (ψ : M.kernel × ℝ≥0ˣ → ℂ) =ᵐ[(M.kernelHaar).prod (bLineSobolevMeasurePos b N)]
      fun p ↦ φ (M.sectionHom p.2 * (p.1 : G)) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving φ (M.measurePreserving_splitting_symm b N)]
      with p hp
    rw [hp, Function.comp_apply, M.splitting_symm_apply, mul_comm]
  have hprod_mem : MemLp (fun p : M.kernel × ℝ≥0ˣ ↦ (ω p.1 : ℂ) * ψ p) 2
      ((M.kernelHaar).prod (bLineSobolevMeasurePos b N)) := by
    have hmeas : AEStronglyMeasurable (fun p : M.kernel × ℝ≥0ˣ ↦ (ω p.1 : ℂ) * ψ p)
        ((M.kernelHaar).prod (bLineSobolevMeasurePos b N)) :=
      ((continuous_subtype_val.comp (ω.continuous.comp continuous_fst)).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable ψ)
    refine (Lp.memLp ψ).mono hmeas (ae_of_all _ fun p ↦ ?_)
    rw [norm_mul, Circle.norm_coe, one_mul]
  let slicePos : ℝ≥0ˣ → ℂ := fun r ↦ ∫ g : M.kernel, (ω g : ℂ) * ψ (g, r) ∂M.kernelHaar
  have hslicePos_mem : MemLp slicePos 2 (bLineSobolevMeasurePos b N) := by
    have hmeas : AEStronglyMeasurable slicePos (bLineSobolevMeasurePos b N) :=
      (hprod_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.measurePreserving_swap.quasiMeasurePreserving).integral_prod_right'
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    have hsq_int : Integrable (fun p : M.kernel × ℝ≥0ˣ ↦ ‖(ω p.1 : ℂ) * ψ p‖ ^ 2)
        ((M.kernelHaar).prod (bLineSobolevMeasurePos b N)) :=
      (memLp_two_iff_integrable_sq_norm hprod_mem.aestronglyMeasurable).mp hprod_mem
    have hdom_int : Integrable (fun r : ℝ≥0ˣ ↦ ∫ g : M.kernel, ‖(ω g : ℂ) * ψ (g, r)‖ ^ 2
        ∂M.kernelHaar) (bLineSobolevMeasurePos b N) :=
      hsq_int.integral_prod_right
    have hae_meas : ∀ᵐ r ∂bLineSobolevMeasurePos b N,
        AEStronglyMeasurable (fun g : M.kernel ↦ (ω g : ℂ) * ψ (g, r)) M.kernelHaar := by
      have hswap := hprod_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.measurePreserving_swap
          (μ := bLineSobolevMeasurePos b N) (ν := M.kernelHaar)).quasiMeasurePreserving
      have hmk := Measure.ae_ae_of_ae_prod hswap.ae_eq_mk
      filter_upwards [hmk] with r hr
      exact ⟨fun g ↦ hswap.mk _ (r, g), hswap.stronglyMeasurable_mk.comp_measurable
        (measurable_const.prodMk measurable_id), hr⟩
    refine hdom_int.mono' (hmeas.norm.pow 2) ?_
    filter_upwards [hsq_int.prod_left_ae, hae_meas] with r hint_sq hmeas_r
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hmem_r : MemLp (fun g : M.kernel ↦ (ω g : ℂ) * ψ (g, r)) 2 M.kernelHaar :=
      (memLp_two_iff_integrable_sq_norm hmeas_r).mpr hint_sq
    let u := hmem_r.norm.toLp (fun g : M.kernel ↦ ‖(ω g : ℂ) * ψ (g, r)‖)
    let e : Lp ℝ 2 M.kernelHaar := (memLp_const (1 : ℝ)).toLp (fun _ : M.kernel ↦ (1 : ℝ))
    have h1 : ‖slicePos r‖ ≤ ∫ g : M.kernel, ‖(ω g : ℂ) * ψ (g, r)‖ ∂M.kernelHaar :=
      norm_integral_le_integral_norm _
    have hinner : ∫ g : M.kernel, ‖(ω g : ℂ) * ψ (g, r)‖ ∂M.kernelHaar = ⟪u, e⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hmem_r.norm.coeFn_toLp, (memLp_const (1 : ℝ)).coeFn_toLp] with g hg1 hg2
      rw [hg1, hg2, RCLike.inner_apply, conj_trivial, one_mul]
    have hne : ‖e‖ = 1 := by
      have hsq1 : ‖e‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have h : ∫ g : M.kernel, inner ℝ (e g) (e g) ∂M.kernelHaar =
            ∫ _ : M.kernel, (1 : ℝ) ∂M.kernelHaar := by
          refine integral_congr_ae ?_
          filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with g hg
          rw [hg, RCLike.inner_apply, conj_trivial, one_mul]
        rw [h, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
      nlinarith [norm_nonneg e]
    have hnu : ‖u‖ ^ 2 = ∫ g : M.kernel, ‖(ω g : ℂ) * ψ (g, r)‖ ^ 2 ∂M.kernelHaar := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hmem_r.norm.coeFn_toLp] with g hg
      rw [hg, RCLike.inner_apply, conj_trivial, sq]
    have hcs : ‖slicePos r‖ ≤ ‖u‖ := by
      calc ‖slicePos r‖ ≤ ⟪u, e⟫_ℝ := h1.trans_eq hinner
        _ ≤ ‖u‖ * ‖e‖ := real_inner_le_norm u e
        _ = ‖u‖ := by rw [hne, mul_one]
    calc ‖slicePos r‖ ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
      _ = ∫ g : M.kernel, ‖(ω g : ℂ) * ψ (g, r)‖ ^ 2 ∂M.kernelHaar := hnu
  have hslice_eq :
      modulatedCharacterSlice M b N ω φ = bLinePosEquiv b N (hslicePos_mem.toLp slicePos) := by
    refine ext_inner_left ℂ fun v ↦ ?_
    let vPos : Lp ℂ 2 (bLineSobolevMeasurePos b N) := (bLinePosEquiv b N).symm v
    have hleft : ⟪v, modulatedCharacterSlice M b N ω φ⟫_ℂ =
        ⟪Lp.prodMul (kernelCharConjL2 M ω) vPos, ψ⟫_ℂ := by
      simp only [modulatedCharacterSlice, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        ContinuousLinearMap.adjoint_inner_right, HilbertTensor.tmulRight_apply]
      have htrans : modulatedBLineTensorEquiv M b N φ =
          HilbertTensor.congrIsometry (.refl ℂ _) (bLinePosEquiv b N)
            ((HilbertTensor.fubiniIsometry ℂ M.kernelHaar
              (bLineSobolevMeasurePos b N)).symm ψ) :=
        modulatedBLineTensorEquiv_apply M b N φ
      rw [htrans]
      have harg : HilbertTensor.tmul ℂ (kernelCharConjL2 M ω) v =
          HilbertTensor.congrIsometry (.refl ℂ _) (bLinePosEquiv b N)
            (HilbertTensor.tmul ℂ (kernelCharConjL2 M ω) vPos) := by
        simp [HilbertTensor.congrIsometry_tmul, vPos]
      rw [harg, LinearIsometryEquiv.inner_map_map,
        ← (HilbertTensor.fubiniIsometry ℂ M.kernelHaar (bLineSobolevMeasurePos b N)).inner_map_map,
        LinearIsometryEquiv.apply_symm_apply, HilbertTensor.fubiniIsometry_tmul]
    have hright : ⟪v, bLinePosEquiv b N (hslicePos_mem.toLp slicePos)⟫_ℂ =
        ⟪vPos, hslicePos_mem.toLp slicePos⟫_ℂ := by
      have hv : v = bLinePosEquiv b N vPos := by simp [vPos]
      conv_lhs => rw [hv]
      exact (bLinePosEquiv b N).inner_map_map _ _
    rw [hleft, hright, L2.inner_def, L2.inner_def]
    have hprod_int : Integrable (fun p : M.kernel × ℝ≥0ˣ ↦
        (starRingEnd ℂ) (vPos p.2) * ((ω p.1 : ℂ) * ψ p))
        ((M.kernelHaar).prod (bLineSobolevMeasurePos b N)) := by
      have hconj : MemLp (fun p : M.kernel × ℝ≥0ˣ ↦
          (starRingEnd ℂ) (Lp.prodMul (kernelCharConjL2 M ω) vPos p)) 2
          ((M.kernelHaar).prod (bLineSobolevMeasurePos b N)) := by
        have hmeas : AEStronglyMeasurable
            (fun p ↦ (starRingEnd ℂ) (Lp.prodMul (kernelCharConjL2 M ω) vPos p))
            ((M.kernelHaar).prod (bLineSobolevMeasurePos b N)) :=
          Complex.continuous_conj.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable (Lp.prodMul (kernelCharConjL2 M ω) vPos))
        exact (Lp.memLp (Lp.prodMul (kernelCharConjL2 M ω) vPos)).mono hmeas
          (ae_of_all _ fun p ↦ by rw [RCLike.norm_conj])
      have h1 := hconj.integrable_mul (Lp.memLp ψ)
      refine h1.congr ?_
      filter_upwards [Lp.coeFn_prodMul (kernelCharConjL2 M ω) vPos,
        TauCeti.ae_of_ae_fst (β := ℝ≥0ˣ) (ν := bLineSobolevMeasurePos b N)
          (p := fun g : M.kernel ↦ kernelCharConjL2 M ω g = (starRingEnd ℂ) (ω g : ℂ))
          (coeFn_kernelCharConjL2 M ω)] with p hp1 hp2
      rw [Pi.mul_apply, hp1, hp2, map_mul, Complex.conj_conj]
      ring
    have hstep1 : ∫ p : M.kernel × ℝ≥0ˣ, inner ℂ (Lp.prodMul (kernelCharConjL2 M ω) vPos p) (ψ p)
        ∂((M.kernelHaar).prod (bLineSobolevMeasurePos b N)) =
        ∫ p : M.kernel × ℝ≥0ˣ, (starRingEnd ℂ) (vPos p.2) * ((ω p.1 : ℂ) * ψ p)
        ∂((M.kernelHaar).prod (bLineSobolevMeasurePos b N)) := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_prodMul (kernelCharConjL2 M ω) vPos,
        TauCeti.ae_of_ae_fst (β := ℝ≥0ˣ) (ν := bLineSobolevMeasurePos b N)
          (p := fun g : M.kernel ↦ kernelCharConjL2 M ω g = (starRingEnd ℂ) (ω g : ℂ))
          (coeFn_kernelCharConjL2 M ω)] with p hp1 hp2
      rw [RCLike.inner_apply, hp1, hp2, map_mul, Complex.conj_conj]
      ring
    rw [hstep1, MeasureTheory.integral_prod_symm _ hprod_int]
    refine integral_congr_ae ?_
    filter_upwards [hslicePos_mem.coeFn_toLp] with r hr
    rw [hr, RCLike.inner_apply, integral_const_mul, mul_comm]
  rw [hslice_eq]
  have h1 := coeFn_bLinePosEquiv b N (hslicePos_mem.toLp slicePos)
  have h2 := (measurePreserving_posRealOfReal b N).quasiMeasurePreserving.ae_eq_comp
    hslicePos_mem.coeFn_toLp
  have hψ_swap : ∀ᵐ p : ℝ≥0ˣ × M.kernel ∂(bLineSobolevMeasurePos b N).prod M.kernelHaar,
      ψ (p.2, p.1) = φ (M.sectionHom p.1 * (p.2 : G)) :=
    (Measure.measurePreserving_swap
      (μ := bLineSobolevMeasurePos b N) (ν := M.kernelHaar)).quasiMeasurePreserving.ae_eq_comp
      hψ_ae
  have h3 : ∀ᵐ t ∂bLineSobolevMeasure b N, ∀ᵐ g ∂M.kernelHaar,
      ψ (g, posRealOfReal t) = φ (M.sectionHom (posRealOfReal t) * (g : G)) :=
    (measurePreserving_posRealOfReal b N).quasiMeasurePreserving.tendsto_ae.eventually
      (Measure.ae_ae_of_ae_prod hψ_swap)
  filter_upwards [h1, h2, h3] with t ht1 ht2 ht3
  simp only [Function.comp_apply] at ht2
  rw [ht1, ht2]
  exact integral_congr_ae (ht3.mono fun g hg ↦ congrArg ((ω g : ℂ) * ·) hg)

/-- The upper-cutoff Mellin transform `M(φ)(s, ω)` of `φ ∈ W_b^{2N, 2}(G)` at a continuous
unitary character `ω : M.kernel →ₜ* Circle` (Corollary 9.2.1.6). -/
noncomputable def modulatedMellinUpper (M : ModulatedLCAGroup G) {b : ℝ} {N : ℕ} (a : ℝ)
    (ω : M.kernel →ₜ* Circle) (φ : ModulatedBLineSobolevL2 M b N) (s : ℂ) : ℂ :=
  bLineMellinUpper a (modulatedCharacterSlice M b N ω φ) s

/-- The canonical left-half-plane component `u₁(s)` of `M(φ)(s, ω)` (Corollary 9.2.1.6). -/
noncomputable def modulatedMellinSplitLeft (M : ModulatedLCAGroup G) {b : ℝ} {N : ℕ}
    (ω : M.kernel →ₜ* Circle) (φ : ModulatedBLineSobolevL2 M b N) (s : ℂ) : ℂ :=
  bLineMellinSplitLeft (modulatedCharacterSlice M b N ω φ) s

/-- The canonical entire right-half-plane component `u₂(s)` of `M(φ)(s, ω)` (Corollary 9.2.1.6). -/
noncomputable def modulatedMellinSplitRight (M : ModulatedLCAGroup G) {b : ℝ} {N : ℕ} (a : ℝ)
    (ω : M.kernel →ₜ* Circle) (φ : ModulatedBLineSobolevL2 M b N) (s : ℂ) : ℂ :=
  bLineMellinSplitRight a (modulatedCharacterSlice M b N ω φ) s

/-- Evaluation of `modulatedMellinUpper` in terms of `bLineMellinUpper` and
`modulatedCharacterSlice`. -/
@[simp]
theorem modulatedMellinUpper_apply (M : ModulatedLCAGroup G) {b : ℝ} {N : ℕ} (a : ℝ)
    (ω : M.kernel →ₜ* Circle) (φ : ModulatedBLineSobolevL2 M b N) (s : ℂ) :
    modulatedMellinUpper M a ω φ s =
      bLineMellinUpper a (modulatedCharacterSlice M b N ω φ) s := by
  rfl

/-- Evaluation of `modulatedMellinSplitLeft` in terms of `bLineMellinSplitLeft` and
`modulatedCharacterSlice`. -/
@[simp]
theorem modulatedMellinSplitLeft_apply (M : ModulatedLCAGroup G) {b : ℝ} {N : ℕ}
    (ω : M.kernel →ₜ* Circle) (φ : ModulatedBLineSobolevL2 M b N) (s : ℂ) :
    modulatedMellinSplitLeft M ω φ s =
      bLineMellinSplitLeft (modulatedCharacterSlice M b N ω φ) s := by
  rfl

/-- Evaluation of `modulatedMellinSplitRight` in terms of `bLineMellinSplitRight` and
`modulatedCharacterSlice`. -/
@[simp]
theorem modulatedMellinSplitRight_apply (M : ModulatedLCAGroup G) {b : ℝ} {N : ℕ} (a : ℝ)
    (ω : M.kernel →ₜ* Circle) (φ : ModulatedBLineSobolevL2 M b N) (s : ℂ) :
    modulatedMellinSplitRight M a ω φ s =
      bLineMellinSplitRight a (modulatedCharacterSlice M b N ω φ) s := by
  rfl

/-- Double-integral formula for the `m`-th derivative of `M(φ)(·, ω)` on `ℂ_{<b}`
(eq. `(9.2.1.25)`): for `a > 1`, `0 ≤ m ≤ N`, and `z.re < b`,
`iteratedDeriv m (modulatedMellinUpper M a ω φ) z =
  ∫_{(1/a, ∞)} (∫_{G₁} ω(g) φ(τ(t) g) dμ₁(g)) (log t)^m t^z dt/t`. -/
theorem iteratedDeriv_modulatedMellinUpper_eq_doubleIntegral (M : ModulatedLCAGroup G)
    {b a : ℝ} (ha : 1 < a) {m N : ℕ} (hm : m ≤ N) (ω : M.kernel →ₜ* Circle)
    (φ : ModulatedBLineSobolevL2 M b N) {z : ℂ} (hz : z.re < b) :
    iteratedDeriv m (modulatedMellinUpper M a ω φ) z =
      ∫ t in Ioi a⁻¹,
        (∫ g : M.kernel, (ω g : ℂ) * φ (M.sectionHom (posRealOfReal t) * (g : G))
          ∂M.kernelHaar) * (Real.log t : ℂ) ^ m * (t : ℂ) ^ z ∂TauCeti.multHaar := by
  have hfun : modulatedMellinUpper M a ω φ =
      bLineMellinUpper a (modulatedCharacterSlice M b N ω φ) := rfl
  rw [hfun, iteratedDeriv_bLineMellinUpper ha hm _ hz]
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards [ae_bLineSobolevMeasure_iff.mp (coeFn_modulatedCharacterSlice M b N ω φ)]
    with t ht _
  rw [ht]

/-- **Corollary 9.2.1.6 (Full statement on modulated LCA groups)**:
For every `a > 1`, `b : ℝ`, `N : ℕ`, `φ ∈ W_b^{2N, 2}(G)`, and continuous unitary character
`ω : M.kernel →ₜ* Circle`, the canonical functions `u₁ = modulatedMellinSplitLeft M ω φ` and
`u₂ = modulatedMellinSplitRight M a ω φ` satisfy:
1. `M(φ)(·, ω)` is holomorphic on `ℂ_{<b}`.
2. For every derivative order `0 ≤ m ≤ N` and every vertical line `Re s = c < b`,
   `iteratedDeriv m (M(φ)(·, ω))` is square-integrable on `Re s = c` (with `u₁^{(m)}` uniformly
   bounded in `H²(ℂ_{<b})`).
3. Canonical splitting `(9.2.1.24)`: `M(φ)(s, ω) = u₁(s) + u₂(s)` for all `s.re < b`.
4. `u₁` belongs to `H^{2N, 2}(ℂ_{<b})`: for every `0 ≤ m ≤ N`, `z ↦ u₁^{(m)}(b - z)` agrees on
   `openRightHalfPlane` with a function in `Complex.IsInHalfPlaneHardy`.
5. `u₂` is entire, belongs to `H^{2N, 2}(ℂ_{>b})`, and satisfies the quantitative decay bound
   `(9.2.1.23)` both on `{s | 0 < s.re}` and shifted on `{s | b < s.re}`. -/
theorem modulatedMellinUpper_paleyWiener_splitting (M : ModulatedLCAGroup G) {b a : ℝ} (ha : 1 < a)
    {N : ℕ} (ω : M.kernel →ₜ* Circle) (φ : ModulatedBLineSobolevL2 M b N) :
    DifferentiableOn ℂ (modulatedMellinUpper M a ω φ) {s : ℂ | s.re < b} ∧
    (∀ s : ℂ, s.re < b →
      modulatedMellinUpper M a ω φ s =
        modulatedMellinSplitLeft M ω φ s + modulatedMellinSplitRight M a ω φ s) ∧
    (∀ m ≤ N,
      ∃ F₁ : ℂ → ℂ, Complex.IsInHalfPlaneHardy F₁ ∧
        (∀ z ∈ Complex.openRightHalfPlane,
          F₁ z = iteratedDeriv m (modulatedMellinSplitLeft M ω φ) ((b : ℂ) - z)) ∧
        Complex.halfPlaneHardyNormSq F₁ ≤ ‖φ‖ ^ 2) ∧
    Differentiable ℂ (modulatedMellinSplitRight M a ω φ) ∧
    (∀ m : ℕ,
      ∃ F₂ : ℂ → ℂ, Complex.IsInHalfPlaneHardy F₂ ∧
        (∀ z ∈ Complex.openRightHalfPlane,
          F₂ z = iteratedDeriv m (modulatedMellinSplitRight M a ω φ) ((b : ℂ) + z))) ∧
    (∀ {s : ℂ}, 0 < s.re →
      ‖modulatedMellinSplitRight M a ω φ s‖ ≤
        max 1 (a ^ b) * ‖φ‖ * ((1 - a ^ (-2 * s.re)) / (2 * s.re)) ^ (1 / 2 : ℝ)) ∧
    (∀ {s : ℂ}, b < s.re →
      ‖modulatedMellinSplitRight M a ω φ s‖ ≤
        ‖φ‖ * ((1 - a ^ (-2 * (s.re - b))) / (2 * (s.re - b))) ^ (1 / 2 : ℝ)) ∧
    (∀ m ≤ N, ∀ c < b,
      Integrable (fun y : ℝ ↦
        ‖iteratedDeriv m (modulatedMellinUpper M a ω φ) ((c : ℂ) + I * y)‖ ^ 2)
        volume) := by
  let ψ : BLineSobolevL2 b N := modulatedCharacterSlice M b N ω φ
  have hψ_le : ‖ψ‖ ≤ ‖φ‖ :=
    ((modulatedCharacterSlice M b N ω).le_opNorm φ).trans
      ((mul_le_mul_of_nonneg_right (norm_modulatedCharacterSlice_le M b N ω)
        (norm_nonneg φ)).trans_eq (one_mul _))
  have hcut_le : ‖bLineCompactCutoffCLM b N a ψ‖ ≤ ‖φ‖ := by
    refine le_trans ?_ hψ_le
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (coeFn_bLineCompactCutoffCLM b N a ψ)]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top ψ)
      (eLpNorm_mono_ae ((Lp.aestronglyMeasurable ψ).indicator measurableSet_Icc)
        (ae_of_all _ fun t ↦ by
          by_cases h : t ∈ Icc a⁻¹ (1 : ℝ) <;> simp [h]))
  refine ⟨differentiableOn_bLineMellinUpper ha ψ,
    fun s hs ↦ bLineMellinUpper_eq_splitLeft_add_splitRight ha ψ hs,
    fun m hm ↦ ?_,
    differentiable_bLineMellinSplitRight ha ψ,
    fun m ↦ ?_,
    fun {s} hs ↦ ?_,
    fun {s} hs ↦ ?_,
    fun m hm c hc ↦ ?_⟩
  · obtain ⟨hH, hmatch, hnorm⟩ := isInHalfPlaneHardy_bLineMellinSplitLeft_deriv hm ψ
    exact ⟨_, hH, hmatch, hnorm.trans (pow_le_pow_left₀ (norm_nonneg _) hψ_le 2)⟩
  · obtain ⟨hH, hmatch⟩ := isInHalfPlaneHardy_bLineMellinSplitRight_deriv ha m ψ
    exact ⟨_, hH, hmatch⟩
  · refine (norm_bLineMellinSplitRight_le ha ψ hs).trans ?_
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcut_le (le_trans zero_le_one (le_max_left _ _))) ?_
    exact Real.rpow_nonneg
      (div_nonneg (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos ha.le (by linarith)))
        (by positivity)) _
  · refine (norm_bLineMellinSplitRight_le_shifted ha ψ hs).trans ?_
    refine mul_le_mul_of_nonneg_right hcut_le ?_
    exact Real.rpow_nonneg
      (div_nonneg (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos ha.le (by linarith)))
        (by positivity)) _
  · have h1 := (integrable_sq_norm_iteratedDeriv_bLineMellinSplitLeft_vertical hm hc ψ).1
    have h2 : Integrable
        (fun y : ℝ ↦ ‖iteratedDeriv m (bLineMellinSplitRight a ψ) ((c : ℂ) + I * y)‖ ^ 2)
        volume := by
      have hlog_pos : 0 < Real.log a := Real.log_pos ha
      let σc : ℝ → ℂ := Set.indicator (Icc (0 : ℝ) (Real.log a))
        (fun x ↦ ((Real.exp ((1 - c) * x) * (-x) ^ m : ℝ) : ℂ) * ψ (Real.exp (-x)))
      have hψ_eneg : AEStronglyMeasurable (fun x : ℝ ↦ ψ (Real.exp (-x))) volume := by
        have h1' : AEStronglyMeasurable (ψ : ℝ → ℂ) (Measure.map Real.exp volume) := by
          rw [TauCeti.map_volume_exp]
          exact (Lp.aestronglyMeasurable ψ).mono_ac (multHaar_ac_bLineSobolevMeasure b N)
        have h2' : AEStronglyMeasurable (fun x : ℝ ↦ ψ (Real.exp x)) volume :=
          h1'.comp_quasiMeasurePreserving
            ⟨Real.continuous_exp.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩
        exact h2'.comp_quasiMeasurePreserving
          ⟨continuous_neg.aemeasurable, by rw [Measure.map_neg_eq_self]⟩
      have hσc_meas : AEStronglyMeasurable σc (volume.restrict (Ioi (0 : ℝ))) :=
        (((Continuous.aestronglyMeasurable (by fun_prop)).mul hψ_eneg).indicator
          measurableSet_Icc).restrict
      have hσc_mem : MemLp σc 2 (volume.restrict (Ioi (0 : ℝ))) := by
        rw [memLp_two_iff_integrable_sq_norm hσc_meas]
        have hme_exp : MeasurableEmbedding Real.exp :=
          (MeasurableEmbedding.subtype_coe measurableSet_Ioi).comp
            Real.expOrderIso.toHomeomorph.measurableEmbedding
        have hint_full : Integrable
            (fun x : ℝ ↦ ‖ψ (Real.exp (-x))‖ ^ 2 * bLineSobolevWeight b N (Real.exp (-x)))
            volume := by
          have h := integrable_norm_sq_mul_bLineSobolevWeight b N ψ
          rw [← TauCeti.map_volume_exp] at h
          exact ((hme_exp.integrable_map_iff).mp h).comp_neg
        let C : ℝ := Real.exp (2 * |1 - c + b| * Real.log a) * (Real.log a) ^ (2 * m)
        refine (hint_full.integrableOn.const_mul C).mono' (hσc_meas.norm.pow 2) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
        by_cases hx : x ∈ Icc (0 : ℝ) (Real.log a)
        · simp only [σc, indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow,
            Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Real.exp_nat_mul, ← pow_mul,
            mul_comm m 2, Nat.cast_ofNat]
          rw [abs_of_pos (Real.exp_pos _), abs_of_nonneg (by rw [pow_mul]; positivity)]
          have hdom := rpow_le_bLineSobolevWeight b N (Real.exp_pos (-x))
          rw [Real.rpow_def_of_pos (Real.exp_pos (-x)), Real.log_exp,
            show (-x) * (2 * b) = 2 * (-b * x) by ring] at hdom
          have hexp_le : Real.exp (2 * ((1 - c) * x)) ≤
              Real.exp (2 * |1 - c + b| * Real.log a) * Real.exp (2 * (-b * x)) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have h1' : (1 - c + b) * x ≤ |1 - c + b| * Real.log a :=
              (mul_le_mul_of_nonneg_right (le_abs_self _) hx.1).trans
                (mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _))
            linarith
          have hxpow : (-x) ^ (2 * m) ≤ (Real.log a) ^ (2 * m) := by
            rw [pow_mul, pow_mul, neg_sq]
            exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hx.1 hx.2 2) m
          calc Real.exp (2 * ((1 - c) * x)) * (-x) ^ (2 * m) * ‖ψ (Real.exp (-x))‖ ^ 2
              ≤ (Real.exp (2 * |1 - c + b| * Real.log a) * Real.exp (2 * (-b * x))) *
                  (Real.log a) ^ (2 * m) * ‖ψ (Real.exp (-x))‖ ^ 2 := by
                refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                exact mul_le_mul hexp_le hxpow (by rw [pow_mul]; positivity) (by positivity)
            _ = C * (‖ψ (Real.exp (-x))‖ ^ 2 * Real.exp (2 * (-b * x))) := by simp [C]; ring
            _ ≤ C * (‖ψ (Real.exp (-x))‖ ^ 2 * bLineSobolevWeight b N (Real.exp (-x))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hdom (sq_nonneg _)) (by positivity)
        · simp only [σc, indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero]
          exact mul_nonneg (by positivity)
            (mul_nonneg (sq_nonneg _) (bLineSobolevWeight_pos b N (Real.exp_pos (-x))).le)
      have hH2 := Complex.isInHalfPlaneHardy_halfPlaneLaplaceExt hσc_mem
      have hslice2 := hH2.integrable_sq_vertical (η := 1) zero_lt_one
      have hmatch2 : ∀ y : ℝ,
          iteratedDeriv m (bLineMellinSplitRight a ψ) ((c : ℂ) + I * y) =
            Complex.halfPlaneLaplaceExt σc ((1 : ℂ) + I * (y : ℂ)) := by
        intro y
        have hz : ((1 : ℂ) + I * (y : ℂ)) ∈ Complex.openRightHalfPlane := by
          rw [Complex.mem_openRightHalfPlane_iff]; simp
        rw [Complex.halfPlaneLaplaceExt_of_mem_openRightHalfPlane σc hz,
          iteratedDeriv_bLineMellinSplitRight ha m ψ ((c : ℂ) + I * y),
          Complex.halfPlaneLaplace_def]
        have hme_exp : MeasurableEmbedding Real.exp :=
          (MeasurableEmbedding.subtype_coe measurableSet_Ioi).comp
            Real.expOrderIso.toHomeomorph.measurableEmbedding
        have hpre : Real.exp ⁻¹' Icc a⁻¹ (1 : ℝ) = Icc (-Real.log a) 0 := by
          have ha0 : 0 < a := zero_lt_one.trans ha
          ext u
          simp only [mem_preimage, mem_Icc, Real.exp_le_one_iff]
          constructor
          · rintro ⟨h1', h2'⟩
            refine ⟨?_, h2'⟩
            have hlog := Real.log_le_log (inv_pos.mpr ha0) h1'
            rwa [Real.log_inv, Real.log_exp] at hlog
          · rintro ⟨h1', h2'⟩
            refine ⟨?_, h2'⟩
            have hexp := Real.exp_le_exp.mpr h1'
            rwa [Real.exp_neg, Real.exp_log ha0] at hexp
        rw [← TauCeti.map_volume_exp, hme_exp.setIntegral_map, hpre]
        have hind : ∫ x in Ioi (0 : ℝ), σc x * Complex.exp (-((1 : ℂ) + I * y) * (x : ℂ)) =
            ∫ x in Icc (0 : ℝ) (Real.log a),
              ((Real.exp ((1 - c) * x) * (-x) ^ m : ℝ) : ℂ) * ψ (Real.exp (-x)) *
                Complex.exp (-((1 : ℂ) + I * y) * (x : ℂ)) := by
          have hmul : (fun x : ℝ ↦ σc x * Complex.exp (-((1 : ℂ) + I * y) * (x : ℂ))) =
              Set.indicator (Icc (0 : ℝ) (Real.log a))
                (fun x ↦ ((Real.exp ((1 - c) * x) * (-x) ^ m : ℝ) : ℂ) * ψ (Real.exp (-x)) *
                  Complex.exp (-((1 : ℂ) + I * y) * (x : ℂ))) := by
            ext x; by_cases hx : x ∈ Icc (0 : ℝ) (Real.log a) <;> simp [σc, hx]
          have hinter : Ioi (0 : ℝ) ∩ Icc (0 : ℝ) (Real.log a) = Ioc (0 : ℝ) (Real.log a) := by
            ext x
            simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
            exact ⟨fun ⟨h1', _, h2'⟩ ↦ ⟨h1', h2'⟩, fun ⟨h1', h2'⟩ ↦ ⟨h1', h1'.le, h2'⟩⟩
          rw [hmul, setIntegral_indicator measurableSet_Icc, hinter, integral_Icc_eq_integral_Ioc]
        rw [hind, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (neg_nonpos.mpr hlog_pos.le),
          ← intervalIntegral.integral_of_le hlog_pos.le,
          show ∫ x in (0 : ℝ)..Real.log a,
              ((Real.exp ((1 - c) * x) * (-x) ^ m : ℝ) : ℂ) * ψ (Real.exp (-x)) *
                Complex.exp (-((1 : ℂ) + I * y) * (x : ℂ)) =
            ∫ u in -Real.log a..0,
              ((Real.exp ((1 - c) * (-u)) * (-(-u)) ^ m : ℝ) : ℂ) * ψ (Real.exp (-(-u))) *
                Complex.exp (-((1 : ℂ) + I * y) * ((-u : ℝ) : ℂ)) by
            simpa [neg_zero] using
              (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.log a)
                (f := fun u : ℝ ↦ ((Real.exp ((1 - c) * (-u)) * (-(-u)) ^ m : ℝ) : ℂ) *
                  ψ (Real.exp (-(-u))) * Complex.exp (-((1 : ℂ) + I * y) * ((-u : ℝ) : ℂ))))]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        have hcpow : ((Real.exp u : ℝ) : ℂ) ^ ((c : ℂ) + I * y) =
            Complex.exp (((c : ℂ) + I * y) * (u : ℂ)) := by
          rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos u).ne'),
            ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, mul_comm]
        rw [Real.log_exp, hcpow]
        push_cast
        rw [neg_neg, neg_neg]
        calc ψ (Real.exp u) * (u : ℂ) ^ m * Complex.exp (((c : ℂ) + I * y) * (u : ℂ))
            = (u : ℂ) ^ m * ψ (Real.exp u) *
                (Complex.exp ((1 - (c : ℂ)) * -(u : ℂ)) *
                  Complex.exp (-((1 : ℂ) + I * y) * -(u : ℂ))) := by
              rw [← Complex.exp_add]
              have hexp : ((c : ℂ) + I * y) * (u : ℂ) =
                  (1 - (c : ℂ)) * -(u : ℂ) + -((1 : ℂ) + I * y) * -(u : ℂ) := by ring
              rw [hexp]; ring
          _ = Complex.exp ((1 - (c : ℂ)) * -(u : ℂ)) * (u : ℂ) ^ m * ψ (Real.exp u) *
                Complex.exp (-((1 : ℂ) + I * y) * -(u : ℂ)) := by ring
      simpa [hmatch2] using hslice2
    have hsplit_deriv : ∀ y : ℝ,
        iteratedDeriv m (modulatedMellinUpper M a ω φ) ((c : ℂ) + I * y) =
          iteratedDeriv m (bLineMellinSplitLeft ψ) ((c : ℂ) + I * y) +
            iteratedDeriv m (bLineMellinSplitRight a ψ) ((c : ℂ) + I * y) := by
      intro y
      have hre : ((c : ℂ) + I * y).re < b := by simp [hc]
      have hfun : modulatedMellinUpper M a ω φ = bLineMellinUpper a ψ := rfl
      rw [hfun, iteratedDeriv_bLineMellinUpper ha hm ψ hre,
        iteratedDeriv_bLineMellinSplitLeft hm ψ hre,
        iteratedDeriv_bLineMellinSplitRight ha m ψ _,
        setIntegral_Ioi_inv_log_pow_mul_cpow_eq_add ha hm ψ hre]
    have hcont : Continuous (fun y : ℝ ↦
        iteratedDeriv m (modulatedMellinUpper M a ω φ) ((c : ℂ) + I * y)) := by
      have hopen : IsOpen {z : ℂ | z.re < b} := isOpen_lt Complex.continuous_re continuous_const
      have hcd : ContDiffOn ℂ (m : ℕ∞) (modulatedMellinUpper M a ω φ) {z : ℂ | z.re < b} :=
        ((differentiableOn_bLineMellinUpper ha ψ).contDiffOn hopen).of_le le_top
      have hcont_within := hcd.continuousOn_iteratedDerivWithin le_rfl hopen.uniqueDiffOn
      have hcont_on :
          ContinuousOn (iteratedDeriv m (modulatedMellinUpper M a ω φ)) {z : ℂ | z.re < b} :=
        hcont_within.congr fun z hz ↦
          (iteratedDerivWithin_of_isOpen hopen hz).symm
      exact hcont_on.comp_continuous
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))
        fun y ↦ by simp [hc]
    refine ((h1.const_mul 2).add (h2.const_mul 2)).mono'
      (hcont.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _), hsplit_deriv y]
    have htri := norm_add_le
      (iteratedDeriv m (bLineMellinSplitLeft ψ) ((c : ℂ) + I * y))
      (iteratedDeriv m (bLineMellinSplitRight a ψ) ((c : ℂ) + I * y))
    have hsq1 : ‖iteratedDeriv m (bLineMellinSplitLeft ψ) ((c : ℂ) + I * y) +
        iteratedDeriv m (bLineMellinSplitRight a ψ) ((c : ℂ) + I * y)‖ ^ 2 ≤
        (‖iteratedDeriv m (bLineMellinSplitLeft ψ) ((c : ℂ) + I * y)‖ +
         ‖iteratedDeriv m (bLineMellinSplitRight a ψ) ((c : ℂ) + I * y)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖iteratedDeriv m (bLineMellinSplitLeft ψ) ((c : ℂ) + I * y)‖ -
      ‖iteratedDeriv m (bLineMellinSplitRight a ψ) ((c : ℂ) + I * y)‖)]

/-- **Corollary 9.2.1.7 — Continuous derivative evaluation functional on `W_b^{2N, 2}(G)`**:
`δ_{(z, ω)}^{(m)} : W_b^{2N, 2}(G) →L[ℂ] ℂ` for `a > 1`, `z ∈ ℂ_{<b}`, continuous character
`ω : M.kernel →ₜ* Circle`, and `0 ≤ m ≤ N` (covering `0 ≤ m ≤ N - 1`). -/
noncomputable def modulatedMellinEvalCLM (M : ModulatedLCAGroup G) (b : ℝ) {m N : ℕ} (hm : m ≤ N)
    {a : ℝ} (ha : 1 < a) {z : ℂ} (hz : z.re < b) (ω : M.kernel →ₜ* Circle) :
    ModulatedBLineSobolevL2 M b N →L[ℂ] ℂ :=
  (bLineMellinEvalCLM b hm ha hz).comp (modulatedCharacterSlice M b N ω)

/-- **Corollary 9.2.1.7 — Spectral-side continuous derivative evaluation functional**
`δ_{(z, ω)}^{(m)} : L²(G₁, μ₁) ⊗̂_σ HS_b^{2N, 2}(ℂ) →L[ℂ] ℂ`, transported via the isometric
Mellin equivalence `modulatedBLineMellinEquiv`. -/
noncomputable def modulatedSpectralEvalCLM (M : ModulatedLCAGroup G) (b : ℝ) {m N : ℕ} (hm : m ≤ N)
    {a : ℝ} (ha : 1 < a) {z : ℂ} (hz : z.re < b) (ω : M.kernel →ₜ* Circle) :
    ModulatedBLineSpectral M →L[ℂ] ℂ :=
  (modulatedMellinEvalCLM M b hm ha hz ω).comp
    (modulatedBLineMellinEquiv M b N).symm.toLinearIsometry.toContinuousLinearMap

/-- **Corollary 9.2.1.7 — Exact double-integral formula `(9.2.1.25)`**:
for every `φ ∈ W_b^{2N, 2}(G)` and `0 ≤ m ≤ N`,
`δ_{(z, ω)}^{(m)}(M(φ)) = ∫_{(1/a, ∞)} (∫_{G₁} ω(g) φ(τ(t) g) dμ₁(g)) (log t)^m t^z dt/t`,
which also equals `iteratedDeriv m (modulatedMellinUpper M a ω φ) z`. -/
theorem modulatedSpectralEvalCLM_apply_mellin (M : ModulatedLCAGroup G) (b : ℝ) {m N : ℕ}
    (hm : m ≤ N) {a : ℝ} (ha : 1 < a) {z : ℂ} (hz : z.re < b) (ω : M.kernel →ₜ* Circle)
    (φ : ModulatedBLineSobolevL2 M b N) :
    modulatedSpectralEvalCLM M b hm ha hz ω (modulatedBLineMellinEquiv M b N φ) =
      ∫ t in Ioi a⁻¹,
        (∫ g : M.kernel, (ω g : ℂ) * φ (M.sectionHom (posRealOfReal t) * (g : G))
          ∂M.kernelHaar) * (Real.log t : ℂ) ^ m * (t : ℂ) ^ z ∂TauCeti.multHaar ∧
    modulatedSpectralEvalCLM M b hm ha hz ω (modulatedBLineMellinEquiv M b N φ) =
      iteratedDeriv m (modulatedMellinUpper M a ω φ) z := by
  have h1 : modulatedSpectralEvalCLM M b hm ha hz ω (modulatedBLineMellinEquiv M b N φ) =
      bLineMellinEvalCLM b hm ha hz (modulatedCharacterSlice M b N ω φ) := by
    simp [modulatedSpectralEvalCLM, modulatedMellinEvalCLM]
  have h2 : bLineMellinEvalCLM b hm ha hz (modulatedCharacterSlice M b N ω φ) =
      iteratedDeriv m (modulatedMellinUpper M a ω φ) z :=
    bLineMellinEvalCLM_eq_iteratedDeriv b hm ha hz (modulatedCharacterSlice M b N ω φ)
  rw [h1, h2]
  exact ⟨iteratedDeriv_modulatedMellinUpper_eq_doubleIntegral M ha hm ω φ hz, rfl⟩

/-- **Corollary 9.2.1.7 — Uniqueness on the Hilbert tensor product**:
any continuous linear functional `L : L²(G₁, μ₁) ⊗̂_σ HS_b^{2N, 2}(ℂ) →L[ℂ] ℂ` satisfying
`(9.2.1.25)` for every `φ ∈ W_b^{2N, 2}(G)` coincides with
`modulatedSpectralEvalCLM M b hm ha hz ω`. -/
theorem eq_modulatedSpectralEvalCLM_of_forall_mellin (M : ModulatedLCAGroup G) (b : ℝ) {m N : ℕ}
    (hm : m ≤ N) {a : ℝ} (ha : 1 < a) {z : ℂ} (hz : z.re < b) (ω : M.kernel →ₜ* Circle)
    (L : ModulatedBLineSpectral M →L[ℂ] ℂ)
    (hL : ∀ φ : ModulatedBLineSobolevL2 M b N,
      L (modulatedBLineMellinEquiv M b N φ) =
        ∫ t in Ioi a⁻¹,
          (∫ g : M.kernel, (ω g : ℂ) * φ (M.sectionHom (posRealOfReal t) * (g : G))
            ∂M.kernelHaar) * (Real.log t : ℂ) ^ m * (t : ℂ) ^ z ∂TauCeti.multHaar) :
    L = modulatedSpectralEvalCLM M b hm ha hz ω := by
  ext w
  obtain ⟨φ, rfl⟩ := (modulatedBLineMellinEquiv M b N).surjective w
  rw [hL φ, (modulatedSpectralEvalCLM_apply_mellin M b hm ha hz ω φ).1]

/-- **Corollary 9.2.1.7 — Independence of the continuous homomorphic section `τ` for continuous
quasi-characters `c ∈ Ω(G)_{<b}`**:
if `c : G →ₜ* ℂˣ` is a continuous quasi-character extending `ω` on `M.kernel` with
`c (τ(t)) = t^z` for one section `τ = M.sectionHom`, then for EVERY continuous homomorphic section
`τ' : ℝ≥0ˣ →ₜ* G` of `M.modulus`, the quasi-character double integral
`∫_{(1/a, ∞)} (∫_{G₁} c(τ'(t) g) φ(τ'(t) g) dμ₁(g)) (log t)^m dt/t`
equals `modulatedSpectralEvalCLM M b hm ha hz ω (modulatedBLineMellinEquiv M b N φ)`. -/
theorem modulatedSpectralEvalCLM_eq_doubleIntegral_of_section (M : ModulatedLCAGroup G) (b : ℝ)
    {m N : ℕ} (hm : m ≤ N) {a : ℝ} (ha : 1 < a) {z : ℂ} (hz : z.re < b) (ω : M.kernel →ₜ* Circle)
    (c : G →ₜ* ℂˣ)
    (hc_ker : ∀ g : M.kernel, (c (g : G) : ℂ) = (ω g : ℂ))
    (hc_sec : ∀ t : ℝ≥0ˣ, (c (M.sectionHom t) : ℂ) = ((posRealVal t : ℝ) : ℂ) ^ z)
    (τ' : ℝ≥0ˣ →ₜ* G) (hτ' : ∀ t : ℝ≥0ˣ, M.modulus (τ' t) = t)
    (φ : ModulatedBLineSobolevL2 M b N) :
    modulatedSpectralEvalCLM M b hm ha hz ω (modulatedBLineMellinEquiv M b N φ) =
      ∫ t in Ioi a⁻¹,
        (∫ g : M.kernel, (c (τ' (posRealOfReal t) * (g : G)) : ℂ) *
            φ (τ' (posRealOfReal t) * (g : G)) ∂M.kernelHaar) *
          (Real.log t : ℂ) ^ m ∂TauCeti.multHaar := by
  rw [(modulatedSpectralEvalCLM_apply_mellin M b hm ha hz ω φ).1]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : a⁻¹ < t) ↦ ?_
  have ht0 : 0 < t := (inv_pos.mpr (zero_lt_one.trans ha)).trans ht
  let r : ℝ≥0ˣ := posRealOfReal t
  have hr : posRealVal r = t := posRealVal_posRealOfReal ht0
  let k : M.kernel := ⟨τ' r * (M.sectionHom r)⁻¹, by
    change M.modulus (τ' r * (M.sectionHom r)⁻¹) = 1
    rw [map_mul, map_inv, hτ' r, M.modulus_sectionHom r, mul_inv_cancel]⟩
  have hshift : ∀ g : M.kernel, τ' r * (g : G) = M.sectionHom r * ((k * g : M.kernel) : G) := by
    intro g
    simp only [Subgroup.coe_mul, k]
    rw [← mul_assoc, mul_left_comm (M.sectionHom r), mul_inv_cancel, mul_one]
  have hinner :
      ∫ g : M.kernel, (c (τ' r * (g : G)) : ℂ) * φ (τ' r * (g : G)) ∂M.kernelHaar =
        (∫ g : M.kernel, (ω g : ℂ) * φ (M.sectionHom r * (g : G)) ∂M.kernelHaar) *
          (t : ℂ) ^ z := by
    calc ∫ g : M.kernel, (c (τ' r * (g : G)) : ℂ) * φ (τ' r * (g : G)) ∂M.kernelHaar
        = ∫ g : M.kernel, (c (M.sectionHom r * ((k * g : M.kernel) : G)) : ℂ) *
            φ (M.sectionHom r * ((k * g : M.kernel) : G)) ∂M.kernelHaar := by
          refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
          dsimp only
          rw [hshift g]
      _ = ∫ g : M.kernel, (c (M.sectionHom r * (g : G)) : ℂ) *
            φ (M.sectionHom r * (g : G)) ∂M.kernelHaar :=
          MeasureTheory.integral_mul_left_eq_self
            (fun g : M.kernel ↦ (c (M.sectionHom r * (g : G)) : ℂ) *
              φ (M.sectionHom r * (g : G))) k
      _ = ∫ g : M.kernel, ((t : ℂ) ^ z) * ((ω g : ℂ) * φ (M.sectionHom r * (g : G)))
            ∂M.kernelHaar := by
          refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
          dsimp only
          rw [map_mul, Units.val_mul, hc_sec r, hr, hc_ker g, mul_assoc]
      _ = (t : ℂ) ^ z * ∫ g : M.kernel, (ω g : ℂ) * φ (M.sectionHom r * (g : G))
            ∂M.kernelHaar := integral_const_mul _ _
      _ = (∫ g : M.kernel, (ω g : ℂ) * φ (M.sectionHom r * (g : G)) ∂M.kernelHaar) *
            (t : ℂ) ^ z := mul_comm _ _
  rw [hinner]
  ring

end Corollaries9216And9217

/-! ### Concrete Non-Vacuity Witness on `Circle × ℝ≥0ˣ` -/

section ConcreteWitness

/-- Concrete non-vacuity witness on `Circle × ℝ≥0ˣ` (nontrivial compact kernel `Circle`,
nontrivial character `ω(z, 1) = z`): for `a = 2`, `b = 1`, `N = 1`, `m = 0`, `z = 0`, there exists
an explicit nonzero element `φ ∈ W_1^{2, 2}(Circle × ℝ≥0ˣ)` such that
`modulatedSpectralEvalCLM ... (modulatedBLineMellinEquiv ... φ) = 1 ≠ 0`, simultaneously witnessing
non-vacuity of Theorem 9.2.1.5, Corollary 9.2.1.6, and Corollary 9.2.1.7. -/
theorem exists_nonzero_eval_circleProdPosReal :
    let M := circleProdPosRealModulated
    let ω : M.kernel →ₜ* Circle :=
      { toMonoidHom :=
          { toFun := fun g ↦ g.1.1
            map_one' := rfl
            map_mul' := fun _ _ ↦ rfl }
        continuous_toFun := continuous_fst.comp continuous_subtype_val }
    ∃ φ : ModulatedBLineSobolevL2 M 1 1,
      modulatedSpectralEvalCLM M 1 (Nat.zero_le 1) (by norm_num : (1 : ℝ) < 2)
        (show (0 : ℂ).re < 1 by norm_num) ω (modulatedBLineMellinEquiv M 1 1 φ) = 1 := by
  intro M ω
  have hu_mem : MemLp (Set.indicator (Icc (1 : ℝ) (Real.exp 1)) (fun _ ↦ (1 : ℂ))) 2
      (bLineSobolevMeasure 1 1) := by
    have hmeas : AEStronglyMeasurable
        (Set.indicator (Icc (1 : ℝ) (Real.exp 1)) (fun _ ↦ (1 : ℂ)))
        (bLineSobolevMeasure 1 1) :=
      aestronglyMeasurable_const.indicator measurableSet_Icc
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    have hfin : bLineSobolevMeasure 1 1 (Icc (1 : ℝ) (Real.exp 1)) < ∞ := by
      rw [bLineSobolevMeasure_def, withDensity_apply _ measurableSet_Icc]
      have hcont : ContinuousOn (fun t : ℝ ↦ bLineSobolevWeight 1 1 t) (Icc 1 (Real.exp 1)) :=
        (continuousOn_bLineSobolevWeight 1 1).mono fun _ ht ↦ zero_lt_one.trans_le ht.1
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
      have hmeas_lt : TauCeti.multHaar (Icc (1 : ℝ) (Real.exp 1)) < ∞ := by
        rw [TauCeti.multHaar_Icc zero_lt_one (Real.one_le_exp zero_le_one)]
        exact ENNReal.ofReal_lt_top
      calc ∫⁻ t in Icc (1 : ℝ) (Real.exp 1), ENNReal.ofReal (bLineSobolevWeight 1 1 t)
            ∂TauCeti.multHaar
          ≤ ∫⁻ _ in Icc (1 : ℝ) (Real.exp 1), ENNReal.ofReal (max C 0) ∂TauCeti.multHaar := by
            refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
            exact (le_abs_self _).trans ((hC t ht).trans (le_max_left _ _))
        _ = ENNReal.ofReal (max C 0) * TauCeti.multHaar (Icc (1 : ℝ) (Real.exp 1)) :=
            setLIntegral_const _ _
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmeas_lt
    refine (integrableOn_const (C := (1 : ℝ)) (hs := hfin.ne)).integrable_indicator
      measurableSet_Icc |>.congr (ae_of_all _ fun t ↦ ?_)
    by_cases ht : t ∈ Icc (1 : ℝ) (Real.exp 1) <;> simp [ht]
  let u : BLineSobolevL2 1 1 := hu_mem.toLp _
  let φ : ModulatedBLineSobolevL2 M 1 1 :=
    (modulatedBLineTensorEquiv M 1 1).symm (HilbertTensor.tmul ℂ (kernelCharConjL2 M ω) u)
  refine ⟨φ, ?_⟩
  have hslice : modulatedCharacterSlice M 1 1 ω φ = u := by
    rw [modulatedCharacterSlice_symm_tmul]
    have hint : ∫ g : M.kernel, (ω g : ℂ) * kernelCharConjL2 M ω g ∂M.kernelHaar = 1 := by
      have hae : (fun g : M.kernel ↦ (ω g : ℂ) * kernelCharConjL2 M ω g) =ᵐ[M.kernelHaar]
          fun _ ↦ (1 : ℂ) := by
        filter_upwards [coeFn_kernelCharConjL2 M ω] with g hg
        rw [hg, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
        norm_num
      rw [integral_congr_ae hae, integral_const, Measure.real_def, measure_univ,
        ENNReal.toReal_one, one_smul]
    rw [hint, one_smul]
  have heval : modulatedSpectralEvalCLM M 1 (Nat.zero_le 1) (by norm_num : (1 : ℝ) < 2)
      (show (0 : ℂ).re < 1 by norm_num) ω (modulatedBLineMellinEquiv M 1 1 φ) =
      bLineMellinEvalCLM 1 (Nat.zero_le 1) (by norm_num : (1 : ℝ) < 2)
        (show (0 : ℂ).re < 1 by norm_num) u := by
    simp [modulatedSpectralEvalCLM, modulatedMellinEvalCLM, hslice]
  rw [heval, bLineMellinEvalCLM_apply]
  have hae_u : (fun t : ℝ ↦ (u t) * (Real.log t : ℂ) ^ 0 * (t : ℂ) ^ (0 : ℂ))
      =ᵐ[TauCeti.multHaar.restrict (Ioi (2 : ℝ)⁻¹)]
      Set.indicator (Icc (1 : ℝ) (Real.exp 1)) (fun _ ↦ (1 : ℂ)) := by
    filter_upwards [ae_restrict_of_ae (ae_bLineSobolevMeasure_iff.mp hu_mem.coeFn_toLp)] with t ht
    dsimp only [u]
    rw [ht]
    simp
  rw [integral_congr_ae hae_u, setIntegral_indicator measurableSet_Icc]
  have hinter : Ioi (2 : ℝ)⁻¹ ∩ Icc (1 : ℝ) (Real.exp 1) = Icc (1 : ℝ) (Real.exp 1) :=
    Set.inter_eq_right.mpr fun t ht ↦ lt_of_lt_of_le (by norm_num) ht.1
  rw [hinter, setIntegral_const, Measure.real_def,
    TauCeti.multHaar_Icc zero_lt_one (Real.one_le_exp zero_le_one),
    Real.log_exp, Real.log_one, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_smul]

end ConcreteWitness

end MeasureTheory
