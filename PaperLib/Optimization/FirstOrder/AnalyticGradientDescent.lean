/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.AnalyticLojasiewicz
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.Gradient

/-!
# Analytic Gradient Descent: Generic Saddle Avoidance and Second-Order Optimality

Generic strict-saddle avoidance and almost-sure second-order stationarity for constant-stepsize
gradient descent on coercive real-analytic objectives over finite-dimensional real inner product
spaces (Panageas–Piliouras; Lee–Simchowitz–Jordan–Recht), re-exporting
`PaperLib.Optimization.FirstOrder.AnalyticLojasiewicz`:

1. **Null preimage & unstable-cone `1`-Lipschitz graph**: under bijectivity of the differential on
   an open set `U`, iterated preimages of Haar-null sets remain Haar-null; at any strict-saddle
   fixed point of a `C²` map with symmetric strictly positive definite differential `A` having an
   expanding direction (`‖w‖ ^ 2 < ⟪A w, w⟫_ℝ`), the locally trapped set lies inside a `1`-Lipschitz
   graph over a hyperplane and hence has Haar measure zero.
2. **Almost-sure second-order optimality**: shrinking `μ₀ > 0` so `id - μ • hessianOperator L` is
   strictly positive definite on a bounded open neighborhood of the sublevel set, for every
   `μ ∈ (0, μ₀)` every trajectory from `Metric.ball 0 R` converges to a first-order stationary
   point and Haar-almost-every trajectory converges to a second-order stationary point.
3. **Specializations & sharpness witnesses**: concrete specializations to `EuclideanSpace ℝ (Fin n)`
   and `EuclideanSpace ℂ (Fin n)` on `Metric.ball 0 1`, the coercive strict-saddle witness
   `x ↦ ‖x‖ ^ 4 - 2 * ‖x‖ ^ 2`, and divergence of gradient descent on the non-coercive
   real-analytic objective `x ↦ Real.exp (-x)` for every `μ > 0`.

## Main declarations

- `Optimization.addHaar_iter_preimage_eq_zero_of_contDiff_of_bijective_fderiv`
- `Optimization.exists_ball_addHaar_trapped_eq_zero_of_unstable_fixedPt`
- `Optimization.exists_stepsize_ae_hessian_nonneg_gradientDescentIter_of_analytic`
- `Optimization.complexEuclideanToReal`,
  `Optimization.exists_stepsize_secondOrder_gradientDescentIter_euclidean_real`,
  `Optimization.exists_stepsize_secondOrder_gradientDescentIter_euclidean_complex`
- `Optimization.strict_saddle_at_zero_and_ae_secondOrder_quarticSaddle`,
  `Optimization.tendsto_atTop_gradientDescentIter_exp_neg`,
  `Optimization.not_converges_gradientDescentIter_exp_neg`
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Optimization

/-! ### Section 3: Generic Saddle Avoidance and Second-Order Optimality -/

section GenericSaddleAvoidance

private lemma addHaar_preimage_eq_zero_of_contDiff_of_bijective_fderiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure]
    {g : E → E} (hg : ContDiff ℝ 1 g) {U : Set E} (hU : IsOpen U)
    (hbij : ∀ y ∈ U, Function.Bijective (fderiv ℝ g y))
    {Z : Set E} (hZ : ν Z = 0) :
    ν (g ⁻¹' Z ∩ U) = 0 := by
  have hlocal : ∀ y ∈ U, ∃ V : Set E, y ∈ V ∧ IsOpen V ∧ V ⊆ U ∧ ν (g ⁻¹' Z ∩ V) = 0 := by
    intro y hy
    let L_e : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective (fderiv ℝ g y)
      (LinearMap.ker_eq_bot.2 (hbij y hy).1) (LinearMap.range_eq_top.2 (hbij y hy).2)
    have hstrict : HasStrictFDerivAt g (L_e : E →L[ℝ] E) y :=
      (hg.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero).congr_fderiv rfl
    let φ := hstrict.toOpenPartialHomeomorph g
    let V : Set E := φ.source ∩ U
    have hyV : y ∈ V := ⟨hstrict.mem_toOpenPartialHomeomorph_source, hy⟩
    have hV_open : IsOpen V := φ.open_source.inter hU
    have h_inv_diff : DifferentiableOn ℝ φ.symm (g '' V) := by
      intro z hz
      obtain ⟨w, hwV, rfl⟩ := hz
      have hw_src : w ∈ φ.source := hwV.1
      have hw_U : w ∈ U := hwV.2
      have hgw_tgt : g w ∈ φ.target := φ.map_source hw_src
      let L_w : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective (fderiv ℝ g w)
        (LinearMap.ker_eq_bot.2 (hbij w hw_U).1) (LinearMap.range_eq_top.2 (hbij w hw_U).2)
      have hfd_w : HasFDerivAt (φ : E → E) (L_w : E →L[ℝ] E) (φ.symm (g w)) := by
        have hleft : φ.symm (g w) = w := φ.left_inv hw_src
        rw [hleft]
        exact (hg.differentiable one_ne_zero w).hasFDerivAt
      have hsymm_fd : HasFDerivAt φ.symm (L_w.symm : E →L[ℝ] E) (g w) :=
        HasFDerivAt.of_local_left_inverse (φ.symm.continuousAt hgw_tgt) hfd_w
          (φ.eventually_right_inverse hgw_tgt)
      exact hsymm_fd.differentiableAt.differentiableWithinAt
    have hsub : g ⁻¹' Z ∩ V ⊆ φ.symm '' (Z ∩ (g '' V)) := by
      intro x ⟨hxZ, hxV⟩
      refine ⟨g x, ⟨hxZ, ⟨x, hxV, rfl⟩⟩, ?_⟩
      exact φ.left_inv hxV.1
    have hnull_img : ν (Z ∩ (g '' V)) = 0 := measure_mono_null inter_subset_left hZ
    have hnull_pre : ν (φ.symm '' (Z ∩ (g '' V))) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero ν
        (h_inv_diff.mono inter_subset_right) hnull_img
    exact ⟨V, hyV, hV_open, inter_subset_right, measure_mono_null hsub hnull_pre⟩
  choose V hV_mem hV_open _ hV_null using fun y : U ↦ hlocal y.1 y.2
  have hcov : U ⊆ ⋃ y : U, V y := fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hV_mem ⟨x, hx⟩⟩
  obtain ⟨T, hT_count, hTu⟩ := TopologicalSpace.isOpen_iUnion_countable V hV_open
  have : Countable T := hT_count.to_subtype
  have hcov_T : U ⊆ ⋃ y : T, V y.1 := by
    intro x hx
    have hxU : x ∈ ⋃ y : U, V y := hcov hx
    rw [← hTu] at hxU
    obtain ⟨y, hyT, hyV⟩ := mem_iUnion₂.1 hxU
    exact mem_iUnion.2 ⟨⟨y, hyT⟩, hyV⟩
  have hsub_T : g ⁻¹' Z ∩ U ⊆ ⋃ y : T, (g ⁻¹' Z ∩ V y.1) := fun x ⟨hxZ, hxU⟩ ↦ by
    obtain ⟨y, hyV⟩ := mem_iUnion.1 (hcov_T hxU)
    exact mem_iUnion.2 ⟨y, hxZ, hyV⟩
  exact measure_mono_null hsub_T (measure_iUnion_null fun y ↦ hV_null y.1)

/-- Null preimage lemma along iterates of a `C¹` map whose differential is bijective on an open
set `U`. -/
theorem addHaar_iter_preimage_eq_zero_of_contDiff_of_bijective_fderiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure]
    {g : E → E} (hg : ContDiff ℝ 1 g) {U : Set E} (hU : IsOpen U)
    (hbij : ∀ y ∈ U, Function.Bijective (fderiv ℝ g y))
    {Z : Set E} (hZ : ν Z = 0) (T : ℕ) :
    ν {x₀ : E | (∀ t < T, g^[t] x₀ ∈ U) ∧ g^[T] x₀ ∈ Z} = 0 := by
  induction T generalizing Z with
  | zero =>
    have heq : {x₀ : E | (∀ t < 0, g^[t] x₀ ∈ U) ∧ g^[0] x₀ ∈ Z} = Z := by
      ext x; simp
    simpa [heq] using hZ
  | succ T ih =>
    let Z₁ : Set E := g ⁻¹' Z ∩ U
    have hZ₁ : ν Z₁ = 0 := addHaar_preimage_eq_zero_of_contDiff_of_bijective_fderiv ν hg hU hbij hZ
    have hsub : {x₀ : E | (∀ t < T + 1, g^[t] x₀ ∈ U) ∧ g^[T + 1] x₀ ∈ Z} ⊆
        {x₀ : E | (∀ t < T, g^[t] x₀ ∈ U) ∧ g^[T] x₀ ∈ Z₁} := by
      intro x₀ ⟨hU_lt, hgT1⟩
      refine ⟨fun t ht ↦ hU_lt t (Nat.lt_succ_of_lt ht), ?_⟩
      refine ⟨?_, hU_lt T (Nat.lt_succ_self T)⟩
      simpa [Z₁, Function.iterate_succ_apply'] using hgT1
    exact measure_mono_null hsub (ih hZ₁)

private lemma addHaar_continuous_graph_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure]
    (K : Submodule ℝ E) (hK1 : Module.finrank ℝ K = 1)
    {φ : ↥Kᗮ → ↥K} (hφ_cont : Continuous φ) :
    ν {x : E | K.orthogonalProjectionOnto x = φ (Kᗮ.orthogonalProjectionOnto x)} = 0 := by
  let S : Set E := {x : E | K.orthogonalProjectionOnto x = φ (Kᗮ.orthogonalProjectionOnto x)}
  have hS_vol : (volume : Measure E) S = 0 := by
    let iso : E ≃ₗᵢ[ℝ] WithLp 2 (↥K × ↥Kᗮ) := K.orthogonalDecomposition
    let e_lp : WithLp 2 (↥K × ↥Kᗮ) ≃ᵐ ↥K × ↥Kᗮ := (MeasurableEquiv.toLp 2 (↥K × ↥Kᗮ)).symm
    let e_swap : ↥K × ↥Kᗮ ≃ᵐ ↥Kᗮ × ↥K := MeasurableEquiv.prodComm
    let Ψ : E ≃ᵐ ↥Kᗮ × ↥K := iso.toMeasurableEquiv.trans (e_lp.trans e_swap)
    have hmp : MeasurePreserving Ψ volume (volume.prod volume) := by
      have h1 : MeasurePreserving iso.toMeasurableEquiv volume volume := iso.measurePreserving
      have h2 : MeasurePreserving e_lp volume (volume.prod volume) :=
        WithLp.volume_preserving_ofLp (↥K) (↥Kᗮ)
      have h3 : MeasurePreserving e_swap (volume.prod volume) (volume.prod volume) :=
        Measure.measurePreserving_swap
      exact (h3.comp h2).comp h1
    let T : Set (↥Kᗮ × ↥K) := {p : ↥Kᗮ × ↥K | p.2 = φ p.1}
    have hT_meas : MeasurableSet T :=
      (isClosed_eq continuous_snd (hφ_cont.comp continuous_fst)).measurableSet
    have hS_eq : S = Ψ ⁻¹' T := by
      ext x
      change K.orthogonalProjectionOnto x = φ (Kᗮ.orthogonalProjectionOnto x) ↔
        (e_swap (e_lp (iso x))).2 = φ (e_swap (e_lp (iso x))).1
      rw [show iso x = WithLp.toLp 2 (K.orthogonalProjectionOnto x, Kᗮ.orthogonalProjectionOnto x)
        from K.orthogonalDecomposition_apply x]
      rfl
    have hK_ns : NullSingletonClass (volume : Measure ↥K) := by
      have hnt : Nontrivial ↥K :=
        Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ ↥K)
      infer_instance
    have hT_null : (volume.prod volume : Measure (↥Kᗮ × ↥K)) T = 0 := by
      rw [Measure.measure_prod_null hT_meas]
      refine Eventually.of_forall fun y ↦ ?_
      change volume (Prod.mk y ⁻¹' T) = 0
      have hpre : Prod.mk y ⁻¹' T = {φ y} := by ext z; simp [T]
      rw [hpre, measure_singleton]
    have hpre_meas : (volume : Measure E) (Ψ ⁻¹' T) = (volume.prod volume) T :=
      hmp.measure_preimage hT_meas.nullMeasurableSet
    rw [hS_eq, hpre_meas, hT_null]
  have hac : ν ≪ (volume : Measure E) :=
    Measure.absolutelyContinuous_isAddHaarMeasure ν volume
  exact hac hS_vol

/-- **Unstable-cone Lipschitz graph lemma**: at a point `x_star ∈ U` of a `C²` map `g`
whose derivative `A = fderiv ℝ g x_star` is symmetric, strictly positive definite, and has an
expanding direction `w` (`‖w‖ ^ 2 < ⟪A w, w⟫_ℝ`), there exists a ball `Metric.ball x_star r ⊆ U`
whose trapped set `{y ∈ ball x_star r | ∀ t, g^[t] y ∈ ball x_star r}` has Haar measure zero. -/
theorem exists_ball_addHaar_trapped_eq_zero_of_unstable_fixedPt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure]
    {g : E → E} (hg : ContDiff ℝ 2 g) {U : Set E} (hU : IsOpen U)
    {x_star : E} (hxU : x_star ∈ U)
    (hsym : (fderiv ℝ g x_star : E →ₗ[ℝ] E).IsSymmetric)
    (hpos : ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ g x_star v, v⟫_ℝ)
    {w : E} (hw : ‖w‖ ^ 2 < ⟪fderiv ℝ g x_star w, w⟫_ℝ) :
    ∃ r > 0, Metric.ball x_star r ⊆ U ∧
      ν {y ∈ Metric.ball x_star r | ∀ t : ℕ, g^[t] y ∈ Metric.ball x_star r} = 0 := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  have hnt : Nontrivial E := ⟨⟨w, 0, hw_ne⟩⟩
  set d : ℕ := Module.finrank ℝ E
  have hd : Module.finrank ℝ E = d := rfl
  let A : E →L[ℝ] E := fderiv ℝ g x_star
  let ev : Fin d → ℝ := hsym.eigenvalues hd
  let b : OrthonormalBasis (Fin d) ℝ E := hsym.eigenvectorBasis hd
  have hSu_ne : (Finset.univ.filter fun i : Fin d ↦ 1 < ev i).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hev_le : ∀ i : Fin d, ev i ≤ 1 := fun i ↦ by
      by_contra hgt
      push Not at hgt
      have hmem : i ∈ Finset.univ.filter fun j : Fin d ↦ 1 < ev j :=
        Finset.mem_filter.2 ⟨Finset.mem_univ i, hgt⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty i hmem
    have hquad : ⟪A w, w⟫_ℝ = ∑ i : Fin d, ev i * (b.repr w i) ^ 2 := by
      rw [← b.repr.inner_map_map, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have happ := hsym.eigenvectorBasis_apply_self_apply hd w i
      change b.repr (A w) i = ev i * b.repr w i at happ
      rw [RCLike.inner_apply, conj_trivial, happ]; ring
    have hnorm : ‖w‖ ^ 2 = ∑ i : Fin d, (b.repr w i) ^ 2 := by
      rw [← b.repr.norm_map w, PiLp.norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]
    have hle : ⟪A w, w⟫_ℝ ≤ ‖w‖ ^ 2 := by
      rw [hquad, hnorm]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_of_le_one_left (sq_nonneg _) (hev_le i)
    exact hw.not_ge hle
  let Su : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ 1 < ev i
  let γ : ℝ := Su.inf' hSu_ne ev
  have hγ_gt1 : 1 < γ := (Finset.lt_inf'_iff hSu_ne).2 fun i hi ↦ (Finset.mem_filter.1 hi).2
  have hev_pos : ∀ i : Fin d, 0 < ev i := fun i ↦ by
    have hbi_ne : b i ≠ 0 := b.orthonormal.ne_zero i
    have hinner_pos : 0 < ⟪A (b i), b i⟫_ℝ := hpos (b i) hbi_ne
    have h_eig := hsym.apply_eigenvectorBasis hd i
    change A (b i) = ev i • b i at h_eig
    have hnorm_bi : ‖b i‖ = 1 := b.orthonormal.1 i
    have hself : ⟪b i, b i⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hnorm_bi, one_pow]
    rw [h_eig, real_inner_smul_left, hself, mul_one] at hinner_pos
    exact hinner_pos
  let maskU : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ if 1 < ev i then z i else 0
        map_add' := fun z₁ z₂ ↦ by
          ext i; dsimp only; by_cases hi : 1 < ev i <;> simp [hi]
        map_smul' := fun c z ↦ by
          ext i; dsimp only; by_cases hi : 1 < ev i <;> simp [hi] }
  let maskCS : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ if ev i ≤ 1 then z i else 0
        map_add' := fun z₁ z₂ ↦ by
          ext i; dsimp only; by_cases hi : ev i ≤ 1 <;> simp [hi]
        map_smul' := fun c z ↦ by
          ext i; dsimp only; by_cases hi : ev i ≤ 1 <;> simp [hi] }
  let Pu : E →L[ℝ] EuclideanSpace ℝ (Fin d) := maskU.comp b.repr.toContinuousLinearMap
  let Pcs : E →L[ℝ] EuclideanSpace ℝ (Fin d) := maskCS.comp b.repr.toContinuousLinearMap
  have hPu_apply : ∀ u i, Pu u i = if 1 < ev i then b.repr u i else 0 := fun _ _ ↦ rfl
  have hPcs_apply : ∀ u i, Pcs u i = if ev i ≤ 1 then b.repr u i else 0 := fun _ _ ↦ rfl
  have hnorm_split : ∀ u : E, ‖u‖ ^ 2 = ‖Pu u‖ ^ 2 + ‖Pcs u‖ ^ 2 := by
    intro u
    rw [← b.repr.norm_map u, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hPu_apply, hPcs_apply]
    by_cases hlt : 1 < ev i
    · have hnot : ¬ ev i ≤ 1 := not_le.2 hlt
      simp [hlt, hnot]
    · have hle : ev i ≤ 1 := not_lt.1 hlt
      simp [hlt, hle]
  have hPu_A : ∀ u : E, γ * ‖Pu u‖ ≤ ‖Pu (A u)‖ := by
    intro u
    have hsq : (γ * ‖Pu u‖) ^ 2 ≤ ‖Pu (A u)‖ ^ 2 := by
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hPu_apply, hPu_apply]
      by_cases hi : 1 < ev i
      · simp only [hi, ↓reduceIte, Real.norm_eq_abs, sq_abs]
        have happ := hsym.eigenvectorBasis_apply_self_apply hd u i
        change b.repr (A u) i = ev i * b.repr u i at happ
        have hγ_le : γ ≤ ev i := Finset.inf'_le ev (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
        have hγ_sq : γ ^ 2 ≤ (ev i) ^ 2 :=
          (sq_le_sq₀ (by linarith) (by linarith)).2 hγ_le
        rw [happ, mul_pow]
        exact mul_le_mul_of_nonneg_right hγ_sq (sq_nonneg _)
      · simp [hi]
    nlinarith [norm_nonneg (Pu (A u)), norm_nonneg (Pu u)]
  have hPcs_A : ∀ u : E, ‖Pcs (A u)‖ ≤ ‖Pcs u‖ := by
    intro u
    have hsq : ‖Pcs (A u)‖ ^ 2 ≤ ‖Pcs u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hPcs_apply, hPcs_apply]
      by_cases hi : ev i ≤ 1
      · simp only [hi, ↓reduceIte, Real.norm_eq_abs, sq_abs]
        have happ := hsym.eigenvectorBasis_apply_self_apply hd u i
        change b.repr (A u) i = ev i * b.repr u i at happ
        have hpos_i : 0 < ev i := hev_pos i
        have hev_sq : (ev i) ^ 2 ≤ 1 := by nlinarith
        rw [happ, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) hev_sq
      · simp [hi]
    nlinarith [norm_nonneg (Pcs (A u)), norm_nonneg (Pcs u)]
  have hPu_le_norm : ∀ u : E, ‖Pu u‖ ≤ ‖u‖ := fun u ↦ by
    have h1 := hnorm_split u
    nlinarith [sq_nonneg (‖Pu u‖), sq_nonneg (‖Pcs u‖), norm_nonneg (Pu u), norm_nonneg u]
  have hPcs_le_norm : ∀ u : E, ‖Pcs u‖ ≤ ‖u‖ := fun u ↦ by
    have h1 := hnorm_split u
    nlinarith [sq_nonneg (‖Pu u‖), sq_nonneg (‖Pcs u‖), norm_nonneg (Pcs u), norm_nonneg u]
  let ε : ℝ := (γ - 1) / 4
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  let R : E → E := fun x ↦ g x - x_star - A (x - x_star)
  have hR_c1 : ContDiff ℝ 1 R :=
    ((hg.of_le (by norm_num)).sub contDiff_const).sub
      (A.contDiff.comp (contDiff_id.sub contDiff_const))
  have hR_fderiv_zero : fderiv ℝ R x_star = 0 := by
    have hfd_g : HasFDerivAt g A x_star := (hg.differentiable (by norm_num) x_star).hasFDerivAt
    have hfd_A : HasFDerivAt (fun x ↦ A (x - x_star)) A x_star := by
      have hid_sub : HasFDerivAt (fun x : E ↦ x - x_star) (ContinuousLinearMap.id ℝ E) x_star :=
        (hasFDerivAt_id x_star).sub_const x_star
      exact A.hasFDerivAt.comp x_star hid_sub
    exact ((hfd_g.sub_const x_star).sub hfd_A).fderiv.trans (by simp)
  have hR_cont : Continuous (fderiv ℝ R) := hR_c1.continuous_fderiv one_ne_zero
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hU x_star hxU
  obtain ⟨r₂, hr₂_pos, hr₂_bound⟩ := Metric.mem_nhds_iff.mp
    ((hR_cont.tendsto x_star).eventually (Metric.ball_mem_nhds (fderiv ℝ R x_star) hε_pos))
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  have hr_sub_U : Metric.ball x_star r ⊆ U :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁_sub
  have hR_lip : ∀ x ∈ Metric.ball x_star r, ∀ y ∈ Metric.ball x_star r,
      ‖R x - R y‖ ≤ ε * ‖x - y‖ := by
    intro x hx y hy
    refine Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hR_c1.differentiable one_ne_zero z) (fun z hz ↦ ?_)
      (convex_ball x_star r) hy hx
    have hz₂ : z ∈ Metric.ball x_star r₂ := Metric.ball_subset_ball (min_le_right _ _) hz
    have hdist : dist (fderiv ℝ R z) (fderiv ℝ R x_star) < ε := hr₂_bound hz₂
    rw [dist_eq_norm, hR_fderiv_zero, sub_zero] at hdist
    exact hdist.le
  let W : Set E := {y ∈ Metric.ball x_star r | ∀ t : ℕ, g^[t] y ∈ Metric.ball x_star r}
  have hW_cone : ∀ x ∈ W, ∀ y ∈ W, ‖Pu (x - y)‖ ≤ ‖Pcs (x - y)‖ := by
    intro x hx y hy
    by_contra hgt
    push Not at hgt
    have hstep_cone : ∀ t : ℕ, ‖Pcs (g^[t] x - g^[t] y)‖ < ‖Pu (g^[t] x - g^[t] y)‖ ∧
        ((γ + 1) / 2) ^ t * ‖Pu (x - y)‖ ≤ ‖Pu (g^[t] x - g^[t] y)‖ := by
      intro t
      induction t with
      | zero => simpa using hgt
      | succ t ih =>
        let xt := g^[t] x
        let yt := g^[t] y
        have hxt_ball : xt ∈ Metric.ball x_star r := hx.2 t
        have hyt_ball : yt ∈ Metric.ball x_star r := hy.2 t
        have hdiff_eq : g xt - g yt = A (xt - yt) + (R xt - R yt) := by
          simp only [R, map_sub]
          abel
        have hnorm_le : ‖xt - yt‖ ≤ 2 * ‖Pu (xt - yt)‖ := by
          have hsq : ‖xt - yt‖ ^ 2 = ‖Pu (xt - yt)‖ ^ 2 + ‖Pcs (xt - yt)‖ ^ 2 :=
            hnorm_split (xt - yt)
          have hle_sq : ‖xt - yt‖ ^ 2 ≤ (2 * ‖Pu (xt - yt)‖) ^ 2 := by
            nlinarith [ih.1, norm_nonneg (Pcs (xt - yt)), norm_nonneg (Pu (xt - yt))]
          nlinarith [norm_nonneg (xt - yt), norm_nonneg (Pu (xt - yt))]
        have hR_bd : ‖R xt - R yt‖ ≤ ((γ - 1) / 2) * ‖Pu (xt - yt)‖ := by
          calc ‖R xt - R yt‖ ≤ ε * ‖xt - yt‖ := hR_lip xt hxt_ball yt hyt_ball
            _ ≤ ε * (2 * ‖Pu (xt - yt)‖) := mul_le_mul_of_nonneg_left hnorm_le hε_pos.le
            _ = ((γ - 1) / 2) * ‖Pu (xt - yt)‖ := by dsimp [ε]; ring
        have hPu_next : ((γ + 1) / 2) * ‖Pu (xt - yt)‖ ≤ ‖Pu (g xt - g yt)‖ := by
          rw [hdiff_eq, map_add]
          have htri := norm_sub_le_norm_add (Pu (A (xt - yt))) (Pu (R xt - R yt))
          have hrev : ‖Pu (A (xt - yt))‖ - ‖Pu (R xt - R yt)‖ ≤
              ‖Pu (A (xt - yt)) + Pu (R xt - R yt)‖ := by linarith
          have hR_u : ‖Pu (R xt - R yt)‖ ≤ ((γ - 1) / 2) * ‖Pu (xt - yt)‖ :=
            (hPu_le_norm _).trans hR_bd
          linarith [hPu_A (xt - yt)]
        have hstrict : ‖Pcs (g xt - g yt)‖ < ‖Pu (g xt - g yt)‖ := by
          have hcs_strict : ‖Pcs (A (xt - yt))‖ < ‖Pu (xt - yt)‖ :=
            (hPcs_A (xt - yt)).trans_lt ih.1
          have hPcs_lt : ‖Pcs (g xt - g yt)‖ < ((γ + 1) / 2) * ‖Pu (xt - yt)‖ := by
            rw [hdiff_eq, map_add]
            have htri := norm_add_le (Pcs (A (xt - yt))) (Pcs (R xt - R yt))
            have hR_cs : ‖Pcs (R xt - R yt)‖ ≤ ((γ - 1) / 2) * ‖Pu (xt - yt)‖ :=
              (hPcs_le_norm _).trans hR_bd
            linarith
          exact hPcs_lt.trans_le hPu_next
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        refine ⟨hstrict, ?_⟩
        calc ((γ + 1) / 2) ^ (t + 1) * ‖Pu (x - y)‖
            = ((γ + 1) / 2) * (((γ + 1) / 2) ^ t * ‖Pu (x - y)‖) := by ring
          _ ≤ ((γ + 1) / 2) * ‖Pu (xt - yt)‖ :=
              mul_le_mul_of_nonneg_left ih.2 (by linarith)
          _ ≤ ‖Pu (g xt - g yt)‖ := hPu_next
    have hPu_xy_pos : 0 < ‖Pu (x - y)‖ := (norm_nonneg _).trans_lt hgt
    have hgrowth : Tendsto (fun t : ℕ ↦ ((γ + 1) / 2) ^ t * ‖Pu (x - y)‖) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by linarith)).atTop_mul_const hPu_xy_pos
    obtain ⟨T, hT⟩ := (hgrowth.eventually (eventually_gt_atTop (2 * r))).exists
    have hxT := hx.2 T
    have hyT := hy.2 T
    have hdist_xyT : ‖g^[T] x - g^[T] y‖ < 2 * r := by
      calc ‖g^[T] x - g^[T] y‖
          ≤ ‖g^[T] x - x_star‖ + ‖x_star - g^[T] y‖ := norm_sub_le_norm_sub_add_norm_sub ..
        _ < r + r := by
            rw [norm_sub_rev x_star]
            exact add_lt_add (by simpa [Metric.mem_ball, dist_eq_norm] using hxT)
              (by simpa [Metric.mem_ball, dist_eq_norm] using hyT)
        _ = 2 * r := by ring
    have hlow := (hstep_cone T).2.trans (hPu_le_norm _)
    linarith
  obtain ⟨i₀, hi₀⟩ := hSu_ne
  let e : E := b i₀
  let K : Submodule ℝ E := ℝ ∙ e
  have hK1 : Module.finrank ℝ K = 1 := finrank_span_singleton (b.orthonormal.ne_zero i₀)
  have he_norm : ‖e‖ = 1 := b.orthonormal.1 i₀
  let P_K : E →L[ℝ] ↥K := K.orthogonalProjectionOnto
  let P_Korth : E →L[ℝ] ↥Kᗮ := Kᗮ.orthogonalProjectionOnto
  have h_PK_apply : ∀ u : E, (P_K u : E) = ⟪e, u⟫_ℝ • e := fun u ↦ by
    change K.starProjection u = ⟪e, u⟫_ℝ • e
    exact Submodule.starProjection_unit_singleton ℝ he_norm u
  have h_PK_norm : ∀ u : E, ‖P_K u‖ = |⟪u, e⟫_ℝ| := fun u ↦ by
    rw [← Submodule.norm_coe, h_PK_apply, norm_smul, he_norm, mul_one, Real.norm_eq_abs,
      real_inner_comm]
  have h_lip_K : ∀ x ∈ W, ∀ y ∈ W, ‖P_K x - P_K y‖ ≤ ‖P_Korth x - P_Korth y‖ := by
    intro x hx y hy
    rw [← map_sub, ← map_sub, h_PK_norm]
    have h_inner_eq : ⟪x - y, e⟫_ℝ = b.repr (x - y) i₀ := by
      rw [b.repr_apply_apply]; exact real_inner_comm _ _
    have hPu_coord_le : (b.repr (x - y) i₀) ^ 2 ≤ ‖Pu (x - y)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have h1lt : 1 < ev i₀ := (Finset.mem_filter.1 hi₀).2
      have hterm : (b.repr (x - y) i₀) ^ 2 = ‖Pu (x - y) i₀‖ ^ 2 := by
        rw [hPu_apply, ite_eq_left h1lt, Real.norm_eq_abs, sq_abs]
      rw [hterm]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖Pu (x - y) j‖) (Finset.mem_univ i₀)
    have h_le_Pu : |⟪x - y, e⟫_ℝ| ≤ ‖Pu (x - y)‖ := by
      rw [h_inner_eq, ← Real.sqrt_sq (abs_nonneg _), sq_abs,
        ← Real.sqrt_sq (norm_nonneg (Pu (x - y)))]
      exact Real.sqrt_le_sqrt hPu_coord_le
    have h_Pcs_le : ‖Pcs (x - y)‖ ≤ ‖P_Korth (x - y)‖ := by
      have hsq1 : ‖Pcs (x - y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 - (b.repr (x - y) i₀) ^ 2 := by
        linarith [hnorm_split (x - y), hPu_coord_le]
      have hsq2 : ‖x - y‖ ^ 2 = ‖P_K (x - y)‖ ^ 2 + ‖P_Korth (x - y)‖ ^ 2 :=
        Submodule.norm_sq_eq_add_norm_sq_projection (x - y) K
      have hsq3 : ‖P_K (x - y)‖ ^ 2 = (b.repr (x - y) i₀) ^ 2 := by
        rw [h_PK_norm, h_inner_eq, sq_abs]
      nlinarith [norm_nonneg (Pcs (x - y)), norm_nonneg (P_Korth (x - y))]
    exact (h_le_Pu.trans (hW_cone x hx y hy)).trans h_Pcs_le
  let toCoord : ↥K ≃ₗᵢ[ℝ] ℝ :=
    { toFun := fun v ↦ ⟪(v : E), e⟫_ℝ
      invFun := fun t ↦
        ⟨t • e, Submodule.smul_mem K t (Submodule.subset_span (Set.mem_singleton e))⟩
      map_add' := fun u v ↦ by simp [inner_add_left]
      map_smul' := fun c u ↦ by simp [inner_smul_left]
      left_inv := fun v ↦ Subtype.ext <| by
        have hv_eq : P_K (v : E) = v := K.orthogonalProjectionOnto_mem_subspace_eq_self v
        have hcoe : (P_K (v : E) : E) = ⟪e, (v : E)⟫_ℝ • e := h_PK_apply (v : E)
        rw [hv_eq] at hcoe
        simpa [real_inner_comm] using hcoe.symm
      right_inv := fun t ↦ by
        simp [inner_smul_left, he_norm]
      norm_map' := fun v ↦ by
        have hv_eq : P_K (v : E) = v := K.orthogonalProjectionOnto_mem_subspace_eq_self v
        have hn := h_PK_norm (v : E)
        rw [hv_eq] at hn
        simpa [Real.norm_eq_abs] using hn.symm }
  let g_dom : ↥Kᗮ → ℝ := by
    classical
    exact fun z ↦ if h : ∃ y ∈ W, P_Korth y = z then toCoord (P_K h.choose) else 0
  have hg_dom_eq : ∀ y ∈ W, g_dom (P_Korth y) = toCoord (P_K y) := by
    classical
    intro y hy
    have hex : ∃ y' ∈ W, P_Korth y' = P_Korth y := ⟨y, hy, rfl⟩
    change (if h : ∃ y' ∈ W, P_Korth y' = P_Korth y then toCoord (P_K h.choose) else 0) = _
    rw [dite_eq_left hex]
    have h0 : ‖P_Korth hex.choose - P_Korth y‖ = 0 := by
      rw [hex.choose_spec.2, sub_self, norm_zero]
    have hle := (h_lip_K hex.choose hex.choose_spec.1 y hy).trans_eq h0
    have heq_PK : P_K hex.choose = P_K y := sub_eq_zero.1 (norm_le_zero_iff.1 hle)
    rw [heq_PK]
  have hg_lip : LipschitzOnWith 1 g_dom (P_Korth '' W) := by
    refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
    obtain ⟨y₁, hy₁, rfl⟩ := hz₁
    obtain ⟨y₂, hy₂, rfl⟩ := hz₂
    rw [hg_dom_eq y₁ hy₁, hg_dom_eq y₂ hy₂, NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      ← map_sub, toCoord.norm_map]
    exact h_lip_K y₁ hy₁ y₂ hy₂
  obtain ⟨ψ_real, hψ_lip, hψ_eq⟩ := hg_lip.extend_real
  let φ : ↥Kᗮ → ↥K := fun z ↦ toCoord.symm (ψ_real z)
  have hφ_cont : Continuous φ := toCoord.symm.continuous.comp hψ_lip.continuous
  have hW_sub_graph :
      W ⊆ {x : E | P_K x = φ (P_Korth x)} := by
    intro y hy
    have h_eq1 : ψ_real (P_Korth y) = g_dom (P_Korth y) := (hψ_eq ⟨y, hy, rfl⟩).symm
    rw [hg_dom_eq y hy] at h_eq1
    change P_K y = toCoord.symm (ψ_real (P_Korth y))
    rw [h_eq1, toCoord.symm_apply_apply]
  refine ⟨r, hr_pos, hr_sub_U, ?_⟩
  exact measure_mono_null hW_sub_graph (addHaar_continuous_graph_eq_zero ν K hK1 hφ_cont)

/-- **Panageas–Piliouras / Lee–Simchowitz–Jordan–Recht Almost-Sure Second-Order Optimality.**
If `E` is a finite-dimensional real inner product space and `L : E → ℝ` is real-analytic everywhere
and coercive (`Tendsto L (cocompact E) atTop`), then for every `R > 0`, there exists `μ₀ > 0`
such that for every stepsize `μ ∈ Set.Ioo 0 μ₀`:
1. for every `x₀ ∈ Metric.ball 0 R`, `gradientDescentIter L μ x₀` converges with summable step
   lengths to a critical point (`gradient L (lim x_t) = 0`), and
2. for every additive Haar measure `ν` on `E`, the set of initializations `x₀ ∈ Metric.ball 0 R`
   whose limit fails `∀ v : E, 0 ≤ ⟪TauCeti.hessianOperator L (lim x_t) v, v⟫_ℝ` has `ν`-measure
   zero. -/
theorem exists_stepsize_ae_hessian_nonneg_gradientDescentIter_of_analytic
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {L : E → ℝ} (hL : ∀ x : E, AnalyticAt ℝ L x)
    (hcoerc : Tendsto L (cocompact E) atTop) {R : ℝ} (hR : 0 < R) :
    ∃ μ₀ > 0, ∀ μ ∈ Set.Ioo 0 μ₀,
      (∀ x₀ ∈ Metric.ball (0 : E) R,
        (∃ x_star : E, Tendsto (gradientDescentIter L μ x₀) atTop (𝓝 x_star)) ∧
        Summable (fun t ↦
          ‖gradientDescentIter L μ x₀ (t + 1) - gradientDescentIter L μ x₀ t‖) ∧
        gradient L (limUnder atTop (gradientDescentIter L μ x₀)) = 0) ∧
      ∀ (ν : Measure E) [ν.IsAddHaarMeasure],
        ν {x₀ ∈ Metric.ball (0 : E) R |
          ¬ ∀ v : E, 0 ≤ ⟪TauCeti.hessianOperator L
            (limUnder atTop (gradientDescentIter L μ x₀)) v, v⟫_ℝ} = 0 := by
  obtain ⟨M, R_K, G, B_H, hK_comp, hball_K, _, hK_sub, _, _, hG, hBH_bound, hlip⟩ :=
    exists_sublevel_compact_and_bounds hL hcoerc hR
  have hL_smooth : ContDiff ℝ (⊤ : ℕ∞) L :=
    contDiff_iff_contDiffAt.2 fun x ↦ (hL x).contDiffAt
  have hL_diff : Differentiable ℝ L := hL_smooth.differentiable (by simp)
  have hgrad_c2 : ContDiff ℝ 2 (gradient L) :=
    hL_smooth.gradient_right (m := 2) (by norm_num)
  have hgrad_cont : Continuous (gradient L) := hgrad_c2.continuous
  let μ₀ : ℝ := min (G + 1)⁻¹ (B_H + 1)⁻¹
  have hμ₀_pos : 0 < μ₀ := lt_min (inv_pos.2 (by positivity)) (inv_pos.2 (by positivity))
  refine ⟨μ₀, hμ₀_pos, fun μ hμ ↦ ?_⟩
  have hμG : μ * G < 1 := by
    have hlt : μ < (G + 1)⁻¹ := hμ.2.trans_le (min_le_left _ _)
    have hmul : μ * (G + 1) < 1 := by
      calc μ * (G + 1) < (G + 1)⁻¹ * (G + 1) := mul_lt_mul_of_pos_right hlt (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    nlinarith [hμ.1]
  have hμBH : μ * B_H < 1 := by
    have hlt : μ < (B_H + 1)⁻¹ := hμ.2.trans_le (min_le_right _ _)
    have hmul : μ * (B_H + 1) < 1 := by
      calc μ * (B_H + 1) < (B_H + 1)⁻¹ * (B_H + 1) := mul_lt_mul_of_pos_right hlt (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    nlinarith [hμ.1]
  have hconv : ∀ x₀ ∈ Metric.ball (0 : E) R,
      (∃ x_star : E, Tendsto (gradientDescentIter L μ x₀) atTop (𝓝 x_star)) ∧
      Summable (fun t ↦
        ‖gradientDescentIter L μ x₀ (t + 1) - gradientDescentIter L μ x₀ t‖) ∧
      gradient L (limUnder atTop (gradientDescentIter L μ x₀)) = 0 := by
    intro x₀ hx₀
    have hx_inv : ∀ t : ℕ, gradientDescentIter L μ x₀ t ∈ {x : E | L x ≤ M} := by
      intro t
      induction t with
      | zero => exact hball_K hx₀
      | succ t ih =>
        rw [gradientDescentIter_succ]
        exact (smooth_step_sublevel_descent hL_diff hgrad_cont hK_sub hG hlip hμ.1 hμG hμBH ih).2
    have hx_desc : ∀ t : ℕ,
        L (gradientDescentIter L μ x₀ (t + 1)) ≤
          L (gradientDescentIter L μ x₀ t) -
            (μ / 2) * ‖gradient L (gradientDescentIter L μ x₀ t)‖ ^ 2 := fun t ↦ by
      rw [gradientDescentIter_succ]
      exact (smooth_step_sublevel_descent hL_diff hgrad_cont hK_sub hG hlip hμ.1 hμG hμBH
        (hx_inv t)).1
    exact converges_of_sublevel_descent_and_analytic hL hK_comp hμ.1 hx_inv hx_desc
  refine ⟨hconv, fun ν _ ↦ ?_⟩
  let g : E → E := fun x ↦ x - μ • gradient L x
  have hg_c2 : ContDiff ℝ 2 g := contDiff_id.sub (contDiff_const.smul hgrad_c2)
  have hg_fderiv : ∀ x : E, fderiv ℝ g x =
      ContinuousLinearMap.id ℝ E - μ • TauCeti.hessianOperator L x := fun x ↦ by
    have h1 : HasFDerivAt (fun y : E ↦ y) (ContinuousLinearMap.id ℝ E) x := hasFDerivAt_id x
    have h2 : HasFDerivAt (fun y : E ↦ μ • gradient L y)
        (μ • TauCeti.hessianOperator L x) x := by
      rw [← TauCeti.fderiv_gradient]
      exact ((hgrad_c2.differentiable (by norm_num) x).hasFDerivAt).const_smul μ
    exact (h1.sub h2).fderiv
  let U : Set E := Metric.ball (0 : E) (R_K + 1)
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hK_sub_U : {x : E | L x ≤ M} ⊆ U := fun x hx ↦ by
    have hx' := hK_sub hx
    rw [Metric.mem_closedBall] at hx'
    rw [Metric.mem_ball]
    linarith
  have hpos_on_U : ∀ y ∈ U, ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ g y v, v⟫_ℝ := by
    intro y hy v hv_ne
    rw [hg_fderiv y, sub_apply, ContinuousLinearMap.id_apply,
      smul_apply, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    have hH_le : ‖TauCeti.hessianOperator L y‖ ≤ B_H :=
      hBH_bound y (Metric.ball_subset_closedBall hy)
    have hinner_le : ⟪TauCeti.hessianOperator L y v, v⟫_ℝ ≤ B_H * ‖v‖ ^ 2 := by
      calc ⟪TauCeti.hessianOperator L y v, v⟫_ℝ
          ≤ ‖TauCeti.hessianOperator L y v‖ * ‖v‖ := real_inner_le_norm _ _
        _ ≤ (‖TauCeti.hessianOperator L y‖ * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (B_H * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH_le (norm_nonneg _))
              (norm_nonneg _)
        _ = B_H * ‖v‖ ^ 2 := by ring
    have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv_ne)
    nlinarith [mul_le_mul_of_nonneg_left hinner_le hμ.1.le]
  have hbij_on_U : ∀ y ∈ U, Function.Bijective (fderiv ℝ g y) := by
    intro y hy
    have hinj : Function.Injective (fderiv ℝ g y) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra hv_ne
      have hpos := hpos_on_U y hy v hv_ne
      rw [hv, inner_zero_left] at hpos
      exact lt_irrefl 0 hpos
    exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  let BadCrit : Set E := {x_star ∈ {x : E | L x ≤ M} |
    gradient L x_star = 0 ∧ ∃ w : E, ⟪TauCeti.hessianOperator L x_star w, w⟫_ℝ < 0}
  have hBall_for : ∀ x_star : BadCrit, ∃ r > 0, Metric.ball x_star.1 r ⊆ U ∧
      ν {y ∈ Metric.ball x_star.1 r | ∀ t : ℕ, g^[t] y ∈ Metric.ball x_star.1 r} = 0 := by
    rintro ⟨x_star, hxK, _, w, hw⟩
    have hxU : x_star ∈ U := hK_sub_U hxK
    have hsym : (fderiv ℝ g x_star : E →ₗ[ℝ] E).IsSymmetric := by
      rw [hg_fderiv x_star]
      have hH_sym : (TauCeti.hessianOperator L x_star : E →ₗ[ℝ] E).IsSymmetric :=
        PaperLib.Optimization.isSymmetric_hessianOperator_of_differentiableAt
          (Eventually.of_forall fun z ↦ hL_diff z)
          (hgrad_c2.differentiable (by norm_num) x_star)
      intro u v
      simp only [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.coe_id,
        ContinuousLinearMap.toLinearMap_smul, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smul_apply, ContinuousLinearMap.coe_coe, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right]
      have hs := hH_sym u v
      change ⟪TauCeti.hessianOperator L x_star u, v⟫_ℝ =
        ⟪u, TauCeti.hessianOperator L x_star v⟫_ℝ at hs
      rw [hs]
    have hw_exp : ‖w‖ ^ 2 < ⟪fderiv ℝ g x_star w, w⟫_ℝ := by
      rw [hg_fderiv x_star, sub_apply, ContinuousLinearMap.id_apply,
        smul_apply, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      nlinarith [hμ.1]
    exact exists_ball_addHaar_trapped_eq_zero_of_unstable_fixedPt ν (hg_c2.of_le (by norm_num))
      hU_open hxU hsym (hpos_on_U x_star hxU) hw_exp
  choose r_of hr_pos _ hr_null using hBall_for
  have hcov_bad : BadCrit ⊆ ⋃ x_star : BadCrit, Metric.ball x_star.1 (r_of x_star) :=
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩
  obtain ⟨T_set, hT_count, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x_star : BadCrit ↦ Metric.ball x_star.1 (r_of x_star))
    (fun _ ↦ Metric.isOpen_ball)
  have : Countable T_set := hT_count.to_subtype
  have hbad_cov_T : BadCrit ⊆ ⋃ x_star : T_set, Metric.ball x_star.1.1 (r_of x_star.1) := by
    intro x hx
    have hxU : x ∈ ⋃ x_star : BadCrit, Metric.ball x_star.1 (r_of x_star) := hcov_bad hx
    rw [← hT_eq] at hxU
    obtain ⟨y, hyT, hyB⟩ := mem_iUnion₂.1 hxU
    exact mem_iUnion.2 ⟨⟨y, hyT⟩, hyB⟩
  let W_of : T_set → Set E := fun x_star ↦
    {y ∈ Metric.ball x_star.1.1 (r_of x_star.1) |
      ∀ t : ℕ, g^[t] y ∈ Metric.ball x_star.1.1 (r_of x_star.1)}
  let BadInit : Set E := {x₀ ∈ Metric.ball (0 : E) R |
    ¬ ∀ v : E, 0 ≤ ⟪TauCeti.hessianOperator L
      (limUnder atTop (gradientDescentIter L μ x₀)) v, v⟫_ℝ}
  have hBadInit_sub : BadInit ⊆ ⋃ (x_star : T_set) (T : ℕ),
      {x₀ : E | (∀ t < T, g^[t] x₀ ∈ U) ∧ g^[T] x₀ ∈ W_of x_star} := by
    intro x₀ ⟨hx₀_ball, hnot⟩
    push Not at hnot
    obtain ⟨w, hw⟩ := hnot
    obtain ⟨⟨x_inf, hx_inf_lim⟩, _, hgrad_inf⟩ := hconv x₀ hx₀_ball
    rw [hx_inf_lim.limUnder_eq] at hgrad_inf hw
    have hx_inv : ∀ t : ℕ, g^[t] x₀ ∈ {x : E | L x ≤ M} := by
      intro t
      induction t with
      | zero => exact hball_K hx₀_ball
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        exact (smooth_step_sublevel_descent hL_diff hgrad_cont hK_sub hG hlip hμ.1 hμG hμBH ih).2
    have hx_inf_K : x_inf ∈ {x : E | L x ≤ M} :=
      (isClosed_le hL_smooth.continuous continuous_const).mem_of_tendsto hx_inf_lim
        (Eventually.of_forall hx_inv)
    have hx_inf_bad : x_inf ∈ BadCrit := ⟨hx_inf_K, hgrad_inf, w, hw⟩
    obtain ⟨x_star, hx_in_ball⟩ := mem_iUnion.1 (hbad_cov_T hx_inf_bad)
    have h_ev : ∀ᶠ t : ℕ in atTop, g^[t] x₀ ∈ Metric.ball x_star.1.1 (r_of x_star.1) :=
      hx_inf_lim.eventually (Metric.isOpen_ball.mem_nhds hx_in_ball)
    obtain ⟨T, hT⟩ := eventually_atTop.1 h_ev
    refine mem_iUnion.2 ⟨x_star, mem_iUnion.2 ⟨T, fun t _ ↦ hK_sub_U (hx_inv t), hT T le_rfl,
      fun k ↦ ?_⟩⟩
    rw [← Function.iterate_add_apply, add_comm]
    exact hT (T + k) (Nat.le_add_right T k)
  exact measure_mono_null hBadInit_sub
    (measure_iUnion_null fun x_star ↦ measure_iUnion_null fun T ↦
      addHaar_iter_preimage_eq_zero_of_contDiff_of_bijective_fderiv ν
        (hg_c2.of_le (by norm_num)) hU_open hbij_on_U (hr_null x_star.1) T)

end GenericSaddleAvoidance

/-! ### Section 4: Euclidean & Complex Euclidean Specializations and Sharpness Witnesses -/

section SpecializationsAndWitnesses

/-- Specialization of `exists_stepsize_ae_hessian_nonneg_gradientDescentIter_of_analytic` to real
Euclidean space `EuclideanSpace ℝ (Fin n)` with `R = 1` and Lebesgue measure `volume`. -/
theorem exists_stepsize_secondOrder_gradientDescentIter_euclidean_real (n : ℕ)
    {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : ∀ x, AnalyticAt ℝ L x)
    (hcoerc : Tendsto L (cocompact (EuclideanSpace ℝ (Fin n))) atTop) :
    ∃ μ₀ > 0, ∀ μ ∈ Set.Ioo 0 μ₀,
      (∀ x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∃ x_star : EuclideanSpace ℝ (Fin n),
          Tendsto (gradientDescentIter L μ x₀) atTop (𝓝 x_star)) ∧
        Summable (fun t ↦
          ‖gradientDescentIter L μ x₀ (t + 1) - gradientDescentIter L μ x₀ t‖) ∧
        gradient L (limUnder atTop (gradientDescentIter L μ x₀)) = 0) ∧
      (volume : Measure (EuclideanSpace ℝ (Fin n)))
        {x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 |
          ¬ ∀ v : EuclideanSpace ℝ (Fin n),
            0 ≤ ⟪TauCeti.hessianOperator L
              (limUnder atTop (gradientDescentIter L μ x₀)) v, v⟫_ℝ} = 0 := by
  obtain ⟨μ₀, hμ₀, hmain⟩ :=
    exists_stepsize_ae_hessian_nonneg_gradientDescentIter_of_analytic hL hcoerc zero_lt_one
  exact ⟨μ₀, hμ₀, fun μ hμ ↦ ⟨(hmain μ hμ).1, (hmain μ hμ).2 volume⟩⟩

/-- Real linear isometric identification
`EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n)` splitting complex coordinates
into their real and imaginary parts. -/
def complexEuclideanToReal (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) where
  toFun z := WithLp.toLp 2 (Sum.elim (fun r ↦ (z r).re) (fun r ↦ (z r).im))
  invFun x := WithLp.toLp 2 (fun r ↦ ⟨x (Sum.inl r), x (Sum.inr r)⟩)
  map_add' _ _ := by ext s; cases s <;> simp
  map_smul' _ _ := by ext s; cases s <;> simp
  left_inv _ := by ext r; simp
  right_inv _ := by ext s; cases s <;> simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
      Fintype.sum_sum_type, Complex.sq_norm, Complex.normSq_apply, Sum.elim_inl, Sum.elim_inr,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =]
theorem complexEuclideanToReal_apply_inl {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (r : Fin n) :
    complexEuclideanToReal n z (Sum.inl r) = (z r).re := rfl

@[simp, grind =]
theorem complexEuclideanToReal_apply_inr {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (r : Fin n) :
    complexEuclideanToReal n z (Sum.inr r) = (z r).im := rfl

/-- Specialization to complex Euclidean space `EuclideanSpace ℂ (Fin n)` (viewed with its real
Euclidean inner product structure and transferred Lebesgue volume measure) on `Metric.ball 0 1`. -/
theorem exists_stepsize_secondOrder_gradientDescentIter_euclidean_complex (n : ℕ)
    {L : EuclideanSpace ℂ (Fin n) → ℝ}
    (hL : ∀ z : EuclideanSpace ℝ (Fin n ⊕ Fin n),
      AnalyticAt ℝ (L ∘ (complexEuclideanToReal n).symm) z)
    (hcoerc : Tendsto L (cocompact (EuclideanSpace ℂ (Fin n))) atTop) :
    ∃ μ₀ > 0, ∀ μ ∈ Set.Ioo 0 μ₀,
      (∀ z₀ ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∃ z_star : EuclideanSpace ℂ (Fin n),
          Tendsto (fun t ↦ (complexEuclideanToReal n).symm
            (gradientDescentIter (L ∘ (complexEuclideanToReal n).symm) μ
              (complexEuclideanToReal n z₀) t)) atTop (𝓝 z_star)) ∧
        Summable (fun t ↦
          ‖gradientDescentIter (L ∘ (complexEuclideanToReal n).symm) μ
              (complexEuclideanToReal n z₀) (t + 1) -
            gradientDescentIter (L ∘ (complexEuclideanToReal n).symm) μ
              (complexEuclideanToReal n z₀) t‖) ∧
        gradient (L ∘ (complexEuclideanToReal n).symm)
          (limUnder atTop (gradientDescentIter (L ∘ (complexEuclideanToReal n).symm) μ
            (complexEuclideanToReal n z₀))) = 0) ∧
      (Measure.map (complexEuclideanToReal n).symm
          (volume : Measure (EuclideanSpace ℝ (Fin n ⊕ Fin n))))
        {z₀ ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 |
          ¬ ∀ v : EuclideanSpace ℝ (Fin n ⊕ Fin n),
            0 ≤ ⟪TauCeti.hessianOperator (L ∘ (complexEuclideanToReal n).symm)
              (limUnder atTop (gradientDescentIter (L ∘ (complexEuclideanToReal n).symm) μ
                (complexEuclideanToReal n z₀))) v, v⟫_ℝ} = 0 := by
  let iso := complexEuclideanToReal n
  let L_real : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ := L ∘ iso.symm
  have hcoerc_real : Tendsto L_real (cocompact (EuclideanSpace ℝ (Fin n ⊕ Fin n))) atTop := by
    have hmap : Tendsto iso.symm (cocompact (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
        (cocompact (EuclideanSpace ℂ (Fin n))) := by
      rw [← iso.toHomeomorph.comap_cocompact]
      exact tendsto_comap_iff.2 (by simpa using tendsto_id)
    exact hcoerc.comp hmap
  obtain ⟨μ₀, hμ₀_pos, hmain⟩ :=
    exists_stepsize_ae_hessian_nonneg_gradientDescentIter_of_analytic hL hcoerc_real zero_lt_one
  refine ⟨μ₀, hμ₀_pos, fun μ hμ ↦ ?_⟩
  obtain ⟨hconv, hae⟩ := hmain μ hμ
  refine ⟨fun z₀ hz₀ ↦ ?_, ?_⟩
  · have hz₀_real : iso z₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 1 := by
      simpa [Metric.mem_ball, dist_eq_norm, iso.norm_map] using hz₀
    obtain ⟨⟨x_star, hx_lim⟩, hsum, hgrad⟩ := hconv (iso z₀) hz₀_real
    refine ⟨⟨iso.symm x_star, (iso.symm.continuous.tendsto x_star).comp hx_lim⟩, hsum, hgrad⟩
  · let S : Set (EuclideanSpace ℂ (Fin n)) :=
      {z₀ ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 |
        ¬ ∀ v : EuclideanSpace ℝ (Fin n ⊕ Fin n),
          0 ≤ ⟪TauCeti.hessianOperator L_real
            (limUnder atTop (gradientDescentIter L_real μ (iso z₀))) v, v⟫_ℝ}
    let S_real : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
      {x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 1 |
        ¬ ∀ v : EuclideanSpace ℝ (Fin n ⊕ Fin n),
          0 ≤ ⟪TauCeti.hessianOperator L_real
            (limUnder atTop (gradientDescentIter L_real μ x₀)) v, v⟫_ℝ}
    have hS_real_null : (volume : Measure (EuclideanSpace ℝ (Fin n ⊕ Fin n))) S_real = 0 :=
      hae volume
    let T_real : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n)) := toMeasurable volume S_real
    have hT_meas : MeasurableSet T_real := measurableSet_toMeasurable volume S_real
    have hT_null : volume T_real = 0 := by rwa [measure_toMeasurable]
    have hS_sub : S ⊆ iso.symm '' T_real := by
      intro z₀ hz₀
      refine ⟨iso z₀, subset_toMeasurable volume S_real ?_, iso.symm_apply_apply z₀⟩
      refine ⟨?_, hz₀.2⟩
      simpa [Metric.mem_ball, dist_eq_norm, iso.norm_map] using hz₀.1
    have himg_meas : MeasurableSet (iso.symm '' T_real) :=
      iso.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding.measurableSet_image.2 hT_meas
    have hpre_eq : iso.symm ⁻¹' (iso.symm '' T_real) = T_real :=
      iso.symm.injective.preimage_image T_real
    refine measure_mono_null hS_sub ?_
    rw [Measure.map_apply iso.symm.continuous.measurable himg_meas, hpre_eq]
    exact hT_null

/-- **Coercive Real-Analytic Strict-Saddle Witness**: on any nontrivial finite-dimensional real
inner product space `E`, the quartic potential `L x = ‖x‖ ^ 4 - 2 * ‖x‖ ^ 2` is everywhere
real-analytic and coercive, has `0 ∈ Metric.ball 0 1` as a stationary strict saddle fixed point
(`gradient L 0 = 0`, `gradientDescentIter L μ 0 t = 0`, and `⟪hessianOperator L 0 v, v⟫_ℝ < 0`
for nonzero `v`), yet for sufficiently small `μ > 0` Haar-almost-every initialization in
`Metric.ball 0 1` converges to a second-order stationary point. -/
theorem strict_saddle_at_zero_and_ae_secondOrder_quarticSaddle
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] :
    let L : E → ℝ := fun x ↦ ‖x‖ ^ 4 - 2 * ‖x‖ ^ 2
    (∀ x : E, AnalyticAt ℝ L x) ∧
    Tendsto L (cocompact E) atTop ∧
    (∀ μ : ℝ, ∀ t : ℕ, gradientDescentIter L μ 0 t = 0) ∧
    (∃ v : E, ⟪TauCeti.hessianOperator L 0 v, v⟫_ℝ < 0) ∧
    ∃ μ₀ > 0, ∀ μ ∈ Set.Ioo 0 μ₀,
      ∀ (ν : Measure E) [ν.IsAddHaarMeasure],
        ν {x₀ ∈ Metric.ball (0 : E) 1 |
          ¬ ∀ v : E, 0 ≤ ⟪TauCeti.hessianOperator L
            (limUnder atTop (gradientDescentIter L μ x₀)) v, v⟫_ℝ} = 0 := by
  let L : E → ℝ := fun x ↦ ‖x‖ ^ 4 - 2 * ‖x‖ ^ 2
  have hnorm_sq_an : ∀ x : E, AnalyticAt ℝ (fun y : E ↦ ‖y‖ ^ 2) x := by
    intro x
    let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
    have hB : AnalyticAt ℝ (fun p : E × E ↦ B p.1 p.2) (x, x) := B.analyticAt_bilinear (x, x)
    let diagCLM : E →L[ℝ] E × E := (ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)
    have hdiag : AnalyticAt ℝ diagCLM x := diagCLM.analyticAt x
    have hcomp : AnalyticAt ℝ (fun y : E ↦ ⟪y, y⟫_ℝ) x := hB.comp_of_eq hdiag rfl
    have heq : (fun y : E ↦ ‖y‖ ^ 2) = fun y ↦ ⟪y, y⟫_ℝ := by
      ext y; exact (real_inner_self_eq_norm_sq y).symm
    rwa [heq]
  have hL_an : ∀ x : E, AnalyticAt ℝ L x := fun x ↦ by
    have h4 : (fun y : E ↦ ‖y‖ ^ 4 - 2 * ‖y‖ ^ 2) =
        fun y ↦ (‖y‖ ^ 2) * (‖y‖ ^ 2) - 2 * (‖y‖ ^ 2) := by
      ext y; ring
    change AnalyticAt ℝ (fun y : E ↦ ‖y‖ ^ 4 - 2 * ‖y‖ ^ 2) x
    rw [h4]
    exact ((hnorm_sq_an x).mul (hnorm_sq_an x)).sub (analyticAt_const.mul (hnorm_sq_an x))
  have hcoerc : Tendsto L (cocompact E) atTop := by
    have hnorm_tend : Tendsto (fun x : E ↦ ‖x‖) (cocompact E) atTop := tendsto_norm_cocompact_atTop
    have hpoly : Tendsto (fun r : ℝ ↦ r ^ 4 - 2 * r ^ 2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨max 2 (|b| + 2), fun r hr ↦ ?_⟩
      have hr2 : 2 ≤ r := (le_max_left _ _).trans hr
      have hrb : |b| + 2 ≤ r := (le_max_right _ _).trans hr
      have hb_le : b ≤ |b| := le_abs_self b
      have hsq_ge : 4 ≤ r ^ 2 := by nlinarith
      have hfactor : r ^ 2 * 2 ≤ r ^ 2 * (r ^ 2 - 2) := by nlinarith
      have hlin : 2 * r ≤ r ^ 2 := by nlinarith
      nlinarith
    exact hpoly.comp hnorm_tend
  have hgrad_formula : ∀ x : E, gradient L x = (4 * ‖x‖ ^ 2 - 4) • x := by
    intro x
    have h_fderiv1 : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have h_fderiv4 : HasFDerivAt (fun y : E ↦ (‖y‖ ^ 2) * (‖y‖ ^ 2))
        (‖x‖ ^ 2 • (2 • innerSL ℝ x) + ‖x‖ ^ 2 • (2 • innerSL ℝ x)) x :=
      h_fderiv1.mul h_fderiv1
    have h_fderiv2 : HasFDerivAt (fun y : E ↦ 2 * ‖y‖ ^ 2) ((2 : ℝ) • (2 • innerSL ℝ x)) x :=
      h_fderiv1.const_mul 2
    have h_fderivL : HasFDerivAt L
        ((‖x‖ ^ 2 • (2 • innerSL ℝ x) + ‖x‖ ^ 2 • (2 • innerSL ℝ x)) -
          (2 : ℝ) • (2 • innerSL ℝ x)) x := by
      have h4 : (fun y : E ↦ ‖y‖ ^ 4 - 2 * ‖y‖ ^ 2) =
          fun y ↦ (‖y‖ ^ 2) * (‖y‖ ^ 2) - 2 * (‖y‖ ^ 2) := by
        ext y; ring
      change HasFDerivAt (fun y : E ↦ ‖y‖ ^ 4 - 2 * ‖y‖ ^ 2) _ x
      rw [h4]
      exact h_fderiv4.sub h_fderiv2
    have hgrad_at : HasGradientAt L ((4 * ‖x‖ ^ 2 - 4) • x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine h_fderivL.congr_fderiv ?_
      ext v
      simp [two_smul]
      ring
    exact hgrad_at.gradient
  have hiter0 : ∀ μ : ℝ, ∀ t : ℕ, gradientDescentIter L μ 0 t = 0 := fun μ t ↦ by
    induction t with
    | zero => rfl
    | succ t ih => simp [ih, hgrad_formula 0]
  have hhess0 : TauCeti.hessianOperator L 0 = (-4 : ℝ) • ContinuousLinearMap.id ℝ E := by
    rw [← TauCeti.fderiv_gradient]
    have hgrad_fn : gradient L = fun x : E ↦ (4 * ‖x‖ ^ 2 - 4) • x := funext hgrad_formula
    rw [hgrad_fn]
    have hfd : HasFDerivAt (fun x : E ↦ (4 * ‖x‖ ^ 2 - 4) • x)
        ((-4 : ℝ) • ContinuousLinearMap.id ℝ E) 0 := by
      have h1 : HasFDerivAt (fun x : E ↦ (4 * ‖x‖ ^ 2 - 4 : ℝ)) (0 : E →L[ℝ] ℝ) 0 := by
        have hsq : HasFDerivAt (fun x : E ↦ ‖x‖ ^ 2) (2 • innerSL ℝ (0 : E)) 0 :=
          (hasStrictFDerivAt_norm_sq (0 : E)).hasFDerivAt
        simpa using ((hsq.const_mul 4).sub_const (4 : ℝ))
      have h2 : HasFDerivAt (fun x : E ↦ x) (ContinuousLinearMap.id ℝ E) 0 := hasFDerivAt_id 0
      exact (h1.fun_smul h2).congr_fderiv (by simp)
    exact hfd.fderiv
  obtain ⟨v, hv_ne⟩ := exists_ne (0 : E)
  have hneg_curv : ∃ v : E, ⟪TauCeti.hessianOperator L 0 v, v⟫_ℝ < 0 := by
    refine ⟨v, ?_⟩
    rw [hhess0, smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv_ne)
    linarith
  obtain ⟨μ₀, hμ₀_pos, hmain⟩ :=
    exists_stepsize_ae_hessian_nonneg_gradientDescentIter_of_analytic hL_an hcoerc zero_lt_one
  refine ⟨hL_an, hcoerc, hiter0, hneg_curv, μ₀, hμ₀_pos, fun μ hμ ν _ ↦ (hmain μ hμ).2 ν⟩

/-- **Non-coercive sharpness witness (`L(x) = exp (-x)` on `ℝ`)**: `L` is everywhere real-analytic
and bounded below by `0`, yet for every stepsize `μ > 0` and every starting point `x₀ : ℝ`, the
gradient descent iterates satisfy `gradientDescentIter (fun x ↦ Real.exp (-x)) μ x₀ t → +∞` as
`t → ∞`. -/
theorem tendsto_atTop_gradientDescentIter_exp_neg {μ : ℝ} (hμ : 0 < μ) (x₀ : ℝ) :
    Tendsto (gradientDescentIter (fun x : ℝ ↦ Real.exp (-x)) μ x₀) atTop atTop := by
  let L : ℝ → ℝ := fun x ↦ Real.exp (-x)
  have hgrad : ∀ x : ℝ, gradient L x = -Real.exp (-x) := fun x ↦ by
    have hd : HasDerivAt L (-Real.exp (-x)) x := by
      have hcomp := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      exact hcomp.congr_deriv (by ring)
    rw [gradient_eq_deriv', hd.deriv]
  have hsucc : ∀ t : ℕ,
      gradientDescentIter L μ x₀ (t + 1) =
        gradientDescentIter L μ x₀ t + μ * Real.exp (-gradientDescentIter L μ x₀ t) := fun t ↦ by
    rw [gradientDescentIter_succ, hgrad, smul_eq_mul]; ring
  have hmono : StrictMono (gradientDescentIter L μ x₀) :=
    strictMono_nat_of_lt_succ fun t ↦ by
      rw [hsucc t]
      have hpos : 0 < μ * Real.exp (-gradientDescentIter L μ x₀ t) :=
        mul_pos hμ (Real.exp_pos _)
      linarith
  by_contra hnot
  have hbdd : BddAbove (range (gradientDescentIter L μ x₀)) := by
    by_contra hnb
    refine hnot (hmono.monotone.tendsto_atTop_atTop_iff.2 fun b ↦ ?_)
    rw [bddAbove_def] at hnb
    push Not at hnb
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hnb b
    exact ⟨a, ha.le⟩
  obtain ⟨B, hB⟩ := hbdd
  have hstep_ge : ∀ t : ℕ,
      gradientDescentIter L μ x₀ 0 + (t : ℝ) * (μ * Real.exp (-B)) ≤
        gradientDescentIter L μ x₀ t := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [hsucc t]
      have hle_B : gradientDescentIter L μ x₀ t ≤ B := hB ⟨t, rfl⟩
      have hexp_ge : Real.exp (-B) ≤ Real.exp (-gradientDescentIter L μ x₀ t) :=
        Real.exp_le_exp.2 (neg_le_neg hle_B)
      have hmul_ge : μ * Real.exp (-B) ≤ μ * Real.exp (-gradientDescentIter L μ x₀ t) :=
        mul_le_mul_of_nonneg_left hexp_ge hμ.le
      have hcast : ((t + 1 : ℕ) : ℝ) * (μ * Real.exp (-B)) =
          (t : ℝ) * (μ * Real.exp (-B)) + μ * Real.exp (-B) := by push_cast; ring
      linarith
  have hstep_pos : 0 < μ * Real.exp (-B) := mul_pos hμ (Real.exp_pos _)
  obtain ⟨t, ht⟩ := exists_nat_gt ((B - x₀) / (μ * Real.exp (-B)))
  have ht_mul : B - x₀ < (t : ℝ) * (μ * Real.exp (-B)) := (div_lt_iff₀ hstep_pos).1 ht
  have hcontra := hstep_ge t
  have htB : gradientDescentIter L μ x₀ t ≤ B := hB ⟨t, rfl⟩
  rw [gradientDescentIter_zero] at hcontra
  linarith

/-- Non-convergence corollary for `L(x) = Real.exp (-x)`: gradient descent does not converge in
`ℝ` for any `μ > 0` and any `x₀ : ℝ`. -/
theorem not_converges_gradientDescentIter_exp_neg {μ : ℝ} (hμ : 0 < μ) (x₀ : ℝ) :
    ¬ ∃ x_star : ℝ,
      Tendsto (gradientDescentIter (fun x : ℝ ↦ Real.exp (-x)) μ x₀) atTop (𝓝 x_star) := by
  rintro ⟨x_star, hx⟩
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_atTop_gradientDescentIter_exp_neg hμ x₀) x_star hx

end SpecializationsAndWitnesses

end Optimization
