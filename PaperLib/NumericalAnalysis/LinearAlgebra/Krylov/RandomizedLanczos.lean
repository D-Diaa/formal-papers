/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Randomized Lanczos Extremal Eigenvalue and Rayleigh-Quotient Estimation

Krylov shift invariance, spherical tail bounds, Rayleigh-quotient predicates, minimum Ritz values,
Kuczyński–Woźniakowski bounds, negative-curvature oracles, and Vandermonde sharpness.

## Main definitions
* `PaperLib.Matrix.lanczosRelIterBound`, `PaperLib.Matrix.lanczosMinEigIterBound`,
  `PaperLib.Matrix.HasKrylovRayleighLe`, `PaperLib.Matrix.krylovMinRayleigh`,
  `PaperLib.Matrix.HasKrylovNegCurvDir`, `PaperLib.Matrix.krylovRayleighOracle`,
  `PaperLib.Matrix.lanczosMinEigOracle`

## Main results
* `PaperLib.Module.End.krylovSubspace_add_smul_one`,
  `PaperLib.ProbabilityTheory.uniformSphereMeasure_real_abs_inner_le_div_sinh`,
  `PaperLib.Matrix.krylovRayleighLe_compl_prob_le_div_sinh`,
  `PaperLib.Matrix.krylovMinRayleigh_relError_prob_le`,
  `PaperLib.Matrix.lanczosMinEigOracle_spec_prob_ge`,
  `PaperLib.Matrix.hasKrylovRayleighLe_compl_measure_pos_of_diagonal`

## References
* J. Kuczyński & H. Woźniakowski, *Estimating the largest eigenvalue by the power and Lanczos
  algorithms with a random start*, *SIAM J. Matrix Anal. Appl.* **13** (1992), 1094–1122
  (`10.1137/0613066`).
* C. W. Royer, M. O’Neill & S. J. Wright, *A Newton-CG algorithm with complexity guarantees for
  smooth unconstrained optimization*, *Math. Program.* **180** (2020), 451–488
  (`10.1007/s10107-019-01362-7`).
* B. N. Parlett, *The Symmetric Eigenvalue Problem*, SIAM (1998), `10.1137/1.9781611971163`.
* Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, SIAM (2011),
  `10.1137/1.9781611970739`.
-/

public section

open Matrix Polynomial MeasureTheory ProbabilityTheory Module.End
open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator ENNReal

namespace PaperLib

/-! ### 1. Affine-Shift Invariance of Krylov Subspaces -/

namespace Module.End

private lemma pow_add_smul_one_mem_krylovSubspace {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (g : _root_.Module.End R V) (c : R) (u : V) :
    ∀ j : ℕ, ((g + c • (1 : _root_.Module.End R V)) ^ j) u ∈ g.krylovSubspace u (j + 1)
  | 0 => by simp
  | j + 1 => by
    have ih := pow_add_smul_one_mem_krylovSubspace g c u j
    rw [pow_succ', mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (g.krylovSubspace_mono u (Nat.le_succ _)
      ih))
    rw [krylovSubspace_def] at ih
    refine (Submodule.span_le.mpr ?_ ih : _ ∈ (g.krylovSubspace u (j + 2)).comap g)
    rintro _ ⟨r, hr, rfl⟩; change g ((g ^ r) u) ∈ g.krylovSubspace u (j + 2)
    rw [← mul_apply_eq_comp, ← pow_succ']
    exact g.pow_apply_mem_krylovSubspace u (Nat.succ_lt_succ hr)

/-- Adding a scalar multiple of the identity preserves order-$m$ Krylov subspaces:
$\mathcal{K}_m(f + c I, u) = \mathcal{K}_m(f, u)$. -/
theorem krylovSubspace_add_smul_one {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (f : _root_.Module.End R V) (c : R) (u : V) (m : ℕ) :
    (f + c • (1 : _root_.Module.End R V)).krylovSubspace u m = f.krylovSubspace u m := by
  have hle : ∀ g : _root_.Module.End R V, ∀ a : R,
      (g + a • (1 : _root_.Module.End R V)).krylovSubspace u m ≤ g.krylovSubspace u m := by
    intro g a; rw [krylovSubspace_def, Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩
    exact g.krylovSubspace_mono u (Nat.succ_le_of_lt hj)
      (pow_add_smul_one_mem_krylovSubspace g a u j)
  refine le_antisymm (hle f c) ?_
  have hback := hle (f + c • (1 : _root_.Module.End R V)) (-c)
  rwa [neg_smul, add_neg_cancel_right] at hback

/-- Subtracting a scalar multiple of the identity preserves order-$m$ Krylov subspaces:
$\mathcal{K}_m(f - c I, u) = \mathcal{K}_m(f, u)$. -/
theorem krylovSubspace_sub_smul_one {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (f : _root_.Module.End R V) (c : R) (u : V) (m : ℕ) :
    (f - c • (1 : _root_.Module.End R V)).krylovSubspace u m = f.krylovSubspace u m := by
  rw [sub_eq_add_neg, ← neg_smul]; exact krylovSubspace_add_smul_one f (-c) u m

private lemma krylovSubspace_neg_eq {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (f : _root_.Module.End R V) (u : V) (m : ℕ) :
    (-f).krylovSubspace u m = f.krylovSubspace u m := by
  have hpow : ∀ (g : _root_.Module.End R V) (j : ℕ),
      ((-g) ^ j) u = (-1 : R) ^ j • (g ^ j) u := fun g j ↦ Nat.rec (by simp) (fun j ih ↦ by
    rw [pow_succ', mul_apply_eq_comp, LinearMap.neg_apply, ih, map_smul, ← neg_one_smul R,
      smul_smul, ← pow_succ', ← mul_apply_eq_comp, ← pow_succ']) j
  have hle : ∀ g : _root_.Module.End R V, (-g).krylovSubspace u m ≤ g.krylovSubspace u m := by
    intro g; rw [krylovSubspace_def, Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩
    change ((-g) ^ j) u ∈ _; rw [hpow g j]
    exact (g.krylovSubspace u m).smul_mem _ (g.pow_apply_mem_krylovSubspace u hj)
  have h2 := hle (-f); rw [neg_neg] at h2; exact le_antisymm (hle f) h2

/-- Negated affine shifts preserve order-$m$ Krylov subspaces:
$\mathcal{K}_m(c I - f, u) = \mathcal{K}_m(f, u)$. -/
theorem krylovSubspace_smul_one_sub {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (f : _root_.Module.End R V) (c : R) (u : V) (m : ℕ) :
    (c • (1 : _root_.Module.End R V) - f).krylovSubspace u m = f.krylovSubspace u m := by
  rw [show c • (1 : _root_.Module.End R V) - f = -(f - c • (1 : _root_.Module.End R V)) by abel,
    krylovSubspace_neg_eq, krylovSubspace_sub_smul_one]

end Module.End

private lemma sinh_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (show -x < x by linarith)]

private lemma inner_basis_sum {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype I] (b : OrthonormalBasis I ℝ E) (z : I → ℝ) (i : I) :
    ⟪b i, ∑ j : I, z j • b j⟫_ℝ = z i := by
  classical
  rw [inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [real_inner_smul_right, b.orthonormal.2 hji.symm, mul_zero])
    (fun hi ↦ absurd (Finset.mem_univ i) hi),
    real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]

/-! ### 2. Spherical Open-Set Positivity and Coordinate Tail Inequality -/

namespace ProbabilityTheory

open Real TauCeti TauCeti.Probability

private lemma lintegral_sq_stdNorm : ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2) ∂(gaussianReal 0 1) = 1 := by
  have hint : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral aemeasurable_id] at hvar
  simp only [id_eq, integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hvar
  simpa using congr_arg ENNReal.ofReal hvar

/-- Every nonempty open subset of the Euclidean unit sphere has strictly positive uniform sphere
measure. -/
theorem uniformSphereMeasure_pos_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : Set (Metric.sphere (0 : E) 1)} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < uniformSphereMeasure E U := by
  obtain ⟨x, hxU⟩ := hne
  have hev : ∀ᶠ s in (nhds x).smallSets, s ⊆ U :=
    Filter.eventually_smallSets.mpr ⟨U, hU.mem_nhds hxU, fun _ hs ↦ hs⟩
  have hxs : x ∈ (uniformSphereMeasure E).support := by rw [support_uniformSphereMeasure]; simp
  obtain ⟨s, hsp, hsU⟩ := ((Measure.mem_support_iff.mp hxs).and_eventually hev).exists
  exact lt_of_lt_of_le hsp (measure_mono hsU)

/-- Every nonempty open subset of the Euclidean unit sphere has strictly positive real uniform
sphere measure. -/
theorem uniformSphereMeasure_real_pos_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : Set (Metric.sphere (0 : E) 1)} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < (uniformSphereMeasure E).real U :=
  ENNReal.toReal_pos (uniformSphereMeasure_pos_of_isOpen hU hne).ne' (measure_ne_top _ _)

/-- Hyperbolic coordinate tail inequality on $\mathbb{S}(E)$ for $\dim E = |I| \ge 2$ and $x > 0$:
$\sigma(\{u : |\langle b_{i_0}, u \rangle| \le 1 / \cosh x\}) \le
\sqrt{2(|I| - 1)/\pi} / \sinh x$. -/
theorem uniformSphereMeasure_real_abs_inner_le_div_sinh_of_orthonormalBasis
    {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype I]
    (b : OrthonormalBasis I ℝ E) (i₀ : I) (hcard : 2 ≤ Fintype.card I) {x : ℝ} (hx : 0 < x) :
    (uniformSphereMeasure E).real
        {u : Metric.sphere (0 : E) 1 | |⟪b i₀, (u : E)⟫_ℝ| ≤ 1 / Real.cosh x} ≤
      Real.sqrt (2 * ((Fintype.card I : ℝ) - 1) / Real.pi) / Real.sinh x := by
  classical
  let g01 := gaussianReal 0 1; have hcosh := Real.cosh_pos x; have hsinh := sinh_pos hx
  let e₁ : Metric.sphere (0 : E) 1 := ⟨b i₀, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 i₀)⟩
  let T : (I → ℝ) → E := fun z ↦ ∑ i : I, z i • b i
  have hTc : Continuous T := by unfold T; fun_prop
  let Z : Set (Metric.sphere (0 : E) 1) := {u | |⟪b i₀, (u : E)⟫_ℝ| ≤ 1 / Real.cosh x}
  have hZm : MeasurableSet Z := (isClosed_le (continuous_const.inner
    continuous_subtype_val).abs continuous_const).measurableSet
  let J := {i : I // i ≠ i₀}; let R : (J → ℝ) → ℝ := fun y ↦ Real.sqrt (∑ j : J, y j ^ 2)
  let Sp : Set (ℝ × (J → ℝ)) := {p | |p.1| ≤ R p.2 / Real.sinh x}
  have hRc : Continuous R := by unfold R; fun_prop
  have hSm : MeasurableSet Sp :=
    (isClosed_le continuous_fst.abs ((hRc.comp continuous_snd).div_const _)).measurableSet
  have hpre : (sphereDirection e₁ ∘ T) ⁻¹' Z ⊆ (Equiv.piSplitAt i₀ (fun _ : I ↦ ℝ)) ⁻¹' Sp := by
    intro z hz; simp only [Function.comp_apply, Z, Set.mem_preimage, Set.mem_ofPred_eq, Sp,
      Equiv.piSplitAt_apply] at hz ⊢
    have hnorm_Tz : ‖T z‖ ^ 2 = z i₀ ^ 2 + R (fun j : J ↦ z j.1) ^ 2 := by
      rw [← b.repr.norm_map (T z), EuclideanSpace.real_norm_sq_eq,
        Finset.sum_congr rfl fun i _ ↦ by rw [b.repr_apply_apply, inner_basis_sum b z i],
        sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Finset.sum_subtype
          (Finset.univ.erase i₀) (p := fun i : I ↦ i ≠ i₀) (fun _ ↦ by simp) (fun i ↦ z i ^ 2)]
    have hsm := congr_arg (fun v : E ↦ ⟪b i₀, v⟫_ℝ) (norm_smul_sphereDirection (e := e₁) (T z))
    rw [real_inner_smul_right, inner_basis_sum b z i₀] at hsm
    have habs : |z i₀| * Real.cosh x ≤ ‖T z‖ := by
      have h0 : |z i₀| ≤ ‖T z‖ * (1 / Real.cosh x) := by
        rw [← hsm, abs_mul, abs_of_nonneg (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      simpa [mul_assoc, hcosh.ne'] using mul_le_mul_of_nonneg_right h0 hcosh.le
    have hsq1 : z i₀ ^ 2 * Real.cosh x ^ 2 ≤ ‖T z‖ ^ 2 := by
      simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (by positivity) habs 2
    have hsq2 : (|z i₀| * Real.sinh x) ^ 2 ≤ R (fun j : J ↦ z j.1) ^ 2 := by
      rw [mul_pow, sq_abs]; nlinarith [Real.cosh_sq_sub_sinh_sq x, hnorm_Tz]
    exact (le_div_iff₀ hsinh).mpr (by nlinarith [Real.sqrt_nonneg (∑ j : J, z j.1 ^ 2)])
  let ν : Measure (J → ℝ) := Measure.pi fun _ : J ↦ g01
  have hmb : uniformSphereMeasure E Z ≤ (g01.prod ν) Sp := by
    rw [← stdGaussian_map_sphereDirection e₁,
      _root_.ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis b,
      Measure.map_map (measurable_sphereDirection e₁) hTc.measurable,
      Measure.map_apply ((measurable_sphereDirection e₁).comp hTc.measurable) hZm]
    exact (measure_mono hpre).trans_eq
      ((measurePreserving_piSplitAt (fun _ : I ↦ g01) i₀).measure_preimage hSm.nullMeasurableSet)
  have hslab : ∀ c : ℝ, 0 ≤ c →
      g01 {t : ℝ | |t| ≤ c} ≤ ENNReal.ofReal (Real.sqrt (2 / Real.pi) * c) := fun c hc ↦ by
    rw [show {t : ℝ | |t| ≤ c} = Set.Icc (-c) c by ext; simp [Set.mem_Icc, abs_le],
      gaussianReal_apply 0 one_ne_zero]
    have hpdf : ∀ t : ℝ, gaussianPDF 0 1 t ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) :=
      fun t ↦ ENNReal.ofReal_le_ofReal <| by
        rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_zero ▸ Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t]))
    refine (lintegral_mono hpdf).trans_eq ?_
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc,
      sub_neg_eq_add, ← two_mul, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow,
      Real.sq_sqrt (by positivity)]; field_simp [Real.pi_pos.ne']
  have hc2 : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast hcard
  have hm1 : 0 < (Fintype.card I - 1 : ℝ) := by linarith
  set a := Real.sqrt (Fintype.card I - 1 : ℝ)
  have hRl : ∫⁻ y : J → ℝ, ENNReal.ofReal (R y) ∂ν ≤ ENNReal.ofReal a := by
    have hpt : ∀ y : J → ℝ, ENNReal.ofReal (R y) ≤ ((∑ j : J, ENNReal.ofReal (y j ^ 2)) +
        ENNReal.ofReal (a ^ 2)) * ENNReal.ofReal ((2 * a)⁻¹) := fun y ↦ by
      have hSn : 0 ≤ ∑ j : J, y j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
        ← ENNReal.ofReal_add hSn (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal <| (le_mul_inv_iff₀ (by positivity)).mpr <| by
        nlinarith [sq_nonneg (R y - a), Real.sq_sqrt hSn]
    have hcl : ∀ j : J, ∫⁻ y : J → ℝ, ENNReal.ofReal (y j ^ 2) ∂ν = 1 := fun j ↦
      ((measurePreserving_eval (fun _ : J ↦ g01) j).lintegral_comp
        (f := fun t : ℝ ↦ ENNReal.ofReal (t ^ 2)) (by measurability)).trans lintegral_sq_stdNorm
    have hsl : ∫⁻ y : J → ℝ, (∑ j : J, ENNReal.ofReal (y j ^ 2)) ∂ν =
        ∑ j : J, ∫⁻ y : J → ℝ, ENNReal.ofReal (y j ^ 2) ∂ν :=
      Finset.induction_on Finset.univ (by simp) fun j s hjs ih ↦ by
        simp_rw [Finset.sum_insert hjs]; rw [lintegral_add_left (by fun_prop), ih]
    refine (lintegral_mono hpt).trans_eq ?_
    rw [lintegral_mul_const _ (by measurability), lintegral_add_right _ measurable_const, hsl,
      lintegral_const]
    have hcJ : Fintype.card J = Fintype.card I - 1 :=
      (Fintype.card_subtype_compl (fun i : I ↦ i = i₀)).trans (by simp)
    simp only [hcl, Finset.sum_const, Finset.card_univ, hcJ, nsmul_eq_mul, mul_one, measure_univ]
    rw [show ((Fintype.card I - 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (a ^ 2) by
        rw [Real.sq_sqrt hm1.le, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub (Nat.one_le_of_lt hcard),
          ENNReal.ofReal_natCast],
      ← two_mul, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [(Real.sqrt_pos.mpr hm1).ne']
  let C := Real.sqrt (2 / Real.pi) / Real.sinh x; have hCn : 0 ≤ C := by positivity
  have h1a : ∫⁻ y : J → ℝ, g01 ((fun t : ℝ ↦ (t, y)) ⁻¹' Sp) ∂ν ≤
      ENNReal.ofReal C * ∫⁻ y : J → ℝ, ENNReal.ofReal (R y) ∂ν := by
    rw [← lintegral_const_mul _ hRc.measurable.ennreal_ofReal]
    refine lintegral_mono fun y ↦ ?_
    rw [← ENNReal.ofReal_mul hCn, show C * R y = Real.sqrt (2 / Real.pi) * (R y / Real.sinh x) by
      dsimp [C]; ring]
    exact hslab (R y / Real.sinh x) (div_nonneg (Real.sqrt_nonneg _) hsinh.le)
  have h1c : ENNReal.ofReal C * ∫⁻ y : J → ℝ, ENNReal.ofReal (R y) ∂ν ≤
      ENNReal.ofReal C * ENNReal.ofReal a := by gcongr
  have hpb : (g01.prod ν) Sp ≤
      ENNReal.ofReal (Real.sqrt (2 * ((Fintype.card I : ℝ) - 1) / Real.pi) / Real.sinh x) := by
    rw [Measure.prod_apply_symm hSm]; refine (h1a.trans h1c).trans_eq ?_
    rw [← ENNReal.ofReal_mul hCn]; congr 1; dsimp [C, a]
    rw [div_mul_eq_mul_div, ← Real.sqrt_mul (by positivity), div_mul_eq_mul_div]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hmb.trans hpb)

private noncomputable def householderEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w : E) (hw : w ≠ 0) : E ≃ₗᵢ[ℝ] E :=
  let R : E →ₗ[ℝ] E :=
    { toFun := fun x ↦ x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w
      map_add' := fun x y ↦ by simp only [inner_add_right, mul_add, add_div, add_smul]; abel
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply, real_inner_smul_right, smul_sub, smul_smul]; congr 1; ring }
  { toLinearEquiv := LinearEquiv.ofInvolutive R fun x ↦ by
      have hw2 : ‖w‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hw)).ne'
      change (x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w) -
        (2 * ⟪w, x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w⟫_ℝ / ‖w‖ ^ 2) • w = x
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        show 2 * (⟪w, x⟫_ℝ - 2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
          -(2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) by field_simp [hw2]; ring, neg_smul, sub_neg_eq_add,
        sub_add_cancel]
    norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      have hw2 : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
      change ‖x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w‖ ^ 2 = ‖x‖ ^ 2
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
        div_pow, real_inner_comm x w]; field_simp [hw2.ne']; ring }

/-- Coordinate-free hyperbolic tail bound for unit $v \in E$ ($\dim E \ge 2$):
$\sigma(\{u : |\langle v, u \rangle| \le 1 / \cosh x\}) \le \sqrt{2(\dim E - 1)/\pi} / \sinh x$. -/
theorem uniformSphereMeasure_real_abs_inner_le_div_sinh
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : 2 ≤ _root_.Module.finrank ℝ E)
    {v : E} (hv : ‖v‖ = 1) {x : ℝ} (hx : 0 < x) :
    (uniformSphereMeasure E).real
        {u : Metric.sphere (0 : E) 1 | |⟪v, (u : E)⟫_ℝ| ≤ 1 / Real.cosh x} ≤
      Real.sqrt (2 * ((_root_.Module.finrank ℝ E : ℝ) - 1) / Real.pi) / Real.sinh x := by
  let b₀ := stdOrthonormalBasis ℝ E; let i₀ : Fin (_root_.Module.finrank ℝ E) := ⟨0, by omega⟩
  let e₀ := b₀ i₀; have he₀ : ‖e₀‖ = 1 := b₀.orthonormal.1 i₀
  by_cases hve : v = e₀
  · subst hve; simpa [Fintype.card_fin] using
      uniformSphereMeasure_real_abs_inner_le_div_sinh_of_orthonormalBasis
        b₀ i₀ (by simpa [Fintype.card_fin] using hdim) hx
  · have hw : v - e₀ ≠ 0 := sub_ne_zero.mpr hve; let T := householderEquiv (v - e₀) hw
    have hTe₀ : T e₀ = v := by
      change e₀ - (2 * ⟪v - e₀, e₀⟫_ℝ / ‖v - e₀‖ ^ 2) • (v - e₀) = v
      have hnsq : ‖v - e₀‖ ^ 2 = 2 - 2 * ⟪v, e₀⟫_ℝ := by rw [norm_sub_sq_real, hv, he₀]; ring
      rw [show 2 * ⟪v - e₀, e₀⟫_ℝ / ‖v - e₀‖ ^ 2 = -1 by
        rw [inner_sub_left, real_inner_self_eq_norm_sq, he₀, one_pow, hnsq, div_eq_iff
          (show 2 - 2 * ⟪v, e₀⟫_ℝ ≠ 0 by
            rw [← hnsq]; exact (sq_pos_of_pos (norm_pos_iff.mpr hw)).ne')]
        ring, neg_one_smul, sub_neg_eq_add, add_sub_cancel]
    let b := b₀.map T; rw [← show b i₀ = v by simpa [b] using hTe₀]
    simpa [Fintype.card_fin] using
      uniformSphereMeasure_real_abs_inner_le_div_sinh_of_orthonormalBasis
        b i₀ (by simpa [Fintype.card_fin] using hdim) hx

end ProbabilityTheory

/-! ### 3. Krylov Rayleigh Predicates, Minimum Ritz Value, and Randomized Oracles -/

namespace Matrix

open Real TauCeti.Probability

section IterBounds

/-- Generalized Kuczyński–Woźniakowski randomized Lanczos iteration budget
$\min(n, 1 + \lceil \frac{\log(c\, n / \delta^2)}{4 \sqrt{\eta}} \rceil)$. -/
noncomputable def lanczosRelIterBound (c : ℝ) (n : ℕ) (η δ : ℝ) : ℕ :=
  min n (1 + Nat.ceil (Real.log (c * n / δ ^ 2) / (4 * Real.sqrt η)))

/-- Definitional expansion of `PaperLib.Matrix.lanczosRelIterBound`. -/
theorem lanczosRelIterBound_def (c : ℝ) (n : ℕ) (η δ : ℝ) : lanczosRelIterBound c n η δ =
    min n (1 + Nat.ceil (Real.log (c * n / δ ^ 2) / (4 * Real.sqrt η))) := by rfl

/-- The iteration budget `lanczosRelIterBound` never exceeds the ambient dimension `n`. -/
theorem lanczosRelIterBound_le_card (c : ℝ) (n : ℕ) (η δ : ℝ) :
    lanczosRelIterBound c n η δ ≤ n := min_le_left _ _

/-- For nonempty ambient dimension `1 ≤ n`, `1 ≤ lanczosRelIterBound c n η δ`. -/
theorem lanczosRelIterBound_pos (c : ℝ) {n : ℕ} (hn : 1 ≤ n) (η δ : ℝ) :
    1 ≤ lanczosRelIterBound c n η δ := le_min hn (Nat.le_add_right 1 _)

/-- Antitonicity of `lanczosRelIterBound` in the relative accuracy parameter `η`. -/
theorem lanczosRelIterBound_anti_eta (c : ℝ) (n : ℕ) {η₁ η₂ δ : ℝ}
    (hc : 0 < c) (hη₁ : 0 < η₁) (hη : η₁ ≤ η₂) (hδ : 0 < δ) :
    lanczosRelIterBound c n η₂ δ ≤ lanczosRelIterBound c n η₁ δ := by
  simp only [lanczosRelIterBound_def]; refine min_le_min_left n (Nat.add_le_add_left ?_ 1)
  rcases eq_or_ne n 0 with rfl | hn; · simp
  · rcases le_or_gt (1 : ℝ) (c * n / δ ^ 2) with hlog | hlog
    · exact Nat.ceil_mono <| div_le_div_of_nonneg_left (Real.log_nonneg hlog)
        (mul_pos (by norm_num) (Real.sqrt_pos.mpr hη₁))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hη) (by norm_num))
    · have hneg : Real.log (c * n / δ ^ 2) ≤ 0 := Real.log_nonpos (by positivity) hlog.le
      rw [Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg hneg (by positivity)),
        Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg hneg (by positivity))]

/-- Antitonicity of `lanczosRelIterBound` in the failure tolerance `δ`. -/
theorem lanczosRelIterBound_anti_delta (c : ℝ) (n : ℕ) {η δ₁ δ₂ : ℝ}
    (hc : 0 < c) (hη : 0 < η) (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) :
    lanczosRelIterBound c n η δ₂ ≤ lanczosRelIterBound c n η δ₁ := by
  simp only [lanczosRelIterBound_def]
  refine min_le_min_left n (Nat.add_le_add_left (Nat.ceil_mono ?_) 1)
  rcases eq_or_ne n 0 with rfl | hn; · simp
  · have hδ₂ : 0 < δ₂ := hδ₁.trans_le hδ
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (div_le_div_of_nonneg_left
      (by positivity) (pow_pos hδ₁ 2) (pow_le_pow_left₀ hδ₁.le hδ 2))) (by positivity)

/-- Monotonicity of `lanczosRelIterBound` in the constant `c`. -/
theorem lanczosRelIterBound_mono_const {c₁ c₂ : ℝ} (n : ℕ) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    (η δ : ℝ) (hη : 0 < η) (hδ : 0 < δ) :
    lanczosRelIterBound c₁ n η δ ≤ lanczosRelIterBound c₂ n η δ := by
  simp only [lanczosRelIterBound_def]
  refine min_le_min_left n (Nat.add_le_add_left (Nat.ceil_mono ?_) 1)
  rcases eq_or_ne n 0 with rfl | hn; · simp
  · exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)) (sq_nonneg _))) (by positivity)

/-- Randomized Lanczos negative-curvature iteration budget
$\min(n, 1 + \lceil \frac{1}{2} \log(2.75\, n / \delta^2) \sqrt{\|H\| / \varepsilon} \rceil)$. -/
noncomputable def lanczosMinEigIterBound (n : ℕ) (normH ε δ : ℝ) : ℕ :=
  min n (1 + Nat.ceil (Real.log (2.75 * n / δ ^ 2) / 2 * Real.sqrt (normH / ε)))

/-- Definitional expansion of `PaperLib.Matrix.lanczosMinEigIterBound`. -/
theorem lanczosMinEigIterBound_def (n : ℕ) (normH ε δ : ℝ) : lanczosMinEigIterBound n normH ε δ =
    min n (1 + Nat.ceil (Real.log (2.75 * n / δ ^ 2) / 2 * Real.sqrt (normH / ε))) := by rfl

/-- Reduction of `lanczosMinEigIterBound` to `lanczosRelIterBound` at $c = 2.75$ and
$\eta = \varepsilon / (4 \|H\|)$ for $\|H\| > 0$, $\varepsilon > 0$, and $\delta > 0$. -/
theorem lanczosMinEigIterBound_eq_lanczosRelIterBound (n : ℕ) {normH ε δ : ℝ}
    (hnorm : 0 < normH) (hε : 0 < ε) (_hδ : 0 < δ) :
    lanczosMinEigIterBound n normH ε δ = lanczosRelIterBound 2.75 n (ε / (4 * normH)) δ := by
  rw [lanczosMinEigIterBound_def, lanczosRelIterBound_def, show 4 * Real.sqrt (ε / (4 * normH)) =
      2 / Real.sqrt (normH / ε) by
    rw [Real.sqrt_div hε.le, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two, Real.sqrt_div hnorm.le]
    field_simp [hε.ne', (Real.sqrt_pos.mpr hnorm).ne'], div_div_eq_mul_div, div_mul_eq_mul_div]

/-- The negative-curvature iteration budget never exceeds the ambient dimension $n$. -/
theorem lanczosMinEigIterBound_le_card (n : ℕ) (normH ε δ : ℝ) :
    lanczosMinEigIterBound n normH ε δ ≤ n := min_le_left _ _

/-- Monotonicity of `lanczosMinEigIterBound` with respect to the spectral-norm bound. -/
theorem lanczosMinEigIterBound_mono_norm (n : ℕ) {normH₁ normH₂ ε δ : ℝ}
    (h₀ : 0 ≤ normH₁) (h₁₂ : normH₁ ≤ normH₂) (hε : 0 < ε) (hδ : 0 < δ) :
    lanczosMinEigIterBound n normH₁ ε δ ≤ lanczosMinEigIterBound n normH₂ ε δ := by
  rcases eq_or_lt_of_le h₀ with rfl | hp₁
  · simp only [lanczosMinEigIterBound_def, zero_div, Real.sqrt_zero, mul_zero, Nat.ceil_zero]
    exact min_le_min_left n (Nat.add_le_add_left (Nat.zero_le _) 1)
  · have hp₂ : 0 < normH₂ := hp₁.trans_le h₁₂
    rw [lanczosMinEigIterBound_eq_lanczosRelIterBound n hp₁ hε hδ,
      lanczosMinEigIterBound_eq_lanczosRelIterBound n hp₂ hε hδ]
    exact lanczosRelIterBound_anti_eta 2.75 n (by norm_num) (by positivity)
      (div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)) hδ

/-- Antitonicity of `lanczosMinEigIterBound` with respect to the failure tolerance. -/
theorem lanczosMinEigIterBound_anti_delta (n : ℕ) {normH ε δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) (hnorm : 0 ≤ normH) (hε : 0 < ε) :
    lanczosMinEigIterBound n normH ε δ₂ ≤ lanczosMinEigIterBound n normH ε δ₁ := by
  rcases eq_or_lt_of_le hnorm with rfl | hp
  · simp [lanczosMinEigIterBound_def]
  · rw [lanczosMinEigIterBound_eq_lanczosRelIterBound n hp hε (hδ₁.trans_le hδ),
      lanczosMinEigIterBound_eq_lanczosRelIterBound n hp hε hδ₁]
    exact lanczosRelIterBound_anti_delta 2.75 n (by norm_num) (by positivity) hδ₁ hδ

end IterBounds

section RayleighPredAndOracle

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev Euc (J : Type*) := EuclideanSpace ℝ J
private noncomputable abbrev Sph (J : Type*) [Fintype J] := Metric.sphere (0 : EuclideanSpace ℝ J) 1

private lemma sphere_val_ne_zero {J : Type*} [Fintype J] (u : Sph J) : u.1 ≠ 0 := fun h0 ↦ by
  have h1 := mem_sphere_zero_iff_norm.mp u.2; rw [h0, norm_zero] at h1; exact zero_ne_one h1

/-- Threshold-parameterized Krylov Rayleigh-quotient predicate: existence of a unit vector
$v \in \mathcal{K}_N(H, u)$ satisfying $\langle v, H v \rangle \le \tau$. -/
def HasKrylovRayleighLe (H : Matrix I I ℝ) (τ : ℝ) (N : ℕ) (u : EuclideanSpace ℝ I) : Prop :=
  ∃ v ∈ krylovSubspace H.toEuclideanLin u N, ‖v‖ = 1 ∧ ⟪v, H.toEuclideanLin v⟫_ℝ ≤ τ

/-- Unfolding characterization of `PaperLib.Matrix.HasKrylovRayleighLe`. -/
theorem hasKrylovRayleighLe_iff {H : Matrix I I ℝ} {τ : ℝ} {N : ℕ} {u : EuclideanSpace ℝ I} :
    HasKrylovRayleighLe H τ N u ↔
      ∃ v ∈ krylovSubspace H.toEuclideanLin u N, ‖v‖ = 1 ∧ ⟪v, H.toEuclideanLin v⟫_ℝ ≤ τ :=
  Iff.rfl

/-- Monotonicity of `HasKrylovRayleighLe` in the Krylov subspace order $N$. -/
theorem HasKrylovRayleighLe.mono_step {H : Matrix I I ℝ} {τ : ℝ} {N₁ N₂ : ℕ}
    {u : EuclideanSpace ℝ I} (hN : N₁ ≤ N₂) (h : HasKrylovRayleighLe H τ N₁ u) :
    HasKrylovRayleighLe H τ N₂ u :=
  let ⟨v, hv, hn, hi⟩ := h; ⟨v, krylovSubspace_mono _ _ hN hv, hn, hi⟩

/-- Monotonicity of `HasKrylovRayleighLe` in the threshold $\tau$. -/
theorem HasKrylovRayleighLe.mono_threshold {H : Matrix I I ℝ} {τ₁ τ₂ : ℝ} {N : ℕ}
    {u : EuclideanSpace ℝ I} (hτ : τ₁ ≤ τ₂) (h : HasKrylovRayleighLe H τ₁ N u) :
    HasKrylovRayleighLe H τ₂ N u :=
  let ⟨v, hv, hn, hi⟩ := h; ⟨v, hv, hn, hi.trans hτ⟩

/-- Any nonzero vector $w \in \mathcal{K}_N(H, u)$ with $\langle w, H w \rangle \le \tau \|w\|^2$
normalizes to a witness for `HasKrylovRayleighLe H τ N u`. -/
theorem HasKrylovRayleighLe.of_inner_le {H : Matrix I I ℝ} {τ : ℝ} {N : ℕ}
    {u w : EuclideanSpace ℝ I} (hw : w ∈ krylovSubspace H.toEuclideanLin u N) (hne : w ≠ 0)
    (hHw : ⟪w, H.toEuclideanLin w⟫_ℝ ≤ τ * ‖w‖ ^ 2) : HasKrylovRayleighLe H τ N u := by
  have hp : 0 < ‖w‖ := norm_pos_iff.mpr hne
  refine ⟨‖w‖⁻¹ • w, Submodule.smul_mem _ _ hw, by simp [norm_smul, hp.ne'], ?_⟩
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hHw (by positivity)).trans_eq (by field_simp [hp.ne'])

/-- When $1 \le N$ and $\|u\| = 1$, $\langle u, H u \rangle \le \tau$ implies
`HasKrylovRayleighLe H τ N u`. -/
theorem hasKrylovRayleighLe_of_le_self {H : Matrix I I ℝ} {τ : ℝ} {N : ℕ}
    {u : EuclideanSpace ℝ I} (hN : 1 ≤ N) (hu : ‖u‖ = 1)
    (hle : ⟪u, H.toEuclideanLin u⟫_ℝ ≤ τ) : HasKrylovRayleighLe H τ N u :=
  ⟨u, mem_krylovSubspace_self hN, hu, hle⟩

/-- No unit vector lies in the order-$0$ Krylov subspace. -/
theorem not_hasKrylovRayleighLe_zero (H : Matrix I I ℝ) (τ : ℝ) (u : EuclideanSpace ℝ I) :
    ¬ HasKrylovRayleighLe H τ 0 u := by
  rintro ⟨v, hv, hnv, -⟩; simp [krylovSubspace_zero] at hv; simp [hv] at hnv

/-- No unit vector lies in the Krylov subspace generated by $u = 0$. -/
theorem not_hasKrylovRayleighLe_zero_vec (H : Matrix I I ℝ) (τ : ℝ) (N : ℕ) :
    ¬ HasKrylovRayleighLe H τ N 0 := by
  rintro ⟨v, hv, hnv, -⟩; simp [krylovSubspace_zero_right] at hv; simp [hv] at hnv

/-- Soundness of `HasKrylovRayleighLe`: any witness bounds $\lambda_{\min}(H) \le \tau$. -/
theorem minEigenvalue_le_of_hasKrylovRayleighLe [Nonempty I] {H : Matrix I I ℝ}
    (hH : H.IsHermitian) {τ : ℝ} {N : ℕ} {u : EuclideanSpace ℝ I}
    (h : HasKrylovRayleighLe H τ N u) : hH.minEigenvalue ≤ τ := by
  obtain ⟨v, -, hnv, hle⟩ := h
  have hmin := hH.minEigenvalue_mul_norm_sq_le_re_inner v
  rw [hnv, one_pow, mul_one, RCLike.re_to_real] at hmin; exact hmin.trans hle

/-- Minimum Krylov Rayleigh quotient (minimum Ritz value) over $\mathcal{K}_N(H, u)$. -/
noncomputable def krylovMinRayleigh (H : Matrix I I ℝ) (N : ℕ) (u : EuclideanSpace ℝ I) : ℝ :=
  sInf {r : ℝ | ∃ v ∈ krylovSubspace H.toEuclideanLin u N, ‖v‖ = 1 ∧ ⟪v, H.toEuclideanLin v⟫_ℝ = r}

/-- Definitional unfolding of `PaperLib.Matrix.krylovMinRayleigh`. -/
theorem krylovMinRayleigh_def (H : Matrix I I ℝ) (N : ℕ) (u : EuclideanSpace ℝ I) :
    krylovMinRayleigh H N u = sInf {r : ℝ | ∃ v ∈ krylovSubspace H.toEuclideanLin u N,
      ‖v‖ = 1 ∧ ⟪v, H.toEuclideanLin v⟫_ℝ = r} := by rfl

private lemma krylovSphere_isCompact (H : Matrix I I ℝ) (N : ℕ) (u : EuclideanSpace ℝ I) :
    IsCompact {v : EuclideanSpace ℝ I | v ∈ krylovSubspace H.toEuclideanLin u N ∧ ‖v‖ = 1} := by
  rw [show {v : EuclideanSpace ℝ I | v ∈ krylovSubspace H.toEuclideanLin u N ∧ ‖v‖ = 1} =
    Metric.sphere (0 : EuclideanSpace ℝ I) 1 ∩ (krylovSubspace H.toEuclideanLin u N : Set _) by
    ext v; simp [and_comm]]
  exact (isCompact_sphere (0 : EuclideanSpace ℝ I) 1).inter_right
    (krylovSubspace H.toEuclideanLin u N).isClosed_of_finiteDimensional

private lemma bddBelow_krylovRayleigh (H : Matrix I I ℝ) (N : ℕ) (u : EuclideanSpace ℝ I) :
    BddBelow {r : ℝ | ∃ v ∈ krylovSubspace H.toEuclideanLin u N,
      ‖v‖ = 1 ∧ ⟪v, H.toEuclideanLin v⟫_ℝ = r} := by
  rw [show {r : ℝ | ∃ v ∈ krylovSubspace H.toEuclideanLin u N, ‖v‖ = 1 ∧
      ⟪v, H.toEuclideanLin v⟫_ℝ = r} = (fun v : EuclideanSpace ℝ I ↦ ⟪v, H.toEuclideanLin v⟫_ℝ) ''
      {v : EuclideanSpace ℝ I | v ∈ krylovSubspace H.toEuclideanLin u N ∧ ‖v‖ = 1} by
    ext r; simp [and_assoc]]
  exact ((krylovSphere_isCompact H N u).image
    (continuous_id.inner H.toEuclideanLin.continuous_of_finiteDimensional)).bddBelow

/-- For $1 \le N$ and $u \neq 0$, `krylovMinRayleigh H N u` is attained in $\mathcal{K}_N(H, u)$. -/
theorem exists_mem_krylovSubspace_norm_eq_one_inner_eq_krylovMinRayleigh
    (H : Matrix I I ℝ) {N : ℕ} (hN : 1 ≤ N) {u : EuclideanSpace ℝ I} (hu : u ≠ 0) :
    ∃ v ∈ krylovSubspace H.toEuclideanLin u N,
      ‖v‖ = 1 ∧ ⟪v, H.toEuclideanLin v⟫_ℝ = krylovMinRayleigh H N u := by
  let S : Set (EuclideanSpace ℝ I) := {v | v ∈ krylovSubspace H.toEuclideanLin u N ∧ ‖v‖ = 1}
  have hS_ne : S.Nonempty := ⟨‖u‖⁻¹ • u, Submodule.smul_mem _ _ (mem_krylovSubspace_self hN),
    by simp [norm_smul, (norm_pos_iff.mpr hu).ne']⟩
  have hcont : ContinuousOn (fun v : EuclideanSpace ℝ I ↦ ⟪v, H.toEuclideanLin v⟫_ℝ) S :=
    (continuous_id.inner H.toEuclideanLin.continuous_of_finiteDimensional).continuousOn
  obtain ⟨v, hvS, hvmin⟩ := (krylovSphere_isCompact H N u).exists_isMinOn hS_ne hcont
  refine ⟨v, hvS.1, hvS.2, le_antisymm
    (le_csInf ⟨_, ⟨v, hvS.1, hvS.2, rfl⟩⟩ fun r ⟨w, hwK, hwn, hr⟩ ↦ hr ▸ hvmin ⟨hwK, hwn⟩)
    (csInf_le (bddBelow_krylovRayleigh H N u) ⟨v, hvS.1, hvS.2, rfl⟩)⟩

/-- Every unit vector $v \in \mathcal{K}_N(H, u)$ bounds `krylovMinRayleigh H N u ≤ ⟪v, H v⟫`. -/
theorem krylovMinRayleigh_le_of_mem {H : Matrix I I ℝ} {N : ℕ} {u v : EuclideanSpace ℝ I}
    (hv : v ∈ krylovSubspace H.toEuclideanLin u N) (hn : ‖v‖ = 1) :
    krylovMinRayleigh H N u ≤ ⟪v, H.toEuclideanLin v⟫_ℝ :=
  csInf_le (bddBelow_krylovRayleigh H N u) ⟨v, hv, hn, rfl⟩

/-- For $1 \le N$ and $u \neq 0$, `HasKrylovRayleighLe H τ N u ↔ krylovMinRayleigh H N u ≤ τ`. -/
theorem hasKrylovRayleighLe_iff_krylovMinRayleigh_le (H : Matrix I I ℝ) (τ : ℝ)
    {N : ℕ} (hN : 1 ≤ N) {u : EuclideanSpace ℝ I} (hu : u ≠ 0) :
    HasKrylovRayleighLe H τ N u ↔ krylovMinRayleigh H N u ≤ τ := by
  refine ⟨fun ⟨v, hv, hnv, hle⟩ ↦ (krylovMinRayleigh_le_of_mem hv hnv).trans hle, fun hle ↦ ?_⟩
  obtain ⟨v, hv, hnv, heq⟩ :=
    exists_mem_krylovSubspace_norm_eq_one_inner_eq_krylovMinRayleigh H hN hu
  exact ⟨v, hv, hnv, heq.trans_le hle⟩

/-- Antitonicity of `krylovMinRayleigh` in the Krylov subspace order $N$ ($1 \le N_1 \le N_2$). -/
theorem krylovMinRayleigh_antitone (H : Matrix I I ℝ) {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N₂)
    {u : EuclideanSpace ℝ I} (hu : u ≠ 0) :
    krylovMinRayleigh H N₂ u ≤ krylovMinRayleigh H N₁ u := by
  obtain ⟨v, hv, hnv, heq⟩ :=
    exists_mem_krylovSubspace_norm_eq_one_inner_eq_krylovMinRayleigh H hN₁ hu
  rw [← heq]; exact krylovMinRayleigh_le_of_mem (krylovSubspace_mono _ _ hN hv) hnv

/-- Lower bound for `krylovMinRayleigh`: $\lambda_{\min}(H) \le \theta_{\min}^{(N)}(H, u)$. -/
theorem minEigenvalue_le_krylovMinRayleigh [Nonempty I] {H : Matrix I I ℝ}
    (hH : H.IsHermitian) {N : ℕ} (hN : 1 ≤ N) {u : EuclideanSpace ℝ I} (hu : u ≠ 0) :
    hH.minEigenvalue ≤ krylovMinRayleigh H N u := by
  obtain ⟨v, hv, hnv, heq⟩ :=
    exists_mem_krylovSubspace_norm_eq_one_inner_eq_krylovMinRayleigh H hN hu
  rw [← heq]; exact minEigenvalue_le_of_hasKrylovRayleighLe hH ⟨v, hv, hnv, le_rfl⟩

/-- Upper bound for `krylovMinRayleigh`: $\theta_{\min}^{(N)}(H, u) \le \lambda_{\max}(H)$. -/
theorem krylovMinRayleigh_le_maxEigenvalue [Nonempty I] {H : Matrix I I ℝ}
    (hH : H.IsHermitian) {N : ℕ} (hN : 1 ≤ N) {u : EuclideanSpace ℝ I} (hu : u ≠ 0) :
    krylovMinRayleigh H N u ≤ hH.maxEigenvalue := by
  obtain ⟨v, -, hnv, heq⟩ :=
    exists_mem_krylovSubspace_norm_eq_one_inner_eq_krylovMinRayleigh H hN hu
  rw [← heq]; have hmax := hH.re_inner_le_maxEigenvalue_mul_norm_sq v
  rw [hnv, one_pow, mul_one, RCLike.re_to_real] at hmax; exact hmax

/-- Unit vector $v \in \mathcal{K}_N(H, u)$ with $\langle v, H v \rangle \le -\varepsilon / 2$. -/
def HasKrylovNegCurvDir (H : Matrix I I ℝ) (ε : ℝ) (N : ℕ) (u : EuclideanSpace ℝ I) : Prop :=
  HasKrylovRayleighLe H (-ε / 2) N u

/-- Unfolding characterization of `PaperLib.Matrix.HasKrylovNegCurvDir`. -/
theorem hasKrylovNegCurvDir_iff {H : Matrix I I ℝ} {ε : ℝ} {N : ℕ} {u : EuclideanSpace ℝ I} :
    HasKrylovNegCurvDir H ε N u ↔
      ∃ v ∈ krylovSubspace H.toEuclideanLin u N, ‖v‖ = 1 ∧ ⟪v, H.toEuclideanLin v⟫_ℝ ≤ -ε / 2 :=
  Iff.rfl

/-- Monotonicity of `HasKrylovNegCurvDir` in the Krylov subspace order $N$. -/
theorem HasKrylovNegCurvDir.mono {H : Matrix I I ℝ} {ε : ℝ} {N₁ N₂ : ℕ} {u : EuclideanSpace ℝ I}
    (hN : N₁ ≤ N₂) (h : HasKrylovNegCurvDir H ε N₁ u) : HasKrylovNegCurvDir H ε N₂ u :=
  HasKrylovRayleighLe.mono_step hN h

/-- Generalized Krylov Rayleigh-quotient oracle on $\mathbb{S}(\mathbb{R}^I)$. -/
noncomputable def krylovRayleighOracle (H : Matrix I I ℝ) (τ : ℝ) (N : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ I) 1) : Option (EuclideanSpace ℝ I) :=
  by classical exact if h : HasKrylovRayleighLe H τ N u.1 then some (Exists.choose
      (hasKrylovRayleighLe_iff.mp h)) else none

/-- Definitional expansion of `PaperLib.Matrix.krylovRayleighOracle`. -/
theorem krylovRayleighOracle_def (H : Matrix I I ℝ) (τ : ℝ) (N : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ I) 1) : krylovRayleighOracle H τ N u =
      by classical exact if h : HasKrylovRayleighLe H τ N u.1 then some (Exists.choose
          (hasKrylovRayleighLe_iff.mp h)) else none := by rfl

/-- Failure characterization for `krylovRayleighOracle`. -/
@[simp, grind =] theorem krylovRayleighOracle_eq_none_iff {H : Matrix I I ℝ} {τ : ℝ} {N : ℕ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ I) 1} :
    krylovRayleighOracle H τ N u = none ↔ ¬ HasKrylovRayleighLe H τ N u.1 := by
  rw [krylovRayleighOracle_def]; split_ifs with h <;> simp [h]

/-- Success characterization for `krylovRayleighOracle`. -/
@[simp, grind =] theorem krylovRayleighOracle_isSome_iff {H : Matrix I I ℝ} {τ : ℝ} {N : ℕ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ I) 1} :
    (krylovRayleighOracle H τ N u).isSome ↔ HasKrylovRayleighLe H τ N u.1 := by
  rw [krylovRayleighOracle_def]; split_ifs with h <;> simp [h]

/-- Any `v` returned by `krylovRayleighOracle H τ N u` is unit in $\mathcal{K}_N(H, u)$ with
$\langle v, H v \rangle \le \tau$. -/
theorem krylovRayleighOracle_some_spec {H : Matrix I I ℝ} {τ : ℝ} {N : ℕ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ I) 1} {v : EuclideanSpace ℝ I}
    (hv : krylovRayleighOracle H τ N u = some v) :
    v ∈ krylovSubspace H.toEuclideanLin u.1 N ∧ ‖v‖ = 1 ∧ ⟪v, H.toEuclideanLin v⟫_ℝ ≤ τ := by
  rw [krylovRayleighOracle_def] at hv; split_ifs at hv with h
  rw [Option.some.injEq] at hv; exact hv ▸ Exists.choose_spec (hasKrylovRayleighLe_iff.mp h)

/-- Randomized Lanczos negative-curvature oracle at $u \in \mathbb{S}(\mathbb{R}^I)$. -/
noncomputable def lanczosMinEigOracle (H : Matrix I I ℝ) (ε δ : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ I) 1) : Option (EuclideanSpace ℝ I) :=
  krylovRayleighOracle H (-ε / 2) (lanczosMinEigIterBound (Fintype.card I) ‖H‖ ε δ) u

/-- Definitional expansion of `PaperLib.Matrix.lanczosMinEigOracle`. -/
theorem lanczosMinEigOracle_def (H : Matrix I I ℝ) (ε δ : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ I) 1) : lanczosMinEigOracle H ε δ u =
      krylovRayleighOracle H (-ε / 2) (lanczosMinEigIterBound (Fintype.card I) ‖H‖ ε δ) u := by
  rfl

/-- Failure characterization for `lanczosMinEigOracle`. -/
@[simp, grind =] theorem lanczosMinEigOracle_eq_none_iff {H : Matrix I I ℝ} {ε δ : ℝ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ I) 1} : lanczosMinEigOracle H ε δ u = none ↔
      ¬ HasKrylovNegCurvDir H ε (lanczosMinEigIterBound (Fintype.card I) ‖H‖ ε δ) u.1 := by
  rw [lanczosMinEigOracle_def, krylovRayleighOracle_eq_none_iff]; rfl

/-- Success characterization for `lanczosMinEigOracle`. -/
@[simp, grind =] theorem lanczosMinEigOracle_isSome_iff {H : Matrix I I ℝ} {ε δ : ℝ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ I) 1} : (lanczosMinEigOracle H ε δ u).isSome ↔
      HasKrylovNegCurvDir H ε (lanczosMinEigIterBound (Fintype.card I) ‖H‖ ε δ) u.1 := by
  rw [lanczosMinEigOracle_def, krylovRayleighOracle_isSome_iff]; rfl

/-- Any `v` returned by `lanczosMinEigOracle` is unit in the order-$N$ Krylov subspace with
$\langle v, H v \rangle \le -\varepsilon / 2$. -/
theorem lanczosMinEigOracle_some_spec {H : Matrix I I ℝ} {ε δ : ℝ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ I) 1} {v : EuclideanSpace ℝ I}
    (hv : lanczosMinEigOracle H ε δ u = some v) :
    v ∈ krylovSubspace H.toEuclideanLin u.1 (lanczosMinEigIterBound (Fintype.card I) ‖H‖ ε δ) ∧
      ‖v‖ = 1 ∧ ⟪v, H.toEuclideanLin v⟫_ℝ ≤ -ε / 2 :=
  krylovRayleighOracle_some_spec (by simpa [lanczosMinEigOracle_def] using hv)

private noncomputable def krylovComb (H : Matrix I I ℝ) (N : ℕ) (u : Euc I) (c : Euc (Fin N)) :
    Euc I := ∑ j : Fin N, c j • (H.toEuclideanLin ^ (j : ℕ)) u

private lemma krylovComb_smul (H : Matrix I I ℝ) (N : ℕ) (u : Euc I) (r : ℝ) (c : Euc (Fin N)) :
    krylovComb H N u (r • c) = r • krylovComb H N u c := by
  simp only [krylovComb, PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private lemma continuous_krylovComb (H : Matrix I I ℝ) (N : ℕ) :
    Continuous (fun p : Euc I × Euc (Fin N) ↦ krylovComb H N p.1 p.2) := by
  have := fun j : Fin N ↦ (H.toEuclideanLin ^ (j : ℕ)).continuous_of_finiteDimensional
  have : ∀ j : Fin N, Continuous (fun c : Euc (Fin N) ↦ c.ofLp j) := PiLp.continuous_apply 2 _
  unfold krylovComb; fun_prop

private lemma mem_krylov_iff_comb (H : Matrix I I ℝ) (N : ℕ) (u v : Euc I) :
    v ∈ krylovSubspace H.toEuclideanLin u N ↔ ∃ c : Euc (Fin N), krylovComb H N u c = v := by
  refine ⟨fun hv ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · let L : Euc (Fin N) →ₗ[ℝ] Euc I := ⟨⟨krylovComb H N u, fun _ _ ↦ by
        simp only [krylovComb, PiLp.add_apply, add_smul, Finset.sum_add_distrib]⟩,
      fun _ _ ↦ by simp [krylovComb_smul]⟩
    change v ∈ LinearMap.range L; rw [krylovSubspace_def] at hv
    refine Submodule.span_le.mpr ?_ hv; rintro _ ⟨j, hj, rfl⟩
    exact ⟨EuclideanSpace.single ⟨j, hj⟩ 1, by simp [L, krylovComb, PiLp.single_apply]⟩
  · rw [← hc, krylovComb]; exact (krylovSubspace H.toEuclideanLin u N).sum_mem (t := Finset.univ)
      fun (j : Fin N) _ ↦ (krylovSubspace H.toEuclideanLin u N).smul_mem (c j)
        (pow_apply_mem_krylovSubspace H.toEuclideanLin u j.isLt)

private lemma hasKrylovRayleighLe_iff_sphere (H : Matrix I I ℝ) (τ : ℝ) (N : ℕ) (u : Euc I) :
    HasKrylovRayleighLe H τ N u ↔ ∃ m : ℕ, ∃ c : Sph (Fin N),
      (m + 1 : ℝ)⁻¹ ≤ ‖krylovComb H N u c.1‖ ∧
        ⟪krylovComb H N u c.1, H.toEuclideanLin (krylovComb H N u c.1)⟫_ℝ ≤
          τ * ‖krylovComb H N u c.1‖ ^ 2 := by
  refine ⟨fun h ↦ ?_, fun ⟨_, c, hlo, hi⟩ ↦ HasKrylovRayleighLe.of_inner_le
    ((mem_krylov_iff_comb H N u _).mpr ⟨c.1, rfl⟩)
    (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hlo)) hi⟩
  obtain ⟨v, hv, hn, hi⟩ := hasKrylovRayleighLe_iff.mp h
  obtain ⟨d, hd⟩ := (mem_krylov_iff_comb H N u v).mp hv
  have hd0 : d ≠ 0 := fun h0 ↦ by
    rw [h0] at hd; simp only [krylovComb, PiLp.zero_apply, zero_smul, Finset.sum_const_zero] at hd
    rw [← hd, norm_zero] at hn; exact zero_ne_one hn
  have hdp : 0 < ‖d‖ := norm_pos_iff.mpr hd0
  have hwc : krylovComb H N u (‖d‖⁻¹ • d) = ‖d‖⁻¹ • v := by rw [krylovComb_smul, hd]
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (inv_pos.mpr hdp)
  refine ⟨m, ⟨‖d‖⁻¹ • d, by simp [norm_smul, hd0]⟩, ?_, ?_⟩
  · rw [hwc, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdp.le), hn, mul_one]
    simpa only [one_div] using hm.le
  · rw [hwc, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdp.le), hn, mul_one, map_smul,
      real_inner_smul_left, real_inner_smul_right]; nlinarith [sq_nonneg ‖d‖⁻¹]

/-- Borel measurability of `{u | HasKrylovRayleighLe H τ N u.1}` on the unit sphere. -/
theorem measurableSet_hasKrylovRayleighLe (H : Matrix I I ℝ) (τ : ℝ) (N : ℕ) : MeasurableSet
    {u : Metric.sphere (0 : EuclideanSpace ℝ I) 1 | HasKrylovRayleighLe H τ N u.1} := by
  let Φ : Sph I × Sph (Fin N) → Euc I := fun p ↦ krylovComb H N p.1.1 p.2.1
  have hΦ : Continuous Φ :=
    (continuous_krylovComb H N).comp (continuous_subtype_val.prodMap continuous_subtype_val)
  let K : ℕ → Set (Sph I × Sph (Fin N)) := fun m ↦
    {p | (m + 1 : ℝ)⁻¹ ≤ ‖Φ p‖ ∧ ⟪Φ p, H.toEuclideanLin (Φ p)⟫_ℝ ≤ τ * ‖Φ p‖ ^ 2}
  rw [show {u : Sph I | HasKrylovRayleighLe H τ N u.1} = ⋃ m : ℕ, Prod.fst '' K m by
    ext u; simp only [Set.mem_ofPred_eq, hasKrylovRayleighLe_iff_sphere, Set.mem_iUnion,
      Set.mem_image, Prod.exists, K, Φ]
    exact ⟨fun ⟨m, c, h⟩ ↦ ⟨m, u, c, h, rfl⟩, fun ⟨m, _, c, h, rfl⟩ ↦ ⟨m, c, h⟩⟩]
  exact MeasurableSet.iUnion fun m ↦ (((isClosed_le continuous_const hΦ.norm).inter
    (isClosed_le (hΦ.inner (H.toEuclideanLin.continuous_of_finiteDimensional.comp hΦ))
      (continuous_const.mul (hΦ.norm.pow 2)))).isCompact.image
    continuous_fst).isClosed.measurableSet

/-- Borel measurability of `{u | ¬ HasKrylovRayleighLe H τ N u.1}` on the unit sphere. -/
theorem measurableSet_not_hasKrylovRayleighLe (H : Matrix I I ℝ) (τ : ℝ) (N : ℕ) : MeasurableSet
    {u : Metric.sphere (0 : EuclideanSpace ℝ I) 1 | ¬ HasKrylovRayleighLe H τ N u.1} := by
  simpa only [Set.compl_ofPred] using (measurableSet_hasKrylovRayleighLe H τ N).compl

/-- Borel measurability of sublevel sets `{u | krylovMinRayleigh H N u.1 ≤ τ}` for `1 ≤ N`. -/
theorem measurableSet_krylovMinRayleigh_le (H : Matrix I I ℝ) (τ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    MeasurableSet {u : Metric.sphere (0 : EuclideanSpace ℝ I) 1 |
      krylovMinRayleigh H N u.1 ≤ τ} := by
  rw [show {u : Sph I | krylovMinRayleigh H N u.1 ≤ τ} = {u : Sph I | HasKrylovRayleighLe H τ N u.1}
    by ext u; exact (hasKrylovRayleighLe_iff_krylovMinRayleigh_le
      H τ hN (sphere_val_ne_zero u)).symm]
  exact measurableSet_hasKrylovRayleighLe H τ N

/-- Borel measurability of `u ↦ krylovMinRayleigh H N u.1` on the unit sphere for `1 ≤ N`. -/
theorem measurable_krylovMinRayleigh (H : Matrix I I ℝ) {N : ℕ} (hN : 1 ≤ N) :
    Measurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ I) 1 ↦ krylovMinRayleigh H N u.1) :=
  measurable_of_Iic fun τ ↦ by
    simpa only [Set.preimage, Set.mem_Iic] using measurableSet_krylovMinRayleigh_le H τ hN

/-- Borel measurability of `{u | krylovRayleighOracle H τ N u = none}` on the unit sphere. -/
theorem measurableSet_krylovRayleighOracle_eq_none (H : Matrix I I ℝ) (τ : ℝ) (N : ℕ) :
    MeasurableSet {u : Metric.sphere (0 : EuclideanSpace ℝ I) 1 |
      krylovRayleighOracle H τ N u = none} := by
  simp only [krylovRayleighOracle_eq_none_iff]; exact measurableSet_not_hasKrylovRayleighLe H τ N

/-- Borel measurability of `{u | lanczosMinEigOracle H ε δ u = none}` on the unit sphere. -/
theorem measurableSet_lanczosMinEigOracle_eq_none (H : Matrix I I ℝ) (ε δ : ℝ) : MeasurableSet
    {u : Metric.sphere (0 : EuclideanSpace ℝ I) 1 | lanczosMinEigOracle H ε δ u = none} := by
  simp only [lanczosMinEigOracle_eq_none_iff]; exact measurableSet_not_hasKrylovRayleighLe H _ _

end RayleighPredAndOracle

/-! ### 4. Kuczyński–Woźniakowski Chebyshev High-Probability Bounds -/

section HighProbability

open Real ENNReal

private noncomputable def chebQ : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C 4 * X - C 1
  | m + 2 => (C 4 * X - C 2) * chebQ (m + 1) - chebQ m

private lemma natDeg_lin (a b : ℝ) : (C a * X - C b).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) (by simp))

private lemma chebQ_natDegree_le : ∀ m : ℕ, (chebQ m).natDegree ≤ m
  | 0 => by simp [chebQ]
  | 1 => natDeg_lin 4 1
  | m + 2 => by
    have := chebQ_natDegree_le (m + 1); have := chebQ_natDegree_le m; have := natDeg_lin 4 2
    exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))

private lemma chebQ_cos :
    ∀ (m : ℕ) (θ : ℝ), (chebQ m).eval (cos θ ^ 2) * sin θ = sin ((2 * (m : ℝ) + 1) * θ)
  | 0, θ => by simp [chebQ]
  | 1, θ => by
    simp only [chebQ, eval_sub, eval_mul, eval_C, eval_X, Nat.cast_one]
    rw [show (2 * (1 : ℝ) + 1) * θ = 2 * θ + θ by ring, sin_add, sin_two_mul, cos_two_mul]; ring
  | m + 2, θ => by
    have ih1 := chebQ_cos (m + 1) θ; have ih0 := chebQ_cos m θ
    simp only [chebQ, eval_sub, eval_mul, eval_C, eval_X, sub_mul, mul_assoc, ih1, ih0]
    set A := (2 * ((m + 1 : ℕ) : ℝ) + 1) * θ
    rw [show (2 * (m : ℝ) + 1) * θ = A - 2 * θ by dsimp [A]; push_cast; ring,
      show (2 * ((m + 2 : ℕ) : ℝ) + 1) * θ = A + 2 * θ by dsimp [A]; push_cast; ring,
      sin_add, sin_sub, cos_two_mul]; ring

private lemma chebQ_cosh :
    ∀ (m : ℕ) (φ : ℝ), (chebQ m).eval (cosh φ ^ 2) * sinh φ = sinh ((2 * (m : ℝ) + 1) * φ)
  | 0, φ => by simp [chebQ]
  | 1, φ => by
    simp only [chebQ, eval_sub, eval_mul, eval_C, eval_X, Nat.cast_one]
    rw [show (2 * (1 : ℝ) + 1) * φ = 2 * φ + φ by ring, sinh_add, sinh_two_mul, cosh_two_mul,
      show sinh φ ^ 2 = cosh φ ^ 2 - 1 by linarith [cosh_sq_sub_sinh_sq φ]]; ring
  | m + 2, φ => by
    have ih1 := chebQ_cosh (m + 1) φ; have ih0 := chebQ_cosh m φ
    simp only [chebQ, eval_sub, eval_mul, eval_C, eval_X, sub_mul, mul_assoc, ih1, ih0]
    set A := (2 * ((m + 1 : ℕ) : ℝ) + 1) * φ
    rw [show (2 * (m : ℝ) + 1) * φ = A - 2 * φ by dsimp [A]; push_cast; ring,
      show (2 * ((m + 2 : ℕ) : ℝ) + 1) * φ = A + 2 * φ by dsimp [A]; push_cast; ring,
      sinh_add, sinh_sub, show cosh (2 * φ) = 2 * cosh φ ^ 2 - 1 by
        linarith [cosh_two_mul φ, cosh_sq_sub_sinh_sq φ]]; ring

private lemma repr_sum_smul {I : Type*} [Fintype I] (b : OrthonormalBasis I ℝ (Euc I))
    (z : I → ℝ) (i : I) : (b.repr (∑ j : I, z j • b j)).ofLp i = z i := by
  rw [b.repr_apply_apply]; exact inner_basis_sum b z i

private lemma repr_aeval {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ (Euc I)}
    {f : _root_.Module.End ℝ (Euc I)} {μ : I → ℝ} (hf : ∀ i, f (b i) = μ i • b i)
    (p : ℝ[X]) (u : Euc I) (i : I) :
    (b.repr (aeval f p u)).ofLp i = p.eval (μ i) * (b.repr u).ofLp i := by
  have hpow : ∀ (k : ℕ) (j : I), (f ^ k) (b j) = μ j ^ k • b j := fun k j ↦ Nat.rec (by simp)
    (fun k ih ↦ by rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hf, smul_smul, ← pow_succ]) k
  have hbasis : ∀ j : I, aeval f p (b j) = p.eval (μ j) • b j := fun j ↦
    Polynomial.induction_on' p (fun p q hp hq ↦ by simp [map_add, hp, hq, add_smul])
      (fun k a ↦ by rw [aeval_monomial, eval_monomial, mul_apply_eq_comp, hpow,
        Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self, smul_smul])
  have hexp : aeval f p u = ∑ j : I, ((b.repr u).ofLp j * p.eval (μ j)) • b j :=
    (congr_arg (aeval f p) (b.sum_repr u).symm).trans (by
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hbasis j, smul_smul])
  rw [hexp, repr_sum_smul, mul_comm]

private lemma eigenvectorBasis_apply {I : Type*} [Fintype I] [DecidableEq I] {H : Matrix I I ℝ}
    (hH : H.IsHermitian) (i : I) :
    H.toEuclideanLin (hH.eigenvectorBasis i) = hH.eigenvalues i • hH.eigenvectorBasis i := by
  ext j; rw [← toEuclideanCLM_apply (𝕜 := ℝ), toEuclideanCLM_apply_apply]
  exact congr_fun (hH.mulVec_eigenvectorBasis i) j

private lemma sqrt_le_Phi {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    sqrt γ ≤ log ((1 + sqrt γ) / sqrt (1 - γ)) := by
  set s := sqrt γ; have hs₀ : 0 < s := sqrt_pos.mpr hγ₀
  have hs₁ : s < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hγ₀.le hγ₁
  have hs_sq : s ^ 2 = γ := sq_sqrt hγ₀.le
  let g : ℝ → ℝ := fun t ↦ (1 + t) * exp (-(2 * t)) - (1 - t)
  have hg_d : ∀ t, HasDerivAt g (1 - (1 + 2 * t) * exp (-(2 * t))) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun x : ℝ ↦ exp (-(2 * x))) (exp (-(2 * t)) * (-2)) t := by
      simpa using (((hasDerivAt_id t).const_mul 2).neg).exp
    have h3 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
    convert (h1.mul h2).sub h3 using 1; ring
  have hg_m : Monotone g := monotone_of_deriv_nonneg (fun t ↦ (hg_d t).differentiableAt) fun t ↦ by
    rw [(hg_d t).deriv]; have hlt : 1 + 2 * t ≤ exp (2 * t) := by linarith [add_one_le_exp (2 * t)]
    have hp : (1 + 2 * t) * exp (-(2 * t)) ≤ 1 := (mul_le_mul_of_nonneg_right hlt
      (exp_nonneg _)).trans_eq (by rw [← exp_add, add_neg_cancel, exp_zero])
    linarith
  have hgs : 0 ≤ g s := by simpa [g] using hg_m hs₀.le
  have hmul : (1 - s) * exp (2 * s) ≤ 1 + s := by
    have h : (1 - s) * exp (2 * s) ≤ (1 + s) * (exp (-(2 * s)) * exp (2 * s)) := by
      nlinarith [exp_pos (2 * s)]
    rwa [← exp_add, neg_add_cancel, exp_zero, mul_one] at h
  have hbd : exp (2 * s) ≤ ((1 + s) / sqrt (1 - γ)) ^ 2 := by
    rw [div_pow, sq_sqrt (by linarith), show 1 - γ = (1 - s) * (1 + s) by nlinarith,
      le_div_iff₀ (mul_pos (sub_pos.mpr hs₁) (by linarith))]; nlinarith
  have hlog := log_le_log (exp_pos _) hbd; rw [log_exp, log_pow, Nat.cast_ofNat] at hlog; linarith

private lemma rayleighLe_of_repr_ne_zero {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℝ} {τ : ℝ} {b : OrthonormalBasis I ℝ (Euc I)} {lam : I → ℝ}
    (hHb : ∀ i : I, H.toEuclideanLin (b i) = lam i • b i) {i₀ : I} (hl0 : lam i₀ ≤ τ)
    {u : Euc I} (hne : ⟪b i₀, u⟫_ℝ ≠ 0) : HasKrylovRayleighLe H τ (Fintype.card I) u := by
  have hnp : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i₀⟩
  let S : Finset ℝ := (Finset.univ.filter (fun i : I ↦ lam i ≠ lam i₀)).image lam
  have hSc : S.card < Fintype.card I := Finset.card_image_le.trans_lt
    ((Finset.card_le_card (s := Finset.univ.filter (fun i : I ↦ lam i ≠ lam i₀))
      (fun i hi ↦ Finset.mem_erase.mpr ⟨fun h ↦
        (Finset.mem_filter.mp hi).2 (h ▸ rfl), Finset.mem_univ i⟩)).trans_lt
      ((Finset.card_erase_of_mem (Finset.mem_univ i₀)).trans_lt (Nat.sub_lt hnp zero_lt_one)))
  let p : ℝ[X] := ∏ s ∈ S, (X - C s); set w := aeval H.toEuclideanLin p u
  have hpd : p ∈ degreeLT ℝ (Fintype.card I) := by
    rw [mem_degreeLT]; have hnat : p.natDegree = S.card := by
      rw [natDegree_prod_of_monic _ _ fun s _ ↦ monic_X_sub_C s]; simp
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (hnat ▸ hSc))
  have hp0 : p.eval (lam i₀) ≠ 0 := by
    rw [eval_prod]; refine Finset.prod_ne_zero_iff.mpr fun s hs ↦ ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
    simpa using sub_ne_zero.mpr (Finset.mem_filter.mp hj).2.symm
  have hwr : ∀ i : I, (b.repr w).ofLp i =
      if lam i = lam i₀ then p.eval (lam i₀) * (b.repr u).ofLp i else 0 := fun i ↦ by
    rw [repr_aeval hHb p u i]; split_ifs with hli
    · rw [hli]
    · rw [eval_prod, Finset.prod_eq_zero (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, hli⟩, rfl⟩) (by simp), zero_mul]
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have hthis := hwr i₀; simp only [↓reduceIte, hw0, map_zero, PiLp.zero_apply] at hthis
    rw [b.repr_apply_apply] at hthis; exact mul_ne_zero hp0 hne hthis.symm
  refine HasKrylovRayleighLe.of_inner_le (mem_krylovSubspace_iff_exists_degreeLT.mpr ⟨p, hpd, rfl⟩)
    hw_ne ?_
  rw [show H.toEuclideanLin w = lam i₀ • w by
      apply b.repr.injective; ext i; have h1 := repr_aeval hHb X w i
      simp only [aeval_X, eval_X, map_smul, PiLp.smul_apply, smul_eq_mul] at h1 ⊢
      rw [h1, hwr i]; split_ifs with hli <;> simp [hli],
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right hl0 (sq_nonneg _)

private lemma exists_angle_rayleighLe {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {H : Matrix I I ℝ} (hH : H.IsHermitian) (k : ℕ) {b : OrthonormalBasis I ℝ (Euc I)}
    {lam : I → ℝ} (hHb : ∀ i : I, H.toEuclideanLin (b i) = lam i • b i)
    {i₀ : I} (hmin : lam i₀ = hH.minEigenvalue)
    {τ : ℝ} (hlo : hH.minEigenvalue < τ) (hhi : τ < hH.maxEigenvalue)
    (hle_max : ∀ i : I, lam i ≤ hH.maxEigenvalue) :
    let γ := (τ - hH.minEigenvalue) / (hH.maxEigenvalue - hH.minEigenvalue)
    let φ := log ((1 + sqrt γ) / sqrt (1 - γ))
    ∀ u : Sph I, 1 / cosh ((2 * (k : ℝ) + 1) * φ) < |⟪b i₀, u.1⟫_ℝ| →
      HasKrylovRayleighLe H τ (1 + k) u.1 := by
  intro γ φ u hgt; let B := hH.maxEigenvalue; let M : Matrix I I ℝ := B • (1 : Matrix I I ℝ) - H
  have hM_lin : M.toEuclideanLin = B • (1 : _root_.Module.End ℝ (Euc I)) - H.toEuclideanLin := by
    have h1 : (1 : Matrix I I ℝ).toEuclideanLin = 1 := by
      ext v j; rw [← toEuclideanCLM_apply (𝕜 := ℝ), toEuclideanCLM_apply_apply]
      simp [Matrix.one_apply]
    simp [M, map_sub, map_smul, h1]
  let mu : I → ℝ := fun i ↦ B - lam i
  have hMb : ∀ i : I, M.toEuclideanLin (b i) = mu i • b i := fun i ↦ by
    rw [hM_lin, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hHb i, sub_smul]
  have hmu₁ : 0 < mu i₀ := by dsimp [mu, B]; linarith
  have hγp : 0 < γ := div_pos (sub_pos.mpr hlo) (sub_pos.mpr (hlo.trans hhi))
  have hγ1 : γ < 1 := by dsimp [γ]; rw [div_lt_one (sub_pos.mpr (hlo.trans hhi))]; linarith
  set α := B - τ; have hαp : 0 < α := sub_pos.mpr hhi
  have hα_eq : α = (1 - γ) * mu i₀ := by
    rw [show γ = (mu i₀ - (B - τ)) / mu i₀ by dsimp [γ, mu, B]; rw [hmin]; ring,
      sub_div' hmu₁.ne', div_mul_cancel₀ _ hmu₁.ne']; ring
  set x := (2 * (k : ℝ) + 1) * φ; let p := (chebQ k).comp (C α⁻¹ * X)
  have hpd : p ∈ degreeLT ℝ (1 + k) := by
    rw [mem_degreeLT]; have hlin : (C α⁻¹ * X).natDegree ≤ 1 :=
      natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact natDegree_X_le)
    have hnat : p.natDegree ≤ k :=
      natDegree_comp_le.trans (by have := chebQ_natDegree_le k; nlinarith)
    exact lt_of_le_of_lt degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.add_comm 1 k ▸ Nat.lt_succ_of_le hnat))
  set w := aeval M.toEuclideanLin p u.1
  have hwm : w ∈ krylovSubspace H.toEuclideanLin u.1 (1 + k) := by
    rw [← PaperLib.Module.End.krylovSubspace_smul_one_sub _ B, ← hM_lin]
    exact mem_krylovSubspace_iff_exists_degreeLT.mpr ⟨p, hpd, rfl⟩
  have hcs_φ : cosh φ = 1 / sqrt (1 - γ) ∧ sinh φ = sqrt γ / sqrt (1 - γ) := by
    set s := sqrt γ; set c := sqrt (1 - γ); have hcp : 0 < c := sqrt_pos.mpr (sub_pos.mpr hγ1)
    have he1 : exp φ = (1 + s) / c := exp_log (div_pos (by positivity) hcp)
    have he2 : exp (-φ) = (1 - s) / c := by
      rw [exp_neg, he1, inv_div]
      have hp : (1 + s) * (1 - s) = c ^ 2 := by
        rw [sq_sqrt (sub_pos.mpr hγ1).le]; nlinarith [sq_sqrt hγp.le]
      field_simp [hcp.ne', (show 1 + s ≠ 0 by positivity)]; linarith
    exact ⟨by rw [cosh_eq, he1, he2]; field_simp [hcp.ne']; ring,
      by rw [sinh_eq, he1, he2]; field_simp [hcp.ne']; ring⟩
  have hi0 : (mu i₀ - α) * (p.eval (mu i₀)) ^ 2 = α * sinh x ^ 2 := by
    rw [show p.eval (mu i₀) = (chebQ k).eval (mu i₀ / α) by simp [p, eval_comp, div_eq_inv_mul],
      show mu i₀ / α = cosh φ ^ 2 by
        rw [hcs_φ.1, div_pow, one_pow, sq_sqrt (sub_pos.mpr hγ1).le, hα_eq]
        field_simp [hmu₁.ne', (sub_pos.mpr hγ1).ne'],
      show mu i₀ - α = α * sinh φ ^ 2 by
        rw [hcs_φ.2, div_pow, sq_sqrt hγp.le, sq_sqrt (sub_pos.mpr hγ1).le, hα_eq]
        field_simp [(sub_pos.mpr hγ1).ne']; ring,
      ← chebQ_cosh k φ]; ring
  have hall : ∀ i : I, -α ≤ (mu i - α) * (p.eval (mu i)) ^ 2 := fun i ↦ by
    rcases le_or_gt (mu i) α with hle | _
    · set θ := arccos (sqrt (mu i / α))
      have hc2 : cos θ ^ 2 = mu i / α := by
        rw [cos_arccos (by linarith [sqrt_nonneg (mu i / α)])
          (sqrt_le_one.mpr ((div_le_one hαp).mpr hle)),
          sq_sqrt (div_nonneg (sub_nonneg.mpr (hle_max i)) hαp.le)]
      have hs2 : sin θ ^ 2 = (α - mu i) / α := by
        have htri := sin_sq_add_cos_sq θ; rw [hc2] at htri; field_simp [hαp.ne'] at htri ⊢; linarith
      have hsq : ((chebQ k).eval (cos θ ^ 2)) ^ 2 * sin θ ^ 2 ≤ 1 := by
        rw [← mul_pow, chebQ_cos k θ]; exact sin_sq_le_one _
      have hm := mul_le_mul_of_nonneg_left hsq hαp.le
      rw [show p.eval (mu i) = (chebQ k).eval (mu i / α) by simp [p, eval_comp, div_eq_inv_mul],
        ← hc2]
      rw [mul_one, ← mul_assoc, mul_comm α, mul_assoc, hs2, mul_div_cancel₀ _ hαp.ne'] at hm
      linarith
    · exact le_trans (by linarith) (mul_nonneg (by linarith) (sq_nonneg _))
  let uc := (b.repr u.1).ofLp
  have hun : ∑ i : I, uc i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, LinearIsometryEquiv.norm_map,
      mem_sphere_zero_iff_norm.mp u.2, one_pow]
  have hwq : ⟪w, M.toEuclideanLin w⟫_ℝ - α * ‖w‖ ^ 2 =
      ∑ i : I, (mu i - α) * (p.eval (mu i)) ^ 2 * uc i ^ 2 := by
    rw [show ⟪w, M.toEuclideanLin w⟫_ℝ = ∑ i : I, mu i * (p.eval (mu i)) ^ 2 * uc i ^ 2 by
        rw [← b.repr.inner_map_map w (M.toEuclideanLin w), EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial]
        exact Finset.sum_congr rfl fun i _ ↦ by
          have hMw := repr_aeval hMb X w i; simp only [aeval_X, eval_X] at hMw
          rw [hMw, repr_aeval hMb p u.1 i]; ring,
      show ‖w‖ ^ 2 = ∑ i : I, (p.eval (mu i)) ^ 2 * uc i ^ 2 by
        rw [← b.repr.norm_map w, EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [repr_aeval hMb p u.1 i]; ring,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hwR : 0 < ⟪w, M.toEuclideanLin w⟫_ℝ - α * ‖w‖ ^ 2 := by
    rw [hwq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi0]
    have her : (-α) * (1 - uc i₀ ^ 2) ≤
        ∑ i ∈ Finset.univ.erase i₀, (mu i - α) * (p.eval (mu i)) ^ 2 * uc i ^ 2 := by
      rw [← show ∑ i ∈ Finset.univ.erase i₀, uc i ^ 2 = 1 - uc i₀ ^ 2 by
        linarith [Finset.add_sum_erase Finset.univ (fun i ↦ uc i ^ 2) (Finset.mem_univ i₀)],
        Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hall i) (sq_nonneg _)
    have hu0 : 1 < uc i₀ ^ 2 * cosh x ^ 2 := by
      have hgt' : 1 / cosh x < |uc i₀| := by simpa only [uc, b.repr_apply_apply u.1 i₀] using hgt
      simpa [one_pow, mul_pow, sq_abs] using pow_lt_pow_left₀
        ((div_lt_iff₀ (cosh_pos x)).mp hgt') zero_le_one (by decide : 2 ≠ 0)
    have hcs : α * (uc i₀ ^ 2 * cosh x ^ 2) = α * uc i₀ ^ 2 + α * sinh x ^ 2 * uc i₀ ^ 2 := by
      linear_combination α * uc i₀ ^ 2 * (cosh_sq_sub_sinh_sq x)
    linarith [lt_mul_of_one_lt_right hαp hu0]
  refine HasKrylovRayleighLe.of_inner_le hwm (fun hw0 ↦ by rw [hw0] at hwR; simp at hwR) ?_
  rw [show ⟪w, M.toEuclideanLin w⟫_ℝ = B * ‖w‖ ^ 2 - ⟪w, H.toEuclideanLin w⟫_ℝ by
    rw [hM_lin, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]] at hwR
  dsimp [α] at hwR; linarith

private lemma uniformSphereMeasure_real_inner_eq_zero {I : Type*} [Fintype I]
    {b : OrthonormalBasis I ℝ (Euc I)} (i₀ : I) (hcard : 2 ≤ Fintype.card I) :
    (uniformSphereMeasure (EuclideanSpace ℝ I)).real
        {u : Metric.sphere (0 : EuclideanSpace ℝ I) 1 | ⟪b i₀, (u : EuclideanSpace ℝ I)⟫_ℝ = 0} =
      0 := by
  let S₀ : Set (Sph I) := {u | ⟪b i₀, u.1⟫_ℝ = 0}
  refine le_antisymm ?_ measureReal_nonneg; by_contra hpos; push Not at hpos
  set B := sqrt (2 * ((Fintype.card I : ℝ) - 1) / Real.pi)
  set m := (uniformSphereMeasure (Euc I)).real S₀; set x := 2 * B / m + 1
  have hxp : 0 < x := by positivity
  have hsh : x / 2 ≤ sinh x := by
    rw [sinh_eq]; linarith [add_one_le_exp x, exp_le_one_iff.mpr (show -x ≤ 0 by linarith)]
  have hBx : B < m * (x / 2) := by
    dsimp [x]; rw [add_div, mul_add, mul_div_assoc', mul_div_left_comm, div_self hpos.ne']; linarith
  have hsub : S₀ ⊆ {u : Sph I | |⟪b i₀, u.1⟫_ℝ| ≤ 1 / cosh x} := fun u hu ↦ by
    rw [Set.mem_ofPred_eq] at hu ⊢; rw [hu, abs_zero]
    exact div_nonneg zero_le_one (cosh_pos x).le
  have hfin := (measureReal_mono hsub (measure_ne_top _ _)).trans
    (ProbabilityTheory.uniformSphereMeasure_real_abs_inner_le_div_sinh_of_orthonormalBasis
      b i₀ hcard hxp)
  rw [le_div_iff₀ (sinh_pos hxp)] at hfin
  linarith [hBx.trans_le (mul_le_mul_of_nonneg_left hsh hpos.le)]

private lemma card_ge_two_of_min_lt_max {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {H : Matrix I I ℝ} (hH : H.IsHermitian) (hlt : hH.minEigenvalue < hH.maxEigenvalue) :
    2 ≤ Fintype.card I := by
  by_contra hle; have hn1 : Fintype.card I = 1 := by have := Fintype.card_pos (α := I); omega
  obtain ⟨i₁, hi₁⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
  obtain ⟨j₁, hj₁⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
  rw [← hi₁, Fintype.card_le_one_iff.mp hn1.le i₁ j₁, hj₁] at hlt; exact lt_irrefl _ hlt

private lemma hasKrylovRayleighLe_compl_prob_eq_zero_of_card_le {I : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I] {H : Matrix I I ℝ} (hH : H.IsHermitian) {N : ℕ}
    (hN : Fintype.card I ≤ N) {τ : ℝ} (hlo : hH.minEigenvalue < τ)
    (hhi : hH.minEigenvalue < hH.maxEigenvalue) : (uniformSphereMeasure (EuclideanSpace ℝ I)).real
      {u : Metric.sphere (0 : EuclideanSpace ℝ I) 1 | ¬ HasKrylovRayleighLe H τ N u.1} = 0 := by
  obtain ⟨i₀, hi₀⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
  have hsub : {u : Sph I | ¬ HasKrylovRayleighLe H τ N u.1} ⊆
      {u : Sph I | ⟪hH.eigenvectorBasis i₀, u.1⟫_ℝ = 0} := fun u hu ↦ by
    rw [Set.mem_ofPred_eq] at hu ⊢; by_contra hne
    exact hu ((rayleighLe_of_repr_ne_zero (eigenvectorBasis_apply hH)
      (hi₀.trans_lt hlo).le hne).mono_step hN)
  exact le_antisymm ((measureReal_mono hsub (measure_ne_top _ _)).trans_eq
    (uniformSphereMeasure_real_inner_eq_zero i₀ (card_ge_two_of_min_lt_max hH hhi)))
    measureReal_nonneg

private lemma relError_set_eq_empty {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {H : Matrix I I ℝ} (hH : H.IsHermitian) {N : ℕ} (hN : 1 ≤ N)
    (heq : hH.minEigenvalue = hH.maxEigenvalue) (η : ℝ) :
    {u : Sph I | hH.minEigenvalue + η * (hH.maxEigenvalue - hH.minEigenvalue) <
      krylovMinRayleigh H N u.1} = ∅ := by
  ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
  simpa [heq] using krylovMinRayleigh_le_maxEigenvalue hH hN (sphere_val_ne_zero u)

private lemma krylovMinRayleigh_relError_compl_prob_eq_zero_of_card_le {I : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I] {H : Matrix I I ℝ} (hH : H.IsHermitian) {N : ℕ}
    (hN_pos : 1 ≤ N) (hN : Fintype.card I ≤ N) {η : ℝ} (hη₀ : 0 < η) :
    (uniformSphereMeasure (EuclideanSpace ℝ I)).real {u : Metric.sphere (0 : EuclideanSpace ℝ I) 1 |
      hH.minEigenvalue + η * (hH.maxEigenvalue - hH.minEigenvalue) <
        krylovMinRayleigh H N u.1} = 0 := by
  rcases eq_or_lt_of_le hH.minEigenvalue_le_maxEigenvalue with heq | hlt
  · rw [relError_set_eq_empty hH hN_pos heq η, Measure.real, measure_empty, ENNReal.toReal_zero]
  · set τ := hH.minEigenvalue + η * (hH.maxEigenvalue - hH.minEigenvalue)
    have hlo : hH.minEigenvalue < τ := by dsimp [τ]; nlinarith [sub_pos.mpr hlt]
    rw [show {u : Sph I | τ < krylovMinRayleigh H N u.1} =
        {u : Sph I | ¬ HasKrylovRayleighLe H τ N u.1} by
      ext u; simp only [Set.mem_ofPred_eq,
        hasKrylovRayleighLe_iff_krylovMinRayleigh_le H τ hN_pos (sphere_val_ne_zero u), not_le]]
    exact hasKrylovRayleighLe_compl_prob_eq_zero_of_card_le hH hN hlo hlt

/-- **Kuczyński–Woźniakowski Krylov Rayleigh-Quotient Bound (General Threshold Form)**:
for $\tau \in (\lambda_{\min}(H), \lambda_{\max}(H))$ and $N \ge 1$, the probability that
$\mathcal{K}_N(H, u)$ misses Rayleigh quotients $\le \tau$ is at most
$\sqrt{2(|I| - 1) / \pi} / \sinh((2N - 1)\varphi)$ with
$\varphi = \log((1 + \sqrt{\gamma}) / \sqrt{1 - \gamma})$. -/
theorem krylovRayleighLe_compl_prob_le_div_sinh
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {H : Matrix I I ℝ} (hH : H.IsHermitian) {N : ℕ} (hN : 1 ≤ N)
    {τ : ℝ} (hlo : hH.minEigenvalue < τ) (hhi : τ < hH.maxEigenvalue) :
    let γ := (τ - hH.minEigenvalue) / (hH.maxEigenvalue - hH.minEigenvalue)
    let φ := Real.log ((1 + Real.sqrt γ) / Real.sqrt (1 - γ))
    (uniformSphereMeasure (EuclideanSpace ℝ I)).real
        {u : Metric.sphere (0 : EuclideanSpace ℝ I) 1 | ¬ HasKrylovRayleighLe H τ N u.1} ≤
      Real.sqrt (2 * ((Fintype.card I : ℝ) - 1) / Real.pi) /
        Real.sinh ((2 * (N : ℝ) - 1) * φ) := by
  intro γ φ
  have hγp : 0 < γ := div_pos (sub_pos.mpr hlo) (sub_pos.mpr (hlo.trans hhi))
  have hγ1 : γ < 1 := by dsimp [γ]; rw [div_lt_one (sub_pos.mpr (hlo.trans hhi))]; linarith
  have hφp : 0 < φ := lt_of_lt_of_le (sqrt_pos.mpr hγp) (sqrt_le_Phi hγp hγ1)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNp : 0 < (2 * (N : ℝ) - 1) * φ := mul_pos (by linarith) hφp
  rcases le_or_gt (Fintype.card I) N with hN_ge | _
  · rw [hasKrylovRayleighLe_compl_prob_eq_zero_of_card_le hH hN_ge hlo (hlo.trans hhi)]
    exact div_nonneg (sqrt_nonneg _) (sinh_pos hNp).le
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = 1 + k := ⟨N - 1, by omega⟩
    obtain ⟨i₀, hi₀⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
    have hdir := exists_angle_rayleighLe hH k (eigenvectorBasis_apply hH) hi₀ hlo hhi
      hH.eigenvalues_le_maxEigenvalue
    have hsub : {u : Sph I | ¬ HasKrylovRayleighLe H τ (1 + k) u.1} ⊆
        {u : Sph I | |⟪hH.eigenvectorBasis i₀, u.1⟫_ℝ| ≤ 1 / cosh ((2 * (k : ℝ) + 1) * φ)} :=
      fun u hu ↦ by
        rw [Set.mem_ofPred_eq] at hu ⊢; by_contra hgt; push Not at hgt; exact hu (hdir u hgt)
    have hx_eq : (2 * ((1 + k : ℕ) : ℝ) - 1) * φ = (2 * (k : ℝ) + 1) * φ := by push_cast; ring
    rw [hx_eq]
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      (ProbabilityTheory.uniformSphereMeasure_real_abs_inner_le_div_sinh_of_orthonormalBasis
        hH.eigenvectorBasis i₀ (card_ge_two_of_min_lt_max hH (hlo.trans hhi))
        (by rw [← hx_eq]; exact hNp))

/-- **Kuczyński–Woźniakowski Minimum-Ritz Convergence Bound (Relative Accuracy)**:
for $N \ge 1$ and $\eta \in (0, 1)$, $\mathbb{P}(\theta_{\min}^{(N)}(H, u) > \lambda_{\min}(H) +
\eta(\lambda_{\max}(H) - \lambda_{\min}(H))) \le
\sqrt{2(|I| - 1)/\pi} / \sinh((2N - 1)\sqrt{\eta})$. -/
theorem krylovMinRayleigh_relError_prob_le_div_sinh
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {H : Matrix I I ℝ} (hH : H.IsHermitian) {N : ℕ} (hN : 1 ≤ N)
    {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    (uniformSphereMeasure (EuclideanSpace ℝ I)).real
        {u : Metric.sphere (0 : EuclideanSpace ℝ I) 1 |
          hH.minEigenvalue + η * (hH.maxEigenvalue - hH.minEigenvalue) <
            krylovMinRayleigh H N u.1} ≤
      Real.sqrt (2 * ((Fintype.card I : ℝ) - 1) / Real.pi) /
        Real.sinh ((2 * (N : ℝ) - 1) * Real.sqrt η) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h2N : (0 : ℝ) ≤ 2 * (N : ℝ) - 1 := by linarith
  have hN_pos : 0 < (2 * (N : ℝ) - 1) * Real.sqrt η :=
    mul_pos (by linarith) (Real.sqrt_pos.mpr hη.1)
  rcases eq_or_lt_of_le hH.minEigenvalue_le_maxEigenvalue with heq | hlt
  · rw [relError_set_eq_empty hH hN heq η, Measure.real, measure_empty, ENNReal.toReal_zero]
    exact div_nonneg (sqrt_nonneg _) (sinh_pos hN_pos).le
  · set τ := hH.minEigenvalue + η * (hH.maxEigenvalue - hH.minEigenvalue)
    have hdiff : 0 < hH.maxEigenvalue - hH.minEigenvalue := sub_pos.mpr hlt
    rw [show {u : Sph I | τ < krylovMinRayleigh H N u.1} =
        {u : Sph I | ¬ HasKrylovRayleighLe H τ N u.1} by
      ext u; simp only [Set.mem_ofPred_eq,
        hasKrylovRayleighLe_iff_krylovMinRayleigh_le H τ hN (sphere_val_ne_zero u), not_le]]
    have hkw := krylovRayleighLe_compl_prob_le_div_sinh hH hN (τ := τ)
      (by dsimp [τ]; nlinarith [hη.1]) (by dsimp [τ]; nlinarith [hη.2])
    rw [show (τ - hH.minEigenvalue) / (hH.maxEigenvalue - hH.minEigenvalue) = η by
      dsimp [τ]; rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hdiff.ne']] at hkw
    refine hkw.trans (div_le_div_of_nonneg_left (sqrt_nonneg _) (sinh_pos hN_pos) ?_)
    have hmul := mul_le_mul_of_nonneg_left (sqrt_le_Phi hη.1 hη.2) h2N
    rw [sinh_eq, sinh_eq]; linarith [exp_le_exp.mpr hmul, exp_le_exp.mpr (neg_le_neg hmul)]

/-- **High-Probability Kuczyński–Woźniakowski Complexity Bound (Failure Probability)**:
for $c \ge 8 / \pi$, $\eta, \delta \in (0, 1)$, and $N \ge N_{\mathrm{KW}}(c, |I|, \eta, \delta)$,
the relative-error failure probability is at most $\delta$. -/
theorem krylovMinRayleigh_relError_prob_le
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {H : Matrix I I ℝ} (hH : H.IsHermitian)
    {c η δ : ℝ} (hc : 8 / Real.pi ≤ c) (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {N : ℕ} (hN : lanczosRelIterBound c (Fintype.card I) η δ ≤ N) :
    (uniformSphereMeasure (EuclideanSpace ℝ I)).real
        {u : Metric.sphere (0 : EuclideanSpace ℝ I) 1 |
          hH.minEigenvalue + η * (hH.maxEigenvalue - hH.minEigenvalue) <
            krylovMinRayleigh H N u.1} ≤ δ := by
  set n := Fintype.card I; set N₀ := lanczosRelIterBound c n η δ
  have hN₀_pos : 1 ≤ N₀ := lanczosRelIterBound_pos c Fintype.card_pos η δ
  have hδ₀ : 0 < δ := hδ.1; have hδ₁ : δ < 1 := hδ.2
  have hsub_mono : {u : Sph I | hH.minEigenvalue + η * (hH.maxEigenvalue - hH.minEigenvalue) <
        krylovMinRayleigh H N u.1} ⊆
      {u : Sph I | hH.minEigenvalue + η * (hH.maxEigenvalue - hH.minEigenvalue) <
        krylovMinRayleigh H N₀ u.1} := fun u hu ↦
    lt_of_lt_of_le hu (krylovMinRayleigh_antitone H hN₀_pos hN (sphere_val_ne_zero u))
  refine (measureReal_mono hsub_mono (measure_ne_top _ _)).trans ?_
  rcases eq_or_lt_of_le (lanczosRelIterBound_le_card c n η δ) with hN_eq | hN_lt
  · rw [krylovMinRayleigh_relError_compl_prob_eq_zero_of_card_le hH hN₀_pos hN_eq.ge hη.1]
    exact hδ₀.le
  · refine (krylovMinRayleigh_relError_prob_le_div_sinh hH hN₀_pos hη).trans ?_
    let L := log (c * (n : ℝ) / δ ^ 2) / 2
    let k := Nat.ceil (log (c * (n : ℝ) / δ ^ 2) / (4 * sqrt η))
    have hkl : 1 + k < n := by
      by_contra hge; exact hN_lt.ne ((rfl : N₀ = min n (1 + k)).trans (min_eq_left (by omega)))
    have hNv : N₀ = 1 + k := (rfl : N₀ = min n (1 + k)).trans (min_eq_right hkl.le)
    have hn2 : 2 ≤ n := by omega
    have h2pi : (2 : ℝ) < 8 / Real.pi := by rw [lt_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]
    have hcn : 1 < c * (n : ℝ) / δ ^ 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      rw [one_lt_div (pow_pos hδ₀ 2)]; nlinarith
    have hLp : 0 < L := div_pos (log_pos hcn) zero_lt_two
    have hL_le : L ≤ (2 * (N₀ : ℝ) - 1) * sqrt η := by
      have hkg : log (c * (n : ℝ) / δ ^ 2) / (4 * sqrt η) ≤ (k : ℝ) := Nat.le_ceil _
      have hsr : 0 < sqrt η := sqrt_pos.mpr hη.1
      have h1 := mul_le_mul_of_nonneg_right hkg (show 0 ≤ 2 * sqrt η by positivity)
      rw [show log (c * (n : ℝ) / δ ^ 2) / (4 * sqrt η) * (2 * sqrt η) = L by
        dsimp [L]; field_simp [hsr.ne']; ring] at h1
      rw [hNv]; push_cast; nlinarith [hsr]
    have hsh2 : (c * (n : ℝ) - 2) / 4 < δ ^ 2 * sinh ((2 * (N₀ : ℝ) - 1) * sqrt η) ^ 2 := by
      have hsh : sinh L ≤ sinh ((2 * (N₀ : ℝ) - 1) * sqrt η) := by
        rw [sinh_eq, sinh_eq]; linarith [exp_le_exp.mpr hL_le, exp_le_exp.mpr (neg_le_neg hL_le)]
      have hsq := pow_le_pow_left₀ (sinh_pos hLp).le hsh 2
      have h4L : exp (2 * L) - 2 < 4 * sinh L ^ 2 := by
        rw [sinh_eq]; have hm : exp L * exp (-L) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
        have hs1 : exp L ^ 2 = exp (2 * L) := by rw [sq, ← exp_add, two_mul]
        nlinarith [sq_pos_of_pos (exp_pos (-L))]
      have h2 : δ ^ 2 * exp (2 * L) = c * (n : ℝ) := by
        rw [show 2 * L = log (c * (n : ℝ) / δ ^ 2) by dsimp [L]; ring, exp_log (by linarith),
          mul_div_cancel₀ _ (pow_pos hδ₀ 2).ne']
      nlinarith [pow_pos hδ₀ 2, show δ ^ 2 < 1 by nlinarith]
    have hnum : 2 * ((n : ℝ) - 1) / Real.pi ≤ (c * (n : ℝ) - 2) / 4 := by
      linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n),
        show 8 * ((n : ℝ) - 1) / Real.pi = (8 / Real.pi) * (n : ℝ) - 8 / Real.pi by ring,
        show 2 * ((n : ℝ) - 1) / Real.pi = (8 * ((n : ℝ) - 1) / Real.pi) / 4 by ring]
    have hx_pos : 0 < (2 * (N₀ : ℝ) - 1) * sqrt η := lt_of_lt_of_le hLp hL_le
    rw [div_le_iff₀ (sinh_pos hx_pos)]
    exact sqrt_le_iff.mpr ⟨mul_nonneg hδ₀.le (sinh_pos hx_pos).le, by rw [mul_pow]; linarith⟩

/-- **High-Probability Kuczyński–Woźniakowski Complexity Bound (Success Probability)**:
for $c \ge 8 / \pi$, $\eta, \delta \in (0, 1)$, and $N \ge N_{\mathrm{KW}}(c, |I|, \eta, \delta)$,
with probability $\ge 1 - \delta$, $\theta_{\min}^{(N)}(H, u) \le \lambda_{\min}(H) +
\eta(\lambda_{\max}(H) - \lambda_{\min}(H))$. -/
theorem krylovMinRayleigh_relError_prob_ge
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {H : Matrix I I ℝ} (hH : H.IsHermitian)
    {c η δ : ℝ} (hc : 8 / Real.pi ≤ c) (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {N : ℕ} (hN : lanczosRelIterBound c (Fintype.card I) η δ ≤ N) :
    1 - δ ≤
      (uniformSphereMeasure (EuclideanSpace ℝ I)).real
        {u : Metric.sphere (0 : EuclideanSpace ℝ I) 1 |
          krylovMinRayleigh H N u.1 ≤
            hH.minEigenvalue + η * (hH.maxEigenvalue - hH.minEigenvalue)} := by
  have hN_pos : 1 ≤ N := (lanczosRelIterBound_pos c Fintype.card_pos η δ).trans hN
  set τ := hH.minEigenvalue + η * (hH.maxEigenvalue - hH.minEigenvalue)
  rw [show {u : Sph I | krylovMinRayleigh H N u.1 ≤ τ} =
        {u : Sph I | τ < krylovMinRayleigh H N u.1}ᶜ by ext u; simp,
    measureReal_compl (by
      convert (measurableSet_krylovMinRayleigh_le H τ hN_pos).compl using 1; ext u; simp),
    Measure.real, measure_univ, ENNReal.toReal_one]
  linarith [krylovMinRayleigh_relError_prob_le hH hc hη hδ hN]

/-- General combined specification for `krylovRayleighOracle` under a false-certification bound
`δ` whenever $\lambda_{\min}(H) < \tau$. -/
theorem krylovRayleighOracle_spec_prob_ge
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {H : Matrix I I ℝ} (hH : H.IsHermitian) {τ δ : ℝ} {N : ℕ} (hδ : 0 ≤ δ)
    (hfail : hH.minEigenvalue < τ →
      (uniformSphereMeasure (EuclideanSpace ℝ I)).real
        {u | krylovRayleighOracle H τ N u = none} ≤ δ) :
    1 - δ ≤
      (uniformSphereMeasure (EuclideanSpace ℝ I)).real
        {u | (∃ v, krylovRayleighOracle H τ N u = some v ∧
            v ∈ krylovSubspace H.toEuclideanLin u.1 N ∧
            ‖v‖ = 1 ∧ ⟪v, H.toEuclideanLin v⟫_ℝ ≤ τ) ∨
          (krylovRayleighOracle H τ N u = none ∧ τ ≤ hH.minEigenvalue)} := by
  rcases le_or_gt τ hH.minEigenvalue with hge | hlt
  · refine le_trans (by rw [Measure.real, measure_univ, ENNReal.toReal_one]; linarith)
      (measureReal_mono (s₁ := Set.univ) (fun u _ ↦ ?_) (measure_ne_top _ _))
    rcases hv : krylovRayleighOracle H τ N u with _ | v <;>
      [exact Or.inr ⟨hv, hge⟩; exact Or.inl ⟨v, hv, krylovRayleighOracle_some_spec hv⟩]
  · refine le_trans (by rw [measureReal_compl (measurableSet_krylovRayleighOracle_eq_none H τ N),
      Measure.real, measure_univ, ENNReal.toReal_one]; linarith [hfail hlt])
      (measureReal_mono (s₁ := {u | krylovRayleighOracle H τ N u = none}ᶜ)
        (fun u hu ↦ ?_) (measure_ne_top _ _))
    rcases hv : krylovRayleighOracle H τ N u with _ | v <;>
      [exact absurd hv hu; exact Or.inl ⟨v, hv, krylovRayleighOracle_some_spec hv⟩]

/-- **Royer–O'Neill–Wright Negative-Curvature Oracle Bound** ($c = 2.75$,
$\tau = -\varepsilon / 2$): if $\lambda_{\min}(H) < -\varepsilon$, then
`lanczosMinEigOracle H ε δ u = none` has probability at most $\delta$. -/
theorem lanczosMinEigOracle_falseCert_prob_le
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {H : Matrix I I ℝ} (hH : H.IsHermitian) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hmin : hH.minEigenvalue < -ε) :
    (uniformSphereMeasure (EuclideanSpace ℝ I)).real
      {u | lanczosMinEigOracle H ε δ u = none} ≤ δ := by
  set n := Fintype.card I; set N := lanczosMinEigIterBound n ‖H‖ ε δ
  have hN_pos : 1 ≤ N := le_min Fintype.card_pos (Nat.le_add_right 1 _)
  rcases le_or_gt (-ε / 2) hH.maxEigenvalue with hlt_max | hge_max
  · have hnorm_ge : |hH.minEigenvalue| ≤ ‖H‖ := by
      rw [hH.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]; exact le_max_left _ _
    have hnH_pos : 0 < ‖H‖ := hε.trans (by linarith [neg_le_abs hH.minEigenvalue])
    set η := ε / (4 * ‖H‖); have hη_pos : 0 < η := div_pos hε (by positivity)
    have hη_lt : η < 1 := by
      dsimp [η]; rw [div_lt_one (by positivity)]; linarith [neg_le_abs hH.minEigenvalue]
    have hc : 8 / Real.pi ≤ (2.75 : ℝ) := by rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d2]
    have hτ_le : hH.minEigenvalue + η * (hH.maxEigenvalue - hH.minEigenvalue) ≤ -ε / 2 := by
      have hmax_le : hH.maxEigenvalue ≤ ‖H‖ := by
        rw [hH.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
        exact (le_abs_self _).trans (le_max_right _ _)
      have hdiff : hH.maxEigenvalue - hH.minEigenvalue ≤ 2 * ‖H‖ := by
        linarith [neg_le_abs hH.minEigenvalue]
      have hmul : η * (hH.maxEigenvalue - hH.minEigenvalue) ≤ ε / 2 :=
        (mul_le_mul_of_nonneg_left hdiff hη_pos.le).trans_eq
          (by dsimp [η]; field_simp [hnH_pos.ne']; ring)
      linarith
    have hsub : {u : Sph I | lanczosMinEigOracle H ε δ u = none} ⊆
        {u : Sph I | hH.minEigenvalue + η * (hH.maxEigenvalue - hH.minEigenvalue) <
          krylovMinRayleigh H N u.1} := fun u hu ↦ by
      rw [Set.mem_ofPred_eq, lanczosMinEigOracle_eq_none_iff] at hu; rw [Set.mem_ofPred_eq]
      change ¬ HasKrylovRayleighLe H (-ε / 2) N u.1 at hu
      rw [hasKrylovRayleighLe_iff_krylovMinRayleigh_le H (-ε / 2) hN_pos (sphere_val_ne_zero u),
        not_le] at hu
      exact lt_of_le_of_lt hτ_le hu
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      (krylovMinRayleigh_relError_prob_le hH hc ⟨hη_pos, hη_lt⟩ hδ
        (lanczosMinEigIterBound_eq_lanczosRelIterBound n hnH_pos hε hδ.1).symm.le)
  · rw [show {u : Sph I | lanczosMinEigOracle H ε δ u = none} = ∅ by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        lanczosMinEigOracle_eq_none_iff, Classical.not_not]
      have hmax := hH.re_inner_le_maxEigenvalue_mul_norm_sq u.1
      rw [mem_sphere_zero_iff_norm.mp u.2, one_pow, mul_one, RCLike.re_to_real] at hmax
      exact hasKrylovRayleighLe_of_le_self hN_pos (mem_sphere_zero_iff_norm.mp u.2)
        (hmax.trans hge_max.le), Measure.real, measure_empty, ENNReal.toReal_zero]; exact hδ.1.le

/-- Combined high-probability specification for `lanczosMinEigOracle`: probability $\ge 1 - \delta$
of returning a unit direction in $\mathcal{K}_{N_{\mathrm{RL}}}(H, u)$ with Rayleigh quotient
$\le -\varepsilon / 2$ or certifying $-\varepsilon \le \lambda_{\min}(H)$. -/
theorem lanczosMinEigOracle_spec_prob_ge
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {H : Matrix I I ℝ} (hH : H.IsHermitian) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤
      (uniformSphereMeasure (EuclideanSpace ℝ I)).real
        {u | (∃ v, lanczosMinEigOracle H ε δ u = some v ∧
            v ∈ krylovSubspace H.toEuclideanLin u.1
              (lanczosMinEigIterBound (Fintype.card I) ‖H‖ ε δ) ∧
            ‖v‖ = 1 ∧ ⟪v, H.toEuclideanLin v⟫_ℝ ≤ -ε / 2) ∨
          (lanczosMinEigOracle H ε δ u = none ∧ -ε ≤ hH.minEigenvalue)} := by
  rcases le_or_gt (-ε) hH.minEigenvalue with hge | hlt
  · refine le_trans (by rw [Measure.real, measure_univ, ENNReal.toReal_one]; linarith [hδ.1])
      (measureReal_mono (s₁ := Set.univ) (fun u _ ↦ ?_) (measure_ne_top _ _))
    rcases hv : lanczosMinEigOracle H ε δ u with _ | v <;>
      [exact Or.inr ⟨hv, hge⟩; exact Or.inl ⟨v, hv, lanczosMinEigOracle_some_spec hv⟩]
  · refine le_trans (by
      rw [measureReal_compl (measurableSet_lanczosMinEigOracle_eq_none H ε δ),
        Measure.real, measure_univ, ENNReal.toReal_one]
      linarith [lanczosMinEigOracle_falseCert_prob_le hH hε hδ hlt])
      (measureReal_mono (s₁ := {u | lanczosMinEigOracle H ε δ u = none}ᶜ)
        (fun u hu ↦ ?_) (measure_ne_top _ _))
    rcases hv : lanczosMinEigOracle H ε δ u with _ | v <;>
      [exact absurd hv hu; exact Or.inl ⟨v, hv, lanczosMinEigOracle_some_spec hv⟩]

end HighProbability

/-! ### 5. Vandermonde Sharpness on Diagonal Matrices -/

section Sharpness

private lemma diag_lin_apply {n : ℕ} (d : Fin n → ℝ) (x : Euc (Fin n)) (k : Fin n) :
    ((diagonal d).toEuclideanLin x).ofLp k = d k * x.ofLp k := by
  rw [← toEuclideanCLM_apply (𝕜 := ℝ), toEuclideanCLM_apply_apply]; simp [diagonal_apply]

private lemma diag_lin_pow_apply {n : ℕ} (d : Fin n → ℝ) (j : ℕ) (x : Euc (Fin n)) (k : Fin n) :
    (((diagonal d).toEuclideanLin ^ j) x).ofLp k = d k ^ j * x.ofLp k :=
  Nat.rec (by simp) (fun j ih ↦ by
    rw [pow_succ', mul_apply_eq_comp, diag_lin_apply, ih, ← mul_assoc, ← pow_succ']) j

/-- Diagonal Vandermonde sharpness: for $1 \le N \le m$, $d_0 < \tau$, and distinct
$d_1, \dots, d_m > \tau$, the failure probability of `HasKrylovRayleighLe (diagonal d) τ N` lies
strictly in $(0, 1)$. -/
theorem hasKrylovRayleighLe_compl_measure_pos_of_diagonal
    {m N : ℕ} {d : Fin (m + 1) → ℝ} {τ : ℝ}
    (hN₁ : 1 ≤ N) (hNm : N ≤ m) (hd₀ : d 0 < τ)
    (hd_gt : ∀ i : Fin m, τ < d i.succ)
    (hd_inj : Function.Injective (fun i : Fin m ↦ d i.succ)) :
    0 < (uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))).real
        {u | ¬ HasKrylovRayleighLe (diagonal d) τ N u.1} ∧
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))).real
        {u | ¬ HasKrylovRayleighLe (diagonal d) τ N u.1} < 1 := by
  let E := Euc (Fin (m + 1)); let S := Sph (Fin (m + 1)); let H := diagonal d
  let μ := uniformSphereMeasure E; let A : Set S := {u | ¬ HasKrylovRayleighLe H τ N u.1}
  have hmp : 0 < (m : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hN₁.trans hNm)
  let e0v : E := EuclideanSpace.single 0 1
  have he0n : ‖e0v‖ = 1 := by
    rw [show e0v = PiLp.single 2 0 (1 : ℝ) from rfl, PiLp.norm_single, norm_one]
  refine ⟨?_, ?_⟩
  · let u0v : E := WithLp.toLp 2 (Fin.cases 0 (fun _ : Fin m ↦ (Real.sqrt m)⁻¹))
    have hu0n : ‖u0v‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      rw [one_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
      simp [u0v, Real.sq_sqrt hmp.le, mul_inv_cancel₀ hmp.ne']
    let Φ : S × Sph (Fin N) → E := fun p ↦ krylovComb H N p.1.1 p.2.1
    have hΦ : Continuous Φ :=
      (continuous_krylovComb H N).comp (continuous_subtype_val.prodMap continuous_subtype_val)
    let U : Set S :=
      (Prod.fst '' {p : S × Sph (Fin N) | ⟪Φ p, H.toEuclideanLin (Φ p)⟫_ℝ - τ * ‖Φ p‖ ^ 2 ≤ 0})ᶜ
    have hUo : IsOpen U := ((isClosed_le ((hΦ.inner
      (H.toEuclideanLin.continuous_of_finiteDimensional.comp hΦ)).sub
      (continuous_const.mul (hΦ.norm.pow 2))) continuous_const).isCompact.image
      continuous_fst).isClosed.isOpen_compl
    have hu0m : (⟨u0v, mem_sphere_zero_iff_norm.mpr hu0n⟩ : S) ∈ U := by
      rintro ⟨⟨_, c⟩, hZ, rfl⟩; set w := krylovComb H N u0v c.1
      change ⟪w, H.toEuclideanLin w⟫_ℝ - τ * ‖w‖ ^ 2 ≤ 0 at hZ
      have hwa : ∀ k : Fin (m + 1), w.ofLp k =
          (∑ j : Fin N, c.1.ofLp j * d k ^ (j : ℕ)) * u0v.ofLp k := fun k ↦ by
        simp only [w, H, krylovComb, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
          smul_eq_mul, diag_lin_pow_apply, Finset.sum_mul, mul_assoc]
      have hw0 : w.ofLp 0 = 0 := by simp [hwa 0, u0v]
      have hwn : w ≠ 0 := fun hwe ↦ by
        let V := vandermonde (fun r : Fin N ↦ d (Fin.succ (Fin.castLE hNm r)))
        have hVd := det_vandermonde_ne_zero_iff.mpr (hd_inj.comp (Fin.castLE_injective hNm))
        have hVc : V *ᵥ c.1.ofLp = 0 := by
          ext r; have hr : w.ofLp (Fin.succ (Fin.castLE hNm r)) = 0 := by rw [hwe]; rfl
          rw [hwa] at hr; simp only [u0v, Fin.cases_succ] at hr
          simp only [mulVec, dotProduct, V, vandermonde_apply, Pi.zero_apply]
          simpa only [mul_comm] using
            (mul_eq_zero.mp hr).resolve_right (inv_ne_zero (Real.sqrt_pos.mpr hmp).ne')
        have hce : c.1 = 0 := by ext j; exact congr_fun (eq_zero_of_mulVec_eq_zero hVd hVc) j
        have hcn : ‖c.1‖ = 1 := mem_sphere_zero_iff_norm.mp c.2; simp [hce] at hcn
      have hnw_sum : ‖w‖ ^ 2 = ∑ i : Fin m, w.ofLp i.succ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, hw0, sq, mul_zero, zero_add]
      have hq : ⟪w, H.toEuclideanLin w⟫_ℝ - τ * ‖w‖ ^ 2 =
          ∑ i : Fin m, (d i.succ - τ) * w.ofLp i.succ ^ 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        simp only [dotProduct, H, diag_lin_apply, Fin.sum_univ_succ, hw0, mul_zero, zero_add,
          hnw_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      obtain ⟨i₁, hi₁⟩ : ∃ i : Fin m, w.ofLp i.succ ≠ 0 := by
        by_contra hall; push Not at hall
        exact hwn <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by simp [hnw_sum, hall]
      have hsum_pos : 0 < ∑ i : Fin m, (d i.succ - τ) * w.ofLp i.succ ^ 2 :=
        Finset.sum_pos' (fun i _ ↦ mul_nonneg (sub_pos.mpr (hd_gt i)).le (sq_nonneg _))
          ⟨i₁, Finset.mem_univ i₁, mul_pos (sub_pos.mpr (hd_gt i₁)) (sq_pos_iff.mpr hi₁)⟩
      linarith
    have hUA : U ⊆ A := fun u hu hdir ↦ by
      obtain ⟨_, c, _, hi⟩ := (hasKrylovRayleighLe_iff_sphere H τ N u.1).mp hdir
      exact hu ⟨(u, c), sub_nonpos.mpr hi, rfl⟩
    exact (ProbabilityTheory.uniformSphereMeasure_real_pos_of_isOpen hUo ⟨_, hu0m⟩).trans_le
      (measureReal_mono hUA (measure_ne_top μ A))
  · let V : Set S := {u | ⟪u.1, H.toEuclideanLin u.1⟫_ℝ < τ}
    have hVo : IsOpen V := isOpen_lt (continuous_subtype_val.inner
      (H.toEuclideanLin.continuous_of_finiteDimensional.comp continuous_subtype_val))
      continuous_const
    have he0m : (⟨e0v, mem_sphere_zero_iff_norm.mpr he0n⟩ : S) ∈ V := by
      rw [Set.mem_ofPred_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simpa [dotProduct, H, diag_lin_apply, Fin.sum_univ_succ, e0v, PiLp.single_apply,
        Fin.succ_ne_zero] using hd₀
    have hVA : V ⊆ Aᶜ := fun u hu ↦ by
      simpa only [Set.mem_compl_iff, A, Set.mem_ofPred_eq, Classical.not_not,
        hasKrylovRayleighLe_iff] using
        ⟨u.1, mem_krylovSubspace_self hN₁, mem_sphere_zero_iff_norm.mp u.2, le_of_lt hu⟩
    have hAcp : 0 < μ.real Aᶜ := (ProbabilityTheory.uniformSphereMeasure_real_pos_of_isOpen hVo
      ⟨_, he0m⟩).trans_le (measureReal_mono hVA (measure_ne_top μ Aᶜ))
    have hnt : Nontrivial E := ⟨0, e0v, fun h0 ↦ by simp [← h0] at he0n⟩
    rw [measureReal_compl (measurableSet_not_hasKrylovRayleighLe H τ N), Measure.real,
      measure_univ, ENNReal.toReal_one] at hAcp; linarith

/-- Minimum-Ritz formulation of diagonal Vandermonde sharpness:
$0 < \sigma(\{u : \tau < \theta_{\min}^{(N)}(\mathrm{diag}(d), u)\}) < 1$. -/
theorem krylovMinRayleigh_gt_measure_pos_of_diagonal
    {m N : ℕ} {d : Fin (m + 1) → ℝ} {τ : ℝ}
    (hN₁ : 1 ≤ N) (hNm : N ≤ m) (hd₀ : d 0 < τ)
    (hd_gt : ∀ i : Fin m, τ < d i.succ)
    (hd_inj : Function.Injective (fun i : Fin m ↦ d i.succ)) :
    0 < (uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))).real
        {u | τ < krylovMinRayleigh (diagonal d) N u.1} ∧
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))).real
        {u | τ < krylovMinRayleigh (diagonal d) N u.1} < 1 := by
  rw [show {u : Sph (Fin (m + 1)) | τ < krylovMinRayleigh (diagonal d) N u.1} =
      {u : Sph (Fin (m + 1)) | ¬ HasKrylovRayleighLe (diagonal d) τ N u.1} by
    ext u; simp [hasKrylovRayleighLe_iff_krylovMinRayleigh_le _ _ hN₁ (sphere_val_ne_zero u)]]
  exact hasKrylovRayleighLe_compl_measure_pos_of_diagonal hN₁ hNm hd₀ hd_gt hd_inj

/-- Diagonal Vandermonde sharpness for negative-curvature directions: for $1 \le N \le m$,
$d_0 < -\varepsilon < 0$, and $d_1, \dots, d_m \ge 0$ distinct, miss prob is in $(0, 1)$. -/
theorem hasKrylovNegCurvDir_compl_measure_pos_of_diagonal
    {m N : ℕ} {d : Fin (m + 1) → ℝ} {ε : ℝ}
    (hN₁ : 1 ≤ N) (hNm : N ≤ m) (hd₀ : d 0 < -ε) (hε : 0 < ε)
    (hd_nonneg : ∀ i : Fin m, 0 ≤ d i.succ)
    (hd_inj : Function.Injective (fun i : Fin m ↦ d i.succ)) :
    0 < (uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))).real
        {u | ¬ HasKrylovNegCurvDir (diagonal d) ε N u.1} ∧
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))).real
        {u | ¬ HasKrylovNegCurvDir (diagonal d) ε N u.1} < 1 :=
  hasKrylovRayleighLe_compl_measure_pos_of_diagonal hN₁ hNm (by linarith)
    (fun i ↦ lt_of_lt_of_le (by linarith) (hd_nonneg i)) hd_inj

end Sharpness

end Matrix

end PaperLib
