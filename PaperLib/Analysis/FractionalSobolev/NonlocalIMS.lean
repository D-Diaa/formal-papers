module

public import PaperLib.Analysis.FractionalSobolev.RestrictedDirichlet
public import PaperLib.Analysis.FractionalSobolev.SmoothCutoff

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Nonlocal IMS Localization, Trigonometric Partition of Unity, and Persson Threshold

For a finite-dimensional real inner product space `E`, fractional order `0 < s < 1`, and an open set
`Ω ⊆ E` with null boundary (`volume (frontier Ω) = 0`), this module develops:

1. **Nonlocal IMS localization formula and lower bound** (`nonlocal_ims_identity_pointwise`,
   `sum_norm_sq_mulBoundedLipschitz`, `nonlocal_ims_lower_bound`,
   `mulBoundedLipschitz_mem_supportedInClosureSubmodule`,
   `mulBoundedLipschitz_mem_zeroOutsideSubmodule_inter`):
   for any finite quadratic partition of unity `∑ j : Fin m, (η j x) ^ 2 = 1` with `η j`
   `L`-Lipschitz and `|η j x| ≤ 1`,
   `∑ j, ‖η_j u‖_{L²}² = ‖u‖_{L²}²` and
   `∑ j, [η_j u]_{H^s}² ≤ [u]_{H^s}² + m * cutoffGagliardoConst E s * L^{2s} * ‖u‖_{L²}²`.
2. **Explicit 3-piece trigonometric Lipschitz partition of unity on `ℝ` and 1-Lipschitz pullbacks**
   (`rampPos`, `rampNeg`, `imsCutoffPos`, `imsCutoffNeg`, `imsCutoffMid`):
   `imsCutoffMid R z ^ 2 + imsCutoffPos R z ^ 2 + imsCutoffNeg R z ^ 2 = 1`, each piece bounded
   in `[-1, 1]`, `((π / 2) / R)`-Lipschitz, and supported in `[-2R, 2R]`, `[R, ∞)`, `(-∞, -R]`.
3. **Persson-type essential-spectrum lower bound**
   (`le_of_mem_realNonDiscreteSpectrum_restrictedFracLaplacian`):
   if for every `ε > 0` there is a finite quadratic partition of unity whose interior piece `η 0`
   has bounded support `K`, commutator error `≤ ε`, and whose exterior pieces satisfy the Rayleigh
   lower bound `Λ * ‖η_j u‖_{L²}² ≤ [η_j u]_{H^s}²` on `supportedInClosureSubmodule E s Ω`, then
   `∀ μ ∈ (restrictedFracLaplacian E s Ω hΩ hfr).realNonDiscreteSpectrum, Λ ≤ μ`.
4. **Linear isometry invariance of `fracSeminormSq`** (`fracSeminormSq_compLinearIsometryEquiv`):
   orthogonal/isometric coordinate changes preserve `RealFracSobolev.fracSeminormSq` and `L²` norm.

## Main declarations

* `TauCeti.RealFracSobolev.nonlocal_ims_identity_pointwise`,
  `TauCeti.RealFracSobolev.sum_norm_sq_mulBoundedLipschitz`,
  `TauCeti.RealFracSobolev.nonlocal_ims_lower_bound`,
  `TauCeti.RealFracSobolev.mulBoundedLipschitz_mem_supportedInClosureSubmodule`,
  `TauCeti.RealFracSobolev.mulBoundedLipschitz_mem_zeroOutsideSubmodule_inter`,
  `TauCeti.RealFracSobolev.mulBoundedLipschitz_mem_supportedInClosureSubmodule_inter`
* `TauCeti.RealFracSobolev.rampPos`, `TauCeti.RealFracSobolev.rampNeg`,
  `TauCeti.RealFracSobolev.imsCutoffPos`, `TauCeti.RealFracSobolev.imsCutoffNeg`,
  `TauCeti.RealFracSobolev.imsCutoffMid`,
  `TauCeti.RealFracSobolev.imsCutoff_sq_sum`,
  `TauCeti.RealFracSobolev.lipschitzWith_imsCutoffPos`,
  `TauCeti.RealFracSobolev.lipschitzWith_imsCutoffNeg`,
  `TauCeti.RealFracSobolev.lipschitzWith_imsCutoffMid`,
  `TauCeti.RealFracSobolev.imsCutoffPartition`
* `TauCeti.RealFracSobolev.le_of_mem_realNonDiscreteSpectrum_restrictedFracLaplacian`
* `TauCeti.RealFracSobolev.compLinearIsometryEquiv`,
  `TauCeti.RealFracSobolev.compLinearIsometryEquiv_toLp_ae`,
  `TauCeti.RealFracSobolev.norm_compLinearIsometryEquiv_toLp`,
  `TauCeti.RealFracSobolev.fracSeminormSq_compLinearIsometryEquiv`
-/

public section

noncomputable section

open scoped ComplexConjugate Distributions ENNReal FourierTransform InnerProductSpace
  _root_.LinearPMap NNReal Real Topology

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
namespace TauCeti.RealFracSobolev

open Filter MagneticSchrodinger _root_.MeasureTheory Metric Set TopologicalSpace

/-! ### Part 1: Nonlocal IMS Partition-of-Unity Localization Inequality -/

section NonlocalIMS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exact pointwise algebraic identity underlying the nonlocal IMS localization formula:
for any `η : Fin m → α → ℝ` with `∑ j, (η j x) ^ 2 = 1` everywhere,
`∑ j, (η j x * a - η j y * b) ^ 2 - (a - b) ^ 2 = ∑ j, (η j x - η j y) ^ 2 * (a * b)`. -/
theorem nonlocal_ims_identity_pointwise {α : Type*} {m : ℕ} {η : Fin m → α → ℝ}
    (hsum : ∀ x : α, ∑ j : Fin m, (η j x) ^ 2 = 1) (x y : α) (a b : ℝ) :
    ∑ j : Fin m, (η j x * a - η j y * b) ^ 2 - (a - b) ^ 2 =
      ∑ j : Fin m, (η j x - η j y) ^ 2 * (a * b) := by
  have hx := hsum x
  have hy := hsum y
  have hL : ∑ j : Fin m, (η j x * a - η j y * b) ^ 2 =
      a ^ 2 * (∑ j : Fin m, (η j x) ^ 2) -
        2 * (a * b) * (∑ j : Fin m, η j x * η j y) +
        b ^ 2 * (∑ j : Fin m, (η j y) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_pow, Finset.mul_sum]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ by ring
      · refine Finset.sum_congr rfl fun j _ ↦ by ring
    · refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hR : ∑ j : Fin m, (η j x - η j y) ^ 2 * (a * b) =
      (a * b) * (∑ j : Fin m, (η j x) ^ 2) -
        2 * (a * b) * (∑ j : Fin m, η j x * η j y) +
        (a * b) * (∑ j : Fin m, (η j y) ^ 2) := by
    calc ∑ j : Fin m, (η j x - η j y) ^ 2 * (a * b)
        = ∑ j : Fin m, ((a * b) * (η j x) ^ 2 - 2 * (a * b) * (η j x * η j y) +
            (a * b) * (η j y) ^ 2) := Finset.sum_congr rfl fun j _ ↦ by ring
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hL, hR, hx, hy]
  ring

private theorem lp_real_norm_sq_eq_integral_ims {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp [sq])

/-- `L²` partition-of-unity identity for bounded Lipschitz multipliers:
if `∑ j : Fin m, (η j x) ^ 2 = 1` everywhere, then
`∑ j, ‖(u.mulBoundedLipschitz ...).toLp‖ ^ 2 = ‖u.toLp‖ ^ 2`. -/
theorem sum_norm_sq_mulBoundedLipschitz {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {m : ℕ}
    {η : Fin m → E → ℝ} {L : ℝ≥0} (hη_lip : ∀ j : Fin m, LipschitzWith L (η j))
    (hη_bdd : ∀ j : Fin m, ∀ x : E, |η j x| ≤ 1)
    (hη_sum : ∀ x : E, ∑ j : Fin m, (η j x) ^ 2 = 1) (u : RealFracSobolev E s) :
    ∑ j : Fin m, ‖(mulBoundedLipschitz hs₀ hs₁ (hη_lip j) zero_le_one (hη_bdd j) u).toLp‖ ^ 2 =
      ‖u.toLp‖ ^ 2 := by
  have hterm : ∀ j : Fin m,
      ‖(mulBoundedLipschitz hs₀ hs₁ (hη_lip j) zero_le_one (hη_bdd j) u).toLp‖ ^ 2 =
        ∫ x : E, (η j x) ^ 2 * (u.toLp x) ^ 2 := fun j ↦ by
    rw [lp_real_norm_sq_eq_integral_ims]
    refine integral_congr_ae ?_
    filter_upwards [mulBoundedLipschitz_toLp_ae hs₀ hs₁ (hη_lip j) zero_le_one (hη_bdd j) u]
      with x hx
    rw [hx, mul_pow]
  have hint : ∀ j : Fin m, Integrable (fun x : E ↦ (η j x) ^ 2 * (u.toLp x) ^ 2) volume :=
    fun j ↦ by
      refine (Lp.memLp (mulBoundedLipschitz hs₀ hs₁ (hη_lip j) zero_le_one
        (hη_bdd j) u).toLp).integrable_sq.congr ?_
      filter_upwards [mulBoundedLipschitz_toLp_ae hs₀ hs₁ (hη_lip j) zero_le_one (hη_bdd j) u]
        with x hx
      rw [hx, mul_pow]
  have hsum_int : ∀ s' : Finset (Fin m),
      Integrable (fun x : E ↦ ∑ j ∈ s', (η j x) ^ 2 * (u.toLp x) ^ 2) volume ∧
        (∑ j ∈ s', ∫ x : E, (η j x) ^ 2 * (u.toLp x) ^ 2) =
          ∫ x : E, ∑ j ∈ s', (η j x) ^ 2 * (u.toLp x) ^ 2 := by
    intro s'
    induction s' using Finset.induction_on with
    | empty => exact ⟨integrable_zero _ _ _, by simp⟩
    | @insert a s' ha ih =>
      have h1 : (fun x : E ↦ ∑ j ∈ insert a s', (η j x) ^ 2 * (u.toLp x) ^ 2) =
          fun x ↦ (η a x) ^ 2 * (u.toLp x) ^ 2 + ∑ j ∈ s', (η j x) ^ 2 * (u.toLp x) ^ 2 := by
        funext x; exact Finset.sum_insert ha
      rw [h1, Finset.sum_insert ha, ih.2, integral_add (hint a) ih.1]
      exact ⟨(hint a).add ih.1, rfl⟩
  simp_rw [hterm]
  rw [(hsum_int Finset.univ).2, lp_real_norm_sq_eq_integral_ims]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [← Finset.sum_mul, hη_sum x, one_mul]

/-- **Nonlocal IMS localization lower bound**: for `0 < s < 1` and any finite quadratic partition of
unity `∑ j : Fin m, (η j x) ^ 2 = 1` with each `η j` `L`-Lipschitz and `|η j x| ≤ 1`,
`∑ j, [η_j u]_{H^s}² ≤ [u]_{H^s}² + m * cutoffGagliardoConst E s * L^{2s} * ‖u‖_{L²}²`. -/
theorem nonlocal_ims_lower_bound {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {m : ℕ}
    {η : Fin m → E → ℝ} {L : ℝ≥0} (hη_lip : ∀ j : Fin m, LipschitzWith L (η j))
    (hη_bdd : ∀ j : Fin m, ∀ x : E, |η j x| ≤ 1)
    (hη_sum : ∀ x : E, ∑ j : Fin m, (η j x) ^ 2 = 1) (u : RealFracSobolev E s) :
    ∑ j : Fin m, (mulBoundedLipschitz hs₀ hs₁ (hη_lip j) zero_le_one (hη_bdd j) u).fracSeminormSq ≤
      u.fracSeminormSq +
        (m : ℝ) * cutoffGagliardoConst E s * (L : ℝ) ^ (2 * s) * ‖u.toLp‖ ^ 2 := by
  let hsq_bdd : ∀ j : Fin m, ∀ x : E, |(η j x) ^ 2| ≤ 1 := fun j x ↦ by
    rw [abs_pow]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg (η j x)) (hη_bdd j x) 2
  let hsq_lip : ∀ j : Fin m, LipschitzWith (2 * Real.toNNReal 1 * L) (fun x ↦ (η j x) ^ 2) :=
    fun j ↦ lipschitzWith_sq_of_bdd (hη_lip j) zero_le_one (hη_bdd j)
  let w : Fin m → RealFracSobolev E s := fun j ↦
    mulBoundedLipschitz hs₀ hs₁ (hsq_lip j) zero_le_one (hsq_bdd j) u
  have hsum_w : ∑ j : Fin m, w j = u := by
    apply toLp_injective
    apply Lp.ext
    have hae_finset : ∀ᵐ x ∂volume, ∀ j ∈ (Finset.univ : Finset (Fin m)),
        (w j).toLp x = (η j x) ^ 2 * u.toLp x :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun j _ ↦
        mulBoundedLipschitz_toLp_ae hs₀ hs₁ (hsq_lip j) zero_le_one (hsq_bdd j) u
    have htoLp_sum : ∀ s' : Finset (Fin m), (∑ j ∈ s', w j).toLp = ∑ j ∈ s', (w j).toLp := by
      intro s'
      induction s' using Finset.induction_on with
      | empty => simp [toLp_zero]
      | @insert a s' ha ih => simp [Finset.sum_insert ha, toLp_add, ih]
    rw [htoLp_sum]
    have hcoe_sum : ∀ s' : Finset (Fin m),
        (⇑(∑ j ∈ s', (w j).toLp) : E → ℝ) =ᵐ[volume] fun x ↦ ∑ j ∈ s', (w j).toLp x := by
      intro s'
      induction s' using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx
        change (0 : Lp ℝ 2 (volume : Measure E)) x = ∑ j ∈ ∅, (w j).toLp x
        rw [Finset.sum_empty, hx, Pi.zero_apply]
      | @insert a s' ha ih =>
        filter_upwards [Lp.coeFn_add (w a).toLp (∑ j ∈ s', (w j).toLp), ih] with x hadd hih
        simp only [Finset.sum_insert ha, Pi.add_apply] at hadd ⊢
        rw [hadd, hih]
    filter_upwards [hcoe_sum Finset.univ, hae_finset] with x hsum_x hj_x
    rw [hsum_x]
    calc ∑ j : Fin m, (w j).toLp x
        = ∑ j : Fin m, (η j x) ^ 2 * u.toLp x :=
          Finset.sum_congr rfl fun j hj ↦ hj_x j hj
      _ = (∑ j : Fin m, (η j x) ^ 2) * u.toLp x := by rw [Finset.sum_mul]
      _ = u.toLp x := by rw [hη_sum x, one_mul]
  have hform_sum : ∑ j : Fin m, u.fracDirichletForm (w j) = u.fracSeminormSq := by
    have hlin : ∀ s' : Finset (Fin m),
        u.fracDirichletForm (∑ j ∈ s', w j) = ∑ j ∈ s', u.fracDirichletForm (w j) := by
      intro s'
      induction s' using Finset.induction_on with
      | empty => simp [fracDirichletForm_zero_right]
      | @insert a s' ha ih =>
        simp [Finset.sum_insert ha, fracDirichletForm_add_right, ih]
    rw [← hlin Finset.univ, hsum_w, fracSeminormSq_def]
  have hterm_le : ∀ j : Fin m,
      (mulBoundedLipschitz hs₀ hs₁ (hη_lip j) zero_le_one (hη_bdd j) u).fracSeminormSq -
          u.fracDirichletForm (w j) ≤
        cutoffGagliardoConst E s * (L : ℝ) ^ (2 * s) * ‖u.toLp‖ ^ 2 := fun j ↦ by
    have habs := abs_fracSeminormSq_mulBoundedLipschitz_sub_fracDirichletForm_le hs₀ hs₁
      (hη_lip j) zero_le_one (hη_bdd j) (hsq_lip j) zero_le_one (hsq_bdd j) u
    have hle1 : (1 / 2 : ℝ) * cutoffGagliardoConst E s * (L : ℝ) ^ (2 * s) *
          (1 : ℝ) ^ (2 - 2 * s) * ‖u.toLp‖ ^ 2 ≤
        cutoffGagliardoConst E s * (L : ℝ) ^ (2 * s) * ‖u.toLp‖ ^ 2 := by
      rw [Real.one_rpow, mul_one]
      have hc_nn : 0 ≤ cutoffGagliardoConst E s := by
        rcases subsingleton_or_nontrivial E with hsub | hnt
        · simp [cutoffGagliardoConst_def, Module.finrank_zero_of_subsingleton]
        · exact (cutoffGagliardoConst_pos hs₀ hs₁).le
      have hprod_nn : 0 ≤ cutoffGagliardoConst E s * (L : ℝ) ^ (2 * s) * ‖u.toLp‖ ^ 2 :=
        mul_nonneg (mul_nonneg hc_nn (Real.rpow_nonneg L.coe_nonneg _)) (sq_nonneg _)
      linarith
    exact (le_abs_self _).trans (habs.trans hle1)
  have hsum_diff :
      ∑ j : Fin m,
          (mulBoundedLipschitz hs₀ hs₁ (hη_lip j) zero_le_one (hη_bdd j) u).fracSeminormSq -
        u.fracSeminormSq =
      ∑ j : Fin m,
        ((mulBoundedLipschitz hs₀ hs₁ (hη_lip j) zero_le_one (hη_bdd j) u).fracSeminormSq -
          u.fracDirichletForm (w j)) := by
    rw [Finset.sum_sub_distrib, hform_sum]
  have hsum_bd :
      ∑ j : Fin m,
        ((mulBoundedLipschitz hs₀ hs₁ (hη_lip j) zero_le_one (hη_bdd j) u).fracSeminormSq -
          u.fracDirichletForm (w j)) ≤
      (m : ℝ) * cutoffGagliardoConst E s * (L : ℝ) ^ (2 * s) * ‖u.toLp‖ ^ 2 := by
    calc ∑ j : Fin m,
            ((mulBoundedLipschitz hs₀ hs₁ (hη_lip j) zero_le_one (hη_bdd j) u).fracSeminormSq -
              u.fracDirichletForm (w j))
        ≤ ∑ _j : Fin m, cutoffGagliardoConst E s * (L : ℝ) ^ (2 * s) * ‖u.toLp‖ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = (m : ℝ) * cutoffGagliardoConst E s * (L : ℝ) ^ (2 * s) * ‖u.toLp‖ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  linarith

/-- Support preservation under bounded Lipschitz multiplication:
if `u ∈ supportedInClosureSubmodule E s Ω`, then
`u.mulBoundedLipschitz ... ∈ supportedInClosureSubmodule E s Ω`. -/
theorem mulBoundedLipschitz_mem_supportedInClosureSubmodule {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {η : E → ℝ} {L : ℝ≥0} (hlip : LipschitzWith L η) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hbdd : ∀ x : E, |η x| ≤ M₀) {Ω : Set E} {u : RealFracSobolev E s}
    (hu : u ∈ supportedInClosureSubmodule E s Ω) :
    mulBoundedLipschitz hs₀ hs₁ hlip hM₀ hbdd u ∈ supportedInClosureSubmodule E s Ω := by
  rw [mem_supportedInClosureSubmodule_iff]
  filter_upwards [mulBoundedLipschitz_toLp_ae hs₀ hs₁ hlip hM₀ hbdd u,
    mem_supportedInClosureSubmodule_iff.mp hu] with x hx hsupp hx_not
  rw [hx, hsupp hx_not, mul_zero]

/-- Support localization in `zeroOutsideSubmodule`: if `u ∈ zeroOutsideSubmodule E s Ω` and
`∀ x, η x ≠ 0 → x ∈ S`, then
`u.mulBoundedLipschitz ... ∈ zeroOutsideSubmodule E s (Ω ∩ S)`. -/
theorem mulBoundedLipschitz_mem_zeroOutsideSubmodule_inter {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {η : E → ℝ} {L : ℝ≥0} (hlip : LipschitzWith L η) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hbdd : ∀ x : E, |η x| ≤ M₀) {Ω S : Set E} (hS : ∀ x : E, η x ≠ 0 → x ∈ S)
    {u : RealFracSobolev E s} (hu : u ∈ zeroOutsideSubmodule E s Ω) :
    mulBoundedLipschitz hs₀ hs₁ hlip hM₀ hbdd u ∈ zeroOutsideSubmodule E s (Ω ∩ S) := by
  rw [mem_zeroOutsideSubmodule_iff]
  filter_upwards [mulBoundedLipschitz_toLp_ae hs₀ hs₁ hlip hM₀ hbdd u,
    mem_zeroOutsideSubmodule_iff.mp hu] with x hx hsupp hx_not
  rw [hx]
  by_cases hxΩ : x ∈ Ω
  · have hxS : x ∉ S := fun hxs ↦ hx_not ⟨hxΩ, hxs⟩
    have hη0 : η x = 0 := by_contra fun hne ↦ hxS (hS x hne)
    rw [hη0, zero_mul]
  · rw [hsupp hxΩ, mul_zero]

/-- Support localization in `supportedInClosureSubmodule`: when `volume (frontier Ω) = 0` and
`∀ x, η x ≠ 0 → x ∈ S`, `u ∈ supportedInClosureSubmodule E s Ω` implies
`u.mulBoundedLipschitz ... ∈ supportedInClosureSubmodule E s (Ω ∩ S)`. -/
theorem mulBoundedLipschitz_mem_supportedInClosureSubmodule_inter {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) {η : E → ℝ} {L : ℝ≥0} (hlip : LipschitzWith L η) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hbdd : ∀ x : E, |η x| ≤ M₀) {Ω S : Set E} (hfr : volume (frontier Ω) = 0)
    (hS : ∀ x : E, η x ≠ 0 → x ∈ S) {u : RealFracSobolev E s}
    (hu : u ∈ supportedInClosureSubmodule E s Ω) :
    mulBoundedLipschitz hs₀ hs₁ hlip hM₀ hbdd u ∈
      supportedInClosureSubmodule E s (Ω ∩ S) := by
  rw [supportedInClosureSubmodule_eq_zeroOutsideSubmodule hfr] at hu
  exact zeroOutsideSubmodule_le_supportedInClosureSubmodule s (Ω ∩ S)
    (mulBoundedLipschitz_mem_zeroOutsideSubmodule_inter hs₀ hs₁ hlip hM₀ hbdd hS hu)

end NonlocalIMS

/-! ### Part 2: Explicit 3-Piece Trigonometric Lipschitz Partition of Unity on `ℝ` -/

section TrigonometricPartition

/-- Piecewise-linear ramp on `ℝ` vanishing for `z ≤ R` and equal to `1` for `z ≥ 2 * R`. -/
def rampPos (R z : ℝ) : ℝ := max 0 (min 1 ((z - R) / R))

/-- Reflected piecewise-linear ramp `z ↦ rampPos R (-z)`, vanishing for `z ≥ -R` and equal to
`1` for `z ≤ -2 * R`. -/
def rampNeg (R z : ℝ) : ℝ := rampPos R (-z)

/-- Positive-ray trigonometric cutoff `sin ((π / 2) * rampPos R z)`, vanishing on `z ≤ R` and
equal to `1` on `z ≥ 2 * R`. -/
def imsCutoffPos (R z : ℝ) : ℝ := Real.sin ((π / 2) * rampPos R z)

/-- Negative-ray trigonometric cutoff `sin ((π / 2) * rampNeg R z)`, vanishing on `z ≥ -R` and
equal to `1` on `z ≤ -2 * R`. -/
def imsCutoffNeg (R z : ℝ) : ℝ := Real.sin ((π / 2) * rampNeg R z)

/-- Interior trigonometric cutoff `cos ((π / 2) * (rampPos R z + rampNeg R z))`, vanishing for
`|z| ≥ 2 * R` (`R > 0`) and equal to `1` on `[-R, R]`. -/
def imsCutoffMid (R z : ℝ) : ℝ := Real.cos ((π / 2) * (rampPos R z + rampNeg R z))

theorem rampPos_nonneg (R z : ℝ) : 0 ≤ rampPos R z := le_max_left _ _

theorem rampPos_le_one (R z : ℝ) : rampPos R z ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem rampPos_eq_zero_of_le {R z : ℝ} (hR : 0 < R) (hz : z ≤ R) : rampPos R z = 0 := by
  dsimp only [rampPos]
  have h1 : (z - R) / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) hR.le
  rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]

theorem rampPos_eq_one_of_le {R z : ℝ} (hR : 0 < R) (hz : 2 * R ≤ z) : rampPos R z = 1 := by
  dsimp only [rampPos]
  have h1 : 1 ≤ (z - R) / R := (le_div_iff₀ hR).mpr (by linarith)
  rw [min_eq_left h1, max_eq_right zero_le_one]

theorem rampNeg_nonneg (R z : ℝ) : 0 ≤ rampNeg R z := rampPos_nonneg R (-z)

theorem rampNeg_le_one (R z : ℝ) : rampNeg R z ≤ 1 := rampPos_le_one R (-z)

theorem rampNeg_eq_zero_of_le {R z : ℝ} (hR : 0 < R) (hz : -R ≤ z) : rampNeg R z = 0 :=
  rampPos_eq_zero_of_le hR (by linarith)

theorem rampNeg_eq_one_of_le {R z : ℝ} (hR : 0 < R) (hz : z ≤ -2 * R) : rampNeg R z = 1 :=
  rampPos_eq_one_of_le hR (by linarith)

/-- Exact quadratic partition-of-unity identity
`imsCutoffMid R z ^ 2 + imsCutoffPos R z ^ 2 + imsCutoffNeg R z ^ 2 = 1` for `R > 0`. -/
theorem imsCutoff_sq_sum {R : ℝ} (hR : 0 < R) (z : ℝ) :
    imsCutoffMid R z ^ 2 + imsCutoffPos R z ^ 2 + imsCutoffNeg R z ^ 2 = 1 := by
  dsimp only [imsCutoffMid, imsCutoffPos, imsCutoffNeg]
  by_cases hz : 0 ≤ z
  · have hneg0 : rampNeg R z = 0 := rampNeg_eq_zero_of_le hR (by linarith)
    rw [hneg0, add_zero, mul_zero, Real.sin_zero, zero_pow two_ne_zero, add_zero,
      Real.cos_sq_add_sin_sq]
  · have hpos0 : rampPos R z = 0 := rampPos_eq_zero_of_le hR (by linarith)
    rw [hpos0, zero_add, mul_zero, Real.sin_zero, zero_pow two_ne_zero, add_zero,
      Real.cos_sq_add_sin_sq]

theorem abs_imsCutoffPos_le_one (R z : ℝ) : |imsCutoffPos R z| ≤ 1 :=
  Real.abs_sin_le_one _

theorem abs_imsCutoffNeg_le_one (R z : ℝ) : |imsCutoffNeg R z| ≤ 1 :=
  Real.abs_sin_le_one _

theorem abs_imsCutoffMid_le_one (R z : ℝ) : |imsCutoffMid R z| ≤ 1 :=
  Real.abs_cos_le_one _

theorem imsCutoffPos_eq_zero_of_le {R z : ℝ} (hR : 0 < R) (hz : z ≤ R) :
    imsCutoffPos R z = 0 := by
  simp [imsCutoffPos, rampPos_eq_zero_of_le hR hz]

theorem imsCutoffNeg_eq_zero_of_le {R z : ℝ} (hR : 0 < R) (hz : -R ≤ z) :
    imsCutoffNeg R z = 0 := by
  simp [imsCutoffNeg, rampNeg_eq_zero_of_le hR hz]

theorem imsCutoffMid_eq_zero_of_abs_ge {R z : ℝ} (hR : 0 < R) (hz : 2 * R ≤ |z|) :
    imsCutoffMid R z = 0 := by
  dsimp only [imsCutoffMid]
  rcases le_abs.mp hz with hpos | hneg
  · have h1 : rampPos R z = 1 := rampPos_eq_one_of_le hR hpos
    have h0 : rampNeg R z = 0 := rampNeg_eq_zero_of_le hR (by linarith)
    rw [h1, h0, add_zero, mul_one, Real.cos_pi_div_two]
  · have h0 : rampPos R z = 0 := rampPos_eq_zero_of_le hR (by linarith)
    have h1 : rampNeg R z = 1 := rampNeg_eq_one_of_le hR (by linarith)
    rw [h0, h1, zero_add, mul_one, Real.cos_pi_div_two]

theorem imsCutoffMid_ne_zero_imp {R z : ℝ} (hR : 0 < R) (hne : imsCutoffMid R z ≠ 0) :
    |z| < 2 * R := by
  by_contra hge; push Not at hge
  exact hne (imsCutoffMid_eq_zero_of_abs_ge hR hge)

theorem lipschitzWith_rampPos {R : ℝ} (hR : 0 < R) :
    LipschitzWith ⟨R⁻¹, (inv_pos.mpr hR).le⟩ (rampPos R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [Real.dist_eq]
  have hmin : |min 1 ((x - R) / R) - min 1 ((y - R) / R)| ≤ |(x - R) / R - (y - R) / R| :=
    abs_min_sub_min_le_max (1 : ℝ) ((x - R) / R) 1 ((y - R) / R) |>.trans_eq (by simp)
  have hmax : |max 0 (min 1 ((x - R) / R)) - max 0 (min 1 ((y - R) / R))| ≤
      |min 1 ((x - R) / R) - min 1 ((y - R) / R)| :=
    abs_max_sub_max_le_max (0 : ℝ) _ 0 _ |>.trans_eq (by simp)
  calc |rampPos R x - rampPos R y|
      ≤ |(x - R) / R - (y - R) / R| := hmax.trans hmin
    _ = R⁻¹ * |x - y| := by
        rw [show (x - R) / R - (y - R) / R = R⁻¹ * (x - y) by ring, abs_mul,
          abs_of_pos (inv_pos.mpr hR)]

theorem lipschitzWith_rampNeg {R : ℝ} (hR : 0 < R) :
    LipschitzWith ⟨R⁻¹, (inv_pos.mpr hR).le⟩ (rampNeg R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h := (lipschitzWith_rampPos hR).dist_le_mul (-x) (-y)
  simpa only [rampNeg, dist_neg_neg] using h

/-- `rampPos R + rampNeg R` is `R⁻¹`-Lipschitz for `R > 0` because their non-constant supports
`[R, 2R]` and `[-2R, -R]` are disjoint! -/
theorem lipschitzWith_rampPos_add_rampNeg {R : ℝ} (hR : 0 < R) :
    LipschitzWith ⟨R⁻¹, (inv_pos.mpr hR).le⟩ (fun z : ℝ ↦ rampPos R z + rampNeg R z) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [Real.dist_eq]
  -- Case split on signs of x and y:
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · rw [rampNeg_eq_zero_of_le hR (by linarith), rampNeg_eq_zero_of_le hR (by linarith),
      add_zero, add_zero]
    simpa [Real.dist_eq] using (lipschitzWith_rampPos hR).dist_le_mul x y
  · have hx_pos : rampPos R x + rampNeg R x = rampPos R x := by
      rw [rampNeg_eq_zero_of_le hR (by linarith), add_zero]
    have hy_neg : rampPos R y + rampNeg R y = rampNeg R y := by
      rw [rampPos_eq_zero_of_le hR (by linarith), zero_add]
    rw [hx_pos, hy_neg]
    have h1 := (lipschitzWith_rampPos hR).dist_le_mul x 0
    have h2 := (lipschitzWith_rampNeg hR).dist_le_mul y 0
    simp only [rampPos_eq_zero_of_le hR hR.le, rampNeg_eq_zero_of_le hR (by linarith : -R ≤ 0),
      Real.dist_eq, sub_zero] at h1 h2
    calc |rampPos R x - rampNeg R y|
        ≤ |rampPos R x| + |rampNeg R y| := abs_sub _ _
      _ ≤ R⁻¹ * |x| + R⁻¹ * |y| := add_le_add h1 h2
      _ = R⁻¹ * (x - y) := by
          rw [abs_of_nonneg hx, abs_of_neg (not_le.mp hy)]; ring
      _ ≤ R⁻¹ * |x - y| := mul_le_mul_of_nonneg_left (le_abs_self _) (inv_pos.mpr hR).le
  · have hx_neg : rampPos R x + rampNeg R x = rampNeg R x := by
      rw [rampPos_eq_zero_of_le hR (by linarith), zero_add]
    have hy_pos : rampPos R y + rampNeg R y = rampPos R y := by
      rw [rampNeg_eq_zero_of_le hR (by linarith), add_zero]
    rw [hx_neg, hy_pos]
    have h1 := (lipschitzWith_rampNeg hR).dist_le_mul x 0
    have h2 := (lipschitzWith_rampPos hR).dist_le_mul y 0
    simp only [rampPos_eq_zero_of_le hR hR.le, rampNeg_eq_zero_of_le hR (by linarith : -R ≤ 0),
      Real.dist_eq, sub_zero] at h1 h2
    calc |rampNeg R x - rampPos R y|
        ≤ |rampNeg R x| + |rampPos R y| := abs_sub _ _
      _ ≤ R⁻¹ * |x| + R⁻¹ * |y| := add_le_add h1 h2
      _ = R⁻¹ * (y - x) := by
          rw [abs_of_neg (not_le.mp hx), abs_of_nonneg hy]; ring
      _ ≤ R⁻¹ * |x - y| := by
          rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (inv_pos.mpr hR).le
  · rw [rampPos_eq_zero_of_le hR (by linarith), rampPos_eq_zero_of_le hR (by linarith),
      zero_add, zero_add]
    simpa [Real.dist_eq] using (lipschitzWith_rampNeg hR).dist_le_mul x y

/-- Lipschitz bound for `imsCutoffPos R`: Lipschitz with constant `(π / 2) / R`. -/
theorem lipschitzWith_imsCutoffPos {R : ℝ} (hR : 0 < R) :
    LipschitzWith ⟨(π / 2) / R, by positivity⟩ (imsCutoffPos R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [imsCutoffPos, Real.dist_eq]
  have hsin := Real.abs_sin_sub_sin_le ((π / 2) * rampPos R x) ((π / 2) * rampPos R y)
  have hramp := (lipschitzWith_rampPos hR).dist_le_mul x y
  simp only [Real.dist_eq] at hramp
  calc |Real.sin (π / 2 * rampPos R x) - Real.sin (π / 2 * rampPos R y)|
      ≤ |π / 2 * rampPos R x - π / 2 * rampPos R y| := hsin
    _ = (π / 2) * |rampPos R x - rampPos R y| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    _ ≤ (π / 2) * (R⁻¹ * |x - y|) := mul_le_mul_of_nonneg_left hramp (by positivity)
    _ = π / 2 / R * |x - y| := by ring

/-- Lipschitz bound for `imsCutoffNeg R`: Lipschitz with constant `(π / 2) / R`. -/
theorem lipschitzWith_imsCutoffNeg {R : ℝ} (hR : 0 < R) :
    LipschitzWith ⟨(π / 2) / R, by positivity⟩ (imsCutoffNeg R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [imsCutoffNeg, Real.dist_eq]
  have hsin := Real.abs_sin_sub_sin_le ((π / 2) * rampNeg R x) ((π / 2) * rampNeg R y)
  have hramp := (lipschitzWith_rampNeg hR).dist_le_mul x y
  simp only [Real.dist_eq] at hramp
  calc |Real.sin (π / 2 * rampNeg R x) - Real.sin (π / 2 * rampNeg R y)|
      ≤ |π / 2 * rampNeg R x - π / 2 * rampNeg R y| := hsin
    _ = (π / 2) * |rampNeg R x - rampNeg R y| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    _ ≤ (π / 2) * (R⁻¹ * |x - y|) := mul_le_mul_of_nonneg_left hramp (by positivity)
    _ = π / 2 / R * |x - y| := by ring

/-- Lipschitz bound for `imsCutoffMid R`: Lipschitz with constant `(π / 2) / R`. -/
theorem lipschitzWith_imsCutoffMid {R : ℝ} (hR : 0 < R) :
    LipschitzWith ⟨(π / 2) / R, by positivity⟩ (imsCutoffMid R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [imsCutoffMid, Real.dist_eq]
  have hcos := Real.abs_cos_sub_cos_le
    ((π / 2) * (rampPos R x + rampNeg R x)) ((π / 2) * (rampPos R y + rampNeg R y))
  have hramp := (lipschitzWith_rampPos_add_rampNeg hR).dist_le_mul x y
  simp only [Real.dist_eq] at hramp
  calc |Real.cos (π / 2 * (rampPos R x + rampNeg R x)) -
        Real.cos (π / 2 * (rampPos R y + rampNeg R y))|
      ≤ |π / 2 * (rampPos R x + rampNeg R x) - π / 2 * (rampPos R y + rampNeg R y)| := hcos
    _ = (π / 2) * |(rampPos R x + rampNeg R x) - (rampPos R y + rampNeg R y)| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    _ ≤ (π / 2) * (R⁻¹ * |x - y|) := mul_le_mul_of_nonneg_left hramp (by positivity)
    _ = π / 2 / R * |x - y| := by ring

/-- Packaged 3-piece quadratic partition of unity `η : Fin 3 → E → ℝ` pulled back along any
continuous linear functional `coord : E →L[ℝ] ℝ` with `‖coord‖ ≤ 1`:
`η 0 = imsCutoffMid R ∘ coord`, `η 1 = imsCutoffPos R ∘ coord`, `η 2 = imsCutoffNeg R ∘ coord`. -/
def imsCutoffPartition {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (coord : E →L[ℝ] ℝ) (R : ℝ) : Fin 3 → E → ℝ
  | 0 => fun x ↦ imsCutoffMid R (coord x)
  | 1 => fun x ↦ imsCutoffPos R (coord x)
  | 2 => fun x ↦ imsCutoffNeg R (coord x)

/-- Properties of `imsCutoffPartition coord R` when `0 < R` and `‖coord‖ ≤ 1`:
`((π / 2) / R)`-Lipschitz, bounded in `[-1, 1]`, and quadratic sum `1`. -/
theorem imsCutoffPartition_props {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {coord : E →L[ℝ] ℝ} (hcoord : ‖coord‖ ≤ 1) {R : ℝ} (hR : 0 < R) :
    (∀ j : Fin 3, LipschitzWith ⟨(π / 2) / R, by positivity⟩ (imsCutoffPartition coord R j)) ∧
      (∀ j : Fin 3, ∀ x : E, |imsCutoffPartition coord R j x| ≤ 1) ∧
      (∀ x : E, ∑ j : Fin 3, (imsCutoffPartition coord R j x) ^ 2 = 1) := by
  have hlip_c : LipschitzWith 1 coord := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    have hmul := mul_le_mul_of_nonneg_right hcoord (norm_nonneg (x - y))
    rw [one_mul] at hmul
    exact (coord.le_opNorm (x - y)).trans hmul
  have hL_nn : 0 ≤ (π / 2) / R := by positivity
  refine ⟨fun j ↦ ?_, fun j x ↦ ?_, fun x ↦ ?_⟩
  · fin_cases j
    · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      have h1 := (lipschitzWith_imsCutoffMid hR).dist_le_mul (coord x) (coord y)
      have h2 := hlip_c.dist_le_mul x y
      rw [NNReal.coe_one, one_mul] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hL_nn)
    · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      have h1 := (lipschitzWith_imsCutoffPos hR).dist_le_mul (coord x) (coord y)
      have h2 := hlip_c.dist_le_mul x y
      rw [NNReal.coe_one, one_mul] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hL_nn)
    · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      have h1 := (lipschitzWith_imsCutoffNeg hR).dist_le_mul (coord x) (coord y)
      have h2 := hlip_c.dist_le_mul x y
      rw [NNReal.coe_one, one_mul] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hL_nn)
  · fin_cases j
    · exact abs_imsCutoffMid_le_one R (coord x)
    · exact abs_imsCutoffPos_le_one R (coord x)
    · exact abs_imsCutoffNeg_le_one R (coord x)
  · simp only [Fin.sum_univ_three, imsCutoffPartition]
    exact imsCutoff_sq_sum hR (coord x)

end TrigonometricPartition

/-! ### Part 3: Persson-Type Essential-Spectrum Lower Bound for `restrictedFracLaplacian` -/

section PerssonThreshold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem tendsto_zero_weak_of_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (f : ℕ → H) (hf : Orthonormal ℂ f) (y : H) :
    Tendsto (fun n ↦ ⟪f n, y⟫_ℂ) atTop (𝓝 0) := by
  have hbessel : ∀ s : Finset ℕ, ∑ i ∈ s, ‖⟪f i, y⟫_ℂ‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    intro s
    set p : H := ∑ i ∈ s, ⟪f i, y⟫_ℂ • f i
    have hnonneg : 0 ≤ (⟪y - p, y - p⟫_ℂ).re := by
      have h0 := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (y - p)
      rw [RCLike.re_to_complex] at h0
      rw [← h0]
      exact sq_nonneg _
    have horth_yp : ∀ i ∈ s, ⟪f i, p⟫_ℂ = ⟪f i, y⟫_ℂ := fun i hi ↦ by
      dsimp only [p]
      rw [inner_sum, Finset.sum_eq_single i]
      · have h11 : ⟪f i, f i⟫_ℂ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hf.1 i]; norm_num
        rw [inner_smul_right, h11, mul_one]
      · intro j _ hji
        rw [inner_smul_right, hf.2 hji.symm, mul_zero]
      · intro hnot
        exact absurd hi hnot
    have hp_norm : (⟪p, p⟫_ℂ).re = ∑ i ∈ s, ‖⟪f i, y⟫_ℂ‖ ^ 2 := by
      have hp1 : ⟪p, p⟫_ℂ = ∑ i ∈ s, (starRingEnd ℂ ⟪f i, y⟫_ℂ) * ⟪f i, y⟫_ℂ := by
        calc ⟪p, p⟫_ℂ
            = ∑ i ∈ s, ⟪⟪f i, y⟫_ℂ • f i, p⟫_ℂ := sum_inner _ _ _
          _ = ∑ i ∈ s, (starRingEnd ℂ ⟪f i, y⟫_ℂ) * ⟪f i, p⟫_ℂ :=
              Finset.sum_congr rfl fun i _ ↦ inner_smul_left _ _ _
          _ = ∑ i ∈ s, (starRingEnd ℂ ⟪f i, y⟫_ℂ) * ⟪f i, y⟫_ℂ :=
              Finset.sum_congr rfl fun i hi ↦ by rw [horth_yp i hi]
      rw [hp1, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hyp_re : (⟪p, y⟫_ℂ).re = ∑ i ∈ s, ‖⟪f i, y⟫_ℂ‖ ^ 2 := by
      have hyp1 : ⟪p, y⟫_ℂ = ∑ i ∈ s, (starRingEnd ℂ ⟪f i, y⟫_ℂ) * ⟪f i, y⟫_ℂ := by
        calc ⟪p, y⟫_ℂ
            = ∑ i ∈ s, ⟪⟪f i, y⟫_ℂ • f i, y⟫_ℂ := sum_inner _ _ _
          _ = ∑ i ∈ s, (starRingEnd ℂ ⟪f i, y⟫_ℂ) * ⟪f i, y⟫_ℂ :=
              Finset.sum_congr rfl fun i _ ↦ inner_smul_left _ _ _
      rw [hyp1, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hpy_re : (⟪y, p⟫_ℂ).re = ∑ i ∈ s, ‖⟪f i, y⟫_ℂ‖ ^ 2 := by
      rw [← inner_conj_symm, Complex.conj_re, hyp_re]
    have hyy_re : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) y).symm
    have hexp : (⟪y - p, y - p⟫_ℂ).re = ‖y‖ ^ 2 - ∑ i ∈ s, ‖⟪f i, y⟫_ℂ‖ ^ 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, Complex.sub_re, Complex.sub_re,
        Complex.sub_re, hyy_re, hpy_re, hyp_re, hp_norm]
      ring
    linarith
  have hsummable : Summable (fun n ↦ ‖⟪f n, y⟫_ℂ‖ ^ 2) :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hbessel
  have h0 : Tendsto (fun n ↦ ‖⟪f n, y⟫_ℂ‖ ^ 2) atTop (𝓝 0) := hsummable.tendsto_atTop_zero
  have hnorm : Tendsto (fun n ↦ ‖⟪f n, y⟫_ℂ‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp h0
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- **Persson-type essential-spectrum lower bound for `restrictedFracLaplacian`**:
let `0 < s < 1`, `Ω : Set E` open with `volume (frontier Ω) = 0`, and `Λ : ℝ`.
Suppose that for every `ε > 0`, there exist `m : ℕ`, `L : ℝ≥0`, a bounded set `K : Set E`, and
a quadratic partition of unity `η : Fin (m + 1) → E → ℝ` (`|η j x| ≤ 1`, `L`-Lipschitz,
`∑ j, (η j x) ^ 2 = 1`) such that:
1. the interior piece `η 0` is supported in `K` (`η 0 x ≠ 0 → x ∈ K`),
2. the commutator error satisfies
   `((m + 1 : ℝ) * cutoffGagliardoConst E s * (L : ℝ) ^ (2 * s)) ≤ ε`,
3. every exterior piece `η j.succ` (`j : Fin m`) satisfies the Rayleigh lower bound
   `Λ * ‖(u.mulBoundedLipschitz ...).toLp‖ ^ 2 ≤ (u.mulBoundedLipschitz ...).fracSeminormSq`
   for all `u ∈ supportedInClosureSubmodule E s Ω`.
Then every point `μ ∈ (restrictedFracLaplacian E s Ω hΩ hfr).realNonDiscreteSpectrum` satisfies
`Λ ≤ μ`. -/
theorem le_of_mem_realNonDiscreteSpectrum_restrictedFracLaplacian {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ : IsOpen Ω) (hfr : volume (frontier Ω) = 0)
    {Λ : ℝ}
    (hpersson : ∀ ε > 0, ∃ (m : ℕ) (L : ℝ≥0) (K : Set E) (η : Fin (m + 1) → E → ℝ)
      (hη_lip : ∀ j, LipschitzWith L (η j)) (hη_bdd : ∀ j x, |η j x| ≤ 1),
        Bornology.IsBounded K ∧
        (∀ x : E, ∑ j : Fin (m + 1), (η j x) ^ 2 = 1) ∧
        (∀ x : E, η 0 x ≠ 0 → x ∈ K) ∧
        ((m + 1 : ℝ) * cutoffGagliardoConst E s * (L : ℝ) ^ (2 * s) ≤ ε) ∧
        (∀ (j : Fin m) (u : supportedInClosureSubmodule E s Ω),
          Λ * ‖(mulBoundedLipschitz hs₀ hs₁ (hη_lip j.succ) zero_le_one
              (hη_bdd j.succ) u.1).toLp‖ ^ 2 ≤
            (mulBoundedLipschitz hs₀ hs₁ (hη_lip j.succ) zero_le_one
              (hη_bdd j.succ) u.1).fracSeminormSq)) :
    ∀ μ ∈ (restrictedFracLaplacian E s Ω hΩ hfr).realNonDiscreteSpectrum, Λ ≤ μ := by
  intro μ hμ_ess
  have hμ_nn : 0 ≤ μ := by
    rw [restrictedFracLaplacian_def] at hμ_ess
    exact nonneg_of_mem_realNonDiscreteSpectrum_formOperator
      (injective_restrictedFracToL2CLM hΩ hfr) (denseRange_restrictedFracToL2CLM s hΩ)
      restrictedFracForm_herm restrictedFracForm_nonneg (restrictedFracForm_shift_coercive hΩ hfr)
      hμ_ess
  have hμ1_pos : 0 < μ + 1 := by linarith
  by_contra hlt; push Not at hlt
  let ε : ℝ := (Λ - μ) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨m, L, K, η, hη_lip, hη_bdd, hK_bdd, hη_sum, hη0_supp, herr, hext⟩ := hpersson ε hε
  obtain ⟨R₀, hR₀_sub⟩ := hK_bdd.subset_ball (0 : E)
  let R := MagneticSchrodinger.formResolvent (restrictedFracToL2CLM E s Ω)
    (restrictedFracForm E s Ω) restrictedFracForm_herm restrictedFracForm_nonneg
    (restrictedFracForm_shift_coercive hΩ hfr) 1 zero_lt_one
  let RV := MagneticSchrodinger.formResolventV (restrictedFracToL2CLM E s Ω)
    (restrictedFracForm E s Ω) restrictedFracForm_herm restrictedFracForm_nonneg
    (restrictedFracForm_shift_coercive hΩ hfr) 1 zero_lt_one
  have hT_sa : IsSelfAdjoint (-R) :=
    (MagneticSchrodinger.formResolvent_isSelfAdjoint restrictedFracForm_herm
      restrictedFracForm_nonneg (restrictedFracForm_shift_coercive hΩ hfr) 1 zero_lt_one).neg
  have hR_ess : -(μ + 1)⁻¹ ∈ ContinuousLinearMap.realEssentialSpectrum (-R) := by
    rw [restrictedFracLaplacian_def] at hμ_ess
    exact ((mem_realNonDiscreteSpectrum_formOperator_iff
      (injective_restrictedFracToL2CLM hΩ hfr) (denseRange_restrictedFracToL2CLM s hΩ)
      restrictedFracForm_herm restrictedFracForm_nonneg
      (restrictedFracForm_shift_coercive hΩ hfr) μ).mp hμ_ess).2
  rw [ContinuousLinearMap.mem_realEssentialSpectrum_iff,
    ContinuousLinearMap.mem_essentialSpectrum_iff_exists_orthonormal_tendsto hT_sa] at hR_ess
  obtain ⟨f, hf_orth, hf_lim⟩ := hR_ess
  let x : ℕ → ComplexRestrictedFracSpace E s Ω := fun k ↦ ((μ + 1 : ℝ) : ℂ) • RV (f k)
  let y : ℕ → Lp ℂ 2 (volume.restrict Ω) := fun k ↦ restrictedFracToL2CLM E s Ω (x k)
  have hy_sub_f : Tendsto (fun k ↦ ‖y k - f k‖) atTop (𝓝 0) := by
    have heq : ∀ k, y k - f k = -((μ + 1 : ℝ) : ℂ) •
        ((-R) (f k) - ((-(μ + 1)⁻¹ : ℝ) : ℂ) • f k) := fun k ↦ by
      dsimp only [y, x]
      rw [map_smul, show restrictedFracToL2CLM E s Ω (RV (f k)) = R (f k) from rfl,
        neg_apply, neg_smul, smul_sub, smul_neg, smul_smul,
        ← Complex.ofReal_mul, mul_neg, mul_inv_cancel₀ hμ1_pos.ne', Complex.ofReal_neg,
        Complex.ofReal_one]
      module
    have hnorm : (fun k ↦ ‖y k - f k‖) = fun k ↦
        (μ + 1) * ‖(-R) (f k) - ((-(μ + 1)⁻¹ : ℝ) : ℂ) • f k‖ := by
      funext k
      rw [heq k, norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hμ1_pos.le]
    rw [hnorm]
    simpa only [mul_zero] using hf_lim.const_mul (μ + 1)
  have hf_norm : ∀ k, ‖f k‖ = 1 := hf_orth.1
  have hy_norm : Tendsto (fun k ↦ ‖y k‖) atTop (𝓝 1) := by
    have hsub0 := hy_sub_f
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsub0
    rw [← hf_norm k, Real.norm_eq_abs]
    exact abs_norm_sub_norm_le (y k) (f k)
  have hy_norm_sq : Tendsto (fun k ↦ ‖y k‖ ^ 2) atTop (𝓝 1) := by
    simpa only [one_pow] using hy_norm.pow 2
  have hinner_yf : Tendsto (fun k ↦ (⟪y k, f k⟫_ℂ).re) atTop (𝓝 1) := by
    have hdiff : ∀ k, (⟪y k, f k⟫_ℂ).re - 1 = (⟪y k - f k, f k⟫_ℂ).re := fun k ↦ by
      rw [inner_sub_left, Complex.sub_re,
        show (⟪f k, f k⟫_ℂ).re = ‖f k‖ ^ 2 by
          simpa only [RCLike.re_to_complex] using
            (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (f k)).symm,
        hf_norm k, one_pow]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hy_sub_f
    rw [Real.norm_eq_abs, hdiff k]
    calc |(⟪y k - f k, f k⟫_ℂ).re| ≤ ‖⟪y k - f k, f k⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖y k - f k‖ * ‖f k‖ := norm_inner_le_norm _ _
      _ = ‖y k - f k‖ := by rw [hf_norm k, mul_one]
  have hq_add : ∀ k, (restrictedFracForm E s Ω (x k) (x k)).re + ‖y k‖ ^ 2 =
      (μ + 1) * (⟪y k, f k⟫_ℂ).re := fun k ↦ by
    have hres := MagneticSchrodinger.apply_formResolventV restrictedFracForm_herm
      restrictedFracForm_nonneg (restrictedFracForm_shift_coercive hΩ hfr) 1 zero_lt_one
      (f k) (x k)
    rw [Complex.ofReal_one, one_mul] at hres
    have hmul := congrArg (fun z : ℂ ↦ ((μ + 1 : ℝ) : ℂ) * z) hres
    have hform_smul : (restrictedFracForm E s Ω (x k)) (x k) =
        ((μ + 1 : ℝ) : ℂ) * (restrictedFracForm E s Ω (x k)) (RV (f k)) := by
      change (restrictedFracForm E s Ω (x k)) (((μ + 1 : ℝ) : ℂ) • RV (f k)) = _
      rw [map_smul, smul_eq_mul]
    have hinner_smul : ⟪y k, y k⟫_ℂ =
        ((μ + 1 : ℝ) : ℂ) * ⟪y k, restrictedFracToL2CLM E s Ω (RV (f k))⟫_ℂ := by
      change ⟪y k, (restrictedFracToL2CLM E s Ω) (((μ + 1 : ℝ) : ℂ) • RV (f k))⟫_ℂ = _
      rw [map_smul, inner_smul_right]
    have hlhs : ((μ + 1 : ℝ) : ℂ) * (restrictedFracForm E s Ω (x k) (RV (f k)) +
        ⟪y k, restrictedFracToL2CLM E s Ω (RV (f k))⟫_ℂ) =
        restrictedFracForm E s Ω (x k) (x k) + ⟪y k, y k⟫_ℂ := by
      rw [mul_add, hform_smul, hinner_smul]
    rw [hlhs] at hmul
    have hre := congrArg Complex.re hmul
    rw [Complex.add_re, Complex.re_ofReal_mul] at hre
    have hyy : (⟪y k, y k⟫_ℂ).re = ‖y k‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (y k)).symm
    rwa [hyy] at hre
  have hq_lim : Tendsto (fun k ↦ (restrictedFracForm E s Ω (x k) (x k)).re) atTop (𝓝 μ) := by
    have heq : (fun k ↦ (restrictedFracForm E s Ω (x k) (x k)).re) =
        fun k ↦ (μ + 1) * (⟪y k, f k⟫_ℂ).re - ‖y k‖ ^ 2 := by
      funext k; linarith [hq_add k]
    rw [heq]
    simpa using (hinner_yf.const_mul (μ + 1)).sub hy_norm_sq
  have hnorm_x_sq : ∀ k, ‖x k‖ ^ 2 = (μ + 1) * (⟪y k, f k⟫_ℂ).re := fun k ↦ by
    rw [← restrictedFracForm_add_norm_sq_eq hΩ hfr (x k)]
    exact hq_add k
  have hnorm_x_lim : Tendsto (fun k ↦ ‖x k‖ ^ 2) atTop (𝓝 (μ + 1)) := by
    simp_rw [hnorm_x_sq]
    simpa only [mul_one] using hinner_yf.const_mul (μ + 1)
  obtain ⟨M₀, hM₀⟩ := (Filter.Tendsto.bddAbove_range hnorm_x_lim)
  let M : ℝ := Real.sqrt (max M₀ 0)
  have hx_bdd : ∀ k, ‖x k‖ ≤ M := fun k ↦ by
    have h1 : ‖x k‖ ^ 2 ≤ max M₀ 0 := (hM₀ ⟨k, rfl⟩).trans (le_max_left M₀ 0)
    exact Real.le_sqrt_of_sq_le h1
  let ur : ℕ → RealFracSobolev E s := fun k ↦ (x k).ofLp.re.1
  let ui : ℕ → RealFracSobolev E s := fun k ↦ (x k).ofLp.im.1
  have hur_bdd_M : ∀ k, ‖ur k‖ ≤ M := fun k ↦ by
    have h1 : ‖ur k‖ ^ 2 ≤ ‖x k‖ ^ 2 := by
      change ‖(x k).ofLp.re‖ ^ 2 ≤ ‖x k‖ ^ 2
      rw [WithLp.complexification_norm_sq_eq (x k)]
      linarith [sq_nonneg ‖(x k).ofLp.im‖]
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (h1.trans
      ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr (hx_bdd k)))
  have hui_bdd_M : ∀ k, ‖ui k‖ ≤ M := fun k ↦ by
    have h1 : ‖ui k‖ ^ 2 ≤ ‖x k‖ ^ 2 := by
      change ‖(x k).ofLp.im‖ ^ 2 ≤ ‖x k‖ ^ 2
      rw [WithLp.complexification_norm_sq_eq (x k)]
      linarith [sq_nonneg ‖(x k).ofLp.re‖]
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (h1.trans
      ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr (hx_bdd k)))
  obtain ⟨ur₀, φ₁, hφ₁, hur_weak⟩ := exists_weak_tendsto_subseq ⟨M, hur_bdd_M⟩
  obtain ⟨ui₀, φ₂, hφ₂, hui_weak⟩ := exists_weak_tendsto_subseq
    (u := fun k ↦ ui (φ₁ k)) ⟨M, fun k ↦ hui_bdd_M (φ₁ k)⟩
  let ψ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ k)
  have hψ_strict : StrictMono ψ := hφ₁.comp hφ₂
  have hur_weak' : Tendsto (fun k ↦ toWeakSpace ℝ (RealFracSobolev E s) (ur (ψ k))) atTop
      (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) ur₀)) :=
    hur_weak.comp hφ₂.tendsto_atTop
  have hy_weak_null : ∀ g : Lp ℂ 2 (volume.restrict Ω),
      Tendsto (fun k ↦ ⟪y (ψ k), g⟫_ℂ) atTop (𝓝 0) := fun g ↦ by
    have h1 : Tendsto (fun k ↦ ⟪f (ψ k), g⟫_ℂ) atTop (𝓝 0) :=
      (tendsto_zero_weak_of_orthonormal f hf_orth g).comp hψ_strict.tendsto_atTop
    have h2 : Tendsto (fun k ↦ ⟪y (ψ k) - f (ψ k), g⟫_ℂ) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ norm_inner_le_norm (y (ψ k) - f (ψ k)) g) ?_
      have h3 := (hy_sub_f.comp hψ_strict.tendsto_atTop).mul_const ‖g‖
      rw [zero_mul] at h3
      exact h3
    have heq : (fun k ↦ ⟪y (ψ k), g⟫_ℂ) = fun k ↦ ⟪y (ψ k) - f (ψ k), g⟫_ℂ + ⟪f (ψ k), g⟫_ℂ := by
      funext k; rw [inner_sub_left]; ring
    rw [heq]; simpa using h2.add h1
  have htoLp_weak : ∀ {u_seq : ℕ → RealFracSobolev E s} {u₀ : RealFracSobolev E s}
      (hu_mem : ∀ k, u_seq k ∈ supportedInClosureSubmodule E s Ω),
      Tendsto (fun k ↦ toWeakSpace ℝ (RealFracSobolev E s) (u_seq k)) atTop
        (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) u₀)) →
      (∀ g : Lp ℝ 2 (volume.restrict Ω),
        Tendsto (fun k ↦ ⟪restrictedRealToL2CLM s Ω ⟨u_seq k, hu_mem k⟩, g⟫_ℝ) atTop (𝓝 0)) →
      u₀ = 0 := by
    intro u_seq u₀ hu_mem hu_weak hg_null
    have hweak_Lp : ∀ v : Lp ℝ 2 (volume : Measure E),
        Tendsto (fun k ↦ ⟪(u_seq k).toLp, v⟫_ℝ) atTop (𝓝 ⟪u₀.toLp, v⟫_ℝ) := fun v ↦ by
      simpa only [ContinuousLinearMap.comp_apply, RealFracSobolev.toLpCLM_apply,
        innerSL_apply_apply, real_inner_comm] using
        (tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak)
          ((innerSL ℝ v).comp RealFracSobolev.toLpCLM)
    have hmem_u₀ : MemLp (u₀.toLp : E → ℝ) 2 (volume : Measure E) := Lp.memLp u₀.toLp
    have hcl_meas : MeasurableSet (closure Ω) :=
      (isClosed_closure (s := Ω)).measurableSet
    have hv_memLp : MemLp ((closure Ω)ᶜ.indicator (u₀.toLp : E → ℝ)) 2 (volume : Measure E) :=
      hmem_u₀.indicator hcl_meas.compl.nullMeasurableSet
    let v_out : Lp ℝ 2 (volume : Measure E) := hv_memLp.toLp ((closure Ω)ᶜ.indicator u₀.toLp)
    have hv_out_ae : (v_out : E → ℝ) =ᵐ[volume] (closure Ω)ᶜ.indicator u₀.toLp :=
      hv_memLp.coeFn_toLp
    have hzero_out : ⟪u₀.toLp, v_out⟫_ℝ = 0 := by
      have hconst0 : ∀ k, ⟪(u_seq k).toLp, v_out⟫_ℝ = 0 := fun k ↦ by
        rw [L2.inner_def]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hv_out_ae, mem_supportedInClosureSubmodule_iff.mp (hu_mem k)]
          with z hz_ind hz_supp
        rw [RCLike.inner_apply, conj_trivial]
        change v_out z * u_seq k z = 0
        rw [hz_ind]
        by_cases hz : z ∈ closure Ω
        · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz), zero_mul]
        · rw [hz_supp hz, mul_zero]
      have hlim0 := hweak_Lp v_out
      simp_rw [hconst0] at hlim0
      exact tendsto_nhds_unique hlim0 tendsto_const_nhds
    have hnorm_out : ‖v_out‖ ^ 2 = 0 := by
      rw [lp_real_norm_sq_eq_integral_ims]
      have heq : ∫ z : E, (v_out z) ^ 2 = ⟪u₀.toLp, v_out⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae (hv_out_ae.mono fun z hz ↦ ?_)
        change (v_out z) ^ 2 = ⟪u₀.toLp z, v_out z⟫_ℝ
        rw [RCLike.inner_apply, conj_trivial, hz]
        by_cases hzc : z ∈ (closure Ω)ᶜ <;> simp [Set.indicator, hzc, sq]
      rw [heq, hzero_out]
    have hv_out_0 : v_out = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_out)
    have hu₀_out : ∀ᵐ z ∂volume, z ∉ closure Ω → u₀.toLp z = 0 := by
      filter_upwards [hv_out_ae, Lp.coeFn_zero ℝ 2 (volume : Measure E),
        show (v_out : E → ℝ) =ᵐ[volume] (0 : Lp ℝ 2 (volume : Measure E)) from by
          rw [hv_out_0]]
        with z h1 h2 h3 hzc
      have h4 : (closure Ω)ᶜ.indicator u₀.toLp z = 0 := h1.symm.trans (h3.trans h2)
      rwa [Set.indicator_of_mem (Set.mem_compl hzc)] at h4
    have hu₀_mem : u₀ ∈ supportedInClosureSubmodule E s Ω :=
      mem_supportedInClosureSubmodule_iff.mpr hu₀_out
    have hu₀_in : restrictedRealToL2CLM s Ω ⟨u₀, hu₀_mem⟩ = 0 := by
      refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
      set g : Lp ℝ 2 (volume.restrict Ω) := restrictedRealToL2CLM s Ω ⟨u₀, hu₀_mem⟩
      let S := supportedInClosureSubmodule E s Ω
      let φ : RealFracSobolev E s →L[ℝ] ℝ :=
        ((innerSL ℝ g).comp (restrictedRealToL2CLM s Ω)).comp S.orthogonalProjectionOnto
      have hproj_mem : ∀ (w : RealFracSobolev E s) (hw : w ∈ S),
          S.orthogonalProjectionOnto w = ⟨w, hw⟩ := fun w hw ↦
        S.orthogonalProjectionOnto_mem_subspace_eq_self ⟨w, hw⟩
      have hφ_apply : ∀ (w : RealFracSobolev E s) (hw : w ∈ S),
          φ w = ⟪restrictedRealToL2CLM s Ω ⟨w, hw⟩, g⟫_ℝ := fun w hw ↦ by
        simp only [φ, ContinuousLinearMap.comp_apply, hproj_mem w hw, innerSL_apply_apply]
        exact real_inner_comm _ _
      have h1 : Tendsto (fun k ↦ φ (u_seq k)) atTop (𝓝 (φ u₀)) :=
        (tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak) φ
      have h2 : Tendsto (fun k ↦ φ (u_seq k)) atTop (𝓝 0) :=
        (hg_null g).congr fun k ↦ (hφ_apply (u_seq k) (hu_mem k)).symm
      have h0 : φ u₀ = 0 := tendsto_nhds_unique h1 h2
      rwa [hφ_apply u₀ hu₀_mem] at h0
    have hnorm0 : ‖u₀.toLp‖ = 0 := by
      rw [← norm_restrictedRealToL2CLM hΩ hfr ⟨u₀, hu₀_mem⟩, hu₀_in, norm_zero]
    exact toLp_injective (norm_eq_zero.mp hnorm0)
  have hur_mem : ∀ k, ur k ∈ supportedInClosureSubmodule E s Ω := fun k ↦ (x k).ofLp.re.2
  have hui_mem : ∀ k, ui k ∈ supportedInClosureSubmodule E s Ω := fun k ↦ (x k).ofLp.im.2
  have hur_null : ∀ g : Lp ℝ 2 (volume.restrict Ω),
      Tendsto (fun k ↦ ⟪restrictedRealToL2CLM s Ω ⟨ur (ψ k), hur_mem (ψ k)⟩, g⟫_ℝ) atTop
        (𝓝 0) := fun g ↦ by
    let gℂ : Lp ℂ 2 (volume.restrict Ω) := Complex.ofRealCLM.compLpL 2 (volume.restrict Ω) g
    have hinner : ∀ k, ⟪restrictedRealToL2CLM s Ω ⟨ur (ψ k), hur_mem (ψ k)⟩, g⟫_ℝ =
        (⟪y (ψ k), gℂ⟫_ℂ).re := fun k ↦ by
      rw [L2.inner_def, L2.inner_def]
      change _ = Complex.reCLM (∫ z, ⟪y (ψ k) z, gℂ z⟫_ℂ ∂(volume.restrict Ω))
      rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_restrictedRealToL2CLM ⟨ur (ψ k), hur_mem (ψ k)⟩,
        coeFn_restrictedFracToL2CLM (x (ψ k)),
        Complex.ofRealCLM.coeFn_compLp g] with z h1 h2 h3
      dsimp only [y, gℂ]
      change ⟪(restrictedRealToL2CLM s Ω ⟨ur (ψ k), hur_mem (ψ k)⟩) z, g z⟫_ℝ =
        Complex.reCLM ⟪(restrictedFracToL2CLM E s Ω (x (ψ k))) z,
          (Complex.ofRealCLM.compLp g) z⟫_ℂ
      rw [h1, h2, h3, Complex.ofRealCLM_apply, RCLike.inner_apply, RCLike.inner_apply,
        Complex.reCLM_apply]
      simp [ur, mul_comm]
    simp_rw [hinner]
    have hre : Tendsto (fun k ↦ (⟪y (ψ k), gℂ⟫_ℂ).re) atTop (𝓝 (0 : ℂ).re) :=
      (Complex.continuous_re.tendsto 0).comp (hy_weak_null gℂ)
    simpa only [Complex.zero_re] using hre
  have hui_null : ∀ g : Lp ℝ 2 (volume.restrict Ω),
      Tendsto (fun k ↦ ⟪restrictedRealToL2CLM s Ω ⟨ui (ψ k), hui_mem (ψ k)⟩, g⟫_ℝ) atTop
        (𝓝 0) := fun g ↦ by
    let gℂ : Lp ℂ 2 (volume.restrict Ω) :=
      Complex.I • Complex.ofRealCLM.compLpL 2 (volume.restrict Ω) g
    have hinner : ∀ k, ⟪restrictedRealToL2CLM s Ω ⟨ui (ψ k), hui_mem (ψ k)⟩, g⟫_ℝ =
        (⟪y (ψ k), gℂ⟫_ℂ).re := fun k ↦ by
      rw [L2.inner_def, L2.inner_def]
      change _ = Complex.reCLM (∫ z, ⟪y (ψ k) z, gℂ z⟫_ℂ ∂(volume.restrict Ω))
      rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_restrictedRealToL2CLM ⟨ui (ψ k), hui_mem (ψ k)⟩,
        coeFn_restrictedFracToL2CLM (x (ψ k)),
        Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp g),
        Complex.ofRealCLM.coeFn_compLp g] with z h1 h2 h3 h4
      dsimp only [y, gℂ]
      change ⟪(restrictedRealToL2CLM s Ω ⟨ui (ψ k), hui_mem (ψ k)⟩) z, g z⟫_ℝ =
        Complex.reCLM ⟪(restrictedFracToL2CLM E s Ω (x (ψ k))) z,
          (Complex.I • Complex.ofRealCLM.compLp g) z⟫_ℂ
      rw [h1, h2, h3, Pi.smul_apply, h4, Complex.ofRealCLM_apply, RCLike.inner_apply,
        RCLike.inner_apply, Complex.reCLM_apply]
      simp [ui, Complex.mul_re, mul_comm]
    simp_rw [hinner]
    have hre : Tendsto (fun k ↦ (⟪y (ψ k), gℂ⟫_ℂ).re) atTop (𝓝 (0 : ℂ).re) :=
      (Complex.continuous_re.tendsto 0).comp (hy_weak_null gℂ)
    simpa only [Complex.zero_re] using hre
  have hur₀_zero : ur₀ = 0 :=
    htoLp_weak (fun k ↦ hur_mem (ψ k)) hur_weak' hur_null
  have hui₀_zero : ui₀ = 0 :=
    htoLp_weak (fun k ↦ hui_mem (ψ k)) hui_weak hui_null
  have hur_ball : Tendsto (fun k ↦ ∫ z in ball (0 : E) R₀, (ur (ψ k) z) ^ 2) atTop (𝓝 0) := by
    have h := tendsto_setIntegral_sq_sub_zero_of_weak hs₀ R₀ hur_weak'
    rw [hur₀_zero] at h
    refine h.congr fun k ↦ setIntegral_congr_ae isOpen_ball.measurableSet ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E)] with z hz _
    rw [toLp_zero, hz, Pi.zero_apply, sub_zero]
  have hui_ball : Tendsto (fun k ↦ ∫ z in ball (0 : E) R₀, (ui (ψ k) z) ^ 2) atTop (𝓝 0) := by
    have h := tendsto_setIntegral_sq_sub_zero_of_weak hs₀ R₀ hui_weak
    rw [hui₀_zero] at h
    refine h.congr fun k ↦ setIntegral_congr_ae isOpen_ball.measurableSet ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E)] with z hz _
    rw [toLp_zero, hz, Pi.zero_apply, sub_zero]
  have hmid_bd : ∀ w : RealFracSobolev E s,
      ‖(mulBoundedLipschitz hs₀ hs₁ (hη_lip 0) zero_le_one (hη_bdd 0) w).toLp‖ ^ 2 ≤
        ∫ z in ball (0 : E) R₀, (w.toLp z) ^ 2 := fun w ↦ by
    rw [lp_real_norm_sq_eq_integral_ims]
    set v := mulBoundedLipschitz hs₀ hs₁ (hη_lip 0) zero_le_one (hη_bdd 0) w
    have hsq_int : Integrable (fun z : E ↦ (w.toLp z) ^ 2) volume :=
      (Lp.memLp w.toLp).integrable_sq
    have hv_eq : ∫ z : E, (v.toLp z) ^ 2 = ∫ z in ball (0 : E) R₀, (v.toLp z) ^ 2 := by
      rw [← integral_add_compl (s := ball (0 : E) R₀) isOpen_ball.measurableSet
        (Lp.memLp v.toLp).integrable_sq]
      have hcompl : ∫ z in (ball (0 : E) R₀)ᶜ, (v.toLp z) ^ 2 = 0 := by
        refine setIntegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [mulBoundedLipschitz_toLp_ae hs₀ hs₁ (hη_lip 0) zero_le_one (hη_bdd 0) w]
          with z hz hz_not
        have hη0 : η 0 z = 0 := by
          by_contra hne
          exact hz_not (hR₀_sub (hη0_supp z hne))
        rw [hz, hη0, zero_mul, zero_pow two_ne_zero]
      rw [hcompl, add_zero]
    rw [hv_eq]
    refine setIntegral_mono_ae_restrict ((Lp.memLp v.toLp).integrable_sq.integrableOn)
      hsq_int.integrableOn ?_
    filter_upwards [ae_restrict_of_ae
      (mulBoundedLipschitz_toLp_ae hs₀ hs₁ (hη_lip 0) zero_le_one (hη_bdd 0) w)] with z hz
    rw [hz, mul_pow]
    have h1 : (η 0 z) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg (η 0 z)) (hη_bdd 0 z) 2
    exact mul_le_of_le_one_left (sq_nonneg _) h1
  have hims_w : ∀ (w : RealFracSobolev E s) (hw : w ∈ supportedInClosureSubmodule E s Ω),
      Λ * ‖w.toLp‖ ^ 2 - Λ * (∫ z in ball (0 : E) R₀, (w.toLp z) ^ 2) - ε * ‖w.toLp‖ ^ 2 ≤
        w.fracSeminormSq := fun w hw ↦ by
    have hims := nonlocal_ims_lower_bound hs₀ hs₁ hη_lip hη_bdd hη_sum w
    have hnorm_sum := sum_norm_sq_mulBoundedLipschitz hs₀ hs₁ hη_lip hη_bdd hη_sum w
    have hsplit_en :
        ∑ j : Fin (m + 1),
            (mulBoundedLipschitz hs₀ hs₁ (hη_lip j) zero_le_one (hη_bdd j) w).fracSeminormSq =
          (mulBoundedLipschitz hs₀ hs₁ (hη_lip 0) zero_le_one (hη_bdd 0) w).fracSeminormSq +
            ∑ j : Fin m, (mulBoundedLipschitz hs₀ hs₁ (hη_lip j.succ) zero_le_one
              (hη_bdd j.succ) w).fracSeminormSq :=
      Fin.sum_univ_succ _
    have hsplit_l2 :
        ∑ j : Fin (m + 1),
            ‖(mulBoundedLipschitz hs₀ hs₁ (hη_lip j) zero_le_one (hη_bdd j) w).toLp‖ ^ 2 =
          ‖(mulBoundedLipschitz hs₀ hs₁ (hη_lip 0) zero_le_one (hη_bdd 0) w).toLp‖ ^ 2 +
            ∑ j : Fin m, ‖(mulBoundedLipschitz hs₀ hs₁ (hη_lip j.succ) zero_le_one
              (hη_bdd j.succ) w).toLp‖ ^ 2 :=
      Fin.sum_univ_succ _
    have hext_sum :
        Λ * ∑ j : Fin m, ‖(mulBoundedLipschitz hs₀ hs₁ (hη_lip j.succ) zero_le_one
            (hη_bdd j.succ) w).toLp‖ ^ 2 ≤
          ∑ j : Fin m, (mulBoundedLipschitz hs₀ hs₁ (hη_lip j.succ) zero_le_one
            (hη_bdd j.succ) w).fracSeminormSq := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ hext j ⟨w, hw⟩
    have h0_nn : 0 ≤ (mulBoundedLipschitz hs₀ hs₁ (hη_lip 0) zero_le_one
        (hη_bdd 0) w).fracSeminormSq := fracSeminormSq_nonneg _
    have herr_w : ((m : ℝ) + 1) * cutoffGagliardoConst E s * (L : ℝ) ^ (2 * s) *
        ‖w.toLp‖ ^ 2 ≤ ε * ‖w.toLp‖ ^ 2 :=
      mul_le_mul_of_nonneg_right herr (sq_nonneg _)
    have hmid_l2 := hmid_bd w
    have hΛ_nn : 0 ≤ Λ := by linarith
    have hcomb1 : Λ * (‖w.toLp‖ ^ 2 - ∫ z in ball (0 : E) R₀, (w.toLp z) ^ 2) ≤
        Λ * ∑ j : Fin m, ‖(mulBoundedLipschitz hs₀ hs₁ (hη_lip j.succ) zero_le_one
          (hη_bdd j.succ) w).toLp‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ hΛ_nn
      linarith
    have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
    rw [hm1] at hims
    linarith
  have hineq_k : ∀ k,
      (Λ - ε) * ‖y (ψ k)‖ ^ 2 -
          Λ * ((∫ z in ball (0 : E) R₀, (ur (ψ k) z) ^ 2) +
            (∫ z in ball (0 : E) R₀, (ui (ψ k) z) ^ 2)) ≤
        (restrictedFracForm E s Ω (x (ψ k)) (x (ψ k))).re := fun k ↦ by
    have h1 := hims_w (ur (ψ k)) (hur_mem (ψ k))
    have h2 := hims_w (ui (ψ k)) (hui_mem (ψ k))
    have hnorm_y : ‖y (ψ k)‖ ^ 2 = ‖(ur (ψ k)).toLp‖ ^ 2 + ‖(ui (ψ k)).toLp‖ ^ 2 :=
      norm_sq_restrictedFracToL2CLM hΩ hfr (x (ψ k))
    have hform_x : (restrictedFracForm E s Ω (x (ψ k)) (x (ψ k))).re =
        (ur (ψ k)).fracSeminormSq + (ui (ψ k)).fracSeminormSq :=
      restrictedFracForm_self_re (x (ψ k))
    rw [hnorm_y, hform_x]
    linarith
  have hlim_lhs :
      Tendsto (fun k ↦ (Λ - ε) * ‖y (ψ k)‖ ^ 2 -
        Λ * ((∫ z in ball (0 : E) R₀, (ur (ψ k) z) ^ 2) +
          (∫ z in ball (0 : E) R₀, (ui (ψ k) z) ^ 2))) atTop (𝓝 (Λ - ε)) := by
    have h1 : Tendsto (fun k ↦ (Λ - ε) * ‖y (ψ k)‖ ^ 2) atTop (𝓝 (Λ - ε)) := by
      have h1' := (hy_norm_sq.comp hψ_strict.tendsto_atTop).const_mul (Λ - ε)
      rw [mul_one] at h1'
      exact h1'
    have h2 : Tendsto (fun k ↦ Λ * ((∫ z in ball (0 : E) R₀, (ur (ψ k) z) ^ 2) +
        (∫ z in ball (0 : E) R₀, (ui (ψ k) z) ^ 2))) atTop (𝓝 0) := by
      have h2' := (hur_ball.add hui_ball).const_mul Λ
      rw [add_zero, mul_zero] at h2'
      exact h2'
    have h3 := h1.sub h2
    rw [sub_zero] at h3
    exact h3
  have hlim_rhs : Tendsto (fun k ↦ (restrictedFracForm E s Ω (x (ψ k)) (x (ψ k))).re) atTop
      (𝓝 μ) := hq_lim.comp hψ_strict.tendsto_atTop
  have hle_lim : Λ - ε ≤ μ := le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs hineq_k
  dsimp [ε] at hle_lim
  linarith

end PerssonThreshold

/-! ### Part 4: Linear Isometry Invariance of `RealFracSobolev.fracSeminormSq` -/

section LinearIsometryInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem gagliardoLIntegral_compMeasurePreservingₗᵢ (s : ℝ)
    (R : E ≃ₗᵢ[ℝ] E) (f : Lp ℝ 2 (volume : Measure E)) :
    gagliardoLIntegral s (Lp.compMeasurePreservingₗᵢ ℝ R R.measurePreserving f) =
      gagliardoLIntegral s f := by
  set v := Lp.compMeasurePreservingₗᵢ ℝ R R.measurePreserving f
  rw [gagliardoLIntegral_def, gagliardoLIntegral_def]
  have hmp : MeasurePreserving R.symm volume volume := R.symm.measurePreserving
  rw [← hmp.lintegral_comp_emb R.symm.toHomeomorph.measurableEmbedding]
  refine lintegral_congr fun h ↦ ?_
  rw [← hmp.lintegral_comp_emb R.symm.toHomeomorph.measurableEmbedding]
  have hae : (v : E → ℝ) =ᵐ[volume] fun x : E ↦ f (R x) :=
    Lp.coeFn_compMeasurePreserving f R.measurePreserving
  have hae_sym : (fun y : E ↦ v (R.symm y)) =ᵐ[volume] f := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hae] with y hy
    rw [hy, R.apply_symm_apply]
  have hnorm : ‖R.symm h‖ₑ = ‖h‖ₑ := by rw [← ofReal_norm, ← ofReal_norm, R.symm.norm_map]
  rw [hnorm]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [(measurePreserving_add_right volume h).quasiMeasurePreserving.ae hae_sym,
    hae_sym] with x hx1 hx2
  change ‖v (R.symm x + R.symm h) - v (R.symm x)‖ₑ ^ 2 = ‖f (x + h) - f x‖ₑ ^ 2
  rw [← R.symm.map_add, hx1, hx2]

private theorem memSobolev_compLinearIsometryEquiv {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (R : E ≃ₗᵢ[ℝ] E) (u : RealFracSobolev E s) :
    TemperedDistribution.MemSobolev s 2
      (Lp.toTemperedDistribution
        (Complex.ofRealCLM.compLp
          (Lp.compMeasurePreservingₗᵢ ℝ R R.measurePreserving u.toLp))) := by
  rw [memSobolev_iff_memLp_rpow_smul_fourier hs₀.le]
  set v := Lp.compMeasurePreservingₗᵢ ℝ R R.measurePreserving u.toLp
  set F : Lp ℂ 2 (volume : Measure E) := 𝓕 (Complex.ofRealCLM.compLp v)
  have hmeas : AEStronglyMeasurable (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ) volume :=
    ((continuous_const.mul continuous_norm).rpow_const
      (fun _ ↦ Or.inr hs₀.le)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable F)
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero : (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ) = 0 := by
      ext ξ; simp [Subsingleton.elim ξ 0, Real.zero_rpow hs₀.ne']
    change MemLp (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ) 2 volume
    rw [hzero]; exact MemLp.zero
  · have hgag := gagliardoLIntegral_compMeasurePreservingₗᵢ s R u.toLp
    rw [gagliardoLIntegral_eq_mul_fourier hs₀ hs₁ v,
      gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ u] at hgag
    have hfin : gagliardoConst E s *
        (∫⁻ ξ : E, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2) < ⊤ := by
      change gagliardoConst E s *
        (∫⁻ ξ : E, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) *
          ‖(𝓕 (Complex.ofRealCLM.compLp v)) ξ‖ₑ ^ 2) < ⊤
      exact hgag.trans_lt
        (ENNReal.mul_lt_top (gagliardoConst_ne_top hs₀ hs₁).lt_top ENNReal.ofReal_lt_top)
    have hfour_lt : (∫⁻ ξ : E, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2) < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (gagliardoConst_pos (E := E) s).ne'] at hfin
      exact lt_irrefl ⊤ hfin
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas]
    simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
    have hpt : ∀ ξ : E, ‖((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ‖ₑ ^ 2 =
        ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2 := fun ξ ↦ by
      rw [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) s),
        ← ENNReal.ofReal_pow (Real.rpow_nonneg (by positivity) s), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm s 2]
    simp_rw [hpt]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfour_lt.ne

/-- Pullback of a real fractional Sobolev function `u : RealFracSobolev E s` along a linear
isometry equivalence `R : E ≃ₗᵢ[ℝ] E`. -/
def compLinearIsometryEquiv {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (R : E ≃ₗᵢ[ℝ] E) :
    RealFracSobolev E s →L[ℝ] RealFracSobolev E s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨Lp.compMeasurePreservingₗᵢ ℝ R R.measurePreserving u.toLp,
          memSobolev_compLinearIsometryEquiv hs₀ hs₁ R u⟩
      map_add' := fun u v ↦ toLp_injective <| by simp [toLp_add]
      map_smul' := fun c u ↦ toLp_injective <| by simp [toLp_smul] }
    1
    (fun u ↦ by
      rw [one_mul]
      set v : RealFracSobolev E s :=
        ⟨Lp.compMeasurePreservingₗᵢ ℝ R R.measurePreserving u.toLp,
          memSobolev_compLinearIsometryEquiv hs₀ hs₁ R u⟩
      have htoLp : ‖v.toLp‖ = ‖u.toLp‖ :=
        (Lp.compMeasurePreservingₗᵢ ℝ R R.measurePreserving).norm_map u.toLp
      have hsemi : v.fracSeminormSq = u.fracSeminormSq := by
        rcases subsingleton_or_nontrivial E with hsub | hnt
        · have hsub0 : ∀ w : RealFracSobolev E s, w.fracSeminormSq = 0 := fun w ↦ by
            rw [w.fracSeminormSq_eq_integral hs₀.le]
            refine integral_eq_zero_of_ae (.of_forall fun ξ ↦ ?_)
            simp [Subsingleton.elim ξ 0, Real.zero_rpow (by positivity : 2 * s ≠ 0)]
          rw [hsub0, hsub0]
        · have hgag := gagliardoLIntegral_compMeasurePreservingₗᵢ s R u.toLp
          change gagliardoLIntegral s v.toLp = _ at hgag
          rw [gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ v,
            gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ u] at hgag
          have hof := (ENNReal.mul_right_inj (gagliardoConst_pos (E := E) s).ne'
            (gagliardoConst_ne_top hs₀ hs₁)).mp hgag
          exact (ENNReal.ofReal_eq_ofReal_iff (fracSeminormSq_nonneg v)
            (fracSeminormSq_nonneg u)).mp hof
      refine (sq_le_sq₀ (norm_nonneg v) (norm_nonneg u)).mp ?_
      rw [v.norm_sq_eq, u.norm_sq_eq, htoLp, hsemi])

/-- Almost-everywhere evaluation of `compLinearIsometryEquiv`. -/
theorem compLinearIsometryEquiv_toLp_ae {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (R : E ≃ₗᵢ[ℝ] E)
    (u : RealFracSobolev E s) :
    (compLinearIsometryEquiv hs₀ hs₁ R u).toLp =ᵐ[volume] fun x : E ↦ u.toLp (R x) :=
  Lp.coeFn_compMeasurePreserving u.toLp R.measurePreserving

/-- `L²` norm invariance of `compLinearIsometryEquiv`. -/
@[simp]
theorem norm_compLinearIsometryEquiv_toLp {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (R : E ≃ₗᵢ[ℝ] E)
    (u : RealFracSobolev E s) :
    ‖(compLinearIsometryEquiv hs₀ hs₁ R u).toLp‖ = ‖u.toLp‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ R R.measurePreserving).norm_map u.toLp

/-- **Exact invariance of `fracSeminormSq` under linear isometry equivalences** (`R : E ≃ₗᵢ[ℝ] E`):
`(compLinearIsometryEquiv hs₀ hs₁ R u).fracSeminormSq = u.fracSeminormSq`. -/
@[simp]
theorem fracSeminormSq_compLinearIsometryEquiv {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (R : E ≃ₗᵢ[ℝ] E) (u : RealFracSobolev E s) :
    (compLinearIsometryEquiv hs₀ hs₁ R u).fracSeminormSq = u.fracSeminormSq := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hsub0 : ∀ w : RealFracSobolev E s, w.fracSeminormSq = 0 := fun w ↦ by
      rw [w.fracSeminormSq_eq_integral hs₀.le]
      refine integral_eq_zero_of_ae (.of_forall fun ξ ↦ ?_)
      simp [Subsingleton.elim ξ 0, Real.zero_rpow (by positivity : 2 * s ≠ 0)]
    rw [hsub0, hsub0]
  · set v := compLinearIsometryEquiv hs₀ hs₁ R u
    have hgag : gagliardoLIntegral s v.toLp = gagliardoLIntegral s u.toLp :=
      gagliardoLIntegral_compMeasurePreservingₗᵢ s R u.toLp
    rw [gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ v,
      gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ u] at hgag
    have hof : ENNReal.ofReal v.fracSeminormSq = ENNReal.ofReal u.fracSeminormSq :=
      (ENNReal.mul_right_inj (gagliardoConst_pos (E := E) s).ne'
        (gagliardoConst_ne_top hs₀ hs₁)).mp hgag
    exact (ENNReal.ofReal_eq_ofReal_iff (fracSeminormSq_nonneg v)
      (fracSeminormSq_nonneg u)).mp hof

end LinearIsometryInvariance

end TauCeti.RealFracSobolev
