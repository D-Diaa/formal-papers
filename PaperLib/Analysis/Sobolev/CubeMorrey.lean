module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Convex.Measure
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Higher-Order Supercritical Morrey--Sobolev Estimates on Convex Domains and Cubes

Let `E` be a finite-dimensional real normed space of dimension `d = finrank ℝ E`, let `μ` be an
additive Haar measure on `E`, and let `F` be a real Banach space. For every exponent `1 ≤ p < ∞`
and derivative order `l : ℕ` in the supercritical regime `d < l * p`, this module proves pointwise
`L^∞` Sobolev bounds on bounded convex open sets, compact convex bodies with nonempty interior,
closed balls, and closed cubes `[-δ, δ]^d`.

The proof combines:
1. Higher-order Taylor expansion with integral remainder
   (`map_add_eq_sum_add_integral_iteratedFDeriv`) along segments `s ↦ x + s • (y - x)` inside a
   star-convex domain;
2. Homothety change of variables and Tonelli's theorem
   (`TauCeti.setLIntegral_closedBall_lintegral_pow_segment_le`), converting the integrated Taylor
   remainder into the order-`l` Riesz potential `∫⁻ w, ‖D^l u w‖ₑ * ‖x - w‖ₑ ^ (l - d) ∂μ`;
3. `L^p → L^∞` boundedness of the order-`l` Riesz potential for `1 ≤ p < ∞` and `d < l * p`
   (`TauCeti.setLIntegral_mul_enorm_sub_rpow_sub_finrank_le`), handling both the endpoint `p = 1`
   (where `l - d ≥ 1`) and `1 < p` (via Hölder's inequality and the radial norm-power integral
   `TauCeti.setLIntegral_closedBall_enorm_sub_rpow`).

On compact convex sets with nonempty interior (in particular, closed balls and closed cubes
`[-δ, δ]^d`), `UniqueDiffOn`, measure-zero convex frontiers, and interior density yield automatic
integrability of `‖D^k u‖^p` and boundary-inclusive supremum bounds, together with a coordinate
partial-derivative form on `Fin d → ℝ`. Finally, two supercritical sharpness counterexamples show
that the estimate fails for `l = 0` in every dimension `d ≥ 1` and for `d = 2, l = 1, p = 1`.

## Main declarations

* `TauCeti.setLIntegral_closedBall_lintegral_pow_segment_le`: higher-order segment-averaging bound
  producing the order-`(m + 1)` Riesz potential.
* `TauCeti.setLIntegral_mul_enorm_sub_rpow_sub_finrank_le`: `L^p → L^∞` bound for the order-`l`
  Riesz potential when `1 ≤ p` and `finrank ℝ E < l * p`.
* `TauCeti.enorm_le_of_starConvex_of_finrank_lt_mul`: explicit extended-nonnegative pointwise bound
  for `C^l` functions on star-convex open domains without integrability assumptions.
* `TauCeti.exists_norm_rpow_le_sum_setIntegral_iteratedFDeriv_of_convex`: uniform `p`-th power
  pointwise Sobolev bound on bounded convex open sets.
* `TauCeti.integrableOn_norm_iteratedFDeriv_rpow_of_isCompact_convex`,
  `TauCeti.exists_norm_rpow_le_sum_setIntegral_iteratedFDeriv_of_isCompact_convex`,
  `TauCeti.exists_sSup_norm_rpow_le_sum_setIntegral_iteratedFDeriv_of_isCompact_convex`:
  automatic integrability and boundary-inclusive pointwise / supremum Sobolev bounds on compact
  convex bodies with nonempty interior.
* `TauCeti.exists_norm_rpow_le_sum_setIntegral_iteratedFDeriv_closedBall`,
  `TauCeti.exists_norm_rpow_le_sum_setIntegral_iteratedFDeriv_cube`,
  `TauCeti.exists_sSup_norm_rpow_le_sum_setIntegral_iteratedFDeriv_cube`,
  `TauCeti.opNorm_le_sum_piSingle`,
  `TauCeti.exists_norm_rpow_le_sum_coord_iteratedFDeriv_cube`: specializations to closed balls,
  closed cubes `[-δ, δ]^d`, and coordinate partial derivatives.
* `TauCeti.not_exists_cube_morrey_zero`, `TauCeti.not_exists_cube_morrey_dim_two_order_one`:
  supercritical sharpness counterexamples at `l = 0` (`d ≥ 1, p ≥ 1`) and `d = 2, l = 1, p = 1`.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal Nat

/-! ### Elementary Helpers -/

section Helpers

/-- Hölder's inequality for `L^1` vs `L^p` on an arbitrary set `S` and `1 ≤ p`. -/
private theorem setLIntegral_le_rpow_measure_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {g : α → ℝ≥0∞} (hg : AEMeasurable g (μ.restrict S)) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ y in S, g y ∂μ ≤ (μ S) ^ (1 - 1 / p) * (∫⁻ y in S, g y ^ p ∂μ) ^ (1 / p) := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp
  · set q : ℝ := p / (p - 1) with hq_def
    have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
    have hq' : 1 / q = 1 - 1 / p := by rw [hq_def]; field_simp
    calc ∫⁻ y in S, g y ∂μ
        = ∫⁻ y in S, g y * 1 ∂μ := by simp
      _ ≤ (∫⁻ y in S, g y ^ p ∂μ) ^ (1 / p) * (∫⁻ _ in S, (1 : ℝ≥0∞) ^ q ∂μ) ^ (1 / q) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq hg aemeasurable_const
      _ = (μ S) ^ (1 - 1 / p) * (∫⁻ y in S, g y ^ p ∂μ) ^ (1 / p) := by simp [hq', mul_comm]

/-- Elementary `ℓ^1`-to-`ℓ^p` finite sum power inequality for nonnegative reals and `0 < p`. -/
private theorem sum_rpow_le_card_rpow_mul_sum {ι : Type*} {s : Finset ι} {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℝ} (hp : 0 < p) :
    (∑ i ∈ s, a i) ^ p ≤ (s.card : ℝ) ^ p * ∑ i ∈ s, a i ^ p := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [Real.zero_rpow hp.ne']
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image a hs
  have hsum : ∑ i ∈ s, a i ≤ (s.card : ℝ) * a j :=
    (Finset.sum_le_sum hmax).trans_eq (by simp)
  calc (∑ i ∈ s, a i) ^ p
      ≤ ((s.card : ℝ) * a j) ^ p := Real.rpow_le_rpow (Finset.sum_nonneg ha) hsum hp.le
    _ = (s.card : ℝ) ^ p * a j ^ p := Real.mul_rpow (Nat.cast_nonneg _) (ha j hj)
    _ ≤ (s.card : ℝ) ^ p * ∑ i ∈ s, a i ^ p := by
        gcongr
        exact Finset.single_le_sum (fun i hi ↦ Real.rpow_nonneg (ha i hi) p) hj

/-- Continuity of `iteratedFDeriv ℝ k u` on an open set `Ω` for `ContDiffOn ℝ n u Ω` with
`k ≤ n`. -/
private theorem continuousOn_iteratedFDeriv_of_isOpen {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E} {u : E → F}
    {n : WithTop ℕ∞} {k : ℕ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ n u Ω) (hk : (k : WithTop ℕ∞) ≤ n) :
    ContinuousOn (iteratedFDeriv ℝ k u) Ω :=
  (hu.continuousOn_iteratedFDerivWithin hk hΩ.uniqueDiffOn).congr fun _ hy ↦
    (iteratedFDerivWithin_of_isOpen k hΩ hy).symm

/-- Geometric properties of a closed cube `[-δ, δ]^d` (`δ > 0`): compactness, convexity,
nonempty interior, and containment in `ball 0 (2 * δ)`. -/
private theorem cube_geom {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    let Q : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-δ) δ
    IsCompact Q ∧ Convex ℝ Q ∧ (interior Q).Nonempty ∧ Q ⊆ ball (0 : Fin d → ℝ) (2 * δ) := by
  refine ⟨isCompact_univ_pi fun _ ↦ isCompact_Icc, convex_pi fun _ _ ↦ convex_Icc (-δ) δ,
    ⟨0, mem_interior.2 ⟨Set.pi Set.univ fun _ ↦ Set.Ioo (-δ) δ,
      Set.pi_mono fun _ _ ↦ Ioo_subset_Icc_self,
      isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo,
      fun _ _ ↦ ⟨neg_lt_zero.2 hδ, hδ⟩⟩⟩, ?_⟩
  intro y hy
  rw [mem_ball, dist_zero_right]
  have hle : ‖y‖ ≤ δ := (pi_norm_le_iff_of_nonneg hδ.le).2 fun i ↦ abs_le.2 (hy i trivial)
  linarith

/-- The sup-norm squared on `Fin d → ℝ` is bounded by the Euclidean sum of squares. -/
private theorem pi_norm_sq_le_sum_sq {d : ℕ} (y : Fin d → ℝ) :
    ‖y‖ ^ 2 ≤ ∑ i : Fin d, (y i) ^ 2 := by
  have hle : ‖y‖ ≤ Real.sqrt (∑ i : Fin d, (y i) ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦ by
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ i))
  calc ‖y‖ ^ 2 ≤ (Real.sqrt (∑ i : Fin d, (y i) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg y) hle 2
    _ = ∑ i : Fin d, (y i) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (y i))

end Helpers

/-! ### Higher-Order Segment Averaging and Riesz Potential Bounds -/

section RieszPotential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Homothety substitution `w = x + s • (y - x)` in the order-`(m + 1)` segment integral over
`closedBall x D`. -/
private theorem lintegral_comp_add_smul_sub_mul_pow_ite (μ : Measure E) [μ.IsAddHaarMeasure]
    (g : E → ℝ≥0∞) (m : ℕ) (x : E) (D : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ y, ENNReal.ofReal (s ^ m) * g (x + s • (y - x)) *
        (if ‖x - y‖ ≤ D then ‖x - y‖ₑ ^ (m + 1) else 0) ∂μ =
      ∫⁻ w, ENNReal.ofReal (s ^ (-(finrank ℝ E : ℝ) - 1)) *
        (g w * if ‖x - w‖ ≤ s * D then ‖x - w‖ₑ ^ (m + 1) else 0) ∂μ := by
  set f : E → ℝ≥0∞ := fun w ↦ g w * if ‖x - w‖ ≤ s * D then ‖x - w‖ₑ ^ (m + 1) else 0
  have hKf : ∀ y, ENNReal.ofReal (s ^ m) * g (x + s • (y - x)) *
      (if ‖x - y‖ ≤ D then ‖x - y‖ₑ ^ (m + 1) else 0) =
      ENNReal.ofReal s⁻¹ * f (AffineMap.homothety x s y) := by
    intro y
    have hw : AffineMap.homothety x s y = x + s • (y - x) := by
      rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm]
    have hnorm : ‖x - (x + s • (y - x))‖ = s * ‖x - y‖ := by
      rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs.le, norm_sub_rev]
    have henorm : ‖x - (x + s • (y - x))‖ₑ = ENNReal.ofReal s * ‖x - y‖ₑ := by
      rw [← ofReal_norm, hnorm, ENNReal.ofReal_mul hs.le, ofReal_norm]
    simp only [f, hw, hnorm, mul_le_mul_iff_right₀ hs]
    split_ifs
    · have hpow : (ENNReal.ofReal s * ‖x - y‖ₑ) ^ (m + 1) =
          ENNReal.ofReal (s ^ (m + 1)) * ‖x - y‖ₑ ^ (m + 1) := by
        rw [mul_pow, ENNReal.ofReal_pow hs.le]
      have hsc : ENNReal.ofReal s⁻¹ * ENNReal.ofReal (s ^ (m + 1)) = ENNReal.ofReal (s ^ m) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hs.le), pow_succ', ← mul_assoc,
          inv_mul_cancel₀ hs.ne', one_mul]
      rw [henorm, hpow, ← hsc]
      ring
    · simp
  calc
    _ = ∫⁻ y, ENNReal.ofReal s⁻¹ * f (AffineMap.homothety x s y) ∂μ := lintegral_congr hKf
    _ = ENNReal.ofReal s⁻¹ * (ENNReal.ofReal |(s ^ finrank ℝ E)⁻¹| * ∫⁻ w, f w ∂μ) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        Measure.lintegral_comp_homothety μ f x hs.ne']
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
        ← ENNReal.ofReal_mul (inv_nonneg.2 hs.le)]
      congr 2
      rw [abs_of_nonneg (by positivity), Real.rpow_sub hs, Real.rpow_neg hs.le,
        Real.rpow_natCast, Real.rpow_one, div_eq_mul_inv, mul_comm]

/-- **Higher-order segment averaging produces the order-`(m + 1)` Riesz potential.** Integrating
`s ↦ s ^ m * g (x + s • (y - x))` along the segments from `x` to `y ∈ closedBall x D`, weighted
by `‖x - y‖ ^ (m + 1)`, gives at most `D ^ d / d` times the Riesz potential
`∫⁻ w, g w * ‖x - w‖ₑ ^ (m + 1 - d) ∂μ`, where `d = finrank ℝ E`. -/
theorem setLIntegral_closedBall_lintegral_pow_segment_le {g : E → ℝ≥0∞}
    (hg : Measurable g) (m : ℕ) (x : E) (D : ℝ) :
    ∫⁻ y in closedBall x D,
        (∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ m) * g (x + s • (y - x))) *
          ‖x - y‖ₑ ^ (m + 1) ∂μ ≤
      ENNReal.ofReal (D ^ finrank ℝ E / finrank ℝ E) *
        ∫⁻ w, g w * ‖x - w‖ₑ ^ ((m + 1 : ℝ) - finrank ℝ E) ∂μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hzero : ∀ y : E, ‖x - y‖ₑ ^ (m + 1) = 0 := fun y ↦ by
      rw [Subsingleton.elim x y, sub_self, eNorm_zero, zero_pow (Nat.succ_ne_zero m)]
    simp [hzero]
  set n := finrank ℝ E
  have hn : 0 < n := finrank_pos
  set K : ℝ → E → ℝ≥0∞ := fun s y ↦
    ENNReal.ofReal (s ^ m) * g (x + s • (y - x)) *
      if ‖x - y‖ ≤ D then ‖x - y‖ₑ ^ (m + 1) else 0
  set L : ℝ → E → ℝ≥0∞ := fun s w ↦ ENNReal.ofReal (s ^ (-(n : ℝ) - 1)) *
    (g w * if ‖x - w‖ ≤ s * D then ‖x - w‖ₑ ^ (m + 1) else 0) with hL_def
  have hKmeas : Measurable (Function.uncurry fun y s ↦ K s y) := by
    refine ((?_ : Measurable fun q : E × ℝ ↦ ENNReal.ofReal (q.2 ^ m)).mul
        (hg.comp (?_ : Measurable fun q : E × ℝ ↦ x + q.2 • (q.1 - x)))).mul
      (Measurable.ite (measurableSet_le (?_ : Measurable fun q : E × ℝ ↦ ‖x - q.1‖)
        measurable_const) (?_ : Measurable fun q : E × ℝ ↦ ‖x - q.1‖ₑ ^ (m + 1))
        measurable_const)
    all_goals fun_prop
  have hLmeas : Measurable (Function.uncurry fun w s ↦ L s w) := by
    refine (?_ : Measurable fun q : E × ℝ ↦ ENNReal.ofReal (q.2 ^ (-(n : ℝ) - 1))).mul
      ((hg.comp measurable_fst).mul (Measurable.ite
        (measurableSet_le (?_ : Measurable fun q : E × ℝ ↦ ‖x - q.1‖)
          (?_ : Measurable fun q : E × ℝ ↦ q.2 * D))
        (?_ : Measurable fun q : E × ℝ ↦ ‖x - q.1‖ₑ ^ (m + 1)) measurable_const))
    all_goals fun_prop
  have hK : ∀ y, (closedBall x D).indicator
      (fun y ↦ (∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ m) * g (x + s • (y - x))) *
        ‖x - y‖ₑ ^ (m + 1)) y = ∫⁻ s in Ioc (0 : ℝ) 1, K s y := by
    intro y
    by_cases hy : y ∈ closedBall x D
    · rw [indicator_of_mem hy, ← lintegral_mul_const' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
      simp only [K, ite_eq_left (mem_closedBall_iff_norm'.1 hy)]
    · rw [indicator_of_notMem hy]
      simp [K, ite_eq_right (mt mem_closedBall_iff_norm'.2 hy)]
  calc
    _ = ∫⁻ y, (∫⁻ s in Ioc (0 : ℝ) 1, K s y) ∂μ :=
      (lintegral_indicator measurableSet_closedBall _).symm.trans (lintegral_congr hK)
    _ = ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ y, K s y ∂μ := lintegral_lintegral_swap hKmeas.aemeasurable
    _ = ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ w, L s w ∂μ := setLIntegral_congr_fun measurableSet_Ioc
      fun s hs ↦ lintegral_comp_add_smul_sub_mul_pow_ite μ g m x D hs.1
    _ = ∫⁻ w, (∫⁻ s in Ioc (0 : ℝ) 1, L s w) ∂μ :=
      (lintegral_lintegral_swap hLmeas.aemeasurable).symm
    _ ≤ ∫⁻ w, ENNReal.ofReal (D ^ n / n) * (g w * ‖x - w‖ₑ ^ ((m + 1 : ℝ) - n)) ∂μ := by
      refine lintegral_mono fun w ↦ ?_
      rcases eq_or_ne x w with rfl | hxw
      · simp [hL_def]
      have hpos : ‖x - w‖ₑ ≠ 0 := by simpa [eNorm_eq_zero, sub_eq_zero] using hxw
      have hL_eq : ∀ s, L s w = ENNReal.ofReal (s ^ (-(n : ℝ) - 1)) *
          ((g w * ‖x - w‖ₑ ^ m) * if ‖x - w‖ ≤ s * D then ENNReal.ofReal ‖x - w‖ else 0) := by
        intro s; simp only [hL_def, ofReal_norm]; split_ifs
        · rw [pow_succ, mul_assoc]
        · simp
      have hbound : ∫⁻ s in Ioc (0 : ℝ) 1, L s w ≤ ENNReal.ofReal (D ^ (n : ℝ) / n) *
          ((g w * ‖x - w‖ₑ ^ m) * ENNReal.ofReal ‖x - w‖ ^ (1 - (n : ℝ))) := by
        simp_rw [hL_eq]
        exact (lintegral_mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)).trans <|
          setLIntegral_Ioi_rpow_mul_ite_le (Nat.cast_pos.2 hn) (g w * ‖x - w‖ₑ ^ m)
            (norm_nonneg (x - w)) D
      refine hbound.trans_eq ?_
      rw [ofReal_norm, Real.rpow_natCast, mul_assoc (g w)]
      congr 2
      rw [← ENNReal.rpow_natCast ‖x - w‖ₑ m, ← ENNReal.rpow_add _ _ hpos eNorm_ne_top]
      congr 1; ring
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **Order-`l` Riesz potential `L^p → L^∞` bound in the supercritical regime `d < l * p`.**
For `1 ≤ p < ∞`, `l : ℕ` with `finrank ℝ E < l * p`, and `Ω ⊆ closedBall x D`, the order-`l`
Riesz potential of `g` at `x` is bounded by an explicit constant times the `L^p(Ω)` norm of `g`.
Both the endpoint `p = 1` (where `l - d ≥ 1`) and `1 < p` are covered uniformly. -/
theorem setLIntegral_mul_enorm_sub_rpow_sub_finrank_le {Ω : Set E} {x : E} {D p : ℝ} {l : ℕ}
    (hD : Ω ⊆ closedBall x D) {g : E → ℝ≥0∞} (hg : AEMeasurable g (μ.restrict Ω))
    (hp : 1 ≤ p) (hdim : (finrank ℝ E : ℝ) < l * p) :
    ∫⁻ y in Ω, g y * ‖x - y‖ₑ ^ ((l : ℝ) - finrank ℝ E) ∂μ ≤
      ENNReal.ofReal ((finrank ℝ E * μ.real (ball 0 1) * (p - 1) / (l * p - finrank ℝ E)) ^
          (1 - 1 / p) * D ^ ((l : ℝ) - finrank ℝ E / p)) *
        (∫⁻ y in Ω, g y ^ p ∂μ) ^ (1 / p) := by
  set n := finrank ℝ E with hn_def
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hn0 : n = 0 := finrank_zero_of_subsingleton
    have hl : 0 < (l : ℝ) := by
      have : (0 : ℝ) < l * p := by simpa [hn0] using hdim
      nlinarith
    have hzero : ∀ y, g y * ‖x - y‖ₑ ^ ((l : ℝ) - n) = 0 := fun y ↦ by
      simp [hn0, Subsingleton.elim x y, ENNReal.zero_rpow_of_pos hl]
    simp [hzero]
  rcases lt_or_ge D 0 with hD0 | hD0
  · have hΩ : Ω = ∅ := eq_empty_of_subset_empty (hD.trans (closedBall_eq_empty.2 hD0).subset)
    simp [hΩ]
  rcases hp.eq_or_lt with rfl | hp1
  · have hln : 0 ≤ (l : ℝ) - n := by linarith
    simp only [sub_self, mul_zero, zero_div, div_one, Real.rpow_zero, one_mul, ENNReal.rpow_one]
    calc ∫⁻ y in Ω, g y * ‖x - y‖ₑ ^ ((l : ℝ) - n) ∂μ
        ≤ ∫⁻ y in Ω, g y * ENNReal.ofReal (D ^ ((l : ℝ) - n)) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hD
            (ae_restrict_mem measurableSet_closedBall)] with y hy
          gcongr
          rw [← ENNReal.ofReal_rpow_of_nonneg hD0 hln, ← ofReal_norm]
          exact ENNReal.rpow_le_rpow
            (ENNReal.ofReal_le_ofReal (mem_closedBall_iff_norm'.1 hy)) hln
      _ = ENNReal.ofReal (D ^ ((l : ℝ) - n)) * ∫⁻ y in Ω, g y ∂μ := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
  · set q : ℝ := p / (p - 1) with hq_def
    have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
    have he : (n : ℝ) + ((l : ℝ) - n) * q = (l * p - n) / (p - 1) := by
      rw [hq_def]; field_simp [(by linarith : p - 1 ≠ 0)]; ring
    have hs : -(n : ℝ) < ((l : ℝ) - n) * q := by
      have : 0 < (n : ℝ) + ((l : ℝ) - n) * q := he ▸ div_pos (by linarith) (by linarith)
      linarith
    have hk : AEMeasurable (fun y ↦ ‖x - y‖ₑ ^ ((l : ℝ) - n)) (μ.restrict Ω) := by fun_prop
    set K : ℝ := n * μ.real (ball 0 1) * (p - 1) / (l * p - n)
    have hK : 0 ≤ K := div_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    have hkernel : ∫⁻ y in Ω, (‖x - y‖ₑ ^ ((l : ℝ) - n)) ^ q ∂μ ≤
        ENNReal.ofReal (K * D ^ ((l * p - n) / (p - 1))) :=
      calc
        _ ≤ ∫⁻ y in closedBall x D, ‖x - y‖ₑ ^ (((l : ℝ) - n) * q) ∂μ := by
          simp_rw [← ENNReal.rpow_mul]; exact lintegral_mono_set hD
        _ = _ := by
          rw [setLIntegral_closedBall_enorm_sub_rpow hs hD0, ← hn_def, he]
          congr 1; simp only [K]; field_simp
    have hexp : (l * p - n) / (p - 1) * (1 / q) = (l : ℝ) - n / p := by
      rw [hq_def]; field_simp [(by linarith : p - 1 ≠ 0)]
    have hq' : 1 / q = 1 - 1 / p := by rw [hq_def]; field_simp
    calc
      _ ≤ (∫⁻ y in Ω, g y ^ p ∂μ) ^ (1 / p) *
          (∫⁻ y in Ω, (‖x - y‖ₑ ^ ((l : ℝ) - n)) ^ q ∂μ) ^ (1 / q) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq hg hk
      _ ≤ (∫⁻ y in Ω, g y ^ p ∂μ) ^ (1 / p) *
          ENNReal.ofReal (K * D ^ ((l * p - n) / (p - 1))) ^ (1 / q) := by gcongr
      _ = _ := by
        rw [mul_comm, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK (Real.rpow_nonneg hD0 _))
          (one_div_nonneg.2 hpq.symm.nonneg), Real.mul_rpow hK (by positivity),
          ← Real.rpow_mul hD0, hexp, hq']

end RieszPotential

/-! ### Higher-Order Taylor Potential Bound on Star-Convex and Convex Domains -/

section ConvexDomains

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise order-`(m + 1)` Taylor norm bound along the segment from `x` to `y` inside an open
star-convex domain `Ω`. -/
private theorem enorm_le_taylor_segment {Ω : Set E} {u : E → F} {x y : E} {m : ℕ}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ (m + 1) u Ω) (hx : StarConvex ℝ x Ω) (hy : y ∈ Ω) :
    ‖u x‖ₑ ≤
      (∑ k ∈ Finset.range (m + 1),
          ENNReal.ofReal ((k ! : ℝ)⁻¹) * ‖iteratedFDeriv ℝ k u y‖ₑ * ‖x - y‖ₑ ^ k) +
        ENNReal.ofReal ((m ! : ℝ)⁻¹) *
          (∫⁻ s in Ioc (0 : ℝ) 1,
            ENNReal.ofReal (s ^ m) * ‖iteratedFDeriv ℝ (m + 1) u (x + s • (y - x))‖ₑ) *
          ‖x - y‖ₑ ^ (m + 1) := by
  have hseg_eq : ∀ t : ℝ, y + t • (x - y) = x + (1 - t) • (y - x) := fun t ↦ by
    rw [sub_smul, one_smul, smul_sub, smul_sub]; abel
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, y + t • (x - y) ∈ Ω := fun t ht ↦ by
    rw [hseg_eq t]; exact hx.add_smul_sub_mem hy (sub_nonneg.2 ht.2) (sub_le_self 1 ht.1)
  have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv
    (fun t ht ↦ hu.contDiffAt (hΩ.mem_nhds (hseg t ht)))
  rw [add_sub_cancel] at htaylor
  have hcontD : ContinuousOn (iteratedFDeriv ℝ (m + 1) u) Ω :=
    continuousOn_iteratedFDeriv_of_isOpen hΩ hu (by norm_cast)
  have hcomp_s : ContinuousOn (fun s : ℝ ↦ iteratedFDeriv ℝ (m + 1) u (x + s • (y - x)))
      (Icc 0 1) := hcontD.comp (by fun_prop) fun s hs ↦ hx.add_smul_sub_mem hy hs.1 hs.2
  have hcomp_t : ContinuousOn (fun t : ℝ ↦ iteratedFDeriv ℝ (m + 1) u (y + t • (x - y)))
      (Icc 0 1) := hcontD.comp (by fun_prop) hseg
  have hrem_int : IntegrableOn
      (fun s : ℝ ↦ s ^ m * ‖iteratedFDeriv ℝ (m + 1) u (x + s • (y - x))‖) (Ioc 0 1) :=
    (((continuous_pow m).continuousOn.mul hcomp_s.norm).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hnorm_le : ‖u x‖ ≤
      (∑ k ∈ Finset.range (m + 1), (k ! : ℝ)⁻¹ * ‖iteratedFDeriv ℝ k u y‖ * ‖x - y‖ ^ k) +
        (m ! : ℝ)⁻¹ *
          (∫ s in Ioc (0 : ℝ) 1, s ^ m * ‖iteratedFDeriv ℝ (m + 1) u (x + s • (y - x))‖) *
          ‖x - y‖ ^ (m + 1) := by
    rw [htaylor]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (k ! : ℝ)⁻¹ * ‖iteratedFDeriv ℝ k u y (fun _ ↦ x - y)‖
          ≤ (k ! : ℝ)⁻¹ * (‖iteratedFDeriv ℝ k u y‖ * ∏ _i : Fin k, ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.le_opNorm _ _) (by positivity)
        _ = (k ! : ℝ)⁻¹ * ‖iteratedFDeriv ℝ k u y‖ * ‖x - y‖ ^ k := by
            simp [Finset.prod_const, mul_assoc]
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
      gcongr
      calc ‖∫ t in (0 : ℝ)..1,
              (1 - t) ^ m • iteratedFDeriv ℝ (m + 1) u (y + t • (x - y)) (fun _ ↦ x - y)‖
          ≤ ∫ t in (0 : ℝ)..1,
              ‖(1 - t) ^ m • iteratedFDeriv ℝ (m + 1) u (y + t • (x - y)) (fun _ ↦ x - y)‖ :=
            intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ ≤ ∫ t in (0 : ℝ)..1,
              (1 - t) ^ m * ‖iteratedFDeriv ℝ (m + 1) u (y + t • (x - y))‖ * ‖x - y‖ ^ (m + 1) := by
            refine intervalIntegral.integral_mono_on zero_le_one
              (((((continuous_const.sub continuous_id).pow m).continuousOn.smul
                (hcomp_t.eval_const (fun _ ↦ x - y))).norm.mono (by simp)).intervalIntegrable)
              ((((((continuous_const.sub continuous_id).pow m).continuousOn.mul
                hcomp_t.norm).mul continuousOn_const).mono (by simp)).intervalIntegrable)
              fun t ht ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.2 ht.2) m)]
            calc (1 - t) ^ m * ‖iteratedFDeriv ℝ (m + 1) u (y + t • (x - y)) (fun _ ↦ x - y)‖
                ≤ (1 - t) ^ m * (‖iteratedFDeriv ℝ (m + 1) u (y + t • (x - y))‖ *
                    ∏ _i : Fin (m + 1), ‖x - y‖) :=
                  mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.le_opNorm _ _)
                    (pow_nonneg (sub_nonneg.2 ht.2) m)
              _ = (1 - t) ^ m * ‖iteratedFDeriv ℝ (m + 1) u (y + t • (x - y))‖ *
                    ‖x - y‖ ^ (m + 1) := by simp [Finset.prod_const, mul_assoc]
        _ = (∫ s in (0 : ℝ)..1,
              s ^ m * ‖iteratedFDeriv ℝ (m + 1) u (x + s • (y - x))‖) * ‖x - y‖ ^ (m + 1) := by
            rw [intervalIntegral.integral_mul_const]
            congr 1
            have hsub := intervalIntegral.integral_comp_sub_left
              (fun s : ℝ ↦ s ^ m * ‖iteratedFDeriv ℝ (m + 1) u (x + s • (y - x))‖) (1 : ℝ)
              (a := 0) (b := 1)
            simp only [sub_self, sub_zero] at hsub
            rw [← hsub]
            exact intervalIntegral.integral_congr fun t _ ↦ by rw [hseg_eq t]
        _ = (∫ s in Ioc (0 : ℝ) 1,
              s ^ m * ‖iteratedFDeriv ℝ (m + 1) u (x + s • (y - x))‖) * ‖x - y‖ ^ (m + 1) := by
            rw [intervalIntegral.integral_of_le zero_le_one]
  calc ‖u x‖ₑ
      = ENNReal.ofReal ‖u x‖ := (ofReal_norm (u x)).symm
    _ ≤ ENNReal.ofReal ((∑ k ∈ Finset.range (m + 1),
            (k ! : ℝ)⁻¹ * ‖iteratedFDeriv ℝ k u y‖ * ‖x - y‖ ^ k) +
          (m ! : ℝ)⁻¹ *
            (∫ s in Ioc (0 : ℝ) 1, s ^ m * ‖iteratedFDeriv ℝ (m + 1) u (x + s • (y - x))‖) *
            ‖x - y‖ ^ (m + 1)) := ENNReal.ofReal_le_ofReal hnorm_le
    _ = _ := by
      have hint_nn : 0 ≤ ∫ s in Ioc (0 : ℝ) 1,
          s ^ m * ‖iteratedFDeriv ℝ (m + 1) u (x + s • (y - x))‖ :=
        setIntegral_nonneg measurableSet_Ioc fun s hs ↦
          mul_nonneg (pow_nonneg hs.1.le m) (norm_nonneg _)
      rw [ENNReal.ofReal_add (Finset.sum_nonneg fun k _ ↦ by positivity) (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity)]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm]
      · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
          ofReal_integral_eq_lintegral_ofReal hrem_int]
        · congr 2
          refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          rw [ENNReal.ofReal_mul (pow_nonneg hs.1.le m), ofReal_norm]
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact mul_nonneg (pow_nonneg hs.1.le m) (norm_nonneg _)

/-- Integrated order-`(m + 1)` Taylor potential estimate over `S ⊆ Ω ⊆ closedBall x D`. -/
private theorem enorm_mul_measure_le_of_starConvex {Ω S : Set E} {u : E → F} {x : E} {D : ℝ}
    {m : ℕ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ (m + 1) u Ω) (hx : StarConvex ℝ x Ω)
    (hD : Ω ⊆ closedBall x D) (hS : S ⊆ Ω) (hD0 : 0 ≤ D) :
    ‖u x‖ₑ * μ S ≤
      (∑ k ∈ Finset.range (m + 1),
          ENNReal.ofReal ((k ! : ℝ)⁻¹ * D ^ k) * ∫⁻ y in S, ‖iteratedFDeriv ℝ k u y‖ₑ ∂μ) +
        ENNReal.ofReal ((m ! : ℝ)⁻¹) * (ENNReal.ofReal (D ^ finrank ℝ E / finrank ℝ E) *
          ∫⁻ w in Ω, ‖iteratedFDeriv ℝ (m + 1) u w‖ₑ *
            ‖x - w‖ₑ ^ (((m + 1 : ℕ) : ℝ) - finrank ℝ E) ∂μ) := by
  classical
  set g : E → ℝ≥0∞ := Ω.indicator fun w ↦ ‖iteratedFDeriv ℝ (m + 1) u w‖ₑ with hg_def
  have hcont_top := continuousOn_iteratedFDeriv_of_isOpen hΩ hu (by norm_cast)
  have hg_meas : Measurable g := by
    rw [hg_def, ← piecewise_eq_indicator]
    exact hcont_top.eNorm.measurable_piecewise continuousOn_const hΩ.measurableSet
  have hpt : ∀ y ∈ Ω, ‖u x‖ₑ ≤
      (∑ k ∈ Finset.range (m + 1),
          ENNReal.ofReal ((k ! : ℝ)⁻¹ * D ^ k) * ‖iteratedFDeriv ℝ k u y‖ₑ) +
        ENNReal.ofReal ((m ! : ℝ)⁻¹) *
          ((∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ m) * g (x + s • (y - x))) *
            ‖x - y‖ₑ ^ (m + 1)) := fun y hy ↦ by
    refine (enorm_le_taylor_segment hΩ hu hx hy).trans (add_le_add ?_ ?_)
    · refine Finset.sum_le_sum fun k _ ↦ ?_
      have hxyD : ‖x - y‖ₑ ^ k ≤ ENNReal.ofReal (D ^ k) := by
        rw [ENNReal.ofReal_pow hD0]; gcongr; rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (mem_closedBall_iff_norm'.1 (hD hy))
      calc ENNReal.ofReal ((k ! : ℝ)⁻¹) * ‖iteratedFDeriv ℝ k u y‖ₑ * ‖x - y‖ₑ ^ k
          ≤ ENNReal.ofReal ((k ! : ℝ)⁻¹) * ‖iteratedFDeriv ℝ k u y‖ₑ * ENNReal.ofReal (D ^ k) := by
            gcongr
        _ = ENNReal.ofReal ((k ! : ℝ)⁻¹ * D ^ k) * ‖iteratedFDeriv ℝ k u y‖ₑ := by
            rw [ENNReal.ofReal_mul (by positivity)]; ring
    · rw [mul_assoc]
      refine mul_le_mul_right (mul_le_mul_left
        (setLIntegral_mono' (s := Ioc (0 : ℝ) 1) measurableSet_Ioc fun s hs ↦ ?_) _) _
      simp only [g, indicator_of_mem (hx.add_smul_sub_mem hy hs.1.le hs.2), le_rfl]
  have hmeas_sum : ∀ k ∈ Finset.range (m + 1),
      AEMeasurable (fun y ↦ ENNReal.ofReal ((k ! : ℝ)⁻¹ * D ^ k) * ‖iteratedFDeriv ℝ k u y‖ₑ)
        (μ.restrict S) := fun k hk ↦ by
    have hck := continuousOn_iteratedFDeriv_of_isOpen hΩ hu
      (show (k : WithTop ℕ∞) ≤ (m + 1 : ℕ) by exact_mod_cast (Finset.mem_range.1 hk).le)
    exact aemeasurable_const.mul ((hck.eNorm.aemeasurable hΩ.measurableSet).mono_measure
      (Measure.restrict_mono hS le_rfl))
  have hrem_meas : AEMeasurable (fun y ↦ ENNReal.ofReal ((m ! : ℝ)⁻¹) *
      ((∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ m) * g (x + s • (y - x))) *
        ‖x - y‖ₑ ^ (m + 1))) (μ.restrict S) := by
    have hK : Measurable (Function.uncurry fun y s ↦
        ENNReal.ofReal (s ^ m) * g (x + s • (y - x))) :=
      ((by fun_prop : Measurable fun q : E × ℝ ↦ ENNReal.ofReal (q.2 ^ m)).mul
        (hg_meas.comp (by fun_prop : Measurable fun q : E × ℝ ↦ x + q.2 • (q.1 - x))))
    exact (measurable_const.mul ((hK.lintegral_prod_right').mul (by fun_prop))).aemeasurable
  calc ‖u x‖ₑ * μ S
      = ∫⁻ _ in S, ‖u x‖ₑ ∂μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in S, ((∑ k ∈ Finset.range (m + 1),
            ENNReal.ofReal ((k ! : ℝ)⁻¹ * D ^ k) * ‖iteratedFDeriv ℝ k u y‖ₑ) +
          ENNReal.ofReal ((m ! : ℝ)⁻¹) *
            ((∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ m) * g (x + s • (y - x))) *
              ‖x - y‖ₑ ^ (m + 1))) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hS
          (ae_restrict_mem hΩ.measurableSet)] with y hy
        exact hpt y hy
    _ = (∑ k ∈ Finset.range (m + 1),
            ENNReal.ofReal ((k ! : ℝ)⁻¹ * D ^ k) * ∫⁻ y in S, ‖iteratedFDeriv ℝ k u y‖ₑ ∂μ) +
          ENNReal.ofReal ((m ! : ℝ)⁻¹) * ∫⁻ y in S,
            (∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ m) * g (x + s • (y - x))) *
              ‖x - y‖ₑ ^ (m + 1) ∂μ := by
        rw [lintegral_add_right' _ hrem_meas, lintegral_finsetSum' _ hmeas_sum,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        refine add_le_add le_rfl (mul_le_mul_right ?_ _)
        calc ∫⁻ y in S, (∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ m) * g (x + s • (y - x))) *
                ‖x - y‖ₑ ^ (m + 1) ∂μ
            ≤ ∫⁻ y in closedBall x D, (∫⁻ s in Ioc (0 : ℝ) 1,
                ENNReal.ofReal (s ^ m) * g (x + s • (y - x))) * ‖x - y‖ₑ ^ (m + 1) ∂μ :=
              lintegral_mono_set (hS.trans hD)
          _ ≤ ENNReal.ofReal (D ^ finrank ℝ E / finrank ℝ E) *
                ∫⁻ w, g w * ‖x - w‖ₑ ^ ((m + 1 : ℝ) - finrank ℝ E) ∂μ :=
              setLIntegral_closedBall_lintegral_pow_segment_le hg_meas m x D
          _ = _ := by
              rw [← lintegral_indicator hΩ.measurableSet]
              simp only [g, indicator_mul_left, Nat.cast_add, Nat.cast_one]

/-- **Higher-order supercritical Morrey--Sobolev pointwise estimate in `ℝ≥0∞`.** If `u` is `C^l` on
an open set `Ω` star-convex about `x` and contained in `closedBall x D`, `S ⊆ Ω` has positive
measure, `1 ≤ p < ∞`, and `finrank ℝ E < l * p`, then `‖u x‖ₑ` is bounded explicitly by the
`L^p(Ω)` norms of `iteratedFDeriv ℝ k u` for `0 ≤ k ≤ l`. No integrability hypothesis is needed. -/
theorem enorm_le_of_starConvex_of_finrank_lt_mul {Ω S : Set E} {u : E → F} {x : E} {D p : ℝ}
    {l : ℕ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ l u Ω) (hx : StarConvex ℝ x Ω)
    (hD : Ω ⊆ closedBall x D) (hS : S ⊆ Ω) (hS₀ : μ S ≠ 0) (hp : 1 ≤ p)
    (hdim : (finrank ℝ E : ℝ) < l * p) :
    ‖u x‖ₑ ≤
      (∑ k ∈ Finset.range l,
          ENNReal.ofReal ((k ! : ℝ)⁻¹ * D ^ k) * (μ S) ^ (-(1 / p)) *
            (∫⁻ y in Ω, ‖iteratedFDeriv ℝ k u y‖ₑ ^ p ∂μ) ^ (1 / p)) +
        ENNReal.ofReal (((l - 1)! : ℝ)⁻¹ * (D ^ finrank ℝ E / finrank ℝ E) *
            ((finrank ℝ E * μ.real (ball 0 1) * (p - 1) / (l * p - finrank ℝ E)) ^
              (1 - 1 / p) * D ^ ((l : ℝ) - finrank ℝ E / p))) / μ S *
          (∫⁻ y in Ω, ‖iteratedFDeriv ℝ l u y‖ₑ ^ p ∂μ) ^ (1 / p) := by
  have hl_pos : 0 < l := by
    by_contra hl0
    have hlz : l = 0 := Nat.eq_zero_of_not_pos hl0
    simp only [hlz, Nat.cast_zero, zero_mul] at hdim
    exact (Nat.cast_nonneg (finrank ℝ E)).not_gt hdim
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl_pos.ne'
  obtain ⟨y₀, hy₀⟩ := nonempty_of_measure_ne_zero hS₀
  have hD0 : 0 ≤ D := dist_nonneg.trans (mem_closedBall.1 (hD (hS hy₀)))
  have hS_top : μ S ≠ ∞ := ((measure_mono (hS.trans hD)).trans_lt measure_closedBall_lt_top).ne
  have hcont_top := continuousOn_iteratedFDeriv_of_isOpen hΩ hu (by norm_cast)
  have hint_S : ‖u x‖ₑ * μ S ≤
      (∑ k ∈ Finset.range (m + 1), ENNReal.ofReal ((k ! : ℝ)⁻¹ * D ^ k) *
          ((μ S) ^ (1 - 1 / p) * (∫⁻ y in Ω, ‖iteratedFDeriv ℝ k u y‖ₑ ^ p ∂μ) ^ (1 / p))) +
        ENNReal.ofReal ((m ! : ℝ)⁻¹) * (ENNReal.ofReal (D ^ finrank ℝ E / finrank ℝ E) *
          (ENNReal.ofReal ((finrank ℝ E * μ.real (ball 0 1) * (p - 1) /
              ((m + 1 : ℕ) * p - finrank ℝ E)) ^ (1 - 1 / p) *
            D ^ (((m + 1 : ℕ) : ℝ) - finrank ℝ E / p)) *
          (∫⁻ y in Ω, ‖iteratedFDeriv ℝ (m + 1) u y‖ₑ ^ p ∂μ) ^ (1 / p))) := by
    refine (enorm_mul_measure_le_of_starConvex hΩ (by exact_mod_cast hu) hx hD hS hD0).trans
      (add_le_add (Finset.sum_le_sum fun k hk ↦ ?_) ?_)
    · have hck := continuousOn_iteratedFDeriv_of_isOpen hΩ hu
        (show (k : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) by
          exact_mod_cast (Finset.mem_range.1 hk).le)
      have hmeas_k : AEMeasurable (fun y ↦ ‖iteratedFDeriv ℝ k u y‖ₑ) (μ.restrict S) :=
        (hck.eNorm.aemeasurable hΩ.measurableSet).mono_measure (Measure.restrict_mono hS le_rfl)
      gcongr
      exact (setLIntegral_le_rpow_measure_mul hmeas_k hp).trans (by gcongr)
    · gcongr
      exact setLIntegral_mul_enorm_sub_rpow_sub_finrank_le hD
        (hcont_top.eNorm.aemeasurable hΩ.measurableSet) hp hdim
  rw [← ENNReal.le_div_iff_mul_le (Or.inl hS₀) (Or.inl hS_top), ENNReal.add_div] at hint_S
  refine hint_S.trans (add_le_add ?_ ?_)
  · rw [ENNReal.div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ le_of_eq ?_
    have hpowS : (μ S)⁻¹ * (μ S) ^ (1 - 1 / p) = (μ S) ^ (-(1 / p)) := by
      conv_lhs => rw [← ENNReal.rpow_neg_one (μ S)]
      rw [← ENNReal.rpow_add _ _ hS₀ hS_top]; congr 1; ring
    calc (μ S)⁻¹ * (ENNReal.ofReal ((k ! : ℝ)⁻¹ * D ^ k) *
            ((μ S) ^ (1 - 1 / p) * (∫⁻ y in Ω, ‖iteratedFDeriv ℝ k u y‖ₑ ^ p ∂μ) ^ (1 / p)))
        = ENNReal.ofReal ((k ! : ℝ)⁻¹ * D ^ k) * ((μ S)⁻¹ * (μ S) ^ (1 - 1 / p)) *
            (∫⁻ y in Ω, ‖iteratedFDeriv ℝ k u y‖ₑ ^ p ∂μ) ^ (1 / p) := by ring
      _ = ENNReal.ofReal ((k ! : ℝ)⁻¹ * D ^ k) * (μ S) ^ (-(1 / p)) *
            (∫⁻ y in Ω, ‖iteratedFDeriv ℝ k u y‖ₑ ^ p ∂μ) ^ (1 / p) := by rw [hpowS]
  · simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    have hK0 : 0 ≤ (finrank ℝ E * μ.real (ball 0 1) * (p - 1) /
        (((m + 1 : ℕ) : ℝ) * p - finrank ℝ E)) ^ (1 - 1 / p) *
        D ^ (((m + 1 : ℕ) : ℝ) - finrank ℝ E / p) :=
      mul_nonneg (Real.rpow_nonneg
        (div_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)) _)
        (Real.rpow_nonneg hD0 _)
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    conv_rhs => rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (by ring)

/-- **Higher-order supercritical Morrey--Sobolev `L^∞` bound on a bounded convex open set.**
On any nonempty bounded convex open set `Ω ⊆ E`, for `1 ≤ p < ∞` and `finrank ℝ E < l * p`,
there exists a positive constant `C` (independent of `u` and `x`) such that every `u ∈ C^l(Ω)`
whose derivatives up to order `l` have `p`-integrable norms on `Ω` satisfies
`‖u x‖ ^ p ≤ C * ∑_{k=0}^l ∫_Ω ‖D^k u‖^p dμ` for all `x ∈ Ω`. -/
theorem exists_norm_rpow_le_sum_setIntegral_iteratedFDeriv_of_convex {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) {l : ℕ} {p : ℝ}
    (hp : 1 ≤ p) (hdim : (finrank ℝ E : ℝ) < l * p) :
    ∃ C > 0, ∀ (u : E → F), ContDiffOn ℝ l u Ω →
      (∀ k ≤ l, IntegrableOn (fun y ↦ ‖iteratedFDeriv ℝ k u y‖ ^ p) Ω μ) →
      ∀ x ∈ Ω, ‖u x‖ ^ p ≤
        C * ∑ k ∈ Finset.range (l + 1), ∫ y in Ω, ‖iteratedFDeriv ℝ k u y‖ ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have hΩ0 : μ Ω ≠ 0 := (hΩ.measure_pos μ hne).ne'
  have hΩ_top : μ Ω ≠ ∞ := hb.measure_lt_top.ne
  have hμ_pos : 0 < μ.real Ω := ENNReal.toReal_pos hΩ0 hΩ_top
  set D := diam Ω
  have hD0 : 0 ≤ D := diam_nonneg
  set A : ℕ → ℝ := fun k ↦
    if k < l then (k ! : ℝ)⁻¹ * D ^ k * (μ.real Ω) ^ (-(1 / p))
    else ((l - 1)! : ℝ)⁻¹ * (D ^ finrank ℝ E / finrank ℝ E) *
      ((finrank ℝ E * μ.real (ball 0 1) * (p - 1) / (l * p - finrank ℝ E)) ^ (1 - 1 / p) *
        D ^ ((l : ℝ) - finrank ℝ E / p)) / μ.real Ω
  have hA_nn : ∀ k, 0 ≤ A k := fun k ↦ by
    dsimp only [A]; split_ifs
    · positivity
    · exact div_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (Real.rpow_nonneg
          (div_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)) _)
          (Real.rpow_nonneg hD0 _))) hμ_pos.le
  set M : ℝ := (∑ k ∈ Finset.range (l + 1), A k) + 1
  have hM_pos : 0 < M := by
    linarith [Finset.sum_nonneg (s := Finset.range (l + 1)) fun k _ ↦ hA_nn k]
  have hA_le_M : ∀ k ∈ Finset.range (l + 1), A k ≤ M := fun k hk ↦ by
    linarith [Finset.single_le_sum (fun j _ ↦ hA_nn j) hk]
  refine ⟨((l + 1 : ℕ) : ℝ) ^ p * M ^ p, by positivity, fun u hu hint x hx ↦ ?_⟩
  have hI_nn : ∀ k, 0 ≤ ∫ y in Ω, ‖iteratedFDeriv ℝ k u y‖ ^ p ∂μ := fun k ↦
    setIntegral_nonneg hΩ.measurableSet fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hlint : ∀ k ≤ l, (∫⁻ y in Ω, ‖iteratedFDeriv ℝ k u y‖ₑ ^ p ∂μ) ^ (1 / p) =
      ENNReal.ofReal ((∫ y in Ω, ‖iteratedFDeriv ℝ k u y‖ ^ p ∂μ) ^ (1 / p)) := fun k hk ↦ by
    have heq : ∫⁻ y in Ω, ‖iteratedFDeriv ℝ k u y‖ₑ ^ p ∂μ =
        ENNReal.ofReal (∫ y in Ω, ‖iteratedFDeriv ℝ k u y‖ ^ p ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hint k hk)
        (ae_of_all _ fun y ↦ Real.rpow_nonneg (norm_nonneg _) p)]
      exact lintegral_congr fun y ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    rw [heq, ENNReal.ofReal_rpow_of_nonneg (hI_nn k) (by positivity)]
  have hstar := enorm_le_of_starConvex_of_finrank_lt_mul (μ := μ) hΩ hu (hΩc.starConvex hx)
    (fun _ hy ↦ mem_closedBall.2 (dist_le_diam_of_mem hb hy hx)) subset_rfl hΩ0 hp hdim
  have hnorm_le : ‖u x‖ ≤ ∑ k ∈ Finset.range (l + 1),
      A k * (∫ y in Ω, ‖iteratedFDeriv ℝ k u y‖ ^ p ∂μ) ^ (1 / p) := by
    have hμ_eq : μ Ω = ENNReal.ofReal (μ.real Ω) := (ofReal_measureReal hΩ_top).symm
    have hterm_nn : ∀ k, 0 ≤ A k * (∫ y in Ω, ‖iteratedFDeriv ℝ k u y‖ ^ p ∂μ) ^ (1 / p) :=
      fun k ↦ mul_nonneg (hA_nn k) (Real.rpow_nonneg (hI_nn k) _)
    have hreal_rhs :
        (∑ k ∈ Finset.range l, ENNReal.ofReal ((k ! : ℝ)⁻¹ * D ^ k) * (μ Ω) ^ (-(1 / p)) *
            (∫⁻ y in Ω, ‖iteratedFDeriv ℝ k u y‖ₑ ^ p ∂μ) ^ (1 / p)) +
          ENNReal.ofReal (((l - 1)! : ℝ)⁻¹ * (D ^ finrank ℝ E / finrank ℝ E) *
              ((finrank ℝ E * μ.real (ball 0 1) * (p - 1) / (l * p - finrank ℝ E)) ^
                (1 - 1 / p) * D ^ ((l : ℝ) - finrank ℝ E / p))) / μ Ω *
            (∫⁻ y in Ω, ‖iteratedFDeriv ℝ l u y‖ₑ ^ p ∂μ) ^ (1 / p) =
        ENNReal.ofReal (∑ k ∈ Finset.range (l + 1),
          A k * (∫ y in Ω, ‖iteratedFDeriv ℝ k u y‖ ^ p ∂μ) ^ (1 / p)) := by
      rw [Finset.sum_range_succ, ENNReal.ofReal_add (Finset.sum_nonneg fun k _ ↦ hterm_nn k)
        (hterm_nn l), ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hterm_nn k)]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkl : k < l := Finset.mem_range.1 hk
        rw [hlint k hkl.le, hμ_eq, ENNReal.ofReal_rpow_of_pos hμ_pos,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        simp [A, hkl]
      · have hnum_nn : 0 ≤ ((l - 1)! : ℝ)⁻¹ * (D ^ finrank ℝ E / finrank ℝ E) *
            ((finrank ℝ E * μ.real (ball 0 1) * (p - 1) / (l * p - finrank ℝ E)) ^ (1 - 1 / p) *
              D ^ ((l : ℝ) - finrank ℝ E / p)) :=
          mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg
            (div_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)) _)
            (Real.rpow_nonneg hD0 _))
        rw [hlint l le_rfl, hμ_eq, ← ENNReal.ofReal_div_of_pos hμ_pos,
          ← ENNReal.ofReal_mul (div_nonneg hnum_nn hμ_pos.le)]
        simp [A]
    rw [hreal_rhs, ← ofReal_norm] at hstar
    exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun k _ ↦ hterm_nn k)).1 hstar
  calc ‖u x‖ ^ p
      ≤ (∑ k ∈ Finset.range (l + 1),
          A k * (∫ y in Ω, ‖iteratedFDeriv ℝ k u y‖ ^ p ∂μ) ^ (1 / p)) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp0.le
    _ ≤ ((Finset.range (l + 1)).card : ℝ) ^ p * ∑ k ∈ Finset.range (l + 1),
          (A k * (∫ y in Ω, ‖iteratedFDeriv ℝ k u y‖ ^ p ∂μ) ^ (1 / p)) ^ p :=
        sum_rpow_le_card_rpow_mul_sum
          (fun k _ ↦ mul_nonneg (hA_nn k) (Real.rpow_nonneg (hI_nn k) _)) hp0
    _ ≤ ((l + 1 : ℕ) : ℝ) ^ p * ∑ k ∈ Finset.range (l + 1),
          M ^ p * ∫ y in Ω, ‖iteratedFDeriv ℝ k u y‖ ^ p ∂μ := by
        rw [Finset.card_range]
        gcongr with k hk
        rw [Real.mul_rpow (hA_nn k) (Real.rpow_nonneg (hI_nn k) _),
          ← Real.rpow_mul (hI_nn k), one_div_mul_cancel hp0.ne', Real.rpow_one]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (hA_nn k) (hA_le_M k hk) hp0.le) (hI_nn k)
    _ = ((l + 1 : ℕ) : ℝ) ^ p * M ^ p *
          ∑ k ∈ Finset.range (l + 1), ∫ y in Ω, ‖iteratedFDeriv ℝ k u y‖ ^ p ∂μ := by
        rw [← Finset.mul_sum, mul_assoc]

omit [CompleteSpace F] in
/-- On a compact convex set `K` with nonempty interior, every `u ∈ C^l(K)` has `p`-integrable
iterated derivative norms `‖iteratedFDeriv ℝ k u y‖ ^ p` on `K` for all `k ≤ l` and `0 ≤ p`. -/
theorem integrableOn_norm_iteratedFDeriv_rpow_of_isCompact_convex {K : Set E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty)
    {u : E → F} {l k : ℕ} {p : ℝ} (hu : ContDiffOn ℝ l u K) (hk : k ≤ l) (hp : 0 ≤ p) :
    IntegrableOn (fun y ↦ ‖iteratedFDeriv ℝ k u y‖ ^ p) K μ := by
  have huniq : UniqueDiffOn ℝ K := uniqueDiffOn_convex hK_conv hK_int
  have hint_within : IntegrableOn (fun y ↦ ‖iteratedFDerivWithin ℝ k u K y‖ ^ p) K μ :=
    (((hu.continuousOn_iteratedFDerivWithin (by exact_mod_cast hk) huniq).norm).rpow_const
      fun _ _ ↦ Or.inr hp).integrableOn_compact hK_comp
  have hdiff_null : μ (K \ interior K) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left subset_closure) (hK_conv.addHaar_frontier μ)
  have hae_int : ∀ᵐ y ∂μ.restrict K, y ∈ interior K := by
    rw [ae_restrict_iff' hK_comp.isClosed.measurableSet, ae_iff]
    simp only [not_imp]
    exact hdiff_null
  refine hint_within.congr_fun_ae ?_
  filter_upwards [hae_int] with y hy
  have hcontAt : ContDiffAt ℝ k u y :=
    (hu.of_le (by exact_mod_cast hk)).contDiffAt (mem_interior_iff_mem_nhds.1 hy)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv huniq hcontAt (interior_subset hy)]

/-- **Higher-order supercritical Morrey--Sobolev `L^∞` bound on a compact convex body.**
If `K ⊆ E` is compact and convex with nonempty interior, `1 ≤ p < ∞`, and `finrank ℝ E < l * p`,
then there exists `C > 0` such that every `u ∈ C^l(K)` satisfies
`‖u x‖ ^ p ≤ C * ∑_{k=0}^l ∫_K ‖D^k u‖^p dμ` for every `x ∈ K` (including the boundary of `K`). -/
theorem exists_norm_rpow_le_sum_setIntegral_iteratedFDeriv_of_isCompact_convex {K : Set E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty)
    {l : ℕ} {p : ℝ} (hp : 1 ≤ p) (hdim : (finrank ℝ E : ℝ) < l * p) :
    ∃ C > 0, ∀ (u : E → F), ContDiffOn ℝ l u K →
      ∀ x ∈ K, ‖u x‖ ^ p ≤
        C * ∑ k ∈ Finset.range (l + 1), ∫ y in K, ‖iteratedFDeriv ℝ k u y‖ ^ p ∂μ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_rpow_le_sum_setIntegral_iteratedFDeriv_of_convex
    (E := E) (F := F) (μ := μ) isOpen_interior hK_conv.interior
    (hK_comp.isBounded.subset interior_subset) hK_int hp hdim
  have hae_eq : interior K =ᵐ[μ] K := by
    rw [ae_eq_set]
    exact ⟨by simp [sdiff_eq_empty.2 interior_subset],
      measure_mono_null (sdiff_subset_sdiff_left subset_closure) (hK_conv.addHaar_frontier μ)⟩
  have hcl : closure (interior K) = K :=
    (hK_conv.closure_interior_eq_closure_of_nonempty_interior hK_int).trans
      hK_comp.isClosed.closure_eq
  refine ⟨C, hC_pos, fun u hu x hx ↦ ?_⟩
  have hint_int : ∀ k ≤ l, IntegrableOn (fun y ↦ ‖iteratedFDeriv ℝ k u y‖ ^ p) (interior K) μ :=
    fun k hk ↦ (integrableOn_norm_iteratedFDeriv_rpow_of_isCompact_convex hK_comp hK_conv hK_int
      hu hk (by linarith)).mono_set interior_subset
  have hbound_int : ∀ z ∈ interior K, ‖u z‖ ^ p ≤
      C * ∑ k ∈ Finset.range (l + 1), ∫ y in K, ‖iteratedFDeriv ℝ k u y‖ ^ p ∂μ := fun z hz ↦ by
    simpa only [Measure.restrict_congr_set hae_eq] using
      hC u (hu.mono interior_subset) hint_int z hz
  have hcont : ContinuousOn (fun z ↦ ‖u z‖ ^ p) K :=
    hu.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr (by linarith)
  have : (𝓝[interior K] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl.symm ▸ hx)
  exact le_of_tendsto ((hcont x hx).mono_left (nhdsWithin_mono x interior_subset))
    (eventually_nhdsWithin_of_forall hbound_int)

/-- **Supremum form on a compact convex body.** Under the hypotheses of
`TauCeti.exists_norm_rpow_le_sum_setIntegral_iteratedFDeriv_of_isCompact_convex`, the supremum
`sSup ((fun x ↦ ‖u x‖ ^ p) '' K)` is bounded by `C * ∑_{k=0}^l ∫_K ‖D^k u‖^p dμ`. -/
theorem exists_sSup_norm_rpow_le_sum_setIntegral_iteratedFDeriv_of_isCompact_convex {K : Set E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty)
    {l : ℕ} {p : ℝ} (hp : 1 ≤ p) (hdim : (finrank ℝ E : ℝ) < l * p) :
    ∃ C > 0, ∀ (u : E → F), ContDiffOn ℝ l u K →
      sSup ((fun x ↦ ‖u x‖ ^ p) '' K) ≤
        C * ∑ k ∈ Finset.range (l + 1), ∫ y in K, ‖iteratedFDeriv ℝ k u y‖ ^ p ∂μ := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_norm_rpow_le_sum_setIntegral_iteratedFDeriv_of_isCompact_convex
      (E := E) (F := F) (μ := μ) hK_comp hK_conv hK_int hp hdim
  refine ⟨C, hC_pos, fun u hu ↦ csSup_le ((hK_int.mono interior_subset).image _) ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hC u hu x hx

/-- **Closed-ball specialization.** On any closed ball `closedBall x₀ r` of positive radius `r` in
a finite-dimensional real normed space `E`, for `1 ≤ p < ∞` and `finrank ℝ E < l * p`, there exists
`C > 0` such that every `u ∈ C^l(closedBall x₀ r)` satisfies
`‖u x‖ ^ p ≤ C * ∑_{k=0}^l ∫_{closedBall x₀ r} ‖D^k u‖^p dμ` for all `x ∈ closedBall x₀ r`. -/
theorem exists_norm_rpow_le_sum_setIntegral_iteratedFDeriv_closedBall (x₀ : E) {r : ℝ} (hr : 0 < r)
    {l : ℕ} {p : ℝ} (hp : 1 ≤ p) (hdim : (finrank ℝ E : ℝ) < l * p) :
    ∃ C > 0, ∀ (u : E → F), ContDiffOn ℝ l u (closedBall x₀ r) →
      ∀ x ∈ closedBall x₀ r, ‖u x‖ ^ p ≤
        C * ∑ k ∈ Finset.range (l + 1),
          ∫ y in closedBall x₀ r, ‖iteratedFDeriv ℝ k u y‖ ^ p ∂μ :=
  exists_norm_rpow_le_sum_setIntegral_iteratedFDeriv_of_isCompact_convex
    (isCompact_closedBall x₀ r) (convex_closedBall x₀ r)
    ⟨x₀, mem_interior.2 ⟨ball x₀ r, ball_subset_closedBall, isOpen_ball, mem_ball_self hr⟩⟩
    hp hdim

end ConvexDomains

/-! ### Closed Cubes `[-δ, δ]^d` and Coordinate Partial Derivatives -/

section Cubes

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Operator norm bound for a continuous `k`-linear map on `Fin d → ℝ` by the sum of its norms
evaluated on all `k`-tuples of standard basis vectors `Pi.single (i j) 1`. -/
theorem opNorm_le_sum_piSingle {d k : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Fin d → ℝ) F) :
    ‖L‖ ≤ ∑ i : Fin k → Fin d, ‖L (fun j ↦ Pi.single (i j) (1 : ℝ))‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  have hv : v = fun j ↦ ∑ a : Fin d, v j a • Pi.single a (1 : ℝ) := by
    funext j b; simp [Finset.sum_apply, Pi.single_apply]
  have hmap : L v = ∑ i : Fin k → Fin d,
      (∏ j : Fin k, v j (i j)) • L (fun j ↦ Pi.single (i j) (1 : ℝ)) := by
    conv_lhs => rw [hv]
    change L.toMultilinearMap (fun j ↦ ∑ a : Fin d, v j a • Pi.single a (1 : ℝ)) = _
    rw [L.toMultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      L.map_smul_univ (fun j ↦ v j (i j)) (fun j ↦ Pi.single (i j) (1 : ℝ))
  rw [hmap]
  calc ‖∑ i : Fin k → Fin d, (∏ j : Fin k, v j (i j)) • L (fun j ↦ Pi.single (i j) (1 : ℝ))‖
      ≤ ∑ i : Fin k → Fin d,
          ‖(∏ j : Fin k, v j (i j)) • L (fun j ↦ Pi.single (i j) (1 : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin k → Fin d,
          (∏ j : Fin k, ‖v j‖) * ‖L (fun j ↦ Pi.single (i j) (1 : ℝ))‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        gcongr with j _
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (v j) (i j)
    _ = (∑ i : Fin k → Fin d, ‖L (fun j ↦ Pi.single (i j) (1 : ℝ))‖) * ∏ j : Fin k, ‖v j‖ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

variable [CompleteSpace F]

/-- **Higher-order supercritical Morrey--Sobolev inequality on a closed cube `[-δ, δ]^d`.**
For `1 ≤ p < ∞`, `δ > 0`, and `d < l * p`, there exists `C > 0` such that every `C^l` function
`u : (Fin d → ℝ) → F` on `Q = [-δ, δ]^d` satisfies
`‖u x‖ ^ p ≤ C * ∑_{k=0}^l ∫_Q ‖iteratedFDeriv ℝ k u y‖ ^ p dy` for all `x ∈ Q`. -/
theorem exists_norm_rpow_le_sum_setIntegral_iteratedFDeriv_cube {d l : ℕ} {p δ : ℝ}
    (hp : 1 ≤ p) (hδ : 0 < δ) (hdim : (d : ℝ) < l * p) :
    ∃ C > 0, ∀ (u : (Fin d → ℝ) → F),
      ContDiffOn ℝ l u (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-δ) δ) →
      ∀ x ∈ Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-δ) δ,
        ‖u x‖ ^ p ≤ C * ∑ k ∈ Finset.range (l + 1),
          ∫ y in Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-δ) δ,
            ‖iteratedFDeriv ℝ k u y‖ ^ p := by
  obtain ⟨hcomp, hconv, hint, -⟩ := cube_geom (d := d) hδ
  have hdim' : (finrank ℝ (Fin d → ℝ) : ℝ) < l * p := by
    simpa [Module.finrank_pi, Fintype.card_fin] using hdim
  exact exists_norm_rpow_le_sum_setIntegral_iteratedFDeriv_of_isCompact_convex
    (E := Fin d → ℝ) (F := F) (μ := volume) hcomp hconv hint hp hdim'

/-- **Supremum form on a closed cube `[-δ, δ]^d`.** Under `1 ≤ p < ∞`, `δ > 0`, and `d < l * p`,
there exists `C > 0` such that every `u ∈ C^l([-δ, δ]^d)` satisfies
`sSup ((fun x ↦ ‖u x‖ ^ p) '' [-δ, δ]^d) ≤ C * ∑_{k=0}^l ∫_{[-δ, δ]^d} ‖D^k u‖^p dy`. -/
theorem exists_sSup_norm_rpow_le_sum_setIntegral_iteratedFDeriv_cube {d l : ℕ} {p δ : ℝ}
    (hp : 1 ≤ p) (hδ : 0 < δ) (hdim : (d : ℝ) < l * p) :
    ∃ C > 0, ∀ (u : (Fin d → ℝ) → F),
      ContDiffOn ℝ l u (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-δ) δ) →
      sSup ((fun x ↦ ‖u x‖ ^ p) '' (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-δ) δ)) ≤
        C * ∑ k ∈ Finset.range (l + 1),
          ∫ y in Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-δ) δ,
            ‖iteratedFDeriv ℝ k u y‖ ^ p := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_norm_rpow_le_sum_setIntegral_iteratedFDeriv_cube (F := F) (d := d) (l := l) hp hδ hdim
  refine ⟨C, hC_pos, fun u hu ↦ csSup_le ?_ ?_⟩
  · exact ⟨‖u 0‖ ^ p, 0, fun _ _ ↦ ⟨neg_nonpos.2 hδ.le, hδ.le⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hC u hu x hx

/-- **Coordinate partial-derivative form on a closed cube `[-δ, δ]^d`.** Under `1 ≤ p < ∞`,
`δ > 0`, and `d < l * p`, there exists `C > 0` such that every `u ∈ C^l([-δ, δ]^d)` satisfies
`‖u x‖ ^ p ≤ C * ∑_{k=0}^l ∑_{i : Fin k → Fin d} ∫_Q ‖D^k u(y)(e_{i_0}, …, e_{i_{k-1}})‖^p dy`
for all `x ∈ Q = [-δ, δ]^d`. -/
theorem exists_norm_rpow_le_sum_coord_iteratedFDeriv_cube {d l : ℕ} {p δ : ℝ}
    (hp : 1 ≤ p) (hδ : 0 < δ) (hdim : (d : ℝ) < l * p) :
    ∃ C > 0, ∀ (u : (Fin d → ℝ) → F),
      ContDiffOn ℝ l u (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-δ) δ) →
      ∀ x ∈ Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-δ) δ,
        ‖u x‖ ^ p ≤ C * ∑ k ∈ Finset.range (l + 1), ∑ i : Fin k → Fin d,
          ∫ y in Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-δ) δ,
            ‖iteratedFDeriv ℝ k u y (fun j ↦ Pi.single (i j) (1 : ℝ))‖ ^ p := by
  set Q : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-δ) δ
  obtain ⟨hQ_comp, hQ_conv, hQ_int, -⟩ := cube_geom (d := d) hδ
  have hp0 : 0 < p := by linarith
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    exists_norm_rpow_le_sum_setIntegral_iteratedFDeriv_cube (F := F) (d := d) (l := l) hp hδ hdim
  set B : ℝ := (max (d : ℝ) 1) ^ (l * p)
  have hB_pos : 0 < B := by positivity
  have hae_eq : interior Q =ᵐ[volume] Q := by
    rw [ae_eq_set]
    exact ⟨by simp [sdiff_eq_empty.2 interior_subset],
      measure_mono_null (sdiff_subset_sdiff_left subset_closure) (hQ_conv.addHaar_frontier volume)⟩
  refine ⟨C₀ * B, mul_pos hC₀_pos hB_pos, fun u hu x hx ↦ ?_⟩
  refine (hC₀ u hu x hx).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC₀_pos.le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkl : k ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hcard_le : ((Fintype.card (Fin k → Fin d) : ℝ)) ^ p ≤ B := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]
    calc (d : ℝ) ^ ((k : ℝ) * p)
        ≤ (max (d : ℝ) 1) ^ ((k : ℝ) * p) :=
          Real.rpow_le_rpow (Nat.cast_nonneg d) (le_max_left _ _) (by positivity)
      _ ≤ (max (d : ℝ) 1) ^ ((l : ℝ) * p) :=
          Real.rpow_le_rpow_of_exponent_le (le_max_right _ _)
            (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hkl) hp0.le)
  have hint_full : IntegrableOn (fun y ↦ ‖iteratedFDeriv ℝ k u y‖ ^ p) Q volume :=
    integrableOn_norm_iteratedFDeriv_rpow_of_isCompact_convex hQ_comp hQ_conv hQ_int hu hkl hp0.le
  have hcont_int : ContinuousOn (iteratedFDeriv ℝ k u) (interior Q) :=
    continuousOn_iteratedFDeriv_of_isOpen isOpen_interior (hu.mono interior_subset)
      (by exact_mod_cast hkl)
  have hint_coord : ∀ i : Fin k → Fin d,
      IntegrableOn (fun y ↦ ‖iteratedFDeriv ℝ k u y (fun j ↦ Pi.single (i j) (1 : ℝ))‖ ^ p)
        Q volume := fun i ↦ by
    let e : Fin k → Fin d → ℝ := fun j ↦ Pi.single (i j) (1 : ℝ)
    have hcont_e : ContinuousOn (fun y ↦ ‖iteratedFDeriv ℝ k u y e‖ ^ p) (interior Q) :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ Fin d → ℝ) F
        e).continuous.comp_continuousOn hcont_int).norm.rpow_const fun _ _ ↦ Or.inr hp0.le
    have haesm : AEStronglyMeasurable
        (fun y ↦ ‖iteratedFDeriv ℝ k u y e‖ ^ p) (volume.restrict Q) := by
      rw [← Measure.restrict_congr_set hae_eq]
      exact hcont_e.aestronglyMeasurable isOpen_interior.measurableSet
    refine hint_full.mono' haesm (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
    calc ‖iteratedFDeriv ℝ k u y e‖
        ≤ ‖iteratedFDeriv ℝ k u y‖ * ∏ j : Fin k, ‖e j‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ ‖iteratedFDeriv ℝ k u y‖ * ∏ _j : Fin k, (1 : ℝ) := by
          gcongr with j _
          simp only [e, Pi.norm_single, norm_one, le_rfl]
      _ = ‖iteratedFDeriv ℝ k u y‖ := by simp
  have hpt : ∀ y, ‖iteratedFDeriv ℝ k u y‖ ^ p ≤
      B * ∑ i : Fin k → Fin d,
        ‖iteratedFDeriv ℝ k u y (fun j ↦ Pi.single (i j) (1 : ℝ))‖ ^ p := fun y ↦ by
    calc ‖iteratedFDeriv ℝ k u y‖ ^ p
        ≤ (∑ i : Fin k → Fin d,
            ‖iteratedFDeriv ℝ k u y (fun j ↦ Pi.single (i j) (1 : ℝ))‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) (opNorm_le_sum_piSingle _) hp0.le
      _ ≤ ((Finset.univ : Finset (Fin k → Fin d)).card : ℝ) ^ p * ∑ i : Fin k → Fin d,
            ‖iteratedFDeriv ℝ k u y (fun j ↦ Pi.single (i j) (1 : ℝ))‖ ^ p :=
          sum_rpow_le_card_rpow_mul_sum (fun _ _ ↦ norm_nonneg _) hp0
      _ ≤ B * ∑ i : Fin k → Fin d,
            ‖iteratedFDeriv ℝ k u y (fun j ↦ Pi.single (i j) (1 : ℝ))‖ ^ p :=
          mul_le_mul_of_nonneg_right (by simpa only [Finset.card_univ] using hcard_le)
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
  calc ∫ y in Q, ‖iteratedFDeriv ℝ k u y‖ ^ p
      ≤ ∫ y in Q, B * ∑ i : Fin k → Fin d,
          ‖iteratedFDeriv ℝ k u y (fun j ↦ Pi.single (i j) (1 : ℝ))‖ ^ p :=
        setIntegral_mono_on hint_full ((integrable_finsetSum _ fun i _ ↦ hint_coord i).const_mul B)
          hQ_comp.isClosed.measurableSet fun y _ ↦ hpt y
    _ = B * ∑ i : Fin k → Fin d,
          ∫ y in Q, ‖iteratedFDeriv ℝ k u y (fun j ↦ Pi.single (i j) (1 : ℝ))‖ ^ p := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_coord i]

end Cubes

/-! ### Supercritical Sharpness Counterexamples -/

section Sharpness

/-- Domination helper on a cube `[-δ, δ]^d` (`d ≥ 1`): if `f` is integrable on the cube and
bounded by `‖y‖ ^ s` away from `0` with `-d < s`, then `∫_Q f ≤ ∫_{ball 0 (2δ)} ‖y‖ ^ s`. -/
private theorem setIntegral_cube_le_ball_norm_rpow {d : ℕ} (hd : 1 ≤ d) {δ s : ℝ} (hδ : 0 < δ)
    (hs : -(d : ℝ) < s) {f : (Fin d → ℝ) → ℝ}
    (hf : IntegrableOn f (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-δ) δ) volume)
    (hle : ∀ y : Fin d → ℝ, y ≠ 0 → f y ≤ ‖y‖ ^ s) :
    ∫ y in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-δ) δ), f y ≤
      ∫ y in ball (0 : Fin d → ℝ) (2 * δ), ‖y‖ ^ s := by
  obtain ⟨-, -, -, hQ_sub⟩ := cube_geom (d := d) hδ
  have hint_dom : IntegrableOn (fun y : Fin d → ℝ ↦ ‖y‖ ^ s)
      (ball (0 : Fin d → ℝ) (2 * δ)) volume :=
    integrableOn_norm_rpow_ball (by simpa [Module.finrank_pi, Fintype.card_fin] using hs)
  have hzero : volume ({(0 : Fin d → ℝ)} : Set (Fin d → ℝ)) = 0 := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have : Nontrivial (Fin d → ℝ) := inferInstance
    exact measure_singleton 0
  have hae : ∀ᵐ y ∂volume.restrict (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-δ) δ),
      f y ≤ ‖y‖ ^ s := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 hzero)] with y hy
    exact hle y hy
  exact (setIntegral_mono_ae_restrict hf (hint_dom.mono_set hQ_sub) hae).trans <|
    setIntegral_mono_set hint_dom
      (ae_of_all _ fun y ↦ Real.rpow_nonneg (norm_nonneg y) _) hQ_sub.eventuallySubset

/-- **Sharpness at order `l = 0`.** For every dimension `d ≥ 1`, exponent `p ≥ 1`, and `δ > 0`,
no constant `C` bounds `‖u x‖ ^ p ≤ C * ∫_{[-δ, δ]^d} ‖u y‖ ^ p dy` uniformly over continuous
(in fact smooth) functions `u : (Fin d → ℝ) → ℝ`. -/
theorem not_exists_cube_morrey_zero {d : ℕ} (hd : 1 ≤ d) {p δ : ℝ} (hp : 1 ≤ p) (hδ : 0 < δ) :
    ¬ ∃ C : ℝ, ∀ u : (Fin d → ℝ) → ℝ, ContDiff ℝ 0 u →
      ∀ x ∈ Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-δ) δ),
        ‖u x‖ ^ p ≤ C * ∫ y in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-δ) δ), ‖u y‖ ^ p := by
  rintro ⟨C, hC⟩
  set Q : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-δ) δ
  obtain ⟨hQ_comp, -, -, -⟩ := cube_geom (d := d) hδ
  set M : ℝ := ∫ y in ball (0 : Fin d → ℝ) (2 * δ), ‖y‖ ^ (-1 / 2 : ℝ)
  set A : ℝ := max (|C| * M) 0 + 1
  have hA_pos : 0 < A := by positivity
  set ε : ℝ := A ^ (-2 : ℝ)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hA_pos _
  set u : (Fin d → ℝ) → ℝ := fun x ↦ ((∑ i : Fin d, (x i) ^ 2) + ε ^ 2) ^ (-1 / (4 * p))
  have hq_pos : ∀ x : Fin d → ℝ, 0 < (∑ i : Fin d, (x i) ^ 2) + ε ^ 2 := fun x ↦
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)) (pow_pos hε_pos 2)
  have hu_cont : ContDiff ℝ 0 u :=
    contDiff_zero.2 <| Continuous.rpow_const (by fun_prop) fun x ↦ Or.inl (hq_pos x).ne'
  have hp0 : 0 < p := by linarith
  have hu0 : ‖u 0‖ ^ p = A := by
    have hval : u 0 = (ε ^ 2) ^ (-1 / (4 * p)) := by simp [u]
    rw [hval, Real.norm_of_nonneg (Real.rpow_nonneg (sq_nonneg ε) _),
      ← Real.rpow_mul (sq_nonneg ε), ← Real.rpow_natCast ε 2, ← Real.rpow_mul hε_pos.le,
      Nat.cast_ofNat]
    have hexp : (2 : ℝ) * (-1 / (4 * p) * p) = -1 / 2 := by field_simp [hp0.ne']; ring
    rw [hexp, show ε = A ^ (-2 : ℝ) from rfl, ← Real.rpow_mul hA_pos.le]; norm_num
  have hint_u : IntegrableOn (fun y : Fin d → ℝ ↦ ‖u y‖ ^ p) Q volume :=
    ((contDiff_zero.1 hu_cont).norm.rpow_const
      fun _ ↦ Or.inr hp0.le).continuousOn.integrableOn_compact hQ_comp
  have hint_le : ∫ y in Q, ‖u y‖ ^ p ≤ M :=
    setIntegral_cube_le_ball_norm_rpow hd hδ (by linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd])
      hint_u fun y hy ↦ by
        have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy
        have hpow : ‖u y‖ ^ p = ((∑ i : Fin d, (y i) ^ 2) + ε ^ 2) ^ (-1 / 4 : ℝ) := by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (hq_pos y).le _),
            ← Real.rpow_mul (hq_pos y).le]; congr 1; field_simp [hp0.ne']
        rw [hpow]
        calc ((∑ i : Fin d, (y i) ^ 2) + ε ^ 2) ^ (-1 / 4 : ℝ)
            ≤ (‖y‖ ^ 2) ^ (-1 / 4 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos (pow_pos hyn 2)
                (by linarith [pi_norm_sq_le_sum_sq y, sq_nonneg ε]) (by norm_num)
          _ = ‖y‖ ^ (-1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul hyn.le]; norm_num
  have hbound := hC u hu_cont 0 (fun _ _ ↦ ⟨neg_nonpos.2 hδ.le, hδ.le⟩)
  rw [hu0] at hbound
  have hCM : C * ∫ y in Q, ‖u y‖ ^ p ≤ |C| * M :=
    (mul_le_mul_of_nonneg_right (le_abs_self C)
      (setIntegral_nonneg hQ_comp.isClosed.measurableSet
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).trans
      (mul_le_mul_of_nonneg_left hint_le (abs_nonneg C))
  linarith [hbound.trans hCM, le_max_left (|C| * M) 0]

/-- Explicit `C¹` derivative bound for the planar singular profile
`x ↦ (x₀² + x₁² + ε²) ^ (-1/4)`. -/
private theorem norm_fderiv_planar_profile_le {ε : ℝ} (hε : 0 < ε) (x : Fin 2 → ℝ) (hx : x ≠ 0) :
    ‖fderiv ℝ (fun y : Fin 2 → ℝ ↦ ((y 0) ^ 2 + (y 1) ^ 2 + ε ^ 2) ^ (-1 / 4 : ℝ)) x‖ ≤
      ‖x‖ ^ (-3 / 2 : ℝ) := by
  set q : (Fin 2 → ℝ) → ℝ := fun y ↦ (y 0) ^ 2 + (y 1) ^ 2 + ε ^ 2
  have hq_pos : 0 < q x := by dsimp [q]; positivity
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hnorm_sq : ‖x‖ ^ 2 ≤ q x := by
    have hsum := pi_norm_sq_le_sum_sq x; simp only [Fin.sum_univ_two] at hsum
    dsimp [q]; linarith [sq_nonneg ε]
  have h0 := (hasDerivAt_pow 2 (x 0)).comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x)
  have h1 := (hasDerivAt_pow 2 (x 1)).comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x)
  have hfq := (h0.add h1).add (hasFDerivAt_const (ε ^ 2) x)
  have hfu := (Real.hasDerivAt_rpow_const (p := (-1 / 4 : ℝ))
    (Or.inl hq_pos.ne')).comp_hasFDerivAt x hfq
  have hf_eq : fderiv ℝ (fun y : Fin 2 → ℝ ↦ ((y 0) ^ 2 + (y 1) ^ 2 + ε ^ 2) ^ (-1 / 4 : ℝ)) x =
      ((-1 / 4 : ℝ) * (q x) ^ ((-1 / 4 : ℝ) - 1)) •
        ((((2 : ℕ) * (x 0) ^ (2 - 1)) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
          ((2 : ℕ) * (x 1) ^ (2 - 1)) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) + 0) :=
    hfu.fderiv
  rw [hf_eq]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg hxn.le _) fun v ↦ ?_
  have hv0 : |v 0| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v 0
  have hv1 : |v 1| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v 1
  have hx0 : |x 0| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x 0
  have hx1 : |x 1| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x 1
  have hLq : |2 * x 0 * v 0 + 2 * x 1 * v 1| ≤ 4 * ‖x‖ * ‖v‖ :=
    calc |2 * x 0 * v 0 + 2 * x 1 * v 1|
        ≤ |2 * x 0 * v 0| + |2 * x 1 * v 1| := abs_add_le _ _
      _ = 2 * |x 0| * |v 0| + 2 * |x 1| * |v 1| := by simp [abs_mul]
      _ ≤ 2 * ‖x‖ * ‖v‖ + 2 * ‖x‖ * ‖v‖ := by gcongr
      _ = 4 * ‖x‖ * ‖v‖ := by ring
  have hq_pow : (q x) ^ ((-1 / 4 : ℝ) - 1) ≤ ‖x‖ ^ (-5 / 2 : ℝ) := by
    rw [show (-1 / 4 : ℝ) - 1 = -5 / 4 by norm_num]
    calc (q x) ^ (-5 / 4 : ℝ)
        ≤ (‖x‖ ^ 2) ^ (-5 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos hxn 2) hnorm_sq (by norm_num)
      _ = ‖x‖ ^ (-5 / 2 : ℝ) := by
          rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hxn.le]; norm_num
  simp only [add_zero, smul_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hq_pos.le _), show |(-1 / 4 : ℝ)| = 1 / 4 by norm_num]
  calc (1 / 4 : ℝ) * (q x) ^ ((-1 / 4 : ℝ) - 1) * |2 * x 0 * v 0 + 2 * x 1 * v 1|
      ≤ (1 / 4 : ℝ) * ‖x‖ ^ (-5 / 2 : ℝ) * (4 * ‖x‖ * ‖v‖) := by gcongr
    _ = (‖x‖ ^ (-5 / 2 : ℝ) * ‖x‖ ^ (1 : ℝ)) * ‖v‖ := by rw [Real.rpow_one]; ring
    _ = ‖x‖ ^ (-3 / 2 : ℝ) * ‖v‖ := by rw [← Real.rpow_add hxn]; norm_num

/-- **Sharpness at `d = 2, l = 1, p = 1` (`l * p = 1 < 2 = d`).** On any two-dimensional closed
cube `[-δ, δ]^2` (`δ > 0`), no constant `C` bounds `‖u x‖ ≤ C * (∫ ‖u‖ + ∫ ‖Du‖)` uniformly over
`C^1` functions `u : (Fin 2 → ℝ) → ℝ`. Witnessed by `u_ε(x) = (x₀² + x₁² + ε²) ^ (-1/4)`. -/
theorem not_exists_cube_morrey_dim_two_order_one {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ C : ℝ, ∀ u : (Fin 2 → ℝ) → ℝ, ContDiff ℝ 1 u →
      ∀ x ∈ Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (-δ) δ),
        ‖u x‖ ≤ C * ∑ k ∈ Finset.range 2,
          ∫ y in Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (-δ) δ),
            ‖iteratedFDeriv ℝ k u y‖ := by
  rintro ⟨C, hC⟩
  set Q : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-δ) δ
  obtain ⟨hQ_comp, -, -, -⟩ := cube_geom (d := 2) hδ
  set M₀ : ℝ := ∫ y in ball (0 : Fin 2 → ℝ) (2 * δ), ‖y‖ ^ (-1 / 2 : ℝ)
  set M₁ : ℝ := ∫ y in ball (0 : Fin 2 → ℝ) (2 * δ), ‖y‖ ^ (-3 / 2 : ℝ)
  set M : ℝ := M₀ + M₁
  set A : ℝ := max (|C| * M) 0 + 1
  have hA_pos : 0 < A := by positivity
  set ε : ℝ := A ^ (-2 : ℝ)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hA_pos _
  set q : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 + ε ^ 2
  set u : (Fin 2 → ℝ) → ℝ := fun x ↦ (q x) ^ (-1 / 4 : ℝ)
  have hq_pos : ∀ x : Fin 2 → ℝ, 0 < q x := fun x ↦ by dsimp [q]; positivity
  have hu_cd : ContDiff ℝ 1 u := by
    have h0 : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ x 0) := contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0
    have h1 : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ x 1) := contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1
    exact (((h0.pow 2).add (h1.pow 2)).add contDiff_const).rpow_const_of_ne (p := (-1 / 4 : ℝ))
      fun x ↦ (hq_pos x).ne'
  have hu0 : ‖u 0‖ = A := by
    have hval : u 0 = (ε ^ 2) ^ (-1 / 4 : ℝ) := by simp [u, q]
    rw [hval, Real.norm_of_nonneg (Real.rpow_nonneg (sq_nonneg ε) _),
      ← Real.rpow_natCast ε 2, ← Real.rpow_mul hε_pos.le, show ε = A ^ (-2 : ℝ) from rfl,
      ← Real.rpow_mul hA_pos.le]; norm_num
  have hI0 : ∫ y in Q, ‖iteratedFDeriv ℝ 0 u y‖ ≤ M₀ :=
    setIntegral_cube_le_ball_norm_rpow (by decide) hδ (by norm_num)
      ((hu_cd.continuous.norm.congr fun y ↦
        (norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := u) (x := y)).symm)
        |>.continuousOn.integrableOn_compact hQ_comp) fun y hy ↦ by
      have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy
      have hsq : ‖y‖ ^ 2 ≤ q y := by
        have h := pi_norm_sq_le_sum_sq y; simp only [Fin.sum_univ_two] at h
        dsimp [q]; linarith [sq_nonneg ε]
      rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (Real.rpow_nonneg (hq_pos y).le _)]
      calc (q y) ^ (-1 / 4 : ℝ)
          ≤ (‖y‖ ^ 2) ^ (-1 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (pow_pos hyn 2) hsq (by norm_num)
        _ = ‖y‖ ^ (-1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul hyn.le]; norm_num
  have hI1 : ∫ y in Q, ‖iteratedFDeriv ℝ 1 u y‖ ≤ M₁ :=
    setIntegral_cube_le_ball_norm_rpow (by decide) hδ (by norm_num)
      ((hu_cd.continuous_iteratedFDeriv
        (by norm_cast)).norm.continuousOn.integrableOn_compact hQ_comp) fun y hy ↦ by
      rw [norm_iteratedFDeriv_one]; exact norm_fderiv_planar_profile_le hε_pos y hy
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range 2, ∫ y in Q, ‖iteratedFDeriv ℝ k u y‖ :=
    Finset.sum_nonneg fun k _ ↦
      setIntegral_nonneg hQ_comp.isClosed.measurableSet fun _ _ ↦ norm_nonneg _
  have hsum_le : ∑ k ∈ Finset.range 2, ∫ y in Q, ‖iteratedFDeriv ℝ k u y‖ ≤ M := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; exact add_le_add hI0 hI1
  have hbound := hC u hu_cd 0 (fun _ _ ↦ ⟨neg_nonpos.2 hδ.le, hδ.le⟩)
  rw [hu0] at hbound
  have hCM : C * ∑ k ∈ Finset.range 2, ∫ y in Q, ‖iteratedFDeriv ℝ k u y‖ ≤ |C| * M :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) hsum_nn).trans
      (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg C))
  linarith [hbound.trans hCM, le_max_left (|C| * M) 0]

end Sharpness

end TauCeti

