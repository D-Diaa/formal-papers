module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ParaboloidRescaling

/-!
# Bourgain–Demeter Single-Cube Sharp Ball Inflation

Proves the single-cube sharp ball-inflation inequality `ball_inflation_sharp` for the standard
elliptic paraboloid in $\mathbb{R}^{m + 1}$ ($m \ge 1$, $2 \le p \le 2(m + 2)/m$), together with
the `ℝ≥0∞` infinite-sum, multi-factor Hölder, and box-measurability helpers used downstream.

## Main declarations

* `MeasureTheory.ennreal_rpow_finset_prod`, `MeasureTheory.tsum_rpow_le_tsum_rpow`,
  `MeasureTheory.tsum_mul_rpow_le`, `MeasureTheory.tsum_inner_le_weight_mul_Lp`,
  `MeasureTheory.tsum_finset_sum_rpow_le`, `MeasureTheory.tsum_prod_rpow_le_prod_tsum`,
  `MeasureTheory.lintegral_prod_rpow_le_prod_lintegral`, `MeasureTheory.tsum_pi_prod`:
  `ℝ≥0∞` finite-product, `tsum`, Minkowski, and multi-factor Hölder inequalities.
* `MeasureTheory.measurableSet_euclidIco`, `MeasureTheory.eLpNorm_finset_sum_le_cs_measure`:
  measurability of half-open Euclidean boxes and Cauchy–Schwarz $L^p$ sum bound.
* `MeasureTheory.ball_inflation_sharp`: single-cube sharp ball-inflation inequality on an
  $N^2$-cube tiled by $N$-subcubes for $\nu$-transverse families of paraboloid caps.
-/

@[expose] public section

namespace MeasureTheory

open FourierTransform
open scoped ENNReal NNReal SchwartzMap

/-! ### Section 1: Elementary `ℝ≥0∞` Sum, Integral, and Box Helpers -/

section DefBallInflHelpers

/-- Nonnegative real powers distribute over finite products in `ℝ≥0∞`. -/
lemma ennreal_rpow_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    {r : ℝ} (hr : 0 ≤ r) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ENNReal.mul_rpow_of_nonneg _ _ hr, ih]

private lemma tsum_rpow_le_of_finset {α : Type*} (f : α → ℝ≥0∞) {r : ℝ} (hr : 0 < r) {B : ℝ≥0∞}
    (h : ∀ s : Finset α, (∑ a ∈ s, f a) ^ r ≤ B) :
    (∑' a, f a) ^ r ≤ B := by
  have h1 : ∑' a, f a ≤ B ^ r⁻¹ := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    have hs := ENNReal.rpow_le_rpow (h s) (inv_nonneg.mpr hr.le)
    rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one] at hs
  have h2 := ENNReal.rpow_le_rpow h1 hr.le
  rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hr.ne', ENNReal.rpow_one] at h2

/-- Subadditivity `(∑' a, f a) ^ r ≤ ∑' a, f a ^ r` in `ℝ≥0∞` for `0 < r ≤ 1`. -/
lemma tsum_rpow_le_tsum_rpow {α : Type*} (f : α → ℝ≥0∞) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∑' a, f a) ^ r ≤ ∑' a, f a ^ r :=
  tsum_rpow_le_of_finset f hr0 fun s ↦
    (rpow_sum_le_sum_rpow_of_le_one s f hr0 hr1).trans (sum_le_tsum s)

private lemma holderConjugate_inv {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Real.HolderConjugate (1 / θ) (1 / (1 - θ)) :=
  Real.holderConjugate_iff.mpr
    ⟨by rw [one_lt_div hθ0]; linarith, by field_simp [hθ0.ne', (sub_pos.mpr hθ1).ne']; ring⟩

/-- Weighted Hölder interpolation `∑' a, f a ^ θ * g a ^ (1 - θ) ≤ (∑' f) ^ θ * (∑' g) ^ (1 - θ)`
in `ℝ≥0∞` for `0 < θ < 1`. -/
lemma tsum_mul_rpow_le {α : Type*} (f g : α → ℝ≥0∞) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∑' a, f a ^ θ * g a ^ (1 - θ) ≤ (∑' a, f a) ^ θ * (∑' a, g a) ^ (1 - θ) := by
  have hconj := holderConjugate_inv hθ0 hθ1
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hs := ENNReal.inner_le_Lp_mul_Lq s (fun a ↦ f a ^ θ) (fun a ↦ g a ^ (1 - θ)) hconj
  simp only [← ENNReal.rpow_mul, one_div_one_div, mul_one_div_cancel hθ0.ne',
    mul_one_div_cancel (sub_pos.mpr hθ1).ne', ENNReal.rpow_one] at hs
  exact hs.trans (mul_le_mul' (ENNReal.rpow_le_rpow (sum_le_tsum s) hθ0.le)
    (ENNReal.rpow_le_rpow (sum_le_tsum s) (sub_nonneg.mpr hθ1.le)))

/-- Weighted Jensen/Hölder inequality `(∑' a, w a * f a) ^ r ≤ (∑' w) ^ (r - 1) * ∑' w * f ^ r`
in `ℝ≥0∞` for `1 ≤ r`. -/
lemma tsum_inner_le_weight_mul_Lp {α : Type*} (w f : α → ℝ≥0∞) {r : ℝ} (hr : 1 ≤ r) :
    (∑' a, w a * f a) ^ r ≤ (∑' a, w a) ^ (r - 1) * (∑' a, w a * f a ^ r) := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  refine tsum_rpow_le_of_finset (fun a ↦ w a * f a) hr0 fun s ↦ ?_
  have hs := ENNReal.rpow_le_rpow (ENNReal.inner_le_weight_mul_Lp_of_nonneg s hr w f) hr0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 - r⁻¹) * r = r - 1 by field_simp [hr0.ne'], inv_mul_cancel₀ hr0.ne',
    ENNReal.rpow_one] at hs
  exact hs.trans (mul_le_mul' (ENNReal.rpow_le_rpow (sum_le_tsum s) (sub_nonneg.mpr hr))
    (sum_le_tsum s))

/-- Minkowski triangle inequality in `ℓ^r` (`1 ≤ r`) for a finite sum of `ℝ≥0∞`-valued sequences. -/
lemma tsum_finset_sum_rpow_le {α ι : Type*} (S : Finset ι) (f : ι → α → ℝ≥0∞)
    {r : ℝ} (hr : 1 ≤ r) :
    (∑' a, (∑ i ∈ S, f i a) ^ r) ^ (1 / r) ≤ ∑ i ∈ S, (∑' a, f i a ^ r) ^ (1 / r) := by
  classical
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, ENNReal.zero_rpow_of_pos hr0, tsum_zero,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr0), le_rfl]
  | insert i S hi ih =>
    simp_rw [Finset.sum_insert hi]
    refine le_trans ?_ (add_le_add le_rfl ih)
    refine tsum_rpow_le_of_finset _ (one_div_pos.mpr hr0) fun s ↦ ?_
    exact (ENNReal.Lp_add_le s (f i) (fun a ↦ ∑ j ∈ S, f j a) hr).trans
      (add_le_add (ENNReal.rpow_le_rpow (sum_le_tsum s) (one_div_nonneg.mpr hr0.le))
        (ENNReal.rpow_le_rpow (sum_le_tsum s) (one_div_nonneg.mpr hr0.le)))

/-- Multi-factor equal-exponent Hölder inequality for `tsum` of `n + 1` functions in `ℝ≥0∞`. -/
lemma tsum_prod_rpow_le_prod_tsum {α : Type*} :
    ∀ {n : ℕ} (f : Fin (n + 1) → α → ℝ≥0∞),
      ∑' a, (∏ j : Fin (n + 1), f j a) ^ (1 / ((n + 1 : ℕ) : ℝ)) ≤
        (∏ j : Fin (n + 1), ∑' a, f j a) ^ (1 / ((n + 1 : ℕ) : ℝ))
  | 0, f => by simp
  | n + 1, f => by
    let θ : ℝ := ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)
    have hθ0 : 0 < θ := by dsimp only [θ]; positivity
    have hθ1 : θ < 1 := by
      dsimp only [θ]; rw [div_lt_one (by positivity)]; push_cast; linarith
    have h1sub : 1 - θ = 1 / ((n + 2 : ℕ) : ℝ) := by
      dsimp only [θ]; push_cast; field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]; ring
    have hmulθ : 1 / ((n + 1 : ℕ) : ℝ) * θ = 1 / ((n + 2 : ℕ) : ℝ) := by
      dsimp only [θ]; field_simp [show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity]
    have hsplit : ∀ a, (∏ j : Fin (n + 2), f j a) ^ (1 / ((n + 2 : ℕ) : ℝ)) =
        ((∏ j : Fin (n + 1), f j.castSucc a) ^ (1 / ((n + 1 : ℕ) : ℝ))) ^ θ *
          f (Fin.last (n + 1)) a ^ (1 - θ) := fun a ↦ by
      rw [Fin.prod_univ_castSucc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, hmulθ, h1sub]
    simp_rw [hsplit]
    refine (tsum_mul_rpow_le _ _ hθ0 hθ1).trans ?_
    have hih := tsum_prod_rpow_le_prod_tsum (fun j : Fin (n + 1) ↦ f j.castSucc)
    refine (mul_le_mul_left (ENNReal.rpow_le_rpow hih hθ0.le) _).trans_eq ?_
    rw [← ENNReal.rpow_mul, hmulθ, h1sub,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    congr 1
    exact (Fin.prod_univ_castSucc (fun j : Fin (n + 2) ↦ ∑' a, f j a)).symm

/-- Multi-factor Hölder inequality for `n + 1` measurable functions on a measure space. -/
lemma lintegral_prod_rpow_le_prod_lintegral {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    ∀ {n : ℕ} (f : Fin (n + 1) → X → ℝ≥0∞), (∀ j, AEMeasurable (f j) μ) →
      ∫⁻ x, (∏ j : Fin (n + 1), f j x) ^ (1 / ((n + 1 : ℕ) : ℝ)) ∂μ ≤
        (∏ j : Fin (n + 1), ∫⁻ x, f j x ∂μ) ^ (1 / ((n + 1 : ℕ) : ℝ))
  | 0, f, _ => by simp
  | n + 1, f, hf => by
    let θ : ℝ := ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)
    have hθ0 : 0 < θ := by dsimp only [θ]; positivity
    have hθ1 : θ < 1 := by
      dsimp only [θ]; rw [div_lt_one (by positivity)]; push_cast; linarith
    have h1sub : 1 - θ = 1 / ((n + 2 : ℕ) : ℝ) := by
      dsimp only [θ]; push_cast; field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]; ring
    have hmulθ : 1 / ((n + 1 : ℕ) : ℝ) * θ = 1 / ((n + 2 : ℕ) : ℝ) := by
      dsimp only [θ]; field_simp [show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity]
    have hconj := holderConjugate_inv hθ0 hθ1
    have hsplit : ∀ x, (∏ j : Fin (n + 2), f j x) ^ (1 / ((n + 2 : ℕ) : ℝ)) =
        ((∏ j : Fin (n + 1), f j.castSucc x) ^ (1 / ((n + 1 : ℕ) : ℝ))) ^ θ *
          f (Fin.last (n + 1)) x ^ (1 - θ) := fun x ↦ by
      rw [Fin.prod_univ_castSucc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, hmulθ, h1sub]
    simp_rw [hsplit]
    have hma : AEMeasurable (fun x ↦
        ((∏ j : Fin (n + 1), f j.castSucc x) ^ (1 / ((n + 1 : ℕ) : ℝ))) ^ θ) μ :=
      ((Finset.aemeasurable_fun_prod Finset.univ
        fun (j : Fin (n + 1)) _ ↦ hf j.castSucc).pow_const _).pow_const _
    have hmb : AEMeasurable (fun x ↦ f (Fin.last (n + 1)) x ^ (1 - θ)) μ :=
      (hf (Fin.last (n + 1))).pow_const _
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hma hmb).trans ?_
    simp only [← ENNReal.rpow_mul, one_div_one_div, mul_assoc, mul_one_div_cancel hθ0.ne',
      mul_one, mul_one_div_cancel (sub_pos.mpr hθ1).ne', ENNReal.rpow_one]
    have hih := lintegral_prod_rpow_le_prod_lintegral μ (fun j : Fin (n + 1) ↦ f j.castSucc)
      (fun j ↦ hf j.castSucc)
    refine (mul_le_mul_left (ENNReal.rpow_le_rpow hih hθ0.le) _).trans_eq ?_
    rw [← ENNReal.rpow_mul, hmulθ, h1sub,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    congr 1
    exact (Fin.prod_univ_castSucc (fun j : Fin (n + 2) ↦ ∫⁻ x, f j x ∂μ)).symm

/-- Distributive law exchanging a finite product of `tsum`s with a `tsum` over tuples in `ℝ≥0∞`. -/
lemma tsum_pi_prod {α : Type*} :
    ∀ {n : ℕ} (f : Fin n → α → ℝ≥0∞),
      ∏ j : Fin n, ∑' a : α, f j a = ∑' r : Fin n → α, ∏ j : Fin n, f j (r j)
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.prod_univ_castSucc, tsum_pi_prod (fun j : Fin n ↦ f j.castSucc)]
    simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    rw [← tsum_prod (f := fun (r : Fin n → α) (b : α) ↦
      (∏ j : Fin n, f j.castSucc (r j)) * f (Fin.last n) b)]
    let e : (Fin n → α) × α ≃ (Fin (n + 1) → α) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun r ↦ (Fin.init r, r (Fin.last n))
        left_inv := fun ⟨r, b⟩ ↦ Prod.ext (by ext j; simp [Fin.init]) (by simp)
        right_inv := fun r ↦ by
          ext j
          refine Fin.lastCases (by simp) (fun i ↦ by simp [Fin.init]) j }
    rw [← e.tsum_eq]
    refine tsum_congr fun ⟨r, b⟩ ↦ ?_
    simp [e, Fin.prod_univ_castSucc]

private lemma nat_log_add_rpow_le {C B ε : ℝ} (hC : 0 < C) (hB : 0 < B) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {N : ℕ}, 1 ≤ N →
      (C * ((Nat.log 2 N : ℝ) + 1)) ^ B ≤ K * (N : ℝ) ^ ε := by
  let δ : ℝ := ε / B
  have hδ : 0 < δ := div_pos hε hB
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let M : ℝ := C * ((Real.log 2)⁻¹ * δ⁻¹ + 1)
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨M ^ B, Real.rpow_pos_of_pos hM B, fun {N} hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_le : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h1 := Real.log_le_log (pow_pos zero_lt_two _) hpow
    rwa [Real.log_pow] at h1
  have hlogN : Real.log (N : ℝ) ≤ (N : ℝ) ^ δ / δ := Real.log_le_rpow_div hN_pos.le hδ
  have hnatlog : (Nat.log 2 N : ℝ) ≤ (Real.log 2)⁻¹ * δ⁻¹ * (N : ℝ) ^ δ := by
    have h1 : (Nat.log 2 N : ℝ) * Real.log 2 ≤ (N : ℝ) ^ δ / δ := hlog_le.trans hlogN
    have h2 : (Nat.log 2 N : ℝ) ≤ (N : ℝ) ^ δ / δ / Real.log 2 := (le_div_iff₀ hlog2).mpr h1
    linarith [show (N : ℝ) ^ δ / δ / Real.log 2 = (Real.log 2)⁻¹ * δ⁻¹ * (N : ℝ) ^ δ by ring]
  have h1le : 1 ≤ (N : ℝ) ^ δ := Real.one_le_rpow hN1 hδ.le
  have hbase : C * ((Nat.log 2 N : ℝ) + 1) ≤ M * (N : ℝ) ^ δ := by
    have : (Nat.log 2 N : ℝ) + 1 ≤ ((Real.log 2)⁻¹ * δ⁻¹ + 1) * (N : ℝ) ^ δ := by nlinarith
    dsimp only [M]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this hC.le
  calc (C * ((Nat.log 2 N : ℝ) + 1)) ^ B
      ≤ (M * (N : ℝ) ^ δ) ^ B := Real.rpow_le_rpow (by positivity) hbase hB.le
    _ = M ^ B * (N : ℝ) ^ ε := by
        rw [Real.mul_rpow hM.le (Real.rpow_nonneg hN_pos.le _), ← Real.rpow_mul hN_pos.le]
        dsimp only [δ]; rw [div_mul_cancel₀ _ hB.ne']

/-- Half-open axis-aligned boxes `{x | ∀ i, a i ≤ x i ∧ x i < b i}` in `ℝ^n` are measurable. -/
lemma measurableSet_euclidIco {n : ℕ} (a b : Fin n → ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ∀ i, a i ≤ x i ∧ x i < b i} := by
  have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i, a i ≤ x i ∧ x i < b i} =
      ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Set.Ico (a i) (b i) := by
    ext x; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ i).measurable

private lemma volume_euclidIco {n : ℕ} (a : Fin n → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, a i ≤ x i ∧ x i < a i + L} =
      ENNReal.ofReal (L ^ n) := by
  have hmp := PiLp.volume_preserving_toLp (Fin n)
  have hm := measurableSet_euclidIco a (fun i ↦ a i + L)
  have hpre : (@WithLp.toLp 2 (Fin n → ℝ)) ⁻¹'
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, a i ≤ x i ∧ x i < a i + L} =
      Set.univ.pi fun i : Fin n ↦ Set.Ico (a i) (a i + L) := by
    ext y; simp
  rw [← hmp.measure_preimage hm.nullMeasurableSet, hpre, volume_pi_pi]
  simp [ENNReal.ofReal_pow hL]

private lemma measurableSet_parabTube {m : ℕ} (c : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ) :
    MeasurableSet (paraboloidNormalTube c p r) := by
  have heq : paraboloidNormalTube c p r =
      ⋂ i : Fin m, {x : EuclideanSpace ℝ (Fin (m + 1)) |
        |(x i.castSucc - p i.castSucc) + c i * (x (Fin.last m) - p (Fin.last m))| ≤ r} := by
    ext x; simp [mem_paraboloidNormalTube_iff]
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ (isClosed_le ?_ continuous_const).measurableSet
  exact (((PiLp.continuous_apply 2 _ i.castSucc).sub continuous_const).add
    (continuous_const.mul ((PiLp.continuous_apply 2 _ (Fin.last m)).sub continuous_const))).abs

private lemma measurable_tubeSum {m : ℕ} {ι : Type*} (s : Finset ι) (w : ι → ℝ≥0∞)
    (c : ι → EuclideanSpace ℝ (Fin m)) (p : ι → EuclideanSpace ℝ (Fin (m + 1))) :
    Measurable fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      ∑ t ∈ s, w t * (paraboloidNormalTube (c t) (p t) 1).indicator 1 x :=
  Finset.measurable_sum s fun _ _ ↦
    measurable_const.mul (measurable_const.indicator (measurableSet_parabTube _ _ _))

private lemma exists_dyadic_shell {L : ℕ} {M y : ℝ} (hy : y ≤ M) :
    y ≤ M * (2 : ℝ) ^ (-(L : ℝ)) ∨
      ∃ l : Fin L, M * (2 : ℝ) ^ (-((l : ℕ) + 1 : ℝ)) < y ∧
        y ≤ M * (2 : ℝ) ^ (-((l : ℕ) : ℝ)) := by
  induction L with
  | zero => left; simpa using hy
  | succ L ih =>
    rcases le_or_gt y (M * (2 : ℝ) ^ (-((L + 1 : ℕ) : ℝ))) with hle | hgt
    · exact Or.inl hle
    · rcases ih with hL | ⟨l, h1, h2⟩
      · right
        refine ⟨Fin.last L, ?_, hL⟩
        simpa [Nat.cast_add, Nat.cast_one] using hgt
      · right
        exact ⟨l.castSucc, h1, h2⟩

/-- Triangle and Cauchy–Schwarz bound for the `L^p(μ)` norm (`1 ≤ p`) of a finite sum. -/
lemma eLpNorm_finset_sum_le_cs_measure {n : ℕ} {ι : Type*} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (S : Finset ι) (f : ι → EuclideanSpace ℝ (Fin n) → ℂ) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (∑ i ∈ S, f i) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((S.card : ℝ) ^ (1 / 2 : ℝ)) *
        (∑ i ∈ S, eLpNorm (f i) (ENNReal.ofReal p) μ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  refine (eLpNorm_sum_le hp_enn).trans ?_
  have h2 := ENNReal.rpow_sum_le_const_mul_sum_rpow S
    (fun i ↦ eLpNorm (f i) (ENNReal.ofReal p) μ) (by norm_num : (1 : ℝ) ≤ 2)
  have hhalf := ENNReal.rpow_le_rpow h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), show (2 : ℝ) - 1 = 1 by norm_num,
    ENNReal.rpow_one, ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by norm_num)] at hhalf
  exact hhalf

end DefBallInflHelpers

/-! ### Section 2: Single-Cube Sharp Ball Inflation -/

section SharpDefBallInfl

private lemma ball_inflation_tube_case_q_eq_two {m : ℕ} (hm : 1 ≤ m) {p ν ε : ℝ}
    (hp2 : 2 ≤ p) (hp_mid : p * (m : ℝ) / ((m : ℝ) + 1) ≤ 2) (hν : 0 < ν) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 1 ≤ N →
      ∀ (S : Fin (m + 1) → Finset (ParabGridIdx m N))
        (W : Fin (m + 1) → ParabGridIdx m N → (Fin m → ℤ) → ℝ≥0∞),
        (∀ θ : Fin (m + 1) → ParabGridIdx m N, (∀ j, θ j ∈ S j) →
          ν ≤ |(paraboloidNormalMatrix (fun j ↦ parabGridCenter m N (θ j))).det|) →
        ∫⁻ x' in {x' : EuclideanSpace ℝ (Fin (m + 1)) | ∀ i, 0 ≤ x' i ∧ x' i < (N : ℝ)},
          (∏ j : Fin (m + 1), ∑ θ ∈ S j, ∑ k ∈ tubeIndexGrid m N,
            W j θ k * (paraboloidNormalTube (parabGridCenter m N θ) (tubeUnitPoint k) 1).indicator
              1 x') ^ (p / (2 * ((m : ℝ) + 1))) ≤
        ENNReal.ofReal (C * (N : ℝ) ^ ε) *
          ENNReal.ofReal ((N : ℝ) ^ (((m : ℝ) + 1) * (1 - p * (m : ℝ) / (2 * ((m : ℝ) + 1))))) *
            (∏ j : Fin (m + 1), ∑ θ ∈ S j, ∑ k ∈ tubeIndexGrid m N, W j θ k) ^
              (p / (2 * ((m : ℝ) + 1))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨C_K, hC_K_pos, hK⟩ := lintegral_paraboloidNormalTube_prod_le hm hε le_rfl hν
  let γ : ℝ := p * (m : ℝ) / (2 * ((m : ℝ) + 1))
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hγ_le1 : γ ≤ 1 := by
    dsimp only [γ]
    rw [show p * (m : ℝ) / (2 * ((m : ℝ) + 1)) = (p * (m : ℝ) / ((m : ℝ) + 1)) / 2 by
      rw [div_div, mul_comm ((m : ℝ) + 1) 2]]
    linarith
  refine ⟨C_K ^ γ, Real.rpow_pos_of_pos hC_K_pos γ, fun {N} hN S W htrans ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  let Box : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    {x' | ∀ i, 0 ≤ x' i ∧ x' i < (N : ℝ)}
  let H : EuclideanSpace ℝ (Fin (m + 1)) → ℝ≥0∞ := fun x' ↦
    (∏ j : Fin (m + 1), ∑ θ ∈ S j, ∑ k ∈ tubeIndexGrid m N,
      W j θ k * (paraboloidNormalTube (parabGridCenter m N θ) (tubeUnitPoint k) 1).indicator
        1 x') ^ (1 / (m : ℝ))
  have hH_meas : Measurable H :=
    (Finset.measurable_prod Finset.univ fun j _ ↦ Finset.measurable_sum (S j) fun θ _ ↦
      measurable_tubeSum (tubeIndexGrid m N) (W j θ) (fun _ ↦ parabGridCenter m N θ)
        tubeUnitPoint).pow_const _
  have hH_int : ∫⁻ x' in Box, H x' ≤
      ENNReal.ofReal (C_K * (N : ℝ) ^ ε) *
        (∏ j : Fin (m + 1), ∑ θ ∈ S j, ∑ k ∈ tubeIndexGrid m N, W j θ k) ^ (1 / (m : ℝ)) := by
    let idx := fun j : Fin (m + 1) ↦ (S j).sigma fun _ ↦ tubeIndexGrid m N
    have hK_app := hK hN1 0 idx (fun j t ↦ W j t.1 t.2)
      (fun j t ↦ parabGridCenter m N t.1) (fun _ t ↦ tubeUnitPoint t.2)
      (fun j t _ i ↦ abs_parabGridCenter_le_one hN t.1 i)
      (fun t ht ↦ htrans (fun j ↦ (t j).1) (fun j ↦ (Finset.mem_sigma.mp (ht j)).1))
    have hbox_eq : {x : EuclideanSpace ℝ (Fin (m + 1)) |
        ∀ i, (0 : EuclideanSpace ℝ (Fin (m + 1))) i ≤ x i ∧
          x i < (0 : EuclideanSpace ℝ (Fin (m + 1))) i + (N : ℝ)} = Box := by
      ext x; simp [Box]
    rw [hbox_eq] at hK_app
    simpa only [H, idx, Finset.sum_sigma] using hK_app
  have hexp_eq : p / (2 * ((m : ℝ) + 1)) = (1 / (m : ℝ)) * γ := by
    dsimp only [γ]; field_simp [hm_pos.ne']
  have hvol_Box : volume Box = ENNReal.ofReal ((N : ℝ) ^ (m + 1)) := by
    simpa [Box] using volume_euclidIco (fun _ : Fin (m + 1) ↦ (0 : ℝ)) hN_pos.le
  have hpow_step : ∫⁻ x' in Box, H x' ^ γ ≤
      ENNReal.ofReal ((N : ℝ) ^ (((m : ℝ) + 1) * (1 - γ))) * (∫⁻ x' in Box, H x') ^ γ := by
    rcases hγ_le1.eq_or_lt with hγ1 | hγlt
    · rw [hγ1]; simp [ENNReal.ofReal_one]
    · have hconj := holderConjugate_inv hγ_pos hγlt
      have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Box) hconj
        (hH_meas.pow_const γ).aemeasurable aemeasurable_const (g := fun _ ↦ (1 : ℝ≥0∞))
      simp only [Pi.mul_apply, mul_one, ← ENNReal.rpow_mul, one_div_one_div,
        mul_one_div_cancel hγ_pos.ne', ENNReal.rpow_one, ENNReal.one_rpow,
        lintegral_const, Measure.restrict_apply_univ, one_mul, hvol_Box] at hhol
      refine hhol.trans_eq ?_
      rw [mul_comm, ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hN_pos.le _) (sub_nonneg.mpr hγ_le1),
        ← Real.rpow_natCast (N : ℝ) (m + 1), ← Real.rpow_mul hN_pos.le, Nat.cast_add, Nat.cast_one]
  have hintegrand : ∀ x', (∏ j : Fin (m + 1), ∑ θ ∈ S j, ∑ k ∈ tubeIndexGrid m N,
      W j θ k * (paraboloidNormalTube (parabGridCenter m N θ) (tubeUnitPoint k) 1).indicator
        1 x') ^ (p / (2 * ((m : ℝ) + 1))) = H x' ^ γ := fun x' ↦ by
    rw [hexp_eq, ENNReal.rpow_mul]
  simp_rw [hintegrand]
  refine hpow_step.trans ?_
  calc ENNReal.ofReal ((N : ℝ) ^ (((m : ℝ) + 1) * (1 - γ))) * (∫⁻ x' in Box, H x') ^ γ
      ≤ ENNReal.ofReal ((N : ℝ) ^ (((m : ℝ) + 1) * (1 - γ))) *
          (ENNReal.ofReal (C_K * (N : ℝ) ^ ε) *
            (∏ j : Fin (m + 1), ∑ θ ∈ S j, ∑ k ∈ tubeIndexGrid m N, W j θ k) ^ (1 / (m : ℝ))) ^ γ :=
        mul_le_mul_right (ENNReal.rpow_le_rpow hH_int hγ_pos.le) _
    _ = ENNReal.ofReal (C_K ^ γ * (N : ℝ) ^ (ε * γ)) *
          ENNReal.ofReal ((N : ℝ) ^ (((m : ℝ) + 1) * (1 - γ))) *
            (∏ j : Fin (m + 1), ∑ θ ∈ S j, ∑ k ∈ tubeIndexGrid m N, W j θ k) ^
              (p / (2 * ((m : ℝ) + 1))) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hγ_pos.le, ← ENNReal.rpow_mul, ← hexp_eq,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hγ_pos.le,
          Real.mul_rpow hC_K_pos.le (Real.rpow_nonneg hN_pos.le _), ← Real.rpow_mul hN_pos.le,
          mul_left_comm, mul_assoc]
    _ ≤ ENNReal.ofReal (C_K ^ γ * (N : ℝ) ^ ε) *
          ENNReal.ofReal ((N : ℝ) ^ (((m : ℝ) + 1) * (1 - γ))) *
            (∏ j : Fin (m + 1), ∑ θ ∈ S j, ∑ k ∈ tubeIndexGrid m N, W j θ k) ^
              (p / (2 * ((m : ℝ) + 1))) := by
        refine mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) _
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith))
          (Real.rpow_nonneg hC_K_pos.le γ)

private lemma ball_inflation_tube_case_q_gt_two {m : ℕ} (hm : 1 ≤ m) {p ν ε : ℝ}
    (hp_mid : 2 < p * (m : ℝ) / ((m : ℝ) + 1)) (hp_hi : p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ))
    (hν : 0 < ν) (hε : 0 < ε) :
    let q : ℝ := p * (m : ℝ) / ((m : ℝ) + 1)
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 1 ≤ N →
      ∀ (S : Fin (m + 1) → Finset (ParabGridIdx m N))
        (W : Fin (m + 1) → ParabGridIdx m N → (Fin m → ℤ) → ℝ≥0∞),
        (∀ θ : Fin (m + 1) → ParabGridIdx m N, (∀ j, θ j ∈ S j) →
          ν ≤ |(paraboloidNormalMatrix (fun j ↦ parabGridCenter m N (θ j))).det|) →
        ∫⁻ x' in {x' : EuclideanSpace ℝ (Fin (m + 1)) | ∀ i, 0 ≤ x' i ∧ x' i < (N : ℝ)},
          (∏ j : Fin (m + 1),
            (∑ θ ∈ S j, (∑ k ∈ tubeIndexGrid m N,
              W j θ k * (paraboloidNormalTube (parabGridCenter m N θ) (tubeUnitPoint k) 1).indicator
                1 x') ^ (2 / q)) ^ (q / 2)) ^ (1 / (m : ℝ)) ≤
        ENNReal.ofReal (C * (N : ℝ) ^ ε) *
          (∏ j : Fin (m + 1),
            (∑ θ ∈ S j, (∑ k ∈ tubeIndexGrid m N, W j θ k) ^ (2 / q)) ^ (q / 2)) ^
              (1 / (m : ℝ)) := by
  classical
  intro q
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hq2 : 2 < q := hp_mid
  have hq0 : 0 < q := by linarith
  have hq_le6 : q ≤ 6 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hp6 : p ≤ 6 := hp_hi.trans (by rw [div_le_iff₀ hm_pos]; linarith)
    dsimp only [q]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    nlinarith
  obtain ⟨C_K, hC_K_pos, hK⟩ := lintegral_paraboloidNormalTube_prod_le hm (half_pos hε) le_rfl hν
  let B_exp : ℝ := ((m : ℝ) + 1) + (q / 2 - 1) * (((m : ℝ) + 1) / (m : ℝ))
  have hB_pos : 0 < B_exp := by
    have : 0 ≤ (q / 2 - 1) * (((m : ℝ) + 1) / (m : ℝ)) :=
      mul_nonneg (by linarith) (by positivity)
    dsimp only [B_exp]; linarith
  let C_log : ℝ := ((m * (m + 4) + 1 : ℕ) : ℝ)
  have hC_log_pos : 0 < C_log := by dsimp only [C_log]; positivity
  obtain ⟨K_log, hK_log_pos, hlog⟩ := nat_log_add_rpow_le hC_log_pos hB_pos (half_pos hε)
  let C_shell : ℝ := max 1 (C_K * (2 : ℝ) ^ (((m : ℝ) + 1) / (m : ℝ)))
  have hC_shell_pos : 0 < C_shell := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨K_log * C_shell, mul_pos hK_log_pos hC_shell_pos, fun {N} hN S W htrans ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  let Box : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    {x' | ∀ i, 0 ≤ x' i ∧ x' i < (N : ℝ)}
  have hBox_meas : MeasurableSet Box :=
    measurableSet_euclidIco (fun _ ↦ 0) (fun _ ↦ (N : ℝ))
  have hvol_Box : volume Box = ENNReal.ofReal ((N : ℝ) ^ (m + 1)) := by
    simpa [Box] using volume_euclidIco (fun _ : Fin (m + 1) ↦ (0 : ℝ)) hN_pos.le
  let h : Fin (m + 1) → ParabGridIdx m N → EuclideanSpace ℝ (Fin (m + 1)) → ℝ≥0∞ :=
    fun j θ x' ↦ ∑ k ∈ tubeIndexGrid m N, W j θ k *
      (paraboloidNormalTube (parabGridCenter m N θ) (tubeUnitPoint k) 1).indicator 1 x'
  let a : Fin (m + 1) → ParabGridIdx m N → ℝ≥0∞ := fun j θ ↦ ∑ k ∈ tubeIndexGrid m N, W j θ k
  let A : Fin (m + 1) → ℝ≥0∞ := fun j ↦ (∑ θ ∈ S j, a j θ ^ (2 / q)) ^ (q / 2)
  have hh_le_a : ∀ j θ x', h j θ x' ≤ a j θ := fun j θ x' ↦
    Finset.sum_le_sum fun k _ ↦ by
      by_cases hx : x' ∈ paraboloidNormalTube (parabGridCenter m N θ) (tubeUnitPoint k) 1
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
  by_cases hzero : ∃ j : Fin (m + 1), A j = 0
  · obtain ⟨j₀, hj₀⟩ := hzero
    have ha0 : ∀ θ ∈ S j₀, a j₀ θ = 0 := by
      intro θ hθ
      have hsum0 : ∑ θ' ∈ S j₀, a j₀ θ' ^ (2 / q) = 0 := by
        simpa [A, ENNReal.rpow_eq_zero_iff, show 0 < q / 2 by positivity,
          show ¬(q / 2 < 0) by linarith] using hj₀
      have hterm0 : a j₀ θ ^ (2 / q) = 0 :=
        (Finset.sum_eq_zero_iff.mp hsum0) θ hθ
      simpa [ENNReal.rpow_eq_zero_iff, show 0 < 2 / q by positivity,
        not_lt.mpr (show 0 ≤ 2 / q by positivity)] using hterm0
    have hpt0 : ∀ x', (∏ j : Fin (m + 1), (∑ θ ∈ S j, h j θ x' ^ (2 / q)) ^ (q / 2)) ^
        (1 / (m : ℝ)) = 0 := fun x' ↦ by
      have hj0_val : (∑ θ ∈ S j₀, h j₀ θ x' ^ (2 / q)) ^ (q / 2) = 0 := by
        have hsum : ∑ θ ∈ S j₀, h j₀ θ x' ^ (2 / q) = 0 :=
          Finset.sum_eq_zero fun θ hθ ↦ by
            have : h j₀ θ x' = 0 := le_antisymm ((hh_le_a j₀ θ x').trans_eq (ha0 θ hθ)) zero_le
            simp [this, ENNReal.zero_rpow_of_pos (show 0 < 2 / q by positivity)]
        simp [hsum, ENNReal.zero_rpow_of_pos (show 0 < q / 2 by positivity)]
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hj0_val,
        ENNReal.zero_rpow_of_pos (one_div_pos.mpr hm_pos)]
    change ∫⁻ x' in Box, (∏ j : Fin (m + 1),
        (∑ θ ∈ S j, h j θ x' ^ (2 / q)) ^ (q / 2)) ^ (1 / (m : ℝ)) ≤ _
    simp_rw [hpt0]; simp
  push Not at hzero
  by_cases htop : ∃ j : Fin (m + 1), A j = ⊤
  · obtain ⟨j₀, hj₀⟩ := htop
    have hprod_top : ∏ j : Fin (m + 1), A j = ⊤ := by
      rw [← Finset.mul_prod_erase Finset.univ A (Finset.mem_univ j₀), hj₀, ENNReal.top_mul]
      intro h0
      rw [Finset.prod_eq_zero_iff] at h0
      obtain ⟨j₁, _, hj₁⟩ := h0; exact hzero j₁ hj₁
    have hrhs_top : ENNReal.ofReal (K_log * C_shell * (N : ℝ) ^ ε) *
        (∏ j : Fin (m + 1), A j) ^ (1 / (m : ℝ)) = ⊤ := by
      rw [hprod_top, ENNReal.top_rpow_of_pos (one_div_pos.mpr hm_pos),
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    change _ ≤ ENNReal.ofReal (K_log * C_shell * (N : ℝ) ^ ε) *
        (∏ j : Fin (m + 1), A j) ^ (1 / (m : ℝ))
    rw [hrhs_top]; exact le_top
  push Not at htop
  have hS_ne : ∀ j, (S j).Nonempty := fun j ↦ by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact hzero j (by simp [A, hne, ENNReal.zero_rpow_of_pos (show 0 < q / 2 by positivity)])
  have ha_ne_top : ∀ j, ∀ θ ∈ S j, a j θ ≠ ⊤ := by
    intro j θ hθ hinf
    apply htop j
    have hsum_top : ∑ θ' ∈ S j, a j θ' ^ (2 / q) = ⊤ :=
      top_unique <| (by simp [hinf, ENNReal.top_rpow_of_pos (show 0 < 2 / q by positivity)] :
        (⊤ : ℝ≥0∞) ≤ a j θ ^ (2 / q)).trans
        (Finset.single_le_sum (f := fun θ' ↦ a j θ' ^ (2 / q)) (fun _ _ ↦ zero_le) hθ)
    simp [A, hsum_top, ENNReal.top_rpow_of_pos (show 0 < q / 2 by positivity)]
  let M : Fin (m + 1) → ℝ := fun j ↦ (S j).sup' (hS_ne j) (fun θ ↦ (a j θ).toReal)
  have hM_pos : ∀ j, 0 < M j := fun j ↦ by
    by_contra hle; push Not at hle
    apply hzero j
    have hsum0 : ∑ θ ∈ S j, a j θ ^ (2 / q) = 0 := Finset.sum_eq_zero fun θ hθ ↦ by
      have htr : (a j θ).toReal ≤ 0 :=
        (Finset.le_sup' (f := fun θ' ↦ (a j θ').toReal) hθ).trans hle
      have ha0 : a j θ = 0 := by
        rw [← ENNReal.ofReal_toReal (ha_ne_top j θ hθ), ENNReal.ofReal_eq_zero]; exact htr
      simp [ha0, ENNReal.zero_rpow_of_pos (show 0 < 2 / q by positivity)]
    simp [A, hsum0, ENNReal.zero_rpow_of_pos (show 0 < q / 2 by positivity)]
  have hM_le_A : ∀ j, ENNReal.ofReal (M j) ≤ A j := fun j ↦ by
    obtain ⟨θ₀, hθ₀, hEq⟩ := Finset.exists_mem_eq_sup' (hS_ne j) (fun θ ↦ (a j θ).toReal)
    have hle : a j θ₀ ^ (2 / q) ≤ ∑ θ ∈ S j, a j θ ^ (2 / q) :=
      Finset.single_le_sum (f := fun θ ↦ a j θ ^ (2 / q)) (fun _ _ ↦ zero_le) hθ₀
    have hpow := ENNReal.rpow_le_rpow hle (show 0 ≤ q / 2 by positivity)
    rw [← ENNReal.rpow_mul, show 2 / q * (q / 2) = 1 by field_simp [hq0.ne'],
      ENNReal.rpow_one] at hpow
    dsimp only [M]; rwa [hEq, ENNReal.ofReal_toReal (ha_ne_top j θ₀ hθ₀)]
  let L : ℕ := m * (m + 4) * (Nat.log 2 N + 1)
  let bucket : Fin (m + 1) → Fin (L + 1) → Finset (ParabGridIdx m N) := fun j l ↦
    if hlt : (l : ℕ) < L then
      (S j).filter fun θ ↦
        M j * (2 : ℝ) ^ (-(((l : ℕ) : ℝ) + 1)) < (a j θ).toReal ∧
          (a j θ).toReal ≤ M j * (2 : ℝ) ^ (-((l : ℕ) : ℝ))
    else
      (S j).filter fun θ ↦ (a j θ).toReal ≤ M j * (2 : ℝ) ^ (-(L : ℝ))
  have hcover : ∀ j, S j ⊆ Finset.univ.biUnion (bucket j) := by
    intro j θ hθ
    rw [Finset.mem_biUnion]
    have hleM : (a j θ).toReal ≤ M j := Finset.le_sup' (f := fun θ' ↦ (a j θ').toReal) hθ
    rcases exists_dyadic_shell (L := L) hleM with htail | ⟨l, h1, h2⟩
    · refine ⟨Fin.last L, Finset.mem_univ _, ?_⟩
      simp only [bucket, Fin.val_last, lt_irrefl, ↓reduceDIte, Finset.mem_filter]
      exact ⟨hθ, htail⟩
    · refine ⟨l.castSucc, Finset.mem_univ _, ?_⟩
      simp only [bucket, Fin.val_castSucc, l.isLt, ↓reduceDIte, Finset.mem_filter]
      exact ⟨hθ, h1, h2⟩
  have hpt_decomp : ∀ x',
      (∏ j : Fin (m + 1), (∑ θ ∈ S j, h j θ x' ^ (2 / q)) ^ (q / 2)) ^ (1 / (m : ℝ)) ≤
        ENNReal.ofReal (((L + 1 : ℕ) : ℝ) ^ ((q / 2 - 1) * (((m : ℝ) + 1) / (m : ℝ)))) *
          ∑ lvec : Fin (m + 1) → Fin (L + 1),
            (∏ j : Fin (m + 1),
              (∑ θ ∈ bucket j (lvec j), h j θ x' ^ (2 / q)) ^ (q / 2)) ^ (1 / (m : ℝ)) := by
    intro x'
    have hfac : ∀ j, (∑ θ ∈ S j, h j θ x' ^ (2 / q)) ^ (q / 2) ≤
        ((L + 1 : ℕ) : ℝ≥0∞) ^ (q / 2 - 1) *
          ∑ l : Fin (L + 1), (∑ θ ∈ bucket j l, h j θ x' ^ (2 / q)) ^ (q / 2) := fun j ↦ by
      have hsub : ∑ θ ∈ S j, h j θ x' ^ (2 / q) ≤
          ∑ l : Fin (L + 1), ∑ θ ∈ bucket j l, h j θ x' ^ (2 / q) := by
        calc ∑ θ ∈ S j, h j θ x' ^ (2 / q)
            ≤ ∑ θ ∈ S j, ∑ l : Fin (L + 1),
                if θ ∈ bucket j l then h j θ x' ^ (2 / q) else 0 :=
              Finset.sum_le_sum fun θ hθ ↦ by
                obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp (hcover j hθ)
                exact le_trans (by simp [hl])
                  (Finset.single_le_sum
                    (f := fun l ↦ if θ ∈ bucket j l then h j θ x' ^ (2 / q) else 0)
                    (fun _ _ ↦ zero_le) (Finset.mem_univ l))
          _ = ∑ l : Fin (L + 1), ∑ θ ∈ S j,
                if θ ∈ bucket j l then h j θ x' ^ (2 / q) else 0 := Finset.sum_comm
          _ = ∑ l : Fin (L + 1), ∑ θ ∈ bucket j l, h j θ x' ^ (2 / q) :=
              Finset.sum_congr rfl fun l _ ↦ by
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun _ _ ↦ rfl
                ext θ; simp only [Finset.mem_filter, and_iff_right_iff_imp]
                intro hmem; dsimp only [bucket] at hmem
                split_ifs at hmem <;> exact (Finset.mem_filter.mp hmem).1
      refine (ENNReal.rpow_le_rpow hsub (by positivity)).trans ?_
      simpa [Finset.card_univ, Fintype.card_fin] using ENNReal.rpow_sum_le_const_mul_sum_rpow
        (Finset.univ : Finset (Fin (L + 1)))
        (fun l ↦ ∑ θ ∈ bucket j l, h j θ x' ^ (2 / q)) (by linarith : (1 : ℝ) ≤ q / 2)
    have hprod : ∏ j : Fin (m + 1), (∑ θ ∈ S j, h j θ x' ^ (2 / q)) ^ (q / 2) ≤
        ((L + 1 : ℕ) : ℝ≥0∞) ^ ((q / 2 - 1) * ((m : ℝ) + 1)) *
          ∑ lvec : Fin (m + 1) → Fin (L + 1),
            ∏ j : Fin (m + 1), (∑ θ ∈ bucket j (lvec j), h j θ x' ^ (2 / q)) ^ (q / 2) := by
      refine (Finset.prod_le_prod fun j _ ↦ hfac j).trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Fintype.prod_sum]
      congr 2; push_cast; ring
    have hexp_nn : 0 ≤ (q / 2 - 1) * (((m : ℝ) + 1) / (m : ℝ)) :=
      mul_nonneg (by linarith) (by positivity)
    have hpow := ENNReal.rpow_le_rpow hprod (one_div_nonneg.mpr hm_pos.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hm_pos.le), ← ENNReal.rpow_mul,
      show (q / 2 - 1) * ((m : ℝ) + 1) * (1 / (m : ℝ)) =
        (q / 2 - 1) * (((m : ℝ) + 1) / (m : ℝ)) by ring,
      ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hexp_nn] at hpow
    exact hpow.trans (mul_le_mul_right (rpow_sum_le_sum_rpow_of_le_one Finset.univ _
      (one_div_pos.mpr hm_pos) (div_le_one_of_le₀ (by exact_mod_cast hm) hm_pos.le)) _)
  have htuple : ∀ lvec : Fin (m + 1) → Fin (L + 1),
      ∫⁻ x' in Box, (∏ j : Fin (m + 1),
        (∑ θ ∈ bucket j (lvec j), h j θ x' ^ (2 / q)) ^ (q / 2)) ^ (1 / (m : ℝ)) ≤
      ENNReal.ofReal (C_shell * (N : ℝ) ^ (ε / 2)) * (∏ j : Fin (m + 1), A j) ^ (1 / (m : ℝ)) := by
    intro lvec
    by_cases htail : ∃ j₀ : Fin (m + 1), ¬((lvec j₀ : ℕ) < L)
    · obtain ⟨j₀, hj₀⟩ := htail
      have hbj₀ : ∀ θ ∈ bucket j₀ (lvec j₀),
          a j₀ θ ≤ ENNReal.ofReal (M j₀ * (2 : ℝ) ^ (-(L : ℝ))) := fun θ hθ ↦ by
        simp only [bucket, hj₀, ↓reduceDIte, Finset.mem_filter] at hθ
        rw [← ENNReal.ofReal_toReal (ha_ne_top j₀ θ hθ.1)]
        exact ENNReal.ofReal_le_ofReal hθ.2
      have hcard_j₀ : ((bucket j₀ (lvec j₀)).card : ℝ) ≤ (N : ℝ) ^ m := by
        have hle : (bucket j₀ (lvec j₀)).card ≤ Fintype.card (ParabGridIdx m N) :=
          Finset.card_le_univ _
        simpa [Fintype.card_fun, Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr hle
      have hpt_j₀ : ∀ x', (∑ θ ∈ bucket j₀ (lvec j₀), h j₀ θ x' ^ (2 / q)) ^ (q / 2) ≤
          ENNReal.ofReal ((N : ℝ) ^ ((m : ℝ) * (q / 2)) * (2 : ℝ) ^ (-(L : ℝ))) * A j₀ := by
        intro x'
        have hsum_le : ∑ θ ∈ bucket j₀ (lvec j₀), h j₀ θ x' ^ (2 / q) ≤
            ENNReal.ofReal ((N : ℝ) ^ m) *
              (ENNReal.ofReal ((2 : ℝ) ^ (-(L : ℝ))) * A j₀) ^ (2 / q) := by
          calc ∑ θ ∈ bucket j₀ (lvec j₀), h j₀ θ x' ^ (2 / q)
              ≤ ∑ _θ ∈ bucket j₀ (lvec j₀),
                  (ENNReal.ofReal (M j₀ * (2 : ℝ) ^ (-(L : ℝ)))) ^ (2 / q) :=
                Finset.sum_le_sum fun θ hθ ↦
                  ENNReal.rpow_le_rpow ((hh_le_a j₀ θ x').trans (hbj₀ θ hθ)) (by positivity)
            _ = ((bucket j₀ (lvec j₀)).card : ℝ≥0∞) *
                  (ENNReal.ofReal (M j₀ * (2 : ℝ) ^ (-(L : ℝ)))) ^ (2 / q) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ENNReal.ofReal ((N : ℝ) ^ m) *
                  (ENNReal.ofReal ((2 : ℝ) ^ (-(L : ℝ))) * A j₀) ^ (2 / q) := by
                refine mul_le_mul'
                  (by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hcard_j₀)
                  (ENNReal.rpow_le_rpow ?_ (by positivity))
                rw [mul_comm (M j₀), ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
                exact mul_le_mul_right (hM_le_A j₀) _
        refine (ENNReal.rpow_le_rpow hsum_le (by positivity)).trans_eq ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          show 2 / q * (q / 2) = 1 by field_simp [hq0.ne'], ENNReal.rpow_one, ← mul_assoc,
          ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hN_pos.le _) (by positivity),
          ← Real.rpow_natCast (N : ℝ) m, ← Real.rpow_mul hN_pos.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hN_pos.le _)]
      have hpt_other : ∀ j x', (∑ θ ∈ bucket j (lvec j), h j θ x' ^ (2 / q)) ^ (q / 2) ≤ A j :=
        fun j x' ↦ ENNReal.rpow_le_rpow
          ((Finset.sum_le_sum fun θ _ ↦ ENNReal.rpow_le_rpow (hh_le_a j θ x') (by positivity)).trans
            (Finset.sum_le_sum_of_subset (by
              intro θ hθ; dsimp only [bucket] at hθ
              split_ifs at hθ <;> exact (Finset.mem_filter.mp hθ).1))) (by positivity)
      have hpt_all : ∀ x', (∏ j : Fin (m + 1),
            (∑ θ ∈ bucket j (lvec j), h j θ x' ^ (2 / q)) ^ (q / 2)) ^ (1 / (m : ℝ)) ≤
          ENNReal.ofReal (((N : ℝ) ^ ((m : ℝ) * (q / 2)) * (2 : ℝ) ^ (-(L : ℝ))) ^ (1 / (m : ℝ))) *
            (∏ j : Fin (m + 1), A j) ^ (1 / (m : ℝ)) := fun x' ↦ by
        have hprod_le : ∏ j : Fin (m + 1),
              (∑ θ ∈ bucket j (lvec j), h j θ x' ^ (2 / q)) ^ (q / 2) ≤
            ENNReal.ofReal ((N : ℝ) ^ ((m : ℝ) * (q / 2)) * (2 : ℝ) ^ (-(L : ℝ))) *
              ∏ j : Fin (m + 1), A j := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
            ← Finset.mul_prod_erase Finset.univ A (Finset.mem_univ j₀), ← mul_assoc]
          exact mul_le_mul' (hpt_j₀ x')
            (Finset.prod_le_prod fun j _ ↦ hpt_other j x')
        have hpow := ENNReal.rpow_le_rpow hprod_le (one_div_nonneg.mpr hm_pos.le)
        rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hm_pos.le),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hm_pos.le)] at hpow
      have htail_le1 : (N : ℝ) ^ (m + 1) *
          ((N : ℝ) ^ ((m : ℝ) * (q / 2)) * (2 : ℝ) ^ (-(L : ℝ))) ^ (1 / (m : ℝ)) ≤ 1 := by
        rw [Real.mul_rpow (Real.rpow_nonneg hN_pos.le _) (Real.rpow_nonneg zero_le_two _),
          ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_natCast (N : ℝ) (m + 1), ← mul_assoc, ← Real.rpow_add hN_pos]
        have hexp_N : ((m + 1 : ℕ) : ℝ) + (m : ℝ) * (q / 2) * (1 / (m : ℝ)) ≤
            ((m + 4 : ℕ) : ℝ) := by
          have : (m : ℝ) * (q / 2) * (1 / (m : ℝ)) = q / 2 := by field_simp [hm_pos.ne']
          rw [this]; push_cast; linarith
        have hN_pow : (N : ℝ) ^ (((m + 1 : ℕ) : ℝ) + (m : ℝ) * (q / 2) * (1 / (m : ℝ))) ≤
            (2 : ℝ) ^ ((L : ℝ) * (1 / (m : ℝ))) := by
          have hlt2 : (N : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 N + 1) := by
            exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two N).le
          calc (N : ℝ) ^ (((m + 1 : ℕ) : ℝ) + (m : ℝ) * (q / 2) * (1 / (m : ℝ)))
              ≤ (N : ℝ) ^ ((m + 4 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hexp_N
            _ = (N : ℝ) ^ (m + 4) := Real.rpow_natCast _ _
            _ ≤ ((2 : ℝ) ^ (Nat.log 2 N + 1)) ^ (m + 4) := pow_le_pow_left₀ hN_pos.le hlt2 _
            _ = (2 : ℝ) ^ ((L : ℝ) * (1 / (m : ℝ))) := by
                rw [← pow_mul, ← Real.rpow_natCast]
                congr 1; dsimp only [L]; push_cast; field_simp [hm_pos.ne']
        have hneg : (2 : ℝ) ^ (-(L : ℝ) * (1 / (m : ℝ))) =
            ((2 : ℝ) ^ ((L : ℝ) * (1 / (m : ℝ))))⁻¹ := by
          rw [neg_mul, Real.rpow_neg zero_le_two]
        rw [hneg]
        exact (mul_le_mul_of_nonneg_right hN_pow (by positivity)).trans_eq
          (mul_inv_cancel₀ (Real.rpow_pos_of_pos zero_lt_two _).ne')
      calc ∫⁻ x' in Box, (∏ j : Fin (m + 1),
              (∑ θ ∈ bucket j (lvec j), h j θ x' ^ (2 / q)) ^ (q / 2)) ^ (1 / (m : ℝ))
          ≤ ∫⁻ _x' in Box, ENNReal.ofReal
              (((N : ℝ) ^ ((m : ℝ) * (q / 2)) * (2 : ℝ) ^ (-(L : ℝ))) ^ (1 / (m : ℝ))) *
              (∏ j : Fin (m + 1), A j) ^ (1 / (m : ℝ)) :=
            setLIntegral_mono' hBox_meas fun x' _ ↦ hpt_all x'
        _ = ENNReal.ofReal ((N : ℝ) ^ (m + 1) *
              ((N : ℝ) ^ ((m : ℝ) * (q / 2)) * (2 : ℝ) ^ (-(L : ℝ))) ^ (1 / (m : ℝ))) *
              (∏ j : Fin (m + 1), A j) ^ (1 / (m : ℝ)) := by
            rw [setLIntegral_const, hvol_Box, mul_comm _ (ENNReal.ofReal ((N : ℝ) ^ (m + 1))),
              ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hN_pos.le _)]
        _ ≤ ENNReal.ofReal (C_shell * (N : ℝ) ^ (ε / 2)) *
              (∏ j : Fin (m + 1), A j) ^ (1 / (m : ℝ)) := by
            refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (htail_le1.trans ?_)) _
            have h1 : (1 : ℝ) ≤ C_shell := le_max_left _ _
            have h2 : (1 : ℝ) ≤ (N : ℝ) ^ (ε / 2) := Real.one_le_rpow hN1 (by positivity)
            nlinarith
    · push Not at htail
      have hcard_pt : ∀ x', (∏ j : Fin (m + 1),
            (∑ θ ∈ bucket j (lvec j), h j θ x' ^ (2 / q)) ^ (q / 2)) ^ (1 / (m : ℝ)) ≤
          (∏ j : Fin (m + 1), ((bucket j (lvec j)).card : ℝ≥0∞) ^ (q / 2 - 1)) ^ (1 / (m : ℝ)) *
            (∏ j : Fin (m + 1), ∑ θ ∈ bucket j (lvec j), h j θ x') ^ (1 / (m : ℝ)) := fun x' ↦ by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hm_pos.le),
          ← Finset.prod_mul_distrib]
        refine ENNReal.rpow_le_rpow
          (Finset.prod_le_prod fun j _ ↦ ?_) (one_div_nonneg.mpr hm_pos.le)
        have hstep := ENNReal.rpow_sum_le_const_mul_sum_rpow (bucket j (lvec j))
          (fun θ ↦ h j θ x' ^ (2 / q)) (by linarith : (1 : ℝ) ≤ q / 2)
        refine hstep.trans_eq ?_
        congr 1; refine Finset.sum_congr rfl fun θ _ ↦ ?_
        rw [← ENNReal.rpow_mul, show 2 / q * (q / 2) = 1 by field_simp [hq0.ne'], ENNReal.rpow_one]
      let idx := fun j : Fin (m + 1) ↦ (bucket j (lvec j)).sigma fun _ ↦ tubeIndexGrid m N
      have hK_app := hK hN1 0 idx (fun j t ↦ W j t.1 t.2)
        (fun j t ↦ parabGridCenter m N t.1) (fun _ t ↦ tubeUnitPoint t.2)
        (fun j t _ i ↦ abs_parabGridCenter_le_one hN t.1 i)
        (fun t ht ↦ htrans (fun j ↦ (t j).1) (fun j ↦ by
          have hm1 := (Finset.mem_sigma.mp (ht j)).1
          simp only [bucket, htail j, ↓reduceDIte, Finset.mem_filter] at hm1
          exact hm1.1))
      have hbox_eq : {x : EuclideanSpace ℝ (Fin (m + 1)) |
          ∀ i, (0 : EuclideanSpace ℝ (Fin (m + 1))) i ≤ x i ∧
            x i < (0 : EuclideanSpace ℝ (Fin (m + 1))) i + (N : ℝ)} = Box := by
        ext x; simp [Box]
      rw [hbox_eq] at hK_app
      have hK_simp : ∫⁻ x' in Box,
          (∏ j : Fin (m + 1), ∑ θ ∈ bucket j (lvec j), h j θ x') ^ (1 / (m : ℝ)) ≤
          ENNReal.ofReal (C_K * (N : ℝ) ^ (ε / 2)) *
            (∏ j : Fin (m + 1), ∑ θ ∈ bucket j (lvec j), a j θ) ^ (1 / (m : ℝ)) := by
        simpa only [h, a, idx, Finset.sum_sigma] using hK_app
      have hshell_j : ∀ j, ((bucket j (lvec j)).card : ℝ≥0∞) ^ (q / 2 - 1) *
          ∑ θ ∈ bucket j (lvec j), a j θ ≤ (2 : ℝ≥0∞) * A j := fun j ↦ by
        let D : ℝ := M j * (2 : ℝ) ^ (-(((lvec j : ℕ) : ℝ) + 1))
        have hD_pos : 0 < D := mul_pos (hM_pos j) (Real.rpow_pos_of_pos zero_lt_two _)
        have h2D : 2 * D = M j * (2 : ℝ) ^ (-((lvec j : ℕ) : ℝ)) := by
          dsimp only [D]
          rw [show -(((lvec j : ℕ) : ℝ) + 1) = -((lvec j : ℕ) : ℝ) + (-1 : ℝ) by ring,
            Real.rpow_add zero_lt_two, Real.rpow_neg_one]; ring
        have hsum_hi : ∑ θ ∈ bucket j (lvec j), a j θ ≤
            ((bucket j (lvec j)).card : ℝ≥0∞) * ((2 : ℝ≥0∞) * ENNReal.ofReal D) := by
          calc ∑ θ ∈ bucket j (lvec j), a j θ
              ≤ ∑ _θ ∈ bucket j (lvec j), ENNReal.ofReal (2 * D) :=
                Finset.sum_le_sum fun θ hθ ↦ by
                  simp only [bucket, htail j, ↓reduceDIte, Finset.mem_filter] at hθ
                  rw [← ENNReal.ofReal_toReal (ha_ne_top j θ hθ.1), h2D]
                  exact ENNReal.ofReal_le_ofReal hθ.2.2
            _ = ((bucket j (lvec j)).card : ℝ≥0∞) * ((2 : ℝ≥0∞) * ENNReal.ofReal D) := by
                rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul zero_le_two,
                  ENNReal.ofReal_ofNat]
        have hsum_lo : ((bucket j (lvec j)).card : ℝ≥0∞) ^ (q / 2) * ENNReal.ofReal D ≤ A j := by
          have hlo1 : ((bucket j (lvec j)).card : ℝ≥0∞) * ENNReal.ofReal D ^ (2 / q) ≤
              ∑ θ ∈ S j, a j θ ^ (2 / q) := by
            calc ((bucket j (lvec j)).card : ℝ≥0∞) * ENNReal.ofReal D ^ (2 / q)
                = ∑ _θ ∈ bucket j (lvec j), ENNReal.ofReal D ^ (2 / q) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ θ ∈ bucket j (lvec j), a j θ ^ (2 / q) :=
                  Finset.sum_le_sum fun θ hθ ↦ by
                    simp only [bucket, htail j, ↓reduceDIte, Finset.mem_filter] at hθ
                    refine ENNReal.rpow_le_rpow ?_ (by positivity)
                    rw [← ENNReal.ofReal_toReal (ha_ne_top j θ hθ.1)]
                    exact ENNReal.ofReal_le_ofReal hθ.2.1.le
              _ ≤ ∑ θ ∈ S j, a j θ ^ (2 / q) :=
                  Finset.sum_le_sum_of_subset fun θ hθ ↦ by
                    simp only [bucket, htail j, ↓reduceDIte, Finset.mem_filter] at hθ; exact hθ.1
          have hpow := ENNReal.rpow_le_rpow hlo1 (by positivity : (0 : ℝ) ≤ q / 2)
          rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            show 2 / q * (q / 2) = 1 by field_simp [hq0.ne'], ENNReal.rpow_one] at hpow
        calc ((bucket j (lvec j)).card : ℝ≥0∞) ^ (q / 2 - 1) * ∑ θ ∈ bucket j (lvec j), a j θ
            ≤ ((bucket j (lvec j)).card : ℝ≥0∞) ^ (q / 2 - 1) *
                (((bucket j (lvec j)).card : ℝ≥0∞) * ((2 : ℝ≥0∞) * ENNReal.ofReal D)) :=
              mul_le_mul_right hsum_hi _
          _ = (2 : ℝ≥0∞) * (((bucket j (lvec j)).card : ℝ≥0∞) ^ (q / 2) * ENNReal.ofReal D) := by
              have hcard_pow : ((bucket j (lvec j)).card : ℝ≥0∞) ^ (q / 2 - 1) *
                  ((bucket j (lvec j)).card : ℝ≥0∞) =
                  ((bucket j (lvec j)).card : ℝ≥0∞) ^ (q / 2) := by
                conv_lhs => rhs; rw [← ENNReal.rpow_one ((bucket j (lvec j)).card : ℝ≥0∞)]
                rw [← ENNReal.rpow_add_of_nonneg (q / 2 - 1) 1 (by linarith) zero_le_one]
                congr 1; ring
              rw [← mul_assoc, hcard_pow]; ring
          _ ≤ (2 : ℝ≥0∞) * A j := mul_le_mul_right hsum_lo _
      calc ∫⁻ x' in Box, (∏ j : Fin (m + 1),
              (∑ θ ∈ bucket j (lvec j), h j θ x' ^ (2 / q)) ^ (q / 2)) ^ (1 / (m : ℝ))
          ≤ ∫⁻ x' in Box, (∏ j : Fin (m + 1),
              ((bucket j (lvec j)).card : ℝ≥0∞) ^ (q / 2 - 1)) ^ (1 / (m : ℝ)) *
              (∏ j : Fin (m + 1), ∑ θ ∈ bucket j (lvec j), h j θ x') ^ (1 / (m : ℝ)) :=
            setLIntegral_mono' hBox_meas fun x' _ ↦ hcard_pt x'
        _ = (∏ j : Fin (m + 1), ((bucket j (lvec j)).card : ℝ≥0∞) ^ (q / 2 - 1)) ^ (1 / (m : ℝ)) *
              ∫⁻ x' in Box,
                (∏ j : Fin (m + 1), ∑ θ ∈ bucket j (lvec j), h j θ x') ^ (1 / (m : ℝ)) := by
            refine lintegral_const_mul _ ((Finset.measurable_prod Finset.univ fun j _ ↦
              Finset.measurable_sum (bucket j (lvec j)) fun θ _ ↦
                measurable_tubeSum (tubeIndexGrid m N) (W j θ) (fun _ ↦ parabGridCenter m N θ)
                  tubeUnitPoint).pow_const _)
        _ ≤ (∏ j : Fin (m + 1), ((bucket j (lvec j)).card : ℝ≥0∞) ^ (q / 2 - 1)) ^ (1 / (m : ℝ)) *
              (ENNReal.ofReal (C_K * (N : ℝ) ^ (ε / 2)) *
                (∏ j : Fin (m + 1), ∑ θ ∈ bucket j (lvec j), a j θ) ^ (1 / (m : ℝ))) :=
            mul_le_mul_right hK_simp _
        _ = ENNReal.ofReal (C_K * (N : ℝ) ^ (ε / 2)) *
              (∏ j : Fin (m + 1), ((bucket j (lvec j)).card : ℝ≥0∞) ^ (q / 2 - 1) *
                ∑ θ ∈ bucket j (lvec j), a j θ) ^ (1 / (m : ℝ)) := by
            rw [mul_left_comm, ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hm_pos.le),
              ← Finset.prod_mul_distrib]
        _ ≤ ENNReal.ofReal (C_K * (N : ℝ) ^ (ε / 2)) *
              (∏ j : Fin (m + 1), ((2 : ℝ≥0∞) * A j)) ^ (1 / (m : ℝ)) :=
            mul_le_mul_right (ENNReal.rpow_le_rpow
              (Finset.prod_le_prod fun j _ ↦ hshell_j j)
              (one_div_nonneg.mpr hm_pos.le)) _
        _ ≤ ENNReal.ofReal (C_shell * (N : ℝ) ^ (ε / 2)) *
              (∏ j : Fin (m + 1), A j) ^ (1 / (m : ℝ)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hm_pos.le), ← mul_assoc]
            refine mul_le_mul_left ?_ _
            rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_two,
              ENNReal.ofReal_rpow_of_nonneg (pow_nonneg zero_le_two _)
                (one_div_nonneg.mpr hm_pos.le),
              ← Real.rpow_natCast (2 : ℝ) (m + 1), ← Real.rpow_mul zero_le_two,
              ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hle : C_K * (2 : ℝ) ^ (((m : ℝ) + 1) / (m : ℝ)) ≤ C_shell := le_max_right _ _
            have hpow_eq : ((m + 1 : ℕ) : ℝ) * (1 / (m : ℝ)) = ((m : ℝ) + 1) / (m : ℝ) := by
              push_cast; ring
            rw [hpow_eq]
            calc C_K * (N : ℝ) ^ (ε / 2) * (2 : ℝ) ^ (((m : ℝ) + 1) / (m : ℝ))
                = C_K * (2 : ℝ) ^ (((m : ℝ) + 1) / (m : ℝ)) * (N : ℝ) ^ (ε / 2) := by ring
              _ ≤ C_shell * (N : ℝ) ^ (ε / 2) :=
                  mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hN_pos.le _)
  have hmeas_lvec : ∀ lvec : Fin (m + 1) → Fin (L + 1),
      Measurable fun x' : EuclideanSpace ℝ (Fin (m + 1)) ↦
        (∏ j : Fin (m + 1),
          (∑ θ ∈ bucket j (lvec j), h j θ x' ^ (2 / q)) ^ (q / 2)) ^ (1 / (m : ℝ)) := fun lvec ↦
    (Finset.measurable_prod Finset.univ fun j _ ↦
      (Finset.measurable_sum (bucket j (lvec j)) fun θ _ ↦
        (measurable_tubeSum (tubeIndexGrid m N) (W j θ) (fun _ ↦ parabGridCenter m N θ)
          tubeUnitPoint).pow_const _).pow_const _).pow_const _
  have hL_le : ((L + 1 : ℕ) : ℝ) ≤ C_log * ((Nat.log 2 N : ℝ) + 1) := by
    dsimp only [L, C_log]; push_cast
    have : (0 : ℝ) ≤ (Nat.log 2 N : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hL_pow : ((L + 1 : ℕ) : ℝ) ^ ((q / 2 - 1) * (((m : ℝ) + 1) / (m : ℝ))) *
      ((L + 1 : ℕ) : ℝ) ^ (m + 1) ≤ K_log * (N : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_natCast ((L + 1 : ℕ) : ℝ) (m + 1),
      ← Real.rpow_add (by positivity : (0 : ℝ) < ((L + 1 : ℕ) : ℝ))]
    have hexp : (q / 2 - 1) * (((m : ℝ) + 1) / (m : ℝ)) + ((m + 1 : ℕ) : ℝ) = B_exp := by
      dsimp only [B_exp]; push_cast; ring
    rw [hexp]
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hL_le hB_pos.le).trans (hlog hN)
  calc ∫⁻ x' in Box, (∏ j : Fin (m + 1),
          (∑ θ ∈ S j, h j θ x' ^ (2 / q)) ^ (q / 2)) ^ (1 / (m : ℝ))
      ≤ ∫⁻ x' in Box, ENNReal.ofReal
          (((L + 1 : ℕ) : ℝ) ^ ((q / 2 - 1) * (((m : ℝ) + 1) / (m : ℝ)))) *
          ∑ lvec : Fin (m + 1) → Fin (L + 1),
            (∏ j : Fin (m + 1),
              (∑ θ ∈ bucket j (lvec j), h j θ x' ^ (2 / q)) ^ (q / 2)) ^ (1 / (m : ℝ)) :=
        setLIntegral_mono' hBox_meas fun x' _ ↦ hpt_decomp x'
    _ = ENNReal.ofReal (((L + 1 : ℕ) : ℝ) ^ ((q / 2 - 1) * (((m : ℝ) + 1) / (m : ℝ)))) *
          ∑ lvec : Fin (m + 1) → Fin (L + 1), ∫⁻ x' in Box,
            (∏ j : Fin (m + 1),
              (∑ θ ∈ bucket j (lvec j), h j θ x' ^ (2 / q)) ^ (q / 2)) ^ (1 / (m : ℝ)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum Finset.univ fun lvec _ ↦ hmeas_lvec lvec]
    _ ≤ ENNReal.ofReal (((L + 1 : ℕ) : ℝ) ^ ((q / 2 - 1) * (((m : ℝ) + 1) / (m : ℝ)))) *
          ∑ _lvec : Fin (m + 1) → Fin (L + 1),
            ENNReal.ofReal (C_shell * (N : ℝ) ^ (ε / 2)) *
              (∏ j : Fin (m + 1), A j) ^ (1 / (m : ℝ)) :=
        mul_le_mul_right (Finset.sum_le_sum fun lvec _ ↦ htuple lvec) _
    _ ≤ ENNReal.ofReal (K_log * C_shell * (N : ℝ) ^ ε) *
          (∏ j : Fin (m + 1), A j) ^ (1 / (m : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast,
          Nat.cast_pow, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        calc ((L + 1 : ℕ) : ℝ) ^ ((q / 2 - 1) * (((m : ℝ) + 1) / (m : ℝ))) *
              ((L + 1 : ℕ) : ℝ) ^ (m + 1) * (C_shell * (N : ℝ) ^ (ε / 2))
            ≤ K_log * (N : ℝ) ^ (ε / 2) * (C_shell * (N : ℝ) ^ (ε / 2)) :=
              mul_le_mul_of_nonneg_right hL_pow (by positivity)
          _ = K_log * C_shell * ((N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2)) := by ring
          _ = K_log * C_shell * (N : ℝ) ^ ε := by
              rw [← Real.rpow_add hN_pos, add_halves]

/-- **Sharp Single-Cube Ball Inflation** on an $N^2$-cube tiled by $N$-subcubes, for all
$2 \le p \le 2(m+2)/m$ with $q = \max(2, pm/(m+1))$. -/
theorem ball_inflation_sharp {m : ℕ} (hm : 1 ≤ m) {p E_out ν ε : ℝ}
    (hp2 : 2 ≤ p) (hp_hi : p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ))
    (hE : 0 ≤ E_out) (hν : 0 < ν) (hε : 0 < ε) :
    let q : ℝ := max 2 (p * (m : ℝ) / ((m : ℝ) + 1))
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 1 ≤ N →
      ∀ (x₀ : EuclideanSpace ℝ (Fin (m + 1)))
        (S : Fin (m + 1) → Finset (ParabGridIdx m N))
        (g : Fin (m + 1) → ParabGridIdx m N → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
        (∀ j, ∀ θ ∈ S j, Function.support
          ((𝓕 (g j θ) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
            EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆ parabGridCap m N 2 θ) →
        (∀ θ : Fin (m + 1) → ParabGridIdx m N, (∀ j, θ j ∈ S j) →
          ν ≤ |(paraboloidNormalMatrix (fun j ↦ parabGridCenter m N (θ j))).det|) →
        ENNReal.ofReal ((N : ℝ) ^ (m + 1)) *
          ∑ b : Fin (m + 1) → Fin N,
            (∏ j : Fin (m + 1),
              (∑ θ ∈ S j,
                (ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) *
                  ∫⁻ y in {y : EuclideanSpace ℝ (Fin (m + 1)) |
                    ∀ i, x₀ i + (b i : ℝ) * (N : ℝ) ≤ y i ∧
                      y i < x₀ i + ((b i : ℝ) + 1) * (N : ℝ)},
                    ‖g j θ y‖ₑ ^ q) ^ (2 / q)) ^ (1 / 2 : ℝ)) ^
              (p / ((m : ℝ) + 1)) ≤
        ENNReal.ofReal (C * (N : ℝ) ^ ε) *
          ENNReal.ofReal (((N : ℝ) ^ 2) ^ (m + 1)) *
            (∏ j : Fin (m + 1),
              (∑ θ ∈ S j,
                (ENNReal.ofReal ((((N : ℝ) ^ 2) ^ (m + 1))⁻¹) *
                  eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal q)
                    (prodWeightMeasure E_out x₀ ((N : ℝ) ^ 2)) ^ q) ^ (2 / q)) ^ (1 / 2 : ℝ)) ^
              (p / ((m : ℝ) + 1)) := by
  intro q
  have hq2 : 2 ≤ q := le_max_left _ _
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨C_pt, C_wt, hC_pt_pos, hC_wt_pos, htube⟩ :=
    tube_majorant_lq_le (m := m) E_out q 2 hE hq1 (by norm_num)
  have htube_int : ∃ C_tub : ℝ, 0 < C_tub ∧ ∀ {N : ℕ}, 1 ≤ N →
      ∀ (S : Fin (m + 1) → Finset (ParabGridIdx m N))
        (W : Fin (m + 1) → ParabGridIdx m N → (Fin m → ℤ) → ℝ≥0∞),
        (∀ θ : Fin (m + 1) → ParabGridIdx m N, (∀ j, θ j ∈ S j) →
          ν ≤ |(paraboloidNormalMatrix (fun j ↦ parabGridCenter m N (θ j))).det|) →
        ENNReal.ofReal ((N : ℝ) ^ (m + 1)) *
          ∫⁻ x' in {x' : EuclideanSpace ℝ (Fin (m + 1)) | ∀ i, 0 ≤ x' i ∧ x' i < (N : ℝ)},
            (∏ j : Fin (m + 1),
              (∑ θ ∈ S j, (∑ k ∈ tubeIndexGrid m N,
                W j θ k *
                  (paraboloidNormalTube (parabGridCenter m N θ) (tubeUnitPoint k) 1).indicator
                    1 x') ^ (2 / q)) ^ (1 / 2 : ℝ)) ^ (p / ((m : ℝ) + 1)) ≤
        ENNReal.ofReal (C_tub * (N : ℝ) ^ ε) *
          ENNReal.ofReal (((N : ℝ) ^ 2) ^ (m + 1)) *
            (∏ j : Fin (m + 1),
              (∑ θ ∈ S j,
                (ENNReal.ofReal (((N : ℝ) ^ m)⁻¹) *
                  ∑ k ∈ tubeIndexGrid m N, W j θ k) ^ (2 / q)) ^ (1 / 2 : ℝ)) ^
              (p / ((m : ℝ) + 1)) := by
    rcases le_or_gt (p * (m : ℝ) / ((m : ℝ) + 1)) 2 with hmid | hmid
    · have hq_eq : q = 2 := max_eq_left hmid
      obtain ⟨C₁, hC₁_pos, h1⟩ := ball_inflation_tube_case_q_eq_two hm hp2 hmid hν hε
      refine ⟨C₁, hC₁_pos, fun {N} hN S W htrans ↦ ?_⟩
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hmain := h1 hN S W htrans
      have hLHS_eq : ∀ x',
          (∏ j : Fin (m + 1),
            (∑ θ ∈ S j, (∑ k ∈ tubeIndexGrid m N,
              W j θ k * (paraboloidNormalTube (parabGridCenter m N θ) (tubeUnitPoint k) 1).indicator
                1 x') ^ (2 / q)) ^ (1 / 2 : ℝ)) ^ (p / ((m : ℝ) + 1)) =
          (∏ j : Fin (m + 1), ∑ θ ∈ S j, ∑ k ∈ tubeIndexGrid m N,
            W j θ k * (paraboloidNormalTube (parabGridCenter m N θ) (tubeUnitPoint k) 1).indicator
              1 x') ^ (p / (2 * ((m : ℝ) + 1))) := fun x' ↦ by
        rw [hq_eq, div_self two_ne_zero]
        simp_rw [ENNReal.rpow_one]
        rw [← ennreal_rpow_finset_prod _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.rpow_mul]
        congr 1; rw [div_mul_div_comm, one_mul]
      simp_rw [hLHS_eq]
      refine (mul_le_mul_right hmain _).trans_eq ?_
      have hRHS_eq : (∏ j : Fin (m + 1),
            (∑ θ ∈ S j, (ENNReal.ofReal (((N : ℝ) ^ m)⁻¹) *
              ∑ k ∈ tubeIndexGrid m N, W j θ k) ^ (2 / q)) ^ (1 / 2 : ℝ)) ^
              (p / ((m : ℝ) + 1)) =
          ENNReal.ofReal ((N : ℝ) ^ (-((m : ℝ) * (p / 2)))) *
            (∏ j : Fin (m + 1), ∑ θ ∈ S j, ∑ k ∈ tubeIndexGrid m N, W j θ k) ^
              (p / (2 * ((m : ℝ) + 1))) := by
        rw [hq_eq, div_self two_ne_zero]
        simp_rw [ENNReal.rpow_one, ← Finset.mul_sum,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← ennreal_rpow_finset_prod _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 1
        · rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            Real.inv_rpow (pow_nonneg hN_pos.le _), ← Real.rpow_natCast,
            ← Real.rpow_mul hN_pos.le, ← Real.rpow_neg hN_pos.le]
          congr 3
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          have hex : 1 / 2 * ((m + 1 : ℕ) : ℝ) * (p / ((m : ℝ) + 1)) = p / 2 := by
            push_cast
            calc 1 / 2 * ((m : ℝ) + 1) * (p / ((m : ℝ) + 1))
                = 1 / 2 * (p / ((m : ℝ) + 1) * ((m : ℝ) + 1)) := by ring
              _ = 1 / 2 * p := by rw [div_mul_cancel₀ p hm1]
              _ = p / 2 := by ring
          rw [← mul_assoc (1 / 2 : ℝ), hex]
        · congr 1; rw [div_mul_div_comm, one_mul]
      rw [hRHS_eq]
      simp only [← mul_assoc]
      congr 1
      rw [mul_comm (ENNReal.ofReal ((N : ℝ) ^ (m + 1))),
        mul_assoc (ENNReal.ofReal (C₁ * (N : ℝ) ^ ε)),
        mul_assoc (ENNReal.ofReal (C₁ * (N : ℝ) ^ ε))]
      congr 1
      rw [← ENNReal.ofReal_mul (pow_nonneg hN_pos.le _),
        ← ENNReal.ofReal_mul (pow_nonneg (pow_nonneg hN_pos.le 2) _)]
      congr 1
      rw [← pow_mul, ← Real.rpow_natCast (N : ℝ) (m + 1),
        ← Real.rpow_natCast (N : ℝ) (2 * (m + 1)),
        ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
      congr 1; push_cast
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm1]
      ring
    · have hq_eq : q = p * (m : ℝ) / ((m : ℝ) + 1) := max_eq_right hmid.le
      obtain ⟨C₂, hC₂_pos, h2⟩ := ball_inflation_tube_case_q_gt_two hm hmid hp_hi hν hε
      refine ⟨C₂, hC₂_pos, fun {N} hN S W htrans ↦ ?_⟩
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hmain := h2 hN S W htrans
      have hexp_pq : p / ((m : ℝ) + 1) = q * (1 / (m : ℝ)) := by
        rw [hq_eq]; field_simp [hm_pos.ne']
      have hconv : ∀ (F : Fin (m + 1) → ℝ≥0∞),
          (∏ j : Fin (m + 1), F j ^ (1 / 2 : ℝ)) ^ (p / ((m : ℝ) + 1)) =
            (∏ j : Fin (m + 1), F j ^ (q / 2)) ^ (1 / (m : ℝ)) := fun F ↦ by
        rw [← ennreal_rpow_finset_prod _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ← ennreal_rpow_finset_prod _ _ (by positivity : (0 : ℝ) ≤ q / 2),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hexp_pq]
        congr 1; ring
      simp_rw [hconv]
      have hmain' : ∫⁻ x' in {x' : EuclideanSpace ℝ (Fin (m + 1)) | ∀ i, 0 ≤ x' i ∧ x' i < (N : ℝ)},
          (∏ j : Fin (m + 1), (∑ θ ∈ S j, (∑ k ∈ tubeIndexGrid m N,
            W j θ k * (paraboloidNormalTube (parabGridCenter m N θ) (tubeUnitPoint k) 1).indicator
              1 x') ^ (2 / q)) ^ (q / 2)) ^ (1 / (m : ℝ)) ≤
          ENNReal.ofReal (C₂ * (N : ℝ) ^ ε) *
            (∏ j : Fin (m + 1),
              (∑ θ ∈ S j, (∑ k ∈ tubeIndexGrid m N, W j θ k) ^ (2 / q)) ^ (q / 2)) ^
                (1 / (m : ℝ)) := by
        simpa only [hq_eq] using hmain
      refine (mul_le_mul_right hmain' _).trans_eq ?_
      have hpull : (∏ j : Fin (m + 1),
            (∑ θ ∈ S j, (ENNReal.ofReal (((N : ℝ) ^ m)⁻¹) *
              ∑ k ∈ tubeIndexGrid m N, W j θ k) ^ (2 / q)) ^ (q / 2)) ^ (1 / (m : ℝ)) =
          ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) *
            (∏ j : Fin (m + 1),
              (∑ θ ∈ S j, (∑ k ∈ tubeIndexGrid m N, W j θ k) ^ (2 / q)) ^ (q / 2)) ^
                (1 / (m : ℝ)) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 / q),
          ← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ q / 2),
          ← ENNReal.rpow_mul, show 2 / q * (q / 2) = 1 by field_simp [hq0.ne'], ENNReal.rpow_one,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hm_pos.le)]
        congr 1
        rw [← ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hm_pos.le),
          inv_pow, ← pow_mul, Real.inv_rpow (pow_nonneg hN_pos.le _),
          ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
        congr 2
        rw [show ((m * (m + 1) : ℕ) : ℝ) * (1 / (m : ℝ)) = ((m + 1 : ℕ) : ℝ) by
          push_cast; rw [mul_right_comm, mul_one_div_cancel hm_pos.ne', one_mul], Real.rpow_natCast]
      rw [hpull]
      simp only [← mul_assoc]
      congr 1
      rw [mul_comm (ENNReal.ofReal ((N : ℝ) ^ (m + 1))),
        mul_assoc (ENNReal.ofReal (C₂ * (N : ℝ) ^ ε)),
        ← ENNReal.ofReal_mul (pow_nonneg (pow_nonneg hN_pos.le 2) _)]
      congr 2
      have hinv : ((N : ℝ) ^ 2) ^ (m + 1) * ((N : ℝ) ^ (m + 1))⁻¹ = (N : ℝ) ^ (m + 1) := by
        rw [← pow_mul, show 2 * (m + 1) = (m + 1) + (m + 1) by omega, pow_add,
          mul_inv_cancel_right₀ (pow_pos hN_pos _).ne']
      exact hinv.symm
  obtain ⟨C_tub, hC_tub_pos, htub⟩ := htube_int
  refine ⟨C_pt ^ (p / q) * C_tub * C_wt ^ (p / q), by positivity,
    fun {N} hN x₀ S g hsupp htrans ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hexW : ∀ j : Fin (m + 1), ∀ θ : ParabGridIdx m N,
      ∃ W : (Fin m → ℤ) → ℝ≥0∞,
        (θ ∈ S j →
          (∀ b : Fin (m + 1) → Fin N, ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
            (∀ i : Fin (m + 1), x₀ i + (b i : ℝ) * (N : ℝ) ≤ x i ∧
              x i < x₀ i + ((b i : ℝ) + 1) * (N : ℝ)) →
            ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) *
              (∫⁻ y in {y : EuclideanSpace ℝ (Fin (m + 1)) |
                  ∀ i, x₀ i + (b i : ℝ) * (N : ℝ) ≤ y i ∧
                    y i < x₀ i + ((b i : ℝ) + 1) * (N : ℝ)}, ‖g j θ y‖ₑ ^ q) ≤
              ENNReal.ofReal C_pt * ∑ k ∈ tubeIndexGrid m N, W k *
                (paraboloidNormalTube (parabGridCenter m N θ) (tubeUnitPoint k) 1).indicator
                  1 ((N : ℝ)⁻¹ • (x - x₀))) ∧
          ∑ k ∈ tubeIndexGrid m N, W k ≤
            ENNReal.ofReal (C_wt * ((N : ℝ) ^ (m + 2))⁻¹) *
              eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal q)
                (prodWeightMeasure E_out x₀ ((N : ℝ) ^ 2)) ^ q) := by
    intro j θ
    by_cases hθ : θ ∈ S j
    · obtain ⟨W, hW1, hW2⟩ := htube hN x₀ θ (g j θ) (hsupp j θ hθ)
      exact ⟨W, fun _ ↦ ⟨hW1, hW2⟩⟩
    · exact ⟨fun _ ↦ 0, fun h ↦ (hθ h).elim⟩
  choose W hW using hexW
  let U : (Fin (m + 1) → Fin N) → Set (EuclideanSpace ℝ (Fin (m + 1))) := fun b ↦
    {x' | ∀ i, (b i : ℝ) ≤ x' i ∧ x' i < (b i : ℝ) + 1}
  let Box : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x' | ∀ i, 0 ≤ x' i ∧ x' i < (N : ℝ)}
  have hU_meas : ∀ b, MeasurableSet (U b) := fun b ↦
    measurableSet_euclidIco (fun i ↦ (b i : ℝ)) (fun i ↦ (b i : ℝ) + 1)
  have hU_vol : ∀ b, volume (U b) = 1 := fun b ↦ by
    simpa [U] using volume_euclidIco (fun i ↦ (b i : ℝ)) zero_le_one
  have hU_disj : Pairwise (fun b₁ b₂ : Fin (m + 1) → Fin N ↦ Disjoint (U b₁) (U b₂)) := by
    intro b₁ b₂ hne; rw [Set.disjoint_left]; intro x' h1 h2
    apply hne; funext i; apply Fin.ext
    have hlt1 : (b₁ i : ℕ) < (b₂ i : ℕ) + 1 := by exact_mod_cast (h1 i).1.trans_lt (h2 i).2
    have hlt2 : (b₂ i : ℕ) < (b₁ i : ℕ) + 1 := by exact_mod_cast (h2 i).1.trans_lt (h1 i).2
    omega
  have hU_union : (⋃ b : Fin (m + 1) → Fin N, U b) = Box := by
    ext x'; simp only [Set.mem_iUnion, U, Box, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨b, hb⟩ i
      have hbi : ((b i : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (b i).isLt
      exact ⟨(Nat.cast_nonneg _).trans (hb i).1, (hb i).2.trans_le hbi⟩
    · intro hx
      refine ⟨fun i ↦ ⟨⌊x' i⌋₊, (Nat.floor_lt (hx i).1).mpr (hx i).2⟩, fun i ↦ ?_⟩
      exact ⟨Nat.floor_le (hx i).1, Nat.lt_floor_add_one (x' i)⟩
  let tubeFn : EuclideanSpace ℝ (Fin (m + 1)) → ℝ≥0∞ := fun x' ↦
    (∏ j : Fin (m + 1),
      (∑ θ ∈ S j, (∑ k ∈ tubeIndexGrid m N, W j θ k *
        (paraboloidNormalTube (parabGridCenter m N θ) (tubeUnitPoint k) 1).indicator
          1 x') ^ (2 / q)) ^ (1 / 2 : ℝ)) ^ (p / ((m : ℝ) + 1))
  have hstep_b : ∀ b : Fin (m + 1) → Fin N,
      (∏ j : Fin (m + 1),
        (∑ θ ∈ S j,
          (ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) *
            ∫⁻ y in {y : EuclideanSpace ℝ (Fin (m + 1)) |
              ∀ i, x₀ i + (b i : ℝ) * (N : ℝ) ≤ y i ∧
                y i < x₀ i + ((b i : ℝ) + 1) * (N : ℝ)},
              ‖g j θ y‖ₑ ^ q) ^ (2 / q)) ^ (1 / 2 : ℝ)) ^ (p / ((m : ℝ) + 1)) ≤
      ENNReal.ofReal (C_pt ^ (p / q)) * ∫⁻ x' in U b, tubeFn x' := by
    intro b
    have hpt_Ub : ∀ x' ∈ U b,
        (∏ j : Fin (m + 1),
          (∑ θ ∈ S j,
            (ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) *
              ∫⁻ y in {y : EuclideanSpace ℝ (Fin (m + 1)) |
                ∀ i, x₀ i + (b i : ℝ) * (N : ℝ) ≤ y i ∧
                  y i < x₀ i + ((b i : ℝ) + 1) * (N : ℝ)},
                ‖g j θ y‖ₑ ^ q) ^ (2 / q)) ^ (1 / 2 : ℝ)) ^ (p / ((m : ℝ) + 1)) ≤
        ENNReal.ofReal (C_pt ^ (p / q)) * tubeFn x' := by
      intro x' hx'
      let x : EuclideanSpace ℝ (Fin (m + 1)) := x₀ + (N : ℝ) • x'
      have hx_in : ∀ i : Fin (m + 1),
          x₀ i + (b i : ℝ) * (N : ℝ) ≤ x i ∧ x i < x₀ i + ((b i : ℝ) + 1) * (N : ℝ) := fun i ↦ by
        simp only [x, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact ⟨by nlinarith [(hx' i).1], by nlinarith [(hx' i).2]⟩
      have hx_resc : (N : ℝ)⁻¹ • (x - x₀) = x' := by
        ext i; simp only [x, WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.smul_apply,
          Pi.sub_apply, Pi.add_apply, smul_eq_mul]
        field_simp [hN_pos.ne']; ring
      have hfac_j : ∀ j,
          (∑ θ ∈ S j, (ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) *
            ∫⁻ y in {y : EuclideanSpace ℝ (Fin (m + 1)) |
              ∀ i, x₀ i + (b i : ℝ) * (N : ℝ) ≤ y i ∧
                y i < x₀ i + ((b i : ℝ) + 1) * (N : ℝ)},
              ‖g j θ y‖ₑ ^ q) ^ (2 / q)) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal C_pt ^ (1 / q) *
            (∑ θ ∈ S j, (∑ k ∈ tubeIndexGrid m N, W j θ k *
              (paraboloidNormalTube (parabGridCenter m N θ) (tubeUnitPoint k) 1).indicator
                1 x') ^ (2 / q)) ^ (1 / 2 : ℝ) := fun j ↦ by
        have hsum_j : ∑ θ ∈ S j, (ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) *
            ∫⁻ y in {y : EuclideanSpace ℝ (Fin (m + 1)) |
              ∀ i, x₀ i + (b i : ℝ) * (N : ℝ) ≤ y i ∧
                y i < x₀ i + ((b i : ℝ) + 1) * (N : ℝ)},
              ‖g j θ y‖ₑ ^ q) ^ (2 / q) ≤
            ENNReal.ofReal C_pt ^ (2 / q) *
              ∑ θ ∈ S j, (∑ k ∈ tubeIndexGrid m N, W j θ k *
                (paraboloidNormalTube (parabGridCenter m N θ) (tubeUnitPoint k) 1).indicator
                  1 x') ^ (2 / q) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun θ hθ ↦ ?_
          rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
          exact ENNReal.rpow_le_rpow
            (by simpa only [hx_resc] using (hW j θ hθ).1 b x hx_in) (by positivity)
        refine (ENNReal.rpow_le_rpow hsum_j (by norm_num)).trans_eq ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
          show 2 / q * (1 / 2 : ℝ) = 1 / q by field_simp [hq0.ne']]
      refine (ENNReal.rpow_le_rpow (Finset.prod_le_prod fun j _ ↦ hfac_j j)
        (by positivity)).trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ENNReal.ofReal_rpow_of_nonneg hC_pt_pos.le (by positivity)]
      congr 2
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      congr 1; push_cast; rw [mul_div_cancel₀ p hm1, one_div_mul_eq_div]
    calc _ = ∫⁻ _x' in U b, (∏ j : Fin (m + 1),
              (∑ θ ∈ S j,
                (ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) *
                  ∫⁻ y in {y : EuclideanSpace ℝ (Fin (m + 1)) |
                    ∀ i, x₀ i + (b i : ℝ) * (N : ℝ) ≤ y i ∧
                      y i < x₀ i + ((b i : ℝ) + 1) * (N : ℝ)},
                    ‖g j θ y‖ₑ ^ q) ^ (2 / q)) ^ (1 / 2 : ℝ)) ^ (p / ((m : ℝ) + 1)) := by
            rw [setLIntegral_const, hU_vol b, mul_one]
      _ ≤ ∫⁻ x' in U b, ENNReal.ofReal (C_pt ^ (p / q)) * tubeFn x' :=
            setLIntegral_mono' (hU_meas b) hpt_Ub
      _ = ENNReal.ofReal (C_pt ^ (p / q)) * ∫⁻ x' in U b, tubeFn x' :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hsum_b : ∑ b : Fin (m + 1) → Fin N,
      (∏ j : Fin (m + 1),
        (∑ θ ∈ S j,
          (ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) *
            ∫⁻ y in {y : EuclideanSpace ℝ (Fin (m + 1)) |
              ∀ i, x₀ i + (b i : ℝ) * (N : ℝ) ≤ y i ∧
                y i < x₀ i + ((b i : ℝ) + 1) * (N : ℝ)},
              ‖g j θ y‖ₑ ^ q) ^ (2 / q)) ^ (1 / 2 : ℝ)) ^ (p / ((m : ℝ) + 1)) ≤
      ENNReal.ofReal (C_pt ^ (p / q)) * ∫⁻ x' in Box, tubeFn x' := by
    calc _ ≤ ∑ b : Fin (m + 1) → Fin N, ENNReal.ofReal (C_pt ^ (p / q)) * ∫⁻ x' in U b, tubeFn x' :=
          Finset.sum_le_sum fun b _ ↦ hstep_b b
      _ = ENNReal.ofReal (C_pt ^ (p / q)) * ∑ b : Fin (m + 1) → Fin N, ∫⁻ x' in U b, tubeFn x' :=
          (Finset.mul_sum _ _ _).symm
      _ = ENNReal.ofReal (C_pt ^ (p / q)) * ∫⁻ x' in Box, tubeFn x' := by
          rw [← hU_union, lintegral_iUnion hU_meas hU_disj, tsum_fintype]
  have hwt_sub : (∏ j : Fin (m + 1),
        (∑ θ ∈ S j, (ENNReal.ofReal (((N : ℝ) ^ m)⁻¹) *
          ∑ k ∈ tubeIndexGrid m N, W j θ k) ^ (2 / q)) ^ (1 / 2 : ℝ)) ^ (p / ((m : ℝ) + 1)) ≤
      ENNReal.ofReal (C_wt ^ (p / q)) *
        (∏ j : Fin (m + 1),
          (∑ θ ∈ S j,
            (ENNReal.ofReal ((((N : ℝ) ^ 2) ^ (m + 1))⁻¹) *
              eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal q)
                (prodWeightMeasure E_out x₀ ((N : ℝ) ^ 2)) ^ q) ^ (2 / q)) ^ (1 / 2 : ℝ)) ^
          (p / ((m : ℝ) + 1)) := by
    have hfac : ∀ j, (∑ θ ∈ S j, (ENNReal.ofReal (((N : ℝ) ^ m)⁻¹) *
          ∑ k ∈ tubeIndexGrid m N, W j θ k) ^ (2 / q)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal C_wt ^ (1 / q) *
          (∑ θ ∈ S j,
            (ENNReal.ofReal ((((N : ℝ) ^ 2) ^ (m + 1))⁻¹) *
              eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal q)
                (prodWeightMeasure E_out x₀ ((N : ℝ) ^ 2)) ^ q) ^ (2 / q)) ^ (1 / 2 : ℝ) := by
      intro j
      have hsum : ∑ θ ∈ S j, (ENNReal.ofReal (((N : ℝ) ^ m)⁻¹) *
            ∑ k ∈ tubeIndexGrid m N, W j θ k) ^ (2 / q) ≤
          ENNReal.ofReal C_wt ^ (2 / q) *
            ∑ θ ∈ S j,
              (ENNReal.ofReal ((((N : ℝ) ^ 2) ^ (m + 1))⁻¹) *
                eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal q)
                  (prodWeightMeasure E_out x₀ ((N : ℝ) ^ 2)) ^ q) ^ (2 / q) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun θ hθ ↦ ?_
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        refine (mul_le_mul_right (hW j θ hθ).2 _).trans_eq ?_
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [← pow_mul, show 2 * (m + 1) = m + (m + 2) by omega, pow_add, mul_inv]; ring
      refine (ENNReal.rpow_le_rpow hsum (by norm_num)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
        show 2 / q * (1 / 2 : ℝ) = 1 / q by field_simp [hq0.ne']]
    refine (ENNReal.rpow_le_rpow
      (Finset.prod_le_prod fun j _ ↦ hfac j) (by positivity)).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ENNReal.ofReal_rpow_of_nonneg hC_wt_pos.le (by positivity)]
    congr 2
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    congr 1; push_cast; rw [mul_div_cancel₀ p hm1, one_div_mul_eq_div]
  calc ENNReal.ofReal ((N : ℝ) ^ (m + 1)) * ∑ b : Fin (m + 1) → Fin N, _
      ≤ ENNReal.ofReal (C_pt ^ (p / q)) *
          (ENNReal.ofReal ((N : ℝ) ^ (m + 1)) * ∫⁻ x' in Box, tubeFn x') := by
        rw [mul_left_comm]; exact mul_le_mul_right hsum_b _
    _ ≤ ENNReal.ofReal (C_pt ^ (p / q)) *
          (ENNReal.ofReal (C_tub * (N : ℝ) ^ ε) * ENNReal.ofReal (((N : ℝ) ^ 2) ^ (m + 1)) *
            (∏ j : Fin (m + 1),
              (∑ θ ∈ S j, (ENNReal.ofReal (((N : ℝ) ^ m)⁻¹) *
                ∑ k ∈ tubeIndexGrid m N, W j θ k) ^ (2 / q)) ^ (1 / 2 : ℝ)) ^
              (p / ((m : ℝ) + 1))) :=
        mul_le_mul_right (htub hN S W htrans) _
    _ ≤ ENNReal.ofReal (C_pt ^ (p / q)) *
          (ENNReal.ofReal (C_tub * (N : ℝ) ^ ε) * ENNReal.ofReal (((N : ℝ) ^ 2) ^ (m + 1)) *
            (ENNReal.ofReal (C_wt ^ (p / q)) * _)) :=
        mul_le_mul_right (mul_le_mul_right hwt_sub _) _
    _ = ENNReal.ofReal (C_pt ^ (p / q) * C_tub * C_wt ^ (p / q) * (N : ℝ) ^ ε) *
          ENNReal.ofReal (((N : ℝ) ^ 2) ^ (m + 1)) * _ := by
        simp only [← mul_assoc]
        congr 1
        rw [mul_right_comm _ (ENNReal.ofReal (((N : ℝ) ^ 2) ^ (m + 1)))]
        congr 1
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end SharpDefBallInfl


end MeasureTheory
