module

public import PaperLib.Probability.TreeHeatKernel.BesselAsymptotics
public import PaperLib.Probability.TreeHeatKernel.Spherical

/-!
# Saddle-Point Estimates and $\ell^p$ Decay Rates for Tree Heat Kernel Profiles

Radial saddle-point analysis for `ProbabilityTheory.treeHeatKernelProfile` on a $(q + 1)$-regular
homogeneous tree ($q \ge 2$), depending only on `Spherical` and `BesselAsymptotics`. Provides the
$\ell^p$ decay rate `heatDecayRate`, Medolla–Setti drift speed `medollaSettiRadius`, asymptotic
vertex profile `vertexXiRate`, and saddle-point phase, concavity, and pointwise tail bounds.

## Main declarations

* `ProbabilityTheory.heatDecayRate` (`heatDecayRate_def`, `heatDecayRate_one`, `heatDecayRate_two`,
  `heatDecayRate_of_two_le`, `heatDecayRate_two_eq_one_sub_realSphericalEigenvalue_zero`,
  `heatDecayRate_bounds`, `heatDecayRate_pos`): $\ell^p$ heat decay exponent $b_p$.
* `ProbabilityTheory.medollaSettiRadius` (`medollaSettiRadius_def`, `medollaSettiRadius_two`,
  `medollaSettiRadius_one`, `medollaSettiRadius_pos`): drift speed
  $R_p = (q^{1/p} - q^{1 - 1/p}) / (q + 1)$.
* `ProbabilityTheory.rpow_one_fourth_ge`, `ProbabilityTheory.rpow_one_fourth_le`,
  `ProbabilityTheory.tendsto_const_mul_exp_neg_comp_atTop`,
  `ProbabilityTheory.summable_ite_of_nonneg`, `ProbabilityTheory.tsum_ite_mono`,
  `ProbabilityTheory.tsum_ite_le_add`, `ProbabilityTheory.tsum_exp_neg_mul_abs_sub_le`,
  `ProbabilityTheory.tsum_exp_neg_mul_sq_sub_le`,
  `ProbabilityTheory.exists_rpow_mul_exp_neg_tail_le`,
  `ProbabilityTheory.treeDiffusivity_rpow_identities`,
  `ProbabilityTheory.treeDiffusivity_large_setup`: power, series, and diffusivity bounds.
* `ProbabilityTheory.vertexXiRate` (`vertexXiRate_def`, `vertexXiRate_nonneg`),
  `ProbabilityTheory.exists_vertexXiRate_bounds`,
  `ProbabilityTheory.exists_profile_upper_and_diag_lower`: global $\xi$-profile comparability and
  diagonal lower bound.
* `ProbabilityTheory.saddlePoint`, `ProbabilityTheory.saddlePhase`, `ProbabilityTheory.saddleCurv`,
  `ProbabilityTheory.saddleTimeExp`, `ProbabilityTheory.saddleGaussPref` (with `_def`, boundary,
  and positivity lemmas), `ProbabilityTheory.saddlePoint_eta_and_sqrt`,
  `ProbabilityTheory.saddlePoint_and_phase_eval`, `ProbabilityTheory.saddlePhase_concavity_bounds`,
  `ProbabilityTheory.qpow_mul_vertexXiRate_rpow`, `ProbabilityTheory.saddle_tail_pointwise_le`:
  saddle-point phase concavity, $p$-th power factorization, and pointwise tail bounds.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology Real BigOperators

namespace ProbabilityTheory

/-! ### $\ell^p$ Heat Decay Rate and Medolla–Setti Drift Radius -/

/-- The $\ell^p$ heat kernel decay rate $b_p$ on a $(q + 1)$-regular tree
(`\label{eq:heatLpnorms}`). -/
def heatDecayRate (q : ℕ) (p : ℝ) : ℝ :=
  if p ≤ 2 then 1 - ((q : ℝ) ^ (1 / p) + (q : ℝ) ^ (1 - 1 / p)) / (q + 1)
  else 1 - 2 * Real.sqrt q / (q + 1)

/-- Definitional unfolding of `ProbabilityTheory.heatDecayRate`. -/
theorem heatDecayRate_def (q : ℕ) (p : ℝ) :
    heatDecayRate q p =
      if p ≤ 2 then 1 - ((q : ℝ) ^ (1 / p) + (q : ℝ) ^ (1 - 1 / p)) / (q + 1)
      else 1 - 2 * Real.sqrt q / (q + 1) := rfl

@[simp, grind =] theorem heatDecayRate_one (q : ℕ) : heatDecayRate q 1 = 0 := by
  rw [heatDecayRate_def, ite_eq_left (by norm_num : (1 : ℝ) ≤ 2),
    div_one, Real.rpow_one, sub_self, Real.rpow_zero, div_self (by positivity), sub_self]

@[simp, grind =] theorem heatDecayRate_two (q : ℕ) :
    heatDecayRate q 2 = 1 - 2 * Real.sqrt q / (q + 1) := by
  rw [heatDecayRate_def, ite_eq_left (le_refl (2 : ℝ)),
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; ring

/-- For every `p ≥ 2`, `heatDecayRate q p` coincides with `heatDecayRate q 2`. -/
theorem heatDecayRate_of_two_le (q : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    heatDecayRate q p = heatDecayRate q 2 := by
  rcases eq_or_lt_of_le hp with rfl | hgt
  · rfl
  · rw [heatDecayRate_def, ite_eq_right (not_le.mpr hgt), heatDecayRate_two]

/-- Identification $b_2 = 1 - \gamma(0)$ (`\label{eq:heatLpnorms}`). -/
theorem heatDecayRate_two_eq_one_sub_realSphericalEigenvalue_zero (q : ℕ) :
    heatDecayRate q 2 = 1 - realSphericalEigenvalue q 0 := by
  rw [heatDecayRate_two, realSphericalEigenvalue_zero]

/-- Nonnegativity $0 \le b_p$ and upper bound $b_p \le 1$ for `1 ≤ q` and `1 ≤ p`. -/
theorem heatDecayRate_bounds {q : ℕ} (hq : 1 ≤ q) {p : ℝ} (hp : 1 ≤ p) :
    0 ≤ heatDecayRate q p ∧ heatDecayRate q p ≤ 1 := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  by_cases hp2 : p ≤ 2
  · rw [heatDecayRate_def, ite_eq_left hp2]
    have ha : 1 ≤ (q : ℝ) ^ (1 / p) := Real.one_le_rpow hq1 (by positivity)
    have hb : 1 ≤ (q : ℝ) ^ (1 - 1 / p) :=
      Real.one_le_rpow hq1 (sub_nonneg.mpr (div_le_one_of_le₀ hp (by positivity)))
    have hab : (q : ℝ) ^ (1 / p) * (q : ℝ) ^ (1 - 1 / p) = q := by
      rw [← Real.rpow_add hq0, add_sub_cancel, Real.rpow_one]
    exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by nlinarith)),
      sub_le_self _ (by positivity)⟩
  · rw [heatDecayRate_of_two_le q (le_of_not_ge hp2), heatDecayRate_two]
    exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (by nlinarith [sq_nonneg (Real.sqrt q - 1), Real.sq_sqrt hq0.le])),
      sub_le_self _ (by positivity)⟩

/-- Strict positivity $0 < b_p$ for `2 ≤ q` and `1 < p`. -/
theorem heatDecayRate_pos {q : ℕ} (hq : 2 ≤ q) {p : ℝ} (hp : 1 < p) :
    0 < heatDecayRate q p := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hq0 : (0 : ℝ) < q := by linarith
  by_cases hp2 : p ≤ 2
  · rw [heatDecayRate_def, ite_eq_left hp2]
    have ha : 1 < (q : ℝ) ^ (1 / p) := Real.one_lt_rpow hq1 (by positivity)
    have hb : 1 < (q : ℝ) ^ (1 - 1 / p) :=
      Real.one_lt_rpow hq1 (sub_pos.mpr ((div_lt_one (by linarith)).mpr hp))
    have hab : (q : ℝ) ^ (1 / p) * (q : ℝ) ^ (1 - 1 / p) = q := by
      rw [← Real.rpow_add hq0, add_sub_cancel, Real.rpow_one]
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith))
  · rw [heatDecayRate_of_two_le q (le_of_not_ge hp2), heatDecayRate_two]
    have hsq : 1 < Real.sqrt q := by rw [Real.lt_sqrt zero_le_one]; linarith
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr
      (by nlinarith [sq_pos_of_pos (sub_pos.mpr hsq), Real.sq_sqrt hq0.le]))

/-- Medolla–Setti drift speed $R_p = (q^{1/p} - q^{1 - 1/p}) / (q + 1)$
(`\label{prop:MedSe_ellp}`). -/
def medollaSettiRadius (q : ℕ) (p : ℝ) : ℝ :=
  ((q : ℝ) ^ (1 / p) - (q : ℝ) ^ (1 - 1 / p)) / (q + 1)

/-- Definitional unfolding of `ProbabilityTheory.medollaSettiRadius`. -/
theorem medollaSettiRadius_def (q : ℕ) (p : ℝ) :
    medollaSettiRadius q p = ((q : ℝ) ^ (1 / p) - (q : ℝ) ^ (1 - 1 / p)) / (q + 1) := rfl

@[simp, grind =] theorem medollaSettiRadius_two (q : ℕ) : medollaSettiRadius q 2 = 0 := by
  rw [medollaSettiRadius_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_self, zero_div]

@[simp, grind =] theorem medollaSettiRadius_one (q : ℕ) :
    medollaSettiRadius q 1 = ((q : ℝ) - 1) / (q + 1) := by
  rw [medollaSettiRadius_def, div_one, Real.rpow_one, sub_self, Real.rpow_zero]

/-- Strict positivity $0 < R_p$ for `2 ≤ q` and `1 ≤ p < 2`. -/
theorem medollaSettiRadius_pos {q : ℕ} (hq : 2 ≤ q) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    0 < medollaSettiRadius q p := by
  rw [medollaSettiRadius_def]
  have hhalf : (1 / 2 : ℝ) < 1 / p := one_div_lt_one_div_of_lt (by linarith) hp2
  exact div_pos (sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt
    (by exact_mod_cast (show 1 < q by omega)) (by linarith))) (by positivity)

/-! ### Elementary Power, Indicator-Series, Exponential Series, and Diffusivity Utilities -/

/-- Fourth-root lower bound: if $0 \le x$ and $x^4 \le y$, then $x \le y^{1/4}$. -/
theorem rpow_one_fourth_ge {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 4 ≤ y) : x ≤ y ^ (1 / 4 : ℝ) :=
  (show x = (x ^ 4) ^ (1 / 4 : ℝ) by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
      show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one]).le.trans
    (Real.rpow_le_rpow (pow_nonneg hx 4) h (by positivity))

/-- Fourth-root upper bound: if $0 \le x$, $0 \le y$, and $x \le y^4$, then $x^{1/4} \le y$. -/
theorem rpow_one_fourth_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ y ^ 4) :
    x ^ (1 / 4 : ℝ) ≤ y :=
  (Real.rpow_le_rpow hx h (by positivity)).trans_eq (by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy,
      show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one])

private lemma mul_exp_neg_two_mul_le {b x : ℝ} (hb : 0 < b) :
    x * Real.exp (-2 * b * x) ≤ (1 / b) * Real.exp (-b * x) := by
  have h1 : x ≤ (1 / b) * Real.exp (b * x) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hb, mul_comm]; linarith [Real.add_one_le_exp (b * x)]
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq
    (by rw [mul_assoc, ← Real.exp_add]; congr 2; linarith)

private lemma sq_mul_exp_neg_two_mul_le {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-2 * b * x) ≤ (2 / b) ^ 2 * Real.exp (-b * x) := by
  have h1 : x ≤ (2 / b) * Real.exp ((b / 2) * x) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb]; linarith [Real.add_one_le_exp ((b / 2) * x)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h1 2) (Real.exp_pos _).le).trans_eq
    (by rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring)

private lemma le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    {a b : ℝ} (hab : a ≤ b) (hpos : ∀ y, a ≤ y → y ≤ b → 0 ≤ f' y) : f a ≤ f b :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun y _ ↦ (hf y).continuousAt.continuousWithinAt)
    (fun y _ ↦ (hf y).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ by rw [interior_Icc] at hy; rw [(hf y).deriv]; exact hpos y hy.1.le hy.2.le)
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

private lemma le_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    {a b : ℝ} (hab : a ≤ b) (hneg : ∀ y, a ≤ y → y ≤ b → f' y ≤ 0) : f b ≤ f a :=
  neg_le_neg_iff.mp (le_of_hasDerivAt_nonneg (fun x ↦ (hf x).neg) hab
    fun y hya hyb ↦ neg_nonneg.mpr (hneg y hya hyb))

/-- Exponential decay $C e^{-\kappa g(t)} \to 0$ as $t \to \infty$ whenever $\kappa > 0$ and
$g(t) \to \infty$. -/
theorem tendsto_const_mul_exp_neg_comp_atTop {C κ : ℝ} (hκ : 0 < κ) {g : ℝ → ℝ}
    (hg : Tendsto g atTop atTop) : Tendsto (fun t ↦ C * Real.exp (-κ * g t)) atTop (𝓝 0) := by
  simpa using (Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ) hg)).const_mul C

/-- Summability of a nonnegative summable series restricted to any predicate `P : ℕ → Prop`. -/
theorem summable_ite_of_nonneg {a : ℕ → ℝ} (ha : Summable a) (h0 : ∀ n, 0 ≤ a n)
    (P : ℕ → Prop) [DecidablePred P] : Summable (fun n : ℕ ↦ if P n then a n else 0) :=
  ha.of_nonneg_of_le (fun n ↦ by by_cases h : P n <;> simp [h, h0 n])
    fun n ↦ by by_cases h : P n <;> simp [h, h0 n]

/-- Monotonicity of restricted nonnegative `tsum`s under pointwise predicate implication. -/
theorem tsum_ite_mono {a : ℕ → ℝ} (ha : Summable a) (h0 : ∀ n, 0 ≤ a n)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (himp : ∀ n, P n → Q n) :
    (∑' n : ℕ, if P n then a n else 0) ≤ ∑' n : ℕ, if Q n then a n else 0 :=
  (summable_ite_of_nonneg ha h0 P).tsum_le_tsum (fun n ↦ by
    by_cases hP : P n
    · rw [ite_eq_left hP, ite_eq_left (himp n hP)]
    · rw [ite_eq_right hP]; by_cases hQ : Q n <;> simp [hQ, h0 n])
    (summable_ite_of_nonneg ha h0 Q)

/-- Union bound for restricted nonnegative `tsum`s when `P n → Q₁ n ∨ Q₂ n`. -/
theorem tsum_ite_le_add {a : ℕ → ℝ} (ha : Summable a) (h0 : ∀ n, 0 ≤ a n)
    (P Q₁ Q₂ : ℕ → Prop) [DecidablePred P] [DecidablePred Q₁] [DecidablePred Q₂]
    (himp : ∀ n, P n → Q₁ n ∨ Q₂ n) : (∑' n : ℕ, if P n then a n else 0) ≤
      (∑' n : ℕ, if Q₁ n then a n else 0) + (∑' n : ℕ, if Q₂ n then a n else 0) := by
  have hs₁ := summable_ite_of_nonneg ha h0 Q₁; have hs₂ := summable_ite_of_nonneg ha h0 Q₂
  refine ((summable_ite_of_nonneg ha h0 P).tsum_le_tsum (fun n ↦ ?_) (hs₁.add hs₂)).trans_eq
    (hs₁.tsum_add hs₂)
  have h1 : 0 ≤ if Q₁ n then a n else 0 := by by_cases h : Q₁ n <;> simp [h, h0 n]
  have h2 : 0 ≤ if Q₂ n then a n else 0 := by by_cases h : Q₂ n <;> simp [h, h0 n]
  by_cases hP : P n
  · rcases himp n hP with hq | hq <;> rw [ite_eq_left hP, ite_eq_left hq] <;> linarith
  · rw [ite_eq_right hP]; linarith

/-- Summability and uniform upper bound for the shifted two-sided exponential series
$\sum_{m=0}^\infty e^{-c |m - \mu|} \le 2 (1 + 1 / c)$ for any $c > 0$ and $\mu \in \mathbb{R}$. -/
theorem tsum_exp_neg_mul_abs_sub_le {c : ℝ} (hc : 0 < c) (μ : ℝ) :
    Summable (fun m : ℕ ↦ Real.exp (-c * |(m : ℝ) - μ|)) ∧
      (∑' m : ℕ, Real.exp (-c * |(m : ℝ) - μ|)) ≤ 2 * (1 + 1 / c) := by
  let μ' : ℝ := max μ 0; let K : ℕ := Nat.floor μ'; let r : ℝ := Real.exp (-c)
  have hr_nn : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let B : ℕ → ℝ := fun m ↦ if m ≤ K then r ^ (K - m) else r ^ (m - (K + 1))
  have hgeom := hasSum_geometric_of_lt_one hr_nn hr_lt
  have hB_hasSum := (hasSum_nat_add_iff (K + 1) (f := B)).mp
    (hgeom.congr_fun fun n ↦ by dsimp [B]; rw [ite_eq_right (by omega), Nat.add_sub_cancel])
  have hfin_le : (∑ m ∈ Finset.range (K + 1), B m) ≤ (1 - r)⁻¹ := by
    rw [show (∑ m ∈ Finset.range (K + 1), B m) = ∑ j ∈ Finset.range (K + 1), r ^ j by
      rw [← Finset.sum_range_reflect]; exact Finset.sum_congr rfl fun m hm ↦ by
        have hm_lt := Finset.mem_range.mp hm; dsimp [B]
        rw [ite_eq_left (by omega), show K - (K - m) = m by omega]]
    exact sum_le_hasSum (Finset.range (K + 1)) (fun j _ ↦ pow_nonneg hr_nn j) hgeom
  have hterm_le : ∀ m : ℕ, Real.exp (-c * |(m : ℝ) - μ|) ≤ B m := fun m ↦ by
    have hK_le : (K : ℝ) ≤ μ' := Nat.floor_le (le_max_right μ 0)
    by_cases hm : m ≤ K
    · dsimp [B]; rw [ite_eq_left hm, ← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
      have habs : ((K - m : ℕ) : ℝ) ≤ |(m : ℝ) - μ| := by
        rw [Nat.cast_sub hm]
        by_cases hμ0 : 0 ≤ μ
        · have hK_μ : (K : ℝ) ≤ μ := hK_le.trans_eq (max_eq_left hμ0)
          have hm_μ : (m : ℝ) ≤ μ := (Nat.cast_le.mpr hm).trans hK_μ
          rw [abs_of_nonpos (by linarith)]; linarith
        · have hK0 : K = 0 := by
            dsimp [K, μ']; rw [max_eq_right (le_of_not_ge hμ0), Nat.floor_zero]
          have hm0 : m = 0 := by omega
          rw [hK0, hm0]; simp [abs_of_nonneg (by linarith : 0 ≤ -μ), le_of_not_ge hμ0]
      nlinarith
    · dsimp [B]; rw [ite_eq_right hm, ← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
      have hm_ge : K + 1 ≤ m := by omega
      have hμ_le : μ ≤ μ' := le_max_left μ 0
      have hμ'_lt : μ' < (K : ℝ) + 1 := Nat.lt_floor_add_one μ'
      have hm_cast : (K : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_ge
      have habs : ((m - (K + 1) : ℕ) : ℝ) ≤ |(m : ℝ) - μ| := by
        rw [Nat.cast_sub hm_ge, Nat.cast_add, Nat.cast_one, abs_of_pos (by linarith)]; linarith
      nlinarith
  have hsum : Summable (fun m : ℕ ↦ Real.exp (-c * |(m : ℝ) - μ|)) :=
    hB_hasSum.summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hterm_le
  have hinv_le : (1 - r)⁻¹ ≤ 1 + 1 / c := by
    rw [inv_eq_one_div, div_le_iff₀ (sub_pos.mpr hr_lt)]
    have hp : (c + 1) * r ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Real.add_one_le_exp c) hr_nn).trans_eq
        (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
    have hcr : (1 + 1 / c) * c = c + 1 := by rw [add_mul, one_mul, div_mul_cancel₀ _ hc.ne']
    nlinarith
  refine ⟨hsum, (hsum.tsum_le_tsum hterm_le hB_hasSum.summable).trans ?_⟩
  rw [hB_hasSum.tsum_eq]; linarith

/-- Summability and uniform upper bound for the shifted discrete Gaussian series
$\sum_{m=0}^\infty e^{-a (m - \mu)^2 / u} \le 2 e (1 + \sqrt{u / a})$ for $a, u > 0$ and
$\mu \in \mathbb{R}$. -/
theorem tsum_exp_neg_mul_sq_sub_le {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (μ : ℝ) :
    Summable (fun m : ℕ ↦ Real.exp (-a * ((m : ℝ) - μ) ^ 2 / u)) ∧
      (∑' m : ℕ, Real.exp (-a * ((m : ℝ) - μ) ^ 2 / u)) ≤
        2 * Real.exp 1 * (1 + Real.sqrt (u / a)) := by
  let c : ℝ := Real.sqrt (a / u); have hc : 0 < c := Real.sqrt_pos.mpr (div_pos ha hu)
  obtain ⟨hsum_lap, hbd_lap⟩ := tsum_exp_neg_mul_abs_sub_le hc μ
  have hpt : ∀ m : ℕ, Real.exp (-a * ((m : ℝ) - μ) ^ 2 / u) ≤
      Real.exp 1 * Real.exp (-c * |(m : ℝ) - μ|) := fun m ↦ by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    rw [show -a * ((m : ℝ) - μ) ^ 2 / u = -(c * |(m : ℝ) - μ|) ^ 2 by
      rw [mul_pow, sq_abs, Real.sq_sqrt (div_pos ha hu).le]; ring]
    nlinarith [sq_nonneg (c * |(m : ℝ) - μ| - 1 / 2)]
  have hsum : Summable (fun m : ℕ ↦ Real.exp (-a * ((m : ℝ) - μ) ^ 2 / u)) :=
    (hsum_lap.mul_left (Real.exp 1)).of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hpt
  have hinv_c : 1 / c = Real.sqrt (u / a) := by dsimp [c]; rw [one_div, ← Real.sqrt_inv, inv_div]
  refine ⟨hsum, ((hsum.tsum_le_tsum hpt (hsum_lap.mul_left (Real.exp 1))).trans_eq
    tsum_mul_left).trans ?_⟩
  rw [← hinv_c]; nlinarith [Real.exp_pos 1]

/-- Pointwise absorption of polynomial growth $(n + 1)^p$ into exponential decay $e^{-2 a n}$
and the resulting geometric tail bound for every cutoff $k \in \mathbb{N}$ ($p, a > 0$). -/
theorem exists_rpow_mul_exp_neg_tail_le {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    ∃ M : ℝ, 0 < M ∧
      (∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-2 * a * (n : ℝ)) ≤
        M * Real.exp (-a * (n : ℝ))) ∧
      (∀ k : ℕ, (∑' n : ℕ, if k ≤ n then
          ((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-2 * a * (n : ℝ)) else 0) ≤
        (M / (1 - Real.exp (-a))) * Real.exp (-a * (k : ℝ))) := by
  let m : ℕ := Nat.ceil p + 1
  have hp_le : p ≤ (m : ℝ) := by dsimp [m]; push_cast; linarith [Nat.le_ceil p]
  set b : ℝ := a / (m : ℝ); have hb : 0 < b := div_pos ha (by positivity)
  set M : ℝ := (1 / b) ^ m * Real.exp a
  have hpt : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-2 * a * (n : ℝ)) ≤
      M * Real.exp (-a * (n : ℝ)) := fun n ↦ by
    have hn1 : 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hrpow : ((n + 1 : ℕ) : ℝ) ^ p ≤ ((n + 1 : ℕ) : ℝ) ^ m :=
      (Real.rpow_le_rpow_of_exponent_le hn1 hp_le).trans_eq (Real.rpow_natCast _ m)
    have hlin : ((n + 1 : ℕ) : ℝ) ≤ (1 / b) * Real.exp (b * ((n + 1 : ℕ) : ℝ)) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hb, mul_comm]
      linarith [Real.add_one_le_exp (b * ((n + 1 : ℕ) : ℝ))]
    have harg : (m : ℝ) * (b * ((n + 1 : ℕ) : ℝ)) = a + a * (n : ℝ) := by
      simp only [b]; rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]; push_cast; ring
    have hpow : ((n + 1 : ℕ) : ℝ) ^ m ≤ M * Real.exp (a * (n : ℝ)) :=
      (pow_le_pow_left₀ (by positivity) hlin m).trans_eq (by
        rw [mul_pow, ← Real.exp_nat_mul, harg, Real.exp_add]; ring)
    exact (mul_le_mul_of_nonneg_right (hrpow.trans hpow) (Real.exp_pos _).le).trans_eq (by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  refine ⟨M, by positivity, hpt, fun k ↦ ?_⟩
  set r : ℝ := Real.exp (-a); have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : HasSum (fun n : ℕ ↦ if k ≤ n then r ^ n else 0) (r ^ k * (1 - r)⁻¹) := by
    have hshift := ((hasSum_geometric_of_lt_one hr0 hr1).mul_left (r ^ k)).congr_fun fun j ↦ by
      rw [← pow_add, add_comm k j]
    have hadd := (hasSum_nat_add_iff k (f := fun n : ℕ ↦ if k ≤ n then r ^ n else 0)).mp
      (hshift.congr_fun fun j ↦ by rw [ite_eq_left (by omega)])
    rwa [Finset.sum_eq_zero (fun i hi ↦ ite_eq_right (by have := Finset.mem_range.mp hi; omega)),
      add_zero] at hadd
  have hmaj : ∀ n : ℕ,
      (if k ≤ n then ((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-2 * a * (n : ℝ)) else 0) ≤
        M * (if k ≤ n then r ^ n else 0) := fun n ↦ by
    by_cases hk : k ≤ n
    · rw [ite_eq_left hk, ite_eq_left hk, show r ^ n = Real.exp (-a * (n : ℝ)) by
        simp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring]; exact hpt n
    · simp [hk]
  have hsum := (hgeom.summable.mul_left M).of_nonneg_of_le
    (fun n ↦ by split_ifs <;> positivity) hmaj
  exact (hsum.tsum_le_tsum hmaj (hgeom.summable.mul_left M)).trans_eq (by
    rw [(hgeom.mul_left M).tsum_eq, show r ^ k = Real.exp (-a * (k : ℝ)) by
      simp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring]; ring)

/-- Fractional-power scaling identities relating `treeDiffusivity q t = γ(0) t` and $t$
for `1 ≤ q` and `0 < t`. -/
theorem treeDiffusivity_rpow_identities {q : ℕ} (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t) :
    0 < realSphericalEigenvalue q 0 ∧ 0 < treeDiffusivity q t ∧
      1 / (t * (treeDiffusivity q t) ^ (1 / 2 : ℝ)) =
        (1 / (realSphericalEigenvalue q 0) ^ (1 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ)) ∧
      (treeDiffusivity q t) ^ (1 / 2 : ℝ) / t ^ 2 =
        (realSphericalEigenvalue q 0) ^ (1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) ∧
      treeDiffusivity q t / (t * (treeDiffusivity q t) ^ (1 / 2 : ℝ)) =
        (realSphericalEigenvalue q 0) ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) := by
  set γ₀ := realSphericalEigenvalue q 0; set u := treeDiffusivity q t
  have hγ₀ : 0 < γ₀ := by
    dsimp [γ₀]; rw [realSphericalEigenvalue_zero]
    exact div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < q by omega))))
      (by positivity)
  have hu_eq : u = γ₀ * t := treeDiffusivity_def q t
  have hu : 0 < u := hu_eq ▸ mul_pos hγ₀ ht
  have ht_32 : (t ^ (3 / 2 : ℝ))⁻¹ = t ^ (-(3 / 2 : ℝ)) := (Real.rpow_neg ht.le _).symm
  have ht_12 : t ^ (1 / 2 : ℝ) / t = t ^ (-(1 / 2 : ℝ)) := by
    nth_rw 2 [← Real.rpow_one t]
    rw [div_eq_mul_inv, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]; norm_num
  refine ⟨hγ₀, hu, ?_, ?_, ?_⟩
  · rw [hu_eq, Real.mul_rpow hγ₀.le ht.le, mul_left_comm t, mul_comm t,
      ← Real.rpow_add_one ht.ne', show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
      div_eq_mul_inv, mul_inv, ht_32]; ring
  · rw [hu_eq, Real.mul_rpow hγ₀.le ht.le, div_eq_mul_inv, mul_assoc, ← Real.rpow_natCast t 2,
      ← Real.rpow_neg ht.le, ← Real.rpow_add ht]; norm_num
  · have husq : (u ^ (1 / 2 : ℝ)) ^ 2 = u := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
    have hdiv : u / (t * u ^ (1 / 2 : ℝ)) = u ^ (1 / 2 : ℝ) / t := by
      nth_rw 1 [← husq]; rw [sq]; field_simp [(Real.rpow_pos_of_pos hu _).ne', ht.ne']
    rw [hdiv, hu_eq, Real.mul_rpow hγ₀.le ht.le, mul_div_assoc, ht_12]

/-- Large-time diffusivity setup for $t \ge \max(1, 1 / \gamma(0))$ (`1 ≤ q`):
$t \ge 1$, $u = \gamma(0) t \ge 1$, $(u^{1/2})^2 = u$, and
$u^{1/2} \le (1 + m^2 + u^2)^{1/4}$ for every $m \in \mathbb{R}$. -/
theorem treeDiffusivity_large_setup {q : ℕ} (hq : 1 ≤ q) {t : ℝ}
    (hT : max 1 (1 / realSphericalEigenvalue q 0) ≤ t) :
    1 ≤ t ∧ 0 < t ∧ 0 < treeDiffusivity q t ∧ 1 ≤ treeDiffusivity q t ∧
      ((treeDiffusivity q t) ^ (1 / 2 : ℝ)) ^ 2 = treeDiffusivity q t ∧
      (∀ m : ℝ, (treeDiffusivity q t) ^ (1 / 2 : ℝ) ≤
        (1 + m ^ 2 + (treeDiffusivity q t) ^ 2) ^ (1 / 4 : ℝ)) := by
  have ht1 : 1 ≤ t := (le_max_left 1 _).trans hT; have ht : 0 < t := by linarith
  obtain ⟨hγ₀, hu, -, -, -⟩ := treeDiffusivity_rpow_identities hq ht
  have hu1 : 1 ≤ treeDiffusivity q t := by
    have hdiv : 1 / realSphericalEigenvalue q 0 ≤ t := (le_max_right 1 _).trans hT
    rw [div_le_iff₀ hγ₀] at hdiv; linarith [treeDiffusivity_def q t]
  have husq : ((treeDiffusivity q t) ^ (1 / 2 : ℝ)) ^ 2 = treeDiffusivity q t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  refine ⟨ht1, ht, hu, hu1, husq, fun m ↦ rpow_one_fourth_ge (by positivity) ?_⟩
  rw [show ((treeDiffusivity q t) ^ (1 / 2 : ℝ)) ^ 4 =
    (((treeDiffusivity q t) ^ (1 / 2 : ℝ)) ^ 2) ^ 2 by ring, husq]; linarith [sq_nonneg m]

/-! ### Vertex $\xi$-Profile and Saddle-Point Phase Analysis -/

/-- The radial $\xi$-rate profile
$\frac{n + 1}{t (1 + (n + 1)^2 + u^2)^{1/4}} q^{-n/2} \exp(-t + u \xi((n + 1) / u))$
(with $u = \gamma(0) t$) governing the two-sided behavior of `treeHeatKernelProfile q t n`. -/
def vertexXiRate (q : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  let u := treeDiffusivity q t
  (((n + 1 : ℕ) : ℝ) / (t * (1 + ((n + 1 : ℕ) : ℝ) ^ 2 + u ^ 2) ^ (1 / 4 : ℝ))) *
    (q : ℝ) ^ (-(n : ℝ) / 2) * Real.exp (-t + u * Lattice.xiFun (((n + 1 : ℕ) : ℝ) / u))

/-- Definitional unfolding of `ProbabilityTheory.vertexXiRate`. -/
theorem vertexXiRate_def (q : ℕ) (t : ℝ) (n : ℕ) :
    vertexXiRate q t n =
      (((n + 1 : ℕ) : ℝ) /
        (t * (1 + ((n + 1 : ℕ) : ℝ) ^ 2 + (treeDiffusivity q t) ^ 2) ^ (1 / 4 : ℝ))) *
      (q : ℝ) ^ (-(n : ℝ) / 2) *
      Real.exp (-t + treeDiffusivity q t *
        Lattice.xiFun (((n + 1 : ℕ) : ℝ) / treeDiffusivity q t)) := rfl

/-- Nonnegativity of `vertexXiRate q t n` for `0 ≤ t`. -/
theorem vertexXiRate_nonneg (q : ℕ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ vertexXiRate q t n := by
  rw [vertexXiRate_def]; positivity

/-- Global two-sided comparability of `treeHeatKernelProfile q t n` with `vertexXiRate q t n`
for all `t > 0` and `n : ℕ` (`2 ≤ q`). -/
theorem exists_vertexXiRate_bounds {q : ℕ} (hq : 2 ≤ q) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {t : ℝ}, 0 < t → ∀ n : ℕ,
      c₂ * vertexXiRate q t n ≤ treeHeatKernelProfile q t n ∧
        treeHeatKernelProfile q t n ≤ C₂ * vertexXiRate q t n := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hlat⟩ := Lattice.exists_latticeHeatKernel_two_sided_bounds
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have _hq0 : (0 : ℝ) < q := by linarith
  have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  let a_l : ℝ := (q + 1 : ℝ) / Real.sqrt q
  let a_h : ℝ := (q : ℝ) * ((q : ℝ) + 1) ^ 2 / (Real.sqrt q * ((q : ℝ) - 1) ^ 2)
  have ha_l : 0 < a_l := by dsimp [a_l]; positivity
  have ha_h : 0 < a_h := by dsimp [a_h]; positivity
  refine ⟨a_l * (c₁ / Real.sqrt (2 * Real.pi)), by positivity,
    a_h * (C₁ / Real.sqrt (2 * Real.pi)), by positivity, fun {t} ht n ↦ ?_⟩
  let u := treeDiffusivity q t; have hu : 0 < u := treeDiffusivity_pos (by omega) ht
  obtain ⟨hl1, hu1⟩ := treeHeatKernelProfile_two_sided_bounds hq ht n
  obtain ⟨hl2, hu2⟩ := hlat (n + 1 : ℕ) u hu
  rw [Lattice.integerHeatProfile_nat_eq_xiFun (n + 1) hu, PaperLib.Lattice.heatKernel_def,
    Int.cast_natCast, show -2 * (1 / 2 : ℝ) * u = -u by ring,
    show 2 * (1 / 2 : ℝ) * u = u by ring] at hl2 hu2
  have hexp_u : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp_t : Real.exp (-t) * Real.exp u *
      Real.exp (-u + u * Lattice.xiFun (((n + 1 : ℕ) : ℝ) / u)) =
      Real.exp (-t + u * Lattice.xiFun (((n + 1 : ℕ) : ℝ) / u)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hbl : Real.exp u * (c₁ * (Real.exp (-u + u * Lattice.xiFun (((n + 1 : ℕ) : ℝ) / u)) /
      (Real.sqrt (2 * Real.pi) * (1 + ((n + 1 : ℕ) : ℝ) ^ 2 + u ^ 2) ^ (1 / 4 : ℝ)))) ≤
      Real.besselI ((n + 1 : ℕ) : ℝ) u :=
    (mul_le_mul_of_nonneg_left hl2 (Real.exp_pos u).le).trans_eq
      (by linear_combination Real.besselI ((n + 1 : ℕ) : ℝ) u * hexp_u)
  have hbh : Real.besselI ((n + 1 : ℕ) : ℝ) u ≤
      Real.exp u * (C₁ * (Real.exp (-u + u * Lattice.xiFun (((n + 1 : ℕ) : ℝ) / u)) /
        (Real.sqrt (2 * Real.pi) * (1 + ((n + 1 : ℕ) : ℝ) ^ 2 + u ^ 2) ^ (1 / 4 : ℝ)))) :=
    (by linear_combination -Real.besselI ((n + 1 : ℕ) : ℝ) u * hexp_u : _ = _).le.trans
      (mul_le_mul_of_nonneg_left hu2 (Real.exp_pos u).le)
  have hpn : ∀ a : ℝ, 0 ≤ a → 0 ≤ a * (Real.exp (-t) / t) *
      ((1 + (n : ℝ)) * (q : ℝ) ^ (-(n : ℝ) / 2)) := fun a ha ↦ by positivity
  have hid : ∀ a K : ℝ, (a * (K / Real.sqrt (2 * Real.pi))) * vertexXiRate q t n =
      a * (Real.exp (-t) / t) * ((1 + (n : ℝ)) * (q : ℝ) ^ (-(n : ℝ) / 2)) *
        (Real.exp u * (K * (Real.exp (-u + u * Lattice.xiFun (((n + 1 : ℕ) : ℝ) / u)) /
          (Real.sqrt (2 * Real.pi) * (1 + ((n + 1 : ℕ) : ℝ) ^ 2 + u ^ 2) ^ (1 / 4 : ℝ))))) :=
    fun a K ↦ by
      rw [vertexXiRate_def]; dsimp [u]
      rw [← hexp_t, show ((n + 1 : ℕ) : ℝ) = 1 + (n : ℝ) by push_cast; ring]; ring
  exact ⟨(hid a_l c₁).le.trans ((mul_le_mul_of_nonneg_left hbl (hpn a_l ha_l.le)).trans hl1),
    hu1.trans ((mul_le_mul_of_nonneg_left hbh (hpn a_h ha_h.le)).trans_eq (hid a_h C₁).symm)⟩

/-- Hyperbolic saddle point $z_0(q, \delta) = (q^\delta - q^{-\delta}) / 2 = \sinh(\delta \log q)$
maximizing `saddlePhase q δ`. -/
def saddlePoint (q : ℕ) (δ : ℝ) : ℝ := ((q : ℝ) ^ δ - (q : ℝ) ^ (-δ)) / 2

/-- Definitional unfolding of `ProbabilityTheory.saddlePoint`. -/
theorem saddlePoint_def (q : ℕ) (δ : ℝ) :
    saddlePoint q δ = ((q : ℝ) ^ δ - (q : ℝ) ^ (-δ)) / 2 := rfl

@[simp, grind =] theorem saddlePoint_zero (q : ℕ) :
    saddlePoint q 0 = 0 := by simp [saddlePoint_def]

/-- Shifted saddle-point phase $\psi_{q, \delta}(z) = \xi(z) + \delta (\log q) z$. -/
def saddlePhase (q : ℕ) (δ : ℝ) (z : ℝ) : ℝ := Lattice.xiFun z + δ * Real.log q * z

/-- Definitional unfolding of `ProbabilityTheory.saddlePhase`. -/
theorem saddlePhase_def (q : ℕ) (δ : ℝ) (z : ℝ) :
    saddlePhase q δ z = Lattice.xiFun z + δ * Real.log q * z := rfl

@[simp, grind =] theorem saddlePhase_zero_left (q : ℕ) (z : ℝ) :
    saddlePhase q 0 z = Lattice.xiFun z := by simp [saddlePhase_def]

/-- Curvature lower-bound constant $c_0(q, \delta) = (2 \sqrt{1 + (z_0 + 1)^2})^{-1}$
controlling quadratic and linear decay of `saddlePhase q δ` away from `saddlePoint q δ`. -/
def saddleCurv (q : ℕ) (δ : ℝ) : ℝ := 1 / (2 * Real.sqrt (1 + (saddlePoint q δ + 1) ^ 2))

/-- Definitional unfolding of `ProbabilityTheory.saddleCurv`. -/
theorem saddleCurv_def (q : ℕ) (δ : ℝ) :
    saddleCurv q δ = 1 / (2 * Real.sqrt (1 + (saddlePoint q δ + 1) ^ 2)) := rfl

/-- Strict positivity of `saddleCurv q δ` for all `q : ℕ` and `δ : ℝ`. -/
theorem saddleCurv_pos (q : ℕ) (δ : ℝ) :
    0 < saddleCurv q δ := by rw [saddleCurv_def]; positivity

/-- Time exponent in the $p$-th power of the $\ell^p$ tree heat kernel norm:
$(1 - p) / 2$ for $p < 2$ and $-3 / 2$ for $p \ge 2$. -/
def saddleTimeExp (p : ℝ) : ℝ := if p < 2 then (1 - p) / 2 else -(3 / 2)

/-- Definitional unfolding of `ProbabilityTheory.saddleTimeExp`. -/
theorem saddleTimeExp_def (p : ℝ) :
    saddleTimeExp p = if p < 2 then (1 - p) / 2 else -(3 / 2) := rfl

/-- Evaluation of `saddleTimeExp p` for `p < 2`. -/
theorem saddleTimeExp_of_lt_two {p : ℝ} (hp : p < 2) :
    saddleTimeExp p = (1 - p) / 2 := by rw [saddleTimeExp_def, ite_eq_left hp]

/-- Evaluation of `saddleTimeExp p` for `2 ≤ p`. -/
theorem saddleTimeExp_of_two_le {p : ℝ} (hp : 2 ≤ p) :
    saddleTimeExp p = -(3 / 2) := by rw [saddleTimeExp_def, ite_eq_right (not_lt.mpr hp)]

@[simp, grind =] theorem saddleTimeExp_two : saddleTimeExp 2 = -(3 / 2) :=
  saddleTimeExp_of_two_le le_rfl

/-- Nonpositivity of `saddleTimeExp p` for `1 ≤ p`. -/
theorem saddleTimeExp_nonpos {p : ℝ} (hp : 1 ≤ p) :
    saddleTimeExp p ≤ 0 := by rw [saddleTimeExp_def]; split_ifs <;> linarith

/-- Gaussian-core prefactor entering `saddle_tail_pointwise_le` for $1 \le p \le 2$. -/
def saddleGaussPref (q : ℕ) (p : ℝ) : ℝ :=
  if p < 2 then ((saddlePoint q (1 / p - 1 / 2) + 1) *
    (realSphericalEigenvalue q 0) ^ (1 / 2 : ℝ)) ^ p
  else 1 / saddleCurv q (1 / p - 1 / 2)

/-- Definitional unfolding of `ProbabilityTheory.saddleGaussPref`. -/
theorem saddleGaussPref_def (q : ℕ) (p : ℝ) :
    saddleGaussPref q p =
      if p < 2 then ((saddlePoint q (1 / p - 1 / 2) + 1) *
        (realSphericalEigenvalue q 0) ^ (1 / 2 : ℝ)) ^ p
      else 1 / saddleCurv q (1 / p - 1 / 2) := rfl

/-- Strict positivity of `saddleGaussPref q p` for `1 ≤ q` and `0 < p`. -/
theorem saddleGaussPref_pos {q : ℕ} (hq : 1 ≤ q) {p : ℝ} (hp : 0 < p) :
    0 < saddleGaussPref q p := by
  rw [saddleGaussPref_def]; split_ifs with hp2
  · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hδ : 0 ≤ 1 / p - 1 / 2 := sub_nonneg.mpr (one_div_le_one_div_of_le hp hp2.le)
    have hz₀_nn : 0 ≤ saddlePoint q (1 / p - 1 / 2) := by
      rw [saddlePoint_def]
      exact div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)))
        zero_le_two
    have hγ₀ : 0 < realSphericalEigenvalue q 0 := (treeDiffusivity_rpow_identities hq one_pos).1
    positivity
  · exact div_pos one_pos (saddleCurv_pos q _)

/-- Hyperbolic identities at `z₀ = saddlePoint q δ` (`2 ≤ q`, `0 ≤ δ`):
$z_0 \ge 0$, $c_0 > 0$, $\eta(z_0) = q^\delta$, and
$\sqrt{1 + z_0^2} = (q^\delta + q^{-\delta}) / 2$. -/
theorem saddlePoint_eta_and_sqrt {q : ℕ} (hq : 2 ≤ q) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ saddlePoint q δ ∧ 0 < saddleCurv q δ ∧
      Lattice.etaFun (saddlePoint q δ) = (q : ℝ) ^ δ ∧
      Real.sqrt (1 + (saddlePoint q δ) ^ 2) = ((q : ℝ) ^ δ + (q : ℝ) ^ (-δ)) / 2 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hprod : (q : ℝ) ^ δ * (q : ℝ) ^ (-δ) = 1 := by
    rw [← Real.rpow_add hq0, add_neg_cancel, Real.rpow_zero]
  have hsqrt : Real.sqrt (1 + (saddlePoint q δ) ^ 2) =
      ((q : ℝ) ^ δ + (q : ℝ) ^ (-δ)) / 2 := by
    rw [show 1 + (saddlePoint q δ) ^ 2 = (((q : ℝ) ^ δ + (q : ℝ) ^ (-δ)) / 2) ^ 2 by
      rw [saddlePoint_def]; linear_combination -hprod, Real.sqrt_sq (by positivity)]
  refine ⟨div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)))
    zero_le_two, saddleCurv_pos q δ, ?_, hsqrt⟩
  rw [Lattice.etaFun_def, hsqrt, saddlePoint_def]; ring

/-- Evaluation of the saddle point and phase at $\delta = 1/p - 1/2$ (`2 ≤ q`, `1 ≤ p ≤ 2`):
$u z_0 = R_p t$ and $-t + u \psi_{q, \delta}(z_0) = -b_p t$. -/
theorem saddlePoint_and_phase_eval {q : ℕ} (hq : 2 ≤ q) {p : ℝ} (hp1 : 1 ≤ p)
    (hp2 : p ≤ 2) (t : ℝ) : let δ := 1 / p - 1 / 2
    0 ≤ saddlePoint q δ ∧ 0 < saddleCurv q δ ∧
      treeDiffusivity q t * saddlePoint q δ = medollaSettiRadius q p * t ∧
      -t + treeDiffusivity q t * saddlePhase q δ (saddlePoint q δ) = -heatDecayRate q p * t := by
  intro δ
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hδ : 0 ≤ δ := sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) hp2)
  obtain ⟨hz_nn, hc₀, heta, hsqrt⟩ := saddlePoint_eta_and_sqrt hq hδ
  have hphase : saddlePhase q δ (saddlePoint q δ) = ((q : ℝ) ^ δ + (q : ℝ) ^ (-δ)) / 2 := by
    have hleg := Lattice.sqrt_one_add_sq_eq_xiFun_add (saddlePoint q δ)
    rw [hsqrt, heta, Real.log_rpow hq0] at hleg; rw [saddlePhase_def]; linarith
  have hsq_p : Real.sqrt q * (q : ℝ) ^ δ = (q : ℝ) ^ (1 / p) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq0]; congr 1; dsimp [δ]; ring
  have hsq_m : Real.sqrt q * (q : ℝ) ^ (-δ) = (q : ℝ) ^ (1 - 1 / p) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq0]; congr 1; dsimp [δ]; ring
  refine ⟨hz_nn, hc₀, ?_, ?_⟩
  · rw [treeDiffusivity_def, realSphericalEigenvalue_zero, medollaSettiRadius_def, saddlePoint_def]
    linear_combination (t / ((q : ℝ) + 1)) * (hsq_p - hsq_m)
  · rw [hphase, treeDiffusivity_def, realSphericalEigenvalue_zero, heatDecayRate_def,
      ite_eq_left hp2]
    linear_combination (t / ((q : ℝ) + 1)) * (hsq_p + hsq_m)

/-- Concavity bounds for `saddlePhase q δ` around its unique maximum `z₀ = saddlePoint q δ`
(`2 ≤ q`, `0 ≤ δ`): a global quadratic upper bound with constant $1 / 2$, a local quadratic
lower bound with constant $c_0 = \mathrm{saddleCurv}(q, \delta)$ on $|z - z_0| \le 1$, and a
linear lower bound with slope $c_0$ on $|z - z_0| \ge 1$. -/
theorem saddlePhase_concavity_bounds {q : ℕ} (hq : 2 ≤ q) {δ : ℝ} (hδ : 0 ≤ δ)
    (z : ℝ) :
    let z₀ := saddlePoint q δ; let c₀ := saddleCurv q δ
    saddlePhase q δ z₀ - saddlePhase q δ z ≤ (1 / 2) * (z - z₀) ^ 2 ∧
      (|z - z₀| ≤ 1 →
        c₀ * (z - z₀) ^ 2 ≤ saddlePhase q δ z₀ - saddlePhase q δ z) ∧
      (1 ≤ |z - z₀| → c₀ * |z - z₀| ≤ saddlePhase q δ z₀ - saddlePhase q δ z) := by
  intro z₀ c₀
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨hz₀_nn, hc₀_pos, heta₀, -⟩ := saddlePoint_eta_and_sqrt hq hδ
  let g : ℝ → ℝ := fun x ↦ -Real.log (Lattice.etaFun x) + δ * Real.log q
  have hg₀ : g z₀ = 0 := by dsimp [g]; rw [heta₀, Real.log_rpow hq0]; ring
  have hψ_d : ∀ x : ℝ, HasDerivAt (saddlePhase q δ) (g x) x := fun x ↦
    ((Lattice.xiFun_hasDerivAt x).add
      ((hasDerivAt_id' x).const_mul (δ * Real.log q))).congr_deriv (by dsimp [g]; ring)
  have hg_d : ∀ x : ℝ, HasDerivAt g (-(1 / Real.sqrt (1 + x ^ 2))) x := fun x ↦
    (((Lattice.etaFun_hasDerivAt x).log (Lattice.etaFun_pos x).ne').neg.add_const
      (δ * Real.log q)).congr_deriv (by rw [div_right_comm, div_self (Lattice.etaFun_pos x).ne'])
  have hmono_gx : Monotone fun x : ℝ ↦ g x + x := fun a b hab ↦
    le_of_hasDerivAt_nonneg (fun x ↦ (hg_d x).add (hasDerivAt_id' x)) hab fun y _ _ ↦ by
      have hdiv1 : 1 / Real.sqrt (1 + y ^ 2) ≤ 1 :=
        div_le_one_of_le₀ (Real.one_le_sqrt.mpr (by linarith [sq_nonneg y])) (Real.sqrt_nonneg _)
      linarith
  have hub : saddlePhase q δ z₀ - saddlePhase q δ z ≤ (1 / 2) * (z - z₀) ^ 2 := by
    let HFun : ℝ → ℝ :=
      fun x ↦ (1 / 2) * (x - z₀) ^ 2 - (saddlePhase q δ z₀ - saddlePhase q δ x)
    have hHd : ∀ x : ℝ, HasDerivAt HFun ((x - z₀) + g x) x := fun x ↦
      (((((hasDerivAt_id' x).sub_const z₀).pow 2).const_mul (1 / 2 : ℝ)).sub
        ((hψ_d x).const_sub _)).congr_deriv (by ring)
    have hHz₀ : HFun z₀ = 0 := by dsimp [HFun]; ring
    have hH_nn : 0 ≤ HFun z := by
      rcases le_total z₀ z with hle | hle
      · exact hHz₀.symm.trans_le (le_of_hasDerivAt_nonneg hHd hle
          fun y hy _ ↦ by linarith [hmono_gx hy, hg₀])
      · exact hHz₀.symm.trans_le (le_of_hasDerivAt_nonpos hHd hle
          fun y _ hy ↦ by linarith [hmono_gx hy, hg₀])
    dsimp [HFun] at hH_nn; linarith
  let qFun : ℝ → ℝ := fun x ↦ -g x - 2 * c₀ * (x - z₀)
  have hq_d : ∀ x : ℝ, HasDerivAt qFun (1 / Real.sqrt (1 + x ^ 2) - 2 * c₀) x := fun x ↦
    ((hg_d x).neg.sub (((hasDerivAt_id' x).sub_const z₀).const_mul (2 * c₀))).congr_deriv
      (by ring)
  have hq_curv : ∀ y ∈ Icc (z₀ - 1) (z₀ + 1), 0 ≤ 1 / Real.sqrt (1 + y ^ 2) - 2 * c₀ :=
    fun y hy ↦ by
      have habs : |y| ≤ |z₀ + 1| :=
        (abs_le.mpr ⟨by linarith [hy.1, hz₀_nn], hy.2⟩).trans_eq
          (abs_of_nonneg (by linarith)).symm
      rw [show 2 * c₀ = 1 / Real.sqrt (1 + (z₀ + 1) ^ 2) by
        dsimp [c₀, z₀]; rw [saddleCurv_def, one_div, mul_inv_rev]; ring, sub_nonneg]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by linarith [sq_le_sq.mpr habs]))
  have hq₀ : qFun z₀ = 0 := by simp [qFun, hg₀]
  let GFun : ℝ → ℝ :=
    fun x ↦ saddlePhase q δ z₀ - saddlePhase q δ x - c₀ * (x - z₀) ^ 2
  have hG_d : ∀ x : ℝ, HasDerivAt GFun (qFun x) x := fun x ↦
    (((hψ_d x).const_sub _).sub
      ((((hasDerivAt_id' x).sub_const z₀).pow 2).const_mul c₀)).congr_deriv
      (by dsimp [qFun]; ring)
  have hG_nn : ∀ x ∈ Icc (z₀ - 1) (z₀ + 1), 0 ≤ GFun x := fun x hx ↦ by
    have hGz₀ : GFun z₀ = 0 := by simp [GFun]
    rcases le_total z₀ x with hzx | hxz
    · exact hGz₀.symm.trans_le (le_of_hasDerivAt_nonneg hG_d hzx fun y hy₁ _ ↦
        hq₀.symm.trans_le (le_of_hasDerivAt_nonneg hq_d hy₁ fun u hu₁ _ ↦
          hq_curv u ⟨by linarith, by linarith [hx.2]⟩))
    · exact hGz₀.symm.trans_le (le_of_hasDerivAt_nonpos hG_d hxz fun y _ hy₂ ↦
        (le_of_hasDerivAt_nonneg hq_d hy₂ fun u _ hu₂ ↦
          hq_curv u ⟨by linarith [hx.1], by linarith⟩).trans_eq hq₀)
  have hquad : |z - z₀| ≤ 1 →
      c₀ * (z - z₀) ^ 2 ≤ saddlePhase q δ z₀ - saddlePhase q δ z := fun hz ↦ by
    have hG := hG_nn z ⟨by linarith [(abs_le.mp hz).1], by linarith [(abs_le.mp hz).2]⟩
    dsimp [GFun] at hG; linarith
  have hmono_ng : Monotone fun x : ℝ ↦ -g x := fun a b hab ↦
    le_of_hasDerivAt_nonneg (fun x ↦ (hg_d x).neg) hab fun y _ _ ↦ by rw [neg_neg]; positivity
  have hlin : 1 ≤ |z - z₀| →
      c₀ * |z - z₀| ≤ saddlePhase q δ z₀ - saddlePhase q δ z := fun hz ↦ by
    rcases le_or_gt (z - z₀) 0 with hneg | hpos
    · have hz_le : z ≤ z₀ - 1 := by rw [abs_of_nonpos hneg] at hz; linarith
      rw [abs_of_nonpos hneg, show -(z - z₀) = z₀ - z by ring]
      have hgm1 : -g (z₀ - 1) ≤ -2 * c₀ := by
        have hq := (le_of_hasDerivAt_nonneg hq_d (by linarith : z₀ - 1 ≤ z₀)
          fun u hu₁ _ ↦ hq_curv u ⟨hu₁, by linarith⟩).trans_eq hq₀
        dsimp [qFun] at hq; linarith
      have hLM := le_of_hasDerivAt_nonpos
        (f := fun x ↦ saddlePhase q δ z₀ - saddlePhase q δ x - c₀ * (z₀ - x))
        (f' := fun x ↦ -g x + c₀)
        (fun x ↦ (((hψ_d x).const_sub _).sub
          (((hasDerivAt_id' x).const_sub z₀).const_mul c₀)).congr_deriv (by ring))
        hz_le (fun y _ hy₂ ↦ by linarith [hmono_ng hy₂])
      have hG := hG_nn (z₀ - 1) ⟨le_rfl, by linarith⟩; dsimp [GFun] at hG hLM; linarith
    · have hz_ge : z₀ + 1 ≤ z := by rw [abs_of_pos hpos] at hz; linarith
      rw [abs_of_pos hpos]
      have hgp1 : 2 * c₀ ≤ -g (z₀ + 1) := by
        have hq := hq₀.symm.trans_le (le_of_hasDerivAt_nonneg hq_d
          (by linarith : z₀ ≤ z₀ + 1) fun u _ hu₂ ↦ hq_curv u ⟨by linarith, hu₂⟩)
        dsimp [qFun] at hq; linarith
      have hLP := le_of_hasDerivAt_nonneg
        (f := fun x ↦ saddlePhase q δ z₀ - saddlePhase q δ x - c₀ * (x - z₀))
        (f' := fun x ↦ -g x - c₀)
        (fun x ↦ (((hψ_d x).const_sub _).sub
          (((hasDerivAt_id' x).sub_const z₀).const_mul c₀)).congr_deriv (by ring))
        hz_ge (fun y hy₁ _ ↦ by linarith [hmono_ng hy₁])
      have hG := hG_nn (z₀ + 1) ⟨by linarith, le_rfl⟩; dsimp [GFun] at hG hLP; linarith
  exact ⟨hub, hquad, hlin⟩

/-- Global upper bound on `treeHeatKernelProfile q t n` for all `t > 0`, `n : ℕ`, and matching
long-time diagonal lower bound on `treeHeatKernelProfile q t 0` for `1 ≤ t` (`2 ≤ q`). -/
theorem exists_profile_upper_and_diag_lower {q : ℕ} (hq : 2 ≤ q) :
    ∃ c_d : ℝ, 0 < c_d ∧ ∃ C_p : ℝ, 0 < C_p ∧
      (∀ {t : ℝ}, 0 < t → ∀ n : ℕ, treeHeatKernelProfile q t n ≤
        C_p * (((n + 1 : ℕ) : ℝ) * (q : ℝ) ^ (-(n : ℝ) / 2)) *
          (t ^ (-(3 / 2 : ℝ)) * Real.exp (-heatDecayRate q 2 * t))) ∧
      (∀ {t : ℝ}, 1 ≤ t →
        c_d * (t ^ (-(3 / 2 : ℝ)) * Real.exp (-heatDecayRate q 2 * t)) ≤
        treeHeatKernelProfile q t 0) := by
  obtain ⟨c₂, hc₂, C₂, hC₂, hxi⟩ := exists_vertexXiRate_bounds hq
  set γ₀ := realSphericalEigenvalue q 0
  have hγ₀ : 0 < γ₀ := (treeDiffusivity_rpow_identities (q := q) (by omega) one_pos).1
  refine ⟨c₂ * Real.exp (-(1 / (2 * γ₀))) / (2 + γ₀ ^ 2) ^ (1 / 4 : ℝ), by positivity,
    C₂ / γ₀ ^ (1 / 2 : ℝ), by positivity, fun {t} ht n ↦ ?_, fun {t} ht1 ↦ ?_⟩
  · obtain ⟨_, hu, ht_pow, -, -⟩ := treeDiffusivity_rpow_identities (q := q) (by omega) ht
    set u := treeDiffusivity q t; have hu_eq : u = γ₀ * t := treeDiffusivity_def q t
    have h4 : u ^ (1 / 2 : ℝ) ≤ (1 + ((n + 1 : ℕ) : ℝ) ^ 2 + u ^ 2) ^ (1 / 4 : ℝ) :=
      rpow_one_fourth_ge (by positivity) (by
        rw [← Real.rpow_natCast (u ^ _), ← Real.rpow_mul hu.le,
          show (1 / 2 : ℝ) * (4 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
        linarith [sq_nonneg ((n + 1 : ℕ) : ℝ)])
    have hexp_le : Real.exp (-t + u * Lattice.xiFun (((n + 1 : ℕ) : ℝ) / u)) ≤
        Real.exp (-heatDecayRate q 2 * t) := by
      rw [heatDecayRate_two_eq_one_sub_realSphericalEigenvalue_zero]
      exact Real.exp_le_exp.mpr
        (by nlinarith [Lattice.xiFun_le_one (((n + 1 : ℕ) : ℝ) / u), hu, hu_eq])
    have hdiv : ((n + 1 : ℕ) : ℝ) /
        (t * (1 + ((n + 1 : ℕ) : ℝ) ^ 2 + u ^ 2) ^ (1 / 4 : ℝ)) ≤
        ((n + 1 : ℕ) : ℝ) * (1 / (t * u ^ (1 / 2 : ℝ))) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left h4 ht.le)
    have hvp : vertexXiRate q t n ≤ (1 / γ₀ ^ (1 / 2 : ℝ)) *
        (((n + 1 : ℕ) : ℝ) * (q : ℝ) ^ (-(n : ℝ) / 2)) *
        (t ^ (-(3 / 2 : ℝ)) * Real.exp (-heatDecayRate q 2 * t)) := by
      rw [vertexXiRate_def]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hdiv (by positivity)) hexp_le
        (Real.exp_pos _).le (by positivity)).trans_eq (by rw [ht_pow]; ring)
    exact ((hxi ht n).2).trans ((mul_le_mul_of_nonneg_left hvp hC₂.le).trans_eq (by ring))
  · have ht : 0 < t := by linarith
    set u := treeDiffusivity q t; have hu_eq : u = γ₀ * t := treeDiffusivity_def q t
    have hu : 0 < u := hu_eq ▸ mul_pos hγ₀ ht
    have h4 : (1 + (1 : ℝ) ^ 2 + u ^ 2) ^ (1 / 4 : ℝ) ≤
        (2 + γ₀ ^ 2) ^ (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ) :=
      rpow_one_fourth_le (by positivity) (by positivity) (by
        rw [mul_pow, ← Real.rpow_natCast ((2 + γ₀ ^ 2) ^ _), ← Real.rpow_mul (by positivity),
          show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one,
          ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht.le,
          show (1 / 2 : ℝ) * (4 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast, hu_eq]
        nlinarith [sq_nonneg t])
    have ht_pow : 1 / (t * ((2 + γ₀ ^ 2) ^ (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ))) =
        (1 / (2 + γ₀ ^ 2) ^ (1 / 4 : ℝ)) * t ^ (-(3 / 2 : ℝ)) := by
      rw [mul_left_comm t, mul_comm t, ← Real.rpow_add_one ht.ne',
        show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, div_eq_mul_inv, mul_inv,
        ← Real.rpow_neg ht.le]; ring
    have hconc := (saddlePhase_concavity_bounds hq le_rfl (1 / u)).1
    have hxi_lb : 1 - 1 / (2 * u ^ 2) ≤ Lattice.xiFun (1 / u) := by
      simp only [saddlePoint_zero, saddlePhase_zero_left, Lattice.xiFun_zero, sub_zero] at hconc
      ring_nf at hconc ⊢; linarith
    have hexp_ge : Real.exp (-(1 / (2 * γ₀))) * Real.exp (-heatDecayRate q 2 * t) ≤
        Real.exp (-t + u * Lattice.xiFun (1 / u)) := by
      rw [← Real.exp_add, heatDecayRate_two_eq_one_sub_realSphericalEigenvalue_zero]
      refine Real.exp_le_exp.mpr ?_
      have h1 : u * (1 - 1 / (2 * u ^ 2)) = u - 1 / (2 * u) := by field_simp [hu.ne']
      have h2 : 1 / (2 * u) ≤ 1 / (2 * γ₀) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith [hu_eq])
      nlinarith [mul_le_mul_of_nonneg_left hxi_lb hu.le, hu_eq]
    have hvp : (Real.exp (-(1 / (2 * γ₀))) / (2 + γ₀ ^ 2) ^ (1 / 4 : ℝ)) *
        (t ^ (-(3 / 2 : ℝ)) * Real.exp (-heatDecayRate q 2 * t)) ≤ vertexXiRate q t 0 := by
      rw [vertexXiRate_def, Nat.cast_one, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero,
        mul_one]
      have hdiv : 1 / (t * ((2 + γ₀ ^ 2) ^ (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ))) ≤
          (1 : ℝ) / (t * (1 + (1 : ℝ) ^ 2 + u ^ 2) ^ (1 / 4 : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h4 ht.le)
      exact (by rw [ht_pow]; ring :
        _ = (1 / (t * ((2 + γ₀ ^ 2) ^ (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ)))) *
          (Real.exp (-(1 / (2 * γ₀))) * Real.exp (-heatDecayRate q 2 * t))).le.trans
            (mul_le_mul hdiv hexp_ge (by positivity) (by positivity))
    exact (by ring : _ = c₂ * _).le.trans
      ((mul_le_mul_of_nonneg_left hvp hc₂.le).trans (hxi ht 0).1)

/-- Exact factorization of the sphere-weighted $p$-th power $q^n (\mathrm{vertexXiRate}(q, t, n))^p$
into the $\ell^p$ decay factor $e^{-p b_p t}$ and the saddle-point phase deficit (`2 ≤ q`,
`1 ≤ p ≤ 2`, `0 < t`). -/
theorem qpow_mul_vertexXiRate_rpow {q : ℕ} (hq : 2 ≤ q) {p : ℝ} (hp1 : 1 ≤ p)
    (hp2 : p ≤ 2) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (q : ℝ) ^ (n : ℝ) * (vertexXiRate q t n) ^ p = (q : ℝ) ^ (-p * (1 / p - 1 / 2)) *
      (((n + 1 : ℕ) : ℝ) / (t * (1 + ((n + 1 : ℕ) : ℝ) ^ 2 +
        (treeDiffusivity q t) ^ 2) ^ (1 / 4 : ℝ))) ^ p *
      Real.exp (-p * heatDecayRate q p * t) * Real.exp (-p * treeDiffusivity q t *
        (saddlePhase q (1 / p - 1 / 2) (saddlePoint q (1 / p - 1 / 2)) -
          saddlePhase q (1 / p - 1 / 2) (((n + 1 : ℕ) : ℝ) / treeDiffusivity q t))) := by
  set m : ℝ := ((n + 1 : ℕ) : ℝ); set u := treeDiffusivity q t; set δ := 1 / p - 1 / 2
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hp0 : 0 < p := by linarith
  have hu : 0 < u := treeDiffusivity_pos (by omega) ht
  set A : ℝ := m / (t * (1 + m ^ 2 + u ^ 2) ^ (1 / 4 : ℝ))
  have hA_nn : 0 ≤ A := by positivity
  have hexp_rpow : (Real.exp (-t + u * Lattice.xiFun (m / u))) ^ p =
      Real.exp (p * (-t + u * Lattice.xiFun (m / u))) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring
  have hq_split : (q : ℝ) ^ (n : ℝ) * (q : ℝ) ^ (-(n : ℝ) / 2 * p) =
      (q : ℝ) ^ (-p * δ) * Real.exp (p * δ * Real.log q * m) := by
    rw [← Real.rpow_add hq0, Real.rpow_def_of_pos hq0, Real.rpow_def_of_pos hq0, ← Real.exp_add]
    congr 1; simp only [δ, show m = (n : ℝ) + 1 by simp only [m]; push_cast; ring]
    field_simp [hp0.ne']; ring
  have hphase_eq := (saddlePoint_and_phase_eval hq hp1 hp2 t).2.2.2
  have hexp_all : Real.exp (p * δ * Real.log q * m) *
      Real.exp (p * (-t + u * Lattice.xiFun (m / u))) = Real.exp (-p * heatDecayRate q p * t) *
        Real.exp (-p * u * (saddlePhase q δ (saddlePoint q δ) - saddlePhase q δ (m / u))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    have hmu : u * (m / u) = m := mul_div_cancel₀ m hu.ne'
    simp only [saddlePhase_def] at hphase_eq ⊢
    linear_combination p * hphase_eq - (p * δ * Real.log q) * hmu
  rw [vertexXiRate_def]
  change (q : ℝ) ^ (n : ℝ) * (A * (q : ℝ) ^ (-(n : ℝ) / 2) *
    Real.exp (-t + u * Lattice.xiFun (m / u))) ^ p = _
  rw [Real.mul_rpow (mul_nonneg hA_nn (Real.rpow_nonneg hq0.le _)) (Real.exp_pos _).le,
    Real.mul_rpow hA_nn (Real.rpow_nonneg hq0.le _), ← Real.rpow_mul hq0.le, hexp_rpow]
  linear_combination A ^ p * Real.exp (p * (-t + u * Lattice.xiFun (m / u))) * hq_split +
    (q : ℝ) ^ (-p * δ) * A ^ p * hexp_all

private lemma saddle_tail_core_le {q : ℕ} (hq : 2 ≤ q) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    {t : ℝ} (hT : max 1 (1 / realSphericalEigenvalue q 0) ≤ t) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (n : ℕ)
    (hn : ρ ≤ |((n + 1 : ℕ) : ℝ) - saddlePoint q (1 / p - 1 / 2) * treeDiffusivity q t|)
    (hmu : |((n + 1 : ℕ) : ℝ) - saddlePoint q (1 / p - 1 / 2) * treeDiffusivity q t| ≤
      treeDiffusivity q t) :
    let γ₀ := realSphericalEigenvalue q 0; let δ := 1 / p - 1 / 2
    let z₀ := saddlePoint q δ; let c₀ := saddleCurv q δ; let u := treeDiffusivity q t
    let m : ℝ := ((n + 1 : ℕ) : ℝ)
    (m / (t * (1 + m ^ 2 + u ^ 2) ^ (1 / 4 : ℝ))) ^ p *
        Real.exp (-p * u * (saddlePhase q δ z₀ - saddlePhase q δ (m / u))) ≤
      saddleGaussPref q p * Real.exp (-(p * c₀ / (4 * γ₀)) * (ρ / t ^ (1 / 2 : ℝ)) ^ 2) *
        t ^ (saddleTimeExp p - 1 / 2) * Real.exp (-(p * c₀ / 4) * (m - z₀ * u) ^ 2 / u) := by
  intro γ₀ δ z₀ c₀ u m; have hp0 : 0 < p := by linarith
  obtain ⟨_, ht, hu, _, husq, h4_ge_u⟩ := treeDiffusivity_large_setup (q := q) (by omega) hT
  obtain ⟨hγ₀, _, _, _, hu_div⟩ := treeDiffusivity_rpow_identities (q := q) (by omega) ht
  have hu_pos : 0 < u := hu; have hu_eq : u = γ₀ * t := treeDiffusivity_def q t
  have hδ : 0 ≤ δ := sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) hp2)
  obtain ⟨hz₀_nn, hc₀, -⟩ := saddlePoint_eta_and_sqrt hq hδ
  have hc_G : 0 < saddleGaussPref q p := saddleGaussPref_pos (by omega) hp0
  have hconc := saddlePhase_concavity_bounds hq hδ (m / u); dsimp only at hconc
  have hsub_div : m / u - z₀ = (m - z₀ * u) / u := by
    rw [eq_comm, sub_div, mul_div_cancel_right₀ _ hu_pos.ne']
  have hz_le1 : |m / u - z₀| ≤ 1 := by
    rw [hsub_div, abs_div, abs_of_pos hu_pos]; exact (div_le_one hu_pos).mpr hmu
  have hph' : c₀ * ((m - z₀ * u) ^ 2 / u) ≤
      u * (saddlePhase q δ z₀ - saddlePhase q δ (m / u)) :=
    (by rw [hsub_div]; field_simp [hu_pos.ne'] : _ = u * (c₀ * (m / u - z₀) ^ 2)).le.trans
      (mul_le_mul_of_nonneg_left (hconc.2.1 hz_le1) hu_pos.le)
  have hexp_half : Real.exp (-(p * c₀ / 2) * ((m - z₀ * u) ^ 2 / u)) ≤
      Real.exp (-(p * c₀ / (4 * γ₀)) * (ρ / t ^ (1 / 2 : ℝ)) ^ 2) *
        Real.exp (-(p * c₀ / 4) * (m - z₀ * u) ^ 2 / u) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hρ_div : ρ ^ 2 / u ≤ (m - z₀ * u) ^ 2 / u :=
      div_le_div_of_nonneg_right ((pow_le_pow_left₀ hρ hn 2).trans_eq (sq_abs _)) hu_pos.le
    have hρ_id : -(p * c₀ / (4 * γ₀)) * (ρ / t ^ (1 / 2 : ℝ)) ^ 2 =
        -(p * c₀ / 4) * (ρ ^ 2 / u) := by
      rw [div_pow, ← Real.rpow_natCast (t ^ _) 2, ← Real.rpow_mul ht.le,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one, hu_eq]
      field_simp [hγ₀.ne', ht.ne']
    have hmul_ρ := mul_le_mul_of_nonneg_left hρ_div (show 0 ≤ p * c₀ / 4 by positivity)
    rw [hρ_id]; ring_nf at hmul_ρ ⊢; linarith
  have hG_mid : (m / (t * (1 + m ^ 2 + u ^ 2) ^ (1 / 4 : ℝ))) ^ p *
      Real.exp (-p * u * (saddlePhase q δ z₀ - saddlePhase q δ (m / u))) ≤
      saddleGaussPref q p * t ^ (saddleTimeExp p - 1 / 2) *
        Real.exp (-(p * c₀ / 2) * ((m - z₀ * u) ^ 2 / u)) := by
    by_cases hp_lt : p < 2
    · have hm_le_zu : m ≤ (z₀ + 1) * u := by
        linarith [(abs_le.mp hmu).2, add_mul z₀ 1 u, one_mul u]
      have h1 : m / (t * (1 + m ^ 2 + u ^ 2) ^ (1 / 4 : ℝ)) ≤
          ((z₀ + 1) * γ₀ ^ (1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) :=
        (div_le_div₀ (by positivity) hm_le_zu (by positivity)
          (mul_le_mul_of_nonneg_left (h4_ge_u m) ht.le)).trans_eq (by
            rw [show ((z₀ + 1) * u) / (t * u ^ (1 / 2 : ℝ)) =
              (z₀ + 1) * (u / (t * u ^ (1 / 2 : ℝ))) by ring, hu_div]; ring)
      have hdiv_rpow : (m / (t * (1 + m ^ 2 + u ^ 2) ^ (1 / 4 : ℝ))) ^ p ≤
          saddleGaussPref q p * t ^ (saddleTimeExp p - 1 / 2) :=
        (Real.rpow_le_rpow (by positivity) h1 hp0.le).trans_eq (by
          rw [saddleGaussPref_def, ite_eq_left hp_lt, saddleTimeExp_of_lt_two hp_lt,
            Real.mul_rpow (by positivity) (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
          congr 2; ring)
      have hexp_le : Real.exp (-p * u * (saddlePhase q δ z₀ - saddlePhase q δ (m / u))) ≤
          Real.exp (-(p * c₀ / 2) * ((m - z₀ * u) ^ 2 / u)) := by
        refine Real.exp_le_exp.mpr ?_
        have hmul_ph := mul_le_mul_of_nonneg_left hph' hp0.le
        have hnn : 0 ≤ p * c₀ * ((m - z₀ * u) ^ 2 / u) := by positivity
        ring_nf at hmul_ph hnn ⊢; linarith
      exact mul_le_mul hdiv_rpow hexp_le (Real.exp_pos _).le (by positivity)
    · have hp_eq : p = 2 := le_antisymm hp2 (le_of_not_gt hp_lt); subst hp_eq
      have hz0 : z₀ = 0 := by
        dsimp [z₀, δ]; rw [show (1 : ℝ) / 2 - 1 / 2 = 0 by norm_num, saddlePoint_zero]
      have hdiv_le : (m / (t * (1 + m ^ 2 + u ^ 2) ^ (1 / 4 : ℝ))) ^ (2 : ℝ) ≤
          (m ^ 2 / u) * t ^ (saddleTimeExp 2 - 1 / 2) := by
        have h1 := div_le_div_of_nonneg_left (show 0 ≤ m by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (h4_ge_u m) ht.le)
        rw [saddleTimeExp_two, Real.rpow_two (_ / _),
          show -(3 / 2 : ℝ) - 1 / 2 = -2 by norm_num, Real.rpow_neg ht.le, Real.rpow_two t]
        exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq
          (by rw [div_pow, mul_pow, husq]; ring)
      have hexp2 : (m ^ 2 / u) *
          Real.exp (-2 * u * (saddlePhase q δ z₀ - saddlePhase q δ (m / u))) ≤
          saddleGaussPref q 2 * Real.exp (-(2 * c₀ / 2) * ((m - z₀ * u) ^ 2 / u)) := by
        rw [saddleGaussPref_def, ite_eq_right hp_lt]; rw [hz0, zero_mul, sub_zero] at hph' ⊢
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by linarith : -2 * u * _ ≤ -2 * c₀ * (m ^ 2 / u))) (by positivity)).trans
          ((mul_exp_neg_two_mul_le hc₀).trans_eq (by dsimp [c₀, δ]; congr 2; ring))
      exact (mul_le_mul_of_nonneg_right hdiv_le (Real.exp_pos _).le).trans
        ((by ring : _ = t ^ (saddleTimeExp 2 - 1 / 2) * ((m ^ 2 / u) * _)).le.trans
          ((mul_le_mul_of_nonneg_left hexp2 (by positivity)).trans_eq (by ring)))
  exact (hG_mid.trans (mul_le_mul_of_nonneg_left hexp_half
    (show 0 ≤ saddleGaussPref q p * t ^ (saddleTimeExp p - 1 / 2) by positivity))).trans_eq
    (by ring)

private lemma saddle_tail_outer_le {q : ℕ} (hq : 2 ≤ q) {p : ℝ} (hp1 : 1 ≤ p)
    (hp2 : p ≤ 2) {t : ℝ} (hT : max 1 (1 / realSphericalEigenvalue q 0) ≤ t) (n : ℕ)
    (hum : treeDiffusivity q t <
      |((n + 1 : ℕ) : ℝ) - saddlePoint q (1 / p - 1 / 2) * treeDiffusivity q t|) :
    let γ₀ := realSphericalEigenvalue q 0; let δ := 1 / p - 1 / 2
    let z₀ := saddlePoint q δ; let c₀ := saddleCurv q δ; let u := treeDiffusivity q t
    let m : ℝ := ((n + 1 : ℕ) : ℝ)
    (m / (t * (1 + m ^ 2 + u ^ 2) ^ (1 / 4 : ℝ))) ^ p *
        Real.exp (-p * u * (saddlePhase q δ z₀ - saddlePhase q δ (m / u))) ≤
      (1 + z₀) ^ 2 * (4 / (p * c₀)) ^ 2 * Real.exp (-(p * c₀ * γ₀ / 4) * t) *
        t ^ (saddleTimeExp p) * Real.exp (-(p * c₀ / 4) * |m - z₀ * u|) := by
  intro γ₀ δ z₀ c₀ u m; have hp0 : 0 < p := by linarith
  obtain ⟨ht1, ht, hu, -, -, -⟩ := treeDiffusivity_large_setup (q := q) (by omega) hT
  have hu_pos : 0 < u := hu; have hu_eq : u = γ₀ * t := treeDiffusivity_def q t
  have hum' : u < |m - z₀ * u| := hum
  have hδ : 0 ≤ δ := sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) hp2)
  obtain ⟨hz₀_nn, hc₀, -⟩ := saddlePoint_eta_and_sqrt hq hδ
  have hconc := saddlePhase_concavity_bounds hq hδ (m / u); dsimp only at hconc
  have hsub_div : m / u - z₀ = (m - z₀ * u) / u := by
    rw [eq_comm, sub_div, mul_div_cancel_right₀ _ hu_pos.ne']
  have hz_ge1 : 1 ≤ |m / u - z₀| := by
    rw [hsub_div, abs_div, abs_of_pos hu_pos]; exact (one_le_div hu_pos).mpr hum'.le
  have hph' : c₀ * |m - z₀ * u| ≤ u * (saddlePhase q δ z₀ - saddlePhase q δ (m / u)) :=
    (by rw [hsub_div, abs_div, abs_of_pos hu_pos]; field_simp [hu_pos.ne'] :
      _ = u * (c₀ * |m / u - z₀|)).le.trans
      (mul_le_mul_of_nonneg_left (hconc.2.2 hz_ge1) hu_pos.le)
  have h4_ge1 : 1 ≤ (1 + m ^ 2 + u ^ 2) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith [sq_nonneg m, sq_nonneg u]) (by positivity)
  have hdiv_rpow : (m / (t * (1 + m ^ 2 + u ^ 2) ^ (1 / 4 : ℝ))) ^ p ≤
      (1 + z₀) ^ 2 * |m - z₀ * u| ^ 2 * t ^ (saddleTimeExp p) := by
    have h1 := div_le_div_of_nonneg_left (show 0 ≤ m by positivity) ht
      (le_mul_of_one_le_right ht.le h4_ge1)
    have hm1 : 1 ≤ m := by simp only [m]; exact_mod_cast Nat.succ_pos n
    have hmp : m ^ p ≤ m ^ 2 :=
      (Real.rpow_le_rpow_of_exponent_le hm1 hp2).trans_eq (Real.rpow_two m)
    have hm_abs : m ≤ (1 + z₀) * |m - z₀ * u| := by
      linarith [le_abs_self (m - z₀ * u), mul_le_mul_of_nonneg_left hum'.le hz₀_nn,
        add_mul (1 : ℝ) z₀ |m - z₀ * u|, one_mul |m - z₀ * u|]
    have hmsq : m ^ 2 ≤ (1 + z₀) ^ 2 * |m - z₀ * u| ^ 2 :=
      (pow_le_pow_left₀ (by positivity) hm_abs 2).trans_eq (mul_pow _ _ 2)
    have ht_le : (t ^ p)⁻¹ ≤ t ^ (saddleTimeExp p) := by
      rw [← Real.rpow_neg ht.le]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by rw [saddleTimeExp_def]; split_ifs <;> linarith)
    exact ((Real.rpow_le_rpow (by positivity) h1 hp0.le).trans_eq (by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr ht.le),
        Real.inv_rpow ht.le])).trans ((mul_le_mul (hmp.trans hmsq) ht_le
          (by positivity) (by positivity)).trans_eq (by ring))
  have hph_exp : |m - z₀ * u| ^ 2 *
      Real.exp (-p * u * (saddlePhase q δ z₀ - saddlePhase q δ (m / u))) ≤
      (4 / (p * c₀)) ^ 2 * Real.exp (-(p * c₀ * γ₀ / 4) * t) *
        Real.exp (-(p * c₀ / 4) * |m - z₀ * u|) := by
    rw [mul_assoc ((4 / (p * c₀)) ^ 2)]
    have hmul_p := mul_le_mul_of_nonneg_left hph' hp0.le
    have hsq_exp := sq_mul_exp_neg_two_mul_le (b := p * c₀ / 2) (by positivity)
      (abs_nonneg (m - z₀ * u))
    rw [div_div_eq_mul_div, show (2 : ℝ) * 2 = 4 by norm_num] at hsq_exp
    refine (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith : -p * u * _ ≤ -2 * (p * c₀ / 2) * |m - z₀ * u|))
      (sq_nonneg _)).trans (hsq_exp.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hmul_u := mul_lt_mul_of_pos_left hum' (mul_pos hp0 hc₀)
    nth_rw 1 [hu_eq] at hmul_u; ring_nf at hmul_u ⊢; linarith
  exact (mul_le_mul_of_nonneg_right hdiv_rpow (Real.exp_pos _).le).trans
    ((by ring : _ = ((1 + z₀) ^ 2 * t ^ (saddleTimeExp p)) *
      (|m - z₀ * u| ^ 2 * Real.exp (-p * u * _))).le.trans
      ((mul_le_mul_of_nonneg_left hph_exp (by positivity)).trans_eq (by ring)))

/-- Pointwise Gaussian-core plus exponential-tail upper bound on
$q^n (\mathrm{vertexXiRate}(q, t, n))^p$ for indices at distance $\ge \rho$ from the saddle
center $z_0 u$ (`2 ≤ q`, `1 ≤ p ≤ 2`, `t ≥ max 1 (1 / γ(0))`, `0 ≤ ρ`). -/
theorem saddle_tail_pointwise_le {q : ℕ} (hq : 2 ≤ q) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    {t : ℝ} (hT : max 1 (1 / realSphericalEigenvalue q 0) ≤ t) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (n : ℕ)
    (hn : ρ ≤ |((n + 1 : ℕ) : ℝ) - saddlePoint q (1 / p - 1 / 2) * treeDiffusivity q t|) :
    let γ₀ := realSphericalEigenvalue q 0; let δ := 1 / p - 1 / 2
    let z₀ := saddlePoint q δ; let c₀ := saddleCurv q δ; let u := treeDiffusivity q t
    let E := Real.exp (-p * heatDecayRate q p * t)
    (q : ℝ) ^ (n : ℝ) * (vertexXiRate q t n) ^ p ≤
      ((q : ℝ) ^ (-p * δ) * saddleGaussPref q p *
          Real.exp (-(p * c₀ / (4 * γ₀)) * (ρ / t ^ (1 / 2 : ℝ)) ^ 2) *
          t ^ (saddleTimeExp p - 1 / 2) * E) *
        Real.exp (-(p * c₀ / 4) * ((n : ℝ) - (z₀ * u - 1)) ^ 2 / u) +
      ((q : ℝ) ^ (-p * δ) * (1 + z₀) ^ 2 * (4 / (p * c₀)) ^ 2 *
          Real.exp (-(p * c₀ * γ₀ / 4) * t) * (t ^ (saddleTimeExp p) * E)) *
        Real.exp (-(p * c₀ / 4) * |(n : ℝ) - (z₀ * u - 1)|) := by
  intro γ₀ δ z₀ c₀ u E; have hp0 : 0 < p := by linarith
  have _hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨_, ht, -, -, -, -⟩ := treeDiffusivity_large_setup (q := q) (by omega) hT
  have hc_G : 0 < saddleGaussPref q p := saddleGaussPref_pos (by omega) hp0
  have _hE : 0 < E := Real.exp_pos _; set m : ℝ := ((n + 1 : ℕ) : ℝ)
  have hm_sub : (n : ℝ) - (z₀ * u - 1) = m - z₀ * u := by simp only [m]; push_cast; ring
  rw [qpow_mul_vertexXiRate_rpow hq hp1 hp2 ht n, hm_sub]
  by_cases hmu : |m - z₀ * u| ≤ u
  · have hcore := saddle_tail_core_le hq hp1 hp2 hT hρ n hn hmu; dsimp only at hcore
    exact (((by ring : _ = (q : ℝ) ^ (-p * δ) * E * (_ ^ p * Real.exp _)).le.trans
      (mul_le_mul_of_nonneg_left hcore (by positivity))).trans_eq (by ring)).trans
        (le_add_of_nonneg_right (by positivity))
  · have houter := saddle_tail_outer_le hq hp1 hp2 hT n (lt_of_not_ge hmu); dsimp only at houter
    exact (((by ring : _ = (q : ℝ) ^ (-p * δ) * E * (_ ^ p * Real.exp _)).le.trans
      (mul_le_mul_of_nonneg_left houter (by positivity))).trans_eq (by ring)).trans
        (le_add_of_nonneg_left (by positivity))
end ProbabilityTheory
