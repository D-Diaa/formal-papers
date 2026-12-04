module

public import PaperLib.Probability.RandomWalk.LatticeWalk.Vandermonde

/-!
# Planar Heat-Kernel Bounds and Rotated Binomial Factorization

Building on the `d`-dimensional simple symmetric lattice walk `latticeWalk d` and its planar
Vandermonde return identity in `PaperLib.Probability.RandomWalk.LatticeWalk.Vandermonde`, we
establish uniform off-diagonal Cauchy–Schwarz dominance across all dimensions `d ≥ 1` and `2 / m`
planar heat-kernel upper bounds, construct the exact `45°` rotated step equivalence factoring
`latticeWalk 2` into two independent one-dimensional `integerWalk (1 / 2)` factors, and prove
elementary Stirling-free binomial and planar Gaussian heat-kernel lower bounds in the diffusive
bulk together with concrete positive and parity-obstruction witnesses.

## Main declarations

- `TauCeti.Probability.latticeWalk_pow_two_mul_apply_singleton_le_diag`,
  `TauCeti.Probability.latticeWalk_pow_apply_singleton_le`: uniform off-diagonal transition bounds
  dominated by the even-time return probability `(latticeWalk d ^ (2 * (m / 2))) 0 {0}`.
- `TauCeti.Probability.latticeWalk_two_pow_real_singleton_le_one_div_half_add_one`,
  `TauCeti.Probability.latticeWalk_two_pow_real_singleton_le`: planar heat-kernel upper bounds
  `1 / ((m / 2 : ℕ) + 1)` and `2 / m` (`1 ≤ m`).
- `TauCeti.Probability.rotStepEquiv`,
  `TauCeti.Probability.latticeWalk_two_pow_apply_singleton_eq_integerWalk_mul`,
  `TauCeti.Probability.latticeWalk_two_pow_real_singleton_eq_integerWalk_mul`: `45°` rotated step
  bijection `(Fin 2 × Bool) ≃ Bool × Bool` and exact product factorization of `m`-step planar
  transition probabilities in terms of `integerWalk (1 / 2)`.
- `TauCeti.Probability.one_div_eight_mul_le_sq_choose_half_div_two_pow`,
  `TauCeti.Probability.choose_div_two_pow_ge_central_mul_exp`,
  `TauCeti.Probability.integerWalk_half_pow_real_singleton_ge`,
  `TauCeti.Probability.latticeWalk_two_pow_real_singleton_ge_exp`: elementary middle-binomial,
  local exponential binomial, 1D symmetric walk, and 2D planar Gaussian heat-kernel lower bounds.
- `TauCeti.Probability.latticeWalk_two_pow_seventeen_real_unit_ge_exp`,
  `TauCeti.Probability.latticeWalk_two_pow_two_real_unit_eq_zero`: concrete off-diagonal odd-time
  positive witness (`m = 17`) and bipartite parity-obstruction witness (`m = 2`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory
open scoped ENNReal Finset

namespace TauCeti.Probability

/-! ### Off-Diagonal Dominance and Planar Heat-Kernel Upper Bounds
(`\label{prop:rw-lattice-heat-upper}`) -/

section HeatUpper

/-- Even-time transition probabilities of `latticeWalk d` are uniformly bounded above by the
diagonal return probability `(latticeWalk d ^ (2 * n)) 0 {0}`. -/
theorem latticeWalk_pow_two_mul_apply_singleton_le_diag (d : ℕ) [NeZero d] (n : ℕ)
    (x y : Fin d → ℤ) :
    (latticeWalk d ^ (2 * n)) y {x} ≤ (latticeWalk d ^ (2 * n)) 0 {0} := by
  have henn_ck (u v : Fin d → ℤ) : (latticeWalk d ^ (2 * n)) u {v} =
      ∑' w : Fin d → ℤ, (latticeWalk d ^ n) u {w} * (latticeWalk d ^ n) v {w} := by
    rw [two_mul, Kernel.pow_add_apply_eq_lintegral _ _ _ _ (measurableSet_singleton v),
      lintegral_countable']
    exact tsum_congr fun w ↦ by rw [latticeWalk_pow_symm d n w v, mul_comm]
  have hck (u v : Fin d → ℤ) : ((latticeWalk d ^ (2 * n)) u).real {v} =
      ∑' w : Fin d → ℤ,
        ((latticeWalk d ^ n) u).real {w} * ((latticeWalk d ^ n) v).real {w} := by
    rw [measureReal_def, henn_ck u v, ENNReal.tsum_toReal_eq fun _ ↦
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    exact tsum_congr fun _ ↦ by rw [ENNReal.toReal_mul, measureReal_def, measureReal_def]
  have hsum_sq (u : Fin d → ℤ) :
      Summable (fun w : Fin d → ℤ ↦ ((latticeWalk d ^ n) u).real {w} ^ 2) := by
    have hne : (∑' w : Fin d → ℤ,
        (latticeWalk d ^ n) u {w} * (latticeWalk d ^ n) u {w}) ≠ ⊤ := by
      rw [← henn_ck u u]; exact measure_ne_top _ _
    exact (ENNReal.summable_toReal hne).congr fun _ ↦ by
      rw [ENNReal.toReal_mul, sq, measureReal_def]
  have hsum_prod :
      Summable (fun w : Fin d → ℤ ↦ ((latticeWalk d ^ n) y).real {w} *
        ((latticeWalk d ^ n) x).real {w}) :=
    ((hsum_sq y).add (hsum_sq x)).of_nonneg_of_le (fun _ ↦ by positivity) fun w ↦ by
      nlinarith [sq_nonneg (((latticeWalk d ^ n) y).real {w} - ((latticeWalk d ^ n) x).real {w})]
  have h2 : 2 * ∑' w : Fin d → ℤ,
        ((latticeWalk d ^ n) y).real {w} * ((latticeWalk d ^ n) x).real {w} ≤
      ∑' w : Fin d → ℤ,
        (((latticeWalk d ^ n) y).real {w} ^ 2 + ((latticeWalk d ^ n) x).real {w} ^ 2) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun w ↦ ?_) (hsum_prod.mul_left 2) ((hsum_sq y).add (hsum_sq x))
    nlinarith [sq_nonneg (((latticeWalk d ^ n) y).real {w} - ((latticeWalk d ^ n) x).real {w})]
  rw [(hsum_sq y).tsum_add (hsum_sq x)] at h2
  have hy_diag : ∑' w : Fin d → ℤ, ((latticeWalk d ^ n) y).real {w} ^ 2 =
      ((latticeWalk d ^ (2 * n)) 0).real {0} := by
    simp_rw [sq, ← hck y y, measureReal_def, latticeWalk_pow_self_eq_zero]
  have hx_diag : ∑' w : Fin d → ℤ, ((latticeWalk d ^ n) x).real {w} ^ 2 =
      ((latticeWalk d ^ (2 * n)) 0).real {0} := by
    simp_rw [sq, ← hck x x, measureReal_def, latticeWalk_pow_self_eq_zero]
  have hreal_le : ((latticeWalk d ^ (2 * n)) y).real {x} ≤
      ((latticeWalk d ^ (2 * n)) 0).real {0} := by
    rw [hck y x]; linarith
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal_le

/-- Uniform `m`-step transition probability bound for `latticeWalk d` across all parities of `m`:
every transition mass `(latticeWalk d ^ m) y {x}` is bounded by the preceding even-time origin
return probability `(latticeWalk d ^ (2 * (m / 2))) 0 {0}`. -/
theorem latticeWalk_pow_apply_singleton_le (d : ℕ) [NeZero d] (m : ℕ) (y x : Fin d → ℤ) :
    (latticeWalk d ^ m) y {x} ≤ (latticeWalk d ^ (2 * (m / 2))) 0 {0} := by
  rcases (by omega : m = 2 * (m / 2) ∨ m = 1 + 2 * (m / 2)) with hm | hm
  · conv_lhs => rw [hm]
    exact latticeWalk_pow_two_mul_apply_singleton_le_diag d (m / 2) x y
  · conv_lhs => rw [hm]
    rw [Kernel.pow_add_apply_eq_lintegral _ 1 (2 * (m / 2)) y (measurableSet_singleton x), pow_one]
    calc ∫⁻ z, (latticeWalk d ^ (2 * (m / 2))) z {x} ∂latticeWalk d y
        ≤ ∫⁻ _z, (latticeWalk d ^ (2 * (m / 2))) 0 {0} ∂latticeWalk d y :=
          lintegral_mono fun z ↦ latticeWalk_pow_two_mul_apply_singleton_le_diag d (m / 2) x z
      _ = (latticeWalk d ^ (2 * (m / 2))) 0 {0} := by simp

/-- Planar `m`-step heat-kernel upper bound `1 / ((m / 2 : ℕ) + 1)` valid for all `m : ℕ` and all
`y, x : Fin 2 → ℤ`. -/
theorem latticeWalk_two_pow_real_singleton_le_one_div_half_add_one (m : ℕ) (y x : Fin 2 → ℤ) :
    ((latticeWalk 2 ^ m) y).real {x} ≤ 1 / ((m / 2 : ℕ) + 1 : ℝ) := by
  have hdiag : ((latticeWalk 2 ^ m) y).real {x} ≤
      ((latticeWalk 2 ^ (2 * (m / 2))) 0).real {0} := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (latticeWalk_pow_apply_singleton_le 2 m y x)
  exact hdiag.trans (latticeWalk_two_pow_two_mul_real_self_le_one_div_add_one (m / 2) 0)

/-- Planar `m`-step heat-kernel upper bound `2 / m` for `1 ≤ m` and all `y, x : Fin 2 → ℤ`. -/
theorem latticeWalk_two_pow_real_singleton_le {m : ℕ} (hm : 1 ≤ m) (y x : Fin 2 → ℤ) :
    ((latticeWalk 2 ^ m) y).real {x} ≤ 2 / (m : ℝ) := by
  refine (latticeWalk_two_pow_real_singleton_le_one_div_half_add_one m y x).trans ?_
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_le : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) + 1 : ℝ) := by
    exact_mod_cast (show m ≤ 2 * (m / 2 + 1) by omega)
  rw [div_le_div_iff₀ (by positivity) hm_pos]
  linarith

end HeatUpper

/-! ### Exact 45° Rotated Binomial Factorization at `d = 2`
(`\label{prop:rw-planar-rotated-factorization}`) -/

section RotatedFactorization

/-- Equivalence `(Fin 2 × Bool) ≃ Bool × Bool` encoding the `45°` rotated coordinates
`(v 0 + v 1, v 0 - v 1)` of the four planar signed basis increments `± e₀, ± e₁`:
`(0, true) ↦ (true, true)`, `(0, false) ↦ (false, false)`, `(1, true) ↦ (true, false)`,
`(1, false) ↦ (false, true)`. -/
def rotStepEquiv : (Fin 2 × Bool) ≃ Bool × Bool where
  toFun p := (p.2, if p.1 = 0 then p.2 else !p.2)
  invFun q := (if q.1 == q.2 then 0 else 1, q.1)
  left_inv := by rintro ⟨i, b⟩; fin_cases i <;> cases b <;> rfl
  right_inv := by rintro ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> rfl

/-- Definitional expansion of `rotStepEquiv`. -/
theorem rotStepEquiv_def :
    rotStepEquiv =
      { toFun := fun p ↦ (p.2, if p.1 = 0 then p.2 else !p.2)
        invFun := fun q ↦ (if q.1 == q.2 then 0 else 1, q.1)
        left_inv := by rintro ⟨i, b⟩; fin_cases i <;> cases b <;> rfl
        right_inv := by rintro ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> rfl } := by
  apply Equiv.ext; intro p; rfl

/-- Forward evaluation formula for `rotStepEquiv`. -/
@[grind =]
theorem rotStepEquiv_apply (p : Fin 2 × Bool) :
    rotStepEquiv p = (p.2, if p.1 = 0 then p.2 else !p.2) := (rfl)

/-- Inverse evaluation formula for `rotStepEquiv`. -/
@[grind =]
theorem rotStepEquiv_symm_apply (q : Bool × Bool) :
    rotStepEquiv.symm q = (if q.1 == q.2 then 0 else 1, q.1) := (rfl)

/-- `rotStepEquiv` sends `+e₀ = (0, true)` to `(true, true)`. -/
@[simp, grind =]
theorem rotStepEquiv_zero_true : rotStepEquiv (0, true) = (true, true) := (rfl)

/-- `rotStepEquiv` sends `-e₀ = (0, false)` to `(false, false)`. -/
@[simp, grind =]
theorem rotStepEquiv_zero_false : rotStepEquiv (0, false) = (false, false) := (rfl)

/-- `rotStepEquiv` sends `+e₁ = (1, true)` to `(true, false)`. -/
@[simp, grind =]
theorem rotStepEquiv_one_true : rotStepEquiv (1, true) = (true, false) := (rfl)

/-- `rotStepEquiv` sends `-e₁ = (1, false)` to `(false, true)`. -/
@[simp, grind =]
theorem rotStepEquiv_one_false : rotStepEquiv (1, false) = (false, true) := (rfl)

/-- Sum of coordinates of a planar signed basis increment equals the `±1` step encoded by
`(rotStepEquiv p).1`. -/
@[grind =]
theorem latticeSignedBasis_two_add_eq_rotStepEquiv (p : Fin 2 × Bool) :
    latticeSignedBasis 2 p 0 + latticeSignedBasis 2 p 1 =
      if (rotStepEquiv p).1 then 1 else -1 := by
  rcases p with ⟨i, b⟩
  fin_cases i <;> cases b <;> simp

/-- Difference of coordinates of a planar signed basis increment equals the `±1` step encoded by
`(rotStepEquiv p).2`. -/
@[grind =]
theorem latticeSignedBasis_two_sub_eq_rotStepEquiv (p : Fin 2 × Bool) :
    latticeSignedBasis 2 p 0 - latticeSignedBasis 2 p 1 =
      if (rotStepEquiv p).2 then 1 else -1 := by
  rcases p with ⟨i, b⟩
  fin_cases i <;> cases b <;> simp

private lemma bool_word_sum_eq_two_mul_card_sub {m : ℕ} (u : Fin m → Bool) :
    ∑ t : Fin m, (if u t then (1 : ℤ) else -1) =
      2 * (#{t : Fin m | u t = true} : ℤ) - (m : ℤ) := by
  let P : Finset (Fin m) := {t : Fin m | u t = true}
  change ∑ t : Fin m, (if u t then (1 : ℤ) else -1) = 2 * (#P : ℤ) - (m : ℤ)
  rw [← Finset.sum_add_sum_compl P]
  have hP : ∑ t ∈ P, (if u t then (1 : ℤ) else -1) = (#P : ℤ) := by
    have h1 : ∀ t ∈ P, (if u t then (1 : ℤ) else -1) = 1 := fun t ht ↦ by
      have hut : u t = true := (Finset.mem_filter.mp ht).2
      simp [hut]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_one]
  have hPc : ∑ t ∈ Pᶜ, (if u t then (1 : ℤ) else -1) = -(#(Pᶜ) : ℤ) := by
    have h2 : ∀ t ∈ Pᶜ, (if u t then (1 : ℤ) else -1) = -1 := fun t ht ↦ by
      have hut : u t ≠ true := by simpa [P] using ht
      simp [hut]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  have hcard := Finset.card_add_card_compl P
  rw [Fintype.card_fin] at hcard
  rw [hP, hPc]; omega

private lemma card_bool_words_eq_choose (m k : ℕ) :
    #{u : Fin m → Bool | #{t : Fin m | u t = true} = k} = m.choose k := by
  have hcard : #((Finset.univ : Finset (Fin m)).powersetCard k) = m.choose k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  apply Finset.card_bij (fun (u : Fin m → Bool) _ ↦ ({t : Fin m | u t = true} : Finset (Fin m)))
  · intro u hu
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hu).2⟩
  · intro u₁ _ u₂ _ h
    funext t
    have hmem : (t ∈ ({s : Fin m | u₁ s = true} : Finset _)) ↔
        (t ∈ ({s : Fin m | u₂ s = true} : Finset _)) := by rw [h]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact Bool.eq_iff_iff.mpr hmem
  · intro S hS
    classical
    refine ⟨fun t ↦ decide (t ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hflt : ({t : Fin m | decide (t ∈ S) = true} : Finset _) = S := by ext t; simp
      rw [hflt]; exact (Finset.mem_powersetCard.mp hS).2
    · ext t; simp

private lemma integerWalk_half_pow_apply_singleton_eq_card_words (m : ℕ) (a b : ℤ) :
    (integerWalk ⟨1 / 2, by norm_num⟩ ^ m) a {b} =
      (#{u : Fin m → Bool |
          a + ∑ t : Fin m, (if u t then (1 : ℤ) else -1) = b} : ℝ≥0∞) /
        (2 : ℝ≥0∞) ^ m := by
  by_cases hreach : ∃ k : ℕ, k ≤ m ∧ b = a + 2 * (k : ℤ) - (m : ℤ)
  · rcases hreach with ⟨k, hkm, rfl⟩
    rw [integerWalk_pow_apply_singleton]
    have hflt : ({u : Fin m → Bool |
        a + ∑ t : Fin m, (if u t then (1 : ℤ) else -1) =
          a + 2 * (k : ℤ) - (m : ℤ)} : Finset _) =
        ({u : Fin m → Bool | #{t : Fin m | u t = true} = k} : Finset _) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bool_word_sum_eq_two_mul_card_sub]
      omega
    rw [hflt, card_bool_words_eq_choose]
    have hpow : (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (m - k) = 1 / (2 : ℝ) ^ m := by
      have h1 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
      rw [h1, ← pow_add, Nat.add_sub_of_le hkm, one_div_pow, one_div]
    have hrw : (m.choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (m - k) =
        (m.choose k : ℝ) / (2 : ℝ) ^ m := by
      rw [mul_assoc, hpow, mul_one_div]
    change ENNReal.ofReal ((m.choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (m - k)) = _
    rw [hrw, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  · rw [integerWalk_pow_apply_singleton_eq_zero _ m a b hreach]
    have hempty : ({u : Fin m → Bool |
        a + ∑ t : Fin m, (if u t then (1 : ℤ) else -1) = b} : Finset _) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u _ hu
      apply hreach
      refine ⟨#{t : Fin m | u t = true}, ?_, ?_⟩
      · exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq
          (by rw [Finset.card_univ, Fintype.card_fin])
      · rw [bool_word_sum_eq_two_mul_card_sub] at hu; omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]

/-- Exact `45°` rotated factorization of `latticeWalk 2` in `ℝ≥0∞`: for every `m : ℕ` and all
`x, y : Fin 2 → ℤ`, the `m`-step planar transition probability factors as the product of two
symmetric one-dimensional `integerWalk (1 / 2)` transition probabilities in the rotated coordinates
`x 0 + x 1` and `x 0 - x 1`. -/
theorem latticeWalk_two_pow_apply_singleton_eq_integerWalk_mul (m : ℕ) (x y : Fin 2 → ℤ) :
    (latticeWalk 2 ^ m) x {y} =
      (integerWalk ⟨1 / 2, by norm_num⟩ ^ m) (x 0 + x 1) {y 0 + y 1} *
        (integerWalk ⟨1 / 2, by norm_num⟩ ^ m) (x 0 - x 1) {y 0 - y 1} := by
  rw [latticeWalk_pow_apply_singleton, integerWalk_half_pow_apply_singleton_eq_card_words,
    integerWalk_half_pow_apply_singleton_eq_card_words]
  let W : Finset (Fin m → Fin 2 × Bool) :=
    {w : Fin m → Fin 2 × Bool | x + ∑ t : Fin m, latticeSignedBasis 2 (w t) = y}
  let U₁ : Finset (Fin m → Bool) :=
    {u : Fin m → Bool | (x 0 + x 1) + ∑ t : Fin m, (if u t then (1 : ℤ) else -1) = y 0 + y 1}
  let U₂ : Finset (Fin m → Bool) :=
    {u : Fin m → Bool | (x 0 - x 1) + ∑ t : Fin m, (if u t then (1 : ℤ) else -1) = y 0 - y 1}
  change (#W : ℝ≥0∞) / (2 * (2 : ℝ≥0∞)) ^ m =
    ((#U₁ : ℝ≥0∞) / (2 : ℝ≥0∞) ^ m) * ((#U₂ : ℝ≥0∞) / (2 : ℝ≥0∞) ^ m)
  have hcard : #W = #U₁ * #U₂ := by
    rw [← Finset.card_product]
    apply Finset.card_bij
      (fun (w : Fin m → Fin 2 × Bool) _ ↦
        (fun t ↦ (rotStepEquiv (w t)).1, fun t ↦ (rotStepEquiv (w t)).2))
    · intro w hw
      have hwy : x + ∑ t : Fin m, latticeSignedBasis 2 (w t) = y := (Finset.mem_filter.mp hw).2
      have h0 : x 0 + ∑ t : Fin m, latticeSignedBasis 2 (w t) 0 = y 0 := by
        simpa [Finset.sum_apply] using congrFun hwy 0
      have h1 : x 1 + ∑ t : Fin m, latticeSignedBasis 2 (w t) 1 = y 1 := by
        simpa [Finset.sum_apply] using congrFun hwy 1
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      · have hsum : ∑ t : Fin m, (if (rotStepEquiv (w t)).1 then (1 : ℤ) else -1) =
            ∑ t : Fin m, latticeSignedBasis 2 (w t) 0 +
              ∑ t : Fin m, latticeSignedBasis 2 (w t) 1 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun t _ ↦
            (latticeSignedBasis_two_add_eq_rotStepEquiv (w t)).symm
        rw [hsum]; omega
      · have hdiff : ∑ t : Fin m, (if (rotStepEquiv (w t)).2 then (1 : ℤ) else -1) =
            ∑ t : Fin m, latticeSignedBasis 2 (w t) 0 -
              ∑ t : Fin m, latticeSignedBasis 2 (w t) 1 := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun t _ ↦
            (latticeSignedBasis_two_sub_eq_rotStepEquiv (w t)).symm
        rw [hdiff]; omega
    · intro w₁ _ w₂ _ heq
      funext t
      apply rotStepEquiv.injective
      exact Prod.ext (congrFun (Prod.mk.inj heq).1 t) (congrFun (Prod.mk.inj heq).2 t)
    · rintro ⟨u₁, u₂⟩ hu
      rcases Finset.mem_product.mp hu with ⟨hu₁, hu₂⟩
      have hu₁' : (x 0 + x 1) + ∑ t : Fin m, (if u₁ t then (1 : ℤ) else -1) = y 0 + y 1 :=
        (Finset.mem_filter.mp hu₁).2
      have hu₂' : (x 0 - x 1) + ∑ t : Fin m, (if u₂ t then (1 : ℤ) else -1) = y 0 - y 1 :=
        (Finset.mem_filter.mp hu₂).2
      let w : Fin m → Fin 2 × Bool := fun t ↦ rotStepEquiv.symm (u₁ t, u₂ t)
      have hw_rot (t : Fin m) : rotStepEquiv (w t) = (u₁ t, u₂ t) :=
        rotStepEquiv.apply_symm_apply (u₁ t, u₂ t)
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hsum : ∑ t : Fin m, latticeSignedBasis 2 (w t) 0 +
            ∑ t : Fin m, latticeSignedBasis 2 (w t) 1 =
            ∑ t : Fin m, (if u₁ t then (1 : ℤ) else -1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [latticeSignedBasis_two_add_eq_rotStepEquiv, hw_rot]
        have hdiff : ∑ t : Fin m, latticeSignedBasis 2 (w t) 0 -
            ∑ t : Fin m, latticeSignedBasis 2 (w t) 1 =
            ∑ t : Fin m, (if u₂ t then (1 : ℤ) else -1) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [latticeSignedBasis_two_sub_eq_rotStepEquiv, hw_rot]
        ext i
        fin_cases i <;>
        · simp only [Pi.add_apply, Finset.sum_apply, Fin.zero_eta, Fin.mk_one]
          omega
      · exact Prod.ext (funext fun t ↦ congrArg Prod.fst (hw_rot t))
          (funext fun t ↦ congrArg Prod.snd (hw_rot t))
  have hpow2_ne_zero : (2 : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  have hpow2_ne_top : (2 : ℝ≥0∞) ^ m ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [hcard, Nat.cast_mul, mul_pow, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl hpow2_ne_zero) (Or.inl hpow2_ne_top)]
  ring

/-- Real-valued (`Measure.real`) form of the `45°` rotated factorization of `latticeWalk 2`. -/
theorem latticeWalk_two_pow_real_singleton_eq_integerWalk_mul (m : ℕ) (x y : Fin 2 → ℤ) :
    ((latticeWalk 2 ^ m) x).real {y} =
      ((integerWalk ⟨1 / 2, by norm_num⟩ ^ m) (x 0 + x 1)).real {y 0 + y 1} *
        ((integerWalk ⟨1 / 2, by norm_num⟩ ^ m) (x 0 - x 1)).real {y 0 - y 1} := by
  rw [measureReal_def, measureReal_def, measureReal_def,
    latticeWalk_two_pow_apply_singleton_eq_integerWalk_mul, ENNReal.toReal_mul]

end RotatedFactorization

/-! ### Elementary Binomial and Planar Gaussian Heat-Kernel Lower Bounds
(`\label{thm:rw-planar-heat-lower}`) -/

section GaussianLower

/-- Elementary squared middle-binomial lower bound `1 / (8 * m) ≤ (m.choose (m / 2) / 2 ^ m) ^ 2`
for all `1 ≤ m`, valid uniformly across even and odd `m` without Stirling asymptotics. -/
theorem one_div_eight_mul_le_sq_choose_half_div_two_pow {m : ℕ} (hm : 1 ≤ m) :
    1 / (8 * (m : ℝ)) ≤ ((m.choose (m / 2) : ℝ) / 2 ^ m) ^ 2 := by
  rcases (by omega : m = 2 * (m / 2) ∨ m = 2 * (m / 2) + 1) with heven | hodd
  · set c := m / 2
    have hc : 1 ≤ c := by omega
    rw [heven]
    have h4 : (2 : ℝ) ^ (2 * c) = 4 ^ c := by rw [pow_mul]; norm_num
    rw [← Nat.centralBinom_eq_two_mul_choose, h4, ← latticeWalk_two_pow_two_mul_real_self c 0]
    refine le_trans ?_ (one_div_four_mul_le_latticeWalk_two_pow_two_mul_real_self hc 0)
    have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
    rw [Nat.cast_mul, Nat.cast_ofNat, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · set c := m / 2
    rw [hodd]
    have hpascal : (c + 1).centralBinom = 2 * (2 * c + 1).choose c := by
      have hsym : (2 * c + 1).choose (c + 1) = (2 * c + 1).choose c := by
        simpa [show 2 * c + 1 - c = c + 1 by omega] using
          Nat.choose_symm (by omega : c ≤ 2 * c + 1)
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (c + 1) = (2 * c + 1) + 1 by omega,
        Nat.choose_succ_succ, hsym, ← two_mul]
    have hbinom_real : ((2 * c + 1).choose c : ℝ) / 2 ^ (2 * c + 1) =
        ((c + 1).centralBinom : ℝ) / 4 ^ (c + 1) := by
      have hcast : (((c + 1).centralBinom : ℕ) : ℝ) = 2 * ((2 * c + 1).choose c : ℝ) := by
        exact_mod_cast hpascal
      have hpow : (4 : ℝ) ^ (c + 1) = 2 * 2 ^ (2 * c + 1) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, pow_succ']; ring
      rw [hcast, hpow, mul_div_mul_left _ _ two_ne_zero]
    rw [hbinom_real, ← latticeWalk_two_pow_two_mul_real_self (c + 1) 0]
    refine le_trans ?_ (one_div_four_mul_le_latticeWalk_two_pow_two_mul_real_self (by omega) 0)
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) c]

private lemma exp_neg_two_mul_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have hexp : 1 + 2 * t ≤ Real.exp (2 * t) := by
    linarith [Real.add_one_le_exp (2 * t)]
  have hquad : 1 ≤ (1 + 2 * t) * (1 - t) := by nlinarith
  have hmul : Real.exp (-2 * t) * Real.exp (2 * t) ≤ (1 - t) * Real.exp (2 * t) := by
    rw [← Real.exp_add, show -2 * t + 2 * t = (0 : ℝ) by ring, Real.exp_zero]
    exact hquad.trans (by nlinarith)
  exact le_of_mul_le_mul_right hmul (Real.exp_pos (2 * t))

private lemma choose_ge_central_mul_exp_of_half_le {m k : ℕ} (hm : 1 ≤ m) (hkm : k ≤ m)
    (hck : m / 2 ≤ k) (hu : 8 * (2 * (k : ℤ) - (m : ℤ)).natAbs ≤ m) :
    (m.choose (m / 2) : ℝ) *
        Real.exp (-4 * ((2 * (k : ℤ) - (m : ℤ) : ℤ) : ℝ) ^ 2 / (m : ℝ)) ≤
      (m.choose k : ℝ) := by
  set c := m / 2
  set s := k - c
  have hkc : k = c + s := (Nat.add_sub_of_le hck).symm
  have hs_le_abs : s ≤ (2 * (k : ℤ) - (m : ℤ)).natAbs := by omega
  have hs8 : 8 * s ≤ m := (Nat.mul_le_mul_left 8 hs_le_abs).trans hu
  have htelescope : ∀ j : ℕ, j ≤ s →
      (m.choose c : ℝ) * Real.exp (-2 * (j : ℝ) ^ 2 / ((c : ℝ) + 1)) ≤
        (m.choose (c + j) : ℝ) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hjs : j < s := Nat.lt_of_succ_le hj
      have hj_le : j ≤ s := hjs.le
      have hcj_lt : c + j < m := by omega
      have hpos : (0 : ℝ) < (m.choose (c + j) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hcj_lt.le)
      have hratio_nat : m.choose (c + j + 1) * (c + j + 1) =
          m.choose (c + j) * (m - (c + j)) :=
        Nat.choose_succ_right_eq m (c + j)
      have hratio : (m.choose (c + j + 1) : ℝ) / (m.choose (c + j) : ℝ) =
          ((m - (c + j) : ℕ) : ℝ) / ((c + j + 1 : ℕ) : ℝ) := by
        have hcast : ((m.choose (c + j + 1) * (c + j + 1) : ℕ) : ℝ) =
            ((m.choose (c + j) * (m - (c + j)) : ℕ) : ℝ) := congrArg Nat.cast hratio_nat
        rw [Nat.cast_mul, Nat.cast_mul] at hcast
        rw [div_eq_div_iff (ne_of_gt hpos) (by positivity)]
        linarith
      let t : ℝ := 1 - ((m - (c + j) : ℕ) : ℝ) / ((c + j + 1 : ℕ) : ℝ)
      have ht_eq : t = (2 * (c : ℝ) + 2 * (j : ℝ) + 1 - (m : ℝ)) /
          ((c : ℝ) + (j : ℝ) + 1) := by
        dsimp [t]
        rw [Nat.cast_sub hcj_lt.le]
        push_cast
        rw [one_sub_div (by positivity)]
        congr 1; ring
      have hc_two_le : 2 * (c : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 * c ≤ m by omega)
      have hm_le_odd : (m : ℝ) ≤ 2 * (c : ℝ) + 1 := by
        exact_mod_cast (show m ≤ 2 * c + 1 by omega)
      have ht0 : 0 ≤ t := by
        rw [ht_eq]
        exact div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
      have ht_upper : t ≤ (2 * (j : ℝ) + 1) / ((c : ℝ) + 1) := by
        rw [ht_eq]
        calc (2 * (c : ℝ) + 2 * (j : ℝ) + 1 - (m : ℝ)) / ((c : ℝ) + (j : ℝ) + 1)
            ≤ (2 * (j : ℝ) + 1) / ((c : ℝ) + (j : ℝ) + 1) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ ≤ (2 * (j : ℝ) + 1) / ((c : ℝ) + 1) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (by linarith [Nat.cast_nonneg (α := ℝ) j])
      have hbound_half : (2 * (j : ℝ) + 1) / ((c : ℝ) + 1) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hnat : (2 : ℝ) * (2 * (j : ℝ) + 1) ≤ (c : ℝ) + 1 := by
          exact_mod_cast (show 2 * (2 * j + 1) ≤ c + 1 by omega)
        linarith
      have hexp_step :
          Real.exp (-2 * ((2 * (j : ℝ) + 1) / ((c : ℝ) + 1))) ≤
            (m.choose (c + j + 1) : ℝ) / (m.choose (c + j) : ℝ) := by
        calc Real.exp (-2 * ((2 * (j : ℝ) + 1) / ((c : ℝ) + 1)))
            ≤ Real.exp (-2 * t) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ 1 - t := exp_neg_two_mul_le_one_sub ht0 (ht_upper.trans hbound_half)
          _ = (m.choose (c + j + 1) : ℝ) / (m.choose (c + j) : ℝ) := by
              dsimp [t]; rw [hratio]; ring
      have hexp_split :
          Real.exp (-2 * ((j + 1 : ℕ) : ℝ) ^ 2 / ((c : ℝ) + 1)) =
            Real.exp (-2 * (j : ℝ) ^ 2 / ((c : ℝ) + 1)) *
              Real.exp (-2 * ((2 * (j : ℝ) + 1) / ((c : ℝ) + 1))) := by
        rw [← Real.exp_add]
        congr 1; push_cast; ring
      rw [← Nat.add_assoc c j 1, hexp_split, ← mul_assoc]
      calc (m.choose c : ℝ) * Real.exp (-2 * (j : ℝ) ^ 2 / ((c : ℝ) + 1)) *
              Real.exp (-2 * ((2 * (j : ℝ) + 1) / ((c : ℝ) + 1)))
          ≤ (m.choose (c + j) : ℝ) *
              ((m.choose (c + j + 1) : ℝ) / (m.choose (c + j) : ℝ)) :=
            mul_le_mul (ih hj_le) hexp_step (Real.exp_nonneg _) (by positivity)
        _ = (m.choose (c + j + 1) : ℝ) := mul_div_cancel₀ _ (ne_of_gt hpos)
  have hs_sq : (s : ℝ) ^ 2 ≤ ((2 * (k : ℤ) - (m : ℤ) : ℤ) : ℝ) ^ 2 := by
    have hle_real : (s : ℝ) ≤ ((2 * (k : ℤ) - (m : ℤ)).natAbs : ℝ) := by exact_mod_cast hs_le_abs
    have hnatabs_sq : (((2 * (k : ℤ) - (m : ℤ)).natAbs : ℕ) : ℝ) ^ 2 =
        ((2 * (k : ℤ) - (m : ℤ) : ℤ) : ℝ) ^ 2 := by
      have hsq_int := congrArg (Int.cast (R := ℝ)) (Int.natAbs_pow_two (2 * (k : ℤ) - (m : ℤ)))
      simpa only [Int.cast_pow, Int.cast_natCast] using hsq_int
    rw [← hnatabs_sq]
    exact pow_le_pow_left₀ (Nat.cast_nonneg s) hle_real 2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hexp_cmp :
      -4 * ((2 * (k : ℤ) - (m : ℤ) : ℤ) : ℝ) ^ 2 / (m : ℝ) ≤
        -2 * (s : ℝ) ^ 2 / ((c : ℝ) + 1) := by
    have hm_le_two_c : (m : ℝ) ≤ 2 * ((c : ℝ) + 1) := by
      exact_mod_cast (show m ≤ 2 * (c + 1) by omega)
    have hpos_le :
        2 * (s : ℝ) ^ 2 / ((c : ℝ) + 1) ≤
          4 * ((2 * (k : ℤ) - (m : ℤ) : ℤ) : ℝ) ^ 2 / (m : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hm_pos]
      nlinarith [sq_nonneg ((2 * (k : ℤ) - (m : ℤ) : ℤ) : ℝ)]
    have hneg₁ : -4 * ((2 * (k : ℤ) - (m : ℤ) : ℤ) : ℝ) ^ 2 / (m : ℝ) =
        -(4 * ((2 * (k : ℤ) - (m : ℤ) : ℤ) : ℝ) ^ 2 / (m : ℝ)) := by ring
    have hneg₂ : -2 * (s : ℝ) ^ 2 / ((c : ℝ) + 1) =
        -(2 * (s : ℝ) ^ 2 / ((c : ℝ) + 1)) := by ring
    rw [hneg₁, hneg₂]; linarith
  calc (m.choose c : ℝ) * Real.exp (-4 * ((2 * (k : ℤ) - (m : ℤ) : ℤ) : ℝ) ^ 2 / (m : ℝ))
      ≤ (m.choose c : ℝ) * Real.exp (-2 * (s : ℝ) ^ 2 / ((c : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_cmp) (Nat.cast_nonneg _)
    _ ≤ (m.choose (c + s) : ℝ) := htelescope s le_rfl
    _ = (m.choose k : ℝ) := by rw [← hkc]

/-- Elementary Gaussian lower bound on normalized binomial probabilities `(m.choose k : ℝ) / 2 ^ m`
in the central window `8 * |2 * k - m| ≤ m`. -/
theorem choose_div_two_pow_ge_central_mul_exp {m k : ℕ} (hm : 1 ≤ m) (hkm : k ≤ m)
    (hu : 8 * (2 * (k : ℤ) - (m : ℤ)).natAbs ≤ m) :
    (m.choose (m / 2) : ℝ) / 2 ^ m *
        Real.exp (-4 * ((2 * (k : ℤ) - (m : ℤ) : ℤ) : ℝ) ^ 2 / (m : ℝ)) ≤
      (m.choose k : ℝ) / 2 ^ m := by
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
  by_cases hck : m / 2 ≤ k
  · exact choose_ge_central_mul_exp_of_half_le hm hkm hck hu
  · have hk' : m / 2 ≤ m - k := by omega
    have hneg : 2 * ((m - k : ℕ) : ℤ) - (m : ℤ) = -(2 * (k : ℤ) - (m : ℤ)) := by omega
    have hu' : 8 * (2 * ((m - k : ℕ) : ℤ) - (m : ℤ)).natAbs ≤ m := by
      rwa [hneg, Int.natAbs_neg]
    have hsq : ((2 * ((m - k : ℕ) : ℤ) - (m : ℤ) : ℤ) : ℝ) ^ 2 =
        ((2 * (k : ℤ) - (m : ℤ) : ℤ) : ℝ) ^ 2 := by
      rw [hneg, Int.cast_neg, neg_sq]
    have hmain := choose_ge_central_mul_exp_of_half_le hm (Nat.sub_le m k) hk' hu'
    rwa [hsq, Nat.choose_symm hkm] at hmain

/-- Elementary local Gaussian lower bound for `m`-step transition probabilities of the symmetric
1D walk `integerWalk (1 / 2)` whenever `m + (y - x)` is even and `8 * |y - x| ≤ m`. -/
theorem integerWalk_half_pow_real_singleton_ge {m : ℕ} (hm : 1 ≤ m) {x y : ℤ}
    (hpar : (2 : ℤ) ∣ (m : ℤ) + (y - x)) (hu : 8 * (y - x).natAbs ≤ m) :
    (m.choose (m / 2) : ℝ) / 2 ^ m *
        Real.exp (-4 * ((y - x : ℤ) : ℝ) ^ 2 / (m : ℝ)) ≤
      ((integerWalk ⟨1 / 2, by norm_num⟩ ^ m) x).real {y} := by
  rcases hpar with ⟨q, hq⟩
  have hq0 : 0 ≤ q := by omega
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hq0
  have hkm : k ≤ m := by omega
  have hy_eq : y = x + 2 * (k : ℤ) - (m : ℤ) := by omega
  have hdiff : y - x = 2 * (k : ℤ) - (m : ℤ) := by omega
  have hval : ((integerWalk ⟨1 / 2, by norm_num⟩ ^ m) x).real {y} =
      (m.choose k : ℝ) / 2 ^ m := by
    conv_lhs => rw [hy_eq]
    rw [measureReal_def, integerWalk_pow_apply_singleton]
    have hpow : (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (m - k) = 1 / 2 ^ m := by
      have h1 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
      rw [h1, ← pow_add, Nat.add_sub_of_le hkm, one_div_pow, one_div]
    have hrw : (m.choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (m - k) =
        (m.choose k : ℝ) / 2 ^ m := by
      rw [mul_assoc, hpow, mul_one_div]
    change (ENNReal.ofReal
      ((m.choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (m - k))).toReal = _
    rw [hrw, ENNReal.toReal_ofReal (by positivity)]
  rw [hval, hdiff]
  exact choose_div_two_pow_ge_central_mul_exp hm hkm (hdiff ▸ hu)

/-- Elementary local Gaussian heat-kernel lower bound for the planar lattice walk `latticeWalk 2`:
for `1 ≤ m`, compatible parity `2 ∣ m + (y 0 - x 0) + (y 1 - x 1)`, and `8 * ‖y - x‖₁ ≤ m`,
`((latticeWalk 2 ^ m) x).real {y} ≥ exp (-8 * ‖y - x‖₂² / m) / (8 * m)`. -/
theorem latticeWalk_two_pow_real_singleton_ge_exp {m : ℕ} (hm : 1 ≤ m) {x y : Fin 2 → ℤ}
    (hpar : (2 : ℤ) ∣ (m : ℤ) + (y 0 - x 0) + (y 1 - x 1))
    (hloc : 8 * ((y 0 - x 0).natAbs + (y 1 - x 1).natAbs) ≤ m) :
    Real.exp (-8 * (((y 0 - x 0 : ℤ) : ℝ) ^ 2 + ((y 1 - x 1 : ℤ) : ℝ) ^ 2) / (m : ℝ)) /
        (8 * (m : ℝ)) ≤
      ((latticeWalk 2 ^ m) x).real {y} := by
  let a : ℤ := y 0 - x 0
  let b : ℤ := y 1 - x 1
  have hsum_eq : (y 0 + y 1) - (x 0 + x 1) = a + b := by dsimp [a, b]; ring
  have hdiff_eq : (y 0 - y 1) - (x 0 - x 1) = a - b := by dsimp [a, b]; ring
  have hpar₁ : (2 : ℤ) ∣ (m : ℤ) + ((y 0 + y 1) - (x 0 + x 1)) := by
    rw [hsum_eq, ← add_assoc]; exact hpar
  have hpar₂ : (2 : ℤ) ∣ (m : ℤ) + ((y 0 - y 1) - (x 0 - x 1)) := by
    rcases hpar with ⟨q, hq⟩
    refine ⟨q - b, ?_⟩
    rw [hdiff_eq]; dsimp [a, b] at hq ⊢; linarith
  have hu₁ : 8 * ((y 0 + y 1) - (x 0 + x 1)).natAbs ≤ m := by
    rw [hsum_eq]
    exact (Nat.mul_le_mul_left 8 (Int.natAbs_add_le a b)).trans hloc
  have hu₂ : 8 * ((y 0 - y 1) - (x 0 - x 1)).natAbs ≤ m := by
    rw [hdiff_eq, sub_eq_add_neg]
    have htri : (a + -b).natAbs ≤ a.natAbs + b.natAbs := by
      simpa only [Int.natAbs_neg] using Int.natAbs_add_le a (-b)
    exact (Nat.mul_le_mul_left 8 htri).trans hloc
  have hg₁ := integerWalk_half_pow_real_singleton_ge hm hpar₁ hu₁
  have hg₂ := integerWalk_half_pow_real_singleton_ge hm hpar₂ hu₂
  rw [latticeWalk_two_pow_real_singleton_eq_integerWalk_mul]
  have hprod :
      ((m.choose (m / 2) : ℝ) / 2 ^ m) ^ 2 *
          Real.exp (-8 * (((a : ℝ) ^ 2 + (b : ℝ) ^ 2)) / (m : ℝ)) ≤
        ((integerWalk ⟨1 / 2, by norm_num⟩ ^ m) (x 0 + x 1)).real {y 0 + y 1} *
          ((integerWalk ⟨1 / 2, by norm_num⟩ ^ m) (x 0 - x 1)).real {y 0 - y 1} := by
    have hmul := mul_le_mul hg₁ hg₂ (by positivity) measureReal_nonneg
    refine le_trans (le_of_eq ?_) hmul
    rw [hsum_eq, hdiff_eq]
    have hpara :
        -4 * ((a + b : ℤ) : ℝ) ^ 2 / (m : ℝ) + -4 * ((a - b : ℤ) : ℝ) ^ 2 / (m : ℝ) =
          -8 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) / (m : ℝ) := by
      push_cast; ring
    have hexp_mul :
        Real.exp (-8 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) / (m : ℝ)) =
          Real.exp (-4 * ((a + b : ℤ) : ℝ) ^ 2 / (m : ℝ)) *
            Real.exp (-4 * ((a - b : ℤ) : ℝ) ^ 2 / (m : ℝ)) := by
      rw [← hpara, Real.exp_add]
    rw [hexp_mul]; ring
  refine le_trans ?_ hprod
  have hmid := one_div_eight_mul_le_sq_choose_half_div_two_pow hm
  have hexp_pos : 0 ≤ Real.exp (-8 * (((a : ℝ) ^ 2 + (b : ℝ) ^ 2)) / (m : ℝ)) :=
    Real.exp_nonneg _
  calc Real.exp (-8 * (((a : ℝ) ^ 2 + (b : ℝ) ^ 2)) / (m : ℝ)) / (8 * (m : ℝ))
      = 1 / (8 * (m : ℝ)) * Real.exp (-8 * (((a : ℝ) ^ 2 + (b : ℝ) ^ 2)) / (m : ℝ)) := by ring
    _ ≤ ((m.choose (m / 2) : ℝ) / 2 ^ m) ^ 2 *
          Real.exp (-8 * (((a : ℝ) ^ 2 + (b : ℝ) ^ 2)) / (m : ℝ)) :=
        mul_le_mul_of_nonneg_right hmid hexp_pos

end GaussianLower

/-! ### Off-Diagonal Positive and Parity-Obstruction Witnesses
(`\label{rem:rw-planar-witnesses}`) -/

section Witnesses

/-- Positive off-diagonal odd-time witness at `m = 17`, `x = 0`, `y = ![1, 0]`: both the parity
and locality hypotheses of `latticeWalk_two_pow_real_singleton_ge_exp` hold, yielding the explicit
strictly positive lower bound `Real.exp (-8 / 17) / 136 ≤ ((latticeWalk 2 ^ 17) 0).real {![1, 0]}`.
-/
theorem latticeWalk_two_pow_seventeen_real_unit_ge_exp :
    Real.exp (-8 / 17) / 136 ≤ ((latticeWalk 2 ^ 17) 0).real {![1, 0]} ∧
      0 < ((latticeWalk 2 ^ 17) 0).real {![1, 0]} := by
  have hpar : (2 : ℤ) ∣ (17 : ℤ) + ((![1, 0] : Fin 2 → ℤ) 0 - (0 : Fin 2 → ℤ) 0) +
      ((![1, 0] : Fin 2 → ℤ) 1 - (0 : Fin 2 → ℤ) 1) := ⟨9, by decide⟩
  have hloc : 8 * (((![1, 0] : Fin 2 → ℤ) 0 - (0 : Fin 2 → ℤ) 0).natAbs +
      ((![1, 0] : Fin 2 → ℤ) 1 - (0 : Fin 2 → ℤ) 1).natAbs) ≤ 17 := by decide
  have hbound := latticeWalk_two_pow_real_singleton_ge_exp (by omega : 1 ≤ 17) hpar hloc
  have hsimp :
      Real.exp (-8 * (((((![1, 0] : Fin 2 → ℤ) 0 - (0 : Fin 2 → ℤ) 0 : ℤ) : ℝ) ^ 2 +
        (((![1, 0] : Fin 2 → ℤ) 1 - (0 : Fin 2 → ℤ) 1 : ℤ) : ℝ) ^ 2)) / ((17 : ℕ) : ℝ)) /
          (8 * ((17 : ℕ) : ℝ)) =
        Real.exp (-8 / 17) / 136 := by
    norm_num
  rw [hsimp] at hbound
  exact ⟨hbound, lt_of_lt_of_le (by positivity) hbound⟩

/-- Negative bipartite parity witness at `m = 2`, `x = 0`, `y = ![1, 0]`: the parity condition
fails (`¬ 2 ∣ 2 + 1 + 0`) and the `2`-step transition probability from `0` to `![1, 0]` vanishes.
-/
theorem latticeWalk_two_pow_two_real_unit_eq_zero :
    ¬ ((2 : ℤ) ∣ (2 : ℤ) + ((![1, 0] : Fin 2 → ℤ) 0 - (0 : Fin 2 → ℤ) 0) +
        ((![1, 0] : Fin 2 → ℤ) 1 - (0 : Fin 2 → ℤ) 1)) ∧
      ((latticeWalk 2 ^ 2) 0).real {![1, 0]} = 0 := by
  refine ⟨by decide, ?_⟩
  rw [latticeWalk_two_pow_real_singleton_eq_integerWalk_mul]
  have hzero : (integerWalk ⟨1 / 2, by norm_num⟩ ^ 2)
      ((0 : Fin 2 → ℤ) 0 + (0 : Fin 2 → ℤ) 1)
      {(![1, 0] : Fin 2 → ℤ) 0 + (![1, 0] : Fin 2 → ℤ) 1} = 0 := by
    apply integerWalk_pow_apply_singleton_eq_zero
    rintro ⟨k, hkm, hk⟩
    simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      at hk
    omega
  rw [measureReal_def, hzero, ENNReal.toReal_zero, zero_mul]

end Witnesses

end TauCeti.Probability
