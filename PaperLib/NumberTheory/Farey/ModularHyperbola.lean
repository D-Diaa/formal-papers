module

public import PaperLib.NumberTheory.Sieve.Kloosterman
public import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

import PaperLib.NumberTheory.Kloosterman.CompositeBound

/-!
# Modular Hyperbola Boxes and Kloosterman Box Discrepancy

This module formalizes rectangular lattice point counts on modular hyperbolas $x y \equiv c \pmod q$
and establishes the unconditional power-saving modular hyperbola box discrepancy estimate via
Estermann's composite Kloosterman bound (`Int.norm_kloostermanSum_le_card_divisors` from
`PaperLib.NumberTheory.Kloosterman.CompositeBound`), following:

- **Modular hyperbola boxes and cardinality**: `Int.hyperbolaBoxFinset` and `Int.hyperbolaBoxCard`
  counting $(x, y) \in \mathbb{Z}^2$ with $\lceil \alpha_1 \rceil \le x$,
  $x \le \lfloor \beta_1 \rfloor$, $\lceil \alpha_2 \rceil \le y \le \lfloor \beta_2 \rfloor$, and
  $x y \equiv c \pmod q$, together with empty-interval criteria and concrete witnesses modulo $5$.
- **Fourier orthogonality expansion**: `Int.hyperbolaBoxCard_eq_sum_kloostermanSum`, expressing
  `Int.hyperbolaBoxCard` for $q \ge 1$ and $\gcd(c, q) = 1$ via geometric exponential sums and
  `Int.kloostermanSum (-a) (-b * c) q` (without requiring $\alpha_j \le \beta_j$).
- **Interval lattice-point and exponential-cap estimates**: `Int.abs_card_Icc_ceil_floor_sub_le`,
  `Int.card_Icc_ceil_floor_le_add_one`, the shifted cap bound `Real.expSumCap_add_le`, the
  interval geometric-sum bridges `CircleMethod.norm_sum_Icc_ceil_floor_stdExp_le` and
  `CircleMethod.norm_sum_Icc_ceil_floor_stdExp_div_le`, and the divisor-grouped reciprocal cap
  bounds `Real.sum_Icc_expSumCap_div_le` and `Real.sum_filter_dvd_expSumCap_add_one_le`.
- **Conditional and unconditional box discrepancy bounds**: explicit logarithmic discrepancy bounds
  `Int.abs_hyperbolaBoxCard_sub_le_log_of_kloosterman_bound`, `Int.abs_hyperbolaBoxCard_sub_le_log`,
  and `Int.abs_hyperbolaBoxCard_neg_one_sub_le_log` ($\le 42\,\tau(q)^2 \sqrt{q}\,(\log q + 1)^2$),
  explicit power-saving constant `Real.hyperbolaDiscrepancyConst` (positive for $\varepsilon > 0$),
  conditional variants `Int.abs_hyperbolaBoxCard_sub_le_of_kloosterman_bound` and
  `Int.abs_hyperbolaBoxCard_neg_one_sub_le_of_kloosterman_bound`, unconditional power-saving
  theorems `Int.abs_hyperbolaBoxCard_sub_le` and `Int.abs_hyperbolaBoxCard_neg_one_sub_le` proving
  $|H_q(c; \alpha_1, \beta_1, \alpha_2, \beta_2) - \frac{\varphi(q)}{q^2}
  (\beta_1 - \alpha_1)(\beta_2 - \alpha_2)| \le C(\varepsilon)\, q^{1/2 + \varepsilon}$, and the
  summed divisor-moment estimates `Nat.sum_Icc_card_divisors_sq_mul_sqrt_mul_log_add_one_sq_le`
  and `Nat.sum_Icc_card_divisors_sq_mul_sqrt_mul_log_add_one_sq_le_mul_sqrt`
  ($\sum_{q=1}^Q \tau(q)^2 \sqrt{q}\,(\log q + 1)^2 \le Q^{3/2}(\log Q + 1)^6$).

## Main declarations

- `Int.hyperbolaBoxFinset`, `Int.hyperbolaBoxCard`
- `Int.hyperbolaBoxCard_eq_sum_kloostermanSum`
- `Int.abs_card_Icc_ceil_floor_sub_le`, `Int.card_Icc_ceil_floor_le_add_one`
- `Real.expSumCap_add_le`, `CircleMethod.norm_sum_Icc_ceil_floor_stdExp_le`,
  `CircleMethod.norm_sum_Icc_ceil_floor_stdExp_div_le`
- `Real.sum_Icc_expSumCap_div_le`, `Real.sum_filter_dvd_expSumCap_add_one_le`
- `Real.hyperbolaDiscrepancyConst`, `Real.hyperbolaDiscrepancyConst_pos`
- `Int.abs_hyperbolaBoxCard_sub_le_log_of_kloosterman_bound`,
  `Int.abs_hyperbolaBoxCard_sub_le_log`, `Int.abs_hyperbolaBoxCard_neg_one_sub_le_log`,
  `Int.abs_hyperbolaBoxCard_sub_le_of_kloosterman_bound`,
  `Int.abs_hyperbolaBoxCard_neg_one_sub_le_of_kloosterman_bound`,
  `Int.abs_hyperbolaBoxCard_sub_le`, `Int.abs_hyperbolaBoxCard_neg_one_sub_le`
- `Nat.sum_Icc_card_divisors_sq_mul_sqrt_mul_log_add_one_sq_le_mul_sqrt`,
  `Nat.sum_Icc_card_divisors_sq_mul_sqrt_mul_log_add_one_sq_le`
-/

@[expose] public section

/-! ### Modular Hyperbola Box and Counting Function -/

namespace Int

/-- The finite modular hyperbola box $\mathcal{H}_q(c; \alpha_1, \beta_1, \alpha_2, \beta_2)$ of
integer pairs $(x, y) \in \mathbb{Z}^2$ satisfying $\lceil \alpha_1 \rceil \le x \le \lfloor \beta_1
\rfloor$, $\lceil \alpha_2 \rceil \le y \le \lfloor \beta_2 \rfloor$, and $x y \equiv c \pmod q$. -/
noncomputable def hyperbolaBoxFinset (q : ℕ) (c : ℤ) (α₁ β₁ α₂ β₂ : ℝ) : Finset (ℤ × ℤ) :=
  (Finset.Icc ⌈α₁⌉ ⌊β₁⌋ ×ˢ Finset.Icc ⌈α₂⌉ ⌊β₂⌋).filter fun p ↦ p.1 * p.2 ≡ c [ZMOD q]

/-- Definitional unfolding of `Int.hyperbolaBoxFinset`. -/
lemma hyperbolaBoxFinset_def (q : ℕ) (c : ℤ) (α₁ β₁ α₂ β₂ : ℝ) :
    hyperbolaBoxFinset q c α₁ β₁ α₂ β₂ =
      (Finset.Icc ⌈α₁⌉ ⌊β₁⌋ ×ˢ Finset.Icc ⌈α₂⌉ ⌊β₂⌋).filter fun p ↦ p.1 * p.2 ≡ c [ZMOD q] :=
  rfl

/-- Membership characterization for `Int.hyperbolaBoxFinset`. -/
@[simp, grind =]
theorem mem_hyperbolaBoxFinset {q : ℕ} {c : ℤ} {α₁ β₁ α₂ β₂ : ℝ} {p : ℤ × ℤ} :
    p ∈ hyperbolaBoxFinset q c α₁ β₁ α₂ β₂ ↔
      ⌈α₁⌉ ≤ p.1 ∧ p.1 ≤ ⌊β₁⌋ ∧ ⌈α₂⌉ ≤ p.2 ∧ p.2 ≤ ⌊β₂⌋ ∧ p.1 * p.2 ≡ c [ZMOD q] := by
  simp [hyperbolaBoxFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_assoc]

/-- When $\lfloor \beta_1 \rfloor < \lceil \alpha_1 \rceil$, `Int.hyperbolaBoxFinset` is empty. -/
lemma hyperbolaBoxFinset_eq_empty_of_floor_lt_ceil_left {q : ℕ} {c : ℤ} {α₁ β₁ α₂ β₂ : ℝ}
    (h : ⌊β₁⌋ < ⌈α₁⌉) : hyperbolaBoxFinset q c α₁ β₁ α₂ β₂ = ∅ := by
  rw [hyperbolaBoxFinset_def, Finset.Icc_eq_empty (not_le_of_gt h), Finset.empty_product,
    Finset.filter_empty]

/-- When $\lfloor \beta_2 \rfloor < \lceil \alpha_2 \rceil$, `Int.hyperbolaBoxFinset` is empty. -/
lemma hyperbolaBoxFinset_eq_empty_of_floor_lt_ceil_right {q : ℕ} {c : ℤ} {α₁ β₁ α₂ β₂ : ℝ}
    (h : ⌊β₂⌋ < ⌈α₂⌉) : hyperbolaBoxFinset q c α₁ β₁ α₂ β₂ = ∅ := by
  rw [hyperbolaBoxFinset_def, Finset.Icc_eq_empty (not_le_of_gt h), Finset.product_empty,
    Finset.filter_empty]

/-- When $\beta_1 < \alpha_1$, `Int.hyperbolaBoxFinset` is empty. -/
lemma hyperbolaBoxFinset_empty_left {q : ℕ} {c : ℤ} {α₁ β₁ α₂ β₂ : ℝ} (h : β₁ < α₁) :
    hyperbolaBoxFinset q c α₁ β₁ α₂ β₂ = ∅ := by
  exact hyperbolaBoxFinset_eq_empty_of_floor_lt_ceil_left
    (by exact_mod_cast (Int.floor_le β₁).trans_lt (h.trans_le (Int.le_ceil α₁)))

/-- When $\beta_2 < \alpha_2$, `Int.hyperbolaBoxFinset` is empty. -/
lemma hyperbolaBoxFinset_empty_right {q : ℕ} {c : ℤ} {α₁ β₁ α₂ β₂ : ℝ} (h : β₂ < α₂) :
    hyperbolaBoxFinset q c α₁ β₁ α₂ β₂ = ∅ := by
  exact hyperbolaBoxFinset_eq_empty_of_floor_lt_ceil_right
    (by exact_mod_cast (Int.floor_le β₂).trans_lt (h.trans_le (Int.le_ceil α₂)))

/-- The modular hyperbola box counting function $H_q(c; \alpha_1, \beta_1, \alpha_2, \beta_2) :=
\#\mathcal{H}_q(c; \alpha_1, \beta_1, \alpha_2, \beta_2)$. -/
noncomputable def hyperbolaBoxCard (q : ℕ) (c : ℤ) (α₁ β₁ α₂ β₂ : ℝ) : ℕ :=
  (hyperbolaBoxFinset q c α₁ β₁ α₂ β₂).card

/-- Definitional unfolding of `Int.hyperbolaBoxCard`. -/
lemma hyperbolaBoxCard_def (q : ℕ) (c : ℤ) (α₁ β₁ α₂ β₂ : ℝ) :
    hyperbolaBoxCard q c α₁ β₁ α₂ β₂ = (hyperbolaBoxFinset q c α₁ β₁ α₂ β₂).card :=
  rfl

/-- When $\beta_1 < \alpha_1$, `Int.hyperbolaBoxCard` vanishes. -/
lemma hyperbolaBoxCard_eq_zero_of_lt_left {q : ℕ} {c : ℤ} {α₁ β₁ α₂ β₂ : ℝ} (h : β₁ < α₁) :
    hyperbolaBoxCard q c α₁ β₁ α₂ β₂ = 0 := by
  rw [hyperbolaBoxCard_def, hyperbolaBoxFinset_empty_left h, Finset.card_empty]

/-- When $\beta_2 < \alpha_2$, `Int.hyperbolaBoxCard` vanishes. -/
lemma hyperbolaBoxCard_eq_zero_of_lt_right {q : ℕ} {c : ℤ} {α₁ β₁ α₂ β₂ : ℝ} (h : β₂ < α₂) :
    hyperbolaBoxCard q c α₁ β₁ α₂ β₂ = 0 := by
  rw [hyperbolaBoxCard_def, hyperbolaBoxFinset_empty_right h, Finset.card_empty]

/-- Concrete membership witness $(2, 3) \in \mathcal{H}_5(1; 1, 4, 1, 4)$. -/
lemma two_three_mem_hyperbolaBoxFinset :
    ((2 : ℤ), (3 : ℤ)) ∈ hyperbolaBoxFinset 5 1 1 4 1 4 := by
  rw [mem_hyperbolaBoxFinset]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩

/-- Concrete non-membership witness $(2, 2) \notin \mathcal{H}_5(1; 1, 4, 1, 4)$. -/
lemma two_two_notMem_hyperbolaBoxFinset :
    ((2 : ℤ), (2 : ℤ)) ∉ hyperbolaBoxFinset 5 1 1 4 1 4 := by
  rw [mem_hyperbolaBoxFinset]; intro ⟨_, _, _, _, hmod⟩; revert hmod; decide

/-- Non-vacuity witness: `Int.hyperbolaBoxFinset 5 1 1 4 1 4` is nonempty. -/
theorem exists_mem_hyperbolaBoxFinset : ∃ p : ℤ × ℤ, p ∈ hyperbolaBoxFinset 5 1 1 4 1 4 :=
  ⟨(2, 3), two_three_mem_hyperbolaBoxFinset⟩

/-- Non-tautology witness: `ℤ × ℤ` contains pairs outside
`Int.hyperbolaBoxFinset 5 1 1 4 1 4`. -/
theorem exists_notMem_hyperbolaBoxFinset : ∃ p : ℤ × ℤ, p ∉ hyperbolaBoxFinset 5 1 1 4 1 4 :=
  ⟨(2, 2), two_two_notMem_hyperbolaBoxFinset⟩

/-- Positive count witness for `Int.hyperbolaBoxCard`. -/
theorem hyperbolaBoxCard_pos_witness : 0 < hyperbolaBoxCard 5 1 1 4 1 4 :=
  Finset.card_pos.mpr ⟨(2, 3), two_three_mem_hyperbolaBoxFinset⟩

/-! ### Fourier Orthogonality Expansion and Interval Bounds -/

private lemma isUnit_intCast_zmod_of_gcd_eq_one {c : ℤ} {q : ℕ} (hc : Int.gcd c q = 1) :
    IsUnit (c : ZMod q) := by
  have hcop : Int.gcd c (q : ℤ) = 1 := by simpa [Int.gcd, Int.natAbs_natCast] using hc
  rcases Int.isCoprime_iff_gcd_eq_one.mpr hcop with ⟨u, v, huv⟩
  refine IsUnit.of_mul_eq_one (u : ZMod q) ?_
  calc (c : ZMod q) * (u : ZMod q) = ((u * c + v * (q : ℤ) : ℤ) : ZMod q) := by
        push_cast; rw [ZMod.natCast_self, mul_zero, add_zero, mul_comm]
    _ = 1 := by rw [huv, Int.cast_one]

private lemma hyperbola_indicator_eq_sum_units {q : ℕ} [NeZero q] {c : ℤ}
    (hc : IsUnit (c : ZMod q)) (x y : ℤ) :
    (if x * y ≡ c [ZMOD q] then (1 : ℂ) else 0) =
      ∑ u : (ZMod q)ˣ,
        if (x : ZMod q) = (u : ZMod q) ∧ (y : ZMod q) = (c : ZMod q) * ↑u⁻¹ then
          (1 : ℂ)
        else 0 := by
  rcases hc with ⟨uc, huc⟩
  by_cases hmod : x * y ≡ c [ZMOD q]
  · rw [ite_eq_left hmod]
    have hxy : (x : ZMod q) * (y : ZMod q) = (c : ZMod q) := by
      simpa only [Int.cast_mul] using (ZMod.intCast_eq_intCast_iff (x * y) c q).mpr hmod
    have hx_unit : IsUnit (x : ZMod q) := by
      refine IsUnit.of_mul_eq_one ((y : ZMod q) * ↑uc⁻¹) ?_
      rw [← mul_assoc, hxy, ← huc, Units.mul_inv]
    rcases hx_unit with ⟨u₀, hu₀⟩
    have hy₀ : (y : ZMod q) = (c : ZMod q) * ↑u₀⁻¹ := by
      calc
        (y : ZMod q) = ↑u₀⁻¹ * ((u₀ : ZMod q) * (y : ZMod q)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ↑u₀⁻¹ * ((x : ZMod q) * (y : ZMod q)) := by rw [hu₀]
        _ = (c : ZMod q) * ↑u₀⁻¹ := by rw [hxy, mul_comm]
    have hsum :
        (∑ u : (ZMod q)ˣ,
            if (x : ZMod q) = (u : ZMod q) ∧ (y : ZMod q) = (c : ZMod q) * ↑u⁻¹ then
              (1 : ℂ)
            else 0) =
          if (x : ZMod q) = (u₀ : ZMod q) ∧ (y : ZMod q) = (c : ZMod q) * ↑u₀⁻¹ then
            (1 : ℂ)
          else 0 := by
      refine Finset.sum_eq_single u₀ (fun u _ hne ↦ ?_)
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))
      exact ite_eq_right fun h ↦ hne (Units.ext (h.1.symm.trans hu₀.symm))
    rw [hsum, ite_eq_left ⟨hu₀.symm, hy₀⟩]
  · rw [ite_eq_right hmod]
    symm
    refine Finset.sum_eq_zero fun u _ ↦ ite_eq_right fun ⟨hx_eq, hy_eq⟩ ↦ hmod ?_
    rw [← ZMod.intCast_eq_intCast_iff (x * y) c q, Int.cast_mul, hx_eq, hy_eq,
      ← mul_assoc, mul_comm (u : ZMod q) (c : ZMod q), mul_assoc, Units.mul_inv, mul_one]

private lemma zmod_eq_indicator_eq_sum {q : ℕ} [NeZero q] (z w : ZMod q) :
    (if z = w then (q : ℂ) else 0) =
      ∑ a : ZMod q, ZMod.stdExpChar q (z * a) * ZMod.stdExpChar q ((-a) * w) := by
  have hs := ZMod.sum_stdExpChar_mul q (z - w)
  simp only [sub_eq_zero] at hs
  rw [← hs]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sub_mul, sub_eq_add_neg, ZMod.stdExpChar_add]
  congr 2; ring

private lemma zmod_indicator_eq_sum_stdExpChar {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) (c x y : ℤ) :
    (if (x : ZMod q) = (u : ZMod q) ∧ (y : ZMod q) = (c : ZMod q) * ↑u⁻¹ then
        (q : ℂ) ^ 2
      else 0) =
      ∑ a : ZMod q, ∑ b : ZMod q,
        (ZMod.stdExpChar q ((x : ZMod q) * a) * ZMod.stdExpChar q ((y : ZMod q) * b)) *
          ZMod.stdExpChar q ((-a) * (u : ZMod q) + (-b * (c : ZMod q)) * ↑u⁻¹) := by
  have hprod_if :
      (if (x : ZMod q) = (u : ZMod q) ∧ (y : ZMod q) = (c : ZMod q) * ↑u⁻¹ then
          (q : ℂ) ^ 2
        else 0) =
        (if (x : ZMod q) = (u : ZMod q) then (q : ℂ) else 0) *
          (if (y : ZMod q) = (c : ZMod q) * ↑u⁻¹ then (q : ℂ) else 0) := by
    by_cases hx : (x : ZMod q) = (u : ZMod q) <;>
      by_cases hy : (y : ZMod q) = (c : ZMod q) * ↑u⁻¹ <;> simp [hx, hy, sq]
  rw [hprod_if, zmod_eq_indicator_eq_sum, zmod_eq_indicator_eq_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_assoc (-b) (c : ZMod q) ↑u⁻¹]
  calc
    (ZMod.stdExpChar q ((x : ZMod q) * a) * ZMod.stdExpChar q ((-a) * (u : ZMod q))) *
          (ZMod.stdExpChar q ((y : ZMod q) * b) * ZMod.stdExpChar q (-b * ((c : ZMod q) * ↑u⁻¹)))
      = (ZMod.stdExpChar q ((x : ZMod q) * a) * ZMod.stdExpChar q ((y : ZMod q) * b)) *
          (ZMod.stdExpChar q ((-a) * (u : ZMod q)) *
            ZMod.stdExpChar q (-b * ((c : ZMod q) * ↑u⁻¹))) := by ring
    _ = _ := by congr 1; rw [← ZMod.stdExpChar_add]

private lemma sum_zmod_eq_sum_range {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ a : ZMod q, f a) = ∑ a ∈ Finset.range q, f (a : ZMod q) := by
  symm
  refine Finset.sum_nbij (Nat.cast : ℕ → ZMod q) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    (fun _ _ ↦ rfl)
  · intro a₁ ha₁ a₂ ha₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at ha₁ ha₂
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt ha₂] at hv
  · intro a _
    exact ⟨a.val, Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt a)),
      ZMod.natCast_zmod_val a⟩

private lemma sum_Icc_stdExpChar_eq {q : ℕ} (I : Finset ℤ) (a : ℕ) :
    (∑ x ∈ I, ZMod.stdExpChar q ((x : ZMod q) * (a : ZMod q))) =
      ∑ x ∈ I, CircleMethod.stdExp ((a : ℝ) * x / q) := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show (x : ZMod q) * (a : ZMod q) = ((x * (a : ℤ) : ℤ) : ZMod q) by push_cast; ring,
    ZMod.stdExpChar_intCast]
  congr 1; push_cast; ring

/-- **Fourier orthogonality expansion** of `Int.hyperbolaBoxCard`: for every positive modulus
$q \ge 1$, every integer $c$ with $\gcd(c, q) = 1$, and all real endpoints
$\alpha_1, \beta_1, \alpha_2, \beta_2 \in \mathbb{R}$,
$H_q(c; \alpha_1, \beta_1, \alpha_2, \beta_2)
  = \frac{1}{q^2} \sum_{a = 0}^{q - 1} \sum_{b = 0}^{q - 1}
    \bigl(\sum_{x \in I_1} e(a x / q)\bigr)\bigl(\sum_{y \in I_2} e(b y / q)\bigr)
    S(-a, -b c; q)$. -/
theorem hyperbolaBoxCard_eq_sum_kloostermanSum {q : ℕ} {c : ℤ} (hq : 1 ≤ q)
    (hc : Int.gcd c q = 1) (α₁ β₁ α₂ β₂ : ℝ) :
    (hyperbolaBoxCard q c α₁ β₁ α₂ β₂ : ℂ) =
      (1 / (q : ℂ) ^ 2) *
        ∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q,
          (∑ x ∈ Finset.Icc ⌈α₁⌉ ⌊β₁⌋, CircleMethod.stdExp ((a : ℝ) * x / q)) *
            (∑ y ∈ Finset.Icc ⌈α₂⌉ ⌊β₂⌋, CircleMethod.stdExp ((b : ℝ) * y / q)) *
            kloostermanSum (-a) (-b * c) q := by
  have : NeZero q := ⟨by omega⟩
  have hq2_ne : (q : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  let I₁ : Finset ℤ := Finset.Icc ⌈α₁⌉ ⌊β₁⌋
  let I₂ : Finset ℤ := Finset.Icc ⌈α₂⌉ ⌊β₂⌋
  have hcard : (hyperbolaBoxCard q c α₁ β₁ α₂ β₂ : ℂ) =
      ∑ x ∈ I₁, ∑ y ∈ I₂, if x * y ≡ c [ZMOD q] then (1 : ℂ) else 0 := by
    rw [hyperbolaBoxCard_def, hyperbolaBoxFinset_def, Finset.card_filter, Nat.cast_sum]
    simpa [I₁, I₂] using Finset.sum_product (s := I₁) (t := I₂)
      (f := fun p : ℤ × ℤ ↦ if p.1 * p.2 ≡ c [ZMOD q] then (1 : ℂ) else 0)
  let g : ℤ → ℤ → ZMod q → ZMod q → (ZMod q)ˣ → ℂ := fun x y a b u ↦
    (ZMod.stdExpChar q ((x : ZMod q) * a) * ZMod.stdExpChar q ((y : ZMod q) * b)) *
      ZMod.stdExpChar q ((-a) * (u : ZMod q) + (-b * (c : ZMod q)) * ↑u⁻¹)
  have hscaled :
      (q : ℂ) ^ 2 * (hyperbolaBoxCard q c α₁ β₁ α₂ β₂ : ℂ) =
        ∑ x ∈ I₁, ∑ y ∈ I₂, ∑ u : (ZMod q)ˣ, ∑ a : ZMod q, ∑ b : ZMod q, g x y a b u := by
    rw [hcard, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hyperbola_indicator_eq_sum_units (isUnit_intCast_zmod_of_gcd_eq_one hc) x y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← zmod_indicator_eq_sum_stdExpChar u c x y]
    split_ifs <;> ring
  have hswap :
      (∑ x ∈ I₁, ∑ y ∈ I₂, ∑ u : (ZMod q)ˣ, ∑ a : ZMod q, ∑ b : ZMod q, g x y a b u) =
        ∑ a : ZMod q, ∑ b : ZMod q, ∑ x ∈ I₁, ∑ y ∈ I₂, ∑ u : (ZMod q)ˣ, g x y a b u := by
    calc
      ∑ x ∈ I₁, ∑ y ∈ I₂, ∑ u : (ZMod q)ˣ, ∑ a : ZMod q, ∑ b : ZMod q, g x y a b u
        = ∑ x ∈ I₁, ∑ y ∈ I₂, ∑ a : ZMod q, ∑ b : ZMod q, ∑ u : (ZMod q)ˣ, g x y a b u := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ x ∈ I₁, ∑ a : ZMod q, ∑ y ∈ I₂, ∑ b : ZMod q, ∑ u : (ZMod q)ˣ, g x y a b u :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a : ZMod q, ∑ x ∈ I₁, ∑ y ∈ I₂, ∑ b : ZMod q, ∑ u : (ZMod q)ˣ, g x y a b u :=
          Finset.sum_comm
      _ = ∑ a : ZMod q, ∑ b : ZMod q, ∑ x ∈ I₁, ∑ y ∈ I₂, ∑ u : (ZMod q)ˣ, g x y a b u := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  have hexpand :
      (q : ℂ) ^ 2 * (hyperbolaBoxCard q c α₁ β₁ α₂ β₂ : ℂ) =
        ∑ a : ZMod q, ∑ b : ZMod q,
          (∑ x ∈ I₁, ZMod.stdExpChar q ((x : ZMod q) * a)) *
            (∑ y ∈ I₂, ZMod.stdExpChar q ((y : ZMod q) * b)) *
            ∑ u : (ZMod q)ˣ,
              ZMod.stdExpChar q ((-a) * (u : ZMod q) + (-b * (c : ZMod q)) * ↑u⁻¹) := by
    rw [hscaled, hswap]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
  have hdiv := congrArg ((1 / (q : ℂ) ^ 2) * ·) hexpand
  rw [← mul_assoc, one_div_mul_cancel hq2_ne, one_mul] at hdiv
  rw [hdiv]; congr 1
  rw [sum_zmod_eq_sum_range]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sum_zmod_eq_sum_range]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hk_eq :
      (∑ u : (ZMod q)ˣ,
          ZMod.stdExpChar q ((-(a : ZMod q)) * (u : ZMod q) +
            (-(b : ZMod q) * (c : ZMod q)) * ↑u⁻¹)) =
        kloostermanSum (-a) (-b * c) q := by
    rw [kloostermanSum_eq_sum]
    exact Finset.sum_congr rfl fun u _ ↦ congrArg (ZMod.stdExpChar q) (by push_cast; ring)
  rw [sum_Icc_stdExpChar_eq I₁ a, sum_Icc_stdExpChar_eq I₂ b, hk_eq]

/-- Interval integer-point count discrepancy: whenever $\alpha \le \beta$,
$\lvert \#(\mathbb{Z} \cap [\lceil \alpha \rceil, \lfloor \beta \rfloor]) - (\beta - \alpha) \rvert
\le 1$. -/
theorem abs_card_Icc_ceil_floor_sub_le {α β : ℝ} (hαβ : α ≤ β) :
    |((Finset.Icc ⌈α⌉ ⌊β⌋).card : ℝ) - (β - α)| ≤ 1 := by
  have hceil_lt : (⌈α⌉ : ℝ) < α + 1 := Int.ceil_lt_add_one α
  have hle_ceil : α ≤ (⌈α⌉ : ℝ) := Int.le_ceil α
  have hsub_floor : β - 1 < (⌊β⌋ : ℝ) := Int.sub_one_lt_floor β
  have hfloor_le : (⌊β⌋ : ℝ) ≤ β := Int.floor_le β
  by_cases hne : ⌈α⌉ ≤ ⌊β⌋
  · have hcard : ((Finset.Icc ⌈α⌉ ⌊β⌋).card : ℝ) = (⌊β⌋ : ℝ) - (⌈α⌉ : ℝ) + 1 := by
      rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ ⌊β⌋ + 1 - ⌈α⌉)]
      push_cast; ring
    rw [hcard, abs_le]; constructor <;> linarith
  · rw [Finset.Icc_eq_empty hne, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (sub_nonneg.mpr hαβ)]
    have hlt_real : (⌊β⌋ : ℝ) + 1 ≤ (⌈α⌉ : ℝ) := by exact_mod_cast (by omega : ⌊β⌋ + 1 ≤ ⌈α⌉)
    linarith

/-- Interval integer-point upper bound: whenever $\beta - \alpha \le q$,
$\#(\mathbb{Z} \cap [\lceil \alpha \rceil, \lfloor \beta \rfloor]) \le q + 1$. -/
theorem card_Icc_ceil_floor_le_add_one {q : ℕ} {α β : ℝ} (hsub : β - α ≤ q) :
    (Finset.Icc ⌈α⌉ ⌊β⌋).card ≤ q + 1 := by
  by_cases hne : ⌈α⌉ ≤ ⌊β⌋
  · have hαβ : α ≤ β :=
      (Int.le_ceil α).trans ((by exact_mod_cast hne : (⌈α⌉ : ℝ) ≤ ⌊β⌋).trans (Int.floor_le β))
    have habs := abs_card_Icc_ceil_floor_sub_le hαβ
    rw [abs_le] at habs
    exact Nat.cast_le.mp (by push_cast; linarith [habs.2] :
      ((Finset.Icc ⌈α⌉ ⌊β⌋).card : ℝ) ≤ (q + 1 : ℕ))
  · rw [Finset.Icc_eq_empty hne, Finset.card_empty]; omega

end Int

namespace Real

/-- Shifted-cap inequality $\kappa(Y + Z, \beta) \le \kappa(Y, \beta) + Z$ for $Z \ge 0$. -/
theorem expSumCap_add_le (Y : ℝ) {Z : ℝ} (hZ : 0 ≤ Z) (β : ℝ) :
    expSumCap (Y + Z) β ≤ expSumCap Y β + Z := by
  by_cases h0 : distInt β = 0
  · simp [expSumCap_of_distInt_eq_zero h0]
  · have hpos : 0 < distInt β := lt_of_le_of_ne (distInt_nonneg β) (Ne.symm h0)
    rw [expSumCap_of_distInt_pos hpos, expSumCap_of_distInt_pos hpos, ← min_add_add_right]
    exact min_le_min_left (Y + Z) (le_add_of_nonneg_right hZ)

end Real

namespace CircleMethod

/-- Interval geometric-sum bound: whenever $\beta - \alpha \le Y$ with $Y \ge 0$,
$\bigl\Vert \sum_{x \in \mathbb{Z} \cap [\lceil \alpha \rceil, \lfloor \beta \rfloor]} e(x \gamma)
\bigr\Vert \le \kappa(Y, \gamma) + 1$. -/
theorem norm_sum_Icc_ceil_floor_stdExp_le {Y : ℝ} (hY : 0 ≤ Y) {α β : ℝ}
    (hsub : β - α ≤ Y) (γ : ℝ) :
    ‖∑ x ∈ Finset.Icc ⌈α⌉ ⌊β⌋, stdExp (x * γ)‖ ≤ Real.expSumCap Y γ + 1 := by
  by_cases hne : ⌈α⌉ ≤ ⌊β⌋
  · have hIcc : Finset.Icc ⌈α⌉ ⌊β⌋ = Finset.Ioc (⌈α⌉ - 1) ⌊β⌋ := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hIcc]
    have hle := norm_sum_Ioc_stdExp_le_expSumCap (by omega : ⌈α⌉ - 1 ≤ ⌊β⌋) γ
    have hlen : ((⌊β⌋ - (⌈α⌉ - 1) : ℤ) : ℝ) ≤ Y + 1 := by
      push_cast; linarith [Int.floor_le β, Int.le_ceil α]
    exact hle.trans
      ((Real.expSumCap_mono_left hlen γ).trans (Real.expSumCap_add_le Y zero_le_one γ))
  · rw [Finset.Icc_eq_empty hne, Finset.sum_empty, norm_zero]
    linarith [Real.expSumCap_nonneg hY γ]

/-- Specialization of `CircleMethod.norm_sum_Icc_ceil_floor_stdExp_le` to rational frequencies
$a / q$ for $q \ge 1$ and $\beta - \alpha \le q$. -/
theorem norm_sum_Icc_ceil_floor_stdExp_div_le {q : ℕ} (hq : 1 ≤ q) {α β : ℝ}
    (hsub : β - α ≤ q) (a : ℤ) :
    ‖∑ x ∈ Finset.Icc ⌈α⌉ ⌊β⌋, stdExp ((a : ℝ) * x / q)‖ ≤
      Real.expSumCap (q : ℝ) ((a : ℝ) / q) + 1 := by
  have hsum :
      (∑ x ∈ Finset.Icc ⌈α⌉ ⌊β⌋, stdExp ((a : ℝ) * x / q)) =
        ∑ x ∈ Finset.Icc ⌈α⌉ ⌊β⌋, stdExp ((x : ℝ) * ((a : ℝ) / q)) :=
    Finset.sum_congr rfl fun x _ ↦ by ring_nf
  rw [hsum]
  exact norm_sum_Icc_ceil_floor_stdExp_le (Nat.cast_pos.mpr hq).le hsub ((a : ℝ) / q)

end CircleMethod

namespace Real

/-- Reciprocal cap sum over reduced denominators: for every integer $m \ge 1$ and
$Y \in \mathbb{R}$, $\sum_{a = 1}^{m - 1} \kappa(Y, a / m) \le 2 m (\log m + 1)$. -/
theorem sum_Icc_expSumCap_div_le {m : ℕ} {Y : ℝ} (hm : 1 ≤ m) :
    ∑ a ∈ Finset.Icc 1 (m - 1), expSumCap Y ((a : ℝ) / m) ≤ 2 * (m : ℝ) * (log m + 1) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp
  · have hpt : ∀ a ∈ Finset.Icc 1 (m - 1),
        expSumCap Y ((a : ℝ) / m) ≤ (m : ℝ) / a + (m : ℝ) / ((m - a : ℕ) : ℝ) := by
      intro a ha
      rw [Finset.mem_Icc] at ha
      have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha.1
      have hma_pos : (0 : ℝ) < ((m - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hv_eq : ((m - a : ℕ) : ℝ) / m = 1 - (a : ℝ) / m := by
        rw [Nat.cast_sub (by omega : a ≤ m)]; field_simp [hm_pos.ne']
      obtain ⟨k, hk⟩ := exists_int_distInt_eq ((a : ℝ) / m)
      have hdist_ge : min ((a : ℝ) / m) (((m - a : ℕ) : ℝ) / m) ≤ distInt ((a : ℝ) / m) := by
        rw [hk]
        rcases le_or_gt k 0 with hk0 | hk1
        · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
          have hnn : 0 ≤ (a : ℝ) / m - k := by linarith [div_pos ha_pos hm_pos]
          exact (min_le_left _ _).trans (by rw [abs_of_nonneg hnn]; linarith)
        · have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
          have ha_lt : (a : ℝ) / m < 1 :=
            (div_lt_one hm_pos).mpr (by exact_mod_cast (by omega : a < m))
          exact (min_le_right _ _).trans
            (by rw [hv_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
      have hmin_pos : 0 < min ((a : ℝ) / m) (((m - a : ℕ) : ℝ) / m) :=
        lt_min (div_pos ha_pos hm_pos) (div_pos hma_pos hm_pos)
      have hmin_inv :
          (min ((a : ℝ) / m) (((m - a : ℕ) : ℝ) / m))⁻¹ ≤
            (m : ℝ) / a + (m : ℝ) / ((m - a : ℕ) : ℝ) := by
        rcases le_total ((a : ℝ) / m) (((m - a : ℕ) : ℝ) / m) with hle | hle
        · rw [min_eq_left hle, inv_div]
          exact le_add_of_nonneg_right (div_nonneg hm_pos.le hma_pos.le)
        · rw [min_eq_right hle, inv_div]
          exact le_add_of_nonneg_left (div_nonneg hm_pos.le ha_pos.le)
      exact (expSumCap_le_inv_distInt (Y := Y) (hmin_pos.trans_le hdist_ge)).trans
        ((inv_anti₀ hmin_pos hdist_ge).trans hmin_inv)
    have hflip :
        (∑ a ∈ Finset.Icc 1 (m - 1), (m : ℝ) / ((m - a : ℕ) : ℝ)) =
          ∑ a ∈ Finset.Icc 1 (m - 1), (m : ℝ) / a := by
      refine Finset.sum_nbij (fun a ↦ m - a) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
      · intro a₁ ha₁ a₂ ha₂ heq
        rw [Finset.mem_coe, Finset.mem_Icc] at ha₁ ha₂; dsimp only at heq; omega
      · intro b hb
        rw [Set.mem_image]; rw [Finset.mem_coe, Finset.mem_Icc] at hb
        exact ⟨m - b, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by omega⟩
    have hharm : ∑ a ∈ Finset.Icc 1 (m - 1), (a : ℝ)⁻¹ ≤ log m + 1 := by
      have hm1 : 1 ≤ m - 1 := by omega
      have hlog_le : log ((m - 1 : ℕ) : ℝ) ≤ log m :=
        log_le_log (Nat.cast_pos.mpr hm1) (by exact_mod_cast Nat.sub_le m 1)
      linarith [Nat.sum_Icc_inv_le_log_add_one hm1]
    calc
      ∑ a ∈ Finset.Icc 1 (m - 1), expSumCap Y ((a : ℝ) / m)
        ≤ ∑ a ∈ Finset.Icc 1 (m - 1), ((m : ℝ) / a + (m : ℝ) / ((m - a : ℕ) : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = 2 * (m : ℝ) * ∑ a ∈ Finset.Icc 1 (m - 1), (a : ℝ)⁻¹ := by
          rw [Finset.sum_add_distrib, hflip, ← two_mul]
          simp_rw [div_eq_mul_inv, ← Finset.mul_sum]; ring
      _ ≤ 2 * (m : ℝ) * (log m + 1) := mul_le_mul_of_nonneg_left hharm (by positivity)

/-- Divisor-grouped reciprocal cap sum: for every integer $q \ge 1$ and divisor $g \mid q$,
$\sum_{1 \le a \le q - 1,\, g \mid a} (\kappa(q, a / q) + 1) \le \frac{q}{g} (2 \log q + 3)$. -/
theorem sum_filter_dvd_expSumCap_add_one_le {q g : ℕ} (hq : 1 ≤ q) (hg_dvd : g ∣ q) :
    ∑ a ∈ (Finset.Icc 1 (q - 1)).filter (g ∣ ·), (expSumCap (q : ℝ) ((a : ℝ) / q) + 1) ≤
      (q : ℝ) / g * (2 * log q + 3) := by
  have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_dvd hq
  set m : ℕ := q / g
  have hgm : g * m = q := Nat.mul_div_cancel' hg_dvd
  have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hq hg_dvd) hg_pos
  have hgR_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbij :
      (∑ a ∈ (Finset.Icc 1 (q - 1)).filter (g ∣ ·), (expSumCap (q : ℝ) ((a : ℝ) / q) + 1)) =
        ∑ k ∈ Finset.Icc 1 (m - 1), (expSumCap (q : ℝ) ((k : ℝ) / m) + 1) := by
    refine (Finset.sum_nbij (fun k ↦ g * k) ?_ ?_ ?_ ?_).symm
    · intro k hk
      rw [Finset.mem_Icc] at hk; rw [Finset.mem_filter, Finset.mem_Icc]
      have hgk_lt : g * k < q :=
        (Nat.mul_le_mul_left g hk.2).trans_lt
          ((Nat.mul_lt_mul_of_pos_left (by omega) hg_pos).trans_eq hgm)
      exact ⟨⟨Nat.mul_pos hg_pos hk.1, by omega⟩, dvd_mul_right g k⟩
    · intro k₁ _ k₂ _ heq; exact Nat.eq_of_mul_eq_mul_left hg_pos heq
    · intro a ha
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha
      rcases ha.2 with ⟨k, rfl⟩
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at ha
      have hkm : k < m := by
        by_contra hge
        have : q ≤ g * k := hgm ▸ Nat.mul_le_mul_left g (by omega : m ≤ k); omega
      exact ⟨k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hk1, by omega⟩), rfl⟩
    · intro k _
      rw [show (((g * k : ℕ) : ℝ) / (q : ℝ)) = (k : ℝ) / m by
        rw [← hgm]; push_cast; field_simp [hgR_ne]]
  have hm_eq : (m : ℝ) = (q : ℝ) / g := by rw [← hgm]; push_cast; field_simp [hgR_ne]
  have hlog_le : log (m : ℝ) ≤ log (q : ℝ) :=
    log_le_log (Nat.cast_pos.mpr hm_pos) (by exact_mod_cast Nat.div_le_self q g)
  have hcard_le : ((Finset.Icc 1 (m - 1)).card : ℝ) ≤ m := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]; exact_mod_cast Nat.sub_le m 1
  rw [hbij, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← hm_eq]
  calc
    (∑ k ∈ Finset.Icc 1 (m - 1), expSumCap (q : ℝ) ((k : ℝ) / m)) +
        ((Finset.Icc 1 (m - 1)).card : ℝ)
      ≤ 2 * (m : ℝ) * (log m + 1) + (m : ℝ) :=
        add_le_add (sum_Icc_expSumCap_div_le (Y := (q : ℝ)) hm_pos) hcard_le
    _ = (m : ℝ) * (2 * log m + 3) := by ring
    _ ≤ (m : ℝ) * (2 * log q + 3) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)

end Real

/-! ### Explicit Discrepancy Constant and Conditional Hyperbola Box Discrepancy -/

namespace Real

/-- Explicit discrepancy constant $C(\varepsilon)$ for the modular hyperbola box discrepancy bound
at exponent $1/2 + \varepsilon$. -/
noncomputable def hyperbolaDiscrepancyConst (ε : ℝ) : ℝ :=
  3 + 4 * (Nat.divisorRpowBoundConst (ε / 3)) ^ 2 * (6 / ε + 3) +
    3 * Nat.divisorRpowBoundConst (ε / 3) * (6 / ε + 3) ^ 2

/-- Definitional unfolding of `Real.hyperbolaDiscrepancyConst`. -/
lemma hyperbolaDiscrepancyConst_def (ε : ℝ) :
    hyperbolaDiscrepancyConst ε =
      3 + 4 * (Nat.divisorRpowBoundConst (ε / 3)) ^ 2 * (6 / ε + 3) +
        3 * Nat.divisorRpowBoundConst (ε / 3) * (6 / ε + 3) ^ 2 :=
  rfl

/-- For every $\varepsilon > 0$, `Real.hyperbolaDiscrepancyConst ε` is strictly positive. -/
theorem hyperbolaDiscrepancyConst_pos {ε : ℝ} (hε : 0 < ε) :
    0 < hyperbolaDiscrepancyConst ε := by
  rw [hyperbolaDiscrepancyConst_def]
  have hC : 0 < Nat.divisorRpowBoundConst (ε / 3) :=
    Nat.divisorRpowBoundConst_pos (div_pos hε (by norm_num))
  have h1 : 0 < 6 / ε + 3 := by positivity
  exact add_pos (add_pos (by norm_num) (mul_pos (mul_pos (by norm_num) (pow_pos hC 2)) h1))
    (mul_pos (mul_pos (by norm_num) hC) (pow_pos h1 2))

end Real

namespace Int

private lemma log_le_inv_mul_rpow {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    Real.log x ≤ δ⁻¹ * x ^ δ := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos δ)
  rw [Real.log_rpow hx_pos] at h1
  have h2 : δ * Real.log x ≤ x ^ δ := by linarith
  calc
    Real.log x = δ⁻¹ * (δ * Real.log x) := by field_simp [hδ.ne']
    _ ≤ δ⁻¹ * x ^ δ := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hδ.le)

private lemma kloostermanSum_zero_zero_eq_totient {q : ℕ} (hq : 1 ≤ q) :
    kloostermanSum 0 0 q = (q.totient : ℂ) := by
  have : NeZero q := ⟨by omega⟩
  rw [kloostermanSum_eq_sum]
  simp only [Int.cast_zero, zero_mul, add_zero, ZMod.stdExpChar_zero, Finset.sum_const,
    Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one]

private lemma zero_freq_error_le {q : ℕ} (hq : 1 ≤ q) {α₁ β₁ α₂ β₂ : ℝ}
    (h1 : α₁ ≤ β₁) (h2 : α₂ ≤ β₂) (hl1 : β₁ - α₁ ≤ q) (hl2 : β₂ - α₂ ≤ q) :
    (q.totient : ℝ) / (q : ℝ) ^ 2 *
        |((Finset.Icc ⌈α₁⌉ ⌊β₁⌋).card : ℝ) * ((Finset.Icc ⌈α₂⌉ ⌊β₂⌋).card : ℝ) -
          (β₁ - α₁) * (β₂ - α₂)| ≤ 3 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have h1q : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let n₁ : ℝ := (Finset.Icc ⌈α₁⌉ ⌊β₁⌋).card
  let n₂ : ℝ := (Finset.Icc ⌈α₂⌉ ⌊β₂⌋).card
  have hc1 : |n₁ - (β₁ - α₁)| ≤ 1 := abs_card_Icc_ceil_floor_sub_le h1
  have hc2 : |n₂ - (β₂ - α₂)| ≤ 1 := abs_card_Icc_ceil_floor_sub_le h2
  have hn1 : n₁ ≤ (q : ℝ) + 1 := by
    dsimp [n₁]; exact_mod_cast card_Icc_ceil_floor_le_add_one hl1
  have hL2_nn : 0 ≤ β₂ - α₂ := sub_nonneg.mpr h2
  have hdiff : |n₁ * n₂ - (β₁ - α₁) * (β₂ - α₂)| ≤ 3 * (q : ℝ) := by
    calc
      |n₁ * n₂ - (β₁ - α₁) * (β₂ - α₂)|
        = |(n₁ - (β₁ - α₁)) * (β₂ - α₂) + n₁ * (n₂ - (β₂ - α₂))| := by congr 1; ring
      _ ≤ |n₁ - (β₁ - α₁)| * |β₂ - α₂| + |n₁| * |n₂ - (β₂ - α₂)| := by
          refine (abs_add_le _ _).trans_eq ?_; simp only [abs_mul]
      _ ≤ 1 * (q : ℝ) + ((q : ℝ) + 1) * 1 := by
          rw [abs_of_nonneg hL2_nn, abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ n₁)]
          exact add_le_add (mul_le_mul hc1 hl2 hL2_nn zero_le_one)
            (mul_le_mul hn1 hc2 (abs_nonneg _) (by positivity))
      _ ≤ 3 * (q : ℝ) := by linarith [h1q]
  have htot : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  calc
    (q.totient : ℝ) / (q : ℝ) ^ 2 * |n₁ * n₂ - (β₁ - α₁) * (β₂ - α₂)|
      ≤ ((q : ℝ) / (q : ℝ) ^ 2) * (3 * (q : ℝ)) :=
        mul_le_mul (div_le_div_of_nonneg_right htot (by positivity)) hdiff (abs_nonneg _)
          (by positivity)
    _ = 3 := by field_simp [hq_pos.ne']

private lemma boundary_axis_cap_sum_le {q : ℕ} (hq : 1 ≤ q) :
    (1 / (q : ℝ) ^ 2) *
        ∑ a ∈ Finset.Icc 1 (q - 1),
          (Real.expSumCap (q : ℝ) ((a : ℝ) / q) + 1) * ((q : ℝ) + 1) *
            ((q.divisors.card : ℝ) * Real.sqrt (Nat.gcd a q) * Real.sqrt q) ≤
      2 * (q.divisors.card : ℝ) ^ 2 * (2 * Real.log q + 3) * Real.sqrt q := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have h1q : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog_nn : 0 ≤ 2 * Real.log q + 3 := by linarith [Real.log_nonneg h1q]
  let w : ℕ → ℝ := fun a ↦ Real.expSumCap (q : ℝ) ((a : ℝ) / q) + 1
  have hw_nn : ∀ a, 0 ≤ w a := fun a ↦ add_nonneg (Real.expSumCap_nonneg hq_pos.le _) zero_le_one
  have hterm_le :
      (∑ a ∈ Finset.Icc 1 (q - 1),
          w a * ((q : ℝ) + 1) * ((q.divisors.card : ℝ) * Real.sqrt (Nat.gcd a q) * Real.sqrt q)) ≤
        (2 * (q : ℝ) * (q.divisors.card : ℝ) * Real.sqrt q) *
          ∑ a ∈ Finset.Icc 1 (q - 1), Real.sqrt (Nat.gcd a q) * w a := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hwa := hw_nn a
    have hq1_le : (q : ℝ) + 1 ≤ 2 * q := by linarith
    have hle : w a * ((q : ℝ) + 1) *
          ((q.divisors.card : ℝ) * Real.sqrt (Nat.gcd a q) * Real.sqrt q) ≤
        w a * (2 * (q : ℝ)) *
          ((q.divisors.card : ℝ) * Real.sqrt (Nat.gcd a q) * Real.sqrt q) := by gcongr
    exact hle.trans_eq (by ring)
  have hfiber :
      (∑ a ∈ Finset.Icc 1 (q - 1), Real.sqrt (Nat.gcd a q) * w a) =
        ∑ g ∈ q.divisors,
          ∑ a ∈ (Finset.Icc 1 (q - 1)).filter (fun a ↦ Nat.gcd a q = g),
            Real.sqrt (Nat.gcd a q) * w a := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun a _ ↦ ?_) _
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right a q, by omega⟩
  have hdiv_sum :
      (∑ g ∈ q.divisors,
          ∑ a ∈ (Finset.Icc 1 (q - 1)).filter (fun a ↦ Nat.gcd a q = g),
            Real.sqrt (Nat.gcd a q) * w a) ≤
        (q : ℝ) * (q.divisors.card : ℝ) * (2 * Real.log q + 3) := by
    calc
      ∑ g ∈ q.divisors,
          ∑ a ∈ (Finset.Icc 1 (q - 1)).filter (fun a ↦ Nat.gcd a q = g),
            Real.sqrt (Nat.gcd a q) * w a
        ≤ ∑ g ∈ q.divisors, Real.sqrt g * ((q : ℝ) / g * (2 * Real.log q + 3)) := by
          refine Finset.sum_le_sum fun g hg ↦ ?_
          have hcongr :
              (∑ a ∈ (Finset.Icc 1 (q - 1)).filter (fun a ↦ Nat.gcd a q = g),
                  Real.sqrt (Nat.gcd a q) * w a) =
                Real.sqrt g *
                  ∑ a ∈ (Finset.Icc 1 (q - 1)).filter (fun a ↦ Nat.gcd a q = g), w a := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
          rw [hcongr]
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          have hsub :
              (Finset.Icc 1 (q - 1)).filter (fun a ↦ Nat.gcd a q = g) ⊆
                (Finset.Icc 1 (q - 1)).filter (g ∣ ·) := by
            intro a ha; rw [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ha.2 ▸ Nat.gcd_dvd_left a q⟩
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ ↦ hw_nn a).trans
            (Real.sum_filter_dvd_expSumCap_add_one_le hq (Nat.dvd_of_mem_divisors hg))
      _ ≤ ∑ _g ∈ q.divisors, (q : ℝ) * (2 * Real.log q + 3) := by
          refine Finset.sum_le_sum fun g hg ↦ ?_
          have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hg) hq
          have hg_posR : (0 : ℝ) < g := Nat.cast_pos.mpr hg1
          have hsqrt_le : Real.sqrt g ≤ g := by
            nlinarith [Real.sq_sqrt hg_posR.le, show (1 : ℝ) ≤ g by exact_mod_cast hg1]
          rw [show Real.sqrt g * ((q : ℝ) / g * (2 * Real.log q + 3)) =
              (Real.sqrt g / g) * ((q : ℝ) * (2 * Real.log q + 3)) by ring]
          exact mul_le_of_le_one_left (by positivity) ((div_le_one hg_posR).mpr hsqrt_le)
      _ = (q : ℝ) * (q.divisors.card : ℝ) * (2 * Real.log q + 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  calc
    (1 / (q : ℝ) ^ 2) *
        ∑ a ∈ Finset.Icc 1 (q - 1),
          w a * ((q : ℝ) + 1) * ((q.divisors.card : ℝ) * Real.sqrt (Nat.gcd a q) * Real.sqrt q)
      ≤ (1 / (q : ℝ) ^ 2) *
          ((2 * (q : ℝ) * (q.divisors.card : ℝ) * Real.sqrt q) *
            ((q : ℝ) * (q.divisors.card : ℝ) * (2 * Real.log q + 3))) := by
        refine mul_le_mul_of_nonneg_left (hterm_le.trans ?_) (by positivity)
        rw [hfiber]; exact mul_le_mul_of_nonneg_left hdiv_sum (by positivity)
    _ = 2 * (q.divisors.card : ℝ) ^ 2 * (2 * Real.log q + 3) * Real.sqrt q := by
        field_simp [hq_pos.ne']

private lemma generic_freq_cap_sum_le {q : ℕ} (hq : 1 ≤ q) :
    (1 / (q : ℝ) ^ 2) *
        ∑ a ∈ Finset.Icc 1 (q - 1), ∑ b ∈ Finset.Icc 1 (q - 1),
          (Real.expSumCap (q : ℝ) ((a : ℝ) / q) + 1) *
            (Real.expSumCap (q : ℝ) ((b : ℝ) / q) + 1) *
            ((q.divisors.card : ℝ) * Real.sqrt (Nat.gcd (Nat.gcd a b) q) * Real.sqrt q) ≤
      3 * (q.divisors.card : ℝ) * (2 * Real.log q + 3) ^ 2 * Real.sqrt q := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have h1q : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog_nn : 0 ≤ 2 * Real.log q + 3 := by linarith [Real.log_nonneg h1q]
  let w : ℕ → ℝ := fun a ↦ Real.expSumCap (q : ℝ) ((a : ℝ) / q) + 1
  have hw_nn : ∀ a, 0 ≤ w a := fun a ↦ add_nonneg (Real.expSumCap_nonneg hq_pos.le _) zero_le_one
  let S := Finset.Icc 1 (q - 1) ×ˢ Finset.Icc 1 (q - 1)
  have hprod :
      (∑ a ∈ Finset.Icc 1 (q - 1), ∑ b ∈ Finset.Icc 1 (q - 1),
          w a * w b * ((q.divisors.card : ℝ) * Real.sqrt (Nat.gcd (Nat.gcd a b) q) * Real.sqrt q)) =
        ((q.divisors.card : ℝ) * Real.sqrt q) *
          ∑ p ∈ S, Real.sqrt (Nat.gcd (Nat.gcd p.1 p.2) q) * (w p.1 * w p.2) := by
    rw [Finset.mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hfiber :
      (∑ p ∈ S, Real.sqrt (Nat.gcd (Nat.gcd p.1 p.2) q) * (w p.1 * w p.2)) =
        ∑ g ∈ q.divisors,
          ∑ p ∈ S.filter (fun p ↦ Nat.gcd (Nat.gcd p.1 p.2) q = g),
            Real.sqrt (Nat.gcd (Nat.gcd p.1 p.2) q) * (w p.1 * w p.2) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun p _ ↦ ?_) _
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right (Nat.gcd p.1 p.2) q, by omega⟩
  have hdiv_sum :
      (∑ g ∈ q.divisors,
          ∑ p ∈ S.filter (fun p ↦ Nat.gcd (Nat.gcd p.1 p.2) q = g),
            Real.sqrt (Nat.gcd (Nat.gcd p.1 p.2) q) * (w p.1 * w p.2)) ≤
        3 * (q : ℝ) ^ 2 * (2 * Real.log q + 3) ^ 2 := by
    calc
      ∑ g ∈ q.divisors,
          ∑ p ∈ S.filter (fun p ↦ Nat.gcd (Nat.gcd p.1 p.2) q = g),
            Real.sqrt (Nat.gcd (Nat.gcd p.1 p.2) q) * (w p.1 * w p.2)
        ≤ ∑ g ∈ q.divisors,
            Real.sqrt g *
              (((q : ℝ) / g * (2 * Real.log q + 3)) * ((q : ℝ) / g * (2 * Real.log q + 3))) := by
          refine Finset.sum_le_sum fun g hg ↦ ?_
          have hcongr :
              (∑ p ∈ S.filter (fun p ↦ Nat.gcd (Nat.gcd p.1 p.2) q = g),
                  Real.sqrt (Nat.gcd (Nat.gcd p.1 p.2) q) * (w p.1 * w p.2)) =
                Real.sqrt g *
                  ∑ p ∈ S.filter (fun p ↦ Nat.gcd (Nat.gcd p.1 p.2) q = g), w p.1 * w p.2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
          rw [hcongr]
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          have hsub :
              S.filter (fun p ↦ Nat.gcd (Nat.gcd p.1 p.2) q = g) ⊆
                (Finset.Icc 1 (q - 1)).filter (g ∣ ·) ×ˢ
                  (Finset.Icc 1 (q - 1)).filter (g ∣ ·) := by
            intro p hp
            rw [Finset.mem_filter] at hp
            rcases Finset.mem_product.mp hp.1 with ⟨hp1, hp2⟩
            have hgd : g ∣ Nat.gcd p.1 p.2 := hp.2 ▸ Nat.gcd_dvd_left (Nat.gcd p.1 p.2) q
            exact Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨hp1, hgd.trans (Nat.gcd_dvd_left p.1 p.2)⟩,
               Finset.mem_filter.mpr ⟨hp2, hgd.trans (Nat.gcd_dvd_right p.1 p.2)⟩⟩
          have hfactor := Real.sum_filter_dvd_expSumCap_add_one_le hq (Nat.dvd_of_mem_divisors hg)
          have hfactor_nn : 0 ≤ ∑ a ∈ (Finset.Icc 1 (q - 1)).filter (g ∣ ·), w a :=
            Finset.sum_nonneg fun a _ ↦ hw_nn a
          calc
            ∑ p ∈ S.filter (fun p ↦ Nat.gcd (Nat.gcd p.1 p.2) q = g), w p.1 * w p.2
              ≤ ∑ p ∈ (Finset.Icc 1 (q - 1)).filter (g ∣ ·) ×ˢ
                    (Finset.Icc 1 (q - 1)).filter (g ∣ ·), w p.1 * w p.2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub
                  fun p _ _ ↦ mul_nonneg (hw_nn p.1) (hw_nn p.2)
            _ = (∑ a ∈ (Finset.Icc 1 (q - 1)).filter (g ∣ ·), w a) *
                  (∑ b ∈ (Finset.Icc 1 (q - 1)).filter (g ∣ ·), w b) := by
                rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
            _ ≤ ((q : ℝ) / g * (2 * Real.log q + 3)) * ((q : ℝ) / g * (2 * Real.log q + 3)) :=
                mul_le_mul hfactor hfactor hfactor_nn (by positivity)
      _ = ((q : ℝ) ^ 2 * (2 * Real.log q + 3) ^ 2) *
            ∑ g ∈ q.divisors, 1 / ((g : ℝ) * Real.sqrt g) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g hg ↦ ?_
          have hg_posR : (0 : ℝ) < g :=
            Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hg) hq)
          have hsq : Real.sqrt g * Real.sqrt g = g := Real.mul_self_sqrt hg_posR.le
          field_simp [hg_posR.ne', (Real.sqrt_pos.mpr hg_posR).ne']
          nlinarith
      _ ≤ ((q : ℝ) ^ 2 * (2 * Real.log q + 3) ^ 2) * 3 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsub : q.divisors ⊆ Finset.Icc 1 q := fun g hg ↦
            Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hg, Nat.divisor_le hg⟩
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
            (Real.sum_Icc_one_inv_mul_sqrt_le q)
      _ = 3 * (q : ℝ) ^ 2 * (2 * Real.log q + 3) ^ 2 := by ring
  calc
    (1 / (q : ℝ) ^ 2) *
        ∑ a ∈ Finset.Icc 1 (q - 1), ∑ b ∈ Finset.Icc 1 (q - 1),
          w a * w b * ((q.divisors.card : ℝ) * Real.sqrt (Nat.gcd (Nat.gcd a b) q) * Real.sqrt q)
      ≤ (1 / (q : ℝ) ^ 2) *
          (((q.divisors.card : ℝ) * Real.sqrt q) *
            (3 * (q : ℝ) ^ 2 * (2 * Real.log q + 3) ^ 2)) := by
        rw [hprod, hfiber]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv_sum (by positivity))
          (by positivity)
    _ = 3 * (q.divisors.card : ℝ) * (2 * Real.log q + 3) ^ 2 * Real.sqrt q := by
        field_simp [hq_pos.ne']

private lemma fourier_nonzero_freq_error_le {q : ℕ} (hq : 1 ≤ q) {c : ℤ} (hc : Int.gcd c q = 1)
    {α₁ β₁ α₂ β₂ : ℝ} (hl1 : β₁ - α₁ ≤ q) (hl2 : β₂ - α₂ ≤ q)
    (hkloos : ∀ a b : ℤ, ‖kloostermanSum a b q‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (Nat.gcd (Int.gcd a b) q) * Real.sqrt q) :
    ‖(1 / (q : ℂ) ^ 2) * ∑ a ∈ Finset.Icc 1 (q - 1),
          (∑ x ∈ Finset.Icc ⌈α₁⌉ ⌊β₁⌋, CircleMethod.stdExp ((a : ℝ) * x / q)) *
            ((Finset.Icc ⌈α₂⌉ ⌊β₂⌋).card : ℂ) * kloostermanSum (-a) 0 q‖ +
        ‖(1 / (q : ℂ) ^ 2) * ∑ b ∈ Finset.Icc 1 (q - 1),
          ((Finset.Icc ⌈α₁⌉ ⌊β₁⌋).card : ℂ) *
            (∑ y ∈ Finset.Icc ⌈α₂⌉ ⌊β₂⌋, CircleMethod.stdExp ((b : ℝ) * y / q)) *
            kloostermanSum 0 (-b * c) q‖ +
        ‖(1 / (q : ℂ) ^ 2) * ∑ a ∈ Finset.Icc 1 (q - 1), ∑ b ∈ Finset.Icc 1 (q - 1),
          (∑ x ∈ Finset.Icc ⌈α₁⌉ ⌊β₁⌋, CircleMethod.stdExp ((a : ℝ) * x / q)) *
            (∑ y ∈ Finset.Icc ⌈α₂⌉ ⌊β₂⌋, CircleMethod.stdExp ((b : ℝ) * y / q)) *
            kloostermanSum (-a) (-b * c) q‖ ≤
      4 * (q.divisors.card : ℝ) ^ 2 * (2 * Real.log q + 3) * Real.sqrt q +
        3 * (q.divisors.card : ℝ) * (2 * Real.log q + 3) ^ 2 * Real.sqrt q := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hcop : Nat.Coprime c.natAbs q := by simpa [Int.gcd] using hc
  let E₁ : ℕ → ℂ := fun a ↦ ∑ x ∈ Finset.Icc ⌈α₁⌉ ⌊β₁⌋, CircleMethod.stdExp ((a : ℝ) * x / q)
  let E₂ : ℕ → ℂ := fun b ↦ ∑ y ∈ Finset.Icc ⌈α₂⌉ ⌊β₂⌋, CircleMethod.stdExp ((b : ℝ) * y / q)
  have hE₁_le : ∀ a : ℕ, ‖E₁ a‖ ≤ Real.expSumCap (q : ℝ) ((a : ℝ) / q) + 1 :=
    fun a ↦ CircleMethod.norm_sum_Icc_ceil_floor_stdExp_div_le hq hl1 (a : ℤ)
  have hE₂_le : ∀ b : ℕ, ‖E₂ b‖ ≤ Real.expSumCap (q : ℝ) ((b : ℝ) / q) + 1 :=
    fun b ↦ CircleMethod.norm_sum_Icc_ceil_floor_stdExp_div_le hq hl2 (b : ℤ)
  have hcap_nn : ∀ t : ℕ, 0 ≤ Real.expSumCap (q : ℝ) ((t : ℝ) / q) + 1 :=
    fun t ↦ add_nonneg (Real.expSumCap_nonneg hq_pos.le _) zero_le_one
  have hE₁0_norm : ‖((Finset.Icc ⌈α₁⌉ ⌊β₁⌋).card : ℂ)‖ ≤ (q : ℝ) + 1 := by
    rw [Complex.norm_natCast]; exact_mod_cast card_Icc_ceil_floor_le_add_one hl1
  have hE₂0_norm : ‖((Finset.Icc ⌈α₂⌉ ⌊β₂⌋).card : ℂ)‖ ≤ (q : ℝ) + 1 := by
    rw [Complex.norm_natCast]; exact_mod_cast card_Icc_ceil_floor_le_add_one hl2
  have hinv_q2 : ‖(1 / (q : ℂ) ^ 2)‖ = 1 / (q : ℝ) ^ 2 := by
    rw [one_div, norm_inv, norm_pow, Complex.norm_natCast, one_div]
  have hT1 :
      ‖(1 / (q : ℂ) ^ 2) * ∑ a ∈ Finset.Icc 1 (q - 1),
          E₁ a * ((Finset.Icc ⌈α₂⌉ ⌊β₂⌋).card : ℂ) * kloostermanSum (-a) 0 q‖ ≤
        2 * (q.divisors.card : ℝ) ^ 2 * (2 * Real.log q + 3) * Real.sqrt q := by
    rw [norm_mul, hinv_q2]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) (by positivity)).trans
      (boundary_axis_cap_sum_le hq)
    rw [norm_mul, norm_mul]
    have hgcd : Nat.gcd (Int.gcd (-a) 0) q = Nat.gcd a q := by simp [Int.gcd]
    exact mul_le_mul (mul_le_mul (hE₁_le a) hE₂0_norm (norm_nonneg _) (hcap_nn a))
      (hgcd ▸ hkloos (-a) 0) (norm_nonneg _) (mul_nonneg (hcap_nn a) (by positivity))
  have hT2 :
      ‖(1 / (q : ℂ) ^ 2) * ∑ b ∈ Finset.Icc 1 (q - 1),
          ((Finset.Icc ⌈α₁⌉ ⌊β₁⌋).card : ℂ) * E₂ b * kloostermanSum 0 (-b * c) q‖ ≤
        2 * (q.divisors.card : ℝ) ^ 2 * (2 * Real.log q + 3) * Real.sqrt q := by
    rw [norm_mul, hinv_q2]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ ?_) (by positivity)).trans
      (boundary_axis_cap_sum_le hq)
    rw [norm_mul, norm_mul, mul_comm ‖((Finset.Icc ⌈α₁⌉ ⌊β₁⌋).card : ℂ)‖ ‖E₂ b‖]
    have hgcd : Nat.gcd (Int.gcd 0 (-b * c)) q = Nat.gcd b q := by
      simpa [Int.gcd, Int.natAbs_mul] using hcop.gcd_mul_right_cancel b
    exact mul_le_mul (mul_le_mul (hE₂_le b) hE₁0_norm (norm_nonneg _) (hcap_nn b))
      (hgcd ▸ hkloos 0 (-b * c)) (norm_nonneg _) (mul_nonneg (hcap_nn b) (by positivity))
  have hT3 :
      ‖(1 / (q : ℂ) ^ 2) * ∑ a ∈ Finset.Icc 1 (q - 1), ∑ b ∈ Finset.Icc 1 (q - 1),
          E₁ a * E₂ b * kloostermanSum (-a) (-b * c) q‖ ≤
        3 * (q.divisors.card : ℝ) * (2 * Real.log q + 3) ^ 2 * Real.sqrt q := by
    rw [norm_mul, hinv_q2]
    refine (mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _))
      (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_) (by positivity)).trans
      (generic_freq_cap_sum_le hq)
    rw [norm_mul, norm_mul]
    have hgcd : Nat.gcd (Int.gcd (-a) (-b * c)) q = Nat.gcd (Nat.gcd a b) q := by
      have h1 : Int.gcd (-a) (-b * c) = Nat.gcd a (b * c.natAbs) := by
        simp [Int.gcd, Int.natAbs_mul]
      rw [h1, Nat.gcd_assoc, hcop.gcd_mul_right_cancel b, ← Nat.gcd_assoc]
    exact mul_le_mul (mul_le_mul (hE₁_le a) (hE₂_le b) (norm_nonneg _) (hcap_nn a))
      (hgcd ▸ hkloos (-a) (-b * c)) (norm_nonneg _) (mul_nonneg (hcap_nn a) (hcap_nn b))
  dsimp only [E₁, E₂] at hT1 hT2 hT3
  linarith [hT1, hT2, hT3]

private lemma abs_hyperbolaBoxCard_sub_le_raw
    {q : ℕ} (hq : 1 ≤ q) {c : ℤ} (hc : Int.gcd c q = 1)
    {α₁ β₁ α₂ β₂ : ℝ} (h1 : α₁ ≤ β₁) (h2 : α₂ ≤ β₂)
    (hl1 : β₁ - α₁ ≤ q) (hl2 : β₂ - α₂ ≤ q)
    (hkloos : ∀ a b : ℤ, ‖kloostermanSum a b q‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (Nat.gcd (Int.gcd a b) q) * Real.sqrt q) :
    |(hyperbolaBoxCard q c α₁ β₁ α₂ β₂ : ℝ) -
        (q.totient : ℝ) / (q : ℝ) ^ 2 * (β₁ - α₁) * (β₂ - α₂)| ≤
      3 + 4 * (q.divisors.card : ℝ) ^ 2 * (2 * Real.log q + 3) * Real.sqrt q +
        3 * (q.divisors.card : ℝ) * (2 * Real.log q + 3) ^ 2 * Real.sqrt q := by
  let E₁ : ℕ → ℂ := fun a ↦ ∑ x ∈ Finset.Icc ⌈α₁⌉ ⌊β₁⌋, CircleMethod.stdExp ((a : ℝ) * x / q)
  let E₂ : ℕ → ℂ := fun b ↦ ∑ y ∈ Finset.Icc ⌈α₂⌉ ⌊β₂⌋, CircleMethod.stdExp ((b : ℝ) * y / q)
  let F : ℕ → ℕ → ℂ := fun a b ↦ E₁ a * E₂ b * kloostermanSum (-a) (-b * c) q
  have hrange : Finset.range q = insert 0 (Finset.Icc 1 (q - 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hsplit_all :
      (∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q, F a b) =
        F 0 0 + (∑ a ∈ Finset.Icc 1 (q - 1), F a 0) + (∑ b ∈ Finset.Icc 1 (q - 1), F 0 b) +
          ∑ a ∈ Finset.Icc 1 (q - 1), ∑ b ∈ Finset.Icc 1 (q - 1), F a b := by
    have hsplit_in : ∀ a,
        (∑ b ∈ Finset.range q, F a b) = F a 0 + ∑ b ∈ Finset.Icc 1 (q - 1), F a b :=
      fun a ↦ by rw [hrange, Finset.sum_insert (by simp)]
    simp_rw [hsplit_in]
    rw [Finset.sum_add_distrib, hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    ring
  have hE₁0 : E₁ 0 = ((Finset.Icc ⌈α₁⌉ ⌊β₁⌋).card : ℂ) := by simp [E₁]
  have hE₂0 : E₂ 0 = ((Finset.Icc ⌈α₂⌉ ⌊β₂⌋).card : ℂ) := by simp [E₂]
  have hF00 :
      (1 / (q : ℂ) ^ 2) * F 0 0 =
        ((q.totient : ℂ) / (q : ℂ) ^ 2) *
          ((Finset.Icc ⌈α₁⌉ ⌊β₁⌋).card : ℂ) * ((Finset.Icc ⌈α₂⌉ ⌊β₂⌋).card : ℂ) := by
    dsimp [F]; rw [hE₁0, hE₂0, zero_mul, kloostermanSum_zero_zero_eq_totient hq]; ring
  have hcard_exp := hyperbolaBoxCard_eq_sum_kloostermanSum hq hc α₁ β₁ α₂ β₂
  change (hyperbolaBoxCard q c α₁ β₁ α₂ β₂ : ℂ) =
    (1 / (q : ℂ) ^ 2) * ∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q, F a b at hcard_exp
  rw [hsplit_all, mul_add, mul_add, mul_add, hF00] at hcard_exp
  set M : ℝ := (q.totient : ℝ) / (q : ℝ) ^ 2 * (β₁ - α₁) * (β₂ - α₂)
  have hnorm_diff :
      |(hyperbolaBoxCard q c α₁ β₁ α₂ β₂ : ℝ) - M| =
        ‖(hyperbolaBoxCard q c α₁ β₁ α₂ β₂ : ℂ) - (M : ℂ)‖ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hdiffC :
      (hyperbolaBoxCard q c α₁ β₁ α₂ β₂ : ℂ) - (M : ℂ) =
        ((q.totient : ℂ) / (q : ℂ) ^ 2) *
            ((((Finset.Icc ⌈α₁⌉ ⌊β₁⌋).card : ℝ) * ((Finset.Icc ⌈α₂⌉ ⌊β₂⌋).card : ℝ) -
                (β₁ - α₁) * (β₂ - α₂) : ℝ) : ℂ) +
          (1 / (q : ℂ) ^ 2) * (∑ a ∈ Finset.Icc 1 (q - 1), F a 0) +
          (1 / (q : ℂ) ^ 2) * (∑ b ∈ Finset.Icc 1 (q - 1), F 0 b) +
          (1 / (q : ℂ) ^ 2) *
            ∑ a ∈ Finset.Icc 1 (q - 1), ∑ b ∈ Finset.Icc 1 (q - 1), F a b := by
    rw [hcard_exp]; dsimp [M]; push_cast; ring
  have hT0 :
      ‖((q.totient : ℂ) / (q : ℂ) ^ 2) *
          ((((Finset.Icc ⌈α₁⌉ ⌊β₁⌋).card : ℝ) * ((Finset.Icc ⌈α₂⌉ ⌊β₂⌋).card : ℝ) -
              (β₁ - α₁) * (β₂ - α₂) : ℝ) : ℂ)‖ ≤ 3 := by
    rw [norm_mul, norm_div, Complex.norm_natCast, norm_pow, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs]
    exact zero_freq_error_le hq h1 h2 hl1 hl2
  have hnorm4 :
      ‖(hyperbolaBoxCard q c α₁ β₁ α₂ β₂ : ℂ) - (M : ℂ)‖ ≤
        ‖((q.totient : ℂ) / (q : ℂ) ^ 2) *
            ((((Finset.Icc ⌈α₁⌉ ⌊β₁⌋).card : ℝ) * ((Finset.Icc ⌈α₂⌉ ⌊β₂⌋).card : ℝ) -
                (β₁ - α₁) * (β₂ - α₂) : ℝ) : ℂ)‖ +
          ‖(1 / (q : ℂ) ^ 2) * (∑ a ∈ Finset.Icc 1 (q - 1), F a 0)‖ +
          ‖(1 / (q : ℂ) ^ 2) * (∑ b ∈ Finset.Icc 1 (q - 1), F 0 b)‖ +
          ‖(1 / (q : ℂ) ^ 2) * ∑ a ∈ Finset.Icc 1 (q - 1), ∑ b ∈ Finset.Icc 1 (q - 1), F a b‖ := by
    rw [hdiffC]
    exact (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  have hF_norm :
      ‖(1 / (q : ℂ) ^ 2) * (∑ a ∈ Finset.Icc 1 (q - 1), F a 0)‖ +
          ‖(1 / (q : ℂ) ^ 2) * (∑ b ∈ Finset.Icc 1 (q - 1), F 0 b)‖ +
          ‖(1 / (q : ℂ) ^ 2) * ∑ a ∈ Finset.Icc 1 (q - 1), ∑ b ∈ Finset.Icc 1 (q - 1), F a b‖ ≤
        4 * (q.divisors.card : ℝ) ^ 2 * (2 * Real.log q + 3) * Real.sqrt q +
          3 * (q.divisors.card : ℝ) * (2 * Real.log q + 3) ^ 2 * Real.sqrt q := by
    simpa [F, E₁, E₂, hE₁0, hE₂0] using fourier_nonzero_freq_error_le hq hc hl1 hl2 hkloos
  change |(hyperbolaBoxCard q c α₁ β₁ α₂ β₂ : ℝ) - M| ≤ _
  rw [hnorm_diff]
  linarith [hnorm4, hT0, hF_norm]

/-- **Conditional logarithmic modular hyperbola box discrepancy**: given $q \ge 1$,
$\gcd(c, q) = 1$, box intervals $[\alpha_1, \beta_1]$ and $[\alpha_2, \beta_2]$ of lengths $\le q$,
and any divisor-count Kloosterman bound
$\Vert S(a, b; q) \Vert \le \tau(q)\sqrt{\gcd(a, b, q)}\sqrt{q}$,
$\lvert H_q(c; \alpha_1, \beta_1, \alpha_2, \beta_2) - \frac{\varphi(q)}{q^2}
(\beta_1 - \alpha_1)(\beta_2 - \alpha_2) \rvert \le 42\,\tau(q)^2 \sqrt{q}\,(\log q + 1)^2$. -/
theorem abs_hyperbolaBoxCard_sub_le_log_of_kloosterman_bound
    {q : ℕ} (hq : 1 ≤ q) {c : ℤ} (hc : Int.gcd c q = 1)
    {α₁ β₁ α₂ β₂ : ℝ} (h1 : α₁ ≤ β₁) (h2 : α₂ ≤ β₂)
    (hl1 : β₁ - α₁ ≤ q) (hl2 : β₂ - α₂ ≤ q)
    (hkloos : ∀ a b : ℤ, ‖kloostermanSum a b q‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (Nat.gcd (Int.gcd a b) q) * Real.sqrt q) :
    |(hyperbolaBoxCard q c α₁ β₁ α₂ β₂ : ℝ) -
        (q.totient : ℝ) / (q : ℝ) ^ 2 * (β₁ - α₁) * (β₂ - α₂)| ≤
      42 * (q.divisors.card : ℝ) ^ 2 * Real.sqrt q * (Real.log q + 1) ^ 2 := by
  have hraw := abs_hyperbolaBoxCard_sub_le_raw hq hc h1 h2 hl1 hl2 hkloos
  have h1q : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog_nn : 0 ≤ Real.log q := Real.log_nonneg h1q
  have hL1 : 1 ≤ Real.log q + 1 := by linarith
  have hL2 : 1 ≤ (Real.log q + 1) ^ 2 := by nlinarith
  have hsqrt1 : 1 ≤ Real.sqrt q := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h1q
  have hτ1 : (1 : ℝ) ≤ (q.divisors.card : ℝ) := by
    have hmem : 1 ∈ q.divisors := Nat.one_mem_divisors.mpr (by omega)
    exact_mod_cast Finset.card_pos.mpr ⟨1, hmem⟩
  have hτ_le_sq : (q.divisors.card : ℝ) ≤ (q.divisors.card : ℝ) ^ 2 := by nlinarith
  have hτ2_ge1 : (1 : ℝ) ≤ (q.divisors.card : ℝ) ^ 2 := by nlinarith
  have hM1 : (1 : ℝ) ≤ (q.divisors.card : ℝ) ^ 2 * Real.sqrt q * (Real.log q + 1) ^ 2 := by
    have h12 : 1 ≤ (q.divisors.card : ℝ) ^ 2 * Real.sqrt q := by nlinarith
    nlinarith
  have hlog3 : 2 * Real.log q + 3 ≤ 3 * (Real.log q + 1) ^ 2 := by nlinarith
  have hlog3_sq : (2 * Real.log q + 3) ^ 2 ≤ 9 * (Real.log q + 1) ^ 2 := by nlinarith
  have hB : 4 * (q.divisors.card : ℝ) ^ 2 * (2 * Real.log q + 3) * Real.sqrt q ≤
      12 * (q.divisors.card : ℝ) ^ 2 * Real.sqrt q * (Real.log q + 1) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hlog3 (show 0 ≤ 4 * (q.divisors.card : ℝ) ^ 2 * Real.sqrt q
      by positivity)
    linarith
  have hG : 3 * (q.divisors.card : ℝ) * (2 * Real.log q + 3) ^ 2 * Real.sqrt q ≤
      27 * (q.divisors.card : ℝ) ^ 2 * Real.sqrt q * (Real.log q + 1) ^ 2 := by
    calc 3 * (q.divisors.card : ℝ) * (2 * Real.log q + 3) ^ 2 * Real.sqrt q
        ≤ 3 * (q.divisors.card : ℝ) ^ 2 * (9 * (Real.log q + 1) ^ 2) * Real.sqrt q := by gcongr
      _ = 27 * (q.divisors.card : ℝ) ^ 2 * Real.sqrt q * (Real.log q + 1) ^ 2 := by ring
  linarith

/-- **Unconditional logarithmic modular hyperbola box discrepancy** via Estermann's composite
Kloosterman bound (`Int.norm_kloostermanSum_le_card_divisors`): for every $q \ge 1$,
$\gcd(c, q) = 1$, and box intervals $[\alpha_1, \beta_1], [\alpha_2, \beta_2]$ of lengths $\le q$,
$\lvert H_q(c; \alpha_1, \beta_1, \alpha_2, \beta_2) - \frac{\varphi(q)}{q^2}
(\beta_1 - \alpha_1)(\beta_2 - \alpha_2) \rvert \le 42\,\tau(q)^2 \sqrt{q}\,(\log q + 1)^2$. -/
theorem abs_hyperbolaBoxCard_sub_le_log
    {q : ℕ} (hq : 1 ≤ q) {c : ℤ} (hc : Int.gcd c q = 1)
    {α₁ β₁ α₂ β₂ : ℝ} (h1 : α₁ ≤ β₁) (h2 : α₂ ≤ β₂)
    (hl1 : β₁ - α₁ ≤ q) (hl2 : β₂ - α₂ ≤ q) :
    |(hyperbolaBoxCard q c α₁ β₁ α₂ β₂ : ℝ) -
        (q.totient : ℝ) / (q : ℝ) ^ 2 * (β₁ - α₁) * (β₂ - α₂)| ≤
      42 * (q.divisors.card : ℝ) ^ 2 * Real.sqrt q * (Real.log q + 1) ^ 2 :=
  abs_hyperbolaBoxCard_sub_le_log_of_kloosterman_bound hq hc h1 h2 hl1 hl2
    (fun a b ↦ norm_kloostermanSum_le_card_divisors hq a b)

/-- Unconditional specialization of `Int.abs_hyperbolaBoxCard_sub_le_log` to $c = -1$. -/
theorem abs_hyperbolaBoxCard_neg_one_sub_le_log
    {q : ℕ} (hq : 1 ≤ q)
    {α₁ β₁ α₂ β₂ : ℝ} (h1 : α₁ ≤ β₁) (h2 : α₂ ≤ β₂)
    (hl1 : β₁ - α₁ ≤ q) (hl2 : β₂ - α₂ ≤ q) :
    |(hyperbolaBoxCard q (-1) α₁ β₁ α₂ β₂ : ℝ) -
        (q.totient : ℝ) / (q : ℝ) ^ 2 * (β₁ - α₁) * (β₂ - α₂)| ≤
      42 * (q.divisors.card : ℝ) ^ 2 * Real.sqrt q * (Real.log q + 1) ^ 2 :=
  abs_hyperbolaBoxCard_sub_le_log hq (by simp) h1 h2 hl1 hl2

/-- **Conditional power-saving modular hyperbola box discrepancy**: given $\varepsilon > 0$,
$q \ge 1$, $\gcd(c, q) = 1$, box intervals $[\alpha_1, \beta_1]$ and $[\alpha_2, \beta_2]$ of
lengths $\le q$, and any divisor-count Kloosterman bound $\Vert S(a, b; q) \Vert \le
\tau(q)\sqrt{\gcd(a, b, q)}\sqrt{q}$,
$\lvert H_q(c; \alpha_1, \beta_1, \alpha_2, \beta_2) - \frac{\varphi(q)}{q^2}
(\beta_1 - \alpha_1)(\beta_2 - \alpha_2) \rvert \le C(\varepsilon)\, q^{1/2 + \varepsilon}$
where $C(\varepsilon) =$ `Real.hyperbolaDiscrepancyConst ε` depends only on $\varepsilon$. -/
theorem abs_hyperbolaBoxCard_sub_le_of_kloosterman_bound
    {ε : ℝ} (hε : 0 < ε) {q : ℕ} (hq : 1 ≤ q) {c : ℤ} (hc : Int.gcd c q = 1)
    {α₁ β₁ α₂ β₂ : ℝ} (h1 : α₁ ≤ β₁) (h2 : α₂ ≤ β₂)
    (hl1 : β₁ - α₁ ≤ q) (hl2 : β₂ - α₂ ≤ q)
    (hkloos : ∀ a b : ℤ, ‖kloostermanSum a b q‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (Nat.gcd (Int.gcd a b) q) * Real.sqrt q) :
    |(hyperbolaBoxCard q c α₁ β₁ α₂ β₂ : ℝ) -
        (q.totient : ℝ) / (q : ℝ) ^ 2 * (β₁ - α₁) * (β₂ - α₂)| ≤
      Real.hyperbolaDiscrepancyConst ε * (q : ℝ) ^ (1 / 2 + ε) := by
  have hraw := abs_hyperbolaBoxCard_sub_le_raw hq hc h1 h2 hl1 hl2 hkloos
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have h1q : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set δ : ℝ := ε / 3
  have hδ : 0 < δ := div_pos hε (by norm_num)
  have hτ : (q.divisors.card : ℝ) ≤ Nat.divisorRpowBoundConst δ * (q : ℝ) ^ δ :=
    Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hδ q
  have hlog : 2 * Real.log q + 3 ≤ (6 / ε + 3) * (q : ℝ) ^ δ := by
    have hqδ_ge1 : 1 ≤ (q : ℝ) ^ δ := Real.one_le_rpow h1q hδ.le
    have hl := log_le_inv_mul_rpow h1q hδ
    have hinv_eq : 2 * δ⁻¹ = 6 / ε := by dsimp [δ]; rw [inv_div]; ring
    calc
      2 * Real.log q + 3 ≤ 2 * (δ⁻¹ * (q : ℝ) ^ δ) + 3 * (q : ℝ) ^ δ := by linarith
      _ = (6 / ε + 3) * (q : ℝ) ^ δ := by rw [← hinv_eq]; ring
  have hpow_3δ :
      (q : ℝ) ^ δ * (q : ℝ) ^ δ * (q : ℝ) ^ δ * Real.sqrt q = (q : ℝ) ^ (1 / 2 + ε) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
    congr 1; dsimp [δ]; ring
  have hq_exp_ge1 : 1 ≤ (q : ℝ) ^ (1 / 2 + ε) := Real.one_le_rpow h1q (by positivity)
  have h3_le : (3 : ℝ) ≤ 3 * (q : ℝ) ^ (1 / 2 + ε) := by linarith
  have hCτ_nn : 0 ≤ Nat.divisorRpowBoundConst δ := (Nat.divisorRpowBoundConst_pos hδ).le
  have hlog_nn : 0 ≤ 2 * Real.log q + 3 := by linarith [Real.log_nonneg h1q]
  have hB_le : 4 * (q.divisors.card : ℝ) ^ 2 * (2 * Real.log q + 3) * Real.sqrt q ≤
      4 * (Nat.divisorRpowBoundConst δ) ^ 2 * (6 / ε + 3) * (q : ℝ) ^ (1 / 2 + ε) := by
    calc 4 * (q.divisors.card : ℝ) ^ 2 * (2 * Real.log q + 3) * Real.sqrt q
        ≤ 4 * (Nat.divisorRpowBoundConst δ * (q : ℝ) ^ δ) ^ 2 *
            ((6 / ε + 3) * (q : ℝ) ^ δ) * Real.sqrt q := by gcongr
      _ = 4 * (Nat.divisorRpowBoundConst δ) ^ 2 * (6 / ε + 3) * (q : ℝ) ^ (1 / 2 + ε) := by
          rw [← hpow_3δ]; ring
  have hG_le : 3 * (q.divisors.card : ℝ) * (2 * Real.log q + 3) ^ 2 * Real.sqrt q ≤
      3 * Nat.divisorRpowBoundConst δ * (6 / ε + 3) ^ 2 * (q : ℝ) ^ (1 / 2 + ε) := by
    calc 3 * (q.divisors.card : ℝ) * (2 * Real.log q + 3) ^ 2 * Real.sqrt q
        ≤ 3 * (Nat.divisorRpowBoundConst δ * (q : ℝ) ^ δ) *
            ((6 / ε + 3) * (q : ℝ) ^ δ) ^ 2 * Real.sqrt q := by gcongr
      _ = 3 * Nat.divisorRpowBoundConst δ * (6 / ε + 3) ^ 2 * (q : ℝ) ^ (1 / 2 + ε) := by
          rw [← hpow_3δ]; ring
  rw [Real.hyperbolaDiscrepancyConst_def]
  linarith [hraw, h3_le, hB_le, hG_le]

/-- Specialization of `Int.abs_hyperbolaBoxCard_sub_le_of_kloosterman_bound` to $c = -1$, where
$\gcd(-1, q) = 1$ holds unconditionally for all $q \ge 1$. -/
theorem abs_hyperbolaBoxCard_neg_one_sub_le_of_kloosterman_bound
    {ε : ℝ} (hε : 0 < ε) {q : ℕ} (hq : 1 ≤ q)
    {α₁ β₁ α₂ β₂ : ℝ} (h1 : α₁ ≤ β₁) (h2 : α₂ ≤ β₂)
    (hl1 : β₁ - α₁ ≤ q) (hl2 : β₂ - α₂ ≤ q)
    (hkloos : ∀ a b : ℤ, ‖kloostermanSum a b q‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (Nat.gcd (Int.gcd a b) q) * Real.sqrt q) :
    |(hyperbolaBoxCard q (-1) α₁ β₁ α₂ β₂ : ℝ) -
        (q.totient : ℝ) / (q : ℝ) ^ 2 * (β₁ - α₁) * (β₂ - α₂)| ≤
      Real.hyperbolaDiscrepancyConst ε * (q : ℝ) ^ (1 / 2 + ε) :=
  abs_hyperbolaBoxCard_sub_le_of_kloosterman_bound hε hq (by simp) h1 h2 hl1 hl2 hkloos

/-- **Unconditional power-saving modular hyperbola box discrepancy** via Estermann's composite
Kloosterman bound (`Int.norm_kloostermanSum_le_card_divisors`): for every $\varepsilon > 0$,
$q \ge 1$, $\gcd(c, q) = 1$, and box intervals $[\alpha_1, \beta_1], [\alpha_2, \beta_2]$
of lengths $\le q$,
$\lvert H_q(c; \alpha_1, \beta_1, \alpha_2, \beta_2) - \frac{\varphi(q)}{q^2}
(\beta_1 - \alpha_1)(\beta_2 - \alpha_2) \rvert \le C(\varepsilon)\,q^{1/2 + \varepsilon}$. -/
theorem abs_hyperbolaBoxCard_sub_le
    {ε : ℝ} (hε : 0 < ε) {q : ℕ} (hq : 1 ≤ q) {c : ℤ} (hc : Int.gcd c q = 1)
    {α₁ β₁ α₂ β₂ : ℝ} (h1 : α₁ ≤ β₁) (h2 : α₂ ≤ β₂)
    (hl1 : β₁ - α₁ ≤ q) (hl2 : β₂ - α₂ ≤ q) :
    |(hyperbolaBoxCard q c α₁ β₁ α₂ β₂ : ℝ) -
        (q.totient : ℝ) / (q : ℝ) ^ 2 * (β₁ - α₁) * (β₂ - α₂)| ≤
      Real.hyperbolaDiscrepancyConst ε * (q : ℝ) ^ (1 / 2 + ε) :=
  abs_hyperbolaBoxCard_sub_le_of_kloosterman_bound hε hq hc h1 h2 hl1 hl2
    (fun a b ↦ norm_kloostermanSum_le_card_divisors hq a b)

/-- Unconditional specialization of `Int.abs_hyperbolaBoxCard_sub_le` to $c = -1$. -/
theorem abs_hyperbolaBoxCard_neg_one_sub_le
    {ε : ℝ} (hε : 0 < ε) {q : ℕ} (hq : 1 ≤ q)
    {α₁ β₁ α₂ β₂ : ℝ} (h1 : α₁ ≤ β₁) (h2 : α₂ ≤ β₂)
    (hl1 : β₁ - α₁ ≤ q) (hl2 : β₂ - α₂ ≤ q) :
    |(hyperbolaBoxCard q (-1) α₁ β₁ α₂ β₂ : ℝ) -
        (q.totient : ℝ) / (q : ℝ) ^ 2 * (β₁ - α₁) * (β₂ - α₂)| ≤
      Real.hyperbolaDiscrepancyConst ε * (q : ℝ) ^ (1 / 2 + ε) :=
  abs_hyperbolaBoxCard_sub_le hε hq (by simp) h1 h2 hl1 hl2

end Int

/-! ### Summed Modular Hyperbola Discrepancy Moment -/

namespace Nat

/-- **Summed modular hyperbola discrepancy moment (`Q * Real.sqrt Q` form).** For every integer
$Q \ge 1$, $\sum_{q = 1}^{Q} \tau(q)^2 \sqrt{q}\,(\log q + 1)^2 \le Q \sqrt{Q}\,(\log Q + 1)^6$. -/
theorem sum_Icc_card_divisors_sq_mul_sqrt_mul_log_add_one_sq_le_mul_sqrt {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ q ∈ Finset.Icc 1 Q,
        (q.divisors.card : ℝ) ^ 2 * Real.sqrt (q : ℝ) * (Real.log (q : ℝ) + 1) ^ 2 ≤
      (Q : ℝ) * Real.sqrt (Q : ℝ) * (Real.log (Q : ℝ) + 1) ^ 6 := by
  calc ∑ q ∈ Finset.Icc 1 Q,
        (q.divisors.card : ℝ) ^ 2 * Real.sqrt (q : ℝ) * (Real.log (q : ℝ) + 1) ^ 2
      ≤ ∑ q ∈ Finset.Icc 1 Q,
          ((Q : ℝ) * Real.sqrt (Q : ℝ) * (Real.log (Q : ℝ) + 1) ^ 2) *
            ((q.divisors.card : ℝ) ^ 2 / (q : ℝ)) := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        rcases Finset.mem_Icc.mp hq with ⟨hq1, hqQ⟩
        have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
        have hqR : (q : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hqQ
        have hsqrt : Real.sqrt (q : ℝ) ≤ (Q : ℝ) * Real.sqrt (Q : ℝ) / (q : ℝ) := by
          rw [le_div_iff₀ hq_pos, mul_comm (Real.sqrt (q : ℝ)) (q : ℝ)]
          exact mul_le_mul hqR (Real.sqrt_le_sqrt hqR) (by positivity) (by positivity)
        have hlog : (Real.log (q : ℝ) + 1) ^ 2 ≤ (Real.log (Q : ℝ) + 1) ^ 2 :=
          pow_le_pow_left₀ (add_nonneg (Real.log_natCast_nonneg q) zero_le_one)
            (by linarith [Real.log_le_log hq_pos hqR]) 2
        calc (q.divisors.card : ℝ) ^ 2 * Real.sqrt (q : ℝ) * (Real.log (q : ℝ) + 1) ^ 2
            ≤ (q.divisors.card : ℝ) ^ 2 * ((Q : ℝ) * Real.sqrt (Q : ℝ) / (q : ℝ)) *
                (Real.log (Q : ℝ) + 1) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (by positivity)) hlog
                (by positivity) (by positivity)
          _ = ((Q : ℝ) * Real.sqrt (Q : ℝ) * (Real.log (Q : ℝ) + 1) ^ 2) *
                ((q.divisors.card : ℝ) ^ 2 / (q : ℝ)) := by ring
    _ = ((Q : ℝ) * Real.sqrt (Q : ℝ) * (Real.log (Q : ℝ) + 1) ^ 2) *
          ∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) ^ 2 / (q : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((Q : ℝ) * Real.sqrt (Q : ℝ) * (Real.log (Q : ℝ) + 1) ^ 2) *
          (Real.log (Q : ℝ) + 1) ^ (2 ^ 2) :=
        mul_le_mul_of_nonneg_left (Nat.sum_Icc_card_divisors_pow_div_le hQ 2) (by positivity)
    _ = (Q : ℝ) * Real.sqrt (Q : ℝ) * (Real.log (Q : ℝ) + 1) ^ 6 := by ring

/-- **Summed modular hyperbola discrepancy moment (`Q ^ (3 / 2)` form).** For every integer
$Q \ge 1$, $\sum_{q = 1}^{Q} \tau(q)^2 \sqrt{q}\,(\log q + 1)^2 \le Q^{3 / 2}\,(\log Q + 1)^6$. -/
theorem sum_Icc_card_divisors_sq_mul_sqrt_mul_log_add_one_sq_le {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ q ∈ Finset.Icc 1 Q,
        (q.divisors.card : ℝ) ^ 2 * Real.sqrt (q : ℝ) * (Real.log (q : ℝ) + 1) ^ 2 ≤
      (Q : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (Q : ℝ) + 1) ^ 6 := by
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hrpow : (Q : ℝ) * Real.sqrt (Q : ℝ) = (Q : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hQ_pos.le (by norm_num)]
    congr 1; norm_num
  rw [← hrpow]
  exact sum_Icc_card_divisors_sq_mul_sqrt_mul_log_add_one_sq_le_mul_sqrt hQ

end Nat
