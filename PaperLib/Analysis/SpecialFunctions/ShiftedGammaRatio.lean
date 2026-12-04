module

public import PaperLib.Analysis.SpecialFunctions.Polygamma

/-!
# Shifted Gamma Ratios, Wendel Asymptotics, and Bigraded Spectral Multipliers

This module develops the analytic and spectral theory of the shifted real Gamma ratio
`Real.shiftedGammaRatio a b x = Real.Gamma (a + x) / Real.Gamma (b + x)` and the associated
bigraded spectral multipliers `Real.bigradedGammaEigenvalue` and `Real.bigradedPerturbEigenvalue`
arising from conformally covariant fractional operators on CR spheres and Heisenberg-type spaces.

Building on `Real.digamma`, `Real.strictMonoOn_digamma_Ioi`, and Wendel's inequalities
`Real.mul_rpow_le_Gamma_add_div_Gamma` and `Real.Gamma_add_div_Gamma_le_rpow` from
`PaperLib.Analysis.SpecialFunctions.Polygamma`, we establish:
1. positivity, swap symmetry, step recurrence, and finite-product expansion at natural shifts;
2. the logarithmic derivative identity `d/dx (Γ(a + x) / Γ(b + x)) = (Γ(a + x) / Γ(b + x)) *
   (ψ(a + x) - ψ(b + x))` and strict monotonicity / antitonicity on maximal positive half-lines;
3. two-sided polynomial comparability of order `(x + 1)^(a - b)` for arbitrary `0 < b < a` via
   integer-plus-fractional Wendel decomposition, yielding divergence to `+∞`;
4. the exact low-mode algebraic ratios, strict coordinatewise ordering, level-set classification,
   cofinite divergence, and sharp non-kernel spectral gap `(a - b) / (a + 1)` attained at `(2, 0)`
   and `(0, 2)` for the critical perturbed multiplier `1 - λ_{1,0} / λ_{j,k}`;
5. explicit polynomial witnesses at `(a, b) = (2, 1)` and `(a, b) = (1, 2)`.

## Main declarations

* `Real.shiftedGammaRatio`, `Real.shiftedGammaRatio_def`, `Real.shiftedGammaRatio_zero`,
  `Real.shiftedGammaRatio_self`, `Real.shiftedGammaRatio_swap`, `Real.shiftedGammaRatio_pos`,
  `Real.shiftedGammaRatio_ne_zero`, `Real.shiftedGammaRatio_add_one`,
  `Real.shiftedGammaRatio_natCast`: shifted Gamma ratio and its algebraic recurrence API.
* `Real.hasDerivAt_shiftedGammaRatio`, `Real.strictMonoOn_shiftedGammaRatio`,
  `Real.strictAntiOn_shiftedGammaRatio`, `Real.strictMono_shiftedGammaRatio_nat`,
  `Real.strictAnti_shiftedGammaRatio_nat`: logarithmic derivative and strict monotonicity on
  maximal positive half-lines and natural shifts.
* `Real.exists_mul_rpow_le_shiftedGammaRatio`, `Real.exists_shiftedGammaRatio_le_mul_rpow`,
  `Real.exists_mul_rpow_le_shiftedGammaRatio_nat`, `Real.tendsto_shiftedGammaRatio_atTop`,
  `Real.tendsto_shiftedGammaRatio_nat_atTop`: two-sided Wendel polynomial bounds and divergence.
* `Real.bigradedGammaEigenvalue`, `Real.bigradedGammaEigenvalue_def`,
  `Real.bigradedGammaEigenvalue_comm`, `Real.bigradedGammaEigenvalue_pos`,
  `Real.bigradedGammaEigenvalue_one_zero`, `Real.bigradedGammaEigenvalue_zero_one`,
  `Real.bigradedGammaEigenvalue_two_zero`, `Real.bigradedGammaEigenvalue_zero_two`,
  `Real.bigradedGammaEigenvalue_one_one`, `Real.bigradedGammaEigenvalue_zero_zero_lt_one_zero`,
  `Real.bigradedGammaEigenvalue_one_zero_lt_two_zero`,
  `Real.bigradedGammaEigenvalue_two_zero_lt_one_one`,
  `Real.bigradedGammaEigenvalue_le_of_le`, `Real.bigradedGammaEigenvalue_lt_of_le_of_ne`,
  `Real.bigradedGammaEigenvalue_two_zero_le`,
  `Real.bigradedGammaEigenvalue_eq_one_zero_iff`, `Real.bigradedGammaEigenvalue_lt_one_zero_iff`,
  `Real.bigradedGammaEigenvalue_one_zero_lt_iff`,
  `Real.tendsto_bigradedGammaEigenvalue_cofinite_atTop`,
  `Real.tendsto_inv_bigradedGammaEigenvalue_cofinite_zero`: bigraded Gamma eigenvalues, ordering,
  level sets, and cofinite divergence.
* `Real.bigradedPerturbEigenvalue`, `Real.bigradedPerturbEigenvalue_def`,
  `Real.bigradedPerturbEigenvalue_comm`, `Real.tendsto_bigradedPerturbEigenvalue_cofinite`,
  `Real.bigradedPerturbEigenvalue_one_zero_zero`,
  `Real.bigradedPerturbEigenvalue_one_zero_zero_neg`,
  `Real.bigradedPerturbEigenvalue_one_one_zero`, `Real.bigradedPerturbEigenvalue_one_zero_one`,
  `Real.bigradedPerturbEigenvalue_one_two_zero`, `Real.bigradedPerturbEigenvalue_one_zero_two`,
  `Real.bigradedPerturbEigenvalue_one_one_one`,
  `Real.bigradedPerturbEigenvalue_one_eq_zero_iff`, `Real.bigradedPerturbEigenvalue_one_neg_iff`,
  `Real.bigradedPerturbEigenvalue_one_pos_iff`, `Real.div_le_bigradedPerturbEigenvalue_one`,
  `Real.div_le_abs_bigradedPerturbEigenvalue_one`,
  `Real.abs_bigradedPerturbEigenvalue_one_two_zero`,
  `Real.abs_bigradedPerturbEigenvalue_one_zero_two`: perturbed multipliers and sharp spectral gap.
* `Real.shiftedGammaRatio_two_one`, `Real.shiftedGammaRatio_one_two`,
  `Real.bigradedGammaEigenvalue_two_one`, `Real.bigradedPerturbEigenvalue_two_one_two_zero`,
  `Real.one_third_le_abs_bigradedPerturbEigenvalue_two_one`: explicit polynomial witnesses.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Real

/-! ### Shifted Gamma ratio and recurrence API -/

/-- The shifted real Gamma ratio `Γ(a + x) / Γ(b + x)`. -/
noncomputable def shiftedGammaRatio (a b x : ℝ) : ℝ :=
  Gamma (a + x) / Gamma (b + x)

/-- Definitional unfolding of `Real.shiftedGammaRatio`. -/
theorem shiftedGammaRatio_def (a b x : ℝ) :
    shiftedGammaRatio a b x = Gamma (a + x) / Gamma (b + x) := rfl

/-- At shift `0`, `Real.shiftedGammaRatio a b 0 = Γ(a) / Γ(b)`. -/
@[simp, grind =]
theorem shiftedGammaRatio_zero (a b : ℝ) :
    shiftedGammaRatio a b 0 = Gamma a / Gamma b := by
  simp [shiftedGammaRatio_def]

/-- Equal parameters give `Real.shiftedGammaRatio a a x = 1` whenever `0 < a + x`. -/
theorem shiftedGammaRatio_self {a x : ℝ} (hax : 0 < a + x) :
    shiftedGammaRatio a a x = 1 :=
  div_self (Gamma_pos_of_pos hax).ne'

/-- Swapping `a` and `b` inverts `Real.shiftedGammaRatio`. -/
theorem shiftedGammaRatio_swap (a b x : ℝ) :
    shiftedGammaRatio b a x = (shiftedGammaRatio a b x)⁻¹ := by
  rw [shiftedGammaRatio_def, shiftedGammaRatio_def, inv_div]

/-- Positivity of `Real.shiftedGammaRatio a b x` whenever `0 < a + x` and `0 < b + x`. -/
theorem shiftedGammaRatio_pos {a b x : ℝ} (ha : 0 < a + x) (hb : 0 < b + x) :
    0 < shiftedGammaRatio a b x :=
  div_pos (Gamma_pos_of_pos ha) (Gamma_pos_of_pos hb)

/-- Nonvanishing of `Real.shiftedGammaRatio a b x` whenever `0 < a + x` and `0 < b + x`. -/
theorem shiftedGammaRatio_ne_zero {a b x : ℝ} (ha : 0 < a + x) (hb : 0 < b + x) :
    shiftedGammaRatio a b x ≠ 0 :=
  (shiftedGammaRatio_pos ha hb).ne'

/-- Unit-step recurrence for `Real.shiftedGammaRatio`: for `a + x ≠ 0` and `b + x ≠ 0`,
`Γ(a + (x + 1)) / Γ(b + (x + 1)) = ((a + x) / (b + x)) * (Γ(a + x) / Γ(b + x))`. -/
theorem shiftedGammaRatio_add_one {a b x : ℝ} (ha : a + x ≠ 0) (hb : b + x ≠ 0) :
    shiftedGammaRatio a b (x + 1) = ((a + x) / (b + x)) * shiftedGammaRatio a b x := by
  rw [shiftedGammaRatio_def, shiftedGammaRatio_def, ← add_assoc, ← add_assoc,
    Gamma_add_one ha, Gamma_add_one hb, mul_div_mul_comm]

/-- Finite-product expansion of `Real.shiftedGammaRatio` at natural-number shifts for `0 < a` and
`0 < b`. -/
theorem shiftedGammaRatio_natCast {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    shiftedGammaRatio a b (k : ℝ) =
      (∏ i ∈ Finset.range k, (a + i) / (b + i)) * (Gamma a / Gamma b) := by
  induction k with
  | zero => simp [shiftedGammaRatio_zero]
  | succ k ih =>
    have hak : a + (k : ℝ) ≠ 0 := by positivity
    have hbk : b + (k : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_succ, shiftedGammaRatio_add_one hak hbk, ih, Finset.prod_range_succ]
    ring

/-! ### Logarithmic derivative and digamma monotonicity -/

private theorem hasDerivAt_Gamma_mul_digamma {y : ℝ} (hy : 0 < y) :
    HasDerivAt Gamma (Gamma y * digamma y) y := by
  have hreg : ∀ m : ℕ, y ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd : HasDerivAt Gamma (deriv Gamma y) y := (differentiableAt_Gamma hreg).hasDerivAt
  refine hd.congr_deriv ?_
  rw [digamma_def, logDeriv_apply, mul_div_cancel₀ _ (Gamma_pos_of_pos hy).ne']

/-- **Logarithmic derivative of the shifted Gamma ratio**: for `0 < a + x` and `0 < b + x`,
`(d/dx) shiftedGammaRatio a b x = shiftedGammaRatio a b x * (digamma (a + x) - digamma (b + x))`.
-/
theorem hasDerivAt_shiftedGammaRatio {a b x : ℝ} (ha : 0 < a + x) (hb : 0 < b + x) :
    HasDerivAt (shiftedGammaRatio a b)
      (shiftedGammaRatio a b x * (digamma (a + x) - digamma (b + x))) x := by
  have hnum : HasDerivAt (fun t : ℝ ↦ Gamma (a + t)) (Gamma (a + x) * digamma (a + x)) x := by
    simpa [Function.comp_def, mul_one] using
      (hasDerivAt_Gamma_mul_digamma ha).comp x ((hasDerivAt_id x).const_add a)
  have hden : HasDerivAt (fun t : ℝ ↦ Gamma (b + t)) (Gamma (b + x) * digamma (b + x)) x := by
    simpa [Function.comp_def, mul_one] using
      (hasDerivAt_Gamma_mul_digamma hb).comp x ((hasDerivAt_id x).const_add b)
  have hdiv := hnum.div hden (Gamma_pos_of_pos hb).ne'
  refine hdiv.congr_deriv ?_
  rw [shiftedGammaRatio_def]
  have hGb : Gamma (b + x) ≠ 0 := (Gamma_pos_of_pos hb).ne'
  field_simp [hGb]

/-- For `b < a`, `Real.shiftedGammaRatio a b` is strictly increasing on `{x : ℝ | 0 < b + x}`. -/
theorem strictMonoOn_shiftedGammaRatio {a b : ℝ} (hab : b < a) :
    StrictMonoOn (shiftedGammaRatio a b) {x : ℝ | 0 < b + x} := by
  have hset : {x : ℝ | 0 < b + x} = Set.Ioi (-b) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    constructor <;> intro hx <;> linarith
  rw [hset]
  have hcont : ContinuousOn (shiftedGammaRatio a b) (Set.Ioi (-b)) := fun x hx ↦
    (hasDerivAt_shiftedGammaRatio (by linarith [Set.mem_Ioi.mp hx])
      (by linarith [Set.mem_Ioi.mp hx])).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi (-b)) hcont fun x hx ↦ ?_
  rw [interior_Ioi, Set.mem_Ioi] at hx
  have hbx : 0 < b + x := by linarith
  have hax : 0 < a + x := by linarith
  rw [(hasDerivAt_shiftedGammaRatio hax hbx).deriv]
  have hdig : digamma (b + x) < digamma (a + x) :=
    strictMonoOn_digamma_Ioi (Set.mem_Ioi.mpr hbx) (Set.mem_Ioi.mpr hax) (by linarith)
  exact mul_pos (shiftedGammaRatio_pos hax hbx) (sub_pos.mpr hdig)

/-- For `a < b`, `Real.shiftedGammaRatio a b` is strictly decreasing on `{x : ℝ | 0 < a + x}`. -/
theorem strictAntiOn_shiftedGammaRatio {a b : ℝ} (hab : a < b) :
    StrictAntiOn (shiftedGammaRatio a b) {x : ℝ | 0 < a + x} := by
  intro x hx y hy hxy
  have hax : 0 < a + x := hx
  have hbx : 0 < b + x := by linarith
  have hmono : shiftedGammaRatio b a x < shiftedGammaRatio b a y :=
    strictMonoOn_shiftedGammaRatio hab hx hy hxy
  have hinv := inv_strictAnti₀ (shiftedGammaRatio_pos hbx hax) hmono
  rwa [shiftedGammaRatio_swap a b y, shiftedGammaRatio_swap a b x, inv_inv, inv_inv] at hinv

/-- For `0 < b < a`, `k ↦ Real.shiftedGammaRatio a b k` is strictly increasing on `ℕ`. -/
theorem strictMono_shiftedGammaRatio_nat {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    StrictMono (fun k : ℕ ↦ shiftedGammaRatio a b k) := fun j k hjk ↦
  strictMonoOn_shiftedGammaRatio hab (show 0 < b + (j : ℝ) by positivity)
    (show 0 < b + (k : ℝ) by positivity) (Nat.cast_lt.mpr hjk)

/-- For `0 < a < b`, `k ↦ Real.shiftedGammaRatio a b k` is strictly decreasing on `ℕ`. -/
theorem strictAnti_shiftedGammaRatio_nat {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    StrictAnti (fun k : ℕ ↦ shiftedGammaRatio a b k) := fun j k hjk ↦
  strictAntiOn_shiftedGammaRatio hab (show 0 < a + (j : ℝ) by positivity)
    (show 0 < a + (k : ℝ) by positivity) (Nat.cast_lt.mpr hjk)

/-! ### Two-sided Wendel power bounds and divergence -/

private theorem Gamma_add_nat_eq_prod {y : ℝ} (hy : 0 < y) (n : ℕ) :
    Gamma (y + n) = (∏ i ∈ Finset.range n, (y + i)) * Gamma y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hyn : y + (n : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_succ, ← add_assoc, Gamma_add_one hyn, ih, Finset.prod_range_succ]
    ring

/-- **Lower Wendel polynomial bound for shifted Gamma ratios**: for `0 < b < a`, there exists
`c > 0` such that `c * (x + 1) ^ (a - b) ≤ shiftedGammaRatio a b x` for all `x ≥ 0`. -/
theorem exists_mul_rpow_le_shiftedGammaRatio {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    ∃ c > 0, ∀ x : ℝ, 0 ≤ x → c * (x + 1) ^ (a - b) ≤ shiftedGammaRatio a b x := by
  set d : ℝ := a - b
  have hd : 0 < d := sub_pos.mpr hab
  set m : ℕ := ⌊d⌋₊
  set s : ℝ := d - m
  have hs0 : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le hd.le)
  have hs1 : s ≤ 1 := (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one d)).le
  set c₁ : ℝ := min b 1
  have hc₁ : 0 < c₁ := lt_min hb zero_lt_one
  refine ⟨c₁ ^ (m + 1) * (b + 1) ^ (s - 1), by positivity, fun x hx ↦ ?_⟩
  have hx1 : 0 < x + 1 := by linarith
  have hbx : 0 < b + x := by linarith
  have hbxs : 0 < b + x + s := by linarith
  have hdecomp : shiftedGammaRatio a b x =
      (∏ i ∈ Finset.range m, (b + x + s + i)) * (Gamma (b + x + s) / Gamma (b + x)) := by
    rw [shiftedGammaRatio_def, show a + x = b + x + s + m by dsimp [s, d]; ring,
      Gamma_add_nat_eq_prod hbxs m, mul_div_assoc]
  have hc₁_le : c₁ * (x + 1) ≤ b + x := by
    have h1 : c₁ ≤ 1 := min_le_right b 1
    have h2 : c₁ ≤ b := min_le_left b 1
    nlinarith
  have hprod : c₁ ^ m * (x + 1) ^ m ≤ ∏ i ∈ Finset.range m, (b + x + s + i) := by
    have hconst : c₁ ^ m * (x + 1) ^ m = ∏ _i ∈ Finset.range m, (c₁ * (x + 1)) := by
      rw [Finset.prod_const, Finset.card_range, mul_pow]
    rw [hconst]
    gcongr with i _
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hub : b + x + s ≤ (b + 1) * (x + 1) := by nlinarith
  have hrpow : (b + 1) ^ (s - 1) * (x + 1) ^ (s - 1) ≤ (b + x + s) ^ (s - 1) := by
    rw [← mul_rpow (by linarith : (0 : ℝ) ≤ b + 1) hx1.le]
    exact rpow_le_rpow_of_nonpos hbxs hub (by linarith)
  have hwendel : c₁ * (b + 1) ^ (s - 1) * (x + 1) ^ s ≤ Gamma (b + x + s) / Gamma (b + x) := by
    have hrew : c₁ * (b + 1) ^ (s - 1) * (x + 1) ^ s =
        (c₁ * (x + 1)) * ((b + 1) ^ (s - 1) * (x + 1) ^ (s - 1)) := by
      have hexp : (x + 1) ^ s = (x + 1) * (x + 1) ^ (s - 1) := by
        calc (x + 1) ^ s = (x + 1) ^ (1 + (s - 1)) := by congr 1; ring
          _ = (x + 1) ^ (1 : ℝ) * (x + 1) ^ (s - 1) := rpow_add hx1 1 (s - 1)
          _ = (x + 1) * (x + 1) ^ (s - 1) := by rw [rpow_one]
      rw [hexp]; ring
    rw [hrew]
    exact (mul_le_mul hc₁_le hrpow (by positivity) hbx.le).trans
      (mul_rpow_le_Gamma_add_div_Gamma hbx ⟨hs0, hs1⟩)
  rw [hdecomp]
  have hlhs : c₁ ^ (m + 1) * (b + 1) ^ (s - 1) * (x + 1) ^ (a - b) =
      (c₁ ^ m * (x + 1) ^ m) * (c₁ * (b + 1) ^ (s - 1) * (x + 1) ^ s) := by
    have hexp : (x + 1) ^ (a - b) = (x + 1) ^ m * (x + 1) ^ s := by
      rw [← rpow_natCast (x + 1) m, ← rpow_add hx1]
      congr 1; dsimp [s, d]; ring
    rw [hexp, pow_succ]; ring
  rw [hlhs]
  exact mul_le_mul hprod hwendel (by positivity)
    (Finset.prod_nonneg fun i _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) i])

/-- **Upper Wendel polynomial bound for shifted Gamma ratios**: for `0 < b < a`, there exists
`C > 0` such that `shiftedGammaRatio a b x ≤ C * (x + 1) ^ (a - b)` for all `x ≥ 0`. -/
theorem exists_shiftedGammaRatio_le_mul_rpow {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    ∃ C > 0, ∀ x : ℝ, 0 ≤ x → shiftedGammaRatio a b x ≤ C * (x + 1) ^ (a - b) := by
  set d : ℝ := a - b
  have hd : 0 < d := sub_pos.mpr hab
  set m : ℕ := ⌊d⌋₊
  set s : ℝ := d - m
  have hs0 : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le hd.le)
  have hs1 : s ≤ 1 := (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one d)).le
  refine ⟨(b + 1 + m) ^ m * (b + 1) ^ s, by positivity, fun x hx ↦ ?_⟩
  have hx1 : 0 < x + 1 := by linarith
  have hbx : 0 < b + x := by linarith
  have hbxs : 0 < b + x + s := by linarith
  have hdecomp : shiftedGammaRatio a b x =
      (∏ i ∈ Finset.range m, (b + x + s + i)) * (Gamma (b + x + s) / Gamma (b + x)) := by
    rw [shiftedGammaRatio_def, show a + x = b + x + s + m by dsimp [s, d]; ring,
      Gamma_add_nat_eq_prod hbxs m, mul_div_assoc]
  have hprod : ∏ i ∈ Finset.range m, (b + x + s + i) ≤ (b + 1 + m) ^ m * (x + 1) ^ m := by
    have hconst : (b + 1 + m) ^ m * (x + 1) ^ m =
        ∏ _i ∈ Finset.range m, ((b + 1 + m) * (x + 1)) := by
      rw [Finset.prod_const, Finset.card_range, mul_pow]
    rw [hconst]
    gcongr with i hi
    have him : (i : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.mp hi).le
    nlinarith
  have hwendel : Gamma (b + x + s) / Gamma (b + x) ≤ (b + 1) ^ s * (x + 1) ^ s := by
    have hub : b + x ≤ (b + 1) * (x + 1) := by nlinarith
    calc Gamma (b + x + s) / Gamma (b + x)
        ≤ (b + x) ^ s := Gamma_add_div_Gamma_le_rpow hbx ⟨hs0, hs1⟩
      _ ≤ ((b + 1) * (x + 1)) ^ s := rpow_le_rpow hbx.le hub hs0
      _ = (b + 1) ^ s * (x + 1) ^ s := mul_rpow (by linarith) hx1.le
  rw [hdecomp]
  have hrhs : (b + 1 + m) ^ m * (b + 1) ^ s * (x + 1) ^ (a - b) =
      ((b + 1 + m) ^ m * (x + 1) ^ m) * ((b + 1) ^ s * (x + 1) ^ s) := by
    have hexp : (x + 1) ^ (a - b) = (x + 1) ^ m * (x + 1) ^ s := by
      rw [← rpow_natCast (x + 1) m, ← rpow_add hx1]
      congr 1; dsimp [s, d]; ring
    rw [hexp]; ring
  rw [hrhs]
  exact mul_le_mul hprod hwendel (div_nonneg (Gamma_pos_of_pos hbxs).le (Gamma_pos_of_pos hbx).le)
    (by positivity)

/-- Lower Wendel polynomial bound along natural-number shifts for `0 < b < a`. -/
theorem exists_mul_rpow_le_shiftedGammaRatio_nat {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    ∃ c > 0, ∀ k : ℕ, c * ((k : ℝ) + 1) ^ (a - b) ≤ shiftedGammaRatio a b k := by
  obtain ⟨c, hc, hle⟩ := exists_mul_rpow_le_shiftedGammaRatio hb hab
  exact ⟨c, hc, fun k ↦ hle k (Nat.cast_nonneg k)⟩

/-- For `0 < b < a`, `Real.shiftedGammaRatio a b x → +∞` as `x → +∞`. -/
theorem tendsto_shiftedGammaRatio_atTop {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    Tendsto (shiftedGammaRatio a b) atTop atTop := by
  obtain ⟨c, hc, hle⟩ := exists_mul_rpow_le_shiftedGammaRatio hb hab
  have hpow : Tendsto (fun x : ℝ ↦ c * (x + 1) ^ (a - b)) atTop atTop :=
    ((tendsto_rpow_atTop (sub_pos.mpr hab)).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_id)).const_mul_atTop hc
  exact tendsto_atTop_mono' atTop
    ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ hle x hx) hpow

/-- For `0 < b < a`, `k ↦ Real.shiftedGammaRatio a b k` diverges to `+∞`. -/
theorem tendsto_shiftedGammaRatio_nat_atTop {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    Tendsto (fun k : ℕ ↦ shiftedGammaRatio a b k) atTop atTop :=
  (tendsto_shiftedGammaRatio_atTop hb hab).comp tendsto_natCast_atTop_atTop

/-! ### Bigraded spectral multipliers and sharp spectral gap -/

/-- The bigraded spectral multiplier
`λ_{j,k}(a, b) = shiftedGammaRatio a b j * shiftedGammaRatio a b k`. -/
noncomputable def bigradedGammaEigenvalue (a b : ℝ) (j k : ℕ) : ℝ :=
  shiftedGammaRatio a b j * shiftedGammaRatio a b k

/-- Definitional unfolding of `Real.bigradedGammaEigenvalue`. -/
theorem bigradedGammaEigenvalue_def (a b : ℝ) (j k : ℕ) :
    bigradedGammaEigenvalue a b j k = shiftedGammaRatio a b j * shiftedGammaRatio a b k := rfl

/-- Symmetry of `Real.bigradedGammaEigenvalue` in its bidegree indices. -/
theorem bigradedGammaEigenvalue_comm (a b : ℝ) (j k : ℕ) :
    bigradedGammaEigenvalue a b j k = bigradedGammaEigenvalue a b k j := by
  rw [bigradedGammaEigenvalue_def, bigradedGammaEigenvalue_def, mul_comm]

/-- Positivity of `Real.bigradedGammaEigenvalue a b j k` for `0 < a` and `0 < b`. -/
theorem bigradedGammaEigenvalue_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j k : ℕ) :
    0 < bigradedGammaEigenvalue a b j k :=
  mul_pos (shiftedGammaRatio_pos (by positivity) (by positivity))
    (shiftedGammaRatio_pos (by positivity) (by positivity))

/-- Nonvanishing of `Real.bigradedGammaEigenvalue a b j k` for `0 < a` and `0 < b`. -/
theorem bigradedGammaEigenvalue_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j k : ℕ) :
    bigradedGammaEigenvalue a b j k ≠ 0 :=
  (bigradedGammaEigenvalue_pos ha hb j k).ne'

/-- Exact ratio `λ_{1,0} = (a / b) * λ_{0,0}` for `0 < a` and `0 < b`. -/
theorem bigradedGammaEigenvalue_one_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    bigradedGammaEigenvalue a b 1 0 = (a / b) * bigradedGammaEigenvalue a b 0 0 := by
  rw [bigradedGammaEigenvalue_def, bigradedGammaEigenvalue_def]
  have h1 : shiftedGammaRatio a b (1 : ℕ) = (a / b) * shiftedGammaRatio a b (0 : ℕ) := by
    simpa using shiftedGammaRatio_add_one (a := a) (b := b) (x := 0)
      (by simpa using ha.ne') (by simpa using hb.ne')
  rw [h1, mul_assoc]

/-- Exact ratio `λ_{0,1} = (a / b) * λ_{0,0}` for `0 < a` and `0 < b`. -/
theorem bigradedGammaEigenvalue_zero_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    bigradedGammaEigenvalue a b 0 1 = (a / b) * bigradedGammaEigenvalue a b 0 0 := by
  rw [bigradedGammaEigenvalue_comm, bigradedGammaEigenvalue_one_zero ha hb]

/-- Exact ratio `λ_{2,0} = ((a + 1) / (b + 1)) * λ_{1,0}` for `0 < a` and `0 < b`. -/
theorem bigradedGammaEigenvalue_two_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    bigradedGammaEigenvalue a b 2 0 = ((a + 1) / (b + 1)) * bigradedGammaEigenvalue a b 1 0 := by
  rw [bigradedGammaEigenvalue_def, bigradedGammaEigenvalue_def]
  have h2 : shiftedGammaRatio a b (2 : ℕ) =
      ((a + 1) / (b + 1)) * shiftedGammaRatio a b (1 : ℕ) := by
    have hstep := shiftedGammaRatio_add_one (a := a) (b := b) (x := 1)
      (by positivity) (by positivity)
    rw [show ((2 : ℕ) : ℝ) = (1 : ℝ) + 1 by norm_num, Nat.cast_one]
    exact hstep
  rw [h2, mul_assoc]

/-- Exact ratio `λ_{0,2} = ((a + 1) / (b + 1)) * λ_{1,0}` for `0 < a` and `0 < b`. -/
theorem bigradedGammaEigenvalue_zero_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    bigradedGammaEigenvalue a b 0 2 = ((a + 1) / (b + 1)) * bigradedGammaEigenvalue a b 1 0 := by
  rw [bigradedGammaEigenvalue_comm, bigradedGammaEigenvalue_two_zero ha hb]

/-- Exact ratio `λ_{1,1} = (a / b) * λ_{1,0}` for `0 < a` and `0 < b`. -/
theorem bigradedGammaEigenvalue_one_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    bigradedGammaEigenvalue a b 1 1 = (a / b) * bigradedGammaEigenvalue a b 1 0 := by
  rw [bigradedGammaEigenvalue_def, bigradedGammaEigenvalue_def]
  have h1 : shiftedGammaRatio a b (1 : ℕ) = (a / b) * shiftedGammaRatio a b (0 : ℕ) := by
    simpa using shiftedGammaRatio_add_one (a := a) (b := b) (x := 0)
      (by simpa using ha.ne') (by simpa using hb.ne')
  conv_lhs => rhs; rw [h1]
  ring

/-- For `0 < b < a`, `λ_{0,0} < λ_{1,0}`. -/
theorem bigradedGammaEigenvalue_zero_zero_lt_one_zero {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    bigradedGammaEigenvalue a b 0 0 < bigradedGammaEigenvalue a b 1 0 := by
  rw [bigradedGammaEigenvalue_one_zero (hb.trans hab) hb]
  have hpos := bigradedGammaEigenvalue_pos (hb.trans hab) hb 0 0
  have hgt : 1 < a / b := (one_lt_div hb).mpr hab
  nlinarith

/-- For `0 < b < a`, `λ_{1,0} < λ_{2,0}`. -/
theorem bigradedGammaEigenvalue_one_zero_lt_two_zero {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    bigradedGammaEigenvalue a b 1 0 < bigradedGammaEigenvalue a b 2 0 := by
  rw [bigradedGammaEigenvalue_two_zero (hb.trans hab) hb]
  have hpos := bigradedGammaEigenvalue_pos (hb.trans hab) hb 1 0
  have hgt : 1 < (a + 1) / (b + 1) := (one_lt_div (by linarith)).mpr (by linarith)
  nlinarith

/-- For `0 < b < a`, `λ_{2,0} < λ_{1,1}` because `(a + 1) / (b + 1) < a / b`. -/
theorem bigradedGammaEigenvalue_two_zero_lt_one_one {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    bigradedGammaEigenvalue a b 2 0 < bigradedGammaEigenvalue a b 1 1 := by
  rw [bigradedGammaEigenvalue_two_zero (hb.trans hab) hb,
    bigradedGammaEigenvalue_one_one (hb.trans hab) hb]
  have hratio : (a + 1) / (b + 1) < a / b := by
    rw [div_lt_div_iff₀ (by linarith) hb]
    nlinarith
  exact mul_lt_mul_of_pos_right hratio (bigradedGammaEigenvalue_pos (hb.trans hab) hb 1 0)

/-- Coordinatewise monotonicity of `Real.bigradedGammaEigenvalue` for `0 < b < a`. -/
theorem bigradedGammaEigenvalue_le_of_le {a b : ℝ} (hb : 0 < b) (hab : b < a)
    {j₁ k₁ j₂ k₂ : ℕ} (hj : j₁ ≤ j₂) (hk : k₁ ≤ k₂) :
    bigradedGammaEigenvalue a b j₁ k₁ ≤ bigradedGammaEigenvalue a b j₂ k₂ := by
  have hmono := (strictMono_shiftedGammaRatio_nat hb hab).monotone
  have ha : 0 < a := hb.trans hab
  rw [bigradedGammaEigenvalue_def, bigradedGammaEigenvalue_def]
  exact mul_le_mul (hmono hj) (hmono hk)
    (shiftedGammaRatio_pos (by positivity) (by positivity)).le
    (shiftedGammaRatio_pos (by positivity) (by positivity)).le

/-- Coordinatewise strict monotonicity of `Real.bigradedGammaEigenvalue` for `0 < b < a`. -/
theorem bigradedGammaEigenvalue_lt_of_le_of_ne {a b : ℝ} (hb : 0 < b) (hab : b < a)
    {j₁ k₁ j₂ k₂ : ℕ} (hj : j₁ ≤ j₂) (hk : k₁ ≤ k₂) (hne : (j₁, k₁) ≠ (j₂, k₂)) :
    bigradedGammaEigenvalue a b j₁ k₁ < bigradedGammaEigenvalue a b j₂ k₂ := by
  have hmono := strictMono_shiftedGammaRatio_nat hb hab
  have ha : 0 < a := hb.trans hab
  rw [bigradedGammaEigenvalue_def, bigradedGammaEigenvalue_def]
  rcases lt_or_eq_of_le hj with hjlt | rfl
  · calc shiftedGammaRatio a b j₁ * shiftedGammaRatio a b k₁
        < shiftedGammaRatio a b j₂ * shiftedGammaRatio a b k₁ :=
          mul_lt_mul_of_pos_right (hmono hjlt)
            (shiftedGammaRatio_pos (by positivity) (by positivity))
      _ ≤ shiftedGammaRatio a b j₂ * shiftedGammaRatio a b k₂ :=
          mul_le_mul_of_nonneg_left (hmono.monotone hk)
            (shiftedGammaRatio_pos (by positivity) (by positivity)).le
  · have hklt : k₁ < k₂ := lt_of_le_of_ne hk fun h ↦ hne (Prod.ext rfl h)
    exact mul_lt_mul_of_pos_left (hmono hklt)
      (shiftedGammaRatio_pos (by positivity) (by positivity))

/-- Every mode with total degree `j + k ≥ 2` satisfies `λ_{2,0} ≤ λ_{j,k}` for `0 < b < a`. -/
theorem bigradedGammaEigenvalue_two_zero_le {a b : ℝ} (hb : 0 < b) (hab : b < a)
    {j k : ℕ} (hjk : 2 ≤ j + k) :
    bigradedGammaEigenvalue a b 2 0 ≤ bigradedGammaEigenvalue a b j k := by
  by_cases hj : 2 ≤ j
  · exact bigradedGammaEigenvalue_le_of_le hb hab hj (Nat.zero_le k)
  · by_cases hk : 2 ≤ k
    · rw [bigradedGammaEigenvalue_comm a b 2 0]
      exact bigradedGammaEigenvalue_le_of_le hb hab (Nat.zero_le j) hk
    · have hj1 : j = 1 := by omega
      have hk1 : k = 1 := by omega
      subst hj1; subst hk1
      exact (bigradedGammaEigenvalue_two_zero_lt_one_one hb hab).le

/-- Exact characterization of the level set `λ_{j,k} = λ_{1,0}` for `0 < b < a`. -/
theorem bigradedGammaEigenvalue_eq_one_zero_iff {a b : ℝ} (hb : 0 < b) (hab : b < a) (j k : ℕ) :
    bigradedGammaEigenvalue a b j k = bigradedGammaEigenvalue a b 1 0 ↔
      (j = 1 ∧ k = 0) ∨ (j = 0 ∧ k = 1) := by
  constructor
  · intro heq
    by_cases h0 : j + k = 0
    · have hj : j = 0 := by omega
      have hk : k = 0 := by omega
      subst hj; subst hk
      exact absurd heq (bigradedGammaEigenvalue_zero_zero_lt_one_zero hb hab).ne
    · by_cases h1 : j + k = 1
      · omega
      · have hgt : bigradedGammaEigenvalue a b 1 0 < bigradedGammaEigenvalue a b j k :=
          (bigradedGammaEigenvalue_one_zero_lt_two_zero hb hab).trans_le
            (bigradedGammaEigenvalue_two_zero_le hb hab (by omega))
        exact absurd heq hgt.ne'
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact bigradedGammaEigenvalue_comm a b 0 1

/-- Exact characterization of the strict sublevel set `λ_{j,k} < λ_{1,0}` for `0 < b < a`. -/
theorem bigradedGammaEigenvalue_lt_one_zero_iff {a b : ℝ} (hb : 0 < b) (hab : b < a) (j k : ℕ) :
    bigradedGammaEigenvalue a b j k < bigradedGammaEigenvalue a b 1 0 ↔ j = 0 ∧ k = 0 := by
  constructor
  · intro hlt
    by_cases h0 : j + k = 0
    · omega
    · by_cases h1 : j + k = 1
      · have heq : bigradedGammaEigenvalue a b j k = bigradedGammaEigenvalue a b 1 0 :=
          (bigradedGammaEigenvalue_eq_one_zero_iff hb hab j k).mpr (by omega)
        exact absurd heq hlt.ne
      · have hgt : bigradedGammaEigenvalue a b 1 0 < bigradedGammaEigenvalue a b j k :=
          (bigradedGammaEigenvalue_one_zero_lt_two_zero hb hab).trans_le
            (bigradedGammaEigenvalue_two_zero_le hb hab (by omega))
        exact absurd hlt (not_lt.mpr hgt.le)
  · rintro ⟨rfl, rfl⟩
    exact bigradedGammaEigenvalue_zero_zero_lt_one_zero hb hab

/-- Exact characterization of the strict superlevel set `λ_{1,0} < λ_{j,k}` for `0 < b < a`. -/
theorem bigradedGammaEigenvalue_one_zero_lt_iff {a b : ℝ} (hb : 0 < b) (hab : b < a) (j k : ℕ) :
    bigradedGammaEigenvalue a b 1 0 < bigradedGammaEigenvalue a b j k ↔ 2 ≤ j + k := by
  constructor
  · intro hlt
    by_contra hlt2
    have hcases : (j = 0 ∧ k = 0) ∨ (j = 1 ∧ k = 0) ∨ (j = 0 ∧ k = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | h1
    · exact absurd hlt (not_lt.mpr (bigradedGammaEigenvalue_zero_zero_lt_one_zero hb hab).le)
    · have heq := (bigradedGammaEigenvalue_eq_one_zero_iff hb hab j k).mpr h1
      exact absurd heq hlt.ne'
  · intro hjk
    exact (bigradedGammaEigenvalue_one_zero_lt_two_zero hb hab).trans_le
      (bigradedGammaEigenvalue_two_zero_le hb hab hjk)

/-- Cofinite divergence of `Real.bigradedGammaEigenvalue` for `0 < b < a`. -/
theorem tendsto_bigradedGammaEigenvalue_cofinite_atTop {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    Tendsto (fun p : ℕ × ℕ ↦ bigradedGammaEigenvalue a b p.1 p.2) cofinite atTop := by
  rw [tendsto_atTop]
  intro M
  have ha : 0 < a := hb.trans hab
  set r₀ : ℝ := shiftedGammaRatio a b (0 : ℕ)
  have hr₀ : 0 < r₀ := shiftedGammaRatio_pos (by positivity) (by positivity)
  have hmono := (strictMono_shiftedGammaRatio_nat hb hab).monotone
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (tendsto_atTop.mp (tendsto_shiftedGammaRatio_nat_atTop hb hab) (M / r₀))
  rw [Filter.eventually_cofinite]
  refine ((Finset.range N ×ˢ Finset.range N).finite_toSet).subset fun p hp ↦ ?_
  simp only [Set.mem_ofPred_eq] at hp
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  by_contra hnot
  have hge : N ≤ p.1 ∨ N ≤ p.2 := by
    by_contra hlt
    push Not at hlt
    exact hnot hlt
  apply hp
  rw [bigradedGammaEigenvalue_def]
  rcases hge with h1 | h2
  · have hm : M ≤ shiftedGammaRatio a b p.1 * r₀ := by
      have := mul_le_mul_of_nonneg_right (hN p.1 h1) hr₀.le
      rwa [div_mul_cancel₀ _ hr₀.ne'] at this
    exact hm.trans (mul_le_mul_of_nonneg_left (hmono (Nat.zero_le p.2))
      (shiftedGammaRatio_pos (by positivity) (by positivity)).le)
  · have hm : M ≤ r₀ * shiftedGammaRatio a b p.2 := by
      have := mul_le_mul_of_nonneg_left (hN p.2 h2) hr₀.le
      rwa [mul_div_cancel₀ _ hr₀.ne'] at this
    exact hm.trans (mul_le_mul_of_nonneg_right (hmono (Nat.zero_le p.1))
      (shiftedGammaRatio_pos (by positivity) (by positivity)).le)

/-- Reciprocal vanishing of `Real.bigradedGammaEigenvalue` along the cofinite filter for
`0 < b < a`. -/
theorem tendsto_inv_bigradedGammaEigenvalue_cofinite_zero {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    Tendsto (fun p : ℕ × ℕ ↦ (bigradedGammaEigenvalue a b p.1 p.2)⁻¹) cofinite (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_bigradedGammaEigenvalue_cofinite_atTop hb hab)

/-- The perturbed bigraded spectral multiplier
`μ_{j,k}(a, b, c) = 1 - c * λ_{1,0}(a, b) / λ_{j,k}(a, b)`. -/
noncomputable def bigradedPerturbEigenvalue (a b c : ℝ) (j k : ℕ) : ℝ :=
  1 - c * bigradedGammaEigenvalue a b 1 0 / bigradedGammaEigenvalue a b j k

/-- Definitional unfolding of `Real.bigradedPerturbEigenvalue`. -/
theorem bigradedPerturbEigenvalue_def (a b c : ℝ) (j k : ℕ) :
    bigradedPerturbEigenvalue a b c j k =
      1 - c * bigradedGammaEigenvalue a b 1 0 / bigradedGammaEigenvalue a b j k := rfl

/-- Symmetry of `Real.bigradedPerturbEigenvalue` in its bidegree indices. -/
theorem bigradedPerturbEigenvalue_comm (a b c : ℝ) (j k : ℕ) :
    bigradedPerturbEigenvalue a b c j k = bigradedPerturbEigenvalue a b c k j := by
  rw [bigradedPerturbEigenvalue_def, bigradedPerturbEigenvalue_def,
    bigradedGammaEigenvalue_comm a b j k]

/-- Along the cofinite filter on `ℕ × ℕ`, `bigradedPerturbEigenvalue a b c` converges to `1` for
every `c : ℝ` and `0 < b < a`. -/
theorem tendsto_bigradedPerturbEigenvalue_cofinite {a b : ℝ} (hb : 0 < b) (hab : b < a) (c : ℝ) :
    Tendsto (fun p : ℕ × ℕ ↦ bigradedPerturbEigenvalue a b c p.1 p.2) cofinite (𝓝 1) := by
  have hlim : Tendsto
      (fun p : ℕ × ℕ ↦ 1 - (c * bigradedGammaEigenvalue a b 1 0) *
        (bigradedGammaEigenvalue a b p.1 p.2)⁻¹)
      cofinite (𝓝 (1 - (c * bigradedGammaEigenvalue a b 1 0) * 0)) :=
    tendsto_const_nhds.sub
      ((tendsto_inv_bigradedGammaEigenvalue_cofinite_zero hb hab).const_mul _)
  simpa only [mul_zero, sub_zero, ← div_eq_mul_inv, ← bigradedPerturbEigenvalue_def] using hlim

/-- At `(0, 0)` with `c = 1`, `μ_{0,0} = -(a - b) / b` for `0 < a` and `0 < b`. -/
theorem bigradedPerturbEigenvalue_one_zero_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    bigradedPerturbEigenvalue a b 1 0 0 = -(a - b) / b := by
  rw [bigradedPerturbEigenvalue_def, one_mul, bigradedGammaEigenvalue_one_zero ha hb,
    mul_div_cancel_right₀ _ (bigradedGammaEigenvalue_ne_zero ha hb 0 0)]
  field_simp [hb.ne']
  ring

/-- For `0 < b < a`, the `(0, 0)` critical perturbed eigenvalue is strictly negative. -/
theorem bigradedPerturbEigenvalue_one_zero_zero_neg {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    bigradedPerturbEigenvalue a b 1 0 0 < 0 := by
  rw [bigradedPerturbEigenvalue_one_zero_zero (hb.trans hab) hb, neg_div]
  exact neg_lt_zero.mpr (div_pos (sub_pos.mpr hab) hb)

/-- At `(1, 0)` with `c = 1`, `μ_{1,0} = 0` for `0 < a` and `0 < b`. -/
theorem bigradedPerturbEigenvalue_one_one_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    bigradedPerturbEigenvalue a b 1 1 0 = 0 := by
  rw [bigradedPerturbEigenvalue_def, one_mul, div_self (bigradedGammaEigenvalue_ne_zero ha hb 1 0),
    sub_self]

/-- At `(0, 1)` with `c = 1`, `μ_{0,1} = 0` for `0 < a` and `0 < b`. -/
theorem bigradedPerturbEigenvalue_one_zero_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    bigradedPerturbEigenvalue a b 1 0 1 = 0 := by
  rw [bigradedPerturbEigenvalue_comm, bigradedPerturbEigenvalue_one_one_zero ha hb]

/-- At `(2, 0)` with `c = 1`, `μ_{2,0} = (a - b) / (a + 1)` for `0 < a` and `0 < b`. -/
theorem bigradedPerturbEigenvalue_one_two_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    bigradedPerturbEigenvalue a b 1 2 0 = (a - b) / (a + 1) := by
  rw [bigradedPerturbEigenvalue_def, one_mul, bigradedGammaEigenvalue_two_zero ha hb,
    div_mul_cancel_right₀ (bigradedGammaEigenvalue_ne_zero ha hb 1 0), inv_div]
  field_simp [(by linarith : a + 1 ≠ 0)]
  ring

/-- At `(0, 2)` with `c = 1`, `μ_{0,2} = (a - b) / (a + 1)` for `0 < a` and `0 < b`. -/
theorem bigradedPerturbEigenvalue_one_zero_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    bigradedPerturbEigenvalue a b 1 0 2 = (a - b) / (a + 1) := by
  rw [bigradedPerturbEigenvalue_comm, bigradedPerturbEigenvalue_one_two_zero ha hb]

/-- At `(1, 1)` with `c = 1`, `μ_{1,1} = (a - b) / a` for `0 < a` and `0 < b`. -/
theorem bigradedPerturbEigenvalue_one_one_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    bigradedPerturbEigenvalue a b 1 1 1 = (a - b) / a := by
  rw [bigradedPerturbEigenvalue_def, one_mul, bigradedGammaEigenvalue_one_one ha hb,
    div_mul_cancel_right₀ (bigradedGammaEigenvalue_ne_zero ha hb 1 0), inv_div]
  field_simp [ha.ne']

/-- Exact kernel characterization for `c = 1` and `0 < b < a`:
`μ_{j,k} = 0 ↔ (j = 1 ∧ k = 0) ∨ (j = 0 ∧ k = 1)`. -/
theorem bigradedPerturbEigenvalue_one_eq_zero_iff {a b : ℝ} (hb : 0 < b) (hab : b < a) (j k : ℕ) :
    bigradedPerturbEigenvalue a b 1 j k = 0 ↔ (j = 1 ∧ k = 0) ∨ (j = 0 ∧ k = 1) := by
  have ha : 0 < a := hb.trans hab
  rw [bigradedPerturbEigenvalue_def, one_mul, sub_eq_zero,
    eq_div_iff (bigradedGammaEigenvalue_ne_zero ha hb j k), one_mul]
  exact bigradedGammaEigenvalue_eq_one_zero_iff hb hab j k

/-- Exact negative-spectrum characterization for `c = 1` and `0 < b < a`:
`μ_{j,k} < 0 ↔ j = 0 ∧ k = 0`. -/
theorem bigradedPerturbEigenvalue_one_neg_iff {a b : ℝ} (hb : 0 < b) (hab : b < a) (j k : ℕ) :
    bigradedPerturbEigenvalue a b 1 j k < 0 ↔ j = 0 ∧ k = 0 := by
  have ha : 0 < a := hb.trans hab
  rw [bigradedPerturbEigenvalue_def, one_mul, sub_lt_zero,
    one_lt_div (bigradedGammaEigenvalue_pos ha hb j k)]
  exact bigradedGammaEigenvalue_lt_one_zero_iff hb hab j k

/-- Exact positive-spectrum characterization for `c = 1` and `0 < b < a`:
`0 < μ_{j,k} ↔ 2 ≤ j + k`. -/
theorem bigradedPerturbEigenvalue_one_pos_iff {a b : ℝ} (hb : 0 < b) (hab : b < a) (j k : ℕ) :
    0 < bigradedPerturbEigenvalue a b 1 j k ↔ 2 ≤ j + k := by
  have ha : 0 < a := hb.trans hab
  rw [bigradedPerturbEigenvalue_def, one_mul, sub_pos,
    div_lt_one (bigradedGammaEigenvalue_pos ha hb j k)]
  exact bigradedGammaEigenvalue_one_zero_lt_iff hb hab j k

/-- Positive-spectrum spectral gap for `0 < b < a`: for all `j + k ≥ 2`,
`(a - b) / (a + 1) ≤ bigradedPerturbEigenvalue a b 1 j k`. -/
theorem div_le_bigradedPerturbEigenvalue_one {a b : ℝ} (hb : 0 < b) (hab : b < a)
    {j k : ℕ} (hjk : 2 ≤ j + k) :
    (a - b) / (a + 1) ≤ bigradedPerturbEigenvalue a b 1 j k := by
  have ha : 0 < a := hb.trans hab
  rw [← bigradedPerturbEigenvalue_one_two_zero ha hb,
    bigradedPerturbEigenvalue_def, bigradedPerturbEigenvalue_def, one_mul]
  have hle : bigradedGammaEigenvalue a b 2 0 ≤ bigradedGammaEigenvalue a b j k :=
    bigradedGammaEigenvalue_two_zero_le hb hab hjk
  have hdiv : bigradedGammaEigenvalue a b 1 0 / bigradedGammaEigenvalue a b j k ≤
      bigradedGammaEigenvalue a b 1 0 / bigradedGammaEigenvalue a b 2 0 :=
    div_le_div_of_nonneg_left (bigradedGammaEigenvalue_pos ha hb 1 0).le
      (bigradedGammaEigenvalue_pos ha hb 2 0) hle
  linarith

/-- **Global non-kernel sharp spectral gap**: for `0 < b < a` and every `(j, k)` with `j + k ≠ 1`,
`(a - b) / (a + 1) ≤ |bigradedPerturbEigenvalue a b 1 j k|`. -/
theorem div_le_abs_bigradedPerturbEigenvalue_one {a b : ℝ} (hb : 0 < b) (hab : b < a)
    {j k : ℕ} (hjk : j + k ≠ 1) :
    (a - b) / (a + 1) ≤ |bigradedPerturbEigenvalue a b 1 j k| := by
  by_cases h0 : j + k = 0
  · have hj : j = 0 := by omega
    have hk : k = 0 := by omega
    subst hj; subst hk
    rw [bigradedPerturbEigenvalue_one_zero_zero (hb.trans hab) hb, neg_div, abs_neg,
      abs_of_pos (div_pos (sub_pos.mpr hab) hb)]
    exact div_le_div_of_nonneg_left (sub_pos.mpr hab).le hb (by linarith)
  · exact (div_le_bigradedPerturbEigenvalue_one hb hab (by omega)).trans (le_abs_self _)

/-- The sharp spectral gap `(a - b) / (a + 1)` is attained at `(2, 0)` for `0 < b < a`. -/
theorem abs_bigradedPerturbEigenvalue_one_two_zero {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    |bigradedPerturbEigenvalue a b 1 2 0| = (a - b) / (a + 1) := by
  rw [bigradedPerturbEigenvalue_one_two_zero (hb.trans hab) hb,
    abs_of_pos (div_pos (sub_pos.mpr hab) (by linarith))]

/-- The sharp spectral gap `(a - b) / (a + 1)` is attained at `(0, 2)` for `0 < b < a`. -/
theorem abs_bigradedPerturbEigenvalue_one_zero_two {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    |bigradedPerturbEigenvalue a b 1 0 2| = (a - b) / (a + 1) := by
  rw [bigradedPerturbEigenvalue_comm, abs_bigradedPerturbEigenvalue_one_two_zero hb hab]

/-! ### Concrete nontrivial witnesses -/

/-- Explicit polynomial witness for `a = 2, b = 1`: `shiftedGammaRatio 2 1 x = x + 1` for
`0 < 1 + x`. -/
theorem shiftedGammaRatio_two_one {x : ℝ} (hx : 0 < 1 + x) :
    shiftedGammaRatio 2 1 x = x + 1 := by
  rw [shiftedGammaRatio_def, show (2 : ℝ) + x = (1 + x) + 1 by ring,
    Gamma_add_one hx.ne', mul_div_cancel_right₀ _ (Gamma_pos_of_pos hx).ne']
  ring

/-- Explicit reciprocal witness for `a = 1, b = 2`: `shiftedGammaRatio 1 2 x = (x + 1)⁻¹` for
`0 < 1 + x`. -/
theorem shiftedGammaRatio_one_two {x : ℝ} (hx : 0 < 1 + x) :
    shiftedGammaRatio 1 2 x = (x + 1)⁻¹ := by
  rw [shiftedGammaRatio_swap, shiftedGammaRatio_two_one hx]

/-- Explicit bigraded eigenvalue formula at `(a, b) = (2, 1)`:
`bigradedGammaEigenvalue 2 1 j k = (j + 1) * (k + 1)`. -/
theorem bigradedGammaEigenvalue_two_one (j k : ℕ) :
    bigradedGammaEigenvalue 2 1 j k = ((j : ℝ) + 1) * ((k : ℝ) + 1) := by
  rw [bigradedGammaEigenvalue_def, shiftedGammaRatio_two_one (by positivity),
    shiftedGammaRatio_two_one (by positivity)]

/-- Concrete attainment of the sharp spectral gap `1 / 3` at `(a, b) = (2, 1)` and `(2, 0)`. -/
theorem bigradedPerturbEigenvalue_two_one_two_zero :
    bigradedPerturbEigenvalue 2 1 1 2 0 = 1 / 3 := by
  rw [bigradedPerturbEigenvalue_one_two_zero (by norm_num) (by norm_num)]
  norm_num

/-- Concrete non-kernel spectral gap witness at `(a, b) = (2, 1)`: every mode with `j + k ≠ 1`
satisfies `1 / 3 ≤ |bigradedPerturbEigenvalue 2 1 1 j k|`. -/
theorem one_third_le_abs_bigradedPerturbEigenvalue_two_one {j k : ℕ} (hjk : j + k ≠ 1) :
    (1 / 3 : ℝ) ≤ |bigradedPerturbEigenvalue 2 1 1 j k| := by
  simpa [show ((2 : ℝ) - 1) / (2 + 1) = 1 / 3 by norm_num] using
    div_le_abs_bigradedPerturbEigenvalue_one (a := 2) (b := 1) (by norm_num) (by norm_num) hjk

end Real
