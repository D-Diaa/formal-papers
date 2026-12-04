module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.FinCases

/-!
# Matrix and Normed-Ring Power Norm Suprema and Sastre–Ibáñez–Ruiz–Defez Bounds

This module develops upper bounds on the asymptotic growth of power norms `‖a ^ k‖` in an
arbitrary normed ring `𝔸` via the tail supremum `NumericalAnalysis.powerNormSup`:
$$
  \alpha_m(a) \coloneqq \sup_{k \ge \max(m, 1)} \|a^k\|^{1/k}.
$$
It establishes the basic calculus of `powerNormSup`, the finite-window recurrence reduction of
Sastre–Ibáñez–Ruiz–Defez (2013, Theorem 1), its two-step even and odd corollaries ($t = 2$), tail
power-series convergence and norm bounds in normed algebras, bridges to `gelfandRadius` and
`spectralRadius`, and nontrivial `Fin 2` witnesses under `Matrix.Norms.L2Operator` showing strict
sharpness over the one-step norm `‖a‖`.

## Main declarations

* `NumericalAnalysis.powerNormSup`, `NumericalAnalysis.powerNormSup_def`,
  `NumericalAnalysis.powerNormSup_nonneg`, `NumericalAnalysis.powerNormSup_zero_ring`,
  `NumericalAnalysis.powerNormSup_zero_eq_one`, `NumericalAnalysis.powerNormSup_le_norm`,
  `NumericalAnalysis.rpow_inv_le_powerNormSup`, `NumericalAnalysis.norm_pow_le_powerNormSup_pow`,
  `NumericalAnalysis.powerNormSup_le_of_forall`, `NumericalAnalysis.powerNormSup_antitone`,
  `NumericalAnalysis.powerNormSup_eq_zero_of_pow_eq_zero`: definition and basic properties of the
  tail power-norm supremum in a normed ring.
* `NumericalAnalysis.sirdIndexSet`, `NumericalAnalysis.sirdIndexSet_def`,
  `NumericalAnalysis.sirdIndexSet_nonempty`, `NumericalAnalysis.mem_sirdIndexSet`,
  `NumericalAnalysis.sirdIndexSet_card_le`, `NumericalAnalysis.existsUnique_dvd_mem_Ico`,
  `NumericalAnalysis.sirdAlpha`, `NumericalAnalysis.sirdAlpha_def`,
  `NumericalAnalysis.rpow_inv_le_sirdAlpha`, `NumericalAnalysis.sirdAlpha_nonneg`,
  `NumericalAnalysis.norm_pow_le_sirdAlpha_pow`, `NumericalAnalysis.powerNormSup_le_sirdAlpha`:
  the Sastre–Ibáñez–Ruiz–Defez index set, supremum bound, and power-norm recurrence theorem.
* `NumericalAnalysis.powerNormSup_le_of_even`, `NumericalAnalysis.max_sqrt_norm_sq_eq_even`,
  `NumericalAnalysis.powerNormSup_le_of_odd`: two-step ($t = 2$) even and odd corollaries.
* `NumericalAnalysis.norm_tsum_pow_ge_le_powerNormSup`,
  `NumericalAnalysis.gelfandRadius_le_powerNormSup`,
  `NumericalAnalysis.spectralRadius_le_ofReal_powerNormSup_of_normedField`,
  `NumericalAnalysis.spectralRadius_le_ofReal_powerNormSup`: tail power-series summability and
  norm estimates, Gelfand radius bound, and spectral radius bound.
* `NumericalAnalysis.jordanNilpotentTwo`, `NumericalAnalysis.jordanNilpotentTwo_apply`,
  `NumericalAnalysis.jordanNilpotentTwo_sq`, `NumericalAnalysis.powerNormSup_jordanNilpotentTwo`,
  `NumericalAnalysis.l2_opNorm_jordanNilpotentTwo`,
  `NumericalAnalysis.powerNormSup_jordanNilpotentTwo_lt_l2_opNorm`,
  `NumericalAnalysis.upperTriangularHalfOneTwo`,
  `NumericalAnalysis.upperTriangularHalfOneTwo_apply`,
  `NumericalAnalysis.one_lt_l2_opNorm_upperTriangularHalfOneTwo`,
  `NumericalAnalysis.powerNormSup_four_lt_l2_opNorm_upperTriangularHalfOneTwo`: concrete `Fin 2`
  witnesses under `Matrix.Norms.L2Operator`.
-/

public section

namespace NumericalAnalysis

/-! ### 1. Power Norm Supremum in Normed Rings -/

section PowerNormSup

variable {𝔸 : Type*} [NormedRing 𝔸]

/-- Tail supremum of $k$-th roots of power norms,
$\alpha_m(a) = \sup_{k \ge \max(m, 1)} \|a^k\|^{1/k}$, for an element `a` in a normed ring `𝔸`. -/
noncomputable def powerNormSup (a : 𝔸) (m : ℕ) : ℝ :=
  ⨆ k : {k : ℕ // max m 1 ≤ k}, ‖a ^ k.1‖ ^ ((k.1 : ℝ)⁻¹)

/-- Definitional unfolding of `NumericalAnalysis.powerNormSup`. -/
theorem powerNormSup_def (a : 𝔸) (m : ℕ) :
    powerNormSup a m = ⨆ k : {k : ℕ // max m 1 ≤ k}, ‖a ^ k.1‖ ^ ((k.1 : ℝ)⁻¹) := by
  rfl

/-- `powerNormSup a m` is always nonnegative. -/
theorem powerNormSup_nonneg (a : 𝔸) (m : ℕ) : 0 ≤ powerNormSup a m := by
  rw [powerNormSup_def]
  exact Real.iSup_nonneg fun k ↦ Real.rpow_nonneg (norm_nonneg _) _

/-- For the zero ring element, `powerNormSup 0 m = 0`. -/
@[simp]
theorem powerNormSup_zero_ring (m : ℕ) : powerNormSup (0 : 𝔸) m = 0 := by
  refine le_antisymm ?_ (powerNormSup_nonneg (0 : 𝔸) m)
  rw [powerNormSup_def]
  refine Real.iSup_le (fun k ↦ ?_) le_rfl
  have hk_ne : k.1 ≠ 0 := by have := k.2; omega
  have hk_inv : (k.1 : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hk_ne)
  simp [zero_pow hk_ne, hk_inv]

/-- `powerNormSup a m` is bounded above by the single-step norm `‖a‖`. -/
theorem powerNormSup_le_norm (a : 𝔸) (m : ℕ) : powerNormSup a m ≤ ‖a‖ := by
  rw [powerNormSup_def]
  refine Real.iSup_le (fun k ↦ ?_) (norm_nonneg a)
  have hk_pos : 0 < k.1 := by have := k.2; omega
  have hk_real : (0 : ℝ) < k.1 := Nat.cast_pos.mpr hk_pos
  rw [Real.rpow_inv_le_iff_of_pos (norm_nonneg _) (norm_nonneg _) hk_real, Real.rpow_natCast]
  exact norm_pow_le' a hk_pos

private lemma bddAbove_powerNormSup (a : 𝔸) (m : ℕ) :
    BddAbove (Set.range fun k : {k : ℕ // max m 1 ≤ k} ↦ ‖a ^ k.1‖ ^ ((k.1 : ℝ)⁻¹)) := by
  refine ⟨‖a‖, Set.forall_mem_range.2 fun k ↦ ?_⟩
  have hk_pos : 0 < k.1 := by have := k.2; omega
  have hk_real : (0 : ℝ) < k.1 := Nat.cast_pos.mpr hk_pos
  rw [Real.rpow_inv_le_iff_of_pos (norm_nonneg _) (norm_nonneg _) hk_real, Real.rpow_natCast]
  exact norm_pow_le' a hk_pos

/-- Each individual root `‖a ^ k‖ ^ (k⁻¹)` for `m ≤ k` and `1 ≤ k` is bounded by
`powerNormSup a m`. -/
theorem rpow_inv_le_powerNormSup {a : 𝔸} {m k : ℕ} (hm : m ≤ k) (hk : 1 ≤ k) :
    ‖a ^ k‖ ^ ((k : ℝ)⁻¹) ≤ powerNormSup a m := by
  rw [powerNormSup_def]
  exact le_ciSup (bddAbove_powerNormSup a m) ⟨k, max_le hm hk⟩

/-- Power-norm bound: `‖a ^ k‖ ≤ powerNormSup a m ^ k` for every `k ≥ max m 1`. -/
theorem norm_pow_le_powerNormSup_pow {a : 𝔸} {m k : ℕ} (hm : m ≤ k) (hk : 1 ≤ k) :
    ‖a ^ k‖ ≤ powerNormSup a m ^ k := by
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h := rpow_inv_le_powerNormSup (a := a) hm hk
  rw [Real.rpow_inv_le_iff_of_pos (norm_nonneg _) (powerNormSup_nonneg a m) hk_real,
    Real.rpow_natCast] at h
  exact h

/-- Universal characterization: if `c ≥ 0` satisfies `‖a ^ k‖ ≤ c ^ k` for all `k ≥ max m 1`,
then `powerNormSup a m ≤ c`. -/
theorem powerNormSup_le_of_forall {a : 𝔸} {m : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k : ℕ, max m 1 ≤ k → ‖a ^ k‖ ≤ c ^ k) :
    powerNormSup a m ≤ c := by
  rw [powerNormSup_def]
  refine Real.iSup_le (fun k ↦ ?_) hc
  have hk_real : (0 : ℝ) < k.1 := Nat.cast_pos.mpr (by have := k.2; omega)
  rw [Real.rpow_inv_le_iff_of_pos (norm_nonneg _) hc hk_real, Real.rpow_natCast]
  exact h k.1 k.2

/-- `powerNormSup a` is antitone in the cutoff index `m`. -/
theorem powerNormSup_antitone (a : 𝔸) : Antitone (powerNormSup a) := by
  intro m n hmn
  refine powerNormSup_le_of_forall (powerNormSup_nonneg a m) fun k hk ↦ ?_
  exact norm_pow_le_powerNormSup_pow (by omega) (by omega)

/-- `powerNormSup a 0 = powerNormSup a 1`. -/
@[simp]
theorem powerNormSup_zero_eq_one (a : 𝔸) : powerNormSup a 0 = powerNormSup a 1 := by
  refine le_antisymm ?_ (powerNormSup_antitone a (Nat.zero_le 1))
  refine powerNormSup_le_of_forall (powerNormSup_nonneg a 1) fun k hk ↦ ?_
  exact norm_pow_le_powerNormSup_pow (by omega) (by omega)

/-- If `a ^ n = 0` for some `n ≤ max m 1`, then `powerNormSup a m = 0`. -/
theorem powerNormSup_eq_zero_of_pow_eq_zero {a : 𝔸} {m n : ℕ} (hmn : n ≤ max m 1)
    (hn : a ^ n = 0) : powerNormSup a m = 0 := by
  refine le_antisymm ?_ (powerNormSup_nonneg a m)
  refine powerNormSup_le_of_forall le_rfl fun k hk ↦ ?_
  have hnk : n ≤ k := hmn.trans hk
  have hk_ne : k ≠ 0 := by omega
  have hak : a ^ k = 0 := by
    rw [← Nat.sub_add_cancel hnk, pow_add, hn, mul_zero]
  simp [hak, zero_pow hk_ne]

end PowerNormSup

/-! ### 2. Sastre–Ibáñez–Ruiz–Defez Theorem 1 -/

section SIRD

/-- The Sastre–Ibáñez–Ruiz–Defez index set `{t} ∪ ([l, l + t) \ {t₀})`. -/
def sirdIndexSet (l t t₀ : ℕ) : Finset ℕ :=
  insert t ((Finset.Ico l (l + t)).erase t₀)

/-- Definitional unfolding of `NumericalAnalysis.sirdIndexSet`. -/
theorem sirdIndexSet_def (l t t₀ : ℕ) :
    sirdIndexSet l t t₀ = insert t ((Finset.Ico l (l + t)).erase t₀) := by
  rfl

/-- `sirdIndexSet l t t₀` is always nonempty because it contains `t`. -/
@[simp]
theorem sirdIndexSet_nonempty (l t t₀ : ℕ) : (sirdIndexSet l t t₀).Nonempty := by
  rw [sirdIndexSet_def]
  exact Finset.insert_nonempty _ _

/-- Membership characterization for `sirdIndexSet`. -/
@[simp]
theorem mem_sirdIndexSet {l t t₀ j : ℕ} :
    j ∈ sirdIndexSet l t t₀ ↔ j = t ∨ (l ≤ j ∧ j < l + t ∧ j ≠ t₀) := by
  simp only [sirdIndexSet_def, Finset.mem_insert, Finset.mem_erase, Finset.mem_Ico]
  tauto

/-- When `t₀ ∈ [l, l + t)`, the index set `sirdIndexSet l t t₀` has cardinality at most `t`. -/
theorem sirdIndexSet_card_le {l t t₀ : ℕ} (hlt₀ : l ≤ t₀) (ht₀lt : t₀ < l + t) :
    (sirdIndexSet l t t₀).card ≤ t := by
  rw [sirdIndexSet_def]
  have hmem : t₀ ∈ Finset.Ico l (l + t) := Finset.mem_Ico.mpr ⟨hlt₀, ht₀lt⟩
  have herase : ((Finset.Ico l (l + t)).erase t₀).card = t - 1 := by
    rw [Finset.card_erase_of_mem hmem, Nat.card_Ico, Nat.add_sub_cancel_left]
  exact (Finset.card_insert_le _ _).trans (by rw [herase]; omega)

/-- For every `1 ≤ t` and `l : ℕ`, there exists a unique multiple `t₀` of `t` in `[l, l + t)`. -/
theorem existsUnique_dvd_mem_Ico {t : ℕ} (ht : 1 ≤ t) (l : ℕ) :
    ∃! t₀, t₀ ∈ Finset.Ico l (l + t) ∧ t ∣ t₀ := by
  have hmod : (l + t - 1) % t < t := Nat.mod_lt (l + t - 1) ht
  have hdiv : t * ((l + t - 1) / t) + (l + t - 1) % t = l + t - 1 := Nat.div_add_mod (l + t - 1) t
  have hmul : t * ((l + t - 1) / t) ≤ l + t - 1 := Nat.mul_div_le (l + t - 1) t
  have hleft : l ≤ t * ((l + t - 1) / t) := by omega
  have hright : t * ((l + t - 1) / t) < l + t := by omega
  refine ⟨t * ((l + t - 1) / t), ⟨Finset.mem_Ico.mpr ⟨hleft, hright⟩, dvd_mul_right t _⟩, ?_⟩
  rintro y ⟨hy, q, rfl⟩
  rw [Finset.mem_Ico] at hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : q + 1 ≤ (l + t - 1) / t := Nat.lt_of_mul_lt_mul_left hlt
    have hmul_le : t * (q + 1) ≤ t * ((l + t - 1) / t) := Nat.mul_le_mul_left t hstep
    rw [mul_add, mul_one] at hmul_le
    omega
  · have hstep : (l + t - 1) / t + 1 ≤ q := Nat.lt_of_mul_lt_mul_left hgt
    have hmul_le : t * ((l + t - 1) / t + 1) ≤ t * q := Nat.mul_le_mul_left t hstep
    rw [mul_add, mul_one] at hmul_le
    omega

/-- The Sastre–Ibáñez–Ruiz–Defez upper bound
$\max_{j \in \mathrm{sirdIndexSet}(l, t, t_0)} u(j)^{1/j}$. -/
noncomputable def sirdAlpha (l t t₀ : ℕ) (u : ℕ → ℝ) : ℝ :=
  (sirdIndexSet l t t₀).sup' (sirdIndexSet_nonempty l t t₀) (fun j ↦ u j ^ ((j : ℝ)⁻¹))

/-- Definitional unfolding of `NumericalAnalysis.sirdAlpha`. -/
theorem sirdAlpha_def (l t t₀ : ℕ) (u : ℕ → ℝ) :
    sirdAlpha l t t₀ u =
      (sirdIndexSet l t t₀).sup' (sirdIndexSet_nonempty l t t₀) (fun j ↦ u j ^ ((j : ℝ)⁻¹)) := by
  rfl

/-- Every index `j ∈ sirdIndexSet l t t₀` satisfies `u j ^ (j⁻¹) ≤ sirdAlpha l t t₀ u`. -/
theorem rpow_inv_le_sirdAlpha {l t t₀ j : ℕ} {u : ℕ → ℝ} (hj : j ∈ sirdIndexSet l t t₀) :
    u j ^ ((j : ℝ)⁻¹) ≤ sirdAlpha l t t₀ u := by
  rw [sirdAlpha_def]
  exact Finset.le_sup' (fun j ↦ u j ^ ((j : ℝ)⁻¹)) hj

/-- Whenever `0 ≤ u t`, `sirdAlpha l t t₀ u` is nonnegative. -/
theorem sirdAlpha_nonneg {l t t₀ : ℕ} {u : ℕ → ℝ} (hut : 0 ≤ u t) :
    0 ≤ sirdAlpha l t t₀ u :=
  (Real.rpow_nonneg hut _).trans (rpow_inv_le_sirdAlpha (mem_sirdIndexSet.mpr (Or.inl rfl)))

section Bounds

variable {𝔸 : Type*} [NormedRing 𝔸]

private lemma norm_pow_le_sirdAlpha_pow_of_mem {a : 𝔸} {l t t₀ j : ℕ} {u : ℕ → ℝ}
    (hj_pos : 1 ≤ j) (hj_mem : j ∈ sirdIndexSet l t t₀) (huj : 0 ≤ u j) (haj : ‖a ^ j‖ ≤ u j)
    (hα : 0 ≤ sirdAlpha l t t₀ u) :
    ‖a ^ j‖ ≤ sirdAlpha l t t₀ u ^ j := by
  have hj_real : (0 : ℝ) < j := Nat.cast_pos.mpr hj_pos
  have hsup : u j ^ ((j : ℝ)⁻¹) ≤ sirdAlpha l t t₀ u := rpow_inv_le_sirdAlpha hj_mem
  rw [Real.rpow_inv_le_iff_of_pos huj hα hj_real, Real.rpow_natCast] at hsup
  exact haj.trans hsup

/-- **Sastre–Ibáñez–Ruiz–Defez (2013, Theorem 1), pointwise power bound**:
Given `1 ≤ t ≤ l`, a multiple `t₀` of `t`, and upper bounds `u` on `‖a ^ t‖` and on `‖a ^ j‖` for
`j ∈ [l, l + t) \ {t₀}`, every power `k ≥ l` satisfies `‖a ^ k‖ ≤ sirdAlpha l t t₀ u ^ k`. -/
theorem norm_pow_le_sirdAlpha_pow {a : 𝔸} {l t t₀ : ℕ} {u : ℕ → ℝ}
    (ht : 1 ≤ t) (htl : t ≤ l) (hdvd : t ∣ t₀)
    (hut : 0 ≤ u t) (ha_t : ‖a ^ t‖ ≤ u t)
    (hu_Ico : ∀ j ∈ Finset.Ico l (l + t), j ≠ t₀ → 0 ≤ u j ∧ ‖a ^ j‖ ≤ u j)
    {k : ℕ} (hlk : l ≤ k) :
    ‖a ^ k‖ ≤ sirdAlpha l t t₀ u ^ k := by
  have hα : 0 ≤ sirdAlpha l t t₀ u := sirdAlpha_nonneg hut
  have h_t_pow : ‖a ^ t‖ ≤ sirdAlpha l t t₀ u ^ t :=
    norm_pow_le_sirdAlpha_pow_of_mem ht (mem_sirdIndexSet.mpr (Or.inl rfl)) hut ha_t hα
  have h_Ico_pow : ∀ j ∈ Finset.Ico l (l + t), ‖a ^ j‖ ≤ sirdAlpha l t t₀ u ^ j := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    by_cases hjt₀ : j = t₀
    · obtain ⟨q, hq⟩ := hdvd
      have hq_pos : 0 < q := by
        by_contra hq0
        have : q = 0 := by omega
        subst this
        omega
      have hpow_eq : a ^ j = (a ^ t) ^ q := by rw [hjt₀, hq, pow_mul]
      have hexp_eq : sirdAlpha l t t₀ u ^ j = (sirdAlpha l t t₀ u ^ t) ^ q := by
        rw [hjt₀, hq, pow_mul]
      rw [hpow_eq, hexp_eq]
      exact (norm_pow_le' (a ^ t) hq_pos).trans (pow_le_pow_left₀ (norm_nonneg _) h_t_pow q)
    · obtain ⟨huj, haj⟩ := hu_Ico j (Finset.mem_Ico.mpr hj) hjt₀
      have hj_pos : 1 ≤ j := by omega
      have hj_mem : j ∈ sirdIndexSet l t t₀ :=
        mem_sirdIndexSet.mpr (Or.inr ⟨hj.1, hj.2, hjt₀⟩)
      exact norm_pow_le_sirdAlpha_pow_of_mem hj_pos hj_mem huj haj hα
  set r := (k - l) % t
  set q := (k - l) / t
  have hr_lt : r < t := Nat.mod_lt (k - l) ht
  have hdiv : t * q + r = k - l := Nat.div_add_mod (k - l) t
  have hk_eq : l + r + t * q = k := by omega
  have hj_mem : l + r ∈ Finset.Ico l (l + t) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hj_pow : ‖a ^ (l + r)‖ ≤ sirdAlpha l t t₀ u ^ (l + r) := h_Ico_pow (l + r) hj_mem
  rw [← hk_eq]
  rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
  · simp [hq0, hj_pow]
  · rw [pow_add a (l + r) (t * q), pow_mul a t q,
      pow_add (sirdAlpha l t t₀ u) (l + r) (t * q), pow_mul (sirdAlpha l t t₀ u) t q]
    calc
      ‖a ^ (l + r) * (a ^ t) ^ q‖
        ≤ ‖a ^ (l + r)‖ * ‖(a ^ t) ^ q‖ := norm_mul_le _ _
      _ ≤ ‖a ^ (l + r)‖ * ‖a ^ t‖ ^ q := by
          gcongr
          exact norm_pow_le' (a ^ t) hq_pos
      _ ≤ sirdAlpha l t t₀ u ^ (l + r) * (sirdAlpha l t t₀ u ^ t) ^ q := by
          gcongr

/-- **Sastre–Ibáñez–Ruiz–Defez (2013, Theorem 1), supremum bound**:
Under the hypotheses of `norm_pow_le_sirdAlpha_pow`, `powerNormSup a l ≤ sirdAlpha l t t₀ u`. -/
theorem powerNormSup_le_sirdAlpha {a : 𝔸} {l t t₀ : ℕ} {u : ℕ → ℝ}
    (ht : 1 ≤ t) (htl : t ≤ l) (hdvd : t ∣ t₀)
    (hut : 0 ≤ u t) (ha_t : ‖a ^ t‖ ≤ u t)
    (hu_Ico : ∀ j ∈ Finset.Ico l (l + t), j ≠ t₀ → 0 ≤ u j ∧ ‖a ^ j‖ ≤ u j) :
    powerNormSup a l ≤ sirdAlpha l t t₀ u := by
  refine powerNormSup_le_of_forall (sirdAlpha_nonneg hut) fun k hk ↦ ?_
  exact norm_pow_le_sirdAlpha_pow ht htl hdvd hut ha_t hu_Ico ((le_max_left l 1).trans hk)

end Bounds

end SIRD

/-! ### 3. Two-Step Even and Odd Upper Bounds ($t = 2$) -/

section TwoStep

variable {𝔸 : Type*} [NormedRing 𝔸]

private lemma sqrt_norm_sq_le_odd_term (a : 𝔸) (p : ℕ) :
    ‖a ^ 2‖ ^ ((2 : ℝ)⁻¹) ≤ (‖a ^ 2‖ ^ p * ‖a‖) ^ (((2 * p + 1 : ℕ) : ℝ)⁻¹) := by
  have hx : 0 ≤ ‖a ^ 2‖ := norm_nonneg _
  have hy : 0 ≤ ‖a‖ := norm_nonneg _
  have hrhs_nonneg : 0 ≤ (‖a ^ 2‖ ^ p * ‖a‖) ^ (((2 * p + 1 : ℕ) : ℝ)⁻¹) :=
    Real.rpow_nonneg (mul_nonneg (pow_nonneg hx p) hy) _
  have hexp_pos : (0 : ℝ) < (2 * (2 * p + 1) : ℕ) := by positivity
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg hx _) hrhs_nonneg hexp_pos]
  have h1 : (‖a ^ 2‖ ^ ((2 : ℝ)⁻¹)) ^ ((2 * (2 * p + 1) : ℕ) : ℝ) =
      ‖a ^ 2‖ ^ (2 * p + 1) := by
    rw [← Real.rpow_mul hx]
    have hmul : (2 : ℝ)⁻¹ * ((2 * (2 * p + 1) : ℕ) : ℝ) = ((2 * p + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hmul, Real.rpow_natCast]
  have h2 : ((‖a ^ 2‖ ^ p * ‖a‖) ^ (((2 * p + 1 : ℕ) : ℝ)⁻¹)) ^
      ((2 * (2 * p + 1) : ℕ) : ℝ) = (‖a ^ 2‖ ^ p * ‖a‖) ^ 2 := by
    rw [← Real.rpow_mul (mul_nonneg (pow_nonneg hx p) hy)]
    have hne : ((2 * p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmul : ((2 * p + 1 : ℕ) : ℝ)⁻¹ * ((2 * (2 * p + 1) : ℕ) : ℝ) = (2 : ℕ) := by
      push_cast
      field_simp [hne]
    rw [hmul, Real.rpow_natCast]
  rw [h1, h2]
  have hsq : ‖a ^ 2‖ ≤ ‖a‖ ^ 2 := norm_pow_le' a (by norm_num)
  calc
    ‖a ^ 2‖ ^ (2 * p + 1) = (‖a ^ 2‖ ^ p) ^ 2 * ‖a ^ 2‖ := by
      rw [← pow_mul, mul_comm p 2, pow_succ]
    _ ≤ (‖a ^ 2‖ ^ p) ^ 2 * ‖a‖ ^ 2 := by gcongr
    _ = (‖a ^ 2‖ ^ p * ‖a‖) ^ 2 := by ring

/-- When `m` is even, the square-root bound `‖a ^ 2‖ ^ (1/2)` is dominated by the `(m + 1)`-th
root bound `(‖a ^ 2‖ ^ (m / 2) * ‖a‖) ^ (1 / (m + 1))`, so their maximum equals the latter. -/
theorem max_sqrt_norm_sq_eq_even (a : 𝔸) {m : ℕ} (hm : Even m) :
    max (‖a ^ 2‖ ^ ((2 : ℝ)⁻¹)) ((‖a ^ 2‖ ^ (m / 2) * ‖a‖) ^ ((m + 1 : ℝ)⁻¹)) =
      (‖a ^ 2‖ ^ (m / 2) * ‖a‖) ^ ((m + 1 : ℝ)⁻¹) := by
  obtain ⟨p, rfl⟩ := hm
  have hp : (p + p) / 2 = p := by omega
  have hcast : ((2 * p + 1 : ℕ) : ℝ) = (p + p : ℕ) + 1 := by push_cast; ring
  rw [hp, max_eq_right_iff, ← hcast]
  exact sqrt_norm_sq_le_odd_term a p

/-- Two-step ($t = 2$) even upper bound: for even `m ≥ 2`,
`powerNormSup a m ≤ (‖a ^ 2‖ ^ (m / 2) * ‖a‖) ^ (1 / (m + 1))`. -/
theorem powerNormSup_le_of_even (a : 𝔸) {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m) :
    powerNormSup a m ≤ (‖a ^ 2‖ ^ (m / 2) * ‖a‖) ^ ((m + 1 : ℝ)⁻¹) := by
  let u : ℕ → ℝ := fun j ↦ if j = 2 then ‖a ^ 2‖ else ‖a ^ 2‖ ^ (m / 2) * ‖a‖
  have hm_even : 2 * (m / 2) = m := by obtain ⟨p, rfl⟩ := hm; omega
  have hhalf_pos : 0 < m / 2 := by omega
  have hdvd : 2 ∣ m := even_iff_two_dvd.mp hm
  have hu2 : u 2 = ‖a ^ 2‖ := by simp [u]
  have hm1_ne : m + 1 ≠ 2 := by omega
  have hum1 : u (m + 1) = ‖a ^ 2‖ ^ (m / 2) * ‖a‖ := by simp [u, hm1_ne]
  have hsird : powerNormSup a m ≤ sirdAlpha m 2 m u := by
    refine powerNormSup_le_sirdAlpha (by norm_num) hm2 hdvd
      (by rw [hu2]; exact norm_nonneg _) (by rw [hu2]) ?_
    intro j hj hjm
    rw [Finset.mem_Ico] at hj
    have hj_eq : j = m + 1 := by omega
    rw [hj_eq]
    refine ⟨by rw [hum1]; positivity, ?_⟩
    rw [hum1, show a ^ (m + 1) = (a ^ 2) ^ (m / 2) * a by
      rw [← pow_mul, hm_even, pow_succ]]
    calc
      ‖(a ^ 2) ^ (m / 2) * a‖ ≤ ‖(a ^ 2) ^ (m / 2)‖ * ‖a‖ := norm_mul_le _ _
      _ ≤ ‖a ^ 2‖ ^ (m / 2) * ‖a‖ := by
          gcongr
          exact norm_pow_le' (a ^ 2) hhalf_pos
  have hmax : sirdAlpha m 2 m u ≤
      max (‖a ^ 2‖ ^ ((2 : ℝ)⁻¹)) ((‖a ^ 2‖ ^ (m / 2) * ‖a‖) ^ ((m + 1 : ℝ)⁻¹)) := by
    rw [sirdAlpha_def]
    refine Finset.sup'_le _ _ fun j hj ↦ ?_
    rw [mem_sirdIndexSet] at hj
    rcases hj with rfl | ⟨hj1, hj2, hjn⟩
    · rw [hu2]
      exact le_max_left _ _
    · have hj_eq : j = m + 1 := by omega
      rw [hj_eq, hum1]
      push_cast
      exact le_max_right _ _
  exact hsird.trans (hmax.trans_eq (max_sqrt_norm_sq_eq_even a hm))

/-- Two-step ($t = 2$) odd upper bound: for odd `m`,
`powerNormSup a m ≤ (‖a ^ 2‖ ^ ((m - 1) / 2) * ‖a‖) ^ (1 / m)`. -/
theorem powerNormSup_le_of_odd (a : 𝔸) {m : ℕ} (hm : Odd m) :
    powerNormSup a m ≤ (‖a ^ 2‖ ^ ((m - 1) / 2) * ‖a‖) ^ ((m : ℝ)⁻¹) := by
  rcases Nat.eq_or_lt_of_le (show 1 ≤ m by obtain ⟨p, rfl⟩ := hm; omega) with rfl | hm1
  · simp [powerNormSup_le_norm]
  · have hm3 : 3 ≤ m := by obtain ⟨p, rfl⟩ := hm; omega
    have hm2 : 2 ≤ m := by omega
    have hm_odd : 2 * ((m - 1) / 2) + 1 = m := by obtain ⟨p, rfl⟩ := hm; omega
    have hhalf_pos : 0 < (m - 1) / 2 := by omega
    have hdvd : 2 ∣ m + 1 := by obtain ⟨p, rfl⟩ := hm; exact ⟨p + 1, by omega⟩
    let u : ℕ → ℝ := fun j ↦ if j = 2 then ‖a ^ 2‖ else ‖a ^ 2‖ ^ ((m - 1) / 2) * ‖a‖
    have hu2 : u 2 = ‖a ^ 2‖ := by simp [u]
    have hm_ne : m ≠ 2 := by omega
    have hum : u m = ‖a ^ 2‖ ^ ((m - 1) / 2) * ‖a‖ := by simp [u, hm_ne]
    have hsird : powerNormSup a m ≤ sirdAlpha m 2 (m + 1) u := by
      refine powerNormSup_le_sirdAlpha (by norm_num) hm2 hdvd
        (by rw [hu2]; exact norm_nonneg _) (by rw [hu2]) ?_
      intro j hj hjn
      rw [Finset.mem_Ico] at hj
      have hj_eq : j = m := by omega
      rw [hj_eq]
      refine ⟨by rw [hum]; positivity, ?_⟩
      rw [hum, show a ^ m = (a ^ 2) ^ ((m - 1) / 2) * a by
        rw [← pow_mul, ← pow_succ, hm_odd]]
      calc
        ‖(a ^ 2) ^ ((m - 1) / 2) * a‖ ≤ ‖(a ^ 2) ^ ((m - 1) / 2)‖ * ‖a‖ := norm_mul_le _ _
        _ ≤ ‖a ^ 2‖ ^ ((m - 1) / 2) * ‖a‖ := by
            gcongr
            exact norm_pow_le' (a ^ 2) hhalf_pos
    have hmax : sirdAlpha m 2 (m + 1) u ≤
        max (‖a ^ 2‖ ^ ((2 : ℝ)⁻¹)) ((‖a ^ 2‖ ^ ((m - 1) / 2) * ‖a‖) ^ ((m : ℝ)⁻¹)) := by
      rw [sirdAlpha_def]
      refine Finset.sup'_le _ _ fun j hj ↦ ?_
      rw [mem_sirdIndexSet] at hj
      rcases hj with rfl | ⟨hj1, hj2, hjn⟩
      · rw [hu2]
        exact le_max_left _ _
      · have hj_eq : j = m := by omega
        rw [hj_eq, hum]
        exact le_max_right _ _
    have hle_odd : ‖a ^ 2‖ ^ ((2 : ℝ)⁻¹) ≤
        (‖a ^ 2‖ ^ ((m - 1) / 2) * ‖a‖) ^ ((m : ℝ)⁻¹) := by
      have hcast : ((2 * ((m - 1) / 2) + 1 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hm_odd
      rw [← hcast]
      exact sqrt_norm_sq_le_odd_term a ((m - 1) / 2)
    exact hsird.trans (hmax.trans (max_le hle_odd le_rfl))

end TwoStep

/-! ### 4. Tail Power-Series Bounds, Gelfand Radius, and Spectral Radius -/

section SeriesAndSpectrum

open scoped ENNReal

/-- Tail power-series summability and norm bound: if `1 ≤ m` and the scalar comparison series
`∑ k, ‖c (k + m)‖ * powerNormSup a m ^ (k + m)` converges, then `∑ k, c (k + m) • a ^ (k + m)`
is summable in `𝔸` and bounded in norm by the scalar sum. -/
theorem norm_tsum_pow_ge_le_powerNormSup {𝕜 𝔸 : Type*} [NormedField 𝕜] [NormedRing 𝔸]
    [NormedAlgebra 𝕜 𝔸] [CompleteSpace 𝔸] {a : 𝔸} {c : ℕ → 𝕜} {m : ℕ} (hm : 1 ≤ m)
    (hsum : Summable fun k : ℕ ↦ ‖c (k + m)‖ * powerNormSup a m ^ (k + m)) :
    Summable (fun k : ℕ ↦ c (k + m) • a ^ (k + m)) ∧
      ‖∑' k : ℕ, c (k + m) • a ^ (k + m)‖ ≤
        ∑' k : ℕ, ‖c (k + m)‖ * powerNormSup a m ^ (k + m) := by
  have hle : ∀ k : ℕ, ‖c (k + m) • a ^ (k + m)‖ ≤
      ‖c (k + m)‖ * powerNormSup a m ^ (k + m) := by
    intro k
    calc
      ‖c (k + m) • a ^ (k + m)‖ ≤ ‖c (k + m)‖ * ‖a ^ (k + m)‖ := norm_smul_le _ _
      _ ≤ ‖c (k + m)‖ * powerNormSup a m ^ (k + m) := by
          gcongr
          exact norm_pow_le_powerNormSup_pow (by omega) (by omega)
  exact ⟨Summable.of_norm_bounded hsum hle, tsum_of_norm_bounded hsum.hasSum hle⟩

/-- The Gelfand radius is bounded above by `powerNormSup a m` for every `m : ℕ`. -/
theorem gelfandRadius_le_powerNormSup {𝔸 : Type*} [NormedRing 𝔸] (a : 𝔸) (m : ℕ) :
    gelfandRadius a ≤ powerNormSup a m := by
  have hm_ne : max m 1 ≠ 0 := by omega
  refine (gelfandRadius_le_norm_pow a hm_ne).trans ?_
  exact rpow_inv_le_powerNormSup (le_max_left m 1) (le_max_right m 1)

/-- Spectral radius bound over any normed field `𝕜`:
`spectralRadius 𝕜 a ≤ ENNReal.ofReal (powerNormSup a m)`. -/
theorem spectralRadius_le_ofReal_powerNormSup_of_normedField (𝕜 : Type*) {𝔸 : Type*}
    [NormedField 𝕜] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸] [CompleteSpace 𝔸] (a : 𝔸) (m : ℕ) :
    spectralRadius 𝕜 a ≤ ENNReal.ofReal (powerNormSup a m) := by
  refine (spectrum.spectralRadius_le_liminf_pow_nnNorm_pow_one_div 𝕜 a).trans ?_
  refine Filter.liminf_le_of_frequently_le (Filter.Eventually.frequently ?_)
  filter_upwards [Filter.eventually_ge_atTop (max m 1)] with n hn
  have hm_le : m ≤ n := (le_max_left m 1).trans hn
  have h1_le : 1 ≤ n := (le_max_right m 1).trans hn
  have hrpow : (‖a ^ n‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ)) =
      ENNReal.ofReal (‖a ^ n‖ ^ ((n : ℝ)⁻¹)) := by
    rw [one_div, ← ENNReal.coe_rpow_of_nonneg _ (by positivity)]
    rw [ENNReal.ofReal_eq_coe_nnreal (Real.rpow_nonneg (norm_nonneg _) _)]
    congr 1
  rw [hrpow]
  exact ENNReal.ofReal_le_ofReal (rpow_inv_le_powerNormSup hm_le h1_le)

/-- Spectral radius bound over `ℂ`:
`spectralRadius ℂ a ≤ ENNReal.ofReal (powerNormSup a m)`. -/
theorem spectralRadius_le_ofReal_powerNormSup {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (a : 𝔸) (m : ℕ) :
    spectralRadius ℂ a ≤ ENNReal.ofReal (powerNormSup a m) :=
  spectralRadius_le_ofReal_powerNormSup_of_normedField ℂ a m

end SeriesAndSpectrum

/-! ### 5. Non-trivial `Fin 2` Witnesses under `Matrix.Norms.L2Operator` -/

section Witnesses

open scoped Matrix

/-- The `2 × 2` nilpotent Jordan matrix `[[0, 1], [0, 0]]` over `ℝ`. -/
def jordanNilpotentTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Entrywise formula for `jordanNilpotentTwo`. -/
@[simp]
theorem jordanNilpotentTwo_apply (i j : Fin 2) :
    jordanNilpotentTwo i j = if i = 0 ∧ j = 1 then 1 else 0 := by
  rfl

/-- `jordanNilpotentTwo` is nilpotent of index `2`. -/
theorem jordanNilpotentTwo_sq : jordanNilpotentTwo ^ 2 = 0 := by
  ext i j
  rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

/-- The `2 × 2` upper-triangular non-normal matrix `[[1/2, 1], [0, 1/2]]` over `ℝ`. -/
noncomputable def upperTriangularHalfOneTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) else if i = 0 ∧ j = 1 then 1 else 0

/-- Entrywise formula for `upperTriangularHalfOneTwo`. -/
@[simp]
theorem upperTriangularHalfOneTwo_apply (i j : Fin 2) :
    upperTriangularHalfOneTwo i j =
      if i = j then (1 / 2 : ℝ) else if i = 0 ∧ j = 1 then 1 else 0 := by
  rfl

section L2OperatorWitnesses

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_sq_le_sum_sq_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A‖ ^ 2 ≤ ∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2 := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnorm_le : ‖A‖ ≤ Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2) := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
    have hsq : ‖(Matrix.toEuclideanLin A).toContinuousLinearMap v‖ ^ 2 ≤
        (∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2) * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change (A *ᵥ v.ofLp) i ^ 2 ≤ (∑ j : Fin 2, A i j ^ 2) * ∑ j : Fin 2, v.ofLp j ^ 2
      simpa only [Matrix.mulVec, dotProduct] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ v.ofLp j)
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    calc
      ‖(Matrix.toEuclideanLin A).toContinuousLinearMap v‖ ^ 2
        ≤ (∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2) * ‖v‖ ^ 2 := hsq
      _ = (Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2) * ‖v‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hsum_nonneg]
  calc
    ‖A‖ ^ 2 ≤ (Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = ∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2 := Real.sq_sqrt hsum_nonneg

/-- For `jordanNilpotentTwo`, `powerNormSup jordanNilpotentTwo 2 = 0`. -/
theorem powerNormSup_jordanNilpotentTwo : powerNormSup jordanNilpotentTwo 2 = 0 :=
  powerNormSup_eq_zero_of_pow_eq_zero le_rfl jordanNilpotentTwo_sq

/-- The Euclidean operator norm of `jordanNilpotentTwo` equals `1`. -/
theorem l2_opNorm_jordanNilpotentTwo : ‖jordanNilpotentTwo‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : ((Matrix.toEuclideanLin jordanNilpotentTwo).toContinuousLinearMap v).ofLp 0 =
        v.ofLp 1 := by
      simp [Matrix.mulVec, dotProduct]
    have h1 : ((Matrix.toEuclideanLin jordanNilpotentTwo).toContinuousLinearMap v).ofLp 1 = 0 := by
      simp [Matrix.mulVec, dotProduct]
    change (((Matrix.toEuclideanLin jordanNilpotentTwo).toContinuousLinearMap v).ofLp 0) ^ 2 +
        (((Matrix.toEuclideanLin jordanNilpotentTwo).toContinuousLinearMap v).ofLp 1) ^ 2 ≤
        v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2
    rw [h0, h1]
    nlinarith [sq_nonneg (v.ofLp 0)]
  · let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single 1 (1 : ℝ))
    have he₁ : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
    have hmul_sq :
        ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (jordanNilpotentTwo *ᵥ e₁.ofLp)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [e₁]
    have hmul : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (jordanNilpotentTwo *ᵥ e₁.ofLp)‖ = 1 := by
      nlinarith [norm_nonneg
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm (jordanNilpotentTwo *ᵥ e₁.ofLp))]
    calc
      (1 : ℝ) = ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (jordanNilpotentTwo *ᵥ e₁.ofLp)‖ :=
        hmul.symm
      _ ≤ ‖jordanNilpotentTwo‖ * ‖e₁‖ := jordanNilpotentTwo.l2_opNorm_mulVec e₁
      _ = ‖jordanNilpotentTwo‖ := by rw [he₁, mul_one]

/-- Sharpness witness 1: `powerNormSup jordanNilpotentTwo 2 = 0 < 1 = ‖jordanNilpotentTwo‖`. -/
theorem powerNormSup_jordanNilpotentTwo_lt_l2_opNorm :
    powerNormSup jordanNilpotentTwo 2 < ‖jordanNilpotentTwo‖ := by
  rw [powerNormSup_jordanNilpotentTwo, l2_opNorm_jordanNilpotentTwo]
  norm_num

private lemma five_fourths_le_l2_opNorm_sq_upperTriangularHalfOneTwo :
    (5 / 4 : ℝ) ≤ ‖upperTriangularHalfOneTwo‖ ^ 2 := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single 1 (1 : ℝ))
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have hmul_sq :
      ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (upperTriangularHalfOneTwo *ᵥ e₁.ofLp)‖ ^ 2 =
        5 / 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [e₁]
    norm_num
  have hle :
      ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (upperTriangularHalfOneTwo *ᵥ e₁.ofLp)‖ ≤
        ‖upperTriangularHalfOneTwo‖ := by
    simpa [he₁] using upperTriangularHalfOneTwo.l2_opNorm_mulVec e₁
  calc
    (5 / 4 : ℝ) =
        ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (upperTriangularHalfOneTwo *ᵥ e₁.ofLp)‖ ^ 2 :=
      hmul_sq.symm
    _ ≤ ‖upperTriangularHalfOneTwo‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- The Euclidean operator norm of `upperTriangularHalfOneTwo` strictly exceeds `1`. -/
theorem one_lt_l2_opNorm_upperTriangularHalfOneTwo : 1 < ‖upperTriangularHalfOneTwo‖ := by
  have hsq : (1 : ℝ) ^ 2 < ‖upperTriangularHalfOneTwo‖ ^ 2 := by
    linarith [five_fourths_le_l2_opNorm_sq_upperTriangularHalfOneTwo]
  nlinarith [norm_nonneg upperTriangularHalfOneTwo]

/-- Sharpness witness 2: for `M = [[1/2, 1], [0, 1/2]]`, `1 < ‖M‖` while
`powerNormSup M 4 < ‖M‖`. -/
theorem powerNormSup_four_lt_l2_opNorm_upperTriangularHalfOneTwo :
    powerNormSup upperTriangularHalfOneTwo 4 < ‖upperTriangularHalfOneTwo‖ := by
  set M := upperTriangularHalfOneTwo
  have hM_sq : ‖M‖ ^ 2 ≤ 3 / 2 := by
    refine (l2_opNorm_sq_le_sum_sq_fin_two M).trans_eq ?_
    simp [M, Fin.sum_univ_two]
    norm_num
  have hM2_sq : ‖M ^ 2‖ ^ 2 ≤ 9 / 8 := by
    refine (l2_opNorm_sq_le_sum_sq_fin_two (M ^ 2)).trans_eq ?_
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, M, upperTriangularHalfOneTwo_apply]
    norm_num
  have h4 : powerNormSup M 4 ≤ (‖M ^ 2‖ ^ (4 / 2) * ‖M‖) ^ ((4 + 1 : ℝ)⁻¹) :=
    powerNormSup_le_of_even M (by decide) (by norm_num)
  have hpow5 : powerNormSup M 4 ^ 5 ≤ ‖M ^ 2‖ ^ 2 * ‖M‖ := by
    have h4' : powerNormSup M 4 ≤ (‖M ^ 2‖ ^ 2 * ‖M‖) ^ (((5 : ℕ) : ℝ)⁻¹) := by
      simpa [show (4 + 1 : ℝ) = ((5 : ℕ) : ℝ) by norm_num] using h4
    have h_rpow : (powerNormSup M 4) ^ ((5 : ℕ) : ℝ) ≤ ‖M ^ 2‖ ^ 2 * ‖M‖ :=
      (Real.le_rpow_inv_iff_of_pos (powerNormSup_nonneg M 4) (by positivity) (by norm_num)).mp h4'
    rwa [Real.rpow_natCast] at h_rpow
  have hpow10 : powerNormSup M 4 ^ 10 < ‖M‖ ^ 10 := by
    calc
      powerNormSup M 4 ^ 10 = (powerNormSup M 4 ^ 5) ^ 2 := by ring
      _ ≤ (‖M ^ 2‖ ^ 2 * ‖M‖) ^ 2 :=
          pow_le_pow_left₀ (pow_nonneg (powerNormSup_nonneg M 4) 5) hpow5 2
      _ = (‖M ^ 2‖ ^ 2) ^ 2 * ‖M‖ ^ 2 := by ring
      _ ≤ (9 / 8 : ℝ) ^ 2 * (3 / 2) := by gcongr
      _ < (5 / 4 : ℝ) ^ 5 := by norm_num
      _ ≤ (‖M‖ ^ 2) ^ 5 :=
          pow_le_pow_left₀ (by norm_num) five_fourths_le_l2_opNorm_sq_upperTriangularHalfOneTwo 5
      _ = ‖M‖ ^ 10 := by ring
  exact lt_of_pow_lt_pow_left₀ 10 (norm_nonneg M) hpow10

end L2OperatorWitnesses

end Witnesses

end NumericalAnalysis
