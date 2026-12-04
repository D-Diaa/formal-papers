module

public import PaperLib.MeasureTheory.Geometric.LinearFormsTransference
public import PaperLib.NumberTheory.DiophantineApproximation.Metric.Hausdorff
public import PaperLib.NumberTheory.DiophantineApproximation.SchmidtSubspace
public import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable

/-!
# Simultaneous Diophantine Criteria, Jarník–Besicovitch Dimension, Schmidt, and Borda Sums

This module develops simultaneous Diophantine approximation criteria on the unit torus and
$\mathbb{R}^\iota$ under standard Lean axioms:

1. **Torus distance** (`DiophantineApproximation.normTorus`): distance to the nearest integer
   $|t - \mathrm{round}(t)|$, its equivalence with the norm and distance on `UnitAddCircle`,
   periodicity, triangle inequality, and continuity.
2. **Integer- and real-frequency Diophantine vectors** (`DiophantineApproximation.supNormTorus`,
   `DiophantineApproximation.IsDiophantineVec`,
   `DiophantineApproximation.IsRealFreqDiophantineVec`): equivalence between integer-frequency
   Diophantine approximation of $\alpha \in \mathbb{R}^q$ and real-frequency Diophantine
   approximation of $(1, \alpha)$, nonzero scalar invariance, exponent monotonicity, coordinate
   inclusion and integer linear-map inheritance, and integer-shift invariance.
3. **Simultaneous Jarník–Besicovitch dimension theorem**: exact Hausdorff dimension
   $\frac{q+1}{\tau+1}$ for both `TauCeti.psiApproximableSet` and the complement of
   `DiophantineApproximation.IsDiophantineVec` when $\tau > 1/q$, together with full Lebesgue
   measure of Diophantine vectors (`DiophantineApproximation.ae_isDiophantineVec`).
4. **Schmidt simultaneous approximation for algebraic vectors**: finiteness of super-critical
   approximations via `Int.schmidt_subspace_theorem_real` and exact threshold characterization
   for algebraically scaled real-frequency vectors.
5. **Borda-type exponential sum bound**: uniform estimate on
   $\sum_{|k| \le N} \exp(-\eta n \|k \gamma\|_{\mathbb{T}}^2)$ for Diophantine vectors $\gamma$.
6. **Concrete non-vacuity and base-case witnesses**.

## Main declarations

- `normTorus`, `supNormTorus`, `IsDiophantineVec`, `IsRealFreqDiophantineVec`
- `isDiophantineVec_iff_realFreq_cons_one`, `isRealFreqDiophantineVec_smul_iff`
- `dimH_psiApproximableSet_rpow_neg_eq`, `dimH_not_isDiophantineVec_eq`, `ae_isDiophantineVec`
- `finite_setOf_supNormTorus_lt_of_linearIndependent_algebraic`,
  `isRealFreqDiophantineVec_iff_of_algebraic_scaled`, `sum_exp_neg_mul_sq_supNormTorus_le`
-/

public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology

namespace DiophantineApproximation

/-! ### Torus Distance -/

section NormTorus

/-- Distance from a real number $t$ to the nearest integer, $|t - \mathrm{round}(t)|$. -/
@[expose] noncomputable def normTorus (t : ℝ) : ℝ := |t - round t|

/-- Definitional unfolding of `DiophantineApproximation.normTorus`. -/
theorem normTorus_def (t : ℝ) : normTorus t = |t - round t| := rfl

/-- Identification of `normTorus t` with the norm of `(t : UnitAddCircle)`. -/
theorem normTorus_eq (t : ℝ) : normTorus t = ‖(t : UnitAddCircle)‖ :=
  by rw [normTorus_def, UnitAddCircle.norm_eq]

/-- Identification of `normTorus t` with the distance from `(t : UnitAddCircle)` to `0`. -/
theorem normTorus_eq_dist_unitAddCircle (t : ℝ) : normTorus t = dist (t : UnitAddCircle) 0 :=
  by rw [normTorus_eq, dist_zero_right]

/-- Nonnegativity of `normTorus`. -/
theorem normTorus_nonneg (t : ℝ) : 0 ≤ normTorus t := abs_nonneg _

/-- Upper bound `normTorus t ≤ 1 / 2`. -/
theorem normTorus_le_half (t : ℝ) : normTorus t ≤ 1 / 2 := abs_sub_round t

/-- Comparison `normTorus t ≤ |t|`. -/
theorem normTorus_le_abs (t : ℝ) : normTorus t ≤ |t| :=
  by rw [normTorus_def]; simpa using round_le t 0

/-- Nearest-integer minimality: `normTorus t ≤ |t - k|` for every `k : ℤ`. -/
theorem normTorus_le_abs_sub_int (t : ℝ) (k : ℤ) : normTorus t ≤ |t - k| := round_le t k

/-- Characterization of `normTorus t ≤ r`. -/
theorem normTorus_le_iff (t r : ℝ) : normTorus t ≤ r ↔ ∃ k : ℤ, |t - k| ≤ r :=
  ⟨fun h ↦ ⟨round t, h⟩, fun ⟨k, hk⟩ ↦ (normTorus_le_abs_sub_int t k).trans hk⟩

/-- Characterization of `normTorus t < r`. -/
theorem normTorus_lt_iff (t r : ℝ) : normTorus t < r ↔ ∃ k : ℤ, |t - k| < r :=
  ⟨fun h ↦ ⟨round t, h⟩, fun ⟨k, hk⟩ ↦ (normTorus_le_abs_sub_int t k).trans_lt hk⟩

/-- Negation invariance of `normTorus`. -/
@[simp, grind =] theorem normTorus_neg (t : ℝ) : normTorus (-t) = normTorus t :=
  by rw [normTorus_eq, normTorus_eq, AddCircle.coe_neg, norm_neg]

/-- Integer-translation invariance of `normTorus` on the right. -/
@[simp, grind =] theorem normTorus_add_int (t : ℝ) (k : ℤ) : normTorus (t + k) = normTorus t := by
  rw [normTorus_eq, normTorus_eq, AddCircle.coe_add]
  have hk0 : ((k : ℝ) : UnitAddCircle) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨k, by simp⟩
  rw [hk0, add_zero]

/-- Integer-translation invariance of `normTorus` on the left. -/
@[simp] theorem normTorus_int_add (k : ℤ) (t : ℝ) : normTorus ((k : ℝ) + t) = normTorus t :=
  by rw [add_comm, normTorus_add_int]

/-- Integer subtraction invariance of `normTorus`. -/
@[simp] theorem normTorus_sub_int (t : ℝ) (k : ℤ) : normTorus (t - k) = normTorus t :=
  by simpa [sub_eq_add_neg] using normTorus_add_int t (-k)

/-- `normTorus` vanishes on integers. -/
@[simp] theorem normTorus_int_eq_zero (k : ℤ) : normTorus k = 0 :=
  by rw [← zero_add (k : ℝ), normTorus_add_int, normTorus_def]; simp

/-- `normTorus` vanishes on natural numbers. -/
@[simp] theorem normTorus_nat_eq_zero (n : ℕ) : normTorus n = 0 :=
  by simpa using normTorus_int_eq_zero n

/-- `normTorus 0 = 0`. -/
@[simp] theorem normTorus_zero : normTorus 0 = 0 := by simpa using normTorus_int_eq_zero 0

/-- Characterization of `normTorus t = 0`: `t` is an integer. -/
@[simp, grind =] theorem normTorus_eq_zero_iff (t : ℝ) : normTorus t = 0 ↔ ∃ k : ℤ, t = k :=
  ⟨fun h ↦ ⟨round t, by rwa [normTorus_def, abs_eq_zero, sub_eq_zero] at h⟩,
   fun ⟨k, hk⟩ ↦ by simp [hk]⟩

/-- Triangle inequality for `normTorus`. -/
theorem normTorus_add_le (s t : ℝ) : normTorus (s + t) ≤ normTorus s + normTorus t := by
  rw [normTorus_eq, normTorus_eq, normTorus_eq, AddCircle.coe_add]; exact norm_add_le _ _

/-- Difference triangle inequality for `normTorus`. -/
theorem normTorus_sub_le (s t : ℝ) : normTorus (s - t) ≤ normTorus s + normTorus t :=
  by simpa [sub_eq_add_neg, normTorus_neg] using normTorus_add_le s (-t)

/-- Submultiplicativity of `normTorus` under natural-number scaling. -/
theorem normTorus_nat_mul_le (n : ℕ) (t : ℝ) : normTorus ((n : ℝ) * t) ≤ (n : ℝ) * normTorus t := by
  induction n with | zero => simp | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]; linarith [normTorus_add_le ((n : ℝ) * t) t]

/-- Submultiplicativity of `normTorus` under integer scaling. -/
theorem normTorus_int_mul_le (k : ℤ) (t : ℝ) :
    normTorus ((k : ℝ) * t) ≤ |(k : ℝ)| * normTorus t := by
  have h1 := normTorus_nat_mul_le k.natAbs t
  rw [show |(k : ℝ)| = (k.natAbs : ℝ) by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
  rcases Int.natAbs_eq k with hk | hk
  · rw [hk, Int.cast_natCast]; exact h1
  · rw [show (k : ℝ) = -(k.natAbs : ℝ) by exact_mod_cast hk, neg_mul, normTorus_neg]; exact h1

/-- Continuity of `normTorus`. -/
theorem continuous_normTorus : Continuous normTorus := by
  rw [show normTorus = fun t : ℝ ↦ ‖(t : UnitAddCircle)‖ from funext normTorus_eq]
  exact continuous_norm.comp continuous_quotient_mk'

end NormTorus

/-! ### Integer- and Real-Frequency Diophantine Conditions -/

section DiophantineConditions

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Coordinatewise supremum torus distance $\max_{j \in \iota} \|t \beta_j\|_{\mathbb{T}}$. -/
@[expose] noncomputable def supNormTorus (β : ι → ℝ) (t : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ normTorus (t * β j)

/-- Definitional unfolding of `DiophantineApproximation.supNormTorus`. -/
theorem supNormTorus_def (β : ι → ℝ) (t : ℝ) :
    supNormTorus β t = Finset.univ.sup' Finset.univ_nonempty fun j ↦ normTorus (t * β j) := rfl

/-- Nonnegativity of `supNormTorus`. -/
theorem supNormTorus_nonneg (β : ι → ℝ) (t : ℝ) : 0 ≤ supNormTorus β t := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  exact (normTorus_nonneg _).trans
    (Finset.le_sup' (fun j ↦ normTorus (t * β j)) (Finset.mem_univ j₀))

/-- Upper bound `supNormTorus β t ≤ 1 / 2`. -/
theorem supNormTorus_le_half (β : ι → ℝ) (t : ℝ) : supNormTorus β t ≤ 1 / 2 :=
  Finset.sup'_le _ _ fun _ _ ↦ normTorus_le_half _

/-- Upper bound characterization for `supNormTorus`. -/
theorem supNormTorus_le_iff {β : ι → ℝ} {t r : ℝ} :
    supNormTorus β t ≤ r ↔ ∀ j, normTorus (t * β j) ≤ r :=
  by rw [supNormTorus_def, Finset.sup'_le_iff]; simp

/-- Strict upper bound characterization for `supNormTorus`. -/
theorem supNormTorus_lt_iff {β : ι → ℝ} {t r : ℝ} :
    supNormTorus β t < r ↔ ∀ j, normTorus (t * β j) < r :=
  by rw [supNormTorus_def, Finset.sup'_lt_iff]; simp

/-- Coordinatewise lower bound `normTorus (t * β j) ≤ supNormTorus β t`. -/
theorem normTorus_mul_le_supNormTorus (β : ι → ℝ) (t : ℝ) (j : ι) :
    normTorus (t * β j) ≤ supNormTorus β t :=
  Finset.le_sup' (fun i ↦ normTorus (t * β i)) (Finset.mem_univ j)

/-- Vanishing at `t = 0` for `supNormTorus`. -/
@[simp] theorem supNormTorus_zero_right (β : ι → ℝ) : supNormTorus β 0 = 0 :=
  by simp [supNormTorus_def]

/-- Sign symmetry in `t` for `supNormTorus`. -/
@[simp, grind =] theorem supNormTorus_neg_right (β : ι → ℝ) (t : ℝ) :
    supNormTorus β (-t) = supNormTorus β t := by simp [supNormTorus_def, neg_mul]

/-- Sign symmetry in `β` for `supNormTorus`. -/
@[simp, grind =] theorem supNormTorus_neg_left (β : ι → ℝ) (t : ℝ) :
    supNormTorus (-β) t = supNormTorus β t := by simp [supNormTorus_def, mul_neg]

/-- Triangle inequality in `t` for `supNormTorus`. -/
theorem supNormTorus_add_right_le (β : ι → ℝ) (s t : ℝ) :
    supNormTorus β (s + t) ≤ supNormTorus β s + supNormTorus β t := by
  rw [supNormTorus_le_iff]; intro j; rw [add_mul]
  exact (normTorus_add_le _ _).trans
    (add_le_add (normTorus_mul_le_supNormTorus β s j) (normTorus_mul_le_supNormTorus β t j))

/-- Difference triangle inequality in `t` for `supNormTorus`. -/
theorem supNormTorus_sub_right_le (β : ι → ℝ) (s t : ℝ) :
    supNormTorus β (s - t) ≤ supNormTorus β s + supNormTorus β t :=
  by simpa [sub_eq_add_neg, supNormTorus_neg_right] using supNormTorus_add_right_le β s (-t)

/-- Submultiplicativity in natural-number time scaling for `supNormTorus`. -/
theorem supNormTorus_nat_mul_right_le (β : ι → ℝ) (n : ℕ) (t : ℝ) :
    supNormTorus β ((n : ℝ) * t) ≤ (n : ℝ) * supNormTorus β t := by
  rw [supNormTorus_le_iff]; intro j; rw [mul_assoc]
  exact (normTorus_nat_mul_le n _).trans
    (mul_le_mul_of_nonneg_left (normTorus_mul_le_supNormTorus β t j) (Nat.cast_nonneg n))

/-- Continuity of `t ↦ supNormTorus β t`. -/
theorem continuous_supNormTorus (β : ι → ℝ) : Continuous (supNormTorus β) := by
  classical
  rw [show supNormTorus β = fun t : ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ normTorus (t * β j) from
    funext (supNormTorus_def β)]
  exact Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦
    continuous_normTorus.comp (continuous_id.mul continuous_const)

/-- Integer-frequency Diophantine condition of exponent $\tau$ for $\alpha \in \mathbb{R}^\iota$:
$\exists c > 0$ such that $\|k \alpha_j\|_{\mathbb{T}} \ge c k^{-\tau}$ (in $\ell^\infty$) for
all positive integers $k \ge 1$. -/
@[expose] def IsDiophantineVec (τ : ℝ) (α : ι → ℝ) : Prop :=
  ∃ c > 0, ∀ k : ℕ, 0 < k → c * (k : ℝ) ^ (-τ) ≤ supNormTorus α k

/-- Definitional unfolding of `DiophantineApproximation.IsDiophantineVec`. -/
theorem isDiophantineVec_def (τ : ℝ) (α : ι → ℝ) : IsDiophantineVec τ α =
    (∃ c > 0, ∀ k : ℕ, 0 < k → c * (k : ℝ) ^ (-τ) ≤ supNormTorus α k) := rfl

/-- Characterization of `DiophantineApproximation.IsDiophantineVec`. -/
@[simp, grind =] theorem isDiophantineVec_iff {τ : ℝ} {α : ι → ℝ} : IsDiophantineVec τ α ↔
    ∃ c > 0, ∀ k : ℕ, 0 < k → c * (k : ℝ) ^ (-τ) ≤ supNormTorus α k := Iff.rfl

/-- Real-frequency Diophantine condition of exponent $\tau$ for $\beta \in \mathbb{R}^\iota$:
$\exists c > 0$ such that $\max_j \|t \beta_j\|_{\mathbb{T}} \ge c t^{-\tau}$ for all real
$t \ge 1$. -/
@[expose] def IsRealFreqDiophantineVec (τ : ℝ) (β : ι → ℝ) : Prop :=
  ∃ c > 0, ∀ t : ℝ, 1 ≤ t → c * t ^ (-τ) ≤ supNormTorus β t

/-- Definitional unfolding of `DiophantineApproximation.IsRealFreqDiophantineVec`. -/
theorem isRealFreqDiophantineVec_def (τ : ℝ) (β : ι → ℝ) : IsRealFreqDiophantineVec τ β =
    (∃ c > 0, ∀ t : ℝ, 1 ≤ t → c * t ^ (-τ) ≤ supNormTorus β t) := rfl

/-- Characterization of `DiophantineApproximation.IsRealFreqDiophantineVec`. -/
@[simp, grind =] theorem isRealFreqDiophantineVec_iff {τ : ℝ} {β : ι → ℝ} :
    IsRealFreqDiophantineVec τ β ↔
      ∃ c > 0, ∀ t : ℝ, 1 ≤ t → c * t ^ (-τ) ≤ supNormTorus β t := Iff.rfl

private lemma isDiophantineVec_nonneg_exp {τ : ℝ} {α : ι → ℝ} (h : IsDiophantineVec τ α) :
    0 ≤ τ := by
  by_contra! hτ; obtain ⟨c, hc, hbound⟩ := h
  have hpow : Tendsto (fun k : ℕ ↦ c * (k : ℝ) ^ (-τ)) atTop atTop :=
    ((tendsto_rpow_atTop (neg_pos.mpr hτ)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  obtain ⟨k, hk1, hk2⟩ := ((hpow.eventually (eventually_gt_atTop (1 / 2 : ℝ))).and
    (eventually_ge_atTop 1)).exists
  linarith [(hbound k hk2).trans (supNormTorus_le_half α k)]

private lemma isRealFreqDiophantineVec_nonneg_exp {τ : ℝ} {β : ι → ℝ}
    (h : IsRealFreqDiophantineVec τ β) : 0 ≤ τ := by
  by_contra! hτ; obtain ⟨c, hc, hbound⟩ := h
  obtain ⟨t, ht1, ht2⟩ := (((tendsto_rpow_atTop (neg_pos.mpr hτ)).const_mul_atTop hc).eventually
    (eventually_gt_atTop (1 / 2 : ℝ)) |>.and (eventually_ge_atTop (1 : ℝ))).exists
  linarith [(hbound t ht2).trans (supNormTorus_le_half β t)]

/-- Monotonicity of `IsDiophantineVec` in the exponent $\tau$. -/
theorem IsDiophantineVec.mono {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) {α : ι → ℝ}
    (h : IsDiophantineVec τ₁ α) : IsDiophantineVec τ₂ α :=
  let ⟨c, hc, hbound⟩ := h
  ⟨c, hc, fun k hk ↦ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hk) (neg_le_neg hτ)) hc.le).trans (hbound k hk)⟩

/-- Monotonicity of `IsRealFreqDiophantineVec` in the exponent $\tau$. -/
theorem IsRealFreqDiophantineVec.mono {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) {β : ι → ℝ}
    (h : IsRealFreqDiophantineVec τ₁ β) : IsRealFreqDiophantineVec τ₂ β :=
  let ⟨c, hc, hbound⟩ := h
  ⟨c, hc, fun t ht ↦ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    ht (neg_le_neg hτ)) hc.le).trans (hbound t ht)⟩

/-- Integer-shift invariance of `IsDiophantineVec`. -/
theorem isDiophantineVec_add_intCast_iff {τ : ℝ} (α : ι → ℝ) (z : ι → ℤ) :
    IsDiophantineVec τ (fun j ↦ α j + (z j : ℝ)) ↔ IsDiophantineVec τ α := by
  have heq (k : ℕ) : supNormTorus (fun j ↦ α j + (z j : ℝ)) k = supNormTorus α k := by
    simp only [supNormTorus_def]; congr 1; ext j
    rw [mul_add, ← Int.cast_natCast k, ← Int.cast_mul, normTorus_add_int]
  simp only [isDiophantineVec_iff, heq]

/-- Coordinate inclusion / reindexing inheritance for `IsDiophantineVec`. -/
theorem IsDiophantineVec.comp {κ : Type*} [Fintype κ] [Nonempty κ] {τ : ℝ} {α : ι → ℝ}
    {f : κ → ι} (h : IsDiophantineVec τ (α ∘ f)) : IsDiophantineVec τ α :=
  let ⟨c, hc, hbound⟩ := h
  ⟨c, hc, fun k hk ↦ (hbound k hk).trans <|
    supNormTorus_le_iff.mpr fun j ↦ normTorus_mul_le_supNormTorus α k (f j)⟩

/-- Coordinate inclusion / reindexing inheritance for `IsRealFreqDiophantineVec`. -/
theorem IsRealFreqDiophantineVec.comp {κ : Type*} [Fintype κ] [Nonempty κ] {τ : ℝ} {β : ι → ℝ}
    {f : κ → ι} (h : IsRealFreqDiophantineVec τ (β ∘ f)) : IsRealFreqDiophantineVec τ β :=
  let ⟨c, hc, hbound⟩ := h
  ⟨c, hc, fun t ht ↦ (hbound t ht).trans <|
    supNormTorus_le_iff.mpr fun j ↦ normTorus_mul_le_supNormTorus β t (f j)⟩

private lemma normTorus_sum_intCast_mul_le {κ : Type*} (s : Finset κ) (a : κ → ℤ) (v : κ → ℝ) :
    normTorus (∑ j ∈ s, (a j : ℝ) * v j) ≤ ∑ j ∈ s, |(a j : ℝ)| * normTorus (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (normTorus_add_le _ _).trans (add_le_add (normTorus_int_mul_le _ _) ih)

private lemma supNormTorus_sum_intCast_mul_le {κ : Type*} [Fintype κ] [Nonempty κ]
    (A : κ → ι → ℤ) (β : ι → ℝ) (t : ℝ) :
    supNormTorus (fun i ↦ ∑ j, (A i j : ℝ) * β j) t ≤
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j, |(A i j : ℝ)|) *
        supNormTorus β t := by
  classical
  rw [supNormTorus_le_iff]; intro i
  rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ show t * ((A i j : ℝ) * β j) =
    (A i j : ℝ) * (t * β j) by ring]
  calc normTorus (∑ j, (A i j : ℝ) * (t * β j))
      ≤ ∑ j, |(A i j : ℝ)| * normTorus (t * β j) := normTorus_sum_intCast_mul_le _ _ _
    _ ≤ ∑ j, |(A i j : ℝ)| * supNormTorus β t := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (normTorus_mul_le_supNormTorus β t j) (abs_nonneg _)
    _ = (∑ j, |(A i j : ℝ)|) * supNormTorus β t := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun i ↦ ∑ j, |(A i j : ℝ)|) (Finset.mem_univ i))
        (supNormTorus_nonneg β t)

private lemma matrix_abs_sum_pos {κ : Type*} [Fintype κ] [Nonempty κ] {c : ℝ} (hc : 0 < c)
    {A : κ → ι → ℤ} {β : ι → ℝ} (h1 : c ≤ supNormTorus (fun i ↦ ∑ j, (A i j : ℝ) * β j) 1) :
    0 < Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j, |(A i j : ℝ)| := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j, |(A i j : ℝ)| :=
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
      (Finset.le_sup' (fun i ↦ ∑ j, |(A i j : ℝ)|) (Finset.mem_univ i₀))
  by_contra! hle
  have h2 := supNormTorus_sum_intCast_mul_le A β 1
  rw [le_antisymm hle hnn, zero_mul] at h2; linarith

/-- Inheritance of `IsDiophantineVec` from an integer linear image. -/
theorem IsDiophantineVec.of_sum_intCast_mul {κ : Type*} [Fintype κ] [Nonempty κ]
    {τ : ℝ} {α : ι → ℝ} {A : κ → ι → ℤ}
    (h : IsDiophantineVec τ fun i ↦ ∑ j, (A i j : ℝ) * α j) : IsDiophantineVec τ α := by
  obtain ⟨c, hc, hbound⟩ := h
  have hM_pos := matrix_abs_sum_pos hc (by simpa using hbound 1 one_pos)
  refine ⟨c / _, div_pos hc hM_pos, fun k hk ↦ ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
  exact (hbound k hk).trans ((supNormTorus_sum_intCast_mul_le A α k).trans_eq (mul_comm _ _))

/-- Inheritance of `IsRealFreqDiophantineVec` from an integer linear image. -/
theorem IsRealFreqDiophantineVec.of_sum_intCast_mul {κ : Type*} [Fintype κ] [Nonempty κ]
    {τ : ℝ} {β : ι → ℝ} {A : κ → ι → ℤ}
    (h : IsRealFreqDiophantineVec τ fun i ↦ ∑ j, (A i j : ℝ) * β j) :
    IsRealFreqDiophantineVec τ β := by
  obtain ⟨c, hc, hbound⟩ := h
  have hM_pos := matrix_abs_sum_pos hc (by simpa using hbound 1 le_rfl)
  refine ⟨c / _, div_pos hc hM_pos, fun t ht ↦ ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
  exact (hbound t ht).trans ((supNormTorus_sum_intCast_mul_le A β t).trans_eq (mul_comm _ _))

/-- Equivalence between integer-frequency Diophantine approximation of $\alpha \in \mathbb{R}^q$
and real-frequency Diophantine approximation of $(1, \alpha) \in \mathbb{R}^{q+1}$. -/
theorem isDiophantineVec_iff_realFreq_cons_one {q : ℕ} [NeZero q] (τ : ℝ) (α : Fin q → ℝ) :
    IsDiophantineVec τ α ↔ IsRealFreqDiophantineVec τ (Fin.cons 1 α) := by
  constructor
  · intro h
    have hτ : 0 ≤ τ := isDiophantineVec_nonneg_exp h
    obtain ⟨c, hc, hbound⟩ := h
    let Sα : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ |α j|
    have hSα_nn : 0 ≤ Sα := (abs_nonneg _).trans
      (Finset.le_sup' (fun j ↦ |α j|) (Finset.mem_univ ⟨0, NeZero.pos q⟩))
    let M : ℝ := 1 + Sα
    have hM_pos : 0 < M := by linarith
    refine ⟨c * (2 : ℝ) ^ (-τ) / M, div_pos (mul_pos hc (by positivity)) hM_pos, fun t ht ↦ ?_⟩
    let kZ : ℤ := round t
    have hk_half := abs_sub_round t
    have hkZ_pos : 0 < kZ := by
      have : (1 / 2 : ℝ) ≤ (kZ : ℝ) := by linarith [(abs_le.mp hk_half).2]
      by_contra! hk0
      have hk0' : (kZ : ℝ) ≤ 0 := by exact_mod_cast hk0
      linarith
    let k : ℕ := kZ.toNat
    have hk_pos : 0 < k := Int.lt_toNat.mpr hkZ_pos
    have hk_cast : (k : ℝ) = (kZ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hkZ_pos.le
    have hkt_le : (k : ℝ) ≤ 2 * t := by
      have : (k : ℝ) ≤ t + 1 / 2 := by rw [hk_cast]; linarith [(abs_le.mp hk_half).1]
      linarith
    have hpow_le : (2 * t) ^ (-τ) ≤ (k : ℝ) ^ (-τ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hkt_le (neg_nonpos.mpr hτ)
    have hkt_norm : |t - (k : ℝ)| ≤ supNormTorus (Fin.cons (1 : ℝ) α) t := by
      rw [hk_cast, ← normTorus_def t]
      simpa using normTorus_mul_le_supNormTorus (Fin.cons (1 : ℝ) α) t 0
    have hα_le : supNormTorus α k ≤ M * supNormTorus (Fin.cons (1 : ℝ) α) t := by
      rw [supNormTorus_le_iff]; intro j
      have h1 : normTorus ((k : ℝ) * α j) ≤
          normTorus (t * α j) + normTorus (((k : ℝ) - t) * α j) := by
        rw [show (k : ℝ) * α j = t * α j + ((k : ℝ) - t) * α j by ring]; exact normTorus_add_le _ _
      have h2 : normTorus (t * α j) ≤ supNormTorus (Fin.cons (1 : ℝ) α) t := by
        simpa using normTorus_mul_le_supNormTorus (Fin.cons (1 : ℝ) α) t j.succ
      have h3 : normTorus (((k : ℝ) - t) * α j) ≤
          Sα * supNormTorus (Fin.cons (1 : ℝ) α) t := calc
        normTorus (((k : ℝ) - t) * α j) ≤ |((k : ℝ) - t) * α j| := normTorus_le_abs _
        _ = |t - (k : ℝ)| * |α j| := by rw [abs_mul, abs_sub_comm]
        _ ≤ supNormTorus (Fin.cons (1 : ℝ) α) t * Sα := mul_le_mul hkt_norm
            (Finset.le_sup' (fun i ↦ |α i|) (Finset.mem_univ j))
            (abs_nonneg _) (supNormTorus_nonneg _ _)
        _ = _ := mul_comm _ _
      linarith [show M * supNormTorus (Fin.cons (1 : ℝ) α) t =
        supNormTorus (Fin.cons (1 : ℝ) α) t + Sα * supNormTorus (Fin.cons (1 : ℝ) α) t by
        dsimp only [M]; ring]
    rw [show c * (2 : ℝ) ^ (-τ) / M * t ^ (-τ) = (c * (2 * t) ^ (-τ)) / M by
      rw [Real.mul_rpow zero_le_two (by linarith)]; ring, div_le_iff₀ hM_pos]
    exact ((mul_le_mul_of_nonneg_left hpow_le hc.le).trans (hbound k hk_pos)).trans
      (hα_le.trans_eq (mul_comm _ _))
  · intro ⟨c, hc, hbound⟩
    refine ⟨c, hc, fun k hk ↦ ?_⟩
    have hsup : supNormTorus (Fin.cons (1 : ℝ) α) k = supNormTorus α k := le_antisymm
      (supNormTorus_le_iff.mpr <| Fin.cases (by simp [supNormTorus_nonneg]) fun j ↦ by
        simpa using normTorus_mul_le_supNormTorus α k j)
      (supNormTorus_le_iff.mpr fun j ↦ by
        simpa using normTorus_mul_le_supNormTorus (Fin.cons (1 : ℝ) α) k j.succ)
    exact hsup ▸ hbound k (by exact_mod_cast hk)

private lemma isRealFreqDiophantineVec_smul_imp {τ lam : ℝ} (hlam : lam ≠ 0) {β : ι → ℝ}
    (h : IsRealFreqDiophantineVec τ β) : IsRealFreqDiophantineVec τ (fun j ↦ lam * β j) := by
  have hτ : 0 ≤ τ := isRealFreqDiophantineVec_nonneg_exp h
  obtain ⟨c, hc, hbound⟩ := h
  have habs : 0 < |lam| := abs_pos.mpr hlam
  have heq (t : ℝ) : supNormTorus (fun j ↦ lam * β j) t = supNormTorus β (|lam| * t) := by
    simp only [supNormTorus_def]; congr 1; ext j
    rcases le_or_gt 0 lam with hpos | hneg
    · rw [abs_of_nonneg hpos, show t * (lam * β j) = lam * t * β j by ring]
    · rw [abs_of_neg hneg, show t * (lam * β j) = -((-lam) * t * β j) by ring, normTorus_neg]
  by_cases h1 : 1 ≤ |lam|
  · refine ⟨c * |lam| ^ (-τ), mul_pos hc (by positivity), fun t ht ↦ ?_⟩
    rw [heq, show c * |lam| ^ (-τ) * t ^ (-τ) = c * (|lam| * t) ^ (-τ) by
      rw [Real.mul_rpow habs.le (by linarith)]; ring]
    exact hbound (|lam| * t) (one_le_mul_of_one_le_of_one_le h1 ht)
  · push Not at h1
    let f : ℝ → ℝ := fun t ↦ supNormTorus β (|lam| * t)
    obtain ⟨t₀, ht₀, ht₀_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨1, le_rfl, (one_le_inv₀ habs).mpr h1.le⟩
      ((continuous_supNormTorus β).comp (continuous_const.mul continuous_id)).continuousOn
    have hf_pos : 0 < f t₀ := lt_of_le_of_ne (supNormTorus_nonneg _ _) fun hzero ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt (|lam| * t₀)⁻¹
      have hN1 : 1 ≤ (N : ℝ) * (|lam| * t₀) :=
        ((inv_lt_iff_one_lt_mul₀ (mul_pos habs (by linarith [ht₀.1]))).mp hN).le
      have hNz : supNormTorus β ((N : ℝ) * (|lam| * t₀)) ≤ 0 := by
        simpa [f, ← hzero] using supNormTorus_nat_mul_right_le β N (|lam| * t₀)
      have hcN : 0 < c * ((N : ℝ) * (|lam| * t₀)) ^ (-τ) := by positivity
      linarith [hbound ((N : ℝ) * (|lam| * t₀)) hN1]
    refine ⟨min (c * |lam| ^ (-τ)) (f t₀), lt_min (mul_pos hc (by positivity)) hf_pos,
      fun t ht ↦ ?_⟩
    rw [heq]
    by_cases hlt : |lam| * t < 1
    · have ht_le : t ≤ |lam|⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ habs]; linarith
      exact (mul_le_mul (min_le_right _ _)
        (Real.rpow_le_one_of_one_le_of_nonpos ht (neg_nonpos.mpr hτ)) (by positivity)
        hf_pos.le).trans_eq (mul_one _) |>.trans (ht₀_min ⟨ht, ht_le⟩)
    · push Not at hlt
      calc min (c * |lam| ^ (-τ)) (f t₀) * t ^ (-τ)
          ≤ c * |lam| ^ (-τ) * t ^ (-τ) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = c * (|lam| * t) ^ (-τ) := by rw [Real.mul_rpow habs.le (by linarith)]; ring
        _ ≤ supNormTorus β (|lam| * t) := hbound (|lam| * t) hlt

/-- Nonzero scalar invariance of `IsRealFreqDiophantineVec`. -/
theorem isRealFreqDiophantineVec_smul_iff {τ lam : ℝ} (hlam : lam ≠ 0) (β : ι → ℝ) :
    IsRealFreqDiophantineVec τ (fun j ↦ lam * β j) ↔ IsRealFreqDiophantineVec τ β :=
  ⟨fun h ↦ by
    rw [show β = fun j ↦ lam⁻¹ * (lam * β j) from
      funext fun j ↦ by rw [← mul_assoc, inv_mul_cancel₀ hlam, one_mul]]
    exact isRealFreqDiophantineVec_smul_imp (inv_ne_zero hlam) h,
   isRealFreqDiophantineVec_smul_imp hlam⟩

end DiophantineConditions

/-! ### Simultaneous Jarník–Besicovitch Dimension Theorem -/

section JarnikBesicovitch

private lemma not_isDiophantineVec_subset_psiApproximableSet
    {ι : Type*} [Fintype ι] [Nonempty ι] {τ : ℝ} :
    {α : ι → ℝ | ¬ IsDiophantineVec τ α} ⊆
      TauCeti.psiApproximableSet ι (fun k : ℕ ↦ (k : ℝ) ^ (-τ)) := by
  intro α hα; rw [TauCeti.mem_psiApproximableSet_iff_frequently, Filter.frequently_atTop]
  by_cases hzero : ∃ k₀ : ℕ, 0 < k₀ ∧ supNormTorus α k₀ = 0
  · obtain ⟨k₀, hk₀_pos, hk₀_zero⟩ := hzero; intro Q
    let k : ℕ := (Q + 1) * k₀
    have hk_pos : 0 < k := mul_pos (Nat.succ_pos Q) hk₀_pos
    have hk_zero : supNormTorus α k = 0 := le_antisymm
      (by simpa [hk₀_zero, k] using supNormTorus_nat_mul_right_le α (Q + 1) k₀)
      (supNormTorus_nonneg _ _)
    refine ⟨k, Nat.le_trans (Nat.le_succ Q) (Nat.le_mul_of_pos_right _ hk₀_pos), hk_pos,
      fun i ↦ round ((k : ℝ) * α i), fun i ↦ ?_⟩
    rw [← normTorus_def]
    exact (normTorus_mul_le_supNormTorus α k i).trans_eq hk_zero |>.trans
      (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  · push Not at hzero
    have hpos : ∀ k : ℕ, 0 < k → 0 < supNormTorus α k := fun k hk ↦
      lt_of_le_of_ne (supNormTorus_nonneg α k) (Ne.symm (hzero k hk))
    intro Q; let Q' : ℕ := max 1 Q
    have hne : (Finset.Icc 1 Q').Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 1 Q⟩⟩
    let c : ℝ := min 1 ((Finset.Icc 1 Q').inf' hne
      (fun m ↦ supNormTorus α m * (m : ℝ) ^ τ) / 2)
    have hc_pos : 0 < c := lt_min zero_lt_one <| half_pos <| by
      rw [Finset.lt_inf'_iff]; exact fun m hm ↦ mul_pos (hpos m (Finset.mem_Icc.mp hm).1)
        (Real.rpow_pos_of_pos (by exact_mod_cast (Finset.mem_Icc.mp hm).1) τ)
    have hnot : ¬ ∀ k : ℕ, 0 < k → c * (k : ℝ) ^ (-τ) ≤ supNormTorus α k := fun h ↦
      hα ⟨c, hc_pos, h⟩
    push Not at hnot; obtain ⟨k, hk_pos, hk_lt⟩ := hnot
    have hk_not_mem : k ∉ Finset.Icc 1 Q' := fun hmem ↦ by
      have hc_le : c ≤ (supNormTorus α k * (k : ℝ) ^ τ) / 2 := (min_le_right _ _).trans <|
        div_le_div_of_nonneg_right
          (Finset.inf'_le (fun m : ℕ ↦ supNormTorus α (m : ℝ) * (m : ℝ) ^ τ) hmem) zero_le_two
      have hc_mul : c * (k : ℝ) ^ (-τ) ≤ supNormTorus α k / 2 := calc
        c * (k : ℝ) ^ (-τ) ≤ ((supNormTorus α k * (k : ℝ) ^ τ) / 2) * (k : ℝ) ^ (-τ) :=
            mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg (Nat.cast_nonneg k) _)
        _ = supNormTorus α k / 2 := by
            rw [div_mul_eq_mul_div, mul_assoc, ← Real.rpow_add (by exact_mod_cast hk_pos),
              add_neg_cancel, Real.rpow_zero, mul_one]
      linarith [hpos k hk_pos]
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk_not_mem
    have hQk : Q ≤ k := by
      rcases hk_not_mem with h1 | h2
      · omega
      · exact (le_max_right 1 Q).trans h2.le
    refine ⟨k, hQk, hk_pos, fun i ↦ round ((k : ℝ) * α i), fun i ↦ ?_⟩
    rw [← normTorus_def]
    exact ((normTorus_mul_le_supNormTorus α k i).trans hk_lt.le).trans
      ((mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Real.rpow_nonneg (Nat.cast_nonneg k) _)).trans_eq (one_mul _))

private lemma psiApproximableSet_subset_not_isDiophantineVec
    {ι : Type*} [Fintype ι] [Nonempty ι] {τ τ' : ℝ} (hτ : τ < τ') :
    TauCeti.psiApproximableSet ι (fun k : ℕ ↦ (k : ℝ) ^ (-τ')) ⊆
      {α : ι → ℝ | ¬ IsDiophantineVec τ α} := by
  intro α hα ⟨c, hc, hbound⟩
  rw [TauCeti.mem_psiApproximableSet_iff_frequently, Filter.frequently_atTop] at hα
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (((tendsto_rpow_neg_atTop (sub_pos.mpr hτ)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_lt_nhds hc))
  obtain ⟨k, hk_ge, hk_pos, p, hp⟩ := hα (max 1 K₀)
  have hkR_pos : (0 : ℝ) < k := by exact_mod_cast hk_pos
  have hsup_le : supNormTorus α k ≤ (k : ℝ) ^ (-τ') :=
    supNormTorus_le_iff.mpr fun j ↦ (normTorus_le_abs_sub_int _ (p j)).trans (hp j)
  have h2 : (k : ℝ) ^ (-τ') < c * (k : ℝ) ^ (-τ) := by
    rw [show (k : ℝ) ^ (-τ') = (k : ℝ) ^ (-(τ' - τ)) * (k : ℝ) ^ (-τ) from by
      rw [← Real.rpow_add hkR_pos]; congr 1; ring]
    exact mul_lt_mul_of_pos_right (hK₀ k ((le_max_right 1 K₀).trans hk_ge))
      (Real.rpow_pos_of_pos hkR_pos _)
  linarith [hbound k hk_pos]

/-- **Simultaneous Jarník–Besicovitch Hausdorff dimension theorem**: for $q \ge 1$ and
$\tau > 1/q$, the Hausdorff dimension of the simultaneous $\psi$-approximable set
$\mathcal{W}_{\mathrm{Fin}\,q}(k \mapsto k^{-\tau})$ equals $\frac{q+1}{\tau+1}$. -/
theorem dimH_psiApproximableSet_rpow_neg_eq {q : ℕ} (hq : 1 ≤ q) {τ : ℝ}
    (hτ : 1 / (q : ℝ) < τ) :
    dimH (TauCeti.psiApproximableSet (Fin q) (fun k : ℕ ↦ (k : ℝ) ^ (-τ))) =
      ENNReal.ofReal ((q + 1 : ℝ) / (τ + 1)) := by
  have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
  have hτ_inv : (Fintype.card (Fin q) : ℝ)⁻¹ < τ := by simpa [Fintype.card_fin, one_div] using hτ
  refine le_antisymm (by
    simpa [Fintype.card_fin] using TauCeti.dimH_psiApproximableSet_rpow_neg_le hτ_inv) ?_
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hτ_pos : 0 < τ := (div_pos one_pos hq_pos).trans hτ
  let d : ℝ := (q + 1 : ℝ) / (τ + 1)
  have hd_pos : 0 < d := div_pos (by positivity) (by positivity)
  have hd_lt_q : d < (q : ℝ) := by
    dsimp only [d]; rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀' hq_pos).mp hτ]
  have htend : Tendsto (fun m : ℕ ↦
      ENNReal.ofReal (max (d / 2) (d - 1 / ((m : ℝ) + 1)))) atTop (𝓝 (ENNReal.ofReal d)) := by
    refine ENNReal.tendsto_ofReal ?_
    have hsub : Tendsto (fun m : ℕ ↦ d - 1 / ((m : ℝ) + 1)) atTop (𝓝 d) := by
      simpa using (tendsto_const_nhds (x := d)).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hmax := (tendsto_const_nhds (x := d / 2)).max hsub
    rwa [max_eq_right (by linarith)] at hmax
  refine le_of_tendsto' htend fun m ↦ ?_
  let s : ℝ := max (d / 2) (d - 1 / ((m : ℝ) + 1))
  have hs_pos : 0 < s := lt_of_lt_of_le (half_pos hd_pos) (le_max_left _ _)
  have hs_lt_d : s < d := max_lt (by linarith) (sub_lt_self d (by positivity))
  let τ' : ℝ := s * (τ + 1) / (q : ℝ) - 1
  have hτ'_lt : τ' < (q : ℝ)⁻¹ := by
    dsimp only [τ']
    have h2 := div_lt_div_of_pos_right
      ((lt_div_iff₀ (show (0 : ℝ) < τ + 1 by positivity)).mp hs_lt_d) hq_pos
    have h3 : ((q : ℝ) + 1) / (q : ℝ) - 1 = (q : ℝ)⁻¹ := by field_simp [hq_pos.ne']; ring
    linarith
  let r : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (-τ)
  let R : ℕ → ℝ := fun k ↦
    if r k = 0 then 0 else (k : ℝ) * (r k / k) ^ ((s - ((q * (1 - 1) : ℕ) : ℝ)) / q)
  have hfull : volume (linFormLimsupSet 1 q fun k ↦
      Metric.ball (fun _ : Fin q ↦ (0 : UnitAddCircle)) (R k)) = 1 := by
    have heq_Icc : linFormLimsupSet 1 q (fun k ↦
        Metric.ball (fun _ : Fin q ↦ (0 : UnitAddCircle)) (R k)) =
        Set.Icc (0 : Fin 1 × Fin q → ℝ) 1 := by
      refine le_antisymm (linFormLimsupSet_subset_Icc 1 q _) fun x hx ↦ ?_
      rw [mem_linFormLimsupSet_iff_frequently, Filter.frequently_atTop]; intro Q
      let α : Fin q → ℝ := fun j ↦ x (0, j)
      obtain ⟨k, hk_mem, hk_ge⟩ :=
        (TauCeti.infinite_simultaneousApproximationDenominators_inv_card α).exists_gt (max 1 Q)
      have hk_ge_2 : 2 ≤ k := by omega
      have hk_pos : 0 < k := by omega
      rw [TauCeti.mem_simultaneousApproximationDenominators] at hk_mem
      obtain ⟨_, p, hp⟩ := hk_mem
      have hR_eq : R k = (k : ℝ) ^ (-τ') := by
        have hkR_pos : (0 : ℝ) < k := by exact_mod_cast hk_pos
        dsimp only [R]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Real.rpow_pos_of_pos hkR_pos _).ne']
        simp only [Nat.sub_self, mul_zero, Nat.cast_zero, sub_zero, r]
        rw [div_eq_mul_inv, ← Real.rpow_neg_one (k : ℝ), ← Real.rpow_add hkR_pos,
          ← Real.rpow_mul hkR_pos.le, mul_comm (k : ℝ), ← Real.rpow_add_one hkR_pos.ne']
        congr 1; dsimp only [τ']; field_simp [hq_pos.ne']; ring
      have hpow_lt : (k : ℝ) ^ (-((q : ℝ)⁻¹)) < (k : ℝ) ^ (-τ') :=
        Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hk_ge_2) (by
          simpa [Fintype.card_fin] using neg_lt_neg hτ'_lt)
      let qvec : Fin 1 → ℤ := fun _ ↦ (k : ℤ)
      refine ⟨k, (le_max_right 1 Q).trans hk_ge.le, qvec, le_antisymm
        (Finset.sup_le fun _ _ ↦ by simp [qvec])
        (by simpa [qvec] using natAbs_le_linFormSupNorm qvec 0), hx, ?_⟩
      rw [mem_preimage, Metric.mem_ball, dist_pi_lt_iff (by rw [hR_eq]; positivity)]
      intro j
      rw [linFormTorusProj_apply, dist_zero_right, ← normTorus_eq, linFormMul_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      simp only [qvec, Int.cast_natCast]
      have hj_le' : normTorus ((k : ℝ) * x (0, j)) ≤ (k : ℝ) ^ (-((q : ℝ)⁻¹)) := by
        simpa [α, Fintype.card_fin] using (normTorus_le_abs_sub_int _ (p j)).trans (hp j)
      exact hj_le'.trans_lt (hpow_lt.trans_eq hR_eq.symm)
    rw [heq_Icc, volume_Icc_zero_one]
  have htop : gaugeHausdorffMeasure (fun t : ℝ ↦ t ^ s)
      (linFormLimsupSet 1 q fun k ↦ Metric.ball (fun _ : Fin q ↦ (0 : UnitAddCircle)) (r k)) =
      ⊤ :=
    gaugeHausdorffMeasure_linFormLimsupSet_rpow_eq_top le_rfl hq (by simpa using hs_pos)
      (by simpa using hs_lt_d.trans hd_lt_q) _
      (fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _) hfull
  rw [gaugeHausdorffMeasure_rpow hs_pos] at htop
  let eqv : Fin 1 × Fin q ≃ Fin q :=
    { toFun := fun p ↦ p.2, invFun := fun j ↦ (0, j),
      left_inv := fun ⟨i, j⟩ ↦ by fin_cases i; rfl, right_inv := fun _ ↦ rfl }
  let e : (Fin 1 × Fin q → ℝ) ≃ᵢ (Fin q → ℝ) :=
    IsometryEquiv.piCongrLeft (Y := fun _ ↦ ℝ) eqv
  have hsub : e '' (linFormLimsupSet 1 q fun k ↦
      Metric.ball (fun _ : Fin q ↦ (0 : UnitAddCircle)) (r k)) ⊆
      TauCeti.psiApproximableSet (Fin q) r := by
    rintro _ ⟨x, hx, rfl⟩
    rw [TauCeti.mem_psiApproximableSet_iff_frequently, Filter.frequently_atTop]; intro Q
    rw [mem_linFormLimsupSet_iff_frequently, Filter.frequently_atTop] at hx
    obtain ⟨k, hk_ge, qvec, hsup_q, _, hball⟩ := hx (max 1 Q)
    have hk_pos : 0 < k := by omega
    have hk_natAbs : (qvec 0).natAbs = k := by
      have : linFormSupNorm qvec = (qvec 0).natAbs := le_antisymm
        (Finset.sup_le fun i _ ↦ by fin_cases i; rfl) (natAbs_le_linFormSupNorm qvec 0)
      omega
    rw [mem_preimage, Metric.mem_ball,
      dist_pi_lt_iff (Real.rpow_pos_of_pos (by exact_mod_cast hk_pos) _)] at hball
    refine ⟨k, (le_max_right 1 Q).trans hk_ge, hk_pos,
      fun j ↦ round ((k : ℝ) * e x j), fun j ↦ ?_⟩
    rw [← normTorus_def]
    have hj := hball j
    rw [linFormTorusProj_apply, dist_zero_right, ← normTorus_eq, linFormMul_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hj
    have hnorm_eq : normTorus ((k : ℝ) * x (0, j)) = normTorus ((qvec 0 : ℝ) * x (0, j)) := by
      rcases Int.natAbs_eq (qvec 0) with hq0 | hq0
      · rw [hq0, hk_natAbs, Int.cast_natCast]
      · rw [show (qvec 0 : ℝ) = -(k : ℝ) from by
          rw [hq0, hk_natAbs, Int.cast_neg, Int.cast_natCast], neg_mul, normTorus_neg]
    exact hnorm_eq ▸ hj.le
  have htop' : μH[s] (TauCeti.psiApproximableSet (Fin q) r) = ⊤ := top_unique <| calc
    ⊤ = μH[s] (linFormLimsupSet 1 q fun k ↦
          Metric.ball (fun _ : Fin q ↦ (0 : UnitAddCircle)) (r k)) := htop.symm
    _ = μH[s] (e '' (linFormLimsupSet 1 q fun k ↦
          Metric.ball (fun _ : Fin q ↦ (0 : UnitAddCircle)) (r k))) :=
        (e.hausdorffMeasure_image s (linFormLimsupSet 1 q fun k ↦
          Metric.ball (fun _ : Fin q ↦ (0 : UnitAddCircle)) (r k))).symm
    _ ≤ μH[s] (TauCeti.psiApproximableSet (Fin q) r) := measure_mono hsub
  let s_nn : ℝ≥0 := ⟨s, hs_pos.le⟩
  exact (ENNReal.ofReal_eq_coe_nnreal hs_pos.le).symm ▸
    le_dimH_of_hausdorffMeasure_eq_top (d := s_nn) htop'

/-- Exact Hausdorff dimension of the complement of `IsDiophantineVec τ` on `Fin q → ℝ`
for $q \ge 1$ and $\tau > 1/q$. -/
theorem dimH_not_isDiophantineVec_eq {q : ℕ} [NeZero q] {τ : ℝ} (hτ : 1 / (q : ℝ) < τ) :
    dimH {α : Fin q → ℝ | ¬ IsDiophantineVec τ α} = ENNReal.ofReal ((q + 1 : ℝ) / (τ + 1)) := by
  have hq : 1 ≤ q := NeZero.pos q
  refine le_antisymm ((dimH_mono not_isDiophantineVec_subset_psiApproximableSet).trans_eq
    (dimH_psiApproximableSet_rpow_neg_eq hq hτ)) ?_
  have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((q + 1 : ℝ) / (τ + 1 / ((m : ℝ) + 1) + 1)))
      atTop (𝓝 (ENNReal.ofReal ((q + 1 : ℝ) / (τ + 1)))) := by
    have hτ_pos : 0 < τ := (div_pos one_pos (by exact_mod_cast hq)).trans hτ
    refine ENNReal.tendsto_ofReal (Tendsto.div tendsto_const_nhds ?_ (by positivity))
    simpa using (tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).add tendsto_const_nhds
  refine le_of_tendsto' htend fun m ↦ ?_
  have hlt : τ < τ + 1 / ((m : ℝ) + 1) := lt_add_of_pos_right τ (by positivity)
  exact (dimH_psiApproximableSet_rpow_neg_eq hq (hτ.trans hlt)).symm.trans_le
    (dimH_mono (psiApproximableSet_subset_not_isDiophantineVec hlt))

/-- For any $\tau > |\iota|^{-1}$, Lebesgue-almost every vector $\alpha \in \mathbb{R}^\iota$
satisfies `IsDiophantineVec τ α`. -/
theorem ae_isDiophantineVec {ι : Type*} [Fintype ι] [Nonempty ι] {τ : ℝ}
    (hτ : (Fintype.card ι : ℝ)⁻¹ < τ) : ∀ᵐ α : ι → ℝ, IsDiophantineVec τ α := by
  rw [ae_iff]
  exact measure_mono_null not_isDiophantineVec_subset_psiApproximableSet
    (TauCeti.volume_psiApproximableSet_rpow_neg_eq_zero hτ)

end JarnikBesicovitch

/-! ### Schmidt Simultaneous Approximation for Algebraic Vectors -/

section SchmidtAlgebraic

private lemma clear_denominators {κ ι : Type*} [Finite κ] [Fintype ι]
    (q : κ → ι → ℚ) (v : ι → ℝ) :
    ∃ (D : ℕ) (A : κ → ι → ℤ), 0 < D ∧
      ∀ k : κ, (D : ℝ) * (∑ j : ι, (q k j : ℝ) * v j) = ∑ j : ι, (A k j : ℝ) * v j := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  let D : ℕ := ∏ p : κ × ι, (q p.1 p.2).den
  refine ⟨D, fun k j ↦ (((Finset.univ.erase (k, j)).prod
      (fun p ↦ (q p.1 p.2).den) : ℕ) : ℤ) * (q k j).num,
    Finset.prod_pos fun p _ ↦ (q p.1 p.2).pos, fun k ↦ ?_⟩
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hD_split : D = (q k j).den * ∏ p ∈ Finset.univ.erase (k, j), (q p.1 p.2).den :=
    (Finset.mul_prod_erase Finset.univ (fun p ↦ (q p.1 p.2).den) (Finset.mem_univ (k, j))).symm
  have hcast : ((q k j : ℚ) : ℝ) * ((q k j).den : ℝ) = ((q k j).num : ℝ) := by
    exact_mod_cast Rat.mul_den_eq_num (q k j)
  rw [hD_split]; push_cast; rw [← mul_assoc]
  linear_combination v j * (∏ p ∈ Finset.univ.erase (k, j), ((q p.1 p.2).den : ℝ)) * hcast

private lemma supNormTorus_eq_zero_of_forall_rat {ι : Type*} [Fintype ι] [Nonempty ι]
    {α : ι → ℝ} (hα : ∀ j, ∃ r : ℚ, (r : ℝ) = α j) : ∃ D : ℕ, 0 < D ∧ supNormTorus α D = 0 := by
  classical
  choose r hr using hα
  obtain ⟨D, A, hD_pos, hDA⟩ := clear_denominators (fun j (_ : Unit) ↦ r j) (fun _ ↦ (1 : ℝ))
  refine ⟨D, hD_pos, le_antisymm (supNormTorus_le_iff.mpr fun j ↦ ?_) (supNormTorus_nonneg _ _)⟩
  have hj := hDA j
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, mul_one, hr j] at hj
  rw [hj, normTorus_int_eq_zero]

/-- Finiteness of super-critical simultaneous Diophantine approximations for an algebraic
vector $b \in \mathbb{R}^\delta$ such that $(1, b)$ is $\mathbb{Q}$-linearly independent. -/
theorem finite_setOf_supNormTorus_lt_of_linearIndependent_algebraic {δ : ℕ} [NeZero δ]
    {b : Fin δ → ℝ} (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) b))
    (halg : ∀ j, IsAlgebraic ℚ (b j)) {η : ℝ} (hη : 0 < η) :
    {k : ℕ | 0 < k ∧ supNormTorus b k < (k : ℝ) ^ (-(1 / (δ : ℝ) + η))}.Finite := by
  have hδ_pos : 1 ≤ δ := NeZero.pos δ
  have hδR_pos : (0 : ℝ) < δ := by exact_mod_cast hδ_pos
  have hcard : 2 ≤ Fintype.card (Fin (δ + 1)) := by rw [Fintype.card_fin]; omega
  let L : Fin (δ + 1) → Module.Dual ℝ (Fin (δ + 1) → ℝ) :=
    Fin.cons (LinearMap.proj 0) fun j ↦ LinearMap.proj j.succ - b j • LinearMap.proj 0
  have hL0 (x : Fin (δ + 1) → ℝ) : L 0 x = x 0 := rfl
  have hLsucc (j : Fin δ) (x : Fin (δ + 1) → ℝ) : L j.succ x = x j.succ - b j * x 0 := rfl
  have hL_li : LinearIndependent ℝ L := Fintype.linearIndependent_iff.mpr fun a ha i ↦ by
    have hj_zero (j : Fin δ) : a j.succ = 0 := by
      have h := LinearMap.congr_fun ha (Pi.single j.succ (1 : ℝ))
      simp only [Fin.sum_univ_succ, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.zero_apply, smul_eq_mul, hL0, hLsucc] at h
      have h0 : (Pi.single j.succ (1 : ℝ) : Fin (δ + 1) → ℝ) 0 = 0 :=
        Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm _
      have hs : ∀ k : Fin δ, (Pi.single j.succ (1 : ℝ) : Fin (δ + 1) → ℝ) k.succ =
          if k = j then 1 else 0 := fun k ↦ by
        by_cases hkj : k = j <;> simp [hkj, Pi.single_eq_of_ne]
      simpa [h0, hs] using h
    refine Fin.cases ?_ (fun j ↦ hj_zero j) i
    have h0 := LinearMap.congr_fun ha (Pi.single 0 (1 : ℝ))
    simp only [Fin.sum_univ_succ, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, smul_eq_mul, hL0, hj_zero, zero_mul, Finset.sum_const_zero,
      add_zero] at h0
    simpa using h0
  have halgL : ∀ i j : Fin (δ + 1), IsAlgebraic ℚ (L i (Pi.single j (1 : ℝ))) := fun i j ↦ by
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · rw [hL0]; by_cases hj : 0 = j
      · subst hj; simpa using isAlgebraic_one
      · rw [Pi.single_eq_of_ne hj]; exact isAlgebraic_zero
    · rw [hLsucc]; by_cases hj0 : j = 0
      · subst hj0; rw [Pi.single_eq_of_ne (Fin.succ_ne_zero k), Pi.single_eq_same, zero_sub,
          mul_one]; exact (halg k).neg
      · rw [Pi.single_eq_of_ne (Ne.symm hj0) _, mul_zero, sub_zero]
        by_cases hkj : k.succ = j
        · rw [hkj, Pi.single_eq_same]; exact isAlgebraic_one
        · rw [Pi.single_eq_of_ne hkj]; exact isAlgebraic_zero
  let ε : ℝ := (δ : ℝ) * η / 2; have hε : 0 < ε := by positivity
  obtain ⟨T, hT_prop, hT_cov⟩ := Int.schmidt_subspace_theorem_real hcard L hL_li halgL hε
  let M : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty fun j ↦ |b j|
  have hM_pos : 1 ≤ M := by
    have : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ |b j| :=
      (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |b j|) (Finset.mem_univ ⟨0, hδ_pos⟩))
    linarith
  have hM_lt : ∀ j, |b j| + 1 ≤ M := fun j ↦ by
    linarith [Finset.le_sup' (fun i ↦ |b i|) (Finset.mem_univ j)]
  have hW_bound : ∀ W ∈ T, ∃ B : ℝ, ∀ k : ℕ, 0 < k →
      supNormTorus b k < (k : ℝ) ^ (-(1 / (δ : ℝ) + η)) →
      (Fin.cons (k : ℚ) fun j ↦ (round ((k : ℝ) * b j) : ℚ)) ∈ W → (k : ℝ) ≤ B := fun W hW ↦ by
    obtain ⟨φ, hφ_ne, hφ_ker⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr (hT_prop W hW))
    let a : Fin (δ + 1) → ℚ := fun i ↦ φ (Pi.single i 1)
    have ha_ne : a ≠ 0 := fun ha0 ↦ hφ_ne <| LinearMap.ext fun x ↦ by
      rw [show x = ∑ i : Fin (δ + 1), x i • Pi.single i (1 : ℚ) by
        ext i; simp [Finset.sum_apply, Pi.single_apply], _root_.map_sum]
      simp only [map_smul, smul_eq_mul, LinearMap.zero_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by change x i * a i = 0; simp [congrFun ha0 i]
    have hL_ne : ∑ i : Fin (δ + 1),
        (a i : ℝ) * (Fin.cons (1 : ℝ) b : Fin (δ + 1) → ℝ) i ≠ 0 := fun h0 ↦
      ha_ne <| funext <| Fintype.linearIndependent_iff.mp hli a (by simpa [Rat.smul_def] using h0)
    let C_a : ℝ := ∑ j : Fin δ, |(a j.succ : ℝ)|
    let D_a : ℝ := |∑ i : Fin (δ + 1), (a i : ℝ) * (Fin.cons (1 : ℝ) b : Fin (δ + 1) → ℝ) i|
    have hD_pos : 0 < D_a := abs_pos.mpr hL_ne
    refine ⟨C_a / D_a, fun k hk_pos _hk_sup hk_W ↦ ?_⟩
    have hφ_x : φ (Fin.cons (k : ℚ) fun j ↦ (round ((k : ℝ) * b j) : ℚ)) = 0 :=
      LinearMap.mem_ker.mp (hφ_ker hk_W)
    have hsum_q : a 0 * (k : ℚ) + ∑ j : Fin δ, a j.succ * (round ((k : ℝ) * b j) : ℚ) = 0 := by
      let v : Fin (δ + 1) → ℚ := Fin.cons (k : ℚ) fun j ↦ (round ((k : ℝ) * b j) : ℚ)
      have h1 : v = ∑ i : Fin (δ + 1), v i • Pi.single i (1 : ℚ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      change φ v = 0 at hφ_x; rw [h1, _root_.map_sum] at hφ_x
      simp only [map_smul, smul_eq_mul, Fin.sum_univ_succ] at hφ_x
      change v 0 * a 0 + ∑ j : Fin δ, v j.succ * a j.succ = 0 at hφ_x
      simpa [v, mul_comm] using hφ_x
    have hsum_r : (a 0 : ℝ) * (k : ℝ) +
        ∑ j : Fin δ, (a j.succ : ℝ) * (round ((k : ℝ) * b j) : ℝ) = 0 := by exact_mod_cast hsum_q
    have hsplit : (k : ℝ) * (∑ i : Fin (δ + 1), (a i : ℝ) *
          (Fin.cons (1 : ℝ) b : Fin (δ + 1) → ℝ) i) =
        ∑ j : Fin δ, (a j.succ : ℝ) * ((k : ℝ) * b j - (round ((k : ℝ) * b j) : ℝ)) := by
      rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
      simp only [Fin.cons_zero, Fin.cons_succ, mul_one, Finset.sum_sub_distrib, mul_sub]
      rw [Finset.sum_congr rfl fun j _ ↦ mul_left_comm (k : ℝ) (a j.succ : ℝ) (b j)]; linarith
    have hbound_k : (k : ℝ) * D_a ≤ C_a * supNormTorus b k := by
      calc (k : ℝ) * D_a = |(k : ℝ) * (∑ i : Fin (δ + 1), (a i : ℝ) *
                (Fin.cons (1 : ℝ) b : Fin (δ + 1) → ℝ) i)| := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
        _ = |∑ j : Fin δ, (a j.succ : ℝ) * ((k : ℝ) * b j - (round ((k : ℝ) * b j) : ℝ))| := by
              rw [hsplit]
        _ ≤ ∑ j : Fin δ, |(a j.succ : ℝ) * ((k : ℝ) * b j - (round ((k : ℝ) * b j) : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin δ, |(a j.succ : ℝ)| * supNormTorus b k := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul, ← normTorus_def]
              exact mul_le_mul_of_nonneg_left (normTorus_mul_le_supNormTorus b k j) (abs_nonneg _)
        _ = C_a * supNormTorus b k := (Finset.sum_mul _ _ _).symm
    exact (le_div_iff₀ hD_pos).mpr <| hbound_k.trans <| mul_le_of_le_one_right
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by linarith [supNormTorus_le_half b k])
  choose B hB using hW_bound
  let B_max : ℝ := max M (if hT : T.Nonempty then
      T.attach.sup' (Finset.attach_nonempty_iff.mpr hT) fun W ↦ B W.1 W.2 else 0)
  have hB_le : ∀ W (hW : W ∈ T), B W hW ≤ B_max := fun W hW ↦ by
    have hT : T.Nonempty := ⟨W, hW⟩; refine le_trans ?_ (le_max_right _ _); split_ifs
    exact Finset.le_sup' (f := fun W : {W // W ∈ T} ↦ B W.1 W.2) (Finset.mem_attach T ⟨W, hW⟩)
  refine (Set.finite_Iic (Nat.floor B_max)).subset fun k ⟨hk_pos, hk_sup⟩ ↦ Nat.le_floor ?_
  by_cases hk_le_M : (k : ℝ) ≤ M
  · exact hk_le_M.trans (le_max_left _ _)
  · push Not at hk_le_M
    have hkR_pos : (0 : ℝ) < k := by exact_mod_cast hk_pos
    let x : Fin (δ + 1) → ℤ := Fin.cons (k : ℤ) fun j ↦ round ((k : ℝ) * b j)
    have hx_ne : x ≠ 0 := fun hx0 ↦ by
      have h0 : x 0 = 0 := congrFun hx0 0
      simp only [x, Fin.cons_zero] at h0; omega
    have hx_sup : (⨆ j : Fin (δ + 1), |(x j : ℝ)|) ≤ M * (k : ℝ) := ciSup_le <| Fin.cases
      (by simp only [x, Fin.cons_zero, Int.cast_natCast, abs_of_nonneg hkR_pos.le]
          exact le_mul_of_one_le_left hkR_pos.le hM_pos)
      fun i ↦ by
        simp only [x, Fin.cons_succ]
        have h1 := abs_sub_round ((k : ℝ) * b i)
        have h2 := abs_sub_abs_le_abs_sub (round ((k : ℝ) * b i) : ℝ) ((k : ℝ) * b i)
        rw [abs_sub_comm] at h1; rw [abs_mul, abs_of_nonneg hkR_pos.le] at h2
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
        linarith [mul_le_mul_of_nonneg_right (hM_lt i) hkR_pos.le]
    have hx_sup_pos : 0 < ⨆ j : Fin (δ + 1), |(x j : ℝ)| := by
      have := le_ciSup (Finite.bddAbove_range (fun j : Fin (δ + 1) ↦ |(x j : ℝ)|)) 0
      simp only [x, Fin.cons_zero, Int.cast_natCast, abs_of_nonneg hkR_pos.le] at this; linarith
    have hprod : (∏ i : Fin (δ + 1), |L i fun j ↦ (x j : ℝ)|) ≤
        (⨆ j : Fin (δ + 1), |(x j : ℝ)|) ^ (-ε) := by
      have hL_eval_succ (j : Fin δ) :
          |L j.succ fun m ↦ (x m : ℝ)| < (k : ℝ) ^ (-(1 / (δ : ℝ) + η)) := by
        rw [hLsucc]; simp only [x, Fin.cons_succ, Fin.cons_zero, Int.cast_natCast]
        rw [abs_sub_comm, mul_comm (b j) (k : ℝ), ← normTorus_def]
        exact (normTorus_mul_le_supNormTorus b k j).trans_lt hk_sup
      have hprod_le : (∏ i : Fin (δ + 1), |L i fun j ↦ (x j : ℝ)|) ≤
          (k : ℝ) * ((k : ℝ) ^ (-(1 / (δ : ℝ) + η))) ^ δ := by
        rw [Fin.prod_univ_succ, show |L 0 fun j ↦ (x j : ℝ)| = (k : ℝ) by
          rw [hL0]; simp [x, abs_of_nonneg hkR_pos.le]]
        exact mul_le_mul_of_nonneg_left ((Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _)
          fun j _ ↦ (hL_eval_succ j).le).trans_eq (by simp)) hkR_pos.le
      have hpow_eq : (k : ℝ) * ((k : ℝ) ^ (-(1 / (δ : ℝ) + η))) ^ δ =
          (k : ℝ) ^ (-((δ : ℝ) * η)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hkR_pos.le, mul_comm (k : ℝ),
          ← Real.rpow_add_one hkR_pos.ne']
        congr 1; field_simp [hδR_pos.ne']; ring
      have hpow_rhs : (k : ℝ) ^ (-((δ : ℝ) * η)) ≤ (M * (k : ℝ)) ^ (-ε) := calc
        (k : ℝ) ^ (-((δ : ℝ) * η)) = (k : ℝ) ^ (-ε) * (k : ℝ) ^ (-ε) := by
            rw [← Real.rpow_add hkR_pos]; congr 1; dsimp only [ε]; ring
        _ ≤ M ^ (-ε) * (k : ℝ) ^ (-ε) := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos (by linarith) hk_le_M.le (neg_nonpos.mpr hε.le))
            (Real.rpow_nonneg hkR_pos.le _)
        _ = (M * (k : ℝ)) ^ (-ε) := by rw [Real.mul_rpow (by linarith) hkR_pos.le]
      exact hprod_le.trans <| hpow_eq.trans_le <|
        hpow_rhs.trans <| Real.rpow_le_rpow_of_nonpos hx_sup_pos hx_sup (neg_nonpos.mpr hε.le)
    obtain ⟨W, hW, hx_W⟩ := hT_cov x hx_ne hprod
    rw [show (fun j ↦ (x j : ℚ)) = Fin.cons (k : ℚ) fun j ↦ (round ((k : ℝ) * b j) : ℚ) from
      funext <| Fin.cases rfl fun _ ↦ rfl] at hx_W
    exact (hB W hW k hk_pos hk_sup hx_W).trans (hB_le W hW)

/-- Sharp threshold characterization of `IsRealFreqDiophantineVec` for nonzero vectors
$\beta \in \mathbb{R}^\iota$ admitting a nonzero scalar $\lambda$ with $\lambda \beta_j$
algebraic over $\mathbb{Q}$, in terms of $\delta = \dim_{\mathbb{Q}} \mathrm{span}_{\mathbb{Q}}
\{\beta_j\} - 1$. -/
theorem isRealFreqDiophantineVec_iff_of_algebraic_scaled
    {ι : Type*} [Fintype ι] [Nonempty ι] {β : ι → ℝ} (hβ : β ≠ 0)
    (halg : ∃ lam : ℝ, lam ≠ 0 ∧ ∀ j, IsAlgebraic ℚ (lam * β j)) :
    let δ := Module.finrank ℚ (Submodule.span ℚ (Set.range β)) - 1
    (δ = 0 → ∀ τ > 0, ¬ IsRealFreqDiophantineVec τ β) ∧
      (1 ≤ δ →
        (∀ τ > (δ : ℝ)⁻¹, IsRealFreqDiophantineVec τ β) ∧
        (∀ τ < (δ : ℝ)⁻¹, ¬ IsRealFreqDiophantineVec τ β)) := by
  classical
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ι, β j₀ ≠ 0 := Function.ne_iff.mp hβ
  let β' : ι → ℝ := fun j ↦ (β j₀)⁻¹ * β j
  have hβ'j₀ : β' j₀ = 1 := inv_mul_cancel₀ hj₀
  have hsmul_iff (τ : ℝ) : IsRealFreqDiophantineVec τ β ↔ IsRealFreqDiophantineVec τ β' :=
    (isRealFreqDiophantineVec_smul_iff (inv_ne_zero hj₀) β).symm
  obtain ⟨lam, hlam, hlam_alg⟩ := halg
  let F : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range fun j ↦ lam * β j)
  have hF_isAlg : Algebra.IsAlgebraic ℚ F := IntermediateField.isAlgebraic_adjoin <| by
    rintro _ ⟨j, rfl⟩; exact (hlam_alg j).isIntegral
  have hβ'_mem_F : ∀ j : ι, β' j ∈ F := fun j ↦ by
    rw [show β' j = (lam * β j) / (lam * β j₀) from by dsimp only [β']; field_simp [hlam, hj₀]]
    exact F.div_mem (IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)
      (IntermediateField.subset_adjoin ℚ _ ⟨j₀, rfl⟩)
  have hF_alg : ∀ x ∈ F, IsAlgebraic ℚ x := fun x hx ↦
    (Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ : F)).algebraMap
  let S : Submodule ℚ ℝ := Submodule.span ℚ (Set.range β)
  let S' : Submodule ℚ ℝ := Submodule.span ℚ (Set.range β')
  let φ : ℝ ≃ₗ[ℚ] ℝ :=
    (LinearEquiv.smulOfNeZero ℝ ℝ (β j₀)⁻¹ (inv_ne_zero hj₀)).restrictScalars ℚ
  have hS_eq : S.map (φ : ℝ →ₗ[ℚ] ℝ) = S' := by
    rw [Submodule.map_span]; congr 1; ext x; simp [Set.mem_image, Set.mem_range, φ, β']
  have hfinrank_eq : Module.finrank ℚ S' = Module.finrank ℚ S := by
    rw [← hS_eq]; exact (φ.submoduleMap S).finrank_eq.symm
  have h1_mem : (1 : ℝ) ∈ S' := hβ'j₀ ▸ Submodule.subset_span ⟨j₀, rfl⟩
  have hS'_fin : FiniteDimensional ℚ S' := FiniteDimensional.span_of_finite ℚ (Set.finite_range β')
  have hfinrank_pos : 1 ≤ Module.finrank ℚ S' :=
    Nat.succ_le_of_lt (Module.finrank_pos_iff.mpr ⟨⟨⟨1, h1_mem⟩, 0, by simp⟩⟩)
  dsimp only; rw [← hfinrank_eq]
  set d : ℕ := Module.finrank ℚ S'
  set δ : ℕ := d - 1
  have hd_eq : d = δ + 1 := by omega
  constructor
  · intro hδ0 τ _hτ hdioph
    rw [hsmul_iff] at hdioph
    let u₀ : S' := ⟨1, h1_mem⟩
    have hspan_top : Submodule.span ℚ ({u₀} : Set S') = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton (by simp [u₀])]; omega)
    have hrat : ∀ j : ι, ∃ r : ℚ, (r : ℝ) = β' j := fun j ↦ by
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hspan_top ▸ Submodule.mem_top :
        (⟨β' j, Submodule.subset_span ⟨j, rfl⟩⟩ : S') ∈ Submodule.span ℚ ({u₀} : Set S'))
      exact ⟨r, by simpa [u₀, Rat.smul_def] using congrArg Subtype.val hr⟩
    obtain ⟨D, hD_pos, hzero⟩ := supNormTorus_eq_zero_of_forall_rat hrat
    obtain ⟨c, hc, hbound⟩ := hdioph
    have : 0 < c * (D : ℝ) ^ (-τ) := mul_pos hc (Real.rpow_pos_of_pos (by exact_mod_cast hD_pos) _)
    linarith [hbound D (by exact_mod_cast hD_pos)]
  · intro hδ_ge; have hNeZero_δ : NeZero δ := ⟨by omega⟩
    let v₀ : S' := ⟨1, h1_mem⟩
    have hv₀_li : LinearIndepOn ℚ id ({v₀} : Set S') := LinearIndepOn.singleton (by simp [v₀])
    let I_ext : Set S' := hv₀_li.extend (Set.subset_univ _)
    let B_ext : Module.Basis I_ext ℚ S' := Module.Basis.extend hv₀_li
    have hv₀_mem : v₀ ∈ I_ext := hv₀_li.subset_extend (Set.subset_univ _) rfl
    have hFin_ext : Finite I_ext := by
      have := FiniteDimensional.fintypeBasisIndex B_ext; infer_instance
    have hFintype_ext : Fintype I_ext := Fintype.ofFinite I_ext
    let J_sub : Finset I_ext := Finset.univ.erase ⟨v₀, hv₀_mem⟩
    have hcard_J : J_sub.card = δ := by
      have h1 := Finset.card_erase_of_mem (Finset.mem_univ (⟨v₀, hv₀_mem⟩ : I_ext))
      change J_sub.card = (Finset.univ : Finset I_ext).card - 1 at h1
      rw [Finset.card_univ, ← Module.finrank_eq_card_basis B_ext] at h1; change _ at hd_eq; omega
    let eJ : Fin δ ≃ J_sub := (Fintype.equivFinOfCardEq (by simp [hcard_J])).symm
    let eFin : Fin (δ + 1) ≃ I_ext :=
      { toFun := Fin.cases ⟨v₀, hv₀_mem⟩ (fun i ↦ (eJ i).1)
        invFun := fun p ↦ if hp : p = ⟨v₀, hv₀_mem⟩ then 0 else
          (eJ.symm ⟨p, Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩⟩).succ
        left_inv := Fin.cases (by simp) (fun i ↦ by
          have hne : (eJ i).1 ≠ ⟨v₀, hv₀_mem⟩ := (Finset.mem_erase.mp (eJ i).2).1; simp [hne])
        right_inv := fun p ↦ by by_cases hp : p = ⟨v₀, hv₀_mem⟩ <;> simp [hp] }
    let B' : Module.Basis (Fin (δ + 1)) ℚ S' := B_ext.reindex eFin.symm
    let b : Fin δ → ℝ := fun i ↦ ((B' i.succ : S') : ℝ)
    have hB0 : ((B' 0 : S') : ℝ) = 1 := by
      rw [Module.Basis.reindex_apply, Equiv.symm_symm]
      change ((B_ext ⟨v₀, hv₀_mem⟩ : S') : ℝ) = 1; dsimp only [B_ext]; rw [Module.Basis.coe_extend]
    have hB_cons : (fun i ↦ ((B' i : S') : ℝ)) = Fin.cons (1 : ℝ) b :=
      funext <| Fin.cases hB0 fun _ ↦ rfl
    have hli_b : LinearIndependent ℚ (Fin.cons (1 : ℝ) b) := hB_cons ▸
      (S'.subtype.linearIndependent_iff_of_injOn (Subtype.coe_injective.injOn)).mpr
        B'.linearIndependent
    have hS'_sub_F : ∀ x ∈ S', x ∈ F := fun x hx ↦
      Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ hj ▸ hβ'_mem_F j) F.zero_mem
        (fun _ _ _ _ hx hy ↦ F.add_mem hx hy) (fun q _ _ hx ↦ F.mul_mem (algebraMap_mem F q) hx)
        hx
    have hb_alg : ∀ i : Fin δ, IsAlgebraic ℚ (b i) := fun i ↦
      hF_alg (b i) (hS'_sub_F (b i) (B' i.succ).2)
    have hrepr_b : ∀ i : Fin δ, ∃ q : ι → ℚ, b i = ∑ j, (q j : ℝ) * β' j := fun i ↦ by
      have hi : b i ∈ Submodule.span ℚ (Set.range β') := (B' i.succ).2
      rw [Submodule.mem_span_range_iff_exists_fun] at hi
      obtain ⟨q, hq⟩ := hi; exact ⟨q, by simpa [Rat.smul_def] using hq.symm⟩
    choose qb hqb using hrepr_b
    let qcons : Fin (δ + 1) → ι → ℚ := Fin.cons (fun j ↦ if j = j₀ then 1 else 0) qb
    have hqcons_eq (k : Fin (δ + 1)) :
        (Fin.cons (1 : ℝ) b : Fin (δ + 1) → ℝ) k = ∑ j, (qcons k j : ℝ) * β' j := by
      refine Fin.cases ?_ (fun i ↦ hqb i) k
      simp only [Fin.cons_zero, qcons]
      rw [Finset.sum_eq_single j₀ (fun _ _ hx ↦ by simp [hx])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [hβ'j₀]
    obtain ⟨D', A', hD'_pos, hA'_raw⟩ := clear_denominators qcons β'
    have hA'_eq (k : Fin (δ + 1)) :
        (D' : ℝ) * (Fin.cons (1 : ℝ) b : Fin (δ + 1) → ℝ) k = ∑ j, (A' k j : ℝ) * β' j := by
      rw [hqcons_eq k, hA'_raw k]
    have hrepr_β' : ∀ j : ι, ∃ c : Fin (δ + 1) → ℚ,
        β' j = ∑ k : Fin (δ + 1), (c k : ℝ) * (Fin.cons (1 : ℝ) b : Fin (δ + 1) → ℝ) k := fun j ↦ by
      let y : S' := ⟨β' j, Submodule.subset_span ⟨j, rfl⟩⟩
      have hy_val := congrArg Subtype.val (B'.sum_repr y)
      simp only [Submodule.coe_sum, SetLike.val_smul, Rat.smul_def] at hy_val
      have hy_eq : (∑ k : Fin (δ + 1), ((B'.repr y k : ℚ) : ℝ) * ((B' k : S') : ℝ)) =
          ∑ k : Fin (δ + 1), ((B'.repr y k : ℚ) : ℝ) *
            (Fin.cons (1 : ℝ) b : Fin (δ + 1) → ℝ) k :=
        Finset.sum_congr rfl fun k _ ↦ by rw [← hB_cons]
      rw [hy_eq] at hy_val; exact ⟨fun k ↦ B'.repr y k, hy_val.symm⟩
    choose cβ hcβ using hrepr_β'
    obtain ⟨D, A, hD_pos, hA_raw⟩ := clear_denominators cβ (Fin.cons (1 : ℝ) b)
    have hA_eq (j : ι) :
        (D : ℝ) * β' j = (A j 0 : ℝ) + ∑ i : Fin δ, (A j i.succ : ℝ) * b i := by
      have hsum := hA_raw j; rw [← hcβ j, Fin.sum_univ_succ] at hsum
      simpa only [Fin.cons_zero, Fin.cons_succ, mul_one] using hsum
    constructor
    · intro τ hτ; rw [hsmul_iff]
      let η : ℝ := τ - (δ : ℝ)⁻¹
      have hfin := finite_setOf_supNormTorus_lt_of_linearIndependent_algebraic
        hli_b hb_alg (sub_pos.mpr hτ)
      have hne_zero_b : ∀ k : ℕ, 0 < k → 0 < supNormTorus b k := fun k hk ↦
        lt_of_le_of_ne (supNormTorus_nonneg b k) fun h0 ↦ by
          let i₀ : Fin δ := ⟨0, hδ_ge⟩
          have hnorm0 : normTorus ((k : ℝ) * b i₀) = 0 := by
            linarith [normTorus_mul_le_supNormTorus b k i₀, normTorus_nonneg ((k : ℝ) * b i₀)]
          obtain ⟨m, hm⟩ := (normTorus_eq_zero_iff _).mp hnorm0
          let a : Fin (δ + 1) → ℚ := Fin.cons (-m : ℚ) (Pi.single i₀ (k : ℚ))
          have ha_sum : ∑ j : Fin (δ + 1), a j • (Fin.cons (1 : ℝ) b : Fin (δ + 1) → ℝ) j = 0 := by
            rw [Fin.sum_univ_succ]; simp only [a, Fin.cons_zero, Fin.cons_succ, Rat.smul_def,
              mul_one, Rat.cast_neg, Rat.cast_intCast]
            rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
              (fun hmem ↦ absurd (Finset.mem_univ i₀) hmem)]
            simp only [Pi.single_eq_same, Rat.cast_natCast]; linarith
          have ha0 := Fintype.linearIndependent_iff.mp hli_b a ha_sum i₀.succ
          simp [a] at ha0; omega
      have hτ_eq : -(1 / (δ : ℝ) + η) = -τ := by dsimp only [η]; rw [one_div]; ring
      let S_bad : Finset ℕ := hfin.toFinset
      let c_b : ℝ := if hS : S_bad.Nonempty then
          min 1 (S_bad.inf' hS fun k ↦ supNormTorus b k * (k : ℝ) ^ τ) else 1
      have hc_b_pos : 0 < c_b := by
        dsimp only [c_b]; split_ifs with hS
        · refine lt_min zero_lt_one ?_
          rw [Finset.lt_inf'_iff]; exact fun k hk ↦ mul_pos
            (hne_zero_b k (hfin.mem_toFinset.mp hk).1)
            (Real.rpow_pos_of_pos (by exact_mod_cast (hfin.mem_toFinset.mp hk).1) τ)
        · exact zero_lt_one
      have hdioph_b : IsDiophantineVec τ b := ⟨c_b, hc_b_pos, fun k hk ↦ by
        by_cases hk_mem : k ∈ S_bad
        · have hc_le : c_b ≤ supNormTorus b k * (k : ℝ) ^ τ := by
            have hS : S_bad.Nonempty := ⟨k, hk_mem⟩; dsimp only [c_b]; split_ifs
            exact (min_le_right _ _).trans
              (Finset.inf'_le (fun m : ℕ ↦ supNormTorus b (m : ℝ) * (m : ℝ) ^ τ) hk_mem)
          have hkR_pos : (0 : ℝ) < k := by exact_mod_cast hk
          calc c_b * (k : ℝ) ^ (-τ) ≤ (supNormTorus b k * (k : ℝ) ^ τ) * (k : ℝ) ^ (-τ) :=
                mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg hkR_pos.le _)
            _ = supNormTorus b k := by
                rw [mul_assoc, ← Real.rpow_add hkR_pos, add_neg_cancel, Real.rpow_zero, mul_one]
        · have hk_not : ¬ (0 < k ∧ supNormTorus b k < (k : ℝ) ^ (-τ)) := by
            simpa [S_bad, hτ_eq] using hk_mem
          have hk_ge : (k : ℝ) ^ (-τ) ≤ supNormTorus b k := by push Not at hk_not; exact hk_not hk
          have hc_le_one : c_b ≤ 1 := by dsimp only [c_b]; split_ifs <;> simp
          exact (mul_le_mul_of_nonneg_right hc_le_one
            (Real.rpow_nonneg (Nat.cast_nonneg k) _)).trans_eq (one_mul _) |>.trans hk_ge⟩
      have hreal_A' : IsRealFreqDiophantineVec τ (fun k ↦ ∑ j, (A' k j : ℝ) * β' j) := by
        have hD'_ne : (D' : ℝ) ≠ 0 := by exact_mod_cast hD'_pos.ne'
        have := (isRealFreqDiophantineVec_smul_iff hD'_ne
          (Fin.cons (1 : ℝ) b)).mpr ((isDiophantineVec_iff_realFreq_cons_one τ b).mp hdioph_b)
        simpa [hA'_eq] using this
      exact IsRealFreqDiophantineVec.of_sum_intCast_mul hreal_A'
    · intro τ hτ ⟨c, hc, hbound⟩
      obtain ⟨c', hc', hbound'⟩ := (hsmul_iff τ).mp ⟨c, hc, hbound⟩
      let M_A : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty fun j ↦
          ∑ i : Fin δ, |(A j i.succ : ℝ)|
      have hτ_nn : 0 ≤ τ := isRealFreqDiophantineVec_nonneg_exp ⟨c', hc', hbound'⟩
      have hexp_pos : 0 < 1 - (δ : ℝ) * τ := by
        have hδR : (0 : ℝ) < δ := by exact_mod_cast hδ_ge
        rw [← one_div] at hτ; linarith [(lt_div_iff₀ hδR).mp hτ]
      obtain ⟨Q, hQ_big, hQ1⟩ := (((tendsto_rpow_atTop hexp_pos).eventually
        (eventually_gt_atTop (M_A / (c' * (D : ℝ) ^ (-τ))))).and
        (eventually_gt_atTop (1 : ℝ))).exists
      obtain ⟨x, y, hy_pos, hy_le, hxy⟩ := TauCeti.simultaneous_dirichlet b hQ1
      rw [Fintype.card_fin] at hy_le
      let t : ℝ := (D : ℝ) * (y : ℝ)
      have ht_ge1 : 1 ≤ t :=
        one_le_mul_of_one_le_of_one_le (by exact_mod_cast hD_pos) (by exact_mod_cast hy_pos)
      have hsup_le : supNormTorus β' t ≤ M_A * Q⁻¹ := supNormTorus_le_iff.mpr fun j ↦ by
        rw [show t * β' j = ((y * A j 0 : ℤ) : ℝ) +
            ∑ i : Fin δ, (A j i.succ : ℝ) * ((y : ℝ) * b i) by
          calc t * β' j = (y : ℝ) * ((D : ℝ) * β' j) := by dsimp only [t]; ring
            _ = (y : ℝ) * ((A j 0 : ℝ) + ∑ i : Fin δ, (A j i.succ : ℝ) * b i) := by rw [hA_eq j]
            _ = _ := by rw [mul_add, Finset.mul_sum]; push_cast; congr 1
                        exact Finset.sum_congr rfl fun i _ ↦ by ring,
          normTorus_int_add]
        calc normTorus (∑ i : Fin δ, (A j i.succ : ℝ) * ((y : ℝ) * b i))
            ≤ ∑ i : Fin δ, |(A j i.succ : ℝ)| * normTorus ((y : ℝ) * b i) :=
              normTorus_sum_intCast_mul_le _ _ _
          _ ≤ ∑ i : Fin δ, |(A j i.succ : ℝ)| * Q⁻¹ := Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left ((normTorus_le_abs_sub_int _ (x i)).trans (by
                have := hxy i; rwa [abs_sub_comm, mul_comm (b i) (y : ℝ)] at this)) (abs_nonneg _)
          _ = (∑ i : Fin δ, |(A j i.succ : ℝ)|) * Q⁻¹ := (Finset.sum_mul _ _ _).symm
          _ ≤ M_A * Q⁻¹ := mul_le_mul_of_nonneg_right (by
              linarith [Finset.le_sup' (fun j ↦ ∑ i : Fin δ, |(A j i.succ : ℝ)|)
                (Finset.mem_univ j)]) (by positivity)
      have hQ_pos : 0 < Q := by linarith
      have hpow_lower : c' * (D : ℝ) ^ (-τ) * Q ^ (-((δ : ℝ) * τ)) ≤ c' * t ^ (-τ) := by
        rw [show c' * (D : ℝ) ^ (-τ) * Q ^ (-((δ : ℝ) * τ)) = c' * ((D : ℝ) * Q ^ δ) ^ (-τ) by
          rw [Real.mul_rpow (Nat.cast_nonneg D) (by positivity), ← Real.rpow_natCast Q δ,
            ← Real.rpow_mul hQ_pos.le]; ring_nf]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
          (mul_le_mul_of_nonneg_left hy_le (Nat.cast_nonneg D)) (neg_nonpos.mpr hτ_nn)) hc'.le
      have h2 : M_A < c' * (D : ℝ) ^ (-τ) * Q ^ (1 - (δ : ℝ) * τ) := by
        linarith [(div_lt_iff₀ (show 0 < c' * (D : ℝ) ^ (-τ) by positivity)).mp hQ_big]
      have hgap : M_A * Q⁻¹ < c' * (D : ℝ) ^ (-τ) * Q ^ (-((δ : ℝ) * τ)) := calc
        M_A * Q⁻¹ < (c' * (D : ℝ) ^ (-τ) * Q ^ (1 - (δ : ℝ) * τ)) * Q⁻¹ :=
            mul_lt_mul_of_pos_right h2 (inv_pos.mpr hQ_pos)
        _ = c' * (D : ℝ) ^ (-τ) * Q ^ (-((δ : ℝ) * τ)) := by
            rw [mul_assoc, ← Real.rpow_neg_one Q, ← Real.rpow_add hQ_pos]; congr 2; ring
      linarith [hbound' t ht_ge1]

end SchmidtAlgebraic

/-! ### Borda-Type Exponential Sum Bound -/

section BordaExponentialSum

private lemma summable_borda_series (d : ℕ) {α₀ : ℝ} (hα₀ : 0 < α₀) :
    Summable fun m : ℕ ↦ ((2 * (m : ℝ) + 3) ^ d) * Real.exp (-α₀ * (m : ℝ) ^ 2) := by
  have hterm : ∀ m : ℕ, 1 ≤ m → ((2 * (m : ℝ) + 3) ^ d) * Real.exp (-α₀ * (m : ℝ) ^ 2) ≤
      ((5 : ℝ) ^ d * ((d + 1).factorial : ℝ) / α₀ ^ (d + 1)) * (1 / (m : ℝ) ^ 2) := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hpoly : (2 * (m : ℝ) + 3) ^ d ≤ (5 : ℝ) ^ d * (m : ℝ) ^ d :=
      (pow_le_pow_left₀ (by positivity) (by linarith) d).trans_eq (mul_pow _ _ _)
    have hexp : Real.exp (-α₀ * (m : ℝ) ^ 2) ≤
        ((d + 1).factorial : ℝ) / (α₀ ^ (d + 1) * (m : ℝ) ^ (2 * d + 2)) := by
      have hpow_le := Real.pow_div_factorial_le_exp (α₀ * (m : ℝ) ^ 2) (by positivity) (d + 1)
      rw [show (α₀ * (m : ℝ) ^ 2) ^ (d + 1) = α₀ ^ (d + 1) * (m : ℝ) ^ (2 * d + 2) by ring]
        at hpow_le
      rw [show -α₀ * (m : ℝ) ^ 2 = -(α₀ * (m : ℝ) ^ 2) by ring, Real.exp_neg, inv_eq_one_div,
        div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
      have hfac : (0 : ℝ) < ((d + 1).factorial : ℝ) := by positivity
      calc α₀ ^ (d + 1) * (m : ℝ) ^ (2 * d + 2) ≤
          (α₀ ^ (d + 1) * (m : ℝ) ^ (2 * d + 2) / ((d + 1).factorial : ℝ)) *
            ((d + 1).factorial : ℝ) := by rw [div_mul_cancel₀ _ hfac.ne']
        _ ≤ ((d + 1).factorial : ℝ) * Real.exp (α₀ * (m : ℝ) ^ 2) :=
            (mul_le_mul_of_nonneg_right hpow_le hfac.le).trans_eq (mul_comm _ _)
    calc ((2 * (m : ℝ) + 3) ^ d) * Real.exp (-α₀ * (m : ℝ) ^ 2)
        ≤ ((5 : ℝ) ^ d * (m : ℝ) ^ d) *
            (((d + 1).factorial : ℝ) / (α₀ ^ (d + 1) * (m : ℝ) ^ (2 * d + 2))) :=
          mul_le_mul hpoly hexp (Real.exp_pos _).le (by positivity)
      _ = ((5 : ℝ) ^ d * ((d + 1).factorial : ℝ) / α₀ ^ (d + 1)) * (1 / (m : ℝ) ^ (d + 2)) := by
          rw [show (m : ℝ) ^ (2 * d + 2) = (m : ℝ) ^ d * (m : ℝ) ^ (d + 2) by
            rw [← pow_add]; congr 1; omega]
          field_simp [hm_pos.ne', hα₀.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left zero_le_one (by positivity)
            (pow_le_pow_right₀ hm1 (by omega))) (by positivity)
  rw [← summable_nat_add_iff 1]
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ hterm (m + 1) (by omega))
    (((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective
      (fun _ _ h ↦ by omega)).mul_left _)

/-- **Borda-type exponential sum bound** for Diophantine vectors $\gamma \in \mathbb{R}^\iota$:
if $\gamma$ satisfies `IsDiophantineVec τ γ` with $\tau > 0$ and $\eta > 0$, then there exists
$C > 0$ (independent of $n$ and $N$) such that for all $n \ge 1$ and $N \in \mathbb{N}$,
$$\sum_{|k| \le N} \exp\bigl(-\eta n \|k \gamma\|_{\mathbb{T},\infty}^2\bigr)
  \le C \bigl(1 + N n^{-1/(2\tau)}\bigr).$$ -/
theorem sum_exp_neg_mul_sq_supNormTorus_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η) {γ : ι → ℝ} (hγ : IsDiophantineVec τ γ) :
    ∃ C > 0, ∀ (n : ℕ), 1 ≤ n → ∀ (N : ℕ),
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, Real.exp (-η * (n : ℝ) * (supNormTorus γ k) ^ 2) ≤
        C * (1 + (N : ℝ) * (n : ℝ) ^ (-(1 / (2 * τ)))) := by
  classical
  obtain ⟨c, hc, hbound⟩ := hγ
  let d : ℕ := Fintype.card ι
  let α₀ : ℝ := η * (c / 2) ^ 2
  have hα₀ : 0 < α₀ := by positivity
  let S_tail : ℝ := ∑' m : ℕ, ((2 * (m : ℝ) + 3) ^ d) * Real.exp (-α₀ * (m : ℝ) ^ 2)
  let C₀ : ℝ := 1 + S_tail
  have hC₀_pos : 0 < C₀ := add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg fun _ ↦ by positivity)
  refine ⟨1 + 8 * C₀, by linarith, fun n hn N ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let K : ℕ := Nat.floor ((n : ℝ) ^ (1 / (2 * τ)))
  have hK_pos : 1 ≤ K := Nat.le_floor (by exact_mod_cast Real.one_le_rpow hn_ge1 (by positivity))
  have hK_real_pos : (0 : ℝ) < K := by exact_mod_cast hK_pos
  have hK_le : (K : ℝ) ≤ (n : ℝ) ^ (1 / (2 * τ)) := Nat.floor_le (by positivity)
  have hK_lt : (n : ℝ) ^ (1 / (2 * τ)) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  let δs : ℝ := (c / 2) * (K : ℝ) ^ (-τ)
  have hδ_pos : 0 < δs := by positivity
  have hnδ_sq : (c / 2) ^ 2 ≤ (n : ℝ) * δs ^ 2 := by
    have hK_neg_ge : (n : ℝ) ^ (-(1 / (2 : ℝ))) ≤ (K : ℝ) ^ (-τ) := by
      have h1 := Real.rpow_le_rpow_of_nonpos hK_real_pos hK_le (neg_nonpos.mpr hτ.le)
      rwa [← Real.rpow_mul hn_pos.le,
        show (1 / (2 * τ)) * -τ = -(1 / (2 : ℝ)) by field_simp [hτ.ne']] at h1
    have hsq : (n : ℝ) ^ (-(1 : ℝ)) ≤ ((K : ℝ) ^ (-τ)) ^ 2 := by
      calc (n : ℝ) ^ (-(1 : ℝ)) = ((n : ℝ) ^ (-(1 / (2 : ℝ)))) ^ 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
        _ ≤ ((K : ℝ) ^ (-τ)) ^ 2 := pow_le_pow_left₀ (by positivity) hK_neg_ge 2
    calc (c / 2) ^ 2 = (c / 2) ^ 2 * ((n : ℝ) * (n : ℝ) ^ (-(1 : ℝ))) := by
          rw [Real.rpow_neg_one, mul_inv_cancel₀ hn_pos.ne', mul_one]
      _ ≤ (c / 2) ^ 2 * ((n : ℝ) * ((K : ℝ) ^ (-τ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hn_pos.le) (by positivity)
      _ = (n : ℝ) * δs ^ 2 := by dsimp only [δs]; ring
  have hdiff_lb : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → k₁ ≤ k₂ → k₂ - k₁ < K →
      2 * δs ≤ supNormTorus γ ((k₁ : ℝ) - (k₂ : ℝ)) := fun k₁ k₂ hne hle hlt ↦ by
    have hdiff_pos : 0 < k₂ - k₁ := by omega
    rw [show supNormTorus γ ((k₁ : ℝ) - (k₂ : ℝ)) = supNormTorus γ ((k₂ - k₁ : ℕ) : ℝ) by
      rw [← supNormTorus_neg_right γ ((k₁ : ℝ) - (k₂ : ℝ)), neg_sub]
      congr 1; exact_mod_cast (Int.ofNat_sub hle).symm]
    have h2 : (K : ℝ) ^ (-τ) ≤ ((k₂ - k₁ : ℕ) : ℝ) ^ (-τ) := Real.rpow_le_rpow_of_nonpos
      (by exact_mod_cast hdiff_pos) (by exact_mod_cast hlt.le) (neg_nonpos.mpr hτ.le)
    exact (mul_le_mul_of_nonneg_left h2 hc.le).trans_eq' (by dsimp only [δs]; ring) |>.trans
      (hbound (k₂ - k₁) hdiff_pos)
  have hblock : ∀ a : ℕ, ∑ k ∈ Finset.Icc (a + 1) (a + K),
      Real.exp (-η * (n : ℝ) * (supNormTorus γ (k : ℝ)) ^ 2) ≤ C₀ := fun a ↦ by
    let B : Finset ℕ := Finset.Icc (a + 1) (a + K)
    let M₀ : ℕ := Nat.floor (1 / (2 * δs)) + 1
    let g : ℕ → ℕ := fun k ↦ Nat.floor (supNormTorus γ (k : ℝ) / δs)
    have hmap_lt : ∀ k ∈ B, g k ∈ Finset.range M₀ := fun k _ ↦ Finset.mem_range.mpr <| by
      have hfl : g k ≤ Nat.floor (1 / (2 * δs)) := Nat.floor_mono <| by
        rw [show (1 : ℝ) / (2 * δs) = (1 / 2) / δs by ring]
        exact div_le_div_of_nonneg_right (supNormTorus_le_half γ (k : ℝ)) hδ_pos.le
      omega
    rw [← Finset.sum_fiberwise_of_maps_to (g := g) hmap_lt]
    have hm0 : ∑ k ∈ B.filter (fun k ↦ g k = 0),
        Real.exp (-η * (n : ℝ) * (supNormTorus γ (k : ℝ)) ^ 2) ≤ 1 := by
      let B₀ := B.filter fun k ↦ g k = 0
      have hsub : B₀.card ≤ 1 := Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ by
        by_contra hne
        have hk₁' := Finset.mem_filter.mp hk₁; have hk₂' := Finset.mem_filter.mp hk₂
        have hk₁_lt : supNormTorus γ (k₁ : ℝ) < δs :=
          (div_lt_one hδ_pos).mp (Nat.floor_eq_zero.mp hk₁'.2)
        have hk₂_lt : supNormTorus γ (k₂ : ℝ) < δs :=
          (div_lt_one hδ_pos).mp (Nat.floor_eq_zero.mp hk₂'.2)
        have htri : supNormTorus γ ((k₁ : ℝ) - (k₂ : ℝ)) < 2 * δs :=
          (supNormTorus_sub_right_le γ k₁ k₂).trans_lt (by linarith)
        have hk₁_mem := Finset.mem_Icc.mp hk₁'.1; have hk₂_mem := Finset.mem_Icc.mp hk₂'.1
        rcases le_or_gt k₁ k₂ with hle | hgt
        · linarith [hdiff_lb k₁ k₂ hne hle (by omega)]
        · have hlb := hdiff_lb k₂ k₁ (Ne.symm hne) hgt.le (by omega)
          rw [← supNormTorus_neg_right γ ((k₂ : ℝ) - (k₁ : ℝ)), neg_sub] at hlb; linarith
      calc ∑ k ∈ B₀, Real.exp (-η * (n : ℝ) * (supNormTorus γ (k : ℝ)) ^ 2)
          ≤ ∑ _k ∈ B₀, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ Real.exp_le_one_iff.mpr <| by
            nlinarith [mul_nonneg hη.le (Nat.cast_nonneg n), sq_nonneg (supNormTorus γ (k : ℝ))]
        _ ≤ 1 := by simpa using hsub
    have hm_ge (m : ℕ) : ∑ k ∈ B.filter (fun k ↦ g k = m),
          Real.exp (-η * (n : ℝ) * (supNormTorus γ (k : ℝ)) ^ 2) ≤
          ((2 * (m : ℝ) + 3) ^ d) * Real.exp (-α₀ * (m : ℝ) ^ 2) := by
      let Bm := B.filter fun k ↦ g k = m
      let R : ℝ := ((m : ℝ) + 1) * δs
      have hmem_bound : ∀ k ∈ Bm, (m : ℝ) * δs ≤ supNormTorus γ (k : ℝ) ∧
          supNormTorus γ (k : ℝ) < R := fun k hk ↦ by
        have hfl := (Finset.mem_filter.mp hk).2; dsimp only [g] at hfl
        have hnn : 0 ≤ supNormTorus γ (k : ℝ) / δs :=
          div_nonneg (supNormTorus_nonneg _ _) hδ_pos.le
        exact ⟨(le_div_iff₀ hδ_pos).mp (hfl ▸ Nat.floor_le hnn),
          (div_lt_iff₀ hδ_pos).mp (hfl ▸ Nat.lt_floor_add_one _)⟩
      have hcard_Bm : Bm.card ≤ (2 * m + 3) ^ d := by
        let u (k : ℕ) (j : ι) : ℝ := (k : ℝ) * γ j - round ((k : ℝ) * γ j)
        have hu_abs (k : ℕ) (hk : k ∈ Bm) (j : ι) : |u k j| < R := by
          rw [show |u k j| = normTorus ((k : ℝ) * γ j) from (normTorus_def _).symm]
          exact (normTorus_mul_le_supNormTorus γ k j).trans_lt (hmem_bound k hk).2
        let φ : Bm → (ι → Fin (2 * m + 3)) := fun ⟨k, hk⟩ j ↦
          ⟨Nat.floor ((u k j + R) / δs), by
            have h1 := abs_lt.mp (hu_abs k hk j)
            have hlt : (u k j + R) / δs < ((2 * m + 2 : ℕ) : ℝ) := by
              rw [div_lt_iff₀ hδ_pos, show ((2 * m + 2 : ℕ) : ℝ) * δs = 2 * R by
                dsimp only [R]; push_cast; ring]; linarith [h1.2]
            have hfl : Nat.floor ((u k j + R) / δs) < 2 * m + 2 := by
              exact_mod_cast (Nat.floor_lt (div_nonneg (by linarith [h1.1]) hδ_pos.le)).mpr hlt
            omega⟩
        have hφ_inj : Function.Injective φ := fun ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ heq ↦ by
          by_contra hne
          have hne_nat : k₁ ≠ k₂ := fun h ↦ hne (Subtype.ext h)
          have hsub_lt : ∀ j : ι, |u k₁ j - u k₂ j| < δs := fun j ↦ by
            have hfl_eq : Nat.floor ((u k₁ j + R) / δs) = Nat.floor ((u k₂ j + R) / δs) :=
              congrArg Fin.val (congrFun heq j)
            have h1 := abs_lt.mp (hu_abs k₁ hk₁ j); have h2 := abs_lt.mp (hu_abs k₂ hk₂ j)
            have hnn1 : 0 ≤ (u k₁ j + R) / δs := div_nonneg (by linarith [h1.1]) hδ_pos.le
            have hnn2 : 0 ≤ (u k₂ j + R) / δs := div_nonneg (by linarith [h2.1]) hδ_pos.le
            have hm1 := Nat.floor_le hnn1; have hM1 := Nat.lt_floor_add_one ((u k₁ j + R) / δs)
            have hm2 := Nat.floor_le hnn2; have hM2 := Nat.lt_floor_add_one ((u k₂ j + R) / δs)
            rw [hfl_eq] at hm1 hM1
            have hdiv : |(u k₁ j - u k₂ j) / δs| < 1 := by
              rw [show (u k₁ j - u k₂ j) / δs = (u k₁ j + R) / δs - (u k₂ j + R) / δs by ring]
              exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
            rw [abs_div, abs_of_pos hδ_pos] at hdiv; exact (div_lt_one hδ_pos).mp hdiv
          have hsup_diff : supNormTorus γ ((k₁ : ℝ) - (k₂ : ℝ)) < δs :=
            supNormTorus_lt_iff.mpr fun j ↦ by
              rw [show ((k₁ : ℝ) - (k₂ : ℝ)) * γ j = (u k₁ j - u k₂ j) +
                  ((round ((k₁ : ℝ) * γ j) - round ((k₂ : ℝ) * γ j) : ℤ) : ℝ) by
                dsimp only [u]; push_cast; ring, normTorus_add_int]
              exact (normTorus_le_abs _).trans_lt (hsub_lt j)
          have hk₁_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1
          have hk₂_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hk₂).1
          rcases le_or_gt k₁ k₂ with hle | hgt
          · linarith [hdiff_lb k₁ k₂ hne_nat hle (by omega)]
          · have hlb := hdiff_lb k₂ k₁ hne_nat.symm hgt.le (by omega)
            rw [← supNormTorus_neg_right γ ((k₂ : ℝ) - (k₁ : ℝ)), neg_sub] at hlb; linarith
        simpa [Fintype.card_coe, Fintype.card_pi, Fintype.card_fin, d] using
          Fintype.card_le_of_injective φ hφ_inj
      calc ∑ k ∈ Bm, Real.exp (-η * (n : ℝ) * (supNormTorus γ (k : ℝ)) ^ 2)
          ≤ ∑ _k ∈ Bm, Real.exp (-α₀ * (m : ℝ) ^ 2) := Finset.sum_le_sum fun k hk ↦ by
            rw [Real.exp_le_exp]
            have hsq := pow_le_pow_left₀ (by positivity) (hmem_bound k hk).1 2
            have hα_le : α₀ * (m : ℝ) ^ 2 ≤ η * (n : ℝ) * (supNormTorus γ (k : ℝ)) ^ 2 := calc
              α₀ * (m : ℝ) ^ 2 = η * ((c / 2) ^ 2 * (m : ℝ) ^ 2) := by dsimp only [α₀]; ring
              _ ≤ η * ((n : ℝ) * δs ^ 2 * (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hnδ_sq (by positivity)) hη.le
              _ = η * (n : ℝ) * ((m : ℝ) * δs) ^ 2 := by ring
              _ ≤ η * (n : ℝ) * (supNormTorus γ (k : ℝ)) ^ 2 :=
                  mul_le_mul_of_nonneg_left hsq (by positivity)
            linarith
        _ = (Bm.card : ℝ) * Real.exp (-α₀ * (m : ℝ) ^ 2) := by simp
        _ ≤ ((2 * (m : ℝ) + 3) ^ d) * Real.exp (-α₀ * (m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_Bm) (Real.exp_pos _).le
    rw [(Finset.insert_erase (Finset.mem_range.mpr (Nat.succ_pos _))).symm,
      Finset.sum_insert (Finset.notMem_erase 0 _)]
    have htail : ∑ m ∈ (Finset.range M₀).erase 0, ∑ k ∈ B.filter (fun k ↦ g k = m),
          Real.exp (-η * (n : ℝ) * (supNormTorus γ (k : ℝ)) ^ 2) ≤ S_tail := calc
      _ ≤ ∑ m ∈ (Finset.range M₀).erase 0,
            ((2 * (m : ℝ) + 3) ^ d) * Real.exp (-α₀ * (m : ℝ) ^ 2) :=
          Finset.sum_le_sum fun m _ ↦ hm_ge m
      _ ≤ ∑ m ∈ Finset.range M₀, ((2 * (m : ℝ) + 3) ^ d) * Real.exp (-α₀ * (m : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 _)
            (fun _ _ _ ↦ by positivity)
      _ ≤ S_tail := (summable_borda_series d hα₀).sum_le_tsum _ (fun _ _ ↦ by positivity)
    exact add_le_add hm0 htail
  have hIcc_pos : ∑ k ∈ Finset.Icc 1 N, Real.exp (-η * (n : ℝ) * (supNormTorus γ k) ^ 2) ≤
        ((N / K + 1 : ℕ) : ℝ) * C₀ := by
    let cover : Finset ℕ := (Finset.range (N / K + 1)).biUnion fun b ↦
      Finset.Icc (b * K + 1) (b * K + K)
    have hsub : Finset.Icc 1 N ⊆ cover := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk; rw [Finset.mem_biUnion]
      let b : ℕ := (k - 1) / K
      refine ⟨b, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))),
        Finset.mem_Icc.mpr ?_⟩
      have hb_eq : b * K + (k - 1) % K = k - 1 := by
        dsimp only [b]; linarith [Nat.div_add_mod (k - 1) K]
      have hmod := Nat.mod_lt (k - 1) hK_pos; omega
    have hdisj : (Finset.range (N / K + 1) : Set ℕ).PairwiseDisjoint fun b ↦
        Finset.Icc (b * K + 1) (b * K + K) := fun b₁ _ b₂ _ hne ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro k hk1 hk2; rw [Finset.mem_Icc] at hk1 hk2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle := Nat.mul_le_mul_right K (show b₁ + 1 ≤ b₂ by omega); nlinarith
      · have hle := Nat.mul_le_mul_right K (show b₂ + 1 ≤ b₁ by omega); nlinarith
    calc ∑ k ∈ Finset.Icc 1 N, Real.exp (-η * (n : ℝ) * (supNormTorus γ k) ^ 2)
        ≤ ∑ k ∈ cover, Real.exp (-η * (n : ℝ) * (supNormTorus γ k) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ (Real.exp_pos _).le)
      _ = ∑ b ∈ Finset.range (N / K + 1), ∑ k ∈ Finset.Icc (b * K + 1) (b * K + K),
            Real.exp (-η * (n : ℝ) * (supNormTorus γ k) ^ 2) := Finset.sum_biUnion hdisj
      _ ≤ ∑ _b ∈ Finset.range (N / K + 1), C₀ := Finset.sum_le_sum fun b _ ↦ hblock (b * K)
      _ = ((N / K + 1 : ℕ) : ℝ) * C₀ := by simp
  have hblocks_le : ((N / K + 1 : ℕ) : ℝ) ≤
      4 * (1 + (N : ℝ) * (n : ℝ) ^ (-(1 / (2 * τ)))) := by
    by_cases hNK : N < K
    · rw [Nat.div_eq_of_lt hNK, zero_add, Nat.cast_one]
      have hnn : 0 ≤ (N : ℝ) * (n : ℝ) ^ (-(1 / (2 * τ))) := by positivity
      linarith
    · push Not at hNK
      have hdiv_le : ((N / K : ℕ) : ℝ) ≤ (N : ℝ) / (K : ℝ) :=
        (le_div_iff₀ hK_real_pos).mpr (by exact_mod_cast Nat.div_mul_le_self N K)
      have h1_le_div : (1 : ℝ) ≤ (N : ℝ) / (K : ℝ) :=
        (le_div_iff₀ hK_real_pos).mpr (by rw [one_mul]; exact_mod_cast hNK)
      have hK_inv : (K : ℝ)⁻¹ ≤ 2 * (n : ℝ) ^ (-(1 / (2 * τ))) := by
        have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK_pos
        have hinv := inv_anti₀ (by positivity)
          (show (n : ℝ) ^ (1 / (2 * τ)) ≤ 2 * (K : ℝ) by linarith)
        rw [← Real.rpow_neg hn_pos.le] at hinv
        calc (K : ℝ)⁻¹ = 2 * (2 * (K : ℝ))⁻¹ := by field_simp [hK_real_pos.ne']
          _ ≤ 2 * (n : ℝ) ^ (-(1 / (2 * τ))) := mul_le_mul_of_nonneg_left hinv zero_le_two
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hK_inv (Nat.cast_nonneg N)) zero_le_two
      calc ((N / K + 1 : ℕ) : ℝ) = (N / K : ℕ) + 1 := by push_cast; rfl
        _ ≤ (N : ℝ) / (K : ℝ) + (N : ℝ) / (K : ℝ) := add_le_add hdiv_le h1_le_div
        _ = 2 * ((N : ℝ) * (K : ℝ)⁻¹) := by ring
        _ ≤ 4 * (1 + (N : ℝ) * (n : ℝ) ^ (-(1 / (2 * τ)))) := by linarith
  have hIcc_split : ∀ M : ℕ, ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        Real.exp (-η * (n : ℝ) * (supNormTorus γ k) ^ 2) =
        1 + 2 * ∑ k ∈ Finset.Icc 1 M, Real.exp (-η * (n : ℝ) * (supNormTorus γ k) ^ 2) := by
    intro M; induction M with
    | zero => simp
    | succ M ih =>
      have h1 : Finset.Icc (-((M + 1 : ℕ) : ℤ)) (M + 1 : ℕ) = insert (-((M + 1 : ℕ) : ℤ))
          (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) M)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        h2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
      simp only [Int.cast_neg, supNormTorus_neg_right, Int.cast_natCast]; ring
  have h1_le : (1 : ℝ) ≤ 1 + (N : ℝ) * (n : ℝ) ^ (-(1 / (2 * τ))) :=
    le_add_of_nonneg_right (by positivity)
  have hstep2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hblocks_le hC₀_pos.le)
    zero_le_two
  rw [hIcc_split N]; linarith

end BordaExponentialSum

/-! ### Base-Case and Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete evaluation witness: `normTorus (1 / 2) = 1 / 2`. -/
theorem normTorus_half : normTorus (1 / 2) = 1 / 2 := by
  refine le_antisymm (normTorus_le_half _) ?_; rw [normTorus_def]
  rcases le_or_gt (round (1 / 2 : ℝ)) 0 with hr | hr
  · have : (round (1 / 2 : ℝ) : ℝ) ≤ 0 := by exact_mod_cast hr
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (1 : ℝ) ≤ round (1 / 2 : ℝ) := by exact_mod_cast hr
    rw [abs_of_nonpos (by linarith)]; linarith

/-- Concrete evaluation witness: `normTorus (3 / 4) = 1 / 4`. -/
theorem normTorus_three_fourths : normTorus (3 / 4) = 1 / 4 := by
  refine le_antisymm ((normTorus_le_abs_sub_int (3 / 4) 1).trans_eq (by norm_num)) ?_
  rw [normTorus_def]; rcases le_or_gt (round (3 / 4 : ℝ)) 0 with hr | hr
  · have : (round (3 / 4 : ℝ) : ℝ) ≤ 0 := by exact_mod_cast hr
    rw [abs_of_nonneg (by linarith)]; linarith
  · rcases (by omega : round (3 / 4 : ℝ) = 1 ∨ 2 ≤ round (3 / 4 : ℝ)) with hr1 | hr2
    · rw [hr1]; norm_num
    · have : (2 : ℝ) ≤ round (3 / 4 : ℝ) := by exact_mod_cast hr2
      rw [abs_of_nonpos (by linarith)]; linarith

/-- Rational vectors fail `IsDiophantineVec` for every exponent $\tau$. -/
theorem not_isDiophantineVec_of_forall_rat {ι : Type*} [Fintype ι] [Nonempty ι]
    {α : ι → ℝ} (hα : ∀ j, ∃ r : ℚ, (r : ℝ) = α j) (τ : ℝ) : ¬ IsDiophantineVec τ α := by
  obtain ⟨D, hD_pos, hzero⟩ := supNormTorus_eq_zero_of_forall_rat hα; intro ⟨c, hc, hbound⟩
  have : 0 < c * (D : ℝ) ^ (-τ) := mul_pos hc (Real.rpow_pos_of_pos (by exact_mod_cast hD_pos) _)
  linarith [hbound D hD_pos]

/-- Concrete non-Diophantine rational vector witness. -/
theorem not_isDiophantineVec_const_half : ¬ IsDiophantineVec 1 (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
  not_isDiophantineVec_of_forall_rat (fun _ ↦ ⟨1 / 2, by norm_num⟩) 1

/-- Concrete Diophantine witness: $\sqrt{2}$ satisfies `IsDiophantineVec 1 ![√2]`. -/
theorem isDiophantineVec_one_sqrt_two : IsDiophantineVec 1 ![√2] := by
  obtain ⟨c, hc, hbad⟩ := TauCeti.badlyApproximable_iff.mp TauCeti.badlyApproximable_sqrt_two
  refine ⟨c, hc, fun k hk ↦ ?_⟩
  have h1 : c / (k : ℝ) ≤ normTorus ((k : ℝ) * √2) := by
    rw [normTorus_def, div_le_iff₀ (by exact_mod_cast hk), mul_comm]; exact hbad k hk
  rw [show c * (k : ℝ) ^ (-(1 : ℝ)) = c / (k : ℝ) by rw [Real.rpow_neg_one, div_eq_mul_inv]]
  exact h1.trans (by simpa using normTorus_mul_le_supNormTorus ![√2] k 0)

/-- Concrete real-frequency Diophantine witness: $(1, \sqrt{2})$ satisfies
`IsRealFreqDiophantineVec 1 ![1, √2]`. -/
theorem isRealFreqDiophantineVec_one_sqrt_two : IsRealFreqDiophantineVec 1 ![1, √2] := by
  convert (isDiophantineVec_iff_realFreq_cons_one 1 ![√2]).mp isDiophantineVec_one_sqrt_two using 2
  ext i; fin_cases i <;> rfl

/-- Concrete Hausdorff dimension witness on $\mathbb{R}^2$:
$\dim_H \{ \alpha \in \mathbb{R}^2 \mid \neg \mathrm{IsDiophantineVec}\; 2\; \alpha \} = 1$. -/
theorem dimH_not_isDiophantineVec_fin_two_two : dimH {α : Fin 2 → ℝ | ¬ IsDiophantineVec 2 α} = 1 :=
  by rw [dimH_not_isDiophantineVec_eq (by norm_num)]; norm_num

end Witnesses

end DiophantineApproximation
