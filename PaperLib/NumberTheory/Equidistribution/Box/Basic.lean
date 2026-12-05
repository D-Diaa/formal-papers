module

public import PaperLib.NumberTheory.Equidistribution.WeylCriterion

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Multivariate Box Equidistribution, Observables, and Moments

This module develops equidistribution, well-distribution, and joint equidistribution modulo one
over symmetric lattice boxes $[-N, N]^j \subset \mathbb{Z}^j$, permanence properties, continuous
observables via Fourier approximation on `UnitAddCircle`, and fractional-part moments on $[0, 1]$.

## Main declarations

- `Real.symmBox`, `Real.mem_symmBox_iff`, `Real.card_symmBox`, `Real.boxAvg`,
  `Real.norm_boxAvg_le`: symmetric integer boxes $[-N, N]^j$ and normalized box averages.
- `Real.IsEquidistributedModOneBox`, `Real.IsWellDistributedModOneBox`,
  `Real.IsJointlyEquidributedModOneBox`, `Real.IsWellDistributedModOneBox.shift`,
  `Real.IsEquidistributedModOneBox.add_const`, `Real.IsJointlyEquidistributedModOneBox.marginal`:
  box equidistribution, uniform well-distribution, joint equidistribution, and permanence lemmas.
- `Real.tendsto_boxAvg_periodic_of_isEquidistributedModOneBox`,
  `Real.tendsto_boxAvg_continuous_of_isEquidistributedModOneBox`,
  `Real.tendsto_boxAvg_first_moment_eq_half`, `Real.tendsto_boxAvg_second_moment_eq_third`,
  `Real.tendsto_boxAvg_mul_periodic_of_isJointlyEquidistributedModOneBox`,
  `Real.tendsto_boxAvg_mul_continuous_of_isJointlyEquidistributedModOneBox`,
  `Real.tendsto_boxAvg_mixed_moment_eq_quarter`: continuous observables and fractional-part moments
  on $[0, 1]$.
-/

public section

namespace Real

/-! ### Symmetric boxes and normalized box averages -/

/-- The symmetric integer box $[-N, N]^j \subset \mathbb{Z}^j$. -/
@[expose]
def symmBox (j N : ℕ) : Finset (Fin j → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Definitional equality for `Real.symmBox`. -/
theorem symmBox_def (j N : ℕ) :
    symmBox j N = Fintype.piFinset fun _ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
  rfl

/-- Membership characterization for `Real.symmBox`. -/
@[simp, grind =]
theorem mem_symmBox_iff {j N : ℕ} {n : Fin j → ℤ} :
    n ∈ symmBox j N ↔ ∀ i : Fin j, -(N : ℤ) ≤ n i ∧ n i ≤ (N : ℤ) := by
  simp [symmBox]

/-- Cardinality of the symmetric box $[-N, N]^j$. -/
@[simp, grind =]
theorem card_symmBox (j N : ℕ) : (symmBox j N).card = (2 * N + 1) ^ j := by
  rw [symmBox_def, Fintype.card_piFinset]
  have hcard : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by rw [Int.card_Icc]; omega
  simp [hcard]

/-- The origin belongs to `Real.symmBox j N`. -/
theorem zero_mem_symmBox (j N : ℕ) : (0 : Fin j → ℤ) ∈ symmBox j N := by simp

/-- The symmetric box `Real.symmBox j N` is nonempty for all $j, N \in \mathbb{N}$. -/
theorem symmBox_nonempty (j N : ℕ) : (symmBox j N).Nonempty := ⟨0, zero_mem_symmBox j N⟩

/-- Sign negation preserves membership in `Real.symmBox j N`. -/
theorem neg_mem_symmBox_iff {j N : ℕ} {n : Fin j → ℤ} :
    -n ∈ symmBox j N ↔ n ∈ symmBox j N := by
  simp only [mem_symmBox_iff, Pi.neg_apply]
  exact ⟨fun h i ↦ ⟨by linarith [(h i).2], by linarith [(h i).1]⟩,
    fun h i ↦ ⟨by linarith [(h i).2], by linarith [(h i).1]⟩⟩

/-- Normalized average over the symmetric box $[-N, N]^j$. -/
@[expose]
noncomputable def boxAvg {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (j N : ℕ) (f : (Fin j → ℤ) → E) : E :=
  (((2 * N + 1 : ℕ) : ℝ) ^ j)⁻¹ • ∑ n ∈ symmBox j N, f n

/-- Definitional equality for `Real.boxAvg`. -/
theorem boxAvg_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (j N : ℕ) (f : (Fin j → ℤ) → E) :
    boxAvg j N f = (((2 * N + 1 : ℕ) : ℝ) ^ j)⁻¹ • ∑ n ∈ symmBox j N, f n := rfl

/-- Box average of the zero function. -/
@[simp, grind =] theorem boxAvg_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] (j N : ℕ) :
    boxAvg j N (fun _ ↦ (0 : E)) = 0 := by simp [boxAvg_def]

/-- Box average of a constant function equals that constant. -/
@[simp] theorem boxAvg_const {E : Type*} [AddCommMonoid E] [Module ℝ E] (j N : ℕ) (c : E) :
    boxAvg j N (fun _ ↦ c) = c := by
  have hne : ((2 * (N : ℝ) + 1) ^ j) ≠ 0 := by positivity
  rw [boxAvg_def, Finset.sum_const, card_symmBox, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  push_cast; rw [inv_mul_cancel₀ hne, one_smul]

/-- Additivity of `Real.boxAvg`. -/
@[simp] theorem boxAvg_add {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (j N : ℕ) (f g : (Fin j → ℤ) → E) :
    boxAvg j N (fun n ↦ f n + g n) = boxAvg j N f + boxAvg j N g := by
  simp only [boxAvg_def, Finset.sum_add_distrib, smul_add]

/-- Subtracting functions commutes with `Real.boxAvg`. -/
@[simp] theorem boxAvg_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (j N : ℕ) (f g : (Fin j → ℤ) → E) :
    boxAvg j N (fun n ↦ f n - g n) = boxAvg j N f - boxAvg j N g := by
  simp only [boxAvg_def, Finset.sum_sub_distrib, smul_sub]

/-- Negation commutes with `Real.boxAvg`. -/
@[simp] theorem boxAvg_neg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (j N : ℕ) (f : (Fin j → ℤ) → E) : boxAvg j N (fun n ↦ -f n) = -boxAvg j N f := by
  simp only [boxAvg_def, Finset.sum_neg_distrib, smul_neg]

/-- Real scalar multiplication commutes with `Real.boxAvg`. -/
@[simp] theorem boxAvg_smul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (j N : ℕ) (c : ℝ) (f : (Fin j → ℤ) → E) :
    boxAvg j N (fun n ↦ c • f n) = c • boxAvg j N f := by
  rw [boxAvg_def, boxAvg_def, ← Finset.smul_sum, smul_comm]

/-- Left multiplication by an element of an $\mathbb{R}$-algebra commutes with `Real.boxAvg`. -/
theorem boxAvg_mul_left {E : Type*} [Semiring E] [Algebra ℝ E]
    (j N : ℕ) (c : E) (f : (Fin j → ℤ) → E) :
    boxAvg j N (fun n ↦ c * f n) = c * boxAvg j N f := by
  rw [boxAvg_def, boxAvg_def, ← Finset.mul_sum, mul_smul_comm]

/-- Congruence of `Real.boxAvg` on `Real.symmBox j N`. -/
theorem boxAvg_congr {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {j N : ℕ} {f g : (Fin j → ℤ) → E} (h : ∀ n ∈ symmBox j N, f n = g n) :
    boxAvg j N f = boxAvg j N g := by rw [boxAvg_def, boxAvg_def, Finset.sum_congr rfl h]

/-- Monotonicity of real-valued `Real.boxAvg` on `Real.symmBox j N`. -/
theorem boxAvg_mono {j N : ℕ} {f g : (Fin j → ℤ) → ℝ}
    (h : ∀ n ∈ symmBox j N, f n ≤ g n) : boxAvg j N f ≤ boxAvg j N g := by
  rw [boxAvg_def, boxAvg_def, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)

/-- Nonnegativity of real-valued `Real.boxAvg` on `Real.symmBox j N`. -/
theorem boxAvg_nonneg {j N : ℕ} {f : (Fin j → ℤ) → ℝ}
    (h : ∀ n ∈ symmBox j N, 0 ≤ f n) : 0 ≤ boxAvg j N f := by
  simpa only [boxAvg_zero] using boxAvg_mono h

/-- Coercion from $\mathbb{R}$ to $\mathbb{C}$ commutes with `Real.boxAvg`. -/
theorem boxAvg_ofReal (j N : ℕ) (f : (Fin j → ℤ) → ℝ) :
    boxAvg j N (fun n ↦ (f n : ℂ)) = ((boxAvg j N f : ℝ) : ℂ) := by
  simp only [boxAvg_def, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_sum]

/-- Norm bound for `Real.boxAvg` on a normed space over $\mathbb{R}$. -/
theorem norm_boxAvg_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j N : ℕ} {f : (Fin j → ℤ) → E} {B : ℝ}
    (hf : ∀ n ∈ symmBox j N, ‖f n‖ ≤ B) : ‖boxAvg j N f‖ ≤ B := by
  have hpos : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) ^ j := by positivity
  rw [boxAvg_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_le_iff₀ hpos]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hf).trans_eq (by simp [card_symmBox, mul_comm]))

/-- Absolute-value bound for real-valued `Real.boxAvg`. -/
theorem abs_boxAvg_le {j N : ℕ} {f : (Fin j → ℤ) → ℝ} {B : ℝ}
    (hf : ∀ n ∈ symmBox j N, |f n| ≤ B) : |boxAvg j N f| ≤ B := norm_boxAvg_le (E := ℝ) hf

/-- Box averages of `CircleMethod.stdExp` always have norm at most $1$. -/
theorem norm_boxAvg_stdExp_le_one (j N : ℕ) (f : (Fin j → ℤ) → ℝ) :
    ‖boxAvg j N (fun n ↦ CircleMethod.stdExp (f n))‖ ≤ 1 :=
  norm_boxAvg_le fun n _ ↦ (CircleMethod.norm_stdExp (f n)).le

/-! ### Box equidistribution, well-distribution, and joint equidistribution predicates -/

/-- A function $s : \mathbb{Z}^j \to \mathbb{R}$ is equidistributed modulo $1$ over symmetric
boxes $[-N, N]^j$ if all nontrivial Weyl exponential box averages tend to $0$ as $N \to \infty$. -/
@[expose]
def IsEquidistributedModOneBox {j : ℕ} (s : (Fin j → ℤ) → ℝ) : Prop :=
  ∀ h : ℤ, h ≠ 0 → Filter.Tendsto
    (fun N : ℕ ↦ boxAvg j N (fun n ↦ CircleMethod.stdExp ((h : ℝ) * s n))) Filter.atTop (nhds 0)

/-- Definitional equality for `Real.IsEquidistributedModOneBox`. -/
theorem isEquidistributedModOneBox_def {j : ℕ} (s : (Fin j → ℤ) → ℝ) :
    IsEquidistributedModOneBox s = (∀ h : ℤ, h ≠ 0 → Filter.Tendsto
      (fun N : ℕ ↦ boxAvg j N (fun n ↦ CircleMethod.stdExp ((h : ℝ) * s n)))
      Filter.atTop (nhds 0)) := rfl

/-- Unfolding equivalence for `Real.IsEquidistributedModOneBox`. -/
theorem isEquidistributedModOneBox_iff {j : ℕ} (s : (Fin j → ℤ) → ℝ) :
    IsEquidistributedModOneBox s ↔ ∀ h : ℤ, h ≠ 0 → Filter.Tendsto
      (fun N : ℕ ↦ boxAvg j N (fun n ↦ CircleMethod.stdExp ((h : ℝ) * s n)))
      Filter.atTop (nhds 0) := Iff.rfl

/-- A function $s : \mathbb{Z}^j \to \mathbb{R}$ is well-distributed modulo $1$ over symmetric
boxes $[-N, N]^j$ if its nontrivial Weyl exponential box averages tend to $0$ uniformly over all
lattice offsets $\mathbf{m} \in \mathbb{Z}^j$. -/
@[expose]
def IsWellDistributedModOneBox {j : ℕ} (s : (Fin j → ℤ) → ℝ) : Prop :=
  ∀ h : ℤ, h ≠ 0 → Filter.Tendsto (fun N : ℕ ↦ ⨆ offset : Fin j → ℤ,
    ‖boxAvg j N (fun n ↦ CircleMethod.stdExp ((h : ℝ) * s (offset + n)))‖) Filter.atTop (nhds 0)

/-- Definitional equality for `Real.IsWellDistributedModOneBox`. -/
theorem isWellDistributedModOneBox_def {j : ℕ} (s : (Fin j → ℤ) → ℝ) :
    IsWellDistributedModOneBox s = (∀ h : ℤ, h ≠ 0 → Filter.Tendsto
      (fun N : ℕ ↦ ⨆ offset : Fin j → ℤ,
        ‖boxAvg j N (fun n ↦ CircleMethod.stdExp ((h : ℝ) * s (offset + n)))‖)
      Filter.atTop (nhds 0)) := rfl

/-- Unfolding equivalence for `Real.IsWellDistributedModOneBox`. -/
theorem isWellDistributedModOneBox_iff {j : ℕ} (s : (Fin j → ℤ) → ℝ) :
    IsWellDistributedModOneBox s ↔ ∀ h : ℤ, h ≠ 0 → Filter.Tendsto
      (fun N : ℕ ↦ ⨆ offset : Fin j → ℤ,
        ‖boxAvg j N (fun n ↦ CircleMethod.stdExp ((h : ℝ) * s (offset + n)))‖)
      Filter.atTop (nhds 0) := Iff.rfl

/-- A vector-valued map $s : \mathbb{Z}^j \to \mathbb{R}^m$ is jointly equidistributed modulo $1$
over symmetric boxes $[-N, N]^j$ if all nontrivial integer linear combinations satisfy Weyl's box
exponential-sum limit. -/
@[expose]
def IsJointlyEquidistributedModOneBox {j m : ℕ} (s : (Fin j → ℤ) → Fin m → ℝ) : Prop :=
  ∀ h : Fin m → ℤ, h ≠ 0 → Filter.Tendsto
    (fun N : ℕ ↦ boxAvg j N (fun n ↦ CircleMethod.stdExp (∑ a : Fin m, (h a : ℝ) * s n a)))
    Filter.atTop (nhds 0)

/-- Definitional equality for `Real.IsJointlyEquidistributedModOneBox`. -/
theorem isJointlyEquidistributedModOneBox_def {j m : ℕ} (s : (Fin j → ℤ) → Fin m → ℝ) :
    IsJointlyEquidistributedModOneBox s = (∀ h : Fin m → ℤ, h ≠ 0 → Filter.Tendsto
      (fun N : ℕ ↦ boxAvg j N (fun n ↦ CircleMethod.stdExp (∑ a : Fin m, (h a : ℝ) * s n a)))
      Filter.atTop (nhds 0)) := rfl

/-- Unfolding equivalence for `Real.IsJointlyEquidistributedModOneBox`. -/
theorem isJointlyEquidistributedModOneBox_iff {j m : ℕ}
    (s : (Fin j → ℤ) → Fin m → ℝ) :
    IsJointlyEquidistributedModOneBox s ↔ ∀ h : Fin m → ℤ, h ≠ 0 → Filter.Tendsto
      (fun N : ℕ ↦ boxAvg j N (fun n ↦ CircleMethod.stdExp (∑ a : Fin m, (h a : ℝ) * s n a)))
      Filter.atTop (nhds 0) := Iff.rfl

/-- Boundedness guard for the offset supremum of shifted exponential box averages. -/
theorem bddAbove_range_norm_boxAvg_stdExp {j : ℕ} (s : (Fin j → ℤ) → ℝ) (h : ℝ) (N : ℕ) :
    BddAbove (Set.range fun offset : Fin j → ℤ ↦
      ‖boxAvg j N (fun n ↦ CircleMethod.stdExp (h * s (offset + n)))‖) :=
  ⟨1, by rintro _ ⟨offset, rfl⟩; exact norm_boxAvg_stdExp_le_one j N _⟩

/-- Every shifted exponential box average is bounded by the offset supremum. -/
theorem norm_boxAvg_stdExp_le_iSup {j : ℕ} (s : (Fin j → ℤ) → ℝ) (h : ℝ) (N : ℕ)
    (offset : Fin j → ℤ) :
    ‖boxAvg j N (fun n ↦ CircleMethod.stdExp (h * s (offset + n)))‖ ≤
      ⨆ k : Fin j → ℤ, ‖boxAvg j N (fun n ↦ CircleMethod.stdExp (h * s (k + n)))‖ :=
  le_ciSup (bddAbove_range_norm_boxAvg_stdExp s h N) offset

/-- Nonnegativity guard for the offset supremum of shifted exponential box averages. -/
theorem iSup_norm_boxAvg_stdExp_nonneg {j : ℕ} (s : (Fin j → ℤ) → ℝ) (h : ℝ) (N : ℕ) :
    0 ≤ ⨆ offset : Fin j → ℤ, ‖boxAvg j N (fun n ↦ CircleMethod.stdExp (h * s (offset + n)))‖ :=
  (norm_nonneg _).trans (norm_boxAvg_stdExp_le_iSup s h N 0)

/-- Uniform upper bound $1$ for the offset supremum of shifted exponential box averages. -/
theorem iSup_norm_boxAvg_stdExp_le_one {j : ℕ} (s : (Fin j → ℤ) → ℝ) (h : ℝ) (N : ℕ) :
    (⨆ offset : Fin j → ℤ,
      ‖boxAvg j N (fun n ↦ CircleMethod.stdExp (h * s (offset + n)))‖) ≤ 1 :=
  ciSup_le fun _ ↦ norm_boxAvg_stdExp_le_one j N _

private lemma norm_boxAvg_stdExp_neg_freq {j : ℕ} (f : (Fin j → ℤ) → ℝ) (h : ℝ) (N : ℕ) :
    ‖boxAvg j N (fun n ↦ CircleMethod.stdExp ((-h) * f n))‖ =
      ‖boxAvg j N (fun n ↦ CircleMethod.stdExp (h * f n))‖ := by
  rw [← norm_star]; congr 1
  simp only [boxAvg_def, Complex.real_smul, star_mul, star_sum, CircleMethod.star_stdExp,
    Complex.star_def, Complex.conj_ofReal]
  rw [mul_comm]; exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by simp)

/-- Positive-frequency characterization of `Real.IsEquidistributedModOneBox`. -/
theorem isEquidistributedModOneBox_iff_nat {j : ℕ} (s : (Fin j → ℤ) → ℝ) :
    IsEquidistributedModOneBox s ↔ ∀ h : ℕ, 1 ≤ h → Filter.Tendsto
      (fun N : ℕ ↦ boxAvg j N (fun n ↦ CircleMethod.stdExp ((h : ℝ) * s n)))
      Filter.atTop (nhds 0) := by
  refine ⟨fun hs h hh ↦ hs (h : ℤ) (by omega), fun hs h hh ↦ ?_⟩
  rcases le_or_gt 0 h with h0 | h0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0; exact hs k (by omega)
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr h0.le)
    have hcast : (h : ℝ) = -(k : ℝ) := by rw [show h = -(k : ℤ) by omega]; simp
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hcast, norm_boxAvg_stdExp_neg_freq, ← tendsto_zero_iff_norm_tendsto_zero]
    exact hs k (by omega)

/-- Positive-frequency characterization of `Real.IsWellDistributedModOneBox`. -/
theorem isWellDistributedModOneBox_iff_nat {j : ℕ} (s : (Fin j → ℤ) → ℝ) :
    IsWellDistributedModOneBox s ↔ ∀ h : ℕ, 1 ≤ h → Filter.Tendsto
      (fun N : ℕ ↦ ⨆ offset : Fin j → ℤ,
        ‖boxAvg j N (fun n ↦ CircleMethod.stdExp ((h : ℝ) * s (offset + n)))‖)
      Filter.atTop (nhds 0) := by
  refine ⟨fun hs h hh ↦ hs (h : ℤ) (by omega), fun hs h hh ↦ ?_⟩
  rcases le_or_gt 0 h with h0 | h0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0; exact hs k (by omega)
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr h0.le)
    have hcast : (h : ℝ) = -(k : ℝ) := by rw [show h = -(k : ℤ) by omega]; simp
    simp_rw [hcast, norm_boxAvg_stdExp_neg_freq]; exact hs k (by omega)

/-- Every map well-distributed modulo $1$ over symmetric boxes is equidistributed modulo $1$ over
symmetric boxes. -/
theorem IsWellDistributedModOneBox.isEquidistributedModOneBox {j : ℕ} {s : (Fin j → ℤ) → ℝ}
    (hs : IsWellDistributedModOneBox s) : IsEquidistributedModOneBox s := fun h hh ↦ by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hs h hh)
    (fun _ ↦ norm_nonneg _) fun N ↦ ?_
  simpa only [zero_add] using norm_boxAvg_stdExp_le_iSup s (h : ℝ) N 0

/-- Lattice translation preserves `Real.IsWellDistributedModOneBox`. -/
theorem IsWellDistributedModOneBox.shift {j : ℕ} {s : (Fin j → ℤ) → ℝ}
    (hs : IsWellDistributedModOneBox s) (offset₀ : Fin j → ℤ) :
    IsWellDistributedModOneBox (fun n ↦ s (offset₀ + n)) := fun h hh ↦
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hs h hh)
    (fun N ↦ iSup_norm_boxAvg_stdExp_nonneg (fun n ↦ s (offset₀ + n)) (h : ℝ) N) fun N ↦
    ciSup_le fun offset ↦ by
      simpa only [add_assoc] using norm_boxAvg_stdExp_le_iSup s (h : ℝ) N (offset₀ + offset)

/-- Lattice-translation invariance of `Real.IsWellDistributedModOneBox`. -/
theorem isWellDistributedModOneBox_shift_iff {j : ℕ} (s : (Fin j → ℤ) → ℝ)
    (offset₀ : Fin j → ℤ) :
    IsWellDistributedModOneBox (fun n ↦ s (offset₀ + n)) ↔ IsWellDistributedModOneBox s :=
  ⟨fun h ↦ by simpa only [← add_assoc, add_neg_cancel, zero_add] using h.shift (-offset₀),
    fun h ↦ h.shift offset₀⟩

/-- Every lattice translate of a box well-distributed map is box equidistributed. -/
theorem IsWellDistributedModOneBox.isEquidistributedModOneBox_shift {j : ℕ}
    {s : (Fin j → ℤ) → ℝ} (hs : IsWellDistributedModOneBox s) (offset₀ : Fin j → ℤ) :
    IsEquidistributedModOneBox (fun n ↦ s (offset₀ + n)) :=
  (hs.shift offset₀).isEquidistributedModOneBox

private lemma norm_boxAvg_stdExp_add_const {j : ℕ} (f : (Fin j → ℤ) → ℝ) (h c : ℝ) (N : ℕ) :
    ‖boxAvg j N (fun n ↦ CircleMethod.stdExp (h * (f n + c)))‖ =
      ‖boxAvg j N (fun n ↦ CircleMethod.stdExp (h * f n))‖ := by
  have heq : boxAvg j N (fun n ↦ CircleMethod.stdExp (h * (f n + c))) =
      CircleMethod.stdExp (h * c) * boxAvg j N (fun n ↦ CircleMethod.stdExp (h * f n)) := by
    rw [← boxAvg_mul_left]; refine boxAvg_congr fun n _ ↦ ?_
    rw [mul_add, add_comm (h * f n) (h * c), CircleMethod.stdExp_add]
  rw [heq, norm_mul, CircleMethod.norm_stdExp, one_mul]

/-- Adding a real constant preserves `Real.IsEquidistributedModOneBox`. -/
theorem IsEquidistributedModOneBox.add_const {j : ℕ} {s : (Fin j → ℤ) → ℝ}
    (hs : IsEquidistributedModOneBox s) (c : ℝ) : IsEquidistributedModOneBox (fun n ↦ s n + c) := by
  intro h hh; rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_boxAvg_stdExp_add_const, ← tendsto_zero_iff_norm_tendsto_zero]; exact hs h hh

/-- Invariance of `Real.IsEquidistributedModOneBox` under adding a real constant. -/
theorem isEquidistributedModOneBox_add_const_iff {j : ℕ} (s : (Fin j → ℤ) → ℝ) (c : ℝ) :
    IsEquidistributedModOneBox (fun n ↦ s n + c) ↔ IsEquidistributedModOneBox s :=
  ⟨fun h ↦ by simpa only [add_neg_cancel_right] using h.add_const (-c), fun h ↦ h.add_const c⟩

/-- Adding a real constant preserves `Real.IsWellDistributedModOneBox`. -/
theorem IsWellDistributedModOneBox.add_const {j : ℕ} {s : (Fin j → ℤ) → ℝ}
    (hs : IsWellDistributedModOneBox s) (c : ℝ) : IsWellDistributedModOneBox (fun n ↦ s n + c) := by
  intro h hh; simp_rw [norm_boxAvg_stdExp_add_const]; exact hs h hh

/-- Invariance of `Real.IsWellDistributedModOneBox` under adding a real constant. -/
theorem isWellDistributedModOneBox_add_const_iff {j : ℕ} (s : (Fin j → ℤ) → ℝ) (c : ℝ) :
    IsWellDistributedModOneBox (fun n ↦ s n + c) ↔ IsWellDistributedModOneBox s :=
  ⟨fun h ↦ by simpa only [add_neg_cancel_right] using h.add_const (-c), fun h ↦ h.add_const c⟩

/-- Negating a box equidistributed map preserves `Real.IsEquidistributedModOneBox`. -/
theorem IsEquidistributedModOneBox.neg {j : ℕ} {s : (Fin j → ℤ) → ℝ}
    (hs : IsEquidistributedModOneBox s) : IsEquidistributedModOneBox (fun n ↦ -s n) := fun h hh ↦ by
  simpa only [Int.cast_neg, neg_mul, mul_neg] using hs (-h) (neg_ne_zero.mpr hh)

/-- Invariance of `Real.IsEquidistributedModOneBox` under pointwise negation. -/
theorem isEquidistributedModOneBox_neg_iff {j : ℕ} (s : (Fin j → ℤ) → ℝ) :
    IsEquidistributedModOneBox (fun n ↦ -s n) ↔ IsEquidistributedModOneBox s :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩

/-- Negating a box well-distributed map preserves `Real.IsWellDistributedModOneBox`. -/
theorem IsWellDistributedModOneBox.neg {j : ℕ} {s : (Fin j → ℤ) → ℝ}
    (hs : IsWellDistributedModOneBox s) : IsWellDistributedModOneBox (fun n ↦ -s n) := fun h hh ↦ by
  simpa only [Int.cast_neg, neg_mul, mul_neg] using hs (-h) (neg_ne_zero.mpr hh)

/-- Invariance of `Real.IsWellDistributedModOneBox` under pointwise negation. -/
theorem isWellDistributedModOneBox_neg_iff {j : ℕ} (s : (Fin j → ℤ) → ℝ) :
    IsWellDistributedModOneBox (fun n ↦ -s n) ↔ IsWellDistributedModOneBox s :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩

/-- Scaling by a nonzero integer preserves `Real.IsEquidistributedModOneBox`. -/
theorem IsEquidistributedModOneBox.int_mul {j : ℕ} {s : (Fin j → ℤ) → ℝ}
    (hs : IsEquidistributedModOneBox s) {k : ℤ} (hk : k ≠ 0) :
    IsEquidistributedModOneBox (fun n ↦ (k : ℝ) * s n) := fun h hh ↦ by
  simpa only [Int.cast_mul, mul_assoc] using hs (h * k) (mul_ne_zero hh hk)

/-- Scaling by a nonzero integer preserves `Real.IsWellDistributedModOneBox`. -/
theorem IsWellDistributedModOneBox.int_mul {j : ℕ} {s : (Fin j → ℤ) → ℝ}
    (hs : IsWellDistributedModOneBox s) {k : ℤ} (hk : k ≠ 0) :
    IsWellDistributedModOneBox (fun n ↦ (k : ℝ) * s n) := fun h hh ↦ by
  simpa only [Int.cast_mul, mul_assoc] using hs (h * k) (mul_ne_zero hh hk)

/-- Perturbing by integer values preserves `Real.IsEquidistributedModOneBox`. -/
theorem IsEquidistributedModOneBox.congr_add_int {j : ℕ} {s t : (Fin j → ℤ) → ℝ}
    (hs : IsEquidistributedModOneBox s) (hz : ∀ n, ∃ k : ℤ, t n = s n + k) :
    IsEquidistributedModOneBox t := fun h hh ↦ by
  have heq (N : ℕ) : boxAvg j N (fun n ↦ CircleMethod.stdExp ((h : ℝ) * t n)) =
      boxAvg j N (fun n ↦ CircleMethod.stdExp ((h : ℝ) * s n)) := boxAvg_congr fun n _ ↦ by
    obtain ⟨k, hk⟩ := hz n; rw [hk, mul_add, ← Int.cast_mul, CircleMethod.stdExp_add_intCast]
  simp_rw [heq]; exact hs h hh

/-- Perturbing by integer values preserves `Real.IsWellDistributedModOneBox`. -/
theorem IsWellDistributedModOneBox.congr_add_int {j : ℕ} {s t : (Fin j → ℤ) → ℝ}
    (hs : IsWellDistributedModOneBox s) (hz : ∀ n, ∃ k : ℤ, t n = s n + k) :
    IsWellDistributedModOneBox t := fun h hh ↦ by
  have heq (N : ℕ) (offset : Fin j → ℤ) :
      boxAvg j N (fun n ↦ CircleMethod.stdExp ((h : ℝ) * t (offset + n))) =
        boxAvg j N (fun n ↦ CircleMethod.stdExp ((h : ℝ) * s (offset + n))) :=
    boxAvg_congr fun n _ ↦ by
      obtain ⟨k, hk⟩ := hz (offset + n)
      rw [hk, mul_add, ← Int.cast_mul, CircleMethod.stdExp_add_intCast]
  simp_rw [heq]; exact hs h hh

/-- Each coordinate marginal of a jointly box-equidistributed map is box-equidistributed. -/
theorem IsJointlyEquidistributedModOneBox.marginal {j m : ℕ} {s : (Fin j → ℤ) → Fin m → ℝ}
    (hs : IsJointlyEquidistributedModOneBox s) (a : Fin m) :
    IsEquidistributedModOneBox (fun n ↦ s n a) := fun h hh ↦ by
  let hv : Fin m → ℤ := Pi.single a h
  have hne : hv ≠ 0 := fun h0 ↦ by have ha : hv a = 0 := congrFun h0 a; simp [hv, hh] at ha
  have heq : (fun n ↦ CircleMethod.stdExp ((h : ℝ) * s n a)) =
      fun n ↦ CircleMethod.stdExp (∑ b : Fin m, (hv b : ℝ) * s n b) := by
    ext n; congr 1
    rw [Finset.sum_eq_single a]
    · simp [hv]
    · intro b _ hba; simp [hv, hba]
    · simp
  simp_rw [heq]; exact hs hv hne

/-- Joint box equidistribution is equivalent to box equidistribution of every nontrivial integer
linear combination. -/
theorem isJointlyEquidistributedModOneBox_iff_linear_comb {j m : ℕ}
    (s : (Fin j → ℤ) → Fin m → ℝ) :
    IsJointlyEquidistributedModOneBox s ↔
      ∀ h : Fin m → ℤ, h ≠ 0 →
        IsEquidistributedModOneBox (fun n ↦ ∑ a : Fin m, (h a : ℝ) * s n a) :=
  ⟨fun hs h hh k hk ↦ by
    have hkh : k • h ≠ 0 := fun h0 ↦ hh <| by
      ext a; have ha : (k • h) a = 0 := congrFun h0 a; simpa [smul_eq_mul, hk] using ha
    have heq (n : Fin j → ℤ) : (k : ℝ) * ∑ a : Fin m, (h a : ℝ) * s n a =
        ∑ a : Fin m, (((k • h) a : ℤ) : ℝ) * s n a := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_; simp [mul_assoc]
    simp_rw [heq]; exact hs (k • h) hkh,
    fun H h hh ↦ by simpa only [Int.cast_one, one_mul] using H h hh 1 one_ne_zero⟩

/-- Adding a constant vector preserves `Real.IsJointlyEquidistributedModOneBox`. -/
theorem IsJointlyEquidistributedModOneBox.add_const {j m : ℕ} {s : (Fin j → ℤ) → Fin m → ℝ}
    (hs : IsJointlyEquidistributedModOneBox s) (c : Fin m → ℝ) :
    IsJointlyEquidistributedModOneBox (fun n a ↦ s n a + c a) := fun h hh ↦ by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm (N : ℕ) :
      ‖boxAvg j N (fun n ↦ CircleMethod.stdExp (∑ a : Fin m, (h a : ℝ) * (s n a + c a)))‖ =
        ‖boxAvg j N (fun n ↦ CircleMethod.stdExp (∑ a : Fin m, (h a : ℝ) * s n a))‖ := by
    have heq : boxAvg j N (fun n ↦ CircleMethod.stdExp (∑ a : Fin m, (h a : ℝ) * (s n a + c a))) =
        CircleMethod.stdExp (∑ a : Fin m, (h a : ℝ) * c a) *
          boxAvg j N (fun n ↦ CircleMethod.stdExp (∑ a : Fin m, (h a : ℝ) * s n a)) := by
      rw [← boxAvg_mul_left]; refine boxAvg_congr fun n _ ↦ ?_
      rw [← CircleMethod.stdExp_add, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [heq, norm_mul, CircleMethod.norm_stdExp, one_mul]
  simp_rw [hnorm, ← tendsto_zero_iff_norm_tendsto_zero]; exact hs h hh

/-! ### Continuous observables and fractional-part moments on `[0, 1]` -/

private noncomputable def liftPeriodic (f : ℝ → ℝ) (hf : Continuous f)
    (hper : Function.Periodic f 1) : C(UnitAddCircle, ℂ) :=
  ⟨fun z ↦ (hper.lift z : ℂ), Complex.continuous_ofReal.comp (continuous_coinduced_dom.mpr hf)⟩

@[simp]
private lemma liftPeriodic_coe (f : ℝ → ℝ) (hf : Continuous f) (hper : Function.Periodic f 1)
    (x : ℝ) : liftPeriodic f hf hper (x : UnitAddCircle) = (f x : ℂ) :=
  rfl

private lemma integral_liftPeriodic (f : ℝ → ℝ) (hf : Continuous f)
    (hper : Function.Periodic f 1) :
    (∫ t : UnitAddCircle, liftPeriodic f hf hper t ∂AddCircle.haarAddCircle) =
      ((∫ u in (0 : ℝ)..1, f u : ℝ) : ℂ) := by
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← UnitAddCircle.intervalIntegral_preimage 0]
  simp only [zero_add, liftPeriodic_coe]
  exact intervalIntegral.integral_ofReal

private lemma fourier_unitAddCircle_coe (k : ℤ) (x : ℝ) :
    @fourier (1 : ℝ) k (x : UnitAddCircle) = CircleMethod.stdExp ((k : ℝ) * x) := by
  rw [fourier_coe_apply, CircleMethod.stdExp_def]
  congr 1; push_cast; ring

private lemma integral_fourier_unitAddCircle_ne_zero {k : ℤ} (hk : k ≠ 0) :
    (∫ t : UnitAddCircle, @fourier (1 : ℝ) k t ∂AddCircle.haarAddCircle) = 0 := by
  simpa [fourierCoeff, fourier_zero, neg_eq_zero, hk] using
    congr_fun (fourierCoeff_fourier (T := (1 : ℝ)) 0) (-k)

private lemma norm_integral_haarAddCircle_le (F : C(UnitAddCircle, ℂ)) :
    ‖∫ t : UnitAddCircle, F t ∂AddCircle.haarAddCircle‖ ≤ ‖F‖ :=
  (MeasureTheory.norm_integral_le_integral_norm _).trans
    ((MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (MeasureTheory.integrable_const _)
      (Filter.Eventually.of_forall fun t ↦ F.norm_coe_le_norm t)).trans_eq (by simp))

private lemma mem_closure_span_fourier (F : C(UnitAddCircle, ℂ)) :
    F ∈ closure (Submodule.span ℂ (Set.range (@fourier (1 : ℝ))) :
      Set C(UnitAddCircle, ℂ)) := by
  rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]
  trivial

private lemma span_fourier_closure_tendsto (D : C(UnitAddCircle, ℂ) → ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (h0 : ∀ N, D 0 N = 0) (hadd : ∀ G₁ G₂ N, D (G₁ + G₂) N ≤ D G₁ N + D G₂ N)
    (hsmul : ∀ (c : ℂ) G N, D (c • G) N = ‖c‖ * D G N) (hnn : ∀ G N, 0 ≤ D G N)
    (hle : ∀ G N, D G N ≤ B * ‖G‖)
    (hfourier : ∀ k : ℤ, Filter.Tendsto (D (@fourier (1 : ℝ) k)) Filter.atTop (nhds 0))
    (F : C(UnitAddCircle, ℂ)) : Filter.Tendsto (D F) Filter.atTop (nhds 0) := by
  have hspan : ∀ {P : C(UnitAddCircle, ℂ)},
      P ∈ Submodule.span ℂ (Set.range (@fourier (1 : ℝ))) →
      Filter.Tendsto (D P) Filter.atTop (nhds 0) := by
    intro P hP; refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨k, rfl⟩; exact hfourier k
    · have hz : D 0 = fun _ ↦ 0 := funext h0; rw [hz]; exact tendsto_const_nhds
    · intro G₁ G₂ _ _ ih₁ ih₂; have hsum := ih₁.add ih₂; rw [add_zero] at hsum
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (hnn _) (hadd G₁ G₂)
    · intro c G _ ih
      simpa only [mul_zero] using (ih.const_mul ‖c‖).congr fun N ↦ (hsmul c G N).symm
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨P, hP, hFP⟩ := Metric.mem_closure_iff.mp (mem_closure_span_fourier F)
    (ε / (2 * (B + 1))) (by positivity)
  rw [dist_eq_norm] at hFP
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hspan hP) (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have htri : D F N ≤ B * ‖F - P‖ + D P N := by
    have h1 := hadd (F - P) P N; rw [sub_add_cancel] at h1; linarith [h1, hle (F - P) N]
  have hterm : B * ‖F - P‖ < ε / 2 := by
    have hlt := (lt_div_iff₀ (show (0 : ℝ) < 2 * (B + 1) by positivity)).mp hFP
    nlinarith [norm_nonneg (F - P)]
  have hN₀' := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn P N)] at hN₀'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn F N)]; linarith

private lemma tendsto_boxAvg_continuousMap_of_isEquidistributedModOneBox {j : ℕ}
    {s : (Fin j → ℤ) → ℝ} (hs : IsEquidistributedModOneBox s) (F : C(UnitAddCircle, ℂ)) :
    Filter.Tendsto (fun N : ℕ ↦ boxAvg j N (fun n ↦ F (s n)))
      Filter.atTop (nhds (∫ t : UnitAddCircle, F t ∂AddCircle.haarAddCircle)) := by
  let I (G : C(UnitAddCircle, ℂ)) : ℂ := ∫ t : UnitAddCircle, G t ∂AddCircle.haarAddCircle
  let disc (G : C(UnitAddCircle, ℂ)) (N : ℕ) : ℝ := ‖boxAvg j N (fun n ↦ G (s n)) - I G‖
  have hi (φ : C(UnitAddCircle, ℂ)) : MeasureTheory.Integrable φ AddCircle.haarAddCircle :=
    φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine span_fourier_closure_tendsto disc 2 zero_le_two (fun _ ↦ by simp [disc, I])
    (fun G₁ G₂ N ↦ ?_) (fun c G N ↦ ?_) (fun _ _ ↦ norm_nonneg _) (fun G N ↦ ?_) (fun k ↦ ?_) F
  · dsimp only [disc, I]
    change ‖boxAvg j N (fun n ↦ G₁ (s n) + G₂ (s n)) -
      ∫ t : UnitAddCircle, (G₁ t + G₂ t) ∂AddCircle.haarAddCircle‖ ≤ _
    rw [boxAvg_add, MeasureTheory.integral_add (hi G₁) (hi G₂), add_sub_add_comm]
    exact norm_add_le _ _
  · have hint : I (c • G) = c * I G := by
      simpa [I, smul_eq_mul] using MeasureTheory.integral_const_mul c G
    have havg : boxAvg j N (fun n ↦ (c • G) (s n)) = c * boxAvg j N (fun n ↦ G (s n)) := by
      simpa [smul_eq_mul] using boxAvg_mul_left j N c (fun n ↦ G (s n))
    dsimp only [disc]; rw [hint, havg, ← mul_sub, norm_mul]
  · have h1 : ‖boxAvg j N (fun n ↦ G (s n))‖ ≤ ‖G‖ := norm_boxAvg_le fun _ _ ↦ G.norm_coe_le_norm _
    linarith [norm_sub_le (boxAvg j N (fun n ↦ G (s n))) (I G), norm_integral_haarAddCircle_le G]
  · rcases eq_or_ne k 0 with rfl | hk
    · have h0 : disc (@fourier (1 : ℝ) 0) = fun _ ↦ 0 := by ext N; simp [disc, I]
      rw [h0]; exact tendsto_const_nhds
    · simp_rw [disc, I, integral_fourier_unitAddCircle_ne_zero hk, sub_zero,
        fourier_unitAddCircle_coe]
      exact tendsto_zero_iff_norm_tendsto_zero.mp (hs k hk)

/-- Box convergence of continuous $1$-periodic observables along a box equidistributed map. -/
theorem tendsto_boxAvg_periodic_of_isEquidistributedModOneBox {j : ℕ} {s : (Fin j → ℤ) → ℝ}
    (hs : IsEquidistributedModOneBox s) {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Function.Periodic g 1) :
    Filter.Tendsto (fun N : ℕ ↦ boxAvg j N (g ∘ s))
      Filter.atTop (nhds (∫ u in (0 : ℝ)..1, g u)) := by
  have hC := tendsto_boxAvg_continuousMap_of_isEquidistributedModOneBox hs (liftPeriodic g hg hper)
  rw [integral_liftPeriodic] at hC
  refine (Complex.reCLM.continuous.continuousAt.tendsto.comp hC).congr fun N ↦ ?_
  dsimp only [Function.comp_apply, liftPeriodic_coe]
  rw [boxAvg_ofReal, Complex.reCLM_apply, Complex.ofReal_re]; rfl

private lemma periodic_add_int {g : ℝ → ℝ} (hg : Function.Periodic g 1) (x : ℝ) (k : ℤ) :
    g (x + k) = g x := by
  have hnat (y : ℝ) (m : ℕ) : g (y + m) = g y := by
    induction m with
    | zero => simp
    | succ m ih =>
      simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using (hg (y + m)).trans ih
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk; simpa using hnat x m
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hk.le)
    have hkx : x + (k : ℝ) = x - (m : ℝ) := by
      have : k = -(m : ℤ) := by omega
      simp [this, sub_eq_add_neg]
    rw [hkx]; simpa only [sub_add_cancel] using (hnat (x - m) m).symm

private noncomputable def unitCutoff (δ x : ℝ) : ℝ :=
  max 0 (min 1 ((2 * distInt x - δ) / δ))

private lemma unitCutoff_nonneg (δ x : ℝ) : 0 ≤ unitCutoff δ x := le_max_left 0 _

private lemma unitCutoff_le_one (δ x : ℝ) : unitCutoff δ x ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

private lemma unitCutoff_eq_zero {δ x : ℝ} (hδ : 0 < δ) (hx : distInt x ≤ δ / 2) :
    unitCutoff δ x = 0 :=
  max_eq_left ((min_le_right 1 _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))

private lemma unitCutoff_eq_one {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ distInt x) :
    unitCutoff δ x = 1 := by
  have hge : 1 ≤ (2 * distInt x - δ) / δ := (le_div_iff₀ hδ).mpr (by linarith)
  simp [unitCutoff, min_eq_left hge]

private lemma distInt_ge_of_mem_Icc_sub {δ u : ℝ} (hδ : 0 < δ) (hu1 : δ ≤ u) (hu2 : u ≤ 1 - δ) :
    δ ≤ distInt u := by
  obtain ⟨m, hm⟩ := exists_int_distInt_eq u; rw [hm]
  rcases le_or_gt m 0 with hm0 | hm1
  · have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
    rw [abs_of_nonneg (by linarith)]; linarith
  · have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hm1
    rw [abs_of_nonpos (by linarith)]; linarith

private noncomputable def periodicCutoffMul (f : ℝ → ℝ) (δ x : ℝ) : ℝ :=
  unitCutoff δ x * f (max 0 (min 1 (Int.fract x)))

private lemma periodic_periodicCutoffMul (f : ℝ → ℝ) (δ : ℝ) :
    Function.Periodic (periodicCutoffMul f δ) 1 := fun x ↦ by
  simp only [periodicCutoffMul, unitCutoff, distInt_add_one, Int.fract_add_one]

private lemma continuous_periodicCutoffMul {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {δ : ℝ} (hδ : 0 < δ) : Continuous (periodicCutoffMul f δ) := by
  have hf_clamp : Continuous (fun u : ℝ ↦ f (max 0 (min 1 u))) := hf.comp_continuous
    (by fun_prop) fun u ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 u)⟩
  rw [continuous_iff_continuousAt]; intro x₀
  by_cases hfr : Int.fract x₀ = 0
  · have hd0 : distInt x₀ = 0 := by rw [← distInt_fract, hfr, distInt_zero]
    have hmem : x₀ ∈ {x : ℝ | distInt x < δ / 2} := Set.mem_ofPred.mpr (by linarith)
    have hev : periodicCutoffMul f δ =ᶠ[nhds x₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_distInt continuous_const).mem_nhds hmem] with x hx
      simp [periodicCutoffMul, unitCutoff_eq_zero hδ (le_of_lt hx)]
    exact continuousAt_const.congr hev.symm
  · have hfr_pos : 0 < Int.fract x₀ := lt_of_le_of_ne (Int.fract_nonneg x₀) (Ne.symm hfr)
    have hfr_lt : Int.fract x₀ < 1 := Int.fract_lt_one x₀
    have hmem : x₀ ∈ Set.Ioo (⌊x₀⌋ : ℝ) ((⌊x₀⌋ : ℝ) + 1) := by
      rw [Int.fract] at hfr_pos hfr_lt; exact ⟨by linarith, by linarith⟩
    have hfr_eq : Int.fract =ᶠ[nhds x₀] fun x : ℝ ↦ x - (⌊x₀⌋ : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with x hx
      rw [Int.fract, Int.floor_eq_iff.mpr ⟨le_of_lt hx.1, hx.2⟩]
    exact ((show Continuous (unitCutoff δ) by unfold unitCutoff; fun_prop).continuousAt).mul
      (hf_clamp.continuousAt.comp ((continuousAt_id.sub continuousAt_const).congr hfr_eq.symm))

private lemma periodicCutoffMul_eq_of_mem_Icc_sub (f : ℝ → ℝ) {δ u : ℝ} (hδ : 0 < δ)
    (hu1 : δ ≤ u) (hu2 : u ≤ 1 - δ) : periodicCutoffMul f δ u = f u := by
  have hfr : Int.fract u = u := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  have hchi := unitCutoff_eq_one hδ (distInt_ge_of_mem_Icc_sub hδ hu1 hu2)
  simp [periodicCutoffMul, hchi, hfr, min_eq_right (by linarith : u ≤ 1),
    max_eq_right (by linarith : 0 ≤ u)]

private lemma abs_sub_periodicCutoffMul_le {f : ℝ → ℝ} {B δ u : ℝ}
    (hfb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ B) (hδ : 0 < δ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |f u - periodicCutoffMul f δ u| ≤ B := by
  rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
  · simpa [periodicCutoffMul, unitCutoff_eq_zero hδ (by rw [distInt_one]; linarith)] using hfb 1 hu
  · have hfr : Int.fract u = u := Int.fract_eq_self.mpr ⟨hu.1, hu_lt⟩
    have hval : periodicCutoffMul f δ u = unitCutoff δ u * f u := by
      simp [periodicCutoffMul, hfr, min_eq_right hu.2, max_eq_right hu.1]
    rw [hval, show f u - unitCutoff δ u * f u = (1 - unitCutoff δ u) * f u by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (unitCutoff_le_one δ u))]
    exact (mul_le_mul (by linarith [unitCutoff_nonneg δ u]) (hfb u hu) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul B)

private lemma abs_periodicCutoffMul_le {f : ℝ → ℝ} {B δ x : ℝ}
    (hfb : ∀ u ∈ Set.Icc (0 : ℝ) 1, |f u| ≤ B) : |periodicCutoffMul f δ x| ≤ B := by
  have hclamp : max 0 (min 1 (Int.fract x)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  rw [periodicCutoffMul, abs_mul, abs_of_nonneg (unitCutoff_nonneg δ x)]
  exact (mul_le_mul (unitCutoff_le_one δ x) (hfb _ hclamp) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul B)

private lemma abs_integral_unit_le_of_eq_zero {g : ℝ → ℝ} {B δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable g MeasureTheory.volume a b)
    (hzero : ∀ u ∈ Set.Icc δ (1 - δ), g u = 0) (hbd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |g u| ≤ B) :
    |∫ u in (0 : ℝ)..1, g u| ≤ 2 * B * δ := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint 0 (1 - δ) le_rfl (by linarith) (by linarith))
      (hint (1 - δ) 1 (by linarith) (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint 0 δ le_rfl hδ.le (by linarith)) (hint δ (1 - δ) hδ.le (by linarith) (by linarith))]
  have hmid : ∫ u in δ..(1 - δ), g u = 0 :=
    (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ by
      rw [Set.uIcc_of_le (by linarith : δ ≤ 1 - δ)] at hu; exact hzero u hu).trans (by simp)
  have hseg (a b : ℝ) (hba : b - a = δ) (hsub : ∀ u ∈ Set.uIoc a b, u ∈ Set.Icc (0 : ℝ) 1) :
      |∫ u in a..b, g u| ≤ B * δ := by
    simpa only [Real.norm_eq_abs, hba, abs_of_pos hδ] using
      intervalIntegral.norm_integral_le_of_norm_le_const (C := B) (f := g) (a := a) (b := b)
        fun u hu ↦ hbd u (hsub u hu)
  have hl := hseg 0 δ (sub_zero δ) fun u hu ↦ by
    rw [Set.uIoc_of_le hδ.le] at hu; exact ⟨hu.1.le, by linarith [hu.2]⟩
  have hr := hseg (1 - δ) 1 (sub_sub_cancel 1 δ) fun u hu ↦ by
    rw [Set.uIoc_of_le (by linarith : 1 - δ ≤ 1)] at hu; exact ⟨by linarith [hu.1], hu.2⟩
  rw [hmid, add_zero]; exact (abs_add_le _ _).trans (by linarith)

private lemma abs_integral_sub_periodicCutoffMul_le {f : ℝ → ℝ} {B δ : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (hfb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ B)
    (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 4) :
    |(∫ u in (0 : ℝ)..1, f u) - ∫ u in (0 : ℝ)..1, periodicCutoffMul f δ u| ≤ 2 * B * δ := by
  have hg := continuous_periodicCutoffMul hf hδ
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc zero_le_one)
      (hg.intervalIntegrable 0 1)]
  exact abs_integral_unit_le_of_eq_zero hδ (by linarith)
    (fun a b ha hab hb ↦ (hf.mono fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      |>.intervalIntegrable_of_Icc hab |>.sub (hg.intervalIntegrable a b))
    (fun u hu ↦ by rw [periodicCutoffMul_eq_of_mem_Icc_sub f hδ hu.1 hu.2, sub_self])
    (fun u hu ↦ abs_sub_periodicCutoffMul_le hfb hδ hu)

private noncomputable def tentBump (δ x : ℝ) : ℝ := 1 - unitCutoff (2 * δ) x

private lemma continuous_tentBump (δ : ℝ) : Continuous (tentBump δ) := by
  unfold tentBump unitCutoff; fun_prop

private lemma periodic_tentBump (δ : ℝ) : Function.Periodic (tentBump δ) 1 := fun x ↦ by
  simp only [tentBump, unitCutoff, distInt_add_one]

private lemma integral_tentBump_le {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 4) :
    ∫ u in (0 : ℝ)..1, tentBump δ u ≤ 4 * δ := by
  have hle := abs_integral_unit_le_of_eq_zero (g := tentBump δ) (B := 1) (δ := 2 * δ)
    (by positivity) (by linarith) (fun a b _ _ _ ↦ (continuous_tentBump δ).intervalIntegrable a b)
    (fun u hu ↦ by simp [tentBump, unitCutoff_eq_one (by positivity)
      (distInt_ge_of_mem_Icc_sub (by positivity) hu.1 hu.2)])
    (fun u _ ↦ by
      dsimp only [tentBump]; rw [abs_of_nonneg (sub_nonneg.mpr (unitCutoff_le_one _ _))]
      exact sub_le_self 1 (unitCutoff_nonneg _ _))
  linarith [le_abs_self (∫ u in (0 : ℝ)..1, tentBump δ u)]

private lemma abs_sub_periodicCutoffMul_le_mul_tentBump {f : ℝ → ℝ} {B δ u : ℝ}
    (hfb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ B) (hB : 0 ≤ B)
    (hδ : 0 < δ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |f u - periodicCutoffMul f δ u| ≤ B * tentBump δ u := by
  by_cases hmid : δ ≤ u ∧ u ≤ 1 - δ
  · rw [periodicCutoffMul_eq_of_mem_Icc_sub f hδ hmid.1 hmid.2, sub_self, abs_zero]
    exact mul_nonneg hB (sub_nonneg.mpr (unitCutoff_le_one _ _))
  · have hdist : distInt u ≤ δ := by
      by_cases h1 : u < δ
      · exact (distInt_le_abs u).trans (by rw [abs_of_nonneg hu.1]; exact h1.le)
      · push Not at hmid h1; have h2 : 1 - δ < u := hmid h1
        calc distInt u = distInt (u - 1) := (distInt_sub_one u).symm
          _ ≤ |u - 1| := distInt_le_abs _
          _ = 1 - u := by rw [abs_of_nonpos (by linarith [hu.2])]; ring
          _ ≤ δ := by linarith
    rw [show tentBump δ u = 1 by
      rw [tentBump, unitCutoff_eq_zero (by positivity) (by linarith), sub_zero], mul_one]
    exact abs_sub_periodicCutoffMul_le hfb hδ hu

private lemma abs_boxAvg_sub_le_boxAvg_abs {j N : ℕ} (f g : (Fin j → ℤ) → ℝ) :
    |boxAvg j N f - boxAvg j N g| ≤ boxAvg j N (fun n ↦ |f n - g n|) := by
  rw [← boxAvg_sub, boxAvg_def, boxAvg_def, smul_eq_mul, smul_eq_mul, abs_mul,
    abs_of_nonneg (by positivity)]
  gcongr; exact Finset.abs_sum_le_sum_abs _ _

private lemma eventually_boxAvg_tentBump_lt {j : ℕ} {s : (Fin j → ℤ) → ℝ}
    (hs : IsEquidistributedModOneBox s) {δ η : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 4) (hη : 0 < η) :
    ∀ᶠ N : ℕ in Filter.atTop, boxAvg j N (tentBump δ ∘ s) < 4 * δ + η := by
  have hb := tendsto_boxAvg_periodic_of_isEquidistributedModOneBox hs
    (continuous_tentBump δ) (periodic_tentBump δ)
  filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hb η hη)] with N hN
  rw [Real.dist_eq] at hN; linarith [(abs_lt.mp hN).2, integral_tentBump_le hδ hδ_le]

private lemma periodicCutoffMul_approx_pt {j : ℕ} {s U : (Fin j → ℤ) → ℝ}
    (hU_mem : ∀ n, U n ∈ Set.Icc (0 : ℝ) 1) (hU_mod : ∀ n, ∃ k : ℤ, U n = s n + k)
    {f : ℝ → ℝ} {B δ : ℝ} (hfb : ∀ u ∈ Set.Icc (0 : ℝ) 1, |f u| ≤ B) (hB : 0 ≤ B)
    (hδ : 0 < δ) (n : Fin j → ℤ) :
    |f (U n) - periodicCutoffMul f δ (s n)| ≤ B * tentBump δ (s n) := by
  obtain ⟨k, hk⟩ := hU_mod n
  rw [show periodicCutoffMul f δ (s n) = periodicCutoffMul f δ (U n) by
      rw [hk, periodic_add_int (periodic_periodicCutoffMul f δ)],
    show tentBump δ (s n) = tentBump δ (U n) by rw [hk, periodic_add_int (periodic_tentBump δ)]]
  exact abs_sub_periodicCutoffMul_le_mul_tentBump hfb hB hδ (hU_mem n)

/-- Box convergence for continuous observables on $[0, 1]$ along any $U$ congruent modulo $1$ to
a box equidistributed map $s$, allowing boundary values in both $0$ and $1$. -/
theorem tendsto_boxAvg_continuous_of_isEquidistributedModOneBox {j : ℕ}
    {s U : (Fin j → ℤ) → ℝ} (hs : IsEquidistributedModOneBox s)
    (hU_mem : ∀ n, U n ∈ Set.Icc (0 : ℝ) 1) (hU_mod : ∀ n, ∃ k : ℤ, U n = s n + k)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    Filter.Tendsto (fun N : ℕ ↦ boxAvg j N (fun n ↦ f (U n)))
      Filter.atTop (nhds (∫ u in (0 : ℝ)..1, f u)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  set B : ℝ := max C 1; have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hfb : ∀ u ∈ Set.Icc (0 : ℝ) 1, |f u| ≤ B := fun u hu ↦ (hC u hu).trans (le_max_left C 1)
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ : ℝ := min (1 / 4) (ε / (12 * B))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  have h6Bδ : 6 * B * δ ≤ ε / 2 := by
    have : δ * (12 * B) ≤ ε :=
      (le_div_iff₀ (show (0 : ℝ) < 12 * B by positivity)).mp (min_le_right _ _)
    linarith
  let g := periodicCutoffMul f δ
  have hev_g : ∀ᶠ N : ℕ in Filter.atTop,
      |boxAvg j N (g ∘ s) - ∫ u in (0 : ℝ)..1, g u| < ε / 4 := by
    have hlim := tendsto_boxAvg_periodic_of_isEquidistributedModOneBox hs
      (continuous_periodicCutoffMul hf hδ_pos) (periodic_periodicCutoffMul f δ)
    filter_upwards [Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp hlim (ε / 4) (by positivity))] with N hN
    simpa only [Real.dist_eq] using hN
  have hev_b := eventually_boxAvg_tentBump_lt hs hδ_pos hδ_le (η := ε / (8 * B)) (by positivity)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev_g.and hev_b); refine ⟨N₀, fun N hN ↦ ?_⟩
  rcases hN₀ N hN with ⟨hNg, hNb⟩
  have hsum_diff : |boxAvg j N (fun n ↦ f (U n)) - boxAvg j N (g ∘ s)| ≤
      B * boxAvg j N (tentBump δ ∘ s) :=
    (abs_boxAvg_sub_le_boxAvg_abs _ _).trans <| by
      rw [← boxAvg_mul_left]
      exact boxAvg_mono fun n _ ↦ periodicCutoffMul_approx_pt hU_mem hU_mod hfb hB_pos.le hδ_pos n
  have hint_diff := abs_integral_sub_periodicCutoffMul_le hf hfb hδ_pos hδ_le
  have hB_diff : |boxAvg j N (fun n ↦ f (U n)) - boxAvg j N (g ∘ s)| < 4 * B * δ + ε / 8 := by
    have hlt := mul_lt_mul_of_pos_left hNb hB_pos
    have hmul : B * (4 * δ + ε / (8 * B)) = 4 * B * δ + ε / 8 := by field_simp [hB_pos.ne']
    linarith
  rw [Real.dist_eq]
  linarith [abs_sub_le (boxAvg j N (fun n ↦ f (U n))) (boxAvg j N (g ∘ s)) (∫ u in (0 : ℝ)..1, f u),
    abs_sub_le (boxAvg j N (g ∘ s)) (∫ u in (0 : ℝ)..1, g u) (∫ u in (0 : ℝ)..1, f u),
    show |(∫ u in (0 : ℝ)..1, g u) - ∫ u in (0 : ℝ)..1, f u| ≤ 2 * B * δ by rwa [abs_sub_comm]]

/-- First fractional-part moment: box averages of $U \in [0, 1]$ congruent to a box
equidistributed map modulo $1$ converge to $1/2$. -/
theorem tendsto_boxAvg_first_moment_eq_half {j : ℕ} {s U : (Fin j → ℤ) → ℝ}
    (hs : IsEquidistributedModOneBox s) (hU_mem : ∀ n, U n ∈ Set.Icc (0 : ℝ) 1)
    (hU_mod : ∀ n, ∃ k : ℤ, U n = s n + k) :
    Filter.Tendsto (fun N : ℕ ↦ boxAvg j N U) Filter.atTop (nhds (1 / 2 : ℝ)) := by
  have hlim := tendsto_boxAvg_continuous_of_isEquidistributedModOneBox hs hU_mem hU_mod
    (f := fun u : ℝ ↦ u) continuous_id.continuousOn
  rwa [show ∫ u in (0 : ℝ)..1, u = (1 / 2 : ℝ) by rw [integral_id]; norm_num] at hlim

/-- Second fractional-part moment: box averages of $U^2$ for $U \in [0, 1]$ congruent to a box
equidistributed map modulo $1$ converge to $1/3$. -/
theorem tendsto_boxAvg_second_moment_eq_third {j : ℕ} {s U : (Fin j → ℤ) → ℝ}
    (hs : IsEquidistributedModOneBox s) (hU_mem : ∀ n, U n ∈ Set.Icc (0 : ℝ) 1)
    (hU_mod : ∀ n, ∃ k : ℤ, U n = s n + k) :
    Filter.Tendsto (fun N : ℕ ↦ boxAvg j N (fun n ↦ (U n) ^ 2))
      Filter.atTop (nhds (1 / 3 : ℝ)) := by
  have hlim := tendsto_boxAvg_continuous_of_isEquidistributedModOneBox hs hU_mem hU_mod
    (f := fun u : ℝ ↦ u ^ 2) ((continuous_pow 2).continuousOn)
  rwa [show ∫ u in (0 : ℝ)..1, u ^ 2 = (1 / 3 : ℝ) by rw [integral_pow]; norm_num] at hlim

private lemma tendsto_boxAvg_mul_continuousMap_of_isJointlyEquidistributedModOneBox {j : ℕ}
    {s₀ s₁ : (Fin j → ℤ) → ℝ}
    (hs : IsJointlyEquidistributedModOneBox (j := j) (m := 2) (fun n ↦ ![s₀ n, s₁ n]))
    (F₀ F₁ : C(UnitAddCircle, ℂ)) :
    Filter.Tendsto (fun N : ℕ ↦ boxAvg j N (fun n ↦ F₀ (s₀ n) * F₁ (s₁ n)))
      Filter.atTop (nhds ((∫ t : UnitAddCircle, F₀ t ∂AddCircle.haarAddCircle) *
        ∫ t : UnitAddCircle, F₁ t ∂AddCircle.haarAddCircle)) := by
  let I (G : C(UnitAddCircle, ℂ)) : ℂ := ∫ t : UnitAddCircle, G t ∂AddCircle.haarAddCircle
  let disc (G₀ G₁ : C(UnitAddCircle, ℂ)) (N : ℕ) : ℝ :=
    ‖boxAvg j N (fun n ↦ G₀ (s₀ n) * G₁ (s₁ n)) - I G₀ * I G₁‖
  have hi (φ : C(UnitAddCircle, ℂ)) : MeasureTheory.Integrable φ AddCircle.haarAddCircle :=
    φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
  have hdisc_le (G₀ G₁ : C(UnitAddCircle, ℂ)) (N : ℕ) : disc G₀ G₁ N ≤ 2 * ‖G₀‖ * ‖G₁‖ := by
    have h1 : ‖boxAvg j N (fun n ↦ G₀ (s₀ n) * G₁ (s₁ n))‖ ≤ ‖G₀‖ * ‖G₁‖ :=
      norm_boxAvg_le fun _ _ ↦ (norm_mul _ _).trans_le
        (mul_le_mul (G₀.norm_coe_le_norm _) (G₁.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
    have h2 : ‖I G₀ * I G₁‖ ≤ ‖G₀‖ * ‖G₁‖ := (norm_mul _ _).trans_le
      (mul_le_mul (norm_integral_haarAddCircle_le G₀) (norm_integral_haarAddCircle_le G₁)
        (norm_nonneg _) (norm_nonneg _))
    linarith [norm_sub_le (boxAvg j N (fun n ↦ G₀ (s₀ n) * G₁ (s₁ n))) (I G₀ * I G₁)]
  have hfourier_pair (k₀ k₁ : ℤ) :
      Filter.Tendsto (disc (@fourier (1 : ℝ) k₀) (@fourier (1 : ℝ) k₁)) Filter.atTop (nhds 0) := by
    by_cases hk : ![k₀, k₁] = 0
    · have hk0 : k₀ = 0 := congrFun hk 0; have hk1 : k₁ = 0 := congrFun hk 1; subst hk0 hk1
      rw [show disc (@fourier (1 : ℝ) 0) (@fourier (1 : ℝ) 0) = fun _ ↦ 0 by ext N; simp [disc, I]]
      exact tendsto_const_nhds
    · have hI0 : I (@fourier (1 : ℝ) k₀) * I (@fourier (1 : ℝ) k₁) = 0 := by
        have hor : k₀ ≠ 0 ∨ k₁ ≠ 0 := by
          by_contra hboth; push Not at hboth; apply hk; ext i; fin_cases i <;> simp [hboth]
        rcases hor with h0 | h1
        · simp [I, integral_fourier_unitAddCircle_ne_zero h0]
        · simp [I, integral_fourier_unitAddCircle_ne_zero h1]
      have heq : (fun n ↦ (@fourier (1 : ℝ) k₀) (s₀ n) * (@fourier (1 : ℝ) k₁) (s₁ n)) =
          fun n ↦ CircleMethod.stdExp (∑ a : Fin 2, (![k₀, k₁] a : ℝ) * (![s₀ n, s₁ n] a)) := by
        ext n; simp only [fourier_unitAddCircle_coe, ← CircleMethod.stdExp_add, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      simp_rw [disc, hI0, sub_zero, heq]
      exact tendsto_zero_iff_norm_tendsto_zero.mp (hs ![k₀, k₁] hk)
  have hright (k₀ : ℤ) : Filter.Tendsto (disc (@fourier (1 : ℝ) k₀) F₁) Filter.atTop (nhds 0) := by
    refine span_fourier_closure_tendsto (disc (@fourier (1 : ℝ) k₀)) (2 * ‖@fourier (1 : ℝ) k₀‖)
      (by positivity) (fun _ ↦ by simp [disc, I]) (fun G₁ G₁' N ↦ ?_) (fun c G₁ N ↦ ?_)
      (fun _ _ ↦ norm_nonneg _) (fun G₁ N ↦ hdisc_le _ G₁ N) (hfourier_pair k₀) F₁
    · dsimp only [disc, I]
      change ‖boxAvg j N (fun n ↦ (@fourier (1 : ℝ) k₀) (s₀ n) * (G₁ (s₁ n) + G₁' (s₁ n))) -
        I (@fourier (1 : ℝ) k₀) *
          ∫ t : UnitAddCircle, (G₁ t + G₁' t) ∂AddCircle.haarAddCircle‖ ≤ _
      simp_rw [mul_add]; rw [boxAvg_add, MeasureTheory.integral_add (hi G₁) (hi G₁'), mul_add,
        add_sub_add_comm]; exact norm_add_le _ _
    · have hint : I (c • G₁) = c * I G₁ := by
        simpa [I, smul_eq_mul] using MeasureTheory.integral_const_mul c G₁
      have havg : boxAvg j N (fun n ↦ (@fourier (1 : ℝ) k₀) (s₀ n) * (c • G₁) (s₁ n)) =
          c * boxAvg j N (fun n ↦ (@fourier (1 : ℝ) k₀) (s₀ n) * G₁ (s₁ n)) := by
        rw [← boxAvg_mul_left]; exact boxAvg_congr fun n _ ↦ by simp [smul_eq_mul]; ring
      dsimp only [disc]; rw [hint, havg, show I (@fourier (1 : ℝ) k₀) * (c * I G₁) =
        c * (I (@fourier (1 : ℝ) k₀) * I G₁) by ring, ← mul_sub, norm_mul]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine span_fourier_closure_tendsto (fun G₀ N ↦ disc G₀ F₁ N) (2 * ‖F₁‖) (by positivity)
    (fun _ ↦ by simp [disc, I]) (fun G₀ G₀' N ↦ ?_) (fun c G₀ N ↦ ?_)
    (fun _ _ ↦ norm_nonneg _) (fun G₀ N ↦ (hdisc_le G₀ F₁ N).trans_eq (by ring)) hright F₀
  · dsimp only [disc, I]
    change ‖boxAvg j N (fun n ↦ (G₀ (s₀ n) + G₀' (s₀ n)) * F₁ (s₁ n)) -
      (∫ t : UnitAddCircle, (G₀ t + G₀' t) ∂AddCircle.haarAddCircle) * I F₁‖ ≤ _
    simp_rw [add_mul]; rw [boxAvg_add, MeasureTheory.integral_add (hi G₀) (hi G₀'), add_mul,
      add_sub_add_comm]; exact norm_add_le _ _
  · have hint : I (c • G₀) = c * I G₀ := by
        simpa [I, smul_eq_mul] using MeasureTheory.integral_const_mul c G₀
    have havg : boxAvg j N (fun n ↦ (c • G₀) (s₀ n) * F₁ (s₁ n)) =
        c * boxAvg j N (fun n ↦ G₀ (s₀ n) * F₁ (s₁ n)) := by
      rw [← boxAvg_mul_left]; exact boxAvg_congr fun n _ ↦ by simp [smul_eq_mul, mul_assoc]
    dsimp only [disc]; rw [hint, havg, mul_assoc, ← mul_sub, norm_mul]

/-- Box product convergence for continuous $1$-periodic observables along a pair of maps that are
jointly box-equidistributed modulo $1$. -/
theorem tendsto_boxAvg_mul_periodic_of_isJointlyEquidistributedModOneBox {j : ℕ}
    {s₀ s₁ : (Fin j → ℤ) → ℝ}
    (hs : IsJointlyEquidistributedModOneBox (j := j) (m := 2) (fun n ↦ ![s₀ n, s₁ n]))
    {g₀ g₁ : ℝ → ℝ} (hg₀ : Continuous g₀) (hp₀ : Function.Periodic g₀ 1)
    (hg₁ : Continuous g₁) (hp₁ : Function.Periodic g₁ 1) :
    Filter.Tendsto (fun N : ℕ ↦ boxAvg j N (fun n ↦ g₀ (s₀ n) * g₁ (s₁ n)))
      Filter.atTop (nhds ((∫ u in (0 : ℝ)..1, g₀ u) * ∫ u in (0 : ℝ)..1, g₁ u)) := by
  have hC := tendsto_boxAvg_mul_continuousMap_of_isJointlyEquidistributedModOneBox hs
    (liftPeriodic g₀ hg₀ hp₀) (liftPeriodic g₁ hg₁ hp₁)
  rw [integral_liftPeriodic, integral_liftPeriodic, ← Complex.ofReal_mul] at hC
  refine (Complex.reCLM.continuous.continuousAt.tendsto.comp hC).congr fun N ↦ ?_
  dsimp only [Function.comp_apply, liftPeriodic_coe]
  rw [show boxAvg j N (fun n ↦ ((g₀ (s₀ n) : ℝ) : ℂ) * ((g₁ (s₁ n) : ℝ) : ℂ)) =
      ((boxAvg j N (fun n ↦ g₀ (s₀ n) * g₁ (s₁ n)) : ℝ) : ℂ) by
    rw [← boxAvg_ofReal]; exact boxAvg_congr fun _ _ ↦ (Complex.ofReal_mul _ _).symm,
    Complex.reCLM_apply, Complex.ofReal_re]

/-- Box product convergence for general continuous observables on $[0, 1]$ along pairs $U₀, U₁$
congruent modulo $1$ to jointly box-equidistributed maps $s₀, s₁$. -/
theorem tendsto_boxAvg_mul_continuous_of_isJointlyEquidistributedModOneBox {j : ℕ}
    {s₀ s₁ U₀ U₁ : (Fin j → ℤ) → ℝ}
    (hs : IsJointlyEquidistributedModOneBox (j := j) (m := 2) (fun n ↦ ![s₀ n, s₁ n]))
    (hU₀_mem : ∀ n, U₀ n ∈ Set.Icc (0 : ℝ) 1) (hU₀_mod : ∀ n, ∃ k : ℤ, U₀ n = s₀ n + k)
    (hU₁_mem : ∀ n, U₁ n ∈ Set.Icc (0 : ℝ) 1) (hU₁_mod : ∀ n, ∃ k : ℤ, U₁ n = s₁ n + k)
    {f₀ f₁ : ℝ → ℝ} (hf₀ : ContinuousOn f₀ (Set.Icc 0 1))
    (hf₁ : ContinuousOn f₁ (Set.Icc 0 1)) :
    Filter.Tendsto (fun N : ℕ ↦ boxAvg j N (fun n ↦ f₀ (U₀ n) * f₁ (U₁ n)))
      Filter.atTop (nhds ((∫ u in (0 : ℝ)..1, f₀ u) * ∫ u in (0 : ℝ)..1, f₁ u)) := by
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf₀
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hf₁
  set B₀ : ℝ := max C₀ 1; set B₁ : ℝ := max C₁ 1; set B : ℝ := B₀ * B₁
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  have hB₁_pos : 0 < B₁ := lt_of_lt_of_le zero_lt_one (le_max_right C₁ 1)
  have hB_pos : 0 < B := mul_pos hB₀_pos hB₁_pos
  have hfb₀ : ∀ u ∈ Set.Icc (0 : ℝ) 1, |f₀ u| ≤ B₀ := fun u hu ↦ (hC₀ u hu).trans (le_max_left _ _)
  have hfb₁ : ∀ u ∈ Set.Icc (0 : ℝ) 1, |f₁ u| ≤ B₁ := fun u hu ↦ (hC₁ u hu).trans (le_max_left _ _)
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ : ℝ := min (1 / 4) (ε / (24 * B))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  have h12Bδ : 12 * B * δ ≤ ε / 2 := by
    have : δ * (24 * B) ≤ ε :=
      (le_div_iff₀ (show (0 : ℝ) < 24 * B by positivity)).mp (min_le_right _ _)
    linarith
  let g₀ := periodicCutoffMul f₀ δ; let g₁ := periodicCutoffMul f₁ δ
  have hev_g : ∀ᶠ N : ℕ in Filter.atTop,
      |boxAvg j N (fun n ↦ g₀ (s₀ n) * g₁ (s₁ n)) -
        (∫ u in (0 : ℝ)..1, g₀ u) * ∫ u in (0 : ℝ)..1, g₁ u| < ε / 4 := by
    have hlim := tendsto_boxAvg_mul_periodic_of_isJointlyEquidistributedModOneBox hs
      (continuous_periodicCutoffMul hf₀ hδ_pos) (periodic_periodicCutoffMul f₀ δ)
      (continuous_periodicCutoffMul hf₁ hδ_pos) (periodic_periodicCutoffMul f₁ δ)
    filter_upwards [Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp hlim (ε / 4) (by positivity))] with N hN
    simpa only [Real.dist_eq] using hN
  have hev_b₀ := eventually_boxAvg_tentBump_lt (by simpa using hs.marginal 0)
    hδ_pos hδ_le (η := ε / (16 * B)) (by positivity)
  have hev_b₁ := eventually_boxAvg_tentBump_lt (by simpa using hs.marginal 1)
    hδ_pos hδ_le (η := ε / (16 * B)) (by positivity)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev_g.and (hev_b₀.and hev_b₁))
  refine ⟨N₀, fun N hN ↦ ?_⟩; rcases hN₀ N hN with ⟨hNg, hNb₀, hNb₁⟩
  have hsum_diff : |boxAvg j N (fun n ↦ f₀ (U₀ n) * f₁ (U₁ n)) -
      boxAvg j N (fun n ↦ g₀ (s₀ n) * g₁ (s₁ n))| ≤
      B * (boxAvg j N (tentBump δ ∘ s₀) + boxAvg j N (tentBump δ ∘ s₁)) := by
    refine (abs_boxAvg_sub_le_boxAvg_abs _ _).trans ?_; rw [← boxAvg_add, ← boxAvg_mul_left]
    refine boxAvg_mono fun n _ ↦ ?_
    rw [show f₀ (U₀ n) * f₁ (U₁ n) - g₀ (s₀ n) * g₁ (s₁ n) =
      (f₀ (U₀ n) - g₀ (s₀ n)) * f₁ (U₁ n) + g₀ (s₀ n) * (f₁ (U₁ n) - g₁ (s₁ n)) by ring]
    have hd₀ := periodicCutoffMul_approx_pt hU₀_mem hU₀_mod hfb₀ hB₀_pos.le hδ_pos n
    have hd₁ := periodicCutoffMul_approx_pt hU₁_mem hU₁_mod hfb₁ hB₁_pos.le hδ_pos n
    calc _ ≤ |f₀ (U₀ n) - g₀ (s₀ n)| * |f₁ (U₁ n)| + |g₀ (s₀ n)| * |f₁ (U₁ n) - g₁ (s₁ n)| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ (B₀ * tentBump δ (s₀ n)) * B₁ + B₀ * (B₁ * tentBump δ (s₁ n)) :=
          add_le_add (mul_le_mul hd₀ (hfb₁ _ (hU₁_mem n)) (abs_nonneg _)
            (mul_nonneg hB₀_pos.le (sub_nonneg.mpr (unitCutoff_le_one _ _))))
            (mul_le_mul (abs_periodicCutoffMul_le hfb₀) hd₁ (abs_nonneg _) hB₀_pos.le)
      _ = B * (tentBump δ (s₀ n) + tentBump δ (s₁ n)) := by dsimp only [B]; ring
  have hint_f₀ : |∫ u in (0 : ℝ)..1, f₀ u| ≤ B₀ := by
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (C := B₀) (f := f₀) (a := 0) (b := 1)
        fun u hu ↦ by rw [Set.uIoc_of_le zero_le_one] at hu; exact hfb₀ u ⟨hu.1.le, hu.2⟩
  have hint_g₁ : |∫ u in (0 : ℝ)..1, g₁ u| ≤ B₁ := by
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (C := B₁) (f := g₁) (a := 0) (b := 1)
        fun u _ ↦ by simpa [Real.norm_eq_abs] using abs_periodicCutoffMul_le hfb₁
  have hint₀ := abs_integral_sub_periodicCutoffMul_le hf₀ hfb₀ hδ_pos hδ_le
  have hint₁ := abs_integral_sub_periodicCutoffMul_le hf₁ hfb₁ hδ_pos hδ_le
  have hint_diff : |(∫ u in (0 : ℝ)..1, g₀ u) * (∫ u in (0 : ℝ)..1, g₁ u) -
      (∫ u in (0 : ℝ)..1, f₀ u) * (∫ u in (0 : ℝ)..1, f₁ u)| ≤ 4 * B * δ := by
    rw [show (∫ u in (0 : ℝ)..1, g₀ u) * (∫ u in (0 : ℝ)..1, g₁ u) -
        (∫ u in (0 : ℝ)..1, f₀ u) * (∫ u in (0 : ℝ)..1, f₁ u) =
        ((∫ u in (0 : ℝ)..1, g₀ u) - ∫ u in (0 : ℝ)..1, f₀ u) * (∫ u in (0 : ℝ)..1, g₁ u) +
        (∫ u in (0 : ℝ)..1, f₀ u) * ((∫ u in (0 : ℝ)..1, g₁ u) - ∫ u in (0 : ℝ)..1, f₁ u) by ring]
    calc _ ≤ |(∫ u in (0 : ℝ)..1, g₀ u) - ∫ u in (0 : ℝ)..1, f₀ u| * |∫ u in (0 : ℝ)..1, g₁ u| +
          |∫ u in (0 : ℝ)..1, f₀ u| * |(∫ u in (0 : ℝ)..1, g₁ u) - ∫ u in (0 : ℝ)..1, f₁ u| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ (2 * B₀ * δ) * B₁ + B₀ * (2 * B₁ * δ) :=
          add_le_add (mul_le_mul (by rwa [abs_sub_comm]) hint_g₁ (abs_nonneg _) (by positivity))
            (mul_le_mul hint_f₀ (by rwa [abs_sub_comm]) (abs_nonneg _) hB₀_pos.le)
      _ = 4 * B * δ := by dsimp only [B]; ring
  have hB_diff : |boxAvg j N (fun n ↦ f₀ (U₀ n) * f₁ (U₁ n)) -
      boxAvg j N (fun n ↦ g₀ (s₀ n) * g₁ (s₁ n))| < 8 * B * δ + ε / 8 := by
    have hlt := mul_lt_mul_of_pos_left (add_lt_add hNb₀ hNb₁) hB_pos
    have hmul : B * (4 * δ + ε / (16 * B) + (4 * δ + ε / (16 * B))) = 8 * B * δ + ε / 8 := by
      field_simp [hB_pos.ne']; ring
    linarith
  rw [Real.dist_eq]
  linarith [abs_sub_le (boxAvg j N (fun n ↦ f₀ (U₀ n) * f₁ (U₁ n)))
      (boxAvg j N (fun n ↦ g₀ (s₀ n) * g₁ (s₁ n)))
      ((∫ u in (0 : ℝ)..1, f₀ u) * ∫ u in (0 : ℝ)..1, f₁ u),
    abs_sub_le (boxAvg j N (fun n ↦ g₀ (s₀ n) * g₁ (s₁ n)))
      ((∫ u in (0 : ℝ)..1, g₀ u) * ∫ u in (0 : ℝ)..1, g₁ u)
      ((∫ u in (0 : ℝ)..1, f₀ u) * ∫ u in (0 : ℝ)..1, f₁ u)]

/-- Mixed fractional-part moment: box averages of $U₀ U₁$ for $U₀, U₁ \in [0, 1]$ congruent
modulo $1$ to jointly box-equidistributed maps $s₀, s₁$ converge to $1/4$. -/
theorem tendsto_boxAvg_mixed_moment_eq_quarter {j : ℕ}
    {s₀ s₁ U₀ U₁ : (Fin j → ℤ) → ℝ}
    (hs : IsJointlyEquidistributedModOneBox (j := j) (m := 2) (fun n ↦ ![s₀ n, s₁ n]))
    (hU₀_mem : ∀ n, U₀ n ∈ Set.Icc (0 : ℝ) 1) (hU₀_mod : ∀ n, ∃ k : ℤ, U₀ n = s₀ n + k)
    (hU₁_mem : ∀ n, U₁ n ∈ Set.Icc (0 : ℝ) 1) (hU₁_mod : ∀ n, ∃ k : ℤ, U₁ n = s₁ n + k) :
    Filter.Tendsto (fun N : ℕ ↦ boxAvg j N (fun n ↦ U₀ n * U₁ n))
      Filter.atTop (nhds (1 / 4 : ℝ)) := by
  have hlim := tendsto_boxAvg_mul_continuous_of_isJointlyEquidistributedModOneBox hs
    hU₀_mem hU₀_mod hU₁_mem hU₁_mod (f₀ := fun u : ℝ ↦ u) (f₁ := fun u : ℝ ↦ u)
    continuous_id.continuousOn continuous_id.continuousOn
  rwa [show (∫ u in (0 : ℝ)..1, u) * ∫ u in (0 : ℝ)..1, u = (1 / 4 : ℝ) by
    rw [integral_id]; norm_num] at hlim


end Real
