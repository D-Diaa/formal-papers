module

public import PaperLib.Analysis.Complex.LaguerrePolya.Jensen

import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Complex.IteratedDeriv

/-!
# Pólya–Schur Multiplier Sequences

This module develops classical multiplier sequences (`PaperLib.Polynomial.IsMultiplierSeq`) and
one-sided Type I multiplier sequences (`PaperLib.Polynomial.IsTypeIMultiplierSeq`), defines the
exponential generating series `PaperLib.Complex.expGenSeries`, establishes real-entireness and
pointwise convergence, proves both parts of the Pólya–Schur characterization theorem, and provides
standard positive and negative multiplier-sequence benchmarks.

## Main declarations

- Classical and Type I multiplier sequences: `PaperLib.Polynomial.IsMultiplierSeq`,
  `PaperLib.Polynomial.isMultiplierSeq_def`, `PaperLib.Polynomial.isMultiplierSeq_iff`,
  `PaperLib.Polynomial.IsTypeIMultiplierSeq`, `PaperLib.Polynomial.isTypeIMultiplierSeq_def`,
  `PaperLib.Polynomial.isTypeIMultiplierSeq_iff`, accessors (`.splits`, `.isMultiplierSeq`,
  `.isNonposRoots`, `.nonneg_roots`, `.isNonposRealRooted`), closure operations
  (`PaperLib.Polynomial.isMultiplierSeq_zero`, `PaperLib.Polynomial.isTypeIMultiplierSeq_zero`,
  `PaperLib.Polynomial.isMultiplierSeq_one`, `PaperLib.Polynomial.isTypeIMultiplierSeq_one`,
  `PaperLib.Polynomial.IsMultiplierSeq.smul`, `PaperLib.Polynomial.IsTypeIMultiplierSeq.smul`,
  `PaperLib.Polynomial.IsMultiplierSeq.mul_pow`,
  `PaperLib.Polynomial.IsMultiplierSeq.mul_alternating`,
  `PaperLib.Polynomial.IsMultiplierSeq.mul`, `PaperLib.Polynomial.IsTypeIMultiplierSeq.mul`), and
  necessary algebraic
  conditions (`PaperLib.Polynomial.IsMultiplierSeq.mul_add_two_nonneg`,
  `PaperLib.Polynomial.IsMultiplierSeq.mul_le_sq`,
  `PaperLib.Polynomial.IsMultiplierSeq.ne_zero_of_le_of_le`).
- Exponential generating series: `PaperLib.Complex.expGenSeries`,
  `PaperLib.Complex.expGenSeries_def`,
  `PaperLib.Complex.expGenSeries_zero`, `PaperLib.Complex.expGenSeries_zero_left`,
  `PaperLib.Complex.expGenSeries_smul`,
  `PaperLib.Complex.expGenSeries_mul_pow`, `PaperLib.Complex.expGenSeries_mul_alternating`,
  `PaperLib.Complex.tendstoLocallyUniformlyOn_expGenSeries_of_summable`,
  `PaperLib.Complex.isRealEntire_expGenSeries_of_summable`,
  `PaperLib.Complex.iteratedDeriv_expGenSeries_zero`, and
  `PaperLib.Complex.jensenPoly_expGenSeries`.
- Pólya–Schur theorem: `PaperLib.Polynomial.isMultiplierSeq_iff_expGenSeries`,
  `PaperLib.Polynomial.isMultiplierSeq_iff_exists_isLaguerrePolyaI`,
  `PaperLib.Polynomial.IsMultiplierSeq.tfae_isTypeIMultiplierSeq`,
  `PaperLib.Polynomial.isTypeIMultiplierSeq_iff_expGenSeries`,
  `PaperLib.Polynomial.isTypeIMultiplierSeq_iff_exists_isLaguerrePolyaINeg`, and
  `PaperLib.Polynomial.isTypeIMultiplierSeq_iff_isMultiplierSeq_and_same_sign`.
- Concrete witnesses and counterexample: `PaperLib.Complex.expGenSeries_pow`,
  `PaperLib.Complex.expGenSeries_add_id`, `PaperLib.Polynomial.isMultiplierSeq_pow`,
  `PaperLib.Polynomial.isTypeIMultiplierSeq_pow_iff`,
  `PaperLib.Polynomial.multiplierTransform_add_id`,
  `PaperLib.Polynomial.isTypeIMultiplierSeq_add_id`,
  `PaperLib.Polynomial.isMultiplierSeq_add_id`, and
  `PaperLib.Polynomial.not_isMultiplierSeq_inv_succ`.
-/

public section

open Filter Topology
open scoped Polynomial

/-! ### 1. Classical and Type I multiplier sequences -/

namespace PaperLib.Polynomial

open _root_.Polynomial

section MultiplierSeqDefs

/-- A sequence `γ : ℕ → ℝ` is a **classical multiplier sequence** (of the first kind) if
`multiplierTransform γ p` splits over `ℝ` whenever `p : ℝ[X]` splits over `ℝ`. -/
def IsMultiplierSeq (γ : ℕ → ℝ) : Prop :=
  ∀ p : ℝ[X], p.Splits → (multiplierTransform γ p).Splits

/-- Definitional expansion of `PaperLib.Polynomial.IsMultiplierSeq`. -/
lemma isMultiplierSeq_def (γ : ℕ → ℝ) :
    IsMultiplierSeq γ = ∀ p : ℝ[X], p.Splits → (multiplierTransform γ p).Splits := by rfl

/-- Unfolding equivalence for `PaperLib.Polynomial.IsMultiplierSeq`. -/
@[grind =] lemma isMultiplierSeq_iff (γ : ℕ → ℝ) :
    IsMultiplierSeq γ ↔ ∀ p : ℝ[X], p.Splits → (multiplierTransform γ p).Splits := Iff.rfl

/-- Applying a multiplier sequence to a splitting real polynomial yields a splitting polynomial. -/
lemma IsMultiplierSeq.splits {γ : ℕ → ℝ} (hγ : IsMultiplierSeq γ) {p : ℝ[X]} (hp : p.Splits) :
    (multiplierTransform γ p).Splits := hγ p hp

/-- A sequence `γ : ℕ → ℝ` is a **Type I (nonpositive-root-preserving) multiplier sequence** if it
is a classical multiplier sequence and preserves `PaperLib.Polynomial.IsNonposRoots`. -/
def IsTypeIMultiplierSeq (γ : ℕ → ℝ) : Prop :=
  IsMultiplierSeq γ ∧ ∀ p : ℝ[X], IsNonposRoots p → IsNonposRoots (multiplierTransform γ p)

/-- Definitional expansion of `PaperLib.Polynomial.IsTypeIMultiplierSeq`. -/
lemma isTypeIMultiplierSeq_def (γ : ℕ → ℝ) :
    IsTypeIMultiplierSeq γ =
      (IsMultiplierSeq γ ∧ ∀ p : ℝ[X], IsNonposRoots p → IsNonposRoots (multiplierTransform γ p)) :=
  by rfl

/-- Unfolding equivalence for `PaperLib.Polynomial.IsTypeIMultiplierSeq`. -/
@[grind =] lemma isTypeIMultiplierSeq_iff (γ : ℕ → ℝ) :
    IsTypeIMultiplierSeq γ ↔
      IsMultiplierSeq γ ∧ ∀ p : ℝ[X], IsNonposRoots p → IsNonposRoots (multiplierTransform γ p) :=
  Iff.rfl

/-- Every `IsTypeIMultiplierSeq` is a classical `IsMultiplierSeq`. -/
lemma IsTypeIMultiplierSeq.isMultiplierSeq {γ : ℕ → ℝ} (hγ : IsTypeIMultiplierSeq γ) :
    IsMultiplierSeq γ := hγ.1

/-- Every `IsTypeIMultiplierSeq` preserves `PaperLib.Polynomial.IsNonposRoots`. -/
lemma IsTypeIMultiplierSeq.isNonposRoots {γ : ℕ → ℝ} (hγ : IsTypeIMultiplierSeq γ) {p : ℝ[X]}
    (hp : IsNonposRoots p) : IsNonposRoots (multiplierTransform γ p) := hγ.2 p hp

/-- Every `IsTypeIMultiplierSeq` preserves splitting over `ℝ`. -/
lemma IsTypeIMultiplierSeq.splits {γ : ℕ → ℝ} (hγ : IsTypeIMultiplierSeq γ) {p : ℝ[X]}
    (hp : p.Splits) : (multiplierTransform γ p).Splits := hγ.1 p hp

/-- Every `IsTypeIMultiplierSeq` preserves splitting real polynomials whose roots are all
nonnegative. -/
theorem IsTypeIMultiplierSeq.nonneg_roots {γ : ℕ → ℝ} (hγ : IsTypeIMultiplierSeq γ) {p : ℝ[X]}
    (hp : p.Splits) (hr : ∀ r ∈ p.roots, 0 ≤ r) :
    (multiplierTransform γ p).Splits ∧ ∀ r ∈ (multiplierTransform γ p).roots, 0 ≤ r := by
  rw [← isNonposRoots_comp_neg_iff, ← multiplierTransform_comp_neg_X]
  exact hγ.isNonposRoots ((isNonposRoots_comp_neg_iff p).mpr ⟨hp, hr⟩)

/-- When `∀ k, 0 ≤ γ k`, a Type I multiplier sequence `γ` preserves positive-leading nonpositive
real-rootedness (`Polynomial.IsNonposRealRooted`) whenever `multiplierTransform γ p ≠ 0`. -/
theorem IsTypeIMultiplierSeq.isNonposRealRooted {γ : ℕ → ℝ} (hγ : IsTypeIMultiplierSeq γ)
    (hnonneg : ∀ k, 0 ≤ γ k) {p : ℝ[X]} (hp : p.IsNonposRealRooted)
    (hne : multiplierTransform γ p ≠ 0) :
    (multiplierTransform γ p).IsNonposRealRooted := by
  have hp_nonneg : ∀ k, 0 ≤ p.coeff k :=
    (IsNonposRealRooted.isNonposRoots hp).coeff_same_sign.elim id fun hneg ↦
    False.elim (by have hlead : 0 < p.coeff p.natDegree := hp.leadingCoeff_pos
                   linarith [hneg p.natDegree])
  rw [isNonposRealRooted_iff_isNonposRoots_and_leadingCoeff_pos]
  refine ⟨hγ.isNonposRoots (IsNonposRealRooted.isNonposRoots hp),
    leadingCoeff_pos_of_coeff_nonneg hne fun k ↦ ?_⟩
  rw [coeff_multiplierTransform]; exact mul_nonneg (hnonneg k) (hp_nonneg k)

end MultiplierSeqDefs

section MultiplierClosure

/-- Left zero law for `PaperLib.Polynomial.multiplierTransform`. -/
@[simp, grind =] lemma multiplierTransform_zero_left {R : Type*} [Semiring R] (p : R[X]) :
    multiplierTransform (0 : ℕ → R) p = 0 := by ext k; simp

/-- Left identity law for `PaperLib.Polynomial.multiplierTransform`. -/
@[simp, grind =] lemma multiplierTransform_one_left {R : Type*} [Semiring R] (p : R[X]) :
    multiplierTransform (1 : ℕ → R) p = p := by ext k; simp

/-- Scaling the multiplier sequence by `c` scales `multiplierTransform` by `C c`. -/
lemma multiplierTransform_smul_left {R : Type*} [Semiring R] (c : R) (γ : ℕ → R) (p : R[X]) :
    multiplierTransform (fun k ↦ c * γ k) p = C c * multiplierTransform γ p := by
  ext k; simp [mul_assoc]

/-- Geometric multiplier sequence `fun k ↦ r ^ k` acts by variable scaling `p.comp (C r * X)`. -/
lemma multiplierTransform_pow {R : Type*} [CommSemiring R] (r : R) (p : R[X]) :
    multiplierTransform (fun k ↦ r ^ k) p = p.comp (C r * X) := by
  ext k; rw [coeff_multiplierTransform, comp_C_mul_X_coeff, mul_comm]

/-- Multiplying a sequence `γ` by `r ^ k` composes `multiplierTransform γ p` with `C r * X`. -/
lemma multiplierTransform_mul_pow {R : Type*} [CommSemiring R] (r : R) (γ : ℕ → R) (p : R[X]) :
    multiplierTransform (fun k ↦ r ^ k * γ k) p = (multiplierTransform γ p).comp (C r * X) := by
  ext k; rw [coeff_multiplierTransform, comp_C_mul_X_coeff, coeff_multiplierTransform]; ring

/-- Multiplying a sequence `γ` by `(-1) ^ k` reflects `multiplierTransform γ p` via `comp (-X)`. -/
lemma multiplierTransform_mul_alternating {R : Type*} [CommRing R] (γ : ℕ → R) (p : R[X]) :
    multiplierTransform (fun k ↦ (-1) ^ k * γ k) p = (multiplierTransform γ p).comp (-X) := by
  rw [show (-X : R[X]) = C (-1 : R) * X by simp]; exact multiplierTransform_mul_pow (-1) γ p

/-- Pointwise multiplication of sequences corresponds to composition of `multiplierTransform`. -/
lemma multiplierTransform_mul {R : Type*} [Semiring R] (γ δ : ℕ → R) (p : R[X]) :
    multiplierTransform (fun k ↦ γ k * δ k) p =
      multiplierTransform γ (multiplierTransform δ p) := by ext k; simp [mul_assoc]

/-- The zero sequence is a classical multiplier sequence. -/
lemma isMultiplierSeq_zero : IsMultiplierSeq 0 := fun _ _ ↦ by simp

/-- The zero sequence is a Type I multiplier sequence. -/
lemma isTypeIMultiplierSeq_zero : IsTypeIMultiplierSeq 0 :=
  ⟨isMultiplierSeq_zero, fun _ _ ↦ by simpa using isNonposRoots_zero⟩

/-- The constant-one sequence is a classical multiplier sequence. -/
lemma isMultiplierSeq_one : IsMultiplierSeq 1 := fun _ hp ↦ by simpa using hp

/-- The constant-one sequence is a Type I multiplier sequence. -/
lemma isTypeIMultiplierSeq_one : IsTypeIMultiplierSeq 1 :=
  ⟨isMultiplierSeq_one, fun _ hp ↦ by simpa using hp⟩

/-- Scaling a multiplier sequence by any real constant preserves `IsMultiplierSeq`. -/
theorem IsMultiplierSeq.smul {γ : ℕ → ℝ} (hγ : IsMultiplierSeq γ) (c : ℝ) :
    IsMultiplierSeq (fun k ↦ c * γ k) := fun p hp ↦ by
  rw [multiplierTransform_smul_left]; exact (hγ p hp).C_mul c

/-- Scaling a Type I multiplier sequence by any real constant preserves `IsTypeIMultiplierSeq`. -/
theorem IsTypeIMultiplierSeq.smul {γ : ℕ → ℝ} (hγ : IsTypeIMultiplierSeq γ) (c : ℝ) :
    IsTypeIMultiplierSeq (fun k ↦ c * γ k) :=
  ⟨hγ.isMultiplierSeq.smul c, fun p hp ↦ by
    rw [multiplierTransform_smul_left]; exact (isNonposRoots_C c).mul (hγ.isNonposRoots hp)⟩

/-- Multiplying a multiplier sequence by `r ^ k` (`r : ℝ`) preserves `IsMultiplierSeq`. -/
theorem IsMultiplierSeq.mul_pow {γ : ℕ → ℝ} (hγ : IsMultiplierSeq γ) (r : ℝ) :
    IsMultiplierSeq (fun k ↦ r ^ k * γ k) := fun p hp ↦ by
  rw [multiplierTransform_mul_pow]
  exact (hγ p hp).comp_of_natDegree_le_one ((natDegree_C_mul_le r X).trans (by simp))

/-- Multiplying a multiplier sequence by `(-1) ^ k` preserves `IsMultiplierSeq`. -/
theorem IsMultiplierSeq.mul_alternating {γ : ℕ → ℝ} (hγ : IsMultiplierSeq γ) :
    IsMultiplierSeq (fun k ↦ (-1) ^ k * γ k) := fun p hp ↦ by
  rw [multiplierTransform_mul_alternating]; exact (hγ p hp).comp_neg_X

/-- The pointwise product of two multiplier sequences is a multiplier sequence. -/
theorem IsMultiplierSeq.mul {γ δ : ℕ → ℝ} (hγ : IsMultiplierSeq γ) (hδ : IsMultiplierSeq δ) :
    IsMultiplierSeq (fun k ↦ γ k * δ k) := fun p hp ↦ by
  rw [multiplierTransform_mul]; exact hγ _ (hδ p hp)

/-- The pointwise product of two Type I multiplier sequences is a Type I multiplier sequence. -/
theorem IsTypeIMultiplierSeq.mul {γ δ : ℕ → ℝ} (hγ : IsTypeIMultiplierSeq γ)
    (hδ : IsTypeIMultiplierSeq δ) : IsTypeIMultiplierSeq (fun k ↦ γ k * δ k) :=
  ⟨hγ.isMultiplierSeq.mul hδ.isMultiplierSeq, fun p hp ↦ by
    rw [multiplierTransform_mul]; exact hγ.isNonposRoots (hδ.isNonposRoots hp)⟩

end MultiplierClosure

section MultiplierAlgebraicConditions

private lemma isNonposRoots_one_add_X_pow (n : ℕ) : IsNonposRoots ((1 + X : ℝ[X]) ^ n) := by
  rw [add_comm, ← C_1]; exact (isNonposRoots_X_add_C zero_le_one).pow n

private lemma splits_one_add_X_pow (n : ℕ) : ((1 + X : ℝ[X]) ^ n).Splits :=
  (isNonposRoots_one_add_X_pow n).splits

private lemma coeff_quad (a b c : ℝ) (r : ℕ) :
    (C a + C b * X + C c * X ^ 2 : ℝ[X]).coeff r =
      if r = 0 then a else if r = 1 then b else if r = 2 then c else 0 := by
  rcases r with _ | _ | _ | r <;> simp [coeff_X_pow]

private lemma multiplierTransform_X_pow_mul_quad (γ : ℕ → ℝ) (k : ℕ) (a b c : ℝ) :
    multiplierTransform γ (X ^ k * (C a + C b * X + C c * X ^ 2)) =
      X ^ k * (C (γ k * a) + C (γ (k + 1) * b) * X + C (γ (k + 2) * c) * X ^ 2) := by
  ext j; rw [coeff_multiplierTransform, coeff_X_pow_mul', coeff_X_pow_mul']
  split_ifs with hkj
  · rw [coeff_quad, coeff_quad]
    rcases h : j - k with _ | _ | _ | r
    · obtain rfl : j = k := by omega
      rfl
    · obtain rfl : j = k + 1 := by omega
      rfl
    · obtain rfl : j = k + 2 := by omega
      rfl
    · simp
  · ring

private lemma sub_four_mul_nonneg_of_splits_X_pow_mul {m : ℕ} {a b c : ℝ}
    (hsp : (X ^ m * (C a + C b * X + C c * X ^ 2) : ℝ[X]).Splits) :
    0 ≤ b ^ 2 - 4 * a * c := by
  by_cases hc : c = 0
  · subst hc; nlinarith [sq_nonneg b]
  set Q : ℝ[X] := C a + C b * X + C c * X ^ 2
  have hQ_coeff : Q.coeff 2 = c := by rw [coeff_quad]; simp
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hc (by simpa [h0] using hQ_coeff.symm)
  have hQ_sp : Q.Splits := hsp.of_dvd (mul_ne_zero (pow_ne_zero m X_ne_zero) hQ_ne)
    (dvd_mul_left Q (X ^ m))
  have hQ_deg : Q.degree ≠ 0 := fun hd0 ↦ by
    have hnd := natDegree_eq_zero_iff_degree_le_zero.mpr hd0.le
    exact hc (hQ_coeff ▸ coeff_eq_zero_of_natDegree_lt (by omega))
  obtain ⟨x, hx⟩ := hQ_sp.exists_eval_eq_zero hQ_deg
  have hev : a + b * x + c * x ^ 2 = 0 := by simpa [Q] using hx
  have hid : b ^ 2 - 4 * a * c = (2 * c * x + b) ^ 2 - 4 * c * (a + b * x + c * x ^ 2) := by ring
  rw [hid, hev, mul_zero, sub_zero]; exact sq_nonneg _

private lemma coeff_C_add_C_mul_X_pow (a b : ℝ) {d : ℕ} (hd : d ≠ 0) (r : ℕ) :
    (C a + C b * X ^ d : ℝ[X]).coeff r = if r = 0 then a else if r = d then b else 0 := by
  rw [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow]
  rcases eq_or_ne r 0 with rfl | hr0 <;> simp [hd.symm, *]

private lemma not_splits_C_add_C_mul_X_pow {a b : ℝ} {d : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : 3 ≤ d) : ¬ (C a + C b * X ^ d : ℝ[X]).Splits := by
  classical
  intro hsp
  set P : ℝ[X] := C a + C b * X ^ d
  have hd_pos : 0 < d := by omega
  have hdegP : P.natDegree = d := by
    rw [natDegree_add_eq_right_of_natDegree_lt]
    · rw [natDegree_C_mul hb, natDegree_X_pow]
    · rw [natDegree_C, natDegree_C_mul hb, natDegree_X_pow]; exact hd_pos
  have hP0 : P.eval 0 = a := by simp [P, zero_pow hd_pos.ne']
  have hP_ne : P ≠ 0 := fun h ↦ ha (by rw [h, eval_zero] at hP0; exact hP0.symm)
  have hdP : P.derivative = C (b * (d : ℝ)) * X ^ (d - 1) := by
    simp only [P, derivative_add, derivative_C, zero_add, derivative_mul, zero_mul,
      derivative_X_pow]
    rw [← mul_assoc, ← C_mul]
  have hbd_ne : b * (d : ℝ) ≠ 0 := mul_ne_zero hb (Nat.cast_ne_zero.mpr hd_pos.ne')
  have hdP_ne : P.derivative ≠ 0 := by
    rw [hdP]; exact mul_ne_zero (C_ne_zero.mpr hbd_ne) (pow_ne_zero _ X_ne_zero)
  have hdP_eval_ne : ∀ x : ℝ, x ≠ 0 → P.derivative.eval x ≠ 0 := fun x hx ↦ by
    rw [hdP, eval_mul, eval_C, eval_pow, eval_X]; exact mul_ne_zero hbd_ne (pow_ne_zero _ hx)
  have hmult_le : ∀ x ∈ P.roots.toFinset, P.roots.count x ≤ 1 := fun x hx ↦ by
    have hx0 : x ≠ 0 := fun h0 ↦ ha (by
      have hr := (mem_roots hP_ne).mp (Multiset.mem_toFinset.mp hx)
      rwa [h0, IsRoot.def, hP0] at hr)
    have hdm0 := rootMultiplicity_eq_zero (hdP_eval_ne x hx0)
    have hle := rootMultiplicity_sub_one_le_derivative_rootMultiplicity P x
    rw [count_roots]; omega
  have hcard_le_fin : P.roots.card ≤ P.roots.toFinset.card := by
    rw [← Multiset.toFinset_sum_count_eq, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum hmult_le
  have hd_sub : P.derivative.roots.toFinset ⊆ {0} := fun x hx ↦
    Finset.mem_singleton.mpr <| by_contra fun hx0 ↦
      hdP_eval_ne x hx0 ((mem_roots hdP_ne).mp (Multiset.mem_toFinset.mp hx))
  have hd_card : P.derivative.roots.toFinset.card ≤ 1 :=
    (Finset.card_le_card hd_sub).trans (by simp)
  have hrolle := card_roots_toFinset_le_derivative P
  have htot := hsp.natDegree_eq_card_roots
  omega

/-- For any multiplier sequence `γ` and `k : ℕ`, `0 ≤ γ k * γ (k + 2)`. -/
theorem IsMultiplierSeq.mul_add_two_nonneg {γ : ℕ → ℝ} (hγ : IsMultiplierSeq γ) (k : ℕ) :
    0 ≤ γ k * γ (k + 2) := by
  have hfac : (X ^ 2 - 1 : ℝ[X]) = (X - C 1) * (X + C 1) := by simp; ring
  have hsp := hγ _ ((Splits.X.pow k).mul (hfac ▸ (Splits.X_sub_C 1).mul (Splits.X_add_C 1)))
  have hq : (X ^ 2 - 1 : ℝ[X]) = C (-1) + C 0 * X + C 1 * X ^ 2 := by simp; ring
  rw [hq, multiplierTransform_X_pow_mul_quad] at hsp
  linarith [sub_four_mul_nonneg_of_splits_X_pow_mul hsp]

/-- **Turán's inequality for multiplier sequences**: `γ k * γ (k + 2) ≤ γ (k + 1) ^ 2` for every
`k : ℕ`. -/
theorem IsMultiplierSeq.mul_le_sq {γ : ℕ → ℝ} (hγ : IsMultiplierSeq γ) (k : ℕ) :
    γ k * γ (k + 2) ≤ γ (k + 1) ^ 2 := by
  have hsp := hγ _ ((Splits.X.pow k).mul (splits_one_add_X_pow 2))
  have hq : ((1 + X) ^ 2 : ℝ[X]) = C 1 + C 2 * X + C 1 * X ^ 2 := by rw [C_1, map_ofNat]; ring
  rw [hq, multiplierTransform_X_pow_mul_quad] at hsp
  nlinarith [sub_four_mul_nonneg_of_splits_X_pow_mul hsp]

/-- **No-gaps property of multiplier sequences**: if `m ≤ j ≤ n` and `γ m ≠ 0`, `γ n ≠ 0`, then
`γ j ≠ 0`. -/
theorem IsMultiplierSeq.ne_zero_of_le_of_le {γ : ℕ → ℝ} (hγ : IsMultiplierSeq γ) {m j n : ℕ}
    (hmj : m ≤ j) (hjn : j ≤ n) (hm : γ m ≠ 0) (hn : γ n ≠ 0) : γ j ≠ 0 := by
  classical
  intro hj0
  let S₁ := (Finset.Icc m j).filter fun i ↦ γ i ≠ 0
  have hm_mem : m ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hmj⟩, hm⟩
  set m' := S₁.max' ⟨m, hm_mem⟩
  have hm'_mem := Finset.max'_mem S₁ ⟨m, hm_mem⟩
  have hm'_le_j : m' ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm'_mem).1).2
  have hm'_ne : γ m' ≠ 0 := (Finset.mem_filter.mp hm'_mem).2
  have hm'_lt_j : m' < j := lt_of_le_of_ne hm'_le_j fun h ↦ hm'_ne (h ▸ hj0)
  let S₂ := (Finset.Icc j n).filter fun i ↦ γ i ≠ 0
  have hn_mem : n ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hjn, le_rfl⟩, hn⟩
  set n' := S₂.min' ⟨n, hn_mem⟩
  have hn'_mem := Finset.min'_mem S₂ ⟨n, hn_mem⟩
  have hj_le_n' : j ≤ n' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn'_mem).1).1
  have hn'_ne : γ n' ≠ 0 := (Finset.mem_filter.mp hn'_mem).2
  have hj_lt_n' : j < n' := lt_of_le_of_ne hj_le_n' fun h ↦ hn'_ne (h ▸ hj0)
  have hgap : ∀ i, m' < i → i < n' → γ i = 0 := fun i hmi hin ↦ by
    by_contra hi_ne
    rcases le_or_gt i j with hij | hji
    · exact absurd (Finset.le_max' S₁ i (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm'_mem).1).1.trans hmi.le,
          hij⟩, hi_ne⟩)) (not_le.mpr hmi)
    · exact absurd (Finset.min'_le S₂ i (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hji.le,
          hin.le.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hn'_mem).1).2⟩, hi_ne⟩))
        (not_le.mpr hin)
  set d := n' - m'
  rcases eq_or_lt_of_le (show 2 ≤ d by omega) with hd2 | hd3
  · have hm1 : γ (m' + 1) = 0 := hgap (m' + 1) (by omega) (by omega)
    have h2 := hγ.mul_le_sq m'
    rw [hm1, zero_pow (by norm_num)] at h2
    exact mul_ne_zero hm'_ne (by rwa [show m' + 2 = n' by omega])
      (le_antisymm h2 (hγ.mul_add_two_nonneg m'))
  · have hd_ne : d ≠ 0 := by omega
    have heq : multiplierTransform γ (X ^ m' * (1 + X) ^ d) =
        X ^ m' * (C (γ m') + C (γ n') * X ^ d) := by
      ext k; rw [coeff_multiplierTransform, coeff_X_pow_mul', coeff_X_pow_mul']
      split_ifs with hmk
      · rw [coeff_one_add_X_pow, coeff_C_add_C_mul_X_pow _ _ hd_ne]
        rcases eq_or_lt_of_le hmk with rfl | hlt
        · simp
        · rcases lt_trichotomy k n' with hkn | rfl | hnk
          · rw [hgap k hlt hkn, zero_mul]
            simp [show k - m' ≠ 0 by omega, show k - m' ≠ d by omega]
          · simp [d, hd_ne]
          · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
            simp [show k - m' ≠ 0 by omega, show k - m' ≠ d by omega]
      · ring
    have hsp_out := heq ▸ hγ _ ((Splits.X.pow m').mul (splits_one_add_X_pow d))
    have hbin_ne : (C (γ m') + C (γ n') * X ^ d : ℝ[X]) ≠ 0 := fun h0 ↦ hm'_ne <| by
      have hc := congrArg (fun q : ℝ[X] ↦ q.coeff 0) h0
      rwa [coeff_C_add_C_mul_X_pow _ _ hd_ne, ite_eq_left rfl, coeff_zero] at hc
    exact not_splits_C_add_C_mul_X_pow hm'_ne hn'_ne hd3 <|
      hsp_out.of_dvd (mul_ne_zero (pow_ne_zero m' X_ne_zero) hbin_ne) (dvd_mul_left _ _)

end MultiplierAlgebraicConditions

end PaperLib.Polynomial

/-! ### 2. Exponential generating series -/

namespace PaperLib.Complex

open _root_.Complex

section ExpGenSeries

/-- The **exponential generating series** of a real sequence `γ : ℕ → ℝ`, defined by
$\varphi_\gamma(z) = \sum_{k=0}^\infty \frac{\gamma_k}{k!} z^k$. -/
noncomputable def expGenSeries (γ : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, ((γ k : ℝ) : ℂ) / (k.factorial : ℂ) * z ^ k

/-- Definitional expansion of `PaperLib.Complex.expGenSeries`. -/
lemma expGenSeries_def (γ : ℕ → ℝ) (z : ℂ) :
    expGenSeries γ z = ∑' k : ℕ, ((γ k : ℝ) : ℂ) / (k.factorial : ℂ) * z ^ k := by rfl

/-- Evaluating `PaperLib.Complex.expGenSeries γ` at `0` recovers `(γ 0 : ℂ)`. -/
@[simp, grind =] lemma expGenSeries_zero (γ : ℕ → ℝ) : expGenSeries γ 0 = (γ 0 : ℂ) := by
  rw [expGenSeries_def, tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk])]; simp

/-- The exponential generating series of the zero sequence vanishes identically. -/
@[simp, grind =] lemma expGenSeries_zero_left (z : ℂ) : expGenSeries 0 z = 0 := by
  simp [expGenSeries_def]

/-- Scaling the sequence `γ` by `c : ℝ` scales `PaperLib.Complex.expGenSeries` by `(c : ℂ)`. -/
lemma expGenSeries_smul (c : ℝ) (γ : ℕ → ℝ) (z : ℂ) :
    expGenSeries (fun k ↦ c * γ k) z = (c : ℂ) * expGenSeries γ z := by
  rw [expGenSeries_def, expGenSeries_def, ← tsum_mul_left]
  exact tsum_congr fun k ↦ by push_cast; ring

/-- Multiplying `γ` by `r ^ k` (`r : ℝ`) rescales the argument of `expGenSeries` by `r`. -/
lemma expGenSeries_mul_pow (r : ℝ) (γ : ℕ → ℝ) (z : ℂ) :
    expGenSeries (fun k ↦ r ^ k * γ k) z = expGenSeries γ ((r : ℂ) * z) := by
  rw [expGenSeries_def, expGenSeries_def]
  exact tsum_congr fun k ↦ by push_cast; rw [mul_pow]; ring

/-- Multiplying `γ` by `(-1) ^ k` negates the argument of `PaperLib.Complex.expGenSeries`. -/
lemma expGenSeries_mul_alternating (γ : ℕ → ℝ) (z : ℂ) :
    expGenSeries (fun k ↦ (-1) ^ k * γ k) z = expGenSeries γ (-z) := by
  simpa using expGenSeries_mul_pow (-1) γ z

/-- When the exponential generating series of `γ` converges at every `z : ℂ`, its polynomial partial
sums converge locally uniformly on `ℂ` to `PaperLib.Complex.expGenSeries γ`. -/
theorem tendstoLocallyUniformlyOn_expGenSeries_of_summable {γ : ℕ → ℝ}
    (hsum : ∀ z : ℂ, Summable fun k : ℕ ↦ ((γ k : ℝ) : ℂ) / (k.factorial : ℂ) * z ^ k) :
    TendstoLocallyUniformlyOn
      (fun N (z : ℂ) ↦ ∑ k ∈ Finset.range N, ((γ k : ℝ) : ℂ) / (k.factorial : ℂ) * z ^ k)
      (expGenSeries γ) atTop Set.univ := by
  rw [tendstoLocallyUniformlyOn_univ_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hKR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
  set R₀ : ℝ := max R 0
  refine tendstoUniformlyOn_tsum_nat (hsum (R₀ : ℂ)).norm fun k z hz ↦ ?_
  have hzR₀ : ‖z‖ ≤ R₀ := (mem_closedBall_zero_iff.mp (hKR hz)).trans (le_max_left R 0)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (le_max_right R 0)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzR₀ k) (norm_nonneg _)

/-- If the exponential generating series of `γ` is summable at every `z : ℂ`, then
`PaperLib.Complex.expGenSeries γ` is real-entire. -/
theorem isRealEntire_expGenSeries_of_summable {γ : ℕ → ℝ}
    (hsum : ∀ z : ℂ, Summable fun k : ℕ ↦ ((γ k : ℝ) : ℂ) / (k.factorial : ℂ) * z ^ k) :
    IsRealEntire (expGenSeries γ) := by
  let P : ℕ → ℝ[X] := fun N ↦
    ∑ k ∈ Finset.range N, Polynomial.C (γ k / (k.factorial : ℝ)) * Polynomial.X ^ k
  have haeval : (fun N (z : ℂ) ↦ Polynomial.aeval z (P N)) =
      fun N (z : ℂ) ↦ ∑ k ∈ Finset.range N, ((γ k : ℝ) : ℂ) / (k.factorial : ℂ) * z ^ k := by
    ext N z; simp [P, Complex.coe_algebraMap]
  refine IsRealEntire.of_tendstoLocallyUniformlyOn (l := atTop)
    (fun N ↦ PaperLib.Polynomial.isRealEntire_aeval (P N)) ?_
  rw [haeval]; exact tendstoLocallyUniformlyOn_expGenSeries_of_summable hsum

private lemma tendstoLocallyUniformlyOn_iteratedDeriv_univ {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ m, Differentiable ℂ (F m))
    (hconv : TendstoLocallyUniformlyOn F f atTop Set.univ) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun m ↦ iteratedDeriv k (F m)) (iteratedDeriv k f)
      atTop Set.univ := by
  induction k with
  | zero => simpa using hconv
  | succ k ih =>
    have hF_k : ∀ᶠ m in atTop, DifferentiableOn ℂ (iteratedDeriv k (F m)) Set.univ :=
      Eventually.of_forall fun m ↦ ((hF m).iteratedDeriv k).differentiableOn
    simpa [iteratedDeriv_succ, Function.comp_def] using ih.deriv hF_k isOpen_univ

/-- Under global pointwise summability, the `k`-th complex derivative of `expGenSeries γ`
at `0` equals `(γ k : ℂ)`. -/
theorem iteratedDeriv_expGenSeries_zero {γ : ℕ → ℝ}
    (hsum : ∀ z : ℂ, Summable fun k : ℕ ↦ ((γ k : ℝ) : ℂ) / (k.factorial : ℂ) * z ^ k)
    (k : ℕ) : iteratedDeriv k (expGenSeries γ) 0 = (γ k : ℂ) := by
  let P : ℕ → ℂ[X] := fun N ↦
    ∑ j ∈ Finset.range N, Polynomial.C (((γ j : ℝ) : ℂ) / (j.factorial : ℂ)) * Polynomial.X ^ j
  have heval : (fun N (z : ℂ) ↦ (P N).eval z) =
      fun N (z : ℂ) ↦ ∑ j ∈ Finset.range N, ((γ j : ℝ) : ℂ) / (j.factorial : ℂ) * z ^ j := by
    ext N z; simp [P, Polynomial.eval_finsetSum]
  have hconv := tendstoLocallyUniformlyOn_expGenSeries_of_summable hsum
  rw [← heval] at hconv
  have ht0 := (tendstoLocallyUniformlyOn_iteratedDeriv_univ (fun N ↦ (P N).differentiable)
    hconv k).tendsto_at (Set.mem_univ (0 : ℂ))
  have hev : (fun N ↦ iteratedDeriv k (fun z : ℂ ↦ (P N).eval z) 0) =ᶠ[atTop]
      fun _ ↦ (γ k : ℂ) := by
    filter_upwards [eventually_gt_atTop k] with N hNk
    rw [Polynomial.iteratedDeriv_eval_zero]
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range, hNk,
      ↓reduceIte]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  exact tendsto_nhds_unique ht0 (tendsto_const_nhds.congr' hev.symm)

/-- Under global pointwise summability, the `n`-th real Jensen polynomial of
`expGenSeries γ` equals `PaperLib.Polynomial.multiplierTransform γ ((1 + X) ^ n)`. -/
theorem jensenPoly_expGenSeries {γ : ℕ → ℝ}
    (hsum : ∀ z : ℂ, Summable fun k : ℕ ↦ ((γ k : ℝ) : ℂ) / (k.factorial : ℂ) * z ^ k)
    (n : ℕ) :
    jensenPoly (expGenSeries γ) n =
      PaperLib.Polynomial.multiplierTransform γ ((1 + Polynomial.X) ^ n) := by
  ext k
  rw [coeff_jensenPoly, iteratedDeriv_expGenSeries_zero hsum k, Complex.ofReal_re,
    PaperLib.Polynomial.coeff_multiplierTransform, Polynomial.coeff_one_add_X_pow, mul_comm]

end ExpGenSeries

end PaperLib.Complex

/-! ### 3. The Pólya–Schur theorem -/

namespace PaperLib.Polynomial

open _root_.Polynomial

section PolyaSchur

private lemma tendsto_descFactorial_div_pow_succ (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n + 1).descFactorial k : ℝ) / ((n : ℝ) + 1) ^ k) atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hdiv : Tendsto (fun n : ℕ ↦ (k : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hfactor : Tendsto (fun n : ℕ ↦ 1 - (k : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hdiv
    refine (by simpa using hfactor.mul ih :
        Tendsto (fun n : ℕ ↦ (1 - (k : ℝ) / ((n : ℝ) + 1)) *
          (((n + 1).descFactorial k : ℝ) / ((n : ℝ) + 1) ^ k)) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    have hn_pos : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hsub : ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) + 1 - (k : ℝ) := by
      exact_mod_cast Nat.cast_sub (Nat.le_succ_of_le hn)
    rw [Nat.descFactorial_succ, Nat.cast_mul, hsub, pow_succ']; field_simp [hn_pos]

private lemma isTypeIMultiplierSeq_of_isLaguerrePolyaINeg_expGenSeries {γ : ℕ → ℝ}
    (hsum : ∀ z : ℂ, Summable fun k : ℕ ↦ ((γ k : ℝ) : ℂ) / (k.factorial : ℂ) * z ^ k)
    (hLP : PaperLib.Complex.IsLaguerrePolyaINeg (PaperLib.Complex.expGenSeries γ)) :
    IsTypeIMultiplierSeq γ := by
  let Φ : ℕ → ℝ[X] := fun n ↦
    (PaperLib.Complex.jensenPoly (PaperLib.Complex.expGenSeries γ) (n + 1)).comp
      (C (((n : ℝ) + 1)⁻¹) * X)
  have hΦ_np : ∀ n, IsNonposRoots (Φ n) := fun n ↦
    (hLP.isNonposRoots_jensenPoly (n + 1)).comp_C_mul_X (by positivity)
  have hconv_q : ∀ q : ℝ[X],
      TendstoLocallyUniformlyOn
        (fun n (z : ℂ) ↦ aeval z (factorialMultiplierTransform (Φ n) q))
        (fun z : ℂ ↦ aeval z (multiplierTransform γ q)) atTop Set.univ := fun q ↦ by
    refine tendstoLocallyUniformlyOn_aeval_of_tendsto_coeff (d := q.natDegree)
      (fun n ↦ natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
        rw [coeff_factorialMultiplierTransform, coeff_eq_zero_of_natDegree_lt hk, mul_zero])
      (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
        rw [coeff_multiplierTransform, coeff_eq_zero_of_natDegree_lt hk, mul_zero])
      fun k _ ↦ ?_
    have hcoeff_eq : ∀ n : ℕ, (factorialMultiplierTransform (Φ n) q).coeff k =
        (((n + 1).descFactorial k : ℝ) / ((n : ℝ) + 1) ^ k) * (γ k * q.coeff k) := fun n ↦ by
      have hdesc : ((n + 1).descFactorial k : ℝ) = (k.factorial : ℝ) * ((n + 1).choose k : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (n + 1) k
      rw [coeff_factorialMultiplierTransform]
      simp only [Φ, comp_C_mul_X_coeff, PaperLib.Complex.coeff_jensenPoly,
        PaperLib.Complex.iteratedDeriv_expGenSeries_zero hsum k, Complex.ofReal_re]
      rw [inv_pow, div_eq_mul_inv, hdesc]; ring
    simp only [hcoeff_eq, coeff_multiplierTransform]
    simpa using (tendsto_descFactorial_div_pow_succ k).mul_const (γ k * q.coeff k)
  exact ⟨fun q hq ↦ splits_of_tendstoLocallyUniformlyOn
      (fun n ↦ (hΦ_np n).splits_factorialMultiplierTransform hq) (hconv_q q),
    fun q hq ↦ isNonposRoots_of_tendstoLocallyUniformlyOn
      (fun n ↦ (hΦ_np n).factorialMultiplierTransform hq) (hconv_q q)⟩

private lemma summable_and_isLaguerrePolyaINeg_of_pos_start {γ : ℕ → ℝ} (hγ : IsMultiplierSeq γ)
    {k₀ : ℕ} (hlt : ∀ k < k₀, γ k = 0) (hk₀ : 0 < γ k₀) (hk₁ : 0 < γ (k₀ + 1)) :
    (∀ z : ℂ, Summable fun k : ℕ ↦ ((γ k : ℝ) : ℂ) / (k.factorial : ℂ) * z ^ k) ∧
      PaperLib.Complex.IsLaguerrePolyaINeg (PaperLib.Complex.expGenSeries γ) := by
  have hnonneg : ∀ k : ℕ, 0 ≤ γ k := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases lt_or_ge k k₀ with hk | hk
      · simp [hlt k hk]
      rcases eq_or_lt_of_le hk with rfl | hk_gt
      · exact hk₀.le
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_gt) with rfl | hk_gt2
      · exact hk₁.le
      set j := k - 2
      have hj_ge : k₀ ≤ j := by omega
      have hj_nonneg : 0 ≤ γ j := ih j (by omega)
      rw [show k = j + 2 by omega]
      rcases eq_or_lt_of_le hj_nonneg with hj0 | hj_pos
      · by_contra hne2
        exact (hγ.ne_zero_of_le_of_le hj_ge (by omega) hk₀.ne' (not_le.mp hne2).ne) hj0.symm
      · exact nonneg_of_mul_nonneg_right (hγ.mul_add_two_nonneg j) hj_pos
  set r₀ : ℝ := γ (k₀ + 1) / γ k₀
  have hr₀_pos : 0 < r₀ := div_pos hk₁ hk₀
  have hstep : ∀ m : ℕ, γ (k₀ + m + 1) ≤ r₀ * γ (k₀ + m) := fun m ↦ by
    induction m with
    | zero => simp only [Nat.add_zero]; rw [div_mul_cancel₀ _ hk₀.ne']
    | succ m ih =>
      rcases eq_or_lt_of_le (hnonneg (k₀ + m + 1)) with h0 | hpos
      · have hnext0 : γ (k₀ + (m + 1) + 1) = 0 := by
          by_contra hne
          exact (hγ.ne_zero_of_le_of_le (m := k₀) (j := k₀ + m + 1)
            (n := k₀ + (m + 1) + 1) (by omega) (by omega) hk₀.ne' hne) h0.symm
        rw [hnext0]; exact mul_nonneg hr₀_pos.le (hnonneg _)
      · have hprev_pos : 0 < γ (k₀ + m) := lt_of_le_of_ne (hnonneg _)
          (hγ.ne_zero_of_le_of_le (by omega) (by omega) hk₀.ne' hpos.ne').symm
        have hmul : γ (k₀ + m) * γ (k₀ + m + 2) ≤ γ (k₀ + m) * (r₀ * γ (k₀ + m + 1)) := by
          calc
            γ (k₀ + m) * γ (k₀ + m + 2) ≤ γ (k₀ + m + 1) ^ 2 := hγ.mul_le_sq (k₀ + m)
            _ = γ (k₀ + m + 1) * γ (k₀ + m + 1) := sq _
            _ ≤ γ (k₀ + m + 1) * (r₀ * γ (k₀ + m)) := mul_le_mul_of_nonneg_left ih hpos.le
            _ = γ (k₀ + m) * (r₀ * γ (k₀ + m + 1)) := by ring
        simpa [Nat.add_assoc] using le_of_mul_le_mul_left hmul hprev_pos
  have hgeom : ∀ m : ℕ, γ (k₀ + m) ≤ γ k₀ * r₀ ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        γ (k₀ + (m + 1)) = γ (k₀ + m + 1) := by ring_nf
        _ ≤ r₀ * γ (k₀ + m) := hstep m
        _ ≤ r₀ * (γ k₀ * r₀ ^ m) := mul_le_mul_of_nonneg_left ih hr₀_pos.le
        _ = γ k₀ * r₀ ^ (m + 1) := by rw [pow_succ]; ring
  set M : ℝ := max r₀ 1
  have hbound : ∀ k : ℕ, γ k ≤ γ k₀ * M ^ k := fun k ↦ by
    rcases lt_or_ge k k₀ with hk | hk
    · rw [hlt k hk]; positivity
    · calc
        γ k = γ (k₀ + (k - k₀)) := congrArg γ (Nat.add_sub_of_le hk).symm
        _ ≤ γ k₀ * r₀ ^ (k - k₀) := hgeom (k - k₀)
        _ ≤ γ k₀ * M ^ (k - k₀) := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hr₀_pos.le (le_max_left r₀ 1) _) hk₀.le
        _ ≤ γ k₀ * M ^ k := mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (le_max_right r₀ 1) (Nat.sub_le k k₀)) hk₀.le
  have hsum : ∀ z : ℂ, Summable fun k : ℕ ↦ ((γ k : ℝ) : ℂ) / (k.factorial : ℂ) * z ^ k := by
    intro z
    refine Summable.of_norm_bounded
      ((Real.summable_pow_div_factorial (M * ‖z‖)).mul_left (γ k₀)) fun k ↦ ?_
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (hnonneg k),
      Complex.norm_natCast, norm_pow, mul_pow]
    calc
      γ k / (k.factorial : ℝ) * ‖z‖ ^ k
        ≤ (γ k₀ * M ^ k) / (k.factorial : ℝ) * ‖z‖ ^ k := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (hbound k) (Nat.cast_nonneg _)) (by positivity)
      _ = γ k₀ * (M ^ k * ‖z‖ ^ k / (k.factorial : ℝ)) := by ring
  refine ⟨hsum, (PaperLib.Complex.isLaguerrePolyaINeg_iff_forall_isNonposRoots_jensenPoly
    (PaperLib.Complex.isRealEntire_expGenSeries_of_summable hsum)).mpr fun n ↦ ?_⟩
  rw [PaperLib.Complex.jensenPoly_expGenSeries hsum n]
  refine isNonposRoots_of_splits_of_coeff_nonneg (hγ _ (splits_one_add_X_pow n)) fun k ↦ ?_
  rw [coeff_multiplierTransform, coeff_one_add_X_pow]
  exact mul_nonneg (hnonneg k) (Nat.cast_nonneg _)

private noncomputable def unitSign (x : ℝ) : ℝ := if 0 < x then 1 else -1

private lemma unitSign_sq (x : ℝ) : unitSign x ^ 2 = 1 := by
  unfold unitSign; split_ifs <;> norm_num

private lemma unitSign_pow_sq (x : ℝ) (k : ℕ) : (unitSign x ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, unitSign_sq, one_pow]

private lemma unitSign_mul_pos {x : ℝ} (hx : x ≠ 0) : 0 < unitSign x * x := by
  unfold unitSign; split_ifs with hp
  · linarith
  · linarith [lt_of_le_of_ne (not_lt.mp hp) hx]

/-- **Pólya–Schur theorem, Part (i)**: a real sequence `γ : ℕ → ℝ` is a classical multiplier
sequence if and only if its exponential generating series converges on all of `ℂ` and defines a
function in `PaperLib.Complex.IsLaguerrePolyaI`. -/
theorem isMultiplierSeq_iff_expGenSeries (γ : ℕ → ℝ) :
    IsMultiplierSeq γ ↔
      (∀ z : ℂ, Summable fun k : ℕ ↦ ((γ k : ℝ) : ℂ) / (k.factorial : ℂ) * z ^ k) ∧
        PaperLib.Complex.IsLaguerrePolyaI (PaperLib.Complex.expGenSeries γ) := by
  classical
  refine ⟨fun hγ ↦ ?_, fun ⟨hsum, hLP⟩ ↦ ?_⟩
  · by_cases hall : ∀ k, γ k = 0
    · have hγ0 : γ = 0 := _root_.funext hall
      subst hγ0
      refine ⟨fun _ ↦ by simp, ?_⟩
      rw [show PaperLib.Complex.expGenSeries 0 = 0 from
        _root_.funext PaperLib.Complex.expGenSeries_zero_left]
      exact PaperLib.Complex.isLaguerrePolyaI_zero
    · push Not at hall
      set k₀ := Nat.find hall
      have hk₀_ne : γ k₀ ≠ 0 := Nat.find_spec hall
      have hk₀_min : ∀ k < k₀, γ k = 0 := fun k hk ↦ by_contra fun hne ↦ Nat.find_min hall hk hne
      by_cases hk₁_ne : γ (k₀ + 1) = 0
      · have hsingle : ∀ k ≠ k₀, γ k = 0 := fun k hk ↦
          (lt_or_gt_of_ne hk).elim (hk₀_min k) fun hgt ↦
            (eq_or_lt_of_le (Nat.succ_le_of_lt hgt)).elim (fun h ↦ h ▸ hk₁_ne) fun hgt2 ↦
              by_contra fun hne ↦ (hγ.ne_zero_of_le_of_le (by omega) hgt2.le hk₀_ne hne) hk₁_ne
        have heq : PaperLib.Complex.expGenSeries γ =
            fun z : ℂ ↦ aeval z (C (γ k₀ / (k₀.factorial : ℝ)) * X ^ k₀) := by
          ext z
          rw [PaperLib.Complex.expGenSeries_def,
            tsum_eq_single k₀ fun k hk ↦ by simp [hsingle k hk]]
          simp [Complex.coe_algebraMap]
        refine ⟨fun z ↦ summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ by
          simp [hsingle k (Finset.mem_singleton.not.mp hk)], ?_⟩
        rw [heq]
        exact (isLaguerrePolyaINeg_aeval
          ((isNonposRoots_C _).mul (isNonposRoots_X.pow k₀))).isLaguerrePolyaI
      · set ε : ℝ := unitSign (γ k₀ * γ (k₀ + 1))
        have hε_ne : ε ≠ 0 := fun h0 ↦ by
          have h := unitSign_sq (γ k₀ * γ (k₀ + 1)); simp [ε, h0] at h
        set s₀ : ℝ := unitSign (ε ^ k₀ * γ k₀)
        let γ' : ℕ → ℝ := fun k ↦ s₀ * (ε ^ k * γ k)
        have hγ'k₀_pos : 0 < γ' k₀ := unitSign_mul_pos (mul_ne_zero (pow_ne_zero k₀ hε_ne) hk₀_ne)
        have hγ'_prod : γ' k₀ * γ' (k₀ + 1) = ε * (γ k₀ * γ (k₀ + 1)) := by
          dsimp [γ']; rw [pow_succ]
          calc
            s₀ * (ε ^ k₀ * γ k₀) * (s₀ * (ε ^ k₀ * ε * γ (k₀ + 1)))
              = s₀ ^ 2 * (ε ^ k₀) ^ 2 * (ε * (γ k₀ * γ (k₀ + 1))) := by ring
            _ = ε * (γ k₀ * γ (k₀ + 1)) := by rw [unitSign_sq, unitSign_pow_sq]; ring
        have hγ'k₁_pos : 0 < γ' (k₀ + 1) := pos_of_mul_pos_right
          (hγ'_prod ▸ unitSign_mul_pos (mul_ne_zero hk₀_ne hk₁_ne)) hγ'k₀_pos.le
        obtain ⟨hsum', hLP'⟩ := summable_and_isLaguerrePolyaINeg_of_pos_start
          ((hγ.mul_pow ε).smul s₀) (fun k hk ↦ by simp [hk₀_min k hk]) hγ'k₀_pos hγ'k₁_pos
        have hγ_recover : ∀ k, γ k = s₀ * (ε ^ k * γ' k) := fun k ↦ by
          dsimp [γ']
          calc
            γ k = s₀ ^ 2 * (ε ^ k) ^ 2 * γ k := by rw [unitSign_sq, unitSign_pow_sq]; ring
            _ = s₀ * (ε ^ k * (s₀ * (ε ^ k * γ k))) := by ring
        have hfun : PaperLib.Complex.expGenSeries γ =
            fun z ↦ (s₀ : ℂ) * PaperLib.Complex.expGenSeries γ' ((ε : ℂ) * z) := by
          ext z
          conv_lhs => rw [show γ = fun k ↦ s₀ * (ε ^ k * γ' k) from _root_.funext hγ_recover]
          rw [PaperLib.Complex.expGenSeries_smul, PaperLib.Complex.expGenSeries_mul_pow]
        refine ⟨fun z ↦ ((hsum' ((ε : ℂ) * z)).mul_left (s₀ : ℂ)).congr fun k ↦ ?_, ?_⟩
        · calc
            (s₀ : ℂ) * (((γ' k : ℝ) : ℂ) / (k.factorial : ℂ) * ((ε : ℂ) * z) ^ k)
              = ((s₀ ^ 2 * (ε ^ k) ^ 2 * γ k : ℝ) : ℂ) / (k.factorial : ℂ) * z ^ k := by
                dsimp [γ']; push_cast; rw [mul_pow]; ring
            _ = ((γ k : ℝ) : ℂ) / (k.factorial : ℂ) * z ^ k := by
                rw [unitSign_sq, unitSign_pow_sq, one_mul, one_mul]
        · rw [hfun]; exact (hLP'.isLaguerrePolyaI.comp_real_mul ε).smul_real s₀
  · rcases (PaperLib.Complex.isLaguerrePolyaI_iff _).mp hLP with hNeg | hPos
    · exact (isTypeIMultiplierSeq_of_isLaguerrePolyaINeg_expGenSeries hsum hNeg).isMultiplierSeq
    · let γ' : ℕ → ℝ := fun k ↦ (-1) ^ k * γ k
      have hsum' : ∀ z : ℂ,
          Summable fun k : ℕ ↦ ((γ' k : ℝ) : ℂ) / (k.factorial : ℂ) * z ^ k := fun z ↦
        (hsum (-z)).congr fun k ↦ by dsimp [γ']; push_cast; rw [neg_eq_neg_one_mul, mul_pow]; ring
      have hLP' : PaperLib.Complex.IsLaguerrePolyaINeg (PaperLib.Complex.expGenSeries γ') := by
        rwa [show PaperLib.Complex.expGenSeries γ' = fun z ↦
            PaperLib.Complex.expGenSeries γ (-z) from
          _root_.funext (PaperLib.Complex.expGenSeries_mul_alternating γ)]
      have hmult' :=
        (isTypeIMultiplierSeq_of_isLaguerrePolyaINeg_expGenSeries hsum' hLP').isMultiplierSeq
      have hinv : (fun k ↦ (-1) ^ k * γ' k) = γ := by
        ext k; dsimp [γ']; rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
      exact hinv ▸ hmult'.mul_alternating

/-- **Pólya–Schur theorem, Part (i) (function form)**: `γ : ℕ → ℝ` is a classical multiplier
sequence if and only if there exists `φ ∈ IsLaguerrePolyaI` such that the exponential
generating series of `γ` sums to `φ z` for every `z : ℂ`. -/
theorem isMultiplierSeq_iff_exists_isLaguerrePolyaI (γ : ℕ → ℝ) :
    IsMultiplierSeq γ ↔
      ∃ φ : ℂ → ℂ, PaperLib.Complex.IsLaguerrePolyaI φ ∧
        ∀ z : ℂ, HasSum (fun k : ℕ ↦ ((γ k : ℝ) : ℂ) / (k.factorial : ℂ) * z ^ k) (φ z) := by
  rw [isMultiplierSeq_iff_expGenSeries]
  refine ⟨fun ⟨hsum, hLP⟩ ↦ ⟨PaperLib.Complex.expGenSeries γ, hLP, fun z ↦ (hsum z).hasSum⟩,
    fun ⟨φ, hLP, hhas⟩ ↦ ⟨fun z ↦ (hhas z).summable, ?_⟩⟩
  rwa [show PaperLib.Complex.expGenSeries γ = φ from _root_.funext fun z ↦ (hhas z).tsum_eq]

/-- The exponential generating series of any multiplier sequence converges everywhere on `ℂ`. -/
theorem IsMultiplierSeq.summable_expGenSeries {γ : ℕ → ℝ} (hγ : IsMultiplierSeq γ) (z : ℂ) :
    Summable fun k : ℕ ↦ ((γ k : ℝ) : ℂ) / (k.factorial : ℂ) * z ^ k :=
  ((isMultiplierSeq_iff_expGenSeries γ).mp hγ).1 z

/-- The exponential generating function of any multiplier sequence lies in
`PaperLib.Complex.IsLaguerrePolyaI`. -/
theorem IsMultiplierSeq.isLaguerrePolyaI_expGenSeries {γ : ℕ → ℝ} (hγ : IsMultiplierSeq γ) :
    PaperLib.Complex.IsLaguerrePolyaI (PaperLib.Complex.expGenSeries γ) :=
  ((isMultiplierSeq_iff_expGenSeries γ).mp hγ).2

/-- **Pólya–Schur theorem, Part (ii) (TFAE)**: for a classical multiplier sequence `γ : ℕ → ℝ`, the
following are equivalent:
1. `PaperLib.Complex.expGenSeries γ` lies in `PaperLib.Complex.IsLaguerrePolyaINeg`;
2. `γ` is sign-consistent (`(∀ k, 0 ≤ γ k) ∨ (∀ k, γ k ≤ 0)`);
3. `γ` is a Type I multiplier sequence (`IsTypeIMultiplierSeq γ`);
4. `multiplierTransform γ` preserves `PaperLib.Polynomial.IsNonposRoots`;
5. `multiplierTransform γ` preserves splitting polynomials with nonnegative roots. -/
theorem IsMultiplierSeq.tfae_isTypeIMultiplierSeq {γ : ℕ → ℝ} (hγ : IsMultiplierSeq γ) :
    List.TFAE
      [PaperLib.Complex.IsLaguerrePolyaINeg (PaperLib.Complex.expGenSeries γ),
       (∀ k, 0 ≤ γ k) ∨ (∀ k, γ k ≤ 0),
       IsTypeIMultiplierSeq γ,
       ∀ p : ℝ[X], IsNonposRoots p → IsNonposRoots (multiplierTransform γ p),
       ∀ p : ℝ[X], p.Splits → (∀ r ∈ p.roots, 0 ≤ r) →
         (multiplierTransform γ p).Splits ∧ ∀ r ∈ (multiplierTransform γ p).roots, 0 ≤ r] := by
  have hsum := hγ.summable_expGenSeries
  have hre := PaperLib.Complex.isRealEntire_expGenSeries_of_summable hsum
  tfae_have 1 → 2 := fun h1 ↦ by
    simpa [PaperLib.Complex.iteratedDeriv_expGenSeries_zero hsum] using
      h1.iteratedDeriv_zero_re_same_sign
  tfae_have 2 → 1 := fun h2 ↦ by
    rw [PaperLib.Complex.isLaguerrePolyaINeg_iff_forall_isNonposRoots_jensenPoly hre]
    intro n; rw [PaperLib.Complex.jensenPoly_expGenSeries hsum n]
    refine isNonposRoots_of_splits_of_coeff_same_sign (hγ _ (splits_one_add_X_pow n)) ?_
    rcases h2 with hpos | hneg
    · left; intro k; rw [coeff_multiplierTransform, coeff_one_add_X_pow]
      exact mul_nonneg (hpos k) (Nat.cast_nonneg _)
    · right; intro k; rw [coeff_multiplierTransform, coeff_one_add_X_pow]
      exact mul_nonpos_of_nonpos_of_nonneg (hneg k) (Nat.cast_nonneg _)
  tfae_have 1 → 3 := fun h1 ↦
    isTypeIMultiplierSeq_of_isLaguerrePolyaINeg_expGenSeries hsum h1
  tfae_have 3 → 4 := fun h3 ↦ h3.2
  tfae_have 4 → 5 := fun h4 p hp hr ↦ by
    rw [← isNonposRoots_comp_neg_iff, ← multiplierTransform_comp_neg_X]
    exact h4 _ ((isNonposRoots_comp_neg_iff p).mpr ⟨hp, hr⟩)
  tfae_have 5 → 4 := fun h5 p hp ↦ by
    have hinv : (p.comp (-X)).comp (-X) = p := by simp [comp_assoc]
    have hq := (isNonposRoots_comp_neg_iff (p.comp (-X))).mp (hinv.symm ▸ hp)
    have hout := (isNonposRoots_comp_neg_iff _).mpr (h5 _ hq.1 hq.2)
    rwa [← multiplierTransform_comp_neg_X, hinv] at hout
  tfae_have 4 → 1 := fun h4 ↦ by
    rw [PaperLib.Complex.isLaguerrePolyaINeg_iff_forall_isNonposRoots_jensenPoly hre]
    intro n; rw [PaperLib.Complex.jensenPoly_expGenSeries hsum n]
    exact h4 _ (isNonposRoots_one_add_X_pow n)
  tfae_finish

/-- For a multiplier sequence `γ`, `expGenSeries γ ∈ IsLaguerrePolyaINeg` if and
only if `γ` is sign-consistent. -/
theorem IsMultiplierSeq.isLaguerrePolyaINeg_expGenSeries_iff_same_sign {γ : ℕ → ℝ}
    (hγ : IsMultiplierSeq γ) :
    PaperLib.Complex.IsLaguerrePolyaINeg (PaperLib.Complex.expGenSeries γ) ↔
      ((∀ k, 0 ≤ γ k) ∨ (∀ k, γ k ≤ 0)) := hγ.tfae_isTypeIMultiplierSeq.out 1 2

/-- For a multiplier sequence `γ`, `IsTypeIMultiplierSeq γ` holds if and only if
`PaperLib.Complex.expGenSeries γ ∈ PaperLib.Complex.IsLaguerrePolyaINeg`. -/
theorem IsMultiplierSeq.isTypeIMultiplierSeq_iff_isLaguerrePolyaINeg_expGenSeries {γ : ℕ → ℝ}
    (hγ : IsMultiplierSeq γ) :
    IsTypeIMultiplierSeq γ ↔
      PaperLib.Complex.IsLaguerrePolyaINeg (PaperLib.Complex.expGenSeries γ) :=
  hγ.tfae_isTypeIMultiplierSeq.out 3 1

/-- For a multiplier sequence `γ`, `IsTypeIMultiplierSeq γ` holds if and only if `γ` is
sign-consistent. -/
theorem IsMultiplierSeq.isTypeIMultiplierSeq_iff_same_sign {γ : ℕ → ℝ} (hγ : IsMultiplierSeq γ) :
    IsTypeIMultiplierSeq γ ↔ ((∀ k, 0 ≤ γ k) ∨ (∀ k, γ k ≤ 0)) :=
  hγ.tfae_isTypeIMultiplierSeq.out 3 2

/-- For a multiplier sequence `γ`, `IsTypeIMultiplierSeq γ` holds if and only if
`multiplierTransform γ` preserves `PaperLib.Polynomial.IsNonposRoots`. -/
theorem IsMultiplierSeq.isTypeIMultiplierSeq_iff_forall_isNonposRoots {γ : ℕ → ℝ}
    (hγ : IsMultiplierSeq γ) :
    IsTypeIMultiplierSeq γ ↔
      ∀ p : ℝ[X], IsNonposRoots p → IsNonposRoots (multiplierTransform γ p) :=
  hγ.tfae_isTypeIMultiplierSeq.out 3 4

/-- For a multiplier sequence `γ`, `IsTypeIMultiplierSeq γ` holds if and only if
`multiplierTransform γ` preserves splitting polynomials with nonnegative roots. -/
theorem IsMultiplierSeq.isTypeIMultiplierSeq_iff_forall_nonneg_roots {γ : ℕ → ℝ}
    (hγ : IsMultiplierSeq γ) :
    IsTypeIMultiplierSeq γ ↔
      ∀ p : ℝ[X], p.Splits → (∀ r ∈ p.roots, 0 ≤ r) →
        (multiplierTransform γ p).Splits ∧ ∀ r ∈ (multiplierTransform γ p).roots, 0 ≤ r :=
  hγ.tfae_isTypeIMultiplierSeq.out 3 5

/-- Every nonnegative classical multiplier sequence is a Type I multiplier sequence. -/
theorem IsMultiplierSeq.isTypeIMultiplierSeq_of_nonneg {γ : ℕ → ℝ} (hγ : IsMultiplierSeq γ)
    (hpos : ∀ k, 0 ≤ γ k) : IsTypeIMultiplierSeq γ :=
  hγ.isTypeIMultiplierSeq_iff_same_sign.mpr (Or.inl hpos)

/-- Every nonpositive classical multiplier sequence is a Type I multiplier sequence. -/
theorem IsMultiplierSeq.isTypeIMultiplierSeq_of_nonpos {γ : ℕ → ℝ} (hγ : IsMultiplierSeq γ)
    (hneg : ∀ k, γ k ≤ 0) : IsTypeIMultiplierSeq γ :=
  hγ.isTypeIMultiplierSeq_iff_same_sign.mpr (Or.inr hneg)

/-- **Pólya–Schur characterization of Type I multiplier sequences**: `γ : ℕ → ℝ` is a Type I
multiplier sequence if and only if its exponential generating series converges on all of `ℂ` and
defines a function in `PaperLib.Complex.IsLaguerrePolyaINeg`. -/
theorem isTypeIMultiplierSeq_iff_expGenSeries (γ : ℕ → ℝ) :
    IsTypeIMultiplierSeq γ ↔
      (∀ z : ℂ, Summable fun k : ℕ ↦ ((γ k : ℝ) : ℂ) / (k.factorial : ℂ) * z ^ k) ∧
        PaperLib.Complex.IsLaguerrePolyaINeg (PaperLib.Complex.expGenSeries γ) :=
  ⟨fun hγ ↦ ⟨hγ.isMultiplierSeq.summable_expGenSeries,
      hγ.isMultiplierSeq.isTypeIMultiplierSeq_iff_isLaguerrePolyaINeg_expGenSeries.mp hγ⟩,
   fun ⟨hsum, hLP⟩ ↦ isTypeIMultiplierSeq_of_isLaguerrePolyaINeg_expGenSeries hsum hLP⟩

/-- **Pólya–Schur characterization of Type I multiplier sequences (function form)**: `γ : ℕ → ℝ` is
a Type I multiplier sequence if and only if there exists `φ ∈ IsLaguerrePolyaINeg` such that
the exponential generating series of `γ` sums to `φ z` for every `z : ℂ`. -/
theorem isTypeIMultiplierSeq_iff_exists_isLaguerrePolyaINeg (γ : ℕ → ℝ) :
    IsTypeIMultiplierSeq γ ↔
      ∃ φ : ℂ → ℂ, PaperLib.Complex.IsLaguerrePolyaINeg φ ∧
        ∀ z : ℂ, HasSum (fun k : ℕ ↦ ((γ k : ℝ) : ℂ) / (k.factorial : ℂ) * z ^ k) (φ z) := by
  rw [isTypeIMultiplierSeq_iff_expGenSeries]
  refine ⟨fun ⟨hsum, hLP⟩ ↦ ⟨PaperLib.Complex.expGenSeries γ, hLP, fun z ↦ (hsum z).hasSum⟩,
    fun ⟨φ, hLP, hhas⟩ ↦ ⟨fun z ↦ (hhas z).summable, ?_⟩⟩
  rwa [show PaperLib.Complex.expGenSeries γ = φ from _root_.funext fun z ↦ (hhas z).tsum_eq]

/-- `IsTypeIMultiplierSeq γ` is equivalent to `IsMultiplierSeq γ` together with sign-consistency.
-/
theorem isTypeIMultiplierSeq_iff_isMultiplierSeq_and_same_sign (γ : ℕ → ℝ) :
    IsTypeIMultiplierSeq γ ↔
      IsMultiplierSeq γ ∧ ((∀ k, 0 ≤ γ k) ∨ (∀ k, γ k ≤ 0)) :=
  ⟨fun hγ ↦ ⟨hγ.isMultiplierSeq, hγ.isMultiplierSeq.isTypeIMultiplierSeq_iff_same_sign.mp hγ⟩,
   fun ⟨hγ, hsign⟩ ↦ hγ.isTypeIMultiplierSeq_iff_same_sign.mpr hsign⟩

/-- Every Type I multiplier sequence is sign-consistent. -/
theorem IsTypeIMultiplierSeq.same_sign {γ : ℕ → ℝ} (hγ : IsTypeIMultiplierSeq γ) :
    (∀ k, 0 ≤ γ k) ∨ (∀ k, γ k ≤ 0) :=
  (isTypeIMultiplierSeq_iff_isMultiplierSeq_and_same_sign γ).mp hγ |>.2

end PolyaSchur

end PaperLib.Polynomial

/-! ### 4. Concrete witnesses and non-examples -/

namespace PaperLib.Complex

open _root_.Complex

section Examples

private lemma hasSum_exp_div_factorial (w : ℂ) :
    HasSum (fun k : ℕ ↦ w ^ k / (k.factorial : ℂ)) (Complex.exp w) := by
  have hts := Complex.hasSum_taylorSeries_of_entire Complex.differentiable_exp 0 w
  have hid : ∀ k : ℕ, iteratedDeriv k Complex.exp 0 = 1 := fun k ↦ by
    have hk : iteratedDeriv k Complex.exp = Complex.exp := by
      induction k with
      | zero => simp
      | succ k ih => rw [iteratedDeriv_succ, ih, Complex.deriv_exp]
    rw [hk, Complex.exp_zero]
  refine hts.congr_fun fun k ↦ ?_
  rw [hid k, sub_zero, smul_eq_mul, smul_eq_mul, mul_one, div_eq_inv_mul]

/-- The exponential generating function of the geometric sequence `fun k ↦ r ^ k` (`r : ℝ`) is
`z ↦ Complex.exp ((r : ℂ) * z)`. -/
theorem expGenSeries_pow (r : ℝ) (z : ℂ) :
    expGenSeries (fun k ↦ r ^ k) z = Complex.exp ((r : ℂ) * z) := by
  refine ((hasSum_exp_div_factorial ((r : ℂ) * z)).congr_fun fun k ↦ ?_).tsum_eq
  push_cast; rw [mul_pow]; ring

private lemma hasSum_expGenSeries_add_id (α : ℝ) (z : ℂ) :
    HasSum (fun k : ℕ ↦ (((α + (k : ℝ) : ℝ) : ℂ) / (k.factorial : ℂ)) * z ^ k)
      (((α : ℂ) + z) * Complex.exp z) := by
  have h1 : HasSum (fun k : ℕ ↦ ((α : ℂ) / (k.factorial : ℂ)) * z ^ k)
      ((α : ℂ) * Complex.exp z) :=
    ((hasSum_exp_div_factorial z).mul_left (α : ℂ)).congr_fun fun k ↦ by ring
  have h2_shift : HasSum
      (fun k : ℕ ↦ (((k + 1 : ℕ) : ℂ) / ((k + 1).factorial : ℂ)) * z ^ (k + 1))
      (z * Complex.exp z) := by
    refine ((hasSum_exp_div_factorial z).mul_left z).congr_fun fun k ↦ ?_
    have hk1_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]; field_simp [hk1_ne]
  have h2 : HasSum (fun k : ℕ ↦ ((k : ℂ) / (k.factorial : ℂ)) * z ^ k) (z * Complex.exp z) := by
    rw [← hasSum_nat_add_iff' 1]; simpa using h2_shift
  rw [add_mul]
  refine (h1.add h2).congr_fun fun k ↦ ?_
  rw [Complex.ofReal_add, Complex.ofReal_natCast]; ring

/-- The exponential generating function of `fun k ↦ α + (k : ℝ)` is
`z ↦ ((α : ℂ) + z) * Complex.exp z`. -/
theorem expGenSeries_add_id (α : ℝ) (z : ℂ) :
    expGenSeries (fun k ↦ α + (k : ℝ)) z = ((α : ℂ) + z) * Complex.exp z :=
  (hasSum_expGenSeries_add_id α z).tsum_eq

end Examples

end PaperLib.Complex

namespace PaperLib.Polynomial

open _root_.Polynomial

section Examples

/-- For every `r : ℝ`, the geometric sequence `fun k ↦ r ^ k` is a classical multiplier sequence. -/
theorem isMultiplierSeq_pow (r : ℝ) : IsMultiplierSeq (fun k ↦ r ^ k) := by
  rw [isMultiplierSeq_iff_exists_isLaguerrePolyaI]
  refine ⟨fun z ↦ Complex.exp ((r : ℂ) * z),
    PaperLib.Complex.isLaguerrePolyaI_exp_mul r, fun z ↦ ?_⟩
  refine (PaperLib.Complex.hasSum_exp_div_factorial ((r : ℂ) * z)).congr_fun fun k ↦ ?_
  push_cast; rw [mul_pow]; ring

/-- For `0 ≤ r`, the geometric sequence `fun k ↦ r ^ k` is a Type I multiplier sequence. -/
theorem isTypeIMultiplierSeq_pow {r : ℝ} (hr : 0 ≤ r) :
    IsTypeIMultiplierSeq (fun k ↦ r ^ k) :=
  (isMultiplierSeq_pow r).isTypeIMultiplierSeq_of_nonneg fun k ↦ pow_nonneg hr k

/-- The geometric sequence `fun k ↦ r ^ k` is a Type I multiplier sequence if and only if
`0 ≤ r`. -/
theorem isTypeIMultiplierSeq_pow_iff (r : ℝ) :
    IsTypeIMultiplierSeq (fun k ↦ r ^ k) ↔ 0 ≤ r := by
  refine ⟨fun h ↦ ?_, isTypeIMultiplierSeq_pow⟩
  rcases h.same_sign with hpos | hneg
  · simpa using hpos 1
  · exfalso; linarith [show (1 : ℝ) ≤ 0 by simpa using hneg 0]

/-- The sequence `fun k ↦ α + (k : ℝ)` acts on polynomials via `p ↦ C α * p + X * p.derivative`. -/
theorem multiplierTransform_add_id (α : ℝ) (p : ℝ[X]) :
    multiplierTransform (fun k ↦ α + (k : ℝ)) p = C α * p + X * p.derivative := by
  ext k; cases k with
  | zero => simp
  | succ k =>
    rw [coeff_multiplierTransform, coeff_add, coeff_C_mul, coeff_X_mul, coeff_derivative,
      Nat.cast_add, Nat.cast_one]; ring

/-- For `0 ≤ α`, the arithmetic sequence `fun k ↦ α + (k : ℝ)` is a Type I multiplier sequence. -/
theorem isTypeIMultiplierSeq_add_id {α : ℝ} (hα : 0 ≤ α) :
    IsTypeIMultiplierSeq (fun k ↦ α + (k : ℝ)) := by
  rw [isTypeIMultiplierSeq_iff_exists_isLaguerrePolyaINeg]
  refine ⟨fun z ↦ ((α : ℂ) + z) * Complex.exp z, ?_, PaperLib.Complex.hasSum_expGenSeries_add_id α⟩
  have hlin : PaperLib.Complex.IsLaguerrePolyaINeg (fun z : ℂ ↦ (α : ℂ) + z) := by
    have heq : (fun z : ℂ ↦ (α : ℂ) + z) = fun z : ℂ ↦ aeval z (X + C α) := by
      ext z; simp [add_comm]
    rw [heq]; exact isLaguerrePolyaINeg_aeval (isNonposRoots_X_add_C hα)
  have hexp : PaperLib.Complex.IsLaguerrePolyaINeg Complex.exp := by
    simpa using PaperLib.Complex.isLaguerrePolyaINeg_exp_mul (b := 1) zero_le_one
  exact hlin.mul hexp

/-- For `0 ≤ α`, `fun k ↦ α + (k : ℝ)` is a classical multiplier sequence. -/
theorem isMultiplierSeq_add_id {α : ℝ} (hα : 0 ≤ α) :
    IsMultiplierSeq (fun k ↦ α + (k : ℝ)) :=
  (isTypeIMultiplierSeq_add_id hα).isMultiplierSeq

/-- The harmonic-like sequence `fun k ↦ ((k : ℝ) + 1)⁻¹` is not a multiplier sequence, since it
maps `(1 + X) ^ 2` to `1 + X + (1 / 3) * X ^ 2`, which has negative discriminant `-1 / 3 < 0`. -/
theorem not_isMultiplierSeq_inv_succ :
    ¬ IsMultiplierSeq (fun k ↦ ((k : ℝ) + 1)⁻¹) := by
  intro h
  have hsp := h (X ^ 0 * ((1 + X) ^ 2)) (by simpa using splits_one_add_X_pow 2)
  have hq : ((1 + X) ^ 2 : ℝ[X]) = C 1 + C 2 * X + C 1 * X ^ 2 := by rw [C_1, map_ofNat]; ring
  rw [hq, multiplierTransform_X_pow_mul_quad] at hsp
  have hd := sub_four_mul_nonneg_of_splits_X_pow_mul hsp
  norm_num at hd

end Examples

end PaperLib.Polynomial
