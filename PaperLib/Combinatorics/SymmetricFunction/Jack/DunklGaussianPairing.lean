module

public import PaperLib.Combinatorics.SymmetricFunction.Jack.Dunkl
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.SpecialFunctions.LogCosine
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.MvPolynomial.Deriv

/-!
# Dunkl Laplacian, Heat Operator, and Gaussian Pairing

Develops the polynomial Dunkl Laplacian $\Delta_\theta = \sum_i T_i^2$, the Dunkl heat operator
$e^{t \Delta_\theta}$, the Dunkl evaluation homomorphism, the Gaussian-Dunkl weight
$w_\beta(r) = e^{-\frac{1}{2} \sum_i r_i^2} \prod_{i < j} |r_i - r_j|^\beta$, Dunkl and
Dirichlet integration-by-parts identities, and the positive-definite pairing
$\langle f, g \rangle_{G, \beta}$. All proofs use standard Lean axioms only.

## Main definitions

- `PaperLib.MvPolynomial.dunklLaplacian`: polynomial Dunkl Laplacian $\Delta_\theta = \sum_i T_i^2$.
- `PaperLib.MvPolynomial.dunklHeat`: locally nilpotent Dunkl heat operator $e^{t \Delta_\theta}$.
- `PaperLib.MvPolynomial.evalDunkl`: algebra homomorphism evaluating polynomials in the $T_i$.
- `PaperLib.MvPolynomial.dunklGaussWeight`, `PaperLib.MvPolynomial.dunklGaussConst`,
  `PaperLib.MvPolynomial.dunklGaussInner`: Gaussian-Dunkl weight, normalization, and inner product.

## Main results

- `PaperLib.MvPolynomial.dunklLaplacian_mul_X`, `PaperLib.MvPolynomial.dunklHeat_mul_X`,
  `PaperLib.MvPolynomial.dunklHeat_comp_dunklHeat`: Weyl commutators and heat semigroup law.
- `PaperLib.MvPolynomial.integral_dunklOp_mul_dunklGaussWeight`,
  `PaperLib.MvPolynomial.integral_pderiv_mul_pderiv_dunklGaussWeight`: Dunkl and Dirichlet IBP.
- `PaperLib.MvPolynomial.dunklGaussInner_mul_X`, `PaperLib.MvPolynomial.dunklGaussInner_self_pos`:
  Dunkl adjointness $\langle X_i f, g \rangle_{G, \beta} = \langle f, T_i g \rangle_{G, \beta}$
  and positive definiteness.

## References

- C. F. Dunkl, *Differential-difference operators associated to reflection groups*, Trans. Amer.
  Math. Soc. 311 (1989), 167–183.
- C. F. Dunkl, *Integral kernels with reflection group invariance*, Canad. J. Math. 43 (1991),
  1213–1227.
- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford Univ. Press, 1995.
- M. Rösler, *Generalized Hermite polynomials and the heat equation for Dunkl operators*,
  Commun. Math. Phys. 192 (1998), 519–542.
-/

public section

noncomputable section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

open scoped BigOperators
open MeasureTheory Filter Topology

/-! ### Dunkl Commutators and Laplacian -/

/-- The Dunkl Laplacian $\Delta_\theta = \sum_{i} T_i^2$ on polynomials in `d` variables. -/
def dunklLaplacian {R : Type*} [CommRing R] (d : ℕ) (θ : R) :
    MvPolynomial (Fin d) R →ₗ[R] MvPolynomial (Fin d) R :=
  ∑ i : Fin d, (dunklOp d θ i).comp (dunklOp d θ i)

/-- Definitional expansion of `dunklLaplacian`. -/
theorem dunklLaplacian_def {R : Type*} [CommRing R] (d : ℕ) (θ : R) :
    dunklLaplacian d θ = ∑ i : Fin d, (dunklOp d θ i).comp (dunklOp d θ i) := by rfl

/-- Evaluation of `dunklLaplacian` as a sum of squared Dunkl operators. -/
@[simp]
theorem dunklLaplacian_apply {R : Type*} [CommRing R] (d : ℕ) (θ : R)
    (f : MvPolynomial (Fin d) R) :
    dunklLaplacian d θ f = ∑ i : Fin d, dunklOp d θ i (dunklOp d θ i f) := by
  simp [dunklLaplacian_def]

/-- Diagonal Dunkl-coordinate commutator $[T_i, X_i] f = f + \theta \sum_{k \ne i} s_{ik} f$. -/
theorem dunklOp_mul_X_self {R : Type*} [CommRing R] (d : ℕ) (θ : R) (i : Fin d)
    (f : MvPolynomial (Fin d) R) :
    dunklOp d θ i (X i * f) - X i * dunklOp d θ i f =
      f + θ • ∑ k ∈ Finset.univ.erase i, swapVar i k f := by
  rw [dunklOp_apply, dunklOp_apply, pderiv_mul, pderiv_X_self, one_mul]
  have hdd : ∑ k ∈ Finset.univ.erase i, divDiff i k (X i * f) =
      ∑ k ∈ Finset.univ.erase i, (X i * divDiff i k f + swapVar i k f) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [mul_comm (X i) f, divDiff_mul, divDiff_X_left (Finset.ne_of_mem_erase hk).symm,
        mul_one, mul_comm (divDiff i k f)]
  rw [hdd, Finset.sum_add_distrib, ← Finset.mul_sum, smul_add, mul_add, mul_smul_comm]; abel

/-- Off-diagonal Dunkl-coordinate commutator $[T_i, X_j] f = -\theta s_{ij} f$ for $i \ne j$. -/
theorem dunklOp_mul_X_of_ne {R : Type*} [CommRing R] (d : ℕ) (θ : R) {i j : Fin d}
    (hij : i ≠ j) (f : MvPolynomial (Fin d) R) :
    dunklOp d θ i (X j * f) - X j * dunklOp d θ i f = -(θ • swapVar i j f) := by
  rw [dunklOp_apply, dunklOp_apply, pderiv_mul, pderiv_X_of_ne hij.symm, zero_mul, zero_add]
  have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hsplit : ∑ k ∈ Finset.univ.erase i, divDiff i k (X j * f) =
      ∑ k ∈ Finset.univ.erase i, (X j * divDiff i k f + if k = j then -swapVar i j f else 0) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [mul_comm (X j) f, divDiff_mul, mul_comm (divDiff i k f)]
      split_ifs with hkj
      · subst hkj; rw [divDiff_X_right (Finset.ne_of_mem_erase hk).symm]; ring
      · rw [divDiff_X_of_ne hij.symm (Ne.symm hkj), mul_zero]
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' _ j,
    ite_eq_left_iff.mpr (fun h ↦ absurd hmem h), ← Finset.mul_sum, smul_add, smul_neg,
    mul_add, mul_smul_comm]; abel

/-- Combined Dunkl-coordinate commutator $[T_i, X_j]$. -/
theorem dunklOp_mul_X {R : Type*} [CommRing R] (d : ℕ) (θ : R) (i j : Fin d)
    (f : MvPolynomial (Fin d) R) :
    dunklOp d θ i (X j * f) - X j * dunklOp d θ i f =
      if i = j then f + θ • ∑ k ∈ Finset.univ.erase i, swapVar i k f
      else -(θ • swapVar i j f) := by
  split_ifs with h
  · subst h; exact dunklOp_mul_X_self d θ i f
  · exact dunklOp_mul_X_of_ne d θ h f

/-- The Dunkl Laplacian commutes with every Dunkl operator $T_i$. -/
theorem dunklLaplacian_comm_dunklOp {R : Type*} [CommRing R] (d : ℕ) (θ : R) (i : Fin d)
    (f : MvPolynomial (Fin d) R) :
    dunklLaplacian d θ (dunklOp d θ i f) = dunklOp d θ i (dunklLaplacian d θ f) := by
  simp only [dunklLaplacian_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [dunklOp_comm θ j i f, dunklOp_comm θ j i (dunklOp d θ j f)]

/-- Commutator identity $[\Delta_\theta, X_i] f = 2 T_i f$. -/
theorem dunklLaplacian_mul_X {R : Type*} [CommRing R] (d : ℕ) (θ : R) (i : Fin d)
    (f : MvPolynomial (Fin d) R) :
    dunklLaplacian d θ (X i * f) - X i * dunklLaplacian d θ f =
      (2 : R) • dunklOp d θ i f := by
  simp only [dunklLaplacian_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [show ∀ j : Fin d,
      dunklOp d θ j (dunklOp d θ j (X i * f)) - X i * dunklOp d θ j (dunklOp d θ j f) =
        dunklOp d θ j (dunklOp d θ j (X i * f) - X i * dunklOp d θ j f) +
          (dunklOp d θ j (X i * dunklOp d θ j f) - X i * dunklOp d θ j (dunklOp d θ j f)) from
    fun j ↦ by rw [map_sub]; abel]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag :
      dunklOp d θ i (dunklOp d θ i (X i * f) - X i * dunklOp d θ i f) +
        (dunklOp d θ i (X i * dunklOp d θ i f) - X i * dunklOp d θ i (dunklOp d θ i f)) =
      (2 : R) • dunklOp d θ i f + θ • ∑ k ∈ Finset.univ.erase i,
        (dunklOp d θ i (swapVar i k f) + swapVar i k (dunklOp d θ i f)) := by
    rw [dunklOp_mul_X_self, dunklOp_mul_X_self, map_add, map_smul, map_sum,
      Finset.sum_add_distrib, smul_add, two_smul]; abel
  have hoff :
      ∑ j ∈ Finset.univ.erase i,
        (dunklOp d θ j (dunklOp d θ j (X i * f) - X i * dunklOp d θ j f) +
          (dunklOp d θ j (X i * dunklOp d θ j f) - X i * dunklOp d θ j (dunklOp d θ j f))) =
      -(θ • ∑ k ∈ Finset.univ.erase i,
        (dunklOp d θ i (swapVar i k f) + swapVar i k (dunklOp d θ i f))) := by
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    rw [dunklOp_mul_X_of_ne d θ hji, dunklOp_mul_X_of_ne d θ hji, map_neg, map_smul,
      show dunklOp d θ j (swapVar j i f) = swapVar i j (dunklOp d θ i f) by
        rw [swapVar_comm j i, swapVar_comp_dunklOp, Equiv.swap_apply_left],
      show swapVar j i (dunklOp d θ j f) = dunklOp d θ i (swapVar i j f) by
        rw [swapVar_comm j i, swapVar_comp_dunklOp, Equiv.swap_apply_right], smul_add]; abel
  rw [hdiag, hoff, add_neg_cancel_right]

/-- The Dunkl Laplacian is $S_d$-equivariant under variable permutations. -/
theorem rename_dunklLaplacian {R : Type*} [CommRing R] (d : ℕ) (θ : R)
    (e : Equiv.Perm (Fin d)) (f : MvPolynomial (Fin d) R) :
    rename e (dunklLaplacian d θ f) = dunklLaplacian d θ (rename e f) := by
  simp only [dunklLaplacian_apply, map_sum, rename_dunklOp]
  exact Equiv.sum_comp e (fun i ↦ dunklOp d θ i (dunklOp d θ i (rename e f)))

/-- The Dunkl Laplacian preserves symmetric polynomials. -/
theorem dunklLaplacian_isSymmetric {R : Type*} [CommRing R] (d : ℕ) (θ : R)
    {f : MvPolynomial (Fin d) R} (hf : f.IsSymmetric) :
    (dunklLaplacian d θ f).IsSymmetric := fun e ↦ by rw [rename_dunklLaplacian, hf e]

/-! ### Degree Drop and Polynomial Dunkl Heat Operator -/

/-- The Dunkl Laplacian lowers total degree by at least $2$. -/
theorem totalDegree_dunklLaplacian_le {R : Type*} [CommRing R] (d : ℕ) (θ : R)
    (f : MvPolynomial (Fin d) R) : (dunklLaplacian d θ f).totalDegree ≤ f.totalDegree - 2 := by
  rw [dunklLaplacian_apply]
  refine totalDegree_finsetSum_le fun i _ ↦ ?_
  have := totalDegree_dunklOp_le θ i (dunklOp d θ i f)
  have := totalDegree_dunklOp_le θ i f; omega

/-- The Dunkl Laplacian annihilates polynomials of total degree less than $2$. -/
theorem dunklLaplacian_eq_zero_of_totalDegree_lt_two {R : Type*} [CommRing R] (d : ℕ) (θ : R)
    {f : MvPolynomial (Fin d) R} (hf : f.totalDegree < 2) : dunklLaplacian d θ f = 0 := by
  rw [dunklLaplacian_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hdeg : (dunklOp d θ i f).totalDegree = 0 := by
    have := totalDegree_dunklOp_le θ i f; omega
  exact (show (dunklOp d θ i f).IsHomogeneous 0 from fun m hm ↦ by
    have hle : m.sum (fun _ e ↦ e) ≤ (dunklOp d θ i f).totalDegree :=
      Finset.le_sup (f := fun s : Fin d →₀ ℕ ↦ s.sum fun _ e ↦ e) (mem_support_iff.mpr hm)
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]; omega).dunklOp_zero

/-- The $k$-th power of the Dunkl Laplacian lowers total degree by at least $2k$. -/
theorem totalDegree_dunklLaplacian_pow_le {R : Type*} [CommRing R] (d : ℕ) (θ : R)
    (k : ℕ) (f : MvPolynomial (Fin d) R) :
    (((dunklLaplacian d θ) ^ k) f).totalDegree ≤ f.totalDegree - 2 * k := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have := totalDegree_dunklLaplacian_le d θ (((dunklLaplacian d θ) ^ k) f)
    have := ih f; omega

/-- The $k$-th power of the Dunkl Laplacian annihilates polynomials of degree $< 2k$. -/
theorem dunklLaplacian_pow_eq_zero_of_totalDegree_lt {R : Type*} [CommRing R] (d : ℕ) (θ : R)
    {k : ℕ} {f : MvPolynomial (Fin d) R} (hf : f.totalDegree < 2 * k) :
    ((dunklLaplacian d θ) ^ k) f = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    rw [pow_succ', mul_apply_eq_comp]
    apply dunklLaplacian_eq_zero_of_totalDegree_lt_two
    have := totalDegree_dunklLaplacian_pow_le d θ k f; omega

private lemma dunklHeat_sum_eq_of_le (d : ℕ) (θ t : ℝ) (f : MvPolynomial (Fin d) ℝ)
    {M N : ℕ} (hM : f.totalDegree / 2 < M) (hMN : M ≤ N) :
    ∑ k ∈ Finset.range M, (t ^ k / (k.factorial : ℝ)) • (((dunklLaplacian d θ) ^ k) f) =
      ∑ k ∈ Finset.range N, (t ^ k / (k.factorial : ℝ)) • (((dunklLaplacian d θ) ^ k) f) :=
  Finset.sum_subset (Finset.range_mono hMN) fun k _ hk ↦ by
    rw [Finset.mem_range] at hk
    rw [dunklLaplacian_pow_eq_zero_of_totalDegree_lt d θ (by omega), smul_zero]

/-- The polynomial Dunkl heat operator $e^{t \Delta_\theta} f = \sum_{k \ge 0}
\frac{t^k}{k!} \Delta_\theta^k f$. -/
def dunklHeat (d : ℕ) (θ t : ℝ) : MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ where
  toFun f := ∑ k ∈ Finset.range (f.totalDegree / 2 + 1),
    (t ^ k / (k.factorial : ℝ)) • (((dunklLaplacian d θ) ^ k) f)
  map_add' f g := by
    set N := max ((f + g).totalDegree / 2 + 1)
      (max (f.totalDegree / 2 + 1) (g.totalDegree / 2 + 1))
    rw [dunklHeat_sum_eq_of_le d θ t (f + g) (Nat.lt_succ_self _) (le_max_left _ _),
      dunklHeat_sum_eq_of_le d θ t f (Nat.lt_succ_self _)
        ((le_max_left _ _).trans (le_max_right _ _)),
      dunklHeat_sum_eq_of_le d θ t g (Nat.lt_succ_self _)
        ((le_max_right _ _).trans (le_max_right _ _)), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_add, smul_add]
  map_smul' c f := by
    set N := max ((c • f).totalDegree / 2 + 1) (f.totalDegree / 2 + 1)
    dsimp only [RingHom.id_apply]
    rw [dunklHeat_sum_eq_of_le d θ t (c • f) (Nat.lt_succ_self _) (le_max_left _ _),
      dunklHeat_sum_eq_of_le d θ t f (Nat.lt_succ_self _) (le_max_right _ _), Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_comm]

/-- Definitional expansion of `dunklHeat`. -/
theorem dunklHeat_def (d : ℕ) (θ t : ℝ) (f : MvPolynomial (Fin d) ℝ) :
    dunklHeat d θ t f = ∑ k ∈ Finset.range (f.totalDegree / 2 + 1),
      (t ^ k / (k.factorial : ℝ)) • (((dunklLaplacian d θ) ^ k) f) := by rfl

/-- The Dunkl heat sum is unchanged by increasing the truncation index above $\deg(f)/2$. -/
theorem dunklHeat_eq_sum_of_gt (d : ℕ) (θ t : ℝ) (f : MvPolynomial (Fin d) ℝ)
    {N : ℕ} (hN : f.totalDegree / 2 < N) :
    dunklHeat d θ t f = ∑ k ∈ Finset.range N,
      (t ^ k / (k.factorial : ℝ)) • (((dunklLaplacian d θ) ^ k) f) :=
  dunklHeat_sum_eq_of_le d θ t f (Nat.lt_succ_self _) (Nat.succ_le_of_lt hN)

/-- At time $t = 0$, the Dunkl heat operator is the identity. -/
@[simp]
theorem dunklHeat_zero (d : ℕ) (θ : ℝ) (f : MvPolynomial (Fin d) ℝ) :
    dunklHeat d θ 0 f = f := by
  rw [dunklHeat_def, Finset.sum_range_succ', Finset.sum_eq_zero (fun _ _ ↦ by simp), zero_add]
  simp

/-- The Dunkl heat operator does not increase total degree. -/
theorem totalDegree_dunklHeat_le (d : ℕ) (θ t : ℝ) (f : MvPolynomial (Fin d) ℝ) :
    (dunklHeat d θ t f).totalDegree ≤ f.totalDegree := by
  rw [dunklHeat_def]
  exact totalDegree_finsetSum_le fun k _ ↦ (totalDegree_smul_le _ _).trans
    ((totalDegree_dunklLaplacian_pow_le d θ k f).trans (Nat.sub_le _ _))

private lemma dunklLaplacian_pow_comm_dunklOp {R : Type*} [CommRing R] (d : ℕ) (θ : R)
    (k : ℕ) (i : Fin d) (f : MvPolynomial (Fin d) R) :
    ((dunklLaplacian d θ) ^ k) (dunklOp d θ i f) =
      dunklOp d θ i (((dunklLaplacian d θ) ^ k) f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, dunklLaplacian_comm_dunklOp]

/-- The Dunkl heat operator commutes with every Dunkl operator $T_i$. -/
theorem dunklHeat_comm_dunklOp (d : ℕ) (θ t : ℝ) (i : Fin d) (f : MvPolynomial (Fin d) ℝ) :
    dunklHeat d θ t (dunklOp d θ i f) = dunklOp d θ i (dunklHeat d θ t f) := by
  set N := max ((dunklOp d θ i f).totalDegree / 2 + 1) (f.totalDegree / 2 + 1)
  rw [dunklHeat_eq_sum_of_gt d θ t _ (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)),
    dunklHeat_eq_sum_of_gt d θ t f (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)),
    map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, dunklLaplacian_pow_comm_dunklOp]

private lemma dunklLaplacian_pow_mul_X {R : Type*} [CommRing R] (d : ℕ) (θ : R)
    (k : ℕ) (i : Fin d) (f : MvPolynomial (Fin d) R) :
    ((dunklLaplacian d θ) ^ (k + 1)) (X i * f) =
      X i * ((dunklLaplacian d θ) ^ (k + 1)) f +
        (2 * (k + 1 : ℕ) : R) • dunklOp d θ i (((dunklLaplacian d θ) ^ k) f) := by
  induction k with
  | zero =>
    have h := dunklLaplacian_mul_X d θ i f
    rw [pow_one, pow_zero, one_apply_eq_self]; push_cast; rw [mul_one, ← h]; abel
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_add, map_smul, dunklLaplacian_comm_dunklOp,
      show dunklLaplacian d θ (X i * ((dunklLaplacian d θ) ^ (k + 1)) f) =
          X i * dunklLaplacian d θ (((dunklLaplacian d θ) ^ (k + 1)) f) +
            (2 : R) • dunklOp d θ i (((dunklLaplacian d θ) ^ (k + 1)) f) by
        rw [← dunklLaplacian_mul_X d θ i]; abel,
      pow_succ', mul_apply_eq_comp]; push_cast; rw [add_assoc, ← add_smul]; congr 2; ring

/-- Weyl conjugation identity $e^{t \Delta_\theta}(X_i f) = X_i e^{t \Delta_\theta} f +
2 t T_i e^{t \Delta_\theta} f$. -/
theorem dunklHeat_mul_X (d : ℕ) (θ t : ℝ) (i : Fin d) (f : MvPolynomial (Fin d) ℝ) :
    dunklHeat d θ t (X i * f) =
      X i * dunklHeat d θ t f + (2 * t) • dunklOp d θ i (dunklHeat d θ t f) := by
  set N := max ((X i * f).totalDegree / 2 + 1) (f.totalDegree / 2 + 1)
  rw [dunklHeat_eq_sum_of_gt d θ t (X i * f) (by omega : (X i * f).totalDegree / 2 < N + 1),
    Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, one_apply_eq_self]
  have hsum :
      ∑ k ∈ Finset.range N, (t ^ (k + 1) / ((k + 1).factorial : ℝ)) •
          (((dunklLaplacian d θ) ^ (k + 1)) (X i * f)) =
        (∑ k ∈ Finset.range N, X i * ((t ^ (k + 1) / ((k + 1).factorial : ℝ)) •
          (((dunklLaplacian d θ) ^ (k + 1)) f))) +
        (2 * t) • dunklOp d θ i (dunklHeat d θ t f) := by
    rw [dunklHeat_eq_sum_of_gt d θ t f (by omega : f.totalDegree / 2 < N),
      map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dunklLaplacian_pow_mul_X, smul_add, mul_smul_comm, map_smul, smul_smul, smul_smul]
    congr 2; rw [Nat.factorial_succ, pow_succ]; push_cast
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hsum, ← Finset.mul_sum, show X i * dunklHeat d θ t f =
      X i * (∑ k ∈ Finset.range N, (t ^ (k + 1) / ((k + 1).factorial : ℝ)) •
        (((dunklLaplacian d θ) ^ (k + 1)) f)) + X i * f by
    conv_lhs =>
      rw [dunklHeat_eq_sum_of_gt d θ t f (by omega : f.totalDegree / 2 < N + 1),
        Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, one_apply_eq_self,
      mul_add]]; abel

/-- Semigroup law $e^{s \Delta_\theta} \circ e^{t \Delta_\theta} = e^{(s + t) \Delta_\theta}$. -/
theorem dunklHeat_comp_dunklHeat (d : ℕ) (θ s t : ℝ) (f : MvPolynomial (Fin d) ℝ) :
    dunklHeat d θ s (dunklHeat d θ t f) = dunklHeat d θ (s + t) f := by
  set N := f.totalDegree / 2 + 1
  have hN : (dunklHeat d θ t f).totalDegree / 2 < N := by
    have := totalDegree_dunklHeat_le d θ t f; omega
  rw [dunklHeat_eq_sum_of_gt d θ s (dunklHeat d θ t f) hN,
    dunklHeat_eq_sum_of_gt d θ t f (Nat.lt_succ_self _),
    dunklHeat_eq_sum_of_gt d θ (s + t) f (Nat.lt_succ_self _)]
  have hinner : ∀ j ∈ Finset.range N,
      (s ^ j / (j.factorial : ℝ)) • (((dunklLaplacian d θ) ^ j)
        (∑ k ∈ Finset.range N, (t ^ k / (k.factorial : ℝ)) • (((dunklLaplacian d θ) ^ k) f))) =
      ∑ k ∈ Finset.range N, ((s ^ j / (j.factorial : ℝ)) * (t ^ k / (k.factorial : ℝ))) •
        (((dunklLaplacian d θ) ^ (j + k)) f) := fun j _ ↦ by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_smul, ← mul_apply_eq_comp, ← pow_add]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_product',
    (Finset.sum_subset (s₁ := (Finset.range N).biUnion Finset.antidiagonal)
      (s₂ := Finset.range N ×ˢ Finset.range N) (fun p hp ↦ by
        rcases Finset.mem_biUnion.mp hp with ⟨m, hm, hpm⟩
        rw [Finset.mem_range] at hm; rw [Finset.mem_antidiagonal] at hpm
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩)
      (fun p _ hnot ↦ by
        have hge : N ≤ p.1 + p.2 := by
          by_contra hlt; push Not at hlt
          exact hnot (Finset.mem_biUnion.mpr ⟨p.1 + p.2, Finset.mem_range.mpr hlt,
            Finset.mem_antidiagonal.mpr rfl⟩)
        rw [dunklLaplacian_pow_eq_zero_of_totalDegree_lt d θ (by omega), smul_zero])).symm,
    Finset.sum_biUnion (fun m₁ _ m₂ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((Finset.mem_antidiagonal.mp h1).symm.trans (Finset.mem_antidiagonal.mp h2)))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show ∑ p ∈ Finset.antidiagonal m,
      ((s ^ p.1 / (p.1.factorial : ℝ)) * (t ^ p.2 / (p.2.factorial : ℝ))) •
        (((dunklLaplacian d θ) ^ (p.1 + p.2)) f) =
      (∑ p ∈ Finset.antidiagonal m,
        (s ^ p.1 / (p.1.factorial : ℝ)) * (t ^ p.2 / (p.2.factorial : ℝ))) •
        (((dunklLaplacian d θ) ^ m) f) by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [Finset.mem_antidiagonal.mp hp]]
  congr 1
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k ↦ (s ^ j / (j.factorial : ℝ)) * (t ^ k / (k.factorial : ℝ))), add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hchoose : (m.choose j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ) =
      (m.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  have : (j.factorial : ℝ) ≠ 0 := by positivity
  have : ((m - j).factorial : ℝ) ≠ 0 := by positivity
  have : (m.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hjm).ne'
  rw [← hchoose]; field_simp

private lemma rename_dunklLaplacian_pow {R : Type*} [CommRing R] (d : ℕ) (θ : R)
    (e : Equiv.Perm (Fin d)) (k : ℕ) (f : MvPolynomial (Fin d) R) :
    rename e (((dunklLaplacian d θ) ^ k) f) = ((dunklLaplacian d θ) ^ k) (rename e f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, rename_dunklLaplacian, ih]

/-- The Dunkl heat operator is $S_d$-equivariant under variable permutations. -/
theorem rename_dunklHeat (d : ℕ) (θ t : ℝ) (e : Equiv.Perm (Fin d))
    (f : MvPolynomial (Fin d) ℝ) :
    rename e (dunklHeat d θ t f) = dunklHeat d θ t (rename e f) := by
  set N := max (f.totalDegree / 2 + 1) ((rename e f).totalDegree / 2 + 1)
  rw [dunklHeat_eq_sum_of_gt d θ t f (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)),
    dunklHeat_eq_sum_of_gt d θ t (rename e f)
      (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)), map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, rename_dunklLaplacian_pow]

/-- The Dunkl heat operator preserves symmetric polynomials. -/
theorem dunklHeat_isSymmetric (d : ℕ) (θ t : ℝ) {f : MvPolynomial (Fin d) ℝ}
    (hf : f.IsSymmetric) : (dunklHeat d θ t f).IsSymmetric := fun e ↦ by
  rw [rename_dunklHeat, hf e]

/-! ### Polynomial Evaluation in Commuting Dunkl Operators -/

private def dunklAlg {R : Type*} [CommRing R] (d : ℕ) (θ : R) :
    Subalgebra R (Module.End R (MvPolynomial (Fin d) R)) :=
  Algebra.adjoin R (Set.range (dunklOp d θ))

private lemma dunklAlg_mul_comm {R : Type*} [CommRing R] (d : ℕ) (θ : R)
    {x y : Module.End R (MvPolynomial (Fin d) R)}
    (hx : x ∈ dunklAlg d θ) (hy : y ∈ dunklAlg d θ) : x * y = y * x := by
  refine Algebra.adjoin_induction ?_ (fun r ↦ Algebra.commutes r y)
    (fun _ _ _ _ ha hb ↦ by rw [add_mul, mul_add, ha, hb])
    (fun _ _ _ _ ha hb ↦ by rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]) hx
  rintro _ ⟨i, rfl⟩
  refine Algebra.adjoin_induction ?_ (fun r ↦ (Algebra.commutes r (dunklOp d θ i)).symm)
    (fun _ _ _ _ ha hb ↦ by rw [mul_add, add_mul, ha, hb])
    (fun _ _ _ _ ha hb ↦ by rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]) hy
  rintro _ ⟨j, rfl⟩; exact LinearMap.ext fun f ↦ dunklOp_comm θ i j f

private local instance instCommRingDunklAlg {R : Type*} [CommRing R] (d : ℕ) (θ : R) :
    CommRing (dunklAlg d θ) :=
  { (inferInstance : Ring (dunklAlg d θ)) with
    mul_comm := fun a b ↦ Subtype.ext (dunklAlg_mul_comm d θ a.2 b.2) }

/-- Algebra homomorphism evaluating a multivariate polynomial in the commuting Dunkl
operators $T_1, \dots, T_d$. -/
def evalDunkl {R : Type*} [CommRing R] (d : ℕ) (θ : R) :
    MvPolynomial (Fin d) R →ₐ[R] Module.End R (MvPolynomial (Fin d) R) :=
  (dunklAlg d θ).val.comp (MvPolynomial.aeval fun i : Fin d ↦
    (⟨dunklOp d θ i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : dunklAlg d θ))

/-- Evaluation of `evalDunkl` on a coordinate indeterminate $X_i$. -/
@[simp]
theorem evalDunkl_X {R : Type*} [CommRing R] (d : ℕ) (θ : R) (i : Fin d) :
    evalDunkl d θ (X i) = dunklOp d θ i := by simp [evalDunkl]

/-- Evaluation of `evalDunkl` on a scalar polynomial $C(r)$. -/
theorem evalDunkl_C {R : Type*} [CommRing R] (d : ℕ) (θ : R) (r : R) :
    evalDunkl d θ (C r) = algebraMap R (Module.End R (MvPolynomial (Fin d) R)) r := by
  simp [evalDunkl]

/-! ### Dunkl-Gaussian Weight, Integrability, and Normalization Constant -/

private lemma eval_smul_real {d : ℕ} (r : Fin d → ℝ) (c : ℝ) (f : MvPolynomial (Fin d) ℝ) :
    eval r (c • f) = c * eval r f := by rw [smul_eq_C_mul, map_mul, eval_C]

private lemma continuous_eval_mv (d : ℕ) (f : MvPolynomial (Fin d) ℝ) :
    Continuous (fun r : Fin d → ℝ ↦ eval r f) := by
  rw [show (fun r : Fin d → ℝ ↦ eval r f) =
    fun r : Fin d → ℝ ↦ ∑ m ∈ f.support, f.coeff m * ∏ k : Fin d, r k ^ m k by ext r; rw [eval_eq']]
  fun_prop

/-- The Dunkl-Gaussian weight $w_\beta(r) = e^{-\frac{1}{2} \sum_i r_i^2}
\prod_{i < j} |r_i - r_j|^\beta$ on $\mathbb{R}^d$. -/
def dunklGaussWeight (d : ℕ) (β : ℕ) (r : Fin d → ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin d, (r i) ^ 2) *
    ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, |r i - r j| ^ β

/-- Definitional expansion of `dunklGaussWeight`. -/
theorem dunklGaussWeight_def (d : ℕ) (β : ℕ) (r : Fin d → ℝ) :
    dunklGaussWeight d β r = Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin d, (r i) ^ 2) *
      ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, |r i - r j| ^ β := by rfl

/-- The Dunkl-Gaussian weight is everywhere nonnegative. -/
theorem dunklGaussWeight_nonneg (d : ℕ) (β : ℕ) (r : Fin d → ℝ) :
    0 ≤ dunklGaussWeight d β r := by rw [dunklGaussWeight_def]; positivity

private lemma continuous_dunklGaussWeight (d : ℕ) (β : ℕ) :
    Continuous (dunklGaussWeight d β) := by unfold dunklGaussWeight; fun_prop

private lemma prod_Ioi_sq_eq_prod_erase {d : ℕ} (φ : Fin d → Fin d → ℝ)
    (hφ : ∀ i j, φ i j = φ j i) :
    (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, φ i j) ^ 2 =
      ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, φ i j := by
  have hIio : ∏ i : Fin d, ∏ j ∈ Finset.Iio i, φ i j =
      ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, φ i j := by
    rw [show ∏ i : Fin d, ∏ j ∈ Finset.Iio i, φ i j =
        ∏ i : Fin d, ∏ j : Fin d, if j < i then φ i j else 1 from
        Finset.prod_congr rfl fun i _ ↦ by rw [← Finset.prod_filter]; congr 1; ext j; simp,
      show ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, φ i j =
        ∏ i : Fin d, ∏ j : Fin d, if i < j then φ i j else 1 from
        Finset.prod_congr rfl fun i _ ↦ by rw [← Finset.prod_filter]; congr 1; ext j; simp,
      Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs <;> [exact hφ i j; rfl]
  rw [sq]; conv_lhs => arg 1; rw [← hIio]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)),
    show Finset.Iio i ∪ Finset.Ioi i = Finset.univ.erase i by
      ext j; simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi, Finset.mem_erase,
        Finset.mem_univ, and_true]; exact ne_iff_lt_or_gt.symm]

private lemma eq_of_sq_eq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by nlinarith [sq_nonneg (a - b)]

/-- The Dunkl-Gaussian weight is invariant under coordinate permutations. -/
theorem dunklGaussWeight_comp_perm (d : ℕ) (β : ℕ) (e : Equiv.Perm (Fin d)) (r : Fin d → ℝ) :
    dunklGaussWeight d β (r ∘ e) = dunklGaussWeight d β r := by
  rw [dunklGaussWeight_def, dunklGaussWeight_def]; congr 1
  · congr 2; exact Equiv.sum_comp e (fun i ↦ (r i) ^ 2)
  · simp only [Function.comp_apply]
    refine eq_of_sq_eq_of_nonneg (by positivity) (by positivity) ?_
    rw [prod_Ioi_sq_eq_prod_erase (fun i j ↦ |r (e i) - r (e j)| ^ β)
          (fun _ _ ↦ by rw [abs_sub_comm]),
        prod_Ioi_sq_eq_prod_erase (fun i j ↦ |r i - r j| ^ β) (fun _ _ ↦ by rw [abs_sub_comm])]
    simp_rw [show ∀ i : Fin d, ∏ j ∈ Finset.univ.erase i, |r (e i) - r (e j)| ^ β =
        ∏ j ∈ Finset.univ.erase (e i), |r (e i) - r j| ^ β from fun i ↦
      Finset.prod_bij (fun j _ ↦ e j)
        (fun j hj ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ Finset.ne_of_mem_erase hj (e.injective h), Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun k hk ↦ ⟨e.symm k, Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase hk
          (by simpa using congrArg e h), Finset.mem_univ _⟩, e.apply_symm_apply k⟩)
        (fun _ _ ↦ rfl)]
    exact Equiv.prod_comp e (fun i ↦ ∏ j ∈ Finset.univ.erase i, |r i - r j| ^ β)

private lemma one_add_abs_pow_le (M : ℕ) (x : ℝ) :
    (1 + |x|) ^ M ≤ (2 : ℝ) ^ M * (1 + |x| ^ M) := by
  by_cases hx : |x| ≤ 1
  · calc (1 + |x|) ^ M ≤ (1 + 1 : ℝ) ^ M := by gcongr
      _ = (2 : ℝ) ^ M * 1 := by ring
      _ ≤ (2 : ℝ) ^ M * (1 + |x| ^ M) := by gcongr; linarith [pow_nonneg (abs_nonneg x) M]
  · push Not at hx
    calc (1 + |x|) ^ M ≤ (|x| + |x|) ^ M := by gcongr
      _ = (2 : ℝ) ^ M * |x| ^ M := by rw [← two_mul, mul_pow]
      _ ≤ (2 : ℝ) ^ M * (1 + |x| ^ M) := by gcongr; linarith

private lemma abs_sub_pow_le_one_add (β : ℕ) (x y : ℝ) :
    |x - y| ^ β ≤ ((1 + |x|) * (1 + |y|)) ^ β :=
  pow_le_pow_left₀ (abs_nonneg _)
    ((abs_sub _ _).trans (by nlinarith [abs_nonneg x, abs_nonneg y])) β

private lemma abs_sub_pow_pred_le_one_add (β : ℕ) (x y : ℝ) :
    |x - y| ^ (β - 1) ≤ ((1 + |x|) * (1 + |y|)) ^ β :=
  (abs_sub_pow_le_one_add (β - 1) x y).trans
    (pow_le_pow_right₀ (by nlinarith [abs_nonneg x, abs_nonneg y]) (Nat.sub_le β 1))

private lemma integrable_one_add_abs_pow_mul_exp_neg_half_sq (M : ℕ) :
    Integrable (fun x : ℝ ↦ (1 + |x|) ^ M * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
  have h0 : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    simpa using Real.integrable_abs_pow_mul_exp_neg_mul_sq 0 (b := (1 / 2 : ℝ)) (by positivity)
  have hM := Real.integrable_abs_pow_mul_exp_neg_mul_sq M (b := (1 / 2 : ℝ)) (by positivity)
  refine ((h0.add hM).const_mul ((2 : ℝ) ^ M)).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  dsimp only [Pi.add_apply]
  exact (mul_le_mul_of_nonneg_right (one_add_abs_pow_le M x) (Real.exp_pos _).le).trans_eq (by ring)

private lemma integrable_pi_prod_of_integrable :
    ∀ {d : ℕ} (φ : Fin d → ℝ → ℝ), (∀ k : Fin d, Integrable (φ k)) →
      Integrable (fun r : Fin d → ℝ ↦ ∏ k : Fin d, φ k (r k))
  | 0, _, _ => by simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact integrable_const 1
  | n + 1, φ, hφ => by
    have hcomp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ)
      0).integrable_comp_emb
      (g := fun p : ℝ × (Fin n → ℝ) ↦ φ 0 p.1 * ∏ k : Fin n, φ k.succ (p.2 k))
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).measurableEmbedding
    rw [Measure.volume_eq_prod] at hcomp
    exact (hcomp.mpr ((hφ 0).mul_prod (integrable_pi_prod_of_integrable
      (fun k ↦ φ k.succ) (fun k ↦ hφ k.succ)))).congr (Filter.Eventually.of_forall fun _ ↦ by
      simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ]
      rfl)

private lemma abs_eval_le_prod_one_add (d : ℕ) (f : MvPolynomial (Fin d) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : Fin d → ℝ,
      |eval r f| ≤ C * ∏ k : Fin d, (1 + |r k|) ^ f.totalDegree := by
  refine ⟨∑ m ∈ f.support, |f.coeff m|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun r ↦ ?_⟩
  rw [eval_eq', Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ ?_) (abs_nonneg _)
  rw [abs_pow]
  have h1 : m k ≤ m.sum (fun _ e ↦ e) := by
    by_cases h0 : m k = 0
    · omega
    · exact Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr h0)
  exact (pow_le_pow_left₀ (abs_nonneg _) (by linarith) _).trans
    (pow_le_pow_right₀ (by linarith [abs_nonneg (r k)])
      (h1.trans (Finset.le_sup (f := fun s : Fin d →₀ ℕ ↦ s.sum fun _ e ↦ e) hm)))

private lemma prod_one_add_Ioi_le (d : ℕ) (β : ℕ) (r : Fin d → ℝ) :
    ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ((1 + |r i|) * (1 + |r j|)) ^ β ≤
      ∏ k : Fin d, (1 + |r k|) ^ (2 * d * β) := by
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_const]
  have h1 : ∏ i : Fin d, ((1 + |r i|) ^ β) ^ (Finset.Ioi i).card ≤
      ∏ i : Fin d, (1 + |r i|) ^ (d * β) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by
      rw [← pow_mul, mul_comm]
      exact pow_le_pow_right₀ (by linarith [abs_nonneg (r i)])
        (Nat.mul_le_mul_right β (by simpa using (Finset.card_le_univ (Finset.Ioi i))))
  have h2 : ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (1 + |r j|) ^ β ≤
      ∏ k : Fin d, (1 + |r k|) ^ (d * β) := by
    refine (Finset.prod_le_prod₀ (g := fun _ : Fin d ↦ ∏ k : Fin d, (1 + |r k|) ^ β)
      (fun _ _ ↦ by positivity) fun i _ ↦ ?_).trans_eq ?_
    · rw [show ∏ j ∈ Finset.Ioi i, (1 + |r j|) ^ β =
          ∏ k : Fin d, if i < k then (1 + |r k|) ^ β else 1 by
        rw [← Finset.prod_filter]; congr 1; ext k; simp]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ by split_ifs <;> positivity) fun k _ ↦ by
        split_ifs
        · exact le_rfl
        · exact one_le_pow₀ (by linarith [abs_nonneg (r k)])
    · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun _ _ ↦ by rw [← pow_mul, mul_comm]
  exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [← pow_add]; congr 1; ring)

private lemma exp_neg_half_sum_sq (d : ℕ) (r : Fin d → ℝ) :
    Real.exp (-(1 / 2 : ℝ) * ∑ k : Fin d, (r k) ^ 2) =
      ∏ k : Fin d, Real.exp (-(1 / 2 : ℝ) * (r k) ^ 2) := by rw [Finset.mul_sum, Real.exp_sum]

private lemma integrable_prod_poly_exp (d M : ℕ) (C : ℝ) :
    Integrable (fun r : Fin d → ℝ ↦
      C * ∏ k : Fin d, ((1 + |r k|) ^ M * Real.exp (-(1 / 2 : ℝ) * (r k) ^ 2))) :=
  (integrable_pi_prod_of_integrable
    (fun _ x ↦ (1 + |x|) ^ M * Real.exp (-(1 / 2 : ℝ) * x ^ 2))
    (fun _ ↦ integrable_one_add_abs_pow_mul_exp_neg_half_sq M)).const_mul C

/-- Every polynomial multiplied by the Dunkl-Gaussian weight is Lebesgue integrable. -/
theorem integrable_eval_mul_dunklGaussWeight (d : ℕ) (β : ℕ) (f : MvPolynomial (Fin d) ℝ) :
    Integrable (fun r : Fin d → ℝ ↦ eval r f * dunklGaussWeight d β r) := by
  obtain ⟨C, hC, hbound⟩ := abs_eval_le_prod_one_add d f
  refine (integrable_prod_poly_exp d (f.totalDegree + 2 * d * β) C).mono'
    ((continuous_eval_mv d f).mul (continuous_dunklGaussWeight d β)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun r ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dunklGaussWeight_nonneg d β r),
    dunklGaussWeight_def, exp_neg_half_sum_sq]
  have h1 := hbound r
  have h2 : ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, |r i - r j| ^ β ≤
      ∏ k : Fin d, (1 + |r k|) ^ (2 * d * β) :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦
        abs_sub_pow_le_one_add β (r i) (r j)).trans (prod_one_add_Ioi_le d β r)
  calc |eval r f| * ((∏ k : Fin d, Real.exp (-(1 / 2 : ℝ) * (r k) ^ 2)) *
        ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, |r i - r j| ^ β)
      ≤ (C * ∏ k : Fin d, (1 + |r k|) ^ f.totalDegree) *
          ((∏ k : Fin d, Real.exp (-(1 / 2 : ℝ) * (r k) ^ 2)) *
            ∏ k : Fin d, (1 + |r k|) ^ (2 * d * β)) := by gcongr
    _ = _ := by simp_rw [pow_add, Finset.prod_mul_distrib]; ring

private lemma integrable_eval_mul_eval_dunklGaussWeight (d β : ℕ)
    (f g : MvPolynomial (Fin d) ℝ) :
    Integrable (fun r : Fin d → ℝ ↦ eval r f * eval r g * dunklGaussWeight d β r) :=
  (integrable_eval_mul_dunklGaussWeight d β (f * g)).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp only [map_mul])

/-- The Gaussian-Dunkl normalization constant
$Z_{d, \beta} = \int_{\mathbb{R}^d} w_\beta(r) \, dr$. -/
def dunklGaussConst (d : ℕ) (β : ℕ) : ℝ := ∫ r : Fin d → ℝ, dunklGaussWeight d β r

/-- Definitional expansion of `dunklGaussConst`. -/
theorem dunklGaussConst_def (d : ℕ) (β : ℕ) :
    dunklGaussConst d β = ∫ r : Fin d → ℝ, dunklGaussWeight d β r := by rfl

/-- The Gaussian-Dunkl normalization constant is strictly positive. -/
theorem dunklGaussConst_pos (d : ℕ) (β : ℕ) : 0 < dunklGaussConst d β := by
  rw [dunklGaussConst_def]
  exact integral_pos_of_integrable_nonneg_ne_zero (continuous_dunklGaussWeight d β)
    (by simpa using integrable_eval_mul_dunklGaussWeight d β (1 : MvPolynomial (Fin d) ℝ))
    (dunklGaussWeight_nonneg d β) (by
      rw [dunklGaussWeight_def]
      exact mul_ne_zero (Real.exp_pos _).ne'
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
          pow_ne_zero β (abs_ne_zero.mpr (sub_ne_zero.mpr
            (show (i : ℝ) < (j : ℝ) by exact_mod_cast Finset.mem_Ioi.mp hj).ne))))

/-! ### Dunkl-Gaussian Inner Product -/

/-- The Dunkl-Gaussian inner product
$\langle f, g \rangle_{G, \beta} = Z_{d, \beta}^{-1}
\int_{\mathbb{R}^d} (e^{-\frac{1}{2}\Delta_{\beta/2}} f)(r)
(e^{-\frac{1}{2}\Delta_{\beta/2}} g)(r) \, w_\beta(r) \, dr$. -/
def dunklGaussInner (d : ℕ) (β : ℕ) (f g : MvPolynomial (Fin d) ℝ) : ℝ :=
  (dunklGaussConst d β)⁻¹ *
    ∫ r : Fin d → ℝ,
      eval r (dunklHeat d ((β : ℝ) / 2) (-(1 / 2 : ℝ)) f) *
        eval r (dunklHeat d ((β : ℝ) / 2) (-(1 / 2 : ℝ)) g) *
        dunklGaussWeight d β r

/-- Definitional expansion of `dunklGaussInner`. -/
theorem dunklGaussInner_def (d : ℕ) (β : ℕ) (f g : MvPolynomial (Fin d) ℝ) :
    dunklGaussInner d β f g = (dunklGaussConst d β)⁻¹ *
      ∫ r : Fin d → ℝ,
        eval r (dunklHeat d ((β : ℝ) / 2) (-(1 / 2 : ℝ)) f) *
          eval r (dunklHeat d ((β : ℝ) / 2) (-(1 / 2 : ℝ)) g) *
          dunklGaussWeight d β r := by rfl

/-- Symmetry of the Dunkl-Gaussian inner product. -/
theorem dunklGaussInner_comm (d : ℕ) (β : ℕ) (f g : MvPolynomial (Fin d) ℝ) :
    dunklGaussInner d β f g = dunklGaussInner d β g f := by
  simp only [dunklGaussInner_def, mul_comm (eval _ (dunklHeat _ _ _ f))]

/-- Left additivity of the Dunkl-Gaussian inner product. -/
theorem dunklGaussInner_add_left (d : ℕ) (β : ℕ) (f₁ f₂ g : MvPolynomial (Fin d) ℝ) :
    dunklGaussInner d β (f₁ + f₂) g = dunklGaussInner d β f₁ g + dunklGaussInner d β f₂ g := by
  simp only [dunklGaussInner_def, map_add, add_mul, ← mul_add]; congr 1
  exact integral_add (integrable_eval_mul_eval_dunklGaussWeight d β _ _)
    (integrable_eval_mul_eval_dunklGaussWeight d β _ _)

/-- Right additivity of the Dunkl-Gaussian inner product. -/
theorem dunklGaussInner_add_right (d : ℕ) (β : ℕ) (f g₁ g₂ : MvPolynomial (Fin d) ℝ) :
    dunklGaussInner d β f (g₁ + g₂) = dunklGaussInner d β f g₁ + dunklGaussInner d β f g₂ := by
  rw [dunklGaussInner_comm, dunklGaussInner_add_left,
    dunklGaussInner_comm d β g₁ f, dunklGaussInner_comm d β g₂ f]

/-- Left homogeneity of the Dunkl-Gaussian inner product. -/
theorem dunklGaussInner_smul_left (d : ℕ) (β : ℕ) (c : ℝ) (f g : MvPolynomial (Fin d) ℝ) :
    dunklGaussInner d β (c • f) g = c * dunklGaussInner d β f g := by
  simp only [dunklGaussInner_def, map_smul, eval_smul_real, mul_assoc]
  rw [integral_const_mul]; ring

/-- Right homogeneity of the Dunkl-Gaussian inner product. -/
theorem dunklGaussInner_smul_right (d : ℕ) (β : ℕ) (c : ℝ) (f g : MvPolynomial (Fin d) ℝ) :
    dunklGaussInner d β f (c • g) = c * dunklGaussInner d β f g := by
  rw [dunklGaussInner_comm, dunklGaussInner_smul_left, dunklGaussInner_comm]

/-- Left subtraction linearity of the Dunkl-Gaussian inner product. -/
theorem dunklGaussInner_sub_left (d : ℕ) (β : ℕ) (f₁ f₂ g : MvPolynomial (Fin d) ℝ) :
    dunklGaussInner d β (f₁ - f₂) g = dunklGaussInner d β f₁ g - dunklGaussInner d β f₂ g := by
  rw [sub_eq_add_neg, dunklGaussInner_add_left, ← neg_one_smul ℝ f₂,
    dunklGaussInner_smul_left]; ring

/-- Right subtraction linearity of the Dunkl-Gaussian inner product. -/
theorem dunklGaussInner_sub_right (d : ℕ) (β : ℕ) (f g₁ g₂ : MvPolynomial (Fin d) ℝ) :
    dunklGaussInner d β f (g₁ - g₂) = dunklGaussInner d β f g₁ - dunklGaussInner d β f g₂ := by
  rw [dunklGaussInner_comm, dunklGaussInner_sub_left,
    dunklGaussInner_comm d β g₁ f, dunklGaussInner_comm d β g₂ f]

/-! ### Integration by Parts for Dunkl Operators -/

private lemma setIntegral_Iic_eq_of_hasDerivAt_compl_finset
    {H H' : ℝ → ℝ} {S : Finset ℝ} (hcont : Continuous H) (hBot : Tendsto H atBot (𝓝 0)) :
    ∀ (k : ℕ) (b : ℝ), (S.filter (· < b)).card = k →
      (∀ t ∈ Set.Iio b, t ∉ S → HasDerivAt H (H' t) t) →
      IntegrableOn H' (Set.Iic b) → ∫ t in Set.Iic b, H' t = H b := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro b hcard hderiv hInt
    cases k with
    | zero =>
      simpa using integral_Iic_of_hasDerivAt_of_tendsto hcont.continuousWithinAt
        (fun t ht ↦ hderiv t ht fun htS ↦ Finset.notMem_empty t
          (Finset.card_eq_zero.mp hcard ▸ Finset.mem_filter.mpr ⟨htS, ht⟩)) hInt hBot
    | succ k =>
      have hne : (S.filter (· < b)).Nonempty := Finset.card_pos.mp (by omega)
      set a := (S.filter (· < b)).max' hne
      have ha_mem : a ∈ S.filter (· < b) := Finset.max'_mem _ hne
      have hab : a < b := (Finset.mem_filter.mp ha_mem).2
      have hcard_lt : (S.filter (· < a)).card < k + 1 := by
        rw [← hcard]
        refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦
          lt_irrefl a (Finset.mem_filter.mp (hsub ha_mem)).2⟩
        rcases Finset.mem_filter.mp hx with ⟨hxS, hxa⟩
        exact Finset.mem_filter.mpr ⟨hxS, hxa.trans hab⟩
      have hIic_a := ih (S.filter (· < a)).card hcard_lt a rfl
        (fun t ht htS ↦ hderiv t (ht.trans hab) htS)
        (hInt.mono_set (Set.Iic_subset_Iic.mpr hab.le))
      have hIoc : ∫ t in Set.Ioc a b, H' t = H b - H a := by
        rw [← intervalIntegral.integral_of_le hab.le]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcont.continuousOn
          (fun t ht ↦ hderiv t ht.2 fun htS ↦
            not_lt_of_ge (Finset.le_max' _ t (Finset.mem_filter.mpr ⟨htS, ht.2⟩)) ht.1)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
            (hInt.mono_set Set.Ioc_subset_Iic_self))
      rw [show Set.Iic b = Set.Iic a ∪ Set.Ioc a b by
          ext t; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
          exact ⟨fun htb ↦ (le_or_gt t a).imp id fun hta ↦ ⟨hta, htb⟩,
            fun h ↦ h.elim (fun hta ↦ hta.trans hab.le) fun h ↦ h.2⟩,
        setIntegral_union
          (Set.disjoint_left.mpr fun _ h1 h2 ↦
            not_lt_of_ge (Set.mem_Iic.mp h1) (Set.mem_Ioc.mp h2).1)
          measurableSet_Ioc (hInt.mono_set (Set.Iic_subset_Iic.mpr hab.le))
          (hInt.mono_set Set.Ioc_subset_Iic_self), hIic_a, hIoc]; ring

private lemma integral_eq_zero_of_hasDerivAt_compl_finset
    {H H' : ℝ → ℝ} {S : Finset ℝ} (hcont : Continuous H)
    (hderiv : ∀ t ∉ S, HasDerivAt H (H' t) t) (hInt : Integrable H')
    (hBot : Tendsto H atBot (𝓝 0)) (hTop : Tendsto H atTop (𝓝 0)) :
    ∫ t : ℝ, H' t = 0 := by
  by_cases hne : S.Nonempty
  · set a := S.max' hne
    rw [← integral_add_compl measurableSet_Iic hInt, Set.compl_Iic,
      setIntegral_Iic_eq_of_hasDerivAt_compl_finset hcont hBot
        (S.filter (· < a)).card a rfl (fun t _ htS ↦ hderiv t htS) hInt.integrableOn,
      integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt
        (fun t ht ↦ hderiv t fun htS ↦ not_lt_of_ge (Finset.le_max' S t htS) (Set.mem_Ioi.mp ht))
        hInt.integrableOn hTop]; ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
    simpa using integral_of_hasDerivAt_of_tendsto (fun t ↦ hderiv t (by simp)) hInt hBot hTop

private lemma hasDerivAt_abs_sub_pow (β : ℕ) (c t : ℝ) (h : t ≠ c) :
    HasDerivAt (fun x : ℝ ↦ |x - c| ^ β) ((β : ℝ) * (t - c)⁻¹ * |t - c| ^ β) t := by
  have htc : t - c ≠ 0 := sub_ne_zero.mpr h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hd : HasDerivAt (fun x : ℝ ↦ |x - c| ^ β) _ t :=
      ((hasDerivAt_pow β (c - t)).comp t
        ((hasDerivAt_const t c).sub (hasDerivAt_id t))).congr_of_eventuallyEq
        (by filter_upwards [eventually_lt_nhds hlt] with x hx
            dsimp only [Function.comp_apply, id_eq]
            rw [abs_of_neg (sub_neg.mpr hx), neg_sub])
    refine hd.congr_deriv ?_; rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    cases β with
    | zero => simp
    | succ m =>
      have : c - t ≠ 0 := sub_ne_zero.mpr h.symm
      rw [Nat.add_sub_cancel, pow_succ', show t - c = -(c - t) by ring]; field_simp; ring
  · have hd : HasDerivAt (fun x : ℝ ↦ |x - c| ^ β) _ t :=
      ((hasDerivAt_pow β (t - c)).comp t
        ((hasDerivAt_id t).sub (hasDerivAt_const t c))).congr_of_eventuallyEq
        (by filter_upwards [eventually_gt_nhds hgt] with x hx
            dsimp only [Function.comp_apply, Pi.sub_apply, id_eq]
            rw [abs_of_pos (sub_pos.mpr hx)])
    refine hd.congr_deriv ?_; rw [abs_of_pos (sub_pos.mpr hgt)]
    cases β with
    | zero => simp
    | succ m => rw [Nat.add_sub_cancel, pow_succ']; field_simp; ring

private def ins {n : ℕ} (i : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  i.insertNth (α := fun _ ↦ ℝ) t y

private lemma continuous_ins {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℝ) :
    Continuous (fun t : ℝ ↦ ins i t y) := continuous_pi fun j ↦ by
  by_cases hj : j = i
  · subst hj; simp only [ins, Fin.insertNth_apply_same]; exact continuous_id
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp only [ins, Fin.insertNth_apply_succAbove]; exact continuous_const

private lemma hasDerivAt_eval_ins {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℝ)
    (p : MvPolynomial (Fin (n + 1)) ℝ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ eval (ins i x y) p) (eval (ins i t y) (pderiv i p)) t := by
  have heq : (fun x : ℝ ↦ eval (ins i x y) p) =
      fun x ↦ eval (Function.update (ins i t y) i x) p := by
    funext x
    have hv : ins i x y = Function.update (ins i t y) i x := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [ins]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; simp [ins]
    rw [hv]
  rw [heq]
  exact (MvPolynomial.hasDerivAt_eval_update p (ins i t y) i t).congr_deriv (by simp [ins])

private def sliceW {n : ℕ} (β : ℕ) (y : Fin n → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * t ^ 2) * ∏ k : Fin n, |t - y k| ^ β

private lemma sliceW_nonneg {n : ℕ} (β : ℕ) (y : Fin n → ℝ) (t : ℝ) : 0 ≤ sliceW β y t := by
  unfold sliceW; positivity

private lemma continuous_sliceW {n : ℕ} (β : ℕ) (y : Fin n → ℝ) : Continuous (sliceW β y) := by
  unfold sliceW; fun_prop

private lemma hasDerivAt_sliceW {n : ℕ} (β : ℕ) (y : Fin n → ℝ) (t : ℝ)
    (ht : β = 0 ∨ ∀ k : Fin n, t ≠ y k) :
    HasDerivAt (sliceW β y) ((-t + (β : ℝ) * ∑ k : Fin n, (t - y k)⁻¹) * sliceW β y t) t := by
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2))
      ((-t) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) t := by
    have hinner : HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * x ^ 2) (-t) t :=
      ((hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
    simpa [mul_comm] using hinner.exp
  unfold sliceW
  rcases ht with rfl | hne
  · simpa using hexp
  · have hprod_d : HasDerivAt (fun x : ℝ ↦ ∏ k : Fin n, |x - y k| ^ β)
        (((β : ℝ) * ∑ k : Fin n, (t - y k)⁻¹) * ∏ k : Fin n, |t - y k| ^ β) t := by
      have hd := HasDerivAt.finsetProd (u := Finset.univ)
        (f := fun (k : Fin n) (x : ℝ) ↦ |x - y k| ^ β)
        (f' := fun k : Fin n ↦ (β : ℝ) * (t - y k)⁻¹ * |t - y k| ^ β)
        (x := t) (fun k _ ↦ hasDerivAt_abs_sub_pow β (y k) t (hne k))
      rw [show (∏ k : Fin n, fun x : ℝ ↦ |x - y k| ^ β) =
          fun x : ℝ ↦ ∏ k : Fin n, |x - y k| ^ β by ext x; simp] at hd
      refine hd.congr_deriv ?_; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ |t - y l| ^ β) (Finset.mem_univ k),
        smul_eq_mul]; ring
    exact (hexp.mul hprod_d).congr_deriv (by ring)

private lemma dunklGaussWeight_insertNth {n : ℕ} (β : ℕ) (i : Fin (n + 1))
    (y : Fin n → ℝ) (t : ℝ) :
    dunklGaussWeight (n + 1) β (ins i t y) = dunklGaussWeight n β y * sliceW β y t := by
  rw [dunklGaussWeight_def, dunklGaussWeight_def, sliceW]
  have hexp : Real.exp (-(1 / 2 : ℝ) * ∑ a : Fin (n + 1), (ins i t y a) ^ 2) =
      Real.exp (-(1 / 2 : ℝ) * ∑ k : Fin n, (y k) ^ 2) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    rw [Fin.sum_univ_succAbove _ i]
    simp only [ins, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [mul_add, Real.exp_add, mul_comm]
  have hprod : ∏ a : Fin (n + 1), ∏ b ∈ Finset.Ioi a, |ins i t y a - ins i t y b| ^ β =
      (∏ k : Fin n, ∏ l ∈ Finset.Ioi k, |y k - y l| ^ β) * ∏ k : Fin n, |t - y k| ^ β := by
    refine eq_of_sq_eq_of_nonneg (by positivity) (by positivity) ?_
    have hbij : ∏ k : Fin n, |t - y k| ^ β =
        ∏ b ∈ Finset.univ.erase i, |ins i t y i - ins i t y b| ^ β :=
      Finset.prod_bij (fun k _ ↦ i.succAbove k)
        (fun k _ ↦ Finset.mem_erase.mpr ⟨i.succAbove_ne k, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ i.succAbove_right_injective h)
        (fun b hb ↦ let ⟨k, hk⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hb)
          ⟨k, Finset.mem_univ k, hk⟩) (fun _ _ ↦ by simp [ins])
    have hrest : ∀ k : Fin n, ∏ b ∈ Finset.univ.erase (i.succAbove k),
          |ins i t y (i.succAbove k) - ins i t y b| ^ β =
        |t - y k| ^ β * ∏ l ∈ Finset.univ.erase k, |y k - y l| ^ β := fun k ↦ by
      rw [← Finset.mul_prod_erase _ _
        (Finset.mem_erase.mpr ⟨(i.succAbove_ne k).symm, Finset.mem_univ _⟩)]
      simp only [ins, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      rw [abs_sub_comm (y k) t]; congr 1
      exact (Finset.prod_bij (fun l _ ↦ i.succAbove l)
        (fun l hl ↦ Finset.mem_erase.mpr ⟨i.succAbove_ne l, Finset.mem_erase.mpr
          ⟨fun h ↦ Finset.ne_of_mem_erase hl (i.succAbove_right_injective h), Finset.mem_univ _⟩⟩)
        (fun _ _ _ _ h ↦ i.succAbove_right_injective h)
        (fun b hb ↦ by
          obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hb)
          exact ⟨l, Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase
            (Finset.mem_of_mem_erase hb) (congrArg i.succAbove h), Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ ↦ by simp)).symm
    rw [mul_pow,
      prod_Ioi_sq_eq_prod_erase (fun a b ↦ |ins i t y a - ins i t y b| ^ β)
        (fun _ _ ↦ by rw [abs_sub_comm]),
      prod_Ioi_sq_eq_prod_erase (fun k l ↦ |y k - y l| ^ β) (fun _ _ ↦ by rw [abs_sub_comm]),
      Fin.prod_univ_succAbove _ i]
    simp_rw [hrest, Finset.prod_mul_distrib, ← hbij]; ring
  rw [hexp, hprod]; ring

private lemma inv_mul_pow_eq_pow_sub_one {β : ℕ} (hβ : 1 ≤ β) {a : ℝ} (ha : a ≠ 0) :
    a⁻¹ * a ^ β = a ^ (β - 1) := by
  cases β with
  | zero => omega
  | succ m => rw [Nat.add_sub_cancel, pow_succ', ← mul_assoc, inv_mul_cancel₀ ha, one_mul]

private lemma abs_inv_mul_dunklGaussWeight_le {d : ℕ} {β : ℕ} (hβ : 1 ≤ β)
    {i j : Fin d} (hij : i ≠ j) (r : Fin d → ℝ) :
    |(r i - r j)⁻¹ * dunklGaussWeight d β r| ≤
      ∏ k : Fin d, ((1 + |r k|) ^ (2 * d * β) * Real.exp (-(1 / 2 : ℝ) * (r k) ^ 2)) := by
  by_cases hrij : r i = r j
  · simp only [hrij, sub_self, inv_zero, zero_mul, abs_zero]; positivity
  · have hfactor : ∀ a b : Fin d, a < b → r a ≠ r b →
        |r a - r b|⁻¹ * ∏ u : Fin d, ∏ v ∈ Finset.Ioi u, |r u - r v| ^ β ≤
          ∏ k : Fin d, (1 + |r k|) ^ (2 * d * β) := fun a b hab hrab ↦ by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
        ← Finset.mul_prod_erase _ _ (Finset.mem_Ioi.mpr hab), ← mul_assoc, ← mul_assoc,
        inv_mul_pow_eq_pow_sub_one hβ (abs_ne_zero.mpr (sub_ne_zero.mpr hrab))]
      refine (mul_le_mul (mul_le_mul (abs_sub_pow_pred_le_one_add β (r a) (r b))
        (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun v _ ↦ abs_sub_pow_le_one_add β (r a)
          (r v)) (by positivity) (by positivity))
        (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun u _ ↦
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun v _ ↦ abs_sub_pow_le_one_add β (r u)
            (r v)) (by positivity) (by positivity)).trans ?_
      rw [Finset.mul_prod_erase (Finset.Ioi a) (fun v ↦ ((1 + |r a|) * (1 + |r v|)) ^ β)
          (Finset.mem_Ioi.mpr hab),
        Finset.mul_prod_erase Finset.univ
          (fun u ↦ ∏ v ∈ Finset.Ioi u, ((1 + |r u|) * (1 + |r v|)) ^ β) (Finset.mem_univ a)]
      exact prod_one_add_Ioi_le d β r
    have hpb : |r i - r j|⁻¹ * ∏ a : Fin d, ∏ b ∈ Finset.Ioi a, |r a - r b| ^ β ≤
        ∏ k : Fin d, (1 + |r k|) ^ (2 * d * β) :=
      (lt_or_gt_of_ne hij).elim (fun h ↦ hfactor i j h hrij)
        (fun h ↦ by rw [abs_sub_comm]; exact hfactor j i h (Ne.symm hrij))
    rw [abs_mul, abs_inv, abs_of_nonneg (dunklGaussWeight_nonneg d β r), dunklGaussWeight_def,
      exp_neg_half_sum_sq, Finset.prod_mul_distrib]
    exact (mul_le_mul_of_nonneg_right hpb (by positivity)).trans_eq' (by ring)

private lemma integrable_eval_mul_inv_sub_dunklGaussWeight {d : ℕ} {β : ℕ} (hβ : 1 ≤ β)
    {i j : Fin d} (hij : i ≠ j) (f : MvPolynomial (Fin d) ℝ) :
    Integrable (fun r : Fin d → ℝ ↦ eval r f * (r i - r j)⁻¹ * dunklGaussWeight d β r) := by
  obtain ⟨C, hC, hbound⟩ := abs_eval_le_prod_one_add d f
  refine (integrable_prod_poly_exp d (f.totalDegree + 2 * d * β) C).mono'
    ((((continuous_eval_mv d f).measurable.mul
      ((continuous_apply i).sub (continuous_apply j)).measurable.inv).mul
      (continuous_dunklGaussWeight d β).measurable)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun r ↦ ?_)
  rw [Real.norm_eq_abs, mul_assoc, abs_mul]
  exact (mul_le_mul (hbound r) (abs_inv_mul_dunklGaussWeight_le hβ hij r) (abs_nonneg _)
    (by positivity)).trans_eq (by simp_rw [pow_add, Finset.prod_mul_distrib]; ring)

private lemma abs_eval_ins_le {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℝ)
    (f : MvPolynomial (Fin (n + 1)) ℝ) :
    ∃ Cy : ℝ, 0 ≤ Cy ∧ ∀ t : ℝ, |eval (ins i t y) f| ≤ Cy * (1 + |t|) ^ f.totalDegree := by
  obtain ⟨C, hC, hbound⟩ := abs_eval_le_prod_one_add (n + 1) f
  refine ⟨C * ∏ k : Fin n, (1 + |y k|) ^ f.totalDegree, by positivity, fun t ↦ ?_⟩
  have h := hbound (ins i t y); rw [Fin.prod_univ_succAbove _ i] at h
  simp only [ins, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h
  exact h.trans_eq (by ring)

private lemma prod_one_add_slice_eq {n : ℕ} (β : ℕ) (y : Fin n → ℝ) (t : ℝ) :
    ∏ k : Fin n, ((1 + |t|) * (1 + |y k|)) ^ β =
      (∏ k : Fin n, (1 + |y k|) ^ β) * (1 + |t|) ^ (n * β) := by
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, mul_comm (∏ _ : Fin n, _)]; ring

private lemma abs_slice_bound {n : ℕ} (β : ℕ) (i : Fin (n + 1)) (y : Fin n → ℝ)
    (f : MvPolynomial (Fin (n + 1)) ℝ) :
    ∃ Cy : ℝ, 0 ≤ Cy ∧ ∀ t : ℝ, |eval (ins i t y) f * sliceW β y t| ≤
      Cy * ((1 + |t|) ^ (f.totalDegree + n * β) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
  obtain ⟨Cf, hCf, hfbound⟩ := abs_eval_ins_le i y f
  refine ⟨Cf * ∏ k : Fin n, (1 + |y k|) ^ β, by positivity, fun t ↦ ?_⟩
  rw [abs_mul, abs_of_nonneg (sliceW_nonneg β y t), sliceW]
  have h1 := hfbound t
  have h2 : ∏ k : Fin n, |t - y k| ^ β ≤ (∏ k : Fin n, (1 + |y k|) ^ β) * (1 + |t|) ^ (n * β) :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦
      abs_sub_pow_le_one_add β t (y k)).trans_eq (prod_one_add_slice_eq β y t)
  calc |eval (ins i t y) f| * (Real.exp (-(1 / 2 : ℝ) * t ^ 2) * ∏ k : Fin n, |t - y k| ^ β)
      ≤ (Cf * (1 + |t|) ^ f.totalDegree) * (Real.exp (-(1 / 2 : ℝ) * t ^ 2) *
          ((∏ k : Fin n, (1 + |y k|) ^ β) * (1 + |t|) ^ (n * β))) := by gcongr
    _ = _ := by simp only [pow_add]; ring

private lemma integrable_1d_slice {n : ℕ} (β : ℕ) (i : Fin (n + 1)) (y : Fin n → ℝ)
    (f : MvPolynomial (Fin (n + 1)) ℝ) :
    Integrable (fun t : ℝ ↦ eval (ins i t y) f * sliceW β y t) := by
  obtain ⟨Cy, _, hb⟩ := abs_slice_bound β i y f
  exact ((integrable_one_add_abs_pow_mul_exp_neg_half_sq (f.totalDegree +
    n * β)).const_mul Cy).mono'
    (((continuous_eval_mv (n + 1) f).comp (continuous_ins i y)).mul
      (continuous_sliceW β y)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hb t)

private lemma integrable_1d_slice_inv {n : ℕ} {β : ℕ} (hβ : 1 ≤ β) (i : Fin (n + 1))
    (y : Fin n → ℝ) (k₀ : Fin n) (f : MvPolynomial (Fin (n + 1)) ℝ) :
    Integrable (fun t : ℝ ↦ eval (ins i t y) f * (t - y k₀)⁻¹ * sliceW β y t) := by
  obtain ⟨Cf, hCf, hfbound⟩ := abs_eval_ins_le i y f
  refine ((integrable_one_add_abs_pow_mul_exp_neg_half_sq (f.totalDegree + n * β)).const_mul
    (Cf * ∏ k : Fin n, (1 + |y k|) ^ β)).mono'
    ((((continuous_eval_mv (n + 1) f).comp (continuous_ins i y)).measurable.mul
      (continuous_id.sub continuous_const).measurable.inv).mul
      (continuous_sliceW β y).measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases htk : t = y k₀
  · simp only [htk, sub_self, inv_zero, mul_zero, zero_mul, abs_zero]; positivity
  · rw [abs_mul, abs_mul, abs_inv, abs_of_nonneg (sliceW_nonneg β y t), sliceW]
    have hw : |t - y k₀|⁻¹ * ∏ k : Fin n, |t - y k| ^ β ≤
        (∏ k : Fin n, (1 + |y k|) ^ β) * (1 + |t|) ^ (n * β) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀), ← mul_assoc,
        inv_mul_pow_eq_pow_sub_one hβ (abs_ne_zero.mpr (sub_ne_zero.mpr htk))]
      refine (mul_le_mul (abs_sub_pow_pred_le_one_add β t (y k₀))
        (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦
          abs_sub_pow_le_one_add β t (y k)) (by positivity) (by positivity)).trans_eq ?_
      rw [Finset.mul_prod_erase Finset.univ (fun k : Fin n ↦ ((1 + |t|) * (1 + |y k|)) ^ β)
        (Finset.mem_univ k₀), prod_one_add_slice_eq]
    have h1 := hfbound t
    calc |eval (ins i t y) f| * |t - y k₀|⁻¹ *
          (Real.exp (-(1 / 2 : ℝ) * t ^ 2) * ∏ k : Fin n, |t - y k| ^ β)
        = |eval (ins i t y) f| * (Real.exp (-(1 / 2 : ℝ) * t ^ 2) *
            (|t - y k₀|⁻¹ * ∏ k : Fin n, |t - y k| ^ β)) := by ring
      _ ≤ (Cf * (1 + |t|) ^ f.totalDegree) * (Real.exp (-(1 / 2 : ℝ) * t ^ 2) *
            ((∏ k : Fin n, (1 + |y k|) ^ β) * (1 + |t|) ^ (n * β))) := by gcongr
      _ = _ := by simp only [pow_add]; ring

private lemma tendsto_1d_slice_cocompact {n : ℕ} (β : ℕ) (i : Fin (n + 1)) (y : Fin n → ℝ)
    (f : MvPolynomial (Fin (n + 1)) ℝ) :
    Tendsto (fun t : ℝ ↦ eval (ins i t y) f * sliceW β y t) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨Cy, hCy, hb⟩ := abs_slice_bound β i y f
  set M := f.totalDegree + n * β
  have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)) (cocompact ℝ) (𝓝 0) := by
    simpa using tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := (1 / 2 : ℝ))
      (by positivity) (0 : ℝ)
  have hM : Tendsto (fun t : ℝ ↦ |t| ^ M * Real.exp (-(1 / 2 : ℝ) * t ^ 2))
      (cocompact ℝ) (𝓝 0) :=
    (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := (1 / 2 : ℝ))
      (by positivity) (M : ℝ)).congr fun t ↦ by rw [Real.rpow_natCast]
  refine squeeze_zero_norm (a := fun t : ℝ ↦ Cy * ((2 : ℝ) ^ M *
      (Real.exp (-(1 / 2 : ℝ) * t ^ 2) + |t| ^ M * Real.exp (-(1 / 2 : ℝ) * t ^ 2))))
      (fun t ↦ ?_) (by simpa using ((h0.add hM).const_mul ((2 : ℝ) ^ M)).const_mul Cy)
  rw [Real.norm_eq_abs]; have hbase := one_add_abs_pow_le M t
  calc _ ≤ Cy * ((1 + |t|) ^ M * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := hb t
    _ ≤ Cy * (((2 : ℝ) ^ M * (1 + |t| ^ M)) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by gcongr
    _ = _ := by ring

private lemma integral_1d_pderiv_ibp {n : ℕ} (β : ℕ) (i : Fin (n + 1)) (y : Fin n → ℝ)
    (f g : MvPolynomial (Fin (n + 1)) ℝ) :
    ∫ t : ℝ, eval (ins i t y) (pderiv i f) * eval (ins i t y) g * sliceW β y t =
      ∫ t : ℝ, (eval (ins i t y) f * eval (ins i t y) (X i * g - pderiv i g) -
        (β : ℝ) * ∑ k : Fin n,
          eval (ins i t y) f * eval (ins i t y) g * (t - y k)⁻¹) * sliceW β y t := by
  set H : ℝ → ℝ := fun t ↦ eval (ins i t y) (f * g) * sliceW β y t
  set H' : ℝ → ℝ := fun t ↦ (eval (ins i t y) (pderiv i (f * g)) +
    eval (ins i t y) (f * g) * (-t + (β : ℝ) * ∑ k : Fin n, (t - y k)⁻¹)) * sliceW β y t
  set S : Finset ℝ := if β = 0 then ∅ else Finset.univ.image y
  have hderiv : ∀ t ∉ S, HasDerivAt H (H' t) t := fun t ht ↦ by
    have hcond : β = 0 ∨ ∀ k : Fin n, t ≠ y k := by
      by_cases hβ0 : β = 0
      · exact Or.inl hβ0
      · exact Or.inr fun k hk ↦ ht <| by
          simp only [S, ite_eq_right_iff.mpr (fun h ↦ absurd h hβ0), Finset.mem_image,
            Finset.mem_univ, true_and]; exact ⟨k, hk.symm⟩
    exact ((hasDerivAt_eval_ins i y (f * g) t).mul (hasDerivAt_sliceW β y t hcond)).congr_deriv
      (by simp only [H']; ring)
  have hInt1 := integrable_1d_slice β i y (pderiv i f * g)
  have hInt2 := integrable_1d_slice β i y (f * (X i * g - pderiv i g))
  have hInt3 : Integrable (fun t : ℝ ↦ ((β : ℝ) * ∑ k : Fin n,
      eval (ins i t y) f * eval (ins i t y) g * (t - y k)⁻¹) * sliceW β y t) := by
    by_cases hβ0 : β = 0
    · subst hβ0; simp
    · exact ((integrable_finsetSum Finset.univ fun k _ ↦
        integrable_1d_slice_inv (Nat.pos_of_ne_zero hβ0) i y k (f * g)).const_mul (β : ℝ)).congr
        (Filter.Eventually.of_forall fun _ ↦ by
          simp only [map_mul, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  have heq : H' = fun t : ℝ ↦ eval (ins i t y) (pderiv i f * g) * sliceW β y t -
      (eval (ins i t y) (f * (X i * g - pderiv i g)) * sliceW β y t -
        ((β : ℝ) * ∑ k : Fin n, eval (ins i t y) f * eval (ins i t y) g * (t - y k)⁻¹) *
          sliceW β y t) := by
    ext t
    rw [show ∑ k : Fin n, eval (ins i t y) f * eval (ins i t y) g * (t - y k)⁻¹ =
      eval (ins i t y) f * eval (ins i t y) g * ∑ k : Fin n, (t - y k)⁻¹ by rw [← Finset.mul_sum]]
    simp only [H', pderiv_mul, map_add, map_mul, map_sub, eval_X, ins, Fin.insertNth_apply_same]
    ring
  have hcc := tendsto_1d_slice_cocompact β i y (f * g)
  have hzero := integral_eq_zero_of_hasDerivAt_compl_finset
    (((continuous_eval_mv (n + 1) (f * g)).comp (continuous_ins i y)).mul (continuous_sliceW β y))
    hderiv (heq ▸ hInt1.sub (hInt2.sub hInt3))
    (hcc.mono_left atBot_le_cocompact) (hcc.mono_left atTop_le_cocompact)
  rw [heq] at hzero
  have hzero' := (integral_sub hInt1 (hInt2.sub hInt3)).symm.trans hzero
  rw [sub_eq_zero] at hzero'
  dsimp only [Pi.sub_apply] at hzero'
  simpa only [map_mul, sub_mul] using hzero'

private lemma integral_mul_dunklGaussWeight_eq_iterated {n : ℕ} (β : ℕ) (i : Fin (n + 1))
    {F : (Fin (n + 1) → ℝ) → ℝ}
    (hF : Integrable (fun r ↦ F r * dunklGaussWeight (n + 1) β r)) :
    ∫ r : Fin (n + 1) → ℝ, F r * dunklGaussWeight (n + 1) β r =
      ∫ y : Fin n → ℝ, dunklGaussWeight n β y * ∫ t : ℝ, F (ins i t y) * sliceW β y t := by
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have h1 : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
      F (e.symm p) * dunklGaussWeight (n + 1) β (e.symm p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF
  rw [← hmp.symm.integral_comp' (g := fun r ↦ F r * dunklGaussWeight (n + 1) β r),
    Measure.volume_eq_prod, integral_prod_symm _ h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
    dsimp only
    rw [show e.symm (t, y) = ins i t y by simp [e, ins, MeasurableEquiv.piFinSuccAbove_symm_apply],
      dunklGaussWeight_insertNth]; ring)

private lemma integral_pderiv_dunklGaussWeight (d : ℕ) (β : ℕ) (i : Fin d)
    (f g : MvPolynomial (Fin d) ℝ) :
    ∫ r : Fin d → ℝ, eval r (pderiv i f) * eval r g * dunklGaussWeight d β r =
      (∫ r : Fin d → ℝ, eval r f * eval r (X i * g - pderiv i g) * dunklGaussWeight d β r) -
        (β : ℝ) * ∑ j ∈ Finset.univ.erase i,
          ∫ r : Fin d → ℝ, eval r f * eval r g * (r i - r j)⁻¹ * dunklGaussWeight d β r := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hF_int := integrable_eval_mul_eval_dunklGaussWeight (n + 1) β (pderiv i f) g
    have hG1_int := integrable_eval_mul_eval_dunklGaussWeight (n + 1) β f (X i * g - pderiv i g)
    by_cases hβ0 : β = 0
    · subst hβ0; simp only [Nat.cast_zero, zero_mul, sub_zero]
      rw [integral_mul_dunklGaussWeight_eq_iterated 0 i hF_int,
        integral_mul_dunklGaussWeight_eq_iterated 0 i hG1_int]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        dsimp only; congr 1; simpa using integral_1d_pderiv_ibp 0 i y f g)
    · have hβ1 : 1 ≤ β := Nat.pos_of_ne_zero hβ0
      have hterm : ∀ j ∈ Finset.univ.erase i, Integrable (fun r : Fin (n + 1) → ℝ ↦
          eval r f * eval r g * (r i - r j)⁻¹ * dunklGaussWeight (n + 1) β r) := fun j hj ↦
        (integrable_eval_mul_inv_sub_dunklGaussWeight hβ1 (Finset.ne_of_mem_erase hj).symm
          (f * g)).congr (Filter.Eventually.of_forall fun _ ↦ by simp only [map_mul])
      have hring : ∀ r : Fin (n + 1) → ℝ, (β : ℝ) * ∑ j ∈ Finset.univ.erase i,
            eval r f * eval r g * (r i - r j)⁻¹ * dunklGaussWeight (n + 1) β r =
          ((β : ℝ) * ∑ j ∈ Finset.univ.erase i, eval r f * eval r g * (r i - r j)⁻¹) *
            dunklGaussWeight (n + 1) β r := fun _ ↦ by
        simp only [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hG2_int : Integrable (fun r : Fin (n + 1) → ℝ ↦ ((β : ℝ) * ∑ j ∈ Finset.univ.erase i,
          eval r f * eval r g * (r i - r j)⁻¹) * dunklGaussWeight (n + 1) β r) :=
        ((integrable_finsetSum _ hterm).const_mul (β : ℝ)).congr
          (Filter.Eventually.of_forall hring)
      have hG2_eq : (β : ℝ) * ∑ j ∈ Finset.univ.erase i,
            ∫ r : Fin (n + 1) → ℝ, eval r f * eval r g * (r i - r j)⁻¹ *
              dunklGaussWeight (n + 1) β r =
          ∫ r : Fin (n + 1) → ℝ, ((β : ℝ) * ∑ j ∈ Finset.univ.erase i,
            eval r f * eval r g * (r i - r j)⁻¹) * dunklGaussWeight (n + 1) β r := by
        rw [← integral_finsetSum _ hterm, ← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall hring)
      have hsub_int : Integrable (fun r : Fin (n + 1) → ℝ ↦
          (eval r f * eval r (X i * g - pderiv i g) - (β : ℝ) * ∑ j ∈ Finset.univ.erase i,
            eval r f * eval r g * (r i - r j)⁻¹) * dunklGaussWeight (n + 1) β r) :=
        (hG1_int.sub hG2_int).congr (Filter.Eventually.of_forall fun _ ↦ by
          dsimp only [Pi.sub_apply]; ring)
      rw [hG2_eq, ← integral_sub hG1_int hG2_int,
        show ∫ r, (eval r f * eval r (X i * g - pderiv i g) * dunklGaussWeight (n + 1) β r -
            ((β : ℝ) * ∑ j ∈ Finset.univ.erase i, eval r f * eval r g * (r i - r j)⁻¹) *
              dunklGaussWeight (n + 1) β r) =
          ∫ r, (eval r f * eval r (X i * g - pderiv i g) - (β : ℝ) * ∑ j ∈ Finset.univ.erase i,
            eval r f * eval r g * (r i - r j)⁻¹) * dunklGaussWeight (n + 1) β r from
          integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring),
        integral_mul_dunklGaussWeight_eq_iterated β i hF_int,
        integral_mul_dunklGaussWeight_eq_iterated β i hsub_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only; congr 1; rw [integral_1d_pderiv_ibp β i y f g]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [(Finset.sum_bij (fun k _ ↦ i.succAbove k)
        (fun k _ ↦ Finset.mem_erase.mpr ⟨i.succAbove_ne k, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ i.succAbove_right_injective h)
        (fun j hj ↦ let ⟨k, hk⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hj)
          ⟨k, Finset.mem_univ k, hk⟩) (fun _ _ ↦ by simp [ins]) :
        ∑ k : Fin n, eval (ins i t y) f * eval (ins i t y) g * (t - y k)⁻¹ =
          ∑ j ∈ Finset.univ.erase i, eval (ins i t y) f * eval (ins i t y) g *
            (ins i t y i - ins i t y j)⁻¹)]

private lemma eval_divDiff_mul_dunklGaussWeight {d : ℕ} {β : ℕ} (hβ : 1 ≤ β)
    {i j : Fin d} (hij : i ≠ j) (f : MvPolynomial (Fin d) ℝ) (r : Fin d → ℝ) :
    eval r (divDiff i j f) * dunklGaussWeight d β r =
      (eval r f - eval (r ∘ Equiv.swap i j) f) * (r i - r j)⁻¹ * dunklGaussWeight d β r := by
  by_cases hrij : r i = r j
  · have hw0 : dunklGaussWeight d β r = 0 := by
      rw [dunklGaussWeight_def]; refine mul_eq_zero_of_right _ ?_
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Finset.prod_eq_zero (Finset.mem_univ i)
          (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by simp [hrij, zero_pow (by omega : β ≠
            0)]))
      · exact Finset.prod_eq_zero (Finset.mem_univ j)
          (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hgt) (by simp [hrij, zero_pow (by omega : β ≠
            0)]))
    simp [hw0]
  · have hmul := congrArg (eval r) (mul_divDiff i j f)
    simp only [map_mul, map_sub, eval_X, swapVar_apply, eval_rename] at hmul
    rw [show eval r (divDiff i j f) = (eval r f - eval (r ∘ Equiv.swap i j) f) * (r i - r j)⁻¹ by
      rw [← hmul, mul_comm (r i - r j), mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hrij), mul_one]]

private lemma integral_divDiff_split {d : ℕ} {β : ℕ} (hβ : 1 ≤ β)
    {i j : Fin d} (hij : i ≠ j) (f g : MvPolynomial (Fin d) ℝ) :
    ∫ r : Fin d → ℝ, eval r (divDiff i j f) * eval r g * dunklGaussWeight d β r =
      (∫ r : Fin d → ℝ, eval r f * eval r g * (r i - r j)⁻¹ * dunklGaussWeight d β r) -
        ∫ r : Fin d → ℝ,
          eval (r ∘ Equiv.swap i j) f * eval r g * (r i - r j)⁻¹ * dunklGaussWeight d β r := by
  rw [← integral_sub
    ((integrable_eval_mul_inv_sub_dunklGaussWeight hβ hij (f * g)).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [map_mul]))
    ((integrable_eval_mul_inv_sub_dunklGaussWeight hβ hij (swapVar i j f * g)).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [map_mul, swapVar_apply, eval_rename]))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
  have h := eval_divDiff_mul_dunklGaussWeight hβ hij f r
  calc eval r (divDiff i j f) * eval r g * dunklGaussWeight d β r
      = (eval r (divDiff i j f) * dunklGaussWeight d β r) * eval r g := by ring
    _ = ((eval r f - eval (r ∘ Equiv.swap i j) f) * (r i - r j)⁻¹ *
          dunklGaussWeight d β r) * eval r g := by rw [h]
    _ = _ := by ring

private lemma integral_divDiff_dunklGaussWeight {d : ℕ} {β : ℕ} (hβ : 1 ≤ β)
    {i j : Fin d} (hij : i ≠ j) (f g : MvPolynomial (Fin d) ℝ) :
    ∫ r : Fin d → ℝ, eval r (divDiff i j f) * eval r g * dunklGaussWeight d β r =
      2 * (∫ r : Fin d → ℝ, eval r f * eval r g * (r i - r j)⁻¹ * dunklGaussWeight d β r) -
        ∫ r : Fin d → ℝ, eval r f * eval r (divDiff i j g) * dunklGaussWeight d β r := by
  have hsplit_g : ∫ r, eval r f * eval r (divDiff i j g) * dunklGaussWeight d β r =
      (∫ r, eval r f * eval r g * (r i - r j)⁻¹ * dunklGaussWeight d β r) -
        ∫ r, eval (r ∘ Equiv.swap i j) g * eval r f * (r i - r j)⁻¹ * dunklGaussWeight d β r := by
    rw [show ∫ r, eval r f * eval r (divDiff i j g) * dunklGaussWeight d β r =
        ∫ r, eval r (divDiff i j g) * eval r f * dunklGaussWeight d β r from
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring),
      integral_divDiff_split hβ hij g f,
      show ∫ r, eval r g * eval r f * (r i - r j)⁻¹ * dunklGaussWeight d β r =
        ∫ r, eval r f * eval r g * (r i - r j)⁻¹ * dunklGaussWeight d β r from
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)]
  have hswap : ∫ r : Fin d → ℝ,
        eval (r ∘ Equiv.swap i j) f * eval r g * (r i - r j)⁻¹ * dunklGaussWeight d β r =
      -(∫ r : Fin d → ℝ,
        eval (r ∘ Equiv.swap i j) g * eval r f * (r i - r j)⁻¹ * dunklGaussWeight d β r) := by
    rw [← (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin d ↦ ℝ)
      (Equiv.swap i j)).integral_comp' (g := fun r : Fin d → ℝ ↦
        eval (r ∘ Equiv.swap i j) f * eval r g * (r i - r j)⁻¹ * dunklGaussWeight d β r),
      ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only
    rw [show MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) (Equiv.swap i j) r =
        r ∘ Equiv.swap i j by ext k; simp [MeasurableEquiv.piCongrLeft,
          Equiv.piCongrLeft_apply_eq_cast],
      show (r ∘ Equiv.swap i j) ∘ Equiv.swap i j = r by ext k; simp, dunklGaussWeight_comp_perm]
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [show (r j - r i)⁻¹ = -(r i - r j)⁻¹ by rw [← neg_sub (r i) (r j), inv_neg]]; ring
  rw [integral_divDiff_split hβ hij f g, hsplit_g, hswap]; ring

private lemma integral_eval_mul_sum_erase {d β : ℕ} (i : Fin d) (p : MvPolynomial (Fin d) ℝ)
    (q : Fin d → MvPolynomial (Fin d) ℝ) :
    ∫ r : Fin d → ℝ, eval r p * eval r (∑ j ∈ Finset.univ.erase i, q j) * dunklGaussWeight d β r =
      ∑ j ∈ Finset.univ.erase i,
        ∫ r : Fin d → ℝ, eval r p * eval r (q j) * dunklGaussWeight d β r := by
  rw [← integral_finsetSum _ (fun j _ ↦ integrable_eval_mul_eval_dunklGaussWeight d β p (q j))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only; rw [map_sum, Finset.mul_sum, Finset.sum_mul])

/-- Dunkl integration by parts with respect to the Gaussian-Dunkl weight $w_\beta$:
$\int (T_i f) g \, w_\beta = \int f (X_i g - T_i g) \, w_\beta$. -/
theorem integral_dunklOp_mul_dunklGaussWeight (d : ℕ) (β : ℕ) (i : Fin d)
    (f g : MvPolynomial (Fin d) ℝ) :
    ∫ r : Fin d → ℝ, eval r (dunklOp d ((β : ℝ) / 2) i f) * eval r g * dunklGaussWeight d β r =
      ∫ r : Fin d → ℝ, eval r f * eval r (X i * g - dunklOp d ((β : ℝ) / 2) i g) *
        dunklGaussWeight d β r := by
  have hpd := integral_pderiv_dunklGaussWeight d β i f g
  by_cases hβ0 : β = 0
  · subst hβ0; simp only [Nat.cast_zero, zero_div, zero_mul, sub_zero] at hpd ⊢
    simpa [dunklOp_apply] using hpd
  · have hβ1 : 1 ≤ β := Nat.pos_of_ne_zero hβ0
    have hL : ∫ r, eval r (dunklOp d ((β : ℝ) / 2) i f) * eval r g * dunklGaussWeight d β r =
        (∫ r, eval r (pderiv i f) * eval r g * dunklGaussWeight d β r) +
          ((β : ℝ) / 2) * ∑ j ∈ Finset.univ.erase i,
            ∫ r, eval r (divDiff i j f) * eval r g * dunklGaussWeight d β r := by
      have hcomm : ∑ j ∈ Finset.univ.erase i,
            ∫ r, eval r (divDiff i j f) * eval r g * dunklGaussWeight d β r =
          ∫ r, eval r g * eval r (∑ j ∈ Finset.univ.erase i, divDiff i j f) *
            dunklGaussWeight d β r := by
        rw [integral_eval_mul_sum_erase]
        exact Finset.sum_congr rfl fun _ _ ↦
          integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
      rw [hcomm, ← integral_const_mul,
        ← integral_add (integrable_eval_mul_eval_dunklGaussWeight d β (pderiv i f) g)
          ((integrable_eval_mul_eval_dunklGaussWeight d β g _).const_mul _)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
        simp only [dunklOp_apply, map_add, eval_smul_real]; ring)
    have hR : ∫ r, eval r f * eval r (X i * g - dunklOp d ((β : ℝ) / 2) i g) *
          dunklGaussWeight d β r =
        (∫ r, eval r f * eval r (X i * g - pderiv i g) * dunklGaussWeight d β r) -
          ((β : ℝ) / 2) * ∑ j ∈ Finset.univ.erase i,
            ∫ r, eval r f * eval r (divDiff i j g) * dunklGaussWeight d β r := by
      rw [← integral_eval_mul_sum_erase, ← integral_const_mul,
        ← integral_sub (integrable_eval_mul_eval_dunklGaussWeight d β f (X i * g - pderiv i g))
          ((integrable_eval_mul_eval_dunklGaussWeight d β f _).const_mul _)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
        simp only [dunklOp_apply, map_sub, map_add, eval_smul_real]; ring)
    have hdd : ∑ j ∈ Finset.univ.erase i,
          ∫ r, eval r (divDiff i j f) * eval r g * dunklGaussWeight d β r =
        2 * (∑ j ∈ Finset.univ.erase i,
            ∫ r, eval r f * eval r g * (r i - r j)⁻¹ * dunklGaussWeight d β r) -
          ∑ j ∈ Finset.univ.erase i,
            ∫ r, eval r f * eval r (divDiff i j g) * dunklGaussWeight d β r := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j hj ↦
        integral_divDiff_dunklGaussWeight hβ1 (Finset.ne_of_mem_erase hj).symm f g
    rw [hL, hR, hpd, hdd]; ring

/-! ### Symmetric Dirichlet Energy Integration by Parts -/

/-- Symmetric Dirichlet energy integration-by-parts formula with respect to $w_\beta$:
$\int (\sum_i \partial_i f \, \partial_i g) \, w_\beta =
\int f (\sum_i X_i \partial_i g - \Delta_{\beta/2} g) \, w_\beta$. -/
theorem integral_pderiv_mul_pderiv_dunklGaussWeight (d : ℕ) (β : ℕ)
    {f g : MvPolynomial (Fin d) ℝ} (hf : f.IsSymmetric) (hg : g.IsSymmetric) :
    ∫ r : Fin d → ℝ,
        (∑ i : Fin d, eval r (pderiv i f) * eval r (pderiv i g)) * dunklGaussWeight d β r =
      ∫ r : Fin d → ℝ, eval r f *
        eval r ((∑ i : Fin d, X i * pderiv i g) - dunklLaplacian d ((β : ℝ) / 2) g) *
        dunklGaussWeight d β r := by
  rw [show ∫ r, (∑ i : Fin d, eval r (pderiv i f) * eval r (pderiv i g)) * dunklGaussWeight d β r =
      ∑ i : Fin d, ∫ r, eval r (pderiv i f) * eval r (pderiv i g) * dunklGaussWeight d β r by
    rw [← integral_finsetSum _ (fun i _ ↦
      integrable_eval_mul_eval_dunklGaussWeight d β (pderiv i f) (pderiv i g))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [Finset.sum_mul]),
    show ∫ r, eval r f * eval r ((∑ i : Fin d, X i * pderiv i g) -
      dunklLaplacian d ((β : ℝ) / 2) g) *
        dunklGaussWeight d β r =
      ∑ i : Fin d, ∫ r, eval r f *
        eval r (X i * pderiv i g - dunklOp d ((β : ℝ) / 2) i (pderiv i g)) *
        dunklGaussWeight d β r by
    rw [← integral_finsetSum _ (fun i _ ↦ integrable_eval_mul_eval_dunklGaussWeight d β f
      (X i * pderiv i g - dunklOp d ((β : ℝ) / 2) i (pderiv i g)))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only
      simp only [dunklLaplacian_apply, dunklOp_eq_pderiv_of_isSymmetric _ _ hg, map_sub, map_sum]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul])]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← dunklOp_eq_pderiv_of_isSymmetric ((β : ℝ) / 2) i hf]
    exact integral_dunklOp_mul_dunklGaussWeight d β i f (pderiv i g)

/-! ### Dunkl's Adjoint Theorem and Positive Definiteness -/

/-- Dunkl's adjoint theorem: multiplication by $X_i$ is adjoint to $T_i$ with respect to
the Dunkl-Gaussian pairing $\langle \cdot, \cdot \rangle_{G, \beta}$. -/
theorem dunklGaussInner_mul_X (d : ℕ) (β : ℕ) (i : Fin d) (f g : MvPolynomial (Fin d) ℝ) :
    dunklGaussInner d β (X i * f) g = dunklGaussInner d β f (dunklOp d ((β : ℝ) / 2) i g) := by
  set θ : ℝ := (β : ℝ) / 2
  set H : MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ := dunklHeat d θ (-(1 / 2 : ℝ))
  have hHX : H (X i * f) = X i * H f - dunklOp d θ i (H f) := by
    have h := dunklHeat_mul_X d θ (-(1 / 2 : ℝ)) i f
    rw [show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by ring, neg_one_smul, ← sub_eq_add_neg] at h; exact h
  rw [dunklGaussInner_def, dunklGaussInner_def]; congr 1
  change ∫ r, eval r (H (X i * f)) * eval r (H g) * dunklGaussWeight d β r =
    ∫ r, eval r (H f) * eval r (H (dunklOp d θ i g)) * dunklGaussWeight d β r
  rw [hHX, dunklHeat_comm_dunklOp]
  calc ∫ r, eval r (X i * H f - dunklOp d θ i (H f)) * eval r (H g) * dunklGaussWeight d β r
      = ∫ r, eval r (H g) * eval r (X i * H f - dunklOp d θ i (H f)) * dunklGaussWeight d β r :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    _ = ∫ r, eval r (dunklOp d θ i (H g)) * eval r (H f) * dunklGaussWeight d β r :=
        (integral_dunklOp_mul_dunklGaussWeight d β i (H g) (H f)).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

private lemma dunklOp_foldr_comm (d : ℕ) (θ : ℝ) (i : Fin d) (L : List (Fin d))
    (g : MvPolynomial (Fin d) ℝ) :
    L.foldr (fun j h ↦ dunklOp d θ j h) (dunklOp d θ i g) =
      dunklOp d θ i (L.foldr (fun j h ↦ dunklOp d θ j h) g) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.foldr_cons]; rw [ih, dunklOp_comm]

private lemma dunklGaussInner_mul_listProd_X (d : ℕ) (β : ℕ) (L : List (Fin d))
    (f g : MvPolynomial (Fin d) ℝ) :
    dunklGaussInner d β ((L.map X).prod * f) g =
      dunklGaussInner d β f (L.foldr (fun i h ↦ dunklOp d ((β : ℝ) / 2) i h) g) := by
  induction L generalizing g with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons, mul_assoc, List.foldr_cons]
    rw [dunklGaussInner_mul_X, ih, dunklOp_foldr_comm]

/-- Adjointness of multiplication by $\prod_i X_i$ and the product of Dunkl operators. -/
theorem dunklGaussInner_mul_prod_X (d : ℕ) (β : ℕ) (f g : MvPolynomial (Fin d) ℝ) :
    dunklGaussInner d β ((∏ i : Fin d, X i) * f) g =
      dunklGaussInner d β f
        ((List.finRange d).foldr (fun i h ↦ dunklOp d ((β : ℝ) / 2) i h) g) := by
  rw [show (∏ i : Fin d, (X i : MvPolynomial (Fin d) ℝ)) = ((List.finRange d).map X).prod by
    have hval : (Finset.univ : Finset (Fin d)).val = ↑(List.finRange d) := by
      ext i; simp [List.count_finRange]
    rw [Finset.prod_eq_multiset_prod, hval, Multiset.map_coe, Multiset.prod_coe]]
  exact dunklGaussInner_mul_listProd_X d β (List.finRange d) f g

/-- Positive definiteness of the Dunkl-Gaussian inner product on nonzero polynomials. -/
theorem dunklGaussInner_self_pos (d : ℕ) (β : ℕ) {f : MvPolynomial (Fin d) ℝ}
    (hf : f ≠ 0) : 0 < dunklGaussInner d β f f := by
  rw [dunklGaussInner_def]
  refine mul_pos (inv_pos.mpr (dunklGaussConst_pos d β)) ?_
  set h : MvPolynomial (Fin d) ℝ := dunklHeat d ((β : ℝ) / 2) (-(1 / 2 : ℝ)) f
  have hh_ne : h ≠ 0 := fun hh0 ↦ by
    have hinv := dunklHeat_comp_dunklHeat d ((β : ℝ) / 2) (1 / 2 : ℝ) (-(1 / 2 : ℝ)) f
    rw [show (1 / 2 : ℝ) + -(1 / 2 : ℝ) = 0 by ring, dunklHeat_zero] at hinv
    change dunklHeat d ((β : ℝ) / 2) (1 / 2 : ℝ) h = f at hinv
    exact hf (hinv.symm.trans (by rw [hh0, map_zero]))
  set V : MvPolynomial (Fin d) ℝ :=
    ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (X i - X j : MvPolynomial (Fin d) ℝ)
  have hV_ne : V ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj h0 ↦ by
      have heval := congrArg (eval (fun k : Fin d ↦ (k : ℝ))) h0
      simp only [map_sub, eval_X, map_zero, sub_eq_zero] at heval
      exact (show (i : ℝ) < (j : ℝ) by exact_mod_cast Finset.mem_Ioi.mp hj).ne heval
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin d → ℝ, eval r₀ (h * V) ≠ 0 := by
    by_contra hall; push Not at hall
    exact mul_ne_zero hh_ne hV_ne (MvPolynomial.funext fun r ↦ by rw [hall r, map_zero])
  have hr₀_h : eval r₀ h ≠ 0 := fun h0 ↦ hr₀ (by simp [h0])
  have hr₀_V : eval r₀ V ≠ 0 := fun h0 ↦ hr₀ (by simp [h0])
  have hr₀_w : dunklGaussWeight d β r₀ ≠ 0 := by
    rw [dunklGaussWeight_def]
    refine mul_ne_zero (Real.exp_pos _).ne'
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
        pow_ne_zero β (abs_ne_zero.mpr fun h0 ↦ hr₀_V <| by
          simp only [V, map_prod, map_sub, eval_X]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero hj h0)))
  exact integral_pos_of_integrable_nonneg_ne_zero
    (((continuous_eval_mv d h).mul (continuous_eval_mv d h)).mul (continuous_dunklGaussWeight d β))
    (integrable_eval_mul_eval_dunklGaussWeight d β h h)
    (fun r ↦ mul_nonneg (mul_self_nonneg _) (dunklGaussWeight_nonneg d β r))
    (mul_ne_zero (mul_ne_zero hr₀_h hr₀_h) hr₀_w)

/-- Nondegeneracy of the Dunkl-Gaussian pairing on symmetric polynomials. -/
theorem eq_of_dunklGaussInner_eq_isSymmetric (d : ℕ) (β : ℕ)
    {f g : MvPolynomial (Fin d) ℝ} (hf : f.IsSymmetric) (hg : g.IsSymmetric)
    (h : ∀ p : MvPolynomial (Fin d) ℝ, p.IsSymmetric →
      dunklGaussInner d β p f = dunklGaussInner d β p g) : f = g := by
  by_contra hne
  have hsym : (f - g).IsSymmetric := fun e ↦ by rw [map_sub, hf e, hg e]
  have h0 : dunklGaussInner d β (f - g) (f - g) = 0 := by
    rw [dunklGaussInner_sub_right, h (f - g) hsym, sub_self]
  exact (dunklGaussInner_self_pos d β (sub_ne_zero.mpr hne)).ne' h0

end PaperLib.MvPolynomial
