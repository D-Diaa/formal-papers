module

public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Linear and Off-Diagonal Permutation Statistics and Exact Moments

Foundational algebraic and second-moment theory for linear and double-indexed off-diagonal
permutation statistics on a finite type $\alpha$ under `Equiv.Perm.uniformMeasure α`:

1. **Linear permutation statistics (`Equiv.Perm.linearStat`)**: algebraic identities (identity,
   inversion, bilinearity, constant weights, mean-centering shift, and transposition increment),
   exact expectation, and centered and uncentered variance formulas under
   `Equiv.Perm.uniformMeasure`.
2. **Double-indexed off-diagonal permutation statistics (`Equiv.Perm.offDiagStat`)**: exact
   expectation, exact four-index overlap variance decomposition under `Equiv.Perm.uniformMeasure`
   for symmetric kernels with zero off-diagonal row sums on the second factor, and exact covariance
   orthogonality against every linear permutation statistic.

## Main declarations

- `Equiv.Perm.linearStat`, `Equiv.Perm.linearStat_sub_mean`, `Equiv.Perm.linearStat_mul_swap_sub`,
  `Equiv.Perm.integral_linearStat_uniformMeasure`,
  `Equiv.Perm.variance_linearStat_uniformMeasure_of_sum_eq_zero`,
  `Equiv.Perm.variance_linearStat_uniformMeasure`,
  `Equiv.Perm.variance_linearStat_uniformMeasure_uncentered`.
- `Equiv.Perm.offDiagStat`, `Equiv.Perm.integral_offDiagStat_uniformMeasure`,
  `Equiv.Perm.variance_offDiagStat_uniformMeasure_of_rowSum_zero`,
  `Equiv.Perm.covariance_offDiagStat_linearStat_uniformMeasure_of_rowSum_zero`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Finset ProbabilityTheory

namespace Equiv.Perm

/-! ### 1. Linear Permutation Statistics and Exact First and Second Moments -/

section LinearStatAlgebra

variable {α : Type*} [Fintype α]

/-- Linear permutation statistic $L_{a, b}(\sigma) = \sum_{i \in \alpha} a(i)\,b(\sigma(i))$
associated with weight vectors $a, b : \alpha \to \mathbb{R}$ on a finite type $\alpha$. -/
def linearStat (a b : α → ℝ) (σ : Perm α) : ℝ :=
  ∑ i, a i * b (σ i)

/-- Definitional unfolding of `Equiv.Perm.linearStat`. -/
theorem linearStat_def (a b : α → ℝ) (σ : Perm α) :
    σ.linearStat a b = ∑ i, a i * b (σ i) :=
  rfl

/-- Pointwise evaluation of `Equiv.Perm.linearStat`. -/
@[simp, grind =]
theorem linearStat_apply (a b : α → ℝ) (σ : Perm α) :
    σ.linearStat a b = ∑ i, a i * b (σ i) :=
  rfl

/-- Evaluating `linearStat a b` at the identity permutation gives the standard inner product
$\sum_{i \in \alpha} a(i)\,b(i)$. -/
theorem linearStat_one (a b : α → ℝ) :
    (1 : Perm α).linearStat a b = ∑ i, a i * b i := by
  simp

/-- Evaluating `linearStat a b` at $\sigma^{-1}$ swaps the weight vectors $a$ and $b$. -/
theorem linearStat_inv (a b : α → ℝ) (σ : Perm α) :
    σ⁻¹.linearStat a b = σ.linearStat b a := by
  rw [linearStat_def, linearStat_def, ← Equiv.sum_comp σ (fun i ↦ a i * b (σ⁻¹ i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Additivity of `linearStat` in its left weight vector. -/
theorem linearStat_add_left (a₁ a₂ b : α → ℝ) (σ : Perm α) :
    σ.linearStat (a₁ + a₂) b = σ.linearStat a₁ b + σ.linearStat a₂ b := by
  simp [add_mul, Finset.sum_add_distrib]

/-- Additivity of `linearStat` in its right weight vector. -/
theorem linearStat_add_right (a b₁ b₂ : α → ℝ) (σ : Perm α) :
    σ.linearStat a (b₁ + b₂) = σ.linearStat a b₁ + σ.linearStat a b₂ := by
  simp [mul_add, Finset.sum_add_distrib]

/-- When the left weight vector is constant with value $c$, `linearStat` evaluates to
$c \sum_{j \in \alpha} b(j)$ for every permutation $\sigma$. -/
theorem linearStat_const_left (c : ℝ) (b : α → ℝ) (σ : Perm α) :
    σ.linearStat (fun _ ↦ c) b = c * ∑ j, b j := by
  rw [linearStat_def, ← Finset.mul_sum, Equiv.sum_comp σ b]

/-- When the right weight vector is constant with value $c$, `linearStat` evaluates to
$(\sum_{i \in \alpha} a(i)) c$ for every permutation $\sigma$. -/
theorem linearStat_const_right (a : α → ℝ) (c : ℝ) (σ : Perm α) :
    σ.linearStat a (fun _ ↦ c) = (∑ i, a i) * c := by
  rw [linearStat_def, ← Finset.sum_mul]

/-- Mean-centering both weight vectors shifts `σ.linearStat a b` by
$-|\alpha|^{-1} (\sum_i a(i))(\sum_j b(j))$ (valid unconditionally, including empty $\alpha$). -/
theorem linearStat_sub_mean (a b : α → ℝ) (σ : Perm α) :
    σ.linearStat (fun i ↦ a i - (Fintype.card α : ℝ)⁻¹ * ∑ k, a k)
        (fun j ↦ b j - (Fintype.card α : ℝ)⁻¹ * ∑ k, b k) =
      σ.linearStat a b - (Fintype.card α : ℝ)⁻¹ * (∑ i, a i) * (∑ j, b j) := by
  by_cases hα : Nonempty α
  · set n : ℝ := (Fintype.card α : ℝ)
    have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    set ma : ℝ := n⁻¹ * ∑ k, a k
    set mb : ℝ := n⁻¹ * ∑ k, b k
    have hsum_b : ∑ i, b (σ i) = ∑ j, b j := Equiv.sum_comp σ b
    have hexp : ∀ i : α, (a i - ma) * (b (σ i) - mb) =
        a i * b (σ i) - ma * b (σ i) - a i * mb + ma * mb := fun _ ↦ by ring
    rw [linearStat_def, linearStat_def, Finset.sum_congr rfl fun i _ ↦ hexp i]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_b]
    dsimp only [ma, mb, n]
    field_simp [hn]
    ring
  · have : IsEmpty α := not_nonempty_iff.mp hα
    simp

/-- Transposition increment identity: right-multiplying $\sigma$ by `Equiv.swap i j` changes
`linearStat a b` by $-(a(i) - a(j))(b(\sigma(i)) - b(\sigma(j)))$. -/
theorem linearStat_mul_swap_sub [DecidableEq α] (a b : α → ℝ) (σ : Perm α) (i j : α) :
    (σ * Equiv.swap i j).linearStat a b - σ.linearStat a b =
      -(a i - a j) * (b (σ i) - b (σ j)) := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [linearStat_def, linearStat_def, ← Finset.sum_sub_distrib]
    have h1 : ∀ k ∈ (Finset.univ.erase i).erase j,
        a k * b ((σ * Equiv.swap i j) k) - a k * b (σ k) = 0 := by
      intro k hk
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hki hkj, sub_self]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
      Finset.sum_eq_zero h1, add_zero]
    simp only [Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring

end LinearStatAlgebra

/-! ### 2. Double-Indexed Off-Diagonal Permutation Statistics and Exact Overlap Moments -/

section OffDiagStatAlgebra

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Double-indexed off-diagonal permutation statistic
$Q_{A, B}(\sigma) = \sum_{i \in \alpha} \sum_{j \in \alpha \setminus \{i\}} A(i, j)\,
B(\sigma(i), \sigma(j))$ on a finite type $\alpha$. -/
def offDiagStat (A B : α → α → ℝ) (σ : Perm α) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, A i j * B (σ i) (σ j)

/-- Definitional unfolding of `Equiv.Perm.offDiagStat`. -/
theorem offDiagStat_def (A B : α → α → ℝ) (σ : Perm α) :
    σ.offDiagStat A B = ∑ i, ∑ j ∈ Finset.univ.erase i, A i j * B (σ i) (σ j) :=
  rfl

/-- Pointwise evaluation of `Equiv.Perm.offDiagStat`. -/
@[simp, grind =]
theorem offDiagStat_apply (A B : α → α → ℝ) (σ : Perm α) :
    σ.offDiagStat A B = ∑ i, ∑ j ∈ Finset.univ.erase i, A i j * B (σ i) (σ j) :=
  rfl

private lemma sum_offDiag_quad_partition (f : α → α → α → α → ℝ) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k, ∑ l ∈ Finset.univ.erase k, f i j k l) =
      (∑ i, ∑ j ∈ Finset.univ.erase i, (f i j i j + f i j j i)) +
      ((∑ i, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, f i j i l) +
       (∑ i, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, f i j j l) +
       (∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j, f i j k i) +
       (∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j, f i j k j)) +
      ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        ∑ l ∈ ((Finset.univ.erase i).erase j).erase k, f i j k l := by
  have hinner (i j : α) (hij : j ∈ Finset.univ.erase i) :
      (∑ k, ∑ l ∈ Finset.univ.erase k, f i j k l) =
        (f i j i j + f i j j i) +
        ((∑ l ∈ (Finset.univ.erase i).erase j, f i j i l) +
         (∑ l ∈ (Finset.univ.erase i).erase j, f i j j l) +
         (∑ k ∈ (Finset.univ.erase i).erase j, f i j k i) +
         (∑ k ∈ (Finset.univ.erase i).erase j, f i j k j)) +
        ∑ k ∈ (Finset.univ.erase i).erase j,
          ∑ l ∈ ((Finset.univ.erase i).erase j).erase k, f i j k l := by
    have hji : j ≠ i := (Finset.mem_erase.mp hij).1
    have houter : (∑ k, ∑ l ∈ Finset.univ.erase k, f i j k l) =
        (∑ l ∈ Finset.univ.erase i, f i j i l) + ((∑ l ∈ Finset.univ.erase j, f i j j l) +
          ∑ k ∈ (Finset.univ.erase i).erase j, ∑ l ∈ Finset.univ.erase k, f i j k l) := by
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ ∑ l ∈ Finset.univ.erase k, f i j k l)
        (Finset.mem_univ i), ← Finset.add_sum_erase (Finset.univ.erase i)
        (fun k ↦ ∑ l ∈ Finset.univ.erase k, f i j k l) hij]
    have hk_i := (Finset.add_sum_erase (Finset.univ.erase i) (fun l ↦ f i j i l) hij).symm
    have hk_j : ∑ l ∈ Finset.univ.erase j, f i j j l =
        f i j j i + ∑ l ∈ (Finset.univ.erase i).erase j, f i j j l := by
      have herase_comm : (Finset.univ.erase j).erase i = (Finset.univ.erase i).erase j := by
        ext x; simp [and_comm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩),
        herase_comm]
    have hk_rest : ∀ k ∈ (Finset.univ.erase i).erase j,
        ∑ l ∈ Finset.univ.erase k, f i j k l =
          f i j k i + (f i j k j + ∑ l ∈ ((Finset.univ.erase i).erase j).erase k, f i j k l) := by
      intro k hk
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have herase3 : ((Finset.univ.erase k).erase i).erase j =
          ((Finset.univ.erase i).erase j).erase k := by
        ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩),
        ← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩⟩),
        herase3]
    rw [houter, hk_i, hk_j, Finset.sum_congr rfl hk_rest]
    simp only [Finset.sum_add_distrib]; ring
  have hrow (i : α) : (∑ j ∈ Finset.univ.erase i, ∑ k, ∑ l ∈ Finset.univ.erase k, f i j k l) =
      (∑ j ∈ Finset.univ.erase i, (f i j i j + f i j j i)) +
      ((∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, f i j i l) +
       (∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, f i j j l) +
       (∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j, f i j k i) +
       (∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j, f i j k j)) +
      ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        ∑ l ∈ ((Finset.univ.erase i).erase j).erase k, f i j k l := by
    rw [Finset.sum_congr rfl (hinner i)]; simp only [Finset.sum_add_distrib]
  simp_rw [hrow, Finset.sum_add_distrib]

private lemma sum_offDiag_triple_symm_eq (M : α → α → ℝ) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, M i j * M i l) =
      (∑ i, (∑ j ∈ Finset.univ.erase i, M i j) ^ 2) -
        ∑ i, ∑ j ∈ Finset.univ.erase i, (M i j) ^ 2 := by
  have hrow (i : α) :
      (∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, M i j * M i l) =
        (∑ j ∈ Finset.univ.erase i, M i j) ^ 2 - ∑ j ∈ Finset.univ.erase i, (M i j) ^ 2 := by
    have hj : ∀ j ∈ Finset.univ.erase i,
        ∑ l ∈ (Finset.univ.erase i).erase j, M i j * M i l =
          M i j * (∑ l ∈ Finset.univ.erase i, M i l) - (M i j) ^ 2 := fun j hj ↦ by
      rw [← Finset.mul_sum, Finset.sum_erase_eq_sub hj]; ring
    rw [Finset.sum_congr rfl hj, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
  simp_rw [hrow, Finset.sum_sub_distrib]

private lemma sum_offDiag_triple_swap_eq {M : α → α → ℝ}
    (hMsym : ∀ i j, M i j = M j i) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, M i j * M j l) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, M i j * M i l := by
  have hswap12 : (∑ i, ∑ j ∈ Finset.univ.erase i,
        ∑ l ∈ (Finset.univ.erase i).erase j, M i j * M j l) =
      ∑ j, ∑ i ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase i).erase j, M i j * M j l := by
    simp_rw [Finset.sum_erase_eq_sub (h := Finset.mem_univ _)]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm]
  rw [hswap12]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have herase : (Finset.univ.erase i).erase j = (Finset.univ.erase j).erase i := by
    ext x; simp [and_comm]
  rw [herase]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hMsym i j]

private lemma sum_offDiag_disjoint_symm_eq {M : α → α → ℝ}
    (hMsym : ∀ i j, M i j = M j i) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
      ∑ l ∈ ((Finset.univ.erase i).erase j).erase k, M i j * M k l) =
      (∑ i, ∑ j ∈ Finset.univ.erase i, M i j) ^ 2 +
        2 * (∑ i, ∑ j ∈ Finset.univ.erase i, (M i j) ^ 2) -
        4 * ∑ i, (∑ j ∈ Finset.univ.erase i, M i j) ^ 2 := by
  have htotal : (∑ i, ∑ j ∈ Finset.univ.erase i, M i j) ^ 2 =
      ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k, ∑ l ∈ Finset.univ.erase k, M i j * M k l := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
  rw [sum_offDiag_quad_partition (fun i j k l ↦ M i j * M k l)] at htotal
  have h2 : (∑ i, ∑ j ∈ Finset.univ.erase i, (M i j * M i j + M i j * M j i)) =
      2 * ∑ i, ∑ j ∈ Finset.univ.erase i, (M i j) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hMsym j i]; ring
  have h3base := sum_offDiag_triple_symm_eq M
  have h3b := sum_offDiag_triple_swap_eq hMsym
  have h3c : (∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j, M i j * M k i) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, M i j * M i l :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by rw [hMsym k i]
  have h3d : (∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j, M i j * M k j) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, M i j * M i l := by
    rw [← h3b]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by rw [hMsym k j]
  linarith

end OffDiagStatAlgebra

section FinMeasurableSpace

/-- Canonical discrete measurable-space structure on the finite symmetric group
`Equiv.Perm (Fin n)`, matching Mathlib's `Fin.instMeasurableSpace`. -/
instance instMeasurableSpaceFin (n : ℕ) : MeasurableSpace (Perm (Fin n)) := ⊤

/-- Every subset of `Equiv.Perm (Fin n)` is measurable under `instMeasurableSpaceFin`. -/
instance instDiscreteMeasurableSpaceFin (n : ℕ) : DiscreteMeasurableSpace (Perm (Fin n)) :=
  ⟨fun _ ↦ trivial⟩

end FinMeasurableSpace

section PermTupleExpectations

private lemma integral_ite_eq_uniformMeasure_real {β : Type*} [Finite β]
    [MeasurableSpace (Perm β)] [MeasurableSingletonClass (Perm β)] (P : Perm β → Prop)
    [DecidablePred P] :
    ∫ σ, (if P σ then (1 : ℝ) else 0) ∂uniformMeasure β =
      (uniformMeasure β).real {σ : Perm β | P σ} := by
  have heq : (fun σ : Perm β ↦ if P σ then (1 : ℝ) else 0) =
      {σ : Perm β | P σ}.indicator (1 : Perm β → ℝ) := by
    ext σ; by_cases h : P σ <;> simp [h]
  rw [heq, integral_indicator_one (_root_.Set.Finite.measurableSet (_root_.Set.toFinite _))]

variable {α : Type*} [Fintype α] [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)]

private lemma integral_apply_uniformMeasure (f : α → ℝ) (i : α) :
    ∫ σ, f (σ i) ∂uniformMeasure α = (Fintype.card α : ℝ)⁻¹ * ∑ r, f r := by
  classical
  have hpart (σ : Perm α) : f (σ i) = ∑ r : α, f r * if σ i = r then 1 else 0 := by
    rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro r _ hri; simp [hri.symm]
    · simp
  simp_rw [hpart]
  rw [integral_finsetSum _ fun r _ ↦ integrable_uniformMeasure _]
  have hterm (r : α) :
      ∫ σ, f r * (if σ i = r then (1 : ℝ) else 0) ∂uniformMeasure α =
        f r * (Fintype.card α : ℝ)⁻¹ := by
    rw [integral_const_mul, integral_ite_eq_uniformMeasure_real, uniformMeasure_real_apply_eq]
  simp_rw [hterm, ← Finset.sum_mul, mul_comm]

private lemma integral_apply_pair_uniformMeasure [DecidableEq α] (hcard : 2 ≤ Fintype.card α)
    (f : α → α → ℝ) {i j : α} (hij : i ≠ j) :
    ∫ σ, f (σ i) (σ j) ∂uniformMeasure α =
      ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))⁻¹ *
        ∑ r, ∑ s ∈ Finset.univ.erase r, f r s := by
  classical
  have hpart (σ : Perm α) :
      f (σ i) (σ j) =
        ∑ r : α, ∑ s ∈ Finset.univ.erase r,
          f r s * if σ i = r ∧ σ j = s then 1 else 0 := by
    rw [Finset.sum_eq_single (σ i)]
    · rw [Finset.sum_eq_single (σ j)]
      · simp
      · intro s _ hs; simp [hs.symm]
      · intro hmem
        exact (hmem (Finset.mem_erase.mpr ⟨σ.injective.ne hij.symm, Finset.mem_univ _⟩)).elim
    · intro r _ hri
      exact Finset.sum_eq_zero fun s _ ↦ by simp [hri.symm]
    · simp
  simp_rw [hpart]
  rw [integral_finsetSum _ fun r _ ↦ integrable_uniformMeasure _]
  have _ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hrow (r : α) :
      (∫ σ, ∑ s ∈ Finset.univ.erase r,
          f r s * (if σ i = r ∧ σ j = s then (1 : ℝ) else 0) ∂uniformMeasure α) =
        ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))⁻¹ *
          ∑ s ∈ Finset.univ.erase r, f r s := by
    rw [integral_finsetSum _ fun s _ ↦ integrable_uniformMeasure _]
    have hterm : ∀ s ∈ Finset.univ.erase r,
        (∫ σ, f r s * (if σ i = r ∧ σ j = s then (1 : ℝ) else 0) ∂uniformMeasure α) =
          ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))⁻¹ * f r s := by
      intro s hs
      have hsr : r ≠ s := (Finset.mem_erase.mp hs).1.symm
      rw [integral_const_mul, integral_ite_eq_uniformMeasure_real,
        uniformMeasure_real_apply_pair_eq hij hsr, one_div, mul_comm]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  simp_rw [hrow, ← Finset.mul_sum]

private lemma uniformMeasure_real_apply_triple_eq (hcard : 3 ≤ Fintype.card α)
    {i₁ i₂ i₃ r₁ r₂ r₃ : α} (hi12 : i₁ ≠ i₂) (hi13 : i₁ ≠ i₃) (hi23 : i₂ ≠ i₃)
    (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃) (hr23 : r₂ ≠ r₃) :
    (uniformMeasure α).real {σ : Perm α | σ i₁ = r₁ ∧ σ i₂ = r₂ ∧ σ i₃ = r₃} =
      ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) * ((Fintype.card α : ℝ) - 2))⁻¹ := by
  classical
  let s : Finset α := {i₁, i₂, i₃}
  let g : α → α := fun x ↦ if x = i₁ then r₁ else if x = i₂ then r₂ else r₃
  have hs : #s = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hi12, hi13]), Finset.card_pair hi23]
  have hinj : _root_.Set.InjOn g s := by
    intro x hx y hy hxy
    simp only [s, Finset.coe_insert, Finset.coe_singleton, _root_.Set.mem_insert_iff,
      _root_.Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp [g, hi12.symm, hi13.symm, hi23.symm, hr12, hr12.symm, hr13, hr13.symm, hr23,
        hr23.symm] at hxy ⊢
  have heq : {σ : Perm α | σ i₁ = r₁ ∧ σ i₂ = r₂ ∧ σ i₃ = r₃} =
      {σ : Perm α | ∀ x ∈ s, σ x = g x} := by
    ext σ
    simp [s, g, hi12.symm, hi13.symm, hi23.symm]
  rw [heq, uniformMeasure_real_eqOn_finset_eq_inv_descFactorial s g hinj, hs]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, tsub_zero, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ Fintype.card α), Nat.cast_sub (by omega : 2 ≤ Fintype.card α),
    Nat.cast_one, Nat.cast_ofNat]
  congr 1
  ring

private lemma uniformMeasure_real_apply_quad_eq (hcard : 4 ≤ Fintype.card α)
    {i₁ i₂ i₃ i₄ r₁ r₂ r₃ r₄ : α}
    (hi12 : i₁ ≠ i₂) (hi13 : i₁ ≠ i₃) (hi14 : i₁ ≠ i₄)
    (hi23 : i₂ ≠ i₃) (hi24 : i₂ ≠ i₄) (hi34 : i₃ ≠ i₄)
    (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃) (hr14 : r₁ ≠ r₄)
    (hr23 : r₂ ≠ r₃) (hr24 : r₂ ≠ r₄) (hr34 : r₃ ≠ r₄) :
    (uniformMeasure α).real {σ : Perm α | σ i₁ = r₁ ∧ σ i₂ = r₂ ∧ σ i₃ = r₃ ∧ σ i₄ = r₄} =
      ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) *
        ((Fintype.card α : ℝ) - 2) * ((Fintype.card α : ℝ) - 3))⁻¹ := by
  classical
  let s : Finset α := {i₁, i₂, i₃, i₄}
  let g : α → α := fun x ↦
    if x = i₁ then r₁ else if x = i₂ then r₂ else if x = i₃ then r₃ else r₄
  have hs : #s = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hi12, hi13, hi14]),
      Finset.card_insert_of_notMem (by simp [hi23, hi24]), Finset.card_pair hi34]
  have hinj : _root_.Set.InjOn g s := by
    intro x hx y hy hxy
    simp only [s, Finset.coe_insert, Finset.coe_singleton, _root_.Set.mem_insert_iff,
      _root_.Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      simp [g, hi12.symm, hi13.symm, hi14.symm, hi23.symm, hi24.symm, hi34.symm,
        hr12, hr12.symm, hr13, hr13.symm, hr14, hr14.symm, hr23, hr23.symm, hr24, hr24.symm,
        hr34, hr34.symm] at hxy ⊢
  have heq : {σ : Perm α | σ i₁ = r₁ ∧ σ i₂ = r₂ ∧ σ i₃ = r₃ ∧ σ i₄ = r₄} =
      {σ : Perm α | ∀ x ∈ s, σ x = g x} := by
    ext σ
    simp [s, g, hi12.symm, hi13.symm, hi14.symm, hi23.symm, hi24.symm, hi34.symm]
  rw [heq, uniformMeasure_real_eqOn_finset_eq_inv_descFactorial s g hinj, hs]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, tsub_zero, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ Fintype.card α), Nat.cast_sub (by omega : 2 ≤ Fintype.card α),
    Nat.cast_sub (by omega : 3 ≤ Fintype.card α), Nat.cast_one, Nat.cast_ofNat]
  congr 1
  ring

private lemma integral_apply_triple_uniformMeasure [DecidableEq α] (hcard : 3 ≤ Fintype.card α)
    (f : α → α → α → ℝ) {i j k : α} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∫ σ, f (σ i) (σ j) (σ k) ∂uniformMeasure α =
      ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) * ((Fintype.card α : ℝ) - 2))⁻¹ *
        ∑ r, ∑ s ∈ Finset.univ.erase r, ∑ t ∈ (Finset.univ.erase r).erase s, f r s t := by
  classical
  have hpart (σ : Perm α) :
      f (σ i) (σ j) (σ k) =
        ∑ r : α, ∑ s ∈ Finset.univ.erase r, ∑ t ∈ (Finset.univ.erase r).erase s,
          f r s t * if σ i = r ∧ σ j = s ∧ σ k = t then 1 else 0 := by
    rw [Finset.sum_eq_single (σ i)]
    · rw [Finset.sum_eq_single (σ j)]
      · rw [Finset.sum_eq_single (σ k)]
        · simp
        · intro t _ ht; simp [ht.symm]
        · intro h; exact (h (Finset.mem_erase.mpr ⟨σ.injective.ne hjk.symm,
            Finset.mem_erase.mpr ⟨σ.injective.ne hik.symm, Finset.mem_univ _⟩⟩)).elim
      · intro s _ hs; exact Finset.sum_eq_zero fun t _ ↦ by simp [hs.symm]
      · intro h; exact (h (Finset.mem_erase.mpr ⟨σ.injective.ne hij.symm, Finset.mem_univ _⟩)).elim
    · intro r _ hr
      exact Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ by simp [hr.symm]
    · simp
  simp_rw [hpart]
  set c : ℝ := ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) * ((Fintype.card α : ℝ) - 2))⁻¹
  rw [integral_finsetSum _ fun r _ ↦ integrable_uniformMeasure _]
  have hrow (r : α) :
      (∫ σ, ∑ s ∈ Finset.univ.erase r, ∑ t ∈ (Finset.univ.erase r).erase s,
          f r s t * (if σ i = r ∧ σ j = s ∧ σ k = t then (1 : ℝ) else 0)
          ∂uniformMeasure α) =
        c * ∑ s ∈ Finset.univ.erase r, ∑ t ∈ (Finset.univ.erase r).erase s, f r s t := by
    rw [integral_finsetSum _ fun s _ ↦ integrable_uniformMeasure _]
    have hs : ∀ s ∈ Finset.univ.erase r,
        (∫ σ, ∑ t ∈ (Finset.univ.erase r).erase s,
            f r s t * (if σ i = r ∧ σ j = s ∧ σ k = t then (1 : ℝ) else 0)
            ∂uniformMeasure α) =
          c * ∑ t ∈ (Finset.univ.erase r).erase s, f r s t := fun s hsmem ↦ by
      have hrs : r ≠ s := (Finset.mem_erase.mp hsmem).1.symm
      rw [integral_finsetSum _ fun t _ ↦ integrable_uniformMeasure _]
      have ht : ∀ t ∈ (Finset.univ.erase r).erase s,
          (∫ σ, f r s t * (if σ i = r ∧ σ j = s ∧ σ k = t then (1 : ℝ) else 0)
              ∂uniformMeasure α) = c * f r s t := fun t htmem ↦ by
        have hst : s ≠ t := (Finset.mem_erase.mp htmem).1.symm
        have hrt : r ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp htmem).2).1.symm
        rw [integral_const_mul, integral_ite_eq_uniformMeasure_real,
          uniformMeasure_real_apply_triple_eq hcard hij hik hjk hrs hrt hst, mul_comm]
      rw [Finset.sum_congr rfl ht, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hs, ← Finset.mul_sum]
  simp_rw [hrow, ← Finset.mul_sum]

/-- Expected value of a linear permutation statistic under `Equiv.Perm.uniformMeasure`:
$\mathbb{E}[\sigma.\mathrm{linearStat}\ a\ b] = |\alpha|^{-1} (\sum_i a(i))(\sum_j b(j))$. -/
theorem integral_linearStat_uniformMeasure (a b : α → ℝ) :
    ∫ σ, σ.linearStat a b ∂uniformMeasure α =
      (Fintype.card α : ℝ)⁻¹ * (∑ i, a i) * (∑ j, b j) := by
  simp_rw [linearStat_def]
  rw [integral_finsetSum _ fun i _ ↦ integrable_uniformMeasure _]
  have hterm (i : α) :
      ∫ σ, a i * b (σ i) ∂uniformMeasure α =
        a i * ((Fintype.card α : ℝ)⁻¹ * ∑ j, b j) := by
    rw [integral_const_mul, integral_apply_uniformMeasure]
  simp_rw [hterm, ← Finset.sum_mul]
  ring

/-- Exact variance of a centered linear permutation statistic ($\sum_i a(i) = 0$,
$\sum_j b(j) = 0$) on a finite type of cardinality $|\alpha| \ge 2$:
$\mathrm{Var}(\sigma.\mathrm{linearStat}\ a\ b) =
(|\alpha| - 1)^{-1} (\sum_i a(i)^2)(\sum_j b(j)^2)$. -/
theorem variance_linearStat_uniformMeasure_of_sum_eq_zero (hcard : 2 ≤ Fintype.card α)
    {a b : α → ℝ} (ha : ∑ i, a i = 0) (hb : ∑ j, b j = 0) :
    variance (fun σ : Perm α ↦ σ.linearStat a b) (uniformMeasure α) =
      ((Fintype.card α : ℝ) - 1)⁻¹ * (∑ i, a i ^ 2) * (∑ j, b j ^ 2) := by
  classical
  have _ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hmean : ∫ σ, σ.linearStat a b ∂uniformMeasure α = 0 := by
    rw [integral_linearStat_uniformMeasure, ha, mul_zero, zero_mul]
  rw [variance_eq_integral (measurable_of_finite _).aemeasurable, hmean]
  simp only [sub_zero]
  have hsq (σ : Perm α) : (σ.linearStat a b) ^ 2 =
      (∑ i, a i ^ 2 * b (σ i) ^ 2) +
        ∑ i, ∑ j ∈ Finset.univ.erase i, (a i * a j) * (b (σ i) * b (σ j)) := by
    rw [linearStat_def, sq, Finset.sum_mul]
    have hsplit (i : α) :
        (a i * b (σ i)) * (∑ j, a j * b (σ j)) =
          a i ^ 2 * b (σ i) ^ 2 +
            ∑ j ∈ Finset.univ.erase i, (a i * a j) * (b (σ i) * b (σ j)) := by
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
  simp_rw [hsq]
  rw [integral_add (integrable_uniformMeasure _) (integrable_uniformMeasure _),
    integral_finsetSum _ fun i _ ↦ integrable_uniformMeasure _,
    integral_finsetSum _ fun i _ ↦ integrable_uniformMeasure _]
  have hdiag (i : α) :
      ∫ σ, a i ^ 2 * b (σ i) ^ 2 ∂uniformMeasure α =
        a i ^ 2 * ((Fintype.card α : ℝ)⁻¹ * ∑ j, b j ^ 2) := by
    rw [integral_const_mul, integral_apply_uniformMeasure (fun r ↦ b r ^ 2) i]
  have hoff (i : α) :
      (∫ σ, ∑ j ∈ Finset.univ.erase i, (a i * a j) * (b (σ i) * b (σ j)) ∂uniformMeasure α) =
        ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))⁻¹ *
          (∑ r, ∑ s ∈ Finset.univ.erase r, b r * b s) *
          ∑ j ∈ Finset.univ.erase i, a i * a j := by
    rw [integral_finsetSum _ fun j _ ↦ integrable_uniformMeasure _]
    have hterm : ∀ j ∈ Finset.univ.erase i,
        (∫ σ, (a i * a j) * (b (σ i) * b (σ j)) ∂uniformMeasure α) =
          ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))⁻¹ *
            (∑ r, ∑ s ∈ Finset.univ.erase r, b r * b s) * (a i * a j) := by
      intro j hj
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [integral_const_mul, integral_apply_pair_uniformMeasure hcard (fun r s ↦ b r * b s) hij]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum_off_zero {v : α → ℝ} (hv : ∑ k, v k = 0) :
      ∑ r, ∑ s ∈ Finset.univ.erase r, v r * v s = -∑ r, v r ^ 2 := by
    have h1 (r : α) : ∑ s ∈ Finset.univ.erase r, v r * v s = -v r ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ r), hv]
      ring
    simp_rw [h1, Finset.sum_neg_distrib]
  simp_rw [hdiag, hoff]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_off_zero ha, hsum_off_zero hb]
  set n : ℝ := (Fintype.card α : ℝ)
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hcard
  have hn0 : n ≠ 0 := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  field_simp [hn0, hn1]
  ring

/-- Centered variance formula for `Equiv.Perm.linearStat` under `Equiv.Perm.uniformMeasure` when
$|\alpha| \ge 2$:
$\mathrm{Var}(\sigma.\mathrm{linearStat}\ a\ b) =
(|\alpha| - 1)^{-1} (\sum_i (a(i) - \bar{a})^2)(\sum_j (b(j) - \bar{b})^2)$. -/
theorem variance_linearStat_uniformMeasure (hcard : 2 ≤ Fintype.card α) (a b : α → ℝ) :
    variance (fun σ : Perm α ↦ σ.linearStat a b) (uniformMeasure α) =
      ((Fintype.card α : ℝ) - 1)⁻¹ *
        (∑ i, (a i - (Fintype.card α : ℝ)⁻¹ * ∑ k, a k) ^ 2) *
        (∑ j, (b j - (Fintype.card α : ℝ)⁻¹ * ∑ k, b k) ^ 2) := by
  have _ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let a' : α → ℝ := fun i ↦ a i - (Fintype.card α : ℝ)⁻¹ * ∑ k, a k
  let b' : α → ℝ := fun j ↦ b j - (Fintype.card α : ℝ)⁻¹ * ∑ k, b k
  have hsum_zero (v : α → ℝ) : ∑ i, (v i - (Fintype.card α : ℝ)⁻¹ * ∑ k, v k) = 0 := by
    have hn : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hn, one_mul, sub_self]
  have hshift : (fun σ : Perm α ↦ σ.linearStat a b) =
      fun σ : Perm α ↦ σ.linearStat a' b' +
        (Fintype.card α : ℝ)⁻¹ * (∑ i, a i) * (∑ j, b j) := by
    ext σ
    have h := linearStat_sub_mean a b σ
    dsimp only [a', b']
    linarith
  rw [hshift, variance_add_const (measurable_of_finite _).aestronglyMeasurable,
    variance_linearStat_uniformMeasure_of_sum_eq_zero hcard (hsum_zero a) (hsum_zero b)]

/-- Uncentered variance formula for `Equiv.Perm.linearStat` under `Equiv.Perm.uniformMeasure` when
$|\alpha| \ge 2$:
$\mathrm{Var}(\sigma.\mathrm{linearStat}\ a\ b) =
(|\alpha|^2 (|\alpha| - 1))^{-1} (|\alpha| \sum_i a(i)^2 - (\sum_i a(i))^2)
(|\alpha| \sum_j b(j)^2 - (\sum_j b(j))^2)$. -/
theorem variance_linearStat_uniformMeasure_uncentered (hcard : 2 ≤ Fintype.card α) (a b : α → ℝ) :
    variance (fun σ : Perm α ↦ σ.linearStat a b) (uniformMeasure α) =
      ((Fintype.card α : ℝ) ^ 2 * ((Fintype.card α : ℝ) - 1))⁻¹ *
        ((Fintype.card α : ℝ) * ∑ i, a i ^ 2 - (∑ i, a i) ^ 2) *
        ((Fintype.card α : ℝ) * ∑ j, b j ^ 2 - (∑ j, b j) ^ 2) := by
  rw [variance_linearStat_uniformMeasure hcard a b]
  set n : ℝ := (Fintype.card α : ℝ)
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hcard
  have hn0 : n ≠ 0 := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  have hss (v : α → ℝ) :
      ∑ i, (v i - n⁻¹ * ∑ k, v k) ^ 2 = n⁻¹ * (n * ∑ i, v i ^ 2 - (∑ i, v i) ^ 2) := by
    have hexp (i : α) : (v i - n⁻¹ * ∑ k, v k) ^ 2 =
        v i ^ 2 - 2 * (n⁻¹ * ∑ k, v k) * v i + (n⁻¹ * ∑ k, v k) ^ 2 := by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [n] at hn0 ⊢
    field_simp [hn0]
    ring
  rw [hss a, hss b]
  field_simp [hn0, hn1]

/-- Expected value of `Equiv.Perm.offDiagStat` under `Equiv.Perm.uniformMeasure` when
$|\alpha| \ge 2$:
$\mathbb{E}[\sigma.\mathrm{offDiagStat}\ A\ B] = (|\alpha|(|\alpha| - 1))^{-1}
(\sum_{i \ne j} A(i, j))(\sum_{r \ne s} B(r, s))$. -/
theorem integral_offDiagStat_uniformMeasure [DecidableEq α] (hcard : 2 ≤ Fintype.card α)
    (A B : α → α → ℝ) :
    ∫ σ, σ.offDiagStat A B ∂uniformMeasure α =
      ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))⁻¹ *
        (∑ i, ∑ j ∈ Finset.univ.erase i, A i j) *
        (∑ r, ∑ s ∈ Finset.univ.erase r, B r s) := by
  simp_rw [offDiagStat_def]
  rw [integral_finsetSum _ fun i _ ↦ integrable_uniformMeasure _]
  have hrow (i : α) :
      (∫ σ, ∑ j ∈ Finset.univ.erase i, A i j * B (σ i) (σ j) ∂uniformMeasure α) =
        ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))⁻¹ *
          (∑ r, ∑ s ∈ Finset.univ.erase r, B r s) *
          ∑ j ∈ Finset.univ.erase i, A i j := by
    rw [integral_finsetSum _ fun j _ ↦ integrable_uniformMeasure _]
    have hterm : ∀ j ∈ Finset.univ.erase i,
        ∫ σ, A i j * B (σ i) (σ j) ∂uniformMeasure α =
          ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))⁻¹ *
            (∑ r, ∑ s ∈ Finset.univ.erase r, B r s) * A i j := by
      intro j hj
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [integral_const_mul, integral_apply_pair_uniformMeasure hcard B hij]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  simp_rw [hrow, ← Finset.mul_sum]
  ring

private lemma integral_apply_triple_rowSum_zero [DecidableEq α] (hcard : 3 ≤ Fintype.card α)
    {B : α → α → ℝ} (hBrow : ∀ r, ∑ s ∈ Finset.univ.erase r, B r s = 0)
    {i j k : α} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∫ σ, B (σ i) (σ j) * B (σ i) (σ k) ∂uniformMeasure α =
      -(((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) * ((Fintype.card α : ℝ) - 2))⁻¹ *
        ∑ r, ∑ s ∈ Finset.univ.erase r, (B r s) ^ 2) := by
  rw [integral_apply_triple_uniformMeasure hcard (fun r s t ↦ B r s * B r t) hij hik hjk]
  have hinner (r : α) :
      ∑ s ∈ Finset.univ.erase r, ∑ t ∈ (Finset.univ.erase r).erase s, B r s * B r t =
        -∑ s ∈ Finset.univ.erase r, (B r s) ^ 2 := by
    have hs : ∀ s ∈ Finset.univ.erase r,
        ∑ t ∈ (Finset.univ.erase r).erase s, B r s * B r t = -(B r s) ^ 2 := fun s hsmem ↦ by
      rw [← Finset.mul_sum, Finset.sum_erase_eq_sub hsmem, hBrow r]; ring
    rw [Finset.sum_congr rfl hs, Finset.sum_neg_distrib]
  simp_rw [hinner, Finset.sum_neg_distrib, mul_neg]

private lemma integral_apply_quad_rowSum_zero [DecidableEq α] (hcard : 4 ≤ Fintype.card α)
    {B : α → α → ℝ} (hBsym : ∀ r s, B r s = B s r)
    (hBrow : ∀ r, ∑ s ∈ Finset.univ.erase r, B r s = 0)
    {i j k l : α} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∫ σ, B (σ i) (σ j) * B (σ k) (σ l) ∂uniformMeasure α =
      2 * (((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) *
        ((Fintype.card α : ℝ) - 2) * ((Fintype.card α : ℝ) - 3))⁻¹ *
        ∑ r, ∑ s ∈ Finset.univ.erase r, (B r s) ^ 2) := by
  classical
  have hpart (σ : Perm α) :
      B (σ i) (σ j) * B (σ k) (σ l) =
        ∑ r : α, ∑ s ∈ Finset.univ.erase r, ∑ t ∈ (Finset.univ.erase r).erase s,
          ∑ u ∈ ((Finset.univ.erase r).erase s).erase t,
            (B r s * B t u) * if σ i = r ∧ σ j = s ∧ σ k = t ∧ σ l = u then 1 else 0 := by
    rw [Finset.sum_eq_single (σ i)]
    · rw [Finset.sum_eq_single (σ j)]
      · rw [Finset.sum_eq_single (σ k)]
        · rw [Finset.sum_eq_single (σ l)]
          · simp
          · intro u _ hu; simp [hu.symm]
          · intro h; exact (h (Finset.mem_erase.mpr ⟨σ.injective.ne hkl.symm,
              Finset.mem_erase.mpr ⟨σ.injective.ne hjl.symm,
                Finset.mem_erase.mpr ⟨σ.injective.ne hil.symm, Finset.mem_univ _⟩⟩⟩)).elim
        · intro t _ ht; exact Finset.sum_eq_zero fun u _ ↦ by simp [ht.symm]
        · intro h; exact (h (Finset.mem_erase.mpr ⟨σ.injective.ne hjk.symm,
            Finset.mem_erase.mpr ⟨σ.injective.ne hik.symm, Finset.mem_univ _⟩⟩)).elim
      · intro s _ hs
        exact Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun u _ ↦ by simp [hs.symm]
      · intro h; exact (h (Finset.mem_erase.mpr ⟨σ.injective.ne hij.symm, Finset.mem_univ _⟩)).elim
    · intro r _ hr; exact Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦
        Finset.sum_eq_zero fun u _ ↦ by simp [hr.symm]
    · simp
  simp_rw [hpart]
  set c4 : ℝ := ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) *
    ((Fintype.card α : ℝ) - 2) * ((Fintype.card α : ℝ) - 3))⁻¹
  rw [integral_finsetSum _ fun r _ ↦ integrable_uniformMeasure _]
  have hr (r : α) :
      (∫ σ, ∑ s ∈ Finset.univ.erase r, ∑ t ∈ (Finset.univ.erase r).erase s,
          ∑ u ∈ ((Finset.univ.erase r).erase s).erase t,
            (B r s * B t u) * (if σ i = r ∧ σ j = s ∧ σ k = t ∧ σ l = u then (1 : ℝ) else 0)
          ∂uniformMeasure α) =
        c4 * ∑ s ∈ Finset.univ.erase r, ∑ t ∈ (Finset.univ.erase r).erase s,
          ∑ u ∈ ((Finset.univ.erase r).erase s).erase t, B r s * B t u := by
    rw [integral_finsetSum _ fun s _ ↦ integrable_uniformMeasure _]
    have hs : ∀ s ∈ Finset.univ.erase r,
        (∫ σ, ∑ t ∈ (Finset.univ.erase r).erase s, ∑ u ∈ ((Finset.univ.erase r).erase s).erase t,
            (B r s * B t u) * (if σ i = r ∧ σ j = s ∧ σ k = t ∧ σ l = u then (1 : ℝ) else 0)
          ∂uniformMeasure α) = c4 * ∑ t ∈ (Finset.univ.erase r).erase s,
            ∑ u ∈ ((Finset.univ.erase r).erase s).erase t, B r s * B t u := fun s hsmem ↦ by
      have hrs : r ≠ s := (Finset.mem_erase.mp hsmem).1.symm
      rw [integral_finsetSum _ fun t _ ↦ integrable_uniformMeasure _]
      have ht : ∀ t ∈ (Finset.univ.erase r).erase s,
          (∫ σ, ∑ u ∈ ((Finset.univ.erase r).erase s).erase t,
              (B r s * B t u) * (if σ i = r ∧ σ j = s ∧ σ k = t ∧ σ l = u then (1 : ℝ) else 0)
            ∂uniformMeasure α) = c4 * ∑ u ∈ ((Finset.univ.erase r).erase s).erase t,
              B r s * B t u := fun t htmem ↦ by
        have hst : s ≠ t := (Finset.mem_erase.mp htmem).1.symm
        have hrt : r ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp htmem).2).1.symm
        rw [integral_finsetSum _ fun u _ ↦ integrable_uniformMeasure _]
        have hu : ∀ u ∈ ((Finset.univ.erase r).erase s).erase t,
            (∫ σ, (B r s * B t u) *
                (if σ i = r ∧ σ j = s ∧ σ k = t ∧ σ l = u then (1 : ℝ) else 0) ∂uniformMeasure α) =
              c4 * (B r s * B t u) := fun u humem ↦ by
          have htu : t ≠ u := (Finset.mem_erase.mp humem).1.symm
          have hsu : s ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp humem).2).1.symm
          have hru : r ≠ u :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp humem).2).2).1.symm
          rw [integral_const_mul, integral_ite_eq_uniformMeasure_real,
            uniformMeasure_real_apply_quad_eq hcard hij hik hil hjk hjl hkl hrs hrt hru hst hsu htu,
            mul_comm]
        rw [Finset.sum_congr rfl hu, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl ht, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hs, ← Finset.mul_sum]
  simp_rw [hr]; rw [← Finset.mul_sum, sum_offDiag_disjoint_symm_eq hBsym]
  simp_rw [hBrow, zero_pow two_ne_zero, Finset.sum_const_zero]; ring

/-- **Exact overlap variance identity for double-indexed off-diagonal permutation statistics**:
when $|\alpha| \ge 4$, $A$ and $B$ are symmetric, and $\sum_{s \ne r} B(r, s) = 0$ for every
$r \in \alpha$, the variance of `σ.offDiagStat A B` under `Equiv.Perm.uniformMeasure` decomposes
into $2$-overlap, $1$-overlap, and $0$-overlap quadratic invariants of $A$ scaled by the second
off-diagonal moment of $B$. -/
theorem variance_offDiagStat_uniformMeasure_of_rowSum_zero [DecidableEq α]
    (hcard : 4 ≤ Fintype.card α) {A B : α → α → ℝ}
    (hAsym : ∀ i j, A i j = A j i) (hBsym : ∀ r s, B r s = B s r)
    (hBrow : ∀ r, ∑ s ∈ Finset.univ.erase r, B r s = 0) :
    variance (fun σ : Perm α ↦ σ.offDiagStat A B) (uniformMeasure α) =
      (((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))⁻¹ *
          ∑ r, ∑ s ∈ Finset.univ.erase r, (B r s) ^ 2) *
        (2 * (∑ i, ∑ j ∈ Finset.univ.erase i, (A i j) ^ 2) -
          (4 / ((Fintype.card α : ℝ) - 2)) *
            ((∑ i, (∑ j ∈ Finset.univ.erase i, A i j) ^ 2) -
              ∑ i, ∑ j ∈ Finset.univ.erase i, (A i j) ^ 2) +
          (2 / (((Fintype.card α : ℝ) - 2) * ((Fintype.card α : ℝ) - 3))) *
            ((∑ i, ∑ j ∈ Finset.univ.erase i, A i j) ^ 2 +
              2 * (∑ i, ∑ j ∈ Finset.univ.erase i, (A i j) ^ 2) -
              4 * ∑ i, (∑ j ∈ Finset.univ.erase i, A i j) ^ 2)) := by
  have _ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hmean : ∫ σ, σ.offDiagStat A B ∂uniformMeasure α = 0 := by
    rw [integral_offDiagStat_uniformMeasure (by omega) A B]; simp [hBrow]
  rw [variance_eq_integral (measurable_of_finite _).aemeasurable, hmean]
  simp only [sub_zero]
  have hexpand (σ : Perm α) : (σ.offDiagStat A B) ^ 2 =
      ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k, ∑ l ∈ Finset.univ.erase k,
        (A i j * A k l) * (B (σ i) (σ j) * B (σ k) (σ l)) := by
    rw [offDiagStat_def, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hexpand]
  have hint_swap :
      (∫ σ, ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k, ∑ l ∈ Finset.univ.erase k,
          (A i j * A k l) * (B (σ i) (σ j) * B (σ k) (σ l)) ∂uniformMeasure α) =
        ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k, ∑ l ∈ Finset.univ.erase k,
          (A i j * A k l) * ∫ σ, B (σ i) (σ j) * B (σ k) (σ l) ∂uniformMeasure α := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_uniformMeasure _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ integrable_uniformMeasure _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ integrable_uniformMeasure _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ integrable_uniformMeasure _]
    exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
  rw [hint_swap, sum_offDiag_quad_partition
    (fun i j k l ↦ (A i j * A k l) * ∫ σ, B (σ i) (σ j) * B (σ k) (σ l) ∂uniformMeasure α)]
  set n : ℝ := (Fintype.card α : ℝ)
  set SB2 : ℝ := ∑ r, ∑ s ∈ Finset.univ.erase r, (B r s) ^ 2
  set μ₂ : ℝ := (n * (n - 1))⁻¹ * SB2
  set c3 : ℝ := -(n * (n - 1) * (n - 2))⁻¹ * SB2
  set c4 : ℝ := 2 * ((n * (n - 1) * (n - 2) * (n - 3))⁻¹ * SB2)
  have hn4 : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hcard
  have hn0 : n ≠ 0 := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  have hn2 : n - 2 ≠ 0 := by linarith
  have hn3 : n - 3 ≠ 0 := by linarith
  have hcase2 :
      (∑ i, ∑ j ∈ Finset.univ.erase i,
        ((A i j * A i j) * (∫ σ, B (σ i) (σ j) * B (σ i) (σ j) ∂uniformMeasure α) +
         (A i j * A j i) * (∫ σ, B (σ i) (σ j) * B (σ j) (σ i) ∂uniformMeasure α))) =
        μ₂ * (2 * ∑ i, ∑ j ∈ Finset.univ.erase i, (A i j) ^ 2) := by
    have hrow (i : α) :
        (∑ j ∈ Finset.univ.erase i,
          ((A i j * A i j) * (∫ σ, B (σ i) (σ j) * B (σ i) (σ j) ∂uniformMeasure α) +
           (A i j * A j i) * (∫ σ, B (σ i) (σ j) * B (σ j) (σ i) ∂uniformMeasure α))) =
          (2 * μ₂) * ∑ j ∈ Finset.univ.erase i, (A i j) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hB1 : (fun σ : Perm α ↦ B (σ i) (σ j) * B (σ j) (σ i)) =
          fun σ ↦ (B (σ i) (σ j)) ^ 2 := funext fun σ ↦ by rw [hBsym (σ j) (σ i), sq]
      have hB2 : (fun σ : Perm α ↦ B (σ i) (σ j) * B (σ i) (σ j)) =
          fun σ ↦ (B (σ i) (σ j)) ^ 2 := funext fun σ ↦ (sq _).symm
      rw [hAsym j i, hB1, hB2,
        integral_apply_pair_uniformMeasure (by omega) (fun r s ↦ (B r s) ^ 2) hij]
      dsimp only [μ₂, SB2, n]; ring
    simp_rw [hrow, ← Finset.mul_sum]; ring
  have h3_1 :
      (∑ i, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j,
        (A i j * A i l) * ∫ σ, B (σ i) (σ j) * B (σ i) (σ l) ∂uniformMeasure α) =
        c3 * ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j,
          A i j * A i l := by
    simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦
      Finset.sum_congr rfl fun l hl ↦ ?_
    rw [integral_apply_triple_rowSum_zero (by omega) hBrow (Finset.mem_erase.mp hj).1.symm
      (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm (Finset.mem_erase.mp hl).1.symm]
    dsimp only [c3, SB2, n]; ring
  have h3_2 :
      (∑ i, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j,
        (A i j * A j l) * ∫ σ, B (σ i) (σ j) * B (σ j) (σ l) ∂uniformMeasure α) =
        c3 * ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j,
          A i j * A j l := by
    simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦
      Finset.sum_congr rfl fun l hl ↦ ?_
    have hBs : (fun σ : Perm α ↦ B (σ i) (σ j) * B (σ j) (σ l)) =
        fun σ ↦ B (σ j) (σ i) * B (σ j) (σ l) := funext fun σ ↦ by rw [hBsym (σ i) (σ j)]
    rw [hBs, integral_apply_triple_rowSum_zero (by omega) hBrow (Finset.mem_erase.mp hj).1
      (Finset.mem_erase.mp hl).1.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm]
    dsimp only [c3, SB2, n]; ring
  have h3_3 :
      (∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        (A i j * A k i) * ∫ σ, B (σ i) (σ j) * B (σ k) (σ i) ∂uniformMeasure α) =
        c3 * ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j,
          A i j * A i l := by
    rw [← h3_1]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    have hBs : (fun σ : Perm α ↦ B (σ i) (σ j) * B (σ k) (σ i)) =
        fun σ ↦ B (σ i) (σ j) * B (σ i) (σ k) := funext fun σ ↦ by rw [hBsym (σ k) (σ i)]
    rw [hAsym k i, hBs]
  have h3_4 :
      (∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        (A i j * A k j) * ∫ σ, B (σ i) (σ j) * B (σ k) (σ j) ∂uniformMeasure α) =
        c3 * ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j,
          A i j * A j l := by
    rw [← h3_2]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    have hBs : (fun σ : Perm α ↦ B (σ i) (σ j) * B (σ k) (σ j)) =
        fun σ ↦ B (σ i) (σ j) * B (σ j) (σ k) := funext fun σ ↦ by rw [hBsym (σ k) (σ j)]
    rw [hAsym k j, hBs]
  have hcase0 :
      (∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        ∑ l ∈ ((Finset.univ.erase i).erase j).erase k,
          (A i j * A k l) * ∫ σ, B (σ i) (σ j) * B (σ k) (σ l) ∂uniformMeasure α) =
        c4 * ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
          ∑ l ∈ ((Finset.univ.erase i).erase j).erase k, A i j * A k l := by
    simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦
      Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l hl ↦ ?_
    rw [integral_apply_quad_rowSum_zero hcard hBsym hBrow (Finset.mem_erase.mp hj).1.symm
      (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).2).1.symm
      (Finset.mem_erase.mp hk).1.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm
      (Finset.mem_erase.mp hl).1.symm]
    dsimp only [c4, SB2, n]; ring
  rw [hcase2, h3_1, h3_2, h3_3, h3_4, sum_offDiag_triple_swap_eq hAsym,
    sum_offDiag_triple_symm_eq A, hcase0, sum_offDiag_disjoint_symm_eq hAsym]
  dsimp only [μ₂, c3, c4]; field_simp [hn0, hn1, hn2, hn3]; ring

private lemma integral_apply_offDiag_mul_centered_eq_zero [DecidableEq α]
    (hcard : 3 ≤ Fintype.card α) {B : α → α → ℝ}
    (hBsym : ∀ r s, B r s = B s r) (hBrow : ∀ r, ∑ s ∈ Finset.univ.erase r, B r s = 0)
    {w : α → ℝ} (hw : ∑ r, w r = 0) {i j : α} (hij : i ≠ j) (k : α) :
    ∫ σ, B (σ i) (σ j) * w (σ k) ∂uniformMeasure α = 0 := by
  by_cases hki : k = i
  · subst hki
    rw [integral_apply_pair_uniformMeasure (by omega) (fun r s ↦ B r s * w r) hij]
    have hr (r : α) : ∑ s ∈ Finset.univ.erase r, B r s * w r = 0 := by
      rw [← Finset.sum_mul, hBrow r, zero_mul]
    simp [hr]
  · by_cases hkj : k = j
    · subst hkj
      have hswap : (fun σ : Perm α ↦ B (σ i) (σ k) * w (σ k)) =
          fun σ ↦ B (σ k) (σ i) * w (σ k) := funext fun σ ↦ by rw [hBsym (σ i) (σ k)]
      rw [hswap, integral_apply_pair_uniformMeasure (by omega) (fun r s ↦ B r s * w r) hij.symm]
      have hr (r : α) : ∑ s ∈ Finset.univ.erase r, B r s * w r = 0 := by
        rw [← Finset.sum_mul, hBrow r, zero_mul]
      simp [hr]
    · rw [integral_apply_triple_uniformMeasure hcard (fun r s t ↦ B r s * w t)
        hij (Ne.symm hki) (Ne.symm hkj)]
      have hsum_t (r s : α) (hs : s ∈ Finset.univ.erase r) :
          ∑ t ∈ (Finset.univ.erase r).erase s, B r s * w t = -(B r s * w r) - B r s * w s := by
        rw [← Finset.mul_sum, Finset.sum_erase_eq_sub hs,
          Finset.sum_erase_eq_sub (Finset.mem_univ r), hw]
        ring
      have hsum1 : ∑ r, ∑ s ∈ Finset.univ.erase r, B r s * w r = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by rw [← Finset.sum_mul, hBrow r, zero_mul]
      have hsum2 : ∑ r, ∑ s ∈ Finset.univ.erase r, B r s * w s = 0 := by
        have hcomm : (∑ r, ∑ s ∈ Finset.univ.erase r, B r s * w s) =
            ∑ s, ∑ r ∈ Finset.univ.erase s, B r s * w s := by
          simp_rw [Finset.sum_erase_eq_sub (h := Finset.mem_univ _)]
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm]
        rw [hcomm]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hsym : ∑ r ∈ Finset.univ.erase s, B r s * w s =
            (∑ r ∈ Finset.univ.erase s, B s r) * w s := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ ↦ by rw [hBsym r s]
        rw [hsym, hBrow s, zero_mul]
      have htot : (∑ r, ∑ s ∈ Finset.univ.erase r,
          ∑ t ∈ (Finset.univ.erase r).erase s, B r s * w t) = 0 := by
        have hr (r : α) :
            (∑ s ∈ Finset.univ.erase r, ∑ t ∈ (Finset.univ.erase r).erase s, B r s * w t) =
              -(∑ s ∈ Finset.univ.erase r, B r s * w r) -
                ∑ s ∈ Finset.univ.erase r, B r s * w s := by
          rw [Finset.sum_congr rfl (hsum_t r), Finset.sum_sub_distrib, Finset.sum_neg_distrib]
        simp_rw [hr, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hsum1, hsum2]
        ring
      rw [htot, mul_zero]

/-- **Exact orthogonality between row-centered off-diagonal statistics and linear statistics**:
when $|\alpha| \ge 3$, $B$ is symmetric, and $\sum_{s \ne r} B(r, s) = 0$ for every $r \in \alpha$,
every double-indexed off-diagonal statistic `σ.offDiagStat A B` has zero covariance with every
linear statistic `σ.linearStat u v` under `Equiv.Perm.uniformMeasure α`. -/
theorem covariance_offDiagStat_linearStat_uniformMeasure_of_rowSum_zero [DecidableEq α]
    (hcard : 3 ≤ Fintype.card α) {A B : α → α → ℝ}
    (hBsym : ∀ r s, B r s = B s r) (hBrow : ∀ r, ∑ s ∈ Finset.univ.erase r, B r s = 0)
    (u v : α → ℝ) :
    covariance (fun σ : Perm α ↦ σ.offDiagStat A B) (fun σ : Perm α ↦ σ.linearStat u v)
      (uniformMeasure α) = 0 := by
  have _ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let mv : ℝ := (Fintype.card α : ℝ)⁻¹ * ∑ x, v x
  let w : α → ℝ := fun r ↦ v r - mv
  have hw : ∑ r, w r = 0 := by
    have hn : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    dsimp only [w, mv]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hn, one_mul, sub_self]
  have hshift : (fun σ : Perm α ↦ σ.linearStat u v) =
      fun σ : Perm α ↦ σ.linearStat u w + (∑ k, u k) * mv := by
    ext σ
    have hv_eq : v = w + fun _ ↦ mv := funext fun r ↦ by dsimp only [w, Pi.add_apply]; ring
    rw [hv_eq, linearStat_add_right, linearStat_const_right]
  rw [hshift, covariance_add_const_right (integrable_uniformMeasure _),
    covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
  have hmean1 : ∫ σ, σ.offDiagStat A B ∂uniformMeasure α = 0 := by
    rw [integral_offDiagStat_uniformMeasure (by omega) A B]; simp [hBrow]
  have hmean2 : ∫ σ, σ.linearStat u w ∂uniformMeasure α = 0 := by
    rw [integral_linearStat_uniformMeasure, hw, mul_zero]
  rw [hmean1, hmean2, mul_zero, sub_zero]
  have hprod (σ : Perm α) : ((fun τ : Perm α ↦ τ.offDiagStat A B) *
      (fun τ : Perm α ↦ τ.linearStat u w)) σ =
      ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k, (A i j * u k) * (B (σ i) (σ j) * w (σ k)) := by
    dsimp only [Pi.mul_apply]
    rw [offDiagStat_def, linearStat_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hprod]
  rw [integral_finsetSum _ fun i _ ↦ integrable_uniformMeasure _]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ integrable_uniformMeasure _]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  rw [integral_finsetSum _ fun k _ ↦ integrable_uniformMeasure _]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_const_mul, integral_apply_offDiag_mul_centered_eq_zero hcard hBsym hBrow hw hij k,
    mul_zero]

end PermTupleExpectations

end Equiv.Perm
