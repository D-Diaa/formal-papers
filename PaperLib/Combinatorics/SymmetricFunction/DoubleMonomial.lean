module

public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Monomial

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Double Monomial Symmetric Polynomials

This module develops bounded exponent sequences, permutation orbits and multiplicity factorials,
sequence-indexed monomial symmetric polynomials $m_\alpha(\xi)$, factorial monomials
$(\xi \mid a)^\beta = \prod_{i=1}^r \prod_{j=0}^{\beta_i - 1} (\xi_i + a_j)$, and double monomial
symmetric polynomials $m_\lambda(\xi \mid a)$ over any commutative semiring $R$.

## Main declarations

- `TauCeti.IsBoundedSeq`, `TauCeti.IsPosPartitionSeq`, `TauCeti.boundedSeqFinset`,
  `TauCeti.posBoundedSeqFinset`, `TauCeti.permOrbit`, `TauCeti.sortDesc`, `TauCeti.partCount`,
  `TauCeti.partFactorialProd`, `TauCeti.orbitCard`, `TauCeti.orbitCard_mul_partFactorialProd`
- `TauCeti.seqMonomial`, `TauCeti.monomialSymmPoly`, `TauCeti.monomialSymmPoly_isSymmetric`,
  `TauCeti.monomialSymmPoly_eq_msymm`, `TauCeti.doubleMonomial`, `TauCeti.doubleMonomialSymmPoly`,
  `TauCeti.doubleMonomialSymmAlg`, `TauCeti.doubleMonomialSymmPoly_isSymmetric`
- `TauCeti.elemSymmPrefix`, `TauCeti.skewElemSymm`, `TauCeti.fullElemSymmPrefix`,
  `TauCeti.fullSkewElemSymm`, `TauCeti.partFactorialProd_smul_doubleMonomialSymmPoly`,
  `TauCeti.doubleMonomialSymmPoly_eq_sum_posBoundedSeq`
- `TauCeti.singleRowSeq`, `TauCeti.doubleMonomialSymmPoly_singleRow`,
  `TauCeti.doubleMonomialSymmPoly_singleRow_eq_sum_psum`, `TauCeti.truncVarHom`,
  `TauCeti.truncVarHom_doubleMonomialSymmPoly_snoc_zero`,
  `TauCeti.truncVarHom_monomialSymmPoly_snoc_zero`
-/

public section

namespace TauCeti

open Finset MvPolynomial

/-! ### Bounded exponent sequences and permutation orbits -/

section BoundedSequencesAndOrbits

/-- Componentwise dominance $\alpha \subset \lambda$ ($\alpha_i \le \lambda_i$ for all $i$). -/
def IsBoundedSeq (r : ℕ) (α lam : Fin r → ℕ) : Prop := ∀ i : Fin r, α i ≤ lam i

@[simp, grind =]
lemma isBoundedSeq_iff {r : ℕ} {α lam : Fin r → ℕ} :
    IsBoundedSeq r α lam ↔ ∀ i : Fin r, α i ≤ lam i := Iff.rfl

lemma isBoundedSeq_refl (r : ℕ) (lam : Fin r → ℕ) : IsBoundedSeq r lam lam := fun _ ↦ le_rfl

lemma isBoundedSeq_trans {r : ℕ} {α β γ : Fin r → ℕ}
    (h₁ : IsBoundedSeq r α β) (h₂ : IsBoundedSeq r β γ) : IsBoundedSeq r α γ :=
  fun i ↦ (h₁ i).trans (h₂ i)

lemma isBoundedSeq_antisymm {r : ℕ} {α β : Fin r → ℕ}
    (h₁ : IsBoundedSeq r α β) (h₂ : IsBoundedSeq r β α) : α = β :=
  funext fun i ↦ le_antisymm (h₁ i) (h₂ i)

lemma isBoundedSeq_zero_left (r : ℕ) (lam : Fin r → ℕ) : IsBoundedSeq r 0 lam :=
  fun _ ↦ Nat.zero_le _

lemma isBoundedSeq_comp_perm_iff {r : ℕ} {α lam : Fin r → ℕ} (σ : Equiv.Perm (Fin r)) :
    IsBoundedSeq r (α ∘ σ) (lam ∘ σ) ↔ IsBoundedSeq r α lam :=
  ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩

/-- Non-vacuity witness for `IsBoundedSeq` on `Fin 2 → ℕ`. -/
theorem exists_isBoundedSeq : ∃ α lam : Fin 2 → ℕ, α ≠ lam ∧ IsBoundedSeq 2 α lam :=
  ⟨![1, 1], ![2, 1], by decide, by rw [isBoundedSeq_iff]; decide⟩

/-- Non-tautology witness for `IsBoundedSeq` on `Fin 2 → ℕ`. -/
theorem exists_not_isBoundedSeq : ∃ α lam : Fin 2 → ℕ, ¬ IsBoundedSeq 2 α lam :=
  ⟨![2, 1], ![1, 1], by rw [isBoundedSeq_iff]; decide⟩

/-- Positive partition sequence $\lambda_0 \ge \cdots \ge \lambda_{r-1} \ge 1$ of length $r$. -/
def IsPosPartitionSeq (r : ℕ) (lam : Fin r → ℕ) : Prop := Antitone lam ∧ ∀ i : Fin r, 1 ≤ lam i

@[simp, grind =]
lemma isPosPartitionSeq_iff {r : ℕ} {lam : Fin r → ℕ} :
    IsPosPartitionSeq r lam ↔ Antitone lam ∧ ∀ i : Fin r, 1 ≤ lam i := Iff.rfl

/-- Non-vacuity witness for `IsPosPartitionSeq` on `Fin 2 → ℕ`. -/
theorem exists_isPosPartitionSeq : ∃ lam : Fin 2 → ℕ, IsPosPartitionSeq 2 lam :=
  ⟨![2, 1], by rw [isPosPartitionSeq_iff]; decide⟩

/-- Non-tautology witness for `IsPosPartitionSeq` on `Fin 2 → ℕ`. -/
theorem exists_not_isPosPartitionSeq : ∃ lam : Fin 2 → ℕ, ¬ IsPosPartitionSeq 2 lam :=
  ⟨![1, 2], by rw [isPosPartitionSeq_iff]; decide⟩

/-- Finite set of sequences $\alpha : \mathrm{Fin}\, r \to \mathbb{N}$ with
$\alpha \subset \lambda$. -/
def boundedSeqFinset (r : ℕ) (lam : Fin r → ℕ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset fun i : Fin r ↦ Finset.Iic (lam i)

lemma boundedSeqFinset_def (r : ℕ) (lam : Fin r → ℕ) :
    boundedSeqFinset r lam = Fintype.piFinset fun i : Fin r ↦ Finset.Iic (lam i) := by rfl

@[simp, grind =]
lemma mem_boundedSeqFinset_iff {r : ℕ} {α lam : Fin r → ℕ} :
    α ∈ boundedSeqFinset r lam ↔ IsBoundedSeq r α lam := by simp [boundedSeqFinset, IsBoundedSeq]

lemma self_mem_boundedSeqFinset (r : ℕ) (lam : Fin r → ℕ) : lam ∈ boundedSeqFinset r lam := by simp

lemma sum_le_sum_of_isBoundedSeq {r : ℕ} {α lam : Fin r → ℕ} (h : IsBoundedSeq r α lam) :
    ∑ i : Fin r, α i ≤ ∑ i : Fin r, lam i := Finset.sum_le_sum fun i _ ↦ h i

lemma sum_lt_sum_of_isBoundedSeq_of_ne {r : ℕ} {α lam : Fin r → ℕ}
    (h : IsBoundedSeq r α lam) (hne : α ≠ lam) : ∑ i : Fin r, α i < ∑ i : Fin r, lam i := by
  refine Finset.sum_lt_sum (fun i _ ↦ h i) ?_
  by_contra! hle
  exact hne (funext fun i ↦ le_antisymm (h i) (hle i (Finset.mem_univ i)))

/-- Finite set of sequences $\alpha : \mathrm{Fin}\, r \to \mathbb{N}$ with
$1 \le \alpha_i \le \lambda_i$ for all $i$. -/
def posBoundedSeqFinset (r : ℕ) (lam : Fin r → ℕ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset fun i : Fin r ↦ Finset.Icc 1 (lam i)

lemma posBoundedSeqFinset_def (r : ℕ) (lam : Fin r → ℕ) :
    posBoundedSeqFinset r lam = Fintype.piFinset fun i : Fin r ↦ Finset.Icc 1 (lam i) := by rfl

@[simp, grind =]
lemma mem_posBoundedSeqFinset_iff {r : ℕ} {α lam : Fin r → ℕ} :
    α ∈ posBoundedSeqFinset r lam ↔ ∀ i : Fin r, 1 ≤ α i ∧ α i ≤ lam i := by
  simp [posBoundedSeqFinset]

lemma mem_posBoundedSeqFinset_iff_isBoundedSeq {r : ℕ} {α lam : Fin r → ℕ} :
    α ∈ posBoundedSeqFinset r lam ↔ IsBoundedSeq r (fun _ ↦ 1) α ∧ IsBoundedSeq r α lam := by
  simp [IsBoundedSeq, forall_and]

lemma comp_perm_mem_posBoundedSeqFinset_iff {r : ℕ} {α lam : Fin r → ℕ}
    (σ : Equiv.Perm (Fin r)) :
    α ∘ σ ∈ posBoundedSeqFinset r (lam ∘ σ) ↔ α ∈ posBoundedSeqFinset r lam := by
  simp only [mem_posBoundedSeqFinset_iff, Function.comp_apply]
  exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩

/-- Permutation orbit $\{\alpha \circ \sigma \mid \sigma \in \mathcal{S}_r\}$ of $\alpha$. -/
def permOrbit (r : ℕ) (α : Fin r → ℕ) : Finset (Fin r → ℕ) :=
  Finset.univ.image fun σ : Equiv.Perm (Fin r) ↦ α ∘ σ

lemma permOrbit_def (r : ℕ) (α : Fin r → ℕ) :
    permOrbit r α = Finset.univ.image fun σ : Equiv.Perm (Fin r) ↦ α ∘ σ := by rfl

@[simp, grind =]
lemma mem_permOrbit_iff {r : ℕ} {α β : Fin r → ℕ} :
    β ∈ permOrbit r α ↔ ∃ σ : Equiv.Perm (Fin r), α ∘ σ = β := by simp [permOrbit]

lemma self_mem_permOrbit (r : ℕ) (α : Fin r → ℕ) : α ∈ permOrbit r α :=
  mem_permOrbit_iff.mpr ⟨1, rfl⟩

lemma comp_perm_mem_permOrbit (r : ℕ) (α : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) :
    α ∘ σ ∈ permOrbit r α := mem_permOrbit_iff.mpr ⟨σ, rfl⟩

@[simp]
lemma permOrbit_comp_perm (r : ℕ) (α : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) :
    permOrbit r (α ∘ σ) = permOrbit r α := by
  ext β; simp only [mem_permOrbit_iff]
  exact ⟨fun ⟨τ, hτ⟩ ↦ ⟨σ * τ, hτ⟩, fun ⟨τ, hτ⟩ ↦ ⟨σ⁻¹ * τ, by ext i; simpa using congr_fun hτ i⟩⟩

lemma sum_eq_of_mem_permOrbit {r : ℕ} {α β : Fin r → ℕ} (h : β ∈ permOrbit r α) :
    ∑ i : Fin r, β i = ∑ i : Fin r, α i := by
  rcases mem_permOrbit_iff.mp h with ⟨σ, rfl⟩; exact Equiv.sum_comp σ α

/-- Nonincreasing sorting of $\alpha : \mathrm{Fin}\, r \to \mathbb{N}$. -/
def sortDesc (r : ℕ) (α : Fin r → ℕ) : Fin r → ℕ := α ∘ Tuple.sort (OrderDual.toDual ∘ α)

lemma sortDesc_def (r : ℕ) (α : Fin r → ℕ) :
    sortDesc r α = α ∘ Tuple.sort (OrderDual.toDual ∘ α) := by rfl

lemma antitone_sortDesc (r : ℕ) (α : Fin r → ℕ) : Antitone (sortDesc r α) :=
  Tuple.monotone_sort (OrderDual.toDual ∘ α)

lemma sortDesc_mem_permOrbit (r : ℕ) (α : Fin r → ℕ) : sortDesc r α ∈ permOrbit r α :=
  comp_perm_mem_permOrbit r α _

@[simp]
lemma sortDesc_comp_perm (r : ℕ) (α : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) :
    sortDesc r (α ∘ σ) = sortDesc r α :=
  congr_arg (OrderDual.ofDual ∘ ·)
    (Tuple.comp_perm_comp_sort_eq_comp_sort (f := OrderDual.toDual ∘ α) (σ := σ))

@[simp]
lemma sortDesc_eq_self_of_antitone {r : ℕ} {lam : Fin r → ℕ} (h : Antitone lam) :
    sortDesc r lam = lam :=
  (congr_arg (OrderDual.ofDual ∘ ·) ((Tuple.comp_sort_eq_comp_iff_monotone
    (f := OrderDual.toDual ∘ lam) (σ := (1 : Equiv.Perm (Fin r)))).mpr h)).symm

@[simp]
lemma permOrbit_sortDesc (r : ℕ) (α : Fin r → ℕ) : permOrbit r (sortDesc r α) = permOrbit r α :=
  permOrbit_comp_perm r α _

lemma mem_permOrbit_iff_sortDesc_eq {r : ℕ} {α β : Fin r → ℕ} :
    β ∈ permOrbit r α ↔ sortDesc r β = sortDesc r α := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases mem_permOrbit_iff.mp h with ⟨σ, rfl⟩; exact sortDesc_comp_perm r α σ
  · have hmem : β ∈ permOrbit r (sortDesc r β) := by
      rw [permOrbit_sortDesc]; exact self_mem_permOrbit r β
    rwa [h, permOrbit_sortDesc] at hmem

/-- Multiplicity $m_k(\alpha) = \#\{i \in \mathrm{Fin}\, r \mid \alpha_i = k\}$ of $k$
in $\alpha$. -/
def partCount (r : ℕ) (α : Fin r → ℕ) (k : ℕ) : ℕ := #{i : Fin r | α i = k}

lemma partCount_def (r : ℕ) (α : Fin r → ℕ) (k : ℕ) :
    partCount r α k = #{i : Fin r | α i = k} := by rfl

@[simp]
lemma partCount_comp_perm (r : ℕ) (α : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) (k : ℕ) :
    partCount r (α ∘ σ) k = partCount r α k := by
  simp only [partCount]
  exact Finset.card_bij (fun i _ ↦ σ i) (fun _ hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun j hj ↦ ⟨σ.symm j, by simpa using hj, σ.apply_symm_apply j⟩)

/-- Product $\prod_k m_k(\alpha)!$ of factorials of the part multiplicities of $\alpha$. -/
def partFactorialProd (r : ℕ) (α : Fin r → ℕ) : ℕ :=
  ∏ k ∈ Finset.univ.image α, (partCount r α k).factorial

lemma partFactorialProd_def (r : ℕ) (α : Fin r → ℕ) :
    partFactorialProd r α = ∏ k ∈ Finset.univ.image α, (partCount r α k).factorial := by rfl

lemma partFactorialProd_pos (r : ℕ) (α : Fin r → ℕ) : 0 < partFactorialProd r α :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

@[simp]
lemma partFactorialProd_comp_perm (r : ℕ) (α : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) :
    partFactorialProd r (α ∘ σ) = partFactorialProd r α := by
  have himg : Finset.univ.image (α ∘ σ) = Finset.univ.image α := by
    ext k; simp only [Finset.mem_image, Finset.mem_univ, Function.comp_apply, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simpa using hi⟩⟩
  simp [partFactorialProd, himg]

/-- Orbit size $n_\alpha = r! / \prod_k m_k(\alpha)!$ of distinct rearrangements of $\alpha$. -/
def orbitCard (r : ℕ) (α : Fin r → ℕ) : ℕ := r.factorial / partFactorialProd r α

lemma orbitCard_def (r : ℕ) (α : Fin r → ℕ) :
    orbitCard r α = r.factorial / partFactorialProd r α := by rfl

@[simp]
lemma orbitCard_comp_perm (r : ℕ) (α : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) :
    orbitCard r (α ∘ σ) = orbitCard r α := by simp [orbitCard]

private def permFiber (r : ℕ) (α β : Fin r → ℕ) : Finset (Equiv.Perm (Fin r)) :=
  Finset.univ.filter fun σ : Equiv.Perm (Fin r) ↦ α ∘ σ = β

private lemma card_permFiber_self (r : ℕ) (α : Fin r → ℕ) :
    #(permFiber r α α) = partFactorialProd r α := by
  rw [permFiber, ← Fintype.card_subtype, DomMulAct.stabilizer_card' α, partFactorialProd]
  exact Finset.prod_congr rfl fun k _ ↦ congr_arg Nat.factorial
    (by rw [partCount, Fintype.card_subtype])

private lemma card_permFiber_of_mem_permOrbit {r : ℕ} {α β : Fin r → ℕ}
    (hβ : β ∈ permOrbit r α) : #(permFiber r α β) = partFactorialProd r α := by
  rcases mem_permOrbit_iff.mp hβ with ⟨σ₀, rfl⟩
  rw [← card_permFiber_self r α]
  refine Finset.card_bij (fun σ _ ↦ σ * σ₀⁻¹) (fun σ hσ ↦ ?_) (fun _ _ _ _ h ↦ mul_right_cancel h)
    (fun τ hτ ↦ ⟨τ * σ₀, ?_, by simp⟩)
  · simp only [permFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    ext i; simpa [Function.comp_apply] using congr_fun hσ (σ₀⁻¹ i)
  · simp only [permFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    ext i; simpa [Function.comp_apply] using congr_fun hτ (σ₀ i)

/-- Orbit-stabilizer summation identity over $\mathcal{S}_r$. -/
theorem sum_perm_eq_partFactorialProd_smul_sum_permOrbit {M : Type*} [AddCommMonoid M]
    (r : ℕ) (α : Fin r → ℕ) (f : (Fin r → ℕ) → M) :
    ∑ σ : Equiv.Perm (Fin r), f (α ∘ σ) =
      partFactorialProd r α • ∑ β ∈ permOrbit r α, f β := by
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin r))), α ∘ σ ∈ permOrbit r α :=
    fun σ _ ↦ comp_perm_mem_permOrbit r α σ
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.smul_sum]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hcongr : ∑ σ ∈ permFiber r α β, f (α ∘ σ) = ∑ _σ ∈ permFiber r α β, f β :=
    Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
  rw [← permFiber, hcongr, Finset.sum_const, card_permFiber_of_mem_permOrbit hβ]

/-- Orbit-stabilizer cardinality identity
$\#(\mathrm{permOrbit}(r, \alpha)) \cdot \prod_k m_k(\alpha)! = r!$. -/
theorem card_permOrbit_mul_partFactorialProd (r : ℕ) (α : Fin r → ℕ) :
    #(permOrbit r α) * partFactorialProd r α = r.factorial := by
  have h := sum_perm_eq_partFactorialProd_smul_sum_permOrbit r α (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul,
    mul_one] at h
  rw [mul_comm, ← h]

/-- The cardinality of `permOrbit r α` equals `orbitCard r α`. -/
@[simp]
lemma card_permOrbit_eq_orbitCard (r : ℕ) (α : Fin r → ℕ) : #(permOrbit r α) = orbitCard r α := by
  rw [orbitCard, ← card_permOrbit_mul_partFactorialProd r α,
    Nat.mul_div_cancel _ (partFactorialProd_pos r α)]

lemma orbitCard_pos (r : ℕ) (α : Fin r → ℕ) : 0 < orbitCard r α := by
  rw [← card_permOrbit_eq_orbitCard, Finset.card_pos]; exact ⟨α, self_mem_permOrbit r α⟩

/-- Exact orbit-stabilizer identity $n_\alpha \cdot \prod_k m_k(\alpha)! = r!$. -/
theorem orbitCard_mul_partFactorialProd (r : ℕ) (α : Fin r → ℕ) :
    orbitCard r α * partFactorialProd r α = r.factorial := by
  rw [← card_permOrbit_eq_orbitCard, card_permOrbit_mul_partFactorialProd]

end BoundedSequencesAndOrbits

/-! ### Monomial and double monomial symmetric polynomials -/

section MonomialSymmetricPolynomials

variable (R : Type*) [CommSemiring R]

/-- Monomial $\xi^\beta = \prod_{i=1}^r \xi_i^{\beta_i} \in R[\xi_1, \ldots, \xi_r]$. -/
noncomputable def seqMonomial (r : ℕ) (β : Fin r → ℕ) : MvPolynomial (Fin r) R :=
  ∏ i : Fin r, X i ^ β i

lemma seqMonomial_def (r : ℕ) (β : Fin r → ℕ) : seqMonomial R r β = ∏ i : Fin r, X i ^ β i := by
  rfl

lemma seqMonomial_eq_monomial (r : ℕ) (β : Fin r → ℕ) :
    seqMonomial R r β = monomial (Finsupp.equivFunOnFinite.symm β) (1 : R) := by
  rw [seqMonomial, monomial_eq, map_one, one_mul, Finsupp.prod]
  refine (Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
  have hzero : β i = 0 := Finsupp.notMem_support_iff.mp hi
  rw [hzero, pow_zero]

@[simp]
lemma rename_seqMonomial (r : ℕ) (β : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) :
    rename σ (seqMonomial R r β) = seqMonomial R r (β ∘ σ.symm) := by
  simp only [seqMonomial, map_prod, map_pow, rename_X, Function.comp_apply]
  exact (Finset.prod_congr rfl fun i _ ↦ by simp).trans
    (Equiv.prod_comp σ fun i ↦ (X i : MvPolynomial (Fin r) R) ^ β (σ.symm i))

lemma coeff_seqMonomial (r : ℕ) (β γ : Fin r → ℕ) :
    (seqMonomial R r β).coeff (Finsupp.equivFunOnFinite.symm γ) = if β = γ then 1 else 0 := by
  rw [seqMonomial_eq_monomial, coeff_monomial]; simp

@[simp]
lemma coeff_seqMonomial_self (r : ℕ) (β : Fin r → ℕ) :
    (seqMonomial R r β).coeff (Finsupp.equivFunOnFinite.symm β) = 1 := by simp [coeff_seqMonomial]

/-- Sequence-indexed monomial symmetric polynomial
$m_\alpha(\xi) = \sum_{\beta \in \mathrm{permOrbit}(r, \alpha)} \xi^\beta$. -/
noncomputable def monomialSymmPoly (r : ℕ) (α : Fin r → ℕ) : MvPolynomial (Fin r) R :=
  ∑ β ∈ permOrbit r α, seqMonomial R r β

lemma monomialSymmPoly_def (r : ℕ) (α : Fin r → ℕ) :
    monomialSymmPoly R r α = ∑ β ∈ permOrbit r α, seqMonomial R r β := by rfl

@[simp]
lemma monomialSymmPoly_comp_perm (r : ℕ) (α : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) :
    monomialSymmPoly R r (α ∘ σ) = monomialSymmPoly R r α := by simp [monomialSymmPoly]

@[simp]
lemma monomialSymmPoly_sortDesc (r : ℕ) (α : Fin r → ℕ) :
    monomialSymmPoly R r (sortDesc r α) = monomialSymmPoly R r α :=
  monomialSymmPoly_comp_perm R r α _

private lemma sum_permOrbit_comp_symm {M : Type*} [AddCommMonoid M] (r : ℕ) (α : Fin r → ℕ)
    (σ : Equiv.Perm (Fin r)) (f : (Fin r → ℕ) → M) :
    ∑ β ∈ permOrbit r α, f (β ∘ σ.symm) = ∑ β ∈ permOrbit r α, f β := by
  refine Finset.sum_bij (fun β _ ↦ β ∘ σ.symm) (fun β hβ ↦ ?_)
    (fun _ _ _ _ h ↦ by ext i; simpa using congr_fun h (σ i))
    (fun γ hγ ↦ ⟨γ ∘ σ, ?_, by ext i; simp⟩) (fun _ _ ↦ rfl)
  · rcases mem_permOrbit_iff.mp hβ with ⟨τ, rfl⟩
    exact comp_perm_mem_permOrbit r α (τ * σ.symm)
  · rcases mem_permOrbit_iff.mp hγ with ⟨τ, rfl⟩
    exact comp_perm_mem_permOrbit r α (τ * σ)

@[simp]
lemma rename_monomialSymmPoly (r : ℕ) (α : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) :
    rename σ (monomialSymmPoly R r α) = monomialSymmPoly R r α := by
  simp only [monomialSymmPoly, map_sum, rename_seqMonomial]
  exact sum_permOrbit_comp_symm r α σ (seqMonomial R r)

/-- The monomial symmetric polynomial $m_\alpha(\xi)$ is symmetric (`MvPolynomial.IsSymmetric`). -/
theorem monomialSymmPoly_isSymmetric (r : ℕ) (α : Fin r → ℕ) :
    (monomialSymmPoly R r α).IsSymmetric := fun σ ↦ rename_monomialSymmPoly R r α σ

lemma sum_perm_seqMonomial_eq (r : ℕ) (α : Fin r → ℕ) :
    ∑ σ : Equiv.Perm (Fin r), seqMonomial R r (α ∘ σ) =
      partFactorialProd r α • monomialSymmPoly R r α :=
  sum_perm_eq_partFactorialProd_smul_sum_permOrbit r α (seqMonomial R r)

lemma coeff_monomialSymmPoly (r : ℕ) (α γ : Fin r → ℕ) :
    (monomialSymmPoly R r α).coeff (Finsupp.equivFunOnFinite.symm γ) =
      if γ ∈ permOrbit r α then 1 else 0 := by simp [monomialSymmPoly, coeff_seqMonomial]

/-- Bridge to Mathlib's `MvPolynomial.msymm`: `monomialSymmPoly R r α` equals
`MvPolynomial.msymm (Fin r) R` of the weight partition of $\alpha$. -/
theorem monomialSymmPoly_eq_msymm (r : ℕ) (α : Fin r → ℕ) :
    monomialSymmPoly R r α =
      msymm (Fin r) R (weightPartition (Finsupp.equivFunOnFinite.symm α) rfl) := by
  set d₀ : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm α
  ext d
  have hcoeff : (monomialSymmPoly R r α).coeff d =
      if Finsupp.equivFunOnFinite d ∈ permOrbit r α then 1 else 0 := by
    simpa using coeff_monomialSymmPoly R r α (Finsupp.equivFunOnFinite d)
  by_cases hdeg : d.degree = d₀.degree
  · rw [coeff_msymm R _ hdeg, hcoeff]
    have hiff : Finsupp.equivFunOnFinite d ∈ permOrbit r α ↔
        weightPartition d hdeg = weightPartition d₀ rfl := by
      refine ⟨fun hmem ↦ ?_, fun hpart ↦ ?_⟩
      · rcases mem_permOrbit_iff.mp hmem with ⟨σ, hσ⟩
        apply Nat.Partition.ext; rw [weightPartition_parts, weightPartition_parts]
        have hval : (d : Fin r → ℕ) = α ∘ σ := hσ.symm
        have hsupp : d.support = d₀.support.map ⟨σ.symm, σ.symm.injective⟩ := by
          ext i; simp only [Finsupp.mem_support_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
          exact ⟨fun hi ↦ ⟨σ i, by simpa [d₀, hval] using hi, σ.symm_apply_apply i⟩,
            fun ⟨j, hj, hij⟩ ↦ by subst hij; simpa [d₀, hval] using hj⟩
        rw [hsupp, Finset.map_val, Multiset.map_map]
        exact Multiset.map_congr rfl fun j _ ↦ by change d (σ.symm j) = d₀ j; simp [d₀, hval]
      · obtain ⟨e₁, he₁⟩ := exists_perm_mapDomain_eq_partWeight d hdeg
        obtain ⟨e₂, he₂⟩ := exists_perm_mapDomain_eq_partWeight d₀ rfl
        rw [hpart] at he₁
        refine mem_permOrbit_iff.mpr ⟨e₂.symm * e₁, funext fun i ↦ ?_⟩
        have h1 := DFunLike.congr_fun (he₁.trans he₂.symm) (e₁ i)
        rw [Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply,
          Equiv.symm_apply_apply] at h1
        simpa [d₀, Function.comp_apply] using h1.symm
    simp only [hiff]
  · rw [coeff_msymm_eq_zero_of_degree_ne R _ hdeg, hcoeff, ite_eq_right_iff]
    intro hmem; exfalso; apply hdeg
    have hsum := sum_eq_of_mem_permOrbit hmem
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]; simpa [d₀] using hsum

end MonomialSymmetricPolynomials

section DoubleMonomialSymmetricPolynomials

variable {R : Type*} [CommSemiring R]

/-- Factorial monomial $(\xi \mid a)^\beta = \prod_{i=1}^r \prod_{j=0}^{\beta_i - 1} (\xi_i + a_j)$
in $R[\xi_1, \ldots, \xi_r]$. -/
noncomputable def doubleMonomial (r : ℕ) (a : ℕ → R) (β : Fin r → ℕ) : MvPolynomial (Fin r) R :=
  ∏ i : Fin r, ∏ j ∈ Finset.range (β i), (X i + C (a j))

lemma doubleMonomial_def (r : ℕ) (a : ℕ → R) (β : Fin r → ℕ) :
    doubleMonomial r a β = ∏ i : Fin r, ∏ j ∈ Finset.range (β i), (X i + C (a j)) := by rfl

/-- Double monomial symmetric polynomial
$m_\lambda(\xi \mid a) = \sum_{\beta \in \mathrm{permOrbit}(r, \lambda)} (\xi \mid a)^\beta$. -/
noncomputable def doubleMonomialSymmPoly (r : ℕ) (a : ℕ → R) (lam : Fin r → ℕ) :
    MvPolynomial (Fin r) R := ∑ β ∈ permOrbit r lam, doubleMonomial r a β

lemma doubleMonomialSymmPoly_def (r : ℕ) (a : ℕ → R) (lam : Fin r → ℕ) :
    doubleMonomialSymmPoly r a lam = ∑ β ∈ permOrbit r lam, doubleMonomial r a β := by rfl

@[simp]
lemma doubleMonomial_zero_var (r : ℕ) (β : Fin r → ℕ) :
    doubleMonomial r (fun _ ↦ (0 : R)) β = seqMonomial R r β := by
  simp [doubleMonomial, seqMonomial]

@[simp]
lemma doubleMonomialSymmPoly_zero_var (r : ℕ) (lam : Fin r → ℕ) :
    doubleMonomialSymmPoly r (fun _ ↦ (0 : R)) lam = monomialSymmPoly R r lam := by
  simp [doubleMonomialSymmPoly, monomialSymmPoly]

@[simp]
lemma rename_doubleMonomial (r : ℕ) (a : ℕ → R) (β : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) :
    rename σ (doubleMonomial r a β) = doubleMonomial r a (β ∘ σ.symm) := by
  simp only [doubleMonomial, map_prod, map_add, rename_X, rename_C, Function.comp_apply]
  exact (Finset.prod_congr rfl fun i _ ↦ by simp).trans
    (Equiv.prod_comp σ fun i ↦
      ∏ j ∈ Finset.range (β (σ.symm i)), (X i + C (a j) : MvPolynomial (Fin r) R))

@[simp]
lemma doubleMonomialSymmPoly_comp_perm (r : ℕ) (a : ℕ → R) (lam : Fin r → ℕ)
    (σ : Equiv.Perm (Fin r)) :
    doubleMonomialSymmPoly r a (lam ∘ σ) = doubleMonomialSymmPoly r a lam := by
  simp [doubleMonomialSymmPoly]

@[simp]
lemma doubleMonomialSymmPoly_sortDesc (r : ℕ) (a : ℕ → R) (lam : Fin r → ℕ) :
    doubleMonomialSymmPoly r a (sortDesc r lam) = doubleMonomialSymmPoly r a lam :=
  doubleMonomialSymmPoly_comp_perm r a lam _

@[simp]
lemma rename_doubleMonomialSymmPoly (r : ℕ) (a : ℕ → R) (lam : Fin r → ℕ)
    (σ : Equiv.Perm (Fin r)) :
    rename σ (doubleMonomialSymmPoly r a lam) = doubleMonomialSymmPoly r a lam := by
  simp only [doubleMonomialSymmPoly, map_sum, rename_doubleMonomial]
  exact sum_permOrbit_comp_symm r lam σ (doubleMonomial r a)

/-- The double monomial symmetric polynomial $m_\lambda(\xi \mid a)$ is symmetric in $\xi$. -/
theorem doubleMonomialSymmPoly_isSymmetric (r : ℕ) (a : ℕ → R) (lam : Fin r → ℕ) :
    (doubleMonomialSymmPoly r a lam).IsSymmetric := fun σ ↦ rename_doubleMonomialSymmPoly r a lam σ

/-- $m_\lambda(\xi \mid a)$ bundled in `MvPolynomial.symmetricSubalgebra (Fin r) R`. -/
noncomputable def doubleMonomialSymmAlg (r : ℕ) (a : ℕ → R) (lam : Fin r → ℕ) :
    symmetricSubalgebra (Fin r) R :=
  ⟨doubleMonomialSymmPoly r a lam, doubleMonomialSymmPoly_isSymmetric r a lam⟩

@[simp]
lemma coe_doubleMonomialSymmAlg (r : ℕ) (a : ℕ → R) (lam : Fin r → ℕ) :
    (doubleMonomialSymmAlg r a lam : MvPolynomial (Fin r) R) =
      doubleMonomialSymmPoly r a lam := by rfl

lemma sum_perm_doubleMonomial_eq (r : ℕ) (a : ℕ → R) (lam : Fin r → ℕ) :
    ∑ σ : Equiv.Perm (Fin r), doubleMonomial r a (lam ∘ σ) =
      partFactorialProd r lam • doubleMonomialSymmPoly r a lam :=
  sum_perm_eq_partFactorialProd_smul_sum_permOrbit r lam (doubleMonomial r a)

end DoubleMonomialSymmetricPolynomials

/-! ### Skew elementary symmetric factors and the expansion formula -/

section SkewElemSymmAndExpansion

variable {R : Type*} [CommSemiring R]

/-- Elementary symmetric polynomial $e_d(a_1, \ldots, a_{m-1})$ on the positive-index prefix. -/
def elemSymmPrefix (a : ℕ → R) (m d : ℕ) : R := ((Finset.Ico 1 m).val.map a).esymm d

lemma elemSymmPrefix_def (a : ℕ → R) (m d : ℕ) :
    elemSymmPrefix a m d = ((Finset.Ico 1 m).val.map a).esymm d := by rfl

@[simp]
lemma elemSymmPrefix_zero (a : ℕ → R) (m : ℕ) : elemSymmPrefix a m 0 = 1 := Multiset.esymm_zero _

lemma elemSymmPrefix_eq_zero_of_le (a : ℕ → R) {m d : ℕ} (hm : 1 ≤ m) (hd : m ≤ d) :
    elemSymmPrefix a m d = 0 := by
  apply Multiset.esymm_of_card_lt
  simp only [Multiset.card_map, ← Finset.card_def, Nat.card_Ico]; omega

/-- Skew elementary symmetric factor
$e_{\lambda/\alpha}(a) = \prod_{i=1}^r e_{\lambda_i - \alpha_i}(a_1, \ldots, a_{\lambda_i - 1})$. -/
def skewElemSymm (r : ℕ) (a : ℕ → R) (lam α : Fin r → ℕ) : R :=
  ∏ i : Fin r, elemSymmPrefix a (lam i) (lam i - α i)

lemma skewElemSymm_def (r : ℕ) (a : ℕ → R) (lam α : Fin r → ℕ) :
    skewElemSymm r a lam α = ∏ i : Fin r, elemSymmPrefix a (lam i) (lam i - α i) := by rfl

@[simp]
lemma skewElemSymm_self (r : ℕ) (a : ℕ → R) (lam : Fin r → ℕ) :
    skewElemSymm r a lam lam = 1 := by simp [skewElemSymm]

@[simp]
lemma skewElemSymm_comp_perm (r : ℕ) (a : ℕ → R) (lam α : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) :
    skewElemSymm r a (lam ∘ σ) (α ∘ σ) = skewElemSymm r a lam α :=
  Equiv.prod_comp σ fun i ↦ elemSymmPrefix a (lam i) (lam i - α i)

/-- Elementary symmetric polynomial $e_d(a_0, \ldots, a_{m-1})$ on the full prefix of length $m$. -/
def fullElemSymmPrefix (a : ℕ → R) (m d : ℕ) : R := ((Finset.range m).val.map a).esymm d

lemma fullElemSymmPrefix_def (a : ℕ → R) (m d : ℕ) :
    fullElemSymmPrefix a m d = ((Finset.range m).val.map a).esymm d := by rfl

@[simp]
lemma fullElemSymmPrefix_zero (a : ℕ → R) (m : ℕ) : fullElemSymmPrefix a m 0 = 1 :=
  Multiset.esymm_zero _

lemma aeval_esymm_eq_fullElemSymmPrefix (a : ℕ → R) (m d : ℕ) :
    aeval (fun j : Fin m ↦ a j.1) (esymm (Fin m) R d) = fullElemSymmPrefix a m d := by
  rw [aeval_esymm_eq_multiset_esymm, fullElemSymmPrefix]; congr 1
  have hval : (Finset.univ : Finset (Fin m)).val.map Fin.val = (Finset.range m).val := by
    rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, Finset.map_val]; rfl
  rw [← hval, Multiset.map_map]; rfl

lemma aeval_esymm_eq_elemSymmPrefix (a : ℕ → R) {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    aeval (fun j : Fin (m - 1) ↦ a (j.1 + 1)) (esymm (Fin (m - 1)) R d) =
      elemSymmPrefix a m d := by
  rw [aeval_esymm_eq_multiset_esymm, elemSymmPrefix]; congr 1
  have hinj : Set.InjOn (fun j : Fin (m - 1) ↦ j.1 + 1) (Finset.univ : Finset (Fin (m - 1))) :=
    fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h)
  have hset : Finset.Ico 1 m = (Finset.univ : Finset (Fin (m - 1))).image (fun j ↦ j.1 + 1) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨k - 1, by omega⟩, Nat.sub_add_cancel h1⟩, fun ⟨j, hj⟩ ↦ by omega⟩
  rw [hset, Finset.image_val_of_injOn hinj, Multiset.map_map]; rfl

/-- Full skew elementary symmetric factor
$\prod_{i=1}^r e_{\beta_i - \alpha_i}(a_0, \ldots, a_{\beta_i - 1})$. -/
def fullSkewElemSymm (r : ℕ) (a : ℕ → R) (β α : Fin r → ℕ) : R :=
  ∏ i : Fin r, fullElemSymmPrefix a (β i) (β i - α i)

lemma fullSkewElemSymm_def (r : ℕ) (a : ℕ → R) (β α : Fin r → ℕ) :
    fullSkewElemSymm r a β α = ∏ i : Fin r, fullElemSymmPrefix a (β i) (β i - α i) := by rfl

@[simp]
lemma fullSkewElemSymm_self (r : ℕ) (a : ℕ → R) (β : Fin r → ℕ) :
    fullSkewElemSymm r a β β = 1 := by simp [fullSkewElemSymm]

lemma prod_X_add_C_finset_eq_sum_esymm (r : ℕ) (a : ℕ → R) (s : Finset ℕ) (i : Fin r) :
    ∏ j ∈ s, (X i + C (a j) : MvPolynomial (Fin r) R) =
      ∑ d ∈ Finset.range (#s + 1), C ((s.val.map a).esymm d) * X i ^ (#s - d) := by
  let m : Multiset R := s.val.map a
  have hvieta := congr_arg (Polynomial.aeval (X i : MvPolynomial (Fin r) R))
    (Multiset.prod_X_add_C_eq_sum_esymm m)
  rw [show m.card = #s by simp [m]] at hvieta
  exact Eq.trans (by rw [Finset.prod_eq_multiset_prod]; simp [m, Multiset.map_map])
    (hvieta.trans (by simp [m, Polynomial.aeval_C]))

lemma prod_X_add_C_range_eq_sum_fullElemSymmPrefix (r : ℕ) (a : ℕ → R) (m : ℕ) (i : Fin r) :
    ∏ j ∈ Finset.range m, (X i + C (a j) : MvPolynomial (Fin r) R) =
      ∑ k ∈ Finset.Iic m, C (fullElemSymmPrefix a m (m - k)) * X i ^ k := by
  rw [prod_X_add_C_finset_eq_sum_esymm, Finset.card_range]
  have href := Finset.sum_range_reflect (fun k ↦
    C (fullElemSymmPrefix a m (m - k)) * (X i : MvPolynomial (Fin r) R) ^ k) (m + 1)
  simp only [Nat.add_sub_cancel_right] at href
  refine (Finset.sum_congr rfl fun d hd ↦ ?_).trans (href.trans (by rw [Nat.range_succ_eq_Iic]))
  rw [fullElemSymmPrefix, Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))]

lemma prod_X_add_C_range_eq_sum_elemSymmPrefix (r : ℕ) {a : ℕ → R} (ha0 : a 0 = 0)
    {m : ℕ} (hm : 1 ≤ m) (i : Fin r) :
    ∏ j ∈ Finset.range m, (X i + C (a j) : MvPolynomial (Fin r) R) =
      ∑ k ∈ Finset.Icc 1 m, C (elemSymmPrefix a m (m - k)) * X i ^ k := by
  have hrange : Finset.range m = insert 0 (Finset.Ico 1 m) := by
    rw [Finset.range_eq_Ico, ← Finset.insert_Ico_succ_left_eq_Ico (by omega)]; rfl
  rw [hrange, Finset.prod_insert (by simp), ha0, map_zero, add_zero,
    prod_X_add_C_finset_eq_sum_esymm, Nat.card_Ico, Nat.sub_add_cancel hm]
  have href := Finset.sum_range_reflect (fun c ↦
    C (elemSymmPrefix a m (m - 1 - c)) * (X i : MvPolynomial (Fin r) R) ^ c) m
  have hsum : ∑ d ∈ Finset.range m,
      C (((Finset.Ico 1 m).val.map a).esymm d) * (X i : MvPolynomial (Fin r) R) ^ (m - 1 - d) =
    ∑ c ∈ Finset.range m,
      C (elemSymmPrefix a m (m - 1 - c)) * (X i : MvPolynomial (Fin r) R) ^ c :=
    (Finset.sum_congr rfl fun d hd ↦ by
      have := Finset.mem_range.mp hd
      rw [elemSymmPrefix, Nat.sub_sub_self (by omega)]).trans href
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_bij (fun c _ ↦ c + 1)
    (fun c hc ↦ by rw [Finset.mem_Icc]; have := Finset.mem_range.mp hc; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨k - 1, by rw [Finset.mem_range]; have := Finset.mem_Icc.mp hk; omega,
      by have := (Finset.mem_Icc.mp hk).1; omega⟩)
    (fun c _ ↦ by rw [show m - 1 - c = m - (c + 1) by omega, pow_succ']; ring)

/-- Monomial expansion of $(\xi \mid a)^\beta$ over $\alpha \subset \beta$. -/
theorem doubleMonomial_eq_sum_boundedSeq (r : ℕ) (a : ℕ → R) (β : Fin r → ℕ) :
    doubleMonomial r a β =
      ∑ α ∈ boundedSeqFinset r β, C (fullSkewElemSymm r a β α) * seqMonomial R r α := by
  simp only [doubleMonomial, prod_X_add_C_range_eq_sum_fullElemSymmPrefix, boundedSeqFinset]
  rw [Finset.prod_univ_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by simp [fullSkewElemSymm, seqMonomial, prod_mul_distrib]

/-- Monomial expansion of $(\xi \mid a)^\lambda$ with $\lambda_i \ge 1$ and $a_0 = 0$. -/
theorem doubleMonomial_eq_sum_posBoundedSeq (r : ℕ) {a : ℕ → R} (ha0 : a 0 = 0)
    {lam : Fin r → ℕ} (hlam : ∀ i, 1 ≤ lam i) :
    doubleMonomial r a lam =
      ∑ α ∈ posBoundedSeqFinset r lam, C (skewElemSymm r a lam α) * seqMonomial R r α := by
  have hprod : doubleMonomial r a lam =
      ∏ i : Fin r, ∑ k ∈ Finset.Icc 1 (lam i),
        C (elemSymmPrefix a (lam i) (lam i - k)) * X i ^ k :=
    Finset.prod_congr rfl fun i _ ↦ prod_X_add_C_range_eq_sum_elemSymmPrefix r ha0 (hlam i) i
  rw [hprod, posBoundedSeqFinset, Finset.prod_univ_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by simp [skewElemSymm, seqMonomial, prod_mul_distrib]

lemma doubleMonomial_comp_perm_eq_sum_posBoundedSeq (r : ℕ) {a : ℕ → R} (ha0 : a 0 = 0)
    {lam : Fin r → ℕ} (hlam : ∀ i, 1 ≤ lam i) (σ : Equiv.Perm (Fin r)) :
    doubleMonomial r a (lam ∘ σ) =
      ∑ α ∈ posBoundedSeqFinset r lam,
        C (skewElemSymm r a lam α) * seqMonomial R r (α ∘ σ) := by
  rw [doubleMonomial_eq_sum_posBoundedSeq r ha0 (lam := lam ∘ σ) (fun i ↦ hlam (σ i))]
  refine (Finset.sum_bij (fun α _ ↦ α ∘ σ)
    (fun α hα ↦ (comp_perm_mem_posBoundedSeqFinset_iff σ).mpr hα)
    (fun _ _ _ _ h ↦ by ext i; simpa using congr_fun h (σ.symm i))
    (fun β hβ ↦ ⟨β ∘ σ.symm, by simpa using (comp_perm_mem_posBoundedSeqFinset_iff σ.symm).mpr hβ,
      by ext i; simp⟩)
    (fun α _ ↦ by rw [skewElemSymm_comp_perm])).symm

/-- Cleared-denominator expansion of $m_\lambda(\xi \mid a)$ in the monomial symmetric basis over
any commutative semiring $R$ when $a_0 = 0$ and $\lambda_i \ge 1$ for all $i$. -/
theorem partFactorialProd_smul_doubleMonomialSymmPoly (r : ℕ) {a : ℕ → R} (ha0 : a 0 = 0)
    {lam : Fin r → ℕ} (hlam : ∀ i, 1 ≤ lam i) :
    partFactorialProd r lam • doubleMonomialSymmPoly r a lam =
      ∑ α ∈ posBoundedSeqFinset r lam,
        partFactorialProd r α • (C (skewElemSymm r a lam α) * monomialSymmPoly R r α) := by
  rw [← sum_perm_doubleMonomial_eq]
  simp_rw [doubleMonomial_comp_perm_eq_sum_posBoundedSeq r ha0 hlam]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [← Finset.mul_sum, sum_perm_seqMonomial_eq, Algebra.mul_smul_comm]

/-- Rational orbit-ratio expansion of $m_\lambda(\xi \mid a)$ in terms of $m_\alpha(\xi)$ when
$R$ is a $\mathbb{Q}$-algebra, $a_0 = 0$, and $\lambda_i \ge 1$ for all $i$. -/
theorem doubleMonomialSymmPoly_eq_sum_posBoundedSeq [Algebra ℚ R] (r : ℕ) {a : ℕ → R}
    (ha0 : a 0 = 0) {lam : Fin r → ℕ} (hlam : ∀ i, 1 ≤ lam i) :
    doubleMonomialSymmPoly r a lam =
      ∑ α ∈ posBoundedSeqFinset r lam,
        ((orbitCard r lam : ℚ) / (orbitCard r α : ℚ)) •
          (C (skewElemSymm r a lam α) * monomialSymmPoly R r α) := by
  have hrat (α : Fin r → ℕ) :
      (orbitCard r lam : ℚ) / (orbitCard r α : ℚ) =
        (partFactorialProd r α : ℚ) / (partFactorialProd r lam : ℚ) := by
    have h₁ : (orbitCard r lam : ℚ) * (partFactorialProd r lam : ℚ) = (r.factorial : ℚ) := by
      exact_mod_cast orbitCard_mul_partFactorialProd r lam
    have h₂ : (orbitCard r α : ℚ) * (partFactorialProd r α : ℚ) = (r.factorial : ℚ) := by
      exact_mod_cast orbitCard_mul_partFactorialProd r α
    have ho : (orbitCard r α : ℚ) ≠ 0 := by exact_mod_cast (orbitCard_pos r α).ne'
    have hp : (partFactorialProd r lam : ℚ) ≠ 0 := by
      exact_mod_cast (partFactorialProd_pos r lam).ne'
    rw [div_eq_div_iff ho hp]; linarith
  have hmain := congr_arg ((partFactorialProd r lam : ℚ)⁻¹ • ·)
    (partFactorialProd_smul_doubleMonomialSymmPoly r ha0 hlam)
  have hp : (partFactorialProd r lam : ℚ) ≠ 0 := by
    exact_mod_cast (partFactorialProd_pos r lam).ne'
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hp, one_smul,
    Finset.smul_sum] at hmain
  refine hmain.trans (Finset.sum_congr rfl fun α _ ↦ ?_)
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, hrat, div_eq_inv_mul]

end SkewElemSymmAndExpansion

/-! ### Single-row power-sum expansion and variable-truncation stability -/

section SingleRowSequences

/-- Single-row partition sequence $(k, 0, \ldots, 0) : \mathrm{Fin}\, r \to \mathbb{N}$. -/
def singleRowSeq (r : ℕ) [NeZero r] (k : ℕ) : Fin r → ℕ := Pi.single 0 k

lemma singleRowSeq_def (r : ℕ) [NeZero r] (k : ℕ) : singleRowSeq r k = Pi.single 0 k := by rfl

private lemma pi_single_injective_of_pos (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (fun i : Fin r ↦ Pi.single i k) := by
  intro i₁ i₂ h; by_contra hne
  have hval : (Pi.single i₁ k : Fin r → ℕ) i₁ = (Pi.single i₂ k : Fin r → ℕ) i₁ := congr_fun h i₁
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval; omega

lemma permOrbit_singleRowSeq (r : ℕ) [NeZero r] (k : ℕ) :
    permOrbit r (singleRowSeq r k) = Finset.univ.image (fun i : Fin r ↦ Pi.single i k) := by
  ext β; simp only [mem_permOrbit_iff, Finset.mem_image, Finset.mem_univ, true_and, singleRowSeq]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ.symm 0, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨Equiv.swap 0 i, ?_⟩⟩
  · ext j; rw [← hσ, Function.comp_apply]
    rcases eq_or_ne j (σ.symm 0) with rfl | h
    · simp
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun h0 ↦ h (by rw [← h0, σ.symm_apply_apply]))]
  · ext j; rw [← hi, Function.comp_apply]
    rcases eq_or_ne j i with rfl | h
    · simp
    · have hswap : Equiv.swap (0 : Fin r) i j ≠ 0 := by
        rw [ne_eq, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]; exact h
      rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hswap]

/-- For $d \ge 1$, the single-row monomial symmetric polynomial $m_{(d, 0, \ldots, 0)}(\xi)$ equals
the power sum $\sum_{i=1}^r \xi_i^d$. -/
lemma monomialSymmPoly_singleRowSeq (R : Type*) [CommSemiring R] (r : ℕ) [NeZero r]
    {d : ℕ} (hd : 1 ≤ d) :
    monomialSymmPoly R r (singleRowSeq r d) = ∑ i : Fin r, X i ^ d := by
  rw [monomialSymmPoly, permOrbit_singleRowSeq r d,
    Finset.sum_image (pi_single_injective_of_pos r hd).injOn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [seqMonomial, Finset.prod_eq_single i]
  · simp
  · intro j _ hji; rw [Pi.single_eq_of_ne hji, pow_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- For $d \ge 1$, $m_{(d, 0, \ldots, 0)}(\xi)$ equals `MvPolynomial.psum (Fin r) R d`. -/
theorem monomialSymmPoly_singleRowSeq_eq_psum (R : Type*) [CommSemiring R] (r : ℕ) [NeZero r]
    {d : ℕ} (hd : 1 ≤ d) :
    monomialSymmPoly R r (singleRowSeq r d) = psum (Fin r) R d := by
  rw [monomialSymmPoly_singleRowSeq R r hd, psum]

end SingleRowSequences

section SingleRowExpansion

variable {R : Type*} [CommSemiring R]

/-- Single-row expansion of $m_{(k, 0, \ldots, 0)}(\xi \mid a)$ in terms of
$m_{(d, 0, \ldots, 0)}(\xi)$ for $k \ge 1$ and $a_0 = 0$. -/
theorem doubleMonomialSymmPoly_singleRow (r : ℕ) [NeZero r] {a : ℕ → R} (ha0 : a 0 = 0)
    {k : ℕ} (hk : 1 ≤ k) :
    doubleMonomialSymmPoly r a (singleRowSeq r k) =
      ∑ d ∈ Finset.Icc 1 k,
        C (elemSymmPrefix a k (k - d)) * monomialSymmPoly R r (singleRowSeq r d) := by
  rw [doubleMonomialSymmPoly, permOrbit_singleRowSeq r k,
    Finset.sum_image (pi_single_injective_of_pos r hk).injOn]
  have hterm (i : Fin r) :
      doubleMonomial r a (Pi.single i k) =
        ∑ d ∈ Finset.Icc 1 k, C (elemSymmPrefix a k (k - d)) * X i ^ d := by
    rw [doubleMonomial, Finset.prod_eq_single i]
    · simp only [Pi.single_eq_same]; exact prod_X_add_C_range_eq_sum_elemSymmPrefix r ha0 hk i
    · intro j _ hji; rw [Pi.single_eq_of_ne hji, Finset.range_zero, Finset.prod_empty]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hterm]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d hd ↦ by
    rw [← Finset.mul_sum, monomialSymmPoly_singleRowSeq R r (Finset.mem_Icc.mp hd).1]

/-- Single-row power-sum expansion $m_{(k, 0, \ldots, 0)}(\xi \mid a) =
\sum_{d=1}^k e_{k-d}(a_1, \ldots, a_{k-1}) p_d(\xi)$ for $k \ge 1$ and $a_0 = 0$. -/
theorem doubleMonomialSymmPoly_singleRow_eq_sum_psum (r : ℕ) [NeZero r] {a : ℕ → R}
    (ha0 : a 0 = 0) {k : ℕ} (hk : 1 ≤ k) :
    doubleMonomialSymmPoly r a (singleRowSeq r k) =
      ∑ d ∈ Finset.Icc 1 k, C (elemSymmPrefix a k (k - d)) * psum (Fin r) R d := by
  rw [doubleMonomialSymmPoly_singleRow r ha0 hk]
  exact Finset.sum_congr rfl fun d hd ↦ by
    rw [monomialSymmPoly_singleRowSeq_eq_psum R r (Finset.mem_Icc.mp hd).1]

end SingleRowExpansion

section VariableTruncation

variable (R : Type*) [CommSemiring R]

/-- Variable-truncation homomorphism $\xi_{r+1} \mapsto 0$ from $R[\xi_1, \ldots, \xi_{r+1}]$
to $R[\xi_1, \ldots, \xi_r]$. -/
noncomputable def truncVarHom (r : ℕ) :
    MvPolynomial (Fin (r + 1)) R →+* MvPolynomial (Fin r) R := eval₂Hom C (Fin.snoc X 0)

lemma truncVarHom_def (r : ℕ) : truncVarHom R r = eval₂Hom C (Fin.snoc X 0) := by rfl

@[simp]
lemma truncVarHom_C (r : ℕ) (c : R) : truncVarHom R r (C c) = C c := by simp [truncVarHom]

@[simp]
lemma truncVarHom_X_castSucc (r : ℕ) (i : Fin r) :
    truncVarHom R r (X (Fin.castSucc i)) = X i := by simp [truncVarHom]

@[simp]
lemma truncVarHom_X_last (r : ℕ) : truncVarHom R r (X (Fin.last r)) = 0 := by simp [truncVarHom]

lemma truncVarHom_eq_aeval (r : ℕ) (p : MvPolynomial (Fin (r + 1)) R) :
    truncVarHom R r p = aeval (Fin.snoc (X : Fin r → MvPolynomial (Fin r) R) 0) p := by rfl

end VariableTruncation

section TruncationStability

private lemma snoc_finSuccEquivLast_symm (r : ℕ) (f : Fin r → ℕ) (x : ℕ) (z : Option (Fin r)) :
    (Fin.snoc f x : Fin (r + 1) → ℕ) (finSuccEquivLast.symm z) = Option.elim z x f := by
  cases z <;> simp

lemma snoc_mem_permOrbit_snoc_iff (r : ℕ) (α β : Fin r → ℕ) (x : ℕ) :
    Fin.snoc β x ∈ permOrbit (r + 1) (Fin.snoc α x) ↔ β ∈ permOrbit r α := by
  simp only [mem_permOrbit_iff]
  refine ⟨fun ⟨τ, hτ⟩ ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
  · let e : Equiv.Perm (Option (Fin r)) := finSuccEquivLast.symm.trans (τ.trans finSuccEquivLast)
    refine ⟨Equiv.removeNone e, funext fun i ↦ ?_⟩
    have he (z : Option (Fin r)) : Option.elim (e z) x α = Option.elim z x β := by
      rw [← snoc_finSuccEquivLast_symm, ← snoc_finSuccEquivLast_symm]
      simpa [e, Function.comp_apply] using congr_fun hτ (finSuccEquivLast.symm z)
    simp only [Function.comp_apply]
    rcases h : e (some i) with _ | j
    · have h1 := Equiv.removeNone_none e h
      have h2 := he (some i); rw [h] at h2
      have h3 := he none; rw [← h1] at h3; exact h3.trans h2
    · have h1 := Equiv.removeNone_some e ⟨j, h⟩
      have h2 := he (some i); rwa [← h1] at h2
  · refine ⟨finSuccEquivLast.trans (σ.optionCongr.trans finSuccEquivLast.symm), funext fun k ↦ ?_⟩
    obtain ⟨z, rfl⟩ := finSuccEquivLast.symm.surjective k; cases z <;> simp [← hσ]

private lemma filter_last_eq_zero_permOrbit_snoc (r : ℕ) (α : Fin r → ℕ) :
    {γ ∈ permOrbit (r + 1) (Fin.snoc α 0) | γ (Fin.last r) = 0} =
      (permOrbit r α).image (fun β ↦ Fin.snoc β 0) := by
  ext γ; simp only [Finset.mem_filter, Finset.mem_image]
  have hcast : Fin.snoc (γ ∘ Fin.castSucc) (γ (Fin.last r)) = γ := by
    ext i; cases i using Fin.lastCases <;> simp
  refine ⟨fun ⟨hγ, h0⟩ ↦ ⟨γ ∘ Fin.castSucc, ?_, by rwa [h0] at hcast⟩, fun ⟨β, hβ, hγ⟩ ↦ ?_⟩
  · have hsnoc : Fin.snoc (γ ∘ Fin.castSucc) 0 = γ := by rwa [h0] at hcast
    rwa [← hsnoc, snoc_mem_permOrbit_snoc_iff] at hγ
  · rw [← hγ, Fin.snoc_last, snoc_mem_permOrbit_snoc_iff]; exact ⟨hβ, rfl⟩

section ImplicitSemiring

variable {R : Type*} [CommSemiring R]

@[simp]
lemma truncVarHom_doubleMonomial_snoc_zero (r : ℕ) (a : ℕ → R) (β : Fin r → ℕ) :
    truncVarHom R r (doubleMonomial (r + 1) a (Fin.snoc β 0)) = doubleMonomial r a β := by
  rw [doubleMonomial, map_prod, Fin.prod_univ_castSucc]; simp [doubleMonomial]

lemma truncVarHom_doubleMonomial_of_last_pos (r : ℕ) {a : ℕ → R} (ha0 : a 0 = 0)
    {γ : Fin (r + 1) → ℕ} (hγ : 1 ≤ γ (Fin.last r)) :
    truncVarHom R r (doubleMonomial (r + 1) a γ) = 0 := by
  rw [doubleMonomial, map_prod, Fin.prod_univ_castSucc, map_prod]
  have hzero : ∏ x ∈ Finset.range (γ (Fin.last r)),
      truncVarHom R r (X (Fin.last r) + C (a x)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hγ) (by simp [ha0])
  rw [hzero, mul_zero]

/-- Stability of $m_{(\alpha, 0)}(\xi \mid a)$ under $\xi_{r+1} \mapsto 0$ when $a_0 = 0$. -/
theorem truncVarHom_doubleMonomialSymmPoly_snoc_zero (r : ℕ) {a : ℕ → R} (ha0 : a 0 = 0)
    (α : Fin r → ℕ) :
    truncVarHom R r (doubleMonomialSymmPoly (r + 1) a (Fin.snoc α 0)) =
      doubleMonomialSymmPoly r a α := by
  rw [doubleMonomialSymmPoly, map_sum,
    ← Finset.sum_filter_add_sum_filter_not (permOrbit (r + 1) (Fin.snoc α 0))
      (fun γ ↦ γ (Fin.last r) = 0)]
  have hzero :
      ∑ γ ∈ {γ ∈ permOrbit (r + 1) (Fin.snoc α 0) | ¬γ (Fin.last r) = 0},
        truncVarHom R r (doubleMonomial (r + 1) a γ) = 0 :=
    Finset.sum_eq_zero fun γ hγ ↦ truncVarHom_doubleMonomial_of_last_pos r ha0
      (Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hγ).2)
  rw [hzero, add_zero, filter_last_eq_zero_permOrbit_snoc,
    Finset.sum_image fun _ _ _ _ h ↦ (Fin.snoc_inj.mp h).1]
  simp_rw [truncVarHom_doubleMonomial_snoc_zero]; rfl

/-- Variable truncation $\xi_{r+1} \mapsto 0$ preserves symmetry of polynomials. -/
theorem truncVarHom_isSymmetric (r : ℕ) {p : MvPolynomial (Fin (r + 1)) R} (hp : p.IsSymmetric) :
    (truncVarHom R r p).IsSymmetric := by
  intro σ
  let σ' : Equiv.Perm (Fin (r + 1)) :=
    finSuccEquivLast.trans (σ.optionCongr.trans finSuccEquivLast.symm)
  have hcomp : (rename σ).toRingHom.comp (truncVarHom R r) =
      (truncVarHom R r).comp (rename σ').toRingHom := by
    apply ringHom_ext (fun c ↦ by simp [truncVarHom])
    intro k; cases k using Fin.lastCases <;> simp [truncVarHom, σ']
  simpa [RingHom.comp_apply, hp σ'] using RingHom.congr_fun hcomp p

end ImplicitSemiring

/-- Stability of $m_{(\alpha, 0)}(\xi)$ under $\xi_{r+1} \mapsto 0$. -/
theorem truncVarHom_monomialSymmPoly_snoc_zero (R : Type*) [CommSemiring R] (r : ℕ)
    (α : Fin r → ℕ) :
    truncVarHom R r (monomialSymmPoly R (r + 1) (Fin.snoc α 0)) =
      monomialSymmPoly R r α := by
  simpa using truncVarHom_doubleMonomialSymmPoly_snoc_zero r (a := fun _ ↦ (0 : R)) rfl α

end TruncationStability

end TauCeti
