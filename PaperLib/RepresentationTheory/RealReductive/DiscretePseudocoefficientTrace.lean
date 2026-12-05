module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Discrete-Series Pseudocoefficients, Harish-Chandra Characters, and Spectral Trace Isolation

This module develops discrete-series $L$-packets, regular elliptic Harish-Chandra characters,
cuspidal Paley-Wiener pseudocoefficients, regular orbital integral matching, and virtual tempered
trace isolation for real unitary groups $U(p, q)$ of signature $(p, q)$ with $p + q \ge 2$,
following Harish-Chandra (1966), L. Clozel and P. Delorme (1984, 1990), and D. Kazhdan (1986).

## Main declarations

* `RealReductive.DiscretePseudocoefficientTrace.realSplitRank` and `DiscreteSeriesParameter`:
  real split rank $\min(p, q)$, $(p, q)$-shuffles, and discrete-series $L$-packets of $U(p, q)$.
* `RealReductive.DiscretePseudocoefficientTrace.IsRegularElliptic` and `discreteSeriesCharacter`:
  regular elliptic torus, Harish-Chandra characters, and Schur-Fourier chamber orthogonality.

## Source correspondence

* Section `\label{sec:rr-dpt-main}`,
  Subsections `\label{subsec:rr-dpt-weights}`--`\label{subsec:rr-dpt-ground}`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace RealReductive.DiscretePseudocoefficientTrace
/-! ### 1. Signature invariants, regular Harish-Chandra weights, and `(p, q)`-shuffle chambers -/
/-- Absolute Cartan rank $n = p + q$ of the real unitary group $U(p, q)$. -/
@[scoped simp] def absoluteRank (p q : ℕ) : ℕ := p + q

/-- Real split rank $\min(p, q)$ of $U(p, q)$, equal to maximal $\mathbb{R}$-split torus rank. -/
@[scoped simp] def realSplitRank (p q : ℕ) : ℕ := min p q

/-- Real split rank vanishes on the compact unitary group $U(p, 0)$. -/
@[scoped simp] theorem realSplitRank_zero_right (p : ℕ) : realSplitRank p 0 = 0 := Nat.min_zero p

/-- Real split rank vanishes on the compact unitary group $U(0, q)$. -/
@[scoped simp] theorem realSplitRank_zero_left (q : ℕ) : realSplitRank 0 q = 0 := Nat.zero_min q

/-- Twice the real split rank of $U(p, q)$ never exceeds the absolute rank $p + q$. -/
theorem two_mul_realSplitRank_le_absoluteRank (p q : ℕ) :
    2 * realSplitRank p q ≤ absoluteRank p q := by
  simp only [realSplitRank, absoluteRank]
  omega

/-- Complex half-dimension $p q = \frac{1}{2} \dim_{\mathbb{R}}(U(p, q) / (U(p) \times U(q)))$. -/
@[scoped simp] def symmetricSpaceHalfDim (p q : ℕ) : ℕ := p * q

/-- Harish-Chandra sign constant $\epsilon(U(p, q)) = (-1)^{p q} \in \{\pm 1\}$. -/
def harishChandraSign (p q : ℕ) : ℂ := (-1 : ℂ) ^ (p * q)

/-- The Harish-Chandra sign constant squares to $1$. -/
@[scoped simp] theorem harishChandraSign_mul_self (p q : ℕ) :
    harishChandraSign p q * harishChandraSign p q = 1 := by
  unfold harishChandraSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Complex conjugation fixes `harishChandraSign p q`. -/
@[scoped simp] theorem star_harishChandraSign (p q : ℕ) :
    starRingEnd ℂ (harishChandraSign p q) = harishChandraSign p q := by
  unfold harishChandraSign
  simp

/-- A Harish-Chandra weight $\lambda : \mathrm{Fin}\,n \to \mathbb{Z}$ is *regular* if injective. -/
def IsRegularHarishChandraWeight (n : ℕ) (lam : Fin n → ℤ) : Prop := Function.Injective lam

/-- A weight $\lambda : \mathrm{Fin}\,n \to \mathbb{Z}$ is *strictly dominant* if `StrictAnti`. -/
def IsStrictlyDominantWeight (n : ℕ) (lam : Fin n → ℤ) : Prop := StrictAnti lam

/-- Pointwise strict-antitonicity characterization of `IsStrictlyDominantWeight`. -/
@[scoped simp] theorem isStrictlyDominantWeight_iff (n : ℕ) (lam : Fin n → ℤ) :
    IsStrictlyDominantWeight n lam ↔ ∀ ⦃i j : Fin n⦄, i < j → lam j < lam i := Iff.rfl

/-- Every strictly dominant Harish-Chandra weight is regular. -/
theorem IsStrictlyDominantWeight.isRegularWeight {n : ℕ} {lam : Fin n → ℤ}
    (hdom : IsStrictlyDominantWeight n lam) : IsRegularHarishChandraWeight n lam := hdom.injective

/-- Quadratic Casimir infinitesimal invariant $\sum_{j = 0}^{n - 1} \lambda_j^2$ of $\lambda$. -/
def casimirInfinitesimalNormSq (n : ℕ) (lam : Fin n → ℤ) : ℤ := ∑ j : Fin n, (lam j) ^ 2

/-- Weyl-group invariance of `casimirInfinitesimalNormSq` under arbitrary permutations in $S_n$. -/
theorem casimirInfinitesimalNormSq_comp_perm (n : ℕ) (lam : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    casimirInfinitesimalNormSq n (lam ∘ σ) = casimirInfinitesimalNormSq n lam :=
  Equiv.sum_comp σ fun j => (lam j) ^ 2

/-- Coordinatewise negation $-\lambda$ of an integral Harish-Chandra weight. -/
@[scoped simp] def negWeight (n : ℕ) (lam : Fin n → ℤ) (j : Fin n) : ℤ := -lam j

/-- `negWeight` is involutive. -/
@[scoped simp] theorem negWeight_negWeight (n : ℕ) (lam : Fin n → ℤ) :
    negWeight n (negWeight n lam) = lam := funext fun j => neg_neg (lam j)

/-- `casimirInfinitesimalNormSq` is invariant under $\lambda \mapsto -\lambda$. -/
@[scoped simp] theorem casimirInfinitesimalNormSq_negWeight (n : ℕ) (lam : Fin n → ℤ) :
    casimirInfinitesimalNormSq n (negWeight n lam) = casimirInfinitesimalNormSq n lam := by
  unfold casimirInfinitesimalNormSq negWeight
  simp

/-- Regularity is preserved under coordinatewise negation $\lambda \mapsto -\lambda$. -/
theorem isRegularHarishChandraWeight_negWeight_iff (n : ℕ) (lam : Fin n → ℤ) :
    IsRegularHarishChandraWeight n (negWeight n lam) ↔ IsRegularHarishChandraWeight n lam := by
  refine ⟨fun h i j hij => h (by simp [negWeight, hij]), fun h i j hij => h ?_⟩
  have hneg : -lam i = -lam j := hij
  omega

/-- Reversed dual weight $j \mapsto -\lambda_{n - 1 - j}$, restoring strict dominance. -/
def dualDominantWeight (n : ℕ) (lam : Fin n → ℤ) : Fin n → ℤ := fun j => -lam (Fin.rev j)

/-- `dualDominantWeight` is involutive. -/
@[scoped simp] theorem dualDominantWeight_involutive (n : ℕ) (lam : Fin n → ℤ) :
    dualDominantWeight n (dualDominantWeight n lam) = lam := by
  funext j
  simp [dualDominantWeight]

/-- `dualDominantWeight` preserves strict dominance. -/
theorem isStrictlyDominantWeight_dualDominantWeight_iff (n : ℕ) (lam : Fin n → ℤ) :
    IsStrictlyDominantWeight n (dualDominantWeight n lam) ↔ IsStrictlyDominantWeight n lam := by
  have hmono : ∀ f : Fin n → ℤ, IsStrictlyDominantWeight n f →
      IsStrictlyDominantWeight n (dualDominantWeight n f) := fun f hf i j hij => by
    have hlt := hf (Fin.rev_lt_rev.mpr hij)
    simp only [dualDominantWeight]
    omega
  exact ⟨fun h => dualDominantWeight_involutive n lam ▸ hmono _ h, hmono lam⟩

/-- $\kappa \in S_{p + q}$ belongs to $W_K(p, q) \simeq S_p \times S_q$ if it preserves $< p$. -/
def IsCompactWeylPerm (p q : ℕ) (κ : Equiv.Perm (Fin (p + q))) : Prop :=
  ∀ j : Fin (p + q), ((κ j : ℕ) < p ↔ (j : ℕ) < p)

/-- The identity permutation belongs to $W_K(p, q)$. -/
theorem isCompactWeylPerm_one (p q : ℕ) : IsCompactWeylPerm p q 1 := fun _ => Iff.rfl

/-- $W_K(p, q)$ is closed under group multiplication. -/
theorem IsCompactWeylPerm.mul {p q : ℕ} {κ₁ κ₂ : Equiv.Perm (Fin (p + q))}
    (h₁ : IsCompactWeylPerm p q κ₁) (h₂ : IsCompactWeylPerm p q κ₂) :
    IsCompactWeylPerm p q (κ₁ * κ₂) := fun j => (h₁ (κ₂ j)).trans (h₂ j)

/-- $W_K(p, q)$ is closed under group inversion. -/
theorem IsCompactWeylPerm.inv {p q : ℕ} {κ : Equiv.Perm (Fin (p + q))}
    (h : IsCompactWeylPerm p q κ) : IsCompactWeylPerm p q κ⁻¹ := fun j => by
  simpa using (h (κ⁻¹ j)).symm

/-- Finite set $W_K(p, q) \subseteq S_{p + q}$ of compact Weyl permutations. -/
def compactWeylFinset (p q : ℕ) : Finset (Equiv.Perm (Fin (p + q))) :=
  Finset.univ.filter fun κ => ∀ j : Fin (p + q), ((κ j : ℕ) < p ↔ (j : ℕ) < p)

/-- Membership in `compactWeylFinset p q` is equivalent to `IsCompactWeylPerm p q`. -/
@[scoped simp] theorem mem_compactWeylFinset_iff (p q : ℕ) (κ : Equiv.Perm (Fin (p + q))) :
    κ ∈ compactWeylFinset p q ↔ IsCompactWeylPerm p q κ := by
  simp [compactWeylFinset, IsCompactWeylPerm]

/-- $w \in S_{p + q}$ is a *$(p, q)$-shuffle* if strictly monotone on $< p$ and on $\ge p$. -/
def IsPQShuffle (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) : Prop :=
  (∀ i j : Fin (p + q), (i : ℕ) < p → (j : ℕ) < p → i < j → w i < w j) ∧
  (∀ i j : Fin (p + q), p ≤ (i : ℕ) → p ≤ (j : ℕ) → i < j → w i < w j)

/-- Finite set $W(p, q) \subseteq S_{p + q}$ of $(p, q)$-shuffle Weyl chamber representatives. -/
def pqShuffleFinset (p q : ℕ) : Finset (Equiv.Perm (Fin (p + q))) :=
  Finset.univ.filter fun w =>
    (∀ i j : Fin (p + q), (i : ℕ) < p → (j : ℕ) < p → i < j → w i < w j) ∧
    (∀ i j : Fin (p + q), p ≤ (i : ℕ) → p ≤ (j : ℕ) → i < j → w i < w j)

/-- Membership in `pqShuffleFinset p q` is equivalent to `IsPQShuffle p q`. -/
@[scoped simp] theorem mem_pqShuffleFinset_iff (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) :
    w ∈ pqShuffleFinset p q ↔ IsPQShuffle p q w := by simp [pqShuffleFinset, IsPQShuffle]

/-- The identity permutation $1 \in S_{p + q}$ is always a $(p, q)$-shuffle. -/
theorem isPQShuffle_one (p q : ℕ) : IsPQShuffle p q 1 :=
  ⟨fun _ _ _ _ hij => hij, fun _ _ _ _ hij => hij⟩

private def firstCompactIndices (p q : ℕ) : Finset (Fin (p + q)) :=
  Finset.univ.map (Fin.castAddEmb q)

private theorem mem_firstCompactIndices_iff (p q : ℕ) (j : Fin (p + q)) :
    j ∈ firstCompactIndices p q ↔ (j : ℕ) < p := by
  simp only [firstCompactIndices, Finset.mem_map, Finset.mem_univ, true_and, Fin.coe_castAddEmb]
  exact ⟨fun ⟨a, ha⟩ => ha ▸ a.isLt, fun hj => ⟨⟨j.1, hj⟩, Fin.ext rfl⟩⟩

private def shuffleFirstImage (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) : Finset (Fin (p + q)) :=
  (firstCompactIndices p q).image w

private theorem card_shuffleFirstImage (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) :
    (shuffleFirstImage p q w).card = p := by
  rw [shuffleFirstImage, firstCompactIndices, Finset.card_image_of_injective _ w.injective,
    Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem shuffleFirstImage_mul_compact (p q : ℕ) (w κ : Equiv.Perm (Fin (p + q)))
    (hκ : IsCompactWeylPerm p q κ) :
    shuffleFirstImage p q (w * κ) = shuffleFirstImage p q w := by
  ext x
  simp only [shuffleFirstImage, Finset.mem_image, mem_firstCompactIndices_iff, Equiv.Perm.mul_apply]
  exact ⟨fun ⟨j, hj, hjx⟩ => ⟨κ j, (hκ j).mpr hj, hjx⟩,
    fun ⟨j, hj, hjx⟩ => ⟨κ⁻¹ j, (hκ.inv j).mpr hj, by simpa using hjx⟩⟩

private theorem shuffleCompl_card (p q : ℕ) (S : Finset (Fin (p + q))) (hS : S.card = p) :
    Sᶜ.card = q := by
  rw [Finset.card_compl, Fintype.card_fin, hS]
  omega

private def shuffleRaw (p q : ℕ) (S : Finset (Fin (p + q))) (hS : S.card = p)
    (j : Fin (p + q)) : Fin (p + q) :=
  match finSumFinEquiv.symm j with
  | Sum.inl a => S.orderEmbOfFin hS a
  | Sum.inr b => Sᶜ.orderEmbOfFin (shuffleCompl_card p q S hS) b

private theorem shuffleRaw_injective (p q : ℕ) (S : Finset (Fin (p + q))) (hS : S.card = p) :
    Function.Injective (shuffleRaw p q S hS) := fun j₁ j₂ heq => by
  have hdisj : ∀ (a : Fin p) (b : Fin q),
      S.orderEmbOfFin hS a ≠ Sᶜ.orderEmbOfFin (shuffleCompl_card p q S hS) b := fun a b h =>
    (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ _ b)) (h ▸ Finset.orderEmbOfFin_mem S hS a)
  rcases finSumFinEquiv.surjective j₁ with ⟨a₁ | b₁, rfl⟩
  · rcases finSumFinEquiv.surjective j₂ with ⟨a₂ | b₂, rfl⟩
    · simp only [shuffleRaw, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] at heq
      rw [heq]
    · simp only [shuffleRaw, Equiv.symm_apply_apply] at heq
      exact False.elim (hdisj a₁ b₂ heq)
  · rcases finSumFinEquiv.surjective j₂ with ⟨a₂ | b₂, rfl⟩
    · simp only [shuffleRaw, Equiv.symm_apply_apply] at heq
      exact False.elim (hdisj a₂ b₁ heq.symm)
    · simp only [shuffleRaw, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] at heq
      rw [heq]

private noncomputable def shuffleOfSubset (p q : ℕ) (S : Finset (Fin (p + q)))
    (hS : S.card = p) : Equiv.Perm (Fin (p + q)) :=
  Equiv.ofBijective (shuffleRaw p q S hS)
    (Finite.injective_iff_bijective.mp (shuffleRaw_injective p q S hS))

private theorem isPQShuffle_shuffleOfSubset (p q : ℕ) (S : Finset (Fin (p + q)))
    (hS : S.card = p) : IsPQShuffle p q (shuffleOfSubset p q S hS) := by
  refine ⟨fun i j hi hj hij => ?_, fun i j hi hj hij => ?_⟩
  · have hi' : i = finSumFinEquiv (Sum.inl ⟨i.1, hi⟩) := by simp [finSumFinEquiv_apply_left]
    have hj' : j = finSumFinEquiv (Sum.inl ⟨j.1, hj⟩) := by simp [finSumFinEquiv_apply_left]
    rw [hi', hj']
    simp only [shuffleOfSubset, Equiv.ofBijective_apply, shuffleRaw, Equiv.symm_apply_apply]
    exact (S.orderEmbOfFin hS).strictMono (show (⟨i.1, hi⟩ : Fin p) < ⟨j.1, hj⟩ from hij)
  · have hconv : ∀ (k : Fin (p + q)) (hk : p ≤ (k : ℕ)),
        k = finSumFinEquiv (Sum.inr ⟨k.1 - p, by omega⟩) := fun k hk => by
      ext
      simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]
      omega
    rw [hconv i hi, hconv j hj]
    simp only [shuffleOfSubset, Equiv.ofBijective_apply, shuffleRaw, Equiv.symm_apply_apply]
    exact (Sᶜ.orderEmbOfFin (shuffleCompl_card p q S hS)).strictMono
      (Nat.sub_lt_sub_right hi hij)

private theorem shuffleFirstImage_shuffleOfSubset (p q : ℕ) (S : Finset (Fin (p + q)))
    (hS : S.card = p) : shuffleFirstImage p q (shuffleOfSubset p q S hS) = S := by
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [card_shuffleFirstImage, hS])
  simp only [shuffleFirstImage, Finset.mem_image, mem_firstCompactIndices_iff] at hx
  rcases hx with ⟨j, hj, rfl⟩
  have hj' : j = finSumFinEquiv (Sum.inl ⟨j.1, hj⟩) := by simp [finSumFinEquiv_apply_left]
  rw [hj']
  simp only [shuffleOfSubset, Equiv.ofBijective_apply, shuffleRaw, Equiv.symm_apply_apply]
  exact Finset.orderEmbOfFin_mem S hS ⟨j.1, hj⟩

private theorem pqShuffle_eq_of_shuffleFirstImage_eq {p q : ℕ}
    {w₁ w₂ : Equiv.Perm (Fin (p + q))} (hw₁ : IsPQShuffle p q w₁) (hw₂ : IsPQShuffle p q w₂)
    (himg : shuffleFirstImage p q w₁ = shuffleFirstImage p q w₂) : w₁ = w₂ := by
  let S := shuffleFirstImage p q w₁
  have hS : S.card = p := card_shuffleFirstImage p q w₁
  have hSc : Sᶜ.card = q := shuffleCompl_card p q S hS
  have hL : ∀ (w : Equiv.Perm (Fin (p + q))), IsPQShuffle p q w → shuffleFirstImage p q w = S →
      (fun a : Fin p => w (Fin.castAdd q a)) = ⇑(S.orderEmbOfFin hS) := fun w hw hSw =>
    Finset.orderEmbOfFin_unique hS (fun a => hSw ▸
      Finset.mem_image_of_mem w ((mem_firstCompactIndices_iff p q _).mpr a.isLt))
      (fun a b hab => hw.1 _ _ a.isLt b.isLt (show (Fin.castAdd q a).1 < _ from hab))
  have hR : ∀ (w : Equiv.Perm (Fin (p + q))), IsPQShuffle p q w → shuffleFirstImage p q w = S →
      (fun b : Fin q => w (Fin.natAdd p b)) = ⇑(Sᶜ.orderEmbOfFin hSc) := fun w hw hSw =>
    Finset.orderEmbOfFin_unique hSc (fun b => Finset.mem_compl.mpr fun hmem => by
      rw [← hSw] at hmem
      simp only [shuffleFirstImage, Finset.mem_image, mem_firstCompactIndices_iff] at hmem
      rcases hmem with ⟨j, hj, hjw⟩
      have hv : j.1 = p + b.1 := by simpa using congrArg Fin.val (w.injective hjw)
      omega)
      (fun a b hab => hw.2 _ _ (by simp) (by simp) (Nat.add_lt_add_left hab p))
  refine Equiv.ext fun j => ?_
  rcases finSumFinEquiv.surjective j with ⟨a | b, rfl⟩
  · rw [finSumFinEquiv_apply_left]
    exact congrFun ((hL w₁ hw₁ rfl).trans (hL w₂ hw₂ himg.symm).symm) a
  · rw [finSumFinEquiv_apply_right]
    exact congrFun ((hR w₁ hw₁ rfl).trans (hR w₂ hw₂ himg.symm).symm) b

/-- **Discrete-Series $L$-Packet Shuffle Cardinality**: $|W(p, q)| = \binom{p + q}{p}$. -/
theorem card_pqShuffleFinset (p q : ℕ) : (pqShuffleFinset p q).card = Nat.choose (p + q) p := by
  have hbij : (pqShuffleFinset p q).card =
      ((Finset.univ : Finset (Fin (p + q))).powersetCard p).card :=
    Finset.card_bij (fun w _ => shuffleFirstImage p q w)
      (fun w _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_shuffleFirstImage p q w⟩)
      (fun w₁ hw₁ w₂ hw₂ himg => pqShuffle_eq_of_shuffleFirstImage_eq
        ((mem_pqShuffleFinset_iff p q w₁).mp hw₁) ((mem_pqShuffleFinset_iff p q w₂).mp hw₂) himg)
      (fun S hS =>
        have hScard : S.card = p := (Finset.mem_powersetCard.mp hS).2
        ⟨shuffleOfSubset p q S hScard,
          (mem_pqShuffleFinset_iff p q _).mpr (isPQShuffle_shuffleOfSubset p q S hScard),
          shuffleFirstImage_shuffleOfSubset p q S hScard⟩)
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Unconditional positivity $\binom{p + q}{p} \ge 1$ of the $(p, q)$-shuffle chamber count. -/
theorem pqShuffleFinset_card_pos (p q : ℕ) : 0 < (pqShuffleFinset p q).card :=
  card_pqShuffleFinset p q ▸ Nat.choose_pos (Nat.le_add_right p q)

/-- **Unique Coset Factorization $W_G \simeq W(p, q) \times W_K(p, q)$ (Uniqueness)**. -/
theorem pqShuffle_mul_compactWeyl_inj {p q : ℕ} {w₁ w₂ κ₁ κ₂ : Equiv.Perm (Fin (p + q))}
    (hw₁ : IsPQShuffle p q w₁) (hw₂ : IsPQShuffle p q w₂)
    (hκ₁ : IsCompactWeylPerm p q κ₁) (hκ₂ : IsCompactWeylPerm p q κ₂)
    (heq : w₁ * κ₁ = w₂ * κ₂) : w₁ = w₂ ∧ κ₁ = κ₂ := by
  have himg : shuffleFirstImage p q w₁ = shuffleFirstImage p q w₂ := by
    rw [← shuffleFirstImage_mul_compact p q w₁ κ₁ hκ₁,
      ← shuffleFirstImage_mul_compact p q w₂ κ₂ hκ₂, heq]
  have hw : w₁ = w₂ := pqShuffle_eq_of_shuffleFirstImage_eq hw₁ hw₂ himg
  exact ⟨hw, mul_left_cancel (hw ▸ heq)⟩

/-- **Unique Coset Factorization $W_G \simeq W(p, q) \times W_K(p, q)$ (Existence)**. -/
theorem exists_pqShuffle_mul_compactWeyl (p q : ℕ) (σ : Equiv.Perm (Fin (p + q))) :
    ∃ w ∈ pqShuffleFinset p q, ∃ κ ∈ compactWeylFinset p q, w * κ = σ := by
  let S := shuffleFirstImage p q σ
  have hS : S.card = p := card_shuffleFirstImage p q σ
  let w := shuffleOfSubset p q S hS
  have hw_img : shuffleFirstImage p q w = S := shuffleFirstImage_shuffleOfSubset p q S hS
  let κ := w⁻¹ * σ
  have hκ : IsCompactWeylPerm p q κ := fun j => ⟨fun hlt => by
      have hwmem : w (κ j) ∈ shuffleFirstImage p q w :=
        Finset.mem_image_of_mem w ((mem_firstCompactIndices_iff p q _).mpr hlt)
      rw [show w (κ j) = σ j by simp [κ], hw_img] at hwmem
      simp only [S, shuffleFirstImage, Finset.mem_image, mem_firstCompactIndices_iff] at hwmem
      rcases hwmem with ⟨i, hi, hiσ⟩
      exact (σ.injective hiσ) ▸ hi,
    fun hj => by
      have hσmem : σ j ∈ shuffleFirstImage p q w :=
        hw_img ▸ Finset.mem_image_of_mem σ ((mem_firstCompactIndices_iff p q _).mpr hj)
      simp only [shuffleFirstImage, Finset.mem_image, mem_firstCompactIndices_iff] at hσmem
      rcases hσmem with ⟨i, hi, hiw⟩
      exact (w.injective (by simpa [κ] using hiw.symm) : κ j = i) ▸ hi⟩
  exact ⟨w, (mem_pqShuffleFinset_iff p q w).mpr (isPQShuffle_shuffleOfSubset p q S hS),
    κ, (mem_compactWeylFinset_iff p q κ).mpr hκ, by simp [κ]⟩

/-- The compact Weyl group $W_K(p, q)$ has exact order $p! \, q!$. -/
theorem card_compactWeylFinset (p q : ℕ) :
    (compactWeylFinset p q).card = p.factorial * q.factorial := by
  have hprod : (pqShuffleFinset p q).card * (compactWeylFinset p q).card = (p + q).factorial := by
    rw [← Finset.card_product]
    have hbij : (pqShuffleFinset p q ×ˢ compactWeylFinset p q).card =
        (Finset.univ : Finset (Equiv.Perm (Fin (p + q)))).card :=
      Finset.card_bij (fun pair _ => pair.1 * pair.2) (fun _ _ => Finset.mem_univ _)
        (fun ⟨w₁, κ₁⟩ h₁ ⟨w₂, κ₂⟩ h₂ heq => by
          rw [Finset.mem_product, mem_pqShuffleFinset_iff, mem_compactWeylFinset_iff] at h₁ h₂
          rcases pqShuffle_mul_compactWeyl_inj h₁.1 h₂.1 h₁.2 h₂.2 heq with ⟨rfl, rfl⟩
          rfl)
        (fun σ _ => by
          rcases exists_pqShuffle_mul_compactWeyl p q σ with ⟨w, hw, κ, hκ, hmul⟩
          exact ⟨(w, κ), Finset.mem_product.mpr ⟨hw, hκ⟩, hmul⟩)
    rw [hbij, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [card_pqShuffleFinset] at hprod
  have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p q)
  rw [Nat.add_sub_cancel_left, mul_assoc] at hchoose
  exact Nat.eq_of_mul_eq_mul_left (Nat.choose_pos (Nat.le_add_right p q))
    (hprod.trans hchoose.symm)

/-- The order of $W_K(p, q)$ is unconditionally positive. -/
theorem compactWeylFinset_card_pos (p q : ℕ) : 0 < (compactWeylFinset p q).card :=
  card_compactWeylFinset p q ▸ Nat.mul_pos (Nat.factorial_pos p) (Nat.factorial_pos q)

/-- Combinatorial Harish-Chandra parameter $(\lambda, w)$ of signature $(p, q)$. -/
structure DiscreteSeriesParameter (p q : ℕ) where
  /-- Regular dominant integral weight $\lambda : \mathrm{Fin}(p + q) \to \mathbb{Z}$. -/
  harishChandraWeight : Fin (p + q) → ℤ
  /-- $(p, q)$-shuffle Weyl chamber representative $w \in S_{p + q}$. -/
  chamberShuffle : Equiv.Perm (Fin (p + q))

/-- Extensionality for `DiscreteSeriesParameter`. -/
@[scoped ext] theorem DiscreteSeriesParameter.ext {p q : ℕ} {π₁ π₂ : DiscreteSeriesParameter p q}
    (h₁ : π₁.harishChandraWeight = π₂.harishChandraWeight)
    (h₂ : π₁.chamberShuffle = π₂.chamberShuffle) : π₁ = π₂ :=
  match π₁, π₂, h₁, h₂ with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl

/-- Scoped decidable equality on `DiscreteSeriesParameter p q`. -/
scoped instance instDecidableEqDiscreteSeriesParameter (p q : ℕ) :
    DecidableEq (DiscreteSeriesParameter p q) := fun a b =>
  if h₁ : a.harishChandraWeight = b.harishChandraWeight then
    if h₂ : a.chamberShuffle = b.chamberShuffle then isTrue (DiscreteSeriesParameter.ext h₁ h₂)
    else isFalse (fun h => h₂ (congrArg DiscreteSeriesParameter.chamberShuffle h))
  else isFalse (fun h => h₁ (congrArg DiscreteSeriesParameter.harishChandraWeight h))

/-- Scoped `Inhabited` instance on `DiscreteSeriesParameter p q`. -/
scoped instance instInhabitedDiscreteSeriesParameter (p q : ℕ) :
    Inhabited (DiscreteSeriesParameter p q) := ⟨⟨fun j => -(j : ℤ), 1⟩⟩

/-- Admissibility predicate requiring $p + q \ge 2$, strict dominance, and $(p, q)$-shuffle $w$. -/
def IsAdmissibleDiscreteParameter (p q : ℕ) (π : DiscreteSeriesParameter p q) : Prop :=
  2 ≤ p + q ∧ IsStrictlyDominantWeight (p + q) π.harishChandraWeight ∧
    IsPQShuffle p q π.chamberShuffle

/-- Componentwise characterization of `IsAdmissibleDiscreteParameter`. -/
@[scoped simp] theorem isAdmissibleDiscreteParameter_iff (p q : ℕ)
    (π : DiscreteSeriesParameter p q) :
    IsAdmissibleDiscreteParameter p q π ↔
      2 ≤ p + q ∧ IsStrictlyDominantWeight (p + q) π.harishChandraWeight ∧
        IsPQShuffle p q π.chamberShuffle := Iff.rfl

/-- Dual parameter obtained by coordinatewise negation $\lambda \mapsto -\lambda$. -/
def negatedDiscreteParameter (p q : ℕ) (π : DiscreteSeriesParameter p q) :
    DiscreteSeriesParameter p q := ⟨negWeight (p + q) π.harishChandraWeight, π.chamberShuffle⟩

/-- `negatedDiscreteParameter` is involutive. -/
@[scoped simp] theorem negatedDiscreteParameter_involutive (p q : ℕ)
    (π : DiscreteSeriesParameter p q) :
    negatedDiscreteParameter p q (negatedDiscreteParameter p q π) = π :=
  DiscreteSeriesParameter.ext (negWeight_negWeight (p + q) π.harishChandraWeight) rfl

/-- The discrete-series $L$-packet $\Pi_{\mathrm{disc}}(\lambda, p, q)$ of $U(p, q)$. -/
def discreteSeriesPacket (p q : ℕ) (lam : Fin (p + q) → ℤ) :
    Finset (DiscreteSeriesParameter p q) :=
  (pqShuffleFinset p q).map
    ⟨fun w => ⟨lam, w⟩, fun _ _ h => congrArg DiscreteSeriesParameter.chamberShuffle h⟩

/-- Exact cardinality $\binom{p + q}{p}$ of $\Pi_{\mathrm{disc}}(\lambda, p, q)$. -/
theorem card_discreteSeriesPacket (p q : ℕ) (lam : Fin (p + q) → ℤ) :
    (discreteSeriesPacket p q lam).card = Nat.choose (p + q) p := by
  rw [discreteSeriesPacket, Finset.card_map, card_pqShuffleFinset]

/-- Unconditional positivity $\binom{p + q}{p} \ge 1$ of $|\Pi_{\mathrm{disc}}(\lambda, p, q)|$. -/
theorem discreteSeriesPacket_card_pos (p q : ℕ) (lam : Fin (p + q) → ℤ) :
    0 < (discreteSeriesPacket p q lam).card :=
  card_discreteSeriesPacket p q lam ▸ Nat.choose_pos (Nat.le_add_right p q)

/-! ### 2. Regular elliptic Cartan torus, Weyl denominator, and Harish-Chandra character -/
/-- Circle coordinate $e^{i \theta_j} \in \mathbb{C}$ of $\theta \in \mathbb{R}^n$. -/
noncomputable def torusPoint (n : ℕ) (θ : Fin n → ℝ) (j : Fin n) : ℂ :=
  Complex.exp (Complex.I * (θ j : ℂ))

/-- Every elliptic torus coordinate lies on the unit circle. -/
@[scoped simp] theorem norm_torusPoint (n : ℕ) (θ : Fin n → ℝ) (j : Fin n) :
    ‖torusPoint n θ j‖ = 1 := by
  rw [torusPoint, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I (θ j)

/-- Conjugating $e^{i \theta_j}$ negates the angle vector $\theta \mapsto -\theta$. -/
@[scoped simp] theorem star_torusPoint (n : ℕ) (θ : Fin n → ℝ) (j : Fin n) :
    starRingEnd ℂ (torusPoint n θ j) = torusPoint n (-θ) j := by
  unfold torusPoint
  rw [← Complex.exp_conj]
  congr 1
  simp

/-- Weyl denominator $\Delta(\theta) = \prod_{j < k} (e^{i \theta_j} - e^{i \theta_k})$. -/
noncomputable def weylDenominator (n : ℕ) (θ : Fin n → ℝ) : ℂ :=
  ∏ j : Fin n, ∏ k ∈ Finset.Ioi j, (torusPoint n θ j - torusPoint n θ k)

/-- Regular elliptic predicate $\Delta(\theta) \ne 0$ guarding division by $\Delta(\theta)$. -/
def IsRegularElliptic (n : ℕ) (θ : Fin n → ℝ) : Prop := weylDenominator n θ ≠ 0

/-- $\theta$ is regular elliptic iff $j \mapsto e^{i \theta_j}$ is injective. -/
theorem isRegularElliptic_iff_injective_torusPoint (n : ℕ) (θ : Fin n → ℝ) :
    IsRegularElliptic n θ ↔ Function.Injective (torusPoint n θ) := by
  unfold IsRegularElliptic weylDenominator
  simp_rw [Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left, Finset.mem_Ioi, sub_ne_zero]
  refine ⟨fun h i j hij => ?_, fun hinj i j hij heq => (ne_of_lt hij) (hinj heq)⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (h i j hlt hij)
  · rfl
  · exact False.elim (h j i hgt hij.symm)

/-- Conjugating `weylDenominator n θ` agrees with negating $\theta \mapsto -\theta$. -/
theorem weylDenominator_neg (n : ℕ) (θ : Fin n → ℝ) :
    weylDenominator n (-θ) = starRingEnd ℂ (weylDenominator n θ) := by
  unfold weylDenominator
  simp [map_prod, star_torusPoint]

/-- Regularity is preserved under group inversion $\theta \mapsto -\theta$. -/
theorem isRegularElliptic_neg_iff (n : ℕ) (θ : Fin n → ℝ) :
    IsRegularElliptic n (-θ) ↔ IsRegularElliptic n θ := by
  rw [IsRegularElliptic, IsRegularElliptic, weylDenominator_neg,
    map_ne_zero_iff _ (RingHom.injective _)]

/-- Nonnegative Weyl weight $|\Delta(\theta)|^2$ in Harish-Chandra's Weyl integration formula. -/
noncomputable def weylWeight (n : ℕ) (θ : Fin n → ℝ) : ℝ := ‖weylDenominator n θ‖ ^ 2

/-- `weylWeight` is nonnegative everywhere. -/
theorem weylWeight_nonneg (n : ℕ) (θ : Fin n → ℝ) : 0 ≤ weylWeight n θ := sq_nonneg _

/-- Complex cast of `weylWeight` factors as $\Delta(\theta) \overline{\Delta(\theta)}$. -/
theorem coe_weylWeight_eq_mul_star (n : ℕ) (θ : Fin n → ℝ) :
    (weylWeight n θ : ℂ) = weylDenominator n θ * starRingEnd ℂ (weylDenominator n θ) := by
  unfold weylWeight
  rw [Complex.mul_conj, Complex.ofReal_pow]
  exact_mod_cast (Complex.normSq_eq_norm_sq (weylDenominator n θ)).symm

/-- Normalized Haar probability measure $(2 \pi)^{-1} d\theta|_{[0, 2\pi]}$ on a circle factor. -/
noncomputable def circleHaarMeasure : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))

private theorem isProbabilityMeasure_circleHaarMeasure :
    IsProbabilityMeasure circleHaarMeasure := by
  constructor
  unfold circleHaarMeasure
  rw [smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top]

private theorem circleHaarMeasure_exp_eq_zero (w : ℂ) :
    circleHaarMeasure {x : ℝ | Complex.exp (Complex.I * (x : ℂ)) = w} = 0 := by
  let S := {x : ℝ | Complex.exp (Complex.I * (x : ℂ)) = w}
  have hcount : S.Countable := by
    by_cases hne : S.Nonempty
    · rcases hne with ⟨x₀, hx₀⟩
      refine (Set.countable_range (fun m : ℤ => x₀ + (m : ℝ) * (2 * Real.pi))).mono fun x hx => ?_
      rcases Complex.exp_eq_exp_iff_exists_int.mp (hx.trans hx₀.symm) with ⟨m, hm⟩
      refine ⟨m, (Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero ?_)).symm⟩
      rw [hm]
      push_cast
      ring
    · exact Set.not_nonempty_iff_eq_empty.mp hne ▸ Set.countable_empty
  unfold circleHaarMeasure
  rw [smul_apply, Measure.restrict_apply' measurableSet_Ioc]
  have hle : volume (S ∩ Set.Ioc 0 (2 * Real.pi)) ≤ volume S := measure_mono Set.inter_subset_left
  rw [Set.Countable.measure_zero hcount volume, nonpos_iff_eq_zero] at hle
  rw [hle, smul_zero]

/-- Product Haar probability measure on $\mathbb{T}^n = (\mathbb{R} / 2\pi\mathbb{Z})^n$. -/
noncomputable def ellipticTorusMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => circleHaarMeasure

/-- `ellipticTorusMeasure n` has total mass $1$ for every $n \in \mathbb{N}$. -/
theorem ellipticTorusMeasure_univ (n : ℕ) : ellipticTorusMeasure n Set.univ = 1 := by
  let hprobC : IsProbabilityMeasure circleHaarMeasure := isProbabilityMeasure_circleHaarMeasure
  unfold ellipticTorusMeasure
  exact measure_univ

/-- Almost every point on the compact Cartan torus is regular elliptic ($\Delta(\theta) \ne 0$). -/
theorem ae_isRegularElliptic_ellipticTorusMeasure (n : ℕ) :
    ∀ᵐ θ ∂(ellipticTorusMeasure n), IsRegularElliptic n θ := by
  let hprobC : IsProbabilityMeasure circleHaarMeasure := isProbabilityMeasure_circleHaarMeasure
  suffices hall : ∀ j k : Fin n, j < k →
      ∀ᵐ θ ∂(ellipticTorusMeasure n), torusPoint n θ j ≠ torusPoint n θ k by
    have hfin : ∀ᵐ θ ∂(ellipticTorusMeasure n),
        ∀ j k : Fin n, j < k → torusPoint n θ j ≠ torusPoint n θ k := by
      rw [Filter.eventually_all]
      intro j
      rw [Filter.eventually_all]
      exact fun k => if hjk : j < k then (hall j k hjk).mono fun _ h _ => h
        else Filter.Eventually.of_forall fun _ h => False.elim (hjk h)
    filter_upwards [hfin] with θ hθ
    unfold IsRegularElliptic weylDenominator
    simp_rw [Finset.prod_ne_zero_iff]
    exact fun j _ k hk => sub_ne_zero.mpr (hθ j k (Finset.mem_Ioi.mp hk))
  intro j k hjk
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq (ne_of_lt hjk).symm
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
    let ν : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => circleHaarMeasure
    let hprobN : IsProbabilityMeasure ν := inferInstance
    let badProd : Set (ℝ × (Fin m → ℝ)) :=
      {p | Complex.exp (Complex.I * (p.1 : ℂ)) = Complex.exp (Complex.I * (p.2 k' : ℂ))}
    have hmeas : MeasurableSet badProd := (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
    have hprod_zero : (circleHaarMeasure.prod ν) badProd = 0 := by
      rw [Measure.prod_apply_symm hmeas]
      have hfib : ∀ y : Fin m → ℝ, circleHaarMeasure ((fun x : ℝ => (x, y)) ⁻¹' badProd) = 0 :=
        fun y => circleHaarMeasure_exp_eq_zero (Complex.exp (Complex.I * (y k' : ℂ)))
      simp_rw [hfib, lintegral_const, zero_mul]
    have hpre_zero : ellipticTorusMeasure (m + 1) (E ⁻¹' badProd) = 0 :=
      ((measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => circleHaarMeasure)
        j).measure_preimage hmeas.nullMeasurableSet).trans hprod_zero
    rw [ae_iff]
    refine measure_mono_null (fun θ hθ => ?_) hpre_zero
    have heq : torusPoint (m + 1) θ j = torusPoint (m + 1) θ k := by simpa using hθ
    change Complex.exp (Complex.I * (θ j : ℂ)) =
      Complex.exp (Complex.I * (θ (j.succAbove k') : ℂ))
    exact hk'.symm ▸ heq

/-- Torus Fourier character $\theta \mapsto \prod_{j = 0}^{n - 1} e^{i \mu_j \theta_j}$. -/
noncomputable def fourierMode (n : ℕ) (μ : Fin n → ℤ) (θ : Fin n → ℝ) : ℂ :=
  ∏ j : Fin n, Complex.exp (Complex.I * (μ j : ℂ) * (θ j : ℂ))

/-- Equivalence between product form and exponential-of-linear-form for `fourierMode`. -/
theorem fourierMode_eq_exp_sum (n : ℕ) (μ : Fin n → ℤ) (θ : Fin n → ℝ) :
    fourierMode n μ θ = Complex.exp (∑ j : Fin n, Complex.I * (μ j : ℂ) * (θ j : ℂ)) :=
  (Complex.exp_sum _ _).symm

/-- Complex conjugate of a torus Fourier character negates the weight $\mu \mapsto -\mu$. -/
@[scoped simp] theorem star_fourierMode (n : ℕ) (μ : Fin n → ℤ) (θ : Fin n → ℝ) :
    starRingEnd ℂ (fourierMode n μ θ) = fourierMode n (negWeight n μ) θ := by
  unfold fourierMode negWeight
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Complex.exp_conj]
  simp

/-- Negating $\theta \mapsto -\theta$ in `fourierMode` equals negating $\mu \mapsto -\mu$. -/
theorem fourierMode_neg_theta (n : ℕ) (μ : Fin n → ℤ) (θ : Fin n → ℝ) :
    fourierMode n μ (-θ) = fourierMode n (negWeight n μ) θ := by
  unfold fourierMode negWeight
  exact Finset.prod_congr rfl fun j _ => by simp

/-- Pointwise multiplication of torus Fourier modes adds exponents. -/
theorem fourierMode_mul (n : ℕ) (μ ν : Fin n → ℤ) (θ : Fin n → ℝ) :
    fourierMode n μ θ * fourierMode n ν θ = fourierMode n (μ + ν) θ := by
  unfold fourierMode
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Int.cast_add]
  ring

private theorem intervalIntegral_cexp_const_mul {ω : ℂ} (hω : ω ≠ 0) (a b : ℝ) :
    ∫ t in a..b, Complex.exp (ω * (t : ℂ)) =
      Complex.exp (ω * (b : ℂ)) / ω - Complex.exp (ω * (a : ℂ)) / ω := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => Complex.exp (ω * (t : ℂ)) / ω) (Complex.exp (ω * (x : ℂ))) x :=
    fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => ω * (t : ℂ)) ω x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul ω
      simpa [mul_div_cancel_right₀ _ hω] using h1.cexp.div_const ω
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ => Complex.exp (ω * (t : ℂ))).intervalIntegrable a b)

private theorem integral_circleHaarMeasure_exp_int (k : ℤ) :
    ∫ x : ℝ, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) ∂circleHaarMeasure =
      if k = 0 then 1 else 0 := by
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  unfold circleHaarMeasure
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpi.le,
    ← intervalIntegral.integral_of_le hpi.le, Complex.real_smul]
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    have hpiC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
    push_cast at hpiC ⊢
    exact inv_mul_cancel₀ hpiC
  · simp only [hk, ↓reduceIte]
    have hc : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    change (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ x in (0 : ℝ)..(2 * Real.pi),
      Complex.exp ((Complex.I * (k : ℂ)) * (x : ℂ)) = 0
    rw [intervalIntegral_cexp_const_mul hc]
    push_cast
    rw [show Complex.exp ((Complex.I * (k : ℂ)) * (2 * (Real.pi : ℂ))) = 1 by
      rw [show (Complex.I * (k : ℂ)) * (2 * (Real.pi : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I)
        by ring, Complex.exp_int_mul_two_pi_mul_I]]
    simp

private theorem integrable_ellipticTorusMeasure_fourierMode (n : ℕ) (μ : Fin n → ℤ) :
    Integrable (fourierMode n μ) (ellipticTorusMeasure n) := by
  let hprobC : IsProbabilityMeasure circleHaarMeasure := isProbabilityMeasure_circleHaarMeasure
  let hprobT : IsProbabilityMeasure (ellipticTorusMeasure n) := ⟨ellipticTorusMeasure_univ n⟩
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun θ => ?_)
  · unfold fourierMode
    exact (by fun_prop : Continuous (fun θ : Fin n → ℝ =>
      ∏ j : Fin n, Complex.exp (Complex.I * (μ j : ℂ) * (θ j : ℂ)))).aestronglyMeasurable
  · unfold fourierMode
    rw [norm_prod]
    refine le_of_eq (Finset.prod_eq_one fun j _ => ?_)
    rw [show Complex.I * (μ j : ℂ) * (θ j : ℂ) = (((μ j : ℝ) * θ j : ℝ) : ℂ) * Complex.I by
      push_cast
      ring]
    exact Complex.norm_exp_ofReal_mul_I _

/-- Haar integral $\int_{\mathbb{T}^n} e^{i\langle\mu, \theta\rangle} d\theta = \delta_{\mu, 0}$. -/
theorem integral_ellipticTorusMeasure_fourierMode (n : ℕ) (μ : Fin n → ℤ) :
    ∫ θ, fourierMode n μ θ ∂(ellipticTorusMeasure n) = if μ = 0 then 1 else 0 := by
  let hprobC : IsProbabilityMeasure circleHaarMeasure := isProbabilityMeasure_circleHaarMeasure
  unfold ellipticTorusMeasure fourierMode
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun j (x : ℝ) => Complex.exp (Complex.I * (μ j : ℂ) * (x : ℂ)))]
  simp_rw [integral_circleHaarMeasure_exp_int]
  by_cases hμ : μ = 0
  · subst hμ
    simp
  · rw [ite_eq_right hμ]
    have hex : ∃ j : Fin n, μ j ≠ 0 := by
      by_contra hall
      exact hμ (funext (by simpa using hall))
    rcases hex with ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

/-- **Orthonormality of Torus Fourier Modes**. -/
theorem integral_fourierMode_mul_star (n : ℕ) (μ ν : Fin n → ℤ) :
    ∫ θ, fourierMode n μ θ * starRingEnd ℂ (fourierMode n ν θ) ∂(ellipticTorusMeasure n) =
      if μ = ν then 1 else 0 := by
  simp_rw [star_fourierMode, fourierMode_mul, integral_ellipticTorusMeasure_fourierMode]
  have hiff : μ + negWeight n ν = 0 ↔ μ = ν := by
    simp only [funext_iff, Pi.add_apply, negWeight, Pi.zero_apply]
    exact forall_congr' fun _ => add_neg_eq_zero
  by_cases h : μ = ν
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Full $S_n$-alternating sum $\sum_{\sigma \in S_n} \mathrm{sgn}(\sigma)
e^{i\langle \lambda\circ\sigma, \theta\rangle}$. -/
noncomputable def fullWeylAlternator (n : ℕ) (lam : Fin n → ℤ) (θ : Fin n → ℝ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * fourierMode n (lam ∘ σ) θ

/-- **Singular Weight Collapse**: if $\lambda$ is not regular, `fullWeylAlternator` is $0$. -/
theorem fullWeylAlternator_eq_zero_of_not_regular {n : ℕ}
    {lam : Fin n → ℤ} (hsing : ¬ IsRegularHarishChandraWeight n lam) (θ : Fin n → ℝ) :
    fullWeylAlternator n lam θ = 0 := by
  unfold IsRegularHarishChandraWeight Function.Injective at hsing
  push Not at hsing
  rcases hsing with ⟨i, j, hij_eq, hij_ne⟩
  have hfix : ∀ x : Fin n, lam (Equiv.swap i j x) = lam x := fun x => by
    by_cases hxi : x = i
    · simp [hxi, hij_eq]
    · by_cases hxj : x = j
      · simp [hxj, hij_eq]
      · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
  have hneg : fullWeylAlternator n lam θ = -fullWeylAlternator n lam θ := by
    unfold fullWeylAlternator
    rw [← Finset.sum_neg_distrib]
    refine (Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap i j)) _ _ fun σ => ?_).symm
    rw [Equiv.coe_mulLeft, show (lam ∘ (Equiv.swap i j * σ : Equiv.Perm (Fin n))) = lam ∘ σ
      from funext fun k => hfix (σ k)]
    simp only [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij_ne, Units.val_mul, Units.val_neg,
      Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one]
    ring
  exact (mul_eq_zero.mp (show (2 : ℂ) * fullWeylAlternator n lam θ = 0
    by linear_combination hneg)).resolve_left two_ne_zero

/-- Harish-Chandra numerator $N_{\lambda, w}(\theta)$ on the compact Cartan torus of $U(p, q)$. -/
noncomputable def harishChandraNumerator (p q : ℕ) (lam : Fin (p + q) → ℤ)
    (w : Equiv.Perm (Fin (p + q))) (θ : Fin (p + q) → ℝ) : ℂ :=
  harishChandraSign p q * (Equiv.Perm.sign w : ℂ) * ∑ κ ∈ compactWeylFinset p q,
    (Equiv.Perm.sign κ : ℂ) * fourierMode (p + q) (fun j => lam (w (κ j))) θ

/-- Dual symmetry of `harishChandraNumerator` under $\lambda \mapsto -\lambda$. -/
theorem harishChandraNumerator_negWeight (p q : ℕ) (lam : Fin (p + q) → ℤ)
    (w : Equiv.Perm (Fin (p + q))) (θ : Fin (p + q) → ℝ) :
    harishChandraNumerator p q (negWeight (p + q) lam) w θ =
      starRingEnd ℂ (harishChandraNumerator p q lam w θ) := by
  unfold harishChandraNumerator
  rw [map_mul, map_mul, star_harishChandraSign, map_sum]
  simp only [map_intCast, map_mul, star_fourierMode]
  rfl

/-- Group-inversion symmetry $\theta \mapsto -\theta$ on `harishChandraNumerator`. -/
theorem harishChandraNumerator_neg_theta (p q : ℕ) (lam : Fin (p + q) → ℤ)
    (w : Equiv.Perm (Fin (p + q))) (θ : Fin (p + q) → ℝ) :
    harishChandraNumerator p q lam w (-θ) =
      starRingEnd ℂ (harishChandraNumerator p q lam w θ) := by
  rw [← harishChandraNumerator_negWeight]
  unfold harishChandraNumerator
  exact congrArg _ (Finset.sum_congr rfl fun κ _ =>
    congrArg _ (fourierMode_neg_theta (p + q) (fun j => lam (w (κ j))) θ))

/-- **Stable Discrete-Series $L$-Packet Numerator Identity**. -/
theorem sum_pqShuffle_harishChandraNumerator (p q : ℕ) (lam : Fin (p + q) → ℤ)
    (θ : Fin (p + q) → ℝ) :
    (∑ w ∈ pqShuffleFinset p q, harishChandraNumerator p q lam w θ) =
      harishChandraSign p q * fullWeylAlternator (p + q) lam θ := by
  unfold harishChandraNumerator fullWeylAlternator
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun pair _ => pair.1 * pair.2) (fun _ _ => Finset.mem_univ _)
    (fun ⟨w₁, κ₁⟩ h₁ ⟨w₂, κ₂⟩ h₂ heq => by
      rw [Finset.mem_product, mem_pqShuffleFinset_iff, mem_compactWeylFinset_iff] at h₁ h₂
      rcases pqShuffle_mul_compactWeyl_inj h₁.1 h₂.1 h₁.2 h₂.2 heq with ⟨rfl, rfl⟩
      rfl)
    (fun σ _ => by
      rcases exists_pqShuffle_mul_compactWeyl p q σ with ⟨w, hw, κ, hκ, hmul⟩
      exact ⟨(w, κ), Finset.mem_product.mpr ⟨hw, hκ⟩, hmul⟩)
    (fun ⟨w, κ⟩ _ => by
      simp only [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, mul_assoc]
      rfl)

private theorem strictAnti_comp_perm_eq_iff {n : ℕ} {f g : Fin n → ℤ}
    (hf : StrictAnti f) (hg : StrictAnti g) (σ τ : Equiv.Perm (Fin n)) :
    (∀ j : Fin n, f (σ j) = g (τ j)) ↔ f = g ∧ σ = τ := by
  refine ⟨fun h => ?_, fun ⟨hf_eq, hσ_eq⟩ j => by rw [hf_eq, hσ_eq]⟩
  have hcomp : ∀ k : Fin n, f ((σ * τ⁻¹) k) = g k := fun k => by
    simpa [Equiv.Perm.mul_apply] using h (τ⁻¹ k)
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  have hmono : StrictMono (σ * τ⁻¹) := fun i j hij => hf.lt_iff_gt.mp (hcomp i ▸ hcomp j ▸ hg hij)
  have h1 : σ * τ⁻¹ = 1 := Equiv.ext (congrFun ((Finset.orderEmbOfFin_unique hcard
    (fun _ => Finset.mem_univ _) hmono).trans
    (Finset.orderEmbOfFin_unique hcard (fun _ => Finset.mem_univ _) strictMono_id).symm))
  exact ⟨funext fun k => by simpa [h1] using hcomp k, mul_inv_eq_one.mp h1⟩

private theorem int_units_sq_complex (u : ℤˣ) : (u : ℂ) * (u : ℂ) = 1 :=
  (Int.units_eq_one_or u).elim (fun h => by simp [h]) (fun h => by simp [h])

/-- **Schur-Fourier Orthogonality of Harish-Chandra Numerators Across Weights and Chambers**. -/
theorem integral_harishChandraNumerator_mul_star {p q : ℕ}
    {lam₁ lam₂ : Fin (p + q) → ℤ} {w₁ w₂ : Equiv.Perm (Fin (p + q))}
    (hdom₁ : IsStrictlyDominantWeight (p + q) lam₁)
    (hdom₂ : IsStrictlyDominantWeight (p + q) lam₂)
    (hw₁ : IsPQShuffle p q w₁) (hw₂ : IsPQShuffle p q w₂) :
    ((p.factorial * q.factorial : ℕ) : ℂ)⁻¹ *
      ∫ θ, harishChandraNumerator p q lam₁ w₁ θ *
        starRingEnd ℂ (harishChandraNumerator p q lam₂ w₂ θ) ∂(ellipticTorusMeasure (p + q)) =
      if lam₁ = lam₂ ∧ w₁ = w₂ then 1 else 0 := by
  let term (κ₁ κ₂ : Equiv.Perm (Fin (p + q))) (θ : Fin (p + q) → ℝ) : ℂ :=
    (((Equiv.Perm.sign w₁ : ℂ) * (Equiv.Perm.sign w₂ : ℂ)) *
      ((Equiv.Perm.sign κ₁ : ℂ) * (Equiv.Perm.sign κ₂ : ℂ))) *
      (fourierMode (p + q) (fun j => lam₁ (w₁ (κ₁ j))) θ *
        starRingEnd ℂ (fourierMode (p + q) (fun j => lam₂ (w₂ (κ₂ j))) θ))
  have hexpand : ∀ θ, harishChandraNumerator p q lam₁ w₁ θ *
      starRingEnd ℂ (harishChandraNumerator p q lam₂ w₂ θ) =
      ∑ κ₁ ∈ compactWeylFinset p q, ∑ κ₂ ∈ compactWeylFinset p q, term κ₁ κ₂ θ := fun θ => by
    unfold harishChandraNumerator term
    rw [map_mul, map_mul, star_harishChandraSign, map_sum]
    simp only [map_intCast, map_mul]
    rw [show ∀ a b c d e : ℂ, (a * b * c) * (a * d * e) = (a * a) * (b * d) * (c * e)
      from fun _ _ _ _ _ => by ring, harishChandraSign_mul_self, one_mul, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun κ₂ _ => by ring
  simp_rw [hexpand]
  have hint : ∀ κ₁ κ₂, Integrable (term κ₁ κ₂) (ellipticTorusMeasure (p + q)) := fun _ _ => by
    unfold term
    simp_rw [star_fourierMode, fourierMode_mul]
    exact (integrable_ellipticTorusMeasure_fourierMode _ _).const_mul _
  rw [integral_finsetSum _ fun κ₁ _ => integrable_finsetSum _ fun κ₂ _ => hint κ₁ κ₂]
  have hrow : ∀ κ₁ ∈ compactWeylFinset p q,
      ∫ θ, (∑ κ₂ ∈ compactWeylFinset p q, term κ₁ κ₂ θ) ∂(ellipticTorusMeasure (p + q)) =
        if lam₁ = lam₂ ∧ w₁ = w₂ then 1 else 0 := fun κ₁ hκ₁ => by
    have hκ₁' := (mem_compactWeylFinset_iff p q κ₁).mp hκ₁
    rw [integral_finsetSum _ fun κ₂ _ => hint κ₁ κ₂]
    have hcell : ∀ κ₂ ∈ compactWeylFinset p q,
        ∫ θ, term κ₁ κ₂ θ ∂(ellipticTorusMeasure (p + q)) =
          if lam₁ = lam₂ ∧ w₁ = w₂ ∧ κ₁ = κ₂ then 1 else 0 := fun κ₂ hκ₂ => by
      have hκ₂' := (mem_compactWeylFinset_iff p q κ₂).mp hκ₂
      unfold term
      rw [integral_const_mul, integral_fourierMode_mul_star]
      have hmode_iff : (fun j => lam₁ (w₁ (κ₁ j))) = (fun j => lam₂ (w₂ (κ₂ j))) ↔
          lam₁ = lam₂ ∧ w₁ = w₂ ∧ κ₁ = κ₂ := by
        rw [funext_iff]
        change (∀ j, lam₁ ((w₁ * κ₁) j) = lam₂ ((w₂ * κ₂) j)) ↔ _
        rw [strictAnti_comp_perm_eq_iff hdom₁ hdom₂ (w₁ * κ₁) (w₂ * κ₂)]
        exact and_congr_right fun _ => ⟨pqShuffle_mul_compactWeyl_inj hw₁ hw₂ hκ₁' hκ₂',
          fun ⟨hw, hκ⟩ => by rw [hw, hκ]⟩
      by_cases hc : lam₁ = lam₂ ∧ w₁ = w₂ ∧ κ₁ = κ₂
      · rw [ite_eq_left (hmode_iff.mpr hc), ite_eq_left hc, mul_one, hc.2.1, hc.2.2,
          int_units_sq_complex, int_units_sq_complex, mul_one]
      · rw [ite_eq_right (mt hmode_iff.mp hc), ite_eq_right hc, mul_zero]
    rw [Finset.sum_congr rfl hcell]
    by_cases hmatch : lam₁ = lam₂ ∧ w₁ = w₂
    · simp only [hmatch.1, hmatch.2, true_and, ↓reduceIte]
      rw [Finset.sum_ite_eq (compactWeylFinset p q) κ₁ (fun _ => (1 : ℂ)), ite_eq_left hκ₁]
    · rw [Finset.sum_eq_zero (fun _ _ => ite_eq_right fun ⟨hl, hw, _⟩ => hmatch ⟨hl, hw⟩),
        ite_eq_right hmatch]
  rw [Finset.sum_congr rfl hrow]
  by_cases hmatch : lam₁ = lam₂ ∧ w₁ = w₂
  · rw [ite_eq_left hmatch]
    simp only [Finset.sum_const, card_compactWeylFinset, nsmul_eq_mul, mul_one]
    have hne : ((p.factorial * q.factorial : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero p) (Nat.factorial_ne_zero q)
    exact inv_mul_cancel₀ hne
  · simp [ite_eq_right hmatch]

/-- **Normalization of the Weyl Weight on $\mathbb{T}^n$**:
$(n!)^{-1} \int_{\mathbb{T}^n} |\Delta(\theta)|^2 d\theta = 1$. -/
theorem normalized_integral_weylWeight (n : ℕ) :
    (n.factorial : ℝ)⁻¹ * ∫ θ, weylWeight n θ ∂(ellipticTorusMeasure n) = 1 := by
  let ρ : Fin (n + 0) → ℤ := fun i => -(i : ℤ)
  have hdom : IsStrictlyDominantWeight (n + 0) ρ := fun _ _ hij => neg_lt_neg (Nat.cast_lt.mpr hij)
  have horth := integral_harishChandraNumerator_mul_star hdom hdom (isPQShuffle_one n 0)
    (isPQShuffle_one n 0)
  rw [ite_eq_left ⟨rfl, rfl⟩] at horth
  have hpoint : ∀ θ : Fin (n + 0) → ℝ,
      harishChandraNumerator n 0 ρ 1 θ * starRingEnd ℂ (harishChandraNumerator n 0 ρ 1 θ) =
        (weylWeight (n + 0) θ : ℂ) := fun θ => by
    have huniv : compactWeylFinset n 0 = Finset.univ := by
      ext κ
      simp only [mem_compactWeylFinset_iff, Finset.mem_univ, iff_true]
      exact fun j => ⟨fun _ => j.isLt, fun _ => (κ j).isLt⟩
    have hvand : harishChandraNumerator n 0 ρ 1 θ =
        ((Matrix.vandermonde (torusPoint (n + 0) (-θ))).transpose).det := by
      unfold harishChandraNumerator
      rw [huniv, Matrix.det_apply, show harishChandraSign n 0 = 1 by simp [harishChandraSign],
        Equiv.Perm.sign_one, Units.val_one, Int.cast_one, mul_one, one_mul]
      refine Finset.sum_congr rfl fun κ _ => ?_
      simp only [Units.smul_def, zsmul_eq_mul, Equiv.Perm.one_apply, Matrix.transpose_apply,
        Matrix.vandermonde_apply]
      congr 1
      unfold fourierMode torusPoint
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Complex.exp_nat_mul]
      congr 1
      simp only [ρ, Pi.neg_apply, Complex.ofReal_neg, Int.cast_neg, Int.cast_natCast]
      ring
    have hnorm : ‖((Matrix.vandermonde (torusPoint (n + 0) (-θ))).transpose).det‖ ^ 2 =
        weylWeight (n + 0) θ := by
      rw [Matrix.det_transpose, Matrix.det_vandermonde]
      unfold weylWeight weylDenominator
      have h1 : ∀ f : Fin (n + 0) → Fin (n + 0) → ℂ,
          ‖∏ i : Fin (n + 0), ∏ j ∈ Finset.Ioi i, f i j‖ ^ 2 =
            ∏ i : Fin (n + 0), ∏ j ∈ Finset.Ioi i, ‖f i j‖ ^ 2 := fun f => by
        rw [norm_prod, ← Finset.prod_pow]
        exact Finset.prod_congr rfl fun i _ => by rw [norm_prod, ← Finset.prod_pow]
      rw [h1, h1]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      rw [← star_torusPoint, ← star_torusPoint, ← map_sub, Complex.norm_conj, norm_sub_rev]
    rw [hvand, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact_mod_cast hnorm
  simp_rw [hpoint, Nat.factorial_zero, mul_one] at horth
  have hint_real : ∫ θ : Fin (n + 0) → ℝ, (weylWeight (n + 0) θ : ℂ) ∂(ellipticTorusMeasure n) =
      ((∫ θ : Fin n → ℝ, weylWeight n θ ∂(ellipticTorusMeasure n) : ℝ) : ℂ) := integral_ofReal
  change ((n.factorial : ℂ)⁻¹ *
    ∫ θ : Fin (n + 0) → ℝ, (weylWeight (n + 0) θ : ℂ) ∂(ellipticTorusMeasure n)) = 1 at horth
  rw [hint_real, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul] at horth
  exact Complex.ofReal_eq_one.mp horth

/-- Formal Harish-Chandra character quotient $\Theta_{\lambda, w}(\theta) =
N_{\lambda, w}(\theta) / \Delta(\theta)$ on the torus. -/
noncomputable def discreteSeriesCharacter (p q : ℕ) (π : DiscreteSeriesParameter p q)
    (θ : Fin (p + q) → ℝ) : ℂ :=
  harishChandraNumerator p q π.harishChandraWeight π.chamberShuffle θ / weylDenominator (p + q) θ

/-- Contragredient discrete-series character $\Theta_{\pi_{\lambda, w}^\vee}(\theta) =
\Theta_{\pi_{\lambda, w}}(-\theta)$. -/
noncomputable def dualDiscreteSeriesCharacter (p q : ℕ) (π : DiscreteSeriesParameter p q)
    (θ : Fin (p + q) → ℝ) : ℂ := discreteSeriesCharacter p q π (-θ)

/-- Division-free form $\Theta_\pi(\theta) \Delta(\theta) = N_\pi(\theta)$ on regular $\theta$. -/
theorem discreteSeriesCharacter_mul_weylDenominator {p q : ℕ} (π : DiscreteSeriesParameter p q)
    {θ : Fin (p + q) → ℝ} (hreg : IsRegularElliptic (p + q) θ) :
    discreteSeriesCharacter p q π θ * weylDenominator (p + q) θ =
      harishChandraNumerator p q π.harishChandraWeight π.chamberShuffle θ :=
  div_mul_cancel₀ _ hreg

/-- Unitary contragredient identity $\Theta_{\pi^\vee}(\theta) = \overline{\Theta_\pi(\theta)} =
N_{-\lambda, w}(\theta) / \overline{\Delta(\theta)}$ on regular elliptic $\theta$. -/
theorem dualDiscreteSeriesCharacter_eq_star {p q : ℕ} (π : DiscreteSeriesParameter p q)
    {θ : Fin (p + q) → ℝ} (hreg : IsRegularElliptic (p + q) θ) :
    dualDiscreteSeriesCharacter p q π θ = starRingEnd ℂ (discreteSeriesCharacter p q π θ) ∧
      dualDiscreteSeriesCharacter p q π θ =
        harishChandraNumerator p q (negatedDiscreteParameter p q π).harishChandraWeight
          (negatedDiscreteParameter p q π).chamberShuffle θ /
          starRingEnd ℂ (weylDenominator (p + q) θ) := by
  have hreg_neg : IsRegularElliptic (p + q) (-θ) := (isRegularElliptic_neg_iff (p + q) θ).mpr hreg
  refine ⟨?_, ?_⟩
  · unfold dualDiscreteSeriesCharacter
    refine mul_right_cancel₀ hreg_neg ?_
    rw [discreteSeriesCharacter_mul_weylDenominator π hreg_neg, harishChandraNumerator_neg_theta,
      weylDenominator_neg, ← map_mul, discreteSeriesCharacter_mul_weylDenominator π hreg]
  · unfold dualDiscreteSeriesCharacter discreteSeriesCharacter negatedDiscreteParameter
    rw [harishChandraNumerator_negWeight, harishChandraNumerator_neg_theta, weylDenominator_neg]

/-! ### 3. Hermitian non-isotropy on regular elliptic elements and 1D integral profiles -/
/-- Signature-$(p, q)$ Hermitian quadratic form $\sum_{j < p} |v_j|^2 - \sum_{j \ge p} |v_j|^2$. -/
noncomputable def hermitianSignatureQuad (p q : ℕ) (v : Fin (p + q) → ℂ) : ℝ :=
  ∑ j : Fin (p + q), (if (j : ℕ) < p then (1 : ℝ) else -1) * ‖v j‖ ^ 2

/-- Diagonal action $(t(\theta) \cdot v)_j = e^{i\theta_j} v_j$ of $T$ on $\mathbb{C}^{p + q}$. -/
noncomputable def torusAction (n : ℕ) (θ : Fin n → ℝ) (v : Fin n → ℂ) (j : Fin n) : ℂ :=
  torusPoint n θ j * v j

/-- `torusAction` preserves `hermitianSignatureQuad p q`. -/
@[scoped simp] theorem hermitianSignatureQuad_torusAction (p q : ℕ) (θ : Fin (p + q) → ℝ)
    (v : Fin (p + q) → ℂ) :
    hermitianSignatureQuad p q (torusAction (p + q) θ v) = hermitianSignatureQuad p q v := by
  unfold hermitianSignatureQuad torusAction
  exact Finset.sum_congr rfl fun j _ => by rw [norm_mul, norm_torusPoint, one_mul]

/-- $v \in \mathbb{C}^{p + q}$ is an *isotropic eigenvector* for $t(\theta)$ if $v \ne 0$,
$\langle v, v \rangle_{p, q} = 0$, and $t(\theta) v = \alpha v$. -/
def IsIsotropicEigenvector (p q : ℕ) (θ : Fin (p + q) → ℝ) (v : Fin (p + q) → ℂ) : Prop :=
  v ≠ 0 ∧ hermitianSignatureQuad p q v = 0 ∧ ∃ α : ℂ, torusAction (p + q) θ v = α • v

/-- **Harish-Chandra Elliptic-Parabolic Disjointness**: no regular elliptic element $t(\theta)$ of
$U(p, q)$ admits an isotropic eigenvector. -/
theorem not_isIsotropicEigenvector_of_isRegularElliptic {p q : ℕ} {θ : Fin (p + q) → ℝ}
    (hreg : IsRegularElliptic (p + q) θ) (v : Fin (p + q) → ℂ) :
    ¬ IsIsotropicEigenvector p q θ v := by
  rintro ⟨hv_ne, hquad, α, heig⟩
  have hex : ∃ j₀ : Fin (p + q), v j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv_ne (funext hall)
  rcases hex with ⟨j₀, hvj₀⟩
  have hinj := (isRegularElliptic_iff_injective_torusPoint (p + q) θ).mp hreg
  have hα : torusPoint (p + q) θ j₀ = α :=
    mul_right_cancel₀ hvj₀ (by simpa [torusAction] using congrFun heig j₀)
  have hsupp : ∀ j : Fin (p + q), j ≠ j₀ → v j = 0 := fun j hj => by
    have hjeq := congrFun heig j
    simp only [torusAction, Pi.smul_apply, smul_eq_mul, ← hα] at hjeq
    exact (mul_eq_zero.mp (show (torusPoint (p + q) θ j - torusPoint (p + q) θ j₀) * v j = 0
      by linear_combination hjeq)).resolve_left (sub_ne_zero.mpr fun h => hj (hinj h))
  unfold hermitianSignatureQuad at hquad
  rw [Finset.sum_eq_single j₀ (fun j _ hj => by rw [hsupp j hj, norm_zero, sq, mul_zero, mul_zero])
    (fun h => False.elim (h (Finset.mem_univ j₀)))] at hquad
  have hnorm_pos : 0 < ‖v j₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hvj₀)
  by_cases hlt : (j₀ : ℕ) < p
  · rw [ite_eq_left hlt, one_mul] at hquad
    linarith
  · rw [ite_eq_right hlt] at hquad
    linarith

private theorem hasDerivAt_pi_div_scale (R x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.pi * t / R) (Real.pi / R) x := by
  rw [show (fun t : ℝ => Real.pi * t / R) = fun t : ℝ => t * (Real.pi / R) from funext fun _ =>
    by ring]
  simpa using (hasDerivAt_id x).mul_const (Real.pi / R)

/-- Normalized 1D raised-cosine window function supported on $(-R, R]$. -/
noncomputable def hannWindow (R : ℝ) (x : ℝ) : ℝ :=
  Set.indicator (Set.Ioc (-R) R) (fun t => (1 + Real.cos (Real.pi * t / R)) / (2 * R)) x

/-- Lebesgue integrability of `hannWindow R` on $\mathbb{R}$ for every $R > 0$. -/
theorem integrable_hannWindow {R : ℝ} (hR : 0 < R) : Integrable (hannWindow R) := by
  have h2R : (2 * R : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hR.ne'
  have hcont : Continuous (fun t : ℝ => (1 + Real.cos (Real.pi * t / R)) / (2 * R)) :=
    (continuous_const.add (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).div continuous_const fun _ => hR.ne'))).div
        continuous_const fun _ => h2R
  exact (hcont.intervalIntegrable (μ := volume) (-R) R).1.integrable_indicator measurableSet_Ioc

/-- Unit mass $\int_{\mathbb{R}} W_R(x) \, dx = 1$ of `hannWindow R` for every $R > 0$. -/
theorem integral_hannWindow {R : ℝ} (hR : 0 < R) : ∫ x : ℝ, hannWindow R x = 1 := by
  unfold hannWindow
  rw [MeasureTheory.integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  let F : ℝ → ℝ := fun t => t / (2 * R) + Real.sin (Real.pi * t / R) / (2 * Real.pi)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hR0 : R ≠ 0 := hR.ne'
  have hderiv : ∀ x ∈ Set.uIcc (-R) R,
      HasDerivAt F ((1 + Real.cos (Real.pi * x / R)) / (2 * R)) x := fun x _ => by
    have hd1 : HasDerivAt (fun t : ℝ => t / (2 * R)) (1 / (2 * R)) x := by
      simpa using (hasDerivAt_id x).div_const (2 * R)
    refine (hd1.add (((hasDerivAt_pi_div_scale R x).sin).div_const (2 * Real.pi))).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous (fun t : ℝ =>
      (1 + Real.cos (Real.pi * t / R)) / (2 * R))).intervalIntegrable _ _)]
  dsimp [F]
  rw [show Real.pi * R / R = Real.pi by field_simp, show Real.pi * -R / R = -Real.pi by field_simp,
    Real.sin_pi, Real.sin_neg, Real.sin_pi]
  field_simp
  ring

/-- Odd 1D derivative profile $D_R(u) = W_R'(u)$ supported on $(-R, R]$. -/
noncomputable def horosphericalWave (R : ℝ) (u : ℝ) : ℝ :=
  Set.indicator (Set.Ioc (-R) R)
    (fun t => -(Real.pi / (2 * R ^ 2)) * Real.sin (Real.pi * t / R)) u

/-- Lebesgue integrability of `horosphericalWave R` on $\mathbb{R}$ for every $R > 0$. -/
theorem integrable_horosphericalWave {R : ℝ} (hR : 0 < R) : Integrable (horosphericalWave R) := by
  have h2R2 : (2 * R ^ 2 : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hR.ne')
  have hcont : Continuous (fun t : ℝ => -(Real.pi / (2 * R ^ 2)) * Real.sin (Real.pi * t / R)) :=
    ((continuous_const.div continuous_const fun _ => h2R2).neg).mul
      (Real.continuous_sin.comp
        ((continuous_const.mul continuous_id).div continuous_const fun _ => hR.ne'))
  exact (hcont.intervalIntegrable (μ := volume) (-R) R).1.integrable_indicator measurableSet_Ioc

/-- Vanishing horospherical constant term $\int_{\mathbb{R}} D_R(u) \, du = 0$ for $R > 0$. -/
theorem integral_horosphericalWave {R : ℝ} (hR : 0 < R) : ∫ u : ℝ, horosphericalWave R u = 0 := by
  unfold horosphericalWave
  rw [MeasureTheory.integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  let G : ℝ → ℝ := fun t => Real.cos (Real.pi * t / R) / (2 * R)
  have hR0 : R ≠ 0 := hR.ne'
  have hderiv : ∀ x ∈ Set.uIcc (-R) R,
      HasDerivAt G (-(Real.pi / (2 * R ^ 2)) * Real.sin (Real.pi * x / R)) x := fun x _ => by
    refine (((hasDerivAt_pi_div_scale R x).cos).div_const (2 * R)).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous (fun t : ℝ =>
      -(Real.pi / (2 * R ^ 2)) * Real.sin (Real.pi * t / R))).intervalIntegrable _ _)]
  dsimp [G]
  rw [show Real.pi * R / R = Real.pi by field_simp, show Real.pi * -R / R = -Real.pi by field_simp,
    Real.cos_neg]
  ring

/-- Non-degeneracy $D_R(R / 2) = -\pi / (2 R^2) \ne 0$ of `horosphericalWave R` for $R > 0$. -/
theorem horosphericalWave_half_ne_zero {R : ℝ} (hR : 0 < R) : horosphericalWave R (R / 2) ≠ 0 := by
  unfold horosphericalWave
  rw [Set.indicator_of_mem (⟨by linarith, by linarith⟩ : R / 2 ∈ Set.Ioc (-R) R)]
  have hR0 : R ≠ 0 := hR.ne'
  rw [show Real.pi * (R / 2) / R = Real.pi / 2 by field_simp, Real.sin_pi_div_two, mul_one,
    neg_ne_zero]
  exact div_ne_zero Real.pi_pos.ne' (mul_ne_zero two_ne_zero (pow_ne_zero 2 hR0))

/-- 1D oscillatory integral filter $\frac{1}{2} \int_{-1}^{1} e^{i \pi (s - c_0) t} dt$. -/
noncomputable def paleyWienerCasimirFilter (c₀ : ℤ) (s : ℝ) : ℂ :=
  (2 : ℂ)⁻¹ * ∫ t in (-1 : ℝ)..(1 : ℝ),
    Complex.exp (Complex.I * (Real.pi : ℂ) * ((s - (c₀ : ℝ) : ℝ) : ℂ) * (t : ℂ))

/-- Normalization `paleyWienerCasimirFilter c₀ c₀ = 1` at the target Casimir eigenvalue. -/
@[scoped simp] theorem paleyWienerCasimirFilter_self (c₀ : ℤ) :
    paleyWienerCasimirFilter c₀ (c₀ : ℝ) = 1 := by
  unfold paleyWienerCasimirFilter
  simp only [sub_self, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    intervalIntegral.integral_const, sub_neg_eq_add, Complex.real_smul, mul_one]
  norm_num

/-- Exact vanishing `paleyWienerCasimirFilter c₀ c = 0` at distinct integral Casimir $c \ne c_0$. -/
theorem paleyWienerCasimirFilter_int_eq_zero_of_ne {c₀ c : ℤ} (hne : c ≠ c₀) :
    paleyWienerCasimirFilter c₀ (c : ℝ) = 0 := by
  unfold paleyWienerCasimirFilter
  let m : ℤ := c - c₀
  let ω : ℂ := Complex.I * (Real.pi : ℂ) * (m : ℂ)
  have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hne))
  have hrew : (fun t : ℝ =>
      Complex.exp (Complex.I * (Real.pi : ℂ) * (((c : ℝ) - (c₀ : ℝ) : ℝ) : ℂ) * (t : ℂ))) =
      fun t : ℝ => Complex.exp (ω * (t : ℂ)) := funext fun t => by
    dsimp [ω, m]
    push_cast
    ring
  rw [hrew, intervalIntegral_cexp_const_mul hω, show Complex.exp (ω * ((1 : ℝ) : ℂ)) =
    Complex.exp (ω * ((-1 : ℝ) : ℂ)) from Complex.exp_eq_exp_iff_exists_int.mpr ⟨m, by
      dsimp [ω]
      push_cast
      ring⟩, sub_self, mul_zero]

/-! ### 4. Explicit rank-2 and rank-3 realizations and hypothesis sharpness -/
/-- Strictly dominant Harish-Chandra weight $(2, -1)$ for split $U(1, 1)$. -/
def splitDominantWeight11 : Fin (1 + 1) → ℤ := ![2, -1]

/-- Strictly dominant Harish-Chandra weight $(3, 1, -2)$ for quasi-split $U(2, 1)$. -/
def quasiSplitDominantWeight21 : Fin (2 + 1) → ℤ := ![3, 1, -2]

/-- Non-identity $(1, 1)$-shuffle transposition $\mathrm{swap}(0, 1) \in W(1, 1)$. -/
def nonTrivialShuffle11 : Equiv.Perm (Fin (1 + 1)) := Equiv.swap 0 1

/-- Non-identity $(2, 1)$-shuffle transposition $\mathrm{swap}(1, 2) \in W(2, 1)$. -/
def nonTrivialShuffle21 : Equiv.Perm (Fin (2 + 1)) := Equiv.swap 1 2

/-- Non-identity compact Weyl permutation $\mathrm{swap}(0, 1) \in W_K(2, 1)$. -/
def compactSwap21 : Equiv.Perm (Fin (2 + 1)) := Equiv.swap 0 1

/-- Non-identity compact Weyl permutation $\mathrm{swap}(0, 1) \in W_K(2, 2)$. -/
def compactSwap22 : Equiv.Perm (Fin (2 + 2)) := Equiv.swap 0 1

/-- Explicit `DiscreteSeriesParameter` on split $U(1, 1)$ ($n = 2$). -/
def splitDiscreteParam11 : DiscreteSeriesParameter 1 1 :=
  ⟨splitDominantWeight11, nonTrivialShuffle11⟩

/-- Explicit `DiscreteSeriesParameter` on quasi-split $U(2, 1)$ ($n = 3$). -/
def quasiSplitDiscreteParam21 : DiscreteSeriesParameter 2 1 :=
  ⟨quasiSplitDominantWeight21, nonTrivialShuffle21⟩

/-- Regular elliptic Cartan angles $(\pi/2, \pi)$ for $U(1, 1)$ ($n = 2$). -/
noncomputable def regularEllipticAngles11 : Fin (1 + 1) → ℝ := ![Real.pi / 2, Real.pi]

/-- Regular elliptic Cartan angles $(-\pi/2, \pi/2, \pi)$ for $U(2, 1)$ ($n = 3$). -/
noncomputable def regularEllipticAngles21 : Fin (2 + 1) → ℝ := ![-Real.pi / 2, Real.pi / 2, Real.pi]

/-- Singular elliptic Cartan angles $(\pi, \pi)$ for $U(1, 1)$ ($n = 2$). -/
noncomputable def singularEllipticAngles11 : Fin (1 + 1) → ℝ := ![Real.pi, Real.pi]

/-- Singular elliptic Cartan angles $(0, \pi, \pi)$ for $U(2, 1)$ ($n = 3$). -/
noncomputable def singularEllipticAngles21 : Fin (2 + 1) → ℝ := ![0, Real.pi, Real.pi]

/-- Non-zero isotropic vector $(1, 1) \in \mathbb{C}^{1 + 1}$ for signature $(1, 1)$. -/
def isotropicDiagVector11 : Fin (1 + 1) → ℂ := ![1, 1]

/-- Non-zero isotropic vector $(0, 1, 1) \in \mathbb{C}^{2 + 1}$ for signature $(2, 1)$. -/
def isotropicDiagVector21 : Fin (2 + 1) → ℂ := ![0, 1, 1]

/-- Rank-2 and rank-3 realizations and sharpness for `IsStrictlyDominantWeight` and regularity. -/
theorem ground_weights_and_sharpness :
    IsStrictlyDominantWeight 2 splitDominantWeight11 ∧
      IsRegularHarishChandraWeight 2 splitDominantWeight11 ∧
      IsStrictlyDominantWeight 3 quasiSplitDominantWeight21 ∧
      ¬ IsRegularHarishChandraWeight 2 ![2, 2] ∧ ¬ IsStrictlyDominantWeight 2 ![-1, 2] ∧
      fullWeylAlternator 2 ![2, 2] regularEllipticAngles11 = 0 := by
  have hdom11 : IsStrictlyDominantWeight 2 splitDominantWeight11 := by
    unfold IsStrictlyDominantWeight StrictAnti splitDominantWeight11
    decide
  have hdom21 : IsStrictlyDominantWeight 3 quasiSplitDominantWeight21 := by
    unfold IsStrictlyDominantWeight StrictAnti quasiSplitDominantWeight21
    decide
  have hnsing : ¬ IsRegularHarishChandraWeight 2 ![2, 2] := fun hinj => Fin.zero_ne_one (hinj rfl)
  exact ⟨hdom11, hdom11.isRegularWeight, hdom21, hnsing,
    by unfold IsStrictlyDominantWeight StrictAnti
       decide, fullWeylAlternator_eq_zero_of_not_regular hnsing _⟩

/-- Realizations and sharpness for `IsCompactWeylPerm`, `IsPQShuffle`, and admissibility. -/
theorem ground_chambers_and_params_sharpness :
    IsCompactWeylPerm 2 1 compactSwap21 ∧ ¬ IsCompactWeylPerm 1 1 nonTrivialShuffle11 ∧
      IsPQShuffle 1 1 nonTrivialShuffle11 ∧ ¬ IsPQShuffle 2 1 compactSwap21 ∧
      IsAdmissibleDiscreteParameter 1 1 splitDiscreteParam11 ∧
      ¬ IsAdmissibleDiscreteParameter 1 1 ⟨![2, 2], nonTrivialShuffle11⟩ := by
  have hsh11 : IsPQShuffle 1 1 nonTrivialShuffle11 := by
    unfold IsPQShuffle nonTrivialShuffle11
    decide
  refine ⟨by unfold IsCompactWeylPerm compactSwap21
             decide,
    by unfold IsCompactWeylPerm nonTrivialShuffle11
       decide, hsh11,
    by unfold IsPQShuffle compactSwap21
       decide, ⟨by decide, ground_weights_and_sharpness.1,
    hsh11⟩, fun ⟨_, hdom, _⟩ => ground_weights_and_sharpness.2.2.2.1 hdom.isRegularWeight⟩

/-- Rank-3 $U(2, 1)$ admissibility and packet sizes $\binom{2}{1} = 2$, $\binom{3}{2} = 3$. -/
theorem ground_rank_three_param_and_packets :
    IsAdmissibleDiscreteParameter 2 1 quasiSplitDiscreteParam21 ∧
      (discreteSeriesPacket 1 1 splitDominantWeight11).card = 2 ∧
      (discreteSeriesPacket 2 1 quasiSplitDominantWeight21).card = 3 ∧
      realSplitRank 1 1 = 1 ∧ realSplitRank 2 1 = 1 :=
  ⟨⟨by decide, ground_weights_and_sharpness.2.2.1,
    by unfold IsPQShuffle quasiSplitDiscreteParam21 nonTrivialShuffle21
       decide⟩,
    (card_discreteSeriesPacket 1 1 splitDominantWeight11).trans rfl,
    (card_discreteSeriesPacket 2 1 quasiSplitDominantWeight21).trans rfl, rfl, rfl⟩

/-- Realizations and sharpness for `IsRegularElliptic`, `IsIsotropicEigenvector`, and Weyl mass. -/
theorem ground_elliptic_and_isotropy_sharpness :
    IsRegularElliptic 2 regularEllipticAngles11 ∧ IsRegularElliptic 3 regularEllipticAngles21 ∧
      ¬ IsRegularElliptic 2 singularEllipticAngles11 ∧
      IsIsotropicEigenvector 1 1 singularEllipticAngles11 isotropicDiagVector11 ∧
      ¬ IsIsotropicEigenvector 1 1 regularEllipticAngles11 isotropicDiagVector11 ∧
      ((2 : ℕ).factorial : ℝ)⁻¹ * ∫ θ, weylWeight 2 θ ∂(ellipticTorusMeasure 2) = 1 := by
  have hhalf : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I by
      simp [mul_comm], Complex.exp_pi_div_two_mul_I]
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by rw [mul_comm, Complex.exp_pi_mul_I]
  have hmhalf : Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) = -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) by
      simp [neg_div], Complex.exp_neg, hhalf, Complex.inv_I]
  have hreg2 : IsRegularElliptic 2 regularEllipticAngles11 := by
    rw [isRegularElliptic_iff_injective_torusPoint, show torusPoint 2 regularEllipticAngles11 =
      ![Complex.I, -1] from funext fun j => Fin.cases hhalf
        (fun j => Fin.cases hpi (fun j => Fin.elim0 j) j) j]
    intro i j
    fin_cases i
    all_goals fin_cases j
    all_goals norm_num [Complex.ext_iff]
  have hreg3 : IsRegularElliptic 3 regularEllipticAngles21 := by
    rw [isRegularElliptic_iff_injective_torusPoint, show torusPoint 3 regularEllipticAngles21 =
      ![-Complex.I, Complex.I, -1] from funext fun j => Fin.cases hmhalf
        (fun j => Fin.cases hhalf (fun j => Fin.cases hpi (fun j => Fin.elim0 j) j) j) j]
    intro i j
    fin_cases i
    all_goals fin_cases j
    all_goals norm_num [Complex.ext_iff]
  have hnsing2 : ¬ IsRegularElliptic 2 singularEllipticAngles11 := fun h =>
    Fin.zero_ne_one (((isRegularElliptic_iff_injective_torusPoint 2 _).mp h) rfl)
  have hiso : IsIsotropicEigenvector 1 1 singularEllipticAngles11 isotropicDiagVector11 := by
    refine ⟨fun h => one_ne_zero (congrFun h 0), ?_, -1, funext fun j => ?_⟩
    · unfold hermitianSignatureQuad isotropicDiagVector11
      rw [Fin.sum_univ_two]
      norm_num
    · have htp : torusPoint 2 singularEllipticAngles11 j = -1 :=
        Fin.cases hpi (fun j => Fin.cases hpi (fun j => Fin.elim0 j) j) j
      unfold torusAction
      simp [htp]
  exact ⟨hreg2, hreg3, hnsing2, hiso,
    not_isIsotropicEigenvector_of_isRegularElliptic hreg2 isotropicDiagVector11,
    normalized_integral_weylWeight 2⟩

/-- Higher-rank ($n = 3, 4$) realizations for regularity, compact Weyl permutations, shuffles,
and singular isotropic eigenvectors. -/
theorem ground_higher_rank_predicates :
    IsRegularHarishChandraWeight 3 quasiSplitDominantWeight21 ∧
      IsCompactWeylPerm 2 2 compactSwap22 ∧ IsPQShuffle 2 1 nonTrivialShuffle21 ∧
      IsIsotropicEigenvector 2 1 singularEllipticAngles21 isotropicDiagVector21 := by
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by rw [mul_comm, Complex.exp_pi_mul_I]
  refine ⟨ground_weights_and_sharpness.2.2.1.isRegularWeight,
    by unfold IsCompactWeylPerm compactSwap22
       decide,
    ground_rank_three_param_and_packets.1.2.2,
    ⟨fun h => one_ne_zero (congrFun h 1), ?_, -1, funext fun j => ?_⟩⟩
  · unfold hermitianSignatureQuad isotropicDiagVector21
    rw [Fin.sum_univ_three]
    norm_num
  · unfold torusAction torusPoint singularEllipticAngles21 isotropicDiagVector21
    fin_cases j
    · simp
    · simp [hpi]
    · simp [hpi]

/-- Strict dominance of `splitDominantWeight11` on $\mathrm{Fin}\,2$. -/
theorem isStrictlyDominantWeight_split11 : IsStrictlyDominantWeight 2 splitDominantWeight11 :=
  ground_weights_and_sharpness.1

/-- Admissibility of `splitDiscreteParam11` on $U(1, 1)$. -/
theorem isAdmissibleDiscrete_split11 : IsAdmissibleDiscreteParameter 1 1 splitDiscreteParam11 :=
  ground_chambers_and_params_sharpness.2.2.2.2.1

/-- Isotropic eigenvector property of `isotropicDiagVector11` at `singularEllipticAngles11`. -/
theorem isIsotropicEigenvector_singular11 :
    IsIsotropicEigenvector 1 1 singularEllipticAngles11 isotropicDiagVector11 :=
  ground_elliptic_and_isotropy_sharpness.2.2.2.1

end RealReductive.DiscretePseudocoefficientTrace
