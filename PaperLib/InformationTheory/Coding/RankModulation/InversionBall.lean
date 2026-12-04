module

public import PaperLib.InformationTheory.Coding.RankModulation.CodeBounds
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries

import TauCeti.GroupTheory.Perm.Poincare

/-!
# Kendall Balls, Sphere-Packing Bounds, and Mahonian Inversion Enumerators

This module develops Kendall metric balls $B_r(\sigma)$, Mahonian inversion sphere counts $K_n(k)$,
the sphere-packing and Gilbert–Varshamov bounds for $A(n, 2r + 1)$, the exact mean and variance of
inversion counts on $\mathfrak{S}_n$, the Mahonian product generating function, and Knuth's
generalized-pentagonal formula for $K_n(k)$ ($1 \le k \le n$).

## Main definitions

* `PaperLib.Equiv.Perm.kendallBall`: closed Kendall ball $B_r(\sigma)$ of radius $r$ around
  $\sigma \in \mathfrak{S}_n$.
* `PaperLib.Equiv.Perm.inversionSphereCard`: Mahonian inversion sphere cardinality $K_n(k)$
  counting permutations in $\mathfrak{S}_n$ with $k$ inversions.

## Main results

* `PaperLib.Equiv.Perm.card_kendallBall_eq`,
  `PaperLib.Equiv.Perm.card_kendallBall_eq_sum_inversionSphereCard`,
  `PaperLib.Equiv.Perm.maxKendallCodeSize_le_factorial_div_kendallBall`,
  `PaperLib.Equiv.Perm.factorial_div_kendallBall_two_mul_le_maxKendallCodeSize`:
  ball-volume invariance, shell decomposition, sphere-packing upper bound, and Gilbert–Varshamov
  lower bound.
* `PaperLib.Equiv.Perm.inversionSphereCard_eq_card_inversionVec_sum`,
  `PaperLib.Equiv.Perm.inversionSphereCard_choose_two_sub`,
  `PaperLib.Equiv.Perm.two_mul_sum_card_inversions_eq`,
  `PaperLib.Equiv.Perm.seventy_two_mul_sum_sq_two_mul_inversions_sub_choose_two`:
  Lehmer inversion-vector enumeration, reversal symmetry, and exact mean and variance of inversions.
* `PaperLib.Equiv.Perm.sum_inversionSphereCard_mul_pow`,
  `PaperLib.Equiv.Perm.tsum_inversionSphereCard_mul_pow_eq_prod`,
  `PaperLib.Equiv.Perm.inversionSphereCard_eq_pentagonal_sum`,
  `PaperLib.Equiv.Perm.inversionSphereCard_one`, `PaperLib.Equiv.Perm.card_kendallBall_one`,
  `PaperLib.Equiv.Perm.maxKendallCodeSize_three_le`:
  Mahonian generating function, Knuth's generalized-pentagonal formula, and single-error
  sphere-packing bound $A(n, 3) \le (n - 1)!$.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. 1, 3rd ed.,
  John Wiley & Sons, 1968.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library, Vol. 16, North-Holland, 1977, ISBN: `0-444-85193-3`,
  DOI: `10.1016/s0924-6509(08)x7030-8`.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge Studies in Advanced Mathematics,
  Vol. 49, Cambridge University Press, 1997, DOI: `10.1017/cbo9780511805967`.
* D. E. Knuth, *The Art of Computer Programming*, Vol. 3: *Sorting and Searching*, 2nd ed.,
  Addison-Wesley, 1998.
* S. Buzaglo and T. Etzion, *Bounds on the Size of Permutation Codes With the Kendall
  $\tau$-Metric*, IEEE Trans. Inform. Theory **61** (2015), 3241–3250,
  DOI: `10.1109/tit.2015.2424701`.
-/

public section

namespace PaperLib.Equiv.Perm

open Filter TauCeti
open Real (log)
open _root_.Equiv _root_.Equiv.Perm
open scoped Topology

section SpherePacking

variable {n : ℕ}

/-- The closed metric ball $B_r(\sigma) = \{\pi \in \mathfrak{S}_n \mid d_\tau(\sigma, \pi) \le r\}$
in the Kendall space $X_n$. -/
@[expose]
def kendallBall (r : ℕ) (σ : Perm (Fin n)) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun π : Perm (Fin n) ↦ kendallDist σ π ≤ r

/-- Unfolding equation for `kendallBall`. -/
theorem kendallBall_def (r : ℕ) (σ : Perm (Fin n)) :
    kendallBall r σ = Finset.univ.filter fun π : Perm (Fin n) ↦ kendallDist σ π ≤ r := rfl

@[simp, grind =]
theorem mem_kendallBall_iff {r : ℕ} {σ π : Perm (Fin n)} :
    π ∈ kendallBall r σ ↔ kendallDist σ π ≤ r := by
  simp [kendallBall_def]

/-- Every permutation belongs to the Kendall ball of any radius centered at itself. -/
theorem self_mem_kendallBall (r : ℕ) (σ : Perm (Fin n)) : σ ∈ kendallBall r σ := by
  simp

/-- By right-invariance of $d_\tau$, every Kendall ball of radius $r$ in $\mathfrak{S}_n$ has the
same cardinality $|B_r(1)|$. -/
theorem card_kendallBall_eq (r : ℕ) (σ : Perm (Fin n)) :
    (kendallBall r σ).card = (kendallBall r (1 : Perm (Fin n))).card := by
  refine Finset.card_bij (fun π _ ↦ π * σ⁻¹) ?_ ?_ ?_
  · intro π hπ
    rw [mem_kendallBall_iff] at hπ ⊢
    have h := kendallDist_mul_right σ π σ⁻¹
    rw [mul_inv_cancel] at h
    omega
  · intro π₁ _ π₂ _ h
    exact mul_right_cancel h
  · intro ρ hρ
    refine ⟨ρ * σ, ?_, by group⟩
    rw [mem_kendallBall_iff] at hρ ⊢
    have h := kendallDist_mul_right (1 : Perm (Fin n)) ρ σ
    rw [one_mul] at h
    omega

/-- Every Kendall ball has strictly positive cardinality. -/
theorem card_kendallBall_pos (r : ℕ) (σ : Perm (Fin n)) : 0 < (kendallBall r σ).card :=
  Finset.card_pos.mpr ⟨σ, self_mem_kendallBall r σ⟩

/-- The number $K_n(k)$ of permutations in $\mathfrak{S}_n$ with exactly $k$ inversions. -/
@[expose]
def inversionSphereCard (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Perm (Fin n) ↦ (Finset.univ.inversions ⇑σ).card = k).card

/-- Unfolding equation for `inversionSphereCard`. -/
theorem inversionSphereCard_def (n k : ℕ) :
    inversionSphereCard n k =
      (Finset.univ.filter fun σ : Perm (Fin n) ↦ (Finset.univ.inversions ⇑σ).card = k).card := rfl

@[simp, grind =]
theorem inversionSphereCard_zero (n : ℕ) : inversionSphereCard n 0 = 1 := by
  have heq : (Finset.univ.filter fun σ : Perm (Fin n) ↦ (Finset.univ.inversions ⇑σ).card = 0) =
      {1} := by
    ext σ
    rw [Finset.mem_filter, Finset.mem_singleton, ← kendallDist_one_left,
      kendallDist_eq_zero_iff]
    simp [eq_comm]
  rw [inversionSphereCard_def, heq, Finset.card_singleton]

/-- Decomposing the Kendall ball $B_r(\sigma)$ into inversion shells sums $K_n(k)$ over
$0 \le k \le r$. -/
theorem card_kendallBall_eq_sum_inversionSphereCard (r : ℕ) (σ : Perm (Fin n)) :
    (kendallBall r σ).card = ∑ k ∈ Finset.range (r + 1), inversionSphereCard n k := by
  rw [card_kendallBall_eq]
  simp_rw [inversionSphereCard_def]
  rw [← Finset.card_biUnion]
  · congr 1; ext π
    simp only [mem_kendallBall_iff, kendallDist_one_left, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨_, Nat.lt_succ_of_le h, rfl⟩, fun ⟨k, _hk, heq⟩ ↦ by omega⟩
  · intro k₁ _ k₂ _ hne
    change _root_.Disjoint _ _
    rw [Finset.disjoint_left]
    intro π h₁ h₂
    exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)

/-- Sphere-packing upper bound in Kendall space:
$A(n, 2r + 1) \le \frac{n!}{|B_r|}$. -/
theorem maxKendallCodeSize_le_factorial_div_kendallBall (n r : ℕ) :
    (maxKendallCodeSize n (2 * r + 1) : ℝ) ≤
      (n.factorial : ℝ) / ((kendallBall r (1 : Perm (Fin n))).card : ℝ) := by
  obtain ⟨C, hC, hcard⟩ := exists_isKendallCode_card_eq_maxKendallCodeSize n (2 * r + 1)
  have hpos : (0 : ℝ) < ((kendallBall r (1 : Perm (Fin n))).card : ℝ) := by
    exact_mod_cast card_kendallBall_pos r (1 : Perm (Fin n))
  rw [← hcard, le_div_iff₀ hpos]
  have hdisj : (C : Set (Perm (Fin n))).PairwiseDisjoint (kendallBall r) := by
    intro σ₁ hσ₁ σ₂ hσ₂ hne
    change _root_.Disjoint _ _
    rw [Finset.disjoint_left]
    intro π h₁ h₂
    have hd := hC hσ₁ hσ₂ hne
    have htri := kendallDist_triangle σ₁ π σ₂
    rw [kendallDist_comm π σ₂] at htri
    have hb₁ := mem_kendallBall_iff.mp h₁
    have hb₂ := mem_kendallBall_iff.mp h₂
    omega
  have hmul : C.card * (kendallBall r (1 : Perm (Fin n))).card ≤ n.factorial := by
    calc C.card * (kendallBall r (1 : Perm (Fin n))).card
        = ∑ σ ∈ C, (kendallBall r σ).card := by
          simp_rw [card_kendallBall_eq]; rw [Finset.sum_const, smul_eq_mul]
      _ = (C.biUnion (kendallBall r)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (Perm (Fin n))).card := Finset.card_le_univ _
      _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  exact_mod_cast hmul

/-- Gilbert sphere-covering lower bound in Kendall space:
$\frac{n!}{|B_{2r}|} \le A(n, 2r + 1)$. -/
theorem factorial_div_kendallBall_two_mul_le_maxKendallCodeSize (n r : ℕ) :
    (n.factorial : ℝ) / ((kendallBall (2 * r) (1 : Perm (Fin n))).card : ℝ) ≤
      (maxKendallCodeSize n (2 * r + 1) : ℝ) := by
  obtain ⟨C, hC, hcard⟩ := exists_isKendallCode_card_eq_maxKendallCodeSize n (2 * r + 1)
  have hpos : (0 : ℝ) < ((kendallBall (2 * r) (1 : Perm (Fin n))).card : ℝ) := by
    exact_mod_cast card_kendallBall_pos (2 * r) (1 : Perm (Fin n))
  rw [← hcard, div_le_iff₀ hpos]
  have hcov : (Finset.univ : Finset (Perm (Fin n))) ⊆ C.biUnion (kendallBall (2 * r)) := by
    intro π _
    by_cases hmem : π ∈ C
    · exact Finset.mem_biUnion.mpr ⟨π, hmem, self_mem_kendallBall (2 * r) π⟩
    · by_contra hnot
      simp only [Finset.mem_biUnion, mem_kendallBall_iff, not_exists, not_and, not_le] at hnot
      have hins : IsKendallCode (2 * r + 1) (insert π C) := by
        intro σ₁ hσ₁ σ₂ hσ₂ hne
        rcases Finset.mem_insert.mp hσ₁ with rfl | h₁ <;>
          rcases Finset.mem_insert.mp hσ₂ with rfl | h₂
        · exact (hne rfl).elim
        · rw [kendallDist_comm]; exact hnot σ₂ h₂
        · exact hnot σ₁ h₁
        · exact hC h₁ h₂ hne
      have hle := hins.card_le_maxKendallCodeSize
      rw [Finset.card_insert_of_notMem hmem, hcard] at hle
      omega
  have hmul : n.factorial ≤ C.card * (kendallBall (2 * r) (1 : Perm (Fin n))).card := by
    calc n.factorial = (Finset.univ : Finset (Perm (Fin n))).card := by
          rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      _ ≤ (C.biUnion (kendallBall (2 * r))).card := Finset.card_le_card hcov
      _ ≤ ∑ σ ∈ C, (kendallBall (2 * r) σ).card := Finset.card_biUnion_le
      _ = C.card * (kendallBall (2 * r) (1 : Perm (Fin n))).card := by
          simp_rw [card_kendallBall_eq]; rw [Finset.sum_const, smul_eq_mul]
  exact_mod_cast hmul

end SpherePacking

section InversionEnumerator

/-- The inversion sphere size $K_n(k)$ equals the number of inversion vectors
$\mathbf{x} \in G_n$ with coordinate sum $k$. -/
theorem inversionSphereCard_eq_card_inversionVec_sum (n k : ℕ) :
    inversionSphereCard n k =
      (Finset.univ.filter fun x : ∀ i : Fin (n - 1), Fin (i.val + 2) ↦
        (∑ i : Fin (n - 1), (x i : ℕ)) = k).card := by
  rw [inversionSphereCard_def]
  refine Finset.card_bij (fun σ _ ↦ inversionVec σ) ?_ ?_ ?_
  · intro σ hσ
    rw [Finset.mem_filter] at hσ ⊢
    exact ⟨Finset.mem_univ _, (sum_inversionVec_eq_card_inversions σ).trans hσ.2⟩
  · intro _ _ _ _ h; exact inversionVec_injective h
  · intro x hx
    refine ⟨(inversionVecEquiv n).symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      inversionVec_inversionVecEquiv_symm x⟩
    rw [← sum_inversionVec_eq_card_inversions, inversionVec_inversionVecEquiv_symm]
    exact (Finset.mem_filter.mp hx).2

/-- The inversion sphere size $K_n(k)$ vanishes whenever $k > \binom{n}{2}$. -/
theorem inversionSphereCard_eq_zero_of_choose_two_lt {n k : ℕ} (hk : n.choose 2 < k) :
    inversionSphereCard n k = 0 := by
  rw [inversionSphereCard_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ hσ
  have hle : (Finset.univ.inversions ⇑σ).card ≤ n.choose 2 := by
    rw [← kendallDist_one_left]
    exact kendallDist_le_choose_two 1 σ
  omega

/-- Left multiplication by `Fin.revPerm` complements the inversion count to $\binom{n}{2}$:
$I(\mathrm{revPerm} \cdot \sigma) + I(\sigma) = \binom{n}{2}$. -/
private lemma card_inversions_revPerm_mul_add {n : ℕ} (σ : Perm (Fin n)) :
    (Finset.univ.inversions ⇑((Fin.revPerm : Perm (Fin n)) * σ)).card +
      (Finset.univ.inversions ⇑σ).card = n.choose 2 := by
  rw [Finset.inversions_univ, Finset.inversions_univ]
  set U : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  let revσ : Perm (Fin n) := Fin.revPerm * σ
  have hpart : (U.filter fun p ↦ revσ p.2 < revσ p.1).card +
      (U.filter fun p ↦ ¬ (revσ p.2 < revσ p.1)).card = U.card :=
    Finset.card_filter_add_card_filter_not (s := U) (fun p ↦ revσ p.2 < revσ p.1)
  have hleft : U.filter (fun p ↦ revσ p.2 < revσ p.1) =
      Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ revσ p.2 < revσ p.1) := by
    ext p; simp [U]
  have hright : U.filter (fun p ↦ ¬ (revσ p.2 < revσ p.1)) =
      Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1) := by
    dsimp only [revσ]
    ext ⟨i, j⟩
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Perm.mul_apply,
      Fin.revPerm_apply, Fin.rev_lt_rev, not_lt]
    refine and_congr_right fun hij ↦ ?_
    exact ⟨fun hle ↦ lt_of_le_of_ne hle (σ.injective.ne hij.ne.symm), fun hlt ↦ hlt.le⟩
  have hUcard : U.card = n.choose 2 := by
    have hrev := kendallDist_one_revPerm n
    rw [kendallDist_def, inv_one, mul_one] at hrev
    have hUeq : U = Finset.univ.filter (fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ (Fin.revPerm : Perm (Fin n)) p.2 < (Fin.revPerm : Perm (Fin n)) p.1) := by
      ext ⟨i, j⟩
      simp [U, Fin.revPerm_apply, Fin.rev_lt_rev]
    rw [hUeq, hrev]
  rw [← hleft, ← hright, hpart, hUcard]

/-- Reversal symmetry of $K_n(k)$: $K_n(\binom{n}{2} - k) = K_n(k)$ for all
$k \le \binom{n}{2}$. -/
theorem inversionSphereCard_choose_two_sub {n k : ℕ} (hk : k ≤ n.choose 2) :
    inversionSphereCard n (n.choose 2 - k) = inversionSphereCard n k := by
  rw [inversionSphereCard_def, inversionSphereCard_def]
  refine Finset.card_bij (fun σ _ ↦ (Fin.revPerm : Perm (Fin n)) * σ) ?_ ?_ ?_
  · intro σ hσ
    have hc := (Finset.mem_filter.mp hσ).2
    have hsum := card_inversions_revPerm_mul_add σ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  · intro _ _ _ _ h; exact mul_left_cancel h
  · intro τ hτ
    have hc := (Finset.mem_filter.mp hτ).2
    refine ⟨(Fin.revPerm : Perm (Fin n)) * τ,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hsum := card_inversions_revPerm_mul_add τ
      omega
    · ext x; simp [Fin.revPerm_apply]

/-- $K_n(\binom{n}{2}) = 1$ for every $n$, attained uniquely at `Fin.revPerm`. -/
@[simp, grind =]
theorem inversionSphereCard_choose_two (n : ℕ) : inversionSphereCard n (n.choose 2) = 1 := by
  have h := inversionSphereCard_choose_two_sub (le_rfl : n.choose 2 ≤ n.choose 2)
  rw [Nat.sub_self, inversionSphereCard_zero] at h
  exact h.symm

/-- Exact uniform mean of inversions:
$2 \sum_{\sigma \in \mathfrak{S}_n} I(\sigma) = n! \binom{n}{2}$. -/
theorem two_mul_sum_card_inversions_eq (n : ℕ) :
    2 * (∑ σ : Perm (Fin n), (Finset.univ.inversions ⇑σ).card) = n.factorial * n.choose 2 := by
  have hrev : (∑ σ : Perm (Fin n), (Finset.univ.inversions ⇑σ).card) =
      ∑ σ : Perm (Fin n), (Finset.univ.inversions ⇑((Fin.revPerm : Perm (Fin n)) * σ)).card :=
    (Fintype.sum_equiv (Equiv.mulLeft (Fin.revPerm : Perm (Fin n))) _ _ fun _ ↦ rfl).symm
  calc 2 * (∑ σ : Perm (Fin n), (Finset.univ.inversions ⇑σ).card)
      = (∑ σ : Perm (Fin n), (Finset.univ.inversions ⇑((Fin.revPerm : Perm (Fin n)) * σ)).card) +
          (∑ σ : Perm (Fin n), (Finset.univ.inversions ⇑σ).card) := by rw [← hrev, two_mul]
    _ = ∑ σ : Perm (Fin n),
          ((Finset.univ.inversions ⇑((Fin.revPerm : Perm (Fin n)) * σ)).card +
            (Finset.univ.inversions ⇑σ).card) := Finset.sum_add_distrib.symm
    _ = ∑ _σ : Perm (Fin n), n.choose 2 :=
          Finset.sum_congr rfl fun σ _ ↦ card_inversions_revPerm_mul_add σ
    _ = n.factorial * n.choose 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

private lemma sum_centered_sq_fin (m : ℕ) :
    3 * (∑ i : Fin (m + 1), (2 * (i.val : ℤ) - (m : ℤ)) ^ 2) =
      (m : ℤ) * ((m : ℤ) + 1) * ((m : ℤ) + 2) := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (2 * (i : ℤ) - (m : ℤ)) ^ 2) (m + 1)]
  have h12 : ∀ d : ℕ,
      6 * (∑ i ∈ Finset.range (d + 1), (i : ℤ) ^ 2) =
        (d : ℤ) * ((d : ℤ) + 1) * (2 * (d : ℤ) + 1) ∧
      2 * (∑ i ∈ Finset.range (d + 1), (i : ℤ)) = (d : ℤ) * ((d : ℤ) + 1) := by
    intro d
    induction d with
    | zero => simp
    | succ r ihr =>
      refine ⟨?_, ?_⟩
      · rw [Finset.sum_range_succ]; push_cast; nlinarith [ihr.1]
      · rw [Finset.sum_range_succ]; push_cast; nlinarith [ihr.2]
  obtain ⟨h₂, h₁⟩ := h12 m
  have hexp : (∑ i ∈ Finset.range (m + 1), (2 * (i : ℤ) - (m : ℤ)) ^ 2) =
      4 * (∑ i ∈ Finset.range (m + 1), (i : ℤ) ^ 2) -
        4 * (m : ℤ) * (∑ i ∈ Finset.range (m + 1), (i : ℤ)) +
        ((m : ℤ) + 1) * (m : ℤ) ^ 2 := by
    calc _ = ∑ i ∈ Finset.range (m + 1),
          (4 * (i : ℤ) ^ 2 - 4 * (m : ℤ) * (i : ℤ) + (m : ℤ) ^ 2) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
  nlinarith

private lemma sum_centered_linear_fin (m : ℕ) :
    (∑ i : Fin (m + 1), (2 * (i.val : ℤ) - (m : ℤ))) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ 2 * (i : ℤ) - (m : ℤ)) (m + 1)]
  have h₁ : 2 * (∑ i ∈ Finset.range (m + 1), (i : ℤ)) = (m : ℤ) * ((m : ℤ) + 1) := by
    induction m with
    | zero => simp
    | succ r ihr => rw [Finset.sum_range_succ]; push_cast; linarith
  have hexp : (∑ i ∈ Finset.range (m + 1), (2 * (i : ℤ) - (m : ℤ))) =
      2 * (∑ i ∈ Finset.range (m + 1), (i : ℤ)) - ((m : ℤ) + 1) * (m : ℤ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    push_cast; ring
  linarith

/-- Exact uniform variance of inversions (Feller): over uniform $\sigma \in \mathfrak{S}_n$,
$\frac{1}{n!} \sum_{\sigma \in \mathfrak{S}_n} (I(\sigma) - \frac{1}{2}\binom{n}{2})^2 =
\frac{2n^3 + 3n^2 - 5n}{72}$, stated in exact denominator-free integer form. -/
theorem seventy_two_mul_sum_sq_two_mul_inversions_sub_choose_two (n : ℕ) :
    72 * (∑ σ : Perm (Fin n),
        (2 * ((Finset.univ.inversions ⇑σ).card : ℤ) - (n.choose 2 : ℤ)) ^ 2) =
      4 * (n.factorial : ℤ) * (2 * (n : ℤ) ^ 3 + 3 * (n : ℤ) ^ 2 - 5 * (n : ℤ)) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hsub : ∀ σ : Perm (Fin 1), σ = 1 := fun σ ↦ Subsingleton.elim _ _
    simp [hsub]
  | more m _ ih =>
    rw [← (_root_.Equiv.Perm.decomposeFin' (n := m)).symm.sum_comp
      (fun σ : Perm (Fin (m + 2)) ↦
        (2 * ((Finset.univ.inversions ⇑σ).card : ℤ) - ((m + 2).choose 2 : ℤ)) ^ 2),
      Fintype.sum_prod_type]
    have hchoose : ((m + 2).choose 2 : ℤ) = ((m + 1).choose 2 : ℤ) + ((m : ℤ) + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; ring
    have hstep : ∀ (i : Fin (m + 2)) (τ : Perm (Fin (m + 1))),
        ((Finset.univ.inversions
          ⇑((_root_.Equiv.Perm.decomposeFin' (n := m)).symm (i, τ))).card : ℤ) =
          (i.val : ℤ) + ((Finset.univ.inversions ⇑τ).card : ℤ) := by
      intro i τ
      simp only [_root_.Equiv.Perm.decomposeFin'_symm, Finset.inversions_univ]
      exact_mod_cast _root_.Equiv.Perm.card_inversion_decomposeFin'Symm τ i
    simp_rw [hstep, hchoose]
    have hsplit : ∀ (i : Fin (m + 2)) (τ : Perm (Fin (m + 1))),
        (2 * ((i.val : ℤ) + ((Finset.univ.inversions ⇑τ).card : ℤ)) -
            (((m + 1).choose 2 : ℤ) + ((m : ℤ) + 1))) ^ 2 =
          (2 * (i.val : ℤ) - ((m : ℤ) + 1)) ^ 2 +
            2 * (2 * (i.val : ℤ) - ((m : ℤ) + 1)) *
              (2 * ((Finset.univ.inversions ⇑τ).card : ℤ) - ((m + 1).choose 2 : ℤ)) +
            (2 * ((Finset.univ.inversions ⇑τ).card : ℤ) - ((m + 1).choose 2 : ℤ)) ^ 2 :=
      fun _ _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hlin := sum_centered_linear_fin (m + 1)
    have hsq := sum_centered_sq_fin (m + 1)
    push_cast at hlin hsq
    have hmid : (∑ x : Fin (m + 2), ∑ y : Perm (Fin (m + 1)),
        2 * (2 * (x.val : ℤ) - ((m : ℤ) + 1)) *
          (2 * ((Finset.univ.inversions ⇑y).card : ℤ) - ((m + 1).choose 2 : ℤ))) = 0 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hz : (∑ x : Fin (m + 2), 2 * (2 * (x.val : ℤ) - ((m : ℤ) + 1))) = 0 := by
        rw [← Finset.mul_sum]; linarith
      rw [hz, zero_mul]
    have hfirst : (∑ x : Fin (m + 2), ∑ _y : Perm (Fin (m + 1)),
        (2 * (x.val : ℤ) - ((m : ℤ) + 1)) ^ 2) =
        ((m + 1).factorial : ℤ) * ∑ x : Fin (m + 2), (2 * (x.val : ℤ) - ((m : ℤ) + 1)) ^ 2 := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← Finset.mul_sum]
    have hlast : (∑ _x : Fin (m + 2), ∑ y : Perm (Fin (m + 1)),
        (2 * ((Finset.univ.inversions ⇑y).card : ℤ) - ((m + 1).choose 2 : ℤ)) ^ 2) =
        ((m + 2 : ℕ) : ℤ) * ∑ y : Perm (Fin (m + 1)),
          (2 * ((Finset.univ.inversions ⇑y).card : ℤ) - ((m + 1).choose 2 : ℤ)) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hmid, add_zero, hfirst, hlast]
    have hfac : ((m + 2).factorial : ℤ) = ((m + 2 : ℕ) : ℤ) * ((m + 1).factorial : ℤ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    rw [hfac]
    have h72_first : 72 * (((m + 1).factorial : ℤ) *
        ∑ x : Fin (m + 2), (2 * (x.val : ℤ) - ((m : ℤ) + 1)) ^ 2) =
        24 * ((m + 1).factorial : ℤ) * (((m : ℤ) + 1) * ((m : ℤ) + 2) * ((m : ℤ) + 3)) := by
      calc 72 * (((m + 1).factorial : ℤ) *
              ∑ x : Fin (m + 2), (2 * (x.val : ℤ) - ((m : ℤ) + 1)) ^ 2)
          = 24 * ((m + 1).factorial : ℤ) *
              (3 * ∑ x : Fin (m + 2), (2 * (x.val : ℤ) - ((m : ℤ) + 1)) ^ 2) := by ring
        _ = 24 * ((m + 1).factorial : ℤ) * (((m : ℤ) + 1) * ((m : ℤ) + 2) * ((m : ℤ) + 3)) := by
              rw [hsq]; ring
    have h72_last : 72 * (((m + 2 : ℕ) : ℤ) * ∑ y : Perm (Fin (m + 1)),
        (2 * ((Finset.univ.inversions ⇑y).card : ℤ) - ((m + 1).choose 2 : ℤ)) ^ 2) =
        ((m + 2 : ℕ) : ℤ) * (4 * ((m + 1).factorial : ℤ) *
          (2 * (↑(m + 1) : ℤ) ^ 3 + 3 * (↑(m + 1) : ℤ) ^ 2 - 5 * (↑(m + 1) : ℤ))) := by
      calc 72 * (((m + 2 : ℕ) : ℤ) * ∑ y : Perm (Fin (m + 1)),
              (2 * ((Finset.univ.inversions ⇑y).card : ℤ) - ((m + 1).choose 2 : ℤ)) ^ 2)
          = ((m + 2 : ℕ) : ℤ) * (72 * ∑ y : Perm (Fin (m + 1)),
              (2 * ((Finset.univ.inversions ⇑y).card : ℤ) - ((m + 1).choose 2 : ℤ)) ^ 2) := by ring
        _ = _ := by rw [ih]
    rw [mul_add, h72_first, h72_last]
    push_cast
    ring

/-- Polynomial Mahonian generating function of $K_n(k)$:
over any commutative semiring $R$,
$\sum_{k=0}^{\binom{n}{2}} K_n(k) z^k = \prod_{i=1}^n \sum_{j=0}^{i-1} z^j$. -/
theorem sum_inversionSphereCard_mul_pow {R : Type*} [CommSemiring R] (n : ℕ) (z : R) :
    (∑ k ∈ Finset.range (n.choose 2 + 1), (inversionSphereCard n k : R) * z ^ k) =
      ∏ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range i, z ^ j := by
  rw [← TauCeti.sum_pow_permCoxeterSystem_length z n]
  simp_rw [permCoxeterSystem_length_eq_card_inversion, ← Finset.inversions_univ]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Perm (Fin n))))
    (t := Finset.range (n.choose 2 + 1))
    (g := fun σ : Perm (Fin n) ↦ (Finset.univ.inversions ⇑σ).card)
    (f := fun σ : Perm (Fin n) ↦ z ^ (Finset.univ.inversions ⇑σ).card)
    (fun σ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      rw [← kendallDist_one_left]; exact kendallDist_le_choose_two 1 σ)))
  rw [← hfib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∀ σ ∈ Finset.univ.filter
      (fun σ : Perm (Fin n) ↦ (Finset.univ.inversions ⇑σ).card = k),
      z ^ (Finset.univ.inversions ⇑σ).card = z ^ k :=
    fun _ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, inversionSphereCard_def]

/-- Series and rational-product Mahonian generating function of $K_n(k)$: over any topological
field $F$, for every $z \ne 1$,
$\sum_{k=0}^\infty K_n(k) z^k = \prod_{i=1}^n \frac{1 - z^i}{1 - z}$. -/
theorem tsum_inversionSphereCard_mul_pow_eq_prod {F : Type*} [Field F] [TopologicalSpace F]
    (n : ℕ) {z : F} (hz : z ≠ 1) :
    (∑' k : ℕ, (inversionSphereCard n k : F) * z ^ k) =
      ∏ i ∈ Finset.Icc 1 n, (1 - z ^ i) / (1 - z) := by
  rw [tsum_eq_sum (s := Finset.range (n.choose 2 + 1))]
  · rw [sum_inversionSphereCard_mul_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsub1 : (1 - z) ≠ 0 := sub_ne_zero.mpr hz.symm
    have hsub2 : (z - 1) ≠ 0 := sub_ne_zero.mpr hz
    rw [geom_sum_eq hz]
    field_simp [hsub1, hsub2]
    ring
  · intro k hk
    have hgt : n.choose 2 < k := Nat.lt_of_not_ge (fun hle ↦ hk (Finset.mem_range.mpr (by omega)))
    rw [inversionSphereCard_eq_zero_of_choose_two_lt hgt, Nat.cast_zero, zero_mul]

end InversionEnumerator

section PentagonalFormula

open PowerSeries

private lemma coeff_mul_one_sub_X_pow_eq {R : Type*} [CommRing R] (φ : R⟦X⟧) {a m : ℕ}
    (ha : a < m) : (φ * (1 - X ^ m)).coeff a = φ.coeff a := by
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul, Finset.sum_eq_zero, sub_zero]
  rintro ⟨u, v⟩ huv
  rw [Finset.mem_antidiagonal] at huv
  rw [PowerSeries.coeff_X_pow]
  split_ifs with hvm
  · omega
  · simp

private lemma coeff_prod_Icc_one_sub_X_pow_eq_pentagonalSeries {n a : ℕ} (ha : a ≤ n) :
    (∏ i ∈ Finset.Icc 1 n, (1 - (X : ℤ⟦X⟧) ^ i)).coeff a = (pentagonalSeries ℤ).coeff a := by
  have hev := PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ a
  rw [Filter.eventually_atTop] at hev
  obtain ⟨S₀, hS₀⟩ := hev
  set S : Finset ℕ := S₀ ∪ Finset.range n
  have hS := hS₀ S Finset.subset_union_left
  rw [← hS]
  have hsplit : S = Finset.range n ∪ (S \ Finset.range n) :=
    (Finset.union_sdiff_of_subset Finset.subset_union_right).symm
  rw [hsplit, Finset.prod_union Finset.disjoint_sdiff]
  have hrange : (∏ m ∈ Finset.range n, (1 - (X : ℤ⟦X⟧) ^ (m + 1))) =
      ∏ i ∈ Finset.Icc 1 n, (1 - (X : ℤ⟦X⟧) ^ i) := by
    refine Finset.prod_bij (fun m _ ↦ m + 1)
      (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega),
        by have := Finset.mem_Icc.mp hi; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hrange]
  set T := S \ Finset.range n
  have hT : ∀ m ∈ T, a < m + 1 := by
    intro m hm
    have hnot : m ∉ Finset.range n := (Finset.mem_sdiff.mp hm).2
    rw [Finset.mem_range] at hnot
    omega
  revert hT
  induction T using Finset.cons_induction with
  | empty => intro _; simp
  | cons m T' _ ih =>
    intro hT
    rw [Finset.prod_cons, ← mul_assoc, mul_right_comm, coeff_mul_one_sub_X_pow_eq _
      (hT m (Finset.mem_cons_self m T'))]
    exact ih fun x hx ↦ hT x (Finset.mem_cons_of_mem hx)

private lemma neg_binomial_series_mul_one_sub_X_pow (n : ℕ) (hn : 1 ≤ n) :
    (PowerSeries.mk fun r ↦ (Nat.choose (n + r - 1) r : ℤ)) * (1 - (X : ℤ⟦X⟧)) ^ n = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    simp only [zero_add, pow_one]
    ext r
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rcases r with _ | r
    · simp [PowerSeries.coeff_mul]
    · have hmul : ((PowerSeries.mk fun k ↦ (Nat.choose (1 + k - 1) k : ℤ)) * X).coeff (r + 1) =
          1 := by
        rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk]
        simp
      rw [hmul]
      simp
  | succ k ih =>
    have hstep : (PowerSeries.mk fun r ↦ (Nat.choose (k + 2 + r - 1) r : ℤ)) * (1 - (X : ℤ⟦X⟧)) =
        PowerSeries.mk fun r ↦ (Nat.choose (k + 1 + r - 1) r : ℤ) := by
      ext r
      rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      rcases r with _ | r
      · simp [PowerSeries.coeff_mul]
      · rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk]
        have hpasc : Nat.choose (k + 2 + (r + 1) - 1) (r + 1) =
            Nat.choose (k + 1 + (r + 1) - 1) (r + 1) + Nat.choose (k + 2 + r - 1) r := by
          have h1 : k + 2 + (r + 1) - 1 = (k + 1 + r) + 1 := by omega
          have h2 : k + 1 + (r + 1) - 1 = k + 1 + r := by omega
          have h3 : k + 2 + r - 1 = k + 1 + r := by omega
          rw [h1, h2, h3, Nat.choose_succ_succ, add_comm]
        omega
    calc (PowerSeries.mk fun r ↦ (Nat.choose (k + 1 + 1 + r - 1) r : ℤ)) * (1 - X) ^ (k + 1 + 1)
        = ((PowerSeries.mk fun r ↦ (Nat.choose (k + 2 + r - 1) r : ℤ)) * (1 - X)) *
            (1 - X) ^ (k + 1) := by rw [pow_succ', ← mul_assoc]
      _ = (PowerSeries.mk fun r ↦ (Nat.choose (k + 1 + r - 1) r : ℤ)) * (1 - X) ^ (k + 1) := by
            rw [hstep]
      _ = 1 := ih (by omega)

private lemma mahonian_series_mul_one_sub_X_pow (n : ℕ) :
    (PowerSeries.mk fun k ↦ (inversionSphereCard n k : ℤ)) * (1 - (X : ℤ⟦X⟧)) ^ n =
      ∏ i ∈ Finset.Icc 1 n, (1 - (X : ℤ⟦X⟧) ^ i) := by
  have hpoly : (PowerSeries.mk fun k ↦ (inversionSphereCard n k : ℤ)) =
      ∑ k ∈ Finset.range (n.choose 2 + 1), (inversionSphereCard n k : ℤ⟦X⟧) * X ^ k := by
    ext k
    rw [PowerSeries.coeff_mk, map_sum]
    by_cases hk : k < n.choose 2 + 1
    · rw [Finset.sum_eq_single k]
      · simp [PowerSeries.coeff_X_pow]
      · intro b _ hbk; simp [PowerSeries.coeff_X_pow, Ne.symm hbk]
      · intro hmem; exact (hmem (Finset.mem_range.mpr hk)).elim
    · rw [Finset.sum_eq_zero]
      · have hgt : n.choose 2 < k := by omega
        simp [inversionSphereCard_eq_zero_of_choose_two_lt hgt]
      · intro b hb
        have hkb : k ≠ b := by have := Finset.mem_range.mp hb; omega
        simp [PowerSeries.coeff_X_pow, hkb]
  rw [hpoly, sum_inversionSphereCard_mul_pow]
  have hcard : (1 - (X : ℤ⟦X⟧)) ^ n = ∏ _i ∈ Finset.Icc 1 n, (1 - (X : ℤ⟦X⟧)) := by
    rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  rw [hcard, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hgeom := geom_sum_mul_neg (X : ℤ⟦X⟧) i
  simpa [sub_eq_add_neg] using hgeom

private lemma sum_negOnePow_pentagonal_Icc_eq {n k : ℕ} (hn₁ : 1 ≤ n) (hk₁ : 1 ≤ k) :
    let f : ℕ → ℤ := fun a ↦
      if a ≤ k then (Nat.choose (n + (k - a) - 1) (k - a) : ℤ) else 0
    (∑ z ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), (Int.negOnePow z : ℤ) * f (pentagonal z)) =
      (Nat.choose (n + k - 2) k : ℤ) -
        (if 2 ≤ k then (Nat.choose (n + k - 3) (k - 2) : ℤ) else 0) +
        ∑ j ∈ Finset.Icc 2 k, (-1 : ℤ) ^ j *
          ((if pentagonal (j : ℤ) ≤ k then
              (Nat.choose (n + k - pentagonal (j : ℤ) - 1) (k - pentagonal (j : ℤ)) : ℤ)
            else 0) +
           (if pentagonal (j : ℤ) + j ≤ k then
              (Nat.choose (n + k - pentagonal (j : ℤ) - j - 1) (k - pentagonal (j : ℤ) - j) : ℤ)
            else 0)) := by
  intro f
  have hsplit_z : Finset.Icc (-(k : ℤ)) (k : ℤ) =
      ({0, 1, -1} : Finset ℤ) ∪
        ((Finset.Icc 2 k).map ⟨Nat.cast, Nat.cast_injective⟩ ∪
          (Finset.Icc 2 k).map ⟨fun j : ℕ ↦ -(j : ℤ), neg_injective.comp Nat.cast_injective⟩) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro ⟨hlo, hhi⟩
      by_cases hz0 : z = 0; · exact .inl (.inl hz0)
      by_cases hz1 : z = 1; · exact .inl (.inr (.inl hz1))
      by_cases hzm1 : z = -1; · exact .inl (.inr (.inr hzm1))
      rcases lt_or_gt_of_ne hz0 with hneg | hpos
      · right; right; refine ⟨(-z).toNat, ⟨?_, ?_⟩, ?_⟩ <;> omega
      · right; left; refine ⟨z.toNat, ⟨?_, ?_⟩, ?_⟩ <;> omega
    · rintro ((rfl | rfl | rfl) | (⟨j, ⟨hj2, hjk⟩, rfl⟩ | ⟨j, ⟨hj2, hjk⟩, rfl⟩)) <;> omega
  have hdisj₁ : _root_.Disjoint ({0, 1, -1} : Finset ℤ)
      ((Finset.Icc 2 k).map ⟨Nat.cast, Nat.cast_injective⟩ ∪
        (Finset.Icc 2 k).map ⟨fun j : ℕ ↦ -(j : ℤ), neg_injective.comp Nat.cast_injective⟩) := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_Icc,
      Function.Embedding.coeFn_mk] at hz₂
    rcases hz₁ with rfl | rfl | rfl <;>
      rcases hz₂ with ⟨j, ⟨hj2, _⟩, hj⟩ | ⟨j, ⟨hj2, _⟩, hj⟩ <;> omega
  have hdisj₂ : _root_.Disjoint
      ((Finset.Icc 2 k).map ⟨Nat.cast, Nat.cast_injective⟩)
      ((Finset.Icc 2 k).map ⟨fun j : ℕ ↦ -(j : ℤ), neg_injective.comp Nat.cast_injective⟩) := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [Finset.mem_map, Finset.mem_Icc, Function.Embedding.coeFn_mk] at hz₁ hz₂
    rcases hz₁ with ⟨j₁, ⟨h₁, _⟩, rfl⟩
    rcases hz₂ with ⟨j₂, ⟨_h₂, _⟩, hj⟩
    omega
  rw [hsplit_z, Finset.sum_union hdisj₁, Finset.sum_union hdisj₂, Finset.sum_map, Finset.sum_map]
  have h01 : (∑ z ∈ ({0, 1, -1} : Finset ℤ), (Int.negOnePow z : ℤ) * f (pentagonal z)) =
      (Nat.choose (n + k - 2) k : ℤ) -
        (if 2 ≤ k then (Nat.choose (n + k - 3) (k - 2) : ℤ) else 0) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hp0 : pentagonal (0 : ℤ) = 0 := by rw [pentagonal_def]; decide
    have hp1 : pentagonal (1 : ℤ) = 1 := by rw [pentagonal_def]; decide
    have hpm1 : pentagonal (-1 : ℤ) = 2 := by rw [pentagonal_def]; decide
    have hn0 : (Int.negOnePow 0 : ℤ) = 1 := by decide
    have hn1 : (Int.negOnePow 1 : ℤ) = -1 := by decide
    have hnm1 : (Int.negOnePow (-1) : ℤ) = -1 := by decide
    rw [hp0, hp1, hpm1, hn0, hn1, hnm1]
    dsimp [f]
    simp only [hk₁, ↓reduceIte]
    have hcomb : (Nat.choose (n + k - 1) k : ℤ) - (Nat.choose (n + (k - 1) - 1) (k - 1) : ℤ) =
        (Nat.choose (n + k - 2) k : ℤ) := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have h1 : n + (k' + 1) - 1 = (n + k' - 1) + 1 := by omega
      have h2 : n + (k' + 1 - 1) - 1 = n + k' - 1 := by omega
      have h3 : n + (k' + 1) - 2 = n + k' - 1 := by omega
      simp only [Nat.succ_eq_add_one]
      rw [h1, h2, h3, Nat.add_sub_cancel, Nat.choose_succ_succ]
      push_cast; ring
    by_cases h2 : 2 ≤ k
    · have hs : n + (k - 2) - 1 = n + k - 3 := by omega
      simp only [h2, ↓reduceIte, hs]
      linarith
    · simp only [h2, ↓reduceIte]
      linarith
  rw [h01, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hneg_pow_pos : (Int.negOnePow (j : ℤ) : ℤ) = (-1 : ℤ) ^ j := Int.coe_negOnePow_natCast j
  have hneg_pow_neg : (Int.negOnePow (-(j : ℤ)) : ℤ) = (-1 : ℤ) ^ j := by
    rw [Int.negOnePow_neg, Int.coe_negOnePow_natCast]
  have hpent_neg_eq : pentagonal (-(j : ℤ)) = pentagonal (j : ℤ) + j := by
    have hpos := two_mul_natCast_pentagonal (j : ℤ)
    have hneg := two_mul_natCast_pentagonal_neg (j : ℤ)
    have hdiff : (pentagonal (-(j : ℤ)) : ℤ) = (pentagonal (j : ℤ) : ℤ) + (j : ℤ) := by linarith
    exact_mod_cast hdiff
  simp only [Function.Embedding.coeFn_mk, hneg_pow_pos, hneg_pow_neg, hpent_neg_eq, ← mul_add]
  congr 1
  dsimp [f]
  congr 1
  · split_ifs with hu
    · have h1 : n + (k - pentagonal (j : ℤ)) - 1 = n + k - pentagonal (j : ℤ) - 1 := by omega
      rw [h1]
    · rfl
  · split_ifs with hu
    · have h1 : n + (k - (pentagonal (j : ℤ) + j)) - 1 =
          n + k - pentagonal (j : ℤ) - j - 1 := by omega
      have h2 : k - (pentagonal (j : ℤ) + j) = k - pentagonal (j : ℤ) - j := by omega
      rw [h1, h2]
    · rfl

/-- Knuth's pentagonal formula for $K_n(k)$: for $1 \le k \le n$, letting
$u_j = \mathrm{pentagonal}(j) = (3j^2 - j)/2$,
$K_n(k) = \binom{n+k-2}{k} - \binom{n+k-3}{k-2} + \sum_{j=2}^k (-1)^j
\bigl[\binom{n+k-u_j-1}{k-u_j} + \binom{n+k-u_j-j-1}{k-u_j-j}\bigr]$. -/
theorem inversionSphereCard_eq_pentagonal_sum {n k : ℕ} (hk₁ : 1 ≤ k) (hkn : k ≤ n) :
    (inversionSphereCard n k : ℤ) =
      (Nat.choose (n + k - 2) k : ℤ) -
        (if 2 ≤ k then (Nat.choose (n + k - 3) (k - 2) : ℤ) else 0) +
        ∑ j ∈ Finset.Icc 2 k, (-1 : ℤ) ^ j *
          ((if pentagonal (j : ℤ) ≤ k then
              (Nat.choose (n + k - pentagonal (j : ℤ) - 1) (k - pentagonal (j : ℤ)) : ℤ)
            else 0) +
           (if pentagonal (j : ℤ) + j ≤ k then
              (Nat.choose (n + k - pentagonal (j : ℤ) - j - 1) (k - pentagonal (j : ℤ) - j) : ℤ)
            else 0)) := by
  have hn₁ : 1 ≤ n := le_trans hk₁ hkn
  set Q : ℤ⟦X⟧ := PowerSeries.mk fun r ↦ (inversionSphereCard n r : ℤ)
  set P : ℤ⟦X⟧ := ∏ i ∈ Finset.Icc 1 n, (1 - (X : ℤ⟦X⟧) ^ i)
  set G : ℤ⟦X⟧ := PowerSeries.mk fun r ↦ (Nat.choose (n + r - 1) r : ℤ)
  have hQ_eq : Q = P * G := by
    calc Q = Q * 1 := (mul_one Q).symm
      _ = Q * (G * (1 - X) ^ n) := by rw [neg_binomial_series_mul_one_sub_X_pow n hn₁]
      _ = (Q * (1 - X) ^ n) * G := by ring
      _ = P * G := by rw [mahonian_series_mul_one_sub_X_pow]
  have hcoeff : (inversionSphereCard n k : ℤ) =
      ∑ a ∈ Finset.range (k + 1),
        (pentagonalSeries ℤ).coeff a * (Nat.choose (n + (k - a) - 1) (k - a) : ℤ) := by
    have hc := congrArg (PowerSeries.coeff k) hQ_eq
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul] at hc
    rw [hc, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_le : a ≤ n := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) hkn
    rw [coeff_prod_Icc_one_sub_X_pow_eq_pentagonalSeries ha_le, PowerSeries.coeff_mk]
  rw [hcoeff]
  let f : ℕ → ℤ := fun a ↦
    if a ≤ k then (Nat.choose (n + (k - a) - 1) (k - a) : ℤ) else 0
  have hsum_f : (∑ a ∈ Finset.range (k + 1),
      (pentagonalSeries ℤ).coeff a * (Nat.choose (n + (k - a) - 1) (k - a) : ℤ)) =
      ∑ a ∈ Finset.range (k + 1), (pentagonalSeries ℤ).coeff a * f a := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    simp [f, hak]
  rw [hsum_f]
  have hpent_bound : ∀ z : ℤ, pentagonal z ≤ k → z ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) := by
    intro z hz
    rw [Finset.mem_Icc]
    have h2 := two_mul_natCast_pentagonal z
    have hle2 : 2 * (pentagonal z : ℤ) ≤ 2 * (k : ℤ) := by omega
    rw [h2] at hle2
    constructor <;> nlinarith
  have hsum_Icc : (∑ a ∈ Finset.range (k + 1), (pentagonalSeries ℤ).coeff a * f a) =
      ∑ z ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), (Int.negOnePow z : ℤ) * f (pentagonal z) := by
    classical
    have hright : (∑ z ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
        (Int.negOnePow z : ℤ) * f (pentagonal z)) =
        ∑ z ∈ (Finset.Icc (-(k : ℤ)) (k : ℤ)).filter (fun z ↦ pentagonal z ≤ k),
          (Int.negOnePow z : ℤ) * f (pentagonal z) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hz : pentagonal z ≤ k <;> simp [hz, f]
    have hleft : (∑ a ∈ Finset.range (k + 1), (pentagonalSeries ℤ).coeff a * f a) =
        ∑ a ∈ (Finset.range (k + 1)).filter (fun a ↦ a ∈ Set.range pentagonal),
          (pentagonalSeries ℤ).coeff a * f a := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a ∈ Set.range pentagonal
      · simp [ha]
      · simp [ha, PowerSeries.coeff_pentagonalSeries_eq_zero ℤ ha]
    rw [hleft, hright]
    symm
    refine Finset.sum_bij (fun z _ ↦ pentagonal z) ?_ ?_ ?_ ?_
    · intro z hz
      have hle := (Finset.mem_filter.mp hz).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨z, rfl⟩⟩
    · intro z₁ _ z₂ _ h; exact pentagonal_injective h
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨har, ⟨z, rfl⟩⟩
      have hle : pentagonal z ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp har)
      exact ⟨z, Finset.mem_filter.mpr ⟨hpent_bound z hle, hle⟩, rfl⟩
    · intro z _
      simp [PowerSeries.coeff_pentagonalSeries_pentagonal, -Int.coe_negOnePow]
  rw [hsum_Icc]
  exact sum_negOnePow_pentagonal_Icc_eq hn₁ hk₁

/-- For $n \ge 1$, $K_n(1) = n - 1$. -/
theorem inversionSphereCard_one {n : ℕ} (hn : 1 ≤ n) : inversionSphereCard n 1 = n - 1 := by
  have h := inversionSphereCard_eq_pentagonal_sum (n := n) (k := 1) le_rfl hn
  have hempty : Finset.Icc 2 1 = ∅ := by decide
  rw [hempty] at h
  simp only [Nat.not_ofNat_le_one, ↓reduceIte, sub_zero, Finset.sum_empty, add_zero,
    Nat.choose_one_right] at h
  have hsub : n + 1 - 2 = n - 1 := by omega
  rw [hsub] at h
  exact_mod_cast h

/-- Volume of the unit Kendall ball: $|B_1| = n$ for all $n \ge 1$. -/
theorem card_kendallBall_one {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin n)) :
    (kendallBall 1 σ).card = n := by
  rw [card_kendallBall_eq_sum_inversionSphereCard, Finset.sum_range_succ, Finset.sum_range_one,
    inversionSphereCard_zero, inversionSphereCard_one hn]
  omega

/-- Single-error sphere-packing bound in Kendall space: $A(n, 3) \le (n - 1)!$ for all $n \ge 1$. -/
theorem maxKendallCodeSize_three_le {n : ℕ} (hn : 1 ≤ n) :
    maxKendallCodeSize n 3 ≤ (n - 1).factorial := by
  have hsp := maxKendallCodeSize_le_factorial_div_kendallBall n 1
  rw [card_kendallBall_one hn 1] at hsp
  have hfac : (n.factorial : ℝ) / (n : ℝ) = ((n - 1).factorial : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    rw [Nat.factorial_succ, Nat.cast_mul, mul_div_cancel_left₀]
    positivity
  rw [hfac] at hsp
  exact_mod_cast hsp

end PentagonalFormula

end PaperLib.Equiv.Perm
