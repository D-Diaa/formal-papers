module

public import PaperLib.Computability.RegularSequence.Closure

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Partial Sums and Finite Differences of Regular Sequences

This module proves the partial-sum closure theorem of Allouche and Shallit (1992, Theorem 2.5)
for `(R, k)`-regular sequences over a left-Noetherian ring `R` on top of
`PaperLib.Computability.RegularSequence.Closure`:

- Given a sequence `s : ℕ → M` into an `R`-module, its partial-sum sequence is
  `partialSum s n = ∑ j ∈ Finset.range n, s j`.
- Over any left-Noetherian ring `R`, `partialSum s` is `(R, k)`-regular if and only if `s` is
  `(R, k)`-regular (`PaperLib.Computability.isKRegular_partialSum_iff` and
  `PaperLib.Computability.isKRegular_partialSum`).

## Main declarations

- `PaperLib.Computability.partialSum`, `PaperLib.Computability.partialSum_def`,
  `PaperLib.Computability.partialSum_zero`, `PaperLib.Computability.partialSum_succ`,
  `PaperLib.Computability.partialSum_succ_sub_self`: partial-sum operator on `ℕ → M` and basic
  telescoping identities.
- `PaperLib.Computability.isKRegular_partialSum`,
  `PaperLib.Computability.isKRegular_partialSum_iff`: closure of `(R, k)`-regular sequences under
  partial sums and equivalence via first differences over a left-Noetherian ring.

## References

- J.-P. Allouche and J. Shallit, *The ring of $k$-regular sequences*, Theoretical Computer Science
  **98** (1992), 163–197, `doi:10.1016/0304-3975(92)90001-v`.
- J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*,
  Cambridge University Press, Cambridge, 2003, `doi:10.1017/cbo9780511546563`.
-/

public section

namespace PaperLib.Computability

open TauCeti

/-! ### Partial-sum operator -/

section PartialSumDef

variable {M : Type*} [AddCommMonoid M]

/-- The partial-sum sequence `partialSum s n = ∑ j ∈ Finset.range n, s j` associated to
`s : ℕ → M`. -/
def partialSum (s : ℕ → M) (n : ℕ) : M :=
  ∑ j ∈ Finset.range n, s j

/-- Definitional unfolding of `PaperLib.Computability.partialSum`. -/
theorem partialSum_def (s : ℕ → M) (n : ℕ) :
    partialSum s n = ∑ j ∈ Finset.range n, s j := by
  rfl

/-- At `n = 0`, the partial sum is `0`. -/
@[simp, grind =]
theorem partialSum_zero (s : ℕ → M) : partialSum s 0 = 0 := by
  simp [partialSum_def]

/-- Recurrence step for `Computability.partialSum`. -/
@[simp, grind =]
theorem partialSum_succ (s : ℕ → M) (n : ℕ) :
    partialSum s (n + 1) = partialSum s n + s n := by
  simp [partialSum_def, Finset.sum_range_succ]

/-- Recovering `s n` as the first difference of `partialSum s` in an additive group. -/
theorem partialSum_succ_sub_self {G : Type*} [AddCommGroup G] (s : ℕ → G) (n : ℕ) :
    partialSum s (n + 1) - partialSum s n = s n := by
  simp

end PartialSumDef

/-! ### Partial-sum closure for `(R, k)`-regular sequences -/

section PartialSumClosure

private def partialSumLinearMap (R : Type*) [Ring R] {M : Type*} [AddCommGroup M] [Module R M] :
    (ℕ → M) →ₗ[R] (ℕ → M) where
  toFun := partialSum
  map_add' b₁ b₂ := by
    funext n
    simp [partialSum_def, Finset.sum_add_distrib]
  map_smul' c b := by
    funext n
    simp [partialSum_def, Finset.smul_sum]

private lemma partialSum_mul_add {M : Type*} [AddCommMonoid M] (b : ℕ → M)
    {k r : ℕ} (hr : r < k) (n : ℕ) :
    partialSum b (k * n + r) =
      (∑ i ∈ Finset.range k, partialSum (fun m ↦ b (k * m + i)) n) +
        ∑ i ∈ Finset.range r, b (k * n + i) := by
  have : 0 < k := by omega
  induction r with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : k * (n + 1) = k * n + k := by ring
      rw [hsplit]
      have hstep : ∀ t ≤ k,
          partialSum b (k * n + t) = partialSum b (k * n) + ∑ i ∈ Finset.range t, b (k * n + i) :=
        fun t _ ↦ by
          induction t with
          | zero => simp
          | succ t iht =>
            rw [← Nat.add_assoc, partialSum_succ, iht (by omega), Finset.sum_range_succ, add_assoc]
      rw [hstep k le_rfl, ih]
      simp only [partialSum_succ, Finset.sum_add_distrib]
  | succ r ih =>
    rw [← Nat.add_assoc, partialSum_succ, ih (by omega), Finset.sum_range_succ, add_assoc]

variable {R : Type*} [Ring R] [IsNoetherianRing R] {M : Type*} [AddCommGroup M] [Module R M]
variable {k : ℕ}

/-- **Allouche–Shallit partial-sum closure**: over a left-Noetherian ring `R`, the partial-sum
sequence `n ↦ ∑ j ∈ Finset.range n, s j` of an `(R, k)`-regular sequence `s : ℕ → M` is
`(R, k)`-regular. -/
theorem isKRegular_partialSum {s : ℕ → M} (hs : IsKRegular R k s) :
    IsKRegular R k (partialSum s) := by
  rcases eq_or_ne k 0 with rfl | _
  · refine isKRegular_of_finite_kernel
      ((Set.finite_singleton (partialSum s)).subset fun b hb ↦ ?_)
    rw [mem_kernel] at hb
    obtain ⟨e, r, hr, rfl⟩ := hb
    cases e with
    | zero =>
      obtain rfl : r = 0 := by simpa using hr
      simp
    | succ e => simp at hr
  · obtain ⟨N, hNFG, hsN, hNcl⟩ := isKRegular_iff_exists_submodule_fg.mp hs
    let S := partialSumLinearMap R (M := M)
    refine isKRegular_iff_exists_submodule_fg.mpr
      ⟨N.map S ⊔ N, (hNFG.map S).sup hNFG, Submodule.mem_sup_left (Submodule.mem_map_of_mem hsN),
        ?_⟩
    intro g hg d hd
    obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := Submodule.mem_sup.mp hg
    obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hg₁
    have hsplit : (fun n ↦ (S b + g₂) (k * n + d)) =
        (fun n ↦ S b (k * n + d)) + (fun n ↦ g₂ (k * n + d)) := rfl
    rw [hsplit]
    have hg₂_mem : (fun n ↦ g₂ (k * n + d)) ∈ N.map S ⊔ N :=
      Submodule.mem_sup_right (hNcl g₂ hg₂ d hd)
    have hSb_eq : (fun n ↦ S b (k * n + d)) =
        (∑ i ∈ Finset.range k, S (fun m ↦ b (k * m + i))) +
          ∑ i ∈ Finset.range d, (fun m ↦ b (k * m + i)) := by
      funext n
      simpa [S, partialSumLinearMap, Finset.sum_apply] using partialSum_mul_add b hd n
    have hsum1 : (∑ i ∈ Finset.range k, S (fun m ↦ b (k * m + i))) ∈ N.map S :=
      Submodule.sum_mem _ fun i hi ↦
        Submodule.mem_map_of_mem (hNcl b hb i (Finset.mem_range.mp hi))
    have hsum2 : (∑ i ∈ Finset.range d, (fun m ↦ b (k * m + i))) ∈ N :=
      Submodule.sum_mem _ fun i hi ↦
        hNcl b hb i (lt_trans (Finset.mem_range.mp hi) hd)
    have hSb_mem : (fun n ↦ S b (k * n + d)) ∈ N.map S ⊔ N := by
      rw [hSb_eq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hsum1) (Submodule.mem_sup_right hsum2)
    exact Submodule.add_mem _ hSb_mem hg₂_mem

/-- Over a left-Noetherian ring `R`, `partialSum s` is `(R, k)`-regular if and only if `s` is
`(R, k)`-regular. -/
theorem isKRegular_partialSum_iff {s : ℕ → M} :
    IsKRegular R k (partialSum s) ↔ IsKRegular R k s := by
  refine ⟨fun h ↦ ?_, fun h ↦ isKRegular_partialSum h⟩
  have hs : s = (fun n ↦ partialSum s (n + 1)) - partialSum s := by
    funext n
    simp
  rw [hs]
  exact h.comp_add_one_of_isNoetherianRing.sub_of_isNoetherianRing h

end PartialSumClosure

end PaperLib.Computability
