module

public import PaperLib.Order.Partition.Coarsening
public import PaperLib.Order.Partition.TwoRowCategory
public import PaperLib.Combinatorics.Enumerative.Twelvefold

/-!
# Kernel Partitions and Fiberwise Enumeration

Kernel-partition invariance under postcomposition by injective maps, falling-factorial fiber counts
for tuples taking values in an arbitrary finite subset, Stirling-number collapse of sums depending
only on part counts, and fiberwise falling-factorial power decompositions.

## Main declarations

- `Finpartition.ker_comp_injective`, `Finpartition.ker_comp_coe`: invariance of `Finpartition.ker`
  under postcomposition with an injective map or subtype coercion.
- `Finpartition.card_filter_ker_finset_eq`: count `(#T).descFactorial #τ.parts` of tuples
  `s : ι → α` taking values in `T : Finset α` whose kernel partition equals `τ`.
- `Finpartition.sum_comp_card_parts`, `Finpartition.sum_comp_card_parts_mul`,
  `Finpartition.sum_comp_card_parts_fin`: fiberwise collapse of sums over
  `Finpartition (Finset.univ : Finset ι)` depending only on `#τ.parts` into Stirling sums of the
  second kind over `AddCommMonoid` and `Semiring` targets.
- `Finpartition.card_pow_eq_sum_descFactorial`, `Finpartition.finset_card_pow_eq_sum_descFactorial`,
  `Finpartition.natCast_pow_eq_sum_descFactorial`: fiberwise power identities equating
  `n ^ Fintype.card ι` (and `(#T) ^ Fintype.card ι`, `(n : R) ^ Fintype.card ι`) to the sum of
  falling factorials over all kernel partitions.
- `Finpartition.exists_ker_finset_card_witness`: concrete non-vacuity witness on `Fin 3` and
  `{0, 1, 2, 3} : Finset ℕ`.
-/

public section

open Finset

namespace Finpartition

section KernelInvariance

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] [DecidableEq β]

/-- Postcomposing a tuple `s : ι → α` with an injective function `g : α → β` preserves its
kernel partition `ker s`. -/
theorem ker_comp_injective {g : α → β} (hg : Function.Injective g) (s : ι → α) :
    ker (g ∘ s) = ker s := by
  refine ext_of_part fun i _ ↦ ?_
  ext j
  simp only [mem_part_ker_iff, Function.comp_apply, hg.eq_iff]

/-- Postcomposing a subtype-valued tuple `s : ι → Subtype p` with the subtype coercion preserves
its kernel partition `ker s`. -/
theorem ker_comp_coe {p : α → Prop} (s : ι → Subtype p) :
    ker (fun i ↦ (s i : α)) = ker s :=
  ker_comp_injective Subtype.coe_injective s

end KernelInvariance

section FinsetFiberCount

/-- For any finite set `T : Finset α` and partition `τ` of `Finset.univ : Finset ι`, the number of
tuples `s : ι → α` taking values in `T` with exact kernel partition `ker s = τ` equals the falling
factorial `(#T).descFactorial #τ.parts`. -/
theorem card_filter_ker_finset_eq {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (T : Finset α) (τ : Finpartition (univ : Finset ι)) :
    #((Fintype.piFinset fun _ : ι ↦ T).filter fun s ↦ ker s = τ) =
      (#T).descFactorial #τ.parts := by
  have hbij :
      #(univ.filter fun s : ι → T ↦ ker s = τ) =
        #((Fintype.piFinset fun _ : ι ↦ T).filter fun s ↦ ker s = τ) := by
    refine card_bij (fun s _ i ↦ (s i : α)) (fun s hs ↦ ?_) (fun s₁ _ s₂ _ h ↦ ?_)
      (fun s hs ↦ ?_)
    · rw [mem_filter] at hs ⊢
      exact ⟨Fintype.mem_piFinset.2 fun i ↦ (s i).2, (ker_comp_coe s).trans hs.2⟩
    · ext i
      exact congrFun h i
    · rw [mem_filter] at hs
      refine ⟨fun i ↦ ⟨s i, Fintype.mem_piFinset.1 hs.1 i⟩, ?_, rfl⟩
      rw [mem_filter]
      exact ⟨mem_univ _, (ker_comp_coe (fun i ↦ ⟨s i, Fintype.mem_piFinset.1 hs.1 i⟩)).symm.trans
        hs.2⟩
  rw [← hbij, PaperLib.Finpartition.card_filter_ker_eq, Fintype.card_coe]

end FinsetFiberCount

section PartCountCollapse

/-- Summing a function `f #τ.parts` depending only on the block count `#τ.parts` over all finite
partitions `τ` of `Finset.univ : Finset ι` collapses to the Stirling sum
`∑ j ∈ Finset.range (Fintype.card ι + 1), (Fintype.card ι).stirlingSecond j • f j`. -/
theorem sum_comp_card_parts {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (f : ℕ → M) :
    ∑ τ : Finpartition (univ : Finset ι), f #τ.parts =
      ∑ j ∈ range (Fintype.card ι + 1), (Fintype.card ι).stirlingSecond j • f j := by
  have hmaps : ∀ τ ∈ (univ : Finset (Finpartition (univ : Finset ι))),
      #τ.parts ∈ range (Fintype.card ι + 1) := fun τ _ ↦
    mem_range.2 (Nat.lt_succ_of_le (τ.card_parts_le_card.trans_eq card_univ))
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_congr rfl fun τ hτ ↦ congrArg f (mem_filter.1 hτ).2,
    sum_const, card_filter_card_parts_eq, card_univ]

/-- Semiring multiplication form of `Finpartition.sum_comp_card_parts`, expressing
`∑ τ, f #τ.parts` as `∑ j, ((Fintype.card ι).stirlingSecond j : R) * f j`. -/
theorem sum_comp_card_parts_mul {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (f : ℕ → R) :
    ∑ τ : Finpartition (univ : Finset ι), f #τ.parts =
      ∑ j ∈ range (Fintype.card ι + 1), ((Fintype.card ι).stirlingSecond j : R) * f j := by
  rw [sum_comp_card_parts]
  simp only [nsmul_eq_mul]

/-- Specialization of `Finpartition.sum_comp_card_parts` to `Fin k`. -/
theorem sum_comp_card_parts_fin {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∑ τ : Finpartition (univ : Finset (Fin k)), f #τ.parts =
      ∑ j ∈ range (k + 1), k.stirlingSecond j • f j := by
  simpa only [Fintype.card_fin] using sum_comp_card_parts (ι := Fin k) f

end PartCountCollapse

section PowerDecompositions

/-- Fiberwise falling-factorial power decomposition: `n ^ Fintype.card ι` equals the sum of
`n.descFactorial #τ.parts` over all finite partitions `τ` of `Finset.univ : Finset ι`. -/
theorem card_pow_eq_sum_descFactorial {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) :
    n ^ Fintype.card ι =
      ∑ τ : Finpartition (univ : Finset ι), n.descFactorial #τ.parts := by
  calc
    n ^ Fintype.card ι
      = Fintype.card (ι → Fin n) := by rw [Fintype.card_fun, Fintype.card_fin]
    _ = ∑ _s : ι → Fin n, (1 : ℕ) := by simp
    _ = ∑ τ : Finpartition (univ : Finset ι),
          ∑ _s : ι → Fin n with ker _s = τ, (1 : ℕ) :=
        sum_univ_ker (fun _ ↦ (1 : ℕ))
    _ = ∑ τ : Finpartition (univ : Finset ι), n.descFactorial #τ.parts := by
        refine sum_congr rfl fun τ _ ↦ ?_
        rw [sum_const, smul_eq_mul, mul_one, PaperLib.Finpartition.card_filter_ker_eq,
          Fintype.card_fin]

/-- Finset cardinality version of `Finpartition.card_pow_eq_sum_descFactorial`. -/
theorem finset_card_pow_eq_sum_descFactorial {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset α) :
    (#T) ^ Fintype.card ι =
      ∑ τ : Finpartition (univ : Finset ι), (#T).descFactorial #τ.parts :=
  card_pow_eq_sum_descFactorial #T

/-- Semiring cast version of `Finpartition.card_pow_eq_sum_descFactorial`. -/
theorem natCast_pow_eq_sum_descFactorial {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] (n : ℕ) :
    (n : R) ^ Fintype.card ι =
      ∑ τ : Finpartition (univ : Finset ι), (n.descFactorial #τ.parts : R) := by
  have h := congrArg (Nat.cast (R := R)) (card_pow_eq_sum_descFactorial (ι := ι) n)
  simpa only [Nat.cast_pow, Nat.cast_sum] using h

end PowerDecompositions

/-- Concrete non-vacuity witness on `Fin 3` and `({0, 1, 2, 3} : Finset ℕ)`, exhibiting a
`2`-block partition `τ` with `12` exact-kernel tuples and verifying the power decomposition
`4 ^ 3 = ∑ κ, Nat.descFactorial 4 #κ.parts`. -/
theorem exists_ker_finset_card_witness :
    ∃ τ : Finpartition (univ : Finset (Fin 3)),
      #τ.parts = 2 ∧
        #((Fintype.piFinset fun _ : Fin 3 ↦ ({0, 1, 2, 3} : Finset ℕ)).filter
          fun s ↦ ker s = τ) = 12 ∧
        (4 : ℕ) ^ 3 =
          ∑ κ : Finpartition (univ : Finset (Fin 3)), (4 : ℕ).descFactorial #κ.parts := by
  let Q : Finpartition (univ : Finset (Fin 3)) := ⊥
  have h0 : ({0} : Finset (Fin 3)) ∈ Q.parts := mem_bot_iff.mpr ⟨0, mem_univ 0, rfl⟩
  have h1 : ({1} : Finset (Fin 3)) ∈ Q.parts := mem_bot_iff.mpr ⟨1, mem_univ 1, rfl⟩
  have hne : ({0} : Finset (Fin 3)) ≠ {1} := by decide
  let τ : Finpartition (univ : Finset (Fin 3)) := Q.mergeParts h0 h1
  have hτ : #τ.parts = 2 := by
    have hmerge := Q.card_parts_mergeParts_add_one h0 h1 hne
    have hbot : #Q.parts = 3 := by
      rw [card_bot (univ : Finset (Fin 3)), card_univ, Fintype.card_fin]
    change #τ.parts + 1 = #Q.parts at hmerge
    omega
  refine ⟨τ, hτ, ?_, ?_⟩
  · have hT : #({0, 1, 2, 3} : Finset ℕ) = 4 := by decide
    rw [card_filter_ker_finset_eq, hT, hτ]
    decide
  · simpa only [Fintype.card_fin] using card_pow_eq_sum_descFactorial (ι := Fin 3) 4

end Finpartition
