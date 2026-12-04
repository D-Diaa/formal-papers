module

public import TauCeti.Combinatorics.Young.Kostka
public import PaperLib.Combinatorics.GaleRyser.Basic
public import Mathlib.Order.WellQuasiOrder

import PaperLib.Combinatorics.GaleRyser.Realization
import PaperLib.Combinatorics.Young.DominanceKostka
import PaperLib.Order.WellQuasiOrder.Higman
import PaperLib.Order.WellQuasiOrder.Basic
import PaperLib.Order.WellQuasiOrder.MultisetDickson
import TauCeti.Data.Multiset.Rel
import TauCeti.Combinatorics.Young.Partitions
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Order.Minimal
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Parikh Abelianization, Gale--Ryser Partition Realization, Kostka Positivity, and Subbag WQO

This module develops four combinatorial interfaces centered on `Multiset` content vectors,
integer partitions, semistandard Young tableaux, and multiset well-quasi-orders under standard
Lean axioms.

## Main declarations

* **Parikh abelianization**: `parikhContent`, `list_additive_factors_uniquely_through_multiset`,
  `parikhContent_factors_uniquely_through_multiset`, `freeMonoidAbelianize`,
  `freeMonoidAbelianize_factors_uniquely_through_multiset`, `freeAddMonoidAbelianize`,
  `freeMonoid_parikhContent_factors_uniquely`.
* **Gale--Ryser realization**: `partitionPartFn`, `IsPartitionSubsetMultiset`,
  `galeRyser_zeroOneMatrix_iff_subsetMultiset`, `galeRyser_zeroOneMatrix_iff_conjugate_dominates`,
  `galeRyser_zeroOneMatrix_iff_dominanceConj`, `galeRyser_subsetMultiset_iff_dominanceConj`.
* **Kostka positivity**: `ssytEntryMultiset`, `partitionContentMultiset`,
  `kostkaNumber_eq_card_ssyt_multisetContent`, `exists_ssyt_multisetContent_iff_dominanceOrder`,
  `kostkaNumber_pos_iff_dominanceOrder`.
* **Higman subbag WQO**: `MultisetSubbag`, `MultisetSubbagStrict`,
  `multisetSubbag_iff_exists_sublistForall₂`, `multisetSubbag_antisymm`,
  `wellQuasiOrdered_multisetSubbag`, `wellFounded_multisetSubbagStrict`,
  `multisetSubbag_higmanOrdered_wfStrict`, `multisetSubbag_finite_eq_wqo`.
-/

public section

namespace PaperLib.Data.Multiset

/-! ### Section 1: Parikh abelianization and multiset content vectors -/

section Parikh

variable {α β M : Type*}

/-- The Parikh content vector of a word `w : List α`, recording the multiplicity of each symbol
as a finitely supported function `α →₀ ℕ` via `(w : Multiset α).toFinsupp`. -/
def parikhContent [DecidableEq α] (w : List α) : α →₀ ℕ := (w : Multiset α).toFinsupp

/-- Unapplied equational characterization of `parikhContent`. -/
theorem parikhContent_def [DecidableEq α] :
    (parikhContent : List α → (α →₀ ℕ)) = fun (w : List α) ↦ (w : Multiset α).toFinsupp := by
  unfold parikhContent; rfl

/-- Applied equational link between `parikhContent w` and `Multiset.toFinsupp`. -/
theorem parikhContent_eq_toFinsupp [DecidableEq α] (w : List α) :
    parikhContent w = (w : Multiset α).toFinsupp := by
  unfold parikhContent; rfl

/-- The Parikh vector of the empty word is `0`. -/
@[simp]
theorem parikhContent_nil [DecidableEq α] : parikhContent ([] : List α) = 0 := by
  simp [parikhContent_eq_toFinsupp]

/-- Prepending a letter `a` adds `Finsupp.single a 1` to the Parikh vector. -/
@[simp]
theorem parikhContent_cons [DecidableEq α] (a : α) (w : List α) :
    parikhContent (a :: w) = Finsupp.single a 1 + parikhContent w := by
  rw [parikhContent_eq_toFinsupp, parikhContent_eq_toFinsupp, ← Multiset.cons_coe,
    ← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]

/-- The Parikh vector of a one-letter word `[a]` is `Finsupp.single a 1`. -/
theorem parikhContent_singleton [DecidableEq α] (a : α) :
    parikhContent ([a] : List α) = Finsupp.single a 1 := by simp

/-- The Parikh vector converts list concatenation into pointwise addition. -/
@[simp]
theorem parikhContent_append [DecidableEq α] (u v : List α) :
    parikhContent (u ++ v) = parikhContent u + parikhContent v := by
  simp [parikhContent_eq_toFinsupp, ← Multiset.coe_add]

/-- Evaluating `parikhContent w` at `a : α` returns the multiplicity `w.count a`. -/
@[simp]
theorem parikhContent_apply [DecidableEq α] (w : List α) (a : α) :
    parikhContent w a = w.count a := by
  rw [parikhContent_eq_toFinsupp, Multiset.toFinsupp_apply, Multiset.coe_count]

/-- The total mass of `parikhContent w` equals the word length `w.length`. -/
@[simp]
theorem parikhContent_sum_eq_length [DecidableEq α] (w : List α) :
    (parikhContent w).sum (fun _ ↦ id) = w.length := by
  rw [parikhContent_eq_toFinsupp, Multiset.toFinsupp_sum_eq, Multiset.coe_card]

/-- Converting `parikhContent w` back to a multiset recovers `(w : Multiset α)`. -/
@[simp]
theorem parikhContent_toMultiset [DecidableEq α] (w : List α) :
    (parikhContent w).toMultiset = (w : Multiset α) :=
  Multiset.toFinsupp_toMultiset (w : Multiset α)

/-- The support of `parikhContent w` is `w.toFinset`. -/
@[simp]
theorem parikhContent_support [DecidableEq α] (w : List α) :
    (parikhContent w).support = w.toFinset := by simp [parikhContent_eq_toFinsupp]

/-- Two words have identical Parikh vectors iff they define the same multiset. -/
theorem parikhContent_eq_iff_multiset_eq [DecidableEq α] {u v : List α} :
    parikhContent u = parikhContent v ↔ (u : Multiset α) = (v : Multiset α) := by
  rw [parikhContent_eq_toFinsupp, parikhContent_eq_toFinsupp]
  exact Multiset.toFinsupp.injective.eq_iff

/-- Two words have identical Parikh vectors iff they are permutations of one another. -/
theorem parikhContent_eq_iff_perm [DecidableEq α] {u v : List α} :
    parikhContent u = parikhContent v ↔ u.Perm v :=
  parikhContent_eq_iff_multiset_eq.trans Multiset.coe_eq_coe

/-- Reindexing the alphabet by an equivalence `e : α ≃ β` commutes with `parikhContent`. -/
theorem parikhContent_domCongr [DecidableEq α] [DecidableEq β] (e : α ≃ β) (w : List α) :
    Finsupp.domCongr e (parikhContent w) = parikhContent (w.map e) := by
  refine Finsupp.ext fun b ↦ ?_
  rw [Finsupp.domCongr_apply, ← e.apply_symm_apply b, Finsupp.equivMapDomain_apply]
  simp only [parikhContent_apply, Equiv.symm_apply_apply,
    List.count_map_of_injective w e e.injective]

private lemma list_additive_eq_sum_map [AddCommMonoid M] (h : List α → M)
    (h_nil : h [] = 0) (h_append : ∀ u v : List α, h (u ++ v) = h u + h v) (w : List α) :
    h w = (w.map fun a ↦ h [a]).sum := by
  induction w with
  | nil => simp [h_nil]
  | cons a t ih => rw [← List.singleton_append, h_append [a] t, ih]; simp

/-- Universal property of `Multiset α` for list-additive maps into an `AddCommMonoid`:
every additive map `h : List α → M` factors uniquely through `((↑·) : List α → Multiset α)`. -/
theorem list_additive_factors_uniquely_through_multiset [AddCommMonoid M] (h : List α → M)
    (h_nil : h [] = 0) (h_append : ∀ u v : List α, h (u ++ v) = h u + h v) :
    ∃! φ : Multiset α →+ M, ∀ w : List α, φ (w : Multiset α) = h w := by
  let φ : Multiset α →+ M :=
    { toFun := fun s ↦ (s.map fun a ↦ h [a]).sum
      map_zero' := by simp
      map_add' := fun s t ↦ by simp }
  refine ⟨φ, fun w ↦ ?_, fun ψ hψ ↦ ?_⟩
  · change ((w : Multiset α).map fun a ↦ h [a]).sum = h w
    simp [list_additive_eq_sum_map h h_nil h_append w]
  · refine AddMonoidHom.ext fun s ↦ Multiset.induction_on s (by simp) fun a t ih ↦ ?_
    have ha : ({a} : Multiset α) = ([a] : List α) := rfl
    rw [← Multiset.singleton_add, map_add, map_add, ih, ha, hψ [a]]
    change h [a] + φ t = (({a} : Multiset α).map fun x ↦ h [x]).sum + φ t
    simp

/-- Universal factorization of additive list maps through the Parikh content vector
`parikhContent w = (w : Multiset α).toFinsupp`. -/
theorem parikhContent_factors_uniquely_through_multiset [DecidableEq α] [AddCommMonoid M]
    (h : List α → M) (h_nil : h [] = 0) (h_append : ∀ u v : List α, h (u ++ v) = h u + h v) :
    ∃! φ : (α →₀ ℕ) →+ M, ∀ w : List α, φ (parikhContent w) = h w := by
  obtain ⟨ψ, hψ_eq, hψ_uniq⟩ :=
    list_additive_factors_uniquely_through_multiset h h_nil h_append
  let φ : (α →₀ ℕ) →+ M := ψ.comp Finsupp.toMultiset
  refine ⟨φ, fun w ↦ ?_, fun φ' hφ' ↦ ?_⟩
  · simpa [φ, parikhContent_eq_toFinsupp] using hψ_eq w
  · have hcomp : φ'.comp (Multiset.toFinsupp : Multiset α ≃+ (α →₀ ℕ)).toAddMonoidHom = ψ :=
      hψ_uniq _ fun w ↦ by simpa [parikhContent_eq_toFinsupp] using hφ' w
    refine AddMonoidHom.ext fun f ↦ ?_
    calc
      φ' f = φ' (Multiset.toFinsupp f.toMultiset) := by simp
      _ = ψ f.toMultiset := DFunLike.congr_fun hcomp f.toMultiset
      _ = φ f := by simp [φ]

/-- Canonical abelianization homomorphism `FreeMonoid α →* Multiplicative (Multiset α)`. -/
def freeMonoidAbelianize (α : Type*) : FreeMonoid α →* Multiplicative (Multiset α) :=
  FreeMonoid.lift fun a ↦ Multiplicative.ofAdd ({a} : Multiset α)

/-- Unapplied definition of `freeMonoidAbelianize`. -/
theorem freeMonoidAbelianize_def (α : Type*) :
    freeMonoidAbelianize α = FreeMonoid.lift fun a ↦ Multiplicative.ofAdd ({a} : Multiset α) := by
  unfold freeMonoidAbelianize; rfl

/-- Evaluation of `freeMonoidAbelianize` on a generator `FreeMonoid.of a`. -/
@[simp]
theorem freeMonoidAbelianize_of (α : Type*) (a : α) :
    freeMonoidAbelianize α (FreeMonoid.of a) = Multiplicative.ofAdd ({a} : Multiset α) := by
  rw [freeMonoidAbelianize_def, FreeMonoid.lift_eval_of]

/-- Evaluation of `freeMonoidAbelianize` on `FreeMonoid.ofList w` is the multiset `(w : Multiset α)`
viewed in `Multiplicative (Multiset α)`. -/
@[simp]
theorem freeMonoidAbelianize_ofList (α : Type*) (w : List α) :
    freeMonoidAbelianize α (FreeMonoid.ofList w) = Multiplicative.ofAdd (w : Multiset α) := by
  induction w with
  | nil => rw [FreeMonoid.ofList_nil, map_one]; rfl
  | cons a t ih =>
    rw [FreeMonoid.ofList_cons, map_mul, freeMonoidAbelianize_of, ih, ← ofAdd_add]
    simp [Multiset.singleton_add, Multiset.cons_coe]

/-- Two elements of `FreeMonoid α` have the same abelianization iff their lists are permutations. -/
theorem freeMonoidAbelianize_eq_iff_perm {x y : FreeMonoid α} :
    freeMonoidAbelianize α x = freeMonoidAbelianize α y ↔ x.toList.Perm y.toList := by
  have hx : x = FreeMonoid.ofList x.toList := (FreeMonoid.ofList_toList x).symm
  have hy : y = FreeMonoid.ofList y.toList := (FreeMonoid.ofList_toList y).symm
  conv_lhs => rw [hx, hy, freeMonoidAbelianize_ofList, freeMonoidAbelianize_ofList]
  rw [Multiplicative.ofAdd.injective.eq_iff, Multiset.coe_eq_coe]

/-- Universal property of `freeMonoidAbelianize`: every monoid homomorphism from `FreeMonoid α`
into a commutative monoid `M` factors uniquely through `Multiplicative (Multiset α)`. -/
theorem freeMonoidAbelianize_factors_uniquely_through_multiset {M : Type*} [CommMonoid M]
    (h : FreeMonoid α →* M) :
    ∃! φ : Multiplicative (Multiset α) →* M, φ.comp (freeMonoidAbelianize α) = h := by
  let φ : Multiplicative (Multiset α) →* M :=
    { toFun := fun s ↦ (s.toAdd.map fun a ↦ h (FreeMonoid.of a)).prod
      map_one' := by simp
      map_mul' := fun s t ↦ by simp [Multiset.prod_add] }
  have hcomp : φ.comp (freeMonoidAbelianize α) = h := FreeMonoid.hom_eq fun a ↦ by
    rw [MonoidHom.comp_apply, freeMonoidAbelianize_of]
    change ((Multiplicative.ofAdd ({a} : Multiset α)).toAdd.map
      fun x ↦ h (FreeMonoid.of x)).prod = h (FreeMonoid.of a)
    simp
  refine ⟨φ, hcomp, fun ψ hψ ↦ MonoidHom.ext fun s ↦ ?_⟩
  have hs : s = freeMonoidAbelianize α (FreeMonoid.ofList s.toAdd.toList) := by
    rw [freeMonoidAbelianize_ofList, Multiset.coe_toList]; rfl
  rw [hs, ← MonoidHom.comp_apply, hψ, ← hcomp, MonoidHom.comp_apply]

/-- Canonical additive abelianization homomorphism `FreeAddMonoid α →+ Multiset α`. -/
def freeAddMonoidAbelianize (α : Type*) : FreeAddMonoid α →+ Multiset α :=
  FreeAddMonoid.lift fun a ↦ ({a} : Multiset α)

/-- Unapplied definition of `freeAddMonoidAbelianize`. -/
theorem freeAddMonoidAbelianize_def (α : Type*) :
    freeAddMonoidAbelianize α = FreeAddMonoid.lift fun a ↦ ({a} : Multiset α) := by
  unfold freeAddMonoidAbelianize; rfl

/-- Evaluation of `freeAddMonoidAbelianize` on a generator `FreeAddMonoid.of a`. -/
@[simp]
theorem freeAddMonoidAbelianize_of (α : Type*) (a : α) :
    freeAddMonoidAbelianize α (FreeAddMonoid.of a) = ({a} : Multiset α) := by
  rw [freeAddMonoidAbelianize_def, FreeAddMonoid.lift_eval_of]

/-- Evaluation of `freeAddMonoidAbelianize` on `FreeAddMonoid.ofList w`. -/
@[simp]
theorem freeAddMonoidAbelianize_ofList (α : Type*) (w : List α) :
    freeAddMonoidAbelianize α (FreeAddMonoid.ofList w) = (w : Multiset α) := by
  induction w with
  | nil => simp [FreeAddMonoid.ofList_nil]
  | cons a t ih =>
    rw [FreeAddMonoid.ofList_cons, map_add, freeAddMonoidAbelianize_of, ih,
      Multiset.singleton_add, Multiset.cons_coe]

/-- Universal property of `freeAddMonoidAbelianize`: every additive monoid homomorphism from
`FreeAddMonoid α` into an `AddCommMonoid` factors uniquely through `Multiset α`. -/
theorem freeAddMonoidAbelianize_factors_uniquely_through_multiset [AddCommMonoid M]
    (h : FreeAddMonoid α →+ M) :
    ∃! φ : Multiset α →+ M, φ.comp (freeAddMonoidAbelianize α) = h := by
  let φ : Multiset α →+ M :=
    { toFun := fun s ↦ (s.map fun a ↦ h (FreeAddMonoid.of a)).sum
      map_zero' := by simp
      map_add' := fun s t ↦ by simp }
  have hcomp : φ.comp (freeAddMonoidAbelianize α) = h := FreeAddMonoid.hom_eq fun a ↦ by
    rw [AddMonoidHom.comp_apply, freeAddMonoidAbelianize_of]
    change (({a} : Multiset α).map fun x ↦ h (FreeAddMonoid.of x)).sum = h (FreeAddMonoid.of a)
    simp
  refine ⟨φ, hcomp, fun ψ hψ ↦ AddMonoidHom.ext fun s ↦ ?_⟩
  have hs : s = freeAddMonoidAbelianize α (FreeAddMonoid.ofList s.toList) := by
    rw [freeAddMonoidAbelianize_ofList, Multiset.coe_toList]
  rw [hs, ← AddMonoidHom.comp_apply, hψ, ← hcomp, AddMonoidHom.comp_apply]

/-- Universal factorization of `FreeMonoid α →* M` through `Multiplicative (α →₀ ℕ)` via
`parikhContent`. -/
theorem freeMonoid_parikhContent_factors_uniquely [DecidableEq α] {M : Type*} [CommMonoid M]
    (h : FreeMonoid α →* M) :
    ∃! φ : Multiplicative (α →₀ ℕ) →* M,
      ∀ x : FreeMonoid α, φ (Multiplicative.ofAdd (parikhContent x.toList)) = h x := by
  obtain ⟨ψ, hψ_comp, hψ_uniq⟩ := freeMonoidAbelianize_factors_uniquely_through_multiset h
  let φ : Multiplicative (α →₀ ℕ) →* M := ψ.comp (AddMonoidHom.toMultiplicative Finsupp.toMultiset)
  refine ⟨φ, fun x ↦ ?_, fun φ' hφ' ↦ ?_⟩
  · have hx : x = FreeMonoid.ofList x.toList := (FreeMonoid.ofList_toList x).symm
    calc
      φ (Multiplicative.ofAdd (parikhContent x.toList))
          = ψ (freeMonoidAbelianize α (FreeMonoid.ofList x.toList)) := by
            rw [freeMonoidAbelianize_ofList, parikhContent_eq_toFinsupp]; simp [φ]
      _ = h (FreeMonoid.ofList x.toList) := DFunLike.congr_fun hψ_comp _
      _ = h x := by rw [← hx]
  · have hcomp :
        φ'.comp (AddMonoidHom.toMultiplicative
          (Multiset.toFinsupp : Multiset α ≃+ (α →₀ ℕ)).toAddMonoidHom) = ψ :=
      hψ_uniq _ (FreeMonoid.hom_eq fun a ↦ by
        simpa [parikhContent_eq_toFinsupp] using hφ' (FreeMonoid.of a))
    refine MonoidHom.ext fun f ↦ ?_
    have hf : f = Multiplicative.ofAdd f.toAdd.toMultiset.toFinsupp :=
      Multiplicative.toAdd.injective (by simp)
    calc
      φ' f = φ' (Multiplicative.ofAdd f.toAdd.toMultiset.toFinsupp) := by rw [← hf]
      _ = ψ (Multiplicative.ofAdd f.toAdd.toMultiset) := DFunLike.congr_fun hcomp _
      _ = φ f := by simp [φ]

end Parikh

/-! ### Section 2: Partition sorted parts, Gale--Ryser realization, and subset multisets -/

section PartitionGaleRyser

/-- The decreasingly sorted part tuple `Fin μ.parts.card → ℕ` of a partition `μ : n.Partition`. -/
def partitionPartFn {n : ℕ} (μ : n.Partition) : Fin μ.parts.card → ℕ :=
  fun i ↦ (μ.parts.sort (· ≥ ·))[i.1]'(by rw [Multiset.length_sort]; exact i.isLt)

/-- Unapplied definitional equation for `partitionPartFn`. -/
theorem partitionPartFn_def {n : ℕ} (μ : n.Partition) :
    partitionPartFn μ =
      fun i ↦ (μ.parts.sort (· ≥ ·))[i.1]'(by rw [Multiset.length_sort]; exact i.isLt) := by
  unfold partitionPartFn; rfl

/-- Evaluation of `partitionPartFn μ` at `i : Fin μ.parts.card`. -/
theorem partitionPartFn_apply {n : ℕ} (μ : n.Partition) (i : Fin μ.parts.card) :
    partitionPartFn μ i =
      (μ.parts.sort (· ≥ ·))[i.1]'(by rw [Multiset.length_sort]; exact i.isLt) := by
  unfold partitionPartFn; rfl

/-- `partitionPartFn μ i` agrees with the `i`-th row length of `YoungDiagram.ofPartition μ`. -/
theorem partitionPartFn_eq_rowLen {n : ℕ} (μ : n.Partition) (i : Fin μ.parts.card) :
    partitionPartFn μ i = (YoungDiagram.ofPartition μ).rowLen i.1 := by
  rw [YoungDiagram.rowLen_ofPartition, partitionPartFn_apply, List.getD_eq_getElem]

/-- `partitionPartFn μ` is antitone (decreasing). -/
theorem antitone_partitionPartFn {n : ℕ} (μ : n.Partition) : Antitone (partitionPartFn μ) := by
  intro i j hij
  rw [partitionPartFn_eq_rowLen, partitionPartFn_eq_rowLen]
  exact (YoungDiagram.ofPartition μ).rowLen_anti i.1 j.1 hij

/-- Every entry of `partitionPartFn μ` is strictly positive. -/
theorem partitionPartFn_pos {n : ℕ} (μ : n.Partition) (i : Fin μ.parts.card) :
    0 < partitionPartFn μ i :=
  μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem _))

/-- Listing `partitionPartFn μ` via `List.ofFn` recovers `μ.parts.sort (· ≥ ·)`. -/
theorem ofFn_partitionPartFn {n : ℕ} (μ : n.Partition) :
    List.ofFn (partitionPartFn μ) = μ.parts.sort (· ≥ ·) := by
  refine List.ext_getElem (by simp [Multiset.length_sort]) fun i hi _ ↦ ?_
  simp [partitionPartFn_apply]

/-- Mapping `Finset.univ.val` through `partitionPartFn μ` recovers `μ.parts`. -/
theorem map_univ_partitionPartFn {n : ℕ} (μ : n.Partition) :
    Finset.univ.val.map (partitionPartFn μ) = μ.parts := by
  change (List.finRange μ.parts.card).map (partitionPartFn μ) = μ.parts
  rw [← List.ofFn_eq_map, ofFn_partitionPartFn, Multiset.sort_eq]

/-- The entries of `partitionPartFn μ` sum to `n`. -/
@[simp]
theorem sum_partitionPartFn {n : ℕ} (μ : n.Partition) :
    ∑ i : Fin μ.parts.card, partitionPartFn μ i = n := by
  change (Finset.univ.val.map (partitionPartFn μ)).sum = n
  rw [map_univ_partitionPartFn, μ.parts_sum]

private lemma sum_fin_lt_eq_sum_range {m k : ℕ} (hk : k ≤ m) (f : ℕ → ℕ) :
    (∑ i : Fin m with i.1 < k, f i.1) = ∑ j ∈ Finset.range k, f j := by
  refine Finset.sum_bij (fun i _ ↦ i.1) (fun i hi ↦ by simpa using hi)
    (fun i _ j _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_range.mp hj).trans_le hk⟩, by simpa using hj, rfl⟩)
    (fun _ _ ↦ rfl)

/-- For `k ≤ μ.parts.card`, `TauCeti.prefixSum k (partitionPartFn μ)` equals the sum of the first
`k` sorted parts of `μ`. -/
theorem prefixSum_partitionPartFn {n : ℕ} (μ : n.Partition) {k : ℕ} (hk : k ≤ μ.parts.card) :
    TauCeti.prefixSum k (partitionPartFn μ) = ((μ.parts.sort (· ≥ ·)).take k).sum := by
  rw [TauCeti.prefixSum_def]
  have h1 : (∑ i : Fin μ.parts.card with i.1 < k, partitionPartFn μ i) =
      ∑ j ∈ Finset.range k, (YoungDiagram.ofPartition μ).rowLen j := by
    simp_rw [partitionPartFn_eq_rowLen]
    exact sum_fin_lt_eq_sum_range hk _
  rw [h1, YoungDiagram.sum_range_rowLen_eq_card_filter_fst,
    ← YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
    YoungDiagram.rowLens_ofPartition_eq_sort_parts]

/-- The conjugate tuple `Matrix.conjugateTuple μ.parts.card (partitionPartFn lam)` computes the
row lengths of `lam.conjugate`. -/
theorem conjugateTuple_partitionPartFn {n : ℕ} (μ lam : n.Partition) (i : Fin μ.parts.card) :
    Matrix.conjugateTuple μ.parts.card (partitionPartFn lam) i =
      (YoungDiagram.ofPartition lam.conjugate).rowLen i.1 := by
  rw [Matrix.conjugateTuple_apply, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.rowLen_transpose, YoungDiagram.colLen_ofPartition]
  have hcard :
      (Finset.univ.filter fun j : Fin lam.parts.card ↦ i.1 < partitionPartFn lam j).card =
        ((Finset.univ.val.map (partitionPartFn lam)).filter (i.1 < ·)).card := by
    rw [← Finset.card_val, Finset.filter_val, Multiset.filter_map, Multiset.card_map]; rfl
  rw [hcard, map_univ_partitionPartFn]

/-- Prefix sums of `Matrix.conjugateTuple μ.parts.card (partitionPartFn lam)` recover the prefix
sums of the sorted parts of `lam.conjugate`. -/
theorem prefixSum_conjugateTuple_partitionPartFn {n : ℕ} (μ lam : n.Partition) {k : ℕ}
    (hk : k ≤ μ.parts.card) :
    TauCeti.prefixSum k (Matrix.conjugateTuple μ.parts.card (partitionPartFn lam)) =
      ((lam.conjugate.parts.sort (· ≥ ·)).take k).sum := by
  rw [TauCeti.prefixSum_def]
  have h1 : (∑ i : Fin μ.parts.card with i.1 < k,
        Matrix.conjugateTuple μ.parts.card (partitionPartFn lam) i) =
      ∑ j ∈ Finset.range k, (YoungDiagram.ofPartition lam.conjugate).rowLen j := by
    simp_rw [conjugateTuple_partitionPartFn]
    exact sum_fin_lt_eq_sum_range hk _
  rw [h1, YoungDiagram.sum_range_rowLen_eq_card_filter_fst,
    ← YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
    YoungDiagram.rowLens_ofPartition_eq_sort_parts]

/-- Bridge between `Nat.Partition.Dominates` and `Matrix.NatMajorizedBy` on `n`-padded row-length
tuples `Fin n → ℕ`. -/
theorem partition_dominates_iff_natMajorizedBy {n : ℕ} (μ lam : n.Partition) :
    μ.Dominates lam ↔
      Matrix.NatMajorizedBy (fun i : Fin n ↦ (YoungDiagram.ofPartition lam).rowLen i.1)
        (fun i : Fin n ↦ (YoungDiagram.ofPartition μ).rowLen i.1) := by
  have hanti (ξ : n.Partition) :
      Antitone (fun i : Fin n ↦ (YoungDiagram.ofPartition ξ).rowLen i.1) :=
    fun i j hij ↦ (YoungDiagram.ofPartition ξ).rowLen_anti i.1 j.1 hij
  rw [Nat.Partition.dominates_iff_forall_fin,
    Matrix.natMajorizedBy_iff_of_antitone (hanti lam) (hanti μ)]
  have hsum (ξ : n.Partition) : ∑ i : Fin n, (YoungDiagram.ofPartition ξ).rowLen i.1 = n := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (YoungDiagram.ofPartition ξ).rowLen j),
      ← YoungDiagram.card_eq_sum_range_rowLen _
        (by rw [YoungDiagram.colLen_zero_ofPartition]; exact ξ.card_parts_le),
      YoungDiagram.card_ofPartition]
  have hpref (ξ : n.Partition) (k : ℕ) (hk : k ≤ n) :
      TauCeti.prefixSum k (fun i : Fin n ↦ (YoungDiagram.ofPartition ξ).rowLen i.1) =
        ((ξ.parts.sort (· ≥ ·)).take k).sum := by
    rw [TauCeti.prefixSum_def, sum_fin_lt_eq_sum_range hk,
      YoungDiagram.sum_range_rowLen_eq_card_filter_fst,
      ← YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
      YoungDiagram.rowLens_ofPartition_eq_sort_parts]
  refine ⟨fun h ↦ ⟨fun k hk ↦ ?_, by rw [hsum lam, hsum μ]⟩, fun ⟨h, _⟩ k ↦ ?_⟩
  · rw [hpref lam k hk, hpref μ k hk]; exact h ⟨k, Nat.lt_succ_of_le hk⟩
  · rw [← hpref lam k.1 (Nat.lt_succ_iff.mp k.2), ← hpref μ k.1 (Nat.lt_succ_iff.mp k.2)]
    exact h k.1 (Nat.lt_succ_iff.mp k.2)

/-- Bridge between `Nat.Partition.Dominates` and real majorization `TauCeti.MajorizedBy`. -/
theorem partition_dominates_iff_real_majorizedBy {n : ℕ} (μ lam : n.Partition) :
    μ.Dominates lam ↔
      TauCeti.MajorizedBy (fun i : Fin n ↦ ((YoungDiagram.ofPartition lam).rowLen i.1 : ℝ))
        (fun i : Fin n ↦ ((YoungDiagram.ofPartition μ).rowLen i.1 : ℝ)) :=
  (partition_dominates_iff_natMajorizedBy μ lam).trans
    (Matrix.natMajorizedBy_iff_real_majorizedBy _ _)

/-- A multiset `ℳ` of subsets of `Fin μ.parts.card` is a *weight-`μ` partition subset multiset*
for `(μ, lam)` when the multiset of subset cardinalities equals `lam.parts` and each row index
`i` occurs `(partitionPartFn μ i)` times in total across `ℳ`. -/
def IsPartitionSubsetMultiset {n : ℕ} (μ lam : n.Partition)
    (ℳ : Multiset (Finset (Fin μ.parts.card))) : Prop :=
  ℳ.map Finset.card = lam.parts ∧
    ∀ i : Fin μ.parts.card, (ℳ.bind Finset.val).count i = partitionPartFn μ i

/-- Unfolding characterization of `IsPartitionSubsetMultiset`. -/
theorem isPartitionSubsetMultiset_iff {n : ℕ} (μ lam : n.Partition)
    (ℳ : Multiset (Finset (Fin μ.parts.card))) :
    IsPartitionSubsetMultiset μ lam ℳ ↔
      ℳ.map Finset.card = lam.parts ∧
        ∀ i : Fin μ.parts.card, (ℳ.bind Finset.val).count i = partitionPartFn μ i :=
  Iff.rfl

/-- Any weight-`μ` subset multiset for `(μ, lam)` has cardinality `lam.parts.card`. -/
theorem isPartitionSubsetMultiset_card {n : ℕ} {μ lam : n.Partition}
    {ℳ : Multiset (Finset (Fin μ.parts.card))} (h : IsPartitionSubsetMultiset μ lam ℳ) :
    ℳ.card = lam.parts.card := by
  simpa using congrArg Multiset.card h.1

/-- Each subset in a weight-`μ` subset multiset admits a duplicate-free sorted list enumeration
via `Finset.sort`. -/
theorem isPartitionSubsetMultiset_sort_sum_card {n : ℕ} {μ lam : n.Partition}
    {ℳ : Multiset (Finset (Fin μ.parts.card))} (h : IsPartitionSubsetMultiset μ lam ℳ) :
    (ℳ.map fun S : Finset (Fin μ.parts.card) ↦ (S.sort (· ≤ ·)).length).sum = n := by
  have hlen : (ℳ.map fun S : Finset (Fin μ.parts.card) ↦ (S.sort (· ≤ ·)).length) =
      ℳ.map Finset.card := Multiset.map_congr rfl fun S _ ↦ Finset.length_sort (· ≤ ·)
  rw [hlen, h.1, lam.parts_sum]

/-- Equivalence between `(0, 1)`-valued matrices with row sums `partitionPartFn μ` and column sums
`partitionPartFn lam` and weight-`μ` multisets of subsets of `Fin μ.parts.card` of sizes `lam`. -/
theorem galeRyser_zeroOneMatrix_iff_subsetMultiset {n : ℕ} (μ lam : n.Partition) :
    (∃ A : Matrix (Fin μ.parts.card) (Fin lam.parts.card) ℕ,
        A.IsZeroOneValued ∧ A.rowSum = partitionPartFn μ ∧ A.colSum = partitionPartFn lam) ↔
      ∃ ℳ : Multiset (Finset (Fin μ.parts.card)), IsPartitionSubsetMultiset μ lam ℳ := by
  constructor
  · rintro ⟨A, hA, hrow, hcol⟩
    let S (j : Fin lam.parts.card) : Finset (Fin μ.parts.card) :=
      Finset.univ.filter fun i ↦ A i j = 1
    have hA_ite (i : Fin μ.parts.card) (j : Fin lam.parts.card) :
        (if A i j = 1 then 1 else 0) = A i j := by rcases hA i j with h | h <;> simp [h]
    refine ⟨Finset.univ.val.map S, ?_, fun i ↦ ?_⟩
    · rw [Multiset.map_map]; conv_rhs => rw [← map_univ_partitionPartFn lam]
      refine Multiset.map_congr rfl fun j _ ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← hcol, Matrix.colSum_apply, Finset.card_filter]
      exact Finset.sum_congr rfl fun i _ ↦ hA_ite i j
    · rw [Multiset.count_bind, Multiset.map_map]
      have hsum : (Finset.univ.val.map fun j ↦ (S j).val.count i).sum = A.rowSum i := by
        change ∑ j : Fin lam.parts.card, (S j).val.count i = ∑ j : Fin lam.parts.card, A i j
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Multiset.count_eq_of_nodup (S j).nodup]
        simpa [S, Finset.mem_filter] using hA_ite i j
      simpa [Function.comp_def, hrow] using hsum
  · rintro ⟨ℳ, hℳ⟩
    have hLlen : ℳ.toList.length = lam.parts.card := by
      rw [← Multiset.coe_card, Multiset.coe_toList, isPartitionSubsetMultiset_card hℳ]
    let S₀ : Fin lam.parts.card → Finset (Fin μ.parts.card) := fun j ↦ ℳ.toList[j.1]'(by omega)
    let σ : Equiv.Perm (Fin lam.parts.card) := Tuple.sortDesc fun j ↦ (S₀ j).card
    let S : Fin lam.parts.card → Finset (Fin μ.parts.card) := S₀ ∘ σ
    have hS₀_map : Finset.univ.val.map S₀ = ℳ := by
      change ((List.finRange lam.parts.card).map S₀ : Multiset _) = ℳ
      rw [← List.ofFn_eq_map,
        show List.ofFn S₀ = ℳ.toList from
          List.ext_getElem (by simp [hLlen]) fun i _ _ ↦ by simp [S₀],
        Multiset.coe_toList]
    have hS_map : Finset.univ.val.map S = ℳ := by
      rw [← hS₀_map, show S = S₀ ∘ σ from rfl, ← Multiset.map_map]
      have huniv : Finset.univ.val.map σ = Finset.univ.val := by
        change (Finset.univ.map σ.toEmbedding).val = Finset.univ.val
        rw [Finset.map_univ_equiv]
      rw [huniv]
    have hlist_eq : List.ofFn (fun j ↦ (S j).card) = List.ofFn (partitionPartFn lam) := by
      have hperm : (List.ofFn fun j ↦ (S j).card).Perm (List.ofFn (partitionPartFn lam)) := by
        rw [← Multiset.coe_eq_coe, List.ofFn_eq_map, List.ofFn_eq_map,
          ← Multiset.map_coe, ← Multiset.map_coe]
        change Finset.univ.val.map (fun j ↦ (S j).card) = Finset.univ.val.map (partitionPartFn lam)
        rw [(map_univ_partitionPartFn lam).trans hℳ.1.symm, ← hS_map, Multiset.map_map]; rfl
      exact hperm.eq_of_pairwise'
        (Tuple.antitone_sortDesc fun j ↦ (S₀ j).card).sortedGE_ofFn.pairwise
        (antitone_partitionPartFn lam).sortedGE_ofFn.pairwise
    have hScard (j : Fin lam.parts.card) : (S j).card = partitionPartFn lam j := by
      simpa using congrArg (fun l : List ℕ ↦ l[j.1]?) hlist_eq
    let A : Matrix (Fin μ.parts.card) (Fin lam.parts.card) ℕ :=
      Matrix.of fun i j ↦ if i ∈ S j then 1 else 0
    refine ⟨A, fun i j ↦ by simp only [A, Matrix.of_apply]; split_ifs <;> simp, ?_, ?_⟩
    · ext i; rw [Matrix.rowSum_apply, ← hℳ.2 i, ← hS_map, Multiset.count_bind, Multiset.map_map]
      change ∑ j : Fin lam.parts.card, (if i ∈ S j then 1 else 0) =
        ∑ j : Fin lam.parts.card, (S j).val.count i
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Multiset.count_eq_of_nodup (S j).nodup]; rfl
    · ext j; rw [Matrix.colSum_apply, ← hScard j]; simp [A]

private lemma conjugate_card_parts_eq_rowLen_zero {n : ℕ} (lam : n.Partition) :
    lam.conjugate.parts.card = (YoungDiagram.ofPartition lam).rowLen 0 := by
  rw [← YoungDiagram.colLen_zero_ofPartition, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.colLen_transpose]

private lemma forall_partitionPartFn_le_iff_conjugate_card_le {n : ℕ} (μ lam : n.Partition) :
    (∀ j, partitionPartFn lam j ≤ μ.parts.card) ↔ lam.conjugate.parts.card ≤ μ.parts.card := by
  rw [conjugate_card_parts_eq_rowLen_zero]
  by_cases h0 : lam.parts.card = 0
  · have hrow0 : (YoungDiagram.ofPartition lam).rowLen 0 = 0 := by
      rw [YoungDiagram.rowLen_ofPartition,
        show lam.parts.sort (· ≥ ·) = [] from
          List.length_eq_zero_iff.mp (by rw [Multiset.length_sort, h0])]
      simp
    rw [hrow0]
    exact ⟨fun _ ↦ Nat.zero_le _, fun _ j ↦ Fin.elim0 (h0 ▸ j)⟩
  · have hpos : 0 < lam.parts.card := Nat.pos_of_ne_zero h0
    rw [← partitionPartFn_eq_rowLen lam ⟨0, hpos⟩]
    exact ⟨fun h ↦ h ⟨0, hpos⟩, fun h j ↦
      (antitone_partitionPartFn lam (Fin.mk_le_mk.mpr (Nat.zero_le j.1))).trans h⟩

private lemma conjugate_card_parts_le_of_dominates {n : ℕ} {μ lam : n.Partition}
    (hdom : lam.conjugate.Dominates μ) : lam.conjugate.parts.card ≤ μ.parts.card := by
  by_contra hlt
  have htake := Nat.Partition.dominates_iff.mp hdom μ.parts.card
  rw [List.take_of_length_le (by rw [Multiset.length_sort]), Nat.Partition.sum_sort_parts] at htake
  have hdrop_ne : (lam.conjugate.parts.sort (· ≥ ·)).drop μ.parts.card ≠ [] := fun heq ↦ by
    have hlen := congrArg List.length heq
    rw [List.length_drop, Multiset.length_sort, List.length_nil] at hlen; omega
  obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil hdrop_ne
  have hx_pos : 0 < x := lam.conjugate.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp
    (List.mem_of_mem_drop (by rw [hxs]; simp : x ∈ (lam.conjugate.parts.sort (· ≥ ·)).drop _)))
  have hsplit :=
    congrArg List.sum (List.take_append_drop μ.parts.card (lam.conjugate.parts.sort (· ≥ ·)))
  rw [List.sum_append, Nat.Partition.sum_sort_parts, hxs, List.sum_cons] at hsplit; omega

/-- **Gale--Ryser Theorem (dual conjugate dominance form)**: there exists a `{0, 1}`-valued matrix
with row sums `partitionPartFn μ` and column sums `partitionPartFn lam` iff
`lam.conjugate.Dominates μ`. -/
theorem galeRyser_zeroOneMatrix_iff_conjugate_dominates {n : ℕ} (μ lam : n.Partition) :
    (∃ A : Matrix (Fin μ.parts.card) (Fin lam.parts.card) ℕ,
        A.IsZeroOneValued ∧ A.rowSum = partitionPartFn μ ∧ A.colSum = partitionPartFn lam) ↔
      lam.conjugate.Dominates μ := by
  rw [Matrix.exists_isZeroOneValued_antitone_iff (antitone_partitionPartFn μ) (partitionPartFn lam)]
  constructor
  · rintro ⟨hc, hpref, _⟩
    have hcard := (forall_partitionPartFn_le_iff_conjugate_card_le μ lam).mp hc
    rw [Nat.Partition.dominates_iff]; intro k
    rcases le_or_gt k μ.parts.card with hk | hk
    · have hk' := hpref k hk
      rwa [prefixSum_partitionPartFn μ hk, prefixSum_conjugateTuple_partitionPartFn μ lam hk] at hk'
    · rw [List.take_of_length_le (by rw [Multiset.length_sort]; exact hk.le),
        List.take_of_length_le (by rw [Multiset.length_sort]; exact hcard.trans hk.le),
        Nat.Partition.sum_sort_parts, Nat.Partition.sum_sort_parts]
  · intro hdom
    refine ⟨(forall_partitionPartFn_le_iff_conjugate_card_le μ lam).mpr
        (conjugate_card_parts_le_of_dominates hdom), fun k hk ↦ ?_,
      by rw [sum_partitionPartFn, sum_partitionPartFn]⟩
    rw [prefixSum_partitionPartFn μ hk, prefixSum_conjugateTuple_partitionPartFn μ lam hk]
    exact Nat.Partition.dominates_iff.mp hdom k

/-- **Gale--Ryser Theorem (partition conjugate dominance characterization)**: a `{0, 1}`-valued
matrix with row sums `partitionPartFn μ` and column sums `partitionPartFn lam` exists if and only if
`μ.conjugate.Dominates lam`. -/
theorem galeRyser_zeroOneMatrix_iff_dominanceConj {n : ℕ} (μ lam : n.Partition) :
    (∃ A : Matrix (Fin μ.parts.card) (Fin lam.parts.card) ℕ,
        A.IsZeroOneValued ∧ A.rowSum = partitionPartFn μ ∧ A.colSum = partitionPartFn lam) ↔
      μ.conjugate.Dominates lam := by
  rw [galeRyser_zeroOneMatrix_iff_conjugate_dominates]
  calc
    lam.conjugate.Dominates μ ↔ lam.conjugate.Dominates μ.conjugate.conjugate := by
      rw [Nat.Partition.conjugate_conjugate]
    _ ↔ μ.conjugate.Dominates lam := Nat.Partition.conjugate_dominates_conjugate_iff

/-- **Gale--Ryser Theorem (subset-multiset characterization)**: a weight-`μ` multiset of subsets of
`Fin μ.parts.card` with sizes `lam.parts` exists iff `μ.conjugate.Dominates lam`. -/
theorem galeRyser_subsetMultiset_iff_dominanceConj {n : ℕ} (μ lam : n.Partition) :
    (∃ ℳ : Multiset (Finset (Fin μ.parts.card)), IsPartitionSubsetMultiset μ lam ℳ) ↔
      μ.conjugate.Dominates lam :=
  (galeRyser_zeroOneMatrix_iff_subsetMultiset μ lam).symm.trans
    (galeRyser_zeroOneMatrix_iff_dominanceConj μ lam)

end PartitionGaleRyser

/-! ### Section 3: Kostka numbers and multiset-content semistandard Young tableaux -/

section KostkaMultiset

/-- The multiset of entries appearing across all cells of a semistandard Young tableau `T`. -/
def ssytEntryMultiset {D : YoungDiagram} (T : SemistandardYoungTableau D) : Multiset ℕ :=
  D.cells.val.map fun c ↦ T c.1 c.2

/-- Definitional equation for `ssytEntryMultiset`. -/
theorem ssytEntryMultiset_def {D : YoungDiagram} (T : SemistandardYoungTableau D) :
    ssytEntryMultiset T = D.cells.val.map fun c ↦ T c.1 c.2 := by
  unfold ssytEntryMultiset; rfl

/-- The cardinality of `ssytEntryMultiset T` equals the number of boxes `D.card`. -/
@[simp]
theorem card_ssytEntryMultiset {D : YoungDiagram} (T : SemistandardYoungTableau D) :
    (ssytEntryMultiset T).card = D.card := by
  rw [ssytEntryMultiset_def, Multiset.card_map, Finset.card_val, YoungDiagram.card]

/-- The multiplicity of `i : ℕ` in `ssytEntryMultiset T` equals `T.content i`. -/
@[simp]
theorem count_ssytEntryMultiset {D : YoungDiagram} (T : SemistandardYoungTableau D) (i : ℕ) :
    (ssytEntryMultiset T).count i = T.content i := by
  rw [ssytEntryMultiset_def, Multiset.count_map, T.content_apply]
  simp [Finset.card, Finset.filter_val, eq_comm]

/-- `Multiset.toFinsupp` of `ssytEntryMultiset T` is `T.content`. -/
@[simp]
theorem ssytEntryMultiset_toFinsupp {D : YoungDiagram} (T : SemistandardYoungTableau D) :
    (ssytEntryMultiset T).toFinsupp = T.content := by
  refine Finsupp.ext fun i ↦ ?_
  rw [Multiset.toFinsupp_apply, count_ssytEntryMultiset]

/-- The multiset content of a partition `μ : n.Partition`, containing `i` with multiplicity
`(YoungDiagram.ofPartition μ).rowLen i`. -/
def partitionContentMultiset {n : ℕ} (μ : n.Partition) : Multiset ℕ :=
  (YoungDiagram.ofPartition μ).cells.val.map Prod.fst

/-- Definitional equation for `partitionContentMultiset`. -/
theorem partitionContentMultiset_def {n : ℕ} (μ : n.Partition) :
    partitionContentMultiset μ = (YoungDiagram.ofPartition μ).cells.val.map Prod.fst := by
  unfold partitionContentMultiset; rfl

/-- The multiplicity of `i : ℕ` in `partitionContentMultiset μ` equals
`(YoungDiagram.ofPartition μ).rowLen i`. -/
@[simp]
theorem count_partitionContentMultiset {n : ℕ} (μ : n.Partition) (i : ℕ) :
    (partitionContentMultiset μ).count i = (YoungDiagram.ofPartition μ).rowLen i := by
  rw [partitionContentMultiset_def, Multiset.count_map, YoungDiagram.rowLen_eq_card,
    ← Finset.filter_val, Finset.card_val]
  congr 1
  ext c
  simp [YoungDiagram.mem_row_iff, eq_comm]

/-- The cardinality of `partitionContentMultiset μ` equals `n`. -/
@[simp]
theorem card_partitionContentMultiset {n : ℕ} (μ : n.Partition) :
    (partitionContentMultiset μ).card = n := by
  rw [partitionContentMultiset_def, Multiset.card_map, Finset.card_val, ← YoungDiagram.card,
    YoungDiagram.card_ofPartition]

/-- Bind-replicate representation of `partitionContentMultiset μ` over `partitionPartFn μ`. -/
theorem partitionContentMultiset_eq_bind_replicate {n : ℕ} (μ : n.Partition) :
    partitionContentMultiset μ =
      Finset.univ.val.bind
        fun i : Fin μ.parts.card ↦ Multiset.replicate (partitionPartFn μ i) i.1 := by
  refine Multiset.ext.mpr fun k ↦ ?_
  rw [count_partitionContentMultiset, Multiset.count_bind]
  change (YoungDiagram.ofPartition μ).rowLen k =
    ∑ i : Fin μ.parts.card, (Multiset.replicate (partitionPartFn μ i) i.1).count k
  simp_rw [Multiset.count_replicate]
  by_cases hk : k < μ.parts.card
  · have hsing : (∑ i : Fin μ.parts.card, if i.1 = k then partitionPartFn μ i else 0) =
        partitionPartFn μ ⟨k, hk⟩ := by
      simpa [Fin.ext_iff, eq_comm] using
        Finset.sum_ite_eq' Finset.univ (⟨k, hk⟩ : Fin μ.parts.card) (partitionPartFn μ)
    rw [hsing, partitionPartFn_eq_rowLen]
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le
        (by rw [YoungDiagram.colLen_zero_ofPartition]; exact Nat.le_of_not_lt hk),
      Finset.sum_eq_zero fun i _ ↦ by simp [show i.1 ≠ k from fun h ↦ hk (h ▸ i.2)]]

/-- The highest-weight tableau of shape `YoungDiagram.ofPartition μ` has entry multiset
`partitionContentMultiset μ`. -/
@[simp]
theorem ssytEntryMultiset_highestWeight {n : ℕ} (μ : n.Partition) :
    ssytEntryMultiset (SemistandardYoungTableau.highestWeight (YoungDiagram.ofPartition μ)) =
      partitionContentMultiset μ := by
  refine Multiset.ext.mpr fun i ↦ ?_
  rw [count_ssytEntryMultiset, count_partitionContentMultiset,
    SemistandardYoungTableau.content_highestWeight]

/-- A tableau `T` has entry multiset `partitionContentMultiset μ` iff its content function equals
`(YoungDiagram.ofPartition μ).rowLen`. -/
theorem ssytEntryMultiset_eq_partitionContentMultiset_iff {n : ℕ} {D : YoungDiagram}
    (T : SemistandardYoungTableau D) (μ : n.Partition) :
    ssytEntryMultiset T = partitionContentMultiset μ ↔
      ⇑T.content = (YoungDiagram.ofPartition μ).rowLen := by
  constructor
  · intro h; funext i
    simpa [count_ssytEntryMultiset, count_partitionContentMultiset] using
      congrArg (fun m : Multiset ℕ ↦ m.count i) h
  · intro h; refine Multiset.ext.mpr fun i ↦ ?_
    rw [count_ssytEntryMultiset, count_partitionContentMultiset]; exact congrFun h i

/-- The Kostka number `TauCeti.kostkaNumber lam μ` counts the semistandard Young tableaux of shape
`YoungDiagram.ofPartition lam` whose entry multiset equals `partitionContentMultiset μ`. -/
theorem kostkaNumber_eq_card_ssyt_multisetContent {n : ℕ} (lam μ : n.Partition) :
    TauCeti.kostkaNumber lam μ =
      Nat.card { T : SemistandardYoungTableau (YoungDiagram.ofPartition lam) //
        ssytEntryMultiset T = partitionContentMultiset μ } := by
  rw [TauCeti.kostkaNumber_def, TauCeti.diagramKostkaNumber_def]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun T ↦
    (ssytEntryMultiset_eq_partitionContentMultiset_iff T μ).symm)

/-- A semistandard Young tableau of shape `lam` and entry multiset `partitionContentMultiset μ`
exists iff `lam.Dominates μ`. -/
theorem exists_ssyt_multisetContent_iff_dominanceOrder {n : ℕ} (lam μ : n.Partition) :
    (∃ T : SemistandardYoungTableau (YoungDiagram.ofPartition lam),
        ssytEntryMultiset T = partitionContentMultiset μ) ↔
      lam.Dominates μ := by
  rw [← TauCeti.kostkaNumber_pos_iff_dominates, Nat.pos_iff_ne_zero,
    TauCeti.kostkaNumber_ne_zero_iff]
  constructor
  · rintro ⟨T, hT⟩; exact ⟨T, (ssytEntryMultiset_eq_partitionContentMultiset_iff T μ).mp hT⟩
  · rintro ⟨T, hT⟩; exact ⟨T, (ssytEntryMultiset_eq_partitionContentMultiset_iff T μ).mpr hT⟩

/-- Positivity of `TauCeti.kostkaNumber lam μ` is equivalent to dominance `lam.Dominates μ`. -/
theorem kostkaNumber_pos_iff_dominanceOrder {n : ℕ} (lam μ : n.Partition) :
    0 < TauCeti.kostkaNumber lam μ ↔ lam.Dominates μ :=
  TauCeti.kostkaNumber_pos_iff_dominates

end KostkaMultiset

/-! ### Section 4: Higman subbag WQO and strict subbag well-foundedness -/

section HigmanSubbag

variable {α β : Type*}

/-- The *subbag relation* `MultisetSubbag r M N` induced by a binary relation `r : α → α → Prop`:
there exists a submultiset `N' ≤ N` paired elementwise with `M` via `Multiset.Rel r M N'`. -/
def MultisetSubbag (r : α → α → Prop) (M N : Multiset α) : Prop :=
  ∃ N' : Multiset α, N' ≤ N ∧ Multiset.Rel r M N'

/-- The *strict subbag relation* `MultisetSubbagStrict r M N`: `M` is an `r`-subbag of `N` and `N`
is not an `r`-subbag of `M`. -/
def MultisetSubbagStrict (r : α → α → Prop) (M N : Multiset α) : Prop :=
  MultisetSubbag r M N ∧ ¬ MultisetSubbag r N M

/-- Definitional characterization of `MultisetSubbag`. -/
theorem multisetSubbag_iff (r : α → α → Prop) (M N : Multiset α) :
    MultisetSubbag r M N ↔ ∃ N' : Multiset α, N' ≤ N ∧ Multiset.Rel r M N' :=
  Iff.rfl

/-- Definitional characterization of `MultisetSubbagStrict`. -/
theorem multisetSubbagStrict_iff (r : α → α → Prop) (M N : Multiset α) :
    MultisetSubbagStrict r M N ↔ MultisetSubbag r M N ∧ ¬ MultisetSubbag r N M :=
  Iff.rfl

/-- Every `List.SublistForall₂ r` relation induces `MultisetSubbag r` on the underlying
multisets. -/
theorem sublistForall₂_imp_multisetSubbag {r : α → α → Prop} {u v : List α}
    (h : List.SublistForall₂ r u v) :
    MultisetSubbag r (u : Multiset α) (v : Multiset α) := by
  induction h with
  | nil => exact ⟨0, Multiset.zero_le _, Multiset.Rel.zero⟩
  | cons hab _ ih =>
    obtain ⟨N', hle, hrel⟩ := ih
    rw [← Multiset.cons_coe, ← Multiset.cons_coe]
    exact ⟨_ ::ₘ N', Multiset.cons_le_cons _ hle, hrel.cons hab⟩
  | cons_right _ ih =>
    obtain ⟨N', hle, hrel⟩ := ih
    rw [← Multiset.cons_coe]
    exact ⟨N', hle.trans (Multiset.le_cons_self _ _), hrel⟩

private lemma exists_list_forall₂_of_rel_coe_left {r : α → α → Prop} :
    ∀ (u : List α) {N' : Multiset α}, Multiset.Rel r (u : Multiset α) N' →
      ∃ v' : List α, (v' : Multiset α) = N' ∧ List.Forall₂ r u v'
  | [], _, h => by rw [Multiset.coe_nil, Multiset.rel_zero_left] at h; exact ⟨[], h.symm, .nil⟩
  | a :: u, _, h => by
    rw [← Multiset.cons_coe] at h
    obtain ⟨b, N'', hab, hrel, rfl⟩ := Multiset.rel_cons_left.mp h
    obtain ⟨v'', hv'', hfa⟩ := exists_list_forall₂_of_rel_coe_left u hrel
    exact ⟨b :: v'', by rw [← Multiset.cons_coe, hv''], .cons hab hfa⟩

private lemma exists_list_forall₂_of_rel_coe_right {r : α → α → Prop} :
    ∀ {M : Multiset α} (v' : List α), Multiset.Rel r M (v' : Multiset α) →
      ∃ u : List α, (u : Multiset α) = M ∧ List.Forall₂ r u v'
  | _, [], h => by rw [Multiset.coe_nil, Multiset.rel_zero_right] at h; exact ⟨[], h.symm, .nil⟩
  | _, b :: v', h => by
    rw [← Multiset.cons_coe] at h
    obtain ⟨a, M', hab, hrel, rfl⟩ := Multiset.rel_cons_right.mp h
    obtain ⟨u', hu', hfa⟩ := exists_list_forall₂_of_rel_coe_right v' hrel
    exact ⟨a :: u', by rw [← Multiset.cons_coe, hu'], .cons hab hfa⟩

/-- For a fixed left word `u`, `MultisetSubbag r (u : Multiset α) N` holds iff `N` has a list
representative `v` dominating `u` via `List.SublistForall₂ r u v`. -/
theorem multisetSubbag_coe_left_iff_exists_sublistForall₂ {r : α → α → Prop} {u : List α}
    {N : Multiset α} :
    MultisetSubbag r (u : Multiset α) N ↔
      ∃ v : List α, (v : Multiset α) = N ∧ List.SublistForall₂ r u v := by
  constructor
  · rintro ⟨N', hle, hrel⟩
    obtain ⟨v', hv', hfa⟩ := exists_list_forall₂_of_rel_coe_left u hrel
    obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.mp hle
    refine ⟨v' ++ R.toList, by rw [← Multiset.coe_add, hv', Multiset.coe_toList, ← hR],
      List.sublistForall₂_iff.mpr ⟨v', hfa, List.sublist_append_left v' R.toList⟩⟩
  · rintro ⟨v, rfl, huv⟩; exact sublistForall₂_imp_multisetSubbag huv

/-- For a fixed right word `v`, `MultisetSubbag r M (v : Multiset α)` holds iff `M` has a list
representative `u` dominated by `v` via `List.SublistForall₂ r u v`. -/
theorem multisetSubbag_coe_right_iff_exists_sublistForall₂ {r : α → α → Prop} {M : Multiset α}
    {v : List α} :
    MultisetSubbag r M (v : Multiset α) ↔
      ∃ u : List α, (u : Multiset α) = M ∧ List.SublistForall₂ r u v := by
  constructor
  · rintro ⟨N', hle, hrel⟩
    rw [← Multiset.coe_toList N'] at hle
    obtain ⟨v', hperm, hsub⟩ := Multiset.coe_le.mp hle
    have hv' : (v' : Multiset α) = N' :=
      (Multiset.coe_eq_coe.mpr hperm).trans (Multiset.coe_toList N')
    rw [← hv'] at hrel
    obtain ⟨u, hu, hfa⟩ := exists_list_forall₂_of_rel_coe_right v' hrel
    exact ⟨u, hu, List.sublistForall₂_iff.mpr ⟨v', hfa, hsub⟩⟩
  · rintro ⟨u, rfl, huv⟩; exact sublistForall₂_imp_multisetSubbag huv

/-- Equivalence between `MultisetSubbag r` and existence of `List.SublistForall₂ r` on list
representatives. -/
theorem multisetSubbag_iff_exists_sublistForall₂ {r : α → α → Prop} {M N : Multiset α} :
    MultisetSubbag r M N ↔
      ∃ u v : List α, (u : Multiset α) = M ∧ (v : Multiset α) = N ∧
        List.SublistForall₂ r u v := by
  constructor
  · intro h
    rw [← Multiset.coe_toList M] at h
    obtain ⟨v, hv, huv⟩ := multisetSubbag_coe_left_iff_exists_sublistForall₂.mp h
    exact ⟨M.toList, v, Multiset.coe_toList M, hv, huv⟩
  · rintro ⟨u', v', rfl, rfl, huv⟩; exact sublistForall₂_imp_multisetSubbag huv

/-- Reflexivity of `MultisetSubbag r` when `r` is reflexive. -/
theorem multisetSubbag_refl {r : α → α → Prop} [Std.Refl r] (M : Multiset α) :
    MultisetSubbag r M M :=
  ⟨M, le_rfl, Multiset.rel_refl_of_refl_on fun x _ ↦ refl x⟩

/-- Transitivity of `MultisetSubbag r` when `r` is transitive. -/
theorem multisetSubbag_trans {r : α → α → Prop} [IsTrans α r] {M N P : Multiset α}
    (hMN : MultisetSubbag r M N) (hNP : MultisetSubbag r N P) :
    MultisetSubbag r M P := by
  rcases hMN with ⟨N', hN', hrel₁⟩
  rcases hNP with ⟨P', hP', hrel₂⟩
  obtain ⟨R, hNR⟩ := Multiset.le_iff_exists_add.mp hN'
  rw [hNR] at hrel₂
  obtain ⟨P₁, P₂, hrel₂', _, hPeq⟩ := Multiset.rel_add_left.mp hrel₂
  have hle : P₁ ≤ P := (hPeq ▸ Multiset.le_add_right P₁ P₂).trans hP'
  exact ⟨P₁, hle, (Multiset.Rel.comp hrel₁ hrel₂').mono fun _ _ _ _ ⟨_, hab, hbc⟩ ↦
    trans_of r hab hbc⟩

/-- `MultisetSubbag` preserves cardinality monotonically (`M.card ≤ N.card`). -/
theorem multisetSubbag_card_le {r : α → α → Prop} {M N : Multiset α}
    (h : MultisetSubbag r M N) : M.card ≤ N.card := by
  rcases h with ⟨N', hle, hrel⟩
  rw [Multiset.card_eq_card_of_rel hrel]
  exact Multiset.card_le_card hle

private lemma countP_eq_add_countP_ne {r : α → α → Prop} [DecidableEq α]
    (m : α) [DecidablePred (r m)] [DecidablePred (fun x ↦ r m x ∧ x ≠ m)] (hm : r m m)
    (S : Multiset α) :
    S.countP (r m) = S.count m + S.countP (fun x ↦ r m x ∧ x ≠ m) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    simp only [Multiset.countP_cons, Multiset.count_cons, ih]
    by_cases ha : a = m
    · subst ha; simp [hm]; omega
    · have hne : m ≠ a := Ne.symm ha
      by_cases hra : r m a
      · simp [ha, hne, hra]; omega
      · simp [ha, hne, hra]

private lemma countP_le_countP_of_rel {r : α → α → Prop} [IsTrans α r] (m : α)
    [DecidablePred (r m)] {M N : Multiset α} (h : Multiset.Rel r M N) :
    M.countP (r m) ≤ N.countP (r m) := by
  induction h with
  | zero => exact le_rfl
  | @cons a b s t hab _ ih =>
    simp only [Multiset.countP_cons]
    by_cases ha : r m a
    · have hb : r m b := trans_of r ha hab; simp [ha, hb, ih]
    · simp [ha]; omega

/-- Antisymmetry of `MultisetSubbag r` when `r` is a partial order (`[IsPartialOrder α r]`). -/
theorem multisetSubbag_antisymm {r : α → α → Prop} [IsPartialOrder α r] {M N : Multiset α}
    (hMN : MultisetSubbag r M N) (hNM : MultisetSubbag r N M) : M = N := by
  classical
  have hcard_eq : M.card = N.card :=
    le_antisymm (multisetSubbag_card_le hMN) (multisetSubbag_card_le hNM)
  rcases hMN with ⟨N', hN'le, hrelMN⟩
  rw [Multiset.eq_of_le_of_card_le hN'le
    (by rw [← Multiset.card_eq_card_of_rel hrelMN, hcard_eq])] at hrelMN
  rcases hNM with ⟨M', hM'le, hrelNM⟩
  rw [Multiset.eq_of_le_of_card_le hM'le
    (by rw [← Multiset.card_eq_card_of_rel hrelNM, hcard_eq])] at hrelNM
  by_contra hne
  let D : Finset α := (M + N).toFinset.filter fun x ↦ M.count x ≠ N.count x
  have hmem_D {x : α} (hx : M.count x ≠ N.count x) : x ∈ D := by
    refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (by_contra fun hnot ↦ ?_), hx⟩
    have h0 (K : Multiset α) (hK : x ∉ K) : K.count x = 0 := Multiset.count_eq_zero.mpr hK
    exact hx ((h0 M fun h ↦ hnot (Multiset.mem_add.mpr (.inl h))).trans
      (h0 N fun h ↦ hnot (Multiset.mem_add.mpr (.inr h))).symm)
  have hD_ne : D.Nonempty := by_contra fun hD ↦ hne (Multiset.ext.mpr fun x ↦ by_contra fun hx ↦
    absurd ((Finset.not_nonempty_iff_eq_empty.mp hD) ▸ hmem_D hx) (Finset.notMem_empty _))
  have hex_max : ∀ (S : Finset α), S.Nonempty → ∃ m ∈ S, ∀ x ∈ S, r m x → x = m := fun S hS ↦ by
    induction S using Finset.induction_on with
    | empty => exact absurd hS Finset.not_nonempty_empty
    | @insert a S _ ih =>
      by_cases hSe : S.Nonempty
      · obtain ⟨m, hmS, hmmax⟩ := ih hSe
        by_cases hma : r m a
        · refine ⟨a, Finset.mem_insert_self a S, fun x hx hax ↦ ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · rfl
          · have hxm := hmmax x hxS (trans_of r hma hax)
            subst hxm; exact (Std.Antisymm.antisymm a x hax hma).symm
        · refine ⟨m, Finset.mem_insert_of_mem hmS, fun x hx hmx ↦ ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · exact absurd hmx hma
          · exact hmmax x hxS hmx
      · rw [Finset.not_nonempty_iff_eq_empty] at hSe; subst hSe
        exact ⟨a, Finset.mem_singleton_self a, fun x hx _ ↦ Finset.mem_singleton.mp hx⟩
  obtain ⟨m, hmD, hmmax⟩ := hex_max D hD_ne
  have hcountP_eq : M.countP (r m) = N.countP (r m) :=
    le_antisymm (countP_le_countP_of_rel m hrelMN) (countP_le_countP_of_rel m hrelNM)
  have hfilt_eq : M.filter (fun x ↦ r m x ∧ x ≠ m) = N.filter (fun x ↦ r m x ∧ x ≠ m) := by
    refine Multiset.ext.mpr fun x ↦ ?_; simp only [Multiset.count_filter]
    split_ifs with hrx
    · by_contra hcnt; exact hrx.2 (hmmax x (hmem_D hcnt) hrx.1)
    · rfl
  have hlt_eq : M.countP (fun x ↦ r m x ∧ x ≠ m) = N.countP (fun x ↦ r m x ∧ x ≠ m) := by
    rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter, hfilt_eq]
  rw [countP_eq_add_countP_ne m (refl_of r m) M, countP_eq_add_countP_ne m (refl_of r m) N,
    hlt_eq] at hcountP_eq
  exact (Finset.mem_filter.mp hmD).2 (Nat.add_right_cancel hcountP_eq)

/-- `MultisetSubbag r` is a preorder relation when `r` is a preorder relation. -/
theorem isPreorder_multisetSubbag {r : α → α → Prop} [IsPreorder α r] :
    IsPreorder (Multiset α) (MultisetSubbag r) where
  refl := multisetSubbag_refl
  trans _ _ _ := multisetSubbag_trans

/-- `MultisetSubbag r` is a partial order relation when `r` is a partial order relation. -/
theorem isPartialOrder_multisetSubbag {r : α → α → Prop} [IsPartialOrder α r] :
    IsPartialOrder (Multiset α) (MultisetSubbag r) where
  refl := multisetSubbag_refl
  trans _ _ _ := multisetSubbag_trans
  antisymm _ _ := multisetSubbag_antisymm

/-- Additivity of `MultisetSubbag r`: combining two `r`-subbag witnesses yields an `r`-subbag
witness for the multiset sums. -/
theorem multisetSubbag_add {r : α → α → Prop} {M₁ M₂ N₁ N₂ : Multiset α}
    (h₁ : MultisetSubbag r M₁ N₁) (h₂ : MultisetSubbag r M₂ N₂) :
    MultisetSubbag r (M₁ + M₂) (N₁ + N₂) := by
  rcases h₁ with ⟨N₁', hle₁, hrel₁⟩; rcases h₂ with ⟨N₂', hle₂, hrel₂⟩
  exact ⟨N₁' + N₂', add_le_add hle₁ hle₂, hrel₁.add hrel₂⟩

/-- The empty multiset `0` is an `r`-subbag of every multiset `N`. -/
@[simp]
theorem multisetSubbag_zero_left (r : α → α → Prop) (N : Multiset α) :
    MultisetSubbag r 0 N :=
  ⟨0, Multiset.zero_le N, Multiset.Rel.zero⟩

/-- `M` is an `r`-subbag of `0` iff `M = 0`. -/
@[simp]
theorem multisetSubbag_zero_right_iff {r : α → α → Prop} {M : Multiset α} :
    MultisetSubbag r M 0 ↔ M = 0 := by
  constructor
  · rintro ⟨N', hle, hrel⟩; rwa [Multiset.le_zero.mp hle, Multiset.rel_zero_right] at hrel
  · rintro rfl; exact multisetSubbag_zero_left r 0

/-- A singleton `{a}` is an `r`-subbag of `N` iff there exists `b ∈ N` with `r a b`. -/
theorem multisetSubbag_singleton_left_iff {r : α → α → Prop} {a : α} {N : Multiset α} :
    MultisetSubbag r ({a} : Multiset α) N ↔ ∃ b ∈ N, r a b := by
  constructor
  · rintro ⟨N', hle, hrel⟩
    obtain ⟨b, N'', hab, h0, rfl⟩ := Multiset.rel_cons_left.mp hrel
    rw [Multiset.rel_zero_left] at h0; subst h0
    exact ⟨b, Multiset.mem_of_le hle (Multiset.mem_singleton_self b), hab⟩
  · rintro ⟨b, hb, hab⟩; exact ⟨{b}, Multiset.singleton_le.mpr hb, (Multiset.Rel.zero).cons hab⟩

/-- Singleton-to-singleton specialization of `MultisetSubbag r`. -/
theorem multisetSubbag_singleton_singleton_iff {r : α → α → Prop} {a b : α} :
    MultisetSubbag r ({a} : Multiset α) ({b} : Multiset α) ↔ r a b := by
  simp [multisetSubbag_singleton_left_iff]

/-- For equality `(· = ·)`, `MultisetSubbag (· = ·)` coincides with the submultiset partial order
`(· ≤ ·)`. -/
theorem multisetSubbag_eq_iff_le (M N : Multiset α) :
    MultisetSubbag (· = · : α → α → Prop) M N ↔ M ≤ N :=
  ⟨fun ⟨_, hle, hrel⟩ ↦ (Multiset.rel_eq.mp hrel) ▸ hle,
    fun h ↦ ⟨M, h, Multiset.rel_refl_of_refl_on fun _ _ ↦ rfl⟩⟩

/-- Coarsening the underlying relation preserves `MultisetSubbag`. -/
theorem multisetSubbag_mono {r s : α → α → Prop} (hrs : ∀ ⦃a b : α⦄, r a b → s a b)
    {M N : Multiset α} (h : MultisetSubbag r M N) : MultisetSubbag s M N :=
  let ⟨N', hle, hrel⟩ := h; ⟨N', hle, hrel.mono fun _ _ _ _ hab ↦ hrs hab⟩

/-- Mapping multisets preserves `MultisetSubbag` along relation-preserving maps. -/
theorem multisetSubbag_map {r : α → α → Prop} {s : β → β → Prop} {φ : α → β}
    (hφ : ∀ ⦃a b : α⦄, r a b → s (φ a) (φ b)) {M N : Multiset α} (h : MultisetSubbag r M N) :
    MultisetSubbag s (M.map φ) (N.map φ) := by
  rcases h with ⟨N', hle, hrel⟩
  refine ⟨N'.map φ, Multiset.map_le_map hle, ?_⟩
  rw [Multiset.rel_map]; exact hrel.mono fun _ _ _ _ hab ↦ hφ hab

/-- When `r` is reflexive, ordinary submultiset inclusion `M ≤ N` implies `MultisetSubbag r M N`. -/
theorem multisetSubbag_le_of_le {r : α → α → Prop} [Std.Refl r] {M N : Multiset α} (h : M ≤ N) :
    MultisetSubbag r M N :=
  ⟨M, h, Multiset.rel_refl_of_refl_on fun x _ ↦ refl x⟩

/-- **Higman's Lemma for multisets (subbag WQO)**: for any well-quasi-ordered binary relation `r`
on `α`, `MultisetSubbag r` is well-quasi-ordered on `Multiset α`. -/
theorem wellQuasiOrdered_multisetSubbag {r : α → α → Prop} (hr : WellQuasiOrdered r) :
    WellQuasiOrdered (MultisetSubbag r) := by
  intro f
  obtain ⟨i, j, hij, hsub⟩ := hr.sublistForall₂ (fun n : ℕ ↦ (f n).toList)
  refine ⟨i, j, hij, ?_⟩
  rw [← Multiset.coe_toList (f i), ← Multiset.coe_toList (f j)]
  exact sublistForall₂_imp_multisetSubbag hsub

/-- When `[IsPreorder α r]` and `WellQuasiOrdered r`, the strict subbag relation
`MultisetSubbagStrict r` is well-founded on `Multiset α`. -/
theorem wellFounded_multisetSubbagStrict {r : α → α → Prop} [IsPreorder α r]
    (hr : WellQuasiOrdered r) :
    WellFounded (MultisetSubbagStrict r) :=
  @Subrelation.wf (Multiset α) (fun M N ↦ MultisetSubbag r M N ∧ ¬ MultisetSubbag r N M)
    (MultisetSubbagStrict r) (fun h ↦ (multisetSubbagStrict_iff _ _ _).mp h)
    (@WellQuasiOrdered.wellFounded (Multiset α) (MultisetSubbag r) isPreorder_multisetSubbag
      (wellQuasiOrdered_multisetSubbag hr))

/-- **Higman subbag theorem (WQO + strict well-foundedness)**: for `[IsPreorder α r]` with
`WellQuasiOrdered r`, `MultisetSubbag r` is well-quasi-ordered and `MultisetSubbagStrict r` is
well-founded on `Multiset α`. -/
theorem multisetSubbag_higmanOrdered_wfStrict {r : α → α → Prop} [IsPreorder α r]
    (hr : WellQuasiOrdered r) :
    WellQuasiOrdered (MultisetSubbag r) ∧ WellFounded (MultisetSubbagStrict r) :=
  ⟨wellQuasiOrdered_multisetSubbag hr, wellFounded_multisetSubbagStrict hr⟩

/-- Bundled `[Preorder α] [WellQuasiOrderedLE α]` specialization of
`multisetSubbag_higmanOrdered_wfStrict`. -/
theorem multisetSubbag_le_higmanOrdered_wfStrict [Preorder α] [WellQuasiOrderedLE α] :
    WellQuasiOrdered (MultisetSubbag (· ≤ · : α → α → Prop)) ∧
      WellFounded (MultisetSubbagStrict (· ≤ · : α → α → Prop)) :=
  multisetSubbag_higmanOrdered_wfStrict wellQuasiOrdered_le

/-- Specialization of `MultisetSubbag` to `(· = ·)` over a finite alphabet via Dickson's Lemma. -/
theorem multisetSubbag_finite_eq_wqo [Finite α] :
    WellQuasiOrdered (MultisetSubbag (· = · : α → α → Prop)) := fun f ↦
  let ⟨i, j, hij, hle⟩ := (Multiset.wellQuasiOrderedLE (α := α)).wqo f
  ⟨i, j, hij, (multisetSubbag_eq_iff_le (f i) (f j)).mpr hle⟩

/-- Over a finite alphabet, any set `S : Set (Multiset α)` admits a finite antichain basis of
minimal elements under `MultisetSubbag (· = ·)`. -/
theorem minimal_multisetSubbag_eq_isAntichain (S : Set (Multiset α)) :
    IsAntichain (MultisetSubbag (· = · : α → α → Prop))
      {B : Multiset α | Minimal (· ∈ S) B} := by
  intro b₁ hb₁ b₂ hb₂ hne hsub
  rw [multisetSubbag_eq_iff_le] at hsub
  exact hne (hb₂.eq_of_le hb₁.prop hsub)

/-- Positive Higman subbag witness: `{1, 3}` is strictly subbag-dominated by `{0, 2, 5}` under
`(· ≤ · : ℕ → ℕ → Prop)`. -/
private theorem multisetSubbag_strict_nat_witness :
    ({1, 3} : Multiset ℕ) ≠ {0, 2, 5} ∧
      MultisetSubbagStrict (· ≤ · : ℕ → ℕ → Prop) {1, 3} {0, 2, 5} := by
  refine ⟨by decide, multisetSubbag_coe_left_iff_exists_sublistForall₂.mpr ⟨[0, 2, 5], rfl,
    .cons_right (.cons (by omega) (.cons (by omega) .nil))⟩, fun h ↦ ?_⟩
  have hc := multisetSubbag_card_le h; simp at hc

/-- Negative Higman subbag witness: `{6, 1}` is not `(· ≤ ·)`-subbag-dominated by `{2, 5}`. -/
private theorem not_multisetSubbag_nat_witness :
    ¬ MultisetSubbag (· ≤ · : ℕ → ℕ → Prop) {6, 1} {2, 5} := by
  rintro ⟨N', hle, hrel⟩
  obtain ⟨b, hbN', h6b⟩ := Multiset.exists_mem_of_rel_of_mem hrel (by simp : (6 : ℕ) ∈ {6, 1})
  have hb : b ∈ ({2, 5} : Multiset ℕ) := Multiset.mem_of_le hle hbN'
  rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> omega

/-- Separation between Higman `≤`-lifting and Dickson equality-lifting on `Multiset ℕ`:
`MultisetSubbag (· ≤ ·)` is well-quasi-ordered on `Multiset ℕ`, whereas `MultisetSubbag (· = ·)`
fails WQO with the explicit infinite antichain `fun n : ℕ ↦ ({n} : Multiset ℕ)`. -/
private theorem multisetSubbag_wqo_nat_vs_dickson_antichain_witness :
    WellQuasiOrdered (MultisetSubbag (· ≤ · : ℕ → ℕ → Prop)) ∧
      ¬ WellQuasiOrdered (MultisetSubbag (· = · : ℕ → ℕ → Prop)) ∧
      IsAntichain (MultisetSubbag (· = · : ℕ → ℕ → Prop))
        (Set.range fun n : ℕ ↦ ({n} : Multiset ℕ)) := by
  refine ⟨wellQuasiOrdered_multisetSubbag wellQuasiOrdered_le, fun h ↦ ?_,
    fun x hx y hy hne hsub ↦ ?_⟩
  · apply Multiset.not_wellQuasiOrderedLE_nat
    refine ⟨fun f ↦ ?_⟩
    obtain ⟨i, j, hij, hsub⟩ := h f
    exact ⟨i, j, hij, (multisetSubbag_eq_iff_le (f i) (f j)).mp hsub⟩
  · rw [multisetSubbag_eq_iff_le] at hsub
    exact Multiset.isAntichain_range_singleton_nat hx hy hne hsub

/-- Finite-alphabet Dickson witness: over `Fin 2`, `MultisetSubbag (· = ·)` is WQO, yet admits
a nontrivial 3-element antichain. -/
private theorem dickson_fin2_antichain_vs_wqo_witness :
    WellQuasiOrdered (MultisetSubbag (· = · : Fin 2 → Fin 2 → Prop)) ∧
      ∃ A : Finset (Multiset (Fin 2)),
        A.card = 3 ∧ IsAntichain (MultisetSubbag (· = ·)) (↑A : Set (Multiset (Fin 2))) := by
  refine ⟨multisetSubbag_finite_eq_wqo,
    {({0, 0} : Multiset (Fin 2)), {0, 1}, {1, 1}}, by decide, fun x hx y hy hne hsub ↦ ?_⟩
  rw [multisetSubbag_eq_iff_le] at hsub
  have hcard : x.card = y.card := by
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rfl
  exact hne (Multiset.eq_of_le_of_card_le hsub hcard.ge)

end HigmanSubbag

end PaperLib.Data.Multiset
