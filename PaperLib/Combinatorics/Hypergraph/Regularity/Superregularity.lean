module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Komlós Superregularity Extraction and Partite Box Supersaturation on Uniform Hypergraphs

This module develops, under standard Lean axioms, the one-sided $(\alpha, \beta)$-superregularity
extraction calculus on `TauCeti.UniformHypergraph k V`, its indexed-product lift to arbitrary
$k$-ary tuple predicates, and the Erdős–Simonovits $k$-partite box supersaturation inequality.

## Main definitions

- `PaperLib.UniformHypergraph.partiteTuples`, `PaperLib.UniformHypergraph.partiteEdgeCount`,
  `PaperLib.UniformHypergraph.partiteDensity`, `PaperLib.UniformHypergraph.IsSuperregular`:
  counts, densities, and one-sided $(\alpha, \beta)$-superregularity for transversal $k$-tuples
  across vertex classes `A : Fin k → Finset V`.
- `PaperLib.UniformHypergraph.liftPartiteClasses`, `PaperLib.UniformHypergraph.ofPartitePred`:
  canonical embedding of a decidable $k$-ary tuple relation `R : (Fin k → W) → Prop` on arbitrary
  vertex classes `A : Fin k → Finset W` into a `TauCeti.UniformHypergraph k (Fin k × W)` on
  pairwise-disjoint lifted classes `{i} ×ˢ A i`.
- `PaperLib.Finset.completePartiteBoxes`: ordered complete $k$-partite boxes of side cardinalities
  `a : Fin k → ℕ` inside a tuple set `S ⊆ ∏ i, A i`.

## Main results

- `PaperLib.UniformHypergraph.partiteEdgeCount_eq_card_edges_inter_one`: reconciliation of
  transversal tuple counts with unordered hyperedges meeting each pairwise-disjoint class in a
  singleton.
- `PaperLib.UniformHypergraph.partiteEdgeCount_ofPartitePred`: exact edge-count preservation under
  the canonical disjoint-union lift.
- `PaperLib.UniformHypergraph.exists_powersetCard_partiteDensity_ge_and_le`: exact double-counting
  subset-size averaging (`1 ≤ a i ≤ #(A i)` yields subsets `B i, C i ⊆ A i` of size `a i` with
  `partiteDensity Γ C ≤ partiteDensity Γ A ≤ partiteDensity Γ B`).
- `PaperLib.UniformHypergraph.exists_subset_partiteDensity_ge_of_not_isSuperregular`: single-step
  multiplicative density boosting by `1 + α ^ k / 2` under failure of
  $(\alpha, \beta)$-superregularity.
- `PaperLib.UniformHypergraph.exists_isSuperregular_subsets`: iterative density boosting extracts
  an $(\alpha, \beta)$-superregular $k$-tuple of uniform size at least
  `α ^ (3 * α ^ (-k) * log (β⁻¹)) * n`.
- `PaperLib.UniformHypergraph.exists_isSuperregular_partition` and
  `PaperLib.UniformHypergraph.not_exists_isSuperregular_partition_of_one_lt_c`: greedy extraction
  of pairwise-disjoint $(\alpha, \beta)$-superregular $k$-tuples leaving remainders `< c * N`
  when `c ≤ 1`, together with a concrete counterexample at `c > 1`.
- `PaperLib.Finset.card_completePartiteBoxes_ge`: Erdős–Simonovits $k$-partite box supersaturation
  lower bound `c ^ (∏ i, a i) * ∏ i, #(A i) ^ (a i)`.

## References

- William T. Gowers, *Hypergraph regularity and the multidimensional Szemerédi theorem*,
  Annals of Mathematics 166 (2007), 897–946, DOI `10.4007/annals.2007.166.897`.
- Paul Erdős and Miklós Simonovits, *Supersaturated graphs and hypergraphs*,
  Combinatorica 3 (1983), 181–192, DOI `10.1007/bf02579292`.
- Noga Alon, Eldar Fischer, Michael Krivelevich, and Márió Szegedy,
  *Efficient testing of large graphs*, Combinatorica 20 (2000), 451–476,
  DOI `10.1007/s004930070001`.
- Yufei Zhao, *Graph Theory and Additive Combinatorics*, Cambridge University Press, 2023,
  DOI `10.1017/9781009310956`.
- Noga Alon and Joel H. Spencer, *The Probabilistic Method*, 3rd ed., John Wiley & Sons, 2008,
  DOI `10.1002/9780470277331`.
-/

public section

open Finset

namespace PaperLib

namespace UniformHypergraph

section Definitions

variable {k : ℕ} {V : Type*} [DecidableEq V] (Γ : TauCeti.UniformHypergraph k V)

/-- Transversal tuples `x ∈ ∏ i, A i` whose vertex image `univ.image x` is an edge of `Γ`. -/
def partiteTuples (A : Fin k → Finset V) : Finset (Fin k → V) :=
  (Fintype.piFinset A).filter fun x ↦ Finset.univ.image x ∈ Γ.edges

/-- Definitional unfolding of `partiteTuples`. -/
theorem partiteTuples_def (A : Fin k → Finset V) :
    partiteTuples Γ A = (Fintype.piFinset A).filter fun x ↦ Finset.univ.image x ∈ Γ.edges := by rfl

/-- Membership characterization for `partiteTuples`. -/
@[simp]
theorem mem_partiteTuples {A : Fin k → Finset V} {x : Fin k → V} :
    x ∈ partiteTuples Γ A ↔ (∀ i, x i ∈ A i) ∧ Finset.univ.image x ∈ Γ.edges := by
  simp [partiteTuples_def, Fintype.mem_piFinset]

/-- Number of transversal edge-tuples of `Γ` across `A : Fin k → Finset V`. -/
def partiteEdgeCount (A : Fin k → Finset V) : ℕ :=
  #(partiteTuples Γ A)

/-- Definitional unfolding of `partiteEdgeCount`. -/
theorem partiteEdgeCount_def (A : Fin k → Finset V) :
    partiteEdgeCount Γ A = #(partiteTuples Γ A) := by rfl

/-- Upper bound `partiteEdgeCount Γ A ≤ ∏ i, #(A i)`. -/
theorem partiteEdgeCount_le_prod_card (A : Fin k → Finset V) :
    partiteEdgeCount Γ A ≤ ∏ i : Fin k, #(A i) := by
  rw [partiteEdgeCount_def, partiteTuples_def]
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_piFinset A)

/-- Rational $k$-partite edge density `e(A_1, ..., A_k) / (|A_1| * ... * |A_k|)`. -/
def partiteDensity (A : Fin k → Finset V) : ℚ :=
  (partiteEdgeCount Γ A : ℚ) / (∏ i : Fin k, #(A i) : ℚ)

/-- Definitional unfolding of `partiteDensity`. -/
theorem partiteDensity_def (A : Fin k → Finset V) :
    partiteDensity Γ A = (partiteEdgeCount Γ A : ℚ) / (∏ i : Fin k, #(A i) : ℚ) := by rfl

/-- Nonnegativity of `partiteDensity`. -/
theorem partiteDensity_nonneg (A : Fin k → Finset V) : 0 ≤ partiteDensity Γ A := by
  rw [partiteDensity_def]
  positivity

/-- Upper bound `partiteDensity ≤ 1`. -/
theorem partiteDensity_le_one (A : Fin k → Finset V) : partiteDensity Γ A ≤ 1 := by
  rw [partiteDensity_def]
  exact div_le_one_of_le₀ (by exact_mod_cast partiteEdgeCount_le_prod_card Γ A) (by positivity)

/-- When some vertex class `A i` is empty, `partiteDensity Γ A = 0`. -/
theorem partiteDensity_eq_zero_of_card_eq_zero {A : Fin k → Finset V} {i : Fin k}
    (hi : #(A i) = 0) : partiteDensity Γ A = 0 := by
  have hprod : ∏ j : Fin k, #(A j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hi
  have hprod_q : (∏ j : Fin k, (#(A j) : ℚ)) = 0 := by exact_mod_cast hprod
  rw [partiteDensity_def, hprod_q, div_zero]

/-- On pairwise-disjoint vertex classes `A`, `partiteEdgeCount Γ A` equals the number of unordered
edges `e ∈ Γ.edges` meeting each `A i` in exactly one vertex. -/
theorem partiteEdgeCount_eq_card_edges_inter_one {A : Fin k → Finset V}
    (hdisj : (Set.univ : Set (Fin k)).PairwiseDisjoint A) :
    partiteEdgeCount Γ A = #(Γ.edges.filter fun e ↦ ∀ i : Fin k, #(e ∩ A i) = 1) := by
  classical
  rw [partiteEdgeCount_def]
  have hinter_eq : ∀ x : Fin k → V, (∀ i, x i ∈ A i) → ∀ i : Fin k,
      (Finset.univ.image x) ∩ A i = {x i} := by
    intro x hxA i
    ext v
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    refine ⟨?_, fun h ↦ h ▸ ⟨⟨i, rfl⟩, hxA i⟩⟩
    rintro ⟨⟨j, rfl⟩, hxi⟩
    by_contra hne
    have hij : j ≠ i := fun h ↦ hne (congrArg x h)
    exact Finset.disjoint_left.mp (hdisj (Set.mem_univ j) (Set.mem_univ i) hij) (hxA j) hxi
  refine Finset.card_bij (fun x _ ↦ Finset.univ.image x) ?_ ?_ ?_
  · intro x hx
    rw [mem_partiteTuples] at hx
    exact Finset.mem_filter.mpr ⟨hx.2, fun i ↦ by rw [hinter_eq x hx.1 i, Finset.card_singleton]⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [mem_partiteTuples] at hx₁ hx₂
    funext i
    have h1 := hinter_eq x₁ hx₁.1 i
    have h2 := hinter_eq x₂ hx₂.1 i
    rw [heq, h2] at h1
    exact Finset.singleton_injective h1.symm
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨he_edges, he1⟩
    let x (i : Fin k) : V := (Finset.card_eq_one.mp (he1 i)).choose
    have hx_spec : ∀ i : Fin k, e ∩ A i = {x i} :=
      fun i ↦ (Finset.card_eq_one.mp (he1 i)).choose_spec
    have hx_mem : ∀ i : Fin k, x i ∈ e ∧ x i ∈ A i := fun i ↦ by
      have hm : x i ∈ e ∩ A i := by rw [hx_spec i]; exact Finset.mem_singleton_self _
      exact Finset.mem_inter.mp hm
    have hx_inj : Function.Injective x := by
      intro i j hij
      by_contra hne
      have hdis := hdisj (Set.mem_univ i) (Set.mem_univ j) hne
      exact Finset.disjoint_left.mp hdis (hx_mem i).2 (hij ▸ (hx_mem j).2)
    have himg_sub : Finset.univ.image x ⊆ e := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      exact (hx_mem i).1
    have himg_eq : Finset.univ.image x = e :=
      Finset.eq_of_subset_of_card_le himg_sub
        (by rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin,
          Γ.edge_card e he_edges])
    exact ⟨x, (mem_partiteTuples Γ).mpr ⟨fun i ↦ (hx_mem i).2, himg_eq ▸ he_edges⟩, himg_eq⟩

/-- One-sided `$(\alpha, \beta)$-superregularity` of a $k$-tuple `A : Fin k → Finset V` in `Γ`:
every tuple of subsets `U i ⊆ A i` with `#(U i) ≥ α * #(A i)` has `partiteDensity Γ U ≥ β`. -/
def IsSuperregular (α β : ℝ) (A : Fin k → Finset V) : Prop :=
  ∀ U : Fin k → Finset V,
    (∀ i, U i ⊆ A i) →
    (∀ i, α * (#(A i) : ℝ) ≤ (#(U i) : ℝ)) →
    β ≤ (partiteDensity Γ U : ℝ)

/-- Definitional unfolding of `IsSuperregular`. -/
theorem isSuperregular_def (α β : ℝ) (A : Fin k → Finset V) :
    IsSuperregular Γ α β A =
      ∀ U : Fin k → Finset V,
        (∀ i, U i ⊆ A i) →
        (∀ i, α * (#(A i) : ℝ) ≤ (#(U i) : ℝ)) →
        β ≤ (partiteDensity Γ U : ℝ) := by rfl

/-- Parameter monotonicity of `IsSuperregular`: increasing `α` or decreasing `β` preserves
superregularity. -/
theorem IsSuperregular.mono {α₁ α₂ β₁ β₂ : ℝ} {A : Fin k → Finset V}
    (hα : α₁ ≤ α₂) (hβ : β₂ ≤ β₁) (h : IsSuperregular Γ α₁ β₁ A) :
    IsSuperregular Γ α₂ β₂ A := by
  intro U hUA hUcard
  exact hβ.trans (h U hUA fun i ↦
    (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _)).trans (hUcard i))

end Definitions

/-! ### Canonical disjoint-union hypergraph lift of arbitrary $k$-ary tuple relations -/

section PartitePredLift

/-- Pairwise-disjoint vertex classes `i ↦ {i} ×ˢ A i` in `Fin k × W` lifting arbitrary vertex
classes `A : Fin k → Finset W`. -/
def liftPartiteClasses {k : ℕ} {W : Type*} (A : Fin k → Finset W) :
    Fin k → Finset (Fin k × W) :=
  fun i ↦ ({i} : Finset (Fin k)) ×ˢ A i

/-- Definitional unfolding of `liftPartiteClasses`. -/
theorem liftPartiteClasses_def {k : ℕ} {W : Type*} (A : Fin k → Finset W) (i : Fin k) :
    liftPartiteClasses A i = ({i} : Finset (Fin k)) ×ˢ A i := by rfl

/-- Cardinality preservation `#(liftPartiteClasses A i) = #(A i)`. -/
@[simp]
theorem card_liftPartiteClasses {k : ℕ} {W : Type*} (A : Fin k → Finset W) (i : Fin k) :
    #(liftPartiteClasses A i) = #(A i) := by
  simp [liftPartiteClasses]

/-- Pairwise disjointness of `liftPartiteClasses A`. -/
theorem pairwiseDisjoint_liftPartiteClasses {k : ℕ} {W : Type*} (A : Fin k → Finset W) :
    (Set.univ : Set (Fin k)).PairwiseDisjoint (liftPartiteClasses A) := by
  classical
  intro i _ j _ hij
  change Disjoint (liftPartiteClasses A i) (liftPartiteClasses A j)
  rw [Finset.disjoint_left]
  intro p hpi hpj
  simp only [liftPartiteClasses, Finset.mem_product, Finset.mem_singleton] at hpi hpj
  exact hij (hpi.1.symm.trans hpj.1)

variable {k : ℕ} {W : Type*} [DecidableEq W]

/-- Canonical `k`-uniform hypergraph on `Fin k × W` encoding a decidable `k`-ary predicate
`R : (Fin k → W) → Prop` restricted to `Fintype.piFinset A`. -/
@[expose] def ofPartitePred (R : (Fin k → W) → Prop) [DecidablePred R] (A : Fin k → Finset W) :
    TauCeti.UniformHypergraph k (Fin k × W) where
  edges := ((Fintype.piFinset A).filter R).image fun x ↦ Finset.univ.image fun i ↦ (i, x i)
  edge_card := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩
    rw [Finset.card_image_of_injective _ fun i j h ↦ (Prod.mk.inj h).1,
      Finset.card_univ, Fintype.card_fin]

/-- Exact edge-count preservation across subsets `U i ⊆ A i` under `ofPartitePred`. -/
theorem partiteEdgeCount_ofPartitePred (R : (Fin k → W) → Prop) [DecidablePred R]
    {A U : Fin k → Finset W} (hUA : ∀ i, U i ⊆ A i) :
    partiteEdgeCount (ofPartitePred R A) (liftPartiteClasses U) =
      #((Fintype.piFinset U).filter R) := by
  rw [partiteEdgeCount_def]
  refine Finset.card_bij (fun y _ i ↦ (y i).2) ?_ ?_ ?_
  · intro y hy
    rw [mem_partiteTuples] at hy
    rcases hy with ⟨hyU, hyE⟩
    have hy_fst : ∀ i, (y i).1 = i := fun i ↦ by
      simpa [liftPartiteClasses] using (Finset.mem_product.mp (hyU i)).1
    have hy_snd : ∀ i, (y i).2 ∈ U i := fun i ↦ (Finset.mem_product.mp (hyU i)).2
    rcases Finset.mem_image.mp hyE with ⟨x, hxR, hx_eq⟩
    have hxy : (fun i ↦ (y i).2) = x := by
      funext i
      have hm : (i, (y i).2) ∈ (Finset.univ.image fun j ↦ (j, x j)) := by
        rw [hx_eq]
        have hpair : (i, (y i).2) = y i := Prod.ext (hy_fst i).symm rfl
        rw [hpair]
        exact Finset.mem_image_of_mem y (Finset.mem_univ i)
      rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
      rcases Prod.mk.inj hj with ⟨rfl, hval⟩
      exact hval.symm
    exact Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr hy_snd, hxy ▸ (Finset.mem_filter.mp hxR).2⟩
  · intro y₁ hy₁ y₂ hy₂ heq
    rw [mem_partiteTuples] at hy₁ hy₂
    funext i
    have h1 : (y₁ i).1 = i := by
      simpa [liftPartiteClasses] using (Finset.mem_product.mp (hy₁.1 i)).1
    have h2 : (y₂ i).1 = i := by
      simpa [liftPartiteClasses] using (Finset.mem_product.mp (hy₂.1 i)).1
    exact Prod.ext (h1.trans h2.symm) (congrFun heq i)
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxU, hRx⟩
    let y (i : Fin k) : Fin k × W := (i, x i)
    refine ⟨y, (mem_partiteTuples (ofPartitePred R A)).mpr ⟨?_, ?_⟩, funext fun _ ↦ rfl⟩
    · intro i
      exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self i, Fintype.mem_piFinset.mp hxU i⟩
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun i ↦ hUA i (Fintype.mem_piFinset.mp hxU i), hRx⟩, rfl⟩

end PartitePredLift

/-! ### Subset-cardinality averaging and Komlós superregularity extraction -/

section Extraction

variable {k : ℕ} {V : Type*} [DecidableEq V] (Γ : TauCeti.UniformHypergraph k V)

private theorem card_powersetCard_filter_mem {α : Type*} [DecidableEq α]
    {s : Finset α} {v : α} (hv : v ∈ s) {m : ℕ} (hm : 1 ≤ m) :
    #((s.powersetCard m).filter fun t ↦ v ∈ t) = (#s - 1).choose (m - 1) := by
  have hbij : #(((s.erase v).powersetCard (m - 1))) =
      #((s.powersetCard m).filter fun t ↦ v ∈ t) := by
    refine Finset.card_bij (fun u _ ↦ insert v u) ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_powersetCard.mp hu with ⟨hu_sub, hu_card⟩
      have hv_not : v ∉ u := fun hvu ↦ (Finset.mem_erase.mp (hu_sub hvu)).1 rfl
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_insert_self _ _⟩
      · exact Finset.insert_subset_iff.mpr ⟨hv, hu_sub.trans (Finset.erase_subset v s)⟩
      · rw [Finset.card_insert_of_notMem hv_not, hu_card]
        omega
    · intro u₁ hu₁ u₂ hu₂ heq
      have hv₁ : v ∉ u₁ := fun h ↦
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hu₁).1 h)).1 rfl
      have hv₂ : v ∉ u₂ := fun h ↦
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hu₂).1 h)).1 rfl
      have her := congrArg (fun t ↦ t.erase v) heq
      simpa [Finset.erase_insert hv₁, Finset.erase_insert hv₂] using her
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨ht_pow, hvt⟩
      rcases Finset.mem_powersetCard.mp ht_pow with ⟨ht_sub, ht_card⟩
      refine ⟨t.erase v, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.insert_erase hvt⟩
      · intro w hw
        rcases Finset.mem_erase.mp hw with ⟨hwv, hwt⟩
        exact Finset.mem_erase.mpr ⟨hwv, ht_sub hwt⟩
      · rw [Finset.card_erase_of_mem hvt, ht_card]
  rw [← hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hv]

private theorem sum_powersetCard_filter_tuples (S : Finset (Fin k → V))
    (A : Fin k → Finset V) (hSA : S ⊆ Fintype.piFinset A)
    {a : Fin k → ℕ} (ha_pos : ∀ i, 1 ≤ a i) :
    (∑ B ∈ Fintype.piFinset (fun i ↦ (A i).powersetCard (a i)),
        #(S.filter fun x ↦ ∀ i, x i ∈ B i)) =
      #S * ∏ i : Fin k, (#(A i) - 1).choose (a i - 1) := by
  set 𝓕 := Fintype.piFinset fun i ↦ (A i).powersetCard (a i)
  calc
    (∑ B ∈ 𝓕, #(S.filter fun x ↦ ∀ i, x i ∈ B i))
        = ∑ B ∈ 𝓕, ∑ x ∈ S, if ∀ i, x i ∈ B i then 1 else 0 := by
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [Finset.card_filter]
    _ = ∑ x ∈ S, ∑ B ∈ 𝓕, if ∀ i, x i ∈ B i then 1 else 0 := Finset.sum_comm
    _ = ∑ x ∈ S, #(𝓕.filter fun B ↦ ∀ i, x i ∈ B i) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.card_filter]
    _ = ∑ x ∈ S, ∏ i : Fin k, (#(A i) - 1).choose (a i - 1) := by
      refine Finset.sum_congr rfl fun x hxS ↦ ?_
      have hxA : ∀ i, x i ∈ A i := Fintype.mem_piFinset.mp (hSA hxS)
      have hpi_eq : (𝓕.filter fun B ↦ ∀ i, x i ∈ B i) =
          Fintype.piFinset fun i ↦ ((A i).powersetCard (a i)).filter (fun t ↦ x i ∈ t) := by
        ext B
        simp [𝓕, Fintype.mem_piFinset, forall_and]
      rw [hpi_eq, Fintype.card_piFinset]
      exact Finset.prod_congr rfl fun i _ ↦ card_powersetCard_filter_mem (hxA i) (ha_pos i)
    _ = #S * ∏ i : Fin k, (#(A i) - 1).choose (a i - 1) := by simp

/-- **Exact subset-cardinality averaging**: given `A : Fin k → Finset V` and target sizes
`1 ≤ a i ≤ #(A i)`, there exist subset tuples `B i ⊆ A i` and `C i ⊆ A i` of cardinalities
`#(B i) = #(C i) = a i` satisfying
`partiteDensity Γ C ≤ partiteDensity Γ A ≤ partiteDensity Γ B`. -/
theorem exists_powersetCard_partiteDensity_ge_and_le (A : Fin k → Finset V)
    {a : Fin k → ℕ} (ha_pos : ∀ i, 1 ≤ a i) (ha_le : ∀ i, a i ≤ #(A i)) :
    ∃ B C : Fin k → Finset V,
      (∀ i, B i ⊆ A i) ∧ (∀ i, #(B i) = a i) ∧
      (∀ i, C i ⊆ A i) ∧ (∀ i, #(C i) = a i) ∧
      partiteDensity Γ A ≤ partiteDensity Γ B ∧
      partiteDensity Γ C ≤ partiteDensity Γ A := by
  let 𝓕 := Fintype.piFinset fun i ↦ (A i).powersetCard (a i)
  have h𝓕_card : #𝓕 = ∏ i : Fin k, (#(A i)).choose (a i) := by
    simp [𝓕, Fintype.card_piFinset]
  have h𝓕_pos : 0 < #𝓕 := by
    rw [h𝓕_card]
    exact Finset.prod_pos fun i _ ↦ Nat.choose_pos (ha_le i)
  have h𝓕_ne : 𝓕.Nonempty := Finset.card_pos.mp h𝓕_pos
  have hsub_edges : partiteTuples Γ A ⊆ Fintype.piFinset A := by
    rw [partiteTuples_def]
    exact Finset.filter_subset _ _
  have hsum_e := sum_powersetCard_filter_tuples (partiteTuples Γ A) A hsub_edges ha_pos
  have hsum_all := sum_powersetCard_filter_tuples (Fintype.piFinset A) A
    (Finset.Subset.refl _) ha_pos
  have he_congr : ∀ B ∈ 𝓕,
      #((partiteTuples Γ A).filter fun x ↦ ∀ i, x i ∈ B i) = partiteEdgeCount Γ B := by
    intro B hB
    have hBA : ∀ i, B i ⊆ A i := fun i ↦
      (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hB i)).1
    rw [partiteEdgeCount_def]
    congr 1
    ext x
    simp only [Finset.mem_filter, mem_partiteTuples]
    exact ⟨fun ⟨⟨_, he⟩, hxB⟩ ↦ ⟨hxB, he⟩,
      fun ⟨hxB, he⟩ ↦ ⟨⟨fun i ↦ hBA i (hxB i), he⟩, hxB⟩⟩
  have hall_congr : ∀ B ∈ 𝓕,
      #((Fintype.piFinset A).filter fun x ↦ ∀ i, x i ∈ B i) = ∏ i : Fin k, a i := by
    intro B hB
    have hBA : ∀ i, B i ⊆ A i := fun i ↦
      (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hB i)).1
    have hBcard : ∀ i, #(B i) = a i := fun i ↦
      (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hB i)).2
    have hfilt : ((Fintype.piFinset A).filter fun x ↦ ∀ i, x i ∈ B i) = Fintype.piFinset B := by
      ext x
      simp only [Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨fun h ↦ h.2, fun hxB ↦ ⟨fun i ↦ hBA i (hxB i), hxB⟩⟩
    rw [hfilt, Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun i _ ↦ hBcard i
  rw [Finset.sum_congr rfl he_congr] at hsum_e
  rw [Finset.sum_congr rfl hall_congr, Finset.sum_const, smul_eq_mul,
    Fintype.card_piFinset A] at hsum_all
  have hcross : (∑ B ∈ 𝓕, partiteEdgeCount Γ B) * (∏ i : Fin k, #(A i)) =
      partiteEdgeCount Γ A * #𝓕 * (∏ i : Fin k, a i) := by
    calc
      (∑ B ∈ 𝓕, partiteEdgeCount Γ B) * (∏ i : Fin k, #(A i))
          = (partiteEdgeCount Γ A * ∏ i : Fin k, (#(A i) - 1).choose (a i - 1)) *
              (∏ i : Fin k, #(A i)) := by rw [hsum_e, ← partiteEdgeCount_def]
      _ = partiteEdgeCount Γ A *
            ((∏ i : Fin k, #(A i)) * ∏ i : Fin k, (#(A i) - 1).choose (a i - 1)) := by ring
      _ = partiteEdgeCount Γ A * (#𝓕 * ∏ i : Fin k, a i) := by rw [← hsum_all]
      _ = partiteEdgeCount Γ A * #𝓕 * (∏ i : Fin k, a i) := by ring
  have hprod_a_pos : (0 : ℚ) < (∏ i : Fin k, a i : ℕ) := by
    exact_mod_cast (Finset.prod_pos fun i _ ↦ ha_pos i : 0 < ∏ i : Fin k, a i)
  have hprod_A_pos : (0 : ℚ) < (∏ i : Fin k, #(A i) : ℕ) := by
    exact_mod_cast (Finset.prod_pos fun i _ ↦ (ha_pos i).trans (ha_le i) : 0 < ∏ i : Fin k, #(A i))
  have hsum_dens : ∑ B ∈ 𝓕, partiteDensity Γ B = (#𝓕 : ℚ) * partiteDensity Γ A := by
    have hdB : ∀ B ∈ 𝓕, partiteDensity Γ B =
        (partiteEdgeCount Γ B : ℚ) / ((∏ i : Fin k, a i : ℕ) : ℚ) := by
      intro B hB
      have hBcard : ∀ i, #(B i) = a i := fun i ↦
        (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hB i)).2
      rw [partiteDensity_def]
      congr 1
      norm_cast
      exact Finset.prod_congr rfl fun i _ ↦ hBcard i
    rw [Finset.sum_congr rfl hdB, ← Finset.sum_div, partiteDensity_def, div_eq_iff hprod_a_pos.ne']
    have hq : ((∑ B ∈ 𝓕, partiteEdgeCount Γ B : ℕ) : ℚ) * ((∏ i : Fin k, #(A i) : ℕ) : ℚ) =
        (partiteEdgeCount Γ A : ℚ) * (#𝓕 : ℚ) * ((∏ i : Fin k, a i : ℕ) : ℚ) := by
      exact_mod_cast hcross
    have hD_eq : (∏ i : Fin k, (#(A i) : ℚ)) = ((∏ i : Fin k, #(A i) : ℕ) : ℚ) :=
      (Nat.cast_prod _ _).symm
    rw [hD_eq]
    refine mul_right_cancel₀ hprod_A_pos.ne' ?_
    calc
      ((∑ B ∈ 𝓕, (partiteEdgeCount Γ B : ℚ))) * ((∏ i : Fin k, #(A i) : ℕ) : ℚ)
          = ((∑ B ∈ 𝓕, partiteEdgeCount Γ B : ℕ) : ℚ) * ((∏ i : Fin k, #(A i) : ℕ) : ℚ) := by
        rw [Nat.cast_sum]
      _ = (partiteEdgeCount Γ A : ℚ) * (#𝓕 : ℚ) * ((∏ i : Fin k, a i : ℕ) : ℚ) := hq
      _ = (#𝓕 : ℚ) * (((partiteEdgeCount Γ A : ℚ) / ((∏ i : Fin k, #(A i) : ℕ) : ℚ)) *
            ((∏ i : Fin k, #(A i) : ℕ) : ℚ)) * ((∏ i : Fin k, a i : ℕ) : ℚ) := by
        rw [div_mul_cancel₀ _ hprod_A_pos.ne']
        ring
      _ = (#𝓕 : ℚ) * ((partiteEdgeCount Γ A : ℚ) / ((∏ i : Fin k, #(A i) : ℕ) : ℚ)) *
            ((∏ i : Fin k, a i : ℕ) : ℚ) * ((∏ i : Fin k, #(A i) : ℕ) : ℚ) := by ring
  obtain ⟨B, hB𝓕, hBmax⟩ := 𝓕.exists_max_image (partiteDensity Γ) h𝓕_ne
  obtain ⟨C, hC𝓕, hCmin⟩ := 𝓕.exists_min_image (partiteDensity Γ) h𝓕_ne
  have h𝓕_q_pos : (0 : ℚ) < (#𝓕 : ℚ) := by exact_mod_cast h𝓕_pos
  have hd_le_B : partiteDensity Γ A ≤ partiteDensity Γ B := by
    have hle : (#𝓕 : ℚ) * partiteDensity Γ A ≤ (#𝓕 : ℚ) * partiteDensity Γ B := by
      rw [← hsum_dens]
      simpa using Finset.sum_le_card_nsmul 𝓕 (partiteDensity Γ) (partiteDensity Γ B) hBmax
    exact le_of_mul_le_mul_left hle h𝓕_q_pos
  have hC_le_d : partiteDensity Γ C ≤ partiteDensity Γ A := by
    have hle : (#𝓕 : ℚ) * partiteDensity Γ C ≤ (#𝓕 : ℚ) * partiteDensity Γ A := by
      rw [← hsum_dens]
      simpa using Finset.card_nsmul_le_sum 𝓕 (partiteDensity Γ) (partiteDensity Γ C) hCmin
    exact le_of_mul_le_mul_left hle h𝓕_q_pos
  exact ⟨B, C,
    fun i ↦ (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hB𝓕 i)).1,
    fun i ↦ (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hB𝓕 i)).2,
    fun i ↦ (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hC𝓕 i)).1,
    fun i ↦ (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hC𝓕 i)).2,
    hd_le_B, hC_le_d⟩

private theorem sum_bool_split_tuples (S : Finset (Fin k → V))
    (A A₁ : Fin k → Finset V) (hSA : S ⊆ Fintype.piFinset A) :
    (∑ b : Fin k → Bool,
        #(S.filter fun x ↦ ∀ i, x i ∈ (if b i then A₁ i else A i \ A₁ i))) = #S := by
  set P : (Fin k → Bool) → Fin k → Finset V := fun b i ↦ if b i then A₁ i else A i \ A₁ i
  classical
  have hdisj : ∀ b₁ ∈ (Finset.univ : Finset (Fin k → Bool)),
      ∀ b₂ ∈ (Finset.univ : Finset (Fin k → Bool)), b₁ ≠ b₂ →
      Disjoint (S.filter fun x ↦ ∀ i, x i ∈ P b₁ i) (S.filter fun x ↦ ∀ i, x i ∈ P b₂ i) := by
    intro b₁ _ b₂ _ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    funext i
    have h1 := (Finset.mem_filter.mp hx₁).2 i
    have h2 := (Finset.mem_filter.mp hx₂).2 i
    cases hb₁ : b₁ i <;> cases hb₂ : b₂ i
    · rfl
    · simp only [P, hb₁, hb₂] at h1 h2
      exact absurd h2 (Finset.mem_sdiff.mp h1).2
    · simp only [P, hb₁, hb₂] at h1 h2
      exact absurd h1 (Finset.mem_sdiff.mp h2).2
    · rfl
  have hunion : (Finset.univ : Finset (Fin k → Bool)).biUnion
      (fun b ↦ S.filter fun x ↦ ∀ i, x i ∈ P b i) = S := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨fun ⟨_, hxS, _⟩ ↦ hxS, fun hxS ↦ ?_⟩
    refine ⟨fun i ↦ decide (x i ∈ A₁ i), hxS, fun i ↦ ?_⟩
    by_cases hx₁ : x i ∈ A₁ i
    · simp [P, hx₁]
    · simp [P, hx₁, Finset.mem_sdiff, Fintype.mem_piFinset.mp (hSA hxS) i]
  rw [← Finset.card_biUnion hdisj, hunion]

private theorem one_le_k_and_two_le_n_of_not_isSuperregular {α β : ℝ}
    (hα0 : 0 < α) (hβ0 : 0 < β)
    {A : Fin k → Finset V} {n : ℕ} (hn : ∀ i, #(A i) = n)
    (hd : 2 * β ≤ (partiteDensity Γ A : ℝ)) (hnot : ¬ IsSuperregular Γ α β A) :
    1 ≤ k ∧ 2 ≤ n := by
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    apply hnot
    intro U _ _
    have hUA : U = A := Subsingleton.elim U A
    rw [hUA]
    linarith
  refine ⟨hk_pos, ?_⟩
  by_contra hn2
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hd0 : partiteDensity Γ A = 0 :=
      partiteDensity_eq_zero_of_card_eq_zero Γ (hn ⟨0, hk_pos⟩)
    rw [hd0, Rat.cast_zero] at hd
    linarith
  · have hn1 : n = 1 := by omega
    apply hnot
    intro U hUA hUcard
    have hU_eq : U = A := by
      funext i
      refine Finset.eq_of_subset_of_card_le (hUA i) ?_
      have hpos : (0 : ℝ) < (#(U i) : ℝ) := by
        have hUi := hUcard i
        rw [hn i, hn1, Nat.cast_one, mul_one] at hUi
        linarith
      have hge1 : 1 ≤ #(U i) := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hpos
      have hn_i := hn i
      omega
    rw [hU_eq]
    linarith

/-- **Single-step density boosting under non-superregularity**: if `0 < α, β < 1 / 4`,
`#(A i) = n` for all `i : Fin k`, `2 * β ≤ partiteDensity Γ A`, and `A` is not
`(\alpha, \beta)`-superregular in `Γ`, then there exist subsets `B i ⊆ A i` of common size
`m ≥ α * n` with `(1 + α ^ k / 2) * partiteDensity Γ A ≤ partiteDensity Γ B`. -/
theorem exists_subset_partiteDensity_ge_of_not_isSuperregular {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 4) (hβ0 : 0 < β)
    {A : Fin k → Finset V} {n : ℕ} (hn : ∀ i, #(A i) = n)
    (hd : 2 * β ≤ (partiteDensity Γ A : ℝ)) (hnot : ¬ IsSuperregular Γ α β A) :
    ∃ (B : Fin k → Finset V) (m : ℕ),
      (∀ i, B i ⊆ A i) ∧
      α * (n : ℝ) ≤ (m : ℝ) ∧
      (∀ i, #(B i) = m) ∧
      (1 + α ^ k / 2) * (partiteDensity Γ A : ℝ) ≤ (partiteDensity Γ B : ℝ) := by
  obtain ⟨hk_pos, hn_ge2⟩ :=
    one_le_k_and_two_le_n_of_not_isSuperregular Γ hα0 hβ0 hn hd hnot
  rw [isSuperregular_def] at hnot
  push Not at hnot
  rcases hnot with ⟨U, hUA, hUcard, hU_lt⟩
  let r : ℕ := ⌈α * (n : ℝ)⌉₊
  have hr_ge_αn : α * (n : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
  have hr_pos : 1 ≤ r := Nat.ceil_pos.mpr (by positivity)
  have hr_le_U : ∀ i, r ≤ #(U i) := fun i ↦ Nat.ceil_le.mpr (by simpa [hn i] using hUcard i)
  obtain ⟨_, A₁, _, _, hA₁U, hA₁card, _, hA₁_le_U⟩ :=
    exists_powersetCard_partiteDensity_ge_and_le Γ U (fun _ ↦ hr_pos) hr_le_U
  have hA₁A : ∀ i, A₁ i ⊆ A i := fun i ↦ (hA₁U i).trans (hUA i)
  have h2r_le_n : 2 * r ≤ n := by
    have hr_lt : (r : ℝ) < (1 / 4 : ℝ) * (n : ℝ) + 1 := by
      have h1 : (r : ℝ) < α * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hn_pos_r : (0 : ℝ) < (n : ℝ) := by positivity
      nlinarith [hn_pos_r]
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
    have h2r_lt : ((2 * r : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast h2r_lt)
  let P (b : Fin k → Bool) (i : Fin k) : Finset V := if b i then A₁ i else A i \ A₁ i
  have hP_sub : ∀ b i, P b i ⊆ A i := by
    intro b i
    dsimp only [P]
    split_ifs
    · exact hA₁A i
    · exact Finset.sdiff_subset
  have hP_ge_r : ∀ b i, r ≤ #(P b i) := by
    intro b i
    dsimp only [P]
    split_ifs
    · rw [hA₁card i]
    · rw [Finset.card_sdiff_of_subset (hA₁A i), hn i, hA₁card i]
      omega
  let b₀ : Fin k → Bool := fun _ ↦ true
  have hPb₀ : P b₀ = A₁ := by rfl
  have hsum_e := sum_bool_split_tuples (partiteTuples Γ A) A A₁
    (by rw [partiteTuples_def]; exact Finset.filter_subset _ _)
  have hsum_all := sum_bool_split_tuples (Fintype.piFinset A) A A₁
    (Finset.Subset.refl _)
  have he_P : ∀ b : Fin k → Bool,
      #((partiteTuples Γ A).filter fun x ↦ ∀ i, x i ∈ P b i) = partiteEdgeCount Γ (P b) := by
    intro b
    rw [partiteEdgeCount_def]
    congr 1
    ext x
    simp only [Finset.mem_filter, mem_partiteTuples]
    exact ⟨fun ⟨⟨_, he⟩, hxP⟩ ↦ ⟨hxP, he⟩,
      fun ⟨hxP, he⟩ ↦ ⟨⟨fun i ↦ hP_sub b i (hxP i), he⟩, hxP⟩⟩
  have hall_P : ∀ b : Fin k → Bool,
      #((Fintype.piFinset A).filter fun x ↦ ∀ i, x i ∈ P b i) = ∏ i : Fin k, #(P b i) := by
    intro b
    have hf : ((Fintype.piFinset A).filter fun x ↦ ∀ i, x i ∈ P b i) =
        Fintype.piFinset (P b) := by
      ext x
      simp only [Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨fun h ↦ h.2, fun hxP ↦ ⟨fun i ↦ hP_sub b i (hxP i), hxP⟩⟩
    rw [hf, Fintype.card_piFinset]
  rw [Finset.sum_congr rfl fun b _ ↦ he_P b, ← partiteEdgeCount_def] at hsum_e
  rw [Finset.sum_congr rfl fun b _ ↦ hall_P b] at hsum_all
  have hprod_A : ∏ i : Fin k, #(A i) = n ^ k := by simp [hn]
  have hprod_A₁ : ∏ i : Fin k, #(A₁ i) = r ^ k := by simp [hA₁card]
  rw [Fintype.card_piFinset, hprod_A] at hsum_all
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₀), hPb₀] at hsum_e hsum_all
  rw [hprod_A₁] at hsum_all
  set d : ℝ := (partiteDensity Γ A : ℝ)
  have hd_pos : 0 < d := by linarith
  have heA_eq : (partiteEdgeCount Γ A : ℝ) = d * (n : ℝ) ^ k := by
    have hn_pow_ne : (n : ℝ) ^ k ≠ 0 := by positivity
    dsimp only [d]
    rw [partiteDensity_def, ← Nat.cast_prod, hprod_A, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_natCast, Nat.cast_pow]
    exact (div_mul_cancel₀ _ hn_pow_ne).symm
  have heA₁_le : (partiteEdgeCount Γ A₁ : ℝ) ≤ (d / 2) * (r : ℝ) ^ k := by
    have hr_pow_ne : (r : ℝ) ^ k ≠ 0 := by positivity
    have hd₁_lt : (partiteDensity Γ A₁ : ℝ) ≤ d / 2 := by
      have hcast : (partiteDensity Γ A₁ : ℝ) ≤ (partiteDensity Γ U : ℝ) := by
        exact_mod_cast hA₁_le_U
      linarith
    have he₁_eq : (partiteEdgeCount Γ A₁ : ℝ) = (partiteDensity Γ A₁ : ℝ) * (r : ℝ) ^ k := by
      rw [partiteDensity_def, ← Nat.cast_prod, hprod_A₁, Rat.cast_div, Rat.cast_natCast,
        Rat.cast_natCast, Nat.cast_pow]
      exact (div_mul_cancel₀ _ hr_pow_ne).symm
    rw [he₁_eq]
    exact mul_le_mul_of_nonneg_right hd₁_lt (by positivity)
  have hsum_ge :
      ∑ b ∈ Finset.univ.erase b₀,
        (1 + α ^ k / 2) * d * ((∏ i : Fin k, #(P b i) : ℕ) : ℝ) ≤
      ∑ b ∈ Finset.univ.erase b₀, (partiteEdgeCount Γ (P b) : ℝ) := by
    rw [← Finset.mul_sum]
    have hsum_all_r : ((r : ℝ) ^ k) +
        ∑ b ∈ Finset.univ.erase b₀, ((∏ i : Fin k, #(P b i) : ℕ) : ℝ) = (n : ℝ) ^ k := by
      exact_mod_cast hsum_all
    have hsum_e_r : (partiteEdgeCount Γ A₁ : ℝ) +
        ∑ b ∈ Finset.univ.erase b₀, (partiteEdgeCount Γ (P b) : ℝ) =
        (partiteEdgeCount Γ A : ℝ) := by
      exact_mod_cast hsum_e
    have hαn_pow : (α * (n : ℝ)) ^ k ≤ (r : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) hr_ge_αn k
    rw [mul_pow] at hαn_pow
    have hS_eq : (∑ b ∈ Finset.univ.erase b₀, ((∏ i : Fin k, #(P b i) : ℕ) : ℝ)) =
        (n : ℝ) ^ k - (r : ℝ) ^ k := eq_sub_of_add_eq' hsum_all_r
    rw [hS_eq]
    have hident : (1 + α ^ k / 2) * d * ((n : ℝ) ^ k - (r : ℝ) ^ k) =
        d * (n : ℝ) ^ k - (d / 2) * (r : ℝ) ^ k -
          (1 / 2) * (d * (r : ℝ) ^ k - d * (α ^ k * (n : ℝ) ^ k)) -
          (1 / 2) * (d * (α ^ k * (r : ℝ) ^ k)) := by ring
    have hmul_αn : d * (α ^ k * (n : ℝ) ^ k) ≤ d * (r : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left hαn_pow hd_pos.le
    have hmul_αr : 0 ≤ d * (α ^ k * (r : ℝ) ^ k) := by positivity
    linarith [hident]
  have herase_ne : (Finset.univ.erase b₀).Nonempty := by
    refine ⟨fun _ ↦ false, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    intro h
    have h0 := congrFun h ⟨0, hk_pos⟩
    simp [b₀] at h0
  obtain ⟨b_opt, _, hb_opt_ge⟩ := Finset.exists_le_of_sum_le herase_ne hsum_ge
  have hprod_pos : (0 : ℝ) < ((∏ i : Fin k, #(P b_opt i) : ℕ) : ℝ) := by
    have hp : 0 < ∏ i : Fin k, #(P b_opt i) :=
      Finset.prod_pos fun i _ ↦ hr_pos.trans (hP_ge_r b_opt i)
    exact_mod_cast hp
  have hd_b_opt : (1 + α ^ k / 2) * d ≤ (partiteDensity Γ (P b_opt) : ℝ) := by
    rw [partiteDensity_def, ← Nat.cast_prod, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
      le_div_iff₀ hprod_pos]
    exact hb_opt_ge
  obtain ⟨B, _, hBP, hBcard, _, _, hPb_le_B, _⟩ :=
    exists_powersetCard_partiteDensity_ge_and_le Γ (P b_opt) (fun _ ↦ hr_pos) (hP_ge_r b_opt)
  have hcast_B : (partiteDensity Γ (P b_opt) : ℝ) ≤ (partiteDensity Γ B : ℝ) := by
    exact_mod_cast hPb_le_B
  exact ⟨B, r, fun i ↦ (hBP i).trans (hP_sub b_opt i), hr_ge_αn, hBcard, hd_b_opt.trans hcast_B⟩

private theorem div_three_le_log_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (2 / 3 : ℝ) * x ≤ Real.log (1 + x) := by
  have h1x_pos : 0 < 1 + x := by linarith
  have hexp := Real.add_one_le_exp (-Real.log (1 + x))
  rw [Real.exp_neg, Real.exp_log h1x_pos] at hexp
  have hinv : 1 - (1 + x)⁻¹ ≤ Real.log (1 + x) := by linarith
  have hfrac : (2 / 3 : ℝ) * x ≤ 1 - (1 + x)⁻¹ := by
    have hrew : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    rw [hrew, le_div_iff₀ h1x_pos]
    nlinarith
  exact hfrac.trans hinv

private theorem exists_isSuperregular_iter {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 4) (hβ0 : 0 < β) :
    let T : ℕ := ⌊(3 : ℝ) * (α ^ k)⁻¹ * Real.log (β⁻¹)⌋₊
    ∀ (rem s : ℕ), s + rem = T →
    ∀ {C : Fin k → Finset V} {m : ℕ},
      (∀ i, #(C i) = m) →
      (1 + α ^ k / 2) ^ s * (2 * β) ≤ (partiteDensity Γ C : ℝ) →
      ∃ (B : Fin k → Finset V) (m' : ℕ),
        (∀ i, B i ⊆ C i) ∧
        α ^ rem * (m : ℝ) ≤ (m' : ℝ) ∧
        (∀ i, #(B i) = m') ∧
        2 * β ≤ (partiteDensity Γ B : ℝ) ∧
        IsSuperregular Γ α β B := by
  intro T rem
  have h1_base : (1 : ℝ) ≤ 1 + α ^ k / 2 := by
    have h0 : 0 ≤ α ^ k / 2 := by positivity
    linarith
  induction rem with
  | zero =>
    intro s hs C m hm hd
    rw [add_zero] at hs
    subst hs
    by_cases hsr : IsSuperregular Γ α β C
    · have hd2 : 2 * β ≤ (partiteDensity Γ C : ℝ) := by
        have h1 : (1 : ℝ) ≤ (1 + α ^ k / 2) ^ T := one_le_pow₀ h1_base
        nlinarith
      exact ⟨C, m, fun _ ↦ Finset.Subset.refl _, by simp, hm, hd2, hsr⟩
    · exfalso
      have hd2 : 2 * β ≤ (partiteDensity Γ C : ℝ) := by
        have h1 : (1 : ℝ) ≤ (1 + α ^ k / 2) ^ T := one_le_pow₀ h1_base
        nlinarith
      obtain ⟨B, _, _, _, _, hdB⟩ :=
        exists_subset_partiteDensity_ge_of_not_isSuperregular Γ hα0 hα1 hβ0 hm hd2 hsr
      have hdB_le1 : (partiteDensity Γ B : ℝ) ≤ 1 := by exact_mod_cast partiteDensity_le_one Γ B
      have hpow_le1 : (1 + α ^ k / 2) ^ (T + 1) * (2 * β) ≤ 1 := by
        calc
          (1 + α ^ k / 2) ^ (T + 1) * (2 * β)
              = (1 + α ^ k / 2) * ((1 + α ^ k / 2) ^ T * (2 * β)) := by ring
          _ ≤ (1 + α ^ k / 2) * (partiteDensity Γ C : ℝ) :=
            mul_le_mul_of_nonneg_left hd (by positivity)
          _ ≤ (partiteDensity Γ B : ℝ) := hdB
          _ ≤ 1 := hdB_le1
      have hαk_le1 : α ^ k ≤ 1 := pow_le_one₀ hα0.le (by linarith)
      have hlog_ge : α ^ k / 3 ≤ Real.log (1 + α ^ k / 2) := by
        have h := div_three_le_log_one_add (by positivity : 0 ≤ α ^ k / 2) (by linarith)
        linarith
      have hT_gt : (3 : ℝ) * (α ^ k)⁻¹ * Real.log (β⁻¹) < ((T + 1 : ℕ) : ℝ) := by
        push_cast
        exact Nat.lt_floor_add_one _
      have hmul_log : Real.log (β⁻¹) < ((T + 1 : ℕ) : ℝ) * Real.log (1 + α ^ k / 2) := by
        have h1 : Real.log (β⁻¹) < ((T + 1 : ℕ) : ℝ) * (α ^ k / 3) := by
          have hm := mul_lt_mul_of_pos_right hT_gt (show 0 < α ^ k / 3 by positivity)
          have hlhs : (3 : ℝ) * (α ^ k)⁻¹ * Real.log (β⁻¹) * (α ^ k / 3) = Real.log (β⁻¹) := by
            field_simp
          linarith
        have h2 : ((T + 1 : ℕ) : ℝ) * (α ^ k / 3) ≤
            ((T + 1 : ℕ) : ℝ) * Real.log (1 + α ^ k / 2) :=
          mul_le_mul_of_nonneg_left hlog_ge (by positivity)
        linarith
      have hexp_lt := Real.exp_lt_exp.mpr hmul_log
      rw [Real.exp_log (inv_pos.mpr hβ0), Real.exp_nat_mul,
        Real.exp_log (by positivity : 0 < 1 + α ^ k / 2)] at hexp_lt
      have hgt2 : 2 < (1 + α ^ k / 2) ^ (T + 1) * (2 * β) := by
        have hm := mul_lt_mul_of_pos_right hexp_lt (by positivity : 0 < 2 * β)
        have hlhs : β⁻¹ * (2 * β) = 2 := by field_simp
        linarith
      linarith
  | succ rem ih =>
    intro s hs C m hm hd
    by_cases hsr : IsSuperregular Γ α β C
    · have hd2 : 2 * β ≤ (partiteDensity Γ C : ℝ) := by
        have h1 : (1 : ℝ) ≤ (1 + α ^ k / 2) ^ s := one_le_pow₀ h1_base
        nlinarith
      have hα_le1 : α ^ (rem + 1) ≤ 1 := pow_le_one₀ hα0.le (by linarith)
      exact ⟨C, m, fun _ ↦ Finset.Subset.refl _,
        by nlinarith [show (0 : ℝ) ≤ m by positivity], hm, hd2, hsr⟩
    · have hd2 : 2 * β ≤ (partiteDensity Γ C : ℝ) := by
        have h1 : (1 : ℝ) ≤ (1 + α ^ k / 2) ^ s := one_le_pow₀ h1_base
        nlinarith
      obtain ⟨C₁, m₁, hC₁C, hm₁_ge, hm₁_card, hdC₁⟩ :=
        exists_subset_partiteDensity_ge_of_not_isSuperregular Γ hα0 hα1 hβ0 hm hd2 hsr
      have hs1 : (s + 1) + rem = T := by omega
      have hd_next : (1 + α ^ k / 2) ^ (s + 1) * (2 * β) ≤ (partiteDensity Γ C₁ : ℝ) := by
        calc
          (1 + α ^ k / 2) ^ (s + 1) * (2 * β)
              = (1 + α ^ k / 2) * ((1 + α ^ k / 2) ^ s * (2 * β)) := by ring
          _ ≤ (1 + α ^ k / 2) * (partiteDensity Γ C : ℝ) :=
            mul_le_mul_of_nonneg_left hd (by positivity)
          _ ≤ (partiteDensity Γ C₁ : ℝ) := hdC₁
      obtain ⟨B, m', hBC₁, hm'_ge, hm'_card, hd2B, hsrB⟩ := ih (s + 1) hs1 hm₁_card hd_next
      refine ⟨B, m', fun i ↦ (hBC₁ i).trans (hC₁C i), ?_, hm'_card, hd2B, hsrB⟩
      calc
        α ^ (rem + 1) * (m : ℝ) = α ^ rem * (α * (m : ℝ)) := by ring
        _ ≤ α ^ rem * (m₁ : ℝ) := mul_le_mul_of_nonneg_left hm₁_ge (by positivity)
        _ ≤ (m' : ℝ) := hm'_ge

/-- **Komlós dense-to-superregular subset extraction**: if `0 < α, β < 1 / 4`, `#(A i) = n` for all
`i : Fin k`, and `2 * β ≤ partiteDensity Γ A`, then there exist subsets `B i ⊆ A i` of common size
`m ≥ α ^ (3 * α ^ (-k) * log (β⁻¹)) * n` such that `B` is `(\alpha, \beta)`-superregular in `Γ`. -/
theorem exists_isSuperregular_subsets {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 4) (hβ0 : 0 < β) (hβ1 : β < 1 / 4)
    {A : Fin k → Finset V} {n : ℕ} (hn : ∀ i, #(A i) = n)
    (hd : 2 * β ≤ (partiteDensity Γ A : ℝ)) :
    ∃ (B : Fin k → Finset V) (m : ℕ),
      (∀ i, B i ⊆ A i) ∧
      α ^ ((3 : ℝ) * α ^ (-(k : ℝ)) * Real.log (β⁻¹)) * (n : ℝ) ≤ (m : ℝ) ∧
      (∀ i, #(B i) = m) ∧
      IsSuperregular Γ α β B := by
  let T : ℕ := ⌊(3 : ℝ) * (α ^ k)⁻¹ * Real.log (β⁻¹)⌋₊
  obtain ⟨B, m, hBA, hm_ge, hm_card, _, hsrB⟩ :=
    exists_isSuperregular_iter Γ hα0 hα1 hβ0 T 0 (Nat.zero_add T) hn (by simpa using hd)
  refine ⟨B, m, hBA, ?_, hm_card, hsrB⟩
  have hlog_pos : 0 ≤ Real.log (β⁻¹) :=
    Real.log_nonneg ((one_le_inv₀ hβ0).mpr (by linarith))
  have hrpow_inv : α ^ (-(k : ℝ)) = (α ^ k)⁻¹ := by
    rw [Real.rpow_neg hα0.le, Real.rpow_natCast]
  have hT_le : (T : ℝ) ≤ (3 : ℝ) * α ^ (-(k : ℝ)) * Real.log (β⁻¹) := by
    rw [hrpow_inv]
    exact Nat.floor_le (by positivity)
  have hrpow_le : α ^ ((3 : ℝ) * α ^ (-(k : ℝ)) * Real.log (β⁻¹)) ≤ α ^ T := by
    rw [← Real.rpow_natCast α T]
    exact Real.rpow_le_rpow_of_exponent_ge hα0 (by linarith) hT_le
  exact (mul_le_mul_of_nonneg_right hrpow_le (Nat.cast_nonneg n)).trans hm_ge

private theorem exists_isSuperregular_partition_aux {α β c d : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 4) (hβ0 : 0 < β) (hβ1 : β < 1 / 4)
    (hd_ge : 2 * β ≤ d)
    (hk_pos : 1 ≤ k) {A : Fin k → Finset V} {N : ℕ} (hN : ∀ i, #(A i) = N)
    (hsrA : IsSuperregular Γ c d A) :
    let γ : ℝ := α ^ ((3 : ℝ) * α ^ (-(k : ℝ)) * Real.log (β⁻¹)) * c
    ∀ (M : ℕ) {U : Fin k → Finset V},
      (∀ i, U i ⊆ A i) →
      (∀ i, #(U i) = M) →
      c * (N : ℝ) ≤ (M : ℝ) →
      ∃ (r : ℕ) (P : Fin r → Fin k → Finset V) (m : Fin r → ℕ),
        1 ≤ r ∧
        (∀ j i, P j i ⊆ U i) ∧
        (∀ i, (Set.univ : Set (Fin r)).PairwiseDisjoint (fun j ↦ P j i)) ∧
        (∀ j, γ * (N : ℝ) ≤ (m j : ℝ) ∧ ∀ i, #(P j i) = m j) ∧
        (∀ j, IsSuperregular Γ α β (P j)) ∧
        ((M - ∑ j : Fin r, m j : ℕ) : ℝ) < c * (N : ℝ) := by
  intro γ M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro U hUA hUM hcM
    have hdU : 2 * β ≤ (partiteDensity Γ U : ℝ) :=
      hd_ge.trans (hsrA U hUA fun i ↦ by simpa [hN i, hUM i] using hcM)
    obtain ⟨B, m₀, hBU, hm₀_ge, hm₀_card, hsrB⟩ :=
      exists_isSuperregular_subsets Γ hα0 hα1 hβ0 hβ1 hUM hdU
    have hm₀_γ : γ * (N : ℝ) ≤ (m₀ : ℝ) := by
      dsimp only [γ]
      calc
        α ^ ((3 : ℝ) * α ^ (-(k : ℝ)) * Real.log (β⁻¹)) * c * (N : ℝ)
            = α ^ ((3 : ℝ) * α ^ (-(k : ℝ)) * Real.log (β⁻¹)) * (c * (N : ℝ)) := by ring
        _ ≤ α ^ ((3 : ℝ) * α ^ (-(k : ℝ)) * Real.log (β⁻¹)) * (M : ℝ) :=
          mul_le_mul_of_nonneg_left hcM (by positivity)
        _ ≤ (m₀ : ℝ) := hm₀_ge
    have hm₀_pos : 1 ≤ m₀ := by
      by_contra hm0
      have hz : m₀ = 0 := by omega
      have hd0 : partiteDensity Γ B = 0 :=
        partiteDensity_eq_zero_of_card_eq_zero Γ ((hm₀_card ⟨0, hk_pos⟩).trans hz)
      have hβ_le0 : β ≤ (partiteDensity Γ B : ℝ) :=
        hsrB B (fun _ ↦ Finset.Subset.refl _) fun i ↦ by
          rw [hm₀_card i, hz]
          simp
      rw [hd0, Rat.cast_zero] at hβ_le0
      linarith
    have hm₀_le_M : m₀ ≤ M := by
      simpa [hm₀_card ⟨0, hk_pos⟩, hUM ⟨0, hk_pos⟩] using
        Finset.card_le_card (hBU ⟨0, hk_pos⟩)
    by_cases hrem : ((M - m₀ : ℕ) : ℝ) < c * (N : ℝ)
    · refine ⟨1, fun _ ↦ B, fun _ ↦ m₀, le_rfl, fun _ i ↦ hBU i, ?_,
        fun _ ↦ ⟨hm₀_γ, hm₀_card⟩, fun _ ↦ hsrB, by simpa using hrem⟩
      intro i x _ y _ hxy
      exact absurd (Subsingleton.elim x y) hxy
    · push Not at hrem
      let U' (i : Fin k) : Finset V := U i \ B i
      have hU'U : ∀ i, U' i ⊆ U i := fun _ ↦ Finset.sdiff_subset
      have hU'A : ∀ i, U' i ⊆ A i := fun i ↦ (hU'U i).trans (hUA i)
      have hU'card : ∀ i, #(U' i) = M - m₀ := fun i ↦ by
        rw [Finset.card_sdiff_of_subset (hBU i), hUM i, hm₀_card i]
      have hlt_M : M - m₀ < M := by omega
      obtain ⟨r', P', m', hr'1, hP'U', hP'disj, hm'_spec, hP'sr, hrem'⟩ :=
        ih (M - m₀) hlt_M hU'A hU'card hrem
      let P : Fin (r' + 1) → Fin k → Finset V := Fin.cons B P'
      let m : Fin (r' + 1) → ℕ := Fin.cons m₀ m'
      refine ⟨r' + 1, P, m, by omega, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        refine Fin.cases (fun i ↦ hBU i) (fun j' i ↦ (hP'U' j' i).trans (hU'U i)) j
      · intro i x _ y _ hxy
        change Disjoint (P x i) (P y i)
        revert hxy
        refine Fin.cases ?_ ?_ x
        · refine Fin.cases (fun h ↦ absurd rfl h) (fun y' _ ↦ ?_) y
          dsimp only [P, Fin.cons_zero, Fin.cons_succ]
          exact Disjoint.symm (disjoint_sdiff_self_left.mono_left (hP'U' y' i))
        · intro x'
          refine Fin.cases (fun _ ↦ ?_) (fun y' hxy' ↦ ?_) y
          · dsimp only [P, Fin.cons_zero, Fin.cons_succ]
            exact disjoint_sdiff_self_left.mono_left (hP'U' x' i)
          · dsimp only [P, Fin.cons_succ]
            exact hP'disj i (Set.mem_univ x') (Set.mem_univ y')
              fun h ↦ hxy' (congrArg Fin.succ h)
      · intro j
        exact Fin.cases ⟨hm₀_γ, hm₀_card⟩ hm'_spec j
      · intro j
        exact Fin.cases hsrB hP'sr j
      · have hsum_cons : ∑ j : Fin (r' + 1), m j = m₀ + ∑ j' : Fin r', m' j' :=
          Fin.sum_cons m₀ m'
        have hsub_eq : M - (m₀ + ∑ j' : Fin r', m' j') = (M - m₀) - ∑ j' : Fin r', m' j' :=
          Nat.sub_add_eq M m₀ _
        simpa [hsum_cons, hsub_eq] using hrem'

/-- **Greedy superregular partition extraction**: if `0 < α, β < 1 / 4`, `0 < c ≤ 1`,
`2 * β ≤ d`, `#(A i) = N` for all `i : Fin k`, and `A` is `(c, d)`-superregular in `Γ`, then
there exist `r ≥ 1`, a family `P : Fin r → Fin k → Finset V` of pairwise-disjoint
`(\alpha, \beta)`-superregular $k$-tuples inside `A` with uniform tuple sizes
`m j ≥ α ^ (3 * α ^ (-k) * log (β⁻¹)) * c * N`, and remainder sets `A₀ i = A i \ ⋃ j, P j i` of
cardinality `< c * N`. -/
theorem exists_isSuperregular_partition {α β c d : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 4) (hβ0 : 0 < β) (hβ1 : β < 1 / 4)
    (hc1 : c ≤ 1) (hd_ge : 2 * β ≤ d)
    {A : Fin k → Finset V} {N : ℕ} (hN : ∀ i, #(A i) = N)
    (hsrA : IsSuperregular Γ c d A) :
    (k = 0 ∨ 1 ≤ N) ∧
    ∃ (r : ℕ) (P : Fin r → Fin k → Finset V) (m : Fin r → ℕ),
      1 ≤ r ∧
      (∀ j i, P j i ⊆ A i) ∧
      (∀ i, (Set.univ : Set (Fin r)).PairwiseDisjoint (fun j ↦ P j i)) ∧
      (∀ j,
        α ^ ((3 : ℝ) * α ^ (-(k : ℝ)) * Real.log (β⁻¹)) * c * (N : ℝ) ≤ (m j : ℝ) ∧
        ∀ i, #(P j i) = m j) ∧
      (∀ j, IsSuperregular Γ α β (P j)) ∧
      ∀ i, (#(A i \ Finset.univ.biUnion fun j ↦ P j i) : ℝ) < c * (N : ℝ) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hd_all : d ≤ (partiteDensity Γ A : ℝ) :=
      hsrA A (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
    refine ⟨Or.inl rfl, 1, fun _ ↦ Fin.elim0,
      fun _ ↦ ⌈α ^ ((3 : ℝ) * α ^ (-((0 : ℕ) : ℝ)) * Real.log (β⁻¹)) * c * (N : ℝ)⌉₊,
      le_rfl, fun _ i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_, ?_, fun i ↦ Fin.elim0 i⟩
    · intro _
      exact ⟨Nat.le_ceil _, fun i ↦ Fin.elim0 i⟩
    · intro _ U _ _
      have hUA : U = A := Subsingleton.elim U A
      rw [hUA]
      linarith
  have hk_pos : 1 ≤ k := by omega
  have hN_pos : 1 ≤ N := by
    by_contra hN0
    have hz : N = 0 := by omega
    have hd0 : partiteDensity Γ A = 0 :=
      partiteDensity_eq_zero_of_card_eq_zero Γ ((hN ⟨0, hk_pos⟩).trans hz)
    have hd_le0 : d ≤ (partiteDensity Γ A : ℝ) :=
      hsrA A (fun _ ↦ Finset.Subset.refl _) fun i ↦ by rw [hN i, hz]; simp
    rw [hd0, Rat.cast_zero] at hd_le0
    linarith
  have hcN_le : c * (N : ℝ) ≤ (N : ℝ) :=
    mul_le_of_le_one_left (Nat.cast_nonneg N) hc1
  obtain ⟨r, P, m, hr1, hPA, hPdisj, hm_spec, hPsr, hrem⟩ :=
    exists_isSuperregular_partition_aux Γ hα0 hα1 hβ0 hβ1 hd_ge hk_pos hN hsrA N
      (fun _ ↦ Finset.Subset.refl _) hN hcN_le
  refine ⟨Or.inr hN_pos, r, P, m, hr1, hPA, hPdisj, hm_spec, hPsr, fun i ↦ ?_⟩
  have hbi_sub : (Finset.univ.biUnion fun j ↦ P j i) ⊆ A i :=
    Finset.biUnion_subset.mpr fun j _ ↦ hPA j i
  have hbi_card : #(Finset.univ.biUnion fun j ↦ P j i) = ∑ j : Fin r, m j := by
    rw [Finset.card_biUnion fun x _ y _ hxy ↦ hPdisj i (Set.mem_univ x) (Set.mem_univ y) hxy]
    exact Finset.sum_congr rfl fun j _ ↦ (hm_spec j).2 i
  rw [Finset.card_sdiff_of_subset hbi_sub, hN i, hbi_card]
  exact hrem

/-- **Sharpness of `c ≤ 1` in `exists_isSuperregular_partition`**: at `k = 1`, `N = 1`, `c = 2`,
`d = 1`, `α = 1 / 8`, `β = 1 / 8` in the empty `1`-uniform hypergraph on `Fin 1`, the singleton
tuple `A _ = univ` is vacuously `(2, 1)`-superregular (`∀ U ⊆ A, #(U 0) ≥ 2` is empty), yet no
`r ≥ 1` admits an `(1 / 8, 1 / 8)`-superregular tuple `P 0` of positive size `m 0 ≥ γ * 2 * 1`. -/
theorem not_exists_isSuperregular_partition_of_one_lt_c :
    let Γ : TauCeti.UniformHypergraph 1 (Fin 1) := TauCeti.UniformHypergraph.empty 1 (Fin 1)
    let A : Fin 1 → Finset (Fin 1) := fun _ ↦ Finset.univ
    let α : ℝ := 1 / 8
    let β : ℝ := 1 / 8
    let c : ℝ := 2
    let d : ℝ := 1
    0 < α ∧ α < 1 / 4 ∧ 0 < β ∧ β < 1 / 4 ∧ 0 < c ∧ 2 * β ≤ d ∧
    (∀ i, #(A i) = 1) ∧
    IsSuperregular Γ c d A ∧
    ¬ ∃ (r : ℕ) (P : Fin r → Fin 1 → Finset (Fin 1)) (m : Fin r → ℕ),
        1 ≤ r ∧
        (∀ j,
          α ^ ((3 : ℝ) * α ^ (-(1 : ℝ)) * Real.log (β⁻¹)) * c * (1 : ℝ) ≤ (m j : ℝ) ∧
          ∀ i, #(P j i) = m j) ∧
        (∀ j, IsSuperregular Γ α β (P j)) := by
  intro Γ A α β c d
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ ↦ by simp [A], ?_, ?_⟩
  · intro U hUA hUcard
    have hle1 : #(U 0) ≤ 1 := (Finset.card_le_card (hUA 0)).trans (by simp [A])
    have hge2 : (2 : ℝ) ≤ (#(U 0) : ℝ) := by simpa [A, c] using hUcard 0
    have hle1_r : (#(U 0) : ℝ) ≤ 1 := by exact_mod_cast hle1
    linarith
  · rintro ⟨r, P, m, hr1, _, hPsr⟩
    let j₀ : Fin r := ⟨0, hr1⟩
    have hemp_edges : partiteEdgeCount Γ (P j₀) = 0 := by
      simp [Γ, partiteEdgeCount_def, partiteTuples_def]
    have hd0 : partiteDensity Γ (P j₀) = 0 := by
      simp [partiteDensity_def, hemp_edges]
    have hge_β : β ≤ (partiteDensity Γ (P j₀) : ℝ) :=
      hPsr j₀ (P j₀) (fun _ ↦ Finset.Subset.refl _) fun i ↦
        mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num [α])
    rw [hd0, Rat.cast_zero] at hge_β
    norm_num [β] at hge_β

end Extraction

end UniformHypergraph

/-! ### Erdős–Simonovits $k$-partite box supersaturation -/

namespace Finset

section BoxSupersaturation

variable {V : Type*} [DecidableEq V]

/-- Complete $k$-partite boxes of side cardinalities `a : Fin k → ℕ` inside a tuple set
`S : Finset (Fin k → V)` over ambient classes `A : Fin k → Finset V`. -/
def completePartiteBoxes {k : ℕ} (A : Fin k → Finset V) (S : Finset (Fin k → V))
    (a : Fin k → ℕ) : Finset (∀ i : Fin k, Fin (a i) → V) :=
  (Fintype.piFinset fun i ↦ Fintype.piFinset fun _ : Fin (a i) ↦ A i).filter fun B ↦
    ∀ idx : (∀ i : Fin k, Fin (a i)), (fun i ↦ B i (idx i)) ∈ S

/-- Definitional unfolding of `completePartiteBoxes`. -/
theorem completePartiteBoxes_def {k : ℕ} (A : Fin k → Finset V) (S : Finset (Fin k → V))
    (a : Fin k → ℕ) :
    completePartiteBoxes A S a =
      (Fintype.piFinset fun i ↦ Fintype.piFinset fun _ : Fin (a i) ↦ A i).filter fun B ↦
        ∀ idx : (∀ i : Fin k, Fin (a i)), (fun i ↦ B i (idx i)) ∈ S := by rfl

private theorem pow_sum_ge_of_nonneg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) {m : ℕ} (hm : 1 ≤ m) :
    (#s : ℝ) * ((∑ x ∈ s, f x) / (#s : ℝ)) ^ m ≤ ∑ x ∈ s, f x ^ m := by
  have hs_pos : (0 : ℝ) < (#s : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  let w : ι → ℝ := fun _ ↦ (#s : ℝ)⁻¹
  have hw_sum : ∑ i ∈ s, w i = 1 := by
    simp [w, hs_pos.ne']
  have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hj := (convexOn_rpow hm_r).map_sum_le (t := s) (w := w) (p := f)
    (fun _ _ ↦ by positivity) hw_sum (fun x hx ↦ Set.mem_Ici.mpr (hf x hx))
  have hmean : ∑ x ∈ s, w x • f x = (∑ x ∈ s, f x) / (#s : ℝ) := by
    simp_rw [w, smul_eq_mul, inv_mul_eq_div, ← Finset.sum_div]
  have hrhs : ∑ x ∈ s, w x • (f x ^ (m : ℝ)) = (∑ x ∈ s, f x ^ m) / (#s : ℝ) := by
    simp_rw [Real.rpow_natCast, w, smul_eq_mul, inv_mul_eq_div, ← Finset.sum_div]
  rw [hmean, Real.rpow_natCast, hrhs] at hj
  exact (le_div_iff₀' hs_pos).mp hj

private theorem completePartiteBoxes_succ_counts {k : ℕ}
    (A : Fin (k + 1) → Finset V) (S : Finset (Fin (k + 1) → V))
    (hSA : S ⊆ Fintype.piFinset A) (a : Fin (k + 1) → ℕ) :
    let A' : Fin k → Finset V := fun i ↦ A i.succ
    let a' : Fin k → ℕ := fun i ↦ a i.succ
    let 𝓑' := Fintype.piFinset fun i : Fin k ↦ Fintype.piFinset fun _ : Fin (a i.succ) ↦ A i.succ
    let S_slice (v : V) : Finset (Fin k → V) :=
      (Fintype.piFinset A').filter fun y ↦ @Fin.cons k (fun _ ↦ V) v y ∈ S
    let U (B' : ∀ i : Fin k, Fin (a i.succ) → V) : Finset V :=
      (A 0).filter fun v ↦ ∀ idx' : (∀ i : Fin k, Fin (a i.succ)),
        @Fin.cons k (fun _ ↦ V) v (fun i ↦ B' i (idx' i)) ∈ S
    (#(completePartiteBoxes A S a) = ∑ B' ∈ 𝓑', #(U B') ^ (a 0)) ∧
      (∑ B' ∈ 𝓑', #(U B') = ∑ v ∈ A 0, #(completePartiteBoxes A' (S_slice v) a')) ∧
      (∑ v ∈ A 0, #(S_slice v) = #S) := by
  intro A' a' 𝓑' S_slice U
  refine ⟨?_, ?_, ?_⟩
  · have hbij : #(completePartiteBoxes A S a) =
        #(𝓑'.biUnion fun B' ↦
          (Fintype.piFinset fun _ : Fin (a 0) ↦ U B').image
            fun B₀ ↦ @Fin.cons k (fun i ↦ Fin (a i) → V) B₀ B') := by
      refine Finset.card_bij (fun B _ ↦ B) ?_ (fun _ _ _ _ h ↦ h) ?_
      · intro B hB
        rw [completePartiteBoxes_def, Finset.mem_filter, Fintype.mem_piFinset] at hB
        rcases hB with ⟨hBA, hBS⟩
        refine Finset.mem_biUnion.mpr ⟨Fin.tail B, ?_, ?_⟩
        · exact Fintype.mem_piFinset.mpr fun i ↦
            hBA i.succ
        · refine Finset.mem_image.mpr
            ⟨B 0, Fintype.mem_piFinset.mpr fun r ↦ ?_, Fin.cons_self_tail B⟩
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp (hBA 0) r, fun idx' ↦ ?_⟩
          have hidx := hBS (Fin.cons r idx')
          convert hidx using 1
          ext j
          exact Fin.cases rfl (fun _ ↦ rfl) j
      · intro B hB
        rcases Finset.mem_biUnion.mp hB with ⟨B', hB'mem, hBimg⟩
        rcases Finset.mem_image.mp hBimg with ⟨B₀, hB₀mem, rfl⟩
        refine ⟨@Fin.cons k (fun i ↦ Fin (a i) → V) B₀ B', ?_, rfl⟩
        rw [completePartiteBoxes_def, Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨?_, ?_⟩
        · intro j
          refine Fin.cases ?_ (fun i ↦ Fintype.mem_piFinset.mp hB'mem i) j
          exact Fintype.mem_piFinset.mpr fun r ↦
            (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hB₀mem r)).1
        · intro idx
          have hr :=
            (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hB₀mem (idx 0))).2 (Fin.tail idx)
          convert hr using 1
          ext j
          exact Fin.cases rfl (fun _ ↦ rfl) j
    have hdisj : ∀ x ∈ 𝓑', ∀ y ∈ 𝓑', x ≠ y →
        Disjoint
          ((Fintype.piFinset fun _ : Fin (a 0) ↦ U x).image
            fun B₀ ↦ @Fin.cons k (fun i ↦ Fin (a i) → V) B₀ x)
          ((Fintype.piFinset fun _ : Fin (a 0) ↦ U y).image
            fun B₀ ↦ @Fin.cons k (fun i ↦ Fin (a i) → V) B₀ y) := by
      intro x _ y _ hxy
      rw [Finset.disjoint_left]
      intro B hBx hBy
      rcases Finset.mem_image.mp hBx with ⟨B₀x, _, h1⟩
      rcases Finset.mem_image.mp hBy with ⟨B₀y, _, h2⟩
      apply hxy
      have htail := congrArg Fin.tail (h1.trans h2.symm)
      rwa [Fin.tail_cons, Fin.tail_cons] at htail
    rw [hbij, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun B' _ ↦ ?_
    rw [Finset.card_image_of_injective _ fun B₀₁ B₀₂ h ↦ by
      have h0 := congrFun h 0
      rwa [Fin.cons_zero, Fin.cons_zero] at h0]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · calc
      ∑ B' ∈ 𝓑', #(U B')
          = ∑ B' ∈ 𝓑', ∑ v ∈ A 0,
              if ∀ idx' : (∀ i : Fin k, Fin (a i.succ)),
                @Fin.cons k (fun _ ↦ V) v (fun i ↦ B' i (idx' i)) ∈ S then 1 else 0 := by
        refine Finset.sum_congr rfl fun B' _ ↦ ?_
        rw [Finset.card_filter]
      _ = ∑ v ∈ A 0, ∑ B' ∈ 𝓑',
            if ∀ idx' : (∀ i : Fin k, Fin (a i.succ)),
              @Fin.cons k (fun _ ↦ V) v (fun i ↦ B' i (idx' i)) ∈ S then 1 else 0 :=
        Finset.sum_comm
      _ = ∑ v ∈ A 0, #(completePartiteBoxes A' (S_slice v) a') := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [completePartiteBoxes_def, ← Finset.card_filter]
        apply congrArg Finset.card
        ext B'
        simp only [Finset.mem_filter, 𝓑', S_slice]
        refine and_congr_right fun hB' ↦ forall_congr' fun idx' ↦ ?_
        simp only [Fintype.mem_piFinset]
        exact ⟨fun hs ↦
          ⟨fun i ↦ Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hB' i) (idx' i), hs⟩,
          fun h ↦ h.2⟩
  · have hdisj : ∀ v₁ ∈ A 0, ∀ v₂ ∈ A 0, v₁ ≠ v₂ →
        Disjoint ((S_slice v₁).image fun y ↦ @Fin.cons k (fun _ ↦ V) v₁ y)
          ((S_slice v₂).image fun y ↦ @Fin.cons k (fun _ ↦ V) v₂ y) := by
      intro v₁ _ v₂ _ hne
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨y₁, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨y₂, _, heq⟩
      have h0 := congrFun heq 0
      rw [Fin.cons_zero, Fin.cons_zero] at h0
      exact hne h0.symm
    have hbi : (A 0).biUnion
        (fun v ↦ (S_slice v).image fun y ↦ @Fin.cons k (fun _ ↦ V) v y) = S := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_image, S_slice, Finset.mem_filter,
        Fintype.mem_piFinset]
      refine ⟨?_, fun hxS ↦ ⟨x 0, Fintype.mem_piFinset.mp (hSA hxS) 0, Fin.tail x,
        ⟨fun i ↦ Fintype.mem_piFinset.mp (hSA hxS) i.succ, by rwa [Fin.cons_self_tail]⟩,
        Fin.cons_self_tail x⟩⟩
      rintro ⟨v, _, y, ⟨_, hcons⟩, rfl⟩
      exact hcons
    rw [← hbi, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact (Finset.card_image_of_injective _ fun y₁ y₂ h ↦ by
      have ht := congrArg Fin.tail h
      rwa [Fin.tail_cons, Fin.tail_cons] at ht).symm

/-- **Erdős–Simonovits $k$-partite box supersaturation**: if `S ⊆ Fintype.piFinset A`,
`0 ≤ c`, `c * ∏ i, #(A i) ≤ #S`, and `∀ i, 1 ≤ a i`, then
`c ^ (∏ i, a i) * ∏ i, #(A i) ^ (a i) ≤ #(completePartiteBoxes A S a)`. -/
theorem card_completePartiteBoxes_ge {k : ℕ} :
    ∀ (A : Fin k → Finset V) (S : Finset (Fin k → V)),
      S ⊆ Fintype.piFinset A →
      ∀ {c : ℝ}, 0 ≤ c →
      c * ((∏ i : Fin k, #(A i) : ℕ) : ℝ) ≤ (#S : ℝ) →
      ∀ {a : Fin k → ℕ}, (∀ i, 1 ≤ a i) →
      c ^ (∏ i : Fin k, a i) * (∏ i : Fin k, (#(A i) : ℝ) ^ (a i)) ≤
        (#(completePartiteBoxes A S a) : ℝ) := by
  induction k with
  | zero =>
    intro A S hSA c _ hcS a _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_one, mul_one, Nat.cast_one] at hcS ⊢
    rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀S⟩
    · simp only [Finset.card_empty, Nat.cast_zero] at hcS ⊢
      linarith
    · have hS_card : #S = 1 :=
        Finset.card_eq_one.mpr ⟨x₀, Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hx₀S, fun y _ ↦ Subsingleton.elim y x₀⟩⟩
      have hbox_card : #(completePartiteBoxes A S a) = 1 := by
        let B₀ : ∀ i : Fin 0, Fin (a i) → V := fun i ↦ Fin.elim0 i
        refine Finset.card_eq_one.mpr ⟨B₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
        · rw [completePartiteBoxes_def, Finset.mem_filter]
          refine ⟨Fintype.mem_piFinset.mpr fun i ↦ Fin.elim0 i, fun idx ↦ ?_⟩
          have heq : (fun i : Fin 0 ↦ B₀ i (idx i)) = x₀ := Subsingleton.elim _ _
          rwa [heq]
        · exact fun B _ ↦ Subsingleton.elim B B₀
      rw [hS_card, Nat.cast_one] at hcS
      rw [hbox_card, Nat.cast_one]
      exact hcS
  | succ k ih =>
    intro A S hSA c hc0 hcS a ha
    by_cases hprod0 : ∏ i : Fin (k + 1), #(A i) = 0
    · rcases Finset.prod_eq_zero_iff.mp hprod0 with ⟨i₀, _, hi₀⟩
      have hpow0 : (#(A i₀) : ℝ) ^ (a i₀) = 0 := by
        rw [hi₀, Nat.cast_zero, zero_pow (Nat.ne_of_gt (ha i₀))]
      have hprod_r0 : ∏ i : Fin (k + 1), (#(A i) : ℝ) ^ (a i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) hpow0
      rw [hprod_r0, mul_zero]
      positivity
    have hA_ne : ∀ i : Fin (k + 1), (A i).Nonempty := fun i ↦
      Finset.card_pos.mp (Nat.pos_of_ne_zero fun hz ↦
        hprod0 (Finset.prod_eq_zero (Finset.mem_univ i) hz))
    obtain ⟨hbox_sum, hsum_U, hsum_slice⟩ := completePartiteBoxes_succ_counts A S hSA a
    let A' : Fin k → Finset V := fun i ↦ A i.succ
    let a' : Fin k → ℕ := fun i ↦ a i.succ
    let 𝓑' := Fintype.piFinset fun i : Fin k ↦ Fintype.piFinset fun _ : Fin (a i.succ) ↦ A i.succ
    let S_slice (v : V) : Finset (Fin k → V) :=
      (Fintype.piFinset A').filter fun y ↦ @Fin.cons k (fun _ ↦ V) v y ∈ S
    let U (B' : ∀ i : Fin k, Fin (a i.succ) → V) : Finset V :=
      (A 0).filter fun v ↦ ∀ idx' : (∀ i : Fin k, Fin (a i.succ)),
        @Fin.cons k (fun _ ↦ V) v (fun i ↦ B' i (idx' i)) ∈ S
    let D' : ℝ := ((∏ i : Fin k, #(A' i) : ℕ) : ℝ)
    have hD'_pos : 0 < D' :=
      Nat.cast_pos.mpr (Finset.prod_pos fun i _ ↦ Finset.card_pos.mpr (hA_ne i.succ))
    let P' : ℝ := ∏ i : Fin k, (#(A' i) : ℝ) ^ (a' i)
    have h𝓑'_card : (#𝓑' : ℝ) = P' := by
      dsimp only [𝓑', P', A', a']
      rw [Fintype.card_piFinset, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Nat.cast_pow]
    have hP'_pos : 0 < P' :=
      Finset.prod_pos fun i _ ↦ pow_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr (hA_ne i.succ))) _
    have h𝓑'_ne : 𝓑'.Nonempty := by
      rw [← Finset.card_pos]
      have hc : (0 : ℝ) < (#𝓑' : ℝ) := h𝓑'_card ▸ hP'_pos
      exact Nat.cast_pos.mp hc
    let M' : ℕ := ∏ i : Fin k, a' i
    have hM'_pos : 1 ≤ M' := Nat.succ_le_of_lt (Finset.prod_pos fun (i : Fin k) _ ↦ ha i.succ)
    have hv_bound : ∀ v ∈ A 0,
        ((#(S_slice v) : ℝ) / D') ^ M' * P' ≤
          (#(completePartiteBoxes A' (S_slice v) a') : ℝ) := by
      intro v _
      exact ih A' (S_slice v) (Finset.filter_subset _ _)
        (by positivity) (div_mul_cancel₀ _ hD'_pos.ne').le (fun i ↦ ha i.succ)
    have hA0_pos : (0 : ℝ) < (#(A 0) : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hA_ne 0))
    have hmean_c : c ≤ (∑ v ∈ A 0, (#(S_slice v) : ℝ) / D') / (#(A 0) : ℝ) := by
      rw [← Finset.sum_div, div_div, le_div_iff₀ (mul_pos hD'_pos hA0_pos)]
      have hprod_split : ((∏ i : Fin (k + 1), #(A i) : ℕ) : ℝ) = (#(A 0) : ℝ) * D' := by
        dsimp only [D', A']
        rw [Fin.prod_univ_succ, Nat.cast_mul]
      have hsum_r : (∑ v ∈ A 0, (#(S_slice v) : ℝ)) = (#S : ℝ) := by exact_mod_cast hsum_slice
      rw [hprod_split] at hcS
      rw [hsum_r]
      nlinarith
    have hj_v := pow_sum_ge_of_nonneg (A 0) (hA_ne 0)
      (fun v ↦ (#(S_slice v) : ℝ) / D') (fun _ _ ↦ by positivity) hM'_pos
    have hsum_U_ge : c ^ M' * (#(A 0) : ℝ) * P' ≤ ∑ B' ∈ 𝓑', (#(U B') : ℝ) := by
      have hcast_U : (∑ B' ∈ 𝓑', (#(U B') : ℝ)) =
          ∑ v ∈ A 0, (#(completePartiteBoxes A' (S_slice v) a') : ℝ) := by
        exact_mod_cast hsum_U
      rw [hcast_U]
      calc
        c ^ M' * (#(A 0) : ℝ) * P'
            ≤ ((∑ v ∈ A 0, (#(S_slice v) : ℝ) / D') / (#(A 0) : ℝ)) ^ M' *
                (#(A 0) : ℝ) * P' := by
          have hp := pow_le_pow_left₀ hc0 hmean_c M'
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hA0_pos.le) hP'_pos.le
        _ = ((#(A 0) : ℝ) * ((∑ v ∈ A 0, (#(S_slice v) : ℝ) / D') / (#(A 0) : ℝ)) ^ M') * P' := by
          ring
        _ ≤ (∑ v ∈ A 0, ((#(S_slice v) : ℝ) / D') ^ M') * P' :=
          mul_le_mul_of_nonneg_right hj_v hP'_pos.le
        _ = ∑ v ∈ A 0, ((#(S_slice v) : ℝ) / D') ^ M' * P' := Finset.sum_mul _ _ _
        _ ≤ ∑ v ∈ A 0, (#(completePartiteBoxes A' (S_slice v) a') : ℝ) :=
          Finset.sum_le_sum hv_bound
    have hj_B := pow_sum_ge_of_nonneg 𝓑' h𝓑'_ne (fun B' ↦ (#(U B') : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (ha 0)
    have hdiv_B : c ^ M' * (#(A 0) : ℝ) ≤ (∑ B' ∈ 𝓑', (#(U B') : ℝ)) / (#𝓑' : ℝ) := by
      rw [h𝓑'_card, le_div_iff₀ hP'_pos]
      exact hsum_U_ge
    have hcast_box : (#(completePartiteBoxes A S a) : ℝ) = ∑ B' ∈ 𝓑', (#(U B') : ℝ) ^ (a 0) := by
      exact_mod_cast hbox_sum
    rw [hcast_box]
    calc
      c ^ (∏ i : Fin (k + 1), a i) * (∏ i : Fin (k + 1), (#(A i) : ℝ) ^ (a i))
          = P' * (c ^ M' * (#(A 0) : ℝ)) ^ (a 0) := by
        dsimp only [P', M', A', a']
        rw [Fin.prod_univ_succ a, Fin.prod_univ_succ (fun i ↦ (#(A i) : ℝ) ^ (a i)),
          mul_pow, ← pow_mul, mul_comm M' (a 0)]
        ring
      _ = (#𝓑' : ℝ) * (c ^ M' * (#(A 0) : ℝ)) ^ (a 0) := by rw [h𝓑'_card]
      _ ≤ (#𝓑' : ℝ) * ((∑ B' ∈ 𝓑', (#(U B') : ℝ)) / (#𝓑' : ℝ)) ^ (a 0) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv_B (a 0)) (by positivity)
      _ ≤ ∑ B' ∈ 𝓑', (#(U B') : ℝ) ^ (a 0) := hj_B

end BoxSupersaturation

end Finset

end PaperLib

end
