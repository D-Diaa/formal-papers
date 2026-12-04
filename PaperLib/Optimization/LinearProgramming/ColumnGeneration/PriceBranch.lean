module

public import Mathlib.Data.Fintype.Card
public import PaperLib.Optimization.LinearProgramming.ColumnGeneration.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Column Generation: Pricing Filter Pool and Price-and-Branch Integrality

Pricing-filter pool design, finite-column termination cardinality bounds, `{0, 1}` price-and-branch
(P&B) integer master and restricted master formulations, and exclusive per-block column selection:

1. **Pricing filter pool, fallback global optimality, and finite-column termination**: congested
   linking constraints (`PaperLib.Optimization.cgCongestedConstraint`,
   `PaperLib.Optimization.cgCongestedFinset`), filtered block pool
   (`PaperLib.Optimization.cgFilteredPool`, `PaperLib.Optimization.cgFilteredPoolFinset`),
   fresh-column and strict dual-change guarantees on filtered pools, fallback full-pass global
   optimality (`PaperLib.Optimization.isCGPrimalOptimal_of_filtered_fallback`,
   `PaperLib.Optimization.isCGDualOptimal_of_filtered_fallback`), and strict active-column
   cardinality increase bounded by `Fintype.card (Σ p : P, V p)`
   (`PaperLib.Optimization.cgActiveCard`, `PaperLib.Optimization.cgActiveCard_le_card`,
   `PaperLib.Optimization.cgActiveCard_lt_cgAdjoinCol_of_reducedCost_neg`).
2. **Price-and-Branch (`P&B`) integrality, unique selection, and optimality sandwich**: `{0, 1}`
   integrality (`PaperLib.Optimization.IsCGIntegral`), full integer Master LP and restricted P&B
   feasibility and optimality (`PaperLib.Optimization.IsCGIntegerFeasible`,
   `PaperLib.Optimization.IsCGIntegerOptimal`, `PaperLib.Optimization.IsCGPBFeasible`,
   `PaperLib.Optimization.IsCGPBOptimal`), guaranteed dummy P&B feasibility
   (`PaperLib.Optimization.isCGPBFeasible_dummy`,
   `PaperLib.Optimization.exists_isCGPBFeasible_of_nonneg`), exclusive per-block
   dummy-or-unique-column `{0, 1}` selection
   (`PaperLib.Optimization.IsCGIntegerFeasible.dummy_or_unique_col`), relaxation lower-bound
   sandwich (`PaperLib.Optimization.lb_le_cgPrimalObj_of_isCGIntegerFeasible`,
   `PaperLib.Optimization.cgPrimalObj_le_of_isCGIntegerOptimal_of_isCGPBFeasible`), and zero-gap
   global integer optimality (`PaperLib.Optimization.isCGIntegerOptimal_of_isCGPBFeasible_le_lb`).

## Main definitions

- `PaperLib.Optimization.cgCongestedConstraint`, `PaperLib.Optimization.cgCongestedFinset`,
  `PaperLib.Optimization.cgFilteredPool`, `PaperLib.Optimization.cgFilteredPoolFinset`,
  `PaperLib.Optimization.cgActiveCard`.
- `PaperLib.Optimization.IsCGIntegral`, `PaperLib.Optimization.IsCGIntegerFeasible`,
  `PaperLib.Optimization.IsCGIntegerOptimal`, `PaperLib.Optimization.IsCGPBFeasible`,
  `PaperLib.Optimization.IsCGPBOptimal`.

## Main results

- `PaperLib.Optimization.notMem_of_cgFilteredPool_of_reducedCost_neg`,
  `PaperLib.Optimization.dual_ne_of_cgFilteredPool_of_reducedCost_neg`,
  `PaperLib.Optimization.isCGPrimalOptimal_of_filtered_fallback`,
  `PaperLib.Optimization.isCGDualOptimal_of_filtered_fallback`.
- `PaperLib.Optimization.cgActiveCard_le_card`,
  `PaperLib.Optimization.cgActiveCard_cgAdjoinCol_eq_add_one`,
  `PaperLib.Optimization.cgActiveCard_lt_cgAdjoinCol_of_reducedCost_neg`.
- `PaperLib.Optimization.isCGIntegral_dummy`,
  `PaperLib.Optimization.isCGIntegerFeasible_dummy`, `PaperLib.Optimization.isCGPBFeasible_dummy`,
  `PaperLib.Optimization.exists_isCGPBFeasible_of_nonneg`,
  `PaperLib.Optimization.IsCGIntegerFeasible.dummy_or_unique_col`,
  `PaperLib.Optimization.lb_le_cgPrimalObj_of_isCGIntegerFeasible`,
  `PaperLib.Optimization.cgPrimalObj_le_of_isCGIntegerOptimal_of_isCGPBFeasible`,
  `PaperLib.Optimization.isCGIntegerOptimal_of_isCGPBFeasible_le_lb`.

## References

- Cynthia Barnhart, Ellis L. Johnson, George L. Nemhauser, Martin W. P. Savelsbergh, and
  Pamela H. Vance, *Branch-and-Price: Column Generation for Solving Huge Integer Programs*,
  Operations Research 46(3), 1998, 316–329. https://doi.org/10.1287/opre.46.3.316
- Marco E. Lübbecke and Jacques Desrosiers, *Selected Topics in Column Generation*,
  Operations Research 53(6), 2005, 1007–1023. https://doi.org/10.1287/opre.1050.0234
- Guy Desaulniers, Jacques Desrosiers, and Marius M. Solomon (eds.), *Column Generation*,
  Springer, 2005. https://doi.org/10.1007/b135457
-/

public section

open scoped Matrix

namespace PaperLib.Optimization

/-! ### 1. Pricing Filter Pool, Fallback Optimality, and Finite-Column Termination -/

section PricingFilterDefs
variable {I P K : Type*} {V : P → Type*}

/-- Predicate identifying congested linking constraints `i` whose dual multiplier is strictly
negative (`w i < 0`). -/
def cgCongestedConstraint [Zero K] [LT K] (w : I → K) (i : I) : Prop :=
  w i < 0

theorem cgCongestedConstraint_def [Zero K] [LT K] (w : I → K) (i : I) :
    cgCongestedConstraint w i = (w i < 0) := by rfl

@[simp, grind =]
theorem cgCongestedConstraint_iff [Zero K] [LT K] {w : I → K} {i : I} :
    cgCongestedConstraint w i ↔ w i < 0 := .rfl

/-- Finite set of congested linking constraints `{i : I | w i < 0}`. -/
noncomputable def cgCongestedFinset [Fintype I] [Zero K] [LinearOrder K] (w : I → K) : Finset I :=
  Finset.univ.filter fun i ↦ w i < 0

theorem cgCongestedFinset_def [Fintype I] [Zero K] [LinearOrder K] (w : I → K) :
    cgCongestedFinset w = Finset.univ.filter (fun i ↦ w i < 0) := by rfl

@[simp, grind =]
theorem mem_cgCongestedFinset_iff [Fintype I] [Zero K] [LinearOrder K] {w : I → K} {i : I} :
    i ∈ cgCongestedFinset w ↔ w i < 0 := by
  simp [cgCongestedFinset_def]

/-- Pricing filter block pool `Π(S, w)`: blocks `p` possessing at least one active column `v` in
`S p` that positively utilizes (`0 < Y p v i`) some congested linking constraint (`w i < 0`). -/
def cgFilteredPool [Zero K] [LT K] (Y : ∀ p : P, V p → I → K) (S : ∀ p : P, V p → Prop)
    (w : I → K) (p : P) : Prop :=
  ∃ v : V p, S p v ∧ ∃ i : I, w i < 0 ∧ 0 < Y p v i

theorem cgFilteredPool_def [Zero K] [LT K] (Y : ∀ p : P, V p → I → K) (S : ∀ p : P, V p → Prop)
    (w : I → K) (p : P) :
    cgFilteredPool Y S w p = (∃ v : V p, S p v ∧ ∃ i : I, w i < 0 ∧ 0 < Y p v i) := by rfl

theorem cgFilteredPool_iff [Zero K] [LT K] {Y : ∀ p : P, V p → I → K} {S : ∀ p : P, V p → Prop}
    {w : I → K} {p : P} :
    cgFilteredPool Y S w p ↔ ∃ v : V p, S p v ∧ ∃ i : I, w i < 0 ∧ 0 < Y p v i := .rfl

/-- Enlarging the active column set `S` enlarges the pricing filter pool `cgFilteredPool`. -/
theorem cgFilteredPool_mono [Zero K] [LT K] {Y : ∀ p : P, V p → I → K}
    {S S' : ∀ p : P, V p → Prop} {w : I → K} (hS : ∀ p v, S p v → S' p v) {p : P}
    (hp : cgFilteredPool Y S w p) : cgFilteredPool Y S' w p := by
  obtain ⟨v, hv, i, hw, hY⟩ := hp
  exact ⟨v, hS p v hv, i, hw, hY⟩

/-- When no linking constraint has strictly negative dual multiplier (`∀ i, 0 ≤ w i`), the pricing
filter pool `cgFilteredPool Y S w` is empty. -/
theorem not_cgFilteredPool_of_nonneg [Zero K] [Preorder K] {Y : ∀ p : P, V p → I → K}
    {S : ∀ p : P, V p → Prop} {w : I → K} (hw : ∀ i, 0 ≤ w i) (p : P) :
    ¬ cgFilteredPool Y S w p := by
  rintro ⟨_, _, i, hwi, _⟩
  exact not_lt_of_ge (hw i) hwi

/-- Finite set of filtered blocks `{p : P | cgFilteredPool Y S w p}`. -/
noncomputable def cgFilteredPoolFinset [Fintype P] [Zero K] [LT K] (Y : ∀ p : P, V p → I → K)
    (S : ∀ p : P, V p → Prop) (w : I → K) : Finset P :=
  let _ := Classical.propDecidable
  Finset.univ.filter (cgFilteredPool Y S w)

theorem cgFilteredPoolFinset_def [Fintype P] [Zero K] [LT K] (Y : ∀ p : P, V p → I → K)
    (S : ∀ p : P, V p → Prop) (w : I → K) :
    cgFilteredPoolFinset Y S w =
      @Finset.filter P (cgFilteredPool Y S w) (fun _ ↦ Classical.propDecidable _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_cgFilteredPoolFinset_iff [Fintype P] [Zero K] [LT K] {Y : ∀ p : P, V p → I → K}
    {S : ∀ p : P, V p → Prop} {w : I → K} {p : P} :
    p ∈ cgFilteredPoolFinset Y S w ↔ cgFilteredPool Y S w p := by
  classical
  simp [cgFilteredPoolFinset_def]

end PricingFilterDefs

section PricingFilterSafetyAndFallback
variable {I P K : Type*} {V : P → Type*} [Fintype I]

/-- Any column `(p₀, v₀)` generated from the filtered block pool `cgFilteredPool Y S w` with
strictly negative reduced cost under an `RMP(S)`-dual feasible `(w, α)` belongs to a block
positively utilizing a congested linking constraint, is strictly outside `S`, and makes `(w, α)`
dual infeasible upon adjoining `(p₀, v₀)`. -/
theorem notMem_of_cgFilteredPool_of_reducedCost_neg [Ring K] [PartialOrder K]
    {ρ : P → K} {Y : ∀ p : P, V p → I → K} {c : ∀ p : P, V p → K}
    {S : ∀ p : P, V p → Prop} {w : I → K} {α : P → K} {p₀ : P} {v₀ : V p₀}
    (hpool : cgFilteredPool Y S w p₀)
    (hD : IsCGRMPDualFeasible ρ Y c S w α)
    (hneg : cgReducedCost Y c w α p₀ v₀ < 0) :
    (∃ i : I, cgCongestedConstraint w i) ∧
      ¬ S p₀ v₀ ∧ ¬ IsCGRMPDualFeasible ρ Y c (cgAdjoinCol S p₀ v₀) w α := by
  obtain ⟨_, _, i, hwi, _⟩ := hpool
  exact ⟨⟨i, hwi⟩, notMem_of_isCGRMPDualFeasible_of_reducedCost_neg hD hneg,
    not_isCGRMPDualFeasible_cgAdjoinCol_of_reducedCost_neg hneg⟩

/-- When block `p₀` lies in `cgFilteredPool Y S w` and `(p₀, v₀)` has strictly negative reduced
cost under `(w, α)`, `S p₀` is nonempty on a congested linking constraint and every dual-feasible
pair `(w', α')` of the enlarged restricted master problem differs from `(w, α)`. -/
theorem dual_ne_of_cgFilteredPool_of_reducedCost_neg [Ring K] [PartialOrder K]
    {ρ : P → K} {Y : ∀ p : P, V p → I → K} {c : ∀ p : P, V p → K}
    {S : ∀ p : P, V p → Prop} {w w' : I → K} {α α' : P → K} {p₀ : P} {v₀ : V p₀}
    (hpool : cgFilteredPool Y S w p₀)
    (hneg : cgReducedCost Y c w α p₀ v₀ < 0)
    (hD' : IsCGRMPDualFeasible ρ Y c (cgAdjoinCol S p₀ v₀) w' α') :
    (∃ v : V p₀, S p₀ v) ∧ (w', α') ≠ (w, α) := by
  obtain ⟨v, hv, _, _, _⟩ := hpool
  exact ⟨⟨v, hv⟩, dual_ne_of_isCGRMPDualFeasible_cgAdjoinCol hneg hD'⟩

/-- **Fallback full-pool primal optimality**: when a filtered column-generation loop verifies via a
fallback full-pool pass (`Π = P`) that no candidate column across any block has negative reduced
cost under an `RMP(S)` primal–dual optimal pair, `(μ, l)` is globally optimal for the full Master
LP (`MP`). -/
theorem isCGPrimalOptimal_of_filtered_fallback [Fintype P] [∀ p, Fintype (V p)]
    [CommRing K] [PartialOrder K] [IsOrderedRing K]
    {κ : I → K} {ρ : P → K} {Y : ∀ p : P, V p → I → K} {c : ∀ p : P, V p → K}
    {S : ∀ p : P, V p → Prop} {μ : P → K} {l : ∀ p : P, V p → K} {w : I → K} {α : P → K}
    (hP : IsCGRMPFeasible κ Y S μ l) (hD : IsCGRMPDualFeasible ρ Y c S w α)
    (hEq : cgPrimalObj ρ c μ l = cgDualObj κ w α)
    (hfallback : ∀ p : P, ∀ v : V p, 0 ≤ cgReducedCost Y c w α p v) :
    IsCGPrimalOptimal κ ρ Y c μ l :=
  isCGPrimalOptimal_of_rmp_eq_dual_and_reducedCost_nonneg hP hD hEq hfallback

/-- **Fallback full-pool dual optimality**: when a fallback full-pool pass (`Π = P`) confirms
nonnegative reduced costs for all candidate columns at an `RMP(S)` primal–dual optimal pair,
`(w, α)` is globally dual optimal for the full Master LP (`MP`). -/
theorem isCGDualOptimal_of_filtered_fallback [Fintype P] [∀ p, Fintype (V p)]
    [CommRing K] [PartialOrder K] [IsOrderedRing K]
    {κ : I → K} {ρ : P → K} {Y : ∀ p : P, V p → I → K} {c : ∀ p : P, V p → K}
    {S : ∀ p : P, V p → Prop} {μ : P → K} {l : ∀ p : P, V p → K} {w : I → K} {α : P → K}
    (hP : IsCGRMPFeasible κ Y S μ l) (hD : IsCGRMPDualFeasible ρ Y c S w α)
    (hEq : cgPrimalObj ρ c μ l = cgDualObj κ w α)
    (hfallback : ∀ p : P, ∀ v : V p, 0 ≤ cgReducedCost Y c w α p v) :
    IsCGDualOptimal κ ρ Y c w α :=
  isCGDualOptimal_of_rmp_eq_dual_and_reducedCost_nonneg hP hD hEq hfallback

end PricingFilterSafetyAndFallback

section ActiveColumnCardinality
variable {I P K : Type*} {V : P → Type*} [Fintype P] [∀ p, Fintype (V p)]

/-- Number of active columns in `S` across the total candidate column space `Σ p : P, V p`. -/
noncomputable def cgActiveCard (S : ∀ p : P, V p → Prop) : ℕ :=
  let _ := Classical.propDecidable
  (Finset.univ.filter fun pv : Σ p : P, V p ↦ S pv.1 pv.2).card

theorem cgActiveCard_def (S : ∀ p : P, V p → Prop) :
    cgActiveCard S =
      (@Finset.filter (Σ p : P, V p) (fun pv ↦ S pv.1 pv.2)
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card := by rfl

/-- The active-column count `cgActiveCard S` never exceeds `Fintype.card (Σ p : P, V p)`. -/
theorem cgActiveCard_le_card (S : ∀ p : P, V p → Prop) :
    cgActiveCard S ≤ Fintype.card (Σ p : P, V p) := by
  classical
  rw [cgActiveCard_def]
  exact Finset.card_filter_le _ _

/-- The empty column subset has active-column cardinality `0`. -/
@[simp, grind =]
theorem cgActiveCard_empty : cgActiveCard (V := V) (fun _ _ ↦ False) = 0 := by
  classical
  simp [cgActiveCard_def]

/-- Enlarging `S` monotonically increases `cgActiveCard`. -/
theorem cgActiveCard_mono {S S' : ∀ p : P, V p → Prop} (h : ∀ p v, S p v → S' p v) :
    cgActiveCard S ≤ cgActiveCard S' := by
  classical
  rw [cgActiveCard_def, cgActiveCard_def]
  exact Finset.card_le_card fun pv hpv ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpv ⊢
    exact h pv.1 pv.2 hpv

/-- Adjoining a genuinely fresh column `(p₀, v₀)` (`¬ S p₀ v₀`) increments `cgActiveCard` by
exactly `1`. -/
theorem cgActiveCard_cgAdjoinCol_eq_add_one {S : ∀ p : P, V p → Prop} {p₀ : P} {v₀ : V p₀}
    (hnot : ¬ S p₀ v₀) :
    cgActiveCard (cgAdjoinCol S p₀ v₀) = cgActiveCard S + 1 := by
  classical
  rw [cgActiveCard_def, cgActiveCard_def]
  have hfilter :
      (Finset.univ.filter fun pv : Σ p : P, V p ↦ cgAdjoinCol S p₀ v₀ pv.1 pv.2) =
        insert ⟨p₀, v₀⟩ (Finset.univ.filter fun pv : Σ p : P, V p ↦ S pv.1 pv.2) := by
    ext ⟨p, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cgAdjoinCol_iff, Finset.mem_insert,
      Sigma.mk.injEq]
    refine ⟨?_, ?_⟩
    · rintro (hS | ⟨rfl, rfl⟩)
      · exact Or.inr hS
      · exact Or.inl ⟨rfl, HEq.rfl⟩
    · rintro (⟨rfl, hv⟩ | hS)
      · cases eq_of_heq hv
        exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl hS
  have hmem :
      (⟨p₀, v₀⟩ : Σ p : P, V p) ∉ Finset.univ.filter (fun pv : Σ p : P, V p ↦ S pv.1 pv.2) := by
    simp [hnot]
  rw [hfilter, Finset.card_insert_of_notMem hmem]

/-- **Finite-column termination step**: whenever `(w, α)` is `RMP(S)`-dual feasible and `(p₀, v₀)`
has strictly negative reduced cost, adjoining `(p₀, v₀)` strictly increases `cgActiveCard` while
staying bounded above by `Fintype.card (Σ p : P, V p)`. -/
theorem cgActiveCard_lt_cgAdjoinCol_of_reducedCost_neg [Fintype I] [Ring K] [PartialOrder K]
    {ρ : P → K} {Y : ∀ p : P, V p → I → K} {c : ∀ p : P, V p → K}
    {S : ∀ p : P, V p → Prop} {w : I → K} {α : P → K} {p₀ : P} {v₀ : V p₀}
    (hD : IsCGRMPDualFeasible ρ Y c S w α)
    (hneg : cgReducedCost Y c w α p₀ v₀ < 0) :
    cgActiveCard S < cgActiveCard (cgAdjoinCol S p₀ v₀) ∧
      cgActiveCard (cgAdjoinCol S p₀ v₀) ≤ Fintype.card (Σ p : P, V p) := by
  have hnot : ¬ S p₀ v₀ := notMem_of_isCGRMPDualFeasible_of_reducedCost_neg hD hneg
  refine ⟨?_, cgActiveCard_le_card _⟩
  rw [cgActiveCard_cgAdjoinCol_eq_add_one hnot]
  exact Nat.lt_succ_self _

end ActiveColumnCardinality

/-! ### 2. Price-and-Branch (`P&B`) Integrality, Unique Selection, and Zero-Gap Sandwich -/

section IntegralityDefs
variable {I P K : Type*} {V : P → Type*}

/-- Binary `{0, 1}` integrality of a master allocation `(μ, l)`: every dummy variable `μ p` and
every column weight `l p v` belongs to `{0, 1}`. -/
def IsCGIntegral [Zero K] [One K] (μ : P → K) (l : ∀ p : P, V p → K) : Prop :=
  (∀ p, μ p = 0 ∨ μ p = 1) ∧ ∀ p v, l p v = 0 ∨ l p v = 1

theorem isCGIntegral_def [Zero K] [One K] (μ : P → K) (l : ∀ p : P, V p → K) :
    IsCGIntegral μ l = ((∀ p, μ p = 0 ∨ μ p = 1) ∧ ∀ p v, l p v = 0 ∨ l p v = 1) := by rfl

theorem isCGIntegral_iff [Zero K] [One K] {μ : P → K} {l : ∀ p : P, V p → K} :
    IsCGIntegral μ l ↔ (∀ p, μ p = 0 ∨ μ p = 1) ∧ ∀ p v, l p v = 0 ∨ l p v = 1 := .rfl

/-- Every dummy variable `μ p` of an integral allocation equals `0` or `1`. -/
theorem IsCGIntegral.mu_eq_zero_or_one [Zero K] [One K] {μ : P → K} {l : ∀ p : P, V p → K}
    (h : IsCGIntegral μ l) (p : P) : μ p = 0 ∨ μ p = 1 := h.1 p

/-- Every column weight `l p v` of an integral allocation equals `0` or `1`. -/
theorem IsCGIntegral.col_eq_zero_or_one [Zero K] [One K] {μ : P → K} {l : ∀ p : P, V p → K}
    (h : IsCGIntegral μ l) (p : P) (v : V p) : l p v = 0 ∨ l p v = 1 := h.2 p v

/-- The pure dummy allocation `(μ ≡ 1, l ≡ 0)` is `{0, 1}`-integral. -/
theorem isCGIntegral_dummy [Zero K] [One K] :
    IsCGIntegral (P := P) (V := V) (fun _ ↦ (1 : K)) (fun _ _ ↦ (0 : K)) :=
  ⟨fun _ ↦ Or.inr rfl, fun _ _ ↦ Or.inl rfl⟩

variable [Fintype P] [∀ p, Fintype (V p)] [Semiring K] [PartialOrder K]

/-- Integer feasibility for the full Master IP: `(μ, l)` is Master-LP feasible and `{0, 1}`
integral. -/
def IsCGIntegerFeasible (κ : I → K) (Y : ∀ p : P, V p → I → K) (μ : P → K)
    (l : ∀ p : P, V p → K) : Prop :=
  IsCGPrimalFeasible κ Y μ l ∧ IsCGIntegral μ l

theorem isCGIntegerFeasible_def (κ : I → K) (Y : ∀ p : P, V p → I → K) (μ : P → K)
    (l : ∀ p : P, V p → K) :
    IsCGIntegerFeasible κ Y μ l = (IsCGPrimalFeasible κ Y μ l ∧ IsCGIntegral μ l) := by rfl

/-- Global integer optimality for the full Master IP (`MP-IP`). -/
def IsCGIntegerOptimal (κ : I → K) (ρ : P → K) (Y : ∀ p : P, V p → I → K)
    (c : ∀ p : P, V p → K) (μ : P → K) (l : ∀ p : P, V p → K) : Prop :=
  IsCGIntegerFeasible κ Y μ l ∧
    ∀ μ' l', IsCGIntegerFeasible κ Y μ' l' → cgPrimalObj ρ c μ l ≤ cgPrimalObj ρ c μ' l'

theorem isCGIntegerOptimal_def (κ : I → K) (ρ : P → K) (Y : ∀ p : P, V p → I → K)
    (c : ∀ p : P, V p → K) (μ : P → K) (l : ∀ p : P, V p → K) :
    IsCGIntegerOptimal κ ρ Y c μ l =
      (IsCGIntegerFeasible κ Y μ l ∧
        ∀ μ' l', IsCGIntegerFeasible κ Y μ' l' → cgPrimalObj ρ c μ l ≤ cgPrimalObj ρ c μ' l') := by
  rfl

/-- Price-and-Branch (`P&B`) feasibility on restricted column pool `S`: `(μ, l)` is
`RMP(S)`-feasible and `{0, 1}`-integral. -/
def IsCGPBFeasible (κ : I → K) (Y : ∀ p : P, V p → I → K) (S : ∀ p : P, V p → Prop)
    (μ : P → K) (l : ∀ p : P, V p → K) : Prop :=
  IsCGRMPFeasible κ Y S μ l ∧ IsCGIntegral μ l

theorem isCGPBFeasible_def (κ : I → K) (Y : ∀ p : P, V p → I → K) (S : ∀ p : P, V p → Prop)
    (μ : P → K) (l : ∀ p : P, V p → K) :
    IsCGPBFeasible κ Y S μ l = (IsCGRMPFeasible κ Y S μ l ∧ IsCGIntegral μ l) := by rfl

/-- Price-and-Branch (`P&B`) integer optimality over the restricted column pool `S`. -/
def IsCGPBOptimal (κ : I → K) (ρ : P → K) (Y : ∀ p : P, V p → I → K)
    (c : ∀ p : P, V p → K) (S : ∀ p : P, V p → Prop) (μ : P → K) (l : ∀ p : P, V p → K) : Prop :=
  IsCGPBFeasible κ Y S μ l ∧
    ∀ μ' l', IsCGPBFeasible κ Y S μ' l' → cgPrimalObj ρ c μ l ≤ cgPrimalObj ρ c μ' l'

theorem isCGPBOptimal_def (κ : I → K) (ρ : P → K) (Y : ∀ p : P, V p → I → K)
    (c : ∀ p : P, V p → K) (S : ∀ p : P, V p → Prop) (μ : P → K) (l : ∀ p : P, V p → K) :
    IsCGPBOptimal κ ρ Y c S μ l =
      (IsCGPBFeasible κ Y S μ l ∧
        ∀ μ' l', IsCGPBFeasible κ Y S μ' l' → cgPrimalObj ρ c μ l ≤ cgPrimalObj ρ c μ' l') := by
  rfl

section
variable {κ : I → K} {ρ : P → K} {Y : ∀ p : P, V p → I → K} {c : ∀ p : P, V p → K}
  {S S' : ∀ p : P, V p → Prop} {μ μ' : P → K} {l l' : ∀ p : P, V p → K}

@[simp, grind =]
theorem isCGIntegerFeasible_iff :
    IsCGIntegerFeasible κ Y μ l ↔ IsCGPrimalFeasible κ Y μ l ∧ IsCGIntegral μ l := .rfl

/-- An integer-feasible Master allocation is LP-feasible for the full Master LP. -/
theorem IsCGIntegerFeasible.isCGPrimalFeasible (h : IsCGIntegerFeasible κ Y μ l) :
    IsCGPrimalFeasible κ Y μ l := h.1

/-- An integer-feasible Master allocation is `{0, 1}`-integral. -/
theorem IsCGIntegerFeasible.isCGIntegral (h : IsCGIntegerFeasible κ Y μ l) :
    IsCGIntegral μ l := h.2

theorem isCGIntegerOptimal_iff :
    IsCGIntegerOptimal κ ρ Y c μ l ↔
      IsCGIntegerFeasible κ Y μ l ∧
        ∀ μ' l', IsCGIntegerFeasible κ Y μ' l' → cgPrimalObj ρ c μ l ≤ cgPrimalObj ρ c μ' l' :=
  .rfl

/-- A Master-integer optimal allocation is Master-integer feasible. -/
theorem IsCGIntegerOptimal.isCGIntegerFeasible (h : IsCGIntegerOptimal κ ρ Y c μ l) :
    IsCGIntegerFeasible κ Y μ l := h.1

/-- A Master-integer optimal allocation minimizes `cgPrimalObj` over all Master-integer feasible
allocations. -/
theorem IsCGIntegerOptimal.le_cgPrimalObj (h : IsCGIntegerOptimal κ ρ Y c μ l)
    (h' : IsCGIntegerFeasible κ Y μ' l') : cgPrimalObj ρ c μ l ≤ cgPrimalObj ρ c μ' l' :=
  h.2 μ' l' h'

@[simp, grind =]
theorem isCGPBFeasible_iff :
    IsCGPBFeasible κ Y S μ l ↔ IsCGRMPFeasible κ Y S μ l ∧ IsCGIntegral μ l := .rfl

/-- Every P&B-feasible allocation is LP-feasible for `RMP(S)`. -/
theorem IsCGPBFeasible.isCGRMPFeasible (h : IsCGPBFeasible κ Y S μ l) :
    IsCGRMPFeasible κ Y S μ l := h.1

/-- Every P&B-feasible allocation is `{0, 1}`-integral. -/
theorem IsCGPBFeasible.isCGIntegral (h : IsCGPBFeasible κ Y S μ l) : IsCGIntegral μ l := h.2

/-- Every P&B-feasible allocation on `S` is globally integer feasible for the full Master IP. -/
theorem IsCGPBFeasible.isCGIntegerFeasible (h : IsCGPBFeasible κ Y S μ l) :
    IsCGIntegerFeasible κ Y μ l :=
  ⟨h.isCGRMPFeasible.isCGPrimalFeasible, h.isCGIntegral⟩

/-- Enlarging the active column pool `S` preserves P&B feasibility. -/
theorem IsCGPBFeasible.mono (h : IsCGPBFeasible κ Y S μ l) (hS : ∀ p v, S p v → S' p v) :
    IsCGPBFeasible κ Y S' μ l :=
  ⟨h.isCGRMPFeasible.mono hS, h.isCGIntegral⟩

theorem isCGPBOptimal_iff :
    IsCGPBOptimal κ ρ Y c S μ l ↔
      IsCGPBFeasible κ Y S μ l ∧
        ∀ μ' l', IsCGPBFeasible κ Y S μ' l' → cgPrimalObj ρ c μ l ≤ cgPrimalObj ρ c μ' l' := .rfl

/-- A P&B-optimal allocation is P&B-feasible. -/
theorem IsCGPBOptimal.isCGPBFeasible (h : IsCGPBOptimal κ ρ Y c S μ l) :
    IsCGPBFeasible κ Y S μ l := h.1

/-- A P&B-optimal allocation minimizes `cgPrimalObj` over all P&B-feasible allocations on `S`. -/
theorem IsCGPBOptimal.le_cgPrimalObj (h : IsCGPBOptimal κ ρ Y c S μ l)
    (h' : IsCGPBFeasible κ Y S μ' l') : cgPrimalObj ρ c μ l ≤ cgPrimalObj ρ c μ' l' :=
  h.2 μ' l' h'

end
end IntegralityDefs

section PriceBranchProperties
variable {I P K : Type*} {V : P → Type*} [Fintype P] [∀ p, Fintype (V p)]

/-- Whenever linking capacities `κ` are nonnegative, the pure dummy allocation `(μ ≡ 1, l ≡ 0)` is
integer feasible for the full Master IP. -/
theorem isCGIntegerFeasible_dummy [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {κ : I → K} {Y : ∀ p : P, V p → I → K} (hκ : ∀ i, 0 ≤ κ i) :
    IsCGIntegerFeasible κ Y (fun _ ↦ 1) (fun _ _ ↦ 0) :=
  ⟨isCGPrimalFeasible_dummy hκ, isCGIntegral_dummy⟩

/-- **Guaranteed P&B dummy feasibility**: whenever linking capacities `κ` are nonnegative, the pure
dummy allocation `(μ ≡ 1, l ≡ 0)` is P&B-feasible for `S` for every active column subset `S`. -/
theorem isCGPBFeasible_dummy [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {κ : I → K} {Y : ∀ p : P, V p → I → K} (S : ∀ p : P, V p → Prop) (hκ : ∀ i, 0 ≤ κ i) :
    IsCGPBFeasible κ Y S (fun _ ↦ 1) (fun _ _ ↦ 0) :=
  ⟨isCGRMPFeasible_dummy S hκ, isCGIntegral_dummy⟩

/-- **Nonemptiness of the P&B feasible set**: whenever `∀ i, 0 ≤ κ i`, the restricted integer
problem `P&B(S)` admits at least one feasible `{0, 1}` solution of objective at most `∑ p, ρ p`. -/
theorem exists_isCGPBFeasible_of_nonneg [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {κ : I → K} (ρ : P → K) {Y : ∀ p : P, V p → I → K} (c : ∀ p : P, V p → K)
    (S : ∀ p : P, V p → Prop) (hκ : ∀ i, 0 ≤ κ i) :
    ∃ μ l, IsCGPBFeasible κ Y S μ l ∧ cgPrimalObj ρ c μ l ≤ ∑ p, ρ p :=
  ⟨fun _ ↦ 1, fun _ _ ↦ 0, isCGPBFeasible_dummy S hκ, (cgPrimalObj_dummy ρ c).le⟩

/-- **Exclusive per-block `{0, 1}` column selection**: in any Master-integer feasible allocation
over a nontrivial linearly ordered semiring, each block `p` either selects its dummy slack variable
(`μ p = 1` and all `l p v = 0`) or selects a unique candidate column `v` (`μ p = 0` and
`∃! v, l p v = 1`). -/
theorem IsCGIntegerFeasible.dummy_or_unique_col [Semiring K] [LinearOrder K]
    [IsStrictOrderedRing K] {κ : I → K} {Y : ∀ p : P, V p → I → K}
    {μ : P → K} {l : ∀ p : P, V p → K} (h : IsCGIntegerFeasible κ Y μ l) (p : P) :
    (μ p = 1 ∧ ∀ v, l p v = 0) ∨ (μ p = 0 ∧ ∃! v : V p, l p v = 1) := by
  have hconv := h.isCGPrimalFeasible.convexity_eq p
  have hcol0 : ∀ v, 0 ≤ l p v := h.isCGPrimalFeasible.col_nonneg p
  rcases h.isCGIntegral.mu_eq_zero_or_one p with hμ0 | hμ1
  · right
    refine ⟨hμ0, ?_⟩
    rw [hμ0, zero_add] at hconv
    have hex : ∃ v : V p, l p v = 1 := by
      by_contra! hne
      have hall0 : ∀ v : V p, l p v = 0 := fun v ↦
        (h.isCGIntegral.col_eq_zero_or_one p v).resolve_right (hne v)
      simp only [hall0, Finset.sum_const_zero] at hconv
      exact zero_ne_one hconv
    obtain ⟨v₀, hv₀⟩ := hex
    refine ⟨v₀, hv₀, fun v₁ hv₁ ↦ ?_⟩
    by_contra hv_ne
    have hpair : l p v₁ + l p v₀ ≤ ∑ v : V p, l p v := by
      classical
      have hsub : ({v₁, v₀} : Finset (V p)) ⊆ Finset.univ := Finset.subset_univ _
      have hcard := Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ ↦ hcol0 v
      rwa [Finset.sum_pair hv_ne] at hcard
    rw [hv₁, hv₀, hconv] at hpair
    have hlt : (1 : K) < 1 + 1 := lt_add_of_pos_right 1 zero_lt_one
    exact not_lt_of_ge hpair hlt
  · left
    refine ⟨hμ1, fun v ↦ ?_⟩
    rw [hμ1] at hconv
    have hsum0 : ∑ v' : V p, l p v' = 0 := by
      have h1 : (1 : K) + ∑ v' : V p, l p v' = 1 + 0 := by rw [add_zero, hconv]
      exact add_left_cancel h1
    exact (Finset.sum_eq_zero_iff_of_nonneg fun v' _ ↦ hcol0 v').mp hsum0 v (Finset.mem_univ v)

/-- **LP relaxation lower bound on the Master IP**: any universal lower bound `LB` on the Master LP
relaxation (`MP`) lower-bounds every Master-integer feasible objective value. -/
theorem lb_le_cgPrimalObj_of_isCGIntegerFeasible [Semiring K] [PartialOrder K]
    {κ : I → K} {ρ : P → K} {Y : ∀ p : P, V p → I → K} {c : ∀ p : P, V p → K}
    {LB : K} {μ : P → K} {l : ∀ p : P, V p → K}
    (hLB : ∀ μ' l', IsCGPrimalFeasible κ Y μ' l' → LB ≤ cgPrimalObj ρ c μ' l')
    (hIP : IsCGIntegerFeasible κ Y μ l) :
    LB ≤ cgPrimalObj ρ c μ l :=
  hLB μ l hIP.isCGPrimalFeasible

/-- **Price-and-Branch upper bound on the Master IP**: the optimal Master-IP objective is bounded
above by the objective of every P&B-feasible allocation `(μPB, lPB)` on any column subset `S`. -/
theorem cgPrimalObj_le_of_isCGIntegerOptimal_of_isCGPBFeasible [Semiring K] [PartialOrder K]
    {κ : I → K} {ρ : P → K} {Y : ∀ p : P, V p → I → K} {c : ∀ p : P, V p → K}
    {S : ∀ p : P, V p → Prop} {μIP μPB : P → K} {lIP lPB : ∀ p : P, V p → K}
    (hIP : IsCGIntegerOptimal κ ρ Y c μIP lIP)
    (hPB : IsCGPBFeasible κ Y S μPB lPB) :
    cgPrimalObj ρ c μIP lIP ≤ cgPrimalObj ρ c μPB lPB :=
  hIP.le_cgPrimalObj hPB.isCGIntegerFeasible

/-- **Zero-gap P&B global integer optimality certificate**: if `(μPB, lPB)` is P&B-feasible on `S`
and its objective does not exceed a valid `MP`-LP lower bound `LB`, then its objective equals `LB`
and `(μPB, lPB)` is globally optimal among all Master-integer allocations (`IsCGIntegerOptimal`). -/
theorem isCGIntegerOptimal_of_isCGPBFeasible_le_lb [Semiring K] [PartialOrder K]
    {κ : I → K} {ρ : P → K} {Y : ∀ p : P, V p → I → K} {c : ∀ p : P, V p → K}
    {S : ∀ p : P, V p → Prop} {LB : K} {μPB : P → K} {lPB : ∀ p : P, V p → K}
    (hPB : IsCGPBFeasible κ Y S μPB lPB)
    (hLB : ∀ μ' l', IsCGPrimalFeasible κ Y μ' l' → LB ≤ cgPrimalObj ρ c μ' l')
    (hle : cgPrimalObj ρ c μPB lPB ≤ LB) :
    cgPrimalObj ρ c μPB lPB = LB ∧ IsCGIntegerOptimal κ ρ Y c μPB lPB := by
  have hge : LB ≤ cgPrimalObj ρ c μPB lPB :=
    lb_le_cgPrimalObj_of_isCGIntegerFeasible hLB hPB.isCGIntegerFeasible
  exact ⟨le_antisymm hle hge, hPB.isCGIntegerFeasible, fun _ _ hIP ↦
    hle.trans (lb_le_cgPrimalObj_of_isCGIntegerFeasible hLB hIP)⟩

end PriceBranchProperties

/-! ### 3. Concrete Two-Block Witnesses over `ℚ` -/

section FinTwoWitnesses

private def witnessCap : Fin 2 → ℚ := ![1, 1]

private def witnessRho : Fin 2 → ℚ := ![10, 10]

private def witnessY : Fin 2 → Fin 2 → Fin 2 → ℚ :=
  fun _ v i ↦ if v = i then 1 else 0

private def witnessCost : Fin 2 → Fin 2 → ℚ :=
  fun _ v ↦ if v = 0 then 1 else 2

/-- **Two-block column-generation witness (1) — empty active set and Lagrangian lower bound**:
on `P = Fin 2`, `I = Fin 2`, `V _ = Fin 2` with `κ = (1, 1)`, `ρ = (10, 10)`, `Y_{p,0} = e_0`,
`Y_{p,1} = e_1`, `c_{p,0} = 1`, `c_{p,1} = 2`, and `S = ∅`, the dummy allocation `μ = (1, 1)` and
dual `(w*, α*) = ((0, 0), (10, 10))` are primal–dual optimal for `RMP(∅)` at objective `20`, every
column `(p, 0)` has reduced cost `-9 < 0`, and the Lagrangian lower bound certifies `2 ≤ MP*`. -/
private theorem cg_fin_two_empty_witness :
    let κ : Fin 2 → ℚ := ![1, 1]
    let ρ : Fin 2 → ℚ := ![10, 10]
    let Y : Fin 2 → Fin 2 → Fin 2 → ℚ := fun _ v i ↦ if v = i then 1 else 0
    let c : Fin 2 → Fin 2 → ℚ := fun _ v ↦ if v = 0 then 1 else 2
    let S : Fin 2 → Fin 2 → Prop := fun _ _ ↦ False
    let μ : Fin 2 → ℚ := fun _ ↦ 1
    let l : Fin 2 → Fin 2 → ℚ := fun _ _ ↦ 0
    let w : Fin 2 → ℚ := ![0, 0]
    let α : Fin 2 → ℚ := ![10, 10]
    IsCGRMPOptimal κ ρ Y c S μ l ∧
      IsCGRMPDualOptimal κ ρ Y c S w α ∧
      cgPrimalObj ρ c μ l = 20 ∧
      cgDualObj κ w α = 20 ∧
      (∀ p : Fin 2, cgReducedCost Y c w α p 0 = -9) ∧
      ∀ μ' l', IsCGPrimalFeasible κ Y μ' l' → (2 : ℚ) ≤ cgPrimalObj ρ c μ' l' := by
  dsimp only
  have hP : IsCGRMPFeasible witnessCap witnessY (fun _ _ ↦ False) (fun _ ↦ 1) (fun _ _ ↦ 0) :=
    isCGRMPFeasible_dummy _ fun i ↦ by fin_cases i <;> norm_num [witnessCap]
  have hD : IsCGRMPDualFeasible witnessRho witnessY witnessCost (fun _ _ ↦ False)
      ![0, 0] ![10, 10] := by
    rw [isCGRMPDualFeasible_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num,
      fun p ↦ by fin_cases p <;> norm_num [witnessRho], fun _ _ h ↦ False.elim h⟩
  have hPval : cgPrimalObj witnessRho witnessCost (fun _ ↦ 1) (fun _ _ ↦ 0) = 20 := by
    rw [cgPrimalObj_dummy]
    norm_num [witnessRho, Fin.sum_univ_two]
  have hDval : cgDualObj witnessCap ![0, 0] ![10, 10] = 20 := by
    rw [cgDualObj_apply]
    norm_num [witnessCap, dotProduct, Fin.sum_univ_two]
  have hEq : cgPrimalObj witnessRho witnessCost (fun _ ↦ 1) (fun _ _ ↦ 0) =
      cgDualObj witnessCap ![0, 0] ![10, 10] := hPval.trans hDval.symm
  have hrc0 : ∀ p : Fin 2, cgReducedCost witnessY witnessCost ![0, 0] ![10, 10] p 0 = -9 :=
    fun p ↦ by
      rw [cgReducedCost_apply]
      fin_cases p <;> norm_num [witnessY, witnessCost, dotProduct, Fin.sum_univ_two]
  have hz : ∀ (p v : Fin 2), (-9 : ℚ) ≤
      cgReducedCost witnessY witnessCost ![0, 0] ![10, 10] p v := fun p v ↦ by
    rw [cgReducedCost_apply]
    fin_cases p <;> fin_cases v <;>
      norm_num [witnessY, witnessCost, dotProduct, Fin.sum_univ_two]
  refine ⟨isCGRMPOptimal_of_eq_dual hP hD hEq,
    isCGRMPDualOptimal_of_eq_primal hP hD hEq, hPval, hDval, hrc0, fun μ' l' hP' ↦ ?_⟩
  have hlag : cgDualObj witnessCap ![0, 0] ![10, 10] + ∑ _p : Fin 2, min (0 : ℚ) (-9) ≤
      cgPrimalObj witnessRho witnessCost μ' l' :=
    cgDualObj_add_sum_min_le_cgPrimalObj hD hz hP'
  have hnum : cgDualObj witnessCap ![0, 0] ![10, 10] + ∑ _p : Fin 2, min (0 : ℚ) (-9) = 2 := by
    rw [hDval]
    norm_num [Fin.sum_univ_two]
  rw [hnum] at hlag
  exact hlag

/-- **Two-block column-generation witness (2) — filtered-pool detection and strict dual change**:
with active set `S' = {(0, 0), (1, 0)}` (both blocks holding column `0`), primal allocation
`μ = (0, 1)`, `l 0 0 = 1` (else `0`) and dual `w* = (-9, 0)`, `α* = (10, 10)` are primal–dual
optimal for `RMP(S')` at objective `11`, the filtered pool `Π(S', w*)` contains both blocks `0` and
`1`, column `(1, 1)` has reduced cost `-8 < 0`, and adjoining `(1, 1)` strictly changes every
dual-feasible pair and strictly increases `cgActiveCard` from `2` to `3`. -/
private theorem cg_fin_two_filtered_step_witness :
    let κ : Fin 2 → ℚ := ![1, 1]
    let ρ : Fin 2 → ℚ := ![10, 10]
    let Y : Fin 2 → Fin 2 → Fin 2 → ℚ := fun _ v i ↦ if v = i then 1 else 0
    let c : Fin 2 → Fin 2 → ℚ := fun _ v ↦ if v = 0 then 1 else 2
    let S' : Fin 2 → Fin 2 → Prop := fun _ v ↦ v = 0
    let μ : Fin 2 → ℚ := ![0, 1]
    let l : Fin 2 → Fin 2 → ℚ := fun p v ↦ if p = 0 ∧ v = 0 then 1 else 0
    let w : Fin 2 → ℚ := ![-9, 0]
    let α : Fin 2 → ℚ := ![10, 10]
    IsCGRMPOptimal κ ρ Y c S' μ l ∧
      IsCGRMPDualOptimal κ ρ Y c S' w α ∧
      cgPrimalObj ρ c μ l = 11 ∧
      (∀ p : Fin 2, cgFilteredPool Y S' w p) ∧
      cgReducedCost Y c w α 1 1 = -8 ∧
      cgActiveCard S' < cgActiveCard (cgAdjoinCol S' 1 1) ∧
      ∀ w' α', IsCGRMPDualFeasible ρ Y c (cgAdjoinCol S' 1 1) w' α' → (w', α') ≠ (w, α) := by
  dsimp only
  let S' : Fin 2 → Fin 2 → Prop := fun _ v ↦ v = 0
  let l : Fin 2 → Fin 2 → ℚ := fun p v ↦ if p = 0 ∧ v = 0 then 1 else 0
  have hP : IsCGRMPFeasible witnessCap witnessY S' ![0, 1] l := by
    rw [isCGRMPFeasible_iff, isCGPrimalFeasible_iff]
    refine ⟨⟨fun p ↦ by fin_cases p <;> norm_num,
      fun p v ↦ by fin_cases p <;> fin_cases v <;> norm_num [l],
      fun i ↦ by fin_cases i <;> norm_num [l, witnessCap, witnessY, Fin.sum_univ_two],
      fun p ↦ by fin_cases p <;> norm_num [l, Fin.sum_univ_two]⟩,
      fun p v hv ↦ by fin_cases p <;> fin_cases v <;> simp [S', l] at hv ⊢⟩
  have hD : IsCGRMPDualFeasible witnessRho witnessY witnessCost S' ![-9, 0] ![10, 10] := by
    rw [isCGRMPDualFeasible_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num,
      fun p ↦ by fin_cases p <;> norm_num [witnessRho], fun p v hv ↦ ?_⟩
    subst hv
    rw [cgReducedCost_apply]
    fin_cases p <;> norm_num [witnessY, witnessCost, dotProduct, Fin.sum_univ_two]
  have hPval : cgPrimalObj witnessRho witnessCost ![0, 1] l = 11 := by
    rw [cgPrimalObj_apply]
    norm_num [witnessRho, witnessCost, l, Fin.sum_univ_two]
  have hDval : cgDualObj witnessCap ![-9, 0] ![10, 10] = 11 := by
    rw [cgDualObj_apply]
    norm_num [witnessCap, dotProduct, Fin.sum_univ_two]
  have hEq : cgPrimalObj witnessRho witnessCost ![0, 1] l =
      cgDualObj witnessCap ![-9, 0] ![10, 10] := hPval.trans hDval.symm
  have hpool : ∀ p : Fin 2, cgFilteredPool witnessY S' ![-9, 0] p := fun p ↦ by
    rw [cgFilteredPool_iff]
    exact ⟨0, rfl, 0, by norm_num, by norm_num [witnessY]⟩
  have hrc11 : cgReducedCost witnessY witnessCost ![-9, 0] ![10, 10] 1 1 = -8 := by
    rw [cgReducedCost_apply]
    norm_num [witnessY, witnessCost, dotProduct, Fin.sum_univ_two]
  have hneg : cgReducedCost witnessY witnessCost ![-9, 0] ![10, 10] 1 1 < 0 := by
    linarith [hrc11]
  refine ⟨isCGRMPOptimal_of_eq_dual hP hD hEq,
    isCGRMPDualOptimal_of_eq_primal hP hD hEq, hPval, hpool, hrc11,
    (cgActiveCard_lt_cgAdjoinCol_of_reducedCost_neg hD hneg).1,
    fun _ _ hD' ↦ (dual_ne_of_cgFilteredPool_of_reducedCost_neg (hpool 1) hneg hD').2⟩

/-- **Two-block column-generation witness (3) — necessity of the fallback full pass**:
when `S = {(0, 0)}` and dual multipliers are `w* = (0, 0)`, `α* = (1, 10)` (optimal for `RMP(S)` at
objective `11`), the pricing filter pool `Π(S, w*)` is completely empty, yet column `(1, 1)` has
strictly negative reduced cost `-8 < 0` and strictly improves the Master LP objective from `11` to
`3` (attained by the P&B-optimal integral allocation using `(0, 0)` and `(1, 1)`). -/
private theorem cg_fin_two_filter_fallback_sharpness :
    let κ : Fin 2 → ℚ := ![1, 1]
    let ρ : Fin 2 → ℚ := ![10, 10]
    let Y : Fin 2 → Fin 2 → Fin 2 → ℚ := fun _ v i ↦ if v = i then 1 else 0
    let c : Fin 2 → Fin 2 → ℚ := fun _ v ↦ if v = 0 then 1 else 2
    let S : Fin 2 → Fin 2 → Prop := fun p v ↦ p = 0 ∧ v = 0
    let μ : Fin 2 → ℚ := ![0, 1]
    let l : Fin 2 → Fin 2 → ℚ := fun p v ↦ if p = 0 ∧ v = 0 then 1 else 0
    let w : Fin 2 → ℚ := ![0, 0]
    let α : Fin 2 → ℚ := ![1, 10]
    IsCGRMPOptimal κ ρ Y c S μ l ∧
      IsCGRMPDualOptimal κ ρ Y c S w α ∧
      (∀ p : Fin 2, ¬ cgFilteredPool Y S w p) ∧
      cgReducedCost Y c w α 1 1 = -8 ∧
      ¬ IsCGPrimalOptimal κ ρ Y c μ l := by
  dsimp only
  let S : Fin 2 → Fin 2 → Prop := fun p v ↦ p = 0 ∧ v = 0
  let l : Fin 2 → Fin 2 → ℚ := fun p v ↦ if p = 0 ∧ v = 0 then 1 else 0
  have hP : IsCGRMPFeasible witnessCap witnessY S ![0, 1] l := by
    rw [isCGRMPFeasible_iff, isCGPrimalFeasible_iff]
    refine ⟨⟨fun p ↦ by fin_cases p <;> norm_num,
      fun p v ↦ by fin_cases p <;> fin_cases v <;> norm_num [l],
      fun i ↦ by fin_cases i <;> norm_num [l, witnessCap, witnessY, Fin.sum_univ_two],
      fun p ↦ by fin_cases p <;> norm_num [l, Fin.sum_univ_two]⟩,
      fun p v hv ↦ by fin_cases p <;> fin_cases v <;> simp [S, l] at hv ⊢⟩
  have hD : IsCGRMPDualFeasible witnessRho witnessY witnessCost S ![0, 0] ![1, 10] := by
    rw [isCGRMPDualFeasible_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num,
      fun p ↦ by fin_cases p <;> norm_num [witnessRho], ?_⟩
    rintro p v ⟨rfl, rfl⟩
    rw [cgReducedCost_apply]
    norm_num [witnessY, witnessCost, dotProduct, Fin.sum_univ_two]
  have hPval : cgPrimalObj witnessRho witnessCost ![0, 1] l = 11 := by
    rw [cgPrimalObj_apply]
    norm_num [witnessRho, witnessCost, l, Fin.sum_univ_two]
  have hDval : cgDualObj witnessCap ![0, 0] ![1, 10] = 11 := by
    rw [cgDualObj_apply]
    norm_num [witnessCap, dotProduct, Fin.sum_univ_two]
  have hEq : cgPrimalObj witnessRho witnessCost ![0, 1] l =
      cgDualObj witnessCap ![0, 0] ![1, 10] := hPval.trans hDval.symm
  have hempty : ∀ p : Fin 2, ¬ cgFilteredPool witnessY S ![0, 0] p :=
    not_cgFilteredPool_of_nonneg fun i ↦ by fin_cases i <;> norm_num
  have hrc11 : cgReducedCost witnessY witnessCost ![0, 0] ![1, 10] 1 1 = -8 := by
    rw [cgReducedCost_apply]
    norm_num [witnessY, witnessCost, dotProduct, Fin.sum_univ_two]
  have hnotOpt : ¬ IsCGPrimalOptimal witnessCap witnessRho witnessY witnessCost ![0, 1] l := by
    intro hOpt
    let lFull : Fin 2 → Fin 2 → ℚ := fun p v ↦ if p = v then 1 else 0
    have hFull : IsCGPrimalFeasible witnessCap witnessY (fun _ ↦ 0) lFull := by
      rw [isCGPrimalFeasible_iff]
      refine ⟨fun _ ↦ le_rfl,
        fun p v ↦ by fin_cases p <;> fin_cases v <;> norm_num [lFull],
        fun i ↦ by fin_cases i <;> norm_num [lFull, witnessCap, witnessY, Fin.sum_univ_two],
        fun p ↦ by fin_cases p <;> norm_num [lFull, Fin.sum_univ_two]⟩
    have hle := hOpt.le_cgPrimalObj hFull
    have hFullVal : cgPrimalObj witnessRho witnessCost (fun _ ↦ 0) lFull = 3 := by
      rw [cgPrimalObj_apply]
      norm_num [witnessRho, witnessCost, lFull, Fin.sum_univ_two]
    linarith
  exact ⟨isCGRMPOptimal_of_eq_dual hP hD hEq,
    isCGRMPDualOptimal_of_eq_primal hP hD hEq, hempty, hrc11, hnotOpt⟩

end FinTwoWitnesses

end PaperLib.Optimization
