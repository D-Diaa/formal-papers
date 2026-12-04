module

public import PaperLib.Probability.Percolation.DisjointOccurrence
public import Mathlib.Probability.Distributions.Exponential

import PaperLib.Statistics.Dependence.Correlation
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Order.Monotone
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Quantile

/-!
# Real-Valued Disjoint Occurrence, the Real BK Inequality, and Product FKG

This module extends the Boolean disjoint-occurrence and correlation framework of
`PaperLib.Probability.Percolation.DisjointOccurrence` to arbitrary product spaces
$\iota \to \alpha$ and real-valued independent product laws:

1. **Product cylinder fibers and disjoint witness occurrence**: coordinate override
   `ProbabilityTheory.piOverride`, cylinder fibers `ProbabilityTheory.piCylinderFiber`, binary and
   $m$-fold disjoint occurrence `ProbabilityTheory.piDisjointOccur` and
   `ProbabilityTheory.piDisjointOccurFin`, Boolean equivalence with
   `ProbabilityTheory.disjointOccur`, upward-closure preservation, closedness and Borel
   measurability over finite index sets, and finite-coordinate cylinder localization
   (`ProbabilityTheory.piDependsOn`, `ProbabilityTheory.piRestrict`).
2. **Real van den Berg–Kesten (BK) inequality**: finite-product and infinite-product (`Measure.pi`
   and `Measure.infinitePi`) binary and $m$-fold BK inequalities for closed increasing events under
   arbitrary real probability marginals (possibly with atoms), proved by quantile transport and
   dyadic discretization to `ProbabilityTheory.bernoulliHomMeasure`.
3. **Real and linearly-ordered Harris–FKG correlation inequalities**: positive correlation for
   measurable increasing events and decreasing events, negative correlation between increasing
   and decreasing events, and finite-union survival inequalities on `Measure.pi` and
   `Measure.infinitePi`, together with strict non-vacuity and sharpness witnesses under exponential
   product laws.

## Main declarations

- `ProbabilityTheory.piOverride`, `ProbabilityTheory.piCylinderFiber`,
  `ProbabilityTheory.piDisjointOccur`, `ProbabilityTheory.piDisjointOccurFin`,
  `ProbabilityTheory.piDisjointOccur_bool_eq_disjointOccur`,
  `ProbabilityTheory.piDisjointOccurFin_bool_eq_disjointOccurFin`.
- `ProbabilityTheory.isClosed_piDisjointOccur`, `ProbabilityTheory.measurableSet_piDisjointOccur`,
  `ProbabilityTheory.piDependsOn`, `ProbabilityTheory.piRestrict`,
  `ProbabilityTheory.piDisjointOccur_eq_preimage_domRestrict`.
- `ProbabilityTheory.measure_pi_piDisjointOccur_le`,
  `ProbabilityTheory.measureReal_pi_piDisjointOccur_le`,
  `ProbabilityTheory.measure_pi_piDisjointOccurFin_le`,
  `ProbabilityTheory.measureReal_pi_piDisjointOccurFin_le`,
  `ProbabilityTheory.measure_infinitePi_piDisjointOccur_le`,
  `ProbabilityTheory.measureReal_infinitePi_piDisjointOccur_le`,
  `ProbabilityTheory.measure_infinitePi_piDisjointOccurFin_le`,
  `ProbabilityTheory.measureReal_infinitePi_piDisjointOccurFin_le`.
- `ProbabilityTheory.measure_pi_mul_le_inter_of_isUpperSet`,
  `ProbabilityTheory.measureReal_pi_mul_le_inter_of_isUpperSet`,
  `ProbabilityTheory.measure_pi_mul_le_inter_of_isLowerSet`,
  `ProbabilityTheory.measureReal_pi_mul_le_inter_of_isLowerSet`,
  `ProbabilityTheory.measure_pi_inter_le_mul_of_isUpperSet_of_isLowerSet`,
  `ProbabilityTheory.measureReal_pi_inter_le_mul_of_isUpperSet_of_isLowerSet`,
  `ProbabilityTheory.prod_one_sub_le_one_sub_measureReal_pi_biUnion_of_isUpperSet`,
  `ProbabilityTheory.measure_infinitePi_mul_le_inter_of_isUpperSet_of_dependsOn`,
  `ProbabilityTheory.measureReal_infinitePi_mul_le_inter_of_isUpperSet_of_dependsOn`,
  `ProbabilityTheory.measure_infinitePi_mul_le_inter_of_isLowerSet_of_dependsOn`,
  `ProbabilityTheory.measureReal_infinitePi_mul_le_inter_of_isLowerSet_of_dependsOn`,
  `ProbabilityTheory.measure_infinitePi_inter_le_mul_of_isUpperSet_of_isLowerSet_of_dependsOn`,
  `ProbabilityTheory.measureReal_infinitePi_inter_le_mul_of_isUpperSet_of_isLowerSet_of_dependsOn`.
-/

@[expose] public section

namespace ProbabilityTheory

open Filter MeasureTheory Set Topology
open scoped ENNReal Topology

/-! ### 1. Product Cylinder Fibers, Disjoint Occurrence, and Localization -/

section ProductDisjointOccurrence

variable {ι α : Type*}

/-- Coordinate override splicing `ω` on `K` with `η` on `Kᶜ`. -/
noncomputable def piOverride (ω η : ι → α) (K : Set ι) (i : ι) : α := by
  classical exact if i ∈ K then ω i else η i

/-- Definitional expansion of `piOverride`. -/
theorem piOverride_def (ω η : ι → α) (K : Set ι) (i : ι) :
    piOverride ω η K i = @ite α (i ∈ K) (Classical.propDecidable _) (ω i) (η i) := rfl

/-- Evaluating `piOverride ω η K` at an index `i ∈ K` gives `ω i`. -/
@[simp, grind =]
theorem piOverride_of_mem (ω η : ι → α) {K : Set ι} {i : ι} (hi : i ∈ K) :
    piOverride ω η K i = ω i := by
  classical simp [piOverride_def, hi]

/-- Evaluating `piOverride ω η K` at an index `i ∉ K` gives `η i`. -/
@[simp, grind =]
theorem piOverride_of_notMem (ω η : ι → α) {K : Set ι} {i : ι} (hi : i ∉ K) :
    piOverride ω η K i = η i := by
  classical simp [piOverride_def, hi]

/-- Overriding on the empty set returns `η`. -/
@[simp]
theorem piOverride_empty (ω η : ι → α) : piOverride ω η ∅ = η := by
  ext i; exact piOverride_of_notMem ω η (Set.notMem_empty i)

/-- Overriding on `Set.univ` returns `ω`. -/
@[simp]
theorem piOverride_univ (ω η : ι → α) : piOverride ω η Set.univ = ω := by
  ext i; exact piOverride_of_mem ω η (Set.mem_univ i)

/-- Overriding `ω` with itself leaves `ω` unchanged. -/
@[simp]
theorem piOverride_self (ω : ι → α) (K : Set ι) : piOverride ω ω K = ω := by
  ext i; by_cases hi : i ∈ K <;> simp [hi]

/-- Continuity of `ω ↦ piOverride ω η K` in the product topology. -/
theorem continuous_piOverride_left [TopologicalSpace α] (η : ι → α) (K : Set ι) :
    Continuous (fun ω : ι → α ↦ piOverride ω η K) := by
  classical
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i ∈ K
  · simp_rw [piOverride_of_mem _ η hi]; exact continuous_apply i
  · simp_rw [piOverride_of_notMem _ η hi]; exact continuous_const

/-- Measurability of `ω ↦ piOverride ω η K` in the product σ-algebra. -/
theorem measurable_piOverride_left [MeasurableSpace α] (η : ι → α) (K : Set ι) :
    Measurable (fun ω : ι → α ↦ piOverride ω η K) := by
  refine Measurable.of_eval fun i ↦ ?_
  by_cases hi : i ∈ K
  · simp_rw [piOverride_of_mem _ η hi]; exact measurable_pi_apply i
  · simp_rw [piOverride_of_notMem _ η hi]; exact measurable_const

/-- Cylinder fiber `[ω]_K = {ω' : ι → α | ∀ i ∈ K, ω' i = ω i}` over `K ⊆ ι`. -/
def piCylinderFiber (ω : ι → α) (K : Set ι) : Set (ι → α) :=
  {ω' | ∀ i ∈ K, ω' i = ω i}

/-- Definitional expansion of `piCylinderFiber`. -/
theorem piCylinderFiber_def (ω : ι → α) (K : Set ι) :
    piCylinderFiber ω K = {ω' | ∀ i ∈ K, ω' i = ω i} := rfl

/-- Membership characterization of `piCylinderFiber ω K`. -/
@[simp, grind =]
theorem mem_piCylinderFiber {ω ω' : ι → α} {K : Set ι} :
    ω' ∈ piCylinderFiber ω K ↔ ∀ i ∈ K, ω' i = ω i := Iff.rfl

/-- The cylinder fiber over `∅` is `Set.univ`. -/
@[simp]
theorem piCylinderFiber_empty (ω : ι → α) : piCylinderFiber ω ∅ = Set.univ := by
  ext ω'; simp

/-- The cylinder fiber over `Set.univ` is `{ω}`. -/
@[simp]
theorem piCylinderFiber_univ (ω : ι → α) : piCylinderFiber ω Set.univ = {ω} := by
  ext ω'; simp [funext_iff]

/-- Every configuration belongs to its own cylinder fiber over any coordinate subset `K`. -/
theorem self_mem_piCylinderFiber (ω : ι → α) (K : Set ι) : ω ∈ piCylinderFiber ω K :=
  fun _ _ ↦ rfl

/-- The cylinder fiber `piCylinderFiber ω K` is antitone in `K`. -/
theorem piCylinderFiber_anti (ω : ι → α) : Antitone (piCylinderFiber ω) :=
  fun _ _ hKL _ hω' i hi ↦ hω' i (hKL hi)

/-- Overriding `ω` with `η` on `K` produces a configuration in `[ω]_K`. -/
theorem piOverride_mem_piCylinderFiber (ω η : ι → α) (K : Set ι) :
    piOverride ω η K ∈ piCylinderFiber ω K :=
  fun _ hi ↦ piOverride_of_mem ω η hi

/-- Characterization of `[ω]_K ⊆ A` via universal quantification over off-witness completions
`η`. -/
theorem piCylinderFiber_subset_iff_forall_piOverride {ω : ι → α} {K : Set ι} {A : Set (ι → α)} :
    piCylinderFiber ω K ⊆ A ↔ ∀ η : ι → α, piOverride ω η K ∈ A :=
  ⟨fun hsub η ↦ hsub (piOverride_mem_piCylinderFiber ω η K), fun hall ω' hω' ↦ by
    have heq : piOverride ω ω' K = ω' := by
      ext i; by_cases hi : i ∈ K <;> [exact (piOverride_of_mem ω ω' hi).trans (hω' i hi).symm;
        exact piOverride_of_notMem ω ω' hi]
    rw [← heq]; exact hall ω'⟩

/-- Disjoint witness occurrence `A □ B` on arbitrary product spaces `ι → α`: all configurations `ω`
admitting disjoint coordinate subsets `K, L ⊆ ι` such that `[ω]_K ⊆ A` and `[ω]_L ⊆ B`. -/
def piDisjointOccur (A B : Set (ι → α)) : Set (ι → α) :=
  {ω | ∃ K L : Set ι, Disjoint K L ∧ piCylinderFiber ω K ⊆ A ∧ piCylinderFiber ω L ⊆ B}

/-- Definitional expansion of `piDisjointOccur`. -/
theorem piDisjointOccur_def (A B : Set (ι → α)) :
    piDisjointOccur A B =
      {ω | ∃ K L : Set ι, Disjoint K L ∧ piCylinderFiber ω K ⊆ A ∧ piCylinderFiber ω L ⊆ B} := rfl

/-- Membership characterization of `piDisjointOccur A B`. -/
@[simp, grind =]
theorem mem_piDisjointOccur {A B : Set (ι → α)} {ω : ι → α} :
    ω ∈ piDisjointOccur A B ↔
      ∃ K L : Set ι, Disjoint K L ∧ piCylinderFiber ω K ⊆ A ∧ piCylinderFiber ω L ⊆ B := Iff.rfl

/-- Complementary witness characterization of `piDisjointOccur A B`: one may take `L = Kᶜ`. -/
theorem mem_piDisjointOccur_iff_compl {A B : Set (ι → α)} {ω : ι → α} :
    ω ∈ piDisjointOccur A B ↔
      ∃ K : Set ι, piCylinderFiber ω K ⊆ A ∧ piCylinderFiber ω Kᶜ ⊆ B :=
  ⟨fun ⟨K, _, hKL, hKA, hLB⟩ ↦
      ⟨K, hKA, (piCylinderFiber_anti ω hKL.subset_compl_left).trans hLB⟩,
    fun ⟨K, hKA, hKB⟩ ↦ ⟨K, Kᶜ, disjoint_compl_right, hKA, hKB⟩⟩

/-- Left-associated `m`-fold disjoint occurrence `A_0 □ ⋯ □ A_{m-1}` on `ι → α`, with `Set.univ`
at `m = 0`. -/
def piDisjointOccurFin : ∀ m : ℕ, (Fin m → Set (ι → α)) → Set (ι → α)
  | 0, _ => Set.univ
  | 1, A => A 0
  | m + 2, A =>
    piDisjointOccur (piDisjointOccurFin (m + 1) (fun r ↦ A r.castSucc)) (A (Fin.last (m + 1)))

/-- Empty-family evaluation of `piDisjointOccurFin` at `m = 0`. -/
@[simp, grind =]
theorem piDisjointOccurFin_zero (A : Fin 0 → Set (ι → α)) :
    piDisjointOccurFin 0 A = Set.univ := rfl

/-- Singleton-family evaluation of `piDisjointOccurFin` at `m = 1`. -/
@[simp, grind =]
theorem piDisjointOccurFin_one (A : Fin 1 → Set (ι → α)) :
    piDisjointOccurFin 1 A = A 0 := rfl

/-- Recursive left-associated step for `piDisjointOccurFin` at `m + 2`. -/
@[simp, grind =]
theorem piDisjointOccurFin_succ_succ (m : ℕ) (A : Fin (m + 2) → Set (ι → α)) :
    piDisjointOccurFin (m + 2) A =
      piDisjointOccur (piDisjointOccurFin (m + 1) (fun r ↦ A r.castSucc))
        (A (Fin.last (m + 1))) := rfl

/-- Evaluation of `piDisjointOccurFin` at `m = 2`. -/
theorem piDisjointOccurFin_two (A : Fin 2 → Set (ι → α)) :
    piDisjointOccurFin 2 A = piDisjointOccur (A 0) (A 1) := rfl

/-- Commutativity of `piDisjointOccur`. -/
theorem piDisjointOccur_comm (A B : Set (ι → α)) :
    piDisjointOccur A B = piDisjointOccur B A := by
  ext ω
  exact ⟨fun ⟨K, L, hKL, hKA, hLB⟩ ↦ ⟨L, K, hKL.symm, hLB, hKA⟩,
    fun ⟨L, K, hLK, hLB, hKA⟩ ↦ ⟨K, L, hLK.symm, hKA, hLB⟩⟩

/-- Monotonicity of `piDisjointOccur` in both event arguments. -/
theorem piDisjointOccur_mono {A A' B B' : Set (ι → α)} (hA : A ⊆ A') (hB : B ⊆ B') :
    piDisjointOccur A B ⊆ piDisjointOccur A' B' :=
  fun _ ⟨K, L, hKL, hKA, hLB⟩ ↦ ⟨K, L, hKL, hKA.trans hA, hLB.trans hB⟩

/-- Disjoint occurrence is contained in the ordinary intersection `A ∩ B`. -/
theorem piDisjointOccur_subset_inter (A B : Set (ι → α)) : piDisjointOccur A B ⊆ A ∩ B :=
  fun ω ⟨K, L, _, hKA, hLB⟩ ↦
    ⟨hKA (self_mem_piCylinderFiber ω K), hLB (self_mem_piCylinderFiber ω L)⟩

/-- `Set.univ` is a right identity for `piDisjointOccur`. -/
@[simp, grind =]
theorem piDisjointOccur_univ (A : Set (ι → α)) : piDisjointOccur A Set.univ = A := by
  refine Set.Subset.antisymm ((piDisjointOccur_subset_inter A Set.univ).trans Set.inter_subset_left)
    fun ω hω ↦ ⟨Set.univ, ∅, Set.disjoint_empty _, ?_, Set.subset_univ _⟩
  rw [piCylinderFiber_univ]
  exact Set.singleton_subset_iff.mpr hω

/-- `Set.univ` is a left identity for `piDisjointOccur`. -/
@[simp, grind =]
theorem univ_piDisjointOccur (A : Set (ι → α)) : piDisjointOccur Set.univ A = A := by
  rw [piDisjointOccur_comm, piDisjointOccur_univ]

/-- Uniform step recurrence for `piDisjointOccurFin` across all `m : ℕ`. -/
theorem piDisjointOccurFin_succ (m : ℕ) (A : Fin (m + 1) → Set (ι → α)) :
    piDisjointOccurFin (m + 1) A =
      piDisjointOccur (piDisjointOccurFin m (fun r ↦ A r.castSucc)) (A (Fin.last m)) := by
  cases m <;> [simp [Fin.last]; rfl]

/-- `∅` is a right absorber for `piDisjointOccur`. -/
@[simp, grind =]
theorem piDisjointOccur_empty (A : Set (ι → α)) : piDisjointOccur A ∅ = ∅ :=
  Set.subset_empty_iff.mp ((piDisjointOccur_subset_inter A ∅).trans Set.inter_subset_right)

/-- `∅` is a left absorber for `piDisjointOccur`. -/
@[simp, grind =]
theorem empty_piDisjointOccur (A : Set (ι → α)) : piDisjointOccur ∅ A = ∅ := by
  rw [piDisjointOccur_comm, piDisjointOccur_empty]

/-- On Boolean configurations `ι → Bool`, `piDisjointOccur` agrees with `disjointOccur`. -/
theorem piDisjointOccur_bool_eq_disjointOccur (A B : Set (ι → Bool)) :
    piDisjointOccur A B = disjointOccur A B := by
  have hfib : ∀ (ω : ι → Bool) (K : Set ι), piCylinderFiber ω K = cylinderFiber ω K := fun ω K ↦ by
    ext ω'; rw [mem_piCylinderFiber, mem_cylinderFiber]
  ext ω
  simp [mem_piDisjointOccur, mem_disjointOccur, hfib]

/-- On Boolean configurations `ι → Bool`, `piDisjointOccurFin` agrees with `disjointOccurFin`. -/
theorem piDisjointOccurFin_bool_eq_disjointOccurFin :
    ∀ (m : ℕ) (A : Fin m → Set (ι → Bool)), piDisjointOccurFin m A = disjointOccurFin m A
  | 0, _ => by simp
  | 1, _ => by simp
  | m + 2, A => by
    rw [piDisjointOccurFin_succ_succ, disjointOccurFin_succ_succ,
      piDisjointOccurFin_bool_eq_disjointOccurFin (m + 1) (fun r ↦ A r.castSucc),
      piDisjointOccur_bool_eq_disjointOccur]

/-- Upward-closure preservation: if `A` and `B` are increasing events in `[Preorder α]`, then so
is `piDisjointOccur A B`. -/
theorem _root_.IsUpperSet.piDisjointOccur [Preorder α] {A B : Set (ι → α)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) : IsUpperSet (piDisjointOccur A B) := by
  rintro ω ω' hle ⟨K, L, hKL, hKA, hLB⟩
  refine ⟨K, L, hKL, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · have hsub : piOverride ω ξ K ≤ ξ := fun i ↦ by
      by_cases hi : i ∈ K <;> [simpa [hi] using (hle i).trans (hξ i hi).symm.le; simp [hi]]
    exact hA hsub (hKA (piOverride_mem_piCylinderFiber ω ξ K))
  · have hsub : piOverride ω ξ L ≤ ξ := fun i ↦ by
      by_cases hi : i ∈ L <;> [simpa [hi] using (hle i).trans (hξ i hi).symm.le; simp [hi]]
    exact hB hsub (hLB (piOverride_mem_piCylinderFiber ω ξ L))

/-- Upward-closure preservation for `m`-fold disjoint occurrence `piDisjointOccurFin`. -/
theorem _root_.IsUpperSet.piDisjointOccurFin [Preorder α] :
    ∀ {m : ℕ} {A : Fin m → Set (ι → α)}, (∀ r, IsUpperSet (A r)) →
      IsUpperSet (piDisjointOccurFin m A)
  | 0, _, _ => isUpperSet_univ
  | m + 1, A, hA => by
    rw [piDisjointOccurFin_succ]
    exact (IsUpperSet.piDisjointOccurFin fun r ↦ hA r.castSucc).piDisjointOccur (hA (Fin.last m))

/-- Over a finite index set, `piDisjointOccur A B` is closed whenever `A` and `B` are closed. -/
theorem isClosed_piDisjointOccur [Finite ι] [TopologicalSpace α] {A B : Set (ι → α)}
    (hA : IsClosed A) (hB : IsClosed B) : IsClosed (piDisjointOccur A B) := by
  cases nonempty_fintype ι
  have heq : piDisjointOccur A B =
      ⋃ K : Finset ι,
        (⋂ η : ι → α, (fun ω ↦ piOverride ω η (K : Set ι)) ⁻¹' A) ∩
        (⋂ η : ι → α, (fun ω ↦ piOverride ω η (K : Set ι)ᶜ) ⁻¹' B) := by
    ext ω
    rw [mem_piDisjointOccur_iff_compl, Set.mem_iUnion]
    refine ⟨fun ⟨K₀, hKA, hKB⟩ ↦ ⟨Set.Finite.toFinset (Set.toFinite K₀), ?_, ?_⟩,
      fun ⟨K, hKA, hKB⟩ ↦ ⟨(K : Set ι), ?_, ?_⟩⟩
    · simp only [Set.Finite.coe_toFinset, Set.mem_iInter, Set.mem_preimage]
      exact fun η ↦ hKA (piOverride_mem_piCylinderFiber ω η K₀)
    · simp only [Set.Finite.coe_toFinset, Set.mem_iInter, Set.mem_preimage]
      exact fun η ↦ hKB (piOverride_mem_piCylinderFiber ω η K₀ᶜ)
    · rw [piCylinderFiber_subset_iff_forall_piOverride]
      simpa using hKA
    · rw [piCylinderFiber_subset_iff_forall_piOverride]
      simpa using hKB
  rw [heq]
  exact isClosed_iUnion_of_finite fun K ↦
    (isClosed_iInter fun η ↦ hA.preimage (continuous_piOverride_left η (K : Set ι))).inter
      (isClosed_iInter fun η ↦ hB.preimage (continuous_piOverride_left η (K : Set ι)ᶜ))

/-- Over a finite index set, `piDisjointOccurFin m A` is closed whenever every `A r` is closed. -/
theorem isClosed_piDisjointOccurFin [Finite ι] [TopologicalSpace α] :
    ∀ {m : ℕ} {A : Fin m → Set (ι → α)}, (∀ r, IsClosed (A r)) →
      IsClosed (piDisjointOccurFin m A)
  | 0, _, _ => isClosed_univ
  | m + 1, A, hA => by
    rw [piDisjointOccurFin_succ]
    exact isClosed_piDisjointOccur
      (isClosed_piDisjointOccurFin fun r ↦ hA r.castSucc) (hA (Fin.last m))

/-- Over a finite index set, `piDisjointOccur A B` is Borel measurable whenever `A` and `B` are
closed in a second-countable Borel space. -/
theorem measurableSet_piDisjointOccur [Finite ι] [TopologicalSpace α] [MeasurableSpace α]
    [SecondCountableTopology α] [BorelSpace α] {A B : Set (ι → α)}
    (hA : IsClosed A) (hB : IsClosed B) : MeasurableSet (piDisjointOccur A B) :=
  (isClosed_piDisjointOccur hA hB).measurableSet

/-- Over a finite index set, `piDisjointOccurFin m A` is Borel measurable whenever every `A r` is
closed in a second-countable Borel space. -/
theorem measurableSet_piDisjointOccurFin [Finite ι] [TopologicalSpace α] [MeasurableSpace α]
    [SecondCountableTopology α] [BorelSpace α] {m : ℕ} {A : Fin m → Set (ι → α)}
    (hA : ∀ r, IsClosed (A r)) : MeasurableSet (piDisjointOccurFin m A) :=
  (isClosed_piDisjointOccurFin hA).measurableSet

/-- An event `A ⊆ (ι → α)` depends only on `S ⊆ ι` if agreement on `S` implies identical
membership. -/
def piDependsOn (A : Set (ι → α)) (S : Set ι) : Prop :=
  ∀ ω ω' : ι → α, (∀ i ∈ S, ω i = ω' i) → (ω ∈ A ↔ ω' ∈ A)

/-- Definitional expansion of `piDependsOn`. -/
theorem piDependsOn_def (A : Set (ι → α)) (S : Set ι) :
    piDependsOn A S ↔ ∀ ω ω' : ι → α, (∀ i ∈ S, ω i = ω' i) → (ω ∈ A ↔ ω' ∈ A) := Iff.rfl

/-- Enlarging the supporting coordinate set preserves `piDependsOn`. -/
theorem piDependsOn.mono {A : Set (ι → α)} {S T : Set ι} (hA : piDependsOn A S) (hST : S ⊆ T) :
    piDependsOn A T :=
  fun ω ω' h ↦ hA ω ω' fun i hi ↦ h i (hST hi)

/-- Extending `ξ : S → α` to `ι → α` using `d : ι → α` outside `S`. -/
noncomputable def piExtend (S : Set ι) (d : ι → α) (ξ : S → α) (i : ι) : α := by
  classical exact if hi : i ∈ S then ξ ⟨i, hi⟩ else d i

/-- Definitional expansion of `piExtend`. -/
theorem piExtend_def (S : Set ι) (d : ι → α) (ξ : S → α) (i : ι) :
    piExtend S d ξ i =
      @dite α (i ∈ S) (Classical.propDecidable _) (fun hi ↦ ξ ⟨i, hi⟩) (fun _ ↦ d i) := rfl

/-- Evaluating `piExtend S d ξ` at `i ∈ S` recovers `ξ ⟨i, hi⟩`. -/
@[simp, grind =]
theorem piExtend_of_mem (S : Set ι) (d : ι → α) (ξ : S → α) {i : ι} (hi : i ∈ S) :
    piExtend S d ξ i = ξ ⟨i, hi⟩ := by
  classical simp [piExtend_def, hi]

/-- Evaluating `piExtend S d ξ` at `i ∉ S` recovers `d i`. -/
@[simp, grind =]
theorem piExtend_of_notMem (S : Set ι) (d : ι → α) (ξ : S → α) {i : ι} (hi : i ∉ S) :
    piExtend S d ξ i = d i := by
  classical simp [piExtend_def, hi]

/-- Continuity of `piExtend S d : (S → α) → (ι → α)`. -/
theorem continuous_piExtend [TopologicalSpace α] (S : Set ι) (d : ι → α) :
    Continuous (piExtend S d) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i ∈ S
  · rw [show (fun ξ ↦ piExtend S d ξ i) = fun ξ ↦ ξ ⟨i, hi⟩ from
      funext fun ξ ↦ piExtend_of_mem S d ξ hi]; exact continuous_apply (⟨i, hi⟩ : S)
  · rw [show (fun ξ ↦ piExtend S d ξ i) = fun _ ↦ d i from
      funext fun ξ ↦ piExtend_of_notMem S d ξ hi]; exact continuous_const

/-- Measurability of `piExtend S d : (S → α) → (ι → α)`. -/
theorem measurable_piExtend [MeasurableSpace α] (S : Set ι) (d : ι → α) :
    Measurable (piExtend S d) := by
  refine Measurable.of_eval fun i ↦ ?_
  by_cases hi : i ∈ S
  · rw [show (fun ξ ↦ piExtend S d ξ i) = fun ξ ↦ ξ ⟨i, hi⟩ from
      funext fun ξ ↦ piExtend_of_mem S d ξ hi]; exact measurable_pi_apply (⟨i, hi⟩ : S)
  · rw [show (fun ξ ↦ piExtend S d ξ i) = fun _ ↦ d i from
      funext fun ξ ↦ piExtend_of_notMem S d ξ hi]; exact measurable_const

/-- Restriction of `A ⊆ (ι → α)` to `S → α` along default profile `d`. -/
def piRestrict (A : Set (ι → α)) (S : Set ι) (d : ι → α) : Set (S → α) :=
  {ξ | piExtend S d ξ ∈ A}

/-- Definitional expansion of `piRestrict`. -/
theorem piRestrict_def (A : Set (ι → α)) (S : Set ι) (d : ι → α) :
    piRestrict A S d = {ξ | piExtend S d ξ ∈ A} := rfl

/-- Membership characterization of `piRestrict A S d`. -/
@[simp, grind =]
theorem mem_piRestrict {A : Set (ι → α)} {S : Set ι} {d : ι → α} {ξ : S → α} :
    ξ ∈ piRestrict A S d ↔ piExtend S d ξ ∈ A := Iff.rfl

/-- Preimage reconstruction: if `A` depends only on `S`, then
`S.domRestrict ⁻¹' piRestrict A S d = A`. -/
theorem preimage_domRestrict_piRestrict {A : Set (ι → α)} {S : Set ι} (hA : piDependsOn A S)
    (d : ι → α) : S.domRestrict ⁻¹' piRestrict A S d = A := by
  ext ω
  exact hA (piExtend S d (S.domRestrict ω)) ω fun i hi ↦ by simp [Set.domRestrict_apply, hi]

/-- Restriction preserves `IsUpperSet`. -/
theorem _root_.IsUpperSet.piRestrict [Preorder α] {A : Set (ι → α)} (hA : IsUpperSet A)
    (S : Set ι) (d : ι → α) : IsUpperSet (piRestrict A S d) := fun _ _ hle hξ ↦
  hA (fun i ↦ by by_cases hi : i ∈ S <;> [simp [hi, hle ⟨i, hi⟩]; simp [hi]]) hξ

/-- Restriction preserves `IsLowerSet`. -/
theorem _root_.IsLowerSet.piRestrict [Preorder α] {A : Set (ι → α)} (hA : IsLowerSet A)
    (S : Set ι) (d : ι → α) : IsLowerSet (piRestrict A S d) := fun _ _ hle hξ ↦
  hA (fun i ↦ by by_cases hi : i ∈ S <;> [simp [hi, hle ⟨i, hi⟩]; simp [hi]]) hξ

/-- Restriction preserves closedness in the product topology. -/
theorem isClosed_piRestrict [TopologicalSpace α] {A : Set (ι → α)} (hA : IsClosed A)
    (S : Set ι) (d : ι → α) : IsClosed (piRestrict A S d) :=
  hA.preimage (continuous_piExtend S d)

/-- Restriction preserves measurability in the product σ-algebra. -/
theorem measurableSet_piRestrict [MeasurableSpace α] {A : Set (ι → α)} (hA : MeasurableSet A)
    (S : Set ι) (d : ι → α) : MeasurableSet (piRestrict A S d) :=
  hA.preimage (measurable_piExtend S d)

/-- Localization of `piDisjointOccur`: when `A` and `B` both depend only on `S`,
`piDisjointOccur A B` pulls back from the restricted events on `S → α`. -/
theorem piDisjointOccur_eq_preimage_domRestrict {A B : Set (ι → α)} {S : Set ι}
    (hA : piDependsOn A S) (hB : piDependsOn B S) (d : ι → α) :
    piDisjointOccur A B =
      S.domRestrict ⁻¹' piDisjointOccur (piRestrict A S d) (piRestrict B S d) := by
  ext ω
  simp only [Set.mem_preimage, mem_piDisjointOccur]
  refine ⟨fun ⟨K₀, L₀, hKL₀, hKA, hLB⟩ ↦ ?_, fun ⟨K', L', hKL', hKA', hLB'⟩ ↦ ?_⟩
  · refine ⟨Subtype.val ⁻¹' K₀, Subtype.val ⁻¹' L₀, hKL₀.preimage Subtype.val,
      fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
    · have hmem : piOverride (piExtend S d ξ) ω S ∈ A := hKA fun i hi ↦ by
        by_cases hiS : i ∈ S
        · simp [hiS, hξ ⟨i, hiS⟩ hi]
        · simp [hiS]
      exact (hA _ _ fun i hiS ↦ by simp [hiS]).mpr hmem
    · have hmem : piOverride (piExtend S d ξ) ω S ∈ B := hLB fun i hi ↦ by
        by_cases hiS : i ∈ S
        · simp [hiS, hξ ⟨i, hiS⟩ hi]
        · simp [hiS]
      exact (hB _ _ fun i hiS ↦ by simp [hiS]).mpr hmem
  · refine ⟨Subtype.val '' K', Subtype.val '' L',
      Set.disjoint_left.mpr fun _ ⟨a, haK, ha⟩ ⟨b, hbL, hb⟩ ↦
        hKL'.notMem_of_mem_left haK (Subtype.val_injective (ha.trans hb.symm) ▸ hbL),
      fun ω' hω' ↦ ?_, fun ω' hω' ↦ ?_⟩
    · have hsub : S.domRestrict ω' ∈ piRestrict A S d :=
        hKA' fun ⟨i, hiS⟩ hiK' ↦ hω' i ⟨⟨i, hiS⟩, hiK', rfl⟩
      exact (hA _ _ fun i hiS ↦ by simp [hiS]).mp hsub
    · have hsub : S.domRestrict ω' ∈ piRestrict B S d :=
        hLB' fun ⟨i, hiS⟩ hiL' ↦ hω' i ⟨⟨i, hiS⟩, hiL', rfl⟩
      exact (hB _ _ fun i hiS ↦ by simp [hiS]).mp hsub

/-- Localization of `piDisjointOccurFin`: when every `A r` depends only on `S`, so does
`piDisjointOccurFin m A` (with exact restricted pullback identity). -/
theorem piDisjointOccurFin_eq_preimage_domRestrict :
    ∀ {m : ℕ} {A : Fin m → Set (ι → α)} {S : Set ι},
      (∀ r, piDependsOn (A r) S) → ∀ d : ι → α,
      piDependsOn (piDisjointOccurFin m A) S ∧
        piDisjointOccurFin m A =
          S.domRestrict ⁻¹' piDisjointOccurFin m (fun r ↦ piRestrict (A r) S d)
  | 0, _, S, _, _ => ⟨fun _ _ _ ↦ Iff.rfl, by simp⟩
  | 1, A, S, hA, d => ⟨hA 0, by simpa using (preimage_domRestrict_piRestrict (hA 0) d).symm⟩
  | m + 2, A, S, hA, d => by
    obtain ⟨hdep_pre, hpre_eq⟩ := piDisjointOccurFin_eq_preimage_domRestrict
      (fun r : Fin (m + 1) ↦ hA r.castSucc) d
    have hloc := piDisjointOccur_eq_preimage_domRestrict hdep_pre (hA (Fin.last (m + 1))) d
    have hpre_rest : piRestrict (piDisjointOccurFin (m + 1) (fun r ↦ A r.castSucc)) S d =
        piDisjointOccurFin (m + 1) (fun r ↦ piRestrict (A r.castSucc) S d) := by
      ext ξ
      rw [mem_piRestrict]
      have hdom : S.domRestrict (piExtend S d ξ) = ξ := by
        ext ⟨i, hiS⟩; simp [Set.domRestrict_apply, hiS]
      rw [hpre_eq, Set.mem_preimage, hdom]
    have hEq : piDisjointOccurFin (m + 2) A =
        S.domRestrict ⁻¹' piDisjointOccurFin (m + 2) (fun r ↦ piRestrict (A r) S d) := by
      rw [piDisjointOccurFin_succ_succ, piDisjointOccurFin_succ_succ, hloc, ← hpre_rest]
    refine ⟨fun ω ω' hωω' ↦ ?_, hEq⟩
    rw [hEq, Set.mem_preimage, Set.mem_preimage]
    have hdom_eq : S.domRestrict ω = S.domRestrict ω' := by
      ext ⟨i, hiS⟩; exact hωω' i hiS
    rw [hdom_eq]

private lemma measure_infinitePi_preimage_domRestrict [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] (S : Finset ι)
    {E : Set (↥(S : Set ι) → α)} (hmE : MeasurableSet E) :
    Measure.infinitePi μ ((S : Set ι).domRestrict ⁻¹' E) =
      Measure.pi (fun i : ↥(S : Set ι) ↦ μ i) E := by
  rw [← Measure.map_apply (Set.measurable_restrict (S : Set ι)) hmE,
    Measure.infinitePi_map_restrict', Measure.infinitePi_eq_pi]

private lemma measureReal_infinitePi_preimage_domRestrict [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] (S : Finset ι)
    {E : Set (↥(S : Set ι) → α)} (hmE : MeasurableSet E) :
    (Measure.infinitePi μ).real ((S : Set ι).domRestrict ⁻¹' E) =
      (Measure.pi (fun i : ↥(S : Set ι) ↦ μ i)).real E := by
  simp only [measureReal_def, measure_infinitePi_preimage_domRestrict μ S hmE]

end ProductDisjointOccurrence

/-! ### 2. Real van den Berg–Kesten Inequality via Quantile Dyadic Approximation -/

section RealBK

private def bitSum : ∀ k : ℕ, (Fin k → Bool) → ℕ
  | 0, _ => 0
  | k + 1, b => (if b 0 then 2 ^ k else 0) + bitSum k (fun r ↦ b r.succ)

private lemma bitSum_lt_two_pow : ∀ (k : ℕ) (b : Fin k → Bool), bitSum k b < 2 ^ k
  | 0, _ => by simp [bitSum]
  | k + 1, b => by
    have ih := bitSum_lt_two_pow k (fun r ↦ b r.succ)
    cases h0 : b 0 <;> simp only [bitSum, h0, Bool.false_eq_true, ↓reduceIte, zero_add] <;>
      rw [pow_succ'] <;> omega

private lemma bitSum_mono : ∀ (k : ℕ), Monotone (bitSum k)
  | 0, _, _, _ => le_rfl
  | k + 1, b, b', hle => by
    have ih := bitSum_mono k (fun r ↦ hle r.succ)
    have h0 := hle 0
    cases hb : b 0 <;> cases hb' : b' 0 <;>
      simp only [bitSum, hb, hb', Bool.false_eq_true, ↓reduceIte, zero_add]
    · exact ih
    · exact ih.trans (Nat.le_add_left _ _)
    · exact absurd (hb ▸ hb' ▸ h0) (by decide : ¬ (true : Bool) ≤ false)
    · exact Nat.add_le_add_left ih _

private lemma bitSum_injective : ∀ (k : ℕ), Function.Injective (bitSum k)
  | 0, b, b', _ => by ext i; exact i.elim0
  | k + 1, b, b', heq => by
    have h1 := bitSum_lt_two_pow k (fun r ↦ b r.succ)
    have h2 := bitSum_lt_two_pow k (fun r ↦ b' r.succ)
    simp only [bitSum] at heq
    have h0 : b 0 = b' 0 := by
      cases hb : b 0 <;> cases hb' : b' 0 <;> simp only [hb, hb', ↓reduceIte,
        Bool.false_eq_true] at heq <;> first | rfl | omega
    have htail : bitSum k (fun r ↦ b r.succ) = bitSum k (fun r ↦ b' r.succ) := by
      cases hb : b 0 <;> simp_all
    have htail_eq := bitSum_injective k htail
    ext i
    refine Fin.cases h0 (fun r ↦ congrFun htail_eq r) i

private noncomputable def bitEquiv (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) :=
  Equiv.ofBijective (fun b ↦ ⟨bitSum k b, bitSum_lt_two_pow k b⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ bitSum_injective k (Fin.mk.inj h), by simp⟩)

private lemma bitSum_bitEquiv_symm (k : ℕ) (n : Fin (2 ^ k)) :
    bitSum k ((bitEquiv k).symm n) = n.1 :=
  congrArg Fin.val ((bitEquiv k).apply_symm_apply n)

private noncomputable def dyadCell (k : ℕ) (u : ℝ) : Fin k → Bool :=
  (bitEquiv k).symm ⟨min ⌊(2 : ℝ) ^ k * u⌋₊ (2 ^ k - 1),
    lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (pow_pos (by decide) k) Nat.one_pos)⟩

private lemma measurable_dyadCell (k : ℕ) : Measurable (dyadCell k) := by
  have hnat : Measurable fun u : ℝ ↦ min ⌊(2 : ℝ) ^ k * u⌋₊ (2 ^ k - 1) :=
    ((Monotone.measurable fun _ _ h ↦ Nat.floor_mono h).comp
      (measurable_const.mul measurable_id)).min measurable_const
  intro s _
  have hpre : (dyadCell k) ⁻¹' s =
      (fun u : ℝ ↦ min ⌊(2 : ℝ) ^ k * u⌋₊ (2 ^ k - 1)) ⁻¹'
        (Fin.val '' ((bitEquiv k) '' s)) := by
    ext u
    simp only [Set.mem_preimage, dyadCell, Set.mem_image]
    refine ⟨fun hu ↦ ⟨_, ⟨_, hu, (bitEquiv k).apply_symm_apply _⟩, rfl⟩, ?_⟩
    rintro ⟨_, ⟨b, hb, rfl⟩, hval⟩
    rwa [show ((⟨min ⌊(2 : ℝ) ^ k * u⌋₊ (2 ^ k - 1), _⟩ : Fin (2 ^ k))) = bitEquiv k b
      from Fin.ext hval.symm, (bitEquiv k).symm_apply_apply]
  rw [hpre]
  exact hnat (Set.Countable.measurableSet (Set.to_countable _))

private lemma bitSum_dyadCell {k : ℕ} {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) :
    bitSum k (dyadCell k u) = ⌊(2 : ℝ) ^ k * u⌋₊ := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hfl : ⌊(2 : ℝ) ^ k * u⌋₊ < 2 ^ k := by
    refine (Nat.floor_lt (mul_nonneg h2pos.le hu)).mpr ?_
    simpa [Nat.cast_pow] using mul_lt_mul_of_pos_left hu1 h2pos
  have hmin : min ⌊(2 : ℝ) ^ k * u⌋₊ (2 ^ k - 1) = ⌊(2 : ℝ) ^ k * u⌋₊ :=
    min_eq_left (Nat.le_sub_one_of_lt hfl)
  simpa [dyadCell, hmin] using bitSum_bitEquiv_symm k
    ⟨min ⌊(2 : ℝ) ^ k * u⌋₊ (2 ^ k - 1),
      lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (pow_pos (by decide) k) Nat.one_pos)⟩

private noncomputable def dyadUpper (k : ℕ) (b : Fin k → Bool) : ℝ :=
  min (((bitSum k b : ℝ) + 1) / (2 : ℝ) ^ k) (1 - (2 : ℝ)⁻¹ ^ (k + 1))

private lemma dyadUpper_mono (k : ℕ) : Monotone (dyadUpper k) :=
  fun _ _ hle ↦ min_le_min (by gcongr; exact bitSum_mono k hle) le_rfl

private lemma dyadUpper_mem_Ioo (k : ℕ) (b : Fin (k + 1) → Bool) :
    dyadUpper (k + 1) b ∈ Ioo (0 : ℝ) 1 := by
  have h1 : (0 : ℝ) < ((bitSum (k + 1) b : ℝ) + 1) / (2 : ℝ) ^ (k + 1) := by positivity
  have hpow : (2 : ℝ)⁻¹ ^ (k + 2) ≤ 1 / 4 := by
    calc (2 : ℝ)⁻¹ ^ (k + 2) ≤ (2 : ℝ)⁻¹ ^ 2 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_left 2 k)
      _ = 1 / 4 := by norm_num
  have h2 : (0 : ℝ) < 1 - (2 : ℝ)⁻¹ ^ (k + 2) := by linarith
  have h3 : (2 : ℝ)⁻¹ ^ (k + 2) > 0 := by positivity
  exact ⟨lt_min h1 h2, lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩

private lemma lt_dyadUpper_dyadCell {k : ℕ} {u : ℝ} (hu : u ∈ Ioo 0 (1 - (2 : ℝ)⁻¹ ^ k)) :
    u < dyadUpper (k + 1) (dyadCell (k + 1) u) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hlt1 : u < 1 := hu.2.trans_le (sub_le_self 1 (by positivity))
  have hsum : bitSum (k + 1) (dyadCell (k + 1) u) = ⌊(2 : ℝ) ^ (k + 1) * u⌋₊ :=
    bitSum_dyadCell hu.1.le hlt1
  have hlt_frac : u < ((bitSum (k + 1) (dyadCell (k + 1) u) : ℝ) + 1) / (2 : ℝ) ^ (k + 1) := by
    rw [hsum, lt_div_iff₀ h2pos, mul_comm u]
    exact Nat.lt_floor_add_one _
  have hpow_le : (2 : ℝ)⁻¹ ^ (k + 2) ≤ (2 : ℝ)⁻¹ ^ k :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  exact lt_min hlt_frac (lt_of_lt_of_le hu.2 (sub_le_sub_left hpow_le 1))

private lemma dyadUpper_dyadCell_le_add {k : ℕ} {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) :
    dyadUpper (k + 1) (dyadCell (k + 1) u) ≤ u + (2 : ℝ)⁻¹ ^ (k + 1) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hsum : bitSum (k + 1) (dyadCell (k + 1) u) = ⌊(2 : ℝ) ^ (k + 1) * u⌋₊ :=
    bitSum_dyadCell hu hu1
  refine (min_le_left _ _).trans ?_
  rw [hsum, div_le_iff₀ h2pos]
  calc (⌊(2 : ℝ) ^ (k + 1) * u⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) * u + 1 := by
        linarith [Nat.floor_le (mul_nonneg h2pos.le hu)]
    _ = (u + (2 : ℝ)⁻¹ ^ (k + 1)) * (2 : ℝ) ^ (k + 1) := by
        rw [add_mul, inv_pow, inv_mul_cancel₀ h2pos.ne', mul_comm u]

private lemma map_dyadCell_volume_Ioo (k : ℕ) :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (dyadCell k) =
      bernoulliHomMeasure (Fin k) ⟨1 / 2, by norm_num, by norm_num⟩ := by
  classical
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.map_apply (measurable_dyadCell k) (measurableSet_singleton b),
    Measure.restrict_apply (measurable_dyadCell k (measurableSet_singleton b))]
  set m : ℕ := bitSum k b
  have hm_lt : m < 2 ^ k := bitSum_lt_two_pow k b
  have hpre : dyadCell k ⁻¹' {b} ∩ Ioo (0 : ℝ) 1 =
      Ico ((m : ℝ) / (2 : ℝ) ^ k) (((m : ℝ) + 1) / (2 : ℝ) ^ k) ∩ Ioo (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioo,
      Set.mem_Ico]
    refine ⟨fun ⟨hcell, hu0, hu1⟩ ↦ ?_, fun ⟨⟨hlo, hhi⟩, hu0, hu1⟩ ↦ ?_⟩
    · have heqm : ⌊(2 : ℝ) ^ k * u⌋₊ = m := by
        rw [← bitSum_dyadCell hu0.le hu1, hcell]
      refine ⟨⟨?_, ?_⟩, hu0, hu1⟩
      · rw [div_le_iff₀ h2pos, mul_comm u, ← heqm]
        exact Nat.floor_le (mul_nonneg h2pos.le hu0.le)
      · rw [lt_div_iff₀ h2pos, mul_comm u, ← heqm]
        exact Nat.lt_floor_add_one _
    · have hfl : ⌊(2 : ℝ) ^ k * u⌋₊ = m := by
        rw [Nat.floor_eq_iff (mul_nonneg h2pos.le hu0.le)]
        exact ⟨by rw [mul_comm, ← div_le_iff₀ h2pos]; exact hlo,
          by rw [mul_comm, ← lt_div_iff₀ h2pos]; exact hhi⟩
      refine ⟨?_, hu0, hu1⟩
      have hmin : min ⌊(2 : ℝ) ^ k * u⌋₊ (2 ^ k - 1) = m := by
        rw [hfl]; exact min_eq_left (Nat.le_sub_one_of_lt hm_lt)
      dsimp [dyadCell]
      simp only [hmin]
      exact (bitEquiv k).symm_apply_eq.mpr (Fin.ext rfl)
  rw [hpre]
  have hsub : Ioo (0 : ℝ) 1 ∩ Ico ((m : ℝ) / (2 : ℝ) ^ k) (((m : ℝ) + 1) / (2 : ℝ) ^ k) =
      Ico ((m : ℝ) / (2 : ℝ) ^ k) (((m : ℝ) + 1) / (2 : ℝ) ^ k) \ {(0 : ℝ)} := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ico, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨hu0, hu1⟩, hlo, hhi⟩ ↦ ⟨⟨hlo, hhi⟩, hu0.ne'⟩,
      fun ⟨⟨hlo, hhi⟩, hu0⟩ ↦ ⟨⟨?_, ?_⟩, hlo, hhi⟩⟩
    · exact lt_of_le_of_ne (le_trans (by positivity) hlo) (Ne.symm hu0)
    · have hm1 : ((m : ℝ) + 1) / (2 : ℝ) ^ k ≤ 1 := by
        rw [div_le_one h2pos]
        exact_mod_cast (Nat.succ_le_of_lt hm_lt)
      exact hhi.trans_le hm1
  rw [Set.inter_comm, hsub, measure_sdiff_null (measure_singleton 0), Real.volume_Ico]
  have hlen : ((m : ℝ) + 1) / (2 : ℝ) ^ k - (m : ℝ) / (2 : ℝ) ^ k = (2 : ℝ)⁻¹ ^ k := by
    rw [← sub_div, add_sub_cancel_left, one_div, inv_pow]
  rw [hlen, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos,
    ENNReal.ofReal_ofNat, bernoulliHomMeasure_def, bernoulliProdMeasure_singleton]
  have hfac (b' : Bool) :
      (if b' then (unitInterval.toNNReal half : ℝ≥0∞)
        else (unitInterval.toNNReal (unitInterval.symm half) : ℝ≥0∞)) = (2⁻¹ : ℝ≥0∞) := by
    cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
      dsimp only [half]
      rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
    · rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
      dsimp only [half]
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [Finset.prod_congr rfl fun i _ ↦ hfac (b i), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private lemma ae_continuousAt_quantile_Ioo (μ : Measure ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), t ∈ Ioo (0 : ℝ) 1 ∧ ContinuousAt μ.quantile t := by
  have hc : Set.Countable {t ∈ Ioo (0 : ℝ) 1 | ¬ ContinuousWithinAt μ.quantile (Ioo 0 1) t} :=
    (Measure.monotoneOn_quantile μ).countable_not_continuousWithinAt
  have hm : volume.restrict (Ioo (0 : ℝ) 1)
      {t ∈ Ioo (0 : ℝ) 1 | ¬ ContinuousWithinAt μ.quantile (Ioo 0 1) t} = 0 :=
    le_bot_iff.mp ((Measure.restrict_le_self _).trans_eq (hc.measure_zero volume))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, compl_mem_ae_iff.mpr hm] with t ht hct
  refine ⟨ht, ?_⟩
  have hcw : ContinuousWithinAt μ.quantile (Ioo 0 1) t := by
    by_contra hnot
    exact hct ⟨ht, hnot⟩
  exact hcw.continuousAt (isOpen_Ioo.mem_nhds ht)

/-- **Real van den Berg–Kesten (BK) inequality** (`ℝ≥0∞`-valued) on a finite index set: for any
family `μ : ι → Measure ℝ` of probability measures and any two closed increasing events `A, B ⊆
(ι → ℝ)`, `Measure.pi μ (piDisjointOccur A B) ≤ Measure.pi μ A * Measure.pi μ B`. -/
theorem measure_pi_piDisjointOccur_le {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {A B : Set (ι → ℝ)} (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hAc : IsClosed A) (hBc : IsClosed B) :
    Measure.pi μ (piDisjointOccur A B) ≤ Measure.pi μ A * Measure.pi μ B := by
  classical
  let U : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hU : IsProbabilityMeasure U := ⟨by simp [U]⟩
  let P_U : Measure (ι → ℝ) := Measure.pi (fun _ : ι ↦ U)
  let Q : (ι → ℝ) → (ι → ℝ) := fun u i ↦ (μ i).quantile (u i)
  have hQ_meas : Measurable Q := Measurable.of_eval fun i ↦
    (Measure.measurable_quantile (μ i)).comp (measurable_pi_apply i)
  have hQ_map : P_U.map Q = Measure.pi μ := by
    have heq := Measure.pi_map_pi (μ := fun _ : ι ↦ U)
      (f := fun i u ↦ (μ i).quantile u) (fun i ↦ (Measure.measurable_quantile (μ i)).aemeasurable)
    have hmar : (fun i ↦ U.map (μ i).quantile) = μ := by
      ext i s _; rw [Measure.map_quantile_volume_Ioo]
    simpa [Q, P_U, U, hmar] using heq
  have h_eval_Q : ∀ E : Set (ι → ℝ), MeasurableSet E → Measure.pi μ E = P_U (Q ⁻¹' E) :=
    fun E hmE ↦ by rw [← hQ_map, Measure.map_apply hQ_meas hmE]
  have hbound_k : ∀ k : ℕ,
      Measure.pi μ (piDisjointOccur A B) ≤
        (Fintype.card ι : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ k +
          (P_U {u | (fun i ↦ (μ i).quantile (dyadUpper (k + 1) (dyadCell (k + 1) (u i)))) ∈ A}) *
          (P_U {u | (fun i ↦ (μ i).quantile (dyadUpper (k + 1) (dyadCell (k + 1) (u i)))) ∈ B}) :=
    fun k ↦ by
    let τ : (ι → ℝ) → (ι × Fin (k + 1) → Bool) := fun u (i, r) ↦ dyadCell (k + 1) (u i) r
    have hτ_meas : Measurable τ := Measurable.of_eval fun (i, r) ↦
      (measurable_pi_apply r).comp ((measurable_dyadCell (k + 1)).comp (measurable_pi_apply i))
    let f : (ι × Fin (k + 1) → Bool) → (ι → ℝ) :=
      fun β i ↦ (μ i).quantile (dyadUpper (k + 1) (fun r ↦ β (i, r)))
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have hτ_map : P_U.map τ = bernoulliHomMeasure (ι × Fin (k + 1)) half := by
      let ψ : (ι → (Fin (k + 1) → Bool)) ≃ᵐ (ι × Fin (k + 1) → Bool) :=
        { toEquiv := (Equiv.curry ι (Fin (k + 1)) Bool).symm
          measurable_toFun := Measurable.of_eval fun ⟨i, r⟩ ↦
            (measurable_pi_apply r).comp (measurable_pi_apply i)
          measurable_invFun := Measurable.of_eval fun i ↦ Measurable.of_eval fun r ↦
            measurable_pi_apply (i, r) }
      let ccell : (ι → ℝ) → (ι → Fin (k + 1) → Bool) := fun u i ↦ dyadCell (k + 1) (u i)
      have hcell_meas : Measurable ccell :=
        Measurable.of_eval fun i ↦ (measurable_dyadCell (k + 1)).comp (measurable_pi_apply i)
      have hcomp : τ = ψ ∘ ccell := by ext u ⟨i, r⟩; rfl
      rw [hcomp, ← Measure.map_map ψ.measurable hcell_meas]
      have hcell_one : U.map (dyadCell (k + 1)) = bernoulliHomMeasure (Fin (k + 1)) half :=
        map_dyadCell_volume_Ioo (k + 1)
      have hpi_cell : P_U.map ccell =
          Measure.pi (fun _ : ι ↦ bernoulliHomMeasure (Fin (k + 1)) half) := by
        rw [Measure.pi_map_pi (μ := fun _ : ι ↦ U) (f := fun _ u ↦ dyadCell (k + 1) u)
          fun _ ↦ (measurable_dyadCell (k + 1)).aemeasurable]
        simp only [hcell_one]
      rw [hpi_cell]
      refine Measure.ext_of_singleton fun β ↦ ?_
      rw [Measure.map_apply ψ.measurable (measurableSet_singleton β),
        show ψ ⁻¹' {β} = {fun i r ↦ β (i, r)} by ext g; simp [ψ, funext_iff],
        Measure.pi_singleton]
      conv_rhs =>
        rw [bernoulliHomMeasure_def, bernoulliProdMeasure_singleton, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [bernoulliHomMeasure_def, bernoulliProdMeasure_singleton]
    have hf_mono : Monotone f := fun β β' hle i ↦ Measure.monotoneOn_quantile (μ i)
      (dyadUpper_mem_Ioo k _) (dyadUpper_mem_Ioo k _) (dyadUpper_mono (k + 1) fun r ↦ hle (i, r))
    let Ak : Set (ι × Fin (k + 1) → Bool) := f ⁻¹' A
    let Bk : Set (ι × Fin (k + 1) → Bool) := f ⁻¹' B
    have hbk_bool := bernoulliHomMeasure_disjointOccur_le half (hA.preimage hf_mono)
      (hB.preimage hf_mono)
    let good : Set (ι → ℝ) := {u | ∀ i, u i ∈ Ioo 0 (1 - (2 : ℝ)⁻¹ ^ k)}
    have hgood_sub : Q ⁻¹' piDisjointOccur A B ∩ good ⊆ τ ⁻¹' disjointOccur Ak Bk := by
      intro u ⟨hu_box, hu_good⟩
      rw [Set.mem_preimage, ← piDisjointOccur_bool_eq_disjointOccur, mem_piDisjointOccur]
      obtain ⟨K, L, hKL, hKA, hLB⟩ := hu_box
      have hle_side : ∀ {M : Set ι} {β : ι × Fin (k + 1) → Bool},
          β ∈ piCylinderFiber (τ u) (M ×ˢ Set.univ) → piOverride (Q u) (f β) M ≤ f β := by
        intro M β hβ i
        by_cases hiM : i ∈ M
        · rw [piOverride_of_mem _ _ hiM]
          have hbi : (fun r ↦ β (i, r)) = dyadCell (k + 1) (u i) :=
            funext fun r ↦ hβ (i, r) ⟨hiM, Set.mem_univ r⟩
          dsimp [Q, f]
          rw [hbi]
          exact Measure.monotoneOn_quantile (μ i)
            ⟨(hu_good i).1, (hu_good i).2.trans_le (sub_le_self 1 (by positivity))⟩
            (dyadUpper_mem_Ioo k _) (lt_dyadUpper_dyadCell (hu_good i)).le
        · rw [piOverride_of_notMem _ _ hiM]
      exact ⟨K ×ˢ Set.univ, L ×ˢ Set.univ, Set.disjoint_prod.mpr (Or.inl hKL),
        fun β hβ ↦ hA (hle_side hβ) (hKA (piOverride_mem_piCylinderFiber (Q u) (f β) K)),
        fun β hβ ↦ hB (hle_side hβ) (hLB (piOverride_mem_piCylinderFiber (Q u) (f β) L))⟩
    have hgood_compl : P_U goodᶜ ≤ (Fintype.card ι : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ k := by
      have hcompl_eq : goodᶜ =
          ⋃ i ∈ Finset.univ, Function.eval i ⁻¹' (Ioo (0 : ℝ) (1 - (2 : ℝ)⁻¹ ^ k))ᶜ := by
        ext u; simp [good]
      rw [hcompl_eq]
      refine (measure_biUnion_finset_le _ _).trans ?_
      have hterm (i : ι) :
          P_U (Function.eval i ⁻¹' (Ioo (0 : ℝ) (1 - (2 : ℝ)⁻¹ ^ k))ᶜ) ≤
            (2⁻¹ : ℝ≥0∞) ^ k := by
        rw [← Measure.map_apply (measurable_pi_apply i) measurableSet_Ioo.compl,
          (measurePreserving_eval (fun _ : ι ↦ U) i).map_eq,
          Measure.restrict_apply measurableSet_Ioo.compl]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have hsub_eq : (Ioo (0 : ℝ) (1 - (2 : ℝ)⁻¹ ^ k))ᶜ ∩ Ioo (0 : ℝ) 1 =
              Ico (1 - (2 : ℝ)⁻¹ ^ k) 1 := by
            have hpow1 : (2 : ℝ)⁻¹ ^ k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hk0
            ext x
            simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ioo, Set.mem_Ico,
              not_and_or, not_lt]
            exact ⟨fun ⟨h1, hx0, hx1⟩ ↦ ⟨h1.elim (absurd hx0 ∘ not_lt.mpr) id, hx1⟩,
              fun ⟨hge, hx1⟩ ↦ ⟨Or.inr hge, ⟨lt_of_lt_of_le (sub_pos.mpr hpow1) hge, hx1⟩⟩⟩
          rw [hsub_eq, Real.volume_Ico, sub_sub_cancel, ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp)
    have hsplit : P_U (Q ⁻¹' piDisjointOccur A B) ≤
        P_U goodᶜ + P_U (Q ⁻¹' piDisjointOccur A B ∩ good) :=
      (measure_mono fun u hu ↦ by by_cases hg : u ∈ good <;> simp [hg, hu]).trans
        (measure_union_le _ _)
    have h_pre_τ : ∀ E : Set (ι → ℝ),
        bernoulliHomMeasure (ι × Fin (k + 1)) half (f ⁻¹' E) =
          P_U {u | (fun i ↦ (μ i).quantile (dyadUpper (k + 1) (dyadCell (k + 1) (u i)))) ∈ E} :=
      fun E ↦ by
        rw [← hτ_map, Measure.map_apply hτ_meas (Set.Countable.measurableSet (Set.to_countable _))]
        rfl
    calc Measure.pi μ (piDisjointOccur A B)
          = P_U (Q ⁻¹' piDisjointOccur A B) := h_eval_Q _ (measurableSet_piDisjointOccur hAc hBc)
      _ ≤ P_U goodᶜ + P_U (τ ⁻¹' disjointOccur Ak Bk) := hsplit.trans (by gcongr)
      _ = P_U goodᶜ + bernoulliHomMeasure (ι × Fin (k + 1)) half (disjointOccur Ak Bk) := by
            rw [← hτ_map, Measure.map_apply hτ_meas
              (Set.Countable.measurableSet (Set.to_countable _))]
      _ ≤ (Fintype.card ι : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ k +
            bernoulliHomMeasure (ι × Fin (k + 1)) half Ak *
              bernoulliHomMeasure (ι × Fin (k + 1)) half Bk := add_le_add hgood_compl hbk_bool
      _ = _ := by rw [h_pre_τ A, h_pre_τ B]
  let x : ℕ → (ι → ℝ) → (ι → ℝ) :=
    fun k u i ↦ (μ i).quantile (dyadUpper (k + 1) (dyadCell (k + 1) (u i)))
  have hx_meas : ∀ k, Measurable (x k) := fun k ↦
    Measurable.of_eval fun i ↦
      ((measurable_of_countable (fun b ↦ (μ i).quantile (dyadUpper (k + 1) b))).comp
        (measurable_dyadCell (k + 1))).comp (measurable_pi_apply i)
  have hx_tend : ∀ᵐ u ∂P_U, Tendsto (fun k ↦ x k u) atTop (nhds (Q u)) := by
    have hcoord : ∀ i : ι, ∀ᵐ u ∂P_U, u i ∈ Ioo (0 : ℝ) 1 ∧ ContinuousAt (μ i).quantile (u i) :=
      fun i ↦ (measurePreserving_eval (fun _ : ι ↦ U) i).quasiMeasurePreserving.ae
        (ae_continuousAt_quantile_Ioo (μ i))
    filter_upwards [ae_all_iff.mpr hcoord] with u hu
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    obtain ⟨hui, hcont⟩ := hu i
    have hpow0 : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hpow1 : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) atTop (nhds 0) :=
      hpow0.comp (tendsto_add_atTop_nat 1)
    have hev_lt : ∀ᶠ k in atTop, (2 : ℝ)⁻¹ ^ k < 1 - u i :=
      hpow0.eventually (eventually_lt_nhds (sub_pos.mpr hui.2))
    have harg_tend : Tendsto (fun k ↦ dyadUpper (k + 1) (dyadCell (k + 1) (u i))) atTop
        (nhds (u i)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hpow1.const_add (u i)) ?_ ?_
      · filter_upwards [hev_lt] with k hk
        exact (lt_dyadUpper_dyadCell ⟨hui.1, by linarith [hk]⟩).le
      · filter_upwards with k
        simpa [inv_pow] using dyadUpper_dyadCell_le_add hui.1.le hui.2
    exact hcont.tendsto.comp harg_tend
  have hlimsup_event : ∀ (E : Set (ι → ℝ)), IsClosed E →
      limsup (fun k ↦ P_U {u | x k u ∈ E}) atTop ≤ Measure.pi μ E := by
    intro E hEc
    have hind_eq (k : ℕ) :
        P_U {u | x k u ∈ E} = ∫⁻ u, E.indicator (1 : (ι → ℝ) → ℝ≥0∞) (x k u) ∂P_U := by
      rw [show {u | x k u ∈ E} = x k ⁻¹' E from rfl,
        ← lintegral_indicator_one ((hx_meas k) hEc.measurableSet)]; rfl
    simp_rw [hind_eq]
    calc limsup (fun k ↦ ∫⁻ u, E.indicator (1 : (ι → ℝ) → ℝ≥0∞) (x k u) ∂P_U) atTop
          ≤ ∫⁻ u, limsup (fun k ↦ E.indicator (1 : (ι → ℝ) → ℝ≥0∞) (x k u)) atTop ∂P_U :=
            limsup_lintegral_le (fun _ ↦ 1)
              (fun k ↦ (measurable_one.indicator hEc.measurableSet).comp (hx_meas k))
              (fun k ↦ ae_of_all _ fun u ↦ by by_cases h : x k u ∈ E <;> simp [h]) (by simp)
      _ ≤ ∫⁻ u, E.indicator (1 : (ι → ℝ) → ℝ≥0∞) (Q u) ∂P_U := by
            refine lintegral_mono_ae ?_
            filter_upwards [hx_tend] with u htu
            by_cases hQu : Q u ∈ E
            · simp only [hQu, Set.indicator_of_mem, Pi.one_apply]
              exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun k ↦ by
                by_cases h : x k u ∈ E <;> simp [h])
            · simp only [hQu, not_false_eq_true, Set.indicator_of_notMem]
              have hev0 : ∀ᶠ k in atTop, E.indicator (1 : (ι → ℝ) → ℝ≥0∞) (x k u) = 0 :=
                (htu.eventually (hEc.isOpen_compl.mem_nhds hQu)).mono fun k hk ↦ by simp [hk]
              exact le_of_eq (Tendsto.limsup_eq
                (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm)))
      _ = Measure.pi μ E := by
            rw [show (fun u ↦ E.indicator (1 : (ι → ℝ) → ℝ≥0∞) (Q u)) = (Q ⁻¹' E).indicator 1
              from rfl, lintegral_indicator_one (hQ_meas hEc.measurableSet),
              ← h_eval_Q E hEc.measurableSet]
  have hlimA := hlimsup_event A hAc
  have hlimB := hlimsup_event B hBc
  have herr_tend : Tendsto (fun k : ℕ ↦ (Fintype.card ι : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ k)
      atTop (nhds 0) := by
    simpa using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
      (Or.inr (ENNReal.natCast_ne_top (Fintype.card ι)))
  let ε : ℕ → ℝ≥0∞ := fun n ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1)
  have hε_tend : Tendsto ε atTop (nhds 0) :=
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have hle_step : ∀ n : ℕ,
      Measure.pi μ (piDisjointOccur A B) ≤
        ε n + (Measure.pi μ A + ε n) * (Measure.pi μ B + ε n) := by
    intro n
    have hε_pos : 0 < ε n := ENNReal.pow_pos (by norm_num) _
    have hA_lt : Measure.pi μ A < Measure.pi μ A + ε n :=
      ENNReal.lt_add_right (measure_ne_top _ _) hε_pos.ne'
    have hB_lt : Measure.pi μ B < Measure.pi μ B + ε n :=
      ENNReal.lt_add_right (measure_ne_top _ _) hε_pos.ne'
    obtain ⟨k, hkE, hkA, hkB⟩ := ((herr_tend.eventually (eventually_lt_nhds hε_pos)).and
      ((eventually_lt_of_limsup_lt (lt_of_le_of_lt hlimA hA_lt)).and
        (eventually_lt_of_limsup_lt (lt_of_le_of_lt hlimB hB_lt)))).exists
    exact (hbound_k k).trans (add_le_add hkE.le (mul_le_mul' hkA.le hkB.le))
  have hrhs_tend : Tendsto (fun n : ℕ ↦ ε n + (Measure.pi μ A + ε n) * (Measure.pi μ B + ε n))
      atTop (nhds (Measure.pi μ A * Measure.pi μ B)) := by
    have hmul : Tendsto (fun n ↦ (Measure.pi μ A + ε n) * (Measure.pi μ B + ε n))
        atTop (nhds (Measure.pi μ A * Measure.pi μ B)) :=
      ENNReal.Tendsto.mul (by simpa using Tendsto.add tendsto_const_nhds hε_tend)
        (Or.inr (measure_ne_top _ _))
        (by simpa using Tendsto.add tendsto_const_nhds hε_tend) (Or.inr (measure_ne_top _ _))
    simpa using Tendsto.add hε_tend hmul
  exact ge_of_tendsto hrhs_tend (Eventually.of_forall hle_step)

/-- **Real van den Berg–Kesten (BK) inequality** (`ℝ`-valued) on a finite index set. -/
theorem measureReal_pi_piDisjointOccur_le {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {A B : Set (ι → ℝ)} (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hAc : IsClosed A) (hBc : IsClosed B) :
    (Measure.pi μ).real (piDisjointOccur A B) ≤ (Measure.pi μ).real A * (Measure.pi μ).real B := by
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul,
    ENNReal.toReal_le_toReal (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  exact measure_pi_piDisjointOccur_le μ hA hB hAc hBc

/-- **$m$-fold real BK inequality** (`ℝ≥0∞`-valued) on a finite index set for closed increasing
events. -/
theorem measure_pi_piDisjointOccurFin_le {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    ∀ {m : ℕ} {A : Fin m → Set (ι → ℝ)}, (∀ r, IsUpperSet (A r)) → (∀ r, IsClosed (A r)) →
      Measure.pi μ (piDisjointOccurFin m A) ≤ ∏ r : Fin m, Measure.pi μ (A r)
  | 0, _, _, _ => by simp
  | m + 1, A, hA, hAc => by
    rw [piDisjointOccurFin_succ, Fin.prod_univ_castSucc]
    exact (measure_pi_piDisjointOccur_le μ
      (IsUpperSet.piDisjointOccurFin fun r ↦ hA r.castSucc) (hA (Fin.last m))
      (isClosed_piDisjointOccurFin fun r ↦ hAc r.castSucc) (hAc (Fin.last m))).trans
      (mul_le_mul_of_nonneg_right
        (measure_pi_piDisjointOccurFin_le μ (fun r ↦ hA r.castSucc) (fun r ↦ hAc r.castSucc))
        bot_le)

/-- **$m$-fold real BK inequality** (`ℝ`-valued) on a finite index set. -/
theorem measureReal_pi_piDisjointOccurFin_le {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] {m : ℕ} {A : Fin m → Set (ι → ℝ)}
    (hA : ∀ r, IsUpperSet (A r)) (hAc : ∀ r, IsClosed (A r)) :
    (Measure.pi μ).real (piDisjointOccurFin m A) ≤
      ∏ r : Fin m, (Measure.pi μ).real (A r) := by
  simp only [measureReal_def]
  rw [← ENNReal.toReal_prod, ENNReal.toReal_le_toReal (measure_ne_top _ _)
      (ENNReal.prod_ne_top fun r _ ↦ measure_ne_top _ _)]
  exact measure_pi_piDisjointOccurFin_le μ hA hAc

/-- **Real BK inequality on arbitrary product spaces** (`ℝ≥0∞`-valued) under `Measure.infinitePi`,
for closed increasing events depending on a finite coordinate set `S`. -/
theorem measure_infinitePi_piDisjointOccur_le {ι : Type*}
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] {S : Finset ι}
    {A B : Set (ι → ℝ)} (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hAc : IsClosed A) (hBc : IsClosed B)
    (hAd : piDependsOn A (S : Set ι)) (hBd : piDependsOn B (S : Set ι)) :
    Measure.infinitePi μ (piDisjointOccur A B) ≤
      Measure.infinitePi μ A * Measure.infinitePi μ B := by
  let d : ι → ℝ := fun _ ↦ 0
  let AS := piRestrict A (S : Set ι) d
  let BS := piRestrict B (S : Set ι) d
  have hAS_cl : IsClosed AS := isClosed_piRestrict hAc (S : Set ι) d
  have hBS_cl : IsClosed BS := isClosed_piRestrict hBc (S : Set ι) d
  rw [piDisjointOccur_eq_preimage_domRestrict hAd hBd d]
  conv_rhs =>
    rw [← preimage_domRestrict_piRestrict hAd d, ← preimage_domRestrict_piRestrict hBd d]
  change Measure.infinitePi μ ((S : Set ι).domRestrict ⁻¹' piDisjointOccur AS BS) ≤
    Measure.infinitePi μ ((S : Set ι).domRestrict ⁻¹' AS) *
      Measure.infinitePi μ ((S : Set ι).domRestrict ⁻¹' BS)
  rw [measure_infinitePi_preimage_domRestrict μ S (measurableSet_piDisjointOccur hAS_cl hBS_cl),
    measure_infinitePi_preimage_domRestrict μ S hAS_cl.measurableSet,
    measure_infinitePi_preimage_domRestrict μ S hBS_cl.measurableSet]
  exact measure_pi_piDisjointOccur_le (fun i : ↥(S : Set ι) ↦ μ i)
    (hA.piRestrict (S : Set ι) d) (hB.piRestrict (S : Set ι) d) hAS_cl hBS_cl

/-- **Real BK inequality on arbitrary product spaces** (`ℝ`-valued) under `Measure.infinitePi`. -/
theorem measureReal_infinitePi_piDisjointOccur_le {ι : Type*}
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] {S : Finset ι}
    {A B : Set (ι → ℝ)} (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hAc : IsClosed A) (hBc : IsClosed B)
    (hAd : piDependsOn A (S : Set ι)) (hBd : piDependsOn B (S : Set ι)) :
    (Measure.infinitePi μ).real (piDisjointOccur A B) ≤
      (Measure.infinitePi μ).real A * (Measure.infinitePi μ).real B := by
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul,
    ENNReal.toReal_le_toReal (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  exact measure_infinitePi_piDisjointOccur_le μ hA hB hAc hBc hAd hBd

/-- **$m$-fold real BK inequality under `Measure.infinitePi`** (`ℝ≥0∞`-valued) for closed increasing
events supported on a common finite coordinate set `S`. -/
theorem measure_infinitePi_piDisjointOccurFin_le {ι : Type*}
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] {S : Finset ι} {m : ℕ}
    {A : Fin m → Set (ι → ℝ)} (hA : ∀ r, IsUpperSet (A r)) (hAc : ∀ r, IsClosed (A r))
    (hAd : ∀ r, piDependsOn (A r) (S : Set ι)) :
    Measure.infinitePi μ (piDisjointOccurFin m A) ≤ ∏ r : Fin m, Measure.infinitePi μ (A r) := by
  let d : ι → ℝ := fun _ ↦ 0
  let AS : Fin m → Set (↥(S : Set ι) → ℝ) := fun r ↦ piRestrict (A r) (S : Set ι) d
  have hAS_cl : ∀ r, IsClosed (AS r) := fun r ↦ isClosed_piRestrict (hAc r) (S : Set ι) d
  have hloc := (piDisjointOccurFin_eq_preimage_domRestrict hAd d).2
  rw [hloc, measure_infinitePi_preimage_domRestrict μ S (measurableSet_piDisjointOccurFin hAS_cl)]
  have hprod : ∏ r : Fin m, Measure.infinitePi μ (A r) =
      ∏ r : Fin m, Measure.pi (fun i : ↥(S : Set ι) ↦ μ i) (AS r) := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [← preimage_domRestrict_piRestrict (hAd r) d,
      measure_infinitePi_preimage_domRestrict μ S (hAS_cl r).measurableSet]
  rw [hprod]
  exact measure_pi_piDisjointOccurFin_le (fun i : ↥(S : Set ι) ↦ μ i)
    (fun r ↦ (hA r).piRestrict (S : Set ι) d) hAS_cl

/-- **$m$-fold real BK inequality under `Measure.infinitePi`** (`ℝ`-valued). -/
theorem measureReal_infinitePi_piDisjointOccurFin_le {ι : Type*}
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] {S : Finset ι} {m : ℕ}
    {A : Fin m → Set (ι → ℝ)} (hA : ∀ r, IsUpperSet (A r)) (hAc : ∀ r, IsClosed (A r))
    (hAd : ∀ r, piDependsOn (A r) (S : Set ι)) :
    (Measure.infinitePi μ).real (piDisjointOccurFin m A) ≤
      ∏ r : Fin m, (Measure.infinitePi μ).real (A r) := by
  simp only [measureReal_def]
  rw [← ENNReal.toReal_prod, ENNReal.toReal_le_toReal (measure_ne_top _ _)
      (ENNReal.prod_ne_top fun r _ ↦ measure_ne_top _ _)]
  exact measure_infinitePi_piDisjointOccurFin_le μ hA hAc hAd

end RealBK

/-! ### 3. Real and Linearly-Ordered Harris–FKG Correlation Inequalities -/

section RealFKG

/-- **Real/linear-order Harris–FKG inequality** (`ℝ`-valued): on a finite product of probability
measures over a linearly ordered measurable space `α`, any two measurable increasing events satisfy
`ℙ(A) * ℙ(B) ≤ ℙ(A ∩ B)`. -/
theorem measureReal_pi_mul_le_inter_of_isUpperSet {ι α : Type*} [Fintype ι]
    [LinearOrder α] [MeasurableSpace α] (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {A B : Set (ι → α)} (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    (Measure.pi μ).real A * (Measure.pi μ).real B ≤ (Measure.pi μ).real (A ∩ B) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let em : (Fin (Fintype.card ι) → α) ≃ᵐ (ι → α) := MeasurableEquiv.piCongrLeft (fun _ ↦ α) e
  have hmap : (Measure.pi fun i ↦ μ (e i)).map em = Measure.pi μ :=
    Measure.pi_map_piCongrLeft e μ
  have hem_mono : Monotone em := fun x y hxy i ↦ by
    simpa [em, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply] using hxy (e.symm i)
  have hA' : IsUpperSet (em ⁻¹' A) := hA.preimage hem_mono
  have hB' : IsUpperSet (em ⁻¹' B) := hB.preimage hem_mono
  have hmA' : MeasurableSet (em ⁻¹' A) := hmA.preimage em.measurable
  have hmB' : MeasurableSet (em ⁻¹' B) := hmB.preimage em.measurable
  let fA : (Fin (Fintype.card ι) → α) → ℝ := (em ⁻¹' A).indicator 1
  let fB : (Fin (Fintype.card ι) → α) → ℝ := (em ⁻¹' B).indicator 1
  have hfA_mono : Monotone fA := fun x y hxy ↦ by
    by_cases hx : x ∈ em ⁻¹' A
    · simp [fA, hx, hA' hxy hx]
    · by_cases hy : y ∈ em ⁻¹' A <;> simp [fA, hx, hy]
  have hfB_mono : Monotone fB := fun x y hxy ↦ by
    by_cases hx : x ∈ em ⁻¹' B
    · simp [fB, hx, hB' hxy hx]
    · by_cases hy : y ∈ em ⁻¹' B <;> simp [fB, hx, hy]
  have hfA_lp : MemLp fA 2 (Measure.pi fun i ↦ μ (e i)) :=
    MemLp.of_bound (measurable_one.indicator hmA').aestronglyMeasurable 1
      (.of_forall fun x ↦ by by_cases hx : x ∈ em ⁻¹' A <;> simp [fA, hx])
  have hfB_lp : MemLp fB 2 (Measure.pi fun i ↦ μ (e i)) :=
    MemLp.of_bound (measurable_one.indicator hmB').aestronglyMeasurable 1
      (.of_forall fun x ↦ by by_cases hx : x ∈ em ⁻¹' B <;> simp [fB, hx])
  have hcov := (isAssociated_id_pi_of_linearOrder (fun i ↦ μ (e i))).covariance_comp_nonneg
    hfA_mono hfB_mono (measurable_one.indicator hmA') (measurable_one.indicator hmB') hfA_lp hfB_lp
  dsimp only [Function.comp_id] at hcov
  have hintA : ∫ x, fA x ∂Measure.pi (fun i ↦ μ (e i)) = (Measure.pi μ).real A := by
    rw [integral_indicator_one hmA', ← hmap, map_measureReal_apply em.measurable hmA]
  have hintB : ∫ x, fB x ∂Measure.pi (fun i ↦ μ (e i)) = (Measure.pi μ).real B := by
    rw [integral_indicator_one hmB', ← hmap, map_measureReal_apply em.measurable hmB]
  have hintAB : ∫ x, (fA * fB) x ∂Measure.pi (fun i ↦ μ (e i)) =
      (Measure.pi μ).real (A ∩ B) := by
    have hprod : ∀ x, (fA * fB) x = (em ⁻¹' (A ∩ B)).indicator 1 x := fun x ↦ by
      by_cases h1 : x ∈ em ⁻¹' A <;> by_cases h2 : x ∈ em ⁻¹' B <;> simp [fA, fB, h1, h2]
    simp_rw [hprod]
    rw [integral_indicator_one ((hmA.inter hmB).preimage em.measurable), ← hmap,
      map_measureReal_apply em.measurable (hmA.inter hmB)]
  rw [covariance_eq_sub hfA_lp hfB_lp, hintA, hintB, hintAB] at hcov
  linarith

private lemma measure_mul_le_of_real {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] {A B C : Set Ω} (h : ν.real A * ν.real B ≤ ν.real C) :
    ν A * ν B ≤ ν C := by
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (measure_ne_top _ _), ENNReal.toReal_mul]
  exact h

private lemma measure_le_mul_of_real {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] {A B C : Set Ω} (h : ν.real A ≤ ν.real B * ν.real C) :
    ν A ≤ ν B * ν C := by
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
  exact h

private lemma real_fkg_lower_of_upper {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {A B : Set Ω} (hmA : MeasurableSet A) (hmB : MeasurableSet B)
    (hpos : ν.real Aᶜ * ν.real Bᶜ ≤ ν.real (Aᶜ ∩ Bᶜ)) : ν.real A * ν.real B ≤ ν.real (A ∩ B) := by
  have huni := measureReal_union_add_inter (μ := ν) (s := A) hmB
  rw [probReal_compl_eq_one_sub hmA, probReal_compl_eq_one_sub hmB, ← Set.compl_union,
    probReal_compl_eq_one_sub (hmA.union hmB)] at hpos
  linarith

private lemma real_fkg_neg_of_upper {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {A B : Set Ω} (hmB : MeasurableSet B)
    (hpos : ν.real A * ν.real Bᶜ ≤ ν.real (A ∩ Bᶜ)) : ν.real (A ∩ B) ≤ ν.real A * ν.real B := by
  have hpart := measureReal_inter_add_sdiff (μ := ν) (s := A) hmB
  rw [Set.sdiff_eq] at hpart
  rw [probReal_compl_eq_one_sub hmB] at hpos
  linarith

/-- **Real/linear-order Harris–FKG inequality** (`ℝ≥0∞`-valued) on a finite product. -/
theorem measure_pi_mul_le_inter_of_isUpperSet {ι α : Type*} [Fintype ι]
    [LinearOrder α] [MeasurableSpace α] (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {A B : Set (ι → α)} (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    Measure.pi μ A * Measure.pi μ B ≤ Measure.pi μ (A ∩ B) :=
  measure_mul_le_of_real _ (measureReal_pi_mul_le_inter_of_isUpperSet μ hA hB hmA hmB)

/-- **Harris–FKG inequality for decreasing events** (`ℝ`-valued) on a finite product. -/
theorem measureReal_pi_mul_le_inter_of_isLowerSet {ι α : Type*} [Fintype ι]
    [LinearOrder α] [MeasurableSpace α] (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {A B : Set (ι → α)} (hA : IsLowerSet A) (hB : IsLowerSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    (Measure.pi μ).real A * (Measure.pi μ).real B ≤ (Measure.pi μ).real (A ∩ B) :=
  real_fkg_lower_of_upper _ hmA hmB
    (measureReal_pi_mul_le_inter_of_isUpperSet μ hA.compl hB.compl hmA.compl hmB.compl)

/-- **Harris–FKG inequality for decreasing events** (`ℝ≥0∞`-valued) on a finite product. -/
theorem measure_pi_mul_le_inter_of_isLowerSet {ι α : Type*} [Fintype ι]
    [LinearOrder α] [MeasurableSpace α] (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {A B : Set (ι → α)} (hA : IsLowerSet A) (hB : IsLowerSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    Measure.pi μ A * Measure.pi μ B ≤ Measure.pi μ (A ∩ B) :=
  measure_mul_le_of_real _ (measureReal_pi_mul_le_inter_of_isLowerSet μ hA hB hmA hmB)

/-- **Harris–FKG negative correlation inequality** (`ℝ`-valued) on a finite product. -/
theorem measureReal_pi_inter_le_mul_of_isUpperSet_of_isLowerSet {ι α : Type*} [Fintype ι]
    [LinearOrder α] [MeasurableSpace α] (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {A B : Set (ι → α)} (hA : IsUpperSet A) (hB : IsLowerSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    (Measure.pi μ).real (A ∩ B) ≤ (Measure.pi μ).real A * (Measure.pi μ).real B :=
  real_fkg_neg_of_upper _ hmB
    (measureReal_pi_mul_le_inter_of_isUpperSet μ hA hB.compl hmA hmB.compl)

/-- **Harris–FKG negative correlation inequality** (`ℝ≥0∞`-valued) on a finite product. -/
theorem measure_pi_inter_le_mul_of_isUpperSet_of_isLowerSet {ι α : Type*} [Fintype ι]
    [LinearOrder α] [MeasurableSpace α] (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {A B : Set (ι → α)} (hA : IsUpperSet A) (hB : IsLowerSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    Measure.pi μ (A ∩ B) ≤ Measure.pi μ A * Measure.pi μ B :=
  measure_le_mul_of_real _
    (measureReal_pi_inter_le_mul_of_isUpperSet_of_isLowerSet μ hA hB hmA hmB)

/-- **Finite-family FKG survival inequality** on `Measure.pi`: for a finite collection of
measurable increasing events, `∏ j ∈ s, (1 - ℙ(A j)) ≤ 1 - ℙ(⋃ j ∈ s, A j)`. -/
theorem prod_one_sub_le_one_sub_measureReal_pi_biUnion_of_isUpperSet {ι α β : Type*} [Fintype ι]
    [LinearOrder α] [MeasurableSpace α] (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset β) {A : β → Set (ι → α)}
    (hA : ∀ j ∈ s, IsUpperSet (A j)) (hmA : ∀ j ∈ s, MeasurableSet (A j)) :
    ∏ j ∈ s, (1 - (Measure.pi μ).real (A j)) ≤ 1 - (Measure.pi μ).real (⋃ j ∈ s, A j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have hAa := hA a (Finset.mem_insert_self a t)
    have hmAa := hmA a (Finset.mem_insert_self a t)
    have hAt : ∀ j ∈ t, IsUpperSet (A j) := fun j hj ↦ hA j (Finset.mem_insert_of_mem hj)
    have hmAt : ∀ j ∈ t, MeasurableSet (A j) := fun j hj ↦ hmA j (Finset.mem_insert_of_mem hj)
    let U : Set (ι → α) := ⋃ j ∈ t, A j
    have hmU : MeasurableSet U := t.measurableSet_biUnion hmAt
    have hfkg := measureReal_pi_mul_le_inter_of_isLowerSet μ
      hAa.compl (isUpperSet_iUnion₂ fun j hj ↦ hAt j hj).compl hmAa.compl hmU.compl
    have hnn : 0 ≤ 1 - (Measure.pi μ).real (A a) := sub_nonneg.mpr measureReal_le_one
    rw [Finset.prod_insert hat, Finset.set_biUnion_insert]
    calc
      (1 - (Measure.pi μ).real (A a)) * ∏ j ∈ t, (1 - (Measure.pi μ).real (A j))
          ≤ (1 - (Measure.pi μ).real (A a)) * (1 - (Measure.pi μ).real U) :=
            mul_le_mul_of_nonneg_left (ih hAt hmAt) hnn
      _ = (Measure.pi μ).real (A a)ᶜ * (Measure.pi μ).real Uᶜ := by
            rw [probReal_compl_eq_one_sub hmAa, probReal_compl_eq_one_sub hmU]
      _ ≤ (Measure.pi μ).real ((A a)ᶜ ∩ Uᶜ) := hfkg
      _ = 1 - (Measure.pi μ).real (A a ∪ U) := by
            rw [← Set.compl_union, probReal_compl_eq_one_sub (hmAa.union hmU)]

/-- **Harris–FKG inequality under `Measure.infinitePi`** (`ℝ`-valued) for measurable increasing
cylinder events depending on a common finite coordinate set `S`. -/
theorem measureReal_infinitePi_mul_le_inter_of_isUpperSet_of_dependsOn {ι α : Type*}
    [LinearOrder α] [MeasurableSpace α] [Nonempty α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] {S : Finset ι}
    {A B : Set (ι → α)} (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B)
    (hAd : piDependsOn A (S : Set ι)) (hBd : piDependsOn B (S : Set ι)) :
    (Measure.infinitePi μ).real A * (Measure.infinitePi μ).real B ≤
      (Measure.infinitePi μ).real (A ∩ B) := by
  let d : ι → α := fun _ ↦ Classical.arbitrary α
  let AS := piRestrict A (S : Set ι) d
  let BS := piRestrict B (S : Set ι) d
  have hmAS := measurableSet_piRestrict hmA (S : Set ι) d
  have hmBS := measurableSet_piRestrict hmB (S : Set ι) d
  conv_lhs =>
    rw [← preimage_domRestrict_piRestrict hAd d, ← preimage_domRestrict_piRestrict hBd d]
  conv_rhs =>
    rw [← preimage_domRestrict_piRestrict hAd d, ← preimage_domRestrict_piRestrict hBd d,
      ← Set.preimage_inter]
  change (Measure.infinitePi μ).real ((S : Set ι).domRestrict ⁻¹' AS) *
      (Measure.infinitePi μ).real ((S : Set ι).domRestrict ⁻¹' BS) ≤
    (Measure.infinitePi μ).real ((S : Set ι).domRestrict ⁻¹' (AS ∩ BS))
  rw [measureReal_infinitePi_preimage_domRestrict μ S hmAS,
    measureReal_infinitePi_preimage_domRestrict μ S hmBS,
    measureReal_infinitePi_preimage_domRestrict μ S (hmAS.inter hmBS)]
  exact measureReal_pi_mul_le_inter_of_isUpperSet (fun i : ↥(S : Set ι) ↦ μ i)
    (hA.piRestrict (S : Set ι) d) (hB.piRestrict (S : Set ι) d) hmAS hmBS

/-- **Harris–FKG inequality under `Measure.infinitePi`** (`ℝ≥0∞`-valued) for increasing cylinder
events depending on a common finite coordinate set `S`. -/
theorem measure_infinitePi_mul_le_inter_of_isUpperSet_of_dependsOn {ι α : Type*}
    [LinearOrder α] [MeasurableSpace α] [Nonempty α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] {S : Finset ι}
    {A B : Set (ι → α)} (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B)
    (hAd : piDependsOn A (S : Set ι)) (hBd : piDependsOn B (S : Set ι)) :
    Measure.infinitePi μ A * Measure.infinitePi μ B ≤ Measure.infinitePi μ (A ∩ B) :=
  measure_mul_le_of_real _
    (measureReal_infinitePi_mul_le_inter_of_isUpperSet_of_dependsOn μ hA hB hmA hmB hAd hBd)

/-- **Harris–FKG inequality for decreasing cylinder events under `Measure.infinitePi`**
(`ℝ`-valued). -/
theorem measureReal_infinitePi_mul_le_inter_of_isLowerSet_of_dependsOn {ι α : Type*}
    [LinearOrder α] [MeasurableSpace α] [Nonempty α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] {S : Finset ι}
    {A B : Set (ι → α)} (hA : IsLowerSet A) (hB : IsLowerSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B)
    (hAd : piDependsOn A (S : Set ι)) (hBd : piDependsOn B (S : Set ι)) :
    (Measure.infinitePi μ).real A * (Measure.infinitePi μ).real B ≤
      (Measure.infinitePi μ).real (A ∩ B) :=
  real_fkg_lower_of_upper _ hmA hmB
    (measureReal_infinitePi_mul_le_inter_of_isUpperSet_of_dependsOn μ
      hA.compl hB.compl hmA.compl hmB.compl
      (fun ω ω' h ↦ not_congr (hAd ω ω' h)) (fun ω ω' h ↦ not_congr (hBd ω ω' h)))

/-- **Harris–FKG inequality for decreasing cylinder events under `Measure.infinitePi`**
(`ℝ≥0∞`-valued). -/
theorem measure_infinitePi_mul_le_inter_of_isLowerSet_of_dependsOn {ι α : Type*}
    [LinearOrder α] [MeasurableSpace α] [Nonempty α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] {S : Finset ι}
    {A B : Set (ι → α)} (hA : IsLowerSet A) (hB : IsLowerSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B)
    (hAd : piDependsOn A (S : Set ι)) (hBd : piDependsOn B (S : Set ι)) :
    Measure.infinitePi μ A * Measure.infinitePi μ B ≤ Measure.infinitePi μ (A ∩ B) :=
  measure_mul_le_of_real _
    (measureReal_infinitePi_mul_le_inter_of_isLowerSet_of_dependsOn μ hA hB hmA hmB hAd hBd)

/-- **Harris–FKG negative correlation under `Measure.infinitePi`** (`ℝ`-valued) for increasing and
decreasing cylinder events depending on a common finite coordinate set `S`. -/
theorem measureReal_infinitePi_inter_le_mul_of_isUpperSet_of_isLowerSet_of_dependsOn {ι α : Type*}
    [LinearOrder α] [MeasurableSpace α] [Nonempty α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] {S : Finset ι}
    {A B : Set (ι → α)} (hA : IsUpperSet A) (hB : IsLowerSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B)
    (hAd : piDependsOn A (S : Set ι)) (hBd : piDependsOn B (S : Set ι)) :
    (Measure.infinitePi μ).real (A ∩ B) ≤
      (Measure.infinitePi μ).real A * (Measure.infinitePi μ).real B :=
  real_fkg_neg_of_upper _ hmB
    (measureReal_infinitePi_mul_le_inter_of_isUpperSet_of_dependsOn μ
      hA hB.compl hmA hmB.compl hAd (fun ω ω' h ↦ not_congr (hBd ω ω' h)))

/-- **Harris–FKG negative correlation under `Measure.infinitePi`** (`ℝ≥0∞`-valued). -/
theorem measure_infinitePi_inter_le_mul_of_isUpperSet_of_isLowerSet_of_dependsOn {ι α : Type*}
    [LinearOrder α] [MeasurableSpace α] [Nonempty α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] {S : Finset ι}
    {A B : Set (ι → α)} (hA : IsUpperSet A) (hB : IsLowerSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B)
    (hAd : piDependsOn A (S : Set ι)) (hBd : piDependsOn B (S : Set ι)) :
    Measure.infinitePi μ (A ∩ B) ≤ Measure.infinitePi μ A * Measure.infinitePi μ B :=
  measure_le_mul_of_real _
    (measureReal_infinitePi_inter_le_mul_of_isUpperSet_of_isLowerSet_of_dependsOn
      μ hA hB hmA hmB hAd hBd)

end RealFKG

/-! ### 4. Non-Vacuity and Sharpness Witnesses on Exponential Product Space -/

section RealWitnesses

private lemma measureReal_expMeasure_one_Ici_one :
    (expMeasure (1 : ℝ)).real (Ici 1) = Real.exp (-1) := by
  have heq : (expMeasure (1 : ℝ)).real (Ici 1) = (expMeasure (1 : ℝ)).real (Ioi 1) :=
    measureReal_congr (Ioi_ae_eq_Ici' (measure_singleton 1)).symm
  rw [heq, TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one]
  simp

/-- Positive strict BK non-vacuity witness on `Fin 2 → ℝ` equipped with i.i.d. `expMeasure 1`:
for the closed increasing event `A = {ω | 1 ≤ ω 0 ∨ 1 ≤ ω 1}`, the disjoint occurrence
`piDisjointOccur A A = {ω | 1 ≤ ω 0 ∧ 1 ≤ ω 1}` is a nonempty proper subset of `A ∩ A` with strict
inequality `ℙ(A □ A) < ℙ(A)^2`. -/
theorem exists_nontrivial_strict_real_bk_witness :
    let μ : Fin 2 → Measure ℝ := fun _ ↦ expMeasure 1
    ∃ A B : Set (Fin 2 → ℝ), IsUpperSet A ∧ IsUpperSet B ∧ IsClosed A ∧ IsClosed B ∧
      (piDisjointOccur A B).Nonempty ∧ piDisjointOccur A B ⊂ A ∩ B ∧
      (Measure.pi μ).real (piDisjointOccur A B) <
        (Measure.pi μ).real A * (Measure.pi μ).real B := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let μ : Fin 2 → Measure ℝ := fun _ ↦ expMeasure 1
  let A : Set (Fin 2 → ℝ) := {ω | 1 ≤ ω 0 ∨ 1 ≤ ω 1}
  have hA_up : IsUpperSet A := by
    rintro ω ω' hle (h0 | h1)
    · exact Or.inl (h0.trans (hle 0))
    · exact Or.inr (h1.trans (hle 1))
  have hA_cl : IsClosed A :=
    (isClosed_Ici.preimage (continuous_apply 0)).union (isClosed_Ici.preimage (continuous_apply 1))
  have hbox : piDisjointOccur A A = {ω | 1 ≤ ω 0 ∧ 1 ≤ ω 1} := by
    ext ω
    rw [mem_piDisjointOccur_iff_compl]
    refine ⟨fun ⟨K, hKA, hKB⟩ ↦ ?_, fun ⟨h0, h1⟩ ↦ ⟨{0},
      fun _ hω' ↦ Or.inl (h0.trans (hω' 0 (Set.mem_singleton 0)).symm.le),
      fun _ hω' ↦ Or.inr (h1.trans (hω' 1 (by simp)).symm.le)⟩⟩
    rw [piCylinderFiber_subset_iff_forall_piOverride] at hKA hKB
    let η : Fin 2 → ℝ := fun _ ↦ 0
    have hL : ∀ L : Set (Fin 2), piOverride ω η L ∈ A →
        ((0 : Fin 2) ∈ L ∧ 1 ≤ ω 0) ∨ ((1 : Fin 2) ∈ L ∧ 1 ≤ ω 1) := by
      rintro L (h0 | h1)
      · by_cases h0L : (0 : Fin 2) ∈ L
        · exact Or.inl ⟨h0L, by rwa [piOverride_of_mem _ _ h0L] at h0⟩
        · rw [piOverride_of_notMem _ _ h0L] at h0; simp [η] at h0; norm_num at h0
      · by_cases h1L : (1 : Fin 2) ∈ L
        · exact Or.inr ⟨h1L, by rwa [piOverride_of_mem _ _ h1L] at h1⟩
        · rw [piOverride_of_notMem _ _ h1L] at h1; simp [η] at h1; norm_num at h1
    rcases hL K (hKA η) with ⟨h0K, h0⟩ | ⟨h1K, h1⟩ <;>
      rcases hL Kᶜ (hKB η) with ⟨h0Kc, h0'⟩ | ⟨h1Kc, h1'⟩
    · exact absurd h0K h0Kc
    · exact ⟨h0, h1'⟩
    · exact ⟨h0', h1⟩
    · exact absurd h1K h1Kc
  have hssub : piDisjointOccur A A ⊂ A ∩ A := by
    rw [hbox, Set.inter_self]
    refine ⟨fun ω h ↦ Or.inl h.1, fun hsub ↦ ?_⟩
    have hmem : (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) ∈ A := Or.inl (by simp)
    have hbot := (hsub hmem).2
    norm_num at hbot
  have hp_box : (Measure.pi μ).real (piDisjointOccur A A) = (Real.exp (-1)) ^ 2 := by
    have hpi : {ω : Fin 2 → ℝ | 1 ≤ ω 0 ∧ 1 ≤ ω 1} = Set.univ.pi (fun _ ↦ Ici 1) := by
      ext ω; simp [Pi.le_def, Fin.forall_fin_two]
    rw [hbox, hpi, measureReal_def, Measure.pi_pi]
    dsimp only [μ]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
      ← measureReal_def, measureReal_expMeasure_one_Ici_one]
  have hp_A : (Measure.pi μ).real A = 1 - (1 - Real.exp (-1)) ^ 2 := by
    have hAc : Aᶜ = Set.univ.pi (fun _ ↦ Iio 1) := by
      ext ω; simp [A, Fin.forall_fin_two, not_or]
    have hIio : (expMeasure (1 : ℝ)).real (Iio 1) = 1 - Real.exp (-1) := by
      rw [← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici,
        measureReal_expMeasure_one_Ici_one]
    have hA_compl : (Measure.pi μ).real A = 1 - (Measure.pi μ).real Aᶜ := by
      linarith [probReal_compl_eq_one_sub (μ := Measure.pi μ) hA_cl.measurableSet]
    rw [hA_compl, hAc, measureReal_def, Measure.pi_pi]
    dsimp only [μ]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
      ← measureReal_def, hIio]
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos _
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  refine ⟨A, A, hA_up, hA_up, hA_cl, hA_cl, ?_, hssub, ?_⟩
  · rw [hbox]; exact ⟨fun _ ↦ 1, le_rfl, le_rfl⟩
  · rw [hp_box, hp_A]
    have hdiff : 0 < Real.exp (-1) ^ 2 * (1 - Real.exp (-1)) * (3 - Real.exp (-1)) :=
      mul_pos (mul_pos (sq_pos_of_pos hexp_pos) (sub_pos.mpr hexp_lt)) (by linarith)
    linarith

/-- Sharpness witness under `expMeasure 1`: ordinary intersection `A ∩ B` of closed increasing
events strictly exceeds `ℙ(A) * ℙ(B)`, showing that `piDisjointOccur` cannot be replaced by `∩` in
the real BK inequality. -/
theorem exists_nontrivial_real_inter_gt_mul_witness :
    let μ : Fin 2 → Measure ℝ := fun _ ↦ expMeasure 1
    ∃ A B : Set (Fin 2 → ℝ), IsUpperSet A ∧ IsUpperSet B ∧ IsClosed A ∧ IsClosed B ∧
      (Measure.pi μ).real A * (Measure.pi μ).real B < (Measure.pi μ).real (A ∩ B) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let μ : Fin 2 → Measure ℝ := fun _ ↦ expMeasure 1
  let A : Set (Fin 2 → ℝ) := {ω | 1 ≤ ω 0}
  have hA_up : IsUpperSet A := fun _ _ hle h0 ↦ h0.trans (hle 0)
  have hA_cl : IsClosed A := isClosed_Ici.preimage (continuous_apply 0)
  have hp_A : (Measure.pi μ).real A = Real.exp (-1) := by
    have hpre : A = Function.eval 0 ⁻¹' Ici 1 := rfl
    rw [hpre, ← map_measureReal_apply (measurable_pi_apply 0) measurableSet_Ici,
      (measurePreserving_eval μ 0).map_eq, measureReal_expMeasure_one_Ici_one]
  refine ⟨A, A, hA_up, hA_up, hA_cl, hA_cl, ?_⟩
  rw [Set.inter_self, hp_A]
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos _
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  nlinarith

end RealWitnesses

end ProbabilityTheory
