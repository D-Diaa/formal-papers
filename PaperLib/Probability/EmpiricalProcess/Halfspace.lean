module

public import PaperLib.Probability.EmpiricalProcess.Shattering

import PaperLib.Probability.EmpiricalProcess.Bousquet
import Mathlib.Analysis.Convex.Radon

/-!
# Affine Halfspaces, Slabs, Countable Dense Reduction, and Local Variance-Sensitive Discrepancy

Combinatorial trace bounds for complement and pairwise-intersection set families, Radon's
Vapnik–Chervonenkis dimension bound $\mathrm{VC}(\mathcal{H}_{\le}(V)) \le \dim_{\mathbb{R}} V + 1$
and Euclidean $(d + 1)$-point shattering sharpness, unconditional sample-preserving countable dense
rational reduction on finite-dimensional real inner product spaces (without atomlessness
assumptions), local variance-sensitive Bernstein/Massart empirical concentration for small-mass
indicator classes, and global halfspace / local slab concentration inequalities.

## Main declarations

- `ProbabilityTheory.complClass`, `ProbabilityTheory.interClass`,
  `ProbabilityTheory.card_tupleTrace_complClass_le`,
  `ProbabilityTheory.card_tupleTrace_interClass_le_mul`: elementwise complement and pairwise
  intersection set families and their sample tuple-trace cardinality bounds.
- `ProbabilityTheory.linearClosedHalfspaces`, `ProbabilityTheory.linearOpenHalfspaces`,
  `ProbabilityTheory.halfOpenAffineSlabs`, `ProbabilityTheory.hasVCDimLe_linearClosedHalfspaces`,
  `ProbabilityTheory.hasVCDimLe_linearOpenHalfspaces`,
  `ProbabilityTheory.card_tupleTrace_linearClosedHalfspaces_le`,
  `ProbabilityTheory.card_tupleTrace_halfOpenAffineSlabs_le`,
  `ProbabilityTheory.not_hasVCDimLe_linearClosedHalfspaces_euclidean`: affine halfspaces and
  half-open slabs on real vector spaces, Radon's VC dimension bound, polynomial trace bounds, and
  sharpness on `EuclideanSpace ℝ (Fin d)`.
- `ProbabilityTheory.rationalClosedHalfspaces`, `ProbabilityTheory.rationalSmallMassSlabs`,
  `ProbabilityTheory.innerClosedHalfspaces_eq_linearClosedHalfspaces`,
  `ProbabilityTheory.innerHalfOpenSlabs_eq_halfOpenAffineSlabs`,
  `ProbabilityTheory.exists_rationalClosedHalfspace_sample_and_measure_approx`,
  `ProbabilityTheory.empiricalSupDiscrepancy_linearClosedHalfspaces_eq_rational`,
  `ProbabilityTheory.exists_rationalSmallMassSlab_sample_and_measure_approx`,
  `ProbabilityTheory.abs_empiricalExpectation_sub_measureReal_le_rationalSmallMassSlabs`:
  Riesz dual representations and unconditional ball-and-slack countable dense reduction on real
  inner product spaces for arbitrary Borel probability measures.
- `ProbabilityTheory.integral_empiricalSupDiscrepancy_indicatorClass_le_local`,
  `ProbabilityTheory.measureReal_empiricalSupDiscrepancy_indicatorClass_ge_le_local`,
  `ProbabilityTheory.measurable_empiricalSupDiscrepancy_linearClosedHalfspaces`,
  `ProbabilityTheory.measureReal_empiricalSupDiscrepancy_linearClosedHalfspaces_ge_le`,
  `ProbabilityTheory.measureReal_halfOpenAffineSlabs_discrepancy_ge_le`,
  `ProbabilityTheory.measureReal_halfOpenAffineSlabs_discrepancy_gt_le`,
  `ProbabilityTheory.exists_nontrivial_euclidean_halfspace_slab_witness`: local variance-sensitive
  empirical discrepancy bounds, Borel measurability and global VC Gaussian tails for closed affine
  halfspaces, uniform concentration for small-mass half-open affine slabs, and `[Nontrivial]`
  planar Euclidean witnesses.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Tuple-Trace Combinatorics for Complement and Intersection Set Families -/

section TupleTraceCombinatorics
variable {α κ : Type*}

/-- Elementwise complement family $\mathcal{C}^c := \{C^c : C \in \mathcal{C}\}$ of
$\mathcal{C} \subseteq \mathcal{P}(\alpha)$. -/
def complClass (𝒞 : Set (Set α)) : Set (Set α) := compl '' 𝒞

/-- Definitional expansion of `complClass`. -/
lemma complClass_def (𝒞 : Set (Set α)) : complClass 𝒞 = compl '' 𝒞 := rfl

@[simp, grind =] theorem mem_complClass_iff {𝒞 : Set (Set α)} {S : Set α} :
    S ∈ complClass 𝒞 ↔ ∃ C ∈ 𝒞, Cᶜ = S := Iff.rfl

/-- Applying `complClass` twice recovers the original set family. -/
@[simp] theorem complClass_complClass (𝒞 : Set (Set α)) :
    complClass (complClass 𝒞) = 𝒞 := by ext S; simp [compl_eq_comm]

/-- `complClass 𝒞` shatters $S \subseteq \alpha$ if and only if $\mathcal{C}$ shatters $S$. -/
theorem shattersSet_complClass_iff {𝒞 : Set (Set α)} {S : Set α} :
    ShattersSet (complClass 𝒞) S ↔ ShattersSet 𝒞 S := by
  have haux : ∀ {𝒟 : Set (Set α)}, ShattersSet 𝒟 S → ShattersSet (complClass 𝒟) S := by
    intro 𝒟 hshat T hT
    obtain ⟨C, hC, hEq⟩ := hshat (sdiff_subset : S \ T ⊆ S)
    refine ⟨Cᶜ, ⟨C, hC, rfl⟩, Subset.antisymm ?_ ?_⟩
    · rintro z ⟨hzS, hzCc⟩; by_contra hzT
      have hzDiff : z ∈ S \ T := ⟨hzS, hzT⟩
      rw [← hEq] at hzDiff; exact hzCc hzDiff.2
    · intro z hzT; refine ⟨hT hzT, fun hzC ↦ ?_⟩
      have hzInter : z ∈ S ∩ C := ⟨hT hzT, hzC⟩
      rw [hEq] at hzInter; exact hzInter.2 hzT
  exact ⟨fun h ↦ complClass_complClass 𝒞 ▸ haux h, haux⟩

/-- `complClass 𝒞` has VC dimension at most $d$ if and only if $\mathcal{C}$ does. -/
theorem hasVCDimLe_complClass_iff {𝒞 : Set (Set α)} {d : ℕ} :
    HasVCDimLe (complClass 𝒞) d ↔ HasVCDimLe 𝒞 d := by
  simp_rw [hasVCDimLe_iff, shattersSet_complClass_iff]

/-- Elementwise complementation does not increase sample tuple-trace cardinality:
$|(\mathcal{C}^c)|_x| \le |\mathcal{C}|_x|$. -/
theorem card_tupleTrace_complClass_le [Fintype κ] (𝒞 : Set (Set α)) (x : κ → α) :
    (tupleTrace (complClass 𝒞) x).card ≤ (tupleTrace 𝒞 x).card := by
  classical
  have hinj : Function.Injective (fun s : Finset κ ↦ Finset.univ \ s) := fun s₁ s₂ h ↦ by
    ext i
    have hi := Finset.ext_iff.mp h i
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
    exact not_iff_not.mp hi
  have hsub : (tupleTrace (complClass 𝒞) x).map ⟨fun s ↦ Finset.univ \ s, hinj⟩ ⊆
      tupleTrace 𝒞 x := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨_, ⟨C, hC, rfl⟩, hsC⟩ := mem_tupleTrace_iff.mp hs
    exact mem_tupleTrace_iff.mpr ⟨C, hC, fun i ↦ by simp [hsC i]⟩
  simpa using Finset.card_le_card hsub

/-- Elementwise complementation preserves exact sample tuple-trace cardinality. -/
@[simp] theorem card_tupleTrace_complClass_eq [Fintype κ] (𝒞 : Set (Set α)) (x : κ → α) :
    (tupleTrace (complClass 𝒞) x).card = (tupleTrace 𝒞 x).card :=
  le_antisymm (card_tupleTrace_complClass_le 𝒞 x)
    (by simpa only [complClass_complClass] using card_tupleTrace_complClass_le (complClass 𝒞) x)

/-- Pairwise intersection family $\mathcal{C} \sqcap \mathcal{D} :=
\{C \cap D : C \in \mathcal{C},\, D \in \mathcal{D}\}$. -/
def interClass (𝒞 𝒟 : Set (Set α)) : Set (Set α) :=
  {S | ∃ C ∈ 𝒞, ∃ D ∈ 𝒟, S = C ∩ D}

/-- Definitional expansion of `interClass`. -/
lemma interClass_def (𝒞 𝒟 : Set (Set α)) :
    interClass 𝒞 𝒟 = {S | ∃ C ∈ 𝒞, ∃ D ∈ 𝒟, S = C ∩ D} := rfl

@[simp, grind =] theorem mem_interClass_iff {𝒞 𝒟 : Set (Set α)} {S : Set α} :
    S ∈ interClass 𝒞 𝒟 ↔ ∃ C ∈ 𝒞, ∃ D ∈ 𝒟, S = C ∩ D := Iff.rfl

/-- Sample tuple-trace submultiplicativity for pairwise intersections:
$|(\mathcal{C} \sqcap \mathcal{D})|_x| \le |\mathcal{C}|_x| \cdot |\mathcal{D}|_x|$. -/
theorem card_tupleTrace_interClass_le_mul [Fintype κ] (𝒞 𝒟 : Set (Set α)) (x : κ → α) :
    (tupleTrace (interClass 𝒞 𝒟) x).card ≤ (tupleTrace 𝒞 x).card * (tupleTrace 𝒟 x).card := by
  classical
  have hsub : tupleTrace (interClass 𝒞 𝒟) x ⊆
      (tupleTrace 𝒞 x ×ˢ tupleTrace 𝒟 x).image (fun p ↦ p.1 ∩ p.2) := by
    intro s hs
    obtain ⟨S, ⟨C, hC, D, hD, rfl⟩, hsS⟩ := mem_tupleTrace_iff.mp hs
    refine Finset.mem_image.mpr
      ⟨(Finset.univ.filter fun i : κ ↦ x i ∈ C, Finset.univ.filter fun i : κ ↦ x i ∈ D),
       Finset.mem_product.mpr ⟨filter_mem_tupleTrace hC x, filter_mem_tupleTrace hD x⟩, ?_⟩
    ext i; simp [hsS i]
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans_eq (Finset.card_product _ _))

end TupleTraceCombinatorics

/-! ### 2. Affine Halfspaces, Slabs, Radon VC Dimension Bound, and Euclidean Sharpness -/

section AffineHalfspacesAndSlabs
variable (V : Type*) [AddCommGroup V] [Module ℝ V]

/-- Closed affine halfspaces $\mathcal{H}_{\le}(V) :=
\{\{z \in V \mid \varphi(z) \le t\} : \varphi \in V^*,\, t \in \mathbb{R}\}$ on a real vector
space $V$. -/
def linearClosedHalfspaces : Set (Set V) :=
  {H | ∃ φ : V →ₗ[ℝ] ℝ, ∃ t : ℝ, H = {z : V | φ z ≤ t}}

/-- Definitional expansion of `linearClosedHalfspaces`. -/
lemma linearClosedHalfspaces_def :
    linearClosedHalfspaces V = {H | ∃ φ : V →ₗ[ℝ] ℝ, ∃ t : ℝ, H = {z : V | φ z ≤ t}} := rfl

variable {V} in
@[simp, grind =] theorem mem_linearClosedHalfspaces_iff {H : Set V} :
    H ∈ linearClosedHalfspaces V ↔ ∃ φ : V →ₗ[ℝ] ℝ, ∃ t : ℝ, H = {z : V | φ z ≤ t} := Iff.rfl

/-- The full space `Set.univ` belongs to `linearClosedHalfspaces V` (via $\varphi = 0$, $t = 0$). -/
theorem univ_mem_linearClosedHalfspaces : (Set.univ : Set V) ∈ linearClosedHalfspaces V :=
  ⟨0, 0, by ext z; simp⟩

/-- The empty set `∅` belongs to `linearClosedHalfspaces V` (via $\varphi = 0$, $t = -1$). -/
theorem empty_mem_linearClosedHalfspaces : (∅ : Set V) ∈ linearClosedHalfspaces V :=
  ⟨0, -1, by ext z; simp⟩

/-- `linearClosedHalfspaces V` is unconditionally nonempty. -/
theorem linearClosedHalfspaces_nonempty : (linearClosedHalfspaces V).Nonempty :=
  ⟨Set.univ, univ_mem_linearClosedHalfspaces V⟩

/-- Open affine halfspaces $\mathcal{H}_{>}(V) :=
\{\{z \in V \mid t < \varphi(z)\} : \varphi \in V^*,\, t \in \mathbb{R}\}$ on $V$. -/
def linearOpenHalfspaces : Set (Set V) :=
  {H | ∃ φ : V →ₗ[ℝ] ℝ, ∃ t : ℝ, H = {z : V | t < φ z}}

/-- Definitional expansion of `linearOpenHalfspaces`. -/
lemma linearOpenHalfspaces_def :
    linearOpenHalfspaces V = {H | ∃ φ : V →ₗ[ℝ] ℝ, ∃ t : ℝ, H = {z : V | t < φ z}} := rfl

variable {V} in
@[simp, grind =] theorem mem_linearOpenHalfspaces_iff {H : Set V} :
    H ∈ linearOpenHalfspaces V ↔ ∃ φ : V →ₗ[ℝ] ℝ, ∃ t : ℝ, H = {z : V | t < φ z} := Iff.rfl

/-- Open affine halfspaces are the elementwise complements of closed affine halfspaces. -/
theorem linearOpenHalfspaces_eq_complClass :
    linearOpenHalfspaces V = complClass (linearClosedHalfspaces V) := by
  ext H
  simp only [mem_linearOpenHalfspaces_iff, mem_complClass_iff, mem_linearClosedHalfspaces_iff]
  exact ⟨fun ⟨φ, t, hH⟩ ↦ ⟨{z : V | φ z ≤ t}, ⟨φ, t, rfl⟩, by subst hH; ext z; simp⟩,
    fun ⟨_, ⟨φ, t, rfl⟩, hH⟩ ↦ ⟨φ, t, by subst hH; ext z; simp⟩⟩

/-- Half-open affine slabs $\mathcal{S}(V) :=
\{\{z \in V \mid a < \varphi(z) \le b\} : \varphi \in V^*,\, a, b \in \mathbb{R}\}$ on $V$. -/
def halfOpenAffineSlabs : Set (Set V) :=
  {S | ∃ φ : V →ₗ[ℝ] ℝ, ∃ a b : ℝ, S = {z : V | a < φ z ∧ φ z ≤ b}}

/-- Definitional expansion of `halfOpenAffineSlabs`. -/
lemma halfOpenAffineSlabs_def :
    halfOpenAffineSlabs V = {S | ∃ φ : V →ₗ[ℝ] ℝ, ∃ a b : ℝ, S = {z : V | a < φ z ∧ φ z ≤ b}} :=
  rfl

variable {V} in
@[simp, grind =] theorem mem_halfOpenAffineSlabs_iff {S : Set V} :
    S ∈ halfOpenAffineSlabs V ↔ ∃ φ : V →ₗ[ℝ] ℝ, ∃ a b : ℝ, S = {z : V | a < φ z ∧ φ z ≤ b} :=
  Iff.rfl

/-- The empty set belongs to `halfOpenAffineSlabs V` (via $\varphi = 0$, $a = 0$, $b = 0$). -/
theorem empty_mem_halfOpenAffineSlabs : (∅ : Set V) ∈ halfOpenAffineSlabs V :=
  ⟨0, 0, 0, by ext z; simp⟩

/-- `halfOpenAffineSlabs V` is unconditionally nonempty. -/
theorem halfOpenAffineSlabs_nonempty : (halfOpenAffineSlabs V).Nonempty :=
  ⟨∅, empty_mem_halfOpenAffineSlabs V⟩

/-- Every half-open affine slab is the intersection of an open affine halfspace and a closed affine
halfspace. -/
theorem halfOpenAffineSlabs_subset_interClass :
    halfOpenAffineSlabs V ⊆ interClass (linearOpenHalfspaces V) (linearClosedHalfspaces V) := by
  rintro S ⟨φ, a, b, rfl⟩
  exact ⟨{z : V | a < φ z}, ⟨φ, a, rfl⟩, {z : V | φ z ≤ b}, ⟨φ, b, rfl⟩, rfl⟩

section FiniteDimensionalVC
variable [FiniteDimensional ℝ V]

/-- **Radon VC dimension theorem for closed affine halfspaces**: on any finite-dimensional real
vector space $V$, `linearClosedHalfspaces V` shatters no subset of cardinality
$\dim_{\mathbb{R}} V + 2$, i.e. `HasVCDimLe (linearClosedHalfspaces V) (Module.finrank ℝ V + 1)`. -/
theorem hasVCDimLe_linearClosedHalfspaces :
    HasVCDimLe (linearClosedHalfspaces V) (Module.finrank ℝ V + 1) := by
  rw [hasVCDimLe_iff]
  intro S hS hshat
  have hnot_aff : ¬ AffineIndependent ℝ (Subtype.val : S → V) := by
    rw [← finrank_vectorSpan_le_iff_not_affineIndependent ℝ (Subtype.val : S → V)
      (n := Module.finrank ℝ V)]
    · exact Submodule.finrank_le _
    · simp [hS]
  obtain ⟨I, p, hpI, hpIc⟩ := Convex.radon_partition hnot_aff
  have hTS : (Subtype.val '' I : Set V) ⊆ (S : Set V) := by rintro _ ⟨z, _, rfl⟩; exact z.2
  obtain ⟨H, ⟨φ, t, rfl⟩, hSH⟩ := shattersSet_iff.mp hshat hTS
  have hsub_le : (Subtype.val '' I : Set V) ⊆ φ ⁻¹' Iic t := by
    rintro _ ⟨z, hz, rfl⟩
    have hz_mem : (z : V) ∈ (S : Set V) ∩ {y : V | φ y ≤ t} := hSH.symm ▸ mem_image_of_mem _ hz
    exact hz_mem.2
  have hsub_gt : (Subtype.val '' Iᶜ : Set V) ⊆ φ ⁻¹' Ioi t := by
    rintro _ ⟨z, hz, rfl⟩; change t < φ z
    by_contra! hle
    have hz_mem : (z : V) ∈ (S : Set V) ∩ {y : V | φ y ≤ t} := ⟨z.2, hle⟩
    rw [hSH] at hz_mem; obtain ⟨w, hw, hwz⟩ := hz_mem
    exact hz (Subtype.val_injective hwz ▸ hw)
  exact not_lt_of_ge (convexHull_min hsub_le ((convex_Iic t).linear_preimage φ) hpI)
    (convexHull_min hsub_gt ((convex_Ioi t).linear_preimage φ) hpIc)

/-- **Radon VC dimension theorem for open affine halfspaces**: on any finite-dimensional real vector
space $V$, `HasVCDimLe (linearOpenHalfspaces V) (Module.finrank ℝ V + 1)`. -/
theorem hasVCDimLe_linearOpenHalfspaces :
    HasVCDimLe (linearOpenHalfspaces V) (Module.finrank ℝ V + 1) := by
  rw [linearOpenHalfspaces_eq_complClass, hasVCDimLe_complClass_iff]
  exact hasVCDimLe_linearClosedHalfspaces V

variable {V} in
/-- Polynomial tuple-trace bound $|\mathcal{H}_{\le}(V)|_x| \le (|\kappa| + 1)^{\dim V + 1}$ for
closed affine halfspaces on a finite-dimensional real vector space $V$. -/
theorem card_tupleTrace_linearClosedHalfspaces_le {κ : Type*} [Fintype κ] (x : κ → V) :
    (tupleTrace (linearClosedHalfspaces V) x).card ≤
      (Fintype.card κ + 1) ^ (Module.finrank ℝ V + 1) :=
  (hasVCDimLe_linearClosedHalfspaces V).card_tupleTrace_le_add_one_pow x

variable {V} in
/-- Polynomial tuple-trace bound $|\mathcal{H}_{>}(V)|_x| \le (|\kappa| + 1)^{\dim V + 1}$ for
open affine halfspaces on a finite-dimensional real vector space $V$. -/
theorem card_tupleTrace_linearOpenHalfspaces_le {κ : Type*} [Fintype κ] (x : κ → V) :
    (tupleTrace (linearOpenHalfspaces V) x).card ≤
      (Fintype.card κ + 1) ^ (Module.finrank ℝ V + 1) :=
  (hasVCDimLe_linearOpenHalfspaces V).card_tupleTrace_le_add_one_pow x

variable {V} in
/-- Polynomial tuple-trace bound $|\mathcal{S}(V)|_x| \le (|\kappa| + 1)^{2 \dim V + 2}$ for
half-open affine slabs on a finite-dimensional real vector space $V$. -/
theorem card_tupleTrace_halfOpenAffineSlabs_le {κ : Type*} [Fintype κ] (x : κ → V) :
    (tupleTrace (halfOpenAffineSlabs V) x).card ≤
      (Fintype.card κ + 1) ^ (2 * Module.finrank ℝ V + 2) := by
  calc (tupleTrace (halfOpenAffineSlabs V) x).card
      ≤ (tupleTrace (interClass (linearOpenHalfspaces V) (linearClosedHalfspaces V)) x).card :=
        Finset.card_le_card (tupleTrace_mono (halfOpenAffineSlabs_subset_interClass V) x)
    _ ≤ (tupleTrace (linearOpenHalfspaces V) x).card *
          (tupleTrace (linearClosedHalfspaces V) x).card :=
        card_tupleTrace_interClass_le_mul _ _ x
    _ ≤ (Fintype.card κ + 1) ^ (Module.finrank ℝ V + 1) *
          (Fintype.card κ + 1) ^ (Module.finrank ℝ V + 1) :=
        Nat.mul_le_mul (card_tupleTrace_linearOpenHalfspaces_le x)
          (card_tupleTrace_linearClosedHalfspaces_le x)
    _ = (Fintype.card κ + 1) ^ (2 * Module.finrank ℝ V + 2) := by
        rw [← pow_add]; congr 1; omega

end FiniteDimensionalVC
end AffineHalfspacesAndSlabs

section EuclideanSharpness

/-- **Sharpness of Radon's VC dimension bound**: on `EuclideanSpace ℝ (Fin d)`,
`linearClosedHalfspaces` shatters $\{0\} \cup \{e_0, \dots, e_{d-1}\}$ of cardinality $d + 1$, and
therefore fails `HasVCDimLe _ d` for every $d \in \mathbb{N}$. -/
theorem not_hasVCDimLe_linearClosedHalfspaces_euclidean (d : ℕ) :
    ¬ HasVCDimLe (linearClosedHalfspaces (EuclideanSpace ℝ (Fin d))) d := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let e : Fin d → E := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have he_ne_zero : ∀ i : Fin d, e i ≠ 0 := fun i h ↦ by
    have hi : (e i).ofLp i = (0 : E).ofLp i := congrArg (fun z : E ↦ z.ofLp i) h
    simp [e] at hi
  have he_inj : Function.Injective e := fun i j hij ↦ by
    by_contra hne
    have hi : (e i).ofLp i = (e j).ofLp i := congrArg (fun z : E ↦ z.ofLp i) hij
    simp [e, hne] at hi
  let B : Finset E := Finset.univ.image e
  have h0B : (0 : E) ∉ B := fun h0 ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h0; exact he_ne_zero i hi
  let S : Finset E := insert 0 B
  have hcard : S.card = d + 1 := by
    rw [Finset.card_insert_of_notMem h0B, Finset.card_image_of_injective _ he_inj, Finset.card_fin,
      Nat.add_comm]
  rw [hasVCDimLe_iff]
  intro hvc
  refine hvc S hcard (shattersSet_iff.mpr fun T hTS ↦ ?_)
  let t : ℝ := if (0 : E) ∈ T then 0 else -1
  let w : Fin d → ℝ := fun i ↦ if e i ∈ T then t else t + 1
  let φ : E →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ ∑ i : Fin d, w i * z.ofLp i
      map_add' := fun x y ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ mul_add (w i) (x.ofLp i) (y.ofLp i)
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change w i * (c * x.ofLp i) = c * (w i * x.ofLp i)
        ring }
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφe : ∀ j : Fin d, φ (e j) = w j := fun j ↦ by
    simp only [φ, e, LinearMap.coe_mk, AddHom.coe_mk, PiLp.ofLp_single, Pi.single_apply]
    rw [Finset.sum_eq_single j] <;> simp +contextual
  refine ⟨{z : E | φ z ≤ t}, ⟨φ, t, rfl⟩, Subset.antisymm ?_ ?_⟩
  · rintro z ⟨hzS, hzt⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hzS) with rfl | hzB
    · by_contra h0T; change φ 0 ≤ t at hzt; rw [hφ0] at hzt; simp [t, h0T] at hzt; norm_num at hzt
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzB
      by_contra hjT; change φ (e j) ≤ t at hzt; rw [hφe j] at hzt; simp [w, hjT] at hzt; linarith
  · intro z hzT
    refine ⟨hTS hzT, ?_⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp (hTS hzT)) with rfl | hzB
    · change φ 0 ≤ t; rw [hφ0]; simp [t, hzT]
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzB
      change φ (e j) ≤ t; rw [hφe j]; simp [w, hzT]

end EuclideanSharpness

/-! ### 3. Countable Dense Reduction on Real Inner Product Spaces -/

section InnerProductRepresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def innerRightLinear (v : E) : E →ₗ[ℝ] ℝ where
  toFun z := inner ℝ z v
  map_add' x y := inner_add_left x y v
  map_smul' c x := by simp [real_inner_smul_left]

/-- Countable rational closed halfspace family
$\mathcal{H}_{\le, \mathbb{Q}}(D) := \{\{z \in E \mid \langle z, v \rangle \le q\} :
v \in D,\, q \in \mathbb{Q}\}$ over a subset $D \subseteq E$. -/
def rationalClosedHalfspaces (D : Set E) : Set (Set E) :=
  {H | ∃ v ∈ D, ∃ q : ℚ, H = {z : E | inner ℝ z v ≤ (q : ℝ)}}

/-- Definitional expansion of `rationalClosedHalfspaces`. -/
lemma rationalClosedHalfspaces_def (D : Set E) :
    rationalClosedHalfspaces D = {H | ∃ v ∈ D, ∃ q : ℚ, H = {z : E | inner ℝ z v ≤ (q : ℝ)}} :=
  rfl

@[simp, grind =] theorem mem_rationalClosedHalfspaces_iff {D : Set E} {H : Set E} :
    H ∈ rationalClosedHalfspaces D ↔ ∃ v ∈ D, ∃ q : ℚ, H = {z : E | inner ℝ z v ≤ (q : ℝ)} :=
  Iff.rfl

/-- Every set in `rationalClosedHalfspaces D` is a closed affine halfspace on $E$. -/
theorem rationalClosedHalfspaces_subset_linearClosedHalfspaces (D : Set E) :
    rationalClosedHalfspaces D ⊆ linearClosedHalfspaces E := by
  rintro H ⟨v, _, q, rfl⟩; exact ⟨innerRightLinear v, (q : ℝ), rfl⟩

/-- Countability of `rationalClosedHalfspaces D` when $D \subseteq E$ is countable. -/
theorem countable_rationalClosedHalfspaces {D : Set E} (hD : D.Countable) :
    (rationalClosedHalfspaces D).Countable := by
  refine ((hD.prod (countable_univ : (Set.univ : Set ℚ).Countable)).image
    fun p : E × ℚ ↦ {z : E | inner ℝ z p.1 ≤ (p.2 : ℝ)}).mono ?_
  rintro H ⟨v, hv, q, rfl⟩; exact ⟨(v, q), ⟨hv, trivial⟩, rfl⟩

section RieszHalfspaces
variable [FiniteDimensional ℝ E]

/-- On a finite-dimensional real inner product space $E$, Riesz duality identifies inner-product
closed halfspaces $\{z \in E \mid \langle z, u \rangle \le t\}$ with `linearClosedHalfspaces E`. -/
theorem innerClosedHalfspaces_eq_linearClosedHalfspaces :
    {H : Set E | ∃ u : E, ∃ t : ℝ, H = {z : E | inner ℝ z u ≤ t}} = linearClosedHalfspaces E := by
  ext H; simp only [mem_ofPred_eq, mem_linearClosedHalfspaces_iff]
  refine ⟨fun ⟨u, t, hH⟩ ↦ ⟨innerRightLinear u, t, hH⟩, ?_⟩
  rintro ⟨φ, t, rfl⟩
  let u : E := (InnerProductSpace.toDual ℝ E).symm φ.toContinuousLinearMap
  refine ⟨u, t, ?_⟩; ext z
  have hinner : inner ℝ z u = φ z := by
    rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E)
  simp [hinner]

/-- On a finite-dimensional real inner product space $E$, Riesz duality identifies inner-product
half-open slabs $\{z \in E \mid a < \langle z, u \rangle \le b\}$ with `halfOpenAffineSlabs E`. -/
theorem innerHalfOpenSlabs_eq_halfOpenAffineSlabs :
    {S : Set E | ∃ u : E, ∃ a b : ℝ, S = {z : E | a < inner ℝ z u ∧ inner ℝ z u ≤ b}} =
      halfOpenAffineSlabs E := by
  ext S; simp only [mem_ofPred_eq, mem_halfOpenAffineSlabs_iff]
  refine ⟨fun ⟨u, a, b, hS⟩ ↦ ⟨innerRightLinear u, a, b, hS⟩, ?_⟩
  rintro ⟨φ, a, b, rfl⟩
  let u : E := (InnerProductSpace.toDual ℝ E).symm φ.toContinuousLinearMap
  refine ⟨u, a, b, ?_⟩; ext z
  have hinner : inner ℝ z u = φ z := by
    rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E)
  simp [hinner]

end RieszHalfspaces
private lemma abs_inner_sub_le_half_of_mem_closedBall {u v z : E} {R η : ℝ} (hη : 0 < η)
    (hz : z ∈ Metric.closedBall (0 : E) R) (hvu : ‖v - u‖ < η / (2 * R)) :
    |inner ℝ z v - inner ℝ z u| ≤ η / 2 := by
  have hz_norm : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  rcases eq_or_lt_of_le ((norm_nonneg z).trans hz_norm) with rfl | hR_pos
  · simp only [norm_le_zero_iff.mp hz_norm, inner_zero_left, sub_self, abs_zero]; positivity
  · calc |inner ℝ z v - inner ℝ z u| = |inner ℝ z (v - u)| := by rw [← inner_sub_right]
      _ ≤ ‖z‖ * ‖v - u‖ := abs_real_inner_le_norm z (v - u)
      _ ≤ R * (η / (2 * R)) := mul_le_mul hz_norm hvu.le (norm_nonneg _) hR_pos.le
      _ = η / 2 := by field_simp [hR_pos.ne']

end InnerProductRepresentation

section DenseApproximation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Countable rational small-mass slab family
$\mathcal{S}_{\mathbb{Q}}(D, P, m) := \{\{z \in E \mid q_1 < \langle z, v \rangle \le q_2\} :
v \in D,\, q_1, q_2 \in \mathbb{Q},\, P_{\mathbb{R}}(S) \le m\}$. -/
def rationalSmallMassSlabs (D : Set E) (P : Measure E) (m : ℝ) : Set (Set E) :=
  {S | ∃ v ∈ D, ∃ q₁ q₂ : ℚ,
    S = {z : E | (q₁ : ℝ) < inner ℝ z v ∧ inner ℝ z v ≤ (q₂ : ℝ)} ∧ P.real S ≤ m}

/-- Definitional expansion of `rationalSmallMassSlabs`. -/
lemma rationalSmallMassSlabs_def (D : Set E) (P : Measure E) (m : ℝ) :
    rationalSmallMassSlabs D P m =
      {S | ∃ v ∈ D, ∃ q₁ q₂ : ℚ,
        S = {z : E | (q₁ : ℝ) < inner ℝ z v ∧ inner ℝ z v ≤ (q₂ : ℝ)} ∧ P.real S ≤ m} := rfl

@[simp, grind =] theorem mem_rationalSmallMassSlabs_iff {D : Set E} {P : Measure E} {m : ℝ}
    {S : Set E} :
    S ∈ rationalSmallMassSlabs D P m ↔
      ∃ v ∈ D, ∃ q₁ q₂ : ℚ,
        S = {z : E | (q₁ : ℝ) < inner ℝ z v ∧ inner ℝ z v ≤ (q₂ : ℝ)} ∧ P.real S ≤ m :=
  Iff.rfl

/-- Every set in `rationalSmallMassSlabs D P m` belongs to `halfOpenAffineSlabs E`. -/
theorem rationalSmallMassSlabs_subset_halfOpenAffineSlabs (D : Set E) (P : Measure E) (m : ℝ) :
    rationalSmallMassSlabs D P m ⊆ halfOpenAffineSlabs E := by
  rintro S ⟨v, _, q₁, q₂, rfl, _⟩; exact ⟨innerRightLinear v, (q₁ : ℝ), (q₂ : ℝ), rfl⟩

/-- Countability of `rationalSmallMassSlabs D P m` when $D \subseteq E$ is countable. -/
theorem countable_rationalSmallMassSlabs {D : Set E} (hD : D.Countable) (P : Measure E) (m : ℝ) :
    (rationalSmallMassSlabs D P m).Countable := by
  refine ((hD.prod (countable_univ : (Set.univ : Set (ℚ × ℚ)).Countable)).image
    fun p : E × (ℚ × ℚ) ↦
      {z : E | (p.2.1 : ℝ) < inner ℝ z p.1 ∧ inner ℝ z p.1 ≤ (p.2.2 : ℝ)}).mono ?_
  rintro S ⟨v, hv, q₁, q₂, rfl, _⟩; exact ⟨(v, (q₁, q₂)), ⟨hv, trivial⟩, rfl⟩

/-- When $D$ is nonempty and $0 \le m$, `∅` belongs to `rationalSmallMassSlabs D P m` (via
$q_1 = q_2 = 0$), so `rationalSmallMassSlabs D P m` is nonempty. -/
theorem empty_mem_rationalSmallMassSlabs {D : Set E} (hD : D.Nonempty) (P : Measure E)
    {m : ℝ} (hm : 0 ≤ m) : (∅ : Set E) ∈ rationalSmallMassSlabs D P m := by
  obtain ⟨v₀, hv₀⟩ := hD; exact ⟨v₀, hv₀, 0, 0, by ext z; simp, by simp [hm]⟩

section BorelDenseApproximation
variable [BorelSpace E]

private lemma measurableSet_inner_le (u : E) (t : ℝ) :
    MeasurableSet {z : E | inner ℝ z u ≤ t} :=
  (isClosed_le (continuous_id.inner continuous_const) continuous_const).measurableSet

private lemma measurableSet_inner_slab (u : E) (a b : ℝ) :
    MeasurableSet {z : E | a < inner ℝ z u ∧ inner ℝ z u ≤ b} := by
  change MeasurableSet ({z : E | a < inner ℝ z u} ∩ {z : E | inner ℝ z u ≤ b})
  exact (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet.inter
    (measurableSet_inner_le u b)

private lemma exists_pos_slack {κ : Type*} [Finite κ] (g : κ → ℝ) (t : ℝ) :
    ∃ δ > 0, ∀ i : κ, t < g i → t + δ ≤ g i := by
  classical
  cases nonempty_fintype κ
  let I : Finset κ := Finset.univ.filter fun i : κ ↦ t < g i
  by_cases hI : I.Nonempty
  · refine ⟨I.inf' hI fun i ↦ g i - t,
      (Finset.lt_inf'_iff hI).mpr fun i hi ↦ sub_pos.mpr (Finset.mem_filter.mp hi).2,
      fun i hi ↦ ?_⟩
    have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    linarith [Finset.inf'_le (fun j ↦ g j - t) hiI]
  · refine ⟨1, zero_lt_one, fun i hi ↦ ?_⟩
    have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    exact False.elim (hI ⟨i, hiI⟩)

private lemma tendsto_measureReal_iInter_empty {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsFiniteMeasure P] {A : ℕ → Set α} (hmeas : ∀ k, MeasurableSet (A k)) (hanti : Antitone A)
    (hinter : (⋂ k : ℕ, A k) = ∅) :
    Tendsto (fun k ↦ P.real (A k)) atTop (𝓝 0) := by
  have ht := tendsto_measure_iInter_atTop (fun k ↦ (hmeas k).nullMeasurableSet) hanti
    ⟨0, measure_ne_top P _⟩
  rw [hinter, measure_empty] at ht
  exact ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht).congr fun _ ↦ rfl

private lemma exists_slab_measureReal_le (P : Measure E) [IsFiniteMeasure P] (u : E) (s : ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ c > 0, P.real {z : E | s < inner ℝ z u ∧ inner ℝ z u ≤ s + c} ≤ γ := by
  let A : ℕ → Set E := fun k ↦
    {z : E | s < inner ℝ z u ∧ inner ℝ z u ≤ s + 1 / ((k : ℝ) + 1)}
  have hanti : Antitone A := fun m k hmk z hz ↦ ⟨hz.1, hz.2.trans (by gcongr)⟩
  have hinter : (⋂ k : ℕ, A k) = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
    simp only [mem_iInter, A, mem_ofPred_eq] at hz
    have hs : s < inner ℝ z u := (hz 0).1
    have hle : inner ℝ z u - s ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat fun k ↦ by linarith [(hz k).2]
    linarith
  obtain ⟨k, hk⟩ := ((tendsto_measureReal_iInter_empty P
    (fun _ ↦ measurableSet_inner_slab u s _) hanti hinter).eventually (Iio_mem_nhds hγ)).exists
  exact ⟨1 / ((k : ℝ) + 1), by positivity, hk.le⟩

omit [InnerProductSpace ℝ E] in
private lemma exists_compl_closedBall_measureReal_le (P : Measure E) [IsFiniteMeasure P]
    (R₀ : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ R ≥ R₀, 0 < R ∧ P.real (Metric.closedBall (0 : E) R)ᶜ ≤ γ := by
  let B : ℕ → Set E := fun k ↦ (Metric.closedBall (0 : E) (max R₀ 1 + (k : ℝ)))ᶜ
  have hanti : Antitone B := fun m k hmk ↦ compl_subset_compl.mpr
    (Metric.closedBall_subset_closedBall (by have := Nat.cast_le (α := ℝ).mpr hmk; linarith))
  have hinter : (⋂ k : ℕ, B k) = ∅ := by
    ext z; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, B, mem_compl_iff,
      Metric.mem_closedBall, dist_zero_right, not_not]
    obtain ⟨k, hk⟩ := exists_nat_ge ‖z‖; exact ⟨k, hk.trans (by linarith [le_max_right R₀ 1])⟩
  obtain ⟨k, hk⟩ := ((tendsto_measureReal_iInter_empty P
    (fun _ ↦ Metric.isClosed_closedBall.isOpen_compl.measurableSet) hanti hinter).eventually
      (Iio_mem_nhds hγ)).exists
  exact ⟨max R₀ 1 + (k : ℝ), by linarith [le_max_left R₀ 1, Nat.cast_nonneg (α := ℝ) k],
    by linarith [le_max_right R₀ 1, Nat.cast_nonneg (α := ℝ) k], hk.le⟩

private lemma threshold_iff_of_slack {w w' s r η : ℝ} (hdiff : |w' - w| ≤ η / 2)
    (hr1 : s + η < r) (hr2 : r < s + 2 * η) (hslack : s < w → s + 3 * η ≤ w) :
    w' ≤ r ↔ w ≤ s := by
  obtain ⟨hd1, hd2⟩ := abs_sub_le_iff.mp hdiff
  refine ⟨fun hw' ↦ ?_, fun hw ↦ by linarith⟩
  by_contra! hgt; linarith [hslack hgt]

/-- **Unconditional ball-and-slack rational approximation for closed halfspaces**: for every finite
measure $P$ on $E$, dense $D \subseteq E$, finite sample $x : \kappa \to E$, direction $u \in E$,
threshold $t \in \mathbb{R}$, and $\varepsilon > 0$, some
$H' \in \mathrm{rationalClosedHalfspaces}\,D$ agrees with $\{z \mid \langle z, u \rangle \le t\}$
on every sample point $x_i$ and approximates its $P$-measure within $\varepsilon$. -/
theorem exists_rationalClosedHalfspace_sample_and_measure_approx (P : Measure E) [IsFiniteMeasure P]
    {D : Set E} (hD_dense : Dense D) {κ : Type*} [Finite κ] (x : κ → E) (u : E) (t : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H' ∈ rationalClosedHalfspaces D,
      (∀ i : κ, x i ∈ H' ↔ inner ℝ (x i) u ≤ t) ∧
      |P.real H' - P.real {z : E | inner ℝ z u ≤ t}| ≤ ε := by
  cases nonempty_fintype κ
  let Rx : ℝ := ∑ i : κ, ‖x i‖
  obtain ⟨δx, hδx_pos, hδx⟩ := exists_pos_slack (fun i ↦ inner ℝ (x i) u) t
  obtain ⟨c, hc_pos, hc_meas⟩ := exists_slab_measureReal_le P u t (half_pos hε)
  obtain ⟨R, hR_ge, hR_pos, hB_compl⟩ :=
    exists_compl_closedBall_measureReal_le P (Rx + 1) (half_pos hε)
  let η : ℝ := min (δx / 3) (c / 3)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_δ : 3 * η ≤ δx := by have := min_le_left (δx / 3) (c / 3); linarith
  have hη_c : 3 * η ≤ c := by have := min_le_right (δx / 3) (c / 3); linarith
  obtain ⟨v, hvD, hvu_dist⟩ :=
    Metric.mem_closure_iff.mp (hD_dense.closure_eq.symm ▸ mem_univ u) (η / (2 * R)) (by positivity)
  have hvu : ‖v - u‖ < η / (2 * R) := by simpa [dist_eq_norm'] using hvu_dist
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : t + η < t + 2 * η)
  let H : Set E := {z : E | inner ℝ z u ≤ t}
  let H' : Set E := {z : E | inner ℝ z v ≤ (q : ℝ)}
  let B : Set E := Metric.closedBall (0 : E) R
  let Sη : Set E := {z : E | t < inner ℝ z u ∧ inner ℝ z u ≤ t + 3 * η}
  have hSη_sub : Sη ⊆ {z : E | t < inner ℝ z u ∧ inner ℝ z u ≤ t + c} :=
    fun _ hz ↦ ⟨hz.1, hz.2.trans (by linarith)⟩
  have hSη_meas : P.real Sη ≤ ε / 2 := (measureReal_mono (μ := P) hSη_sub).trans hc_meas
  refine ⟨H', ⟨v, hvD, q, rfl⟩, fun i ↦ ?_, abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · have hxi_B : x i ∈ B := by
      simp only [B, Metric.mem_closedBall, dist_zero_right]
      linarith [Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) (Finset.mem_univ i)]
    exact threshold_iff_of_slack (abs_inner_sub_le_half_of_mem_closedBall hη_pos hxi_B hvu)
      hq1 hq2 fun hgt ↦ by linarith [hδx i hgt]
  · have hsub1 : H' ⊆ (H ∪ Sη) ∪ Bᶜ := fun z hz' ↦ by
      by_cases hzB : z ∈ B
      · refine Or.inl ?_
        have hdiff := (abs_sub_le_iff.mp
          (abs_inner_sub_le_half_of_mem_closedBall hη_pos hzB hvu)).2
        have hu_le : inner ℝ z u ≤ t + 3 * η := by
          change inner ℝ z v ≤ (q : ℝ) at hz'; linarith
        exact (le_or_gt (inner ℝ z u) t).elim Or.inl fun hgt ↦ Or.inr ⟨hgt, hu_le⟩
      · exact Or.inr hzB
    have hm1 := (measureReal_mono (μ := P) hsub1).trans (measureReal_union_le _ _)
    have hm1' := measureReal_union_le (μ := P) H Sη
    dsimp only [H] at hm1'; linarith
  · have hsub2 : H ⊆ H' ∪ Bᶜ := fun z hz ↦ by
      by_cases hzB : z ∈ B
      · refine Or.inl ?_
        have hdiff := (abs_sub_le_iff.mp
          (abs_inner_sub_le_half_of_mem_closedBall hη_pos hzB hvu)).1
        change inner ℝ z u ≤ t at hz; change inner ℝ z v ≤ (q : ℝ); linarith
      · exact Or.inr hzB
    have hm2 := (measureReal_mono (μ := P) hsub2).trans (measureReal_union_le _ _)
    dsimp only [H] at hm2; linarith

/-- **Unconditional ball-and-slack rational approximation for small-mass slabs**: for every finite
measure $P$ on $E$, dense $D \subseteq E$, $p_0 > 0$, sample $x : \kappa \to E$, $u \in E$,
$a < b$, and $S = \{z \mid a < \langle z, u \rangle \le b\}$ with $P_{\mathbb{R}}(S) \le p_0$,
every $\varepsilon > 0$ admits $S' \in \mathrm{rationalSmallMassSlabs}\,D\,P\,(2 p_0)$ matching $S$
on all $x_i$ with $|P_{\mathbb{R}}(S') - P_{\mathbb{R}}(S)| \le \varepsilon$. -/
theorem exists_rationalSmallMassSlab_sample_and_measure_approx (P : Measure E) [IsFiniteMeasure P]
    {D : Set E} (hD_dense : Dense D) {p₀ : ℝ} (hp₀ : 0 < p₀) {κ : Type*} [Finite κ]
    (x : κ → E) (u : E) {a b : ℝ} (hab : a < b)
    (hmass : P.real {z : E | a < inner ℝ z u ∧ inner ℝ z u ≤ b} ≤ p₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S' ∈ rationalSmallMassSlabs D P (2 * p₀),
      (∀ i : κ, x i ∈ S' ↔ a < inner ℝ (x i) u ∧ inner ℝ (x i) u ≤ b) ∧
      |P.real S' - P.real {z : E | a < inner ℝ z u ∧ inner ℝ z u ≤ b}| ≤ ε := by
  cases nonempty_fintype κ
  let γ : ℝ := min ε p₀
  have hγ_pos : 0 < γ := lt_min hε hp₀
  have hγ_ε : γ ≤ ε := min_le_left ε p₀
  have hγ_p₀ : γ ≤ p₀ := min_le_right ε p₀
  let Rx : ℝ := ∑ i : κ, ‖x i‖
  obtain ⟨δa, hδa_pos, hδa⟩ := exists_pos_slack (fun i ↦ inner ℝ (x i) u) a
  obtain ⟨δb, hδb_pos, hδb⟩ := exists_pos_slack (fun i ↦ inner ℝ (x i) u) b
  obtain ⟨ca, hca_pos, hca_meas⟩ := exists_slab_measureReal_le P u a (by positivity : 0 < γ / 3)
  obtain ⟨cb, hcb_pos, hcb_meas⟩ := exists_slab_measureReal_le P u b (by positivity : 0 < γ / 3)
  obtain ⟨R, hR_ge, hR_pos, hB_compl⟩ :=
    exists_compl_closedBall_measureReal_le P (Rx + 1) (by positivity : 0 < γ / 3)
  let η : ℝ := min (min ((b - a) / 4) (min (δa / 3) (δb / 3))) (min (ca / 3) (cb / 3))
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
    (lt_min (by positivity) (by positivity))
  have hη_δa : 3 * η ≤ δa := by
    have h1 : η ≤ δa / 3 :=
      le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    linarith
  have hη_δb : 3 * η ≤ δb := by
    have h1 : η ≤ δb / 3 :=
      le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    linarith
  have hη_ca : 3 * η ≤ ca := by
    have h1 : η ≤ ca / 3 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hη_cb : 3 * η ≤ cb := by
    have h1 : η ≤ cb / 3 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  obtain ⟨v, hvD, hvu_dist⟩ :=
    Metric.mem_closure_iff.mp (hD_dense.closure_eq.symm ▸ mem_univ u) (η / (2 * R)) (by positivity)
  have hvu : ‖v - u‖ < η / (2 * R) := by simpa [dist_eq_norm'] using hvu_dist
  obtain ⟨q₁, hq₁_1, hq₁_2⟩ := exists_rat_btwn (by linarith : a + η < a + 2 * η)
  obtain ⟨q₂, hq₂_1, hq₂_2⟩ := exists_rat_btwn (by linarith : b + η < b + 2 * η)
  let S : Set E := {z : E | a < inner ℝ z u ∧ inner ℝ z u ≤ b}
  let S' : Set E := {z : E | (q₁ : ℝ) < inner ℝ z v ∧ inner ℝ z v ≤ (q₂ : ℝ)}
  let B : Set E := Metric.closedBall (0 : E) R
  let Sa : Set E := {z : E | a < inner ℝ z u ∧ inner ℝ z u ≤ a + 3 * η}
  let Sb : Set E := {z : E | b < inner ℝ z u ∧ inner ℝ z u ≤ b + 3 * η}
  have hSa_sub : Sa ⊆ {z : E | a < inner ℝ z u ∧ inner ℝ z u ≤ a + ca} :=
    fun _ hz ↦ ⟨hz.1, hz.2.trans (by linarith)⟩
  have hSb_sub : Sb ⊆ {z : E | b < inner ℝ z u ∧ inner ℝ z u ≤ b + cb} :=
    fun _ hz ↦ ⟨hz.1, hz.2.trans (by linarith)⟩
  have hSa_meas : P.real Sa ≤ γ / 3 := (measureReal_mono (μ := P) hSa_sub).trans hca_meas
  have hSb_meas : P.real Sb ≤ γ / 3 := (measureReal_mono (μ := P) hSb_sub).trans hcb_meas
  have hsub_up : S' ⊆ (S ∪ Sb) ∪ Bᶜ := fun z hz' ↦ by
    by_cases hzB : z ∈ B
    · refine Or.inl ?_
      obtain ⟨hq1z, hzq2⟩ : (q₁ : ℝ) < inner ℝ z v ∧ inner ℝ z v ≤ (q₂ : ℝ) := hz'
      obtain ⟨hd1, hd2⟩ :=
        abs_sub_le_iff.mp (abs_inner_sub_le_half_of_mem_closedBall hη_pos hzB hvu)
      have hgt_a : a < inner ℝ z u := by linarith
      have hle_b3 : inner ℝ z u ≤ b + 3 * η := by linarith
      exact (le_or_gt (inner ℝ z u) b).elim (fun hleb ↦ Or.inl ⟨hgt_a, hleb⟩)
        fun hgtb ↦ Or.inr ⟨hgtb, hle_b3⟩
    · exact Or.inr hzB
  have hS'_le : P.real S' ≤ P.real S + γ := by
    have hm1 := (measureReal_mono (μ := P) hsub_up).trans (measureReal_union_le _ _)
    have hm1' := measureReal_union_le (μ := P) S Sb
    linarith
  have hsub_low : S ⊆ (S' ∪ Sa) ∪ Bᶜ := fun z hz ↦ by
    by_cases hzB : z ∈ B
    · refine Or.inl ?_
      obtain ⟨hazu, hzub⟩ : a < inner ℝ z u ∧ inner ℝ z u ≤ b := hz
      obtain ⟨hd1, hd2⟩ :=
        abs_sub_le_iff.mp (abs_inner_sub_le_half_of_mem_closedBall hη_pos hzB hvu)
      have hv_le_q2 : inner ℝ z v ≤ (q₂ : ℝ) := by linarith
      exact (le_or_gt (inner ℝ z u) (a + 3 * η)).elim (fun hlea ↦ Or.inr ⟨hazu, hlea⟩)
        fun hgta ↦ Or.inl ⟨by linarith, hv_le_q2⟩
    · exact Or.inr hzB
  have hS_le : P.real S ≤ P.real S' + γ := by
    have hm2 := (measureReal_mono (μ := P) hsub_low).trans (measureReal_union_le _ _)
    have hm2' := measureReal_union_le (μ := P) S' Sa
    linarith
  have hS_eq : P.real S = P.real {z : E | a < inner ℝ z u ∧ inner ℝ z u ≤ b} := rfl
  refine ⟨S', ⟨v, hvD, q₁, q₂, rfl, by linarith⟩, fun i ↦ ?_,
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩
  have hxi_B : x i ∈ B := by
    simp only [B, Metric.mem_closedBall, dist_zero_right]
    linarith [Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) (Finset.mem_univ i)]
  have hdiff := abs_inner_sub_le_half_of_mem_closedBall hη_pos hxi_B hvu
  have hiff_a := threshold_iff_of_slack hdiff hq₁_1 hq₁_2 fun hgt ↦ by linarith [hδa i hgt]
  have hiff_b := threshold_iff_of_slack hdiff hq₂_1 hq₂_2 fun hgt ↦ by linarith [hδb i hgt]
  exact and_congr (not_le.symm.trans ((not_congr hiff_a).trans not_le)) hiff_b

section FiniteDimensionalReduction
variable [FiniteDimensional ℝ E]

private lemma measurableSet_of_mem_linearClosedHalfspaces {H : Set E}
    (hH : H ∈ linearClosedHalfspaces E) : MeasurableSet H := by
  rw [← innerClosedHalfspaces_eq_linearClosedHalfspaces] at hH
  obtain ⟨u, t, rfl⟩ := hH; exact measurableSet_inner_le u t

private lemma measurableSet_of_mem_halfOpenAffineSlabs {S : Set E}
    (hS : S ∈ halfOpenAffineSlabs E) : MeasurableSet S := by
  rw [← innerHalfOpenSlabs_eq_halfOpenAffineSlabs] at hS
  obtain ⟨u, a, b, rfl⟩ := hS; exact measurableSet_inner_slab u a b

private lemma bddAbove_discrepancy_indicatorClass {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (P : Measure α) [IsProbabilityMeasure P] (𝒞 : Set (Set α)) (x : κ → α) :
    BddAbove ((fun f ↦ |empiricalExpectation x f - ∫ z, f z ∂P|) '' indicatorClass 𝒞) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  have hf_abs : ∀ z, |f z| ≤ 1 := abs_le_one_of_mem_indicatorClass hf
  have h1 : |empiricalExpectation x f| ≤ 1 := by
    rcases isEmpty_or_nonempty κ with hκ | hκ; · simp
    have hpos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
    rw [empiricalExpectation_def, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    exact (mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hf_abs (x i)))
      (inv_nonneg.mpr hpos.le)).trans_eq (by simp [hpos.ne'])
  have h2 : |∫ z, f z ∂P| ≤ 1 := by
    calc |∫ z, f z ∂P| ≤ ∫ z, ‖f z‖ ∂P := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f
      _ ≤ ∫ _ : α, (1 : ℝ) ∂P := by
          by_cases hint : Integrable (fun z ↦ ‖f z‖) P
          · exact integral_mono hint (integrable_const 1) fun z ↦ by
              simpa [Real.norm_eq_abs] using hf_abs z
          · rw [integral_undef hint]; simp
      _ = 1 := by simp
  linarith [abs_sub (empiricalExpectation x f) (∫ z, f z ∂P)]

/-- **Exact uncountable-to-countable discrepancy reduction for closed affine halfspaces**: on any
finite-dimensional real inner product space $E$ with Borel probability measure $P$ and dense subset
$D \subseteq E$, `empiricalSupDiscrepancy` over `linearClosedHalfspaces E` agrees identically at
every sample $x : \kappa \to E$ with `empiricalSupDiscrepancy` over `rationalClosedHalfspaces D`. -/
theorem empiricalSupDiscrepancy_linearClosedHalfspaces_eq_rational (P : Measure E)
    [IsProbabilityMeasure P] {D : Set E} (hD_dense : Dense D) {κ : Type*} [Fintype κ]
    (x : κ → E) :
    empiricalSupDiscrepancy P (indicatorClass (linearClosedHalfspaces E)) x =
      empiricalSupDiscrepancy P (indicatorClass (rationalClosedHalfspaces D)) x := by
  have hbdd_all := bddAbove_discrepancy_indicatorClass P (linearClosedHalfspaces E) x
  have hbdd_rat := bddAbove_discrepancy_indicatorClass P (rationalClosedHalfspaces D) x
  refine le_antisymm ?_
    (empiricalSupDiscrepancy_mono
      (indicatorClass_mono (rationalClosedHalfspaces_subset_linearClosedHalfspaces D)) hbdd_all)
  rw [empiricalSupDiscrepancy_le_iff (empiricalSupDiscrepancy_nonneg _ _ _) hbdd_all]
  intro f hf
  obtain ⟨H, hH, rfl⟩ := mem_indicatorClass_iff.mp hf
  rw [← innerClosedHalfspaces_eq_linearClosedHalfspaces] at hH
  obtain ⟨u, t, rfl⟩ := hH
  rw [integral_indicator_one (measurableSet_inner_le u t)]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨H', hH'_mem, hH'_samp, hH'_meas⟩ :=
    exists_rationalClosedHalfspace_sample_and_measure_approx P hD_dense x u t hε
  have hH'_mset : MeasurableSet H' :=
    measurableSet_of_mem_linearClosedHalfspaces
      (rationalClosedHalfspaces_subset_linearClosedHalfspaces D hH'_mem)
  have hemp_eq : empiricalExpectation x (H'.indicator (1 : E → ℝ)) =
      empiricalExpectation x ({z : E | inner ℝ z u ≤ t}.indicator (1 : E → ℝ)) := by
    rw [empiricalExpectation_def, empiricalExpectation_def]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    by_cases hi : inner ℝ (x i) u ≤ t
    · have hi' : x i ∈ H' := (hH'_samp i).mpr hi; simp [hi, hi']
    · have hi' : x i ∉ H' := fun h ↦ hi ((hH'_samp i).mp h); simp [hi, hi']
  have hle_sup := abs_sub_le_empiricalSupDiscrepancy hbdd_rat (indicator_mem_indicatorClass hH'_mem)
  rw [integral_indicator_one hH'_mset, hemp_eq] at hle_sup
  linarith [abs_sub_le (empiricalExpectation x ({z : E | inner ℝ z u ≤ t}.indicator (1 : E → ℝ)))
    (P.real H') (P.real {z : E | inner ℝ z u ≤ t}), abs_sub_comm (P.real H')
    (P.real {z : E | inner ℝ z u ≤ t})]

/-- **Unconditional small-mass slab discrepancy domination by countable rational slabs**: on any
finite-dimensional real inner product space $E$ with Borel probability measure $P$, dense
$D \subseteq E$, and $p_0 > 0$, every $S \in \mathrm{halfOpenAffineSlabs}\,E$ satisfying
$P_{\mathbb{R}}(S) \le p_0$ has empirical discrepancy at $x : \kappa \to E$ bounded by
`empiricalSupDiscrepancy P (indicatorClass (rationalSmallMassSlabs D P (2 * p₀))) x`. -/
theorem abs_empiricalExpectation_sub_measureReal_le_rationalSmallMassSlabs (P : Measure E)
    [IsProbabilityMeasure P] {D : Set E} (hD_dense : Dense D) {p₀ : ℝ} (hp₀ : 0 < p₀)
    {κ : Type*} [Fintype κ] (x : κ → E) {S : Set E} (hS : S ∈ halfOpenAffineSlabs E)
    (hmass : P.real S ≤ p₀) :
    |empiricalExpectation x (S.indicator (1 : E → ℝ)) - P.real S| ≤
      empiricalSupDiscrepancy P (indicatorClass (rationalSmallMassSlabs D P (2 * p₀))) x := by
  rw [← innerHalfOpenSlabs_eq_halfOpenAffineSlabs] at hS
  obtain ⟨u, a, b, rfl⟩ := hS
  rcases le_or_gt b a with hba | hab
  · have hemp_set : {z : E | a < inner ℝ z u ∧ inner ℝ z u ≤ b} = ∅ := by
      ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]; intro h; linarith
    rw [hemp_set, indicator_empty, show (fun _ : E ↦ (0 : ℝ)) = (0 : E → ℝ) from rfl,
      empiricalExpectation_zero, measureReal_empty, sub_self, abs_zero]
    exact empiricalSupDiscrepancy_nonneg P
      (indicatorClass (rationalSmallMassSlabs D P (2 * p₀))) x
  · have hbdd_rat := bddAbove_discrepancy_indicatorClass P (rationalSmallMassSlabs D P (2 * p₀)) x
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨S', hS'_mem, hS'_samp, hS'_meas⟩ :=
      exists_rationalSmallMassSlab_sample_and_measure_approx P hD_dense hp₀ x u hab hmass hε
    have hS'_mset : MeasurableSet S' :=
      measurableSet_of_mem_halfOpenAffineSlabs
        (rationalSmallMassSlabs_subset_halfOpenAffineSlabs D P (2 * p₀) hS'_mem)
    have hemp_eq : empiricalExpectation x (S'.indicator (1 : E → ℝ)) =
        empiricalExpectation x
          ({z : E | a < inner ℝ z u ∧ inner ℝ z u ≤ b}.indicator (1 : E → ℝ)) := by
      rw [empiricalExpectation_def, empiricalExpectation_def]
      refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
      by_cases hi : a < inner ℝ (x i) u ∧ inner ℝ (x i) u ≤ b
      · have hi' : x i ∈ S' := (hS'_samp i).mpr hi; simp [hi, hi']
      · have hi' : x i ∉ S' := fun h ↦ hi ((hS'_samp i).mp h); simp [hi, hi']
    have hle_sup :=
      abs_sub_le_empiricalSupDiscrepancy hbdd_rat (indicator_mem_indicatorClass hS'_mem)
    rw [integral_indicator_one hS'_mset, hemp_eq] at hle_sup
    linarith [abs_sub_le
      (empiricalExpectation x ({z : E | a < inner ℝ z u ∧ inner ℝ z u ≤ b}.indicator (1 : E → ℝ)))
      (P.real S') (P.real {z : E | a < inner ℝ z u ∧ inner ℝ z u ≤ b}),
      abs_sub_comm (P.real S') (P.real {z : E | a < inner ℝ z u ∧ inner ℝ z u ≤ b})]

end FiniteDimensionalReduction
end BorelDenseApproximation
end DenseApproximation

/-! ### 4. Local Variance-Sensitive Empirical Discrepancy Bound and Geometric Specializations -/

section LocalDiscrepancyAndGeometricBounds

private lemma sqrt_le_am_gm_div {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    √u ≤ √v / 2 + u / (2 * √v) := by
  have hsv_pos : 0 < 2 * √v := mul_pos zero_lt_two (Real.sqrt_pos.mpr hv)
  have hexp : (√u - √v) ^ 2 = u - 2 * √u * √v + v := by
    rw [sub_sq, Real.sq_sqrt hu, Real.sq_sqrt hv.le]
  have hdiv := (le_div_iff₀ hsv_pos).mpr (by linarith [sq_nonneg (√u - √v)] : √u * (2 * √v) ≤ v + u)
  refine hdiv.trans_eq ?_
  have hsv_ne : √v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  rw [add_div]; congr 1
  calc v / (2 * √v) = (√v * √v) / (2 * √v) := by rw [Real.mul_self_sqrt hv.le]
    _ = √v / 2 := by field_simp [hsv_ne]

private lemma self_bound_of_le_mul_sqrt_add {E p₀ B : ℝ} (hE : 0 ≤ E) (hp₀ : 0 < p₀)
    (hB : 0 ≤ B) (hle : E ≤ B * √(p₀ + E)) :
    E ≤ B * √p₀ + B ^ 2 := by
  have hsq : E ^ 2 ≤ B ^ 2 * (p₀ + E) :=
    (pow_le_pow_left₀ hE hle 2).trans_eq (by rw [mul_pow, Real.sq_sqrt (by linarith)])
  have hcomp : (E - B ^ 2 / 2) ^ 2 ≤ (B * √p₀ + B ^ 2 / 2) ^ 2 := by
    have hprod : 0 ≤ B ^ 3 * √p₀ := by positivity
    have hp_sq : (√p₀) ^ 2 = p₀ := Real.sq_sqrt hp₀.le
    nlinarith
  linarith [abs_le_of_sq_le_sq' hcomp (by positivity)]

/-- **Local variance-sensitive expected empirical discrepancy bound**: for a countable nonempty
measurable family $\mathcal{C}$ with $\sup_{C \in \mathcal{C}} P_{\mathbb{R}}(C) \le p_0$
($p_0 > 0$) and uniform sample trace bound $|\mathcal{C}|_x| \le M_{\mathrm{tr}}$
($M_{\mathrm{tr}} \ge 1$) at sample size $n \ge 1$, with $L := \log(2 M_{\mathrm{tr}})$,
$\mathbb{E}_{P^{\otimes n}} \|\hat{P}_X - P\|_{\mathcal{I}_{\mathcal{C}}} \le
2 \sqrt{2 p_0 L / n} + 8 L / n$. -/
theorem integral_empiricalSupDiscrepancy_indicatorClass_le_local {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {𝒞 : Set (Set α)}
    (hcount : 𝒞.Countable) (hne : 𝒞.Nonempty) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C)
    {p₀ : ℝ} (hp₀ : 0 < p₀) (hmass : ∀ C ∈ 𝒞, P.real C ≤ p₀)
    {M_tr : ℕ} (hM_tr : 1 ≤ M_tr) (htrace : ∀ x : Fin n → α, (tupleTrace 𝒞 x).card ≤ M_tr) :
    let L : ℝ := Real.log (2 * (M_tr : ℝ))
    ∫ x : Fin n → α, empiricalSupDiscrepancy P (indicatorClass 𝒞) x
        ∂Measure.pi (fun _ : Fin n ↦ P) ≤
      2 * √(2 * p₀ * L / n) + 8 * L / n := by
  classical
  intro L
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hL_nn : 0 ≤ L := Real.log_nonneg (by
    have : (1 : ℝ) ≤ M_tr := by exact_mod_cast hM_tr
    linarith)
  let μ : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P
  let W : (Fin n → α) → ℝ := empiricalSupDiscrepancy P (indicatorClass 𝒞)
  have hW_int : Integrable W μ :=
    integrable_empiricalSupDiscrepancy_of_bdd P hcount.indicatorClass
      (fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf) zero_le_one
      (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a)
  have hRad_int : Integrable (absEmpiricalRademacherComplexity (indicatorClass 𝒞)) μ :=
    integrable_absEmpiricalRademacherComplexity_of_bdd P hcount.indicatorClass
      (fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf) zero_le_one
      (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a)
  let EW : ℝ := ∫ x, W x ∂μ
  have hEW_nn : 0 ≤ EW := integral_nonneg fun x ↦ empiricalSupDiscrepancy_nonneg P _ x
  have hsym : EW ≤ 2 * ∫ x, absEmpiricalRademacherComplexity (indicatorClass 𝒞) x ∂μ := by
    simpa [EW, W, μ, absPopulationRademacherComplexity_def] using
      integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (κ := Fin n) P hcount.indicatorClass
        (fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf) zero_le_one
        (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a)
  have hpt_rad : ∀ x : Fin n → α,
      absEmpiricalRademacherComplexity (indicatorClass 𝒞) x ≤
        √(2 * L / n) * √(p₀ + W x) := fun x ↦ by
    let vecOf : Finset (Fin n) → (Fin n → ℝ) := fun s i ↦ if i ∈ s then 1 else 0
    have hinj : Function.Injective vecOf := fun s₁ s₂ h ↦ by
      ext i; have hi := congrFun h i
      by_cases h1 : i ∈ s₁ <;> by_cases h2 : i ∈ s₂ <;> simp_all [vecOf]
    let A : Finset (Fin n → ℝ) := (tupleTrace 𝒞 x).map ⟨vecOf, hinj⟩
    have hA_ne : A.Nonempty := (tupleTrace_nonempty_iff.mpr hne).map
    have hsub_eval : (fun f : α → ℝ ↦ fun i : Fin n ↦ f (x i)) '' indicatorClass 𝒞 ⊆
        (A : Set (Fin n → ℝ)) := by
      rintro _ ⟨_, ⟨C, hC, rfl⟩, rfl⟩
      refine Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨Finset.univ.filter fun i ↦ x i ∈ C,
        filter_mem_tupleTrace hC x, ?_⟩)
      ext i; by_cases hi : x i ∈ C <;> simp [vecOf, hi]
    have hA_bdd : ∃ C, ∀ v ∈ (A : Set (Fin n → ℝ)), ∀ i : Fin n, |v i| ≤ C :=
      ⟨1, fun v hv i ↦ by
        obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
        by_cases hi : i ∈ s <;> simp [vecOf, hi]⟩
    have hW_nn : 0 ≤ W x := empiricalSupDiscrepancy_nonneg P _ x
    have hR_eucl : ∀ v ∈ A, √(∑ i : Fin n, (v i) ^ 2) ≤ √((n : ℝ) * (p₀ + W x)) := fun v hv ↦ by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨C, hC, hsC⟩ := mem_tupleTrace_iff.mp hs
      refine Real.sqrt_le_sqrt ?_
      dsimp only [Function.Embedding.coeFn_mk]
      have hsq_sum : (∑ i : Fin n, (vecOf s i) ^ 2) =
          (n : ℝ) * empiricalExpectation x (C.indicator (1 : α → ℝ)) := by
        rw [empiricalExpectation_def, Fintype.card_fin, ← mul_assoc,
          mul_inv_cancel₀ hn_pos.ne', one_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : x i ∈ C
        · have his : i ∈ s := (hsC i).mpr hi; simp [vecOf, hi, his]
        · have his : i ∉ s := fun h ↦ hi ((hsC i).mp h); simp [vecOf, hi, his]
      rw [hsq_sum]
      refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
      have hdisc := abs_sub_le_empiricalSupDiscrepancy
        (bddAbove_discrepancy_indicatorClass P 𝒞 x) (indicator_mem_indicatorClass hC)
      rw [integral_indicator_one (hmeas C hC)] at hdisc
      linarith [(abs_sub_le_iff.mp hdisc).1, hmass C hC]
    have hcard_le : A.card ≤ M_tr := by simpa [A] using htrace x
    have hlog_le : Real.log (2 * (A.card : ℝ)) ≤ L :=
      Real.log_le_log (by exact_mod_cast Nat.mul_pos zero_lt_two hA_ne.card_pos)
        (by exact_mod_cast Nat.mul_le_mul_left 2 hcard_le)
    calc absEmpiricalRademacherComplexity (indicatorClass 𝒞) x
        = absRademacherComplexity ((fun f i ↦ f (x i)) '' indicatorClass 𝒞) :=
          absEmpiricalRademacherComplexity_eq_absRademacherComplexity _ _
      _ ≤ absRademacherComplexity (A : Set (Fin n → ℝ)) :=
          absEmpiricalRademacherComplexity_mono (x := id) hsub_eval hA_bdd
      _ ≤ √((n : ℝ) * (p₀ + W x)) * √(2 * Real.log (2 * (A.card : ℝ))) / (n : ℝ) := by
          simpa [Fintype.card_fin] using
            absRademacherComplexity_finset_le A hA_ne (Real.sqrt_nonneg _) hR_eucl
      _ ≤ √((n : ℝ) * (p₀ + W x)) * √(2 * L) / (n : ℝ) := by gcongr
      _ = √(2 * L / n) * √(p₀ + W x) := by
          refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
          rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by positivity)]
          field_simp [hn_pos.ne']
  let v : ℝ := p₀ + EW
  have hv_pos : 0 < v := by positivity
  have hgW : Integrable (fun x : Fin n → α ↦ p₀ + W x) μ := (integrable_const p₀).add hW_int
  have hg2 : Integrable (fun x : Fin n → α ↦ (p₀ + W x) / (2 * √v)) μ := hgW.div_const (2 * √v)
  let linFun : (Fin n → α) → ℝ := fun x ↦ √(2 * L / n) * (√v / 2 + (p₀ + W x) / (2 * √v))
  have hlin_int : Integrable linFun μ := ((integrable_const (√v / 2)).add hg2).const_mul _
  have hint_rad_le : ∫ x, absEmpiricalRademacherComplexity (indicatorClass 𝒞) x ∂μ ≤
      √(2 * L / n) * √(p₀ + EW) := by
    calc ∫ x, absEmpiricalRademacherComplexity (indicatorClass 𝒞) x ∂μ
        ≤ ∫ x, linFun x ∂μ := integral_mono hRad_int hlin_int fun x ↦
          (hpt_rad x).trans (mul_le_mul_of_nonneg_left
            (sqrt_le_am_gm_div (add_nonneg hp₀.le (empiricalSupDiscrepancy_nonneg P _ x)) hv_pos)
            (Real.sqrt_nonneg _))
      _ = √(2 * L / n) * (√v / 2 + (p₀ + EW) / (2 * √v)) := by
          dsimp only [linFun, EW]
          rw [integral_const_mul, integral_add (integrable_const (√v / 2)) hg2, integral_const,
            probReal_univ, one_smul, integral_div, integral_add (integrable_const p₀) hW_int,
            integral_const, probReal_univ, one_smul]
      _ = √(2 * L / n) * √(p₀ + EW) := by
          congr 1
          change √v / 2 + v / (2 * √v) = √v
          have hv_sq : v = (√v) ^ 2 := (Real.sq_sqrt hv_pos.le).symm
          have hs_ne : √v ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
          conv_lhs => arg 2; arg 1; rw [hv_sq]
          field_simp [hs_ne]; ring
  have hself := self_bound_of_le_mul_sqrt_add hEW_nn hp₀ (by positivity)
    (by linarith : EW ≤ (2 * √(2 * L / n)) * √(p₀ + EW))
  refine hself.trans_eq ?_
  have h1 : 2 * √(2 * L / n) * √p₀ = 2 * √(2 * p₀ * L / n) := by
    rw [mul_assoc, ← Real.sqrt_mul (by positivity)]; congr 2; ring
  have h2 : (2 * √(2 * L / n)) ^ 2 = 8 * L / n := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [h1, h2]

/-- **Local variance-sensitive empirical concentration inequality for small-mass indicator
classes**: for $n \ge 1$, countable nonempty measurable $\mathcal{C} \subseteq \mathcal{P}(\alpha)$
with $\sup_{C \in \mathcal{C}} P_{\mathbb{R}}(C) \le p_0$ ($p_0 > 0$), uniform trace bound
$|\mathcal{C}|_x| \le M_{\mathrm{tr}}$ ($M_{\mathrm{tr}} \ge 1$), and $t \ge 0$, with
$L := \log(2 M_{\mathrm{tr}})$,
$P^{\otimes n}\!\bigl(\|\hat{P}_X - P\|_{\mathcal{I}_{\mathcal{C}}} \ge
4 \sqrt{2 p_0 L / n} + 2 \sqrt{2 p_0 t / n} + (16 L + 35 t) / n\bigr) \le e^{-t}$. -/
theorem measureReal_empiricalSupDiscrepancy_indicatorClass_ge_le_local {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    {𝒞 : Set (Set α)} (hcount : 𝒞.Countable) (hne : 𝒞.Nonempty)
    (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hmass : ∀ C ∈ 𝒞, P.real C ≤ p₀) {M_tr : ℕ} (hM_tr : 1 ≤ M_tr)
    (htrace : ∀ x : Fin n → α, (tupleTrace 𝒞 x).card ≤ M_tr) {t : ℝ} (ht : 0 ≤ t) :
    let L : ℝ := Real.log (2 * (M_tr : ℝ))
    (Measure.pi fun _ : Fin n ↦ P).real {x : Fin n → α |
      4 * √(2 * p₀ * L / n) + 2 * √(2 * p₀ * t / n) + (16 * L + 35 * t) / n ≤
        empiricalSupDiscrepancy P (indicatorClass 𝒞) x} ≤
      Real.exp (-t) := by
  intro L
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcount_sub : Countable 𝒞 := hcount.to_subtype
  have hne_sub : Nonempty 𝒞 := hne.to_subtype
  let μ : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P
  let X : Fin n → (Fin n → α) → α := fun i x ↦ x i
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hX_indep : iIndepFun X μ :=
    iIndepFun_pi (μ := fun _ : Fin n ↦ P) fun _ ↦ aemeasurable_id
  let f : 𝒞 → α → ℝ := fun C z ↦ (C : Set α).indicator (1 : α → ℝ) z - P.real (C : Set α)
  have hf_meas : ∀ j : 𝒞, Measurable (f j) := fun j ↦
    (measurable_one.indicator (hmeas j.1 j.2)).sub measurable_const
  have hf_bdd : ∀ (j : 𝒞) (z : α), |f j z| ≤ 1 := fun j z ↦ by
    have hp_nn : 0 ≤ P.real j.1 := measureReal_nonneg
    have hp_le : P.real j.1 ≤ 1 := (measureReal_mono (subset_univ j.1)).trans_eq probReal_univ
    by_cases hz : z ∈ (j : Set α)
    · simp only [f, indicator_of_mem hz, Pi.one_apply]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp only [f, indicator_of_notMem hz, zero_sub, abs_neg]
      exact (abs_of_nonneg hp_nn).trans_le hp_le
  have hmap_i : ∀ i : Fin n, μ.map (X i) = P := fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq
  have hf_mean : ∀ (j : 𝒞) (i : Fin n), ∫ x, f j (X i x) ∂μ = 0 := fun j i ↦ by
    rw [← integral_map (hX_meas i).aemeasurable (hf_meas j).aestronglyMeasurable, hmap_i i]
    have hint1 : Integrable (fun z : α ↦ (j : Set α).indicator (1 : α → ℝ) z) P :=
      (integrable_const (1 : ℝ)).indicator (hmeas j.1 j.2)
    dsimp [f]
    rw [integral_sub hint1 (integrable_const _), integral_indicator_one (hmeas j.1 j.2),
      integral_const, probReal_univ, one_smul, sub_self]
  let Z : (Fin n → α) → ℝ := fun x ↦ ⨆ j : 𝒞, |∑ i : Fin n, f j (X i x)|
  let σsq : ℝ := ⨆ j : 𝒞, ∑ i : Fin n, ∫ x, (f j (X i x)) ^ 2 ∂μ
  have hZ_eq : ∀ x : Fin n → α, Z x = (n : ℝ) * empiricalSupDiscrepancy P (indicatorClass 𝒞) x :=
    fun x ↦ by
      let g : (α → ℝ) → ℝ := fun h ↦ |empiricalExpectation x h - ∫ z, h z ∂P|
      have hterm : ∀ j : 𝒞, |∑ i : Fin n, f j (X i x)| =
          (n : ℝ) * g ((j : Set α).indicator (1 : α → ℝ)) := fun j ↦ by
        dsimp only [g]
        rw [integral_indicator_one (hmeas j.1 j.2), ← abs_of_pos hn_pos, ← abs_mul, mul_sub,
          empiricalExpectation_def, Fintype.card_fin, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne',
          one_mul]
        congr 1; simp [f, X, Finset.sum_sub_distrib]
      have hbdd_g := bddAbove_discrepancy_indicatorClass P 𝒞 x
      have hbdd_sub : BddAbove (range fun j : 𝒞 ↦ g ((j : Set α).indicator (1 : α → ℝ))) := by
        obtain ⟨B, hB⟩ := hbdd_g
        refine ⟨B, ?_⟩
        rintro _ ⟨j, rfl⟩
        exact hB (mem_image_of_mem g (indicator_mem_indicatorClass j.2))
      have hiSup_eq : (⨆ j : 𝒞, g ((j : Set α).indicator (1 : α → ℝ))) =
          empiricalSupDiscrepancy P (indicatorClass 𝒞) x := by
        rw [empiricalSupDiscrepancy_def]
        refine le_antisymm
          (ciSup_le fun j ↦ le_csSup hbdd_g
            (mem_image_of_mem g (indicator_mem_indicatorClass j.2)))
          (csSup_le ((indicatorClass_nonempty_iff.mpr hne).image g) ?_)
        rintro _ ⟨_, ⟨C, hC, rfl⟩, rfl⟩
        exact le_ciSup hbdd_sub ⟨C, hC⟩
      simp_rw [Z, hterm, ← Real.mul_iSup_of_nonneg hn_pos.le, hiSup_eq]
  have hEZ : ∫ x, Z x ∂μ =
      (n : ℝ) * ∫ x, empiricalSupDiscrepancy P (indicatorClass 𝒞) x ∂μ := by
    simp_rw [hZ_eq, integral_const_mul]
  have hσsq_le : σsq ≤ (n : ℝ) * p₀ := by
    refine ciSup_le fun j ↦ ?_
    have hcoord_var : ∀ i : Fin n, ∫ x, (f j (X i x)) ^ 2 ∂μ ≤ p₀ := fun i ↦ by
      rw [← integral_map (hX_meas i).aemeasurable ((hf_meas j).pow_const 2).aestronglyMeasurable,
        hmap_i i]
      let p : ℝ := P.real (j : Set α)
      have hfun_eq : (fun z : α ↦ (f j z) ^ 2) =
          fun z : α ↦ (j : Set α).indicator (1 : α → ℝ) z * (1 - 2 * p) + p ^ 2 := by
        ext z; by_cases hz : z ∈ (j : Set α) <;> simp [f, p, hz]; ring
      have hint1 : Integrable (fun z : α ↦ (j : Set α).indicator (1 : α → ℝ) z * (1 - 2 * p)) P :=
        ((integrable_const (1 : ℝ)).indicator (hmeas j.1 j.2)).mul_const (1 - 2 * p)
      rw [hfun_eq, integral_add hint1 (integrable_const (p ^ 2)), integral_mul_const,
        integral_indicator_one (hmeas j.1 j.2), integral_const, probReal_univ, one_smul]
      change p * (1 - 2 * p) + p ^ 2 ≤ p₀
      nlinarith [sq_nonneg p, hmass j.1 j.2]
    exact (Finset.sum_le_sum fun i _ ↦ hcoord_var i).trans_eq (by simp)
  have hEW_le := integral_empiricalSupDiscrepancy_indicatorClass_le_local P hn hcount hne hmeas
    hp₀ hmass hM_tr htrace
  have hmassart := measureReal_iSup_abs_sum_ge_le_massart hX_meas hX_indep hf_meas zero_lt_one
    hf_bdd hf_mean zero_lt_one ht
  refine (measureReal_mono ?_).trans hmassart
  intro x hx
  simp only [mem_ofPred_eq] at hx ⊢
  change (1 + 1) * ∫ x', Z x' ∂μ + √σsq * √(2 * 4 * t) + (2.5 + 32 / 1) * 1 * t ≤ Z x
  rw [hZ_eq x, hEZ]
  have hn_tau := mul_le_mul_of_nonneg_left hx hn_pos.le
  have hmid : √σsq * √(2 * 4 * t) ≤ (n : ℝ) * (2 * √(2 * p₀ * t / n)) := by
    calc √σsq * √(2 * 4 * t) ≤ √((n : ℝ) * p₀) * √(8 * t) := by gcongr; norm_num
      _ = (n : ℝ) * (2 * √(2 * p₀ * t / n)) := by
          refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp [hn_pos.ne']; ring
  have hlin_div : (n : ℝ) * ((16 * L + 35 * t) / n) = 16 * L + 35 * t :=
    mul_div_cancel₀ _ hn_pos.ne'
  dsimp only [L] at hEW_le
  have h2EW : (1 + 1) * ((n : ℝ) * ∫ x', empiricalSupDiscrepancy P (indicatorClass 𝒞) x' ∂μ) ≤
      (n : ℝ) * (4 * √(2 * p₀ * L / n)) + 16 * L := by
    have hmul := mul_le_mul_of_nonneg_left hEW_le (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
    have hdiv8 : 2 * (n : ℝ) * (8 * L / n) = 16 * L := by field_simp [hn_pos.ne']; ring
    linarith
  linarith

section FiniteDimensionalInnerProductBounds
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Borel measurability of `empiricalSupDiscrepancy P (indicatorClass (linearClosedHalfspaces E))`
on $E^\kappa$ for any finite-dimensional real inner product space $E$ and Borel probability measure
$P$, with zero atomlessness assumptions. -/
theorem measurable_empiricalSupDiscrepancy_linearClosedHalfspaces {κ : Type*} [Fintype κ]
    (P : Measure E) [IsProbabilityMeasure P] :
    Measurable
      (empiricalSupDiscrepancy P (indicatorClass (linearClosedHalfspaces E)) : (κ → E) → ℝ) := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  have heq : (empiricalSupDiscrepancy P (indicatorClass (linearClosedHalfspaces E)) :
      (κ → E) → ℝ) =
      empiricalSupDiscrepancy P (indicatorClass (rationalClosedHalfspaces D)) :=
    funext fun x ↦ empiricalSupDiscrepancy_linearClosedHalfspaces_eq_rational P hD_dense x
  rw [heq]
  exact measurable_empiricalSupDiscrepancy P
    (countable_rationalClosedHalfspaces hD_cnt).indicatorClass
    fun _ hf ↦ measurable_of_mem_indicatorClass
      (fun H hH ↦ measurableSet_of_mem_linearClosedHalfspaces
        (rationalClosedHalfspaces_subset_linearClosedHalfspaces D hH)) hf

/-- **Global VC Gaussian tail inequality for closed affine halfspaces**: on any finite-dimensional
real inner product space $E$ with Borel probability measure $P$, sample size $n \ge 1$, and
$t \ge 0$,
$P^{\otimes n}\!\bigl(\|\hat{P}_X - P\|_{\mathcal{I}_{\mathcal{H}_{\le}(E)}} \ge
2 \sqrt{2 ((\dim E + 1) \log(n + 1) + \log 2) / n} + t\bigr) \le \exp(-2 n t^2)$. -/
theorem measureReal_empiricalSupDiscrepancy_linearClosedHalfspaces_ge_le (P : Measure E)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ P).real {x : Fin n → E |
      2 * √(2 * (((Module.finrank ℝ E + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / n) +
        t ≤ empiricalSupDiscrepancy P (indicatorClass (linearClosedHalfspaces E)) x} ≤
      Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  have hvc_rat : HasVCDimLe (rationalClosedHalfspaces D) (Module.finrank ℝ E + 1) :=
    (hasVCDimLe_linearClosedHalfspaces E).mono_left
      (rationalClosedHalfspaces_subset_linearClosedHalfspaces D)
  simp_rw [empiricalSupDiscrepancy_linearClosedHalfspaces_eq_rational P hD_dense]
  exact hvc_rat.measureReal_empiricalSupDiscrepancy_indicatorClass_fin_ge_le P hn
    (countable_rationalClosedHalfspaces hD_cnt)
    (fun H hH ↦ measurableSet_of_mem_linearClosedHalfspaces
      (rationalClosedHalfspaces_subset_linearClosedHalfspaces D hH)) ht

/-- **Local variance-sensitive concentration for small-mass half-open affine slabs** ($\le$ form):
for $n \ge 1$, $p_0 > 0$, and $t \ge 0$, with
$L := \log\bigl(2 (n + 1)^{2 \dim E + 2}\bigr)$ and
$\tau := 4 \sqrt{4 p_0 L / n} + 2 \sqrt{4 p_0 t / n} + (16 L + 35 t) / n$,
$P^{\otimes n}\!\bigl(\exists S \in \mathcal{S}(E),\, P_{\mathbb{R}}(S) \le p_0 \land
\tau \le |\hat{P}_X(S) - P_{\mathbb{R}}(S)|\bigr) \le e^{-t}$. -/
theorem measureReal_halfOpenAffineSlabs_discrepancy_ge_le (P : Measure E)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {p₀ : ℝ} (hp₀ : 0 < p₀) {t : ℝ} (ht : 0 ≤ t) :
    let L : ℝ := Real.log (2 * (((n + 1 : ℕ) ^ (2 * Module.finrank ℝ E + 2) : ℕ) : ℝ))
    let τ : ℝ := 4 * √(4 * p₀ * L / n) + 2 * √(4 * p₀ * t / n) + (16 * L + 35 * t) / n
    (Measure.pi fun _ : Fin n ↦ P).real {x : Fin n → E |
      ∃ S ∈ halfOpenAffineSlabs E, P.real S ≤ p₀ ∧
        τ ≤ |empiricalExpectation x (S.indicator (1 : E → ℝ)) - P.real S|} ≤
      Real.exp (-t) := by
  intro L τ
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  let 𝒞 : Set (Set E) := rationalSmallMassSlabs D P (2 * p₀)
  have h𝒞_cnt : 𝒞.Countable := countable_rationalSmallMassSlabs hD_cnt P (2 * p₀)
  have h𝒞_ne : 𝒞.Nonempty :=
    ⟨∅, empty_mem_rationalSmallMassSlabs hD_dense.nonempty P (by positivity)⟩
  have h𝒞_meas : ∀ C ∈ 𝒞, MeasurableSet C := fun C hC ↦
    measurableSet_of_mem_halfOpenAffineSlabs
      (rationalSmallMassSlabs_subset_halfOpenAffineSlabs D P (2 * p₀) hC)
  have h𝒞_mass : ∀ C ∈ 𝒞, P.real C ≤ 2 * p₀ := fun C hC ↦ by
    obtain ⟨_, _, _, _, _, hm⟩ := mem_rationalSmallMassSlabs_iff.mp hC; exact hm
  let M_tr : ℕ := (n + 1) ^ (2 * Module.finrank ℝ E + 2)
  have hM_tr : 1 ≤ M_tr := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have h𝒞_trace : ∀ x : Fin n → E, (tupleTrace 𝒞 x).card ≤ M_tr := fun x ↦
    (Finset.card_le_card (tupleTrace_mono
      (rationalSmallMassSlabs_subset_halfOpenAffineSlabs D P (2 * p₀)) x)).trans
      (by simpa [M_tr, Fintype.card_fin] using card_tupleTrace_halfOpenAffineSlabs_le x)
  have hloc := measureReal_empiricalSupDiscrepancy_indicatorClass_ge_le_local P hn h𝒞_cnt h𝒞_ne
    h𝒞_meas (mul_pos zero_lt_two hp₀) h𝒞_mass hM_tr h𝒞_trace ht
  refine (measureReal_mono ?_).trans hloc
  rintro x ⟨S, hS, hSmass, hSτ⟩
  have hdom := abs_empiricalExpectation_sub_measureReal_le_rationalSmallMassSlabs P hD_dense hp₀ x
    hS hSmass
  change 4 * √(2 * (2 * p₀) * L / n) + 2 * √(2 * (2 * p₀) * t / n) + (16 * L + 35 * t) / n ≤
    empiricalSupDiscrepancy P (indicatorClass 𝒞) x
  have hτ_eq : 4 * √(2 * (2 * p₀) * L / n) + 2 * √(2 * (2 * p₀) * t / n) +
      (16 * L + 35 * t) / n = τ := by dsimp [τ]; ring_nf
  rw [hτ_eq]; exact hSτ.trans hdom

/-- **Local variance-sensitive concentration for small-mass half-open affine slabs** ($<$ form):
for $n \ge 1$, $p_0 > 0$, and $t \ge 0$, with
$L := \log\bigl(2 (n + 1)^{2 \dim E + 2}\bigr)$ and
$\tau := 4 \sqrt{4 p_0 L / n} + 2 \sqrt{4 p_0 t / n} + (16 L + 35 t) / n$,
$P^{\otimes n}\!\bigl(\exists S \in \mathcal{S}(E),\, P_{\mathbb{R}}(S) \le p_0 \land
\tau < |\hat{P}_X(S) - P_{\mathbb{R}}(S)|\bigr) \le e^{-t}$. -/
theorem measureReal_halfOpenAffineSlabs_discrepancy_gt_le (P : Measure E)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {p₀ : ℝ} (hp₀ : 0 < p₀) {t : ℝ} (ht : 0 ≤ t) :
    let L : ℝ := Real.log (2 * (((n + 1 : ℕ) ^ (2 * Module.finrank ℝ E + 2) : ℕ) : ℝ))
    let τ : ℝ := 4 * √(4 * p₀ * L / n) + 2 * √(4 * p₀ * t / n) + (16 * L + 35 * t) / n
    (Measure.pi fun _ : Fin n ↦ P).real {x : Fin n → E |
      ∃ S ∈ halfOpenAffineSlabs E, P.real S ≤ p₀ ∧
        τ < |empiricalExpectation x (S.indicator (1 : E → ℝ)) - P.real S|} ≤
      Real.exp (-t) := by
  intro L τ
  refine (measureReal_mono (μ := Measure.pi fun _ : Fin n ↦ P) ?_).trans
    (measureReal_halfOpenAffineSlabs_discrepancy_ge_le P hn hp₀ ht)
  rintro x ⟨S, hS, hm, hlt⟩
  exact ⟨S, hS, hm, hlt.le⟩

end FiniteDimensionalInnerProductBounds
end LocalDiscrepancyAndGeometricBounds

/-! ### 5. `[Nontrivial]` Planar Euclidean Witness -/

section Witnesses

/-- `[Nontrivial]` joint non-vacuity and sharpness witness on `EuclideanSpace ℝ (Fin 2)`:
`linearClosedHalfspaces` has exact VC dimension $3$ (`HasVCDimLe _ 3` and `¬ HasVCDimLe _ 2`), and
there exists a non-degenerate two-point Borel probability measure $P$ on
`EuclideanSpace ℝ (Fin 2)` together with a half-open affine slab $S$ of exact mass
$P_{\mathbb{R}}(S) = 1 / 2$ satisfying both global halfspace and local slab concentration. -/
theorem exists_nontrivial_euclidean_halfspace_slab_witness :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    Nontrivial E₂ ∧
      Module.finrank ℝ E₂ = 2 ∧
      HasVCDimLe (linearClosedHalfspaces E₂) 3 ∧
      ¬ HasVCDimLe (linearClosedHalfspaces E₂) 2 ∧
      ∃ (P : Measure E₂) (S : Set E₂),
        IsProbabilityMeasure P ∧
        S ∈ halfOpenAffineSlabs E₂ ∧
        P.real S = 1 / 2 ∧
        ∀ {n : ℕ}, 1 ≤ n → ∀ {t : ℝ}, 0 ≤ t →
          (Measure.pi fun _ : Fin n ↦ P).real {x : Fin n → E₂ |
            2 * √(2 * (3 * Real.log ((n : ℝ) + 1) + Real.log 2) / n) + t ≤
              empiricalSupDiscrepancy P (indicatorClass (linearClosedHalfspaces E₂)) x} ≤
            Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  intro E₂
  have hfinrank : Module.finrank ℝ E₂ = 2 := by simp [E₂]
  have hvc3 : HasVCDimLe (linearClosedHalfspaces E₂) 3 := by
    simpa [hfinrank] using hasVCDimLe_linearClosedHalfspaces E₂
  have hnot_vc2 : ¬ HasVCDimLe (linearClosedHalfspaces E₂) 2 :=
    not_hasVCDimLe_linearClosedHalfspaces_euclidean 2
  let e₀ : E₂ := EuclideanSpace.single 0 (1 : ℝ)
  let P : Measure E₂ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac e₀
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  let S : Set E₂ := {z : E₂ | (1 / 2 : ℝ) < inner ℝ z e₀ ∧ inner ℝ z e₀ ≤ 2}
  have hS_mem : S ∈ halfOpenAffineSlabs E₂ := ⟨innerRightLinear e₀, 1 / 2, 2, rfl⟩
  have hS_mset : MeasurableSet S := measurableSet_inner_slab e₀ (1 / 2) 2
  have h0_not_S : (0 : E₂) ∉ S := by simp [S]
  have he0_in_S : e₀ ∈ S := by
    have hnorm : inner ℝ e₀ e₀ = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [e₀]
    simp only [S, mem_ofPred_eq, hnorm]
    norm_num
  have hPS : P.real S = 1 / 2 := by
    rw [measureReal_def, show P S = 1 / 2 by
      simp [P, add_apply, smul_apply, Measure.dirac_apply' _ hS_mset, h0_not_S, he0_in_S]]
    norm_num
  refine ⟨inferInstance, hfinrank, hvc3, hnot_vc2, P, S, hP_prob, hS_mem, hPS,
    fun {n} hn {t} ht ↦ ?_⟩
  simpa [hfinrank] using measureReal_empiricalSupDiscrepancy_linearClosedHalfspaces_ge_le P hn ht

end Witnesses

end ProbabilityTheory
