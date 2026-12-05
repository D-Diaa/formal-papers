module

public import PaperLib.Topology.TopologicalSpace.BitopologicalSpace.Selection
import Mathlib.Data.Nat.Nth

/-!
# Bitopological Regular-Open Sets, Regularization, and Regular-Open Selection Principles

This module develops per-topology interiors (`interior₁`, `interior₂`), bi-regular and pairwise
regular open and closed sets, binary intersection closure, regularization identities and
regularized cover operators (`regularizedCover₁₂`, `regularizedCover₂₁`), regular-open,
$\omega$-open, and almost $\gamma$-cover collections, and full regular-open equivalences for
$(\tau_1, \tau_2)$-almost Menger spaces and $(1, 2)$-almost $\gamma$-sets.

## Main definitions

- `PaperLib.Topology.BitopologicalSpace.interior₁`,
  `PaperLib.Topology.BitopologicalSpace.interior₂` (with unfolding lemmas
  `PaperLib.Topology.BitopologicalSpace.interior₁_def` and
  `PaperLib.Topology.BitopologicalSpace.interior₂_def`): per-topology interior operators.
- `PaperLib.Topology.BitopologicalSpace.IsRegularOpen₁₂`,
  `PaperLib.Topology.BitopologicalSpace.IsRegularOpen₂₁`,
  `PaperLib.Topology.BitopologicalSpace.IsRegularClosed₁₂`,
  `PaperLib.Topology.BitopologicalSpace.IsRegularClosed₂₁`,
  `PaperLib.Topology.BitopologicalSpace.IsPairwiseRegularOpen`,
  `PaperLib.Topology.BitopologicalSpace.IsPairwiseRegularClosed`: bi-regular and pairwise regular
  open/closed predicates.
- `PaperLib.Topology.BitopologicalSpace.regularOpenCovers₁₂`,
  `PaperLib.Topology.BitopologicalSpace.regularOpenCovers₂₁`,
  `PaperLib.Topology.BitopologicalSpace.regularizedCover₁₂`,
  `PaperLib.Topology.BitopologicalSpace.regularizedCover₂₁`,
  `PaperLib.Topology.BitopologicalSpace.omegaOpenCovers₁`,
  `PaperLib.Topology.BitopologicalSpace.omegaOpenCovers₂`,
  `PaperLib.Topology.BitopologicalSpace.regularOpenOmegaCovers₁₂`,
  `PaperLib.Topology.BitopologicalSpace.regularOpenOmegaCovers₂₁`,
  `PaperLib.Topology.BitopologicalSpace.IsAlmostGammaCover₁₂`,
  `PaperLib.Topology.BitopologicalSpace.almostGammaCovers₁₂`: regular-open, $\omega$-open, and
  almost $\gamma$-cover families.
- `PaperLib.Topology.BitopologicalSpace.IsRegularOpenAlmostMenger₁₂`,
  `PaperLib.Topology.BitopologicalSpace.IsAlmostGammaSet₁₂`,
  `PaperLib.Topology.BitopologicalSpace.IsRegularOpenAlmostGammaSet₁₂`: regular-open selection
  principles.

## Main results

- `PaperLib.Topology.BitopologicalSpace.IsRegularOpen₁₂.isOpen₁`,
  `PaperLib.Topology.BitopologicalSpace.IsRegularClosed₁₂.isClosed₁`,
  `PaperLib.Topology.BitopologicalSpace.closure₂_interior₁_closure₂_of_isOpen₁`,
  `PaperLib.Topology.BitopologicalSpace.isRegularOpen₁₂_interior₁_closure₂_of_isOpen₁`,
  `PaperLib.Topology.BitopologicalSpace.IsRegularOpen₁₂.inter`: structural and regularization
  properties of bi-regular open sets.
- `PaperLib.Topology.BitopologicalSpace.isAlmostMenger₁₂_iff_isRegularOpenAlmostMenger₁₂`:
  equivalence of $(\tau_1, \tau_2)$-almost Menger and $(1, 2)$-regular-open almost Menger.
- `PaperLib.Topology.BitopologicalSpace.isAlmostGammaSet₁₂_iff_seq`,
  `PaperLib.Topology.BitopologicalSpace.isAlmostGammaSet₁₂_iff_isRegularOpenAlmostGammaSet₁₂`:
  sequence characterization and regular-open equivalence for $(1, 2)$-almost $\gamma$-sets.

## References

- J. C. Kelly, *Bitopological Spaces*, Proc. London Math. Soc. (3) 13 (1963), 71–89,
  DOI: 10.1112/plms/s3-13.1.71.
- S. Özçağ and A. E. Eysen, *Almost Menger property in bitopological spaces*, Ukrainian Math. J.
  68 (2016), 950–958, DOI: 10.1007/s11253-016-1268-4.
- A. E. Eysen and S. Özçağ, *$\gamma$-sets in bitopological spaces*, Quaest. Math. 41 (2018),
  755–767, DOI: 10.2989/16073606.2017.1415996.
-/

public section
namespace PaperLib.Topology.BitopologicalSpace

open _root_.Topology

/-! ### Per-topology interior operators -/
section PerTopologyInterior
variable {X : Type*} {b : BitopologicalSpace X} {s t : Set X}

/-- The $\tau_1$-interior of a subset $s \subseteq X$ in `b`. -/
def interior₁ (b : BitopologicalSpace X) (s : Set X) : Set X := @interior X b.top₁ s

lemma interior₁_def (b : BitopologicalSpace X) (s : Set X) :
    b.interior₁ s = @interior X b.top₁ s := by rfl

/-- The $\tau_2$-interior of a subset $s \subseteq X$ in `b`. -/
def interior₂ (b : BitopologicalSpace X) (s : Set X) : Set X := @interior X b.top₂ s

lemma interior₂_def (b : BitopologicalSpace X) (s : Set X) :
    b.interior₂ s = @interior X b.top₂ s := by rfl

@[simp, grind =] lemma interior₁_swap : b.swap.interior₁ s = b.interior₂ s := by
  rw [interior₁_def, interior₂_def, swap_top₁]

@[simp, grind =] lemma interior₂_swap : b.swap.interior₂ s = b.interior₁ s := by
  rw [interior₂_def, interior₁_def, swap_top₂]

@[simp, grind =] lemma interior₁_empty : b.interior₁ ∅ = ∅ := @interior_empty X b.top₁

@[simp, grind =] lemma interior₂_empty : b.interior₂ ∅ = ∅ := @interior_empty X b.top₂

@[simp, grind =] lemma interior₁_univ : b.interior₁ Set.univ = Set.univ := @interior_univ X b.top₁

@[simp, grind =] lemma interior₂_univ : b.interior₂ Set.univ = Set.univ := @interior_univ X b.top₂

lemma interior₁_subset : b.interior₁ s ⊆ s := @interior_subset X b.top₁ s

lemma interior₂_subset : b.interior₂ s ⊆ s := @interior_subset X b.top₂ s

@[simp] lemma isOpen₁_interior₁ : b.IsOpen₁ (b.interior₁ s) :=
  isOpen₁_iff.mpr (@isOpen_interior X b.top₁ s)

@[simp] lemma isOpen₂_interior₂ : b.IsOpen₂ (b.interior₂ s) :=
  isOpen₂_iff.mpr (@isOpen_interior X b.top₂ s)

lemma interior₁_mono (h : s ⊆ t) : b.interior₁ s ⊆ b.interior₁ t := @interior_mono X b.top₁ s t h

lemma interior₂_mono (h : s ⊆ t) : b.interior₂ s ⊆ b.interior₂ t := @interior_mono X b.top₂ s t h

lemma interior₁_maximal (h : s ⊆ t) (hs : b.IsOpen₁ s) : s ⊆ b.interior₁ t :=
  @interior_maximal X b.top₁ t s h (isOpen₁_iff.mp hs)

lemma interior₂_maximal (h : s ⊆ t) (hs : b.IsOpen₂ s) : s ⊆ b.interior₂ t :=
  @interior_maximal X b.top₂ t s h (isOpen₂_iff.mp hs)

lemma interior₁_eq_self_of_isOpen₁ (hs : b.IsOpen₁ s) : b.interior₁ s = s :=
  @IsOpen.interior_eq X b.top₁ s (isOpen₁_iff.mp hs)

lemma interior₂_eq_self_of_isOpen₂ (hs : b.IsOpen₂ s) : b.interior₂ s = s :=
  @IsOpen.interior_eq X b.top₂ s (isOpen₂_iff.mp hs)

@[simp, grind =] lemma interior₁_compl : b.interior₁ sᶜ = (b.closure₁ s)ᶜ := by
  rw [interior₁_def, closure₁_def]; exact @interior_compl X b.top₁ s

@[simp, grind =] lemma interior₂_compl : b.interior₂ sᶜ = (b.closure₂ s)ᶜ := by
  rw [interior₂_def, closure₂_def]; exact @interior_compl X b.top₂ s

@[simp, grind =] lemma closure₁_compl : b.closure₁ sᶜ = (b.interior₁ s)ᶜ := by
  rw [closure₁_def, interior₁_def]; exact @closure_compl X b.top₁ s

@[simp, grind =] lemma closure₂_compl : b.closure₂ sᶜ = (b.interior₂ s)ᶜ := by
  rw [closure₂_def, interior₂_def]; exact @closure_compl X b.top₂ s

@[simp, grind =] lemma interior₁_discrete (s : Set X) : (discrete X).interior₁ s = s :=
  interior₁_eq_self_of_isOpen₁ (isOpen₁_discrete s)

@[simp, grind =] lemma interior₂_discrete (s : Set X) : (discrete X).interior₂ s = s :=
  interior₂_eq_self_of_isOpen₂ (isOpen₂_discrete s)

end PerTopologyInterior

/-! ### Bi-regular open, bi-regular closed, and pairwise regular sets -/

section RegularOpenSets
variable {X : Type*} {b : BitopologicalSpace X} {A U : Set X}

/-- $A$ is **$(1, 2)$-regular open** if
$A = \tau_1\text{-}\mathrm{int}(\tau_2\text{-}\mathrm{cl}(A))$. -/
def IsRegularOpen₁₂ (b : BitopologicalSpace X) (A : Set X) : Prop := A = b.interior₁ (b.closure₂ A)

private lemma isRegularOpen₁₂_def (b : BitopologicalSpace X) (A : Set X) :
    b.IsRegularOpen₁₂ A = (A = b.interior₁ (b.closure₂ A)) := by rfl

@[grind =] lemma isRegularOpen₁₂_iff :
    b.IsRegularOpen₁₂ A ↔ A = b.interior₁ (b.closure₂ A) := by rfl

/-- $A$ is **$(2, 1)$-regular open** if
$A = \tau_2\text{-}\mathrm{int}(\tau_1\text{-}\mathrm{cl}(A))$. -/
def IsRegularOpen₂₁ (b : BitopologicalSpace X) (A : Set X) : Prop := b.swap.IsRegularOpen₁₂ A

private lemma isRegularOpen₂₁_def (b : BitopologicalSpace X) (A : Set X) :
    b.IsRegularOpen₂₁ A = b.swap.IsRegularOpen₁₂ A := by rfl

@[grind =] lemma isRegularOpen₂₁_iff : b.IsRegularOpen₂₁ A ↔ A = b.interior₂ (b.closure₁ A) := by
  simp only [isRegularOpen₂₁_def, isRegularOpen₁₂_iff, interior₁_swap, closure₂_swap]

@[simp, grind =] lemma isRegularOpen₁₂_swap :
    b.swap.IsRegularOpen₁₂ A ↔ b.IsRegularOpen₂₁ A := by rfl

@[simp, grind =] lemma isRegularOpen₂₁_swap :
    b.swap.IsRegularOpen₂₁ A ↔ b.IsRegularOpen₁₂ A := by rw [isRegularOpen₂₁_def, swap_swap]

/-- $A$ is **$(1, 2)$-regular closed** if
$A = \tau_1\text{-}\mathrm{cl}(\tau_2\text{-}\mathrm{int}(A))$. -/
def IsRegularClosed₁₂ (b : BitopologicalSpace X) (A : Set X) : Prop :=
  A = b.closure₁ (b.interior₂ A)

private lemma isRegularClosed₁₂_def (b : BitopologicalSpace X) (A : Set X) :
    b.IsRegularClosed₁₂ A = (A = b.closure₁ (b.interior₂ A)) := by rfl

@[grind =] lemma isRegularClosed₁₂_iff :
    b.IsRegularClosed₁₂ A ↔ A = b.closure₁ (b.interior₂ A) := by rfl

/-- $A$ is **$(2, 1)$-regular closed** if
$A = \tau_2\text{-}\mathrm{cl}(\tau_1\text{-}\mathrm{int}(A))$. -/
def IsRegularClosed₂₁ (b : BitopologicalSpace X) (A : Set X) : Prop := b.swap.IsRegularClosed₁₂ A

private lemma isRegularClosed₂₁_def (b : BitopologicalSpace X) (A : Set X) :
    b.IsRegularClosed₂₁ A = b.swap.IsRegularClosed₁₂ A := by rfl

@[grind =] lemma isRegularClosed₂₁_iff :
    b.IsRegularClosed₂₁ A ↔ A = b.closure₂ (b.interior₁ A) := by
  simp only [isRegularClosed₂₁_def, isRegularClosed₁₂_iff, closure₁_swap, interior₂_swap]

@[simp, grind =] lemma isRegularClosed₁₂_swap :
    b.swap.IsRegularClosed₁₂ A ↔ b.IsRegularClosed₂₁ A := by rfl

@[simp, grind =] lemma isRegularClosed₂₁_swap :
    b.swap.IsRegularClosed₂₁ A ↔ b.IsRegularClosed₁₂ A := by rw [isRegularClosed₂₁_def, swap_swap]

/-- $A \subseteq X$ is **pairwise regular open** if $(1, 2)$- and $(2, 1)$-regular open. -/
def IsPairwiseRegularOpen (b : BitopologicalSpace X) (A : Set X) : Prop :=
  b.IsRegularOpen₁₂ A ∧ b.IsRegularOpen₂₁ A

private lemma isPairwiseRegularOpen_def (b : BitopologicalSpace X) (A : Set X) :
    b.IsPairwiseRegularOpen A = (b.IsRegularOpen₁₂ A ∧ b.IsRegularOpen₂₁ A) := by rfl

@[grind =] lemma isPairwiseRegularOpen_iff :
    b.IsPairwiseRegularOpen A ↔ b.IsRegularOpen₁₂ A ∧ b.IsRegularOpen₂₁ A := by rfl

/-- Swapping the two topologies preserves pairwise regular openness. -/
theorem IsPairwiseRegularOpen.swap (h : b.IsPairwiseRegularOpen A) :
    b.swap.IsPairwiseRegularOpen A := ⟨h.2, by simpa only [isRegularOpen₂₁_swap] using h.1⟩

@[simp, grind =] lemma isPairwiseRegularOpen_swap_iff :
    b.swap.IsPairwiseRegularOpen A ↔ b.IsPairwiseRegularOpen A :=
  ⟨fun h ↦ by simpa only [swap_swap] using h.swap, IsPairwiseRegularOpen.swap⟩

/-- $A \subseteq X$ is **pairwise regular closed** if $(1, 2)$- and $(2, 1)$-regular closed. -/
def IsPairwiseRegularClosed (b : BitopologicalSpace X) (A : Set X) : Prop :=
  b.IsRegularClosed₁₂ A ∧ b.IsRegularClosed₂₁ A

private lemma isPairwiseRegularClosed_def (b : BitopologicalSpace X) (A : Set X) :
    b.IsPairwiseRegularClosed A = (b.IsRegularClosed₁₂ A ∧ b.IsRegularClosed₂₁ A) := by rfl

@[grind =] lemma isPairwiseRegularClosed_iff :
    b.IsPairwiseRegularClosed A ↔ b.IsRegularClosed₁₂ A ∧ b.IsRegularClosed₂₁ A := by rfl

/-- Swapping the two topologies preserves pairwise regular closedness. -/
theorem IsPairwiseRegularClosed.swap (h : b.IsPairwiseRegularClosed A) :
    b.swap.IsPairwiseRegularClosed A := ⟨h.2, by simpa only [isRegularClosed₂₁_swap] using h.1⟩

@[simp, grind =] lemma isPairwiseRegularClosed_swap_iff :
    b.swap.IsPairwiseRegularClosed A ↔ b.IsPairwiseRegularClosed A :=
  ⟨fun h ↦ by simpa only [swap_swap] using h.swap, IsPairwiseRegularClosed.swap⟩

/-- Every $(1, 2)$-regular open set is $\tau_1$-open. -/
theorem IsRegularOpen₁₂.isOpen₁ (h : b.IsRegularOpen₁₂ A) : b.IsOpen₁ A := by
  rw [isRegularOpen₁₂_iff.mp h]; exact b.isOpen₁_interior₁

/-- Every $(2, 1)$-regular open set is $\tau_2$-open. -/
theorem IsRegularOpen₂₁.isOpen₂ (h : b.IsRegularOpen₂₁ A) : b.IsOpen₂ A :=
  isOpen₁_swap.mp (IsRegularOpen₁₂.isOpen₁ h)

/-- Every $(1, 2)$-regular closed set is $\tau_1$-closed. -/
theorem IsRegularClosed₁₂.isClosed₁ (h : b.IsRegularClosed₁₂ A) : b.IsClosed₁ A := by
  rw [isRegularClosed₁₂_iff.mp h]; exact b.isClosed₁_closure₁

/-- Every $(2, 1)$-regular closed set is $\tau_2$-closed. -/
theorem IsRegularClosed₂₁.isClosed₂ (h : b.IsRegularClosed₂₁ A) : b.IsClosed₂ A :=
  isClosed₁_swap.mp (IsRegularClosed₁₂.isClosed₁ h)

@[simp] lemma isRegularOpen₁₂_empty : b.IsRegularOpen₁₂ ∅ := by simp [isRegularOpen₁₂_iff]

@[simp] lemma isRegularOpen₁₂_univ : b.IsRegularOpen₁₂ Set.univ := by simp [isRegularOpen₁₂_iff]

@[simp] lemma isRegularClosed₁₂_empty : b.IsRegularClosed₁₂ ∅ := by simp [isRegularClosed₁₂_iff]

@[simp] lemma isRegularClosed₁₂_univ : b.IsRegularClosed₁₂ Set.univ := by
  simp [isRegularClosed₁₂_iff]

@[simp, grind =] lemma isRegularOpen₁₂_compl_iff :
    b.IsRegularOpen₁₂ Aᶜ ↔ b.IsRegularClosed₁₂ A := by
  rw [isRegularOpen₁₂_iff, isRegularClosed₁₂_iff, closure₂_compl, interior₁_compl, compl_inj_iff]

@[simp, grind =] lemma isRegularClosed₁₂_compl_iff :
    b.IsRegularClosed₁₂ Aᶜ ↔ b.IsRegularOpen₁₂ A := by rw [← isRegularOpen₁₂_compl_iff, compl_compl]

@[simp, grind =] lemma isPairwiseRegularOpen_compl_iff :
    b.IsPairwiseRegularOpen Aᶜ ↔ b.IsPairwiseRegularClosed A := by
  simp only [isPairwiseRegularOpen_iff, isPairwiseRegularClosed_iff,
    isRegularOpen₁₂_compl_iff, isRegularOpen₂₁_def, isRegularClosed₂₁_def]

@[simp, grind =] lemma isPairwiseRegularClosed_compl_iff :
    b.IsPairwiseRegularClosed Aᶜ ↔ b.IsPairwiseRegularOpen A := by
  rw [← isPairwiseRegularOpen_compl_iff, compl_compl]

/-- Every $\tau_1$-open set is contained in its $(1, 2)$-regularization. -/
theorem subset_interior₁_closure₂_of_isOpen₁ (hU : b.IsOpen₁ U) :
    U ⊆ b.interior₁ (b.closure₂ U) := b.interior₁_maximal b.subset_closure₂ hU

/-- The $\tau_2$-closure of the $(1, 2)$-regularization of a $\tau_1$-open set equals its
$\tau_2$-closure. -/
theorem closure₂_interior₁_closure₂_of_isOpen₁ (hU : b.IsOpen₁ U) :
    b.closure₂ (b.interior₁ (b.closure₂ U)) = b.closure₂ U :=
  Set.Subset.antisymm (b.closure₂_minimal b.interior₁_subset b.isClosed₂_closure₂)
    (b.closure₂_mono (b.subset_interior₁_closure₂_of_isOpen₁ hU))

/-- For any subset $A \subseteq X$, $\tau_1\text{-}\mathrm{int}(\tau_2\text{-}\mathrm{cl}(A))$
is $(1, 2)$-regular open. -/
theorem isRegularOpen₁₂_interior₁_closure₂ (A : Set X) :
    b.IsRegularOpen₁₂ (b.interior₁ (b.closure₂ A)) := by
  rw [isRegularOpen₁₂_iff]
  exact Set.Subset.antisymm (b.subset_interior₁_closure₂_of_isOpen₁ b.isOpen₁_interior₁)
    (b.interior₁_mono (b.closure₂_minimal b.interior₁_subset b.isClosed₂_closure₂))

/-- For any $\tau_1$-open set $U$, its $(1, 2)$-regularization is $(1, 2)$-regular open. -/
theorem isRegularOpen₁₂_interior₁_closure₂_of_isOpen₁ (hU : b.IsOpen₁ U) :
    b.IsRegularOpen₁₂ (b.interior₁ (b.closure₂ U)) := by
  rw [isRegularOpen₁₂_iff, b.closure₂_interior₁_closure₂_of_isOpen₁ hU]

/-- The intersection of two $(1, 2)$-regular open sets is $(1, 2)$-regular open. -/
theorem IsRegularOpen₁₂.inter {A B : Set X} (hA : b.IsRegularOpen₁₂ A) (hB : b.IsRegularOpen₁₂ B) :
    b.IsRegularOpen₁₂ (A ∩ B) := by
  rw [isRegularOpen₁₂_iff]
  exact Set.Subset.antisymm (b.subset_interior₁_closure₂_of_isOpen₁ (hA.isOpen₁.inter hB.isOpen₁))
    (Set.subset_inter
      ((b.interior₁_mono (b.closure₂_mono Set.inter_subset_left)).trans
        (isRegularOpen₁₂_iff.mp hA).symm.subset)
      ((b.interior₁_mono (b.closure₂_mono Set.inter_subset_right)).trans
        (isRegularOpen₁₂_iff.mp hB).symm.subset))

/-- The intersection of two $(2, 1)$-regular open sets is $(2, 1)$-regular open. -/
theorem IsRegularOpen₂₁.inter {A B : Set X} (hA : b.IsRegularOpen₂₁ A) (hB : b.IsRegularOpen₂₁ B) :
    b.IsRegularOpen₂₁ (A ∩ B) :=
  isRegularOpen₁₂_swap.mp ((isRegularOpen₁₂_swap.mpr hA).inter (isRegularOpen₁₂_swap.mpr hB))

@[simp] lemma isRegularOpen₁₂_discrete (A : Set X) : (discrete X).IsRegularOpen₁₂ A := by
  simp [isRegularOpen₁₂_iff]

@[simp] lemma isRegularClosed₁₂_discrete (A : Set X) : (discrete X).IsRegularClosed₁₂ A := by
  simp [isRegularClosed₁₂_iff]
end RegularOpenSets

/-! ### Regular-open, $\omega$-open, and almost $\gamma$-cover families -/

section RegularCoverFamilies
variable {X : Type*} {b : BitopologicalSpace X} {𝒰 𝒱 : Set (Set X)}

/-- The collection $\mathcal{RO}_{12}$ of covers of $X$ by $(1, 2)$-regular open sets. -/
def regularOpenCovers₁₂ (b : BitopologicalSpace X) : Set (Set (Set X)) :=
  {𝒰 | (∀ U ∈ 𝒰, b.IsRegularOpen₁₂ U) ∧ ⋃₀ 𝒰 = Set.univ}

private lemma regularOpenCovers₁₂_def (b : BitopologicalSpace X) :
    b.regularOpenCovers₁₂ = {𝒰 | (∀ U ∈ 𝒰, b.IsRegularOpen₁₂ U) ∧ ⋃₀ 𝒰 = Set.univ} := by rfl

@[grind =] lemma mem_regularOpenCovers₁₂_iff :
    𝒰 ∈ b.regularOpenCovers₁₂ ↔ (∀ U ∈ 𝒰, b.IsRegularOpen₁₂ U) ∧ ⋃₀ 𝒰 = Set.univ := by rfl

/-- The collection $\mathcal{RO}_{21}$ of covers of $X$ by $(2, 1)$-regular open sets. -/
def regularOpenCovers₂₁ (b : BitopologicalSpace X) : Set (Set (Set X)) :=
  b.swap.regularOpenCovers₁₂

private lemma regularOpenCovers₂₁_def (b : BitopologicalSpace X) :
    b.regularOpenCovers₂₁ = b.swap.regularOpenCovers₁₂ := by rfl

@[grind =] lemma mem_regularOpenCovers₂₁_iff :
    𝒰 ∈ b.regularOpenCovers₂₁ ↔ (∀ U ∈ 𝒰, b.IsRegularOpen₂₁ U) ∧ ⋃₀ 𝒰 = Set.univ := by
  simp only [regularOpenCovers₂₁_def, mem_regularOpenCovers₁₂_iff, isRegularOpen₁₂_swap]

@[simp, grind =] lemma regularOpenCovers₁₂_swap :
    b.swap.regularOpenCovers₁₂ = b.regularOpenCovers₂₁ := by rfl

@[simp, grind =] lemma regularOpenCovers₂₁_swap :
    b.swap.regularOpenCovers₂₁ = b.regularOpenCovers₁₂ := by rw [regularOpenCovers₂₁_def, swap_swap]

/-- Every $(1, 2)$-regular open cover is a $\tau_1$-open cover. -/
theorem regularOpenCovers₁₂_subset_openCovers₁ (b : BitopologicalSpace X) :
    b.regularOpenCovers₁₂ ⊆ b.openCovers₁ := fun _ h𝒰 ↦
  mem_openCovers₁_iff.mpr ⟨fun U hU ↦ ((mem_regularOpenCovers₁₂_iff.mp h𝒰).1 U hU).isOpen₁,
    (mem_regularOpenCovers₁₂_iff.mp h𝒰).2⟩

/-- The $(1, 2)$-regularization $\{\tau_1\text{-}\mathrm{int}(\tau_2\text{-}\mathrm{cl}(U)) :
U \in \mathcal{U}\}$ of a family $\mathcal{U}$. -/
def regularizedCover₁₂ (b : BitopologicalSpace X) (𝒰 : Set (Set X)) : Set (Set X) :=
  (fun U ↦ b.interior₁ (b.closure₂ U)) '' 𝒰

private lemma regularizedCover₁₂_def (b : BitopologicalSpace X) (𝒰 : Set (Set X)) :
    b.regularizedCover₁₂ 𝒰 = (fun U ↦ b.interior₁ (b.closure₂ U)) '' 𝒰 := by rfl

@[grind =] lemma mem_regularizedCover₁₂_iff {W : Set X} :
    W ∈ b.regularizedCover₁₂ 𝒰 ↔ ∃ U ∈ 𝒰, b.interior₁ (b.closure₂ U) = W := by rfl

/-- The $(2, 1)$-regularization of a family $\mathcal{U}$ of subsets of $X$. -/
def regularizedCover₂₁ (b : BitopologicalSpace X) (𝒰 : Set (Set X)) : Set (Set X) :=
  b.swap.regularizedCover₁₂ 𝒰

private lemma regularizedCover₂₁_def (b : BitopologicalSpace X) (𝒰 : Set (Set X)) :
    b.regularizedCover₂₁ 𝒰 = b.swap.regularizedCover₁₂ 𝒰 := by rfl

@[grind =] lemma mem_regularizedCover₂₁_iff {W : Set X} :
    W ∈ b.regularizedCover₂₁ 𝒰 ↔ ∃ U ∈ 𝒰, b.interior₂ (b.closure₁ U) = W := by
  simp only [regularizedCover₂₁_def, mem_regularizedCover₁₂_iff, interior₁_swap, closure₂_swap]

@[simp, grind =] lemma regularizedCover₁₂_swap :
    b.swap.regularizedCover₁₂ 𝒰 = b.regularizedCover₂₁ 𝒰 := by rfl

@[simp, grind =] lemma regularizedCover₂₁_swap :
    b.swap.regularizedCover₂₁ 𝒰 = b.regularizedCover₁₂ 𝒰 := by
      rw [regularizedCover₂₁_def, swap_swap]

/-- The $(1, 2)$-regularization of a $\tau_1$-open cover is a $(1, 2)$-regular open cover. -/
theorem regularizedCover₁₂_mem_regularOpenCovers₁₂ {𝒰 : Set (Set X)} (h𝒰 : 𝒰 ∈ b.openCovers₁) :
    b.regularizedCover₁₂ 𝒰 ∈ b.regularOpenCovers₁₂ := by
  have h := mem_openCovers₁_iff.mp h𝒰
  refine mem_regularOpenCovers₁₂_iff.mpr ⟨fun W hW ↦ ?_, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  · obtain ⟨U, hU, rfl⟩ := mem_regularizedCover₁₂_iff.mp hW
    exact b.isRegularOpen₁₂_interior₁_closure₂_of_isOpen₁ (h.1 U hU)
  · obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (h.2 ▸ Set.mem_univ x)
    exact Set.mem_sUnion.mpr ⟨_, mem_regularizedCover₁₂_iff.mpr ⟨U, hU, rfl⟩,
      b.subset_interior₁_closure₂_of_isOpen₁ (h.1 U hU) hxU⟩

/-- The collection $\Omega_1$ of all $\tau_1$-open $\omega$-covers of $X$. -/
def omegaOpenCovers₁ (b : BitopologicalSpace X) : Set (Set (Set X)) :=
  {𝒰 | (∀ U ∈ 𝒰, b.IsOpen₁ U) ∧ IsOmegaCover 𝒰}

private lemma omegaOpenCovers₁_def (b : BitopologicalSpace X) :
    b.omegaOpenCovers₁ = {𝒰 | (∀ U ∈ 𝒰, b.IsOpen₁ U) ∧ IsOmegaCover 𝒰} := by rfl

@[grind =] lemma mem_omegaOpenCovers₁_iff :
    𝒰 ∈ b.omegaOpenCovers₁ ↔ (∀ U ∈ 𝒰, b.IsOpen₁ U) ∧ IsOmegaCover 𝒰 := by rfl

/-- The collection $\Omega_2$ of all $\tau_2$-open $\omega$-covers of $X$. -/
def omegaOpenCovers₂ (b : BitopologicalSpace X) : Set (Set (Set X)) := b.swap.omegaOpenCovers₁

private lemma omegaOpenCovers₂_def (b : BitopologicalSpace X) :
    b.omegaOpenCovers₂ = b.swap.omegaOpenCovers₁ := by rfl

@[grind =] lemma mem_omegaOpenCovers₂_iff :
    𝒰 ∈ b.omegaOpenCovers₂ ↔ (∀ U ∈ 𝒰, b.IsOpen₂ U) ∧ IsOmegaCover 𝒰 := by
  simp only [omegaOpenCovers₂_def, mem_omegaOpenCovers₁_iff, isOpen₁_swap]

@[simp, grind =] lemma omegaOpenCovers₁_swap :
    b.swap.omegaOpenCovers₁ = b.omegaOpenCovers₂ := by rfl

@[simp, grind =] lemma omegaOpenCovers₂_swap :
    b.swap.omegaOpenCovers₂ = b.omegaOpenCovers₁ := by rw [omegaOpenCovers₂_def, swap_swap]

/-- The collection $\Omega_{12}^{\mathrm{ro}}$ of $(1, 2)$-regular open $\omega$-covers of $X$. -/
def regularOpenOmegaCovers₁₂ (b : BitopologicalSpace X) : Set (Set (Set X)) :=
  {𝒰 | (∀ U ∈ 𝒰, b.IsRegularOpen₁₂ U) ∧ IsOmegaCover 𝒰}

private lemma regularOpenOmegaCovers₁₂_def (b : BitopologicalSpace X) :
    b.regularOpenOmegaCovers₁₂ = {𝒰 | (∀ U ∈ 𝒰, b.IsRegularOpen₁₂ U) ∧ IsOmegaCover 𝒰} := by rfl

@[grind =] lemma mem_regularOpenOmegaCovers₁₂_iff :
    𝒰 ∈ b.regularOpenOmegaCovers₁₂ ↔ (∀ U ∈ 𝒰, b.IsRegularOpen₁₂ U) ∧ IsOmegaCover 𝒰 := by rfl

/-- The collection $\Omega_{21}^{\mathrm{ro}}$ of $(2, 1)$-regular open $\omega$-covers of $X$. -/
def regularOpenOmegaCovers₂₁ (b : BitopologicalSpace X) : Set (Set (Set X)) :=
  b.swap.regularOpenOmegaCovers₁₂

private lemma regularOpenOmegaCovers₂₁_def (b : BitopologicalSpace X) :
    b.regularOpenOmegaCovers₂₁ = b.swap.regularOpenOmegaCovers₁₂ := by rfl

@[grind =] lemma mem_regularOpenOmegaCovers₂₁_iff :
    𝒰 ∈ b.regularOpenOmegaCovers₂₁ ↔ (∀ U ∈ 𝒰, b.IsRegularOpen₂₁ U) ∧ IsOmegaCover 𝒰 := by
  simp only [regularOpenOmegaCovers₂₁_def, mem_regularOpenOmegaCovers₁₂_iff, isRegularOpen₁₂_swap]

@[simp, grind =] lemma regularOpenOmegaCovers₁₂_swap :
    b.swap.regularOpenOmegaCovers₁₂ = b.regularOpenOmegaCovers₂₁ := by rfl

@[simp, grind =] lemma regularOpenOmegaCovers₂₁_swap :
    b.swap.regularOpenOmegaCovers₂₁ = b.regularOpenOmegaCovers₁₂ := by
  rw [regularOpenOmegaCovers₂₁_def, swap_swap]

/-- Every $(1, 2)$-regular open $\omega$-cover is a $\tau_1$-open $\omega$-cover. -/
theorem regularOpenOmegaCovers₁₂_subset_omegaOpenCovers₁ (b : BitopologicalSpace X) :
    b.regularOpenOmegaCovers₁₂ ⊆ b.omegaOpenCovers₁ := fun _ h𝒰 ↦
  mem_omegaOpenCovers₁_iff.mpr
    ⟨fun U hU ↦ ((mem_regularOpenOmegaCovers₁₂_iff.mp h𝒰).1 U hU).isOpen₁,
      (mem_regularOpenOmegaCovers₁₂_iff.mp h𝒰).2⟩

/-- $\mathcal{V}$ is a **$(1, 2)$-almost $\gamma$-cover** if infinite and every $x \in X$ misses
$\tau_2\text{-}\mathrm{cl}(U)$ for only finitely many $U \in \mathcal{V}$. -/
def IsAlmostGammaCover₁₂ (b : BitopologicalSpace X) (𝒱 : Set (Set X)) : Prop :=
  𝒱.Infinite ∧ ∀ x : X, {U ∈ 𝒱 | x ∉ b.closure₂ U}.Finite

private lemma isAlmostGammaCover₁₂_def (b : BitopologicalSpace X) (𝒱 : Set (Set X)) :
    b.IsAlmostGammaCover₁₂ 𝒱 = (𝒱.Infinite ∧ ∀ x : X, {U ∈ 𝒱 | x ∉ b.closure₂ U}.Finite) := by rfl

@[grind =] lemma isAlmostGammaCover₁₂_iff :
    b.IsAlmostGammaCover₁₂ 𝒱 ↔ 𝒱.Infinite ∧ ∀ x : X, {U ∈ 𝒱 | x ∉ b.closure₂ U}.Finite := by rfl

/-- $\mathcal{V}$ is a **$(2, 1)$-almost $\gamma$-cover** if infinite and every $x \in X$ misses
$\tau_1\text{-}\mathrm{cl}(U)$ for only finitely many $U \in \mathcal{V}$. -/
def IsAlmostGammaCover₂₁ (b : BitopologicalSpace X) (𝒱 : Set (Set X)) : Prop :=
  b.swap.IsAlmostGammaCover₁₂ 𝒱

private lemma isAlmostGammaCover₂₁_def (b : BitopologicalSpace X) (𝒱 : Set (Set X)) :
    b.IsAlmostGammaCover₂₁ 𝒱 = b.swap.IsAlmostGammaCover₁₂ 𝒱 := by rfl

@[grind =] lemma isAlmostGammaCover₂₁_iff :
    b.IsAlmostGammaCover₂₁ 𝒱 ↔ 𝒱.Infinite ∧ ∀ x : X, {U ∈ 𝒱 | x ∉ b.closure₁ U}.Finite := by
  simp only [isAlmostGammaCover₂₁_def, isAlmostGammaCover₁₂_iff, closure₂_swap]

@[simp, grind =] lemma isAlmostGammaCover₁₂_swap :
    b.swap.IsAlmostGammaCover₁₂ 𝒱 ↔ b.IsAlmostGammaCover₂₁ 𝒱 := by rfl

@[simp, grind =] lemma isAlmostGammaCover₂₁_swap :
    b.swap.IsAlmostGammaCover₂₁ 𝒱 ↔ b.IsAlmostGammaCover₁₂ 𝒱 := by
  rw [isAlmostGammaCover₂₁_def, swap_swap]

/-- The collection $\Gamma_{12}^a$ of all $(1, 2)$-almost $\gamma$-covers of $X$. -/
def almostGammaCovers₁₂ (b : BitopologicalSpace X) : Set (Set (Set X)) :=
  {𝒱 | b.IsAlmostGammaCover₁₂ 𝒱}

private lemma almostGammaCovers₁₂_def (b : BitopologicalSpace X) :
    b.almostGammaCovers₁₂ = {𝒱 | b.IsAlmostGammaCover₁₂ 𝒱} := by rfl

@[simp, grind =] lemma mem_almostGammaCovers₁₂_iff :
    𝒱 ∈ b.almostGammaCovers₁₂ ↔ b.IsAlmostGammaCover₁₂ 𝒱 := by rfl

/-- The collection $\Gamma_{21}^a$ of all $(2, 1)$-almost $\gamma$-covers of $X$. -/
def almostGammaCovers₂₁ (b : BitopologicalSpace X) : Set (Set (Set X)) :=
  b.swap.almostGammaCovers₁₂

private lemma almostGammaCovers₂₁_def (b : BitopologicalSpace X) :
    b.almostGammaCovers₂₁ = b.swap.almostGammaCovers₁₂ := by rfl

@[simp, grind =] lemma mem_almostGammaCovers₂₁_iff :
    𝒱 ∈ b.almostGammaCovers₂₁ ↔ b.IsAlmostGammaCover₂₁ 𝒱 := by
  simp only [almostGammaCovers₂₁_def, mem_almostGammaCovers₁₂_iff, isAlmostGammaCover₁₂_swap]

@[simp, grind =] lemma almostGammaCovers₁₂_swap :
    b.swap.almostGammaCovers₁₂ = b.almostGammaCovers₂₁ := by rfl

@[simp, grind =] lemma almostGammaCovers₂₁_swap :
    b.swap.almostGammaCovers₂₁ = b.almostGammaCovers₁₂ := by rw [almostGammaCovers₂₁_def, swap_swap]
end RegularCoverFamilies

/-! ### Regular-open selection properties and equivalences -/

section RegularSelectionProperties
variable {X : Type*} {b : BitopologicalSpace X}

/-- $(X, \tau_1, \tau_2)$ is **$(1, 2)$-regular-open almost Menger** if
$\mathrm{S}_{\mathrm{fin}}(\mathcal{RO}_{12}, \overline{\mathcal{O}_{12}})$ holds. -/
def IsRegularOpenAlmostMenger₁₂ (b : BitopologicalSpace X) : Prop :=
  HasFinSelection b.regularOpenCovers₁₂ b.almostOpenCovers₁₂

private lemma isRegularOpenAlmostMenger₁₂_def (b : BitopologicalSpace X) :
    b.IsRegularOpenAlmostMenger₁₂ =
      HasFinSelection b.regularOpenCovers₁₂ b.almostOpenCovers₁₂ := by rfl

@[simp, grind =] lemma isRegularOpenAlmostMenger₁₂_iff :
    b.IsRegularOpenAlmostMenger₁₂ ↔
      HasFinSelection b.regularOpenCovers₁₂ b.almostOpenCovers₁₂ := by rfl

/-- Explicit union-of-closures characterization of `IsRegularOpenAlmostMenger₁₂`. -/
theorem isRegularOpenAlmostMenger₁₂_iff_iUnion_closure₂ :
    b.IsRegularOpenAlmostMenger₁₂ ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ b.regularOpenCovers₁₂) →
        ∃ 𝒱 : ℕ → Set (Set X), (∀ n, 𝒱 n ⊆ 𝒰 n ∧ (𝒱 n).Finite) ∧
          (⋃ n, ⋃ V ∈ 𝒱 n, b.closure₂ V) = Set.univ := by
  rw [isRegularOpenAlmostMenger₁₂_iff, hasFinSelection_iff]
  refine ⟨fun h 𝒰 h𝒰 ↦ ?_, fun h 𝒰 h𝒰 ↦ ?_⟩
  · obtain ⟨𝒱, h𝒱, hcov⟩ := h 𝒰 h𝒰
    exact ⟨𝒱, h𝒱, by simpa only [Set.biUnion_iUnion] using (mem_almostOpenCovers₁₂_iff.mp hcov).2⟩
  · obtain ⟨𝒱, h𝒱, hcov⟩ := h 𝒰 h𝒰
    refine ⟨𝒱, h𝒱, mem_almostOpenCovers₁₂_iff.mpr ⟨fun U hU ↦ ?_,
      by simpa only [Set.biUnion_iUnion]⟩⟩
    obtain ⟨n, hUn⟩ := Set.mem_iUnion.mp hU
    exact ((mem_regularOpenCovers₁₂_iff.mp (h𝒰 n)).1 U ((h𝒱 n).1 hUn)).isOpen₁

/-- $(X, \tau_1, \tau_2)$ is a **$(1, 2)$-almost $\gamma$-set** if
$\mathrm{S}_1(\Omega_1, \Gamma_{12}^a)$ holds. -/
def IsAlmostGammaSet₁₂ (b : BitopologicalSpace X) : Prop :=
  HasSingleSelection b.omegaOpenCovers₁ b.almostGammaCovers₁₂

private lemma isAlmostGammaSet₁₂_def (b : BitopologicalSpace X) :
    b.IsAlmostGammaSet₁₂ = HasSingleSelection b.omegaOpenCovers₁ b.almostGammaCovers₁₂ := by rfl

@[simp, grind =] lemma isAlmostGammaSet₁₂_iff :
    b.IsAlmostGammaSet₁₂ ↔ HasSingleSelection b.omegaOpenCovers₁ b.almostGammaCovers₁₂ := by rfl

/-- Explicit sequence characterization of `IsAlmostGammaSet₁₂`. -/
theorem isAlmostGammaSet₁₂_iff_seq :
    b.IsAlmostGammaSet₁₂ ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ b.omegaOpenCovers₁) →
        ∃ U : ℕ → Set X, (∀ n, U n ∈ 𝒰 n) ∧ b.IsAlmostGammaCover₁₂ (Set.range U) := by
  rw [isAlmostGammaSet₁₂_iff, hasSingleSelection_iff]; simp only [mem_almostGammaCovers₁₂_iff]

/-- $(X, \tau_1, \tau_2)$ is a **$(1, 2)$-regular-open almost $\gamma$-set** if
$\mathrm{S}_1(\Omega_{12}^{\mathrm{ro}}, \Gamma_{12}^a)$ holds. -/
def IsRegularOpenAlmostGammaSet₁₂ (b : BitopologicalSpace X) : Prop :=
  HasSingleSelection b.regularOpenOmegaCovers₁₂ b.almostGammaCovers₁₂

private lemma isRegularOpenAlmostGammaSet₁₂_def (b : BitopologicalSpace X) :
    b.IsRegularOpenAlmostGammaSet₁₂ =
      HasSingleSelection b.regularOpenOmegaCovers₁₂ b.almostGammaCovers₁₂ := by rfl

@[simp, grind =] lemma isRegularOpenAlmostGammaSet₁₂_iff :
    b.IsRegularOpenAlmostGammaSet₁₂ ↔
      HasSingleSelection b.regularOpenOmegaCovers₁₂ b.almostGammaCovers₁₂ := by rfl

/-- Explicit sequence characterization of `IsRegularOpenAlmostGammaSet₁₂`. -/
theorem isRegularOpenAlmostGammaSet₁₂_iff_seq :
    b.IsRegularOpenAlmostGammaSet₁₂ ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ b.regularOpenOmegaCovers₁₂) →
        ∃ U : ℕ → Set X, (∀ n, U n ∈ 𝒰 n) ∧ b.IsAlmostGammaCover₁₂ (Set.range U) := by
  rw [isRegularOpenAlmostGammaSet₁₂_iff, hasSingleSelection_iff]
  simp only [mem_almostGammaCovers₁₂_iff]

/-- Every $(\tau_1, \tau_2)$-almost Menger space is $(1, 2)$-regular-open almost Menger. -/
theorem IsAlmostMenger₁₂.isRegularOpenAlmostMenger₁₂ (hb : b.IsAlmostMenger₁₂) :
    b.IsRegularOpenAlmostMenger₁₂ :=
  (isAlmostMenger₁₂_iff.mp hb).mono b.regularOpenCovers₁₂_subset_openCovers₁ Set.Subset.rfl

/-- Every $(1, 2)$-regular-open almost Menger space is $(\tau_1, \tau_2)$-almost Menger. -/
theorem IsRegularOpenAlmostMenger₁₂.isAlmostMenger₁₂ (hb : b.IsRegularOpenAlmostMenger₁₂) :
    b.IsAlmostMenger₁₂ := by
  rw [isAlmostMenger₁₂_iff_iUnion_closure₂]
  intro 𝒰 h𝒰
  obtain ⟨𝒱', h𝒱', hcov'⟩ := isRegularOpenAlmostMenger₁₂_iff_iUnion_closure₂.mp hb
    (fun n ↦ b.regularizedCover₁₂ (𝒰 n))
    (fun n ↦ b.regularizedCover₁₂_mem_regularOpenCovers₁₂ (h𝒰 n))
  choose f hf using fun n (W : 𝒱' n) ↦ mem_regularizedCover₁₂_iff.mp ((h𝒱' n).1 W.2)
  refine ⟨fun n ↦ Set.range (f n), fun n ↦ ⟨?_, ?_⟩, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  · rintro _ ⟨W, rfl⟩; exact (hf n W).1
  · have : Finite (𝒱' n) := (h𝒱' n).2.to_subtype; exact Set.finite_range (f n)
  · obtain ⟨n, hx⟩ := Set.mem_iUnion.mp (hcov' ▸ Set.mem_univ x)
    obtain ⟨W, hW, hxcl⟩ := Set.mem_iUnion₂.mp hx
    have hopen : b.IsOpen₁ (f n ⟨W, hW⟩) := (mem_openCovers₁_iff.mp (h𝒰 n)).1 _ (hf n ⟨W, hW⟩).1
    have hW_eq : b.interior₁ (b.closure₂ (f n ⟨W, hW⟩)) = W := (hf n ⟨W, hW⟩).2
    have hcl_eq : b.closure₂ W = b.closure₂ (f n ⟨W, hW⟩) :=
      (congrArg b.closure₂ hW_eq.symm).trans (b.closure₂_interior₁_closure₂_of_isOpen₁ hopen)
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion₂.mpr ⟨f n ⟨W, hW⟩, ⟨⟨W, hW⟩, rfl⟩, hcl_eq ▸ hxcl⟩⟩

/-- $(\tau_1, \tau_2)$-almost Menger is equivalent to $(1, 2)$-regular-open almost Menger. -/
theorem isAlmostMenger₁₂_iff_isRegularOpenAlmostMenger₁₂ :
    b.IsAlmostMenger₁₂ ↔ b.IsRegularOpenAlmostMenger₁₂ :=
  ⟨IsAlmostMenger₁₂.isRegularOpenAlmostMenger₁₂, IsRegularOpenAlmostMenger₁₂.isAlmostMenger₁₂⟩

/-- Every $(1, 2)$-almost $\gamma$-set is a $(1, 2)$-regular-open almost $\gamma$-set. -/
theorem IsAlmostGammaSet₁₂.isRegularOpenAlmostGammaSet₁₂ (hb : b.IsAlmostGammaSet₁₂) :
    b.IsRegularOpenAlmostGammaSet₁₂ :=
  (isAlmostGammaSet₁₂_iff.mp hb).mono b.regularOpenOmegaCovers₁₂_subset_omegaOpenCovers₁
    Set.Subset.rfl

private theorem exists_strictMono_comp_injective {α : Type*} {R : ℕ → α}
    (hinf : (Set.range R).Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Function.Injective (R ∘ φ) := by
  classical
  have hnext : ∀ k : ℕ, ∃ m : ℕ, k < m ∧ R m ∉ R '' (Finset.range (k + 1) : Set ℕ) := fun k ↦ by
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := (hinf.sdiff ((Finset.range (k + 1)).finite_toSet.image R)).nonempty
    exact ⟨m, by by_contra hle; exact hm ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
      rfl⟩, hm⟩
  choose next hnext_gt hnext_notMem using hnext
  let φ : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ next prev
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ hnext_gt (φ n)
  have hne : ∀ {i j}, i < j → R (φ i) ≠ R (φ j) := fun {i j} hij hEq ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact hnext_notMem (φ k) ⟨φ i, Finset.mem_coe.mpr (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hφ_mono.monotone (Nat.lt_succ_iff.mp hij)))), hEq⟩
  exact ⟨φ, hφ_mono, fun i j hEq ↦
    (lt_trichotomy i j).elim (fun h ↦ absurd hEq (hne h))
      (fun h ↦ h.elim id (fun h ↦ absurd hEq.symm (hne h)))⟩

private theorem exists_injective_mem_of_infinite {α : Type*} {D : ℕ → Set α}
    (hD : ∀ n, (D n).Infinite) : ∃ f : ℕ → α, Function.Injective f ∧ ∀ n, f n ∈ D n := by
  classical
  let step : (n : ℕ) → (Fin n → α) → α := fun n prev ↦
    ((hD n).exists_notMem_finset (Finset.univ.image prev)).choose
  have hstep : ∀ (n : ℕ) (prev : Fin n → α),
      step n prev ∈ D n ∧ step n prev ∉ Finset.univ.image prev := fun n prev ↦
    ((hD n).exists_notMem_finset (Finset.univ.image prev)).choose_spec
  let f : ℕ → α := WellFounded.fix Nat.lt_wfRel.wf fun n ih ↦ step n fun i ↦ ih i.1 i.2
  have hf_eq : ∀ n, f n = step n fun i : Fin n ↦ f i.1 := fun n ↦
    WellFounded.fix_eq Nat.lt_wfRel.wf _ n
  have hne : ∀ {m n}, m < n → f m ≠ f n := fun {m n} hmn hEq ↦ by
    rw [hf_eq n] at hEq
    exact (hstep n (fun i : Fin n ↦ f i.1)).2 (Finset.mem_image.mpr ⟨⟨m, hmn⟩, Finset.mem_univ _,
      hEq⟩)
  exact ⟨f, fun m n hEq ↦ (lt_trichotomy m n).elim (fun h ↦ absurd hEq (hne h))
    (fun h ↦ h.elim id (fun h ↦ absurd hEq.symm (hne h))),
    fun n ↦ by rw [hf_eq n]; exact (hstep n _).1⟩

private theorem infinite_dense_of_not_mem_regularOpenOmegaCovers₁₂ {𝒰 : Set (Set X)}
    (h𝒰 : 𝒰 ∈ b.omegaOpenCovers₁)
    (hnot : b.regularizedCover₁₂ 𝒰 \ {Set.univ} ∉ b.regularOpenOmegaCovers₁₂) :
    {U ∈ 𝒰 | b.closure₂ U = Set.univ}.Infinite := by
  classical
  obtain ⟨hopen, hω⟩ := mem_omegaOpenCovers₁_iff.mp h𝒰
  have hF : ∃ F : Finset X, ∀ W ∈ b.regularizedCover₁₂ 𝒰 \ {Set.univ}, ¬ (F : Set X) ⊆ W := by
    by_contra hall; push Not at hall; apply hnot
    refine mem_regularOpenOmegaCovers₁₂_iff.mpr ⟨fun W hW ↦ ?_,
      isOmegaCover_iff_isUnrestrictedOmegaCover.mpr
        ⟨isUnrestrictedOmegaCover_iff.mpr hall, fun hm ↦ hm.2 rfl⟩⟩
    obtain ⟨U, hU, rfl⟩ := mem_regularizedCover₁₂_iff.mp hW.1
    exact b.isRegularOpen₁₂_interior₁_closure₂_of_isOpen₁ (hopen U hU)
  obtain ⟨F, hF⟩ := hF
  have h𝒜_omega : IsOmegaCover {U ∈ 𝒰 | (F : Set X) ⊆ U} := by
    obtain ⟨hω_unr, hω_nu⟩ := isOmegaCover_iff_isUnrestrictedOmegaCover.mp hω
    refine isOmegaCover_iff_isUnrestrictedOmegaCover.mpr ⟨isUnrestrictedOmegaCover_iff.mpr
      fun G ↦ ?_, fun hm ↦ hω_nu hm.1⟩
    obtain ⟨U, hU, hFG⟩ := isUnrestrictedOmegaCover_iff.mp hω_unr (F ∪ G)
    rw [Finset.coe_union, Set.union_subset_iff] at hFG; exact ⟨U, ⟨hU, hFG.1⟩, hFG.2⟩
  refine h𝒜_omega.infinite.mono (s := {U ∈ 𝒰 | (F : Set X) ⊆ U}) fun U hU ↦ ⟨hU.1, ?_⟩
  have hreg_univ : b.interior₁ (b.closure₂ U) = Set.univ := by
    by_contra hne; exact hF _ ⟨mem_regularizedCover₁₂_iff.mpr ⟨U, hU.1, rfl⟩, hne⟩
      (hU.2.trans (b.subset_interior₁_closure₂_of_isOpen₁ (hopen U hU.1)))
  exact Set.eq_univ_of_univ_subset (hreg_univ ▸ b.interior₁_subset)

private theorem infinite_range_of_regularOpen₁₂_eventually_closure₂ {W : ℕ → Set X}
    (hreg : ∀ k, b.IsRegularOpen₁₂ (W k)) (hne : ∀ k, W k ≠ Set.univ)
    (hev : ∀ x : X, ∀ᶠ k in Filter.atTop, x ∈ b.closure₂ (W k)) :
    (Set.range W).Infinite := fun hfin ↦ by
  have hmiss : ∀ T ∈ Set.range W, ∃ x : X, x ∉ b.closure₂ T := by
    rintro _ ⟨k, rfl⟩; by_contra hall; push Not at hall
    exact hne k (by rw [isRegularOpen₁₂_iff.mp (hreg k), Set.eq_univ_iff_forall.mpr hall,
      interior₁_univ])
  have hall : ∀ᶠ k in Filter.atTop, ∀ T ∈ Set.range W, ∃ x : X,
      x ∉ b.closure₂ T ∧ x ∈ b.closure₂ (W k) :=
    hfin.eventually_all.mpr fun T hT ↦
      let ⟨x, hx⟩ := hmiss T hT; (hev x).mono fun _ hk ↦ ⟨x, hx, hk⟩
  obtain ⟨k, hk⟩ := hall.exists
  obtain ⟨_, hx_not, hx_mem⟩ := hk (W k) ⟨k, rfl⟩; exact hx_not hx_mem

private theorem reindex_on_infinite {α : Type*} {T : Set ℕ} (hT : T.Infinite)
    {𝒰 : ℕ → Set α} {U : ℕ → α} (hU : ∀ k, U k ∈ 𝒰 (Nat.nth (· ∈ T) k)) :
    ∃ f : ℕ → α, (∀ n ∈ T, f n ∈ 𝒰 n) ∧ f '' T = Set.range U := by
  classical
  refine ⟨fun n ↦ U (Nat.count (· ∈ T) n), fun n hn ↦ ?_, ?_⟩
  · have hmem := hU (Nat.count (· ∈ T) n); rwa [Nat.nth_count (p := (· ∈ T)) hn] at hmem
  · ext a; refine ⟨fun ⟨n, _, h⟩ ↦ ⟨_, h⟩, fun ⟨k, h⟩ ↦ ⟨Nat.nth (· ∈ T) k,
      Nat.nth_mem_of_infinite hT k, by
        dsimp only; rw [Nat.count_nth_of_infinite (p := (· ∈ T)) hT k, h]⟩⟩

/-- In a $(1, 2)$-regular-open almost $\gamma$-set, every sequence of $(1, 2)$-regular open
$\omega$-covers admits selections whose $\tau_2$-closures eventually contain every point of $X$. -/
theorem IsRegularOpenAlmostGammaSet₁₂.exists_eventually_mem_closure₂
    (hb : b.IsRegularOpenAlmostGammaSet₁₂) {𝒲 : ℕ → Set (Set X)}
    (h𝒲 : ∀ n, 𝒲 n ∈ b.regularOpenOmegaCovers₁₂) :
    ∃ W : ℕ → Set X, (∀ n, W n ∈ 𝒲 n) ∧ ∀ x : X, ∀ᶠ n in Filter.atTop, x ∈ b.closure₂ (W n) := by
  obtain ⟨ℛ, hℛ_mem, _, hℛ_ref⟩ := _root_.Topology.exists_refining_seq_omegaCoversIn
    (𝒜 := {U | b.IsRegularOpen₁₂ U}) (fun _ hU _ hV ↦ hU.inter hV)
    (fun n ↦ mem_omegaCoversIn_iff.mpr (mem_regularOpenOmegaCovers₁₂_iff.mp (h𝒲 n)))
  obtain ⟨R, hR_mem, hR_cov⟩ := isRegularOpenAlmostGammaSet₁₂_iff_seq.mp hb ℛ
    (fun n ↦ mem_regularOpenOmegaCovers₁₂_iff.mpr (mem_omegaCoversIn_iff.mp (hℛ_mem n)))
  obtain ⟨hR_inf, hR_fin⟩ := isAlmostGammaCover₁₂_iff.mp hR_cov
  obtain ⟨φ, hφ_mono, hRφ_inj⟩ := exists_strictMono_comp_injective hR_inf
  choose W hW_mem hRW using fun n ↦
    isRefinement_iff.mp (hℛ_ref (hφ_mono.id_le n)) (R (φ n)) (hR_mem (φ n))
  refine ⟨W, hW_mem, fun x ↦ ?_⟩
  have hfin_n : {n : ℕ | x ∉ b.closure₂ (R (φ n))}.Finite :=
    ((hR_fin x).preimage hRφ_inj.injOn).subset fun n hn ↦ ⟨⟨φ n, rfl⟩, hn⟩
  obtain ⟨N, hN⟩ := hfin_n.bddAbove
  refine Filter.eventually_atTop.mpr ⟨N + 1, fun n hn ↦ b.closure₂_mono (hRW n) ?_⟩
  by_contra hnot; exact absurd (hN hnot) (by omega)

/-- Every $(1, 2)$-regular-open almost $\gamma$-set is a $(1, 2)$-almost $\gamma$-set. -/
theorem IsRegularOpenAlmostGammaSet₁₂.isAlmostGammaSet₁₂
    (hb : b.IsRegularOpenAlmostGammaSet₁₂) : b.IsAlmostGammaSet₁₂ := by
  classical
  rw [isAlmostGammaSet₁₂_iff_seq]; intro 𝒰 h𝒰
  let 𝒰' : ℕ → Set (Set X) := fun n ↦ b.regularizedCover₁₂ (𝒰 n) \ {Set.univ}
  let S : Set ℕ := {n | 𝒰' n ∈ b.regularOpenOmegaCovers₁₂}
  have hne_𝒰 : ∀ n, (𝒰 n).Nonempty := fun n ↦
    (mem_omegaOpenCovers₁_iff.mp (h𝒰 n)).2.infinite.nonempty
  have hS_part : ∃ fS : ℕ → Set X, (∀ n ∈ S, fS n ∈ 𝒰 n) ∧
      (S.Infinite → (fS '' S).Infinite) ∧ ∀ x : X, {U ∈ fS '' S | x ∉ b.closure₂ U}.Finite := by
    by_cases hS : S.Infinite
    · have heS : ∀ k, Nat.nth (· ∈ S) k ∈ S := Nat.nth_mem_of_infinite hS
      obtain ⟨W, hW_mem, hW_ev⟩ := hb.exists_eventually_mem_closure₂ heS
      choose U_S hUS_mem hUS_eq using fun k ↦ mem_regularizedCover₁₂_iff.mp (hW_mem k).1
      have hUS_cl : ∀ k, b.closure₂ (U_S k) = b.closure₂ (W k) := fun k ↦
        (b.closure₂_interior₁_closure₂_of_isOpen₁
          ((mem_omegaOpenCovers₁_iff.mp (h𝒰 _)).1 _ (hUS_mem k))).symm.trans
          (congrArg b.closure₂ (hUS_eq k))
      have hW_inf : (Set.range W).Infinite := infinite_range_of_regularOpen₁₂_eventually_closure₂
        (fun k ↦ (mem_regularOpenOmegaCovers₁₂_iff.mp (heS k)).1 _ (hW_mem k))
        (fun k ↦ (hW_mem k).2) hW_ev
      have hUS_inf : (Set.range U_S).Infinite := fun hfin ↦ hW_inf <|
        (hfin.image (fun U ↦ b.interior₁ (b.closure₂ U))).subset fun _ ⟨k, hk⟩ ↦
          ⟨U_S k, ⟨k, rfl⟩, (hUS_eq k).trans hk⟩
      obtain ⟨fS, hfS_mem, hfS_img⟩ := reindex_on_infinite hS hUS_mem
      refine ⟨fS, hfS_mem, fun _ ↦ hfS_img ▸ hUS_inf, fun x ↦ ?_⟩
      rw [hfS_img]; obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hW_ev x)
      refine ((Finset.range N).finite_toSet.image U_S).subset ?_
      rintro _ ⟨⟨k, rfl⟩, hx⟩
      refine ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
      by_contra hge; exact hx ((hUS_cl k).symm ▸ hN k (Nat.le_of_not_lt hge))
    · exact ⟨fun n ↦ (hne_𝒰 n).some, fun n _ ↦ (hne_𝒰 n).some_mem, fun hi ↦ (hS hi).elim,
        fun _ ↦ ((Set.not_infinite.mp hS).image _).subset (Set.sep_subset _ _)⟩
  have hC_part : ∃ fC : ℕ → Set X, (∀ n ∈ Sᶜ, fC n ∈ 𝒰 n) ∧
      (Sᶜ.Infinite → (fC '' Sᶜ).Infinite) ∧ ∀ x : X, {U ∈ fC '' Sᶜ | x ∉ b.closure₂ U}.Finite := by
    by_cases hC : Sᶜ.Infinite
    · have heC : ∀ k, Nat.nth (· ∈ Sᶜ) k ∈ Sᶜ := Nat.nth_mem_of_infinite hC
      obtain ⟨U_C, hUC_inj, hUC_mem⟩ := exists_injective_mem_of_infinite
        (fun k ↦ infinite_dense_of_not_mem_regularOpenOmegaCovers₁₂ (h𝒰 _) (heC k))
      obtain ⟨fC, hfC_mem, hfC_img⟩ := reindex_on_infinite hC (fun k ↦ (hUC_mem k).1)
      refine ⟨fC, hfC_mem, fun _ ↦ hfC_img ▸ Set.infinite_range_of_injective hUC_inj, fun x ↦ ?_⟩
      rw [hfC_img]; refine Set.finite_empty.subset ?_
      rintro _ ⟨⟨k, rfl⟩, hx⟩; exact hx ((hUC_mem k).2 ▸ Set.mem_univ x)
    · exact ⟨fun n ↦ (hne_𝒰 n).some, fun n _ ↦ (hne_𝒰 n).some_mem, fun hi ↦ (hC hi).elim,
        fun _ ↦ ((Set.not_infinite.mp hC).image _).subset (Set.sep_subset _ _)⟩
  obtain ⟨fS, hfS_mem, hfS_inf, hfS_fin⟩ := hS_part
  obtain ⟨fC, hfC_mem, hfC_inf, hfC_fin⟩ := hC_part
  let V : ℕ → Set X := fun n ↦ if n ∈ S then fS n else fC n
  have hV_range : Set.range V = (fS '' S) ∪ (fC '' Sᶜ) := by
    ext U; refine ⟨fun ⟨n, h⟩ ↦ ?_, ?_⟩
    · by_cases hn : n ∈ S
      · exact Or.inl ⟨n, hn, by simpa [V, hn] using h⟩
      · exact Or.inr ⟨n, hn, by simpa [V, hn] using h⟩
    · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩)
      · exact ⟨n, by simp [V, hn]⟩
      · exact ⟨n, by simp [V, show n ∉ S from hn]⟩
  refine ⟨V, fun n ↦ by by_cases hn : n ∈ S <;> simp [V, hn, hfS_mem, hfC_mem],
    isAlmostGammaCover₁₂_iff.mpr ⟨?_, fun x ↦ ((hfS_fin x).union (hfC_fin x)).subset ?_⟩⟩
  · rw [hV_range]; by_cases hS : S.Infinite
    · exact (hfS_inf hS).mono Set.subset_union_left
    · exact (hfC_inf (by simpa [Set.compl_eq_univ_sdiff] using
        Set.infinite_univ.sdiff (Set.not_infinite.mp hS))).mono Set.subset_union_right
  · rw [hV_range]; rintro U ⟨hU | hU, hx⟩
    · exact Or.inl ⟨hU, hx⟩
    · exact Or.inr ⟨hU, hx⟩

/-- $(X, \tau_1, \tau_2)$ is a $(1, 2)$-almost $\gamma$-set iff $(1, 2)$-regular-open almost
$\gamma$-set. -/
theorem isAlmostGammaSet₁₂_iff_isRegularOpenAlmostGammaSet₁₂ :
    b.IsAlmostGammaSet₁₂ ↔ b.IsRegularOpenAlmostGammaSet₁₂ :=
  ⟨IsAlmostGammaSet₁₂.isRegularOpenAlmostGammaSet₁₂,
    IsRegularOpenAlmostGammaSet₁₂.isAlmostGammaSet₁₂⟩

/-- There exists a bitopological space and a $\tau_1$-open set that is not $(1, 2)$-regular open.
-/
theorem exists_isOpen₁_not_isRegularOpen₁₂ :
    ∃ (b : BitopologicalSpace Bool) (U : Set Bool), b.IsOpen₁ U ∧ ¬ b.IsRegularOpen₁₂ U := by
  refine ⟨⟨⊥, ⊤⟩, {true}, isOpen₁_iff.mpr (@isOpen_discrete Bool ⊥ (discreteTopology_bot Bool) _),
    fun hreg ↦ ?_⟩
  have hcl : ({top₁ := (⊥ : TopologicalSpace Bool), top₂ := ⊤} :
      BitopologicalSpace Bool).closure₂ {true} = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ (mem_closure₂_iff.mpr fun o ho hxo ↦ ?_)
    rw [isOpen₂_iff, TopologicalSpace.isOpen_top_iff] at ho
    rcases ho with rfl | rfl
    · exact (Set.notMem_empty x hxo).elim
    · exact ⟨true, Set.mem_univ true, Set.mem_singleton true⟩
  rw [isRegularOpen₁₂_iff, hcl, interior₁_univ] at hreg
  exact Bool.noConfusion (Set.mem_singleton_iff.mp (hreg ▸ Set.mem_univ false))

end RegularSelectionProperties
end PaperLib.Topology.BitopologicalSpace
