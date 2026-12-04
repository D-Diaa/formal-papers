module

public import PaperLib.Topology.TopologicalSpace.BitopologicalSpace.Separation
public import PaperLib.Topology.SelectionPrinciples.Basic

/-!
# Bitopological Covering Families and Selection Principles

This module develops bitopological covering collections ($\mathcal{O}_1$, $\mathcal{O}_2$,
$\mathcal{O}_{12}^D$, $\mathcal{O}_{21}^D$, $\overline{\mathcal{O}_{12}}$,
$\overline{\mathcal{O}_{21}}$), classical bitopological selection properties
($\delta_2$-Menger, $(\tau_1, \tau_2)$-weakly Menger, $(\tau_1, \tau_2)$-almost Menger, and
$(1, 2)$-almost Rothberger), and reusable structural lemmas on relative closure refinements and
countable closures in pairwise $P$-spaces.

## Main definitions

- `PaperLib.Topology.BitopologicalSpace.openCovers₁`,
  `PaperLib.Topology.BitopologicalSpace.openCovers₂`,
  `PaperLib.Topology.BitopologicalSpace.weakOpenCovers₁₂`,
  `PaperLib.Topology.BitopologicalSpace.weakOpenCovers₂₁`,
  `PaperLib.Topology.BitopologicalSpace.almostOpenCovers₁₂`,
  `PaperLib.Topology.BitopologicalSpace.almostOpenCovers₂₁`: bitopological cover collections.
- `PaperLib.Topology.BitopologicalSpace.IsDelta2MengerOneSided`,
  `PaperLib.Topology.BitopologicalSpace.IsDelta2Menger`,
  `PaperLib.Topology.BitopologicalSpace.IsWeaklyMenger₁₂`,
  `PaperLib.Topology.BitopologicalSpace.IsAlmostMenger₁₂`,
  `PaperLib.Topology.BitopologicalSpace.IsAlmostRothberger₁₂`: bitopological selection principles.

## Main results

- `PaperLib.Topology.BitopologicalSpace.openCovers₁_subset_almostOpenCovers₁₂`,
  `PaperLib.Topology.BitopologicalSpace.almostOpenCovers₁₂_subset_weakOpenCovers₁₂`: cover
  hierarchy inclusions.
- `PaperLib.Topology.BitopologicalSpace.isWeaklyMenger₁₂_iff_closure₂_iUnion`,
  `PaperLib.Topology.BitopologicalSpace.isAlmostMenger₁₂_iff_iUnion_closure₂`,
  `PaperLib.Topology.BitopologicalSpace.isAlmostRothberger₁₂_iff_iUnion_closure₂`: explicit
  union/closure characterizations, together with `IsAlmostRothberger₁₂.isAlmostMenger₁₂` and
  `IsAlmostMenger₁₂.isWeaklyMenger₁₂`.
- `PaperLib.Topology.BitopologicalSpace.IsRegularWRT.exists_open₁_closure₂_refinement`:
  $\tau_2$-closure refinement of $\tau_1$-open covers under relative regularity.
- `PaperLib.Topology.BitopologicalSpace.IsPairwisePSpace.closure₂_iUnion_subset_iUnion_closure₂`,
  `PaperLib.Topology.BitopologicalSpace.IsPairwisePSpace.closure₂_iUnion_eq_iUnion_closure₂`,
  `PaperLib.Topology.BitopologicalSpace.IsPairwisePSpace.closure₂_iUnion_sUnion_subset_of_finite`:
  commutation of $\tau_2$-closure with countable unions in pairwise $P$-spaces.

## References

- M. Scheepers, *Combinatorics of open covers I: Ramsey theory*, Topology Appl. 69 (1996),
  31–62, DOI: 10.1016/0166-8641(95)00067-4.
- L. D. R. Kočinac, *Selected results on selection principles*, in *Proceedings of the Third
  Seminar on Geometry and Topology*, Tabriz, 2004 / arXiv:1201.1576 (2012),
  DOI: 10.48550/arxiv.1201.1576.
- S. Özçağ and A. E. Eysen, *Almost Menger property in bitopological spaces*, Ukrainian Math. J.
  68 (2016), 950–958, DOI: 10.1007/s11253-016-1268-4.
- A. E. Eysen and S. Özçağ, *$\gamma$-sets in bitopological spaces*, Quaest. Math. 41 (2018),
  755–767, DOI: 10.2989/16073606.2017.1415996.
-/

public section

namespace PaperLib.Topology.BitopologicalSpace

open _root_.Topology

/-! ### Bitopological covering families -/

section CoverFamilies

variable {X : Type*} {b : BitopologicalSpace X} {𝒰 : Set (Set X)}

/-- The collection $\mathcal{O}_1$ of all $\tau_1$-open covers of $(X, \tau_1, \tau_2)$. -/
def openCovers₁ (b : BitopologicalSpace X) : Set (Set (Set X)) :=
  {𝒰 | (∀ U ∈ 𝒰, b.IsOpen₁ U) ∧ ⋃₀ 𝒰 = Set.univ}

private lemma openCovers₁_def (b : BitopologicalSpace X) :
    b.openCovers₁ = {𝒰 | (∀ U ∈ 𝒰, b.IsOpen₁ U) ∧ ⋃₀ 𝒰 = Set.univ} := by rfl

@[grind =] lemma mem_openCovers₁_iff :
    𝒰 ∈ b.openCovers₁ ↔ (∀ U ∈ 𝒰, b.IsOpen₁ U) ∧ ⋃₀ 𝒰 = Set.univ := by rfl

/-- The collection $\mathcal{O}_2$ of all $\tau_2$-open covers of $(X, \tau_1, \tau_2)$. -/
def openCovers₂ (b : BitopologicalSpace X) : Set (Set (Set X)) :=
  b.swap.openCovers₁

private lemma openCovers₂_def (b : BitopologicalSpace X) :
    b.openCovers₂ = b.swap.openCovers₁ := by rfl

@[grind =] lemma mem_openCovers₂_iff :
    𝒰 ∈ b.openCovers₂ ↔ (∀ U ∈ 𝒰, b.IsOpen₂ U) ∧ ⋃₀ 𝒰 = Set.univ := by
  simp only [openCovers₂_def, mem_openCovers₁_iff, isOpen₁_swap]

/-- The collection $\mathcal{O}_{12}^D$ of families of $\tau_1$-open sets whose union is
$\tau_2$-dense in $X$. -/
def weakOpenCovers₁₂ (b : BitopologicalSpace X) : Set (Set (Set X)) :=
  {𝒰 | (∀ U ∈ 𝒰, b.IsOpen₁ U) ∧ b.closure₂ (⋃₀ 𝒰) = Set.univ}

private lemma weakOpenCovers₁₂_def (b : BitopologicalSpace X) :
    b.weakOpenCovers₁₂ = {𝒰 | (∀ U ∈ 𝒰, b.IsOpen₁ U) ∧ b.closure₂ (⋃₀ 𝒰) = Set.univ} := by rfl

@[grind =] lemma mem_weakOpenCovers₁₂_iff :
    𝒰 ∈ b.weakOpenCovers₁₂ ↔ (∀ U ∈ 𝒰, b.IsOpen₁ U) ∧ b.closure₂ (⋃₀ 𝒰) = Set.univ := by rfl

/-- The collection $\mathcal{O}_{21}^D$ of families of $\tau_2$-open sets whose union is
$\tau_1$-dense in $X$. -/
def weakOpenCovers₂₁ (b : BitopologicalSpace X) : Set (Set (Set X)) :=
  b.swap.weakOpenCovers₁₂

private lemma weakOpenCovers₂₁_def (b : BitopologicalSpace X) :
    b.weakOpenCovers₂₁ = b.swap.weakOpenCovers₁₂ := by rfl

@[grind =] lemma mem_weakOpenCovers₂₁_iff :
    𝒰 ∈ b.weakOpenCovers₂₁ ↔ (∀ U ∈ 𝒰, b.IsOpen₂ U) ∧ b.closure₁ (⋃₀ 𝒰) = Set.univ := by
  simp only [weakOpenCovers₂₁_def, mem_weakOpenCovers₁₂_iff, isOpen₁_swap, closure₂_swap]

/-- The collection $\overline{\mathcal{O}_{12}}$ of families of $\tau_1$-open sets whose
$\tau_2$-closures cover $X$. -/
def almostOpenCovers₁₂ (b : BitopologicalSpace X) : Set (Set (Set X)) :=
  {𝒰 | (∀ U ∈ 𝒰, b.IsOpen₁ U) ∧ (⋃ U ∈ 𝒰, b.closure₂ U) = Set.univ}

private lemma almostOpenCovers₁₂_def (b : BitopologicalSpace X) :
    b.almostOpenCovers₁₂ =
      {𝒰 | (∀ U ∈ 𝒰, b.IsOpen₁ U) ∧ (⋃ U ∈ 𝒰, b.closure₂ U) = Set.univ} := by rfl

@[grind =] lemma mem_almostOpenCovers₁₂_iff :
    𝒰 ∈ b.almostOpenCovers₁₂ ↔
      (∀ U ∈ 𝒰, b.IsOpen₁ U) ∧ (⋃ U ∈ 𝒰, b.closure₂ U) = Set.univ := by rfl

/-- The collection $\overline{\mathcal{O}_{21}}$ of families of $\tau_2$-open sets whose
$\tau_1$-closures cover $X$. -/
def almostOpenCovers₂₁ (b : BitopologicalSpace X) : Set (Set (Set X)) :=
  b.swap.almostOpenCovers₁₂

private lemma almostOpenCovers₂₁_def (b : BitopologicalSpace X) :
    b.almostOpenCovers₂₁ = b.swap.almostOpenCovers₁₂ := by rfl

@[grind =] lemma mem_almostOpenCovers₂₁_iff :
    𝒰 ∈ b.almostOpenCovers₂₁ ↔
      (∀ U ∈ 𝒰, b.IsOpen₂ U) ∧ (⋃ U ∈ 𝒰, b.closure₁ U) = Set.univ := by
  simp only [almostOpenCovers₂₁_def, mem_almostOpenCovers₁₂_iff, isOpen₁_swap, closure₂_swap]

@[simp, grind =] lemma openCovers₁_swap : b.swap.openCovers₁ = b.openCovers₂ := by rfl

@[simp, grind =] lemma openCovers₂_swap : b.swap.openCovers₂ = b.openCovers₁ := by
  rw [openCovers₂_def, swap_swap]

@[simp, grind =] lemma weakOpenCovers₁₂_swap :
    b.swap.weakOpenCovers₁₂ = b.weakOpenCovers₂₁ := by rfl

@[simp, grind =] lemma weakOpenCovers₂₁_swap :
    b.swap.weakOpenCovers₂₁ = b.weakOpenCovers₁₂ := by
  rw [weakOpenCovers₂₁_def, swap_swap]

@[simp, grind =] lemma almostOpenCovers₁₂_swap :
    b.swap.almostOpenCovers₁₂ = b.almostOpenCovers₂₁ := by rfl

@[simp, grind =] lemma almostOpenCovers₂₁_swap :
    b.swap.almostOpenCovers₂₁ = b.almostOpenCovers₁₂ := by
  rw [almostOpenCovers₂₁_def, swap_swap]

/-- Every $\tau_1$-open cover belongs to $\overline{\mathcal{O}_{12}}$. -/
theorem openCovers₁_subset_almostOpenCovers₁₂ (b : BitopologicalSpace X) :
    b.openCovers₁ ⊆ b.almostOpenCovers₁₂ := by
  intro 𝒰 h𝒰
  rw [mem_openCovers₁_iff] at h𝒰
  rw [mem_almostOpenCovers₁₂_iff]
  refine ⟨h𝒰.1, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (h𝒰.2 ▸ Set.mem_univ x)
  exact Set.mem_biUnion hU (b.subset_closure₂ hxU)

/-- Every family in $\overline{\mathcal{O}_{12}}$ belongs to $\mathcal{O}_{12}^D$. -/
theorem almostOpenCovers₁₂_subset_weakOpenCovers₁₂ (b : BitopologicalSpace X) :
    b.almostOpenCovers₁₂ ⊆ b.weakOpenCovers₁₂ := by
  intro 𝒰 h𝒰
  rw [mem_almostOpenCovers₁₂_iff] at h𝒰
  rw [mem_weakOpenCovers₁₂_iff]
  refine ⟨h𝒰.1, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  obtain ⟨U, hU, hxcl⟩ := Set.mem_iUnion₂.mp (h𝒰.2 ▸ Set.mem_univ x)
  exact b.closure₂_mono (Set.subset_sUnion_of_mem hU) hxcl

/-- Any family of $\tau_1$-open sets whose union is `Set.univ` belongs to
$\overline{\mathcal{O}_{12}}$. -/
theorem mem_almostOpenCovers₁₂_of_open₁_of_sUnion_eq_univ
    (hopen : ∀ U ∈ 𝒰, b.IsOpen₁ U) (hcov : ⋃₀ 𝒰 = Set.univ) :
    𝒰 ∈ b.almostOpenCovers₁₂ :=
  b.openCovers₁_subset_almostOpenCovers₁₂ (mem_openCovers₁_iff.mpr ⟨hopen, hcov⟩)

/-- When the two topologies coincide, $\mathcal{O}_1 = \mathcal{O}_2$. -/
theorem openCovers₁_eq_openCovers₂_of_top₁_eq_top₂ (heq : b.top₁ = b.top₂) :
    b.openCovers₁ = b.openCovers₂ := by
  ext 𝒰
  simp only [mem_openCovers₁_iff, mem_openCovers₂_iff, isOpen₁_iff, isOpen₂_iff]
  rw [heq]

end CoverFamilies

/-! ### Classical bitopological selection properties -/

section SelectionProperties

variable {X : Type*} {b : BitopologicalSpace X}

/-- One-sided $\delta_2$-Menger condition: for every sequence $(\mathcal{U}_n)$ of $\tau_1$-open
covers of $X$, there exist finite families $\mathcal{V}_n$ of $\tau_2$-open sets refining
$\mathcal{U}_n$ such that $\bigcup_{n \in \mathbb{N}} \bigcup \mathcal{V}_n = X$. -/
def IsDelta2MengerOneSided (b : BitopologicalSpace X) : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ b.openCovers₁) →
    ∃ 𝒱 : ℕ → Set (Set X),
      (∀ n, (𝒱 n).Finite ∧ (∀ V ∈ 𝒱 n, b.IsOpen₂ V) ∧ IsRefinement (𝒱 n) (𝒰 n)) ∧
      (⋃ n, ⋃₀ 𝒱 n) = Set.univ

lemma isDelta2MengerOneSided_def (b : BitopologicalSpace X) :
    b.IsDelta2MengerOneSided =
      (∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ b.openCovers₁) →
        ∃ 𝒱 : ℕ → Set (Set X),
          (∀ n, (𝒱 n).Finite ∧ (∀ V ∈ 𝒱 n, b.IsOpen₂ V) ∧ IsRefinement (𝒱 n) (𝒰 n)) ∧
          (⋃ n, ⋃₀ 𝒱 n) = Set.univ) := by rfl

@[grind =] lemma isDelta2MengerOneSided_iff :
    b.IsDelta2MengerOneSided ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ b.openCovers₁) →
        ∃ 𝒱 : ℕ → Set (Set X),
          (∀ n, (𝒱 n).Finite ∧ (∀ V ∈ 𝒱 n, b.IsOpen₂ V) ∧ IsRefinement (𝒱 n) (𝒰 n)) ∧
          (⋃ n, ⋃₀ 𝒱 n) = Set.univ := by rfl

/-- A bitopological space $(X, \tau_1, \tau_2)$ is **$\delta_2$-Menger** if both `b` and `b.swap`
satisfy the one-sided $\delta_2$-Menger property. -/
def IsDelta2Menger (b : BitopologicalSpace X) : Prop :=
  b.IsDelta2MengerOneSided ∧ b.swap.IsDelta2MengerOneSided

lemma isDelta2Menger_def (b : BitopologicalSpace X) :
    b.IsDelta2Menger = (b.IsDelta2MengerOneSided ∧ b.swap.IsDelta2MengerOneSided) := by rfl

@[grind =] lemma isDelta2Menger_iff :
    b.IsDelta2Menger ↔ b.IsDelta2MengerOneSided ∧ b.swap.IsDelta2MengerOneSided := by rfl

/-- Swapping the two topologies preserves the $\delta_2$-Menger property. -/
theorem IsDelta2Menger.swap (hb : b.IsDelta2Menger) : b.swap.IsDelta2Menger :=
  ⟨hb.2, by simpa only [swap_swap] using hb.1⟩

@[simp, grind =] lemma isDelta2Menger_swap_iff :
    b.swap.IsDelta2Menger ↔ b.IsDelta2Menger :=
  ⟨fun h ↦ by simpa only [swap_swap] using h.swap, IsDelta2Menger.swap⟩

/-- A bitopological space $(X, \tau_1, \tau_2)$ is **$(\tau_1, \tau_2)$-weakly Menger** if
$\mathrm{S}_{\mathrm{fin}}(\mathcal{O}_1, \mathcal{O}_{12}^D)$ holds. -/
def IsWeaklyMenger₁₂ (b : BitopologicalSpace X) : Prop :=
  HasFinSelection b.openCovers₁ b.weakOpenCovers₁₂

lemma isWeaklyMenger₁₂_def (b : BitopologicalSpace X) :
    b.IsWeaklyMenger₁₂ = HasFinSelection b.openCovers₁ b.weakOpenCovers₁₂ := by rfl

@[simp, grind =] lemma isWeaklyMenger₁₂_iff :
    b.IsWeaklyMenger₁₂ ↔ HasFinSelection b.openCovers₁ b.weakOpenCovers₁₂ := by rfl

/-- Explicit union-and-closure characterization of `IsWeaklyMenger₁₂`. -/
theorem isWeaklyMenger₁₂_iff_closure₂_iUnion :
    b.IsWeaklyMenger₁₂ ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ b.openCovers₁) →
        ∃ 𝒱 : ℕ → Set (Set X), (∀ n, 𝒱 n ⊆ 𝒰 n ∧ (𝒱 n).Finite) ∧
          b.closure₂ (⋃ n, ⋃₀ 𝒱 n) = Set.univ := by
  rw [isWeaklyMenger₁₂_iff, hasFinSelection_iff]
  constructor
  · intro h 𝒰 h𝒰
    obtain ⟨𝒱, h𝒱, hcov⟩ := h 𝒰 h𝒰
    refine ⟨𝒱, h𝒱, ?_⟩
    rw [mem_weakOpenCovers₁₂_iff] at hcov
    simpa only [Set.sUnion_iUnion] using hcov.2
  · intro h 𝒰 h𝒰
    obtain ⟨𝒱, h𝒱, hcov⟩ := h 𝒰 h𝒰
    refine ⟨𝒱, h𝒱, mem_weakOpenCovers₁₂_iff.mpr ⟨?_, ?_⟩⟩
    · intro U hU
      obtain ⟨n, hUn⟩ := Set.mem_iUnion.mp hU
      exact (mem_openCovers₁_iff.mp (h𝒰 n)).1 U ((h𝒱 n).1 hUn)
    · simpa only [Set.sUnion_iUnion] using hcov

/-- A bitopological space $(X, \tau_1, \tau_2)$ is **$(\tau_1, \tau_2)$-almost Menger** if
$\mathrm{S}_{\mathrm{fin}}(\mathcal{O}_1, \overline{\mathcal{O}_{12}})$ holds. -/
def IsAlmostMenger₁₂ (b : BitopologicalSpace X) : Prop :=
  HasFinSelection b.openCovers₁ b.almostOpenCovers₁₂

lemma isAlmostMenger₁₂_def (b : BitopologicalSpace X) :
    b.IsAlmostMenger₁₂ = HasFinSelection b.openCovers₁ b.almostOpenCovers₁₂ := by rfl

@[simp, grind =] lemma isAlmostMenger₁₂_iff :
    b.IsAlmostMenger₁₂ ↔ HasFinSelection b.openCovers₁ b.almostOpenCovers₁₂ := by rfl

/-- Explicit union-of-closures characterization of `IsAlmostMenger₁₂`. -/
theorem isAlmostMenger₁₂_iff_iUnion_closure₂ :
    b.IsAlmostMenger₁₂ ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ b.openCovers₁) →
        ∃ 𝒱 : ℕ → Set (Set X), (∀ n, 𝒱 n ⊆ 𝒰 n ∧ (𝒱 n).Finite) ∧
          (⋃ n, ⋃ V ∈ 𝒱 n, b.closure₂ V) = Set.univ := by
  rw [isAlmostMenger₁₂_iff, hasFinSelection_iff]
  constructor
  · intro h 𝒰 h𝒰
    obtain ⟨𝒱, h𝒱, hcov⟩ := h 𝒰 h𝒰
    refine ⟨𝒱, h𝒱, ?_⟩
    rw [mem_almostOpenCovers₁₂_iff] at hcov
    simpa only [Set.biUnion_iUnion] using hcov.2
  · intro h 𝒰 h𝒰
    obtain ⟨𝒱, h𝒱, hcov⟩ := h 𝒰 h𝒰
    refine ⟨𝒱, h𝒱, mem_almostOpenCovers₁₂_iff.mpr ⟨?_, ?_⟩⟩
    · intro U hU
      obtain ⟨n, hUn⟩ := Set.mem_iUnion.mp hU
      exact (mem_openCovers₁_iff.mp (h𝒰 n)).1 U ((h𝒱 n).1 hUn)
    · simpa only [Set.biUnion_iUnion] using hcov

/-- A bitopological space $(X, \tau_1, \tau_2)$ is **$(1, 2)$-almost Rothberger** if
$\mathrm{S}_1(\mathcal{O}_1, \overline{\mathcal{O}_{12}})$ holds. -/
def IsAlmostRothberger₁₂ (b : BitopologicalSpace X) : Prop :=
  HasSingleSelection b.openCovers₁ b.almostOpenCovers₁₂

lemma isAlmostRothberger₁₂_def (b : BitopologicalSpace X) :
    b.IsAlmostRothberger₁₂ = HasSingleSelection b.openCovers₁ b.almostOpenCovers₁₂ := by rfl

@[simp, grind =] lemma isAlmostRothberger₁₂_iff :
    b.IsAlmostRothberger₁₂ ↔ HasSingleSelection b.openCovers₁ b.almostOpenCovers₁₂ := by rfl

/-- Explicit sequence-of-closures characterization of `IsAlmostRothberger₁₂`. -/
theorem isAlmostRothberger₁₂_iff_iUnion_closure₂ :
    b.IsAlmostRothberger₁₂ ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ b.openCovers₁) →
        ∃ U : ℕ → Set X, (∀ n, U n ∈ 𝒰 n) ∧ (⋃ n, b.closure₂ (U n)) = Set.univ := by
  rw [isAlmostRothberger₁₂_iff, hasSingleSelection_iff]
  constructor
  · intro h 𝒰 h𝒰
    obtain ⟨U, hU, hcov⟩ := h 𝒰 h𝒰
    refine ⟨U, hU, ?_⟩
    rw [mem_almostOpenCovers₁₂_iff] at hcov
    simpa only [Set.biUnion_range] using hcov.2
  · intro h 𝒰 h𝒰
    obtain ⟨U, hU, hcov⟩ := h 𝒰 h𝒰
    refine ⟨U, hU, mem_almostOpenCovers₁₂_iff.mpr ⟨?_, ?_⟩⟩
    · intro V hV
      obtain ⟨n, rfl⟩ := Set.mem_range.mp hV
      exact (mem_openCovers₁_iff.mp (h𝒰 n)).1 (U n) (hU n)
    · simpa only [Set.biUnion_range] using hcov

/-- Every $(1, 2)$-almost Rothberger space is $(\tau_1, \tau_2)$-almost Menger. -/
theorem IsAlmostRothberger₁₂.isAlmostMenger₁₂ (hb : b.IsAlmostRothberger₁₂) :
    b.IsAlmostMenger₁₂ :=
  (isAlmostRothberger₁₂_iff.mp hb).hasFinSelection

/-- Every $(\tau_1, \tau_2)$-almost Menger space is $(\tau_1, \tau_2)$-weakly Menger. -/
theorem IsAlmostMenger₁₂.isWeaklyMenger₁₂ (hb : b.IsAlmostMenger₁₂) :
    b.IsWeaklyMenger₁₂ :=
  (isAlmostMenger₁₂_iff.mp hb).mono Set.Subset.rfl b.almostOpenCovers₁₂_subset_weakOpenCovers₁₂

end SelectionProperties

/-! ### Reusable refinement and pairwise $P$-space closure lemmas -/

section ReusableLemmas

variable {X : Type*} {b : BitopologicalSpace X}

/-- If $\tau_1$ is regular with respect to $\tau_2$, then every $\tau_1$-open cover $\mathcal{U}$
admits a $\tau_1$-open cover $\mathcal{V}$ whose members satisfy $\tau_2\text{-cl}(V) \subseteq U$
for some $U \in \mathcal{U}$. -/
theorem IsRegularWRT.exists_open₁_closure₂_refinement (hreg : b.IsRegularWRT)
    {𝒰 : Set (Set X)} (h𝒰 : 𝒰 ∈ b.openCovers₁) :
    ∃ 𝒱 ∈ b.openCovers₁, ∀ V ∈ 𝒱, ∃ U ∈ 𝒰, b.closure₂ V ⊆ U := by
  rw [mem_openCovers₁_iff] at h𝒰
  refine ⟨{V | b.IsOpen₁ V ∧ ∃ U ∈ 𝒰, b.closure₂ V ⊆ U}, mem_openCovers₁_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro V hV
    exact hV.1
  · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (h𝒰.2 ▸ Set.mem_univ x)
    obtain ⟨V, hVo, hxV, hcl⟩ := hreg.exists_open₁_closure₂_subset (h𝒰.1 U hU) hxU
    exact Set.mem_sUnion.mpr ⟨V, ⟨hVo, U, hU, hcl⟩, hxV⟩
  · intro V hV
    exact hV.2

/-- In a pairwise $P$-space, the $\tau_2$-closure of a countable union is contained in the union
of the $\tau_2$-closures. -/
theorem IsPairwisePSpace.closure₂_iUnion_subset_iUnion_closure₂ (hp : b.IsPairwisePSpace)
    (U : ℕ → Set X) :
    b.closure₂ (⋃ n, U n) ⊆ ⋃ n, b.closure₂ (U n) := by
  refine b.closure₂_minimal ?_ (hp.isClosed₂_iUnion fun _ ↦ b.isClosed₂_closure₂)
  exact Set.iUnion_mono fun _ ↦ b.subset_closure₂

/-- In a pairwise $P$-space, $\tau_2$-closure commutes with countable unions. -/
theorem IsPairwisePSpace.closure₂_iUnion_eq_iUnion_closure₂ (hp : b.IsPairwisePSpace)
    (U : ℕ → Set X) :
    b.closure₂ (⋃ n, U n) = ⋃ n, b.closure₂ (U n) :=
  Set.Subset.antisymm (hp.closure₂_iUnion_subset_iUnion_closure₂ U) (b.closure₂_iUnion_subset U)

/-- In a pairwise $P$-space, for any sequence of finite families $(\mathcal{V}_n)$, the
$\tau_2$-closure of $\bigcup_n \bigcup \mathcal{V}_n$ is contained in
$\bigcup_n \bigcup_{V \in \mathcal{V}_n} \tau_2\text{-cl}(V)$. -/
theorem IsPairwisePSpace.closure₂_iUnion_sUnion_subset_of_finite (hp : b.IsPairwisePSpace)
    (𝒱 : ℕ → Set (Set X)) (hfin : ∀ n, (𝒱 n).Finite) :
    b.closure₂ (⋃ n, ⋃₀ 𝒱 n) ⊆ ⋃ n, ⋃ V ∈ 𝒱 n, b.closure₂ V := by
  refine (hp.closure₂_iUnion_subset_iUnion_closure₂ (fun n ↦ ⋃₀ 𝒱 n)).trans ?_
  refine Set.iUnion_mono fun n ↦ ?_
  rw [b.closure₂_sUnion_of_finite (hfin n)]

end ReusableLemmas

end PaperLib.Topology.BitopologicalSpace
