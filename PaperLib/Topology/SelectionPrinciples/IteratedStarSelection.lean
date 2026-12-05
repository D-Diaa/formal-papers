module

public import PaperLib.Topology.SelectionPrinciples.GammaSets
public import PaperLib.Topology.SelectionPrinciples.StarCovering
public import PaperLib.Topology.SelectionPrinciples.Star
public import PaperLib.Topology.SelectionPrinciples.StarSelection

/-!
# Iterated Star Selection Principles and Hurewicz Covering Properties

Hurewicz, star-Hurewicz, strongly star-Hurewicz, and selectively strongly star-Hurewicz
properties (`Topology.IsHurewiczSpace`, `Topology.IsStarHurewiczSpace`,
`Topology.IsStronglyStarHurewiczSpace`, `Topology.IsSelStronglyStarHurewicz`), iterated
$n$-star Menger and Rothberger properties (`Topology.IsNStarMengerSpace`,
`Topology.IsStronglyNStarMengerSpace`, `Topology.IsNStarRothbergerSpace`,
`Topology.IsStronglyNStarRothbergerSpace`), `Set.IsOpenCover` and `Topology.coverStar`
characterizations, base equivalences at $n = 0, 1$, the unconditional selection hierarchy, and
homeomorphism invariance under standard Lean axioms.
-/

public section
open Filter Function Set
namespace Topology

/-! ### Open-cover and star characterizations of existing selection classes -/
section OpenCoverCharacterizations

private lemma setStar_eq_coverStar {X : Type*} (A : Set X) (𝒰 : Set (Set X)) :
    setStar A 𝒰 = coverStar A 𝒰 := by
  ext y; simp only [mem_setStar_iff, mem_coverStar_iff, and_comm, and_left_comm]

private lemma starOf_eq_coverStar {X : Type*} (A : Set X) (𝒰 : Set (Set X)) :
    starOf A 𝒰 = coverStar A 𝒰 := by
  ext y; simp only [mem_starOf, mem_coverStar_iff, and_comm, and_left_comm]

private lemma ptStar_eq_coverStar {X : Type*} (x : X) (𝒰 : Set (Set X)) :
    ptStar x 𝒰 = coverStar {x} 𝒰 := by rw [ptStar_def, setStar_eq_coverStar]

section
variable {X : Type*} [TopologicalSpace X]

private lemma mem_openCovers_iff_isOpenCover {𝒰 : Set (Set X)} :
    𝒰 ∈ openCovers X ↔ Set.IsOpenCover 𝒰 := mem_openCovers_iff.trans Set.isOpenCover_iff.symm

private lemma topologyIsOpenCover_iff_isOpenCover {𝒰 : Set (Set X)} :
    Topology.IsOpenCover 𝒰 ↔ Set.IsOpenCover 𝒰 :=
  Topology.isOpenCover_iff.trans Set.isOpenCover_iff.symm

private lemma exists_star_isOpenCover_iff {ι : Sort*} (P : (ℕ → ι) → ℕ → Prop)
    (s : (ℕ → ι) → ℕ → Set X) (hs : ∀ f n, IsOpen (s f n)) :
    (∃ f, (∀ n, P f n) ∧ Set.IsOpenCover (Set.range fun n ↦ s f n)) ↔
      ∃ f, (∀ n, P f n) ∧ ⋃ n, s f n = univ :=
  exists_congr fun f ↦ and_congr_right fun _ ↦ by
    rw [Set.isOpenCover_iff, sUnion_range]; exact and_iff_right (by rintro _ ⟨n, rfl⟩; exact hs f n)

/-- Characterization of `IsMengerSpace` in terms of `Set.IsOpenCover`. -/
theorem isMengerSpace_iff_isOpenCover : IsMengerSpace X ↔
    ∀ 𝒰 : ℕ → Set (Set X), (∀ n, Set.IsOpenCover (𝒰 n)) →
      ∃ 𝒱 : ℕ → Set (Set X), (∀ n, 𝒱 n ⊆ 𝒰 n ∧ (𝒱 n).Finite) ∧ ⋃ n, ⋃₀ (𝒱 n) = univ := by
  rw [isMengerSpace_iff, hasFinSelection_iff]
  refine ⟨fun h 𝒰 h𝒰 ↦ ?_, fun h 𝒰 h𝒰 ↦ ?_⟩
  · obtain ⟨𝒱, h𝒱, hcov⟩ := h 𝒰 fun n ↦ mem_openCovers_iff_isOpenCover.mpr (h𝒰 n)
    exact ⟨𝒱, h𝒱, by simpa only [sUnion_iUnion] using (mem_openCovers_iff.mp hcov).2⟩
  · obtain ⟨𝒱, h𝒱, huniv⟩ := h 𝒰 fun n ↦ mem_openCovers_iff_isOpenCover.mp (h𝒰 n)
    refine ⟨𝒱, h𝒱, mem_openCovers_iff.mpr ⟨fun V hV ↦ ?_, by simpa only [sUnion_iUnion]⟩⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp hV; exact (mem_openCovers_iff.mp (h𝒰 n)).1 V ((h𝒱 n).1 hn)

/-- Characterization of `IsStarMengerSpace` via `Set.IsOpenCover` and `Topology.coverStar`. -/
theorem isStarMengerSpace_iff_isOpenCover : IsStarMengerSpace X ↔
    ∀ 𝒰 : ℕ → Set (Set X), (∀ n, Set.IsOpenCover (𝒰 n)) → ∃ 𝒱 : ℕ → Set (Set X),
      (∀ n, 𝒱 n ⊆ 𝒰 n ∧ (𝒱 n).Finite) ∧ ⋃ n, coverStar (⋃₀ (𝒱 n)) (𝒰 n) = univ := by
  rw [isStarMengerSpace_iff, hasStarFinSelection_iff]
  have hsU : ∀ 𝒰 𝒱 : ℕ → Set (Set X),
      ⋃₀ (⋃ n, (fun V ↦ setStar V (𝒰 n)) '' 𝒱 n) = ⋃ n, coverStar (⋃₀ (𝒱 n)) (𝒰 n) := fun 𝒰 𝒱 ↦ by
    rw [sUnion_iUnion]; refine iUnion_congr fun n ↦ ?_
    rw [sUnion_image, coverStar_sUnion_left]; exact iUnion₂_congr fun V _ ↦ setStar_eq_coverStar V _
  refine ⟨fun h 𝒰 h𝒰 ↦ ?_, fun h 𝒰 h𝒰 ↦ ?_⟩
  · obtain ⟨𝒱, h𝒱, hcov⟩ := h 𝒰 fun n ↦ mem_openCovers_iff_isOpenCover.mpr (h𝒰 n)
    exact ⟨𝒱, h𝒱, hsU 𝒰 𝒱 ▸ (mem_openCovers_iff.mp hcov).2⟩
  · obtain ⟨𝒱, h𝒱, huniv⟩ := h 𝒰 fun n ↦ mem_openCovers_iff_isOpenCover.mp (h𝒰 n)
    refine ⟨𝒱, h𝒱, mem_openCovers_iff.mpr ⟨fun W hW ↦ ?_, (hsU 𝒰 𝒱).trans huniv⟩⟩
    obtain ⟨n, V, _, rfl⟩ := mem_iUnion.mp hW; exact isOpen_setStar (mem_openCovers_iff.mp (h𝒰 n)).1

/-- Characterization of `IsStronglyStarMengerSpace` via `Set.IsOpenCover` and `coverStar`. -/
theorem isStronglyStarMengerSpace_iff_isOpenCover : IsStronglyStarMengerSpace X ↔
    ∀ 𝒰 : ℕ → Set (Set X), (∀ n, Set.IsOpenCover (𝒰 n)) →
      ∃ F : ℕ → Set X, (∀ n, (F n).Finite) ∧ ⋃ n, coverStar (F n) (𝒰 n) = univ := by
  rw [isStronglyStarMengerSpace_iff, hasStronglyStarFinSelection_iff, hasStronglyStarSelection_iff]
  simp only [mem_openCovers_iff_isOpenCover, Set.mem_ofPred_eq, ← setStar_eq_coverStar]
  exact forall₂_congr fun 𝒰 h𝒰 ↦ exists_star_isOpenCover_iff (fun F n ↦ (F n).Finite)
    (fun F n ↦ setStar (F n) (𝒰 n)) fun F n ↦ isOpen_setStar fun _ hU ↦ (h𝒰 n).isOpen hU

/-- Characterization of `IsStarRothbergerSpace` via `Set.IsOpenCover` and `Topology.coverStar`. -/
theorem isStarRothbergerSpace_iff_isOpenCover : IsStarRothbergerSpace X ↔
    ∀ 𝒰 : ℕ → Set (Set X), (∀ n, Set.IsOpenCover (𝒰 n)) →
      ∃ U : ℕ → Set X, (∀ n, U n ∈ 𝒰 n) ∧ ⋃ n, coverStar (U n) (𝒰 n) = univ := by
  rw [isStarRothbergerSpace_iff, hasStarSingleSelection_iff]
  simp only [mem_openCovers_iff_isOpenCover, ← setStar_eq_coverStar]
  exact forall₂_congr fun 𝒰 h𝒰 ↦ exists_star_isOpenCover_iff (fun U n ↦ U n ∈ 𝒰 n)
    (fun U n ↦ setStar (U n) (𝒰 n)) fun U n ↦ isOpen_setStar fun _ hU ↦ (h𝒰 n).isOpen hU

/-- Characterization of `IsStronglyStarRothbergerSpace` via `Set.IsOpenCover` and `coverStar`. -/
theorem isStronglyStarRothbergerSpace_iff_isOpenCover : IsStronglyStarRothbergerSpace X ↔
    ∀ 𝒰 : ℕ → Set (Set X), (∀ n, Set.IsOpenCover (𝒰 n)) →
      ∃ x : ℕ → X, ⋃ n, coverStar {x n} (𝒰 n) = univ := by
  rw [isStronglyStarRothbergerSpace_iff, hasStronglyStarSingleSelection_iff_exists_seq]
  simp only [mem_openCovers_iff_isOpenCover, ← ptStar_eq_coverStar]
  refine forall₂_congr fun 𝒰 h𝒰 ↦ ?_
  simpa only [forall_const, true_and] using
    exists_star_isOpenCover_iff (fun (_ : ℕ → X) _ ↦ True) (fun x n ↦ ptStar (x n) (𝒰 n))
      fun x n ↦ isOpen_ptStar fun _ hU ↦ (h𝒰 n).isOpen hU

/-- Characterization of `IsSelStronglyStarMenger` via `Set.IsOpenCover` and `coverStar`. -/
theorem isSelStronglyStarMenger_iff_coverStar : IsSelStronglyStarMenger X ↔
    ∀ 𝒰 : ℕ → Set (Set X), (∀ n, Set.IsOpenCover (𝒰 n)) → ∀ D : ℕ → Set X, (∀ n, Dense (D n)) →
      ∃ F : ℕ → Set X, (∀ n, F n ⊆ D n ∧ (F n).Finite) ∧ ⋃ n, coverStar (F n) (𝒰 n) = univ := by
  rw [isSelStronglyStarMenger_iff]
  simp only [topologyIsOpenCover_iff_isOpenCover, starOf_eq_coverStar]

/-- Characterization of `IsRothbergerSpace` in terms of `Set.IsOpenCover`. -/
theorem isRothbergerSpace_iff_isOpenCover : IsRothbergerSpace X ↔
    ∀ 𝒰 : ℕ → Set (Set X), (∀ n, Set.IsOpenCover (𝒰 n)) →
      ∃ U : ℕ → Set X, (∀ n, U n ∈ 𝒰 n) ∧ ⋃ n, U n = univ := by
  simp only [isRothbergerSpace_iff, Set.isOpenCover_iff]
end

end OpenCoverCharacterizations

/-! ### Hurewicz and iterated star selection properties -/

section IteratedStarSelectionDefs

/-- **Hurewicz space** ($U_{\mathrm{fin}}(\mathcal{O}, \Gamma)$): every sequence of open covers
admits finite subfamilies whose unions eventually contain every point of $X$. -/
def IsHurewiczSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, Set.IsOpenCover (𝒰 n)) → ∃ 𝒱 : ℕ → Set (Set X),
    (∀ n, 𝒱 n ⊆ 𝒰 n ∧ (𝒱 n).Finite) ∧ ∀ x : X, ∀ᶠ n in atTop, x ∈ ⋃₀ (𝒱 n)

theorem isHurewiczSpace_def (X : Type*) [TopologicalSpace X] : IsHurewiczSpace X =
    (∀ 𝒰 : ℕ → Set (Set X), (∀ n, Set.IsOpenCover (𝒰 n)) → ∃ 𝒱 : ℕ → Set (Set X),
      (∀ n, 𝒱 n ⊆ 𝒰 n ∧ (𝒱 n).Finite) ∧ ∀ x : X, ∀ᶠ n in atTop, x ∈ ⋃₀ (𝒱 n)) := by rfl

@[simp, grind =] theorem isHurewiczSpace_iff {X : Type*} [TopologicalSpace X] :
    IsHurewiczSpace X ↔ ∀ 𝒰 : ℕ → Set (Set X),
      (∀ n, Set.IsOpenCover (𝒰 n)) → ∃ 𝒱 : ℕ → Set (Set X), (∀ n, 𝒱 n ⊆ 𝒰 n ∧ (𝒱 n).Finite) ∧
        ∀ x : X, ∀ᶠ n in atTop, x ∈ ⋃₀ (𝒱 n) := by rfl

/-- **Star-Hurewicz space**: every sequence of open covers admits finite subfamilies
$\mathcal{V}_k \subseteq \mathcal{U}_k$ whose stars eventually contain every point of $X$. -/
def IsStarHurewiczSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ k, Set.IsOpenCover (𝒰 k)) → ∃ 𝒱 : ℕ → Set (Set X),
    (∀ k, 𝒱 k ⊆ 𝒰 k ∧ (𝒱 k).Finite) ∧ ∀ x : X, ∀ᶠ k in atTop, x ∈ coverStar (⋃₀ (𝒱 k)) (𝒰 k)

theorem isStarHurewiczSpace_def (X : Type*) [TopologicalSpace X] : IsStarHurewiczSpace X =
    (∀ 𝒰 : ℕ → Set (Set X), (∀ k, Set.IsOpenCover (𝒰 k)) → ∃ 𝒱 : ℕ → Set (Set X),
      (∀ k, 𝒱 k ⊆ 𝒰 k ∧ (𝒱 k).Finite) ∧
        ∀ x : X, ∀ᶠ k in atTop, x ∈ coverStar (⋃₀ (𝒱 k)) (𝒰 k)) := by rfl

@[simp, grind =] theorem isStarHurewiczSpace_iff {X : Type*} [TopologicalSpace X] :
    IsStarHurewiczSpace X ↔ ∀ 𝒰 : ℕ → Set (Set X),
      (∀ k, Set.IsOpenCover (𝒰 k)) → ∃ 𝒱 : ℕ → Set (Set X), (∀ k, 𝒱 k ⊆ 𝒰 k ∧ (𝒱 k).Finite) ∧
        ∀ x : X, ∀ᶠ k in atTop, x ∈ coverStar (⋃₀ (𝒱 k)) (𝒰 k) := by rfl

/-- **Strongly star-Hurewicz space**: every sequence of open covers admits finite subsets
$F_k \subseteq X$ whose stars eventually contain every point of $X$. -/
def IsStronglyStarHurewiczSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ k, Set.IsOpenCover (𝒰 k)) →
    ∃ F : ℕ → Set X, (∀ k, (F k).Finite) ∧ ∀ x : X, ∀ᶠ k in atTop, x ∈ coverStar (F k) (𝒰 k)

theorem isStronglyStarHurewiczSpace_def (X : Type*) [TopologicalSpace X] :
    IsStronglyStarHurewiczSpace X =
      (∀ 𝒰 : ℕ → Set (Set X), (∀ k, Set.IsOpenCover (𝒰 k)) → ∃ F : ℕ → Set X,
        (∀ k, (F k).Finite) ∧ ∀ x : X, ∀ᶠ k in atTop, x ∈ coverStar (F k) (𝒰 k)) := by rfl

@[simp, grind =] theorem isStronglyStarHurewiczSpace_iff {X : Type*} [TopologicalSpace X] :
    IsStronglyStarHurewiczSpace X ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ k, Set.IsOpenCover (𝒰 k)) → ∃ F : ℕ → Set X,
        (∀ k, (F k).Finite) ∧ ∀ x : X, ∀ᶠ k in atTop, x ∈ coverStar (F k) (𝒰 k) := by rfl

/-- **Selectively strongly star-Hurewicz space** ($\mathrm{selSSH}$): for open covers
$\mathcal{U}_k$ and dense $D_k$, finite $F_k \subseteq D_k$ have stars eventually covering $X$. -/
def IsSelStronglyStarHurewicz (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ k, Set.IsOpenCover (𝒰 k)) → ∀ D : ℕ → Set X, (∀ k, Dense (D k)) →
    ∃ F : ℕ → Set X, (∀ k, F k ⊆ D k ∧ (F k).Finite) ∧
      ∀ x : X, ∀ᶠ k in atTop, x ∈ coverStar (F k) (𝒰 k)

theorem isSelStronglyStarHurewicz_def (X : Type*) [TopologicalSpace X] :
    IsSelStronglyStarHurewicz X =
      (∀ 𝒰 : ℕ → Set (Set X), (∀ k, Set.IsOpenCover (𝒰 k)) → ∀ D : ℕ → Set X, (∀ k, Dense (D k)) →
        ∃ F : ℕ → Set X, (∀ k, F k ⊆ D k ∧ (F k).Finite) ∧
          ∀ x : X, ∀ᶠ k in atTop, x ∈ coverStar (F k) (𝒰 k)) := by rfl

@[simp, grind =] theorem isSelStronglyStarHurewicz_iff {X : Type*} [TopologicalSpace X] :
    IsSelStronglyStarHurewicz X ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ k, Set.IsOpenCover (𝒰 k)) → ∀ D : ℕ → Set X, (∀ k, Dense (D k)) →
        ∃ F : ℕ → Set X, (∀ k, F k ⊆ D k ∧ (F k).Finite) ∧
          ∀ x : X, ∀ᶠ k in atTop, x ∈ coverStar (F k) (𝒰 k) := by rfl

/-- **$n$-star-Menger space**: open covers $(\mathcal{U}_k)$ admit finite subfamilies
$\mathcal{V}_k \subseteq \mathcal{U}_k$ whose $n$-stars cover $X$. -/
def IsNStarMengerSpace (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ k, Set.IsOpenCover (𝒰 k)) → ∃ 𝒱 : ℕ → Set (Set X),
    (∀ k, 𝒱 k ⊆ 𝒰 k ∧ (𝒱 k).Finite) ∧ ⋃ k, iteratedCoverStar n (⋃₀ (𝒱 k)) (𝒰 k) = univ

theorem isNStarMengerSpace_def (n : ℕ) (X : Type*) [TopologicalSpace X] :
    IsNStarMengerSpace n X = (∀ 𝒰 : ℕ → Set (Set X),
      (∀ k, Set.IsOpenCover (𝒰 k)) → ∃ 𝒱 : ℕ → Set (Set X), (∀ k, 𝒱 k ⊆ 𝒰 k ∧ (𝒱 k).Finite) ∧
        ⋃ k, iteratedCoverStar n (⋃₀ (𝒱 k)) (𝒰 k) = univ) := by rfl

@[simp, grind =] theorem isNStarMengerSpace_iff {n : ℕ} {X : Type*} [TopologicalSpace X] :
    IsNStarMengerSpace n X ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ k, Set.IsOpenCover (𝒰 k)) → ∃ 𝒱 : ℕ → Set (Set X),
        (∀ k, 𝒱 k ⊆ 𝒰 k ∧ (𝒱 k).Finite) ∧
          ⋃ k, iteratedCoverStar n (⋃₀ (𝒱 k)) (𝒰 k) = univ := by rfl

/-- **Strongly $n$-star-Menger space**: every sequence of open covers admits finite
$F_k \subseteq X$ with $\bigcup_k \mathrm{St}^n(F_k, \mathcal{U}_k) = X$. -/
def IsStronglyNStarMengerSpace (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ k, Set.IsOpenCover (𝒰 k)) →
    ∃ F : ℕ → Set X, (∀ k, (F k).Finite) ∧ ⋃ k, iteratedCoverStar n (F k) (𝒰 k) = univ

theorem isStronglyNStarMengerSpace_def (n : ℕ) (X : Type*) [TopologicalSpace X] :
    IsStronglyNStarMengerSpace n X =
      (∀ 𝒰 : ℕ → Set (Set X), (∀ k, Set.IsOpenCover (𝒰 k)) → ∃ F : ℕ → Set X,
        (∀ k, (F k).Finite) ∧ ⋃ k, iteratedCoverStar n (F k) (𝒰 k) = univ) := by rfl

@[simp, grind =] theorem isStronglyNStarMengerSpace_iff {n : ℕ} {X : Type*} [TopologicalSpace X] :
    IsStronglyNStarMengerSpace n X ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ k, Set.IsOpenCover (𝒰 k)) → ∃ F : ℕ → Set X,
        (∀ k, (F k).Finite) ∧ ⋃ k, iteratedCoverStar n (F k) (𝒰 k) = univ := by rfl

/-- **$n$-star-Rothberger space**: every sequence of open covers admits $U_k \in \mathcal{U}_k$
with $\bigcup_k \mathrm{St}^n(U_k, \mathcal{U}_k) = X$. -/
def IsNStarRothbergerSpace (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ k, Set.IsOpenCover (𝒰 k)) →
    ∃ U : ℕ → Set X, (∀ k, U k ∈ 𝒰 k) ∧ ⋃ k, iteratedCoverStar n (U k) (𝒰 k) = univ

theorem isNStarRothbergerSpace_def (n : ℕ) (X : Type*) [TopologicalSpace X] :
    IsNStarRothbergerSpace n X =
      (∀ 𝒰 : ℕ → Set (Set X), (∀ k, Set.IsOpenCover (𝒰 k)) → ∃ U : ℕ → Set X,
        (∀ k, U k ∈ 𝒰 k) ∧ ⋃ k, iteratedCoverStar n (U k) (𝒰 k) = univ) := by rfl

@[simp, grind =] theorem isNStarRothbergerSpace_iff {n : ℕ} {X : Type*} [TopologicalSpace X] :
    IsNStarRothbergerSpace n X ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ k, Set.IsOpenCover (𝒰 k)) → ∃ U : ℕ → Set X,
        (∀ k, U k ∈ 𝒰 k) ∧ ⋃ k, iteratedCoverStar n (U k) (𝒰 k) = univ := by rfl

/-- **Strongly $n$-star-Rothberger space**: every sequence of open covers admits $x_k \in X$ with
$\bigcup_k \mathrm{St}^n(\{x_k\}, \mathcal{U}_k) = X$. -/
def IsStronglyNStarRothbergerSpace (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ k, Set.IsOpenCover (𝒰 k)) →
    ∃ x : ℕ → X, ⋃ k, iteratedCoverStar n {x k} (𝒰 k) = univ

theorem isStronglyNStarRothbergerSpace_def (n : ℕ) (X : Type*) [TopologicalSpace X] :
    IsStronglyNStarRothbergerSpace n X =
      (∀ 𝒰 : ℕ → Set (Set X), (∀ k, Set.IsOpenCover (𝒰 k)) →
        ∃ x : ℕ → X, ⋃ k, iteratedCoverStar n {x k} (𝒰 k) = univ) := by rfl

@[simp, grind =] theorem isStronglyNStarRothbergerSpace_iff {n : ℕ} {X : Type*}
    [TopologicalSpace X] :
    IsStronglyNStarRothbergerSpace n X ↔ ∀ 𝒰 : ℕ → Set (Set X), (∀ k, Set.IsOpenCover (𝒰 k)) →
      ∃ x : ℕ → X, ⋃ k, iteratedCoverStar n {x k} (𝒰 k) = univ := by rfl

section
variable {X : Type*} [TopologicalSpace X]

/-- $0$-star-Menger is equivalent to Menger. -/
theorem isNStarMengerSpace_zero_iff : IsNStarMengerSpace 0 X ↔
    IsMengerSpace X := by rw [isNStarMengerSpace_iff, isMengerSpace_iff_isOpenCover]; simp

/-- $1$-star-Menger is equivalent to star-Menger. -/
theorem isNStarMengerSpace_one_iff : IsNStarMengerSpace 1 X ↔
    IsStarMengerSpace X := by rw [isNStarMengerSpace_iff, isStarMengerSpace_iff_isOpenCover]; simp

/-- Strongly $1$-star-Menger is equivalent to strongly star-Menger. -/
theorem isStronglyNStarMengerSpace_one_iff :
    IsStronglyNStarMengerSpace 1 X ↔ IsStronglyStarMengerSpace X := by
  rw [isStronglyNStarMengerSpace_iff, isStronglyStarMengerSpace_iff_isOpenCover]; simp

/-- $0$-star-Rothberger is equivalent to Rothberger. -/
theorem isNStarRothbergerSpace_zero_iff :
    IsNStarRothbergerSpace 0 X ↔ IsRothbergerSpace X := by
  rw [isNStarRothbergerSpace_iff, isRothbergerSpace_iff_isOpenCover]; simp

/-- $1$-star-Rothberger is equivalent to star-Rothberger. -/
theorem isNStarRothbergerSpace_one_iff :
    IsNStarRothbergerSpace 1 X ↔ IsStarRothbergerSpace X := by
  rw [isNStarRothbergerSpace_iff, isStarRothbergerSpace_iff_isOpenCover]; simp

/-- Strongly $1$-star-Rothberger is equivalent to strongly star-Rothberger. -/
theorem isStronglyNStarRothbergerSpace_one_iff :
    IsStronglyNStarRothbergerSpace 1 X ↔ IsStronglyStarRothbergerSpace X := by
  rw [isStronglyNStarRothbergerSpace_iff, isStronglyStarRothbergerSpace_iff_isOpenCover]; simp

end

end IteratedStarSelectionDefs

/-! ### Unconditional selection hierarchy and iteration monotonicity -/
section HierarchyAndMonotonicity
variable {X : Type*} [TopologicalSpace X]

private lemma iUnion_univ_of_evt {Y : Type*} {A : ℕ → Set Y}
    (h : ∀ x : Y, ∀ᶠ n in atTop, x ∈ A n) : ⋃ n, A n = univ :=
  eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr (h x).exists

private lemma exists_finite_subcover_seq {𝒰 : ℕ → Set (Set X)} (h𝒰 : ∀ k, Set.IsOpenCover (𝒰 k))
    (F : ℕ → Set X) (hF : ∀ k, (F k).Finite) :
    ∃ 𝒱 : ℕ → Set (Set X), (∀ k, 𝒱 k ⊆ 𝒰 k ∧ (𝒱 k).Finite) ∧ ∀ k, F k ⊆ ⋃₀ (𝒱 k) := by
  have : ∀ k, Finite ↥(F k) := fun k ↦ (hF k).to_subtype
  choose U hU𝒰 hxU using fun k (x : ↥(F k)) ↦ (h𝒰 k).exists_mem x.1
  exact ⟨fun k ↦ range (U k), fun k ↦ ⟨by rintro _ ⟨x, rfl⟩; exact hU𝒰 k x, finite_range _⟩,
    fun k x hx ↦ mem_sUnion.mpr ⟨U k ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hxU k ⟨x, hx⟩⟩⟩

private lemma exists_finite_dense_seq {𝒰 : ℕ → Set (Set X)} (h𝒰 : ∀ k, Set.IsOpenCover (𝒰 k))
    (𝒱 : ℕ → Set (Set X)) (h𝒱 : ∀ k, 𝒱 k ⊆ 𝒰 k ∧ (𝒱 k).Finite)
    (D : ℕ → Set X) (hD : ∀ k, Dense (D k)) : ∃ F : ℕ → Set X,
      (∀ k, F k ⊆ D k ∧ (F k).Finite) ∧ ∀ k, ⋃₀ (𝒱 k) ⊆ coverStar (F k) (𝒰 k) := by
  let 𝒱' : ∀ k, Set (Set X) := fun k ↦ {V ∈ 𝒱 k | V.Nonempty}
  have : ∀ k, Finite ↥(𝒱' k) := fun k ↦ ((h𝒱 k).2.subset (sep_subset _ _)).to_subtype
  choose d hdV hdD using fun k (V : ↥(𝒱' k)) ↦
    (hD k).inter_open_nonempty V.1 ((h𝒰 k).isOpen ((h𝒱 k).1 V.2.1)) V.2.2
  refine ⟨fun k ↦ range (d k), fun k ↦ ⟨by rintro _ ⟨V, rfl⟩; exact hdD k V, finite_range _⟩,
    fun k x hx ↦ ?_⟩
  obtain ⟨V, hV, hxV⟩ := mem_sUnion.mp hx
  exact mem_coverStar_iff.mpr
    ⟨V, (h𝒱 k).1 hV, hxV, d k ⟨V, hV, x, hxV⟩, hdV k ⟨V, hV, x, hxV⟩, mem_range_self _⟩

private lemma iUnion_star_le {m n : ℕ} (hmn : m ≤ n) {A : ℕ → Set X} {𝒰 : ℕ → Set (Set X)}
    (h𝒰 : ∀ k, Set.IsOpenCover (𝒰 k)) (hu : ⋃ k, iteratedCoverStar m (A k) (𝒰 k) = univ) :
    ⋃ k, iteratedCoverStar n (A k) (𝒰 k) = univ :=
  univ_subset_iff.mp (hu ▸ iUnion_mono fun k ↦
    iteratedCoverStar_mono_nat_of_sUnion_eq_univ hmn (h𝒰 k).sUnion_eq_univ)

/-- Every compact space is a Hurewicz space. -/
theorem IsHurewiczSpace.of_compactSpace [CompactSpace X] :
    IsHurewiczSpace X := fun 𝒰 h𝒰 ↦ by
  choose 𝒱 h𝒱s h𝒱f h𝒱u using fun n ↦ (isNStarCompactSpace_zero_iff_compactSpace.mpr
    ‹_›).exists_finite_subset_iteratedCoverStar (𝒰 n) (h𝒰 n)
  exact ⟨𝒱, fun n ↦ ⟨h𝒱s n, h𝒱f n⟩, fun x ↦ Eventually.of_forall fun n ↦ by
    have h := h𝒱u n; rw [iteratedCoverStar_zero] at h; exact h.symm ▸ mem_univ x⟩

/-- Every Hurewicz space is a Menger space. -/
theorem IsHurewiczSpace.isMengerSpace (h : IsHurewiczSpace X) : IsMengerSpace X :=
  isMengerSpace_iff_isOpenCover.mpr fun 𝒰 h𝒰 ↦
    let ⟨𝒱, h𝒱, hevt⟩ := h 𝒰 h𝒰; ⟨𝒱, h𝒱, iUnion_univ_of_evt hevt⟩

/-- Every Hurewicz space is selectively strongly star-Hurewicz. -/
theorem IsHurewiczSpace.isSelStronglyStarHurewicz (h : IsHurewiczSpace X) :
    IsSelStronglyStarHurewicz X := fun 𝒰 h𝒰 D hD ↦
  let ⟨𝒱, h𝒱, hevt⟩ := h 𝒰 h𝒰; let ⟨F, hF, hFsub⟩ := exists_finite_dense_seq h𝒰 𝒱 h𝒱 D hD
  ⟨F, hF, fun x ↦ (hevt x).mono fun k hk ↦ hFsub k hk⟩

/-- Every Menger space is selectively strongly star-Menger. -/
theorem IsMengerSpace.isSelStronglyStarMenger (h : IsMengerSpace X) :
    IsSelStronglyStarMenger X := isSelStronglyStarMenger_iff_coverStar.mpr fun 𝒰 h𝒰 D hD ↦
  let ⟨𝒱, h𝒱, huniv⟩ := isMengerSpace_iff_isOpenCover.mp h 𝒰 h𝒰
  let ⟨F, hF, hFsub⟩ := exists_finite_dense_seq h𝒰 𝒱 h𝒱 D hD
  ⟨F, hF, univ_subset_iff.mp (huniv ▸ iUnion_mono hFsub)⟩

/-- Every selectively strongly star-Hurewicz space is selectively strongly star-Menger. -/
theorem IsSelStronglyStarHurewicz.isSelStronglyStarMenger (h : IsSelStronglyStarHurewicz X) :
    IsSelStronglyStarMenger X := isSelStronglyStarMenger_iff_coverStar.mpr fun 𝒰 h𝒰 D hD ↦
  let ⟨F, hF, hevt⟩ := h 𝒰 h𝒰 D hD; ⟨F, hF, iUnion_univ_of_evt hevt⟩

/-- Every selectively strongly star-Hurewicz space is strongly star-Hurewicz. -/
theorem IsSelStronglyStarHurewicz.isStronglyStarHurewicz (h : IsSelStronglyStarHurewicz X) :
    IsStronglyStarHurewiczSpace X := fun 𝒰 h𝒰 ↦
  let ⟨F, hF, hevt⟩ := h 𝒰 h𝒰 (fun _ ↦ univ) (fun _ ↦ dense_univ); ⟨F, fun k ↦ (hF k).2, hevt⟩

/-- Every selectively strongly star-Menger space is strongly star-Menger. -/
theorem IsSelStronglyStarMenger.isStronglyStarMenger (h : IsSelStronglyStarMenger X) :
    IsStronglyStarMengerSpace X := isStronglyStarMengerSpace_iff_isOpenCover.mpr fun 𝒰 h𝒰 ↦
  let ⟨F, hF, hu⟩ := isSelStronglyStarMenger_iff_coverStar.mp h 𝒰 h𝒰 (fun _ ↦ univ) fun _ ↦
    dense_univ
  ⟨F, fun k ↦ (hF k).2, hu⟩

/-- Every Hurewicz space is strongly star-Hurewicz. -/
theorem IsHurewiczSpace.isStronglyStarHurewiczSpace (h : IsHurewiczSpace X) :
    IsStronglyStarHurewiczSpace X := h.isSelStronglyStarHurewicz.isStronglyStarHurewicz

/-- Every strongly star-compact space is strongly star-Hurewicz. -/
theorem IsStronglyStarHurewiczSpace.of_isStronglyStarCompactSpace
    [IsStronglyStarCompactSpace X] : IsStronglyStarHurewiczSpace X :=
  fun 𝒰 h𝒰 ↦ let ⟨F, hF⟩ := Classical.axiom_of_choice fun k ↦
    IsStronglyStarCompactSpace.exists_finite_set_coverStar (𝒰 k) (h𝒰 k)
  ⟨F, fun k ↦ (hF k).1, fun x ↦ Eventually.of_forall fun k ↦ (hF k).2.symm ▸ mem_univ x⟩

/-- Every strongly star-Hurewicz space is strongly star-Menger. -/
theorem IsStronglyStarHurewiczSpace.isStronglyStarMengerSpace (h : IsStronglyStarHurewiczSpace X) :
    IsStronglyStarMengerSpace X := isStronglyStarMengerSpace_iff_isOpenCover.mpr fun 𝒰 h𝒰 ↦
  let ⟨F, hFfin, hevt⟩ := h 𝒰 h𝒰; ⟨F, hFfin, iUnion_univ_of_evt hevt⟩

/-- Every star-compact space is star-Hurewicz. -/
theorem IsStarHurewiczSpace.of_isStarCompactSpace
    [IsStarCompactSpace X] : IsStarHurewiczSpace X := fun 𝒰 h𝒰 ↦
  let ⟨𝒱, h𝒱⟩ := Classical.axiom_of_choice fun k ↦
    IsStarCompactSpace.exists_finite_subset_coverStar (𝒰 k) (h𝒰 k)
  ⟨𝒱, fun k ↦ ⟨(h𝒱 k).1, (h𝒱 k).2.1⟩,
    fun x ↦ Eventually.of_forall fun k ↦ (h𝒱 k).2.2.symm ▸ mem_univ x⟩

/-- Every star-Hurewicz space is star-Menger. -/
theorem IsStarHurewiczSpace.isStarMengerSpace (h : IsStarHurewiczSpace X) : IsStarMengerSpace X :=
  isStarMengerSpace_iff_isOpenCover.mpr fun 𝒰 h𝒰 ↦
    let ⟨𝒱, h𝒱, hevt⟩ := h 𝒰 h𝒰; ⟨𝒱, h𝒱, iUnion_univ_of_evt hevt⟩

/-- Every strongly star-Hurewicz space is star-Hurewicz. -/
theorem IsStronglyStarHurewiczSpace.isStarHurewiczSpace (h : IsStronglyStarHurewiczSpace X) :
    IsStarHurewiczSpace X := fun 𝒰 h𝒰 ↦
  let ⟨F, hFfin, hevt⟩ := h 𝒰 h𝒰; let ⟨𝒱, h𝒱, hFsub⟩ := exists_finite_subcover_seq h𝒰 F hFfin
  ⟨𝒱, h𝒱, fun x ↦ (hevt x).mono fun k hk ↦ coverStar_mono_left (hFsub k) hk⟩

/-- Every strongly $n$-star-Menger space is $n$-star-Menger. -/
theorem IsStronglyNStarMengerSpace.isNStarMengerSpace {n : ℕ}
    (h : IsStronglyNStarMengerSpace n X) : IsNStarMengerSpace n X := fun 𝒰 h𝒰 ↦
  let ⟨F, hFfin, huniv⟩ := h 𝒰 h𝒰; let ⟨𝒱, h𝒱, hFsub⟩ := exists_finite_subcover_seq h𝒰 F hFfin
  ⟨𝒱, h𝒱, univ_subset_iff.mp (huniv ▸ iUnion_mono fun k ↦ iteratedCoverStar_mono_left (hFsub k))⟩

/-- Monotonicity of `IsNStarMengerSpace` in the iteration count $n$. -/
theorem IsNStarMengerSpace.mono {m n : ℕ} (h : IsNStarMengerSpace m X) (hmn : m ≤ n) :
    IsNStarMengerSpace n X := fun 𝒰 h𝒰 ↦
  let ⟨𝒱, h𝒱, huniv⟩ := h 𝒰 h𝒰; ⟨𝒱, h𝒱, iUnion_star_le hmn h𝒰 huniv⟩

/-- Monotonicity of `IsStronglyNStarMengerSpace` in the iteration count $n$. -/
theorem IsStronglyNStarMengerSpace.mono {m n : ℕ} (h : IsStronglyNStarMengerSpace m X)
    (hmn : m ≤ n) : IsStronglyNStarMengerSpace n X := fun 𝒰 h𝒰 ↦
  let ⟨F, hFfin, huniv⟩ := h 𝒰 h𝒰; ⟨F, hFfin, iUnion_star_le hmn h𝒰 huniv⟩

/-- Every $n$-star-Menger space is $n$-star-Lindelöf. -/
theorem IsNStarMengerSpace.isNStarLindelofSpace {n : ℕ} (h : IsNStarMengerSpace n X) :
    IsNStarLindelofSpace n X := ⟨fun 𝒰 h𝒰 ↦ let ⟨𝒱, h𝒱, hu⟩ := h (fun _ ↦ 𝒰) fun _ ↦ h𝒰
  ⟨⋃ k, 𝒱 k, iUnion_subset fun k ↦ (h𝒱 k).1, countable_iUnion fun k ↦ (h𝒱 k).2.countable,
    by rw [sUnion_iUnion, iteratedCoverStar_iUnion_left]; exact hu⟩⟩

/-- Every Menger space is a Lindelöf space. -/
theorem IsMengerSpace.lindelofSpace (h : IsMengerSpace X) : LindelofSpace X :=
  isNStarLindelofSpace_zero_iff_lindelofSpace.mp
    (IsNStarMengerSpace.isNStarLindelofSpace (isNStarMengerSpace_zero_iff.mpr h))

/-- Every strongly $n$-star-Menger space is strongly $n$-star-Lindelöf. -/
theorem IsStronglyNStarMengerSpace.isStronglyNStarLindelofSpace {n : ℕ}
    (h : IsStronglyNStarMengerSpace n X) : IsStronglyNStarLindelofSpace n X := ⟨fun 𝒰 h𝒰 ↦
  let ⟨F, hFfin, huniv⟩ := h (fun _ ↦ 𝒰) fun _ ↦ h𝒰
  ⟨⋃ k, F k, countable_iUnion fun k ↦ (hFfin k).countable,
    by rw [iteratedCoverStar_iUnion_left]; exact huniv⟩⟩

/-- Every strongly $n$-star-Rothberger space is $n$-star-Rothberger. -/
theorem IsStronglyNStarRothbergerSpace.isNStarRothbergerSpace {n : ℕ}
    (h : IsStronglyNStarRothbergerSpace n X) : IsNStarRothbergerSpace n X := fun 𝒰 h𝒰 ↦ by
  obtain ⟨x, huniv⟩ := h 𝒰 h𝒰; choose U hU𝒰 hxU using fun k ↦ (h𝒰 k).exists_mem (x k)
  exact ⟨U, hU𝒰, univ_subset_iff.mp (huniv ▸ iUnion_mono fun k ↦
    iteratedCoverStar_mono_left (singleton_subset_iff.mpr (hxU k)))⟩

/-- Every $n$-star-Rothberger space is $n$-star-Menger. -/
theorem IsNStarRothbergerSpace.isNStarMengerSpace {n : ℕ} (h : IsNStarRothbergerSpace n X) :
    IsNStarMengerSpace n X := fun 𝒰 h𝒰 ↦ let ⟨U, hU, hu⟩ := h 𝒰 h𝒰
  ⟨fun k ↦ {U k}, fun k ↦ ⟨singleton_subset_iff.mpr (hU k), finite_singleton _⟩,
    by simpa only [sUnion_singleton] using hu⟩

/-- Every strongly $n$-star-Rothberger space is strongly $n$-star-Menger. -/
theorem IsStronglyNStarRothbergerSpace.isStronglyNStarMengerSpace {n : ℕ}
    (h : IsStronglyNStarRothbergerSpace n X) : IsStronglyNStarMengerSpace n X := fun 𝒰 h𝒰 ↦
  let ⟨x, huniv⟩ := h 𝒰 h𝒰; ⟨fun k ↦ {x k}, fun _ ↦ finite_singleton _, huniv⟩

/-- Monotonicity of `IsNStarRothbergerSpace` in the iteration count $n$. -/
theorem IsNStarRothbergerSpace.mono {m n : ℕ} (h : IsNStarRothbergerSpace m X) (hmn : m ≤ n) :
    IsNStarRothbergerSpace n X := fun 𝒰 h𝒰 ↦
  let ⟨U, hU, huniv⟩ := h 𝒰 h𝒰; ⟨U, hU, iUnion_star_le hmn h𝒰 huniv⟩

/-- Monotonicity of `IsStronglyNStarRothbergerSpace` in the iteration count $n$. -/
theorem IsStronglyNStarRothbergerSpace.mono {m n : ℕ} (h : IsStronglyNStarRothbergerSpace m X)
    (hmn : m ≤ n) : IsStronglyNStarRothbergerSpace n X := fun 𝒰 h𝒰 ↦
  let ⟨x, huniv⟩ := h 𝒰 h𝒰; ⟨x, iUnion_star_le hmn h𝒰 huniv⟩

/-- Every $n$-star-Rothberger space is strongly $(n+1)$-star-Rothberger. -/
theorem IsNStarRothbergerSpace.isStronglyNStarRothbergerSpace_succ {n : ℕ}
    (h : IsNStarRothbergerSpace n X) : IsStronglyNStarRothbergerSpace (n + 1) X := fun 𝒰 h𝒰 ↦ by
  rcases isEmpty_or_nonempty X with hE | ⟨⟨x₀⟩⟩
  · exact (h (fun _ ↦ ∅) fun _ ↦ Set.isOpenCover_iff.mpr ⟨fun _ h' ↦ h'.elim,
      eq_univ_iff_forall.mpr fun z ↦ (hE.false z).elim⟩).choose_spec.1 0 |>.elim
  · obtain ⟨U, hU, huniv⟩ := h 𝒰 h𝒰; classical
    let x : ℕ → X := fun k ↦ if hne : (U k).Nonempty then hne.some else x₀
    refine ⟨x, univ_subset_iff.mp (huniv ▸ iUnion_mono fun k ↦ ?_)⟩
    rw [← iteratedCoverStar_succ_right]
    exact iteratedCoverStar_mono_left fun z hz ↦ have hne : (U k).Nonempty := ⟨z, hz⟩
      mem_coverStar_iff.mpr ⟨U k, hU k, hz, x k, by simp [x, hne, hne.some_mem], mem_singleton _⟩
end HierarchyAndMonotonicity

/-! ### Homeomorphism invariance -/
section HomeomorphInvariance
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma coverStar_preimage_homeomorph (e : X ≃ₜ Y) (A : Set Y) (𝒰 : Set (Set Y)) :
    coverStar (e ⁻¹' A) ((fun U ↦ e ⁻¹' U) '' 𝒰) = e ⁻¹' coverStar A 𝒰 := by
  ext x; simp only [mem_coverStar_iff, mem_image, mem_preimage]
  exact ⟨fun ⟨_, ⟨U, hU, rfl⟩, hxU, z, hzU, hzA⟩ ↦ ⟨U, hU, hxU, e z, hzU, hzA⟩,
    fun ⟨U, hU, hxU, y, hyU, hyA⟩ ↦
      ⟨e ⁻¹' U, ⟨U, hU, rfl⟩, hxU, e.symm y, by simpa using hyU, by simpa using hyA⟩⟩

private lemma iteratedCoverStar_preimage_homeomorph (e : X ≃ₜ Y) (n : ℕ) (A : Set Y)
    (𝒰 : Set (Set Y)) : iteratedCoverStar n (e ⁻¹' A) ((fun U ↦ e ⁻¹' U) '' 𝒰) =
    e ⁻¹' iteratedCoverStar n A 𝒰 := Nat.rec rfl (fun _ ih ↦ by
  rw [iteratedCoverStar_succ, ih, coverStar_preimage_homeomorph, ← iteratedCoverStar_succ]) n

private lemma finite_subset_image_of_preimage (e : X ≃ₜ Y) {𝒰 : Set (Set Y)} {𝒱' : Set (Set X)}
    (hsub : 𝒱' ⊆ (fun U ↦ e ⁻¹' U) '' 𝒰) (hfin : 𝒱'.Finite) :
    ∃ 𝒱 ⊆ 𝒰, 𝒱.Finite ∧ e ⁻¹' (⋃₀ 𝒱) = ⋃₀ 𝒱' := by
  refine ⟨(fun V ↦ e.symm ⁻¹' V) '' 𝒱', ?_, hfin.image _, ?_⟩
  · rintro _ ⟨V, hV, rfl⟩; obtain ⟨U, hU, rfl⟩ := hsub hV; simpa [preimage_preimage] using hU
  · ext x; simp only [mem_preimage, mem_sUnion, mem_image]
    exact ⟨fun ⟨_, ⟨V, hV, rfl⟩, hx⟩ ↦ ⟨V, hV, by simpa using hx⟩,
      fun ⟨V, hV, hx⟩ ↦ ⟨e.symm ⁻¹' V, ⟨V, hV, rfl⟩, by simpa using hx⟩⟩

private lemma iUnion_star_image_homeomorph (e : X ≃ₜ Y) (n : ℕ) (S : ℕ → Set X)
    (𝒰 : ℕ → Set (Set Y))
    (h : ⋃ k, iteratedCoverStar n (S k) ((fun U ↦ e ⁻¹' U) '' 𝒰 k) = univ) :
    ⋃ k, iteratedCoverStar n (e '' S k) (𝒰 k) = univ := eq_univ_iff_forall.mpr fun y ↦ by
  obtain ⟨k, hk⟩ := mem_iUnion.mp (h.symm ▸ mem_univ (e.symm y))
  rw [← preimage_image_eq (S k) e.injective, iteratedCoverStar_preimage_homeomorph] at hk
  exact mem_iUnion.mpr ⟨k, by simpa using hk⟩

private lemma evt_coverStar_image (e : X ≃ₜ Y) (F' : ℕ → Set X) (𝒰 : ℕ → Set (Set Y))
    (h : ∀ x : X, ∀ᶠ k in atTop, x ∈ coverStar (F' k) ((fun U ↦ e ⁻¹' U) '' 𝒰 k)) :
    ∀ y : Y, ∀ᶠ k in atTop, y ∈ coverStar (e '' F' k) (𝒰 k) := fun y ↦
  (h (e.symm y)).mono fun k hk ↦ by
    rw [← preimage_image_eq (F' k) e.injective, coverStar_preimage_homeomorph] at hk
    simpa using hk

private lemma eventually_star_homeomorph (n : ℕ) (e : X ≃ₜ Y)
    (hX : ∀ 𝒰' : ℕ → Set (Set X), (∀ k, Set.IsOpenCover (𝒰' k)) →
      ∃ 𝒱' : ℕ → Set (Set X), (∀ k, 𝒱' k ⊆ 𝒰' k ∧ (𝒱' k).Finite) ∧
        ∀ x : X, ∀ᶠ k in atTop, x ∈ iteratedCoverStar n (⋃₀ (𝒱' k)) (𝒰' k))
    (𝒰 : ℕ → Set (Set Y)) (h𝒰 : ∀ k, Set.IsOpenCover (𝒰 k)) :
    ∃ 𝒱 : ℕ → Set (Set Y), (∀ k, 𝒱 k ⊆ 𝒰 k ∧ (𝒱 k).Finite) ∧
      ∀ y : Y, ∀ᶠ k in atTop, y ∈ iteratedCoverStar n (⋃₀ (𝒱 k)) (𝒰 k) := by
  obtain ⟨𝒱', h𝒱', hevt⟩ := hX _ fun k ↦ (h𝒰 k).preimage e.continuous
  choose 𝒱 h𝒱s h𝒱f h𝒱e using fun k ↦ finite_subset_image_of_preimage e (h𝒱' k).1 (h𝒱' k).2
  exact ⟨𝒱, fun k ↦ ⟨h𝒱s k, h𝒱f k⟩, fun y ↦ (hevt (e.symm y)).mono fun k hk ↦ by
    rw [← h𝒱e k, iteratedCoverStar_preimage_homeomorph] at hk; simpa using hk⟩

private lemma stronglyStarHur_homeomorph (e : X ≃ₜ Y) (hX : IsStronglyStarHurewiczSpace X) :
    IsStronglyStarHurewiczSpace Y := fun 𝒰 h𝒰 ↦
  let ⟨F', hF', hevt⟩ := hX _ fun k ↦ (h𝒰 k).preimage e.continuous
  ⟨fun k ↦ e '' F' k, fun k ↦ (hF' k).image e, evt_coverStar_image e F' 𝒰 hevt⟩

private lemma selStronglyStarHur_homeomorph (e : X ≃ₜ Y) (hX : IsSelStronglyStarHurewicz X) :
    IsSelStronglyStarHurewicz Y := fun 𝒰 h𝒰 _ hD ↦
  let ⟨F', hF', hevt⟩ := hX _ (fun k ↦ (h𝒰 k).preimage e.continuous) _ fun k x ↦
    mem_closure_iff.mpr fun U hUo hxU ↦
      let ⟨_, ⟨z, hzU, rfl⟩, hyD⟩ :=
        (hD k).inter_open_nonempty (e '' U) (e.isOpenMap U hUo) ⟨e x, mem_image_of_mem e hxU⟩
      ⟨z, hzU, hyD⟩
  ⟨fun k ↦ e '' F' k, fun k ↦ ⟨image_subset_iff.mpr (hF' k).1, (hF' k).2.image e⟩,
    evt_coverStar_image e F' 𝒰 hevt⟩

private lemma nStarMenger_homeomorph {n : ℕ} (e : X ≃ₜ Y) (hX : IsNStarMengerSpace n X) :
    IsNStarMengerSpace n Y := fun 𝒰 h𝒰 ↦ by
  obtain ⟨𝒱', h𝒱', huniv⟩ := hX _ fun k ↦ (h𝒰 k).preimage e.continuous
  choose 𝒱 h𝒱s h𝒱f h𝒱e using fun k ↦ finite_subset_image_of_preimage e (h𝒱' k).1 (h𝒱' k).2
  exact ⟨𝒱, fun k ↦ ⟨h𝒱s k, h𝒱f k⟩, by
    simpa only [image_preimage_eq _ e.surjective] using iUnion_star_image_homeomorph e n
      (fun k ↦ e ⁻¹' ⋃₀ (𝒱 k)) 𝒰 (by simp_rw [h𝒱e]; exact huniv)⟩

private lemma nStarRoth_homeomorph {n : ℕ} (e : X ≃ₜ Y) (hX : IsNStarRothbergerSpace n X) :
    IsNStarRothbergerSpace n Y := fun 𝒰 h𝒰 ↦ by
  obtain ⟨U', hU'mem, huniv⟩ := hX _ fun k ↦ (h𝒰 k).preimage e.continuous
  choose U hU𝒰 hUeq using hU'mem; dsimp only at hUeq
  exact ⟨U, hU𝒰, by simpa only [image_preimage_eq _ e.surjective] using
    iUnion_star_image_homeomorph e n (fun k ↦ e ⁻¹' U k) 𝒰 (by simp_rw [hUeq]; exact huniv)⟩

private lemma stronglyNStarMenger_homeomorph {n : ℕ} (e : X ≃ₜ Y)
    (hX : IsStronglyNStarMengerSpace n X) : IsStronglyNStarMengerSpace n Y := fun 𝒰 h𝒰 ↦
  let ⟨F', hF', hu⟩ := hX _ fun k ↦ (h𝒰 k).preimage e.continuous
  ⟨fun k ↦ e '' F' k, fun k ↦ (hF' k).image e, iUnion_star_image_homeomorph e n F' 𝒰 hu⟩

private lemma stronglyNStarRoth_homeomorph {n : ℕ} (e : X ≃ₜ Y)
    (hX : IsStronglyNStarRothbergerSpace n X) : IsStronglyNStarRothbergerSpace n Y := fun 𝒰 h𝒰 ↦
  let ⟨x, hu⟩ := hX _ fun k ↦ (h𝒰 k).preimage e.continuous
  ⟨fun k ↦ e (x k), by
    simpa only [image_singleton] using iUnion_star_image_homeomorph e n (fun k ↦ {x k}) 𝒰 hu⟩

/-- The Hurewicz property is invariant under homeomorphisms. -/
theorem _root_.Homeomorph.isHurewiczSpace_iff (e : X ≃ₜ Y) : IsHurewiczSpace X ↔
    IsHurewiczSpace Y := ⟨eventually_star_homeomorph 0 e, eventually_star_homeomorph 0 e.symm⟩

/-- The star-Hurewicz property is invariant under homeomorphisms. -/
theorem _root_.Homeomorph.isStarHurewiczSpace_iff (e : X ≃ₜ Y) : IsStarHurewiczSpace X ↔
    IsStarHurewiczSpace Y := ⟨eventually_star_homeomorph 1 e, eventually_star_homeomorph 1 e.symm⟩

/-- The strongly star-Hurewicz property is invariant under homeomorphisms. -/
theorem _root_.Homeomorph.isStronglyStarHurewiczSpace_iff (e : X ≃ₜ Y) :
    IsStronglyStarHurewiczSpace X ↔ IsStronglyStarHurewiczSpace Y :=
  ⟨stronglyStarHur_homeomorph e, stronglyStarHur_homeomorph e.symm⟩

/-- The selectively strongly star-Hurewicz property is invariant under homeomorphisms. -/
theorem _root_.Homeomorph.isSelStronglyStarHurewicz_iff (e : X ≃ₜ Y) :
    IsSelStronglyStarHurewicz X ↔ IsSelStronglyStarHurewicz Y :=
  ⟨selStronglyStarHur_homeomorph e, selStronglyStarHur_homeomorph e.symm⟩

/-- The $n$-star-Menger property is invariant under homeomorphisms. -/
theorem _root_.Homeomorph.isNStarMengerSpace_iff {n : ℕ} (e : X ≃ₜ Y) : IsNStarMengerSpace n X ↔
    IsNStarMengerSpace n Y := ⟨nStarMenger_homeomorph e, nStarMenger_homeomorph e.symm⟩

/-- The strongly $n$-star-Menger property is invariant under homeomorphisms. -/
theorem _root_.Homeomorph.isStronglyNStarMengerSpace_iff {n : ℕ} (e : X ≃ₜ Y) :
    IsStronglyNStarMengerSpace n X ↔ IsStronglyNStarMengerSpace n Y :=
  ⟨stronglyNStarMenger_homeomorph e, stronglyNStarMenger_homeomorph e.symm⟩

/-- The $n$-star-Rothberger property is invariant under homeomorphisms. -/
theorem _root_.Homeomorph.isNStarRothbergerSpace_iff {n : ℕ} (e : X ≃ₜ Y) :
    IsNStarRothbergerSpace n X ↔ IsNStarRothbergerSpace n Y :=
  ⟨nStarRoth_homeomorph e, nStarRoth_homeomorph e.symm⟩

/-- The strongly $n$-star-Rothberger property is invariant under homeomorphisms. -/
theorem _root_.Homeomorph.isStronglyNStarRothbergerSpace_iff {n : ℕ} (e : X ≃ₜ Y) :
    IsStronglyNStarRothbergerSpace n X ↔ IsStronglyNStarRothbergerSpace n Y :=
  ⟨stronglyNStarRoth_homeomorph e, stronglyNStarRoth_homeomorph e.symm⟩
end HomeomorphInvariance

end Topology
