module

public import PaperLib.RepresentationTheory.GaloisLattice.KleinFour
public import PaperLib.RepresentationTheory.GaloisLattice.OrderTwo
public import PaperLib.RepresentationTheory.GaloisLattice.Permutation
public import PaperLib.RepresentationTheory.GaloisLattice.PontryaginDuality
public import PaperLib.RepresentationTheory.GaloisLattice.SylowDescent
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.TateCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.TateCohomology.Projective.Basic

/-!
# Flasque and Coflasque Lattices, Endo–Miyata Resolutions, and Voskresenskiĭ Similarity

Flasque, coflasque, cohomologically trivial, and stably permutation integral `G`-lattices
(`Rep ℤ G`), contragredient exchange, Nakayama–Rim projectivity, Mackey closure, Sylow detection,
equivariant splitting, Endo–Miyata resolutions, Schanuel uniqueness, Voskresenskiĭ invariance,
order-two Reiner rigidity, and Lyndon's Klein-four separation.

## Main declarations
* `Rep.IsFlasqueLattice`, `Rep.IsCoflasqueLattice`, `Rep.IsCohomologicallyTrivialLattice`,
  `Rep.IsFlasqueResolution`, `Rep.IsCoflasqueResolution`, `Rep.IsPermutationSimilar`,
  `Rep.IsStablyPermutationLattice`, `Rep.isCohomologicallyTrivialLattice_iff_projective`,
  `Rep.isFlasqueLattice_iff_sylow`, `Rep.isCoflasqueLattice_iff_sylow`.
* `Rep.exists_section_of_isCoflasque_of_isInvertible`,
  `Rep.exists_retraction_of_isInvertible_of_isFlasque`,
  `Rep.IsIntegralLattice.exists_coflasqueResolution`,
  `Rep.IsIntegralLattice.exists_flasqueResolution`, `Rep.schanuel_flasque`,
  `Rep.schanuel_coflasque`, `Rep.isPermutationSimilar_flasqueResolution_of_isPermutationSimilar`,
  `Rep.isInvertibleLattice_iff_isCoflasque_and_exists_flasqueResolution`,
  `Rep.isInvertibleLattice_iff_isFlasque_and_exists_coflasqueResolution`.
* `Rep.isPermutationLattice_tfae_of_card_two`, `Rep.lyndonKleinFourLattice_isCoflasqueLattice`,
  `Rep.not_isFlasqueLattice_lyndonKleinFourLattice`,
  `Rep.exists_flasqueResolution_chevalleyNormQuotient_kleinFour`,
  `Rep.exists_nontrivial_coflasque_not_flasque`, `Rep.exists_nontrivial_flasque_not_coflasque`.
-/

public section
open CategoryTheory Limits
open scoped MonoidAlgebra
namespace Rep

section FlasqueDefs
variable {G : Type} [Group G]
/-- `M : Rep ℤ G` is a **flasque `G`-lattice** if `M` is an integral `G`-lattice and `Ĥ⁻¹(H, M)
= 0` for every finite subgroup `H ≤ G`. -/
def IsFlasqueLattice (M : Rep ℤ G) : Prop :=
  M.IsIntegralLattice ∧
    ∀ (H : Subgroup G) [Fintype H], IsZero (tateCohomology (Rep.res H.subtype M) (-1))

/-- Unfolded definitional equality for `Rep.IsFlasqueLattice`. -/
theorem isFlasqueLattice_def (M : Rep ℤ G) : M.IsFlasqueLattice = (M.IsIntegralLattice ∧
    ∀ (H : Subgroup G) [Fintype H], IsZero (tateCohomology (Rep.res H.subtype M) (-1))) := by
  rw [IsFlasqueLattice]

/-- Characterization of `Rep.IsFlasqueLattice`. -/
@[simp, grind =] theorem isFlasqueLattice_iff (M : Rep ℤ G) : M.IsFlasqueLattice ↔
    M.IsIntegralLattice ∧
      ∀ (H : Subgroup G) [Fintype H], IsZero (tateCohomology (Rep.res H.subtype M) (-1)) := by
  rw [isFlasqueLattice_def]

/-- Every flasque `G`-lattice is an integral `G`-lattice. -/
theorem IsFlasqueLattice.isIntegralLattice {M : Rep ℤ G} (h : M.IsFlasqueLattice) :
    M.IsIntegralLattice := h.1

/-- Degree-`-1` Tate cohomology of a flasque `G`-lattice vanishes on every finite subgroup `H ≤ G`.
-/
theorem IsFlasqueLattice.isZero_tateCohomology_negOne_res {M : Rep ℤ G} (h : M.IsFlasqueLattice)
    (H : Subgroup G) [Fintype H] : IsZero (tateCohomology (Rep.res H.subtype M) (-1)) := h.2 H

/-- `M : Rep ℤ G` is a **coflasque `G`-lattice** if `M` is an integral `G`-lattice and `H¹(H, M)
= 0` for every subgroup `H ≤ G`. -/
def IsCoflasqueLattice (M : Rep ℤ G) : Prop :=
  M.IsIntegralLattice ∧ ∀ (H : Subgroup G), IsZero (groupCohomology (Rep.res H.subtype M) 1)

/-- Unfolded definitional equality for `Rep.IsCoflasqueLattice`. -/
theorem isCoflasqueLattice_def (M : Rep ℤ G) : M.IsCoflasqueLattice = (M.IsIntegralLattice ∧
    ∀ (H : Subgroup G), IsZero (groupCohomology (Rep.res H.subtype M) 1)) := by
  rw [IsCoflasqueLattice]

/-- Characterization of `Rep.IsCoflasqueLattice`. -/
@[simp, grind =] theorem isCoflasqueLattice_iff (M : Rep ℤ G) : M.IsCoflasqueLattice ↔
    M.IsIntegralLattice ∧ ∀ (H : Subgroup G), IsZero (groupCohomology (Rep.res H.subtype M) 1) := by
  rw [isCoflasqueLattice_def]

/-- Every coflasque `G`-lattice is an integral `G`-lattice. -/
theorem IsCoflasqueLattice.isIntegralLattice {M : Rep ℤ G} (h : M.IsCoflasqueLattice) :
    M.IsIntegralLattice := h.1

/-- Degree-`1` group cohomology of a coflasque `G`-lattice vanishes on every subgroup `H ≤ G`. -/
theorem IsCoflasqueLattice.isZero_groupCohomology_one_res {M : Rep ℤ G} (h : M.IsCoflasqueLattice)
    (H : Subgroup G) : IsZero (groupCohomology (Rep.res H.subtype M) 1) := h.2 H

/-- Over a finite group `G`, `M` is coflasque iff `M` is an integral `G`-lattice and `Ĥ¹(H, M) =
0` for every subgroup `H ≤ G`. -/
theorem isCoflasqueLattice_iff_tateCohomology [Finite G] (M : Rep ℤ G) :
    M.IsCoflasqueLattice ↔ M.IsIntegralLattice ∧
      ∀ (H : Subgroup G) [Fintype H], IsZero (tateCohomology (Rep.res H.subtype M) 1) := by
  rw [isCoflasqueLattice_iff]
  refine and_congr_right fun _ ↦ ⟨fun h H _ ↦
    ((_root_.TateCohomology.isoGroupCohomology 1).app _).isZero_iff.mpr (h H), fun h H ↦ ?_⟩
  let _ : Fintype H := Fintype.ofFinite H
  exact ((_root_.TateCohomology.isoGroupCohomology 1).app _).isZero_iff.mp (h H)

/-- `M : Rep ℤ G` is a **cohomologically trivial `G`-lattice** if `M` is an integral `G`-lattice
and `Ĥⁿ(H, M) = 0` for every finite subgroup `H ≤ G` and every `n : ℤ`. -/
def IsCohomologicallyTrivialLattice (M : Rep ℤ G) : Prop :=
  M.IsIntegralLattice ∧
    ∀ (H : Subgroup G) [Fintype H] (n : ℤ), IsZero (tateCohomology (Rep.res H.subtype M) n)

/-- Unfolded definitional equality for `Rep.IsCohomologicallyTrivialLattice`. -/
theorem isCohomologicallyTrivialLattice_def (M : Rep ℤ G) :
    M.IsCohomologicallyTrivialLattice = (M.IsIntegralLattice ∧
      ∀ (H : Subgroup G) [Fintype H] (n : ℤ), IsZero (tateCohomology (Rep.res H.subtype M) n)) := by
  rw [IsCohomologicallyTrivialLattice]

/-- Characterization of `Rep.IsCohomologicallyTrivialLattice`. -/
@[simp, grind =] theorem isCohomologicallyTrivialLattice_iff (M : Rep ℤ G) :
    M.IsCohomologicallyTrivialLattice ↔ M.IsIntegralLattice ∧
      ∀ (H : Subgroup G) [Fintype H] (n : ℤ), IsZero (tateCohomology (Rep.res H.subtype M) n) := by
  rw [isCohomologicallyTrivialLattice_def]

/-- Every cohomologically trivial `G`-lattice is an integral `G`-lattice. -/
theorem IsCohomologicallyTrivialLattice.isIntegralLattice {M : Rep ℤ G}
    (h : M.IsCohomologicallyTrivialLattice) : M.IsIntegralLattice := h.1

/-- Tate cohomology of a cohomologically trivial `G`-lattice vanishes in all degrees on every
finite subgroup `H ≤ G`. -/
theorem IsCohomologicallyTrivialLattice.isZero_tateCohomology_res {M : Rep ℤ G}
    (h : M.IsCohomologicallyTrivialLattice) (H : Subgroup G) [Fintype H] (n : ℤ) :
    IsZero (tateCohomology (Rep.res H.subtype M) n) := h.2 H n

/-- A short complex `S` in `Rep ℤ G` is a **flasque resolution** of `M` if `S` is short exact
with `S.X₁ = M`, `S.X₂` a permutation `G`-lattice, and `S.X₃` a flasque `G`-lattice. -/
def IsFlasqueResolution (M : Rep ℤ G) (S : ShortComplex (Rep ℤ G)) : Prop :=
  S.ShortExact ∧ S.X₁ = M ∧ S.X₂.IsPermutationLattice ∧ S.X₃.IsFlasqueLattice

/-- Unfolded definitional equality for `Rep.IsFlasqueResolution`. -/
theorem isFlasqueResolution_def (M : Rep ℤ G) (S : ShortComplex (Rep ℤ G)) :
    IsFlasqueResolution M S =
      (S.ShortExact ∧ S.X₁ = M ∧ S.X₂.IsPermutationLattice ∧ S.X₃.IsFlasqueLattice) := by
  rw [IsFlasqueResolution]

/-- Characterization of `Rep.IsFlasqueResolution`. -/
@[simp, grind =] theorem isFlasqueResolution_iff (M : Rep ℤ G) (S : ShortComplex (Rep ℤ G)) :
    IsFlasqueResolution M S ↔
      S.ShortExact ∧ S.X₁ = M ∧ S.X₂.IsPermutationLattice ∧ S.X₃.IsFlasqueLattice := by
  rw [isFlasqueResolution_def]

/-- A short complex `S` in `Rep ℤ G` is a **coflasque resolution** of `M` if `S` is short exact
with `S.X₃ = M`, `S.X₂` a permutation `G`-lattice, and `S.X₁` a coflasque `G`-lattice. -/
def IsCoflasqueResolution (M : Rep ℤ G) (S : ShortComplex (Rep ℤ G)) : Prop :=
  S.ShortExact ∧ S.X₃ = M ∧ S.X₂.IsPermutationLattice ∧ S.X₁.IsCoflasqueLattice

/-- Unfolded definitional equality for `Rep.IsCoflasqueResolution`. -/
theorem isCoflasqueResolution_def (M : Rep ℤ G) (S : ShortComplex (Rep ℤ G)) :
    IsCoflasqueResolution M S =
      (S.ShortExact ∧ S.X₃ = M ∧ S.X₂.IsPermutationLattice ∧ S.X₁.IsCoflasqueLattice) := by
  rw [IsCoflasqueResolution]

/-- Characterization of `Rep.IsCoflasqueResolution`. -/
@[simp, grind =] theorem isCoflasqueResolution_iff (M : Rep ℤ G) (S : ShortComplex (Rep ℤ G)) :
    IsCoflasqueResolution M S ↔
      S.ShortExact ∧ S.X₃ = M ∧ S.X₂.IsPermutationLattice ∧ S.X₁.IsCoflasqueLattice := by
  rw [isCoflasqueResolution_def]
end FlasqueDefs

section SimilarityDefs
universe v w
variable {G : Type v} [Group G]
/-- Two integral representations `M₁, M₂ : Rep.{w} ℤ G` are **permutation-similar** (`M₁ ∼_G M₂`)
if `(M₁ ⊞ P₁) ≅ (M₂ ⊞ P₂)` for some permutation `G`-lattices `P₁, P₂`. -/
def IsPermutationSimilar (M₁ M₂ : Rep.{w} ℤ G) : Prop :=
  ∃ P₁ P₂ : Rep.{w} ℤ G, P₁.IsPermutationLattice ∧ P₂.IsPermutationLattice ∧
    Nonempty ((M₁ ⊞ P₁) ≅ (M₂ ⊞ P₂))

/-- Unfolded definitional equality for `Rep.IsPermutationSimilar`. -/
theorem isPermutationSimilar_def (M₁ M₂ : Rep.{w} ℤ G) :
    IsPermutationSimilar M₁ M₂ = (∃ P₁ P₂ : Rep.{w} ℤ G,
      P₁.IsPermutationLattice ∧ P₂.IsPermutationLattice ∧ Nonempty ((M₁ ⊞ P₁) ≅ (M₂ ⊞ P₂))) := by
  rw [IsPermutationSimilar]

/-- Characterization of `Rep.IsPermutationSimilar`. -/
@[simp, grind =] theorem isPermutationSimilar_iff (M₁ M₂ : Rep.{w} ℤ G) :
    IsPermutationSimilar M₁ M₂ ↔ ∃ P₁ P₂ : Rep.{w} ℤ G,
      P₁.IsPermutationLattice ∧ P₂.IsPermutationLattice ∧ Nonempty ((M₁ ⊞ P₁) ≅ (M₂ ⊞ P₂)) := by
  rw [isPermutationSimilar_def]

/-- Permutation similarity expressed via concrete binary products `Rep.prodObj`. -/
theorem isPermutationSimilar_iff_prodObj (M₁ M₂ : Rep.{w} ℤ G) :
    IsPermutationSimilar M₁ M₂ ↔ ∃ P₁ P₂ : Rep.{w} ℤ G,
      P₁.IsPermutationLattice ∧ P₂.IsPermutationLattice ∧
        Nonempty (M₁.prodObj P₁ ≅ M₂.prodObj P₂) := by
  rw [isPermutationSimilar_iff]
  refine exists_congr fun P₁ ↦ exists_congr fun P₂ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  let e₁ := Limits.biprod.uniqueUpToIso M₁ P₁ (Rep.binaryBiconeIsBilimit M₁ P₁)
  let e₂ := Limits.biprod.uniqueUpToIso M₂ P₂ (Rep.binaryBiconeIsBilimit M₂ P₂)
  exact ⟨fun ⟨e⟩ ↦ ⟨e₁ ≪≫ e ≪≫ e₂.symm⟩, fun ⟨e⟩ ↦ ⟨e₁.symm ≪≫ e ≪≫ e₂⟩⟩

/-- `M : Rep.{w} ℤ G` is a **stably permutation `G`-lattice** if `M` is an integral `G`-lattice
and `(M ⊞ P₁) ≅ P₂` for some permutation `G`-lattices `P₁, P₂`. -/
def IsStablyPermutationLattice (M : Rep.{w} ℤ G) : Prop :=
  M.IsIntegralLattice ∧ ∃ P₁ P₂ : Rep.{w} ℤ G,
    P₁.IsPermutationLattice ∧ P₂.IsPermutationLattice ∧ Nonempty ((M ⊞ P₁) ≅ P₂)

/-- Unfolded definitional equality for `Rep.IsStablyPermutationLattice`. -/
theorem isStablyPermutationLattice_def (M : Rep.{w} ℤ G) :
    M.IsStablyPermutationLattice = (M.IsIntegralLattice ∧ ∃ P₁ P₂ : Rep.{w} ℤ G,
      P₁.IsPermutationLattice ∧ P₂.IsPermutationLattice ∧ Nonempty ((M ⊞ P₁) ≅ P₂)) := by
  rw [IsStablyPermutationLattice]

/-- Characterization of `Rep.IsStablyPermutationLattice`. -/
@[simp, grind =] theorem isStablyPermutationLattice_iff (M : Rep.{w} ℤ G) :
    M.IsStablyPermutationLattice ↔ M.IsIntegralLattice ∧ ∃ P₁ P₂ : Rep.{w} ℤ G,
      P₁.IsPermutationLattice ∧ P₂.IsPermutationLattice ∧ Nonempty ((M ⊞ P₁) ≅ P₂) := by
  rw [isStablyPermutationLattice_def]

/-- Every stably permutation `G`-lattice is an integral `G`-lattice. -/
theorem IsStablyPermutationLattice.isIntegralLattice {M : Rep.{w} ℤ G}
    (h : M.IsStablyPermutationLattice) : M.IsIntegralLattice := h.1

private noncomputable def biprodTrivialPUnitRightIso (M : Rep.{w} ℤ G) :
    (M ⊞ Rep.trivial ℤ G PUnit.{w + 1}) ≅ M := by
  have hz : IsZero (Rep.trivial ℤ G PUnit.{w + 1}) := (Rep.isZero_iff _).2 inferInstance
  exact ⟨biprod.fst, biprod.inl,
    by apply biprod.hom_ext'; (· simp); (· exact hz.eq_of_src _ _), biprod.inl_fst⟩

/-- Whenever `(M ⊞ P₁) ≅ P₂` with `P₂` a permutation `G`-lattice, `M` is an invertible
`G`-lattice. -/
theorem isInvertibleLattice_of_biprod_iso_isPermutationLattice {M P₁ P₂ : Rep.{w} ℤ G}
    (hP₂ : P₂.IsPermutationLattice) (e : (M ⊞ P₁) ≅ P₂) : M.IsInvertibleLattice :=
  hP₂.isInvertibleLattice.of_retract (biprod.inl ≫ e.hom) (e.inv ≫ biprod.fst) <| by
    rw [Category.assoc, ← Category.assoc e.hom e.inv, e.hom_inv_id, Category.id_comp,
      biprod.inl_fst]

/-- Every stably permutation `G`-lattice is an invertible `G`-lattice. -/
theorem IsStablyPermutationLattice.isInvertibleLattice {M : Rep.{w} ℤ G}
    (h : M.IsStablyPermutationLattice) : M.IsInvertibleLattice :=
  let ⟨_, _, _, _, hP₂, ⟨e⟩⟩ := h; isInvertibleLattice_of_biprod_iso_isPermutationLattice hP₂ e

/-- `M` is stably permutation iff `M` is permutation-similar to the zero lattice `Rep.trivial ℤ G
PUnit` (`M.IsIntegralLattice` holds automatically from the retract). -/
theorem isStablyPermutationLattice_iff_isPermutationSimilar_zero (M : Rep.{w} ℤ G) :
    M.IsStablyPermutationLattice ↔ IsPermutationSimilar M (Rep.trivial ℤ G PUnit.{w + 1}) := by
  rw [isStablyPermutationLattice_iff, isPermutationSimilar_iff]
  refine ⟨fun ⟨_, P₁, P₂, hP₁, hP₂, ⟨e⟩⟩ ↦ ⟨P₁, P₂, hP₁, hP₂,
    ⟨e ≪≫ (biprodTrivialPUnitRightIso P₂).symm ≪≫
      biprod.braiding P₂ (Rep.trivial ℤ G PUnit.{w + 1})⟩⟩, fun ⟨P₁, P₂, hP₁, hP₂, ⟨e⟩⟩ ↦ ?_⟩
  let e' := e ≪≫ biprod.braiding (Rep.trivial ℤ G PUnit.{w + 1}) P₂ ≪≫ biprodTrivialPUnitRightIso P₂
  exact ⟨(isInvertibleLattice_of_biprod_iso_isPermutationLattice hP₂ e').isIntegralLattice,
    P₁, P₂, hP₁, hP₂, ⟨e'⟩⟩

/-- Permutation similarity is reflexive on every representation `M : Rep.{w} ℤ G`. -/
theorem IsPermutationSimilar.refl (M : Rep.{w} ℤ G) : IsPermutationSimilar M M :=
  ⟨Rep.trivial ℤ G PUnit.{w + 1}, Rep.trivial ℤ G PUnit.{w + 1},
    isPermutationLattice_trivial_punit, isPermutationLattice_trivial_punit, ⟨Iso.refl _⟩⟩

/-- Permutation similarity is symmetric. -/
theorem IsPermutationSimilar.symm {M₁ M₂ : Rep.{w} ℤ G} (h : IsPermutationSimilar M₁ M₂) :
    IsPermutationSimilar M₂ M₁ :=
  let ⟨P₁, P₂, hP₁, hP₂, ⟨e⟩⟩ := h; ⟨P₂, P₁, hP₂, hP₁, ⟨e.symm⟩⟩

/-- Permutation similarity is transitive. -/
theorem IsPermutationSimilar.trans {M₁ M₂ M₃ : Rep.{w} ℤ G}
    (h₁₂ : IsPermutationSimilar M₁ M₂) (h₂₃ : IsPermutationSimilar M₂ M₃) :
    IsPermutationSimilar M₁ M₃ := by
  rcases h₁₂ with ⟨P₁, P₂, hP₁, hP₂, ⟨e₁₂⟩⟩; rcases h₂₃ with ⟨Q₂, Q₃, hQ₂, hQ₃, ⟨e₂₃⟩⟩
  refine ⟨P₁ ⊞ Q₂, Q₃ ⊞ P₂, hP₁.biprod hQ₂, hQ₃.biprod hP₂, ⟨?_⟩⟩
  exact (biprod.associator M₁ P₁ Q₂).symm ≪≫ biprod.mapIso e₁₂ (Iso.refl Q₂) ≪≫
    biprod.associator M₂ P₂ Q₂ ≪≫ biprod.mapIso (Iso.refl M₂) (biprod.braiding P₂ Q₂) ≪≫
    (biprod.associator M₂ Q₂ P₂).symm ≪≫ biprod.mapIso e₂₃ (Iso.refl P₂) ≪≫
    biprod.associator M₃ Q₃ P₂

/-- `Rep.IsPermutationSimilar` is an equivalence relation on `Rep.{w} ℤ G`. -/
theorem equivalence_isPermutationSimilar :
    Equivalence (IsPermutationSimilar : Rep.{w} ℤ G → Rep.{w} ℤ G → Prop) :=
  ⟨IsPermutationSimilar.refl, IsPermutationSimilar.symm, IsPermutationSimilar.trans⟩

/-- Equivariantly isomorphic representations are permutation-similar. -/
theorem IsPermutationSimilar.of_iso {M₁ M₂ : Rep.{w} ℤ G} (e : M₁ ≅ M₂) :
    IsPermutationSimilar M₁ M₂ :=
  ⟨Rep.trivial ℤ G PUnit.{w + 1}, Rep.trivial ℤ G PUnit.{w + 1},
    isPermutationLattice_trivial_punit, isPermutationLattice_trivial_punit,
    ⟨biprod.mapIso e (Iso.refl _)⟩⟩

/-- Permutation similarity is compatible with binary biproducts `⊞`. -/
theorem IsPermutationSimilar.biprod {M₁ M₂ N₁ N₂ : Rep.{w} ℤ G}
    (hM : IsPermutationSimilar M₁ M₂) (hN : IsPermutationSimilar N₁ N₂) :
    IsPermutationSimilar (M₁ ⊞ N₁) (M₂ ⊞ N₂) := by
  rcases hM with ⟨P₁, P₂, hP₁, hP₂, ⟨eM⟩⟩; rcases hN with ⟨Q₁, Q₂, hQ₁, hQ₂, ⟨eN⟩⟩
  have shuffle (A B C D : Rep.{w} ℤ G) : ((A ⊞ B) ⊞ (C ⊞ D)) ≅ ((A ⊞ C) ⊞ (B ⊞ D)) :=
    biprod.associator A B (C ⊞ D) ≪≫ biprod.mapIso (Iso.refl A) ((biprod.associator B C D).symm ≪≫
      biprod.mapIso (biprod.braiding B C) (Iso.refl D) ≪≫ biprod.associator C B D) ≪≫
      (biprod.associator A C (B ⊞ D)).symm
  exact ⟨P₁ ⊞ Q₁, P₂ ⊞ Q₂, hP₁.biprod hQ₁, hP₂.biprod hQ₂,
    ⟨shuffle M₁ N₁ P₁ Q₁ ≪≫ biprod.mapIso eM eN ≪≫ (shuffle M₂ N₂ P₂ Q₂).symm⟩⟩

private noncomputable def dualBiprodIso {R : Type*} [CommRing R] (A B : Rep.{w} R G) :
    (A ⊞ B).dual ≅ A.dual ⊞ B.dual where
  hom := biprod.lift (Rep.dualMap biprod.inl) (Rep.dualMap biprod.inr)
  inv := biprod.desc (Rep.dualMap biprod.fst) (Rep.dualMap biprod.snd)
  hom_inv_id := by
    rw [biprod.lift_desc, ← Rep.dualMap_comp, ← Rep.dualMap_comp]
    let f₁ : A ⊞ B ⟶ A ⊞ B := biprod.fst ≫ biprod.inl
    let f₂ : A ⊞ B ⟶ A ⊞ B := biprod.snd ≫ biprod.inr
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun φ ↦
      LinearMap.ext fun v ↦ ?_
    have hv : f₁.hom v + f₂.hom v = v := ConcreteCategory.congr_hom biprod.total v
    change (Rep.dualMap f₁).hom φ v + (Rep.dualMap f₂).hom φ v = φ v
    rw [Rep.dualMap_hom_apply, Rep.dualMap_hom_apply, ← map_add, hv]
  inv_hom_id := by apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [← Rep.dualMap_comp]

/-- Permutation similarity is compatible with contragredient duality `Rep.dual`. -/
theorem IsPermutationSimilar.dual {M₁ M₂ : Rep.{w} ℤ G} (h : IsPermutationSimilar M₁ M₂) :
    IsPermutationSimilar M₁.dual M₂.dual :=
  let ⟨P₁, P₂, hP₁, hP₂, ⟨e⟩⟩ := h
  ⟨P₁.dual, P₂.dual, hP₁.dual, hP₂.dual,
    ⟨(dualBiprodIso M₁ P₁).symm ≪≫ (dualCongrIso e).symm ≪≫ dualBiprodIso M₂ P₂⟩⟩
end SimilarityDefs

section DualityHierarchyAndSylow
variable {G : Type} [Group G]
namespace IsIntegralLattice
/-- **Contragredient exchange (flasque to coflasque)**: over a finite group `G`, for an integral
`G`-lattice `M`, `M.dual` is coflasque if and only if `M` is flasque. -/
theorem isCoflasqueLattice_dual_iff [Finite G] {M : Rep ℤ G}
    (hM : M.IsIntegralLattice) : M.dual.IsCoflasqueLattice ↔ M.IsFlasqueLattice := by
  have := hM.moduleProjective; rw [isCoflasqueLattice_iff, isFlasqueLattice_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨hM, fun H _ ↦
      (_root_.TauCeti.TateCohomology.isZero_groupCohomology_one_res_dual_iff H M).mp (h H)⟩,
    fun ⟨_, h⟩ ↦ ⟨hM.dual, fun H ↦ ?_⟩⟩
  let _ : Fintype H := Fintype.ofFinite H
  exact (_root_.TauCeti.TateCohomology.isZero_groupCohomology_one_res_dual_iff H M).mpr (h H)

/-- **Contragredient exchange (coflasque to flasque)**: over a finite group `G`, for an integral
`G`-lattice `M`, `M.dual` is flasque if and only if `M` is coflasque. -/
theorem isFlasqueLattice_dual_iff [Finite G] {M : Rep ℤ G}
    (hM : M.IsIntegralLattice) : M.dual.IsFlasqueLattice ↔ M.IsCoflasqueLattice := by
  have := hM.moduleProjective; have := hM.moduleFinite
  rw [isFlasqueLattice_iff, isCoflasqueLattice_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨hM, fun H ↦ ?_⟩, fun ⟨_, h⟩ ↦ ⟨hM.dual, fun H _ ↦
    (_root_.TauCeti.TateCohomology.isZero_tateCohomology_negOne_res_dual_iff H M).mpr (h H)⟩⟩
  let _ : Fintype H := Fintype.ofFinite H
  exact (_root_.TauCeti.TateCohomology.isZero_tateCohomology_negOne_res_dual_iff H M).mp (h H)
end IsIntegralLattice
/-- The contragredient dual of a flasque `G`-lattice over a finite group is coflasque. -/
theorem IsFlasqueLattice.dual [Finite G] {M : Rep ℤ G} (hM : M.IsFlasqueLattice) :
    M.dual.IsCoflasqueLattice := hM.isIntegralLattice.isCoflasqueLattice_dual_iff.mpr hM

/-- The contragredient dual of a coflasque `G`-lattice over a finite group is flasque. -/
theorem IsCoflasqueLattice.dual [Finite G] {M : Rep ℤ G} (hM : M.IsCoflasqueLattice) :
    M.dual.IsFlasqueLattice := hM.isIntegralLattice.isFlasqueLattice_dual_iff.mpr hM
namespace IsInvertibleLattice
/-- Every invertible `G`-lattice is a flasque `G`-lattice. -/
theorem isFlasqueLattice {M : Rep ℤ G} (hM : M.IsInvertibleLattice) :
    M.IsFlasqueLattice := ⟨hM.isIntegralLattice, fun H _ ↦ hM.isZero_tateCohomology_negOne_res H⟩

/-- Every invertible `G`-lattice over a finite group is a coflasque `G`-lattice. -/
theorem isCoflasqueLattice [Finite G] {M : Rep ℤ G}
    (hM : M.IsInvertibleLattice) : M.IsCoflasqueLattice :=
  ⟨hM.isIntegralLattice, fun H ↦ hM.isZero_groupCohomology_one_res H⟩
end IsInvertibleLattice
namespace IsPermutationLattice
/-- Every permutation `G`-lattice is a flasque `G`-lattice. -/
theorem isFlasqueLattice {M : Rep ℤ G} (hM : M.IsPermutationLattice) :
    M.IsFlasqueLattice := hM.isInvertibleLattice.isFlasqueLattice

/-- Every permutation `G`-lattice over a finite group is a coflasque `G`-lattice. -/
theorem isCoflasqueLattice [Finite G] {M : Rep ℤ G}
    (hM : M.IsPermutationLattice) : M.IsCoflasqueLattice :=
  hM.isInvertibleLattice.isCoflasqueLattice
end IsPermutationLattice
private lemma int_prime_isUnit_or_isMaximal (p : ℕ) (hp : p.Prime) :
    IsUnit (p : ℤ) ∨ (Ideal.span {(p : ℤ)}).IsMaximal :=
  Or.inr <| PrincipalIdealRing.isMaximal_of_irreducible
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).irreducible

/-- **Nakayama–Rim theorem for integral `G`-lattices**: over a finite group `G`, `M` is a
cohomologically trivial `G`-lattice iff `M` is an integral `G`-lattice and `M.ρ.asModule` is
projective over `MonoidAlgebra ℤ G`. -/
theorem isCohomologicallyTrivialLattice_iff_projective [Finite G] (M : Rep ℤ G) :
    M.IsCohomologicallyTrivialLattice ↔
      M.IsIntegralLattice ∧ Module.Projective (MonoidAlgebra ℤ G) M.ρ.asModule := by
  rw [isCohomologicallyTrivialLattice_iff]
  refine and_congr_right fun hM ↦ ⟨fun h ↦ ?_, fun h H _ n ↦ Rep.isZero_res_of_projective M H n⟩
  have hproj : Module.Projective ℤ M := hM.moduleProjective
  have hm : M.hV2 = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  have : @Module.Projective ℤ _ M.V _ M.hV2 := hm ▸ hproj
  exact Rep.projective_of_isZero_res int_prime_isUnit_or_isMaximal M h

/-- Every cohomologically trivial integral `G`-lattice over a finite group is invertible. -/
theorem IsCohomologicallyTrivialLattice.isInvertibleLattice [Finite G] {M : Rep ℤ G}
    (hM : M.IsCohomologicallyTrivialLattice) : M.IsInvertibleLattice := by
  obtain ⟨hInt, hProj⟩ := (isCohomologicallyTrivialLattice_iff_projective M).mp hM
  have : Projective M := by
    rwa [← Rep.equivalenceModuleMonoidAlgebra.map_projective_iff, ← IsProjective.iff_projective]
  have : Module.Finite ℤ M := hInt.moduleFinite
  obtain ⟨X, _, _, _, _, _, _, π, _, hS, _⟩ :=
    _root_.TauCeti.groupCohomology.exists_coflasque_cover M
  have : Epi π := hS.epi_g
  exact (Rep.isPermutationLattice_ofMulAction X).isInvertibleLattice.of_retract
    (Projective.factorThru (𝟙 M) π) π (Projective.factorThru_comp (𝟙 M) π)

/-- Every cohomologically trivial integral `G`-lattice is flasque. -/
theorem IsCohomologicallyTrivialLattice.isFlasqueLattice {M : Rep ℤ G}
    (hM : M.IsCohomologicallyTrivialLattice) : M.IsFlasqueLattice :=
  ⟨hM.isIntegralLattice, fun H _ ↦ hM.isZero_tateCohomology_res H (-1)⟩

/-- Every cohomologically trivial integral `G`-lattice over a finite group is coflasque. -/
theorem IsCohomologicallyTrivialLattice.isCoflasqueLattice [Finite G] {M : Rep ℤ G}
    (hM : M.IsCohomologicallyTrivialLattice) : M.IsCoflasqueLattice :=
  (isCoflasqueLattice_iff_tateCohomology M).mpr
    ⟨hM.isIntegralLattice, fun H _ ↦ hM.isZero_tateCohomology_res H 1⟩

private theorem isZero_of_retract_map {C D : Type*} [Category C] [Category D] [HasZeroMorphisms D]
    (F : C ⥤ D) {X Y : C} (hY : IsZero (F.obj Y)) (i : X ⟶ Y) (r : Y ⟶ X) (hir : i ≫ r = 𝟙 X) :
    IsZero (F.obj X) := by
  rw [IsZero.iff_id_eq_zero, ← F.map_id, ← hir, F.map_comp, hY.eq_zero_of_tgt (F.map i), zero_comp]

/-- Flasque lattices are closed under retracts (integral direct summands). -/
theorem IsFlasqueLattice.of_retract {M N : Rep ℤ G} (hN : N.IsFlasqueLattice)
    (i : M ⟶ N) (r : N ⟶ M) (hir : i ≫ r = 𝟙 M) : M.IsFlasqueLattice :=
  ⟨hN.isIntegralLattice.of_retract i r hir, fun H _ ↦
    isZero_of_retract_map (Rep.resFunctor H.subtype ⋙ tateCohomologyFunctor (-1))
      (hN.isZero_tateCohomology_negOne_res H) i r hir⟩

/-- Flasque lattices are invariant under `G`-equivariant isomorphism. -/
theorem IsFlasqueLattice.of_iso {M N : Rep ℤ G} (hM : M.IsFlasqueLattice) (e : M ≅ N) :
    N.IsFlasqueLattice := hM.of_retract e.inv e.hom e.inv_hom_id

/-- Isomorphic representations are simultaneously flasque `G`-lattices. -/
theorem isFlasqueLattice_congr {M N : Rep ℤ G} (e : M ≅ N) :
    M.IsFlasqueLattice ↔ N.IsFlasqueLattice := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Coflasque lattices are closed under retracts (integral direct summands). -/
theorem IsCoflasqueLattice.of_retract {M N : Rep ℤ G} (hN : N.IsCoflasqueLattice)
    (i : M ⟶ N) (r : N ⟶ M) (hir : i ≫ r = 𝟙 M) : M.IsCoflasqueLattice :=
  ⟨hN.isIntegralLattice.of_retract i r hir, fun H ↦
    isZero_of_retract_map (Rep.resFunctor H.subtype ⋙ _root_.groupCohomology.functor ℤ H 1)
      (hN.isZero_groupCohomology_one_res H) i r hir⟩

/-- Coflasque lattices are invariant under `G`-equivariant isomorphism. -/
theorem IsCoflasqueLattice.of_iso {M N : Rep ℤ G} (hM : M.IsCoflasqueLattice) (e : M ≅ N) :
    N.IsCoflasqueLattice := hM.of_retract e.inv e.hom e.inv_hom_id

/-- Isomorphic representations are simultaneously coflasque `G`-lattices. -/
theorem isCoflasqueLattice_congr {M N : Rep ℤ G} (e : M ≅ N) :
    M.IsCoflasqueLattice ↔ N.IsCoflasqueLattice := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

private theorem isZero_map_biprod {C D : Type*} [Category C] [Preadditive C]
    [HasBinaryBiproducts C] [Category D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {X Y : C} (hX : IsZero (F.obj X)) (hY : IsZero (F.obj Y)) : IsZero (F.obj (X ⊞ Y)) := by
  have h1 := hX.eq_zero_of_tgt (F.map (biprod.fst : X ⊞ Y ⟶ X))
  have h2 := hY.eq_zero_of_tgt (F.map (biprod.snd : X ⊞ Y ⟶ Y))
  rw [IsZero.iff_id_eq_zero, ← F.map_id, ← biprod.total, F.map_add, F.map_comp, F.map_comp,
    h1, h2, zero_comp, zero_comp, add_zero]

/-- Flasque lattices are closed under binary biproducts `⊞`. -/
theorem IsFlasqueLattice.biprod {M₁ M₂ : Rep ℤ G} (h₁ : M₁.IsFlasqueLattice)
    (h₂ : M₂.IsFlasqueLattice) : (M₁ ⊞ M₂).IsFlasqueLattice :=
  ⟨h₁.isIntegralLattice.biprod h₂.isIntegralLattice, fun H _ ↦
    isZero_map_biprod (Rep.resFunctor H.subtype ⋙ tateCohomologyFunctor (-1))
      (h₁.isZero_tateCohomology_negOne_res H) (h₂.isZero_tateCohomology_negOne_res H)⟩

/-- Flasque lattices are closed under concrete binary products `Rep.prodObj`. -/
theorem IsFlasqueLattice.prod {M₁ M₂ : Rep ℤ G} (h₁ : M₁.IsFlasqueLattice)
    (h₂ : M₂.IsFlasqueLattice) : (M₁.prodObj M₂).IsFlasqueLattice :=
  (h₁.biprod h₂).of_iso (Limits.biprod.uniqueUpToIso M₁ M₂ (Rep.binaryBiconeIsBilimit M₁ M₂)).symm

/-- Coflasque lattices are closed under binary biproducts `⊞`. -/
theorem IsCoflasqueLattice.biprod {M₁ M₂ : Rep ℤ G} (h₁ : M₁.IsCoflasqueLattice)
    (h₂ : M₂.IsCoflasqueLattice) : (M₁ ⊞ M₂).IsCoflasqueLattice :=
  ⟨h₁.isIntegralLattice.biprod h₂.isIntegralLattice, fun H ↦
    isZero_map_biprod (Rep.resFunctor H.subtype ⋙ _root_.groupCohomology.functor ℤ H 1)
      (h₁.isZero_groupCohomology_one_res H) (h₂.isZero_groupCohomology_one_res H)⟩

/-- Coflasque lattices are closed under concrete binary products `Rep.prodObj`. -/
theorem IsCoflasqueLattice.prod {M₁ M₂ : Rep ℤ G} (h₁ : M₁.IsCoflasqueLattice)
    (h₂ : M₂.IsCoflasqueLattice) : (M₁.prodObj M₂).IsCoflasqueLattice :=
  (h₁.biprod h₂).of_iso (Limits.biprod.uniqueUpToIso M₁ M₂ (Rep.binaryBiconeIsBilimit M₁ M₂)).symm

/-- Restriction to any subgroup `H ≤ G` preserves flasque lattices. -/
theorem IsFlasqueLattice.res (H : Subgroup G) {M : Rep ℤ G} (hM : M.IsFlasqueLattice) :
    (Rep.res H.subtype M).IsFlasqueLattice := by
  refine ⟨hM.isIntegralLattice.res H.subtype, fun Q _ ↦ ?_⟩
  let Q' : Subgroup G := Q.map H.subtype
  let eGrp : Q ≃* Q' := Q.equivMapOfInjective H.subtype Subtype.val_injective
  let _ : Fintype Q' := Fintype.ofEquiv Q eGrp.toEquiv
  let hφ : (Rep.res Q.subtype (Rep.res H.subtype M)).ρ.IsIntertwiningMap
      ((Rep.res Q'.subtype M).ρ.comp (eGrp : Q →* Q')) (LinearEquiv.refl ℤ M.V) :=
    ⟨fun _ _ ↦ rfl⟩
  exact (_root_.TauCeti.TateCohomology.mapIso (M := Rep.res Q.subtype (Rep.res H.subtype M))
    (N := Rep.res Q'.subtype M) (e := eGrp) (e' := LinearEquiv.refl ℤ M.V) hφ (-1)).isZero_iff.mpr
    (hM.isZero_tateCohomology_negOne_res Q')

/-- Restriction to any subgroup `H ≤ G` preserves coflasque lattices. -/
theorem IsCoflasqueLattice.res (H : Subgroup G) {M : Rep ℤ G} (hM : M.IsCoflasqueLattice) :
    (Rep.res H.subtype M).IsCoflasqueLattice := by
  refine ⟨hM.isIntegralLattice.res H.subtype, fun Q ↦ ?_⟩
  let Q' : Subgroup G := Q.map H.subtype
  let eGrp : Q ≃* Q' := Q.equivMapOfInjective H.subtype Subtype.val_injective
  let iso : groupCohomology (Rep.res Q'.subtype M) 1 ≅
      groupCohomology (Rep.res Q.subtype (Rep.res H.subtype M)) 1 :=
    groupCohomology.mapIso eGrp.symm (LinearEquiv.refl ℤ M.V) (fun x ↦ LinearMap.ext fun v ↦ by
      change M.ρ (Q'.subtype x) v = M.ρ (H.subtype (Q.subtype (eGrp.symm x))) v
      have hx : (H.subtype (Q.subtype (eGrp.symm x)) : G) = Q'.subtype x := by
        change ((eGrp (eGrp.symm x) : Q') : G) = Q'.subtype x; rw [eGrp.apply_symm_apply]; rfl
      rw [hx]) 1
  exact iso.isZero_iff.mp (hM.isZero_groupCohomology_one_res Q')

/-- Induction `Rep.ind H.subtype N` from `H ≤ G` of a finite group preserves flasque lattices. -/
theorem IsFlasqueLattice.ind [Finite G] (H : Subgroup G) {N : Rep ℤ H}
    (hN : N.IsFlasqueLattice) : (Rep.ind H.subtype N).IsFlasqueLattice := by
  have : H.FiniteIndex := inferInstance
  have := hN.isIntegralLattice.moduleProjective; have := hN.isIntegralLattice.moduleFinite
  exact ⟨hN.isIntegralLattice.ind H, fun K _ ↦
    _root_.TauCeti.TateCohomology.isZero_negOne_res_ind_of_forall_isZero_res N
      (fun L _ ↦ hN.isZero_tateCohomology_negOne_res L) K⟩

/-- Coinduction `Rep.coind H.subtype N` from `H ≤ G` of a finite group preserves flasque
lattices. -/
theorem IsFlasqueLattice.coind [Finite G] (H : Subgroup G) {N : Rep ℤ H}
    (hN : N.IsFlasqueLattice) : (Rep.coind H.subtype N).IsFlasqueLattice := by
  have : H.FiniteIndex := inferInstance
  have := hN.isIntegralLattice.moduleProjective; have := hN.isIntegralLattice.moduleFinite
  exact ⟨hN.isIntegralLattice.coind H, fun K _ ↦
    _root_.TauCeti.TateCohomology.isZero_negOne_res_coind_of_forall_isZero_res N
      (fun L _ ↦ hN.isZero_tateCohomology_negOne_res L) K⟩

/-- Induction `Rep.ind H.subtype N` from `H ≤ G` of a finite group preserves coflasque lattices. -/
theorem IsCoflasqueLattice.ind [Finite G] (H : Subgroup G) {N : Rep ℤ H}
    (hN : N.IsCoflasqueLattice) : (Rep.ind H.subtype N).IsCoflasqueLattice :=
  have : H.FiniteIndex := inferInstance
  ⟨hN.isIntegralLattice.ind H, fun K ↦
    _root_.TauCeti.groupCohomology.isZero_res_ind_of_forall_isZero_res N 0
      (fun L ↦ hN.isZero_groupCohomology_one_res L) K⟩

/-- Coinduction `Rep.coind H.subtype N` from `H ≤ G` of a finite group preserves coflasque
lattices. -/
theorem IsCoflasqueLattice.coind [Finite G] (H : Subgroup G) {N : Rep ℤ H}
    (hN : N.IsCoflasqueLattice) : (Rep.coind H.subtype N).IsCoflasqueLattice :=
  have : H.FiniteIndex := inferInstance
  ⟨hN.isIntegralLattice.coind H, fun K ↦
    _root_.TauCeti.groupCohomology.isZero_res_coind_of_forall_isZero_res N 0
      (fun L ↦ hN.isZero_groupCohomology_one_res L) K⟩

/-- **Sylow detection of flasque lattices**: over a finite group `G`, `M` is flasque iff `M` is
an integral `G`-lattice and for each prime `p ∣ Nat.card G` some Sylow `p`-subgroup `S : Sylow p
G` has flasque restriction `Rep.res (S : Subgroup G).subtype M`. -/
theorem isFlasqueLattice_iff_sylow [Finite G] (M : Rep ℤ G) :
    M.IsFlasqueLattice ↔ M.IsIntegralLattice ∧
      ∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G →
        ∃ S : Sylow p G, (Rep.res (S : Subgroup G).subtype M).IsFlasqueLattice := by
  rw [isFlasqueLattice_iff, _root_.TauCeti.TateCohomology.forall_isZero_res_iff_sylow M (-1)]
  refine and_congr_right fun hM ↦ forall_congr' fun p ↦ forall_congr' fun _ ↦
    imp_congr_right fun _ ↦ exists_congr fun S ↦ ?_
  rw [isFlasqueLattice_iff]; exact ⟨fun h ↦ ⟨hM.res (S : Subgroup G).subtype, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- **Sylow detection of coflasque lattices**: over a finite group `G`, `M` is coflasque iff `M`
is an integral `G`-lattice and for each prime `p ∣ Nat.card G` some Sylow `p`-subgroup `S : Sylow
p G` has coflasque restriction `Rep.res (S : Subgroup G).subtype M`. -/
theorem isCoflasqueLattice_iff_sylow [Finite G] (M : Rep ℤ G) :
    M.IsCoflasqueLattice ↔ M.IsIntegralLattice ∧
      ∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G →
        ∃ S : Sylow p G, (Rep.res (S : Subgroup G).subtype M).IsCoflasqueLattice := by
  rw [isCoflasqueLattice_iff, _root_.TauCeti.groupCohomology.forall_isZero_res_iff_sylow M 0]
  refine and_congr_right fun hM ↦ forall_congr' fun p ↦ forall_congr' fun _ ↦
    imp_congr_right fun _ ↦ exists_congr fun S ↦ ?_
  rw [isCoflasqueLattice_iff]; exact ⟨fun h ↦ ⟨hM.res (S : Subgroup G).subtype, h⟩, fun ⟨_, h⟩ ↦ h⟩
end DualityHierarchyAndSylow

section SplittingResolutionsAndSchanuel
variable {G : Type} [Group G]
private theorem exists_section_of_retract_ofMulAction {R : Type} [CommRing R]
    {S : ShortComplex (Rep R G)} (hS : S.ShortExact)
    (hC : ∀ H : Subgroup G, IsZero (groupCohomology (Rep.res H.subtype S.X₁) 1))
    {X : Type} [MulAction G X] (j : S.X₃ ⟶ Rep.ofMulAction R G X)
    (q : Rep.ofMulAction R G X ⟶ S.X₃) (hjq : j ≫ q = 𝟙 S.X₃) :
    ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃ := by
  let P := Rep.ofMulAction R G X
  let diffHom : S.X₂.prodObj P ⟶ S.X₃ :=
    (Rep.binaryBicone S.X₂ P).fst ≫ S.g - (Rep.binaryBicone S.X₂ P).snd ≫ q
  let pullSub : Submodule R (S.X₂.prodObj P) := LinearMap.ker diffHom.hom.toLinearMap
  have hmem_pull (p : S.X₂.prodObj P) : p ∈ pullSub ↔ S.g.hom p.1 = q.hom p.2 := by
    change S.g.hom p.1 - q.hom p.2 = 0 ↔ _; exact sub_eq_zero
  have hpull_inv (g : G) (p : S.X₂.prodObj P) (hp : p ∈ pullSub) :
      (S.X₂.prodObj P).ρ g p ∈ pullSub := by
    rw [hmem_pull] at hp ⊢
    change S.g.hom (S.X₂.ρ g p.1) = q.hom (P.ρ g p.2)
    rw [Rep.hom_comm_apply S.g, Rep.hom_comm_apply q, hp]
  let E' : Rep R G := Rep.of (Representation.subrepresentation (S.X₂.prodObj P).ρ pullSub hpull_inv)
  let subIncl : E' ⟶ S.X₂.prodObj P := Rep.ofHom ⟨pullSub.subtype, fun _ ↦ rfl⟩
  let iProd : S.X₁ ⟶ S.X₂.prodObj P := S.f ≫ (Rep.binaryBicone S.X₂ P).inl
  let i' : S.X₁ ⟶ E' := Rep.ofHom
    ⟨iProd.hom.toLinearMap.codRestrict pullSub fun c ↦ (hmem_pull _).mpr <| by
        change S.g.hom (S.f.hom c) = q.hom 0; rw [map_zero, ← Rep.comp_apply, S.zero]; rfl,
      fun g ↦ LinearMap.ext fun c ↦ Subtype.ext (Rep.hom_comm_apply iProd g c)⟩
  let π' : E' ⟶ P := subIncl ≫ (Rep.binaryBicone S.X₂ P).snd
  let pr₁ : E' ⟶ S.X₂ := subIncl ≫ (Rep.binaryBicone S.X₂ P).fst
  have hzero' : i' ≫ π' = 0 := by ext; rfl
  have hexact_S : Function.Exact S.f.hom S.g.hom := (Rep.exact_iff_function_exact S).mp hS.exact
  have hS' : (ShortComplex.mk i' π' hzero').ShortExact :=
    { exact := (Rep.exact_iff_function_exact _).mpr fun ⟨⟨e, z⟩, hez⟩ ↦
        ⟨fun hz ↦ by
          have hz0 : z = 0 := hz; subst hz0
          have he0 := ((hmem_pull (e, 0)).mp hez).trans (map_zero q.hom)
          obtain ⟨c, rfl⟩ := (hexact_S e).mp he0; exact ⟨c, rfl⟩,
         fun ⟨c, hc⟩ ↦ by rw [← hc]; rfl⟩
      mono_f := (Rep.mono_iff_injective i').mpr fun a b hab ↦
        ((Rep.mono_iff_injective S.f).mp hS.mono_f) (congrArg (fun p : E' ↦ p.1.1) hab)
      epi_g := (Rep.epi_iff_surjective π').mpr fun z ↦
        let ⟨e, he⟩ := (Rep.epi_iff_surjective S.g).mp hS.epi_g (q.hom z)
        ⟨⟨(e, z), (hmem_pull (e, z)).mpr he⟩, rfl⟩ }
  obtain ⟨s', hs'⟩ := _root_.TauCeti.groupCohomology.exists_section_of_shortExact_ofMulAction
    i' π' hzero' hS' hC
  refine ⟨j ≫ s' ≫ pr₁, ?_⟩
  have hcomm : pr₁ ≫ S.g = π' ≫ q := by ext p; exact (hmem_pull p.1).mp p.2
  rw [Category.assoc, Category.assoc, hcomm, ← Category.assoc s' π' q, hs', Category.id_comp, hjq]

/-- **Equivariant splitting against invertible quotients**: for any short exact sequence `0 → C →
E → Q → 0` in `Rep ℤ G` with `C` coflasque and `Q` invertible, `S.g : S.X₂ ⟶ S.X₃` admits a
`G`-equivariant section `s : S.X₃ ⟶ S.X₂` satisfying `s ≫ S.g = 𝟙 S.X₃`. -/
theorem exists_section_of_isCoflasque_of_isInvertible {S : ShortComplex (Rep ℤ G)}
    (hS : S.ShortExact) (hC : S.X₁.IsCoflasqueLattice) (hQ : S.X₃.IsInvertibleLattice) :
    ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃ := by
  obtain ⟨X, _, _, j, q, hjq⟩ := (isInvertibleLattice_iff S.X₃).mp hQ
  exact exists_section_of_retract_ofMulAction hS hC.isZero_groupCohomology_one_res j q hjq

/-- Under the hypotheses of `exists_section_of_isCoflasque_of_isInvertible`, `S.X₂ ≅ S.X₁ ⊞
S.X₃`. -/
theorem nonempty_iso_biprod_of_isCoflasque_of_isInvertible {S : ShortComplex (Rep ℤ G)}
    (hS : S.ShortExact) (hC : S.X₁.IsCoflasqueLattice) (hQ : S.X₃.IsInvertibleLattice) :
    Nonempty (S.X₂ ≅ S.X₁ ⊞ S.X₃) :=
  let ⟨s, hs⟩ := exists_section_of_isCoflasque_of_isInvertible hS hC hQ
  ⟨(ShortComplex.Splitting.ofExactOfSection S hS.exact s hs hS.mono_f).isoBinaryBiproduct⟩

private def evalToDoubleDual {R : Type} [CommRing R] (V : Rep R G) : V ⟶ V.dual.dual :=
  Rep.ofHom ⟨LinearMap.flip LinearMap.id, fun _ ↦ by
    ext _ _; simp [Representation.dual_apply, Module.Dual.transpose_apply]⟩

private theorem evalToDoubleDual_naturality {R : Type} [CommRing R] {V W : Rep R G} (f : V ⟶ W) :
    f ≫ evalToDoubleDual W = evalToDoubleDual V ≫ Rep.dualMap (Rep.dualMap f) :=
  Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun v ↦ LinearMap.ext fun ψ ↦
    by
      change ψ (f.hom v) = (Rep.dualMap (Rep.dualMap f)).hom ((evalToDoubleDual V).hom v) ψ
      rw [Rep.dualMap_hom_apply]; exact (Rep.dualMap_hom_apply f ψ v).symm

/-- **Dual equivariant splitting against invertible subobjects**: over a finite group `G`, for
any short exact sequence `0 → P → E → F → 0` in `Rep ℤ G` with `P` invertible and `F` flasque,
`S.f : S.X₁ ⟶ S.X₂` admits a `G`-equivariant retraction `r : S.X₂ ⟶ S.X₁` (`S.f ≫ r = 𝟙 S.X₁`). -/
theorem exists_retraction_of_isInvertible_of_isFlasque [Finite G] {S : ShortComplex (Rep ℤ G)}
    (hS : S.ShortExact) (hP : S.X₁.IsInvertibleLattice) (hF : S.X₃.IsFlasqueLattice) :
    ∃ r : S.X₂ ⟶ S.X₁, S.f ≫ r = 𝟙 S.X₁ := by
  have : Module.Projective ℤ S.X₃ := hF.isIntegralLattice.moduleProjective
  have : Module.IsReflexive ℤ S.X₁ := hP.isIntegralLattice.moduleIsReflexive
  obtain ⟨sD, hsD⟩ :=
    exists_section_of_isCoflasque_of_isInvertible (Rep.shortExact_dual hS) hF.dual hP.dual
  have hmid : Rep.dualMap (Rep.dualMap S.f) ≫ Rep.dualMap sD = 𝟙 S.X₁.dual.dual := by
    rw [← Rep.dualMap_comp, show sD ≫ Rep.dualMap S.f = 𝟙 S.X₁.dual from hsD, Rep.dualMap_id]
  have hev : evalToDoubleDual S.X₁ = (Rep.doubleDualIso S.X₁).hom := by
    ext x φ; exact (Rep.doubleDualIso_hom_apply S.X₁ x φ).symm
  refine ⟨evalToDoubleDual S.X₂ ≫ Rep.dualMap sD ≫ (Rep.doubleDualIso S.X₁).inv, ?_⟩
  rw [← Category.assoc, evalToDoubleDual_naturality, Category.assoc,
    ← Category.assoc (Rep.dualMap (Rep.dualMap S.f)), hmid, Category.id_comp, hev]
  exact (Rep.doubleDualIso S.X₁).hom_inv_id

/-- Under the hypotheses of `exists_retraction_of_isInvertible_of_isFlasque`, `S.X₂ ≅ S.X₁ ⊞
S.X₃`. -/
theorem nonempty_iso_biprod_of_isInvertible_of_isFlasque [Finite G] {S : ShortComplex (Rep ℤ G)}
    (hS : S.ShortExact) (hP : S.X₁.IsInvertibleLattice) (hF : S.X₃.IsFlasqueLattice) :
    Nonempty (S.X₂ ≅ S.X₁ ⊞ S.X₃) :=
  let ⟨r, hr⟩ := exists_retraction_of_isInvertible_of_isFlasque hS hP hF
  ⟨(ShortComplex.Splitting.ofExactOfRetraction S hS.exact r hr hS.epi_g).isoBinaryBiproduct⟩
namespace IsIntegralLattice
/-- **Endo–Miyata coflasque resolution**: over a finite group `G`, every integral `G`-lattice `M`
admits a coflasque resolution `0 → C → P → M → 0`. -/
theorem exists_coflasqueResolution [Finite G] {M : Rep ℤ G}
    (hM : M.IsIntegralLattice) : ∃ S : ShortComplex (Rep ℤ G), IsCoflasqueResolution M S := by
  have : Module.Finite ℤ M := hM.moduleFinite
  obtain ⟨X, _, _, C, hFreeC, hFinC, i, π, hzero, hS, hC⟩ :=
    _root_.TauCeti.groupCohomology.exists_coflasque_cover M
  exact ⟨ShortComplex.mk i π hzero, (isCoflasqueResolution_iff _ _).mpr
    ⟨hS, rfl, isPermutationLattice_ofMulAction X, ⟨(isIntegralLattice_iff C).mpr ⟨hFreeC, hFinC⟩,
      hC⟩⟩⟩

/-- **Endo–Miyata flasque resolution**: over a finite group `G`, every integral `G`-lattice `M`
admits a flasque resolution `0 → M → P' → F → 0`. -/
theorem exists_flasqueResolution [Finite G] {M : Rep ℤ G}
    (hM : M.IsIntegralLattice) : ∃ S : ShortComplex (Rep ℤ G), IsFlasqueResolution M S := by
  obtain ⟨S₀, hS₀⟩ := hM.dual.exists_coflasqueResolution
  rcases (isCoflasqueResolution_iff M.dual S₀).mp hS₀ with ⟨hExact₀, hX₃, hPerm₀, hCof₀⟩
  have : Module.Projective ℤ S₀.X₃ := hX₃ ▸ hM.dual.moduleProjective
  have : Module.IsReflexive ℤ M := hM.moduleIsReflexive
  let eM : M ≅ S₀.X₃.dual := Rep.doubleDualIso M ≪≫ eqToIso (congrArg Rep.dual hX₃.symm)
  let S : ShortComplex (Rep ℤ G) := ShortComplex.mk (eM.hom ≫ Rep.dualMap S₀.g) (Rep.dualMap S₀.f)
    (by rw [Category.assoc, ← Rep.dualMap_comp, S₀.zero, Rep.dualMap_zero, Limits.comp_zero])
  let SDual := ShortComplex.mk (Rep.dualMap S₀.g) (Rep.dualMap S₀.f)
    (by rw [← Rep.dualMap_comp, S₀.zero, Rep.dualMap_zero])
  have hExactS : S.ShortExact := ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := SDual) (S₂ := S) eM.symm (Iso.refl _) (Iso.refl _)
      (by simp [S, SDual]) (by simp [S, SDual])) (Rep.shortExact_dual hExact₀)
  exact ⟨S, (isFlasqueResolution_iff M S).mpr ⟨hExactS, rfl, hPerm₀.dual, hCof₀.dual⟩⟩
end IsIntegralLattice
private theorem pushout_exact_one {R : Type} [CommRing R]
    {M P₁ P₂ F₁ : Rep R G} (i₁ : M ⟶ P₁) (π₁ : P₁ ⟶ F₁) (z₁ : i₁ ≫ π₁ = 0) (i₂ : M ⟶ P₂)
    (hS₁ : (ShortComplex.mk i₁ π₁ z₁).ShortExact) :
    let diag : M →ₗ[R] P₁.prodObj P₂ := i₁.hom.toLinearMap.prod (-i₂.hom.toLinearMap)
    let N : Submodule R (P₁.prodObj P₂) := LinearMap.range diag
    have hN_inv : ∀ (g : G) (v : P₁.prodObj P₂), v ∈ N → (P₁.prodObj P₂).ρ g v ∈ N := by
      rintro g _ ⟨m, rfl⟩; refine ⟨M.ρ g m, Prod.ext (Rep.hom_comm_apply i₁ g m) ?_⟩
      change -i₂.hom (M.ρ g m) = P₂.ρ g (-i₂.hom m); rw [Rep.hom_comm_apply i₂ g m, map_neg]
    ∃ (j₂ : P₂ ⟶ Rep.quotient (P₁.prodObj P₂) N hN_inv)
      (q₁ : Rep.quotient (P₁.prodObj P₂) N hN_inv ⟶ F₁) (hz₁ : j₂ ≫ q₁ = 0),
      (ShortComplex.mk j₂ q₁ hz₁).ShortExact := by
  intro diag N hN_inv
  have hinj₁ : Function.Injective i₁.hom := (Rep.mono_iff_injective i₁).mp hS₁.mono_f
  have hsurj₁ : Function.Surjective π₁.hom := (Rep.epi_iff_surjective π₁).mp hS₁.epi_g
  have hex₁ : Function.Exact i₁.hom π₁.hom := (Rep.exact_iff_function_exact _).mp hS₁.exact
  let j₂ : P₂ ⟶ Rep.quotient (P₁.prodObj P₂) N hN_inv :=
    (Rep.binaryBicone P₁ P₂).inr ≫ Rep.mkQ (P₁.prodObj P₂) N hN_inv
  have hker₁ : N ≤ LinearMap.ker (π₁.hom.toLinearMap.comp (LinearMap.fst R P₁ P₂)) := by
    rintro _ ⟨m, rfl⟩; exact (hex₁ (i₁.hom m)).mpr ⟨m, rfl⟩
  let q₁ : Rep.quotient (P₁.prodObj P₂) N hN_inv ⟶ F₁ := Rep.ofHom
    { toLinearMap := Submodule.liftQ N (π₁.hom.toLinearMap.comp (LinearMap.fst R P₁ P₂)) hker₁
      isIntertwining' g := Submodule.linearMap_qext N <| LinearMap.ext fun x ↦
        Rep.hom_comm_apply π₁ g x.1 }
  have hz₁ : j₂ ≫ q₁ = 0 := by ext; exact map_zero π₁.hom
  refine ⟨j₂, q₁, hz₁, ShortComplex.ShortExact.mk'
    ((Rep.exact_iff_function_exact _).mpr fun q ↦ ?_)
    ((Rep.mono_iff_injective _).mpr fun a b hab ↦ ?_)
    ((Rep.epi_iff_surjective _).mpr fun w₁ ↦ ?_)⟩
  · obtain ⟨⟨x₁, x₂⟩, rfl⟩ := Submodule.mkQ_surjective N q
    refine ⟨fun hq ↦ ?_, fun ⟨y₂, hy₂⟩ ↦ by rw [← hy₂]; exact map_zero π₁.hom⟩
    obtain ⟨m, rfl⟩ := (hex₁ x₁).mp hq; refine ⟨x₂ + i₂.hom m, ?_⟩
    change Submodule.Quotient.mk (p := N) (0, x₂ + i₂.hom m) =
      Submodule.Quotient.mk (p := N) (i₁.hom m, x₂)
    rw [Submodule.Quotient.eq]
    exact ⟨-m, Prod.ext (by change i₁.hom (-m) = 0 - i₁.hom m; simp)
      (by change -i₂.hom (-m) = (x₂ + i₂.hom m) - x₂; simp)⟩
  · have hsub : Submodule.Quotient.mk (p := N) (0, a) =
        Submodule.Quotient.mk (p := N) (0, b) := hab
    rw [Submodule.Quotient.eq] at hsub; rcases hsub with ⟨m, hm⟩
    have hm0 : m = 0 :=
      hinj₁ (((congrArg Prod.fst hm).trans (sub_self 0)).trans (map_zero i₁.hom).symm)
    subst hm0
    have hm2 : (0 : P₂) = a - b := by simpa [diag] using congrArg Prod.snd hm
    exact sub_eq_zero.mp hm2.symm
  · obtain ⟨x₁, rfl⟩ := hsurj₁ w₁; exact ⟨Submodule.Quotient.mk (p := N) (x₁, 0), rfl⟩

private noncomputable def pushoutSwapIso {R : Type} [CommRing R] {M P₁ P₂ : Rep R G}
    (i₁ : M ⟶ P₁) (i₂ : M ⟶ P₂) :
    let N₁₂ : Submodule R (P₁.prodObj P₂) :=
      LinearMap.range (i₁.hom.toLinearMap.prod (-i₂.hom.toLinearMap))
    let N₂₁ : Submodule R (P₂.prodObj P₁) :=
      LinearMap.range (i₂.hom.toLinearMap.prod (-i₁.hom.toLinearMap))
    have h₁₂ : ∀ (g : G) (v : P₁.prodObj P₂), v ∈ N₁₂ → (P₁.prodObj P₂).ρ g v ∈ N₁₂ := by
      rintro g _ ⟨m, rfl⟩; refine ⟨M.ρ g m, Prod.ext (Rep.hom_comm_apply i₁ g m) ?_⟩
      change -i₂.hom (M.ρ g m) = P₂.ρ g (-i₂.hom m); rw [Rep.hom_comm_apply i₂ g m, map_neg]
    have h₂₁ : ∀ (g : G) (v : P₂.prodObj P₁), v ∈ N₂₁ → (P₂.prodObj P₁).ρ g v ∈ N₂₁ := by
      rintro g _ ⟨m, rfl⟩; refine ⟨M.ρ g m, Prod.ext (Rep.hom_comm_apply i₂ g m) ?_⟩
      change -i₁.hom (M.ρ g m) = P₁.ρ g (-i₁.hom m); rw [Rep.hom_comm_apply i₁ g m, map_neg]
    Rep.quotient (P₁.prodObj P₂) N₁₂ h₁₂ ≅ Rep.quotient (P₂.prodObj P₁) N₂₁ h₂₁ := by
  intro N₁₂ N₂₁ h₁₂ h₂₁
  let swapL : (P₁.prodObj P₂).V ≃ₗ[R] (P₂.prodObj P₁).V := LinearEquiv.prodComm R P₁.V P₂.V
  have hmapN : N₁₂.map swapL.toLinearMap = N₂₁ := by
    ext ⟨y, x⟩; simp only [Submodule.mem_map, N₁₂, N₂₁, LinearMap.mem_range]
    refine ⟨fun ⟨_, ⟨m, rfl⟩, h⟩ ↦ by cases h; exact ⟨-m, Prod.ext (by simp) (by simp)⟩,
      fun ⟨m, h⟩ ↦ ⟨(i₁.hom (-m), -i₂.hom (-m)), ⟨-m, rfl⟩, ?_⟩⟩
    rw [← h]; change (-i₂.hom (-m), i₁.hom (-m)) = (i₂.hom m, -i₁.hom m); simp
  exact Rep.mkIso <| Representation.Equiv.mk (Submodule.Quotient.equiv N₁₂ N₂₁ swapL hmapN) fun _ ↦
    Submodule.linearMap_qext N₁₂ (LinearMap.ext fun _ ↦ rfl)

/-- **Schanuel's lemma for flasque cosyzygies**: over a finite group `G`, if `S₁, S₂` are short
exact sequences in `Rep ℤ G` with `S₁.X₁ ≅ S₂.X₁`, invertible middle terms `S₁.X₂, S₂.X₂`, and
flasque quotients `S₁.X₃, S₂.X₃`, then `(S₁.X₃ ⊞ S₂.X₂) ≅ (S₂.X₃ ⊞ S₁.X₂)`. -/
theorem schanuel_flasque [Finite G] {S₁ S₂ : ShortComplex (Rep ℤ G)}
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (eX₁ : S₁.X₁ ≅ S₂.X₁)
    (hP₁ : S₁.X₂.IsInvertibleLattice) (hP₂ : S₂.X₂.IsInvertibleLattice)
    (hF₁ : S₁.X₃.IsFlasqueLattice) (hF₂ : S₂.X₃.IsFlasqueLattice) :
    Nonempty ((S₁.X₃ ⊞ S₂.X₂) ≅ (S₂.X₃ ⊞ S₁.X₂)) := by
  let S₂' := ShortComplex.mk (eX₁.hom ≫ S₂.f) S₂.g
    (by rw [Category.assoc, S₂.zero, Limits.comp_zero])
  have hS₂' : S₂'.ShortExact := ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk eX₁.symm (Iso.refl _) (Iso.refl _) (by simp [S₂']) (by simp [S₂'])) hS₂
  obtain ⟨j₂, q₁, hz₁, hE₁⟩ := pushout_exact_one S₁.f S₁.g S₁.zero S₂'.f hS₁
  obtain ⟨j₁, q₂, hz₂, hE₂⟩ := pushout_exact_one S₂'.f S₂'.g S₂'.zero S₁.f hS₂'
  let ePush : (ShortComplex.mk j₂ q₁ hz₁).X₂ ≅ (ShortComplex.mk j₁ q₂ hz₂).X₂ :=
    pushoutSwapIso S₁.f S₂'.f
  obtain ⟨iso₁⟩ := nonempty_iso_biprod_of_isInvertible_of_isFlasque hE₁ hP₂ hF₁
  obtain ⟨iso₂⟩ := nonempty_iso_biprod_of_isInvertible_of_isFlasque hE₂ hP₁ hF₂
  exact ⟨biprod.braiding S₁.X₃ S₂.X₂ ≪≫ iso₁.symm ≪≫ ePush ≪≫ iso₂ ≪≫ biprod.braiding S₁.X₂ S₂.X₃⟩

/-- Any two flasque resolutions of `M` over a finite group have permutation-similar flasque
cosyzygies. -/
theorem isPermutationSimilar_flasqueResolution [Finite G] {M : Rep ℤ G}
    {S₁ S₂ : ShortComplex (Rep ℤ G)} (h₁ : IsFlasqueResolution M S₁)
    (h₂ : IsFlasqueResolution M S₂) : IsPermutationSimilar S₁.X₃ S₂.X₃ := by
  rcases (isFlasqueResolution_iff M S₁).mp h₁ with ⟨hEx₁, hX₁, hP₁, hF₁⟩
  rcases (isFlasqueResolution_iff M S₂).mp h₂ with ⟨hEx₂, hX₂, hP₂, hF₂⟩
  obtain ⟨e⟩ := schanuel_flasque hEx₁ hEx₂ (eqToIso (hX₁.trans hX₂.symm))
    hP₁.isInvertibleLattice hP₂.isInvertibleLattice hF₁ hF₂
  exact ⟨S₂.X₂, S₁.X₂, hP₂, hP₁, ⟨e⟩⟩

/-- **Dual Schanuel's lemma for coflasque syzygies**: over a finite group `G`, if `S₁, S₂` are
short exact sequences in `Rep ℤ G` with `S₁.X₃ ≅ S₂.X₃` an integral `G`-lattice, invertible
middle terms `S₁.X₂, S₂.X₂`, and coflasque kernels `S₁.X₁, S₂.X₁`, then `(S₁.X₁ ⊞ S₂.X₂) ≅ (S₂.X₁
⊞ S₁.X₂)`. -/
theorem schanuel_coflasque [Finite G] {S₁ S₂ : ShortComplex (Rep ℤ G)}
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (eX₃ : S₁.X₃ ≅ S₂.X₃)
    (hM : S₁.X₃.IsIntegralLattice)
    (hP₁ : S₁.X₂.IsInvertibleLattice) (hP₂ : S₂.X₂.IsInvertibleLattice)
    (hC₁ : S₁.X₁.IsCoflasqueLattice) (hC₂ : S₂.X₁.IsCoflasqueLattice) :
    Nonempty ((S₁.X₁ ⊞ S₂.X₂) ≅ (S₂.X₁ ⊞ S₁.X₂)) := by
  have : Module.Projective ℤ S₁.X₃ := hM.moduleProjective
  have : Module.Projective ℤ S₂.X₃ := (hM.of_iso eX₃).moduleProjective
  have : Module.IsReflexive ℤ S₁.X₁ := hC₁.isIntegralLattice.moduleIsReflexive
  have : Module.IsReflexive ℤ S₂.X₁ := hC₂.isIntegralLattice.moduleIsReflexive
  have : Module.IsReflexive ℤ S₁.X₂ := hP₁.isIntegralLattice.moduleIsReflexive
  have : Module.IsReflexive ℤ S₂.X₂ := hP₂.isIntegralLattice.moduleIsReflexive
  obtain ⟨eD⟩ := schanuel_flasque (Rep.shortExact_dual hS₁) (Rep.shortExact_dual hS₂)
    (dualCongrIso eX₃).symm hP₁.dual hP₂.dual hC₁.dual hC₂.dual
  refine ⟨biprod.mapIso (Rep.doubleDualIso S₁.X₁) (Rep.doubleDualIso S₂.X₂) ≪≫
    (dualBiprodIso S₁.X₁.dual S₂.X₂.dual).symm ≪≫ (dualCongrIso eD).symm ≪≫
    dualBiprodIso S₂.X₁.dual S₁.X₂.dual ≪≫
    biprod.mapIso (Rep.doubleDualIso S₂.X₁).symm (Rep.doubleDualIso S₁.X₂).symm⟩

/-- Any two coflasque resolutions of an integral `G`-lattice `M` over a finite group have
permutation-similar coflasque syzygies. -/
theorem isPermutationSimilar_coflasqueResolution [Finite G] {M : Rep ℤ G}
    (hM : M.IsIntegralLattice) {S₁ S₂ : ShortComplex (Rep ℤ G)}
    (h₁ : IsCoflasqueResolution M S₁) (h₂ : IsCoflasqueResolution M S₂) :
    IsPermutationSimilar S₁.X₁ S₂.X₁ := by
  rcases (isCoflasqueResolution_iff M S₁).mp h₁ with ⟨hEx₁, hX₁, hP₁, hC₁⟩
  rcases (isCoflasqueResolution_iff M S₂).mp h₂ with ⟨hEx₂, hX₂, hP₂, hC₂⟩
  obtain ⟨e⟩ := schanuel_coflasque hEx₁ hEx₂ (eqToIso (hX₁.trans hX₂.symm)) (hX₁.symm ▸ hM)
    hP₁.isInvertibleLattice hP₂.isInvertibleLattice hC₁ hC₂
  exact ⟨S₂.X₂, S₁.X₂, hP₂, hP₁, ⟨e⟩⟩

private theorem shortExact_prodObj_add_id {R : Type} [CommRing R]
    (S : ShortComplex (Rep R G)) (hEx : S.ShortExact) (Q : Rep R G) :
    let f' : S.X₁.prodObj Q ⟶ S.X₂.prodObj Q :=
      (Rep.binaryBicone S.X₁ Q).fst ≫ S.f ≫ (Rep.binaryBicone S.X₂ Q).inl +
        (Rep.binaryBicone S.X₁ Q).snd ≫ (Rep.binaryBicone S.X₂ Q).inr
    let g' : S.X₂.prodObj Q ⟶ S.X₃ := (Rep.binaryBicone S.X₂ Q).fst ≫ S.g
    ∃ hz' : f' ≫ g' = 0, (ShortComplex.mk f' g' hz').ShortExact := by
  intro f' g'
  have hf' (m : S.X₁) (q : Q) : f'.hom (m, q) = (S.f.hom m, q) := Prod.ext (add_zero _) (zero_add _)
  refine ⟨Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun ⟨m, q⟩ ↦ by
      change S.g.hom (f'.hom (m, q)).1 = 0; rw [hf', ← Rep.comp_apply, S.zero]; rfl, ?_⟩
  have hex : Function.Exact S.f.hom S.g.hom := (Rep.exact_iff_function_exact S).mp hEx.exact
  exact ShortComplex.ShortExact.mk'
    ((Rep.exact_iff_function_exact _).mpr fun ⟨x, q⟩ ↦
      ⟨fun hx ↦ let ⟨m, hm⟩ := (hex x).mp hx; ⟨(m, q), (hf' m q).trans (Prod.ext hm rfl)⟩,
       fun ⟨⟨m, q'⟩, hmq⟩ ↦ (hex x).mpr ⟨m, congrArg Prod.fst ((hf' m q').symm.trans hmq)⟩⟩)
    ((Rep.mono_iff_injective _).mpr fun ⟨a₁, q₁⟩ ⟨a₂, q₂⟩ h ↦ by
      have h' : (S.f.hom a₁, q₁) = (S.f.hom a₂, q₂) := (hf' a₁ q₁).symm.trans (h.trans (hf' a₂ q₂))
      exact Prod.ext (((Rep.mono_iff_injective S.f).mp hEx.mono_f) (congrArg Prod.fst h'))
        (Prod.mk.inj h').2)
    ((Rep.epi_iff_surjective _).mpr fun z ↦
      let ⟨x, hx⟩ := (Rep.epi_iff_surjective S.g).mp hEx.epi_g z; ⟨(x, 0), hx⟩)

/-- **Voskresenskiĭ similarity invariance**: over a finite group `G`, if `M₁` and `M₂` are
permutation-similar and `S₁`, `S₂` are flasque resolutions of `M₁`, `M₂`, then their flasque
cosyzygies `S₁.X₃` and `S₂.X₃` are permutation-similar. -/
theorem isPermutationSimilar_flasqueResolution_of_isPermutationSimilar [Finite G]
    {M₁ M₂ : Rep ℤ G} (hSim : IsPermutationSimilar M₁ M₂)
    {S₁ S₂ : ShortComplex (Rep ℤ G)} (h₁ : IsFlasqueResolution M₁ S₁)
    (h₂ : IsFlasqueResolution M₂ S₂) : IsPermutationSimilar S₁.X₃ S₂.X₃ := by
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, ⟨eMQ⟩⟩ := (isPermutationSimilar_iff_prodObj M₁ M₂).mp hSim
  rcases (isFlasqueResolution_iff M₁ S₁).mp h₁ with ⟨hEx₁, rfl, hP₁, hF₁⟩
  rcases (isFlasqueResolution_iff M₂ S₂).mp h₂ with ⟨hEx₂, rfl, hP₂, hF₂⟩
  obtain ⟨_, hEx₁'⟩ := shortExact_prodObj_add_id S₁ hEx₁ Q₁
  obtain ⟨_, hEx₂'⟩ := shortExact_prodObj_add_id S₂ hEx₂ Q₂
  obtain ⟨e⟩ := schanuel_flasque hEx₁' hEx₂' eMQ
    (hP₁.prod hQ₁).isInvertibleLattice (hP₂.prod hQ₂).isInvertibleLattice hF₁ hF₂
  exact ⟨S₂.X₂.prodObj Q₂, S₁.X₂.prodObj Q₁, hP₂.prod hQ₂, hP₁.prod hQ₁, ⟨e⟩⟩

private theorem binaryBicone_inl_snd_shortExact (M N : Rep ℤ G) :
    (ShortComplex.mk (Rep.binaryBicone M N).inl (Rep.binaryBicone M N).snd
      (Rep.binaryBicone M N).inl_snd).ShortExact :=
  ShortComplex.ShortExact.mk'
    ((Rep.exact_iff_function_exact _).mpr fun ⟨m, _⟩ ↦
      ⟨fun hn ↦ ⟨m, Prod.ext rfl hn.symm⟩, fun ⟨_, hm'⟩ ↦ congrArg Prod.snd hm'.symm⟩)
    ((Rep.mono_iff_injective _).mpr fun _ _ h ↦ congrArg Prod.fst h)
    ((Rep.epi_iff_surjective _).mpr fun n ↦ ⟨(0, n), rfl⟩)

/-- **Characterization of invertible lattices via flasque resolutions**: over a finite group `G`,
`M` is invertible iff `M` is coflasque and admits a flasque resolution `0 → M → P → F → 0` with
`F` invertible. -/
theorem isInvertibleLattice_iff_isCoflasque_and_exists_flasqueResolution [Finite G] (M : Rep ℤ G) :
    M.IsInvertibleLattice ↔ M.IsCoflasqueLattice ∧
      ∃ S : ShortComplex (Rep ℤ G), IsFlasqueResolution M S ∧ S.X₃.IsInvertibleLattice := by
  refine ⟨fun hM ↦ ⟨hM.isCoflasqueLattice, ?_⟩, fun ⟨hCof, S, hRes, hInvF⟩ ↦ ?_⟩
  · obtain ⟨N, _, hPermP⟩ := (isInvertibleLattice_iff_exists_prod_isPermutationLattice M).mp hM
    have hInvN := hPermP.isInvertibleLattice.of_retract
      (Rep.binaryBicone M N).inr (Rep.binaryBicone M N).snd (Rep.binaryBicone M N).inr_snd
    exact ⟨_, (isFlasqueResolution_iff M _).mpr
      ⟨binaryBicone_inl_snd_shortExact M N, rfl, hPermP, hInvN.isFlasqueLattice⟩, hInvN⟩
  · rcases (isFlasqueResolution_iff M S).mp hRes with ⟨hEx, hX₁, hPermP, _⟩
    obtain ⟨eSplit⟩ := nonempty_iso_biprod_of_isCoflasque_of_isInvertible hEx
      (hX₁.symm ▸ hCof) hInvF
    exact hX₁ ▸ hPermP.isInvertibleLattice.of_retract
      (biprod.inl ≫ eSplit.inv) (eSplit.hom ≫ biprod.fst)
      (by rw [Category.assoc, ← Category.assoc eSplit.inv, eSplit.inv_hom_id,
        Category.id_comp, biprod.inl_fst])

/-- **Dual characterization of invertible lattices via coflasque resolutions**: over a finite
group `G`, `M` is invertible iff `M` is flasque and admits a coflasque resolution `0 → C → P → M
→ 0` with `C` invertible. -/
theorem isInvertibleLattice_iff_isFlasque_and_exists_coflasqueResolution [Finite G] (M : Rep ℤ G) :
    M.IsInvertibleLattice ↔ M.IsFlasqueLattice ∧
      ∃ S : ShortComplex (Rep ℤ G), IsCoflasqueResolution M S ∧ S.X₁.IsInvertibleLattice := by
  refine ⟨fun hM ↦ ⟨hM.isFlasqueLattice, ?_⟩, fun ⟨hFlas, S, hRes, hInvC⟩ ↦ ?_⟩
  · obtain ⟨N, _, hPermP⟩ := (isInvertibleLattice_iff_exists_prod_isPermutationLattice M).mp hM
    have hPermNM : (N.prodObj M).IsPermutationLattice := hPermP.of_iso
      (Limits.biprod.uniqueUpToIso M N (Rep.binaryBiconeIsBilimit M N) ≪≫
        biprod.braiding M N ≪≫
        (Limits.biprod.uniqueUpToIso N M (Rep.binaryBiconeIsBilimit N M)).symm)
    have hInvN := hPermP.isInvertibleLattice.of_retract
      (Rep.binaryBicone M N).inr (Rep.binaryBicone M N).snd (Rep.binaryBicone M N).inr_snd
    exact ⟨_, (isCoflasqueResolution_iff M _).mpr
      ⟨binaryBicone_inl_snd_shortExact N M, rfl, hPermNM, hInvN.isCoflasqueLattice⟩, hInvN⟩
  · rcases (isCoflasqueResolution_iff M S).mp hRes with ⟨hEx, hX₃, hPermP, _⟩
    obtain ⟨eSplit⟩ := nonempty_iso_biprod_of_isInvertible_of_isFlasque hEx hInvC
      (hX₃.symm ▸ hFlas)
    exact hX₃ ▸ hPermP.isInvertibleLattice.of_retract
      (biprod.inr ≫ eSplit.inv) (eSplit.hom ≫ biprod.snd)
      (by rw [Category.assoc, ← Category.assoc eSplit.inv, eSplit.inv_hom_id,
        Category.id_comp, biprod.inr_snd])
end SplittingResolutionsAndSchanuel

section OrderTwoAndKleinFour
private theorem isZero_negOne_of_isFlasqueLattice {G : Type} [Group G] [Fintype G]
    {M : Rep ℤ G} (hM : M.IsFlasqueLattice) : IsZero (tateCohomology M (-1)) := by
  have := Fintype.ofFinite (⊤ : Subgroup G)
  exact ((_root_.TauCeti.TateCohomology.resIso (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G)
    (-1)).app M).isZero_iff.mp (hM.isZero_tateCohomology_negOne_res ⊤)

private theorem isZero_groupCohomology_one_of_isCoflasqueLattice {G : Type} [Group G]
    {M : Rep ℤ G} (hM : M.IsCoflasqueLattice) : IsZero (groupCohomology M 1) := by
  let iso : groupCohomology (Rep.res (⊤ : Subgroup G).subtype M) 1 ≅ groupCohomology M 1 :=
    groupCohomology.mapIso (A := M) (B := Rep.res (⊤ : Subgroup G).subtype M)
      (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G) (LinearEquiv.refl ℤ M.V) (fun _ ↦ rfl) 1
  exact iso.isZero_iff.mp (hM.isZero_groupCohomology_one_res ⊤)

/-- **Reiner rigidity over cyclic groups of order two (lattice-class form)**: for any finite
group `G` of cardinality `2` and any integral `G`-lattice `M : Rep ℤ G`,
`M.IsPermutationLattice`, `M.IsInvertibleLattice`, `M.IsFlasqueLattice`, and
`M.IsCoflasqueLattice` are equivalent. -/
theorem isPermutationLattice_tfae_of_card_two {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 2) (M : Rep ℤ G) (hM : M.IsIntegralLattice) :
    List.TFAE [M.IsPermutationLattice, M.IsInvertibleLattice,
      M.IsFlasqueLattice, M.IsCoflasqueLattice] := by
  let _ : Fintype G := Fintype.ofFinite G
  have := hM.moduleFree; have := hM.moduleFinite
  tfae_have 1 → 2 := IsPermutationLattice.isInvertibleLattice
  tfae_have 2 → 3 := IsInvertibleLattice.isFlasqueLattice
  tfae_have 2 → 4 := IsInvertibleLattice.isCoflasqueLattice
  tfae_have 3 → 1 := fun hFlas ↦ (isPermutationLattice_iff M).mpr
    (exists_finite_mulAction_iso_of_card_two_of_isZero_negOne M hG
      (isZero_negOne_of_isFlasqueLattice hFlas))
  tfae_have 4 → 3 := fun hCof ↦ ((isPermutationLattice_iff M).mpr
    (exists_finite_mulAction_iso_of_card_two_of_isZero_negOne M hG
      ((isZero_tateCohomology_negOne_iff_isZero_groupCohomology_one_of_card_two M hG).mpr
        (isZero_groupCohomology_one_of_isCoflasqueLattice hCof)))).isFlasqueLattice
  tfae_finish

/-- `Rep.orderTwoSignLattice` over `Multiplicative (ZMod 2)` is an integral lattice. -/
theorem orderTwoSignLattice_isIntegralLattice : orderTwoSignLattice.IsIntegralLattice :=
  (isIntegralLattice_iff _).mpr ⟨inferInstance, inferInstance⟩

/-- `Rep.orderTwoSignLattice` is not flasque over `Multiplicative (ZMod 2)`. -/
theorem not_isFlasqueLattice_orderTwoSignLattice : ¬ orderTwoSignLattice.IsFlasqueLattice :=
  fun h ↦ not_isZero_tateCohomology_negOne_orderTwoSign (isZero_negOne_of_isFlasqueLattice h)

/-- `Rep.orderTwoSignLattice` is not coflasque over `Multiplicative (ZMod 2)`. -/
theorem not_isCoflasqueLattice_orderTwoSignLattice : ¬ orderTwoSignLattice.IsCoflasqueLattice :=
  fun h ↦ not_isZero_groupCohomology_one_orderTwoSign
    (isZero_groupCohomology_one_of_isCoflasqueLattice h)

/-- Lyndon's relation lattice `Rep.lyndonKleinFourLattice` is an integral lattice. -/
theorem lyndonKleinFourLattice_isIntegralLattice : lyndonKleinFourLattice.IsIntegralLattice :=
  (isIntegralLattice_iff _).mpr ⟨inferInstance, inferInstance⟩

/-- Lyndon's relation lattice `Rep.lyndonKleinFourLattice` is a coflasque lattice. -/
theorem lyndonKleinFourLattice_isCoflasqueLattice : lyndonKleinFourLattice.IsCoflasqueLattice :=
  (isCoflasqueLattice_iff _).mpr
    ⟨lyndonKleinFourLattice_isIntegralLattice,
      isZero_groupCohomology_one_res_lyndonKleinFourLattice⟩

/-- Lyndon's relation lattice `Rep.lyndonKleinFourLattice` is not flasque over
`BiquadraticKleinFour`. -/
theorem not_isFlasqueLattice_lyndonKleinFourLattice : ¬ lyndonKleinFourLattice.IsFlasqueLattice :=
  fun h ↦ not_isZero_tateCohomology_negOne_lyndonKleinFourLattice
    (isZero_negOne_of_isFlasqueLattice h)

/-- Lyndon's relation lattice `Rep.lyndonKleinFourLattice` is not invertible over
`BiquadraticKleinFour`. -/
theorem not_isInvertibleLattice_lyndonKleinFourLattice :
    ¬ lyndonKleinFourLattice.IsInvertibleLattice :=
  fun hInv ↦ not_isFlasqueLattice_lyndonKleinFourLattice hInv.isFlasqueLattice

/-- The contragredient dual `Rep.lyndonKleinFourLattice.dual` is a flasque lattice. -/
theorem lyndonKleinFourLattice_dual_isFlasqueLattice :
    lyndonKleinFourLattice.dual.IsFlasqueLattice := lyndonKleinFourLattice_isCoflasqueLattice.dual

/-- The contragredient dual `Rep.lyndonKleinFourLattice.dual` is not coflasque over
`BiquadraticKleinFour`. -/
theorem not_isCoflasqueLattice_lyndonKleinFourLattice_dual :
    ¬ lyndonKleinFourLattice.dual.IsCoflasqueLattice :=
  fun hCof ↦ not_isFlasqueLattice_lyndonKleinFourLattice
    (lyndonKleinFourLattice_isIntegralLattice.isCoflasqueLattice_dual_iff.mp hCof)

/-- The contragredient dual `Rep.lyndonKleinFourLattice.dual` is not invertible over
`BiquadraticKleinFour`. -/
theorem not_isInvertibleLattice_lyndonKleinFourLattice_dual :
    ¬ lyndonKleinFourLattice.dual.IsInvertibleLattice :=
  fun hInv ↦ not_isCoflasqueLattice_lyndonKleinFourLattice_dual hInv.isCoflasqueLattice

/-- Dualizing `Rep.lyndonKleinFourSES` (`0 → R → ℤ[V₄]² → I_{V₄} → 0`) via `Rep.shortExact_dual`
and `Rep.chevalleyNormQuotientIsoAugmentationIdealDual` exhibits
`Rep.lyndonKleinFourLattice.dual` as the flasque cosyzygy in a flasque resolution of
`Rep.chevalleyNormQuotient BiquadraticKleinFour`. -/
theorem exists_flasqueResolution_chevalleyNormQuotient_kleinFour :
    ∃ S : ShortComplex (Rep ℤ BiquadraticKleinFour),
      IsFlasqueResolution (chevalleyNormQuotient BiquadraticKleinFour) S ∧
        S.X₃ = lyndonKleinFourLattice.dual := by
  have hAugInt := augmentationIdeal_isIntegralLattice BiquadraticKleinFour
  have : Module.Projective ℤ lyndonKleinFourSES.X₃ :=
    lyndonKleinFourSES_X₃ ▸ hAugInt.moduleProjective
  let eQ : chevalleyNormQuotient BiquadraticKleinFour ≅ lyndonKleinFourSES.X₃.dual :=
    chevalleyNormQuotientIsoAugmentationIdealDual BiquadraticKleinFour ≪≫
      eqToIso (congrArg Rep.dual lyndonKleinFourSES_X₃.symm)
  let S : ShortComplex (Rep ℤ BiquadraticKleinFour) :=
    ShortComplex.mk (eQ.hom ≫ Rep.dualMap lyndonKleinFourSES.g)
      (Rep.dualMap lyndonKleinFourSES.f ≫ eqToHom (congrArg Rep.dual lyndonKleinFourSES_X₁))
      (by rw [Category.assoc, ← Category.assoc (Rep.dualMap lyndonKleinFourSES.g),
        ← Rep.dualMap_comp, lyndonKleinFourSES.zero, Rep.dualMap_zero,
        Limits.zero_comp, Limits.comp_zero])
  let SDual := ShortComplex.mk (Rep.dualMap lyndonKleinFourSES.g)
    (Rep.dualMap lyndonKleinFourSES.f)
    (by rw [← Rep.dualMap_comp, lyndonKleinFourSES.zero, Rep.dualMap_zero])
  have hExS : S.ShortExact := ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := SDual) (S₂ := S) eQ.symm (Iso.refl _)
      (eqToIso (congrArg Rep.dual lyndonKleinFourSES_X₁))
      (by simp [S, SDual]) (by simp [S, SDual]))
    (Rep.shortExact_dual lyndonKleinFourSES_shortExact)
  have hPerm₂ : lyndonKleinFourSES.X₂.dual.IsPermutationLattice := by
    rw [lyndonKleinFourSES_X₂]
    exact ((isPermutationLattice_iff lyndonKleinFourFreeTerm).mpr
      exists_finite_mulAction_iso_lyndonKleinFourFreeTerm).dual
  exact ⟨S, (isFlasqueResolution_iff _ S).mpr
    ⟨hExS, rfl, hPerm₂, lyndonKleinFourLattice_dual_isFlasqueLattice⟩, rfl⟩

/-- `[Nontrivial]` separation witness: over `BiquadraticKleinFour`, there exists a nontrivial
rank-`5` integral lattice that is coflasque, not flasque, and not invertible. -/
theorem exists_nontrivial_coflasque_not_flasque :
    ∃ M : Rep ℤ BiquadraticKleinFour,
      Nontrivial M ∧ Module.finrank ℤ M = 5 ∧ M.IsCoflasqueLattice ∧ ¬ M.IsFlasqueLattice ∧
        ¬ M.IsInvertibleLattice :=
  ⟨lyndonKleinFourLattice, inferInstance, finrank_lyndonKleinFourLattice,
    lyndonKleinFourLattice_isCoflasqueLattice, not_isFlasqueLattice_lyndonKleinFourLattice,
    not_isInvertibleLattice_lyndonKleinFourLattice⟩

/-- `[Nontrivial]` dual separation witness: over `BiquadraticKleinFour`, there exists a
nontrivial rank-`5` integral lattice that is flasque, not coflasque, and not invertible. -/
theorem exists_nontrivial_flasque_not_coflasque :
    ∃ M : Rep ℤ BiquadraticKleinFour,
      Nontrivial M ∧ Module.finrank ℤ M = 5 ∧ M.IsFlasqueLattice ∧ ¬ M.IsCoflasqueLattice ∧
        ¬ M.IsInvertibleLattice := by
  have hInt := lyndonKleinFourLattice_isIntegralLattice.dual
  have := hInt.moduleFree; have := hInt.moduleFinite
  have hNt : Nontrivial lyndonKleinFourLattice.dual :=
    Module.nontrivial_of_finrank_pos (R := ℤ) (by rw [finrank_dual_lyndonKleinFourLattice]; omega)
  exact ⟨lyndonKleinFourLattice.dual, hNt, finrank_dual_lyndonKleinFourLattice,
    lyndonKleinFourLattice_dual_isFlasqueLattice,
    not_isCoflasqueLattice_lyndonKleinFourLattice_dual,
    not_isInvertibleLattice_lyndonKleinFourLattice_dual⟩

/-- `[Nontrivial]` positive and negative separation witnesses over `Multiplicative (ZMod 2)` for
`IsCohomologicallyTrivialLattice`, `IsFlasqueResolution`, `IsCoflasqueResolution`,
`IsPermutationSimilar`, and `IsStablyPermutationLattice`. -/
theorem exists_nontrivial_witnesses_flasque_hierarchy :
    let G₂ := Multiplicative (ZMod 2)
    (∃ M : Rep ℤ G₂, Nontrivial M ∧ M.IsCohomologicallyTrivialLattice) ∧
      (∃ M : Rep ℤ G₂, Nontrivial M ∧ ¬ M.IsCohomologicallyTrivialLattice) ∧
      (∃ M : Rep ℤ G₂, Nontrivial M ∧ (∃ S, IsFlasqueResolution M S) ∧
        (∃ S, ¬ IsFlasqueResolution M S)) ∧
      (∃ M : Rep ℤ G₂, Nontrivial M ∧ (∃ S, IsCoflasqueResolution M S) ∧
        (∃ S, ¬ IsCoflasqueResolution M S)) ∧
      (∃ M₁ M₂ : Rep.{0} ℤ G₂, Nontrivial M₁ ∧ Nontrivial M₂ ∧ IsPermutationSimilar M₁ M₁ ∧
        ¬ IsPermutationSimilar M₁ M₂) ∧
      (∃ M : Rep.{0} ℤ G₂, Nontrivial M ∧ M.IsStablyPermutationLattice) ∧
      (∃ M : Rep.{0} ℤ G₂, Nontrivial M ∧ ¬ M.IsStablyPermutationLattice) := by
  intro G₂
  have hRegInt : (Rep.leftRegular ℤ G₂).IsIntegralLattice := isIntegralLattice_ofMulAction G₂
  have hRegNt : Nontrivial (Rep.leftRegular ℤ G₂) :=
    have := hRegInt.moduleFree; have := hRegInt.moduleFinite
    Module.nontrivial_of_finrank_pos (R := ℤ)
      (by rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G₂ ℤ)]; decide)
  have hRegCT : (Rep.leftRegular ℤ G₂).IsCohomologicallyTrivialLattice :=
    (isCohomologicallyTrivialLattice_iff _).mpr
      ⟨hRegInt, fun H _ n ↦ TauCeti.TateCohomology.isZero_res_leftRegular H n⟩
  have hSignNt : Nontrivial orderTwoSignLattice := inferInstanceAs (Nontrivial ℤ)
  have hTrivNt : Nontrivial (Rep.trivial ℤ G₂ ℤ) := inferInstanceAs (Nontrivial ℤ)
  let zeroS : ShortComplex (Rep ℤ G₂) :=
    ShortComplex.mk (0 : orderTwoSignLattice ⟶ orderTwoSignLattice)
      (0 : orderTwoSignLattice ⟶ orderTwoSignLattice) (by simp)
  have hNotFlasS : ¬ IsFlasqueResolution orderTwoSignLattice zeroS :=
    fun h ↦ not_isFlasqueLattice_orderTwoSignLattice h.2.2.2
  have hNotCoflasS : ¬ IsCoflasqueResolution orderTwoSignLattice zeroS :=
    fun h ↦ not_isCoflasqueLattice_orderTwoSignLattice h.2.2.2
  have hNotSim : ¬ IsPermutationSimilar orderTwoSignLattice (Rep.trivial ℤ G₂ ℤ) := by
    rintro ⟨P₁, P₂, _, hP₂, ⟨e⟩⟩
    exact not_isFlasqueLattice_orderTwoSignLattice
      (isInvertibleLattice_of_biprod_iso_isPermutationLattice
        (isPermutationLattice_trivial_int.biprod hP₂) e).isFlasqueLattice
  have hTrivStab : (Rep.trivial ℤ G₂ ℤ).IsStablyPermutationLattice :=
    ⟨isPermutationLattice_trivial_int.isIntegralLattice,
      Rep.trivial ℤ G₂ PUnit, Rep.trivial ℤ G₂ ℤ,
      isPermutationLattice_trivial_punit, isPermutationLattice_trivial_int,
      ⟨biprodTrivialPUnitRightIso _⟩⟩
  exact ⟨⟨Rep.leftRegular ℤ G₂, hRegNt, hRegCT⟩,
    ⟨orderTwoSignLattice, hSignNt, fun h ↦ not_isFlasqueLattice_orderTwoSignLattice
      h.isFlasqueLattice⟩,
    ⟨orderTwoSignLattice, hSignNt,
      orderTwoSignLattice_isIntegralLattice.exists_flasqueResolution, ⟨zeroS, hNotFlasS⟩⟩,
    ⟨orderTwoSignLattice, hSignNt,
      orderTwoSignLattice_isIntegralLattice.exists_coflasqueResolution, ⟨zeroS, hNotCoflasS⟩⟩,
    ⟨orderTwoSignLattice, Rep.trivial ℤ G₂ ℤ, hSignNt, hTrivNt,
      IsPermutationSimilar.refl _, hNotSim⟩,
    ⟨Rep.trivial ℤ G₂ ℤ, hTrivNt, hTrivStab⟩,
    ⟨orderTwoSignLattice, hSignNt, fun h ↦
      not_isFlasqueLattice_orderTwoSignLattice h.isInvertibleLattice.isFlasqueLattice⟩⟩
end OrderTwoAndKleinFour
end Rep
