module

public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra
public import PaperLib.RingTheory.FilteredAlgebra.Basic.Exhaustive
public import PaperLib.RingTheory.Poisson.AssociatedGraded.Basic
public import PaperLib.RingTheory.Poisson.AssociatedGraded.Semiclassical
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Filtered Quantizations and Filtered Poisson Deformations

This module develops the general algebraic theory of filtered quantizations and filtered Poisson
deformations of `ℕ`-graded commutative Poisson `R`-algebras `(A, 𝒜, B_P)` of homogeneous bracket
degree `-d` (`1 ≤ d`), built over `Algebra.Filtration`
(`PaperLib.RingTheory.Poisson.AssociatedGraded` and
`PaperLib.RingTheory.FilteredAlgebra.Basic.Exhaustive`).

All results are proved under standard Lean axioms.

## Main declarations

- `Algebra.Filtration.FilteredQuantization`, `Algebra.Filtration.FilteredQuantizationEquiv`,
  `Algebra.Filtration.FilteredQuantization.Isomorphic`,
  `Algebra.Filtration.FilteredQuantization.isomorphic_equivalence`.
- `Algebra.Filtration.HasPoissonDegree`, `Algebra.Filtration.gradedPoissonBracket`,
  `Algebra.Filtration.isPoissonBracket_gradedPoissonBracket`,
  `Algebra.Filtration.isGradedPoissonBracket_gradedPoissonBracket`,
  `Algebra.Filtration.isPoissonAlgHom_mapAssociatedGraded_of_isPoissonAlgHom`,
  `Algebra.Filtration.FilteredPoissonDeformation`,
  `Algebra.Filtration.FilteredPoissonDeformationEquiv`,
  `Algebra.Filtration.FilteredPoissonDeformation.Isomorphic`,
  `Algebra.Filtration.FilteredPoissonDeformation.isomorphic_equivalence`.
- `Algebra.Filtration.gradedFiltration`,
  `Algebra.Filtration.associatedGradedGradedFiltrationEquiv`,
  `Algebra.Filtration.FilteredQuantization.ofGradedAlgebra`,
  `Algebra.Filtration.FilteredPoissonDeformation.ofGradedAlgebra`,
  `Algebra.Filtration.nonempty_filteredQuantization_mvPolynomial`,
  `Algebra.Filtration.nonempty_filteredPoissonDeformation_mvPolynomial`.
-/

public section

open scoped DirectSum

namespace Algebra.Filtration

section InternalHelpers

variable {R A B C : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]
  [Ring B] [_root_.Algebra R B] [Ring C] [_root_.Algebra R C]

@[elab_as_elim]
private lemma symbol_induction {F : ℕ → Submodule R A} {motive : AssociatedGraded F → Prop}
    (u : AssociatedGraded F) (zero : motive 0)
    (of : ∀ (n : ℕ) (x : F n), motive (symbol F n x))
    (add : ∀ u v, motive u → motive v → motive (u + v)) : motive u := by
  induction u using DirectSum.induction_on with
  | zero => exact zero
  | of n a => obtain ⟨x, rfl⟩ := principalSymbol_surjective F n a; exact of n x
  | add _ _ ih₁ ih₂ => exact add _ _ ih₁ ih₂

private lemma symbol_congr_deg {F : ℕ → Submodule R A} {m n : ℕ} (h : m = n) {a b : A}
    (ha : a ∈ F m) (hb : b ∈ F n) (hab : a = b) : symbol F m ⟨a, ha⟩ = symbol F n ⟨b, hb⟩ := by
  subst h; subst hab; rfl

private lemma mapAssociatedGraded_comp_symm {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B}
    [IsRingFiltration FA (prev FA)] [IsRingFiltration FB (prev FB)] (e : A ≃ₐ[R] B)
    (he : IsFilteredAlgHom FA FB e.toAlgHom) (hes : IsFilteredAlgHom FB FA e.symm.toAlgHom)
    (y : AssociatedGraded FB) :
    mapAssociatedGraded he (mapAssociatedGraded hes y) = y := by
  refine symbol_induction y (by simp) (fun n b ↦ ?_)
    (fun _ _ ih₁ ih₂ ↦ by rw [map_add, map_add, ih₁, ih₂])
  rw [mapAssociatedGraded_symbol, mapAssociatedGraded_symbol]
  exact congrArg (symbol FB n) (Subtype.ext (e.apply_symm_apply b.1))

private lemma mapAssociatedGraded_trans_apply {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B}
    {FC : ℕ → Submodule R C} [IsRingFiltration FA (prev FA)] [IsRingFiltration FB (prev FB)]
    [IsRingFiltration FC (prev FC)] (e₁ : A ≃ₐ[R] B) (e₂ : B ≃ₐ[R] C)
    (h₁ : IsFilteredAlgHom FA FB e₁.toAlgHom) (h₂ : IsFilteredAlgHom FB FC e₂.toAlgHom)
    (h₁₂ : IsFilteredAlgHom FA FC (e₁.trans e₂).toAlgHom) (x : AssociatedGraded FA) :
    mapAssociatedGraded h₁₂ x = mapAssociatedGraded h₂ (mapAssociatedGraded h₁ x) := by
  refine symbol_induction x (by simp) (fun n a ↦ ?_)
    (fun _ _ ih₁ ih₂ ↦ by rw [map_add, map_add, map_add, ih₁, ih₂])
  rw [mapAssociatedGraded_symbol, mapAssociatedGraded_symbol, mapAssociatedGraded_symbol]
  rfl

end InternalHelpers

/-! ### Section 1: Filtered quantizations and their equivalences -/

section FilteredQuantization

universe u v w w₁ w₂ w₃

/-- A **filtered quantization** of a `ℕ`-graded commutative Poisson `R`-algebra `(A, 𝒜, B_P)` of
bracket degree `-d` (`1 ≤ d`): an associative `R`-algebra `Carrier` with an exhaustive increasing
`ℕ`-filtration `filtration` of commutator degree `d` and a graded Poisson `R`-algebra isomorphism
`iso : AssociatedGraded filtration ≃ₐ[R] A` intertwining `semiclassicalBracket` with `B_P`. -/
structure FilteredQuantization (R : Type u) (A : Type v) [CommRing R] [CommRing A]
    [_root_.Algebra R A] (𝒜 : ℕ → Submodule R A) [DirectSum.Decomposition 𝒜]
    (B_P : A →ₗ[R] A →ₗ[R] A) (d : ℕ) : Type (max u v (w + 1)) where
  /-- Underlying carrier type of the quantized associative algebra. -/
  Carrier : Type w
  /-- Associative ring structure on the carrier. -/
  ring : Ring Carrier
  /-- `R`-algebra structure on the carrier. -/
  algebra : _root_.Algebra R Carrier
  /-- Increasing `ℕ`-filtration on the carrier. -/
  filtration : ℕ → Submodule R Carrier
  /-- Ring filtration axiom with preceding step `prev filtration`. -/
  isRingFiltration : IsRingFiltration filtration (prev filtration)
  /-- Exhaustivity of the filtration. -/
  isExhaustive : IsExhaustive filtration
  /-- Commutator degree `d` condition. -/
  hasCommutatorDegree : HasCommutatorDegree filtration d
  /-- Associated graded `R`-algebra isomorphism onto `A`. -/
  iso : AssociatedGraded filtration ≃ₐ[R] A
  /-- Degree-`n` graded pieces map into `𝒜 n`. -/
  iso_graded : ∀ (n : ℕ) (x : GradedPiece filtration n),
    iso (DirectSum.lof R ℕ (GradedPiece filtration) n x) ∈ 𝒜 n
  /-- `iso` intertwines the semiclassical bracket with `B_P`. -/
  iso_poisson :
    @LinearMap.IsPoissonAlgHom R _ (AssociatedGraded filtration) A
      hasCommutatorDegree.commRingAssociatedGraded inferInstance _ _
      (semiclassicalBracket hasCommutatorDegree) B_P iso.toAlgHom

namespace FilteredQuantization

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [_root_.Algebra R A]
  {𝒜 : ℕ → Submodule R A} [DirectSum.Decomposition 𝒜] {B_P : A →ₗ[R] A →ₗ[R] A} {d : ℕ}

/-- Ring instance on the carrier of a filtered quantization. -/
instance instRing (Q : FilteredQuantization.{u, v, w} R A 𝒜 B_P d) : Ring Q.Carrier := Q.ring

/-- `R`-algebra instance on the carrier of a filtered quantization. -/
instance instAlgebra (Q : FilteredQuantization.{u, v, w} R A 𝒜 B_P d) :
    _root_.Algebra R Q.Carrier := Q.algebra

/-- Ring-filtration instance on the filtration of a filtered quantization. -/
instance instIsRingFiltration (Q : FilteredQuantization.{u, v, w} R A 𝒜 B_P d) :
    IsRingFiltration Q.filtration (prev Q.filtration) := Q.isRingFiltration

/-- Exhaustivity instance on the filtration of a filtered quantization. -/
instance instIsExhaustive (Q : FilteredQuantization.{u, v, w} R A 𝒜 B_P d) :
    IsExhaustive Q.filtration := Q.isExhaustive

/-- Almost-commutativity instance on the filtration of a filtered quantization. -/
instance instIsAlmostCommutative (Q : FilteredQuantization.{u, v, w} R A 𝒜 B_P d) :
    IsAlmostCommutative Q.filtration := Q.hasCommutatorDegree.isAlmostCommutative

/-- Positivity `1 ≤ d` of the quantization degree. -/
theorem one_le_degree (Q : FilteredQuantization.{u, v, w} R A 𝒜 B_P d) : 1 ≤ d :=
  Q.hasCommutatorDegree.one_le

/-- `Q.iso` sends homogeneous symbols of degree `n` into `𝒜 n`. -/
theorem iso_symbol_mem (Q : FilteredQuantization.{u, v, w} R A 𝒜 B_P d) (n : ℕ)
    (x : Q.filtration n) : Q.iso (symbol Q.filtration n x) ∈ 𝒜 n :=
  Q.iso_graded n (principalSymbol Q.filtration n x)

/-- `Q.iso` intertwines `semiclassicalBracket` with `B_P`. -/
@[simp, grind =]
theorem iso_semiclassicalBracket (Q : FilteredQuantization.{u, v, w} R A 𝒜 B_P d)
    (x y : AssociatedGraded Q.filtration) :
    Q.iso (semiclassicalBracket Q.hasCommutatorDegree x y) = B_P (Q.iso x) (Q.iso y) :=
  (@LinearMap.isPoissonAlgHom_iff R _ (AssociatedGraded Q.filtration) A
    Q.hasCommutatorDegree.commRingAssociatedGraded inferInstance _ _
    (semiclassicalBracket Q.hasCommutatorDegree) B_P Q.iso.toAlgHom).mp Q.iso_poisson x y

/-- If `(A, 𝒜, B_P)` admits a filtered quantization of degree `d`, then `B_P` is a Poisson bracket
on `A`. -/
theorem isPoissonBracket (Q : FilteredQuantization.{u, v, w} R A 𝒜 B_P d) :
    B_P.IsPoissonBracket := by
  have hsc := isPoissonBracket_semiclassicalBracket Q.hasCommutatorDegree
  rw [LinearMap.isPoissonBracket_iff] at hsc ⊢
  refine ⟨fun f ↦ ?_, fun f g h ↦ ?_, fun f g h ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Q.iso.surjective f
    rw [← Q.iso_semiclassicalBracket, hsc.1 x, map_zero]
  · obtain ⟨x, rfl⟩ := Q.iso.surjective f
    obtain ⟨y, rfl⟩ := Q.iso.surjective g
    obtain ⟨z, rfl⟩ := Q.iso.surjective h
    simp only [← Q.iso_semiclassicalBracket, ← map_add, hsc.2.1 x y z, map_zero]
  · obtain ⟨x, rfl⟩ := Q.iso.surjective f
    obtain ⟨y, rfl⟩ := Q.iso.surjective g
    obtain ⟨z, rfl⟩ := Q.iso.surjective h
    simp only [← map_mul, ← Q.iso_semiclassicalBracket, ← map_add, hsc.2.2 x y z]

end FilteredQuantization

/-- An **equivalence of filtered quantizations** between `Q₁` and `Q₂`: a filtered `R`-algebra
isomorphism with filtered inverse intertwining `Q₁.iso` and `Q₂.iso` on associated graded
algebras. -/
structure FilteredQuantizationEquiv {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    [_root_.Algebra R A] {𝒜 : ℕ → Submodule R A} [DirectSum.Decomposition 𝒜]
    {B_P : A →ₗ[R] A →ₗ[R] A} {d : ℕ}
    (Q₁ : FilteredQuantization.{u, v, w₁} R A 𝒜 B_P d)
    (Q₂ : FilteredQuantization.{u, v, w₂} R A 𝒜 B_P d) : Type (max u v w₁ w₂) where
  /-- Underlying `R`-algebra equivalence between quantization carriers. -/
  toAlgEquiv : Q₁.Carrier ≃ₐ[R] Q₂.Carrier
  /-- Forward filtration preservation. -/
  isFiltered_toAlgHom : IsFilteredAlgHom Q₁.filtration Q₂.filtration toAlgEquiv.toAlgHom
  /-- Inverse filtration preservation. -/
  isFiltered_symm_toAlgHom : IsFilteredAlgHom Q₂.filtration Q₁.filtration toAlgEquiv.symm.toAlgHom
  /-- Compatibility with the associated graded identifications onto `A`. -/
  iso_comp_mapAssociatedGraded : ∀ x : AssociatedGraded Q₁.filtration,
    Q₂.iso (mapAssociatedGraded isFiltered_toAlgHom x) = Q₁.iso x

namespace FilteredQuantizationEquiv

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [_root_.Algebra R A]
  {𝒜 : ℕ → Submodule R A} [DirectSum.Decomposition 𝒜] {B_P : A →ₗ[R] A →ₗ[R] A} {d : ℕ}
  {Q₁ : FilteredQuantization.{u, v, w₁} R A 𝒜 B_P d}
  {Q₂ : FilteredQuantization.{u, v, w₂} R A 𝒜 B_P d}
  {Q₃ : FilteredQuantization.{u, v, w₃} R A 𝒜 B_P d}

/-- Extensionality for `FilteredQuantizationEquiv`. -/
@[ext]
theorem ext {e₁ e₂ : FilteredQuantizationEquiv Q₁ Q₂}
    (h : ∀ x : Q₁.Carrier, e₁.toAlgEquiv x = e₂.toAlgEquiv x) : e₁ = e₂ := by
  cases e₁; cases e₂; congr; exact AlgEquiv.ext h

/-- The underlying morphism of a `FilteredQuantizationEquiv` is strictly degree-preserving. -/
theorem isStrict (e : FilteredQuantizationEquiv Q₁ Q₂) :
    IsStrictAlgHom Q₁.filtration Q₂.filtration e.toAlgEquiv.toAlgHom := by
  rw [isStrictAlgHom_iff]
  intro n a
  refine ⟨fun ha ↦ ?_, fun ha ↦ (isFilteredAlgHom_iff _ _ _).mp e.isFiltered_toAlgHom n ha⟩
  simpa using (isFilteredAlgHom_iff _ _ _).mp e.isFiltered_symm_toAlgHom n ha

/-- Reflexivity of `FilteredQuantizationEquiv`. -/
def refl (Q : FilteredQuantization.{u, v, w} R A 𝒜 B_P d) : FilteredQuantizationEquiv Q Q where
  toAlgEquiv := AlgEquiv.refl
  isFiltered_toAlgHom := isFilteredAlgHom_id Q.filtration
  isFiltered_symm_toAlgHom := isFilteredAlgHom_id Q.filtration
  iso_comp_mapAssociatedGraded x := by
    change Q.iso (mapAssociatedGraded (isFilteredAlgHom_id Q.filtration) x) = Q.iso x
    rw [mapAssociatedGraded_id, AlgHom.id_apply]

/-- The underlying equivalence of `FilteredQuantizationEquiv.refl` is `AlgEquiv.refl`. -/
@[simp, grind =]
theorem refl_toAlgEquiv (Q : FilteredQuantization.{u, v, w} R A 𝒜 B_P d) :
    (refl Q).toAlgEquiv = AlgEquiv.refl := by rfl

/-- Symmetry (inverse) of `FilteredQuantizationEquiv`. -/
def symm (e : FilteredQuantizationEquiv Q₁ Q₂) : FilteredQuantizationEquiv Q₂ Q₁ where
  toAlgEquiv := e.toAlgEquiv.symm
  isFiltered_toAlgHom := e.isFiltered_symm_toAlgHom
  isFiltered_symm_toAlgHom := e.isFiltered_toAlgHom
  iso_comp_mapAssociatedGraded y := by
    rw [← e.iso_comp_mapAssociatedGraded (mapAssociatedGraded e.isFiltered_symm_toAlgHom y),
      mapAssociatedGraded_comp_symm e.toAlgEquiv e.isFiltered_toAlgHom e.isFiltered_symm_toAlgHom y]

/-- The underlying equivalence of `e.symm` is `e.toAlgEquiv.symm`. -/
@[simp, grind =]
theorem symm_toAlgEquiv (e : FilteredQuantizationEquiv Q₁ Q₂) :
    e.symm.toAlgEquiv = e.toAlgEquiv.symm := by rfl

/-- Transitivity (composition) of `FilteredQuantizationEquiv`. -/
def trans (e₁ : FilteredQuantizationEquiv Q₁ Q₂) (e₂ : FilteredQuantizationEquiv Q₂ Q₃) :
    FilteredQuantizationEquiv Q₁ Q₃ where
  toAlgEquiv := e₁.toAlgEquiv.trans e₂.toAlgEquiv
  isFiltered_toAlgHom := (isFilteredAlgHom_iff _ _ _).mpr fun n a ha ↦
    (isFilteredAlgHom_iff _ _ _).mp e₂.isFiltered_toAlgHom n
      ((isFilteredAlgHom_iff _ _ _).mp e₁.isFiltered_toAlgHom n ha)
  isFiltered_symm_toAlgHom := (isFilteredAlgHom_iff _ _ _).mpr fun n c hc ↦
    (isFilteredAlgHom_iff _ _ _).mp e₁.isFiltered_symm_toAlgHom n
      ((isFilteredAlgHom_iff _ _ _).mp e₂.isFiltered_symm_toAlgHom n hc)
  iso_comp_mapAssociatedGraded x := by
    rw [mapAssociatedGraded_trans_apply e₁.toAlgEquiv e₂.toAlgEquiv e₁.isFiltered_toAlgHom
      e₂.isFiltered_toAlgHom _ x, e₂.iso_comp_mapAssociatedGraded, e₁.iso_comp_mapAssociatedGraded]

/-- The underlying equivalence of `e₁.trans e₂` is `e₁.toAlgEquiv.trans e₂.toAlgEquiv`. -/
@[simp, grind =]
theorem trans_toAlgEquiv (e₁ : FilteredQuantizationEquiv Q₁ Q₂)
    (e₂ : FilteredQuantizationEquiv Q₂ Q₃) :
    (e₁.trans e₂).toAlgEquiv = e₁.toAlgEquiv.trans e₂.toAlgEquiv := by rfl

/-- Involution of `FilteredQuantizationEquiv.symm`. -/
@[simp]
theorem symm_symm (e : FilteredQuantizationEquiv Q₁ Q₂) : e.symm.symm = e := ext fun _ ↦ rfl

/-- Left unit law for `FilteredQuantizationEquiv.trans`. -/
@[simp]
theorem refl_trans (e : FilteredQuantizationEquiv Q₁ Q₂) : (refl Q₁).trans e = e := ext fun _ ↦ rfl

/-- Right unit law for `FilteredQuantizationEquiv.trans`. -/
@[simp]
theorem trans_refl (e : FilteredQuantizationEquiv Q₁ Q₂) : e.trans (refl Q₂) = e := ext fun _ ↦ rfl

end FilteredQuantizationEquiv

namespace FilteredQuantization

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [_root_.Algebra R A]
  {𝒜 : ℕ → Submodule R A} [DirectSum.Decomposition 𝒜] {B_P : A →ₗ[R] A →ₗ[R] A} {d : ℕ}

/-- Two filtered quantizations `Q₁` and `Q₂` are isomorphic if there exists a
`FilteredQuantizationEquiv Q₁ Q₂`. -/
def Isomorphic (Q₁ : FilteredQuantization.{u, v, w₁} R A 𝒜 B_P d)
    (Q₂ : FilteredQuantization.{u, v, w₂} R A 𝒜 B_P d) : Prop :=
  Nonempty (FilteredQuantizationEquiv Q₁ Q₂)

/-- Definitional unfolding of `FilteredQuantization.Isomorphic`. -/
theorem isomorphic_def (Q₁ : FilteredQuantization.{u, v, w₁} R A 𝒜 B_P d)
    (Q₂ : FilteredQuantization.{u, v, w₂} R A 𝒜 B_P d) :
    Isomorphic Q₁ Q₂ = Nonempty (FilteredQuantizationEquiv Q₁ Q₂) := by rfl

/-- Characterization of `FilteredQuantization.Isomorphic`. -/
@[simp, grind =]
theorem isomorphic_iff (Q₁ : FilteredQuantization.{u, v, w₁} R A 𝒜 B_P d)
    (Q₂ : FilteredQuantization.{u, v, w₂} R A 𝒜 B_P d) :
    Isomorphic Q₁ Q₂ ↔ Nonempty (FilteredQuantizationEquiv Q₁ Q₂) := Iff.rfl

/-- `FilteredQuantization.Isomorphic` is an equivalence relation in a fixed carrier universe. -/
theorem isomorphic_equivalence :
    Equivalence (Isomorphic.{u, v, w, w} (R := R) (A := A) (𝒜 := 𝒜) (B_P := B_P) (d := d)) where
  refl Q := ⟨FilteredQuantizationEquiv.refl Q⟩
  symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
  trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩

end FilteredQuantization

end FilteredQuantization

/-! ### Section 2: Filtered Poisson brackets and filtered Poisson deformations -/

section FilteredPoissonDeformation

universe u v w w₁ w₂ w₃

section GradedPoissonBracket

variable {R P P₂ : Type*} [CommRing R] [CommRing P] [_root_.Algebra R P]
  [CommRing P₂] [_root_.Algebra R P₂]

/-- An increasing `ℕ`-filtration `F` on a commutative `R`-algebra `P` has **Poisson degree** `d`
(`1 ≤ d`) for `B : P →ₗ[R] P →ₗ[R] P` if `B a b = 0` when `i + j < d` and
`B a b ∈ F (i + j - d)` when `d ≤ i + j` for `a ∈ F i`, `b ∈ F j`. -/
def HasPoissonDegree (F : ℕ → Submodule R P) (B : P →ₗ[R] P →ₗ[R] P) (d : ℕ) : Prop :=
  1 ≤ d ∧ ∀ ⦃i j : ℕ⦄ ⦃a b : P⦄, a ∈ F i → b ∈ F j →
    (i + j < d → B a b = 0) ∧ (d ≤ i + j → B a b ∈ F (i + j - d))

/-- Definitional unfolding of `HasPoissonDegree`. -/
theorem hasPoissonDegree_def (F : ℕ → Submodule R P) (B : P →ₗ[R] P →ₗ[R] P) (d : ℕ) :
    HasPoissonDegree F B d =
      (1 ≤ d ∧ ∀ ⦃i j : ℕ⦄ ⦃a b : P⦄, a ∈ F i → b ∈ F j →
        (i + j < d → B a b = 0) ∧ (d ≤ i + j → B a b ∈ F (i + j - d))) := by rfl

/-- Characterization of `HasPoissonDegree F B d`. -/
@[grind =]
theorem hasPoissonDegree_iff (F : ℕ → Submodule R P) (B : P →ₗ[R] P →ₗ[R] P) (d : ℕ) :
    HasPoissonDegree F B d ↔
      1 ≤ d ∧ ∀ ⦃i j : ℕ⦄ ⦃a b : P⦄, a ∈ F i → b ∈ F j →
        (i + j < d → B a b = 0) ∧ (d ≤ i + j → B a b ∈ F (i + j - d)) := Iff.rfl

/-- Positivity `1 ≤ d` of a Poisson degree. -/
theorem HasPoissonDegree.one_le {F : ℕ → Submodule R P} {B : P →ₗ[R] P →ₗ[R] P} {d : ℕ}
    (hd : HasPoissonDegree F B d) : 1 ≤ d := hd.1

/-- Vanishing `B a b = 0` below total filtration degree `d`. -/
theorem HasPoissonDegree.bracket_eq_zero_of_lt {F : ℕ → Submodule R P} {B : P →ₗ[R] P →ₗ[R] P}
    {d i j : ℕ} (hd : HasPoissonDegree F B d) {a b : P} (ha : a ∈ F i) (hb : b ∈ F j)
    (hij : i + j < d) : B a b = 0 := (hd.2 ha hb).1 hij

/-- Degree drop `B a b ∈ F (i + j - d)` at or above total filtration degree `d`. -/
theorem HasPoissonDegree.bracket_mem_of_le {F : ℕ → Submodule R P} {B : P →ₗ[R] P →ₗ[R] P}
    {d i j : ℕ} (hd : HasPoissonDegree F B d) {a b : P} (ha : a ∈ F i) (hb : b ∈ F j)
    (hij : d ≤ i + j) : B a b ∈ F (i + j - d) := (hd.2 ha hb).2 hij

private noncomputable def gradedPoissonPreBracket {F : ℕ → Submodule R P} {B : P →ₗ[R] P →ₗ[R] P}
    {d : ℕ} (hd : HasPoissonDegree F B d) (i j : ℕ) :
    F i →ₗ[R] F j →ₗ[R] AssociatedGraded F :=
  if hij : i + j < d then 0
  else
    { toFun := fun x ↦
        { toFun := fun y ↦ symbol F (i + j - d)
            ⟨B x.1 y.1, hd.bracket_mem_of_le x.2 y.2 (Nat.le_of_not_lt hij)⟩
          map_add' := fun y₁ y₂ ↦ by
            rw [← map_add]; exact congrArg (symbol F (i + j - d)) (Subtype.ext (map_add _ _ _))
          map_smul' := fun r y ↦ by
            rw [← map_smul]; exact congrArg (symbol F (i + j - d)) (Subtype.ext (map_smul _ _ _)) }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, ← map_add]
        exact congrArg (symbol F (i + j - d)) (Subtype.ext (by simp))
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, ← map_smul]
        exact congrArg (symbol F (i + j - d)) (Subtype.ext (by simp)) }

private lemma bracket_mem_prev_left {F : ℕ → Submodule R P} {B : P →ₗ[R] P →ₗ[R] P} {d i j : ℕ}
    (hd : HasPoissonDegree F B d) {a b : P} (ha : a ∈ prev F i) (hb : b ∈ F j) (hij : d ≤ i + j) :
    B a b ∈ prev F (i + j - d) := by
  cases i with
  | zero => rw [prev_zero, Submodule.mem_bot] at ha; simp [ha]
  | succ i =>
    rw [prev_succ] at ha
    by_cases hlt : i + j < d
    · rw [hd.bracket_eq_zero_of_lt ha hb hlt]; exact zero_mem _
    · have hsub : i + 1 + j - d = (i + j - d) + 1 := by omega
      rw [hsub, prev_succ]; exact hd.bracket_mem_of_le ha hb (Nat.le_of_not_lt hlt)

private lemma gradedPoissonPreBracket_ker_left {F : ℕ → Submodule R P} {B : P →ₗ[R] P →ₗ[R] P}
    {d : ℕ} (hd : HasPoissonDegree F B d) (i j : ℕ) :
    (prev F i).comap (F i).subtype ≤ (gradedPoissonPreBracket hd i j).ker :=
  fun x hx ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun y ↦ by
    rw [gradedPoissonPreBracket]; split_ifs with hij
    · rfl
    · simpa only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, symbol_eq_zero_iff,
        Submodule.subtype_apply] using bracket_mem_prev_left hd hx y.2 (Nat.le_of_not_lt hij)

private lemma gradedPoissonPreBracket_ker_right {F : ℕ → Submodule R P} {B : P →ₗ[R] P →ₗ[R] P}
    {d : ℕ} (hB : B.IsPoissonBracket) (hd : HasPoissonDegree F B d) (i j : ℕ) :
    (prev F j).comap (F j).subtype ≤ (gradedPoissonPreBracket hd i j).flip.ker :=
  fun y hy ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun x ↦ by
    rw [LinearMap.flip_apply, gradedPoissonPreBracket]; split_ifs with hij
    · rfl
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, symbol_eq_zero_iff]
      change B x.1 y.1 ∈ prev F (i + j - d)
      rw [hB.skew x.1 y.1, neg_mem_iff, Nat.add_comm i j]
      exact bracket_mem_prev_left hd hy x.2 (by omega)

/-- Homogeneous degree-`-d` graded Poisson bracket on graded pieces. -/
noncomputable def gradedPoissonHomogeneous {F : ℕ → Submodule R P} {B : P →ₗ[R] P →ₗ[R] P} {d : ℕ}
    (hB : B.IsPoissonBracket) (hd : HasPoissonDegree F B d) (i j : ℕ) :
    GradedPiece F i →ₗ[R] GradedPiece F j →ₗ[R] AssociatedGraded F :=
  LinearMap.liftQ₂ (R := R) (R₂ := R) (S := R) (S₂ := R)
    ((prev F i).comap (F i).subtype) ((prev F j).comap (F j).subtype)
    (gradedPoissonPreBracket hd i j)
    (gradedPoissonPreBracket_ker_left hd i j) (gradedPoissonPreBracket_ker_right hB hd i j)

/-- Evaluation of `gradedPoissonHomogeneous` on principal symbols. -/
theorem gradedPoissonHomogeneous_principalSymbol {F : ℕ → Submodule R P} {B : P →ₗ[R] P →ₗ[R] P}
    {d : ℕ} (hB : B.IsPoissonBracket) (hd : HasPoissonDegree F B d) {i j : ℕ}
    (x : F i) (y : F j) :
    gradedPoissonHomogeneous hB hd i j (principalSymbol F i x) (principalSymbol F j y) =
      if hij : i + j < d then 0
      else symbol F (i + j - d)
        ⟨B x.1 y.1, hd.bracket_mem_of_le x.2 y.2 (Nat.le_of_not_lt hij)⟩ := by
  simp [gradedPoissonHomogeneous, gradedPoissonPreBracket, principalSymbol_def]
  split_ifs <;> rfl

/-- Unfolding characterization of `gradedPoissonHomogeneous` on principal symbols. -/
theorem gradedPoissonHomogeneous_def {F : ℕ → Submodule R P} {B : P →ₗ[R] P →ₗ[R] P}
    {d : ℕ} (hB : B.IsPoissonBracket) (hd : HasPoissonDegree F B d) {i j : ℕ}
    (x : F i) (y : F j) :
    gradedPoissonHomogeneous hB hd i j (principalSymbol F i x) (principalSymbol F j y) =
      if hij : i + j < d then 0
      else symbol F (i + j - d)
        ⟨B x.1 y.1, hd.bracket_mem_of_le x.2 y.2 (Nat.le_of_not_lt hij)⟩ :=
  gradedPoissonHomogeneous_principalSymbol hB hd x y

/-- Associated graded `R`-bilinear Poisson bracket of homogeneous degree `-d` induced by a filtered
Poisson bracket `(P, F, B)` with `HasPoissonDegree F B d`. -/
noncomputable def gradedPoissonBracket {F : ℕ → Submodule R P} {B : P →ₗ[R] P →ₗ[R] P} {d : ℕ}
    (hB : B.IsPoissonBracket) (hd : HasPoissonDegree F B d) :
    AssociatedGraded F →ₗ[R] AssociatedGraded F →ₗ[R] AssociatedGraded F :=
  DirectSum.toModule R ℕ _ fun i ↦
    (DirectSum.toModule R ℕ _ fun j ↦ (gradedPoissonHomogeneous hB hd i j).flip).flip

/-- Evaluation of `gradedPoissonBracket hB hd` on homogeneous `DirectSum.lof` elements. -/
theorem gradedPoissonBracket_def {F : ℕ → Submodule R P} {B : P →ₗ[R] P →ₗ[R] P} {d : ℕ}
    (hB : B.IsPoissonBracket) (hd : HasPoissonDegree F B d) (i j : ℕ)
    (u : GradedPiece F i) (v : GradedPiece F j) :
    gradedPoissonBracket hB hd (DirectSum.lof R ℕ (GradedPiece F) i u)
        (DirectSum.lof R ℕ (GradedPiece F) j v) =
      gradedPoissonHomogeneous hB hd i j u v := by
  simp [gradedPoissonBracket]

/-- Piecewise symbol formula for `Algebra.Filtration.gradedPoissonBracket`. -/
theorem gradedPoissonBracket_symbol {F : ℕ → Submodule R P} {B : P →ₗ[R] P →ₗ[R] P} {d i j : ℕ}
    (hB : B.IsPoissonBracket) (hd : HasPoissonDegree F B d) (x : F i) (y : F j) :
    gradedPoissonBracket hB hd (symbol F i x) (symbol F j y) =
      if hij : i + j < d then 0
      else symbol F (i + j - d)
        ⟨B x.1 y.1, hd.bracket_mem_of_le x.2 y.2 (Nat.le_of_not_lt hij)⟩ := by
  rw [symbol_def, symbol_def, LinearMap.comp_apply, LinearMap.comp_apply,
    gradedPoissonBracket_def, gradedPoissonHomogeneous]
  change (gradedPoissonPreBracket hd i j).liftQ₂ _ _ _ _ (Submodule.Quotient.mk x)
    (Submodule.Quotient.mk y) = _
  rw [LinearMap.liftQ₂_mk, gradedPoissonPreBracket]; split_ifs <;> rfl

/-- When `i + j < d`, `gradedPoissonBracket hB hd` vanishes on `symbol F i x` and `symbol F j y`. -/
@[simp, grind =]
theorem gradedPoissonBracket_symbol_of_lt {F : ℕ → Submodule R P} {B : P →ₗ[R] P →ₗ[R] P}
    {d i j : ℕ} (hB : B.IsPoissonBracket) (hd : HasPoissonDegree F B d) (x : F i) (y : F j)
    (hij : i + j < d) : gradedPoissonBracket hB hd (symbol F i x) (symbol F j y) = 0 := by
  rw [gradedPoissonBracket_symbol]; simp [hij]

/-- When `d ≤ i + j`, `gradedPoissonBracket hB hd` sends `symbol F i x` and `symbol F j y` to the
degree-`(i + j - d)` symbol of `B x y`. -/
@[simp, grind =]
theorem gradedPoissonBracket_symbol_of_le {F : ℕ → Submodule R P} {B : P →ₗ[R] P →ₗ[R] P}
    {d i j : ℕ} (hB : B.IsPoissonBracket) (hd : HasPoissonDegree F B d) (x : F i) (y : F j)
    (hij : d ≤ i + j) :
    gradedPoissonBracket hB hd (symbol F i x) (symbol F j y) =
      symbol F (i + j - d) ⟨B x.1 y.1, hd.bracket_mem_of_le x.2 y.2 hij⟩ := by
  have hnot : ¬ i + j < d := not_lt_of_ge hij
  rw [gradedPoissonBracket_symbol]; simp [hnot]

private lemma apply_gradedPoissonBracket_symbol {F : ℕ → Submodule R P} {B : P →ₗ[R] P →ₗ[R] P}
    {d i j m : ℕ} (hB : B.IsPoissonBracket) (hd : HasPoissonDegree F B d) (x : F i) (y : F j)
    {gP : P → P} {gG : AssociatedGraded F → AssociatedGraded F} (hgP0 : gP 0 = 0) (hgG0 : gG 0 = 0)
    (hmem : d ≤ i + j → gP (B x.1 y.1) ∈ F m)
    (heq : ∀ (hij : d ≤ i + j),
      gG (symbol F (i + j - d) ⟨B x.1 y.1, hd.bracket_mem_of_le x.2 y.2 hij⟩) =
        symbol F m ⟨gP (B x.1 y.1), hmem hij⟩) :
    ∃ h : gP (B x.1 y.1) ∈ F m,
      gG (gradedPoissonBracket hB hd (symbol F i x) (symbol F j y)) =
        symbol F m ⟨gP (B x.1 y.1), h⟩ := by
  by_cases hij : i + j < d
  · have h0 : gP (B x.1 y.1) = 0 := by rw [hd.bracket_eq_zero_of_lt x.2 y.2 hij, hgP0]
    refine ⟨by rw [h0]; exact zero_mem _, ?_⟩
    rw [gradedPoissonBracket_symbol_of_lt hB hd x y hij, hgG0]
    symm; rw [symbol_eq_zero_iff]; exact show gP (B x.1 y.1) ∈ _ by rw [h0]; exact zero_mem _
  · exact ⟨hmem (Nat.le_of_not_lt hij), by
      rw [gradedPoissonBracket_symbol_of_le hB hd x y (Nat.le_of_not_lt hij),
        heq (Nat.le_of_not_lt hij)]⟩

private lemma gradedPoissonBracket_skew {F : ℕ → Submodule R P} {B : P →ₗ[R] P →ₗ[R] P} {d : ℕ}
    (hB : B.IsPoissonBracket) (hd : HasPoissonDegree F B d) (u v : AssociatedGraded F) :
    gradedPoissonBracket hB hd u v + gradedPoissonBracket hB hd v u = 0 := by
  refine symbol_induction u (by simp) (fun i x ↦ symbol_induction v (by simp) (fun j y ↦ ?_)
    (fun _ _ ih₁ ih₂ ↦ by
      simp only [map_add, LinearMap.add_apply]; rw [add_add_add_comm, ih₁, ih₂, add_zero]))
    (fun _ _ ih₁ ih₂ ↦ by
      simp only [map_add, LinearMap.add_apply]; rw [add_add_add_comm, ih₁, ih₂, add_zero])
  by_cases hij : i + j < d
  · rw [gradedPoissonBracket_symbol_of_lt hB hd x y hij,
      gradedPoissonBracket_symbol_of_lt hB hd y x (by omega), add_zero]
  · have hdeg : j + i - d = i + j - d := by omega
    rw [gradedPoissonBracket_symbol_of_le hB hd x y (Nat.le_of_not_lt hij),
      gradedPoissonBracket_symbol_of_le hB hd y x (by omega),
      symbol_congr_deg hdeg _ (hdeg ▸ hd.bracket_mem_of_le y.2 x.2 (by omega)) rfl,
      ← map_add, symbol_eq_zero_iff]
    have h0 : B x.1 y.1 + B y.1 x.1 = 0 := by rw [hB.skew x.1 y.1, neg_add_cancel]
    change B x.1 y.1 + B y.1 x.1 ∈ _; rw [h0]; exact zero_mem _

private lemma trilinear_jacobi_add {M : Type*} [AddCommGroup M] [Module R M]
    (B : M →ₗ[R] M →ₗ[R] M) (u₁ u₂ v w : M)
    (h₁ : B u₁ (B v w) + B v (B w u₁) + B w (B u₁ v) = 0)
    (h₂ : B u₂ (B v w) + B v (B w u₂) + B w (B u₂ v) = 0) :
    B (u₁ + u₂) (B v w) + B v (B w (u₁ + u₂)) + B w (B (u₁ + u₂) v) = 0 := by
  simp only [map_add, LinearMap.add_apply]
  calc _ = (B u₁ (B v w) + B v (B w u₁) + B w (B u₁ v)) +
      (B u₂ (B v w) + B v (B w u₂) + B w (B u₂ v)) := by abel
    _ = 0 := by rw [h₁, h₂, add_zero]

/-- `gradedPoissonBracket hB hd` is an algebraic Poisson bracket on `AssociatedGraded F`. -/
theorem isPoissonBracket_gradedPoissonBracket {F : ℕ → Submodule R P}
    [IsRingFiltration F (prev F)] {B : P →ₗ[R] P →ₗ[R] P} {d : ℕ}
    (hB : B.IsPoissonBracket) (hd : HasPoissonDegree F B d) :
    (gradedPoissonBracket hB hd).IsPoissonBracket := by
  let BG := gradedPoissonBracket hB hd
  have hcyc : ∀ p q r : AssociatedGraded F,
      BG p (BG q r) + BG q (BG r p) + BG r (BG p q) =
        BG q (BG r p) + BG r (BG p q) + BG p (BG q r) := fun _ _ _ ↦ by abel
  rw [LinearMap.isPoissonBracket_iff]
  refine ⟨fun u ↦ ?_, fun u v w ↦ ?_, fun u v w ↦ ?_⟩
  · refine symbol_induction u (by simp) (fun i x ↦ ?_) (fun u₁ u₂ ih₁ ih₂ ↦ ?_)
    · rw [gradedPoissonBracket_symbol]; split_ifs
      · rfl
      · rw [symbol_eq_zero_iff]; simp [hB.apply_self]
    · simp only [map_add, LinearMap.add_apply] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂, zero_add, add_zero, add_comm]; exact gradedPoissonBracket_skew hB hd u₁ u₂
  · refine symbol_induction u (by simp) (fun i x ↦ symbol_induction v (by simp)
      (fun j y ↦ symbol_induction w (by simp) (fun k z ↦ ?_)
        (fun w₁ w₂ ih₁ ih₂ ↦ by
          rw [hcyc, hcyc _ (w₁ + w₂) _]
          exact trilinear_jacobi_add BG w₁ w₂ _ _
            (by rw [← hcyc, ← hcyc]; exact ih₁) (by rw [← hcyc, ← hcyc]; exact ih₂)))
      (fun v₁ v₂ ih₁ ih₂ ↦ by
        rw [hcyc _ (v₁ + v₂) w]
        exact trilinear_jacobi_add BG v₁ v₂ w _ (hcyc _ v₁ w ▸ ih₁) (hcyc _ v₂ w ▸ ih₂)))
      (fun u₁ u₂ ih₁ ih₂ ↦ trilinear_jacobi_add BG u₁ u₂ v w ih₁ ih₂)
    by_cases h2 : i + j + k < 2 * d
    · have hterm : ∀ {m₁ m₂ m₃ : ℕ} (p : F m₁) (q : F m₂) (r : F m₃), m₁ + m₂ + m₃ < 2 * d →
          BG (symbol F m₁ p) (BG (symbol F m₂ q) (symbol F m₃ r)) = 0 := by
        intro m₁ m₂ m₃ p q r hlt
        by_cases hqr : m₂ + m₃ < d
        · rw [gradedPoissonBracket_symbol_of_lt hB hd q r hqr, map_zero]
        · rw [gradedPoissonBracket_symbol_of_le hB hd q r (Nat.le_of_not_lt hqr),
            gradedPoissonBracket_symbol_of_lt hB hd p _ (by omega)]
      rw [hterm x y z h2, hterm y z x (by omega), hterm z x y (by omega), add_zero, add_zero]
    · have hiter : ∀ {m₁ m₂ m₃ : ℕ} (p : F m₁) (q : F m₂) (r : F m₃),
          m₁ + m₂ + m₃ = i + j + k →
          ∃ h : B p.1 (B q.1 r.1) ∈ F (i + j + k - 2 * d),
            BG (symbol F m₁ p) (BG (symbol F m₂ q) (symbol F m₃ r)) =
              symbol F (i + j + k - 2 * d) ⟨_, h⟩ := fun {m₁ m₂ m₃} p q r hsum ↦
        apply_gradedPoissonBracket_symbol hB hd q r (gP := fun w ↦ B p.1 w)
          (gG := BG (symbol F m₁ p)) (map_zero _) (map_zero _)
          (fun hqr ↦ (by omega : m₁ + (m₂ + m₃ - d) - d = i + j + k - 2 * d) ▸
            hd.bracket_mem_of_le p.2 (hd.bracket_mem_of_le q.2 r.2 hqr) (by omega))
          (fun _ ↦ by
            rw [gradedPoissonBracket_symbol_of_le hB hd p _ (by omega)]
            exact symbol_congr_deg (by omega) _ _ rfl)
      obtain ⟨h₁, eq₁⟩ := hiter x y z rfl
      obtain ⟨h₂, eq₂⟩ := hiter y z x (by omega)
      obtain ⟨h₃, eq₃⟩ := hiter z x y (by omega)
      rw [eq₁, eq₂, eq₃, ← map_add, ← map_add, symbol_eq_zero_iff]
      change B x.1 (B y.1 z.1) + B y.1 (B z.1 x.1) + B z.1 (B x.1 y.1) ∈ _
      rw [hB.jacobi x.1 y.1 z.1]; exact zero_mem _
  · refine symbol_induction u (by simp) (fun i x ↦ symbol_induction v (by simp)
      (fun j y ↦ symbol_induction w (by simp) (fun k z ↦ ?_)
        (fun _ _ ih₁ ih₂ ↦ by simp only [mul_add, map_add] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]; abel))
      (fun _ _ ih₁ ih₂ ↦ by simp only [add_mul, map_add] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]; abel))
      (fun _ _ ih₁ ih₂ ↦ by
        simp only [map_add, LinearMap.add_apply, add_mul, mul_add] at ih₁ ih₂ ⊢
        rw [ih₁, ih₂]; abel)
    rw [symbol_mul_symbol]
    by_cases hijk : i + j + k < d
    · rw [gradedPoissonBracket_symbol_of_lt hB hd x _ (by omega),
        gradedPoissonBracket_symbol_of_lt hB hd x y (by omega),
        gradedPoissonBracket_symbol_of_lt hB hd x z (by omega), zero_mul, mul_zero, add_zero]
    · obtain ⟨_, eq₁⟩ := apply_gradedPoissonBracket_symbol hB hd x y (gP := (· * z.1))
        (gG := (· * symbol F k z)) (zero_mul z.1) (zero_mul _)
        (fun hij ↦ (by omega : (i + j - d) + k = i + j + k - d) ▸
          SetLike.mul_mem_graded (hd.bracket_mem_of_le x.2 y.2 hij) z.2)
        (fun _ ↦ by rw [symbol_mul_symbol]; exact symbol_congr_deg (by omega) _ _ rfl)
      obtain ⟨_, eq₂⟩ := apply_gradedPoissonBracket_symbol hB hd x z (gP := (y.1 * ·))
        (gG := (symbol F j y * ·)) (mul_zero y.1) (mul_zero _)
        (fun hik ↦ (by omega : j + (i + k - d) = i + j + k - d) ▸
          SetLike.mul_mem_graded y.2 (hd.bracket_mem_of_le x.2 z.2 hik))
        (fun _ ↦ by rw [symbol_mul_symbol]; exact symbol_congr_deg (by omega) _ _ rfl)
      rw [eq₁, eq₂, ← map_add,
        gradedPoissonBracket_symbol_of_le hB hd x ⟨y.1 * z.1, SetLike.mul_mem_graded y.2 z.2⟩
          (by omega)]
      exact symbol_congr_deg (by omega) _ _ (hB.leibniz_right x.1 y.1 z.1)

/-- `gradedPoissonBracket hB hd` is a graded Poisson bracket of homogeneous degree `-d` on
`AssociatedGraded F`. -/
theorem isGradedPoissonBracket_gradedPoissonBracket {F : ℕ → Submodule R P}
    [IsRingFiltration F (prev F)] {B : P →ₗ[R] P →ₗ[R] P} {d : ℕ}
    (hB : B.IsPoissonBracket) (hd : HasPoissonDegree F B d) :
    LinearMap.IsGradedPoissonBracket (gradedPoissonBracket hB hd) d := by
  rw [LinearMap.isGradedPoissonBracket_iff]
  refine ⟨hd.one_le, isPoissonBracket_gradedPoissonBracket hB hd, fun i j u v ↦ ?_⟩
  obtain ⟨x, rfl⟩ := principalSymbol_surjective F i u
  obtain ⟨y, rfl⟩ := principalSymbol_surjective F j v
  simp only [lof_principalSymbol]
  refine ⟨fun hij ↦ gradedPoissonBracket_symbol_of_lt hB hd x y hij, fun hij ↦ ?_⟩
  rw [gradedPoissonBracket_symbol_of_le hB hd x y hij]
  exact ⟨principalSymbol F (i + j - d) ⟨B x.1 y.1, hd.bracket_mem_of_le x.2 y.2 hij⟩, rfl⟩

/-- Functoriality of `gradedPoissonBracket` along filtered Poisson algebra homomorphisms. -/
theorem isPoissonAlgHom_mapAssociatedGraded_of_isPoissonAlgHom {F₁ : ℕ → Submodule R P}
    {F₂ : ℕ → Submodule R P₂} [IsRingFiltration F₁ (prev F₁)] [IsRingFiltration F₂ (prev F₂)]
    {B₁ : P →ₗ[R] P →ₗ[R] P} {B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂} {d : ℕ}
    (hB₁ : B₁.IsPoissonBracket) (hB₂ : B₂.IsPoissonBracket)
    (hd₁ : HasPoissonDegree F₁ B₁ d) (hd₂ : HasPoissonDegree F₂ B₂ d)
    {φ : P →ₐ[R] P₂} (hφ : IsFilteredAlgHom F₁ F₂ φ) (hP : LinearMap.IsPoissonAlgHom B₁ B₂ φ) :
    LinearMap.IsPoissonAlgHom (gradedPoissonBracket hB₁ hd₁) (gradedPoissonBracket hB₂ hd₂)
      (mapAssociatedGraded hφ) := by
  rw [LinearMap.isPoissonAlgHom_iff]
  intro x y
  refine symbol_induction x (by simp) (fun i a ↦ symbol_induction y (by simp) (fun j b ↦ ?_)
    (fun _ _ ih₁ ih₂ ↦ by simp only [map_add, ih₁, ih₂]))
    (fun _ _ ih₁ ih₂ ↦ by simp only [map_add, LinearMap.add_apply, ih₁, ih₂])
  rw [mapAssociatedGraded_symbol, mapAssociatedGraded_symbol]
  by_cases hij : i + j < d
  · rw [gradedPoissonBracket_symbol_of_lt hB₁ hd₁ a b hij, map_zero,
      gradedPoissonBracket_symbol_of_lt hB₂ hd₂ _ _ hij]
  · have hle : d ≤ i + j := Nat.le_of_not_lt hij
    rw [gradedPoissonBracket_symbol_of_le hB₁ hd₁ a b hle, mapAssociatedGraded_symbol,
      gradedPoissonBracket_symbol_of_le hB₂ hd₂ _ _ hle]
    exact congrArg (symbol F₂ (i + j - d))
      (Subtype.ext ((LinearMap.isPoissonAlgHom_iff _ _ _).mp hP a.1 b.1))

end GradedPoissonBracket

/-- A **filtered Poisson deformation** of a `ℕ`-graded commutative Poisson `R`-algebra
`(A, 𝒜, B_P)` of bracket degree `-d` (`1 ≤ d`). -/
structure FilteredPoissonDeformation (R : Type u) (A : Type v) [CommRing R] [CommRing A]
    [_root_.Algebra R A] (𝒜 : ℕ → Submodule R A) [DirectSum.Decomposition 𝒜]
    (B_P : A →ₗ[R] A →ₗ[R] A) (d : ℕ) : Type (max u v (w + 1)) where
  /-- Underlying carrier type of the commutative Poisson algebra. -/
  Carrier : Type w
  /-- Commutative ring structure on the carrier. -/
  commRing : CommRing Carrier
  /-- `R`-algebra structure on the carrier. -/
  algebra : _root_.Algebra R Carrier
  /-- Poisson bracket on the carrier. -/
  bracket : Carrier →ₗ[R] Carrier →ₗ[R] Carrier
  /-- Proof that `bracket` is a Poisson bracket. -/
  isPoisson : bracket.IsPoissonBracket
  /-- Increasing `ℕ`-filtration on the carrier. -/
  filtration : ℕ → Submodule R Carrier
  /-- Ring filtration axiom with preceding step `prev filtration`. -/
  isRingFiltration : IsRingFiltration filtration (prev filtration)
  /-- Exhaustivity of the filtration. -/
  isExhaustive : IsExhaustive filtration
  /-- Poisson degree `d` condition. -/
  hasPoissonDegree : HasPoissonDegree filtration bracket d
  /-- Associated graded `R`-algebra isomorphism onto `A`. -/
  iso : AssociatedGraded filtration ≃ₐ[R] A
  /-- Degree-`n` graded pieces map into `𝒜 n`. -/
  iso_graded : ∀ (n : ℕ) (x : GradedPiece filtration n),
    iso (DirectSum.lof R ℕ (GradedPiece filtration) n x) ∈ 𝒜 n
  /-- `iso` intertwines `gradedPoissonBracket` with `B_P`. -/
  iso_poisson :
    LinearMap.IsPoissonAlgHom (gradedPoissonBracket isPoisson hasPoissonDegree) B_P iso.toAlgHom

namespace FilteredPoissonDeformation

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [_root_.Algebra R A]
  {𝒜 : ℕ → Submodule R A} [DirectSum.Decomposition 𝒜] {B_P : A →ₗ[R] A →ₗ[R] A} {d : ℕ}

/-- Commutative ring instance on the carrier of a filtered Poisson deformation. -/
instance instCommRing (D : FilteredPoissonDeformation.{u, v, w} R A 𝒜 B_P d) :
    CommRing D.Carrier := D.commRing

/-- `R`-algebra instance on the carrier of a filtered Poisson deformation. -/
instance instAlgebra (D : FilteredPoissonDeformation.{u, v, w} R A 𝒜 B_P d) :
    _root_.Algebra R D.Carrier := D.algebra

/-- Ring-filtration instance on the filtration of a filtered Poisson deformation. -/
instance instIsRingFiltration (D : FilteredPoissonDeformation.{u, v, w} R A 𝒜 B_P d) :
    IsRingFiltration D.filtration (prev D.filtration) := D.isRingFiltration

/-- Exhaustivity instance on the filtration of a filtered Poisson deformation. -/
instance instIsExhaustive (D : FilteredPoissonDeformation.{u, v, w} R A 𝒜 B_P d) :
    IsExhaustive D.filtration := D.isExhaustive

/-- Positivity `1 ≤ d` of the Poisson deformation degree. -/
theorem one_le_degree (D : FilteredPoissonDeformation.{u, v, w} R A 𝒜 B_P d) : 1 ≤ d :=
  D.hasPoissonDegree.one_le

/-- `D.iso` intertwines `gradedPoissonBracket` with `B_P`. -/
@[simp, grind =]
theorem iso_gradedPoissonBracket (D : FilteredPoissonDeformation.{u, v, w} R A 𝒜 B_P d)
    (x y : AssociatedGraded D.filtration) :
    D.iso (gradedPoissonBracket D.isPoisson D.hasPoissonDegree x y) = B_P (D.iso x) (D.iso y) :=
  (LinearMap.isPoissonAlgHom_iff _ _ _).mp D.iso_poisson x y

end FilteredPoissonDeformation

/-- An **equivalence of filtered Poisson deformations** between `D₁` and `D₂`. -/
structure FilteredPoissonDeformationEquiv {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    [_root_.Algebra R A] {𝒜 : ℕ → Submodule R A} [DirectSum.Decomposition 𝒜]
    {B_P : A →ₗ[R] A →ₗ[R] A} {d : ℕ}
    (D₁ : FilteredPoissonDeformation.{u, v, w₁} R A 𝒜 B_P d)
    (D₂ : FilteredPoissonDeformation.{u, v, w₂} R A 𝒜 B_P d) : Type (max u v w₁ w₂) where
  /-- Underlying `R`-algebra equivalence between deformation carriers. -/
  toAlgEquiv : D₁.Carrier ≃ₐ[R] D₂.Carrier
  /-- Forward filtration preservation. -/
  isFiltered_toAlgHom : IsFilteredAlgHom D₁.filtration D₂.filtration toAlgEquiv.toAlgHom
  /-- Inverse filtration preservation. -/
  isFiltered_symm_toAlgHom : IsFilteredAlgHom D₂.filtration D₁.filtration toAlgEquiv.symm.toAlgHom
  /-- Preservation of the Poisson bracket. -/
  isPoissonAlgHom : LinearMap.IsPoissonAlgHom D₁.bracket D₂.bracket toAlgEquiv.toAlgHom
  /-- Compatibility with the associated graded identifications onto `A`. -/
  iso_comp_mapAssociatedGraded : ∀ x : AssociatedGraded D₁.filtration,
    D₂.iso (mapAssociatedGraded isFiltered_toAlgHom x) = D₁.iso x

namespace FilteredPoissonDeformationEquiv

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [_root_.Algebra R A]
  {𝒜 : ℕ → Submodule R A} [DirectSum.Decomposition 𝒜] {B_P : A →ₗ[R] A →ₗ[R] A} {d : ℕ}
  {D₁ : FilteredPoissonDeformation.{u, v, w₁} R A 𝒜 B_P d}
  {D₂ : FilteredPoissonDeformation.{u, v, w₂} R A 𝒜 B_P d}
  {D₃ : FilteredPoissonDeformation.{u, v, w₃} R A 𝒜 B_P d}

/-- Extensionality for `FilteredPoissonDeformationEquiv`. -/
@[ext]
theorem ext {e₁ e₂ : FilteredPoissonDeformationEquiv D₁ D₂}
    (h : ∀ x : D₁.Carrier, e₁.toAlgEquiv x = e₂.toAlgEquiv x) : e₁ = e₂ := by
  cases e₁; cases e₂; congr; exact AlgEquiv.ext h

/-- Reflexivity of `FilteredPoissonDeformationEquiv`. -/
def refl (D : FilteredPoissonDeformation.{u, v, w} R A 𝒜 B_P d) :
    FilteredPoissonDeformationEquiv D D where
  toAlgEquiv := AlgEquiv.refl
  isFiltered_toAlgHom := isFilteredAlgHom_id D.filtration
  isFiltered_symm_toAlgHom := isFilteredAlgHom_id D.filtration
  isPoissonAlgHom := LinearMap.isPoissonAlgHom_id D.bracket
  iso_comp_mapAssociatedGraded x := by
    change D.iso (mapAssociatedGraded (isFilteredAlgHom_id D.filtration) x) = D.iso x
    rw [mapAssociatedGraded_id, AlgHom.id_apply]

/-- The underlying equivalence of `FilteredPoissonDeformationEquiv.refl` is `AlgEquiv.refl`. -/
@[simp, grind =]
theorem refl_toAlgEquiv (D : FilteredPoissonDeformation.{u, v, w} R A 𝒜 B_P d) :
    (refl D).toAlgEquiv = AlgEquiv.refl := by rfl

/-- Symmetry (inverse) of `FilteredPoissonDeformationEquiv`. -/
def symm (e : FilteredPoissonDeformationEquiv D₁ D₂) :
    FilteredPoissonDeformationEquiv D₂ D₁ where
  toAlgEquiv := e.toAlgEquiv.symm
  isFiltered_toAlgHom := e.isFiltered_symm_toAlgHom
  isFiltered_symm_toAlgHom := e.isFiltered_toAlgHom
  isPoissonAlgHom := (LinearMap.isPoissonAlgHom_iff _ _ _).mpr fun f g ↦
    e.toAlgEquiv.injective <| by
    change e.toAlgEquiv (e.toAlgEquiv.symm (D₂.bracket f g)) =
      e.toAlgEquiv (D₁.bracket (e.toAlgEquiv.symm f) (e.toAlgEquiv.symm g))
    rw [e.toAlgEquiv.apply_symm_apply]
    have h := (LinearMap.isPoissonAlgHom_iff _ _ _).mp e.isPoissonAlgHom
      (e.toAlgEquiv.symm f) (e.toAlgEquiv.symm g)
    change e.toAlgEquiv (D₁.bracket (e.toAlgEquiv.symm f) (e.toAlgEquiv.symm g)) =
      D₂.bracket (e.toAlgEquiv (e.toAlgEquiv.symm f)) (e.toAlgEquiv (e.toAlgEquiv.symm g)) at h
    rw [e.toAlgEquiv.apply_symm_apply, e.toAlgEquiv.apply_symm_apply] at h
    exact h.symm
  iso_comp_mapAssociatedGraded y := by
    rw [← e.iso_comp_mapAssociatedGraded (mapAssociatedGraded e.isFiltered_symm_toAlgHom y),
      mapAssociatedGraded_comp_symm e.toAlgEquiv e.isFiltered_toAlgHom e.isFiltered_symm_toAlgHom y]

/-- The underlying equivalence of `e.symm` is `e.toAlgEquiv.symm`. -/
@[simp, grind =]
theorem symm_toAlgEquiv (e : FilteredPoissonDeformationEquiv D₁ D₂) :
    e.symm.toAlgEquiv = e.toAlgEquiv.symm := by rfl

/-- Transitivity (composition) of `FilteredPoissonDeformationEquiv`. -/
def trans (e₁ : FilteredPoissonDeformationEquiv D₁ D₂)
    (e₂ : FilteredPoissonDeformationEquiv D₂ D₃) : FilteredPoissonDeformationEquiv D₁ D₃ where
  toAlgEquiv := e₁.toAlgEquiv.trans e₂.toAlgEquiv
  isFiltered_toAlgHom := (isFilteredAlgHom_iff _ _ _).mpr fun n a ha ↦
    (isFilteredAlgHom_iff _ _ _).mp e₂.isFiltered_toAlgHom n
      ((isFilteredAlgHom_iff _ _ _).mp e₁.isFiltered_toAlgHom n ha)
  isFiltered_symm_toAlgHom := (isFilteredAlgHom_iff _ _ _).mpr fun n c hc ↦
    (isFilteredAlgHom_iff _ _ _).mp e₁.isFiltered_symm_toAlgHom n
      ((isFilteredAlgHom_iff _ _ _).mp e₂.isFiltered_symm_toAlgHom n hc)
  isPoissonAlgHom := (LinearMap.isPoissonAlgHom_iff _ _ _).mpr fun f g ↦ by
    have h1 := (LinearMap.isPoissonAlgHom_iff _ _ _).mp e₁.isPoissonAlgHom f g
    have h2 := (LinearMap.isPoissonAlgHom_iff _ _ _).mp e₂.isPoissonAlgHom
      (e₁.toAlgEquiv f) (e₁.toAlgEquiv g)
    change e₂.toAlgEquiv (e₁.toAlgEquiv (D₁.bracket f g)) =
      D₃.bracket (e₂.toAlgEquiv (e₁.toAlgEquiv f)) (e₂.toAlgEquiv (e₁.toAlgEquiv g))
    exact (congrArg e₂.toAlgEquiv h1).trans h2
  iso_comp_mapAssociatedGraded x := by
    rw [mapAssociatedGraded_trans_apply e₁.toAlgEquiv e₂.toAlgEquiv e₁.isFiltered_toAlgHom
      e₂.isFiltered_toAlgHom _ x, e₂.iso_comp_mapAssociatedGraded, e₁.iso_comp_mapAssociatedGraded]

/-- The underlying equivalence of `e₁.trans e₂` is `e₁.toAlgEquiv.trans e₂.toAlgEquiv`. -/
@[simp, grind =]
theorem trans_toAlgEquiv (e₁ : FilteredPoissonDeformationEquiv D₁ D₂)
    (e₂ : FilteredPoissonDeformationEquiv D₂ D₃) :
    (e₁.trans e₂).toAlgEquiv = e₁.toAlgEquiv.trans e₂.toAlgEquiv := by rfl

/-- Involution of `FilteredPoissonDeformationEquiv.symm`. -/
@[simp]
theorem symm_symm (e : FilteredPoissonDeformationEquiv D₁ D₂) : e.symm.symm = e := ext fun _ ↦ rfl

end FilteredPoissonDeformationEquiv

namespace FilteredPoissonDeformation

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [_root_.Algebra R A]
  {𝒜 : ℕ → Submodule R A} [DirectSum.Decomposition 𝒜] {B_P : A →ₗ[R] A →ₗ[R] A} {d : ℕ}

/-- Two filtered Poisson deformations `D₁` and `D₂` are isomorphic if there exists a
`FilteredPoissonDeformationEquiv D₁ D₂`. -/
def Isomorphic (D₁ : FilteredPoissonDeformation.{u, v, w₁} R A 𝒜 B_P d)
    (D₂ : FilteredPoissonDeformation.{u, v, w₂} R A 𝒜 B_P d) : Prop :=
  Nonempty (FilteredPoissonDeformationEquiv D₁ D₂)

/-- Definitional unfolding of `FilteredPoissonDeformation.Isomorphic`. -/
theorem isomorphic_def (D₁ : FilteredPoissonDeformation.{u, v, w₁} R A 𝒜 B_P d)
    (D₂ : FilteredPoissonDeformation.{u, v, w₂} R A 𝒜 B_P d) :
    Isomorphic D₁ D₂ = Nonempty (FilteredPoissonDeformationEquiv D₁ D₂) := by rfl

/-- Characterization of `FilteredPoissonDeformation.Isomorphic`. -/
@[simp, grind =]
theorem isomorphic_iff (D₁ : FilteredPoissonDeformation.{u, v, w₁} R A 𝒜 B_P d)
    (D₂ : FilteredPoissonDeformation.{u, v, w₂} R A 𝒜 B_P d) :
    Isomorphic D₁ D₂ ↔ Nonempty (FilteredPoissonDeformationEquiv D₁ D₂) := Iff.rfl

/-- `FilteredPoissonDeformation.Isomorphic` is an equivalence relation in a fixed universe. -/
theorem isomorphic_equivalence :
    Equivalence (Isomorphic.{u, v, w, w} (R := R) (A := A) (𝒜 := 𝒜) (B_P := B_P) (d := d)) where
  refl D := ⟨FilteredPoissonDeformationEquiv.refl D⟩
  symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
  trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩

end FilteredPoissonDeformation

end FilteredPoissonDeformation

/-! ### Section 3: Canonical filtrations on graded algebras and non-triviality witnesses -/

section CanonicalWitnesses

universe u v

section GradedAlgebraCanonical

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [_root_.Algebra R A]

/-- Canonical increasing `ℕ`-filtration `F_n = ⨆ k ≤ n, 𝒜 k` associated to a `ℕ`-grading
`𝒜 : ℕ → Submodule R A`. -/
def gradedFiltration (𝒜 : ℕ → Submodule R A) : ℕ → Submodule R A := fun n ↦
  ⨆ (k : ℕ) (_ : k ≤ n), 𝒜 k

/-- Definitional unfolding of `gradedFiltration`. -/
theorem gradedFiltration_def (𝒜 : ℕ → Submodule R A) (n : ℕ) :
    gradedFiltration 𝒜 n = ⨆ (k : ℕ) (_ : k ≤ n), 𝒜 k := by rfl

/-- Every homogeneous summand `𝒜 k` with `k ≤ n` is contained in `gradedFiltration 𝒜 n`. -/
theorem le_gradedFiltration (𝒜 : ℕ → Submodule R A) {k n : ℕ} (hkn : k ≤ n) :
    𝒜 k ≤ gradedFiltration 𝒜 n :=
  le_iSup₂_of_le k hkn le_rfl

/-- `gradedFiltration 𝒜` is monotone in the degree `n`. -/
theorem monotone_gradedFiltration (𝒜 : ℕ → Submodule R A) : Monotone (gradedFiltration 𝒜) :=
  fun _ _ hmn ↦ biSup_mono fun _ hk ↦ le_trans hk hmn

/-- `SetLike.GradedMonoid` instance for `gradedFiltration 𝒜` when `𝒜` is a `GradedAlgebra`. -/
instance instGradedMonoidGradedFiltration (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] :
    SetLike.GradedMonoid (gradedFiltration 𝒜) where
  one_mem := le_gradedFiltration 𝒜 le_rfl (SetLike.one_mem_graded 𝒜)
  mul_mem {i j a b} ha hb := by
    have hmul : gradedFiltration 𝒜 i * gradedFiltration 𝒜 j ≤ gradedFiltration 𝒜 (i + j) := by
      simp only [gradedFiltration_def, Submodule.iSup_mul]
      refine iSup₂_le fun k hki ↦ ?_
      simp only [Submodule.mul_iSup]
      refine iSup₂_le fun l hlj ↦ ?_
      refine Submodule.mul_le.mpr fun x hx y hy ↦ ?_
      exact le_gradedFiltration 𝒜 (Nat.add_le_add hki hlj) (SetLike.mul_mem_graded hx hy)
    exact hmul (Submodule.mul_mem_mul ha hb)

/-- `gradedFiltration 𝒜` is an increasing ring filtration for any `GradedAlgebra 𝒜`. -/
instance instIsRingFiltrationGradedFiltration (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] :
    IsRingFiltration (gradedFiltration 𝒜) (prev (gradedFiltration 𝒜)) :=
  isRingFiltration (monotone_gradedFiltration 𝒜)

/-- `gradedFiltration 𝒜` is exhaustive for any `GradedAlgebra 𝒜`. -/
instance instIsExhaustiveGradedFiltration (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] :
    IsExhaustive (gradedFiltration 𝒜) := by
  rw [isExhaustive_iff_forall_exists_mem (monotone_gradedFiltration 𝒜)]
  intro a
  classical
  let s := (DirectSum.decompose 𝒜 a).support
  refine ⟨s.sup _root_.id, ?_⟩
  rw [← DirectSum.sum_support_decompose 𝒜 a]
  exact Submodule.sum_mem _ fun k hk ↦
    le_gradedFiltration 𝒜 (Finset.le_sup (f := _root_.id) hk) (DirectSum.decompose 𝒜 a k).2

/-- On a commutative graded algebra, `gradedFiltration 𝒜` has commutator degree `d` for `1 ≤ d`. -/
theorem hasCommutatorDegree_gradedFiltration (𝒜 : ℕ → Submodule R A) {d : ℕ} (hd : 1 ≤ d) :
    HasCommutatorDegree (gradedFiltration 𝒜) d :=
  (hasCommutatorDegree_iff _ _).mpr ⟨hd, fun _ _ a b _ _ ↦
    ⟨fun _ ↦ by rw [mul_comm a b, sub_self],
      fun _ ↦ by rw [mul_comm a b, sub_self]; exact zero_mem _⟩⟩

/-- On a commutative graded algebra, `gradedFiltration 𝒜` has Poisson degree `d` for `0`. -/
theorem hasPoissonDegree_gradedFiltration_zero (𝒜 : ℕ → Submodule R A) {d : ℕ} (hd : 1 ≤ d) :
    HasPoissonDegree (gradedFiltration 𝒜) (0 : A →ₗ[R] A →ₗ[R] A) d :=
  ⟨hd, fun _ _ _ _ _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ zero_mem _⟩⟩

private lemma decompose_eq_zero_of_mem_gradedFiltration (𝒜 : ℕ → Submodule R A)
    [DirectSum.Decomposition 𝒜] {n k : ℕ} {a : A} (ha : a ∈ gradedFiltration 𝒜 n) (h : n < k) :
    DirectSum.decompose 𝒜 a k = 0 := by
  let proj : A →ₗ[R] 𝒜 k :=
    DirectSum.component R ℕ (fun j ↦ 𝒜 j) k ∘ₗ (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap
  have hle : gradedFiltration 𝒜 n ≤ LinearMap.ker proj := by
    refine iSup₂_le fun j hj x hx ↦ ?_
    rw [LinearMap.mem_ker]
    exact Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 hx (ne_of_lt (lt_of_le_of_lt hj h)))
  exact hle ha

private lemma decompose_eq_zero_of_mem_prev (𝒜 : ℕ → Submodule R A) [DirectSum.Decomposition 𝒜]
    {n : ℕ} {a : A} (ha : a ∈ prev (gradedFiltration 𝒜) n) : DirectSum.decompose 𝒜 a n = 0 := by
  cases n with
  | zero => rw [prev_zero, Submodule.mem_bot] at ha; subst ha; simp
  | succ m =>
    rw [prev_succ] at ha
    exact decompose_eq_zero_of_mem_gradedFiltration 𝒜 ha (Nat.lt_succ_self m)

private lemma sub_decompose_mem_prev_gradedFiltration (𝒜 : ℕ → Submodule R A)
    [DirectSum.Decomposition 𝒜] {n : ℕ} {a : A} (ha : a ∈ gradedFiltration 𝒜 n) :
    a - (DirectSum.decompose 𝒜 a n : A) ∈ prev (gradedFiltration 𝒜) n := by
  let f : A →ₗ[R] A :=
    LinearMap.id - (𝒜 n).subtype ∘ₗ
      DirectSum.component R ℕ (fun j ↦ 𝒜 j) n ∘ₗ (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap
  have hle : gradedFiltration 𝒜 n ≤ (prev (gradedFiltration 𝒜) n).comap f := by
    refine iSup₂_le fun j hj x hx ↦ ?_
    rw [Submodule.mem_comap]
    change x - (DirectSum.decompose 𝒜 x n : A) ∈ prev (gradedFiltration 𝒜) n
    by_cases hjn : j = n
    · subst hjn; rw [DirectSum.decompose_of_mem_same 𝒜 hx, sub_self]; exact zero_mem _
    · have hlt : j < n := lt_of_le_of_ne hj hjn
      rw [DirectSum.decompose_of_mem_ne 𝒜 hx hjn, sub_zero]
      cases n with
      | zero => omega
      | succ m => rw [prev_succ]; exact le_gradedFiltration 𝒜 (Nat.le_of_lt_succ hlt) hx
  exact hle ha

private lemma mul_mem_prev_gradedFiltration {F : ℕ → Submodule R A} [IsRingFiltration F (prev F)]
    {i j : ℕ} {a b : A} (ha : a ∈ prev F i) (hb : b ∈ F j) : a * b ∈ prev F (i + j) := by
  cases i with
  | zero => rw [prev_zero, Submodule.mem_bot] at ha; simp [ha]
  | succ i => rw [prev_succ] at ha; rw [Nat.succ_add, prev_succ]; exact SetLike.mul_mem_graded ha hb

private noncomputable def gradedFiltrationToLinear (𝒜 : ℕ → Submodule R A)
    [DirectSum.Decomposition 𝒜] : AssociatedGraded (gradedFiltration 𝒜) →ₗ[R] A :=
  DirectSum.toModule R ℕ A fun n ↦
    Submodule.liftQ ((prev (gradedFiltration 𝒜) n).comap (gradedFiltration 𝒜 n).subtype)
      ((𝒜 n).subtype ∘ₗ DirectSum.component R ℕ (fun j ↦ 𝒜 j) n ∘ₗ
        (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap ∘ₗ (gradedFiltration 𝒜 n).subtype)
      fun x hx ↦ by
        rw [LinearMap.mem_ker]
        have hx' : (x : A) ∈ prev (gradedFiltration 𝒜) n := hx
        change (DirectSum.decompose 𝒜 x.1 n : A) = 0
        rw [decompose_eq_zero_of_mem_prev 𝒜 hx', ZeroMemClass.coe_zero]

private lemma gradedFiltrationToLinear_symbol (𝒜 : ℕ → Submodule R A) [DirectSum.Decomposition 𝒜]
    (n : ℕ) (x : gradedFiltration 𝒜 n) :
    gradedFiltrationToLinear 𝒜 (symbol (gradedFiltration 𝒜) n x) =
      (DirectSum.decompose 𝒜 x.1 n : A) := by
  rw [gradedFiltrationToLinear, symbol_def, LinearMap.comp_apply, DirectSum.toModule_lof]; rfl

private noncomputable def gradedFiltrationToAlgHom (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] :
    AssociatedGraded (gradedFiltration 𝒜) →ₐ[R] A :=
  AlgHom.ofLinearMap (gradedFiltrationToLinear 𝒜)
    (by
      rw [← symbol_one (gradedFiltration 𝒜), gradedFiltrationToLinear_symbol]
      exact DirectSum.decompose_of_mem_same 𝒜 (SetLike.one_mem_graded 𝒜))
    (fun u v ↦ by
      let F := gradedFiltration 𝒜
      refine symbol_induction u (by simp) (fun i x ↦ symbol_induction v (by simp) (fun j y ↦ ?_)
        (fun _ _ ih₁ ih₂ ↦ by rw [mul_add, map_add, map_add, ih₁, ih₂, mul_add]))
        (fun _ _ ih₁ ih₂ ↦ by rw [add_mul, map_add, map_add, ih₁, ih₂, add_mul])
      rw [symbol_mul_symbol, gradedFiltrationToLinear_symbol, gradedFiltrationToLinear_symbol,
        gradedFiltrationToLinear_symbol]
      set xi : A := (DirectSum.decompose 𝒜 x.1 i : A)
      set yj : A := (DirectSum.decompose 𝒜 y.1 j : A)
      have hxi : xi ∈ 𝒜 i := (DirectSum.decompose 𝒜 x.1 i).2
      have hyj : yj ∈ 𝒜 j := (DirectSum.decompose 𝒜 y.1 j).2
      have hdecomp : x.1 * y.1 = xi * yj + ((x.1 - xi) * y.1 + xi * (y.1 - yj)) := by ring
      have hrem : (x.1 - xi) * y.1 + xi * (y.1 - yj) ∈ prev F (i + j) :=
        (prev F (i + j)).add_mem
          (mul_mem_prev_gradedFiltration (sub_decompose_mem_prev_gradedFiltration 𝒜 x.2) y.2)
          (by
            rw [mul_comm, Nat.add_comm i j]
            exact mul_mem_prev_gradedFiltration (sub_decompose_mem_prev_gradedFiltration 𝒜 y.2)
              (le_gradedFiltration 𝒜 le_rfl hxi))
      have hdec_add : DirectSum.decompose 𝒜 (x.1 * y.1) (i + j) =
          DirectSum.decompose 𝒜 (xi * yj) (i + j) := by
        change DirectSum.decomposeAddEquiv 𝒜 (x.1 * y.1) (i + j) =
          DirectSum.decomposeAddEquiv 𝒜 (xi * yj) (i + j)
        rw [hdecomp, map_add, DirectSum.add_apply]
        change DirectSum.decompose 𝒜 (xi * yj) (i + j) +
          DirectSum.decompose 𝒜 ((x.1 - xi) * y.1 + xi * (y.1 - yj)) (i + j) = _
        rw [decompose_eq_zero_of_mem_prev 𝒜 hrem, add_zero]
        rfl
      rw [hdec_add, DirectSum.decompose_of_mem_same 𝒜 (SetLike.mul_mem_graded hxi hyj)])

/-- Canonical graded `R`-algebra isomorphism `AssociatedGraded (gradedFiltration 𝒜) ≃ₐ[R] A` for
any commutative `ℕ`-graded `R`-algebra `[GradedAlgebra 𝒜]`. -/
noncomputable def associatedGradedGradedFiltrationEquiv (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] :
    AssociatedGraded (gradedFiltration 𝒜) ≃ₐ[R] A :=
  let F := gradedFiltration 𝒜
  let invLin : A →ₗ[R] AssociatedGraded F :=
    (DirectSum.toModule R ℕ (AssociatedGraded F) fun n ↦
      symbol F n ∘ₗ Submodule.inclusion (le_gradedFiltration 𝒜 le_rfl)) ∘ₗ
      (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap
  have hinv : ∀ (n : ℕ) (x : 𝒜 n),
      invLin x.1 = symbol F n ⟨x.1, le_gradedFiltration 𝒜 le_rfl x.2⟩ := fun n x ↦ by
    change DirectSum.toModule R ℕ (AssociatedGraded F) _ (DirectSum.decompose 𝒜 x.1) = _
    rw [DirectSum.decompose_coe, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]; rfl
  AlgEquiv.ofLinearEquiv
    (LinearEquiv.ofLinearMap (gradedFiltrationToAlgHom 𝒜).toLinearMap invLin
      (LinearMap.ext fun a ↦ by
        classical
        rw [LinearMap.comp_apply, LinearMap.id_apply]
        conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 a]
        conv_rhs => rw [← DirectSum.sum_support_decompose 𝒜 a]
        simp only [map_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [hinv n (DirectSum.decompose 𝒜 a n)]
        change gradedFiltrationToLinear 𝒜 (symbol F n _) = _
        rw [gradedFiltrationToLinear_symbol]
        exact DirectSum.decompose_of_mem_same 𝒜 (DirectSum.decompose 𝒜 a n).2)
      (DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun u ↦ by
        obtain ⟨x, rfl⟩ := principalSymbol_surjective F n u
        change invLin (gradedFiltrationToLinear 𝒜 (symbol F n x)) = symbol F n x
        rw [gradedFiltrationToLinear_symbol, hinv n (DirectSum.decompose 𝒜 x.1 n),
          ← sub_eq_zero, ← map_sub, symbol_eq_zero_iff]
        have hneg : (DirectSum.decompose 𝒜 x.1 n : A) - x.1 =
            -(x.1 - (DirectSum.decompose 𝒜 x.1 n : A)) := by abel
        change (DirectSum.decompose 𝒜 x.1 n : A) - x.1 ∈ prev F n
        rw [hneg, neg_mem_iff]
        exact sub_decompose_mem_prev_gradedFiltration 𝒜 x.2))
    (map_one (gradedFiltrationToAlgHom 𝒜))
    (fun x y ↦ map_mul (gradedFiltrationToAlgHom 𝒜) x y)

/-- Evaluation of `associatedGradedGradedFiltrationEquiv 𝒜` on homogeneous symbols. -/
@[simp, grind =]
theorem associatedGradedGradedFiltrationEquiv_symbol (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    {n : ℕ} (x : gradedFiltration 𝒜 n) :
    associatedGradedGradedFiltrationEquiv 𝒜 (symbol (gradedFiltration 𝒜) n x) =
      (DirectSum.decompose 𝒜 x.1 n : A) :=
  gradedFiltrationToLinear_symbol 𝒜 n x

/-- Canonical (trivial) filtered quantization of any commutative `ℕ`-graded `R`-algebra `(A, 𝒜)`
with the zero Poisson bracket and any degree `1 ≤ d`. -/
noncomputable def FilteredQuantization.ofGradedAlgebra (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    {d : ℕ} (hd : 1 ≤ d) : FilteredQuantization.{u, v, v} R A 𝒜 0 d where
  Carrier := A
  ring := inferInstance
  algebra := inferInstance
  filtration := gradedFiltration 𝒜
  isRingFiltration := inferInstance
  isExhaustive := inferInstance
  hasCommutatorDegree := hasCommutatorDegree_gradedFiltration 𝒜 hd
  iso := associatedGradedGradedFiltrationEquiv 𝒜
  iso_graded n u := by
    obtain ⟨x, rfl⟩ := principalSymbol_surjective (gradedFiltration 𝒜) n u
    rw [lof_principalSymbol, associatedGradedGradedFiltrationEquiv_symbol]
    exact (DirectSum.decompose 𝒜 x.1 n).2
  iso_poisson := (@LinearMap.isPoissonAlgHom_iff R _ _ A
    (hasCommutatorDegree_gradedFiltration 𝒜 hd).commRingAssociatedGraded inferInstance _ _ _ _
    (associatedGradedGradedFiltrationEquiv 𝒜).toAlgHom).mpr fun x y ↦ by
    refine symbol_induction x (by simp) (fun i a ↦ symbol_induction y (by simp) (fun j b ↦ ?_)
      (fun _ _ ih₁ ih₂ ↦ by simp only [map_add, ih₁, ih₂]))
      (fun _ _ ih₁ ih₂ ↦ by simp only [map_add, LinearMap.add_apply, ih₁, ih₂])
    change associatedGradedGradedFiltrationEquiv 𝒜
      (semiclassicalBracket (hasCommutatorDegree_gradedFiltration 𝒜 hd)
        (symbol (gradedFiltration 𝒜) i a) (symbol (gradedFiltration 𝒜) j b)) = 0
    by_cases hij : i + j < d
    · rw [semiclassicalBracket_symbol_of_lt _ a b hij, map_zero]
    · rw [semiclassicalBracket_symbol_of_le _ a b (Nat.le_of_not_lt hij),
        associatedGradedGradedFiltrationEquiv_symbol]
      simp [mul_comm a.1 b.1]

/-- Canonical (trivial) filtered Poisson deformation of any commutative `ℕ`-graded `R`-algebra
`(A, 𝒜)` with the zero Poisson bracket and any degree `1 ≤ d`. -/
noncomputable def FilteredPoissonDeformation.ofGradedAlgebra (𝒜 : ℕ → Submodule R A)
    [GradedAlgebra 𝒜] {d : ℕ} (hd : 1 ≤ d) :
    FilteredPoissonDeformation.{u, v, v} R A 𝒜 0 d where
  Carrier := A
  commRing := inferInstance
  algebra := inferInstance
  bracket := 0
  isPoisson := LinearMap.isPoissonBracket_zero
  filtration := gradedFiltration 𝒜
  isRingFiltration := inferInstance
  isExhaustive := inferInstance
  hasPoissonDegree := hasPoissonDegree_gradedFiltration_zero 𝒜 hd
  iso := associatedGradedGradedFiltrationEquiv 𝒜
  iso_graded n u := by
    obtain ⟨x, rfl⟩ := principalSymbol_surjective (gradedFiltration 𝒜) n u
    rw [lof_principalSymbol, associatedGradedGradedFiltrationEquiv_symbol]
    exact (DirectSum.decompose 𝒜 x.1 n).2
  iso_poisson := (LinearMap.isPoissonAlgHom_iff _ _ _).mpr fun x y ↦ by
    refine symbol_induction x (by simp) (fun i a ↦ symbol_induction y (by simp) (fun j b ↦ ?_)
      (fun _ _ ih₁ ih₂ ↦ by simp only [map_add, ih₁, ih₂]))
      (fun _ _ ih₁ ih₂ ↦ by simp only [map_add, LinearMap.add_apply, ih₁, ih₂])
    change associatedGradedGradedFiltrationEquiv 𝒜
      (gradedPoissonBracket LinearMap.isPoissonBracket_zero
        (hasPoissonDegree_gradedFiltration_zero 𝒜 hd)
        (symbol (gradedFiltration 𝒜) i a) (symbol (gradedFiltration 𝒜) j b)) = 0
    by_cases hij : i + j < d
    · rw [gradedPoissonBracket_symbol_of_lt _ _ a b hij, map_zero]
    · rw [gradedPoissonBracket_symbol_of_le _ _ a b (Nat.le_of_not_lt hij),
        associatedGradedGradedFiltrationEquiv_symbol]
      simp

/-- Carrier of `FilteredQuantization.ofGradedAlgebra 𝒜 hd` is `A`. -/
@[simp]
theorem FilteredQuantization.ofGradedAlgebra_carrier (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    {d : ℕ} (hd : 1 ≤ d) : (FilteredQuantization.ofGradedAlgebra 𝒜 hd).Carrier = A := by rfl

/-- Filtration of `FilteredQuantization.ofGradedAlgebra 𝒜 hd` is `gradedFiltration 𝒜`. -/
theorem FilteredQuantization.ofGradedAlgebra_filtration_heq (𝒜 : ℕ → Submodule R A)
    [GradedAlgebra 𝒜] {d : ℕ} (hd : 1 ≤ d) :
    HEq (FilteredQuantization.ofGradedAlgebra 𝒜 hd).filtration (gradedFiltration 𝒜) := by rfl

/-- Associated graded isomorphism of `FilteredQuantization.ofGradedAlgebra 𝒜 hd` is
`associatedGradedGradedFiltrationEquiv 𝒜`. -/
theorem FilteredQuantization.ofGradedAlgebra_iso_heq (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    {d : ℕ} (hd : 1 ≤ d) :
    HEq (FilteredQuantization.ofGradedAlgebra 𝒜 hd).iso
      (associatedGradedGradedFiltrationEquiv 𝒜) := by rfl

/-- Carrier of `FilteredPoissonDeformation.ofGradedAlgebra 𝒜 hd` is `A`. -/
@[simp]
theorem FilteredPoissonDeformation.ofGradedAlgebra_carrier (𝒜 : ℕ → Submodule R A)
    [GradedAlgebra 𝒜] {d : ℕ} (hd : 1 ≤ d) :
    (FilteredPoissonDeformation.ofGradedAlgebra 𝒜 hd).Carrier = A := by rfl

/-- Poisson bracket of `FilteredPoissonDeformation.ofGradedAlgebra 𝒜 hd` is zero. -/
@[simp]
theorem FilteredPoissonDeformation.ofGradedAlgebra_bracket (𝒜 : ℕ → Submodule R A)
    [GradedAlgebra 𝒜] {d : ℕ} (hd : 1 ≤ d) :
    (FilteredPoissonDeformation.ofGradedAlgebra 𝒜 hd).bracket = 0 := by rfl

/-- Filtration of `FilteredPoissonDeformation.ofGradedAlgebra 𝒜 hd` is `gradedFiltration 𝒜`. -/
theorem FilteredPoissonDeformation.ofGradedAlgebra_filtration_heq (𝒜 : ℕ → Submodule R A)
    [GradedAlgebra 𝒜] {d : ℕ} (hd : 1 ≤ d) :
    HEq (FilteredPoissonDeformation.ofGradedAlgebra 𝒜 hd).filtration (gradedFiltration 𝒜) := by rfl

/-- Associated graded isomorphism of `FilteredPoissonDeformation.ofGradedAlgebra 𝒜 hd` is
`associatedGradedGradedFiltrationEquiv 𝒜`. -/
theorem FilteredPoissonDeformation.ofGradedAlgebra_iso_heq (𝒜 : ℕ → Submodule R A)
    [GradedAlgebra 𝒜] {d : ℕ} (hd : 1 ≤ d) :
    HEq (FilteredPoissonDeformation.ofGradedAlgebra 𝒜 hd).iso
      (associatedGradedGradedFiltrationEquiv 𝒜) := by rfl

end GradedAlgebraCanonical

section MvPolynomialWitnesses

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Non-triviality witness for `FilteredQuantization` on `MvPolynomial PUnit R`. -/
theorem nonempty_filteredQuantization_mvPolynomial (R : Type u) [CommRing R] [Nontrivial R]
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ Q : FilteredQuantization.{u, u, u} R (MvPolynomial PUnit R)
      (MvPolynomial.homogeneousSubmodule PUnit R) 0 d, Nontrivial Q.Carrier :=
  ⟨FilteredQuantization.ofGradedAlgebra (MvPolynomial.homogeneousSubmodule PUnit R) hd,
    (FilteredQuantization.ofGradedAlgebra_carrier
      (MvPolynomial.homogeneousSubmodule PUnit R) hd).symm ▸ inferInstance⟩

/-- Non-triviality witness for `FilteredPoissonDeformation` on `MvPolynomial PUnit R`. -/
theorem nonempty_filteredPoissonDeformation_mvPolynomial (R : Type u) [CommRing R] [Nontrivial R]
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ D : FilteredPoissonDeformation.{u, u, u} R (MvPolynomial PUnit R)
      (MvPolynomial.homogeneousSubmodule PUnit R) 0 d, Nontrivial D.Carrier :=
  ⟨FilteredPoissonDeformation.ofGradedAlgebra (MvPolynomial.homogeneousSubmodule PUnit R) hd,
    (FilteredPoissonDeformation.ofGradedAlgebra_carrier
      (MvPolynomial.homogeneousSubmodule PUnit R) hd).symm ▸ inferInstance⟩

end MvPolynomialWitnesses

end CanonicalWitnesses

end Algebra.Filtration
