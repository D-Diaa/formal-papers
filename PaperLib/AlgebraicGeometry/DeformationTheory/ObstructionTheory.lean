module

public import PaperLib.AlgebraicGeometry.DeformationTheory.HullMorphism

/-!
# Fantechi–Manetti Obstruction Theories and Morphism Obstruction Comparison

Building on `PaperLib.AlgebraicGeometry.DeformationTheory.SmallExtension` and
`PaperLib.AlgebraicGeometry.DeformationTheory.HullMorphism`, this module develops linear
obstruction theories in the sense of Fantechi and Manetti for covariant deformation functors on
`TauCeti.Deformation.ArtinLocalAlg W k`:

1. **Linear obstruction theories and completeness (`ObstructionTheory`, `IsComplete`)**:
   An obstruction theory `(V, ob)` for `F : ArtinLocalAlg W k ⥤ Type w` assigns to every
   annihilated extension `p : A' ⟶ A` a map `ob p : F.obj A → V ⊗[k] AnnihilatedKer p` satisfying
   base-change naturality along commutative squares of annihilated extensions and soundness
   `ob p (F.map p x') = 0`, with completeness `O.IsComplete` characterizing liftability by
   `O.ob p x = 0 ↔ ∃ x', F.map p x' = x`.
2. **Compatible obstruction morphisms (`ObstructionTheory.IsCompatible`)**:
   Compatibility `O_G.ob p (η.app A x) = LinearMap.rTensor (AnnihilatedKer p) ω (O_F.ob p x)` for
   `η : F ⟶ G` and `ω : V_F →ₗ[k] V_G`, closed under identities and compositions.
3. **Unobstructedness and standard smoothness, hull, and isomorphism criteria**:
   Split vanishing (`ObstructionTheory.ob_eq_zero_of_section`), unobstructedness from complete
   subsingleton obstruction spaces
   (`ObstructionTheory.isUnobstructedFunctor_of_isComplete_of_subsingleton`), and the standard
   smoothness (`isFormallySmoothNatTrans_of_obstruction`), hull
   (`isHullMorphism_of_obstruction`), and isomorphism (`isIso_of_obstruction`) criteria from
   differential conditions on `TangentSpace.mapLinear η` and injectivity of `ω`.
4. **Square-zero maximal-ideal deformation functor and sharpness witnesses**:
   The functor `sqZeroMaxIdealDefFunctor W k` (`A ↦ {a ∈ 𝔪_A | a * a = 0}`) satisfies `(H0)`–`(H4)`
   with one-dimensional tangent space `sqZeroMaxIdealTangentLinearEquiv W k`, carries a complete
   one-dimensional obstruction theory `sqZeroMaxIdealObstructionTheory W k` with nonzero obstruction
   along `cubeAlgToDualNumbers W k`, and embeds via `sqZeroToMaxIdealNatTrans W k` into
   `maxIdealDefFunctor W k` with bijective differential and compatible zero obstruction map while
   failing formal smoothness.

## Main declarations

- `TauCeti.Deformation.ObstructionTheory`,
  `TauCeti.Deformation.ObstructionTheory.trivial`,
  `TauCeti.Deformation.ObstructionTheory.zero`,
  `TauCeti.Deformation.ObstructionTheory.IsComplete`,
  `TauCeti.Deformation.ObstructionTheory.IsComplete.of_exists_of_ob_eq_zero`.
- `TauCeti.Deformation.ObstructionTheory.IsCompatible`,
  `TauCeti.Deformation.ObstructionTheory.isCompatible_id`,
  `TauCeti.Deformation.ObstructionTheory.IsCompatible.comp`.
- `TauCeti.Deformation.ObstructionTheory.ob_eq_zero_of_section`,
  `TauCeti.Deformation.ObstructionTheory.surjective_map_of_isComplete_of_subsingleton`,
  `TauCeti.Deformation.ObstructionTheory.isUnobstructedFunctor_of_isComplete_of_subsingleton`,
  `TauCeti.Deformation.ObstructionTheory.isComplete_zero_iff`,
  `TauCeti.Deformation.isFormallySmoothNatTrans_of_obstruction`,
  `TauCeti.Deformation.surjective_relPullbackMap_of_obstruction`,
  `TauCeti.Deformation.isHullMorphism_of_obstruction`,
  `TauCeti.Deformation.isIso_of_obstruction`.
- `TauCeti.Deformation.sqZeroMaxIdealDefFunctor`,
  `TauCeti.Deformation.sqZeroToMaxIdealNatTrans`,
  `TauCeti.Deformation.bijective_mapLinear_sqZeroToMaxIdealNatTrans`,
  `TauCeti.Deformation.sqZeroMaxIdealTangentLinearEquiv`,
  `TauCeti.Deformation.finrank_tangentSpace_sqZeroMaxIdealDefFunctor`,
  `TauCeti.Deformation.sqZeroMaxIdealObstructionTheory`,
  `TauCeti.Deformation.sqZeroMaxIdealObstructionTheory_ob_of_lift`,
  `TauCeti.Deformation.isComplete_sqZeroMaxIdealObstructionTheory`,
  `TauCeti.Deformation.sqZeroMaxIdealDualNumbersEps`,
  `TauCeti.Deformation.ob_cubeAlgToDualNumbers_eps_ne_zero`,
  `TauCeti.Deformation.not_isUnobstructedFunctor_sqZeroMaxIdealDefFunctor`,
  `TauCeti.Deformation.isCompatible_sqZeroToMaxIdealNatTrans`,
  `TauCeti.Deformation.not_isFormallySmoothNatTrans_sqZeroToMaxIdealNatTrans`,
  `TauCeti.Deformation.not_isComplete_zero_sqZeroMaxIdealDefFunctor`,
  `TauCeti.Deformation.not_isCompatible_sqZeroMaxIdeal_id_zero`.
-/

@[expose] public section
open CategoryTheory Limits IsLocalRing AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Polynomial DualNumber TensorProduct
universe u v w z z' z''

namespace TauCeti.Deformation
open ArtinLocalAlg

section ObstructionTheory
variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]

/-- Fantechi–Manetti linear obstruction theory `(V, ob)` for a covariant functor
`F : ArtinLocalAlg W k ⥤ Type w` valued in a `k`-vector space `V`. -/
structure ObstructionTheory (F : ArtinLocalAlg W k ⥤ Type w) (V : Type z) [AddCommGroup V]
    [Module k V] where
  /-- Obstruction map `F(A) → V ⊗[k] AnnihilatedKer p` along an annihilated extension `p`. -/
  ob {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [IsAnnihilatedHom p] :
    F.obj A → V ⊗[k] AnnihilatedKer p
  /-- Base-change naturality of `ob` along commutative squares `φ' ≫ q = p ≫ φ` between
  annihilated extensions. -/
  naturality {A' A B' B : ArtinLocalAlg W k} (p : A' ⟶ A) (q : B' ⟶ B)
    [IsAnnihilatedHom p] [IsAnnihilatedHom q] (φ' : A' ⟶ B') (φ : A ⟶ B)
    (hcomm : φ' ≫ q = p ≫ φ) (x : F.obj A) :
    ob q (F.map φ x) = LinearMap.lTensor V (annihilatedKerMap p q φ' φ hcomm) (ob p x)
  /-- Soundness: every element lifted from `F.obj A'` has zero obstruction along `p`. -/
  ob_map_eq_zero {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [IsAnnihilatedHom p] (x' : F.obj A') :
    ob p (F.map p x') = 0

attribute [simp, grind =] ObstructionTheory.ob_map_eq_zero

namespace ObstructionTheory

/-- Two obstruction theories with equal obstruction maps on all annihilated extensions coincide. -/
@[ext] theorem ext {F : ArtinLocalAlg W k ⥤ Type w} {V : Type z}
    [AddCommGroup V] [Module k V] {O₁ O₂ : ObstructionTheory F V}
    (h : ∀ {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [IsAnnihilatedHom p] (x : F.obj A),
      O₁.ob p x = O₂.ob p x) : O₁ = O₂ := by
  cases O₁; cases O₂; congr; ext A' A p hp x; exact h p x

/-- Any element `x : F.obj A` admitting a lift in `F.obj A'` has zero obstruction along `p`. -/
theorem ob_eq_zero_of_exists_map_eq {F : ArtinLocalAlg W k ⥤ Type w}
    {V : Type z} [AddCommGroup V] [Module k V] (O : ObstructionTheory F V)
    {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [IsAnnihilatedHom p] {x : F.obj A}
    (hx : ∃ x' : F.obj A', F.map p x' = x) : O.ob p x = 0 := by
  obtain ⟨x', rfl⟩ := hx; exact O.ob_map_eq_zero p x'

/-- Obstructions along the identity morphism `𝟙 A` always vanish. -/
@[simp, grind =] theorem ob_id {F : ArtinLocalAlg W k ⥤ Type w} {V : Type z}
    [AddCommGroup V] [Module k V] (O : ObstructionTheory F V) (A : ArtinLocalAlg W k)
    (x : F.obj A) : O.ob (𝟙 A) x = 0 := by
  simpa using O.ob_map_eq_zero (𝟙 A) x

/-- Identically zero obstruction theory on `F` with values in any `k`-vector space `V`. -/
noncomputable def trivial (F : ArtinLocalAlg W k ⥤ Type w) (V : Type z)
    [AddCommGroup V] [Module k V] : ObstructionTheory F V where
  ob _ _ _ := 0
  naturality _ _ _ _ _ _ _ _ := by simp
  ob_map_eq_zero _ _ _ := rfl

/-- The obstruction map of `ObstructionTheory.trivial F V` is identically zero. -/
@[simp, grind =] theorem trivial_ob (F : ArtinLocalAlg W k ⥤ Type w) (V : Type z)
    [AddCommGroup V] [Module k V] {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [IsAnnihilatedHom p]
    (x : F.obj A) : (ObstructionTheory.trivial F V).ob p x = 0 := rfl

/-- Any obstruction theory valued in a subsingleton `k`-module equals `trivial`. -/
theorem eq_trivial_of_subsingleton {F : ArtinLocalAlg W k ⥤ Type w} {V : Type z}
    [AddCommGroup V] [Module k V] [Subsingleton V] (O : ObstructionTheory F V) :
    O = ObstructionTheory.trivial F V :=
  ObstructionTheory.ext fun _ _ _ ↦ Subsingleton.elim _ _

/-- When `V` is a subsingleton, `ObstructionTheory F V` has a unique inhabitant. -/
noncomputable instance instUniqueOfSubsingleton (F : ArtinLocalAlg W k ⥤ Type w)
    (V : Type z) [AddCommGroup V] [Module k V] [Subsingleton V] :
    Unique (ObstructionTheory F V) where
  default := ObstructionTheory.trivial F V
  uniq O := O.eq_trivial_of_subsingleton

/-- Canonical zero obstruction theory on `F` with obstruction space `PUnit`. -/
noncomputable def zero (F : ArtinLocalAlg W k ⥤ Type w) :
    ObstructionTheory F PUnit :=
  ObstructionTheory.trivial F PUnit

/-- Definitional identity `ObstructionTheory.zero F = ObstructionTheory.trivial F PUnit`. -/
theorem zero_def (F : ArtinLocalAlg W k ⥤ Type w) :
    ObstructionTheory.zero F = ObstructionTheory.trivial F PUnit := rfl

/-- The obstruction map of `ObstructionTheory.zero F` is identically zero. -/
@[simp, grind =] theorem zero_ob (F : ArtinLocalAlg W k ⥤ Type w)
    {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [IsAnnihilatedHom p] (x : F.obj A) :
    (ObstructionTheory.zero F).ob p x = 0 := rfl

/-- Completeness of `O : ObstructionTheory F V`: vanishing of `O.ob p x` characterizes
liftability of `x` along every annihilated extension `p : A' ⟶ A`. -/
def IsComplete {F : ArtinLocalAlg W k ⥤ Type w} {V : Type z}
    [AddCommGroup V] [Module k V] (O : ObstructionTheory F V) : Prop :=
  ∀ {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [IsAnnihilatedHom p] (x : F.obj A),
    O.ob p x = 0 ↔ ∃ x' : F.obj A', F.map p x' = x

/-- Unfolding characterization of `ObstructionTheory.IsComplete O`. -/
@[grind =] theorem isComplete_iff {F : ArtinLocalAlg W k ⥤ Type w}
    {V : Type z} [AddCommGroup V] [Module k V] (O : ObstructionTheory F V) :
    O.IsComplete ↔ ∀ {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [IsAnnihilatedHom p] (x : F.obj A),
      O.ob p x = 0 ↔ ∃ x' : F.obj A', F.map p x' = x := Iff.rfl

/-- For a complete obstruction theory `O`, `O.ob p x = 0` iff `x` lifts along `p`. -/
theorem IsComplete.ob_eq_zero_iff {F : ArtinLocalAlg W k ⥤ Type w} {V : Type z}
    [AddCommGroup V] [Module k V] {O : ObstructionTheory F V} (hO : O.IsComplete)
    {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [IsAnnihilatedHom p] (x : F.obj A) :
    O.ob p x = 0 ↔ ∃ x' : F.obj A', F.map p x' = x := hO p x

/-- Constructor for `ObstructionTheory.IsComplete` from the sufficiency direction
`O.ob p x = 0 → ∃ x', F.map p x' = x` (necessity holds automatically by soundness). -/
theorem IsComplete.of_exists_of_ob_eq_zero {F : ArtinLocalAlg W k ⥤ Type w}
    {V : Type z} [AddCommGroup V] [Module k V] {O : ObstructionTheory F V}
    (h : ∀ {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [IsAnnihilatedHom p] (x : F.obj A),
      O.ob p x = 0 → ∃ x' : F.obj A', F.map p x' = x) : O.IsComplete :=
  fun p _ x ↦ ⟨h p x, O.ob_eq_zero_of_exists_map_eq p⟩

/-- If `O : ObstructionTheory F V` is complete and `O.ob p x = 0`, then `x` lifts along `p`. -/
theorem IsComplete.exists_of_ob_eq_zero {F : ArtinLocalAlg W k ⥤ Type w}
    {V : Type z} [AddCommGroup V] [Module k V] {O : ObstructionTheory F V} (hO : O.IsComplete)
    {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [IsAnnihilatedHom p] {x : F.obj A}
    (hx : O.ob p x = 0) : ∃ x' : F.obj A', F.map p x' = x :=
  (hO.ob_eq_zero_iff p x).mp hx

end ObstructionTheory

end ObstructionTheory

section IsCompatible
variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]

/-- Compatibility of a `k`-linear map `ω : V_F →ₗ[k] V_G` with `η : F ⟶ G` between obstruction
theories `O_F : ObstructionTheory F V_F` and `O_G : ObstructionTheory G V_G`. -/
def ObstructionTheory.IsCompatible {F G : ArtinLocalAlg W k ⥤ Type w}
    {V_F : Type z} [AddCommGroup V_F] [Module k V_F]
    {V_G : Type z'} [AddCommGroup V_G] [Module k V_G]
    (O_F : ObstructionTheory F V_F) (O_G : ObstructionTheory G V_G)
    (η : F ⟶ G) (ω : V_F →ₗ[k] V_G) : Prop :=
  ∀ {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [IsAnnihilatedHom p] (x : F.obj A),
    O_G.ob p (η.app A x) = LinearMap.rTensor (AnnihilatedKer p) ω (O_F.ob p x)

/-- Unfolding characterization of `ObstructionTheory.IsCompatible O_F O_G η ω`. -/
@[grind =] theorem ObstructionTheory.isCompatible_iff {F G : ArtinLocalAlg W k ⥤ Type w}
    {V_F : Type z} [AddCommGroup V_F] [Module k V_F]
    {V_G : Type z'} [AddCommGroup V_G] [Module k V_G]
    (O_F : ObstructionTheory F V_F) (O_G : ObstructionTheory G V_G)
    (η : F ⟶ G) (ω : V_F →ₗ[k] V_G) :
    ObstructionTheory.IsCompatible O_F O_G η ω ↔
      ∀ {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [IsAnnihilatedHom p] (x : F.obj A),
        O_G.ob p (η.app A x) = LinearMap.rTensor (AnnihilatedKer p) ω (O_F.ob p x) := Iff.rfl

/-- Compatibility equation `O_G.ob p (η.app A x) = rTensor ω (O_F.ob p x)`. -/
theorem ObstructionTheory.IsCompatible.ob_app_eq {F G : ArtinLocalAlg W k ⥤ Type w}
    {V_F : Type z} [AddCommGroup V_F] [Module k V_F]
    {V_G : Type z'} [AddCommGroup V_G] [Module k V_G]
    {O_F : ObstructionTheory F V_F} {O_G : ObstructionTheory G V_G}
    {η : F ⟶ G} {ω : V_F →ₗ[k] V_G} (h : ObstructionTheory.IsCompatible O_F O_G η ω)
    {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [IsAnnihilatedHom p] (x : F.obj A) :
    O_G.ob p (η.app A x) = LinearMap.rTensor (AnnihilatedKer p) ω (O_F.ob p x) := h p x

/-- The identity linear map is compatible with the identity natural transformation. -/
theorem ObstructionTheory.isCompatible_id {F : ArtinLocalAlg W k ⥤ Type w} {V : Type z}
    [AddCommGroup V] [Module k V] (O : ObstructionTheory F V) :
    ObstructionTheory.IsCompatible O O (𝟙 F) LinearMap.id :=
  fun _ _ _ ↦ by simp

/-- Composition closure for compatible obstruction maps along `F ⟶ G ⟶ H`. -/
theorem ObstructionTheory.IsCompatible.comp {F G H : ArtinLocalAlg W k ⥤ Type w}
    {V_F : Type z} [AddCommGroup V_F] [Module k V_F]
    {V_G : Type z'} [AddCommGroup V_G] [Module k V_G]
    {V_H : Type z''} [AddCommGroup V_H] [Module k V_H]
    {O_F : ObstructionTheory F V_F} {O_G : ObstructionTheory G V_G}
    {O_H : ObstructionTheory H V_H} {η : F ⟶ G} {θ : G ⟶ H}
    {ω₁ : V_F →ₗ[k] V_G} {ω₂ : V_G →ₗ[k] V_H}
    (h₁ : ObstructionTheory.IsCompatible O_F O_G η ω₁)
    (h₂ : ObstructionTheory.IsCompatible O_G O_H θ ω₂) :
    ObstructionTheory.IsCompatible O_F O_H (η ≫ θ) (ω₂.comp ω₁) :=
  fun p _ x ↦ by
    rw [NatTrans.comp_app_apply, h₂.ob_app_eq, h₁.ob_app_eq, ← LinearMap.rTensor_comp_apply]

/-- Every `k`-linear map into a `[Subsingleton V_G]` obstruction space is compatible with any
natural transformation `η : F ⟶ G`. -/
theorem ObstructionTheory.isCompatible_of_subsingleton {F G : ArtinLocalAlg W k ⥤ Type w}
    {V_F : Type z} [AddCommGroup V_F] [Module k V_F]
    {V_G : Type z'} [AddCommGroup V_G] [Module k V_G] [Subsingleton V_G]
    (O_F : ObstructionTheory F V_F) (O_G : ObstructionTheory G V_G)
    (η : F ⟶ G) (ω : V_F →ₗ[k] V_G) : ObstructionTheory.IsCompatible O_F O_G η ω :=
  fun _ _ _ ↦ Subsingleton.elim _ _

/-- The zero linear map `V_F →ₗ[k] PUnit` is compatible with any `η : F ⟶ G` into
`ObstructionTheory.zero G`. -/
theorem ObstructionTheory.isCompatible_zero_right {F G : ArtinLocalAlg W k ⥤ Type w}
    {V_F : Type z} [AddCommGroup V_F] [Module k V_F]
    (O_F : ObstructionTheory F V_F) (η : F ⟶ G) :
    ObstructionTheory.IsCompatible O_F (ObstructionTheory.zero G) η 0 :=
  ObstructionTheory.isCompatible_of_subsingleton O_F (ObstructionTheory.zero G) η 0

end IsCompatible

section Criteria
variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]

/-- Split vanishing: along any annihilated extension `p : A' ⟶ A` admitting a section `s : A ⟶ A'`
with `s ≫ p = 𝟙 A`, every obstruction `O.ob p x` vanishes. -/
theorem ObstructionTheory.ob_eq_zero_of_section {F : ArtinLocalAlg W k ⥤ Type w} {V : Type z}
    [AddCommGroup V] [Module k V] (O : ObstructionTheory F V) {A' A : ArtinLocalAlg W k}
    (p : A' ⟶ A) [IsAnnihilatedHom p] {s : A ⟶ A'} (hs : s ≫ p = 𝟙 A) (x : F.obj A) :
    O.ob p x = 0 := by
  have hx : F.map p (F.map s x) = x := by
    rw [← Functor.map_comp_apply, hs, Functor.map_id_apply]
  rw [← hx]; exact O.ob_map_eq_zero p (F.map s x)

/-- If `O : ObstructionTheory F V` is complete and `V` is a subsingleton, then `F.map p` is
surjective for every annihilated extension `p`. -/
theorem ObstructionTheory.surjective_map_of_isComplete_of_subsingleton
    {F : ArtinLocalAlg W k ⥤ Type w} {V : Type z} [AddCommGroup V] [Module k V] [Subsingleton V]
    (O : ObstructionTheory F V) (hO : O.IsComplete) {A' A : ArtinLocalAlg W k} (p : A' ⟶ A)
    [IsAnnihilatedHom p] : Function.Surjective (F.map p) := fun x ↦
  hO.exists_of_ob_eq_zero p (Subsingleton.elim (O.ob p x) 0)

/-- If `F` admits a complete obstruction theory valued in a subsingleton `k`-module, then `F` is
unobstructed. -/
theorem ObstructionTheory.isUnobstructedFunctor_of_isComplete_of_subsingleton
    {F : ArtinLocalAlg W k ⥤ Type w} {V : Type z} [AddCommGroup V] [Module k V] [Subsingleton V]
    (O : ObstructionTheory F V) (hO : O.IsComplete) : IsUnobstructedFunctor F :=
  ⟨fun p hp ↦ by
    let _ : IsAnnihilatedHom p := hp.isAnnihilatedHom
    exact O.surjective_map_of_isComplete_of_subsingleton hO p⟩

/-- Every unobstructed functor has complete subsingleton obstruction theories. -/
theorem ObstructionTheory.isComplete_of_isUnobstructedFunctor_of_subsingleton
    {F : ArtinLocalAlg W k ⥤ Type w} {V : Type z} [AddCommGroup V] [Module k V] [Subsingleton V]
    (O : ObstructionTheory F V) [hF : IsUnobstructedFunctor F] : O.IsComplete :=
  fun p _ x ↦ iff_of_true (Subsingleton.elim _ _)
    ((isUnobstructedFunctor_iff_forall_surjective F).mp hF p IsAnnihilatedHom.surjective x)

/-- Completeness of `ObstructionTheory.zero F` is equivalent to `IsUnobstructedFunctor F`. -/
@[grind =] theorem ObstructionTheory.isComplete_zero_iff (F : ArtinLocalAlg W k ⥤ Type w) :
    (ObstructionTheory.zero F).IsComplete ↔ IsUnobstructedFunctor F :=
  ⟨(ObstructionTheory.zero F).isUnobstructedFunctor_of_isComplete_of_subsingleton,
   fun h ↦
     let _ := h
     (ObstructionTheory.zero F).isComplete_of_isUnobstructedFunctor_of_subsingleton⟩

/-- **Standard Smoothness Criterion**: if `F` and `G` satisfy `(H0)` and `(H2)`, `G` satisfies
`(H1)`, `O_F` is complete, `ω : V_F →ₗ[k] V_G` is compatible with `η : F ⟶ G`,
`TangentSpace.mapLinear η` is surjective, and `ω` is injective, then `η` is formally smooth on
small extensions. -/
theorem isFormallySmoothNatTrans_of_obstruction {F G : ArtinLocalAlg W k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH1 G]
    [HasSchlessingerH2 G] {V_F : Type z} [AddCommGroup V_F] [Module k V_F]
    {V_G : Type z'} [AddCommGroup V_G] [Module k V_G]
    (O_F : ObstructionTheory F V_F) (O_G : ObstructionTheory G V_G) {η : F ⟶ G}
    {ω : V_F →ₗ[k] V_G} (hO_F : O_F.IsComplete)
    (hcompat : ObstructionTheory.IsCompatible O_F O_G η ω)
    (hdη : Function.Surjective (TangentSpace.mapLinear η)) (hω : Function.Injective ω) :
    IsSmallExtSmoothNatTrans η where
  surjective_relPullbackMap_of_isSmallExtension {A' A} p hp := by
    rintro ⟨⟨x, y'⟩, hy'⟩
    let _ : IsAnnihilatedHom p := hp.isAnnihilatedHom
    have hobG : O_G.ob p (η.app A x) = 0 := by rw [← hy']; exact O_G.ob_map_eq_zero p y'
    have hrT : LinearMap.rTensor (AnnihilatedKer p) ω (O_F.ob p x) = 0 :=
      (hcompat.ob_app_eq p x).symm.trans hobG
    have hinj : Function.Injective (LinearMap.rTensor (AnnihilatedKer p) ω) :=
      Module.Flat.rTensor_preserves_injective_linearMap ω hω
    obtain ⟨x'₀, hx'₀⟩ := hO_F.exists_of_ob_eq_zero p (hinj (hrT.trans (map_zero _).symm))
    have hmapG : G.map p (η.app A' x'₀) = G.map p y' := by
      rw [← NatTrans.naturality_apply, hx'₀, hy']
    obtain ⟨_, t, ht0, hker, _⟩ := (isSmallExtension_iff p).mp hp
    let tKer : AnnihilatedKer p := ⟨t, hker.symm ▸ Ideal.mem_span_singleton_self t⟩
    obtain ⟨w, hw⟩ := exists_smallExtAct_eq_of_map_eq hp ht0 hker hmapG
    obtain ⟨v, rfl⟩ := hdη w
    refine ⟨smallExtAct p tKer v x'₀, Subtype.ext (Prod.ext ?_ ?_)⟩
    · rw [relPullbackMap_apply_fst, smallExtAct_map, hx'₀]
    · rw [relPullbackMap_apply_snd, app_smallExtAct, hw]

/-- Under the hypotheses of `isFormallySmoothNatTrans_of_obstruction`, `relPullbackMap η q` is
surjective for every surjective morphism `q` in `ArtinLocalAlg W k`. -/
theorem surjective_relPullbackMap_of_obstruction {F G : ArtinLocalAlg W k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH1 G]
    [HasSchlessingerH2 G] {V_F : Type z} [AddCommGroup V_F] [Module k V_F]
    {V_G : Type z'} [AddCommGroup V_G] [Module k V_G]
    (O_F : ObstructionTheory F V_F) (O_G : ObstructionTheory G V_G) {η : F ⟶ G}
    {ω : V_F →ₗ[k] V_G} (hO_F : O_F.IsComplete)
    (hcompat : ObstructionTheory.IsCompatible O_F O_G η ω)
    (hdη : Function.Surjective (TangentSpace.mapLinear η)) (hω : Function.Injective ω)
    {B' B : ArtinLocalAlg W k} {q : B' ⟶ B} (hq : Function.Surjective q.hom.left.hom) :
    Function.Surjective (relPullbackMap η q) := by
  have := isFormallySmoothNatTrans_of_obstruction O_F O_G hO_F hcompat hdη hω
  exact surjective_relPullbackMap_of_surjective η hq

/-- **Standard Hull Criterion**: if `F` and `G` satisfy `(H0)` and `(H2)`, `G` satisfies `(H1)`,
`O_F` is complete, `ω : V_F →ₗ[k] V_G` is compatible with `η : F ⟶ G`,
`TangentSpace.mapLinear η` is bijective, and `ω` is injective, then `η` is a hull morphism. -/
theorem isHullMorphism_of_obstruction {F G : ArtinLocalAlg W k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH1 G]
    [HasSchlessingerH2 G] {V_F : Type z} [AddCommGroup V_F] [Module k V_F]
    {V_G : Type z'} [AddCommGroup V_G] [Module k V_G]
    (O_F : ObstructionTheory F V_F) (O_G : ObstructionTheory G V_G) {η : F ⟶ G}
    {ω : V_F →ₗ[k] V_G} (hO_F : O_F.IsComplete)
    (hcompat : ObstructionTheory.IsCompatible O_F O_G η ω)
    (hdη : Function.Bijective (TangentSpace.mapLinear η)) (hω : Function.Injective ω) :
    IsHullMorphism η :=
  have := isFormallySmoothNatTrans_of_obstruction O_F O_G hO_F hcompat hdη.2 hω
  { bijective_mapLinear := hdη }

/-- **Standard Isomorphism Criterion**: if `F` satisfies `(H0)`–`(H2)`, `G` satisfies `(H0)`–`(H2)`
and `(H4)`, `O_F` is complete, `ω : V_F →ₗ[k] V_G` is compatible with `η : F ⟶ G`,
`TangentSpace.mapLinear η` is bijective, and `ω` is injective, then `η` is a natural isomorphism. -/
theorem isIso_of_obstruction {F G : ArtinLocalAlg W k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH1 F] [HasSchlessingerH2 F]
    [HasSchlessingerH0 G] [HasSchlessingerH1 G] [HasSchlessingerH2 G] [HasSchlessingerH4 G]
    {V_F : Type z} [AddCommGroup V_F] [Module k V_F]
    {V_G : Type z'} [AddCommGroup V_G] [Module k V_G]
    (O_F : ObstructionTheory F V_F) (O_G : ObstructionTheory G V_G) {η : F ⟶ G}
    {ω : V_F →ₗ[k] V_G} (hO_F : O_F.IsComplete)
    (hcompat : ObstructionTheory.IsCompatible O_F O_G η ω)
    (hdη : Function.Bijective (TangentSpace.mapLinear η)) (hω : Function.Injective ω) :
    IsIso η := by
  have := isHullMorphism_of_obstruction O_F O_G hO_F hcompat hdη hω
  exact isIso_of_isHullMorphism η

end Criteria

section SqZeroMaxIdealWitness

/-- Square-zero maximal-ideal deformation functor `A ↦ {a ∈ 𝔪_A | a * a = 0}` on
`ArtinLocalAlg W k`. -/
def sqZeroMaxIdealDefFunctor (W : Type u) [CommRing W] (k : Type v) [Field k] [Algebra W k] :
    ArtinLocalAlg W k ⥤ Type v where
  obj A := {a : A.obj.left // a ∈ maximalIdeal A.obj.left ∧ a * a = 0}
  map φ := TypeCat.ofHom fun x ↦ ⟨φ.hom.left.hom x.1,
    ⟨augmentation_eq_zero_iff.mp
      ((augmentation_hom_apply φ x.1).trans (augmentation_eq_zero_iff.mpr x.2.1)),
     by rw [← map_mul, x.2.2, map_zero]⟩⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl

/-- Definitional object action of `sqZeroMaxIdealDefFunctor W k` on `A : ArtinLocalAlg W k`. -/
theorem sqZeroMaxIdealDefFunctor_def (W : Type u) [CommRing W] (k : Type v) [Field k]
    [Algebra W k] (A : ArtinLocalAlg W k) :
    (sqZeroMaxIdealDefFunctor W k).obj A =
      {a : A.obj.left // a ∈ maximalIdeal A.obj.left ∧ a * a = 0} := rfl

/-- Underlying ring element of `(sqZeroMaxIdealDefFunctor W k).map φ x`. -/
@[simp, grind =] theorem sqZeroMaxIdealDefFunctor_map_coe {W : Type u} [CommRing W] {k : Type v}
    [Field k] [Algebra W k] {A B : ArtinLocalAlg W k} (φ : A ⟶ B)
    (x : (sqZeroMaxIdealDefFunctor W k).obj A) :
    Subtype.val (p := fun a : B.obj.left ↦ a ∈ maximalIdeal B.obj.left ∧ a * a = 0)
      ((sqZeroMaxIdealDefFunctor W k).map φ x) =
    φ.hom.left.hom
      (Subtype.val (p := fun a : A.obj.left ↦ a ∈ maximalIdeal A.obj.left ∧ a * a = 0) x) := rfl

private theorem bijective_pullback_sqZeroMaxIdealDefFunctor {W : Type u} [CommRing W]
    {k : Type v} [Field k] [Algebra W k] {A' A'' A : ArtinLocalAlg W k} (f : A' ⟶ A)
    (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom) :
    Function.Bijective (schlessingerPullbackMap (sqZeroMaxIdealDefFunctor W k) f g hg) := by
  refine ⟨fun x y h ↦ ?_, fun ⟨⟨m₁, m₂⟩, hq⟩ ↦ ?_⟩
  · have h₁ : x.1.1.1 = y.1.1.1 := by
      have hf := congrArg
        (fun r ↦ Subtype.val (p := fun a : A'.obj.left ↦ a ∈ maximalIdeal _ ∧ a * a = 0) r.1.1) h
      rwa [schlessingerPullbackMap_apply_fst, schlessingerPullbackMap_apply_fst,
        sqZeroMaxIdealDefFunctor_map_coe, sqZeroMaxIdealDefFunctor_map_coe,
        pullbackFst_hom_left_hom_apply, pullbackFst_hom_left_hom_apply] at hf
    have h₂ : x.1.1.2 = y.1.1.2 := by
      have hs := congrArg
        (fun r ↦ Subtype.val (p := fun a : A''.obj.left ↦ a ∈ maximalIdeal _ ∧ a * a = 0) r.1.2) h
      rwa [schlessingerPullbackMap_apply_snd, schlessingerPullbackMap_apply_snd,
        sqZeroMaxIdealDefFunctor_map_coe, sqZeroMaxIdealDefFunctor_map_coe,
        pullbackSnd_hom_left_hom_apply, pullbackSnd_hom_left_hom_apply] at hs
    exact Subtype.ext (Subtype.ext (Prod.ext h₁ h₂))
  · let zP : (ArtinLocalAlg.pullback f g hg).obj.left := ⟨(m₁.1, m₂.1), congrArg Subtype.val hq⟩
    have hzP_max : zP ∈ maximalIdeal (ArtinLocalAlg.pullback f g hg).obj.left :=
      augmentation_eq_zero_iff.mp <|
        ((DFunLike.congr_fun (augmentation_pullback f g hg) zP).trans
          (pullbackAugmentation_apply f g zP)).trans (augmentation_eq_zero_iff.mpr m₁.2.1)
    have hzP_sq : zP * zP = 0 := Subtype.ext (Prod.ext m₁.2.2 m₂.2.2)
    exact ⟨⟨zP, hzP_max, hzP_sq⟩, Subtype.ext (Prod.ext
      (Subtype.ext (pullbackFst_hom_left_hom_apply f g hg zP))
      (Subtype.ext (pullbackSnd_hom_left_hom_apply f g hg zP)))⟩

/-- `sqZeroMaxIdealDefFunctor W k` satisfies `(H0)`. -/
instance instHasSchlessingerH0SqZeroMaxIdealDefFunctor (W : Type u) [CommRing W] (k : Type v)
    [Field k] [Algebra W k] : HasSchlessingerH0 (sqZeroMaxIdealDefFunctor W k) :=
  ⟨⟨⟨⟨⟨(0 : (residue W k).obj.left), Submodule.zero_mem _, mul_zero 0⟩⟩,
    fun x ↦ Subtype.ext <|
      (DFunLike.congr_fun augmentation_residue x.1).symm.trans
        (augmentation_eq_zero_iff.mpr x.2.1)⟩⟩⟩

/-- `sqZeroMaxIdealDefFunctor W k` satisfies `(H1)`. -/
instance instHasSchlessingerH1SqZeroMaxIdealDefFunctor (W : Type u) [CommRing W] (k : Type v)
    [Field k] [Algebra W k] : HasSchlessingerH1 (sqZeroMaxIdealDefFunctor W k) :=
  ⟨fun f g hg ↦ (bijective_pullback_sqZeroMaxIdealDefFunctor f g hg.surjective).2⟩

/-- `sqZeroMaxIdealDefFunctor W k` satisfies `(H2)`. -/
instance instHasSchlessingerH2SqZeroMaxIdealDefFunctor (W : Type u) [CommRing W] (k : Type v)
    [Field k] [Algebra W k] : HasSchlessingerH2 (sqZeroMaxIdealDefFunctor W k) :=
  ⟨fun A' ↦ bijective_pullback_sqZeroMaxIdealDefFunctor
    (toResidue A') (toResidue (dualNumbers W k)) _⟩

/-- `sqZeroMaxIdealDefFunctor W k` satisfies `(H4)`. -/
instance instHasSchlessingerH4SqZeroMaxIdealDefFunctor (W : Type u) [CommRing W] (k : Type v)
    [Field k] [Algebra W k] : HasSchlessingerH4 (sqZeroMaxIdealDefFunctor W k) :=
  ⟨fun f hf ↦ bijective_pullback_sqZeroMaxIdealDefFunctor f f hf.surjective⟩

/-- Inclusion natural transformation `sqZeroMaxIdealDefFunctor W k ⟶ maxIdealDefFunctor W k`. -/
def sqZeroToMaxIdealNatTrans (W : Type u) [CommRing W] (k : Type v) [Field k] [Algebra W k] :
    sqZeroMaxIdealDefFunctor W k ⟶ maxIdealDefFunctor W k where
  app _ := TypeCat.ofHom fun x ↦ ⟨x.1, x.2.1⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl

/-- Definitional component formula for `sqZeroToMaxIdealNatTrans W k`. -/
theorem sqZeroToMaxIdealNatTrans_def (W : Type u) [CommRing W] (k : Type v) [Field k]
    [Algebra W k] (A : ArtinLocalAlg W k) (x : (sqZeroMaxIdealDefFunctor W k).obj A) :
    (sqZeroToMaxIdealNatTrans W k).app A x = ⟨x.1, x.2.1⟩ := rfl

/-- Underlying ring element of `(sqZeroToMaxIdealNatTrans W k).app A x`. -/
@[simp, grind =] theorem sqZeroToMaxIdealNatTrans_app_coe {W : Type u} [CommRing W] {k : Type v}
    [Field k] [Algebra W k] {A : ArtinLocalAlg W k} (x : (sqZeroMaxIdealDefFunctor W k).obj A) :
    Subtype.val (p := (· ∈ maximalIdeal A.obj.left))
      ((sqZeroToMaxIdealNatTrans W k).app A x) = x.1 := rfl

private theorem mul_self_eq_zero_of_mem_maximalIdeal_dualNumbers {W : Type u} [CommRing W]
    {k : Type v} [Field k] [Algebra W k] {m : (dualNumbers W k).obj.left}
    (hm : m ∈ maximalIdeal (dualNumbers W k).obj.left) : m * m = 0 := by
  let mk : k[ε] := m
  have heq : mk = TrivSqZeroExt.inr (maximalIdealDualNumbersEquiv W k ⟨m, hm⟩) :=
    congrArg (fun u : maximalIdeal (dualNumbers W k).obj.left ↦ (u.1 : k[ε]))
      ((maximalIdealDualNumbersEquiv W k).symm_apply_apply ⟨m, hm⟩).symm
  change mk * mk = 0
  rw [heq, TrivSqZeroExt.inr_mul_inr]

/-- The inclusion `sqZeroToMaxIdealNatTrans W k` induces a bijective differential on tangent
spaces. -/
theorem bijective_mapLinear_sqZeroToMaxIdealNatTrans (W : Type u) [CommRing W] (k : Type v)
    [Field k] [Algebra W k] :
    Function.Bijective (TangentSpace.mapLinear (sqZeroToMaxIdealNatTrans W k)) := by
  refine ⟨fun u v h ↦ TangentSpace.ext (Subtype.ext ?_), fun y ↦ ?_⟩
  · exact congrArg (fun w : TangentSpace (maxIdealDefFunctor W k) ↦
      Subtype.val (p := (· ∈ maximalIdeal _)) w.val) h
  · let ym : maximalIdeal (dualNumbers W k).obj.left := y.val
    exact ⟨⟨⟨ym.1, ym.2, mul_self_eq_zero_of_mem_maximalIdeal_dualNumbers ym.2⟩⟩,
      TangentSpace.ext (Subtype.ext rfl)⟩

/-- Canonical `k`-linear isomorphism `TangentSpace (sqZeroMaxIdealDefFunctor W k) ≃ₗ[k] k`. -/
noncomputable def sqZeroMaxIdealTangentLinearEquiv (W : Type u) [CommRing W] (k : Type v)
    [Field k] [Algebra W k] : TangentSpace (sqZeroMaxIdealDefFunctor W k) ≃ₗ[k] k :=
  (LinearEquiv.ofBijective (TangentSpace.mapLinear (sqZeroToMaxIdealNatTrans W k))
    (bijective_mapLinear_sqZeroToMaxIdealNatTrans W k)).trans (maxIdealTangentLinearEquiv W k)

/-- Definitional factorization of `sqZeroMaxIdealTangentLinearEquiv W k` through
`maxIdealTangentLinearEquiv W k`. -/
theorem sqZeroMaxIdealTangentLinearEquiv_def (W : Type u) [CommRing W] (k : Type v) [Field k]
    [Algebra W k] (v : TangentSpace (sqZeroMaxIdealDefFunctor W k)) :
    sqZeroMaxIdealTangentLinearEquiv W k v =
      maxIdealTangentLinearEquiv W k
        (TangentSpace.mapLinear (sqZeroToMaxIdealNatTrans W k) v) := rfl

/-- Evaluating `sqZeroMaxIdealTangentLinearEquiv W k` extracts the `ε`-coefficient. -/
@[simp, grind =] theorem sqZeroMaxIdealTangentLinearEquiv_apply (W : Type u) [CommRing W]
    (k : Type v) [Field k] [Algebra W k] (v : TangentSpace (sqZeroMaxIdealDefFunctor W k)) :
    sqZeroMaxIdealTangentLinearEquiv W k v = TrivSqZeroExt.snd (R := k) (M := k) v.val.1 := rfl

/-- Underlying dual-number element of `(sqZeroMaxIdealTangentLinearEquiv W k).symm c`. -/
@[simp, grind =] theorem sqZeroMaxIdealTangentLinearEquiv_symm_apply_coe (W : Type u)
    [CommRing W] (k : Type v) [Field k] [Algebra W k] (c : k) :
    (((sqZeroMaxIdealTangentLinearEquiv W k).symm c).val.1 : k[ε]) = TrivSqZeroExt.inr c := by
  let x := ((sqZeroMaxIdealTangentLinearEquiv W k).symm c).val
  have hsnd : TrivSqZeroExt.snd (R := k) (M := k) (x.1 : k[ε]) = c :=
    (sqZeroMaxIdealTangentLinearEquiv W k).apply_symm_apply c
  have hfst : TrivSqZeroExt.fst (R := k) (M := k) (x.1 : k[ε]) = 0 :=
    (DFunLike.congr_fun augmentation_dualNumbers x.1).symm.trans
      (augmentation_eq_zero_iff.mpr x.2.1)
  exact TrivSqZeroExt.ext hfst hsnd

/-- `sqZeroMaxIdealDefFunctor W k` satisfies `(H3)`. -/
instance instHasSchlessingerH3SqZeroMaxIdealDefFunctor (W : Type u) [CommRing W] (k : Type v)
    [Field k] [Algebra W k] : HasSchlessingerH3 (sqZeroMaxIdealDefFunctor W k) :=
  { finite_tangentSpace := Module.Finite.equiv (sqZeroMaxIdealTangentLinearEquiv W k).symm }

/-- `TangentSpace (sqZeroMaxIdealDefFunctor W k)` is finite-dimensional over `k`. -/
instance instModuleFiniteTangentSpaceSqZeroMaxIdealDefFunctor (W : Type u) [CommRing W]
    (k : Type v) [Field k] [Algebra W k] :
    Module.Finite k (TangentSpace (sqZeroMaxIdealDefFunctor W k)) :=
  HasSchlessingerH3.finite_tangentSpace

/-- The tangent space of `sqZeroMaxIdealDefFunctor W k` has `k`-dimension `1`. -/
theorem finrank_tangentSpace_sqZeroMaxIdealDefFunctor (W : Type u) [CommRing W] (k : Type v)
    [Field k] [Algebra W k] :
    Module.finrank k (TangentSpace (sqZeroMaxIdealDefFunctor W k)) = 1 :=
  (sqZeroMaxIdealTangentLinearEquiv W k).finrank_eq.trans (Module.finrank_self k)

private theorem lift_mem_maximalIdeal_of_sqZero {W : Type u} [CommRing W] {k : Type v} [Field k]
    [Algebra W k] {A' A : ArtinLocalAlg W k} (p : A' ⟶ A)
    {x : (sqZeroMaxIdealDefFunctor W k).obj A} {a' : A'.obj.left}
    (ha' : p.hom.left.hom a' = x.1) : a' ∈ maximalIdeal A'.obj.left := by
  rw [← augmentation_eq_zero_iff, ← augmentation_hom_apply p, ha']
  exact augmentation_eq_zero_iff.mpr x.2.1

private theorem lift_mul_self_eq_of_isAnnihilatedHom {W : Type u} [CommRing W] {k : Type v}
    [Field k] [Algebra W k] {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [hp : IsAnnihilatedHom p]
    {x : (sqZeroMaxIdealDefFunctor W k).obj A} {a'₁ a'₂ : A'.obj.left}
    (h₁ : p.hom.left.hom a'₁ = x.1) (h₂ : p.hom.left.hom a'₂ = x.1) :
    a'₁ * a'₁ = a'₂ * a'₂ := by
  have hz : a'₂ - a'₁ ∈ RingHom.ker p.hom.left.hom := by
    rw [RingHom.mem_ker, map_sub, h₂, h₁, sub_self]
  have ha'₁_max : a'₁ ∈ maximalIdeal A'.obj.left := lift_mem_maximalIdeal_of_sqZero p h₁
  have hz_max : a'₂ - a'₁ ∈ maximalIdeal A'.obj.left := ker_hom_le_maximalIdeal p hz
  have hmul₁ : a'₁ * (a'₂ - a'₁) = 0 := by
    rw [← Ideal.mem_bot, ← hp.maximalIdeal_mul_ker]
    exact Ideal.mul_mem_mul ha'₁_max hz
  have hmul₂ : (a'₂ - a'₁) * (a'₂ - a'₁) = 0 := by
    rw [← Ideal.mem_bot, ← hp.maximalIdeal_mul_ker]
    exact Ideal.mul_mem_mul hz_max hz
  have hsum : a'₂ = a'₁ + (a'₂ - a'₁) := (add_sub_cancel a'₁ a'₂).symm
  calc a'₁ * a'₁ = a'₁ * a'₁ + a'₁ * (a'₂ - a'₁) + (a'₂ - a'₁) * a'₁ +
        (a'₂ - a'₁) * (a'₂ - a'₁) := by
        rw [hmul₁, mul_comm (a'₂ - a'₁) a'₁, hmul₁, hmul₂, add_zero, add_zero, add_zero]
    _ = (a'₁ + (a'₂ - a'₁)) * (a'₁ + (a'₂ - a'₁)) := by ring
    _ = a'₂ * a'₂ := by rw [← hsum]

/-- Canonical one-dimensional obstruction theory `(k, ob)` on `sqZeroMaxIdealDefFunctor W k`
sending `a ∈ F_sq(A)` along `p : A' ⟶ A` to `1 ⊗ₜ[k] ⟨ã * ã, _⟩` for any lift `ã` of `a`. -/
noncomputable def sqZeroMaxIdealObstructionTheory (W : Type u) [CommRing W] (k : Type v)
    [Field k] [Algebra W k] : ObstructionTheory (sqZeroMaxIdealDefFunctor W k) k where
  ob {A' A} p _ x :=
    let a' := (IsAnnihilatedHom.surjective (f := p) x.1).choose
    let ha' := (IsAnnihilatedHom.surjective (f := p) x.1).choose_spec
    (1 : k) ⊗ₜ[k] ⟨a' * a', by rw [RingHom.mem_ker, map_mul, ha', x.2.2]⟩
  naturality {A' A B' B} p q _ _ φ' φ hcomm x := by
    let a' := (IsAnnihilatedHom.surjective (f := p) x.1).choose
    have ha' : p.hom.left.hom a' = x.1 :=
      (IsAnnihilatedHom.surjective (f := p) x.1).choose_spec
    let b' := (IsAnnihilatedHom.surjective (f := q)
      ((sqZeroMaxIdealDefFunctor W k).map φ x).1).choose
    have hb' : q.hom.left.hom b' = ((sqZeroMaxIdealDefFunctor W k).map φ x).1 :=
      (IsAnnihilatedHom.surjective (f := q)
        ((sqZeroMaxIdealDefFunctor W k).map φ x).1).choose_spec
    have hφa' : q.hom.left.hom (φ'.hom.left.hom a') =
        ((sqZeroMaxIdealDefFunctor W k).map φ x).1 := by
      have hc := congrArg (fun ψ ↦ ψ.hom.left.hom a') hcomm
      rw [comp_hom_left_hom_apply, comp_hom_left_hom_apply, ha'] at hc; exact hc
    have hsq_eq : b' * b' = φ'.hom.left.hom (a' * a') :=
      (lift_mul_self_eq_of_isAnnihilatedHom q hb' hφa').trans (map_mul _ a' a').symm
    change (1 : k) ⊗ₜ[k] (⟨b' * b', _⟩ : AnnihilatedKer q) =
      LinearMap.lTensor k (annihilatedKerMap p q φ' φ hcomm)
        ((1 : k) ⊗ₜ[k] ⟨a' * a', by rw [RingHom.mem_ker, map_mul, ha', x.2.2]⟩)
    rw [LinearMap.lTensor_tmul]
    exact congrArg ((1 : k) ⊗ₜ[k] ·) (AnnihilatedKer.ext hsq_eq)
  ob_map_eq_zero {A' A} p _ x' := by
    let a' := (IsAnnihilatedHom.surjective (f := p)
      ((sqZeroMaxIdealDefFunctor W k).map p x').1).choose
    have ha' : p.hom.left.hom a' = ((sqZeroMaxIdealDefFunctor W k).map p x').1 :=
      (IsAnnihilatedHom.surjective (f := p)
        ((sqZeroMaxIdealDefFunctor W k).map p x').1).choose_spec
    have hker0 : (⟨a' * a', by rw [RingHom.mem_ker, map_mul, ha']
                               exact ((sqZeroMaxIdealDefFunctor W k).map p x').2.2⟩ :
        AnnihilatedKer p) = 0 :=
      AnnihilatedKer.ext ((lift_mul_self_eq_of_isAnnihilatedHom p ha' rfl).trans x'.2.2)
    change (1 : k) ⊗ₜ[k] (⟨a' * a', _⟩ : AnnihilatedKer p) = 0
    rw [hker0, TensorProduct.tmul_zero]

/-- Lift-independent evaluation formula for `sqZeroMaxIdealObstructionTheory W k` using any
chosen preimage `a' : A'.obj.left` of `x.1` along `p`. -/
theorem sqZeroMaxIdealObstructionTheory_ob_of_lift {W : Type u} [CommRing W] {k : Type v}
    [Field k] [Algebra W k] {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [IsAnnihilatedHom p]
    (x : (sqZeroMaxIdealDefFunctor W k).obj A) {a' : A'.obj.left}
    (ha' : p.hom.left.hom a' = x.1) :
    (sqZeroMaxIdealObstructionTheory W k).ob p x =
      (1 : k) ⊗ₜ[k] ⟨a' * a', by rw [RingHom.mem_ker, map_mul, ha', x.2.2]⟩ := by
  let a'₀ := (IsAnnihilatedHom.surjective (f := p) x.1).choose
  have ha'₀ : p.hom.left.hom a'₀ = x.1 :=
    (IsAnnihilatedHom.surjective (f := p) x.1).choose_spec
  exact congrArg ((1 : k) ⊗ₜ[k] ·)
    (AnnihilatedKer.ext (lift_mul_self_eq_of_isAnnihilatedHom p ha'₀ ha'))

/-- The obstruction theory `sqZeroMaxIdealObstructionTheory W k` is complete. -/
theorem isComplete_sqZeroMaxIdealObstructionTheory (W : Type u) [CommRing W] (k : Type v)
    [Field k] [Algebra W k] : (sqZeroMaxIdealObstructionTheory W k).IsComplete :=
  ObstructionTheory.IsComplete.of_exists_of_ob_eq_zero fun p _ x hob ↦ by
    obtain ⟨a', ha'⟩ := IsAnnihilatedHom.surjective (f := p) x.1
    rw [sqZeroMaxIdealObstructionTheory_ob_of_lift p x ha'] at hob
    have hker0 : (⟨a' * a', by rw [RingHom.mem_ker, map_mul, ha', x.2.2]⟩ :
        AnnihilatedKer p) = 0 := by
      have hlid := congrArg (TensorProduct.lid k (AnnihilatedKer p)) hob
      rwa [TensorProduct.lid_tmul, one_smul, map_zero] at hlid
    exact ⟨⟨a', lift_mem_maximalIdeal_of_sqZero p ha', congrArg AnnihilatedKer.val hker0⟩,
      Subtype.ext ha'⟩

namespace ArtinLocalAlg
/-- The canonical reduction `cubeAlgToDualNumbers W k` is an annihilated extension. -/
instance instIsAnnihilatedHomCubeAlgToDualNumbers
    (W : Type u) [CommRing W] (k : Type v) [Field k] [Algebra W k] :
    IsAnnihilatedHom (cubeAlgToDualNumbers W k) :=
  isSmallExtension_cubeAlgToDualNumbers.isAnnihilatedHom
end ArtinLocalAlg

/-- The dual-number generator `ε` as an object of `(sqZeroMaxIdealDefFunctor W k).obj
(dualNumbers W k)`. -/
def sqZeroMaxIdealDualNumbersEps (W : Type u) [CommRing W] (k : Type v) [Field k] [Algebra W k] :
    (sqZeroMaxIdealDefFunctor W k).obj (dualNumbers W k) :=
  ⟨(DualNumber.eps : k[ε]), inr_mem_maximalIdeal_dualNumbers W k 1, DualNumber.eps_mul_eps⟩

/-- Definitional underlying element of `sqZeroMaxIdealDualNumbersEps W k`. -/
theorem sqZeroMaxIdealDualNumbersEps_def (W : Type u) [CommRing W] (k : Type v) [Field k]
    [Algebra W k] : (sqZeroMaxIdealDualNumbersEps W k).1 = (DualNumber.eps : k[ε]) := rfl

/-- Underlying dual-number element of `sqZeroMaxIdealDualNumbersEps W k` equals `DualNumber.eps`. -/
@[simp, grind =] theorem sqZeroMaxIdealDualNumbersEps_coe (W : Type u) [CommRing W] (k : Type v)
    [Field k] [Algebra W k] :
    ((sqZeroMaxIdealDualNumbersEps W k).1 : k[ε]) = DualNumber.eps := rfl

/-- Along `cubeAlgToDualNumbers W k : k[X]/(X³) ⟶ k[ε]`, the obstruction of `ε` in
`sqZeroMaxIdealObstructionTheory W k` is nonzero. -/
theorem ob_cubeAlgToDualNumbers_eps_ne_zero (W : Type u) [CommRing W] (k : Type v) [Field k]
    [Algebra W k] :
    (sqZeroMaxIdealObstructionTheory W k).ob (cubeAlgToDualNumbers W k)
      (sqZeroMaxIdealDualNumbersEps W k) ≠ 0 := by
  let r : (cubeAlg W k).obj.left := AdjoinRoot.root ((Polynomial.X : k[X]) ^ 3)
  have hr : (cubeAlgToDualNumbers W k).hom.left.hom r =
      (sqZeroMaxIdealDualNumbersEps W k).1 :=
    cubeAlgToDualNumbers_hom_left_hom_root W k
  rw [sqZeroMaxIdealObstructionTheory_ob_of_lift (cubeAlgToDualNumbers W k)
    (sqZeroMaxIdealDualNumbersEps W k) hr]
  intro h0
  have hlid := congrArg (TensorProduct.lid k (AnnihilatedKer (cubeAlgToDualNumbers W k))) h0
  rw [TensorProduct.lid_tmul, one_smul, map_zero] at hlid
  exact cubeAlg_root_mul_self_ne_zero k (congrArg AnnihilatedKer.val hlid)

/-- `ObstructionTheory (sqZeroMaxIdealDefFunctor W k) k` is `[Nontrivial]`, separating
`sqZeroMaxIdealObstructionTheory W k` from `ObstructionTheory.trivial`. -/
instance instNontrivialObstructionTheorySqZeroMaxIdeal (W : Type u) [CommRing W] (k : Type v)
    [Field k] [Algebra W k] :
    Nontrivial (ObstructionTheory (sqZeroMaxIdealDefFunctor W k) k) :=
  ⟨⟨sqZeroMaxIdealObstructionTheory W k,
    ObstructionTheory.trivial (sqZeroMaxIdealDefFunctor W k) k,
    fun h ↦ ob_cubeAlgToDualNumbers_eps_ne_zero W k <|
      (congrArg (fun O ↦ O.ob (cubeAlgToDualNumbers W k)
        (sqZeroMaxIdealDualNumbersEps W k)) h).trans (by simp)⟩⟩

/-- No element of `(sqZeroMaxIdealDefFunctor W k).obj (cubeAlg W k)` lifts `ε` along
`cubeAlgToDualNumbers W k`. -/
theorem not_exists_map_cubeAlgToDualNumbers_eq_eps (W : Type u) [CommRing W] (k : Type v)
    [Field k] [Algebra W k] :
    ¬ ∃ x' : (sqZeroMaxIdealDefFunctor W k).obj (cubeAlg W k),
      (sqZeroMaxIdealDefFunctor W k).map (cubeAlgToDualNumbers W k) x' =
        sqZeroMaxIdealDualNumbersEps W k :=
  fun hx ↦ ob_cubeAlgToDualNumbers_eps_ne_zero W k <|
    (sqZeroMaxIdealObstructionTheory W k).ob_eq_zero_of_exists_map_eq
      (cubeAlgToDualNumbers W k) hx

/-- `sqZeroMaxIdealDefFunctor W k` is obstructed (fails `IsUnobstructedFunctor`). -/
theorem not_isUnobstructedFunctor_sqZeroMaxIdealDefFunctor (W : Type u) [CommRing W] (k : Type v)
    [Field k] [Algebra W k] :
    ¬ IsUnobstructedFunctor (sqZeroMaxIdealDefFunctor W k) := fun h ↦
  not_exists_map_cubeAlgToDualNumbers_eq_eps W k <|
    h.surjective_map_of_isSmallExtension (cubeAlgToDualNumbers W k)
      isSmallExtension_cubeAlgToDualNumbers (sqZeroMaxIdealDualNumbersEps W k)

/-- The zero obstruction theory on `maxIdealDefFunctor W k` is complete. -/
theorem isComplete_zero_maxIdealDefFunctor (W : Type u) [CommRing W] (k : Type v) [Field k]
    [Algebra W k] : (ObstructionTheory.zero (maxIdealDefFunctor W k)).IsComplete :=
  (ObstructionTheory.isComplete_zero_iff (maxIdealDefFunctor W k)).mpr inferInstance

/-- The zero linear map `0 : k →ₗ[k] PUnit` is compatible with `sqZeroToMaxIdealNatTrans W k`
between `sqZeroMaxIdealObstructionTheory W k` and `ObstructionTheory.zero` on
`maxIdealDefFunctor W k`. -/
theorem isCompatible_sqZeroToMaxIdealNatTrans (W : Type u) [CommRing W] (k : Type v) [Field k]
    [Algebra W k] :
    ObstructionTheory.IsCompatible (sqZeroMaxIdealObstructionTheory W k)
      (ObstructionTheory.zero (maxIdealDefFunctor W k))
      (sqZeroToMaxIdealNatTrans W k) 0 :=
  ObstructionTheory.isCompatible_zero_right (sqZeroMaxIdealObstructionTheory W k)
    (sqZeroToMaxIdealNatTrans W k)

/-- Sharpness of injectivity of `ω` in `isFormallySmoothNatTrans_of_obstruction`: although
`sqZeroToMaxIdealNatTrans W k` has bijective differential and a compatible obstruction map `0`,
it is not formally smooth on small extensions. -/
theorem not_isFormallySmoothNatTrans_sqZeroToMaxIdealNatTrans (W : Type u) [CommRing W]
    (k : Type v) [Field k] [Algebra W k] :
    ¬ IsSmallExtSmoothNatTrans (sqZeroToMaxIdealNatTrans W k) := fun hsm ↦ by
  let r : (cubeAlg W k).obj.left := AdjoinRoot.root ((Polynomial.X : k[X]) ^ 3)
  have hr : r ∈ maximalIdeal (cubeAlg W k).obj.left :=
    augmentation_eq_zero_iff.mp (augmentation_cubeAlg_root W k)
  let rMax : (maxIdealDefFunctor W k).obj (cubeAlg W k) := ⟨r, hr⟩
  have hcomm : (maxIdealDefFunctor W k).map (cubeAlgToDualNumbers W k) rMax =
      (sqZeroToMaxIdealNatTrans W k).app (dualNumbers W k)
        (sqZeroMaxIdealDualNumbersEps W k) :=
    Subtype.ext (cubeAlgToDualNumbers_hom_left_hom_root W k)
  obtain ⟨x', hx'⟩ := hsm.surjective_relPullbackMap_of_isSmallExtension
    (cubeAlgToDualNumbers W k) isSmallExtension_cubeAlgToDualNumbers
    ⟨(sqZeroMaxIdealDualNumbersEps W k, rMax), hcomm⟩
  exact not_exists_map_cubeAlgToDualNumbers_eq_eps W k
    ⟨x', congrArg (fun q ↦ q.1.1) hx'⟩

/-- `sqZeroToMaxIdealNatTrans W k` is not a hull morphism. -/
theorem not_isHullMorphism_sqZeroToMaxIdealNatTrans (W : Type u) [CommRing W] (k : Type v)
    [Field k] [Algebra W k] :
    ¬ IsHullMorphism (sqZeroToMaxIdealNatTrans W k) := fun hhull ↦
  not_isFormallySmoothNatTrans_sqZeroToMaxIdealNatTrans W k hhull.toIsSmallExtSmoothNatTrans

/-- `sqZeroToMaxIdealNatTrans W k` is not a natural isomorphism. -/
theorem not_isIso_sqZeroToMaxIdealNatTrans (W : Type u) [CommRing W] (k : Type v) [Field k]
    [Algebra W k] : ¬ IsIso (sqZeroToMaxIdealNatTrans W k) := fun hIso ↦ by
  have hbij := (isIso_iff_bijective ((sqZeroToMaxIdealNatTrans W k).app (cubeAlg W k))).mp
    ((NatTrans.isIso_iff_isIso_app _).mp hIso (cubeAlg W k))
  let r : (cubeAlg W k).obj.left := AdjoinRoot.root ((Polynomial.X : k[X]) ^ 3)
  have hr : r ∈ maximalIdeal (cubeAlg W k).obj.left :=
    augmentation_eq_zero_iff.mp (augmentation_cubeAlg_root W k)
  obtain ⟨x', hx'⟩ := hbij.2 ⟨r, hr⟩
  have hrx : x'.1 = r := congrArg Subtype.val hx'
  have hr2 : r * r = 0 := by rw [← hrx]; exact x'.2.2
  exact cubeAlg_root_mul_self_ne_zero k hr2

/-- Negative witness for `ObstructionTheory.IsComplete`: `ObstructionTheory.zero` on
`sqZeroMaxIdealDefFunctor W k` is not complete. -/
theorem not_isComplete_zero_sqZeroMaxIdealDefFunctor (W : Type u) [CommRing W] (k : Type v)
    [Field k] [Algebra W k] :
    ¬ (ObstructionTheory.zero (sqZeroMaxIdealDefFunctor W k)).IsComplete := by
  rw [ObstructionTheory.isComplete_zero_iff]
  exact not_isUnobstructedFunctor_sqZeroMaxIdealDefFunctor W k

/-- `[Nontrivial]`-carrier negative witness for `ObstructionTheory.IsComplete`:
`ObstructionTheory.trivial (sqZeroMaxIdealDefFunctor W k) k` is not complete. -/
theorem not_isComplete_trivial_sqZeroMaxIdealDefFunctor (W : Type u) [CommRing W] (k : Type v)
    [Field k] [Algebra W k] :
    ¬ (ObstructionTheory.trivial (sqZeroMaxIdealDefFunctor W k) k).IsComplete := fun h ↦
  not_exists_map_cubeAlgToDualNumbers_eq_eps W k <|
    h.exists_of_ob_eq_zero (cubeAlgToDualNumbers W k) rfl

/-- `[Nontrivial]`-carrier negative witness for `ObstructionTheory.IsCompatible`: on
`sqZeroMaxIdealObstructionTheory W k`, the zero map `0 : k →ₗ[k] k` is not compatible with `𝟙`. -/
theorem not_isCompatible_sqZeroMaxIdeal_id_zero (W : Type u) [CommRing W] (k : Type v) [Field k]
    [Algebra W k] :
    ¬ ObstructionTheory.IsCompatible (sqZeroMaxIdealObstructionTheory W k)
      (sqZeroMaxIdealObstructionTheory W k) (𝟙 (sqZeroMaxIdealDefFunctor W k)) 0 := fun h ↦ by
  have heq := h.ob_app_eq (cubeAlgToDualNumbers W k) (sqZeroMaxIdealDualNumbersEps W k)
  simp only [NatTrans.id_app, types_id_apply, LinearMap.rTensor_zero, LinearMap.zero_apply] at heq
  exact ob_cubeAlgToDualNumbers_eps_ne_zero W k heq

end SqZeroMaxIdealWitness
end TauCeti.Deformation
