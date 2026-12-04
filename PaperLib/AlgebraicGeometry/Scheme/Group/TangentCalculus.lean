module

public import PaperLib.AlgebraicGeometry.Scheme.Group.Differential.PointedTangent
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp

import PaperLib.AlgebraicGeometry.Scheme.Group.Differential.DualNumber
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Scheme
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Scheme
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel

/-!
# Zariski Tangent Calculus, Group-Law Linearization, and Kernel Left-Exactness

Over an arbitrary base field `K`, we establish the functorial calculus of pointed Zariski tangent
spaces `PointedTangentSpace x₀` and identity tangent spaces `LieTangentSpace G`
(`Lie(G) = T_{e_G} G`) for arbitrary pointed `K`-schemes, monoid schemes, and group schemes
without any smoothness, Noetherian, affineness, or properness assumptions:

1. **Binary fiber-product decomposition**: For pointed `K`-schemes `(X, x₀)` and `(Y, y₀)`, the
   product projections and axis sections `pointedInl`, `pointedInr` induce mutually inverse
   `K`-linear isomorphisms `pointedTangentProdLinearEquiv : T_{(x₀, y₀)}(X ×_K Y) ≃ₗ[K]
   T_{x₀} X × T_{y₀} Y`, specializing to `lieProdLinearEquiv : Lie(G ×_K H) ≃ₗ[K] Lie(G) × Lie(H)`.
2. **Linearization of monoid and group laws**: On a monoid scheme `G`, `Lie(μ_G)` acts as vector
   addition under `lieProdLinearEquiv`, giving `d(f * g) = df + dg` and `d(f ^ n) = n • df`
   (`n : ℕ`). On a group scheme `G`, `Lie(ι_G) = -id`, giving `d(f⁻¹) = -df` and `d(f ^ n) = n • df`
   (`n : ℤ`). On a commutative group scheme `G : CommGrp (Over (Spec (.of K)))`, `lieMap` assembles
   into a unital ring homomorphism `lieEndRingHom G : End G →+* Module.End K (LieTangentSpace G.X)`
   sending `(n : End G)` to `n • id`.
3. **Left-exactness on scheme-theoretic kernels**: For any homomorphism `f : G ⟶ H` in
   `Grp (Over (Spec (.of K)))`, `lieMap (kernel.ι f).hom.hom` is injective with range equal to
   `LinearMap.ker (lieMap f.hom.hom)`, yielding `lieKernelLinearEquiv f :
   LieTangentSpace (kernel f).X ≃ₗ[K] LinearMap.ker (lieMap f.hom.hom)`.
4. **Non-vacuity and separating examples**: Over any field `K`, `𝔾_{a, K}` has nontrivial carrier,
   nontrivial `Lie(𝔾_{a, K})`, non-vanishing `ω_{𝔾_{a, K}/K}`, and non-étale structure morphism,
   whereas `(ℤ/2ℤ)_K` has nontrivial carrier, étale structure morphism, `ω_{(ℤ/2ℤ)_K/K} = 0`, and
   `Lie((ℤ/2ℤ)_K) = 0`.

## Main definitions

* `PaperLib.AlgebraicGeometry.pointedInl`, `PaperLib.AlgebraicGeometry.pointedInr`,
  `PaperLib.AlgebraicGeometry.pointedTangentProdLinearEquiv`,
  `PaperLib.AlgebraicGeometry.lieProdLinearEquiv`,
  `PaperLib.AlgebraicGeometry.lieEndRingHom`,
  `PaperLib.AlgebraicGeometry.lieKernelLinearEquiv`.

## Main results

* `PaperLib.AlgebraicGeometry.pointedTangentMap_lift_apply`,
  `PaperLib.AlgebraicGeometry.pointedTangentMap_mul_apply`,
  `PaperLib.AlgebraicGeometry.lieMap_mul_apply`, `PaperLib.AlgebraicGeometry.pointedTangentMap_mul`,
  `PaperLib.AlgebraicGeometry.pointedTangentMap_npow`, `PaperLib.AlgebraicGeometry.lieMap_inv`,
  `PaperLib.AlgebraicGeometry.pointedTangentMap_inv`,
  `PaperLib.AlgebraicGeometry.pointedTangentMap_zpow`,
  `PaperLib.AlgebraicGeometry.lieEndRingHom_intCast`,
  `PaperLib.AlgebraicGeometry.lieMap_intCast_end`: linearization of multiplication, inversion,
  powers, and integer endomorphisms.
* `PaperLib.AlgebraicGeometry.lieMap_kernel_ι_injective`,
  `PaperLib.AlgebraicGeometry.range_lieMap_kernel_ι`,
  `PaperLib.AlgebraicGeometry.lieMap_injective_iff_subsingleton_lieTangentSpace_kernel`:
  left-exactness of `Lie` on scheme-theoretic kernels.

## References

* J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*,
  Cambridge University Press, 2017.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Springer, 1979.
* A. Borel, *Linear Algebraic Groups*, 2nd ed., Springer, 1991.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj

namespace PaperLib

namespace AlgebraicGeometry

open PaperLib.CategoryTheory.MonObj

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory

universe u

/-! ### Part 1: Axis sections and binary fiber-product decomposition of pointed tangent spaces -/

section PointedAxisSections

variable {S : Scheme.{u}}

/-- Left axis section `ι₁ = (id_X, y₀ ∘ π_X) : X ⟶ X ⊗ Y` determined by a base point `y₀` of `Y`. -/
noncomputable def pointedInl (X : Over S) {Y : Over S} (y₀ : 𝟙_ (Over S) ⟶ Y) : X ⟶ X ⊗ Y :=
  lift (𝟙 X) (toUnit X ≫ y₀)

/-- Unfolding equation `pointedInl X y₀ = lift (𝟙 X) (toUnit X ≫ y₀)`. -/
theorem pointedInl_def (X : Over S) {Y : Over S} (y₀ : 𝟙_ (Over S) ⟶ Y) :
    pointedInl X y₀ = lift (𝟙 X) (toUnit X ≫ y₀) := by
  unfold pointedInl; rfl

/-- First projection of `pointedInl X y₀` is `𝟙 X`. -/
@[reassoc (attr := simp), grind =]
theorem pointedInl_fst (X : Over S) {Y : Over S} (y₀ : 𝟙_ (Over S) ⟶ Y) :
    pointedInl X y₀ ≫ fst X Y = 𝟙 X := by
  rw [pointedInl_def, lift_fst]

/-- Second projection of `pointedInl X y₀` is the constant morphism `toUnit X ≫ y₀`. -/
@[reassoc (attr := simp), grind =]
theorem pointedInl_snd (X : Over S) {Y : Over S} (y₀ : 𝟙_ (Over S) ⟶ Y) :
    pointedInl X y₀ ≫ snd X Y = toUnit X ≫ y₀ := by
  rw [pointedInl_def, lift_snd]

/-- `pointedInl X y₀` carries the base point `x₀` to the product base point `lift x₀ y₀`. -/
@[reassoc (attr := simp), grind =]
theorem section_comp_pointedInl {X Y : Over S} (x₀ : 𝟙_ (Over S) ⟶ X) (y₀ : 𝟙_ (Over S) ⟶ Y) :
    x₀ ≫ pointedInl X y₀ = lift x₀ y₀ := by
  ext
  · rw [Category.assoc, pointedInl_fst, Category.comp_id, lift_fst]
  · rw [Category.assoc, pointedInl_snd, comp_toUnit_comp_section, lift_snd]

/-- On monoid schemes `G, H`, the left axis section `pointedInl G η[H]` preserves identity units. -/
instance isOneHom_pointedInl (G H : Over S) [MonObj G] [MonObj H] :
    IsOneHom (pointedInl G η[H]) where
  one_hom := by rw [section_comp_pointedInl]; ext <;> simp

/-- Right axis section `ι₂ = (x₀ ∘ π_Y, id_Y) : Y ⟶ X ⊗ Y` determined by a base point `x₀` of `X`.
-/
noncomputable def pointedInr {X : Over S} (x₀ : 𝟙_ (Over S) ⟶ X) (Y : Over S) : Y ⟶ X ⊗ Y :=
  lift (toUnit Y ≫ x₀) (𝟙 Y)

/-- Unfolding equation `pointedInr x₀ Y = lift (toUnit Y ≫ x₀) (𝟙 Y)`. -/
theorem pointedInr_def {X : Over S} (x₀ : 𝟙_ (Over S) ⟶ X) (Y : Over S) :
    pointedInr x₀ Y = lift (toUnit Y ≫ x₀) (𝟙 Y) := by
  unfold pointedInr; rfl

/-- First projection of `pointedInr x₀ Y` is the constant morphism `toUnit Y ≫ x₀`. -/
@[reassoc (attr := simp), grind =]
theorem pointedInr_fst {X : Over S} (x₀ : 𝟙_ (Over S) ⟶ X) (Y : Over S) :
    pointedInr x₀ Y ≫ fst X Y = toUnit Y ≫ x₀ := by
  rw [pointedInr_def, lift_fst]

/-- Second projection of `pointedInr x₀ Y` is `𝟙 Y`. -/
@[reassoc (attr := simp), grind =]
theorem pointedInr_snd {X : Over S} (x₀ : 𝟙_ (Over S) ⟶ X) (Y : Over S) :
    pointedInr x₀ Y ≫ snd X Y = 𝟙 Y := by
  rw [pointedInr_def, lift_snd]

/-- `pointedInr x₀ Y` carries the base point `y₀` to the product base point `lift x₀ y₀`. -/
@[reassoc (attr := simp), grind =]
theorem section_comp_pointedInr {X Y : Over S} (x₀ : 𝟙_ (Over S) ⟶ X) (y₀ : 𝟙_ (Over S) ⟶ Y) :
    y₀ ≫ pointedInr x₀ Y = lift x₀ y₀ := by
  ext
  · rw [Category.assoc, pointedInr_fst, comp_toUnit_comp_section, lift_fst]
  · rw [Category.assoc, pointedInr_snd, Category.comp_id, lift_snd]

/-- On monoid schemes `G, H`, the right axis section `pointedInr η[G] H` preserves identity units.
-/
instance isOneHom_pointedInr (G H : Over S) [MonObj G] [MonObj H] :
    IsOneHom (pointedInr η[G] H) where
  one_hom := by rw [section_comp_pointedInr]; ext <;> simp

end PointedAxisSections

section BinaryProducts

variable {K : Type u} [Field K] {X Y Z : Over (Spec (.of K))}

private noncomputable def pointedTangentProdHom (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (y₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Y) :
    PointedTangentSpace (lift x₀ y₀) →ₗ[K] PointedTangentSpace x₀ × PointedTangentSpace y₀ :=
  LinearMap.prod (pointedTangentMap (fst X Y) (lift_fst x₀ y₀))
    (pointedTangentMap (snd X Y) (lift_snd x₀ y₀))

private noncomputable def pointedTangentCoprodHom (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (y₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Y) :
    PointedTangentSpace x₀ × PointedTangentSpace y₀ →ₗ[K] PointedTangentSpace (lift x₀ y₀) :=
  LinearMap.coprod (pointedTangentMap (pointedInl X y₀) (section_comp_pointedInl x₀ y₀))
    (pointedTangentMap (pointedInr x₀ Y) (section_comp_pointedInr x₀ y₀))

private theorem pointedTangentProdHom_coprod (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (y₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Y) (p : PointedTangentSpace x₀ × PointedTangentSpace y₀) :
    pointedTangentProdHom x₀ y₀ (pointedTangentCoprodHom x₀ y₀ p) = p := by
  ext1
  · change pointedTangentMap (fst X Y) (lift_fst x₀ y₀)
        (pointedTangentMap (pointedInl X y₀) (section_comp_pointedInl x₀ y₀) p.1 +
          pointedTangentMap (pointedInr x₀ Y) (section_comp_pointedInr x₀ y₀) p.2) = p.1
    rw [map_add, pointedTangentMap_comp_apply, pointedTangentMap_comp_apply,
      pointedTangentMap_congr _ (Category.comp_id x₀) (pointedInl_fst X y₀),
      pointedTangentMap_congr _ (comp_toUnit_comp_section y₀ x₀) (pointedInr_fst x₀ Y),
      pointedTangentMap_id, pointedTangentMap_toUnit_comp]
    simp
  · change pointedTangentMap (snd X Y) (lift_snd x₀ y₀)
        (pointedTangentMap (pointedInl X y₀) (section_comp_pointedInl x₀ y₀) p.1 +
          pointedTangentMap (pointedInr x₀ Y) (section_comp_pointedInr x₀ y₀) p.2) = p.2
    rw [map_add, pointedTangentMap_comp_apply, pointedTangentMap_comp_apply,
      pointedTangentMap_congr _ (comp_toUnit_comp_section x₀ y₀) (pointedInl_snd X y₀),
      pointedTangentMap_congr _ (Category.comp_id y₀) (pointedInr_snd x₀ Y),
      pointedTangentMap_toUnit_comp, pointedTangentMap_id]
    simp

private theorem pointedTangentProdHom_injective (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (y₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Y) :
    Function.Injective (pointedTangentProdHom x₀ y₀) := by
  intro w₁ w₂ h
  have h₁ : pointedTangentMap (fst X Y) (lift_fst x₀ y₀) w₁ =
      pointedTangentMap (fst X Y) (lift_fst x₀ y₀) w₂ := congrArg Prod.fst h
  have h₂ : pointedTangentMap (snd X Y) (lift_snd x₀ y₀) w₁ =
      pointedTangentMap (snd X Y) (lift_snd x₀ y₀) w₂ := congrArg Prod.snd h
  apply (pointedTangentDualNumberEquiv (lift x₀ y₀)).injective
  apply PointedDualNumberHom.ext
  ext
  · rw [← pointedTangentDualNumberEquiv_naturality (fst X Y) (lift_fst x₀ y₀) w₁,
      ← pointedTangentDualNumberEquiv_naturality (fst X Y) (lift_fst x₀ y₀) w₂, h₁]
  · rw [← pointedTangentDualNumberEquiv_naturality (snd X Y) (lift_snd x₀ y₀) w₁,
      ← pointedTangentDualNumberEquiv_naturality (snd X Y) (lift_snd x₀ y₀) w₂, h₂]

/-- **Binary fiber-product decomposition of pointed Zariski tangent spaces.** For any pointed
`K`-schemes `(X, x₀)` and `(Y, y₀)` (without smoothness, Noetherian, or properness assumptions),
`(d fst, d snd)` and `d pointedInl + d pointedInr` are mutually inverse `K`-linear isomorphisms
`T_{(x₀, y₀)}(X ×_K Y) ≃ₗ[K] T_{x₀} X × T_{y₀} Y`. -/
noncomputable def pointedTangentProdLinearEquiv (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (y₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Y) :
    PointedTangentSpace (lift x₀ y₀) ≃ₗ[K] PointedTangentSpace x₀ × PointedTangentSpace y₀ :=
  LinearEquiv.ofLinearMap (pointedTangentProdHom x₀ y₀) (pointedTangentCoprodHom x₀ y₀)
    (LinearMap.ext fun p ↦ pointedTangentProdHom_coprod x₀ y₀ p)
    (LinearMap.ext fun w ↦ pointedTangentProdHom_injective x₀ y₀
      (pointedTangentProdHom_coprod x₀ y₀ (pointedTangentProdHom x₀ y₀ w)))

/-- Forward map of `pointedTangentProdLinearEquiv x₀ y₀` applies the differentials of the two
projections. -/
@[simp, grind =]
theorem pointedTangentProdLinearEquiv_apply (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (y₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Y) (w : PointedTangentSpace (lift x₀ y₀)) :
    pointedTangentProdLinearEquiv x₀ y₀ w =
      (pointedTangentMap (fst X Y) (lift_fst x₀ y₀) w,
        pointedTangentMap (snd X Y) (lift_snd x₀ y₀) w) := by
  unfold pointedTangentProdLinearEquiv pointedTangentProdHom; rfl

/-- Inverse map of `pointedTangentProdLinearEquiv x₀ y₀` sums the differentials of the two axis
sections `pointedInl` and `pointedInr`. -/
@[simp, grind =]
theorem pointedTangentProdLinearEquiv_symm_apply (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (y₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Y) (p : PointedTangentSpace x₀ × PointedTangentSpace y₀) :
    (pointedTangentProdLinearEquiv x₀ y₀).symm p =
      pointedTangentMap (pointedInl X y₀) (section_comp_pointedInl x₀ y₀) p.1 +
        pointedTangentMap (pointedInr x₀ Y) (section_comp_pointedInr x₀ y₀) p.2 := by
  unfold pointedTangentProdLinearEquiv pointedTangentCoprodHom; rfl

/-- Evaluating `pointedTangentMap (lift f g)` decomposes componentwise under
`pointedTangentProdLinearEquiv`. -/
theorem pointedTangentMap_lift_apply {z₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Z}
    {x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X} {y₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Y}
    (f : Z ⟶ X) (g : Z ⟶ Y) (hf : z₀ ≫ f = x₀) (hg : z₀ ≫ g = y₀)
    (v : PointedTangentSpace z₀) :
    pointedTangentMap (lift f g) (by ext <;> simp [hf, hg]) v =
      (pointedTangentProdLinearEquiv x₀ y₀).symm
        (pointedTangentMap f hf v, pointedTangentMap g hg v) := by
  apply (pointedTangentProdLinearEquiv x₀ y₀).injective
  rw [LinearEquiv.apply_symm_apply, pointedTangentProdLinearEquiv_apply]
  ext1
  · dsimp only
    rw [pointedTangentMap_comp_apply, pointedTangentMap_congr _ hf (lift_fst f g)]
  · dsimp only
    rw [pointedTangentMap_comp_apply, pointedTangentMap_congr _ hg (lift_snd f g)]

/-- Canonical `K`-linear product decomposition `Lie(G ×_K H) ≃ₗ[K] Lie(G) × Lie(H)` for monoid or
group schemes `G, H` over `Spec K`. -/
noncomputable def lieProdLinearEquiv (G H : Over (Spec (.of K))) [MonObj G] [MonObj H] :
    LieTangentSpace (G ⊗ H) ≃ₗ[K] LieTangentSpace G × LieTangentSpace H :=
  (pointedTangentCongr (by ext <;> simp : η[G ⊗ H] = lift η[G] η[H])).trans
    (pointedTangentProdLinearEquiv η[G] η[H])

/-- Unfolding equation for `lieProdLinearEquiv G H` via `pointedTangentCongr` and
`pointedTangentProdLinearEquiv`. -/
theorem lieProdLinearEquiv_def (G H : Over (Spec (.of K))) [MonObj G] [MonObj H] :
    lieProdLinearEquiv G H =
      (pointedTangentCongr (by ext <;> simp : η[G ⊗ H] = lift η[G] η[H])).trans
        (pointedTangentProdLinearEquiv η[G] η[H]) := by
  unfold lieProdLinearEquiv; rfl

/-- Forward map of `lieProdLinearEquiv G H` applies the Lie differentials of `fst` and `snd`. -/
@[simp, grind =]
theorem lieProdLinearEquiv_apply (G H : Over (Spec (.of K))) [MonObj G] [MonObj H]
    (w : LieTangentSpace (G ⊗ H)) :
    lieProdLinearEquiv G H w = (lieMap (fst G H) w, lieMap (snd G H) w) := by
  rw [lieProdLinearEquiv_def, LinearEquiv.trans_apply, pointedTangentCongr_apply,
    pointedTangentProdLinearEquiv_apply, lieMap_def, lieMap_def]
  ext1 <;> dsimp only <;>
    rw [pointedTangentMap_comp_apply, pointedTangentMap_congr _ _ (Category.id_comp _)]

/-- Inverse map of `lieProdLinearEquiv G H` sums the Lie differentials of the two axis sections. -/
@[simp, grind =]
theorem lieProdLinearEquiv_symm_apply (G H : Over (Spec (.of K))) [MonObj G] [MonObj H]
    (p : LieTangentSpace G × LieTangentSpace H) :
    (lieProdLinearEquiv G H).symm p =
      lieMap (pointedInl G η[H]) p.1 + lieMap (pointedInr η[G] H) p.2 := by
  rw [lieProdLinearEquiv_def, LinearEquiv.symm_trans_apply,
    pointedTangentProdLinearEquiv_symm_apply, map_add,
    pointedTangentCongr_symm_apply, pointedTangentCongr_symm_apply,
    pointedTangentMap_comp_apply, pointedTangentMap_comp_apply, lieMap_def, lieMap_def,
    pointedTangentMap_congr _ _ (Category.comp_id _),
    pointedTangentMap_congr _ _ (Category.comp_id _)]

end BinaryProducts

/-! ### Part 2: Linearization of monoid multiplication, group inversion, powers, and `End(G)` -/

section GroupLawLinearization

variable {K : Type u} [Field K]

private theorem lift_unit_mul (G : Over (Spec (.of K))) [MonObj G] :
    lift η[G] η[G] ≫ μ[G] = η[G] := by
  rw [← Category.id_comp η[G], MonObj.lift_comp_one_left, Category.id_comp]

private theorem pointedInl_comp_mul (G : Over (Spec (.of K))) [MonObj G] :
    pointedInl G η[G] ≫ μ[G] = 𝟙 G := by
  rw [pointedInl_def, MonObj.lift_comp_one_right]

private theorem pointedInr_comp_mul (G : Over (Spec (.of K))) [MonObj G] :
    pointedInr η[G] G ≫ μ[G] = 𝟙 G := by
  rw [pointedInr_def, MonObj.lift_comp_one_left]

/-- Under `pointedTangentProdLinearEquiv`, the differential of `μ[G]` at `(η[G], η[G])` is vector
addition `(u, v) ↦ u + v`. -/
@[grind =]
theorem pointedTangentMap_mul_apply (G : Over (Spec (.of K))) [MonObj G]
    (p : LieTangentSpace G × LieTangentSpace G) :
    pointedTangentMap μ[G]
      (by rw [← Category.id_comp η[G], MonObj.lift_comp_one_left, Category.id_comp])
      ((pointedTangentProdLinearEquiv η[G] η[G]).symm p) =
      p.1 + p.2 := by
  rw [pointedTangentProdLinearEquiv_symm_apply, map_add, pointedTangentMap_comp_apply,
    pointedTangentMap_comp_apply,
    pointedTangentMap_congr _ (Category.comp_id η[G]) (pointedInl_comp_mul G),
    pointedTangentMap_congr _ (Category.comp_id η[G]) (pointedInr_comp_mul G)]
  simp

/-- Under `lieProdLinearEquiv`, `lieMap μ[G]` acts as vector addition `(u, v) ↦ u + v` on
`LieTangentSpace G`. -/
@[grind =]
theorem lieMap_mul_apply (G : Over (Spec (.of K))) [MonObj G]
    (p : LieTangentSpace G × LieTangentSpace G) :
    lieMap μ[G] ((lieProdLinearEquiv G G).symm p) = p.1 + p.2 := by
  rw [lieProdLinearEquiv_symm_apply, map_add, lieMap_comp_apply, lieMap_comp_apply,
    lieMap_congr (pointedInl_comp_mul G), lieMap_congr (pointedInr_comp_mul G)]
  simp

private theorem section_comp_mul {Z G : Over (Spec (.of K))} [MonObj G]
    {z₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Z} {f g : Z ⟶ G}
    (hf : z₀ ≫ f = η[G]) (hg : z₀ ≫ g = η[G]) : z₀ ≫ (f * g) = η[G] := by
  rw [MonObj.comp_mul, hf, hg, MonObj.one_eq_one, _root_.mul_one]

/-- Pointwise product of pointed morphisms into a monoid scheme linearizes to addition of tangent
differentials: `d(f * g)_{z₀} = df_{z₀} + dg_{z₀}`. -/
theorem pointedTangentMap_mul {Z G : Over (Spec (.of K))} [MonObj G]
    {z₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Z} (f g : Z ⟶ G)
    (hf : z₀ ≫ f = η[G]) (hg : z₀ ≫ g = η[G]) :
    pointedTangentMap (f * g)
      (by rw [MonObj.comp_mul, hf, hg, MonObj.one_eq_one, _root_.mul_one]) =
      pointedTangentMap f hf + pointedTangentMap g hg := by
  ext1 v
  have hfg : z₀ ≫ lift f g = lift η[G] η[G] := by ext <;> simp [hf, hg]
  rw [LinearMap.add_apply,
    pointedTangentMap_congr (section_comp_mul hf hg)
      (by rw [← Category.assoc, hfg, lift_unit_mul]) (Hom.mul_def f g),
    ← pointedTangentMap_comp_apply (lift f g) μ[G] hfg (lift_unit_mul G) v,
    pointedTangentMap_lift_apply f g hf hg v, pointedTangentMap_mul_apply]

private theorem section_comp_npow {Z G : Over (Spec (.of K))} [MonObj G]
    {z₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Z} {f : Z ⟶ G} (hf : z₀ ≫ f = η[G]) (n : ℕ) :
    z₀ ≫ (f ^ n) = η[G] := by
  rw [MonObj.comp_pow, hf, MonObj.one_eq_one, one_pow]

/-- Natural-number power of a pointed morphism into a monoid scheme linearizes to `n • df_{z₀}`. -/
theorem pointedTangentMap_npow {Z G : Over (Spec (.of K))} [MonObj G]
    {z₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Z} (f : Z ⟶ G) (hf : z₀ ≫ f = η[G]) (n : ℕ) :
    pointedTangentMap (f ^ n) (by rw [MonObj.comp_pow, hf, MonObj.one_eq_one, one_pow]) =
      n • pointedTangentMap f hf := by
  induction n with
  | zero =>
    rw [zero_smul]
    have h0 : (f ^ 0 : Z ⟶ G) = toUnit Z ≫ η[G] := by rw [pow_zero, Hom.one_def]
    rw [pointedTangentMap_congr _ (comp_toUnit_comp_section z₀ η[G]) h0,
      pointedTangentMap_toUnit_comp]
  | succ n ih =>
    have hsucc : (f ^ (n + 1) : Z ⟶ G) = f ^ n * f := pow_succ f n
    rw [succ_nsmul,
      pointedTangentMap_congr _ (section_comp_mul (section_comp_npow hf n) hf) hsucc,
      pointedTangentMap_mul (f ^ n) f (section_comp_npow hf n) hf, ih]

/-- On any group scheme `G` over `Spec K` (commutative or not), the tangent differential of
inversion `ι[G] : G ⟶ G` is `-LinearMap.id`. -/
@[simp, grind =]
theorem lieMap_inv (G : Over (Spec (.of K))) [GrpObj G] :
    lieMap ι[G] = -LinearMap.id := by
  have hmul : (𝟙 G : G ⟶ G) * ι[G] = 1 := by rw [GrpObj.inv_eq_inv, mul_inv_cancel]
  have hsum : pointedTangentMap (𝟙 G) (Category.comp_id η[G]) +
      pointedTangentMap ι[G] GrpObj.one_inv = 0 := by
    rw [← pointedTangentMap_mul (𝟙 G) ι[G] (Category.comp_id η[G]) GrpObj.one_inv,
      pointedTangentMap_congr _ (IsOneHom.one_hom (1 : G ⟶ G)) hmul, ← lieMap_def, lieMap_one]
  rw [pointedTangentMap_id, ← lieMap_def] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

private theorem section_comp_inv {Z G : Over (Spec (.of K))} [GrpObj G]
    {z₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Z} {f : Z ⟶ G} (hf : z₀ ≫ f = η[G]) :
    z₀ ≫ f⁻¹ = η[G] := by
  rw [GrpObj.comp_inv, hf, MonObj.one_eq_one, inv_one]

/-- Pointwise inverse of a pointed morphism into a group scheme linearizes to `-df_{z₀}`. -/
theorem pointedTangentMap_inv {Z G : Over (Spec (.of K))} [GrpObj G]
    {z₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Z} (f : Z ⟶ G) (hf : z₀ ≫ f = η[G]) :
    pointedTangentMap f⁻¹ (by rw [GrpObj.comp_inv, hf, MonObj.one_eq_one, inv_one]) =
      -pointedTangentMap f hf := by
  have hinv : f⁻¹ = f ≫ ι[G] := Hom.inv_def f
  rw [pointedTangentMap_congr _ (by rw [← Category.assoc, hf, GrpObj.one_inv]) hinv,
    pointedTangentMap_comp f ι[G] hf GrpObj.one_inv, ← lieMap_def, lieMap_inv,
    LinearMap.neg_comp, LinearMap.id_comp]

private theorem section_comp_zpow {Z G : Over (Spec (.of K))} [GrpObj G]
    {z₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Z} {f : Z ⟶ G} (hf : z₀ ≫ f = η[G]) (n : ℤ) :
    z₀ ≫ (f ^ n) = η[G] := by
  cases n with
  | ofNat m => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using section_comp_npow hf m
  | negSucc m => simpa only [zpow_negSucc] using section_comp_inv (section_comp_npow hf (m + 1))

/-- Integer power of a pointed morphism into a group scheme linearizes to `n • df_{z₀}`. -/
theorem pointedTangentMap_zpow {Z G : Over (Spec (.of K))} [GrpObj G]
    {z₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Z} (f : Z ⟶ G) (hf : z₀ ≫ f = η[G]) (n : ℤ) :
    pointedTangentMap (f ^ n)
      (by
        cases n with
        | ofNat m =>
          simpa only [Int.ofNat_eq_natCast, zpow_natCast] using
            (by rw [MonObj.comp_pow, hf, MonObj.one_eq_one, one_pow] : z₀ ≫ f ^ m = η[G])
        | negSucc m =>
          rw [zpow_negSucc, GrpObj.comp_inv, MonObj.comp_pow, hf, MonObj.one_eq_one,
            one_pow, inv_one]) =
      n • pointedTangentMap f hf := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul,
      pointedTangentMap_congr _ (section_comp_npow hf m) (zpow_natCast f m),
      pointedTangentMap_npow]
  | negSucc m =>
    rw [negSucc_zsmul,
      pointedTangentMap_congr _ (section_comp_inv (section_comp_npow hf (m + 1)))
        (zpow_negSucc f m),
      pointedTangentMap_inv (f ^ (m + 1)) (section_comp_npow hf (m + 1)), pointedTangentMap_npow]

/-- For a commutative group scheme `G : CommGrp (Over (Spec (.of K)))`, `lieMap` defines a unital
ring homomorphism `End G →+* Module.End K (LieTangentSpace G.X)`. -/
noncomputable def lieEndRingHom (G : CommGrp (Over (Spec (.of K)))) :
    CategoryTheory.End G →+* Module.End K (LieTangentSpace G.X) where
  toFun φ := lieMap φ.asHom.hom.hom.hom
  map_one' := by
    change lieMap (1 : CategoryTheory.End G).asHom.hom.hom.hom = LinearMap.id
    rw [End.one_asHom]; exact lieMap_id G.X
  map_mul' φ ψ := by
    rw [End.mul_asHom, Module.End.mul_eq_comp]
    exact lieMap_comp ψ.asHom.hom.hom.hom φ.asHom.hom.hom.hom
  map_zero' := by
    change lieMap (0 : G ⟶ G).hom.hom.hom = 0
    rw [lieMap_congr CommGrp.zero_hom_hom_hom, lieMap_one]
  map_add' φ ψ := by
    change lieMap (φ.asHom + ψ.asHom).hom.hom.hom = _
    rw [lieMap_def, lieMap_def, lieMap_def,
      pointedTangentMap_congr _
        (section_comp_mul (IsOneHom.one_hom φ.asHom.hom.hom.hom)
          (IsOneHom.one_hom ψ.asHom.hom.hom.hom))
        (CommGrp.add_hom_hom_hom φ.asHom ψ.asHom),
      pointedTangentMap_mul]

/-- Evaluating `lieEndRingHom G` on an endomorphism `φ : End G` yields `lieMap φ.asHom.hom.hom.hom`.
-/
@[simp, grind =]
theorem lieEndRingHom_apply (G : CommGrp (Over (Spec (.of K)))) (φ : CategoryTheory.End G) :
    lieEndRingHom G φ = lieMap φ.asHom.hom.hom.hom := by
  unfold lieEndRingHom; rfl

/-- Multiplication by `n : ℤ` on a commutative group scheme `G` induces `n • LinearMap.id` on
`LieTangentSpace G.X`. -/
theorem lieMap_intCast_end (G : CommGrp (Over (Spec (.of K)))) (n : ℤ) :
    lieMap (n : CategoryTheory.End G).asHom.hom.hom.hom = (n : ℤ) • LinearMap.id := by
  rw [lieMap_def,
    pointedTangentMap_congr _ (section_comp_zpow (IsOneHom.one_hom (𝟙 G.X)) n)
      (CommGrp.intCast_hom_hom_hom G n),
    pointedTangentMap_zpow (𝟙 G.X) (IsOneHom.one_hom (𝟙 G.X)) n, pointedTangentMap_id]

/-- `lieEndRingHom G` sends the integer endomorphism `(n : End G)` to `n • LinearMap.id`. -/
theorem lieEndRingHom_intCast (G : CommGrp (Over (Spec (.of K)))) (n : ℤ) :
    lieEndRingHom G (n : CategoryTheory.End G) = (n : ℤ) • LinearMap.id := by
  rw [lieEndRingHom_apply, lieMap_intCast_end]

end GroupLawLinearization

/-! ### Part 3: Left-exactness of `Lie` on scheme-theoretic kernels -/

section KernelLeftExactness

variable {K : Type u} [Field K] {G H : Grp (Over (Spec (.of K)))}

/-- For any group-scheme homomorphism `f : G ⟶ H` over `Spec K`, the differential
`lieMap (kernel.ι f).hom.hom : Lie(ker f) →ₗ[K] Lie(G)` is injective. -/
theorem lieMap_kernel_ι_injective (f : G ⟶ H) :
    Function.Injective (lieMap (kernel.ι f).hom.hom) := by
  intro u₁ u₂ h
  apply (pointedTangentDualNumberEquiv η[(kernel f).X]).injective
  apply PointedDualNumberHom.ext
  apply (cancel_mono (kernel.ι f).hom.hom).mp
  rw [← pointedTangentDualNumberEquiv_naturality (kernel.ι f).hom.hom
      (IsOneHom.one_hom (kernel.ι f).hom.hom) u₁,
    ← pointedTangentDualNumberEquiv_naturality (kernel.ι f).hom.hom
      (IsOneHom.one_hom (kernel.ι f).hom.hom) u₂,
    ← lieMap_def, h]

/-- For any group-scheme homomorphism `f : G ⟶ H` over `Spec K`, the image of
`lieMap (kernel.ι f).hom.hom` equals `LinearMap.ker (lieMap f.hom.hom)`. -/
theorem range_lieMap_kernel_ι (f : G ⟶ H) :
    LinearMap.range (lieMap (kernel.ι f).hom.hom) = LinearMap.ker (lieMap f.hom.hom) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker, lieMap_comp_apply,
      lieMap_congr (TauCeti.GroupScheme.kernel_ι_comp_hom f), lieMap_one, LinearMap.zero_apply]
  · intro v hv
    rw [LinearMap.mem_ker] at hv
    let γ := pointedTangentDualNumberEquiv η[G.X] v
    have hγf : γ.1 ≫ f.hom.hom = 1 := by
      rw [← pointedTangentDualNumberEquiv_naturality f.hom.hom (IsOneHom.one_hom f.hom.hom) v,
        ← lieMap_def, hv, pointedTangentDualNumberEquiv_zero, ← Hom.one_def]
    let γKer : dualNumberOver K ⟶ (kernel f).X := TauCeti.GroupScheme.kernelLift γ.1 hγf
    have hsec : dualNumberZeroSection K ≫ γKer = η[(kernel f).X] := by
      apply TauCeti.GroupScheme.kernel_hom_ext
      rw [Category.assoc, TauCeti.GroupScheme.kernelLift_ι, γ.2,
        IsOneHom.one_hom (kernel.ι f).hom.hom]
    let γK : PointedDualNumberHom η[(kernel f).X] := ⟨γKer, hsec⟩
    refine ⟨(pointedTangentDualNumberEquiv η[(kernel f).X]).symm γK, ?_⟩
    apply (pointedTangentDualNumberEquiv η[G.X]).injective
    apply PointedDualNumberHom.ext
    rw [lieMap_def, pointedTangentDualNumberEquiv_naturality, Equiv.apply_symm_apply]
    exact TauCeti.GroupScheme.kernelLift_ι γ.1 hγf

/-- Canonical `K`-linear isomorphism `Lie(ker f) ≃ₗ[K] ker(Lie(f))` for a homomorphism `f : G ⟶ H`
of group schemes over `Spec K`. -/
noncomputable def lieKernelLinearEquiv (f : G ⟶ H) :
    LieTangentSpace (kernel f).X ≃ₗ[K] LinearMap.ker (lieMap f.hom.hom) :=
  (LinearEquiv.ofInjective (lieMap (kernel.ι f).hom.hom) (lieMap_kernel_ι_injective f)).trans
    (LinearEquiv.ofEq _ _ (range_lieMap_kernel_ι f))

/-- Unfolding equation for `lieKernelLinearEquiv f`. -/
theorem lieKernelLinearEquiv_def (f : G ⟶ H) :
    lieKernelLinearEquiv f =
      (LinearEquiv.ofInjective (lieMap (kernel.ι f).hom.hom) (lieMap_kernel_ι_injective f)).trans
        (LinearEquiv.ofEq _ _ (range_lieMap_kernel_ι f)) := by
  unfold lieKernelLinearEquiv; rfl

/-- Underlying tangent vector in `LieTangentSpace G.X` of `lieKernelLinearEquiv f u` is
`lieMap (kernel.ι f).hom.hom u`. -/
@[simp, grind =]
theorem coe_lieKernelLinearEquiv_apply (f : G ⟶ H) (u : LieTangentSpace (kernel f).X) :
    (lieKernelLinearEquiv f u : LieTangentSpace G.X) = lieMap (kernel.ι f).hom.hom u := by
  rw [lieKernelLinearEquiv_def]; rfl

/-- Applying `lieMap (kernel.ι f).hom.hom` to `(lieKernelLinearEquiv f).symm v` recovers `v.1`. -/
@[simp, grind =]
theorem lieMap_kernel_ι_lieKernelLinearEquiv_symm (f : G ⟶ H)
    (v : LinearMap.ker (lieMap f.hom.hom)) :
    lieMap (kernel.ι f).hom.hom ((lieKernelLinearEquiv f).symm v) = v.1 := by
  have h := congrArg Subtype.val ((lieKernelLinearEquiv f).apply_symm_apply v)
  rwa [coe_lieKernelLinearEquiv_apply] at h

/-- For a homomorphism `f : G ⟶ H` of group schemes over `Spec K`, `lieMap f.hom.hom` is injective
if and only if `LieTangentSpace (kernel f).X` is a subsingleton. -/
theorem lieMap_injective_iff_subsingleton_lieTangentSpace_kernel (f : G ⟶ H) :
    Function.Injective (lieMap f.hom.hom) ↔ Subsingleton (LieTangentSpace (kernel f).X) := by
  rw [← LinearMap.ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  exact (lieKernelLinearEquiv f).toEquiv.subsingleton_congr.symm

end KernelLeftExactness

/-! ### Part 4: Domain-authentic positive and negative witnesses over `Spec K` -/

section Witnesses

variable (K : Type u) [Field K]

/-- Over any field `K`, the additive group scheme `𝔾_{a, K}` has nontrivial underlying carrier,
nontrivial identity tangent space `Lie(𝔾_{a, K})`, non-vanishing invariant differentials
`ω_{𝔾_{a, K}/K}`, and non-formally-unramified (hence non-étale) structure morphism. -/
private theorem additiveGroup_lieTangent_witness :
    Nontrivial (TauCeti.AdditiveGroup.groupScheme K).X.left ∧
      Nontrivial (LieTangentSpace (TauCeti.AdditiveGroup.groupScheme K).X) ∧
      ¬ FormallyUnramified (TauCeti.AdditiveGroup.groupScheme K).X.hom ∧
      ¬ Etale (TauCeti.AdditiveGroup.groupScheme K).X.hom ∧
      ¬ IsZero (invariantDifferentials (TauCeti.AdditiveGroup.groupScheme K).X) := by
  let G := TauCeti.AdditiveGroup.groupScheme K
  have hcarrier : Nontrivial G.X.left := by
    rw [TauCeti.AdditiveGroup.groupScheme_X_left]
    let f₀ : SymmetricAlgebra K K →+* K :=
      (MvPolynomial.aeval (fun _ ↦ (0 : K))).toRingHom.comp
        (TauCeti.AdditiveGroup.coordinateAlgEquiv K).toRingHom
    let f₁ : SymmetricAlgebra K K →+* K :=
      (MvPolynomial.aeval (fun _ ↦ (1 : K))).toRingHom.comp
        (TauCeti.AdditiveGroup.coordinateAlgEquiv K).toRingHom
    let p₀ : PrimeSpectrum (SymmetricAlgebra K K) :=
      PrimeSpectrum.comap f₀ ⟨⊥, Ideal.isPrime_bot⟩
    let p₁ : PrimeSpectrum (SymmetricAlgebra K K) :=
      PrimeSpectrum.comap f₁ ⟨⊥, Ideal.isPrime_bot⟩
    refine ⟨⟨p₀, p₁, fun h ↦ ?_⟩⟩
    have hmem : SymmetricAlgebra.ι K K 1 ∈ p₀.asIdeal := by
      change f₀ (SymmetricAlgebra.ι K K 1) = 0; simp [f₀]
    rw [h] at hmem
    change f₁ (SymmetricAlgebra.ι K K 1) = 0 at hmem; simp [f₁] at hmem
  have hlie : Nontrivial (LieTangentSpace G.X) := by
    let eD : dualNumberOver K ≅
        (Spec (CommRingCat.of (DualNumber K))).asOver (Spec (CommRingCat.of K)) :=
      Over.isoMk (Iso.refl _)
        ((Category.id_comp ((Spec (.of (DualNumber K))).asOver (Spec (.of K))).hom).trans
          ((specOverSpec_over (R := .of K) (A := .of (DualNumber K))).trans
            (dualNumberOver_hom K).symm))
    let eK : 𝟙_ (Over (Spec (.of K))) ≅
        (Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of K)) :=
      Over.isoMk (Iso.refl _)
        ((Category.id_comp ((Spec (.of K)).asOver (Spec (.of K))).hom).trans
          ((specOverSpec_over (R := .of K) (A := .of K)).trans
            (by rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]; rfl)))
    let γAsOver := (TauCeti.AdditiveGroup.schemePointsMulEquiv (R := K) (DualNumber K)).symm
      (Multiplicative.ofAdd (DualNumber.eps : DualNumber K))
    let φ : DualNumber K →ₐ[K] K := TrivSqZeroExt.fstHom K K K
    let sφ : (Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of K)) ⟶
        (Spec (CommRingCat.of (DualNumber K))).asOver (Spec (CommRingCat.of K)) :=
      (Spec.map (CommRingCat.ofHom φ.toRingHom)).asOver (Spec (CommRingCat.of K))
    have hsq : dualNumberZeroSection K ≫ eD.hom = eK.hom ≫ sφ := by
      apply Over.OverMorphism.ext
      change (dualNumberZeroSection K).left ≫ 𝟙 _ = 𝟙 _ ≫ Spec.map (CommRingCat.ofHom φ.toRingHom)
      rw [Category.comp_id, Category.id_comp, dualNumberZeroSection_left]
    have hsφ : sφ ≫ γAsOver = 1 := by
      apply (TauCeti.AdditiveGroup.schemePointsMulEquiv (R := K) K).injective
      rw [map_one, TauCeti.AdditiveGroup.schemePointsMulEquiv_mapValue (DualNumber K) φ γAsOver,
        MulEquiv.apply_symm_apply]
      have hφeps : φ DualNumber.eps = 0 := rfl
      rw [toAdd_ofAdd, hφeps, ofAdd_zero]
    have hsec : dualNumberZeroSection K ≫ (eD.hom ≫ γAsOver) = η[G.X] := by
      rw [← Category.assoc, hsq, Category.assoc, hsφ, MonObj.comp_one, ← MonObj.one_eq_one]
    have hne : eD.hom ≫ γAsOver ≠ toUnit (dualNumberOver K) ≫ η[G.X] := by
      intro heq
      have hone : toUnit (dualNumberOver K) ≫ η[G.X] = eD.hom ≫ 1 := by
        rw [← Hom.one_def, MonObj.comp_one]
      rw [hone, cancel_epi eD.hom] at heq
      have hval := congrArg (TauCeti.AdditiveGroup.schemePointsMulEquiv (R := K) (DualNumber K)) heq
      rw [MulEquiv.apply_symm_apply, map_one] at hval
      have hsnd : (DualNumber.eps : DualNumber K).snd = (0 : DualNumber K).snd :=
        congrArg TrivSqZeroExt.snd (congrArg Multiplicative.toAdd hval)
      simp at hsnd
    let γPt : PointedDualNumberHom η[G.X] := ⟨eD.hom ≫ γAsOver, hsec⟩
    refine ⟨⟨(pointedTangentDualNumberEquiv η[G.X]).symm γPt, 0, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun v ↦ (pointedTangentDualNumberEquiv η[G.X] v).1) h
    rw [Equiv.apply_symm_apply, pointedTangentDualNumberEquiv_zero] at h0
    exact hne h0
  have hnot_fu : ¬ FormallyUnramified G.X.hom := fun hfu ↦ by
    have _ : Subsingleton (LieTangentSpace G.X) :=
      subsingleton_pointedTangentSpace_of_formallyUnramified η[G.X]
    exact false_of_nontrivial_of_subsingleton (LieTangentSpace G.X)
  have hnot_zero : ¬ IsZero (invariantDifferentials G.X) :=
    mt (formallyUnramified_iff_isZero_invariantDifferentials G.X).mpr hnot_fu
  have hnot_etale : ¬ Etale G.X.hom := fun het ↦ hnot_fu inferInstance
  exact ⟨hcarrier, hlie, hnot_fu, hnot_etale, hnot_zero⟩

/-- Over any field `K` (characteristic `2` included), the finite constant group scheme `(ℤ/2ℤ)_K`
has nontrivial underlying carrier, étale structure morphism, vanishing `ω_{(ℤ/2ℤ)_K/K}`, and
trivial identity tangent space `Lie((ℤ/2ℤ)_K)` of `K`-rank `0`. -/
private theorem constantGroup_zmod2_lieTangent_witness :
    Nontrivial (TauCeti.ConstantGroup.groupScheme K (ULift.{u} (Multiplicative (ZMod 2)))).X.left ∧
      Etale (TauCeti.ConstantGroup.groupScheme K (ULift.{u} (Multiplicative (ZMod 2)))).X.hom ∧
      IsZero
        (invariantDifferentials
          (TauCeti.ConstantGroup.groupScheme K (ULift.{u} (Multiplicative (ZMod 2)))).X) ∧
      Subsingleton
        (LieTangentSpace
          (TauCeti.ConstantGroup.groupScheme K (ULift.{u} (Multiplicative (ZMod 2)))).X) ∧
      Module.rank K
        (LieTangentSpace
          (TauCeti.ConstantGroup.groupScheme K (ULift.{u} (Multiplicative (ZMod 2)))).X) = 0 := by
  let Γ := ULift.{u} (Multiplicative (ZMod 2))
  let G := TauCeti.ConstantGroup.groupScheme K Γ
  have hcarrier : Nontrivial G.X.left := by
    rw [TauCeti.ConstantGroup.groupScheme_X_left]
    let g₀ : Γ := ULift.up (Multiplicative.ofAdd 0)
    let g₁ : Γ := ULift.up (Multiplicative.ofAdd 1)
    let p₀ : PrimeSpectrum (TauCeti.ConstantGroup.coordinateRing K Γ) :=
      PrimeSpectrum.comap (TauCeti.ConstantGroup.eval K Γ g₀).toRingHom ⟨⊥, Ideal.isPrime_bot⟩
    let p₁ : PrimeSpectrum (TauCeti.ConstantGroup.coordinateRing K Γ) :=
      PrimeSpectrum.comap (TauCeti.ConstantGroup.eval K Γ g₁).toRingHom ⟨⊥, Ideal.isPrime_bot⟩
    refine ⟨⟨p₀, p₁, fun h ↦ ?_⟩⟩
    classical
    let δ₁ := TauCeti.ConstantGroup.delta K Γ g₁
    have hne : g₀ ≠ g₁ := fun h01 ↦
      (zero_ne_one (α := ZMod 2))
        (by simpa [g₀, g₁] using congrArg (fun x : Γ ↦ x.down.toAdd) h01)
    have hmem : δ₁ ∈ p₀.asIdeal := by
      change TauCeti.ConstantGroup.eval K Γ g₀ δ₁ = 0; simp [δ₁, hne]
    rw [h] at hmem
    change TauCeti.ConstantGroup.eval K Γ g₁ δ₁ = 0 at hmem; simp [δ₁] at hmem
  have hetale : Etale G.X.hom := inferInstance
  have hzero : IsZero (invariantDifferentials G.X) :=
    ((etale_iff_smooth_and_isZero_invariantDifferentials G.X).mp hetale).2
  have hsub : Subsingleton (LieTangentSpace G.X) :=
    subsingleton_pointedTangentSpace_of_formallyUnramified η[G.X]
  exact ⟨hcarrier, hetale, hzero, hsub, rank_subsingleton' K (LieTangentSpace G.X)⟩

end Witnesses

end AlgebraicGeometry

end PaperLib
