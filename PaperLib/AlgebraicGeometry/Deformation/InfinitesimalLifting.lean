module

public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.UniversalHomeomorphism
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening

import Mathlib.RingTheory.Noetherian.Nilpotent
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.FinitePresentation
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified

/-!
# Infinitesimal Lifting, Obstructed Additive Torsors, and Scaled-Trace Splittings

This module develops obstructed additive torsors and equivariant deformation-fiber comparisons,
explicit $R$-linear direct-sum splittings from unit-scaled trace sections, and relative lifting of
scheme morphisms along thickenings (`TauCeti.AlgebraicGeometry.IsThickening` and
`TauCeti.AlgebraicGeometry.IsFirstOrderThickening`) together with affine square-zero derivation
torsors.

## Main declarations

* `TauCeti.Deformation.IsObstructedAddTorsor`, `TauCeti.Deformation.obstructedTorsorEquiv`,
  `TauCeti.Deformation.obstructedAddTorsor`, `TauCeti.Deformation.ObstructedTorsorHom`,
  `TauCeti.Deformation.ObstructedTorsorHom.IsDeformationEquivalence`, and
  `TauCeti.Deformation.ObstructedTorsorHom.IsDeformationEquivalence.liftEquiv`: obstructed
  additive torsors, equivariant comparison morphisms, and standard deformation fiber equivalences.
* `TauCeti.Deformation.sub_inv_smul_mem_ker`, `TauCeti.Deformation.traceSplittingLinearEquiv`,
  `TauCeti.Deformation.eq_zero_iff_traceFree_eq_zero_and_trace_eq_zero`,
  `TauCeti.Deformation.eq_zero_iff_trace_eq_zero_of_subsingleton_ker`, and
  `TauCeti.Deformation.nonempty_of_scaledSection_of_subsingleton_ker_of_trace_eq_zero`: explicit
  $R$-linear direct-sum splitting $E \simeq_R \ker(\mathrm{tr}) \times H$ associated to a scaled
  section $\mathrm{tr}(\iota(h)) = u \cdot h$ with invertible scalar $u \in R^\times$, and the
  resulting fixed-trace vanishing and unobstructedness criteria.
* `AlgebraicGeometry.Scheme.RelativeMorphismLift`,
  `AlgebraicGeometry.Scheme.subsingleton_relativeMorphismLift_of_isNilpotent_ker`,
  `AlgebraicGeometry.Scheme.subsingleton_relativeMorphismLift_of_isFirstOrderThickening`,
  `AlgebraicGeometry.Scheme.subsingleton_relativeMorphismLift_of_isThickening`,
  `Scheme.subsingleton_relativeMorphismLift_of_isThickening_of_locallyOfFinitePresentation`,
  `AlgebraicGeometry.Scheme.uniqueRelativeMorphismLiftOfEtale`,
  `AlgebraicGeometry.Scheme.specRelativeMorphismLiftEquivAlgHom`,
  `AlgebraicGeometry.Scheme.nonempty_specRelativeMorphismLift_of_isFirstOrderThickening`,
  `AlgebraicGeometry.Scheme.nonempty_specRelativeMorphismLift_of_isThickening`,
  `AlgebraicGeometry.Scheme.uniqueSpecRelativeMorphismLiftOfFormallyEtale`,
  `AlgebraicGeometry.Scheme.isFirstOrderThickening_specMap_quotientMk`,
  `AlgebraicGeometry.Scheme.derivationEquivSpecRelativeMorphismLift`,
  `AlgebraicGeometry.Scheme.nontrivial_specRelativeMorphismLift_affineLine`, and
  `AlgebraicGeometry.Scheme.isEmpty_specRelativeMorphismLift_zmodTwo_zmodFour`: relative morphism
  lifts of schemes along thickenings, formal unramifiedness/smoothness/étaleness criteria, and
  affine square-zero derivation torsors.
-/

@[expose] public section

namespace TauCeti.Deformation

section ObstructedTorsors

/-- Let $T_1$ be an additive group acting on a lift carrier $L$, and let $\mathrm{ob} \in T_2$ be
an element of a pointed obstruction type $(T_2, 0)$. The class `IsObstructedAddTorsor T₁ L ob`
asserts that $L$ is nonempty if and only if $\mathrm{ob} = 0$, and that for every base lift
$x_0 \in L$ the orbit map $v \mapsto v +ᵥ x_0$ is bijective. -/
class IsObstructedAddTorsor (T₁ : Type*) {T₂ : Type*} (L : Type*) [AddGroup T₁] [Zero T₂]
    [AddAction T₁ L] (ob : T₂) : Prop where
  /-- A lift exists in $L$ if and only if the obstruction $\mathrm{ob}$ vanishes. -/
  nonempty_iff_ob_eq_zero : Nonempty L ↔ ob = 0
  /-- Every nonempty lift fiber is freely and transitively acted upon by $T_1$. -/
  bijective_vadd : ∀ x₀ : L, Function.Bijective (fun v : T₁ ↦ v +ᵥ x₀)

/-- Characterization of `IsObstructedAddTorsor T₁ L ob` by the nonemptiness criterion and
bijectivity of each translation orbit map. -/
@[grind =]
theorem isObstructedAddTorsor_iff (T₁ : Type*) {T₂ : Type*} (L : Type*) [AddGroup T₁] [Zero T₂]
    [AddAction T₁ L] (ob : T₂) :
    IsObstructedAddTorsor T₁ L ob ↔
      (Nonempty L ↔ ob = 0) ∧ ∀ x₀ : L, Function.Bijective (fun v : T₁ ↦ v +ᵥ x₀) :=
  ⟨fun h ↦ ⟨h.nonempty_iff_ob_eq_zero, h.bijective_vadd⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Any genuine `AddTorsor G P` forms an unobstructed `IsObstructedAddTorsor` at `0 : T₂`. -/
instance instIsObstructedAddTorsorZeroOfAddTorsor {G P T₂ : Type*} [AddGroup G] [AddTorsor G P]
    [Zero T₂] : IsObstructedAddTorsor G P (0 : T₂) where
  nonempty_iff_ob_eq_zero := ⟨fun _ ↦ rfl, fun _ ↦ AddTorsor.nonempty⟩
  bijective_vadd x₀ := (Equiv.vaddConst x₀).bijective

/-- An empty carrier `L` acted upon vacuously by `T₁` is an obstructed additive torsor for any
nonzero obstruction `ob ≠ 0`. -/
theorem isObstructedAddTorsor_of_isEmpty (T₁ : Type*) {T₂ : Type*} (L : Type*) [AddGroup T₁]
    [Zero T₂] [AddAction T₁ L] [IsEmpty L] {ob : T₂} (hob : ob ≠ 0) :
    IsObstructedAddTorsor T₁ L ob where
  nonempty_iff_ob_eq_zero := ⟨fun ⟨x⟩ ↦ isEmptyElim x, fun h0 ↦ (hob h0).elim⟩
  bijective_vadd x₀ := isEmptyElim x₀

/-- Orbit bijection $T_1 \simeq L$ induced by a base lift $x_0 \in L$ in an obstructed additive
torsor. -/
noncomputable def obstructedTorsorEquiv (T₁ : Type*) {T₂ L : Type*} [AddGroup T₁] [Zero T₂]
    [AddAction T₁ L] (ob : T₂) [h : IsObstructedAddTorsor T₁ L ob] (x₀ : L) :
    T₁ ≃ L :=
  Equiv.ofBijective (fun v ↦ v +ᵥ x₀) (h.bijective_vadd x₀)

/-- Definitional formula for `obstructedTorsorEquiv`. -/
theorem obstructedTorsorEquiv_def (T₁ : Type*) {T₂ L : Type*} [AddGroup T₁] [Zero T₂]
    [AddAction T₁ L] (ob : T₂) [h : IsObstructedAddTorsor T₁ L ob] (x₀ : L) :
    obstructedTorsorEquiv T₁ ob x₀ =
      Equiv.ofBijective (fun v ↦ v +ᵥ x₀) (h.bijective_vadd x₀) :=
  rfl

/-- Applying `obstructedTorsorEquiv T₁ ob x₀` translates `x₀` by `v`. -/
@[simp, grind =]
theorem obstructedTorsorEquiv_apply (T₁ : Type*) {T₂ L : Type*} [AddGroup T₁] [Zero T₂]
    [AddAction T₁ L] (ob : T₂) [IsObstructedAddTorsor T₁ L ob] (x₀ : L) (v : T₁) :
    obstructedTorsorEquiv T₁ ob x₀ v = v +ᵥ x₀ :=
  rfl

/-- Translating `x₀` by `(obstructedTorsorEquiv T₁ ob x₀).symm x` recovers `x`. -/
@[simp, grind =]
theorem vadd_obstructedTorsorEquiv_symm (T₁ : Type*) {T₂ L : Type*} [AddGroup T₁] [Zero T₂]
    [AddAction T₁ L] (ob : T₂) [IsObstructedAddTorsor T₁ L ob] (x₀ x : L) :
    (obstructedTorsorEquiv T₁ ob x₀).symm x +ᵥ x₀ = x :=
  (obstructedTorsorEquiv T₁ ob x₀).apply_symm_apply x

/-- Taking the inverse orbit coordinate of `v +ᵥ x₀` recovers `v`. -/
@[simp, grind =]
theorem obstructedTorsorEquiv_symm_vadd (T₁ : Type*) {T₂ L : Type*} [AddGroup T₁] [Zero T₂]
    [AddAction T₁ L] (ob : T₂) [IsObstructedAddTorsor T₁ L ob] (x₀ : L) (v : T₁) :
    (obstructedTorsorEquiv T₁ ob x₀).symm (v +ᵥ x₀) = v :=
  (obstructedTorsorEquiv T₁ ob x₀).symm_apply_apply v

/-- Whenever $\mathrm{ob} = 0$, an `IsObstructedAddTorsor T₁ L ob` upgrades $L$ to an
`AddTorsor T₁ L`. -/
@[instance_reducible]
noncomputable def obstructedAddTorsor (T₁ : Type*) {T₂ L : Type*} [AddGroup T₁] [Zero T₂]
    [AddAction T₁ L] (ob : T₂) [h : IsObstructedAddTorsor T₁ L ob] (hob : ob = 0) :
    AddTorsor T₁ L where
  vsub x y := (obstructedTorsorEquiv T₁ ob y).symm x
  nonempty := h.nonempty_iff_ob_eq_zero.mpr hob
  vsub_vadd' x y := (obstructedTorsorEquiv T₁ ob y).apply_symm_apply x
  vadd_vsub' v y := (obstructedTorsorEquiv T₁ ob y).symm_apply_apply v

/-- If $\mathrm{ob} = 0$ and the tangent group $T_1$ is a subsingleton, then the lift fiber $L$ has
a unique element. -/
theorem nonempty_unique_of_ob_eq_zero_of_subsingleton (T₁ : Type*) {T₂ L : Type*}
    [AddGroup T₁] [Zero T₂] [AddAction T₁ L] (ob : T₂) [h : IsObstructedAddTorsor T₁ L ob]
    (hob : ob = 0) [Subsingleton T₁] :
    Nonempty (Unique L) := by
  obtain ⟨x₀⟩ := h.nonempty_iff_ob_eq_zero.mpr hob
  have : Unique T₁ := uniqueOfSubsingleton (0 : T₁)
  exact ⟨(obstructedTorsorEquiv T₁ ob x₀).symm.unique⟩

/-- If both $T_1$ and $T_2$ are subsingletons in an obstructed additive torsor, then $\mathrm{ob}$
vanishes and $L$ consists of a unique lift. -/
theorem nonempty_unique_of_subsingleton (T₁ : Type*) {T₂ L : Type*}
    [AddGroup T₁] [Zero T₂] [AddAction T₁ L] (ob : T₂) [IsObstructedAddTorsor T₁ L ob]
    [Subsingleton T₁] [Subsingleton T₂] :
    Nonempty (Unique L) :=
  nonempty_unique_of_ob_eq_zero_of_subsingleton T₁ ob (Subsingleton.elim ob 0)

end ObstructedTorsors

section ObstructedTorsorComparisons

/-- Equivariant comparison morphism between two obstructed deformation fibers $(L, T_1, T_2,
\mathrm{ob})$ and $(L', T_1', T_2', \mathrm{ob}')$ over a semiring $R$, bundling a fiber map
$f_L : L \to L'$ and $R$-linear tangent and obstruction maps $\varphi_1 : T_1 \to_R T_1'$,
$\varphi_2 : T_2 \to_R T_2'$ satisfying $\varphi_2(\mathrm{ob}) = \mathrm{ob}'$ and
$f_L(v +ᵥ x) = \varphi_1(v) +ᵥ f_L(x)$. -/
@[ext]
structure ObstructedTorsorHom (R : Type*) [Semiring R]
    (T₁ T₁' : Type*) {T₂ T₂' : Type*} (L L' : Type*)
    [AddCommGroup T₁] [Module R T₁] [AddCommGroup T₁'] [Module R T₁']
    [AddCommMonoid T₂] [Module R T₂] [AddCommMonoid T₂'] [Module R T₂']
    [AddAction T₁ L] [AddAction T₁' L']
    (ob : T₂) (ob' : T₂') where
  /-- Induced map on lift fibers. -/
  mapLift : L → L'
  /-- $R$-linear map on tangent modules. -/
  mapTangent : T₁ →ₗ[R] T₁'
  /-- $R$-linear map on obstruction modules. -/
  mapObstruction : T₂ →ₗ[R] T₂'
  /-- Compatibility with obstruction elements. -/
  map_ob : mapObstruction ob = ob'
  /-- Equivariance of `mapLift` with respect to `mapTangent`. -/
  map_vadd : ∀ (v : T₁) (x : L), mapLift (v +ᵥ x) = mapTangent v +ᵥ mapLift x

namespace ObstructedTorsorHom

variable {R : Type*} [Semiring R]
  {T₁ T₁' T₁'' T₂ T₂' T₂'' L L' L'' : Type*}
  [AddCommGroup T₁] [Module R T₁] [AddCommGroup T₁'] [Module R T₁']
  [AddCommGroup T₁''] [Module R T₁'']
  [AddCommMonoid T₂] [Module R T₂] [AddCommMonoid T₂'] [Module R T₂']
  [AddCommMonoid T₂''] [Module R T₂'']
  [AddAction T₁ L] [AddAction T₁' L'] [AddAction T₁'' L'']

/-- Fiber map projection of `ObstructedTorsorHom.mk`. -/
@[simp]
theorem mk_mapLift {ob : T₂} {ob' : T₂'} (fL : L → L') (f₁ : T₁ →ₗ[R] T₁')
    (f₂ : T₂ →ₗ[R] T₂') (hob : f₂ ob = ob')
    (hv : ∀ (v : T₁) (x : L), fL (v +ᵥ x) = f₁ v +ᵥ fL x) :
    (ObstructedTorsorHom.mk (T₁ := T₁) (T₁' := T₁') fL f₁ f₂ hob hv).mapLift = fL :=
  rfl

/-- Tangent map projection of `ObstructedTorsorHom.mk`. -/
@[simp]
theorem mk_mapTangent {ob : T₂} {ob' : T₂'} (fL : L → L') (f₁ : T₁ →ₗ[R] T₁')
    (f₂ : T₂ →ₗ[R] T₂') (hob : f₂ ob = ob')
    (hv : ∀ (v : T₁) (x : L), fL (v +ᵥ x) = f₁ v +ᵥ fL x) :
    (ObstructedTorsorHom.mk (T₁ := T₁) (T₁' := T₁') fL f₁ f₂ hob hv).mapTangent = f₁ :=
  rfl

/-- Obstruction map projection of `ObstructedTorsorHom.mk`. -/
@[simp]
theorem mk_mapObstruction {ob : T₂} {ob' : T₂'} (fL : L → L') (f₁ : T₁ →ₗ[R] T₁')
    (f₂ : T₂ →ₗ[R] T₂') (hob : f₂ ob = ob')
    (hv : ∀ (v : T₁) (x : L), fL (v +ᵥ x) = f₁ v +ᵥ fL x) :
    (ObstructedTorsorHom.mk (T₁ := T₁) (T₁' := T₁') fL f₁ f₂ hob hv).mapObstruction = f₂ :=
  rfl

variable (R T₁ L) in
/-- Identity comparison morphism on $(L, \mathrm{ob})$. -/
@[simps]
def id (ob : T₂) : ObstructedTorsorHom R T₁ T₁ L L ob ob where
  mapLift x := x
  mapTangent := LinearMap.id
  mapObstruction := LinearMap.id
  map_ob := rfl
  map_vadd _ _ := rfl

variable (R T₁ L) in
/-- Definitional formula for `ObstructedTorsorHom.id`. -/
theorem id_def (ob : T₂) :
    ObstructedTorsorHom.id R T₁ L ob =
      { mapLift := fun x ↦ x
        mapTangent := LinearMap.id
        mapObstruction := LinearMap.id
        map_ob := rfl
        map_vadd := fun _ _ ↦ rfl } :=
  rfl

/-- Composition of equivariant comparison morphisms between obstructed torsors. -/
@[simps]
def comp {ob : T₂} {ob' : T₂'} {ob'' : T₂''}
    (Ψ : ObstructedTorsorHom R T₁' T₁'' L' L'' ob' ob'')
    (Φ : ObstructedTorsorHom R T₁ T₁' L L' ob ob') :
    ObstructedTorsorHom R T₁ T₁'' L L'' ob ob'' where
  mapLift x := Ψ.mapLift (Φ.mapLift x)
  mapTangent := Ψ.mapTangent.comp Φ.mapTangent
  mapObstruction := Ψ.mapObstruction.comp Φ.mapObstruction
  map_ob := by rw [LinearMap.comp_apply, Φ.map_ob, Ψ.map_ob]
  map_vadd v x := by rw [Φ.map_vadd, Ψ.map_vadd, LinearMap.comp_apply]

/-- Definitional formula for `ObstructedTorsorHom.comp`. -/
theorem comp_def {ob : T₂} {ob' : T₂'} {ob'' : T₂''}
    (Ψ : ObstructedTorsorHom R T₁' T₁'' L' L'' ob' ob'')
    (Φ : ObstructedTorsorHom R T₁ T₁' L L' ob ob') :
    Ψ.comp Φ =
      { mapLift := fun x ↦ Ψ.mapLift (Φ.mapLift x)
        mapTangent := Ψ.mapTangent.comp Φ.mapTangent
        mapObstruction := Ψ.mapObstruction.comp Φ.mapObstruction
        map_ob := by rw [LinearMap.comp_apply, Φ.map_ob, Ψ.map_ob]
        map_vadd := fun v x ↦ by rw [Φ.map_vadd, Ψ.map_vadd, LinearMap.comp_apply] } :=
  rfl

/-- Obstruction reflection: if `Φ.mapObstruction` is injective, then
$\mathrm{ob} = 0 \iff \mathrm{ob}' = 0$. -/
theorem ob_eq_zero_iff_of_injective {ob : T₂} {ob' : T₂'}
    (Φ : ObstructedTorsorHom R T₁ T₁' L L' ob ob')
    (hinj : Function.Injective Φ.mapObstruction) :
    ob = 0 ↔ ob' = 0 := by
  rw [← Φ.map_ob, ← map_zero Φ.mapObstruction]
  exact ⟨congrArg _, fun h ↦ hinj h⟩

/-- Standard deformation-equivalence criterion on a comparison morphism `Φ`: `Φ.mapTangent` is
bijective on tangent modules and `Φ.mapObstruction` is injective on obstruction modules. -/
def IsDeformationEquivalence {ob : T₂} {ob' : T₂'}
    (Φ : ObstructedTorsorHom R T₁ T₁' L L' ob ob') : Prop :=
  Function.Bijective Φ.mapTangent ∧ Function.Injective Φ.mapObstruction

/-- Definitional formula for `IsDeformationEquivalence`. -/
theorem isDeformationEquivalence_def {ob : T₂} {ob' : T₂'}
    (Φ : ObstructedTorsorHom R T₁ T₁' L L' ob ob') :
    Φ.IsDeformationEquivalence =
      (Function.Bijective Φ.mapTangent ∧ Function.Injective Φ.mapObstruction) :=
  rfl

/-- Characterization of `IsDeformationEquivalence` by tangent bijectivity and obstruction
injectivity. -/
@[grind =]
theorem isDeformationEquivalence_iff {ob : T₂} {ob' : T₂'}
    (Φ : ObstructedTorsorHom R T₁ T₁' L L' ob ob') :
    Φ.IsDeformationEquivalence ↔
      Function.Bijective Φ.mapTangent ∧ Function.Injective Φ.mapObstruction :=
  Iff.rfl

variable (R T₁ L) in
/-- The identity comparison morphism is a standard deformation equivalence. -/
theorem isDeformationEquivalence_id (ob : T₂) :
    (ObstructedTorsorHom.id R T₁ L ob).IsDeformationEquivalence :=
  ⟨Function.bijective_id, Function.injective_id⟩

/-- Composition preserves `IsDeformationEquivalence`. -/
theorem IsDeformationEquivalence.comp {ob : T₂} {ob' : T₂'} {ob'' : T₂''}
    {Ψ : ObstructedTorsorHom R T₁' T₁'' L' L'' ob' ob''}
    {Φ : ObstructedTorsorHom R T₁ T₁' L L' ob ob'}
    (hΨ : Ψ.IsDeformationEquivalence) (hΦ : Φ.IsDeformationEquivalence) :
    (Ψ.comp Φ).IsDeformationEquivalence :=
  ⟨hΨ.1.comp hΦ.1, hΨ.2.comp hΦ.2⟩

/-- If `Φ` is a deformation equivalence, then $\mathrm{ob} = 0 \iff \mathrm{ob}' = 0$. -/
theorem IsDeformationEquivalence.ob_eq_zero_iff {ob : T₂} {ob' : T₂'}
    {Φ : ObstructedTorsorHom R T₁ T₁' L L' ob ob'}
    (hΦ : Φ.IsDeformationEquivalence) :
    ob = 0 ↔ ob' = 0 :=
  Φ.ob_eq_zero_iff_of_injective hΦ.2

/-- Standard square-zero fiber-equivalence theorem: if `L` and `L'` are obstructed additive torsors
and `Φ` satisfies `IsDeformationEquivalence` (`mapTangent` bijective and `mapObstruction`
injective), then `Φ.mapLift : L → L'` is bijective. -/
theorem IsDeformationEquivalence.bijective_mapLift {ob : T₂} {ob' : T₂'}
    [hL : IsObstructedAddTorsor T₁ L ob] [hL' : IsObstructedAddTorsor T₁' L' ob']
    {Φ : ObstructedTorsorHom R T₁ T₁' L L' ob ob'}
    (hΦ : Φ.IsDeformationEquivalence) :
    Function.Bijective Φ.mapLift := by
  by_cases hne : Nonempty L'
  · have hob' : ob' = 0 := hL'.nonempty_iff_ob_eq_zero.mp hne
    have hob : ob = 0 := hΦ.ob_eq_zero_iff.mpr hob'
    obtain ⟨x₀⟩ := hL.nonempty_iff_ob_eq_zero.mpr hob
    have hcomm : Φ.mapLift ∘ obstructedTorsorEquiv T₁ ob x₀ =
        obstructedTorsorEquiv T₁' ob' (Φ.mapLift x₀) ∘ Φ.mapTangent := by
      ext v
      exact Φ.map_vadd v x₀
    have hbij_comp :
        Function.Bijective (Φ.mapLift ∘ obstructedTorsorEquiv T₁ ob x₀) := by
      rw [hcomm]
      exact (obstructedTorsorEquiv T₁' ob' (Φ.mapLift x₀)).bijective.comp hΦ.1
    exact (Function.Bijective.of_comp_iff Φ.mapLift
      (obstructedTorsorEquiv T₁ ob x₀).bijective).mp hbij_comp
  · exact ⟨fun x _ _ ↦ (hne ⟨Φ.mapLift x⟩).elim, fun y ↦ (hne ⟨y⟩).elim⟩

/-- Equivalence `L ≃ L'` promoted from `IsDeformationEquivalence.bijective_mapLift`. -/
noncomputable def IsDeformationEquivalence.liftEquiv {ob : T₂} {ob' : T₂'}
    [IsObstructedAddTorsor T₁ L ob] [IsObstructedAddTorsor T₁' L' ob']
    {Φ : ObstructedTorsorHom R T₁ T₁' L L' ob ob'}
    (hΦ : Φ.IsDeformationEquivalence) :
    L ≃ L' :=
  Equiv.ofBijective Φ.mapLift hΦ.bijective_mapLift

/-- Definitional formula for `IsDeformationEquivalence.liftEquiv`. -/
theorem IsDeformationEquivalence.liftEquiv_def {ob : T₂} {ob' : T₂'}
    [IsObstructedAddTorsor T₁ L ob] [IsObstructedAddTorsor T₁' L' ob']
    {Φ : ObstructedTorsorHom R T₁ T₁' L L' ob ob'}
    (hΦ : Φ.IsDeformationEquivalence) :
    hΦ.liftEquiv = Equiv.ofBijective Φ.mapLift hΦ.bijective_mapLift :=
  rfl

/-- Evaluation of `IsDeformationEquivalence.liftEquiv` coincides with `Φ.mapLift`. -/
@[simp, grind =]
theorem IsDeformationEquivalence.liftEquiv_apply {ob : T₂} {ob' : T₂'}
    [IsObstructedAddTorsor T₁ L ob] [IsObstructedAddTorsor T₁' L' ob']
    {Φ : ObstructedTorsorHom R T₁ T₁' L L' ob ob'}
    (hΦ : Φ.IsDeformationEquivalence) (x : L) :
    hΦ.liftEquiv x = Φ.mapLift x :=
  rfl

/-- Right inverse identity for `IsDeformationEquivalence.liftEquiv`. -/
@[simp, grind =]
theorem IsDeformationEquivalence.mapLift_liftEquiv_symm {ob : T₂} {ob' : T₂'}
    [IsObstructedAddTorsor T₁ L ob] [IsObstructedAddTorsor T₁' L' ob']
    {Φ : ObstructedTorsorHom R T₁ T₁' L L' ob ob'}
    (hΦ : Φ.IsDeformationEquivalence) (y : L') :
    Φ.mapLift (hΦ.liftEquiv.symm y) = y :=
  hΦ.liftEquiv.apply_symm_apply y

/-- Left inverse identity for `IsDeformationEquivalence.liftEquiv`. -/
@[simp, grind =]
theorem IsDeformationEquivalence.liftEquiv_symm_mapLift {ob : T₂} {ob' : T₂'}
    [IsObstructedAddTorsor T₁ L ob] [IsObstructedAddTorsor T₁' L' ob']
    {Φ : ObstructedTorsorHom R T₁ T₁' L L' ob ob'}
    (hΦ : Φ.IsDeformationEquivalence) (x : L) :
    hΦ.liftEquiv.symm (Φ.mapLift x) = x :=
  hΦ.liftEquiv.symm_apply_apply x

end ObstructedTorsorHom

/-- Positive unobstructed `[Nontrivial]` witness over `ℚ`: `ℚ` acting on itself by translation
forms an unobstructed `IsObstructedAddTorsor` at `0 : ℚ`, while failing `IsObstructedAddTorsor` at
`1 : ℚ`. -/
theorem isObstructedAddTorsor_rat_zero_and_not_one :
    IsObstructedAddTorsor ℚ ℚ (0 : ℚ) ∧ ¬ IsObstructedAddTorsor ℚ ℚ (1 : ℚ) :=
  ⟨inferInstance, fun h ↦ one_ne_zero (h.nonempty_iff_ob_eq_zero.mp ⟨0⟩)⟩

/-- Additive action of the kernel `{v : ℤ // 2 * v = 0}` on the fiber `{x : ℤ // 2 * x = k}` over
`ℤ`. -/
instance instAddActionEvenFiber (k : ℤ) :
    AddAction (AddSubgroup.zmultiples (0 : ℤ)) { x : ℤ // 2 * x = k } where
  vadd v x := ⟨v.1 + x.1, by
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp v.2
    have hv : v.1 = 0 := by rw [← hn, smul_zero]
    rw [hv, zero_add, x.2]⟩
  zero_vadd x := Subtype.ext (zero_add x.1)
  add_vadd v₁ v₂ x := Subtype.ext (add_assoc v₁.1 v₂.1 x.1)

/-- Obstructed vs unobstructed coset-fiber witness over `ℤ`: for the doubling map
`2 · - : ℤ →+ ℤ`, the fiber `{x : ℤ // 2 * x = k}` over `k : ℤ` is unobstructed at `0 : ZMod 2`
when `k = 0` and obstructed at `(1 : ZMod 2) ≠ 0` when `k = 1`. -/
theorem obstructed_and_unobstructed_int_double_fibers :
    IsObstructedAddTorsor (AddSubgroup.zmultiples (0 : ℤ))
      { x : ℤ // 2 * x = 0 } (0 : ZMod 2) ∧
    IsObstructedAddTorsor (AddSubgroup.zmultiples (0 : ℤ))
      { x : ℤ // 2 * x = 1 } (1 : ZMod 2) := by
  have hempty : IsEmpty { x : ℤ // 2 * x = 1 } := ⟨fun ⟨x, hx⟩ ↦ by omega⟩
  have : Fact (1 < 2) := ⟨Nat.one_lt_two⟩
  refine ⟨?_, isObstructedAddTorsor_of_isEmpty _ _ (one_ne_zero : (1 : ZMod 2) ≠ 0)⟩
  refine ⟨⟨fun _ ↦ rfl, fun _ ↦ ⟨⟨0, mul_zero 2⟩⟩⟩, fun ⟨x₀, hx₀⟩ ↦ ⟨?_, ?_⟩⟩
  · intro v₁ v₂ hvv
    exact Subtype.ext (add_right_cancel (congrArg Subtype.val hvv))
  · intro ⟨x, hx⟩
    refine ⟨0, Subtype.ext ?_⟩
    change (0 : ℤ) + x₀ = x
    omega

/-- Non-identity deformation equivalence witness over `ℤ` vs non-equivalence witness when the
tangent map fails surjectivity. -/
theorem exists_deformationEquivalence_and_nonEquivalence_int :
    (ObstructedTorsorHom.mk (R := ℤ) (T₁ := ℤ × ℤ) (T₁' := ℤ × ℤ)
      (L := ℤ × ℤ) (L' := ℤ × ℤ) (ob := (0 : ℤ)) (ob' := (0 : ℤ))
      Prod.swap (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap LinearMap.id
      rfl (fun _ _ ↦ Prod.ext rfl rfl)).IsDeformationEquivalence ∧
    ¬ (ObstructedTorsorHom.mk (R := ℤ) (T₁ := ℤ) (T₁' := ℤ)
      (L := ℤ) (L' := ℤ) (ob := (0 : ℤ)) (ob' := (0 : ℤ))
      (fun _ ↦ (0 : ℤ)) (0 : ℤ →ₗ[ℤ] ℤ) LinearMap.id
      rfl (fun _ _ ↦ (add_zero 0).symm)).IsDeformationEquivalence := by
  refine ⟨⟨(LinearEquiv.prodComm ℤ ℤ ℤ).bijective, Function.injective_id⟩, fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := h.1.2 (1 : ℤ)
  exact one_ne_zero hx.symm

end ObstructedTorsorComparisons

section ScaledTraceSplitting

variable {R E H : Type*} [CommRing R] [AddCommGroup E] [Module R E] [AddCommGroup H] [Module R H]

/-- For a scaled section $\mathrm{tr}(\iota(h)) = u \cdot h$ with $u \in R^\times$, subtracting
$u^{-1} \iota(\mathrm{tr}(e))$ projects $e \in E$ into $\ker(\mathrm{tr})$. -/
theorem sub_inv_smul_mem_ker (tr : E →ₗ[R] H) (ι : H →ₗ[R] E) (u : Rˣ)
    (hsec : ∀ h : H, tr (ι h) = (u : R) • h) (e : E) :
    e - (↑u⁻¹ : R) • ι (tr e) ∈ LinearMap.ker tr := by
  rw [LinearMap.mem_ker, map_sub, map_smul, hsec (tr e), smul_smul, Units.inv_mul, one_smul,
    sub_self]

/-- Explicit $R$-linear direct-sum splitting $E \simeq_R \ker(\mathrm{tr}) \times H$ associated to
an $R$-linear trace map $\mathrm{tr} : E \to_R H$ and a scaled section $\iota : H \to_R E$
satisfying $\mathrm{tr}(\iota(h)) = u \cdot h$ for an invertible scalar $u \in R^\times$. -/
def traceSplittingLinearEquiv (tr : E →ₗ[R] H) (ι : H →ₗ[R] E) (u : Rˣ)
    (hsec : ∀ h : H, tr (ι h) = (u : R) • h) :
    E ≃ₗ[R] LinearMap.ker tr × H where
  toFun e := (⟨e - (↑u⁻¹ : R) • ι (tr e), sub_inv_smul_mem_ker tr ι u hsec e⟩, (↑u⁻¹ : R) • tr e)
  map_add' x y := by
    ext
    · simp only [Prod.mk_add_mk, Submodule.coe_add, map_add, smul_add]
      abel
    · simp only [Prod.mk_add_mk, map_add, smul_add]
  map_smul' c x := by
    ext
    · simp only [Prod.smul_mk, SetLike.val_smul, RingHom.id_apply, map_smul, smul_sub]
      rw [smul_comm c (↑u⁻¹ : R)]
    · simp only [Prod.smul_mk, RingHom.id_apply, map_smul]
      exact smul_comm (↑u⁻¹ : R) c (tr x)
  invFun p := p.1.1 + ι p.2
  left_inv e := by
    dsimp only
    rw [← map_smul, sub_add_cancel]
  right_inv := by
    rintro ⟨⟨k, hk⟩, h⟩
    have htr : tr (k + ι h) = (u : R) • h := by
      rw [map_add, LinearMap.mem_ker.mp hk, zero_add, hsec h]
    ext
    · dsimp only
      rw [htr, map_smul, smul_smul, Units.inv_mul, one_smul, add_sub_cancel_right]
    · dsimp only
      rw [htr, smul_smul, Units.inv_mul, one_smul]

/-- Definitional formula for `traceSplittingLinearEquiv`. -/
theorem traceSplittingLinearEquiv_def (tr : E →ₗ[R] H) (ι : H →ₗ[R] E) (u : Rˣ)
    (hsec : ∀ h : H, tr (ι h) = (u : R) • h) :
    ⇑(traceSplittingLinearEquiv tr ι u hsec) =
      fun e ↦ (⟨e - (↑u⁻¹ : R) • ι (tr e), sub_inv_smul_mem_ker tr ι u hsec e⟩,
        (↑u⁻¹ : R) • tr e) :=
  rfl

/-- Evaluation formula for `traceSplittingLinearEquiv`. -/
@[simp, grind =]
theorem traceSplittingLinearEquiv_apply (tr : E →ₗ[R] H) (ι : H →ₗ[R] E) (u : Rˣ)
    (hsec : ∀ h : H, tr (ι h) = (u : R) • h) (e : E) :
    traceSplittingLinearEquiv tr ι u hsec e =
      (⟨e - (↑u⁻¹ : R) • ι (tr e), sub_inv_smul_mem_ker tr ι u hsec e⟩, (↑u⁻¹ : R) • tr e) :=
  rfl

/-- Inverse evaluation formula for `traceSplittingLinearEquiv`. -/
@[simp, grind =]
theorem traceSplittingLinearEquiv_symm_apply (tr : E →ₗ[R] H) (ι : H →ₗ[R] E) (u : Rˣ)
    (hsec : ∀ h : H, tr (ι h) = (u : R) • h) (p : LinearMap.ker tr × H) :
    (traceSplittingLinearEquiv tr ι u hsec).symm p = p.1.1 + ι p.2 :=
  rfl

/-- Under a scaled section $\mathrm{tr}(\iota(h)) = u \cdot h$ with $u \in R^\times$, an element
$e \in E$ vanishes if and only if both its trace-free projection $e - u^{-1} \iota(\mathrm{tr}(e))$
and its trace $\mathrm{tr}(e)$ vanish. -/
theorem eq_zero_iff_traceFree_eq_zero_and_trace_eq_zero (tr : E →ₗ[R] H) (ι : H →ₗ[R] E) (u : Rˣ)
    (hsec : ∀ h : H, tr (ι h) = (u : R) • h) (e : E) :
    e = 0 ↔ e - (↑u⁻¹ : R) • ι (tr e) = 0 ∧ tr e = 0 := by
  rw [← (traceSplittingLinearEquiv tr ι u hsec).map_eq_zero_iff, Prod.ext_iff]
  simp only [traceSplittingLinearEquiv_apply, Prod.fst_zero, Prod.snd_zero, Subtype.ext_iff,
    Submodule.coe_zero]
  refine and_congr_right' ⟨fun h ↦ ?_, fun h ↦ by rw [h, smul_zero]⟩
  calc
    tr e = (u : R) • (↑u⁻¹ : R) • tr e := by rw [smul_smul, Units.mul_inv, one_smul]
    _ = 0 := by rw [h, smul_zero]

/-- Fixed-trace vanishing criterion: if $\mathrm{tr} : E \to_R H$ admits a scaled section with unit
factor $u \in R^\times$ and $\ker(\mathrm{tr})$ is a subsingleton, then $e = 0 \iff
\mathrm{tr}(e) = 0$. -/
theorem eq_zero_iff_trace_eq_zero_of_subsingleton_ker (tr : E →ₗ[R] H) (ι : H →ₗ[R] E) (u : Rˣ)
    (hsec : ∀ h : H, tr (ι h) = (u : R) • h) [Subsingleton (LinearMap.ker tr)] (e : E) :
    e = 0 ↔ tr e = 0 := by
  rw [eq_zero_iff_traceFree_eq_zero_and_trace_eq_zero tr ι u hsec e]
  have h0 : (⟨e - (↑u⁻¹ : R) • ι (tr e), sub_inv_smul_mem_ker tr ι u hsec e⟩ : LinearMap.ker tr) =
      0 := Subsingleton.elim _ _
  exact and_iff_right (congrArg Subtype.val h0)

/-- Fixed-trace unobstructed lifting: in an obstructed additive torsor `L` with obstruction
`ob : E`, if `tr : E →ₗ[R] H` admits a scaled section with unit factor `u : Rˣ`, `ker tr` is a
subsingleton, and `tr ob = 0`, then `L` is nonempty. -/
theorem nonempty_of_scaledSection_of_subsingleton_ker_of_trace_eq_zero
    {T₁ L : Type*} [AddGroup T₁] [AddAction T₁ L] {ob : E} [hL : IsObstructedAddTorsor T₁ L ob]
    (tr : E →ₗ[R] H) (ι : H →ₗ[R] E) (u : Rˣ) (hsec : ∀ h : H, tr (ι h) = (u : R) • h)
    [Subsingleton (LinearMap.ker tr)] (hob : tr ob = 0) :
    Nonempty L :=
  hL.nonempty_iff_ob_eq_zero.mpr
    ((eq_zero_iff_trace_eq_zero_of_subsingleton_ker tr ι u hsec ob).mpr hob)

end ScaledTraceSplitting

end TauCeti.Deformation

namespace AlgebraicGeometry.Scheme

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.Deformation

universe u

section RelativeMorphismLifts

/-- Structure of relative lifts $g : T \to X$ of a commutative square of schemes along a morphism
$i : T_0 \to T$ over $p : X \to S$, satisfying $i \gg g = g_0$ and $g \gg p = h$. -/
@[ext]
structure RelativeMorphismLift {X S T₀ T : Scheme.{u}} (i : T₀ ⟶ T) (p : X ⟶ S)
    (g₀ : T₀ ⟶ X) (h : T ⟶ S) : Type u where
  /-- The underlying scheme morphism $g : T \to X$. -/
  hom : T ⟶ X
  /-- Compatibility with the closed-subscheme map $i : T_0 \to T$: $i \gg g = g_0$. -/
  comp_left : i ≫ hom = g₀
  /-- Compatibility with the structure morphism $p : X \to S$: $g \gg p = h$. -/
  comp_right : hom ≫ p = h

attribute [simp, reassoc] RelativeMorphismLift.comp_left RelativeMorphismLift.comp_right

/-- Underlying morphism projection of `RelativeMorphismLift.mk`. -/
@[simp]
theorem RelativeMorphismLift.mk_hom {X S T₀ T : Scheme.{u}} {i : T₀ ⟶ T} {p : X ⟶ S}
    {g₀ : T₀ ⟶ X} {h : T ⟶ S} (g : T ⟶ X) (hl : i ≫ g = g₀) (hr : g ≫ p = h) :
    (RelativeMorphismLift.mk g hl hr).hom = g :=
  rfl

/-- Every relative morphism lift witnesses commutativity $i \gg h = g_0 \gg p$ of the outer square.
-/
theorem RelativeMorphismLift.comm_sq {X S T₀ T : Scheme.{u}} {i : T₀ ⟶ T} {p : X ⟶ S}
    {g₀ : T₀ ⟶ X} {h : T ⟶ S} (g : RelativeMorphismLift i p g₀ h) :
    i ≫ h = g₀ ≫ p := by
  rw [← g.comp_right, ← Category.assoc, g.comp_left]

/-- Unramified infinitesimal rigidity along any closed immersion with nilpotent ideal sheaf: if
`FormallyUnramified p` holds and `IsNilpotent i.ker`, then `RelativeMorphismLift i p g₀ h` has at
most one element. -/
theorem subsingleton_relativeMorphismLift_of_isNilpotent_ker {X S T₀ T : Scheme.{u}}
    (i : T₀ ⟶ T) [IsClosedImmersion i] (hi : IsNilpotent i.ker)
    (p : X ⟶ S) [FormallyUnramified p] (g₀ : T₀ ⟶ X) (h : T ⟶ S) :
    Subsingleton (RelativeMorphismLift i p g₀ h) :=
  ⟨fun g₁ g₂ ↦ RelativeMorphismLift.ext <|
    FormallyUnramified.hom_ext i hi p
      (g₁.comp_left.trans g₂.comp_left.symm)
      (g₁.comp_right.trans g₂.comp_right.symm)⟩

/-- Unramified infinitesimal rigidity along any first-order thickening
(`TauCeti.AlgebraicGeometry.IsFirstOrderThickening i`) without finiteness hypotheses on `i` or `p`.
-/
instance subsingleton_relativeMorphismLift_of_isFirstOrderThickening {X S T₀ T : Scheme.{u}}
    (i : T₀ ⟶ T) [IsFirstOrderThickening i]
    (p : X ⟶ S) [FormallyUnramified p] (g₀ : T₀ ⟶ X) (h : T ⟶ S) :
    Subsingleton (RelativeMorphismLift i p g₀ h) :=
  subsingleton_relativeMorphismLift_of_isNilpotent_ker i
    ⟨2, by rw [pow_two, IsFirstOrderThickening.ker_mul_self]; rfl⟩ p g₀ h

/-- Unramified infinitesimal rigidity along an arbitrary thickening
(`TauCeti.AlgebraicGeometry.IsThickening i`) when `p : X ⟶ S` is locally of finite type. -/
instance subsingleton_relativeMorphismLift_of_isThickening {X S T₀ T : Scheme.{u}}
    (i : T₀ ⟶ T) [IsThickening i]
    (p : X ⟶ S) [FormallyUnramified p] [LocallyOfFiniteType p] (g₀ : T₀ ⟶ X) (h : T ⟶ S) :
    Subsingleton (RelativeMorphismLift i p g₀ h) :=
  ⟨fun g₁ g₂ ↦ RelativeMorphismLift.ext <|
    ext_of_surjective_of_formallyUnramified p
      (g₁.comp_right.trans g₂.comp_right.symm) i
      (g₁.comp_left.trans g₂.comp_left.symm)⟩

/-- Unramified infinitesimal rigidity along a thickening `i : T₀ ⟶ T` that is locally of finite
presentation (`[IsThickening i] [LocallyOfFinitePresentation i]`), for an arbitrary
`FormallyUnramified p` without assuming `LocallyOfFiniteType p`. -/
theorem subsingleton_relativeMorphismLift_of_isThickening_of_locallyOfFinitePresentation
    {X S T₀ T : Scheme.{u}} (i : T₀ ⟶ T) [IsThickening i] [LocallyOfFinitePresentation i]
    (p : X ⟶ S) [FormallyUnramified p] (g₀ : T₀ ⟶ X) (h : T ⟶ S) :
    Subsingleton (RelativeMorphismLift i p g₀ h) := by
  refine ⟨fun g₁ g₂ ↦ RelativeMorphismLift.ext ?_⟩
  have hi : i ≫ g₁.hom = i ≫ g₂.hom := g₁.comp_left.trans g₂.comp_left.symm
  have hp : g₁.hom ≫ p = g₂.hom ≫ p := g₁.comp_right.trans g₂.comp_right.symm
  refine Scheme.hom_ext_of_forall _ _ fun x ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (p (g₁.hom x))) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU : V ≤ p ⁻¹ᵁ U⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (p ⁻¹ᵁ U).isOpen
  have hbase : g₁.hom.base = g₂.hom.base := by
    ext z
    obtain ⟨y, rfl⟩ := i.surjective z
    exact congr($hi y)
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV : W ≤ _⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open
    (And.intro hxV (by simpa [← hbase])) (g₁.hom ⁻¹ᵁ V ⊓ g₂.hom ⁻¹ᵁ V).isOpen
  refine ⟨W, hxW, ?_⟩
  have := p.formallyUnramified_appLE hU hV hVU
  algebraize [(p.appLE U V hVU).hom,
    ((g₁.hom ≫ p).appLE U W (by grw [hWV, inf_le_left, hVU]; rfl)).hom]
  let ψ₁ : Γ(X, V) →ₐ[Γ(S, U)] Γ(T, W) := ⟨(g₁.hom.appLE _ _ (hWV.trans inf_le_left)).hom,
    fun r ↦ by
      simp [RingHom.algebraMap_toAlgebra, ← CategoryTheory.comp_apply, -CommRingCat.hom_comp,
        Scheme.Hom.appLE_comp_appLE]⟩
  let ψ₂ : Γ(X, V) →ₐ[Γ(S, U)] Γ(T, W) := ⟨(g₂.hom.appLE _ _ (hWV.trans inf_le_right)).hom,
    fun r ↦ by
      simp [RingHom.algebraMap_toAlgebra, ← CategoryTheory.comp_apply, -CommRingCat.hom_comp,
        Scheme.Hom.appLE_comp_appLE, hp, -Scheme.Hom.comp_appLE]⟩
  have hψ : ψ₁ = ψ₂ := by
    have hfg : (i.ker.ideal ⟨W, hW⟩).FG :=
      (IsClosedImmersion.locallyOfFinitePresentation_iff.mp ‹_›) ⟨W, hW⟩
    have hle : i.ker.ideal ⟨W, hW⟩ ≤ _root_.nilradical Γ(T, W) :=
      (isThickening_iff_ker_le_nilradical i).mp ‹_› ⟨W, hW⟩
    have hnil : IsNilpotent (RingHom.ker (i.app W).hom) := by
      rw [← i.ker_apply ⟨W, hW⟩]
      exact hfg.isNilpotent_iff_le_nilradical.mpr hle
    refine Algebra.FormallyUnramified.ext' (i.app W).hom hnil ψ₁ ψ₂ ?_
    simp [ψ₁, ψ₂, ← CategoryTheory.comp_apply, -CommRingCat.hom_comp, hi,
      Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, -Scheme.Hom.comp_appLE]
  have happ : g₁.hom.appLE V W (hWV.trans inf_le_left) =
      g₂.hom.appLE V W (hWV.trans inf_le_right) :=
    CommRingCat.hom_ext (RingHom.ext fun a ↦ AlgHom.congr_fun hψ a)
  have h1 := hV.SpecMap_appLE_fromSpec g₁.hom hW (hWV.trans inf_le_left)
  have h2 := hV.SpecMap_appLE_fromSpec g₂.hom hW (hWV.trans inf_le_right)
  rw [happ] at h1
  calc
    Scheme.Opens.ι W ≫ g₁.hom = hW.isoSpec.hom ≫ hW.fromSpec ≫ g₁.hom := by
      rw [← Category.assoc, hW.isoSpec_hom_fromSpec]
    _ = hW.isoSpec.hom ≫ hW.fromSpec ≫ g₂.hom := by rw [← h1, h2]
    _ = Scheme.Opens.ι W ≫ g₂.hom := by rw [← Category.assoc, hW.isoSpec_hom_fromSpec]

/-- Global étale infinitesimal lifting along any thickening (`[IsThickening i] [Etale p]`): every
commutative square $i \gg h = g_0 \gg p$ admits a unique relative morphism lift $T \to X$. -/
@[instance_reducible]
noncomputable def uniqueRelativeMorphismLiftOfEtale {X S T₀ T : Scheme.{u}}
    (i : T₀ ⟶ T) [IsThickening i] (p : X ⟶ S) [Etale p]
    (g₀ : T₀ ⟶ X) (h : T ⟶ S) (hw : i ≫ h = g₀ ≫ p) :
    Unique (RelativeMorphismLift i p g₀ h) :=
  let sq : CommSq g₀ i p h := ⟨hw.symm⟩
  { default := ⟨sq.lift, sq.fac_left, sq.fac_right⟩
    uniq := fun g ↦ Subsingleton.elim g _ }

/-- Definitional formula for the underlying morphism of `uniqueRelativeMorphismLiftOfEtale`. -/
theorem uniqueRelativeMorphismLiftOfEtale_def {X S T₀ T : Scheme.{u}}
    (i : T₀ ⟶ T) [IsThickening i] (p : X ⟶ S) [Etale p]
    (g₀ : T₀ ⟶ X) (h : T ⟶ S) (hw : i ≫ h = g₀ ≫ p) :
    (uniqueRelativeMorphismLiftOfEtale i p g₀ h hw).default.hom =
      (CommSq.mk hw.symm : CommSq g₀ i p h).lift :=
  rfl

/-- Contravariant equivalence between $R$-algebra lifts $g : A \to_R B$ of $g_0 : A \to_R B_0$
along $q : B \to_R B_0$ and relative scheme morphism lifts $\mathrm{Spec}(B) \to \mathrm{Spec}(A)$
along $\mathrm{Spec}(q) : \mathrm{Spec}(B_0) \to \mathrm{Spec}(B)$ over $\mathrm{Spec}(R)$. -/
noncomputable def specRelativeMorphismLiftEquivAlgHom {R A B B₀ : Type u} [CommRing R] [CommRing A]
    [CommRing B] [CommRing B₀] [Algebra R A] [Algebra R B] [Algebra R B₀]
    (q : B →ₐ[R] B₀) (g₀ : A →ₐ[R] B₀) :
    { g : A →ₐ[R] B // q.comp g = g₀ } ≃
      RelativeMorphismLift
        (Spec.map (CommRingCat.ofHom (q : B →+* B₀)))
        (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom (g₀ : A →+* B₀)))
        (Spec.map (CommRingCat.ofHom (algebraMap R B))) where
  toFun g :=
    { hom := Spec.map (CommRingCat.ofHom (g.1 : A →+* B))
      comp_left := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        exact congrArg (fun ψ : A →+* B₀ ↦ Spec.map (CommRingCat.ofHom ψ))
          (RingHom.ext fun a ↦ AlgHom.congr_fun g.2 a)
      comp_right := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        exact congrArg (fun ψ : R →+* B ↦ Spec.map (CommRingCat.ofHom ψ))
          (RingHom.ext g.1.commutes) }
  invFun f :=
    ⟨{ (Spec.homEquiv f.hom).hom with
        commutes' r := by
          have hf : Spec.homEquiv (f.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))) =
              CommRingCat.ofHom (algebraMap R B) := by
            rw [f.comp_right]
            simp
          have hcomp : Spec.homEquiv (f.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))) =
              CommRingCat.ofHom (algebraMap R A) ≫ Spec.homEquiv f.hom := by
            apply Spec.homEquiv.symm.injective
            simp
          rw [hcomp] at hf
          exact congr(($hf).hom r) },
      by
        ext a
        have hf₀ : Spec.homEquiv (Spec.map (CommRingCat.ofHom (q : B →+* B₀)) ≫ f.hom) =
            CommRingCat.ofHom (g₀ : A →+* B₀) := by
          rw [f.comp_left]
          simp
        have hcomp : Spec.homEquiv (Spec.map (CommRingCat.ofHom (q : B →+* B₀)) ≫ f.hom) =
            Spec.homEquiv f.hom ≫ CommRingCat.ofHom (q : B →+* B₀) := by
          apply Spec.homEquiv.symm.injective
          simp
        rw [hcomp] at hf₀
        exact congr(($hf₀).hom a)⟩
  left_inv g := by
    ext a
    have h : Spec.homEquiv (Spec.map (CommRingCat.ofHom (g.1 : A →+* B))) =
        CommRingCat.ofHom (g.1 : A →+* B) := by simp
    exact congr(($h).hom a)
  right_inv f := by
    ext1
    change Spec.homEquiv.symm (Spec.homEquiv f.hom) = f.hom
    exact Spec.homEquiv.symm_apply_apply f.hom

/-- Definitional formula for `specRelativeMorphismLiftEquivAlgHom`. -/
theorem specRelativeMorphismLiftEquivAlgHom_def {R A B B₀ : Type u} [CommRing R] [CommRing A]
    [CommRing B] [CommRing B₀] [Algebra R A] [Algebra R B] [Algebra R B₀]
    (q : B →ₐ[R] B₀) (g₀ : A →ₐ[R] B₀) (g : { g : A →ₐ[R] B // q.comp g = g₀ }) :
    specRelativeMorphismLiftEquivAlgHom q g₀ g =
      { hom := Spec.map (CommRingCat.ofHom (g.1 : A →+* B))
        comp_left := (specRelativeMorphismLiftEquivAlgHom q g₀ g).comp_left
        comp_right := (specRelativeMorphismLiftEquivAlgHom q g₀ g).comp_right } :=
  rfl

/-- Underlying scheme morphism of `specRelativeMorphismLiftEquivAlgHom`. -/
@[simp, grind =]
theorem specRelativeMorphismLiftEquivAlgHom_hom {R A B B₀ : Type u} [CommRing R] [CommRing A]
    [CommRing B] [CommRing B₀] [Algebra R A] [Algebra R B] [Algebra R B₀]
    (q : B →ₐ[R] B₀) (g₀ : A →ₐ[R] B₀) (g : { g : A →ₐ[R] B // q.comp g = g₀ }) :
    (specRelativeMorphismLiftEquivAlgHom q g₀ g).hom =
      Spec.map (CommRingCat.ofHom (g.1 : A →+* B)) :=
  rfl

/-- Evaluation formula for `(specRelativeMorphismLiftEquivAlgHom q g₀).symm`. -/
@[simp, grind =]
theorem specRelativeMorphismLiftEquivAlgHom_symm_apply {R A B B₀ : Type u} [CommRing R]
    [CommRing A] [CommRing B] [CommRing B₀] [Algebra R A] [Algebra R B] [Algebra R B₀]
    (q : B →ₐ[R] B₀) (g₀ : A →ₐ[R] B₀)
    (f : RelativeMorphismLift
      (Spec.map (CommRingCat.ofHom (q : B →+* B₀)))
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (g₀ : A →+* B₀)))
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))) (a : A) :
    ((specRelativeMorphismLiftEquivAlgHom q g₀).symm f).1 a = (Spec.homEquiv f.hom).hom a :=
  rfl

/-- Formal smoothness lifting on affine first-order thickenings: if `Algebra.FormallySmooth R A`
holds and `Spec.map q` is a first-order thickening (`IsFirstOrderThickening`) arising from a
surjective $R$-algebra map $q : B \to_R B_0$, then the lift fiber is `Nonempty`. -/
theorem nonempty_specRelativeMorphismLift_of_isFirstOrderThickening {R A B B₀ : Type u}
    [CommRing R] [CommRing A] [CommRing B] [CommRing B₀]
    [Algebra R A] [Algebra R B] [Algebra R B₀] [Algebra.FormallySmooth R A]
    (q : B →ₐ[R] B₀) (hq : Function.Surjective q)
    [IsFirstOrderThickening (Spec.map (CommRingCat.ofHom (q : B →+* B₀)))]
    (g₀ : A →ₐ[R] B₀) :
    Nonempty (RelativeMorphismLift
      (Spec.map (CommRingCat.ofHom (q : B →+* B₀)))
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (g₀ : A →+* B₀)))
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))) := by
  have hsq : RingHom.ker q.toRingHom ^ 2 = ⊥ := by
    rw [pow_two]
    exact (IsFirstOrderThickening.SpecMap_iff (CommRingCat.ofHom (q : B →+* B₀)) hq).mp ‹_›
  exact ⟨specRelativeMorphismLiftEquivAlgHom q g₀
    ⟨Algebra.FormallySmooth.liftOfSurjective g₀ q hq ⟨2, hsq⟩,
      Algebra.FormallySmooth.comp_liftOfSurjective g₀ q hq ⟨2, hsq⟩⟩⟩

/-- Formal smoothness lifting on general affine thickenings (`IsThickening`) that are locally of
finite presentation (`LocallyOfFinitePresentation`). -/
theorem nonempty_specRelativeMorphismLift_of_isThickening {R A B B₀ : Type u}
    [CommRing R] [CommRing A] [CommRing B] [CommRing B₀]
    [Algebra R A] [Algebra R B] [Algebra R B₀] [Algebra.FormallySmooth R A]
    (q : B →ₐ[R] B₀) (hq : Function.Surjective q)
    [IsThickening (Spec.map (CommRingCat.ofHom (q : B →+* B₀)))]
    [LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (q : B →+* B₀)))]
    (g₀ : A →ₐ[R] B₀) :
    Nonempty (RelativeMorphismLift
      (Spec.map (CommRingCat.ofHom (q : B →+* B₀)))
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (g₀ : A →+* B₀)))
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))) := by
  have hle : RingHom.ker q.toRingHom ≤ _root_.nilradical B :=
    (IsThickening.SpecMap_iff (CommRingCat.ofHom (q : B →+* B₀)) hq).mp ‹_›
  have hfp : q.toRingHom.FinitePresentation :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mp ‹_›
  have hfg : (RingHom.ker q.toRingHom).FG := by
    algebraize [q.toRingHom]
    exact Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId B B₀) hq
  have hnil : IsNilpotent (RingHom.ker q.toRingHom) := hfg.isNilpotent_iff_le_nilradical.mpr hle
  exact ⟨specRelativeMorphismLiftEquivAlgHom q g₀
    ⟨Algebra.FormallySmooth.liftOfSurjective g₀ q hq hnil,
      Algebra.FormallySmooth.comp_liftOfSurjective g₀ q hq hnil⟩⟩

/-- Formal étaleness unique lifting on affine first-order thickenings: if
`Algebra.FormallyEtale R A` holds and `Spec.map q` is a first-order thickening arising from a
surjective $R$-algebra map $q : B \to_R B_0$, then the relative morphism lift fiber has a `Unique`
element. -/
@[instance_reducible]
noncomputable def uniqueSpecRelativeMorphismLiftOfFormallyEtale {R A B B₀ : Type u}
    [CommRing R] [CommRing A] [CommRing B] [CommRing B₀]
    [Algebra R A] [Algebra R B] [Algebra R B₀] [Algebra.FormallyEtale R A]
    (q : B →ₐ[R] B₀) (hq : Function.Surjective q)
    [IsFirstOrderThickening (Spec.map (CommRingCat.ofHom (q : B →+* B₀)))]
    (g₀ : A →ₐ[R] B₀) :
    Unique (RelativeMorphismLift
      (Spec.map (CommRingCat.ofHom (q : B →+* B₀)))
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (g₀ : A →+* B₀)))
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))) := by
  have hne := nonempty_specRelativeMorphismLift_of_isFirstOrderThickening q hq g₀
  have : FormallyUnramified (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
    (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).mpr
      (RingHom.formallyUnramified_algebraMap.mpr inferInstance)
  exact uniqueOfSubsingleton hne.some

/-- For any commutative ring $B$ and square-zero ideal $I \subseteq B$ ($I^2 = \bot$), the closed
immersion $\mathrm{Spec}(B / I) \hookrightarrow \mathrm{Spec}(B)$ is a first-order thickening
(`TauCeti.AlgebraicGeometry.IsFirstOrderThickening`). -/
theorem isFirstOrderThickening_specMap_quotientMk {B : Type u} [CommRing B] (I : Ideal B)
    (hI : I ^ 2 = ⊥) :
    IsFirstOrderThickening (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) := by
  rw [IsFirstOrderThickening.SpecMap_iff _ Ideal.Quotient.mk_surjective,
    CommRingCat.hom_ofHom, Ideal.mk_ker, ← pow_two]
  exact hI

/-- Given a tower of commutative algebras $R \to A \to B$ and a square-zero ideal $I \subseteq B$
($I^2 = \bot$), the module of $R$-derivations `Derivation R A I` corresponds bijectively to
`RelativeMorphismLift` of $\mathrm{Spec}(B / I) \to \mathrm{Spec}(A)$ along
$\mathrm{Spec}(B / I) \hookrightarrow \mathrm{Spec}(B)$ over $\mathrm{Spec}(R)$. -/
noncomputable def derivationEquivSpecRelativeMorphismLift {R A B : Type u} [CommRing R]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    (I : Ideal B) (hI : I ^ 2 = ⊥) :
    Derivation R A I ≃
      RelativeMorphismLift
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
        (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom (IsScalarTower.toAlgHom R A (B ⧸ I) : A →+* B ⧸ I)))
        (Spec.map (CommRingCat.ofHom (algebraMap R B))) :=
  (derivationToSquareZeroEquivLift (R := R) (A := A) (B := B) I hI).trans
    (specRelativeMorphismLiftEquivAlgHom (Ideal.Quotient.mkₐ R I)
      (IsScalarTower.toAlgHom R A (B ⧸ I)))

/-- Definitional formula for `derivationEquivSpecRelativeMorphismLift`. -/
theorem derivationEquivSpecRelativeMorphismLift_def {R A B : Type u} [CommRing R]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    (I : Ideal B) (hI : I ^ 2 = ⊥) :
    derivationEquivSpecRelativeMorphismLift (R := R) (A := A) I hI =
      (derivationToSquareZeroEquivLift (R := R) (A := A) (B := B) I hI).trans
        (specRelativeMorphismLiftEquivAlgHom (Ideal.Quotient.mkₐ R I)
          (IsScalarTower.toAlgHom R A (B ⧸ I))) :=
  rfl

/-- Underlying scheme morphism of `derivationEquivSpecRelativeMorphismLift`. -/
@[simp, grind =]
theorem derivationEquivSpecRelativeMorphismLift_hom {R A B : Type u} [CommRing R]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    (I : Ideal B) (hI : I ^ 2 = ⊥) (d : Derivation R A I) :
    (derivationEquivSpecRelativeMorphismLift I hI d).hom =
      Spec.map (CommRingCat.ofHom (liftOfDerivationToSquareZero I hI d : A →+* B)) :=
  rfl

/-- Evaluation formula for `(derivationEquivSpecRelativeMorphismLift I hI).symm`. -/
@[simp, grind =]
theorem derivationEquivSpecRelativeMorphismLift_symm_apply {R A B : Type u} [CommRing R]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    (I : Ideal B) (hI : I ^ 2 = ⊥)
    (f : RelativeMorphismLift
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (IsScalarTower.toAlgHom R A (B ⧸ I) : A →+* B ⧸ I)))
      (Spec.map (CommRingCat.ofHom (algebraMap R B))))
    (a : A) :
    ((derivationEquivSpecRelativeMorphismLift (R := R) (A := A) I hI).symm f a : B) =
      (Spec.homEquiv f.hom).hom a - algebraMap A B a :=
  rfl

/-- Non-rigidity witness on $\mathbb{A}^1_R = \mathrm{Spec}(R[X]) \to \mathrm{Spec}(R)$: over any
nontrivial commutative ring $R$, the fiber of square-zero lifts of the origin section into
$\mathrm{Spec}(R[\varepsilon])$ is `Nontrivial`. -/
theorem nontrivial_specRelativeMorphismLift_affineLine {R : Type u} [CommRing R] [Nontrivial R] :
    let g₀ : Polynomial R →ₐ[R] TrivSqZeroExt R R := Polynomial.aeval (0 : TrivSqZeroExt R R)
    Nontrivial (RelativeMorphismLift
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (TrivSqZeroExt.kerIdeal R R))))
      (Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))))
      (Spec.map (CommRingCat.ofHom (R := Polynomial R)
        (S := TrivSqZeroExt R R ⧸ TrivSqZeroExt.kerIdeal R R)
        (((Ideal.Quotient.mkₐ R (TrivSqZeroExt.kerIdeal R R)).comp g₀ :
          Polynomial R →+* TrivSqZeroExt R R ⧸ TrivSqZeroExt.kerIdeal R R))))
      (Spec.map (CommRingCat.ofHom (algebraMap R (TrivSqZeroExt R R))))) := by
  intro g₀
  have : IsScalarTower R (TrivSqZeroExt R R) (TrivSqZeroExt R R) :=
    ⟨fun c x y ↦ TrivSqZeroExt.ext (mul_assoc c x.fst y.fst) <| by
      simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul,
        op_smul_eq_smul, smul_eq_mul, mul_add, mul_assoc, mul_left_comm]⟩
  let : Algebra (Polynomial R) (TrivSqZeroExt R R) := g₀.toRingHom.toAlgebra
  have : IsScalarTower R (Polynomial R) (TrivSqZeroExt R R) :=
    IsScalarTower.of_algebraMap_eq' g₀.comp_algebraMap.symm
  have hcomp :
      IsScalarTower.toAlgHom R (Polynomial R)
          (TrivSqZeroExt R R ⧸ TrivSqZeroExt.kerIdeal R R) =
        (Ideal.Quotient.mkₐ R (TrivSqZeroExt.kerIdeal R R)).comp g₀ :=
    AlgHom.ext fun _ ↦ rfl
  let m₀ : TrivSqZeroExt.kerIdeal R R :=
    ⟨TrivSqZeroExt.inr (1 : R), (TrivSqZeroExt.mem_kerIdeal_iff_inr R R _).mpr rfl⟩
  have hm₀ : m₀ ≠ 0 := fun h0 ↦
    one_ne_zero (congrArg TrivSqZeroExt.snd (congrArg Subtype.val h0))
  let d : Derivation R (Polynomial R) (TrivSqZeroExt.kerIdeal R R) := Polynomial.mkDerivation R m₀
  have hd : (0 : Derivation R (Polynomial R) (TrivSqZeroExt.kerIdeal R R)) ≠ d := fun h0 ↦ by
    have hX : d Polynomial.X = 0 := Derivation.congr_fun h0.symm Polynomial.X
    rw [Polynomial.mkDerivation_X] at hX
    exact hm₀ hX
  have : Nontrivial (Derivation R (Polynomial R) (TrivSqZeroExt.kerIdeal R R)) := ⟨⟨0, d, hd⟩⟩
  rw [← hcomp]
  exact (derivationEquivSpecRelativeMorphismLift (TrivSqZeroExt.kerIdeal R R)
    (TrivSqZeroExt.kerIdeal_sq R R)).symm.nontrivial

/-- Negative non-lifting witness along the first-order thickening
$\mathrm{Spec}(\mathbb{Z}/2\mathbb{Z}) \hookrightarrow \mathrm{Spec}(\mathbb{Z}/4\mathbb{Z})$:
the identity morphism of $\mathrm{Spec}(\mathbb{Z}/2\mathbb{Z})$ over $\mathrm{Spec}(\mathbb{Z})$
admits no relative lift $\mathrm{Spec}(\mathbb{Z}/4\mathbb{Z}) \to
\mathrm{Spec}(\mathbb{Z}/2\mathbb{Z})$. -/
theorem isEmpty_specRelativeMorphismLift_zmodTwo_zmodFour :
    IsEmpty (RelativeMorphismLift
      (Spec.map (CommRingCat.ofHom (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2))))
      (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2))))
      (𝟙 (Spec (CommRingCat.of (ZMod 2))))
      (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 4))))) := by
  refine ⟨fun f ↦ ?_⟩
  let φ : ZMod 2 →+* ZMod 4 := (Spec.homEquiv f.hom).hom
  have h2 : (2 : ZMod 4) = 0 := by
    have h := map_ofNat φ 2
    have h0 : (2 : ZMod 2) = 0 := by decide
    rw [h0, map_zero] at h
    exact h.symm
  exact (by decide : (2 : ZMod 4) ≠ 0) h2

end RelativeMorphismLifts

end AlgebraicGeometry.Scheme
