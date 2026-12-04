module

public import PaperLib.AlgebraicGeometry.Picard.Cocycle

/-!
# Multiplicative Čech `2`-Cocycles, `Ȟ²(U, 𝒪_X^×)`, and Pullback Cancellation

For an arbitrary scheme `X` and an indexed family `U : ι → X.Opens` of open subsets of `X`, this
module develops multiplicative Čech `2`-cocycles and cover-level second Čech cohomology of the unit
sheaf `𝒪_X^×`, proves exactness of the multiplicative Čech complex at `1`-cochains together with the
`1`-cocycle torsor structure on trivializations, establishes contravariant scheme-morphism pullback
and fiber-product class cancellation, and provides open-subscheme scalar multiplication and
double-restriction transport helpers for `𝒪_X`-modules.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.appUnits`: pullback homomorphism `Γ(X, V)ˣ →* Γ(Y, f ⁻¹ᵁ V)ˣ` of
  regular units along a scheme morphism `f : Y ⟶ X`.
* `AlgebraicGeometry.unitTwoCocycleSubgroup`, `AlgebraicGeometry.UnitTwoCocycle`: commutative group
  `Ž²(U, 𝒪_X^×)` of multiplicative Čech `2`-cocycles on `U : ι → X.Opens`.
* `AlgebraicGeometry.unitOneCoboundaryHom`, `AlgebraicGeometry.IsUnitTwoCohomologous`,
  `AlgebraicGeometry.CoverUnitCechH2`: first multiplicative Čech coboundary `δ¹`, cohomology
  relation, and cover-level second Čech cohomology group `Ȟ²(U, 𝒪_X^×)`.
* `AlgebraicGeometry.UnitTwoCocycle.comapHom`, `AlgebraicGeometry.CoverUnitCechH2.comapHom`:
  contravariant scheme-morphism pullback on `Ž²` and `Ȟ²`, with fiber-product class cancellation
  `AlgebraicGeometry.CoverUnitCechH2.inv_comapHom_mul_comapHom_eq_one` and
  `AlgebraicGeometry.CoverUnitCechH2.inv_comapHom_comapHom_mul_eq_one`.
* `AlgebraicGeometry.Scheme.Opens.modulesSmul`, `AlgebraicGeometry.Scheme.Opens.modulesUnitsIso`,
  `AlgebraicGeometry.Scheme.Modules.restrictHomOfLEIso`,
  `AlgebraicGeometry.Scheme.Modules.restrictMapOver`: open-subscheme scalar multiplication and
  double-restriction transport on module sheaves.
* `AlgebraicGeometry.nontrivial_unitTwoCocycle_specInt`: nontriviality of `UnitTwoCocycle` on
  `Spec (.of ℤ)` for the `Bool`-indexed constant open cover.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite

universe u v

namespace AlgebraicGeometry

namespace Scheme.Hom

variable {X Y Z : Scheme.{u}}

/-- Pullback of invertible regular sections `Γ(X, V)ˣ →* Γ(Y, f ⁻¹ᵁ V)ˣ` along a scheme morphism
`f : Y ⟶ X`. -/
noncomputable def appUnits (f : Y ⟶ X) (V : X.Opens) : Γ(X, V)ˣ →* Γ(Y, f ⁻¹ᵁ V)ˣ :=
  Units.map (f.app V).hom.toMonoidHom

/-- Definitional unfolding of `appUnits` as `Units.map` applied to `f.app V`. -/
theorem appUnits_def (f : Y ⟶ X) (V : X.Opens) :
    f.appUnits V = Units.map (f.app V).hom.toMonoidHom := by rfl

/-- Underlying regular section of `f.appUnits V u` in `Γ(Y, f ⁻¹ᵁ V)`. -/
@[simp, grind =]
theorem appUnits_coe (f : Y ⟶ X) (V : X.Opens) (u : Γ(X, V)ˣ) :
    ((f.appUnits V u : Γ(Y, f ⁻¹ᵁ V)ˣ) : Γ(Y, f ⁻¹ᵁ V)) = f.app V u := by rfl

/-- Pullback of regular units along the identity scheme morphism is the identity. -/
@[grind =]
theorem appUnits_id (V : X.Opens) (u : Γ(X, V)ˣ) : appUnits (𝟙 X) V u = u :=
  Units.ext rfl

/-- Pullback of regular units is contravariantly functorial under morphism composition. -/
@[grind =]
theorem appUnits_comp (g : Z ⟶ Y) (f : Y ⟶ X) (V : X.Opens) (u : Γ(X, V)ˣ) :
    (g ≫ f).appUnits V u = g.appUnits (f ⁻¹ᵁ V) (f.appUnits V u) :=
  Units.ext rfl

/-- Pullback of regular units commutes with open restriction along `W ≤ V`. -/
theorem resUnits_appUnits (f : Y ⟶ X) {W V : X.Opens} (h : W ≤ V) (u : Γ(X, V)ˣ) :
    Scheme.resUnits (f.preimage_mono h) (f.appUnits V u) = f.appUnits W (Scheme.resUnits h u) := by
  ext
  rw [Scheme.resUnits_coe, appUnits_coe, appUnits_coe, Scheme.resUnits_coe]
  exact (ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) u).symm

end Scheme.Hom

/-! ### Multiplicative Čech `2`-cocycles, `Ȟ²(U, 𝒪_X^×)`, and exactness at `1`-cochains -/

section TwoCocycles

private theorem commGroup_coboundary_cocycle {G : Type*} [CommGroup G]
    (uij uik uil ujk ujl ukl : G) :
    (ujk * ukl * ujl⁻¹) * (uik * ukl * uil⁻¹)⁻¹ * (uij * ujl * uil⁻¹) *
      (uij * ujk * uik⁻¹)⁻¹ = 1 := by
  simp only [mul_inv, inv_inv]
  calc ujk * ukl * ujl⁻¹ * (uik⁻¹ * ukl⁻¹ * uil) * (uij * ujl * uil⁻¹) * (uij⁻¹ * ujk⁻¹ * uik)
      = (uij * uij⁻¹) * (uik⁻¹ * uik) * (uil * uil⁻¹) *
          (ujk * ujk⁻¹) * (ujl⁻¹ * ujl) * (ukl * ukl⁻¹) := by ac_rfl
    _ = 1 := by simp

private theorem commGroup_coboundary_comp {G : Type*} [CommGroup G] (vi vj vk : G) :
    (vi * vj⁻¹) * (vj * vk⁻¹) * (vi * vk⁻¹)⁻¹ = 1 := by
  simp only [mul_inv, inv_inv]
  calc vi * vj⁻¹ * (vj * vk⁻¹) * (vi⁻¹ * vk)
      = (vi * vi⁻¹) * (vj⁻¹ * vj) * (vk⁻¹ * vk) := by ac_rfl
    _ = 1 := by simp

variable {X : Scheme.{u}} {ι : Type v} (U : ι → X.Opens)

/-- Subgroup of multiplicative Čech `2`-cocycles of `𝒪_X^×` on `U : ι → X.Opens`, cut out on every
quadruple overlap `((U i ⊓ U j) ⊓ U k) ⊓ U l` by
`α_{jkl}|_{U_{ijkl}} * α_{ikl}⁻¹|_{U_{ijkl}} * α_{ijl}|_{U_{ijkl}} * α_{ijk}⁻¹|_{U_{ijkl}} = 1`. -/
noncomputable def unitTwoCocycleSubgroup :
    Subgroup (∀ i j k : ι, Γ(X, (U i ⊓ U j) ⊓ U k)ˣ) where
  carrier := {α | ∀ i j k l : ι,
    Scheme.resUnits (inf_le_inf_right (U l) (inf_le_inf_right (U k) inf_le_right)) (α j k l) *
      (Scheme.resUnits (inf_le_inf_right (U l) (inf_le_inf_right (U k) inf_le_left)) (α i k l))⁻¹ *
      Scheme.resUnits (inf_le_inf_right (U l) inf_le_left) (α i j l) *
      (Scheme.resUnits inf_le_left (α i j k))⁻¹ = 1}
  one_mem' _ _ _ _ := by simp
  mul_mem' {α β} hα hβ i j k l := by
    simp only [Pi.mul_apply, map_mul, mul_inv]
    calc _ = (Scheme.resUnits _ (α j k l) * (Scheme.resUnits _ (α i k l))⁻¹ *
          Scheme.resUnits _ (α i j l) * (Scheme.resUnits _ (α i j k))⁻¹) *
        (Scheme.resUnits _ (β j k l) * (Scheme.resUnits _ (β i k l))⁻¹ *
          Scheme.resUnits _ (β i j l) * (Scheme.resUnits _ (β i j k))⁻¹) := by ac_rfl
      _ = 1 := by rw [hα i j k l, hβ i j k l, mul_one]
  inv_mem' {α} hα i j k l := by
    simp only [Pi.inv_apply, map_inv]
    have hinv := congrArg Inv.inv (hα i j k l)
    rw [inv_one] at hinv
    rw [← hinv]
    simp only [mul_inv]

/-- Carrier set of `unitTwoCocycleSubgroup U`. -/
theorem unitTwoCocycleSubgroup_def :
    (unitTwoCocycleSubgroup U : Set (∀ i j k : ι, Γ(X, (U i ⊓ U j) ⊓ U k)ˣ)) =
      {α | ∀ i j k l : ι,
        Scheme.resUnits (inf_le_inf_right (U l) (inf_le_inf_right (U k) inf_le_right)) (α j k l) *
          (Scheme.resUnits (inf_le_inf_right (U l) (inf_le_inf_right (U k) inf_le_left))
            (α i k l))⁻¹ *
          Scheme.resUnits (inf_le_inf_right (U l) inf_le_left) (α i j l) *
          (Scheme.resUnits inf_le_left (α i j k))⁻¹ = 1} := by rfl

/-- Membership criterion for `unitTwoCocycleSubgroup U` via the quadruple-overlap cocycle
equation. -/
theorem mem_unitTwoCocycleSubgroup_iff {α : ∀ i j k : ι, Γ(X, (U i ⊓ U j) ⊓ U k)ˣ} :
    α ∈ unitTwoCocycleSubgroup U ↔ ∀ i j k l : ι,
      Scheme.resUnits (inf_le_inf_right (U l) (inf_le_inf_right (U k) inf_le_right)) (α j k l) *
        (Scheme.resUnits (inf_le_inf_right (U l) (inf_le_inf_right (U k) inf_le_left))
          (α i k l))⁻¹ *
        Scheme.resUnits (inf_le_inf_right (U l) inf_le_left) (α i j l) *
        (Scheme.resUnits inf_le_left (α i j k))⁻¹ = 1 := by rfl

/-- The commutative group `Ž²(U, 𝒪_X^×)` of multiplicative Čech `2`-cocycles on `U`. -/
noncomputable abbrev UnitTwoCocycle : Type (max u v) := unitTwoCocycleSubgroup U

/-- First multiplicative Čech coboundary `δ¹ : (∀ i j, Γ(X, U i ⊓ U j)ˣ) →* UnitTwoCocycle U`
sending `u` to `(i, j, k) ↦ u_{ij}|_{U_{ijk}} * u_{jk}|_{U_{ijk}} * (u_{ik}|_{U_{ijk}})⁻¹`. -/
noncomputable def unitOneCoboundaryHom :
    (∀ i j : ι, Γ(X, U i ⊓ U j)ˣ) →* UnitTwoCocycle U :=
  { toFun := fun u ↦ ⟨fun i j k ↦
        Scheme.resUnits inf_le_left (u i j) *
          Scheme.resUnits (inf_le_inf_right (U k) inf_le_right) (u j k) *
          (Scheme.resUnits (inf_le_inf_right (U k) inf_le_left) (u i k))⁻¹,
      fun i j k l ↦ by
        simp only [map_mul, map_inv, Scheme.resUnits_resUnits]
        exact commGroup_coboundary_cocycle _ _ _ _ _ _⟩
    map_one' := Subtype.ext <| funext fun _ ↦ funext₂ fun _ _ ↦ by simp
    map_mul' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ funext₂ fun _ _ ↦ by
      simp only [Subgroup.coe_mul, Pi.mul_apply, map_mul, mul_inv]; ac_rfl }

/-- Underlying `2`-cochain of `unitOneCoboundaryHom U u`. -/
theorem unitOneCoboundaryHom_def (u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ) :
    (unitOneCoboundaryHom U u).1 = fun i j k ↦
      Scheme.resUnits inf_le_left (u i j) *
        Scheme.resUnits (inf_le_inf_right (U k) inf_le_right) (u j k) *
        (Scheme.resUnits (inf_le_inf_right (U k) inf_le_left) (u i k))⁻¹ := by rfl

/-- Evaluation of `unitOneCoboundaryHom U u` on a triple overlap `(U i ⊓ U j) ⊓ U k`. -/
@[simp, grind =]
theorem unitOneCoboundaryHom_apply_coe (u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ) (i j k : ι) :
    (unitOneCoboundaryHom U u).1 i j k =
      Scheme.resUnits inf_le_left (u i j) *
        Scheme.resUnits (inf_le_inf_right (U k) inf_le_right) (u j k) *
        (Scheme.resUnits (inf_le_inf_right (U k) inf_le_left) (u i k))⁻¹ := by rfl

/-- Diagonal evaluation of `unitOneCoboundaryHom U u` at `(i, i, i)`. -/
@[grind =]
theorem unitOneCoboundaryHom_apply_self (u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ) (i : ι) :
    (unitOneCoboundaryHom U u).1 i i i =
      Scheme.resUnits (inf_le_left : (U i ⊓ U i) ⊓ U i ≤ U i ⊓ U i) (u i i) := by
  rw [unitOneCoboundaryHom_apply_coe, mul_inv_cancel_right]

/-- The composite `δ¹ ∘ δ⁰` of the zeroth and first multiplicative Čech coboundaries is trivial. -/
@[simp]
theorem unitOneCoboundaryHom_comp_unitCoboundaryHom (v : ∀ i : ι, Γ(X, U i)ˣ) :
    unitOneCoboundaryHom U (unitCoboundaryHom U v).1 = 1 := by
  refine Subtype.ext <| funext fun i ↦ funext₂ fun j k ↦ ?_
  simp only [Subgroup.coe_one, Pi.one_apply, unitOneCoboundaryHom_apply_coe,
    unitCoboundaryHom_apply_coe, map_mul, map_inv, Scheme.resUnits_resUnits]
  exact commGroup_coboundary_comp _ _ _

/-- Exactness of the multiplicative Čech complex at `1`-cochains: `ker(δ¹) = Ž¹(U, 𝒪_X^×)`. -/
theorem ker_unitOneCoboundaryHom :
    (unitOneCoboundaryHom U).ker = unitOneCocycleSubgroup U := by
  ext u
  simp only [MonoidHom.mem_ker, Subtype.ext_iff, funext_iff, unitOneCoboundaryHom_apply_coe,
    Subgroup.coe_one, Pi.one_apply, mem_unitOneCocycleSubgroup_iff, mul_inv_eq_one]
  exact forall₃_congr fun _ _ _ ↦ eq_comm

/-- A `1`-cochain has trivial first coboundary `δ¹(u) = 1` if and only if it is a `1`-cocycle. -/
@[simp]
theorem unitOneCoboundaryHom_eq_one_iff {u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ} :
    unitOneCoboundaryHom U u = 1 ↔ u ∈ unitOneCocycleSubgroup U := by
  rw [← MonoidHom.mem_ker, ker_unitOneCoboundaryHom]

/-- Any two `1`-cochains `u, u'` with the same coboundary `δ¹(u) = δ¹(u')` differ by a
multiplicative `1`-cocycle `u' * u⁻¹ ∈ Ž¹(U, 𝒪_X^×)`. -/
theorem div_mem_unitOneCocycleSubgroup_of_unitOneCoboundaryHom_eq
    {u u' : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ} :
    unitOneCoboundaryHom U u = unitOneCoboundaryHom U u' ↔
      u' * u⁻¹ ∈ unitOneCocycleSubgroup U := by
  rw [← unitOneCoboundaryHom_eq_one_iff, map_mul, map_inv, mul_inv_eq_one, eq_comm]

/-- Two multiplicative Čech `2`-cocycles `α, β` on `U` are cohomologous if `α * β⁻¹` lies in the
image of `unitOneCoboundaryHom U`. -/
def IsUnitTwoCohomologous (α β : UnitTwoCocycle U) : Prop :=
  α * β⁻¹ ∈ (unitOneCoboundaryHom U).range

/-- Definitional unfolding of `IsUnitTwoCohomologous U α β`. -/
theorem isUnitTwoCohomologous_def (α β : UnitTwoCocycle U) :
    IsUnitTwoCohomologous U α β = (α * β⁻¹ ∈ (unitOneCoboundaryHom U).range) := by rfl

/-- Two multiplicative `2`-cocycles `α, β` are cohomologous if and only if `α * β⁻¹` is the first
coboundary of a `1`-cochain. -/
theorem isUnitTwoCohomologous_iff {α β : UnitTwoCocycle U} :
    IsUnitTwoCohomologous U α β ↔ ∃ u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ,
      unitOneCoboundaryHom U u = α * β⁻¹ := by
  rw [isUnitTwoCohomologous_def, MonoidHom.mem_range]

/-- Two multiplicative `2`-cocycles `α, β` are cohomologous if and only if there exists a
`1`-cochain `u` with `α = β * δ¹(u)`. -/
theorem isUnitTwoCohomologous_iff_exists_mul {α β : UnitTwoCocycle U} :
    IsUnitTwoCohomologous U α β ↔ ∃ u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ,
      α = β * unitOneCoboundaryHom U u := by
  rw [isUnitTwoCohomologous_iff]
  refine exists_congr fun u ↦ ?_
  rw [eq_mul_inv_iff_mul_eq, mul_comm _ β, eq_comm]

/-- Cohomology of multiplicative `2`-cocycles is reflexive. -/
theorem IsUnitTwoCohomologous.refl (α : UnitTwoCocycle U) : IsUnitTwoCohomologous U α α :=
  ⟨1, by rw [map_one, mul_inv_cancel]⟩

/-- Cohomology of multiplicative `2`-cocycles is symmetric. -/
theorem IsUnitTwoCohomologous.symm {α β : UnitTwoCocycle U} (h : IsUnitTwoCohomologous U α β) :
    IsUnitTwoCohomologous U β α := by
  obtain ⟨u, hu⟩ := (isUnitTwoCohomologous_iff U).mp h
  refine (isUnitTwoCohomologous_iff U).mpr ⟨u⁻¹, ?_⟩
  rw [map_inv, hu, mul_inv_rev, inv_inv, mul_comm]

/-- Cohomology of multiplicative `2`-cocycles is transitive. -/
theorem IsUnitTwoCohomologous.trans {α β γ : UnitTwoCocycle U}
    (h₁ : IsUnitTwoCohomologous U α β) (h₂ : IsUnitTwoCohomologous U β γ) :
    IsUnitTwoCohomologous U α γ := by
  obtain ⟨u₁, rfl⟩ := (isUnitTwoCohomologous_iff_exists_mul U).mp h₁
  obtain ⟨u₂, rfl⟩ := (isUnitTwoCohomologous_iff_exists_mul U).mp h₂
  exact (isUnitTwoCohomologous_iff_exists_mul U).mpr ⟨u₂ * u₁, by rw [map_mul, mul_assoc]⟩

/-- The cover-level second multiplicative Čech cohomology group `Ȟ²(U, 𝒪_X^×)`. -/
noncomputable abbrev CoverUnitCechH2 : Type (max u v) :=
  UnitTwoCocycle U ⧸ (unitOneCoboundaryHom U).range

namespace UnitTwoCocycle

variable {U}

/-- Canonical group homomorphism `UnitTwoCocycle U →* UnitTwoCocycle U'` induced by pointwise
equality `∀ i, U i = U' i` of open families. -/
noncomputable def congrHom {U' : ι → X.Opens} (h : ∀ i : ι, U i = U' i) :
    UnitTwoCocycle U →* UnitTwoCocycle U' where
  toFun α := ⟨fun i j k ↦
      Scheme.resUnits (le_of_eq (by rw [h i, h j, h k])) (α.1 i j k),
    fun i j k l ↦ by
      have hα := congrArg
        (Scheme.resUnits (le_of_eq (by rw [h i, h j, h k, h l]) :
          ((U' i ⊓ U' j) ⊓ U' k) ⊓ U' l ≤ ((U i ⊓ U j) ⊓ U k) ⊓ U l))
        (α.2 i j k l)
      simpa only [map_one, map_mul, map_inv, Scheme.resUnits_resUnits] using hα⟩
  map_one' := Subtype.ext <| funext fun _ ↦ funext₂ fun _ _ ↦ map_one _
  map_mul' _ _ := Subtype.ext <| funext fun _ ↦ funext₂ fun _ _ ↦ map_mul _ _ _

/-- Underlying `2`-cochain of `congrHom h α`. -/
theorem congrHom_def {U' : ι → X.Opens} (h : ∀ i : ι, U i = U' i) (α : UnitTwoCocycle U) :
    (congrHom h α).1 = fun i j k ↦
      Scheme.resUnits (le_of_eq (by rw [h i, h j, h k])) (α.1 i j k) := by rfl

/-- Evaluation of `congrHom h α` on a triple overlap `(U' i ⊓ U' j) ⊓ U' k`. -/
@[simp, grind =]
theorem congrHom_apply_coe {U' : ι → X.Opens} (h : ∀ i : ι, U i = U' i) (α : UnitTwoCocycle U)
    (i j k : ι) :
    (congrHom h α).1 i j k =
      Scheme.resUnits (le_of_eq (by rw [h i, h j, h k])) (α.1 i j k) := by rfl

/-- Transporting a `2`-cocycle along reflexivity `fun _ ↦ rfl` is the identity. -/
@[simp]
theorem congrHom_refl (α : UnitTwoCocycle U) : congrHom (fun _ ↦ rfl) α = α :=
  Subtype.ext <| funext fun _ ↦ funext₂ fun _ _ ↦ by simp

/-- Transport of `2`-cocycles along equalities of open families composes transitively. -/
@[simp]
theorem congrHom_trans {U' U'' : ι → X.Opens} (h₁ : ∀ i : ι, U i = U' i)
    (h₂ : ∀ i : ι, U' i = U'' i) (α : UnitTwoCocycle U) :
    congrHom h₂ (congrHom h₁ α) = congrHom (fun i ↦ (h₁ i).trans (h₂ i)) α :=
  Subtype.ext <| funext fun _ ↦ funext₂ fun _ _ ↦ by simp

/-- Contravariant pullback homomorphism `Ž²(U, 𝒪_X^×) →* Ž²(f⁻¹U, 𝒪_Y^×)` along a scheme morphism
`f : Y ⟶ X`. -/
noncomputable def comapHom {Y : Scheme.{u}} (f : Y ⟶ X) :
    UnitTwoCocycle U →* UnitTwoCocycle (fun i ↦ f ⁻¹ᵁ U i) where
  toFun α := ⟨fun i j k ↦
      Scheme.resUnits (le_of_eq rfl : (f ⁻¹ᵁ U i ⊓ f ⁻¹ᵁ U j) ⊓ f ⁻¹ᵁ U k ≤
        f ⁻¹ᵁ ((U i ⊓ U j) ⊓ U k)) (f.appUnits ((U i ⊓ U j) ⊓ U k) (α.1 i j k)),
    fun i j k l ↦ by
      have h := congrArg (Scheme.resUnits (le_of_eq rfl :
        ((f ⁻¹ᵁ U i ⊓ f ⁻¹ᵁ U j) ⊓ f ⁻¹ᵁ U k) ⊓ f ⁻¹ᵁ U l ≤
          f ⁻¹ᵁ (((U i ⊓ U j) ⊓ U k) ⊓ U l)))
        (congrArg (f.appUnits (((U i ⊓ U j) ⊓ U k) ⊓ U l)) (α.2 i j k l))
      simpa only [map_one, map_mul, map_inv, ← f.resUnits_appUnits,
        Scheme.resUnits_resUnits] using h⟩
  map_one' := Subtype.ext <| funext fun _ ↦ funext₂ fun _ _ ↦ by simp
  map_mul' _ _ := Subtype.ext <| funext fun _ ↦ funext₂ fun _ _ ↦ by simp

/-- Underlying `2`-cochain of `comapHom f α`. -/
theorem comapHom_def {Y : Scheme.{u}} (f : Y ⟶ X) (α : UnitTwoCocycle U) :
    (comapHom f α).1 = fun i j k ↦
      Scheme.resUnits (le_of_eq rfl : (f ⁻¹ᵁ U i ⊓ f ⁻¹ᵁ U j) ⊓ f ⁻¹ᵁ U k ≤
        f ⁻¹ᵁ ((U i ⊓ U j) ⊓ U k)) (f.appUnits ((U i ⊓ U j) ⊓ U k) (α.1 i j k)) := by rfl

/-- Evaluation of `comapHom f α` on a pulled-back triple overlap. -/
@[simp, grind =]
theorem comapHom_apply_coe {Y : Scheme.{u}} (f : Y ⟶ X) (α : UnitTwoCocycle U) (i j k : ι) :
    (comapHom f α).1 i j k =
      Scheme.resUnits (le_of_eq rfl : (f ⁻¹ᵁ U i ⊓ f ⁻¹ᵁ U j) ⊓ f ⁻¹ᵁ U k ≤
        f ⁻¹ᵁ ((U i ⊓ U j) ⊓ U k)) (f.appUnits ((U i ⊓ U j) ⊓ U k) (α.1 i j k)) := by rfl

/-- Pullback of `2`-cocycles along the identity morphism is the identity. -/
theorem comapHom_id (α : UnitTwoCocycle U) : comapHom (𝟙 X) α = α := by
  refine Subtype.ext <| funext fun i ↦ funext₂ fun j k ↦ ?_
  ext
  rw [comapHom_apply_coe, Scheme.resUnits_coe, Scheme.Hom.appUnits_id]
  change X.presheaf.map (homOfLE (le_rfl : (U i ⊓ U j) ⊓ U k ≤ (U i ⊓ U j) ⊓ U k)).op
    (α.1 i j k) = α.1 i j k
  rw [show homOfLE (le_rfl : (U i ⊓ U j) ⊓ U k ≤ (U i ⊓ U j) ⊓ U k) = 𝟙 ((U i ⊓ U j) ⊓ U k) from
    Subsingleton.elim _ _, op_id, X.presheaf.map_id, CommRingCat.id_apply]

/-- Pullback of `2`-cocycles is contravariantly functorial under composition of scheme morphisms. -/
theorem comapHom_comp {Y Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X) (α : UnitTwoCocycle U) :
    comapHom g (comapHom f α) = comapHom (g ≫ f) α := by
  refine Subtype.ext <| funext fun i ↦ funext₂ fun j k ↦ ?_
  rw [comapHom_apply_coe, comapHom_apply_coe, comapHom_apply_coe, ← g.resUnits_appUnits,
    Scheme.resUnits_resUnits, Scheme.Hom.appUnits_comp]
  rfl

/-- Pullback of `2`-cocycles intertwines the first multiplicative Čech coboundary `δ¹`. -/
theorem comapHom_unitOneCoboundaryHom {Y : Scheme.{u}} (f : Y ⟶ X)
    (u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ) :
    comapHom f (unitOneCoboundaryHom U u) =
      unitOneCoboundaryHom (fun i ↦ f ⁻¹ᵁ U i)
        (fun i j ↦ Scheme.resUnits (le_of_eq rfl : f ⁻¹ᵁ U i ⊓ f ⁻¹ᵁ U j ≤ f ⁻¹ᵁ (U i ⊓ U j))
          (f.appUnits (U i ⊓ U j) (u i j))) :=
  Subtype.ext <| funext fun i ↦ funext₂ fun j k ↦ by
    simp only [comapHom_apply_coe, unitOneCoboundaryHom_apply_coe, map_mul, map_inv,
      ← f.resUnits_appUnits, Scheme.resUnits_resUnits]

end UnitTwoCocycle

namespace CoverUnitCechH2

variable {U}

/-- Two `2`-cocycles represent the same class in `CoverUnitCechH2 U` if and only if they are
cohomologous on `U`. -/
theorem mk_eq_mk_iff {α β : UnitTwoCocycle U} :
    (QuotientGroup.mk α : CoverUnitCechH2 U) = QuotientGroup.mk β ↔
      IsUnitTwoCohomologous U α β := by
  rw [QuotientGroup.eq, isUnitTwoCohomologous_def]
  have heq : (α⁻¹ * β)⁻¹ = α * β⁻¹ := by rw [mul_inv_rev, inv_inv, mul_comm]
  exact ⟨fun hm ↦ heq ▸ inv_mem hm, fun hm ↦ (inv_inv (α⁻¹ * β)).symm ▸ heq ▸ inv_mem hm⟩

/-- A `2`-cocycle `α` represents the trivial class `[α] = 1` in `Ȟ²(U, 𝒪_X^×)` if and only if
there exists a `1`-cochain `u` with `δ¹(u) = α`. -/
theorem mk_eq_one_iff {α : UnitTwoCocycle U} :
    (QuotientGroup.mk α : CoverUnitCechH2 U) = 1 ↔
      ∃ u : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ, unitOneCoboundaryHom U u = α := by
  rw [← QuotientGroup.mk_one, mk_eq_mk_iff, isUnitTwoCohomologous_iff, inv_one, mul_one]

/-- Contravariant pullback homomorphism `Ȟ²(U, 𝒪_X^×) →* Ȟ²(f⁻¹U, 𝒪_Y^×)` along `f : Y ⟶ X`. -/
noncomputable def comapHom {Y : Scheme.{u}} (f : Y ⟶ X) :
    CoverUnitCechH2 U →* CoverUnitCechH2 (fun i ↦ f ⁻¹ᵁ U i) :=
  QuotientGroup.map (unitOneCoboundaryHom U).range
    (unitOneCoboundaryHom (fun i ↦ f ⁻¹ᵁ U i)).range (UnitTwoCocycle.comapHom f) fun α hα ↦ by
      obtain ⟨u, rfl⟩ := MonoidHom.mem_range.mp hα
      exact Subgroup.mem_comap.mpr ⟨_, (UnitTwoCocycle.comapHom_unitOneCoboundaryHom f u).symm⟩

/-- Definitional unfolding of `CoverUnitCechH2.comapHom` as `QuotientGroup.map` of
`UnitTwoCocycle.comapHom`. -/
theorem comapHom_def {Y : Scheme.{u}} (f : Y ⟶ X) :
    comapHom (U := U) f =
      QuotientGroup.map (unitOneCoboundaryHom U).range
        (unitOneCoboundaryHom (fun i ↦ f ⁻¹ᵁ U i)).range (UnitTwoCocycle.comapHom f)
        (fun α hα ↦ by
          obtain ⟨u, rfl⟩ := MonoidHom.mem_range.mp hα
          exact Subgroup.mem_comap.mpr
            ⟨_, (UnitTwoCocycle.comapHom_unitOneCoboundaryHom f u).symm⟩) := by rfl

/-- Action of `CoverUnitCechH2.comapHom f` on a cohomology class `[α]`. -/
@[simp, grind =]
theorem comapHom_mk {Y : Scheme.{u}} (f : Y ⟶ X) (α : UnitTwoCocycle U) :
    comapHom f (QuotientGroup.mk α) = QuotientGroup.mk (UnitTwoCocycle.comapHom f α) := by rfl

/-- Pullback on `CoverUnitCechH2` along the identity morphism is the identity. -/
theorem comapHom_id (c : CoverUnitCechH2 U) : comapHom (𝟙 X) c = c := by
  induction c using QuotientGroup.induction_on with
  | H α => exact congrArg QuotientGroup.mk (UnitTwoCocycle.comapHom_id α)

/-- Pullback on `CoverUnitCechH2` is contravariantly functorial under scheme morphism
composition. -/
theorem comapHom_comp {Y Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X) (c : CoverUnitCechH2 U) :
    comapHom g (comapHom f c) = comapHom (g ≫ f) c := by
  induction c using QuotientGroup.induction_on with
  | H α => exact congrArg QuotientGroup.mk (UnitTwoCocycle.comapHom_comp g f α)

/-- Pulling back cohomologous `2`-cocycles along equal scheme morphisms `g₁ = g₂ : P ⟶ S` yields
inverse classes in `Ȟ²(g₁⁻¹V, 𝒪_P^×)`. -/
theorem inv_comapHom_mul_comapHom_eq_one_of_eq {S P : Scheme.{u}} {V : ι → S.Opens}
    {g₁ g₂ : P ⟶ S} (hg : g₁ = g₂) {β₁ β₂ : UnitTwoCocycle V}
    (hβ : (QuotientGroup.mk β₁ : CoverUnitCechH2 V) = QuotientGroup.mk β₂) :
    (QuotientGroup.mk ((UnitTwoCocycle.comapHom g₁ β₁)⁻¹ *
      UnitTwoCocycle.congrHom (fun i ↦ congrArg (· ⁻¹ᵁ V i) hg.symm)
        (UnitTwoCocycle.comapHom g₂ β₂)) :
        CoverUnitCechH2 (fun i ↦ g₁ ⁻¹ᵁ V i)) = 1 := by
  subst hg
  rw [UnitTwoCocycle.congrHom_refl, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    ← comapHom_mk, ← comapHom_mk, hβ, inv_mul_cancel]

/-- Fiber-product cancellation on `Ȟ²`: if `π₁ ≫ f₁ = π₂ ≫ f₂` is a commutative square over `S`
and `β₁, β₂ ∈ Ž²(V, 𝒪_S^×)` satisfy `[β₁] = [β₂]` in `Ȟ²(V, 𝒪_S^×)`, then
`[(π₁^* f₁^* β₁)⁻¹ * (π₂^* f₂^* β₂)] = 1` on `P`. -/
theorem inv_comapHom_mul_comapHom_eq_one {S X₁ X₂ P : Scheme.{u}} {V : ι → S.Opens}
    (f₁ : X₁ ⟶ S) (f₂ : X₂ ⟶ S) (π₁ : P ⟶ X₁) (π₂ : P ⟶ X₂) (hsq : π₁ ≫ f₁ = π₂ ≫ f₂)
    {β₁ β₂ : UnitTwoCocycle V}
    (hβ : (QuotientGroup.mk β₁ : CoverUnitCechH2 V) = QuotientGroup.mk β₂) :
    (QuotientGroup.mk ((UnitTwoCocycle.comapHom (π₁ ≫ f₁) β₁)⁻¹ *
      UnitTwoCocycle.congrHom (fun i ↦ congrArg (· ⁻¹ᵁ V i) hsq.symm)
        (UnitTwoCocycle.comapHom (π₂ ≫ f₂) β₂)) :
        CoverUnitCechH2 (fun i ↦ (π₁ ≫ f₁) ⁻¹ᵁ V i)) = 1 :=
  inv_comapHom_mul_comapHom_eq_one_of_eq hsq hβ

/-- Iterated-pullback form of fiber-product cancellation on `Ȟ²`. -/
theorem inv_comapHom_comapHom_mul_eq_one {S X₁ X₂ P : Scheme.{u}} {V : ι → S.Opens}
    (f₁ : X₁ ⟶ S) (f₂ : X₂ ⟶ S) (π₁ : P ⟶ X₁) (π₂ : P ⟶ X₂) (hsq : π₁ ≫ f₁ = π₂ ≫ f₂)
    {β₁ β₂ : UnitTwoCocycle V}
    (hβ : (QuotientGroup.mk β₁ : CoverUnitCechH2 V) = QuotientGroup.mk β₂) :
    (QuotientGroup.mk ((UnitTwoCocycle.comapHom π₁ (UnitTwoCocycle.comapHom f₁ β₁))⁻¹ *
      UnitTwoCocycle.congrHom (fun i ↦ (Scheme.Hom.comp_preimage π₂ f₂ (V i)).symm.trans
        ((congrArg (· ⁻¹ᵁ V i) hsq.symm).trans (Scheme.Hom.comp_preimage π₁ f₁ (V i))))
        (UnitTwoCocycle.comapHom π₂ (UnitTwoCocycle.comapHom f₂ β₂))) :
        CoverUnitCechH2 (fun i ↦ π₁ ⁻¹ᵁ (f₁ ⁻¹ᵁ V i))) = 1 := by
  rw [UnitTwoCocycle.comapHom_comp π₁ f₁ β₁, UnitTwoCocycle.comapHom_comp π₂ f₂ β₂]
  exact inv_comapHom_mul_comapHom_eq_one f₁ f₂ π₁ π₂ hsq hβ

end CoverUnitCechH2

end TwoCocycles

/-! ### Open-subscheme scalar multiplication and double-restriction transport -/

namespace Scheme.Opens

variable {X : Scheme.{u}}

/-- Multiplication by a local regular section `r ∈ Γ(X, V)` on an `𝒪_V`-module `M`. -/
noncomputable def modulesSmul (V : X.Opens) (r : Γ(X, V)) (M : V.toScheme.Modules) : M ⟶ M :=
  M.globalSectionsSmul (V.topIso.inv r)

/-- Definitional unfolding of `modulesSmul` via `globalSectionsSmul` and `topIso.inv`. -/
theorem modulesSmul_def (V : X.Opens) (r : Γ(X, V)) (M : V.toScheme.Modules) :
    V.modulesSmul r M = M.globalSectionsSmul (V.topIso.inv r) := by rfl

/-- Scalar multiplication by `0 ∈ Γ(X, V)` is the zero endomorphism. -/
@[simp]
theorem modulesSmul_zero (V : X.Opens) (M : V.toScheme.Modules) : V.modulesSmul 0 M = 0 := by
  simp [modulesSmul]

/-- Scalar multiplication on an `𝒪_V`-module is additive in the section `r ∈ Γ(X, V)`. -/
@[simp]
theorem modulesSmul_add (V : X.Opens) (r s : Γ(X, V)) (M : V.toScheme.Modules) :
    V.modulesSmul (r + s) M = V.modulesSmul r M + V.modulesSmul s M := by
  simp [modulesSmul]

/-- Scalar multiplication by `1 ∈ Γ(X, V)` is the identity endomorphism. -/
@[simp]
theorem modulesSmul_one (V : X.Opens) (M : V.toScheme.Modules) : V.modulesSmul 1 M = 𝟙 M := by
  simp [modulesSmul]

/-- Scalar multiplication by `r * s` is the composition `s • _ ≫ r • _`. -/
@[simp]
theorem modulesSmul_mul (V : X.Opens) (r s : Γ(X, V)) (M : V.toScheme.Modules) :
    V.modulesSmul (r * s) M = V.modulesSmul s M ≫ V.modulesSmul r M := by
  simp [modulesSmul]

/-- Scalar multiplication by `r ∈ Γ(X, V)` commutes with every `𝒪_V`-module morphism. -/
@[reassoc]
theorem modulesSmul_naturality (V : X.Opens) (r : Γ(X, V)) {M N : V.toScheme.Modules}
    (φ : M ⟶ N) :
    V.modulesSmul r M ≫ φ = φ ≫ V.modulesSmul r N :=
  Scheme.Modules.globalSectionsSmul_naturality φ (V.topIso.inv r)

/-- Multiplication by a regular unit `u ∈ Γ(X, V)ˣ` is an isomorphism on any `𝒪_V`-module. -/
instance isIso_modulesSmul_units (V : X.Opens) (u : Γ(X, V)ˣ) (M : V.toScheme.Modules) :
    IsIso (V.modulesSmul u M) :=
  Scheme.Modules.isIso_globalSectionsSmul_units M (Units.map V.topIso.inv.hom.toMonoidHom u)

/-- Isomorphism `M ≅ M` of `𝒪_V`-modules given by scalar multiplication by `u ∈ Γ(X, V)ˣ`. -/
noncomputable def modulesUnitsIso (V : X.Opens) (u : Γ(X, V)ˣ) (M : V.toScheme.Modules) :
    M ≅ M where
  hom := V.modulesSmul u M
  inv := V.modulesSmul (↑u⁻¹ : Γ(X, V)) M
  hom_inv_id := by rw [← modulesSmul_mul, Units.inv_mul, modulesSmul_one]
  inv_hom_id := by rw [← modulesSmul_mul, Units.mul_inv, modulesSmul_one]

/-- Definitional characterization of the forward and inverse morphisms of `modulesUnitsIso`. -/
theorem modulesUnitsIso_def (V : X.Opens) (u : Γ(X, V)ˣ) (M : V.toScheme.Modules) :
    (V.modulesUnitsIso u M).hom = V.modulesSmul u M ∧
      (V.modulesUnitsIso u M).inv = V.modulesSmul (↑u⁻¹ : Γ(X, V)) M :=
  ⟨rfl, rfl⟩

/-- The forward morphism of `V.modulesUnitsIso u M` is scalar multiplication by `u`. -/
@[simp]
theorem modulesUnitsIso_hom (V : X.Opens) (u : Γ(X, V)ˣ) (M : V.toScheme.Modules) :
    (V.modulesUnitsIso u M).hom = V.modulesSmul u M := by rfl

/-- The inverse morphism of `V.modulesUnitsIso u M` is scalar multiplication by `u⁻¹`. -/
@[simp]
theorem modulesUnitsIso_inv (V : X.Opens) (u : Γ(X, V)ˣ) (M : V.toScheme.Modules) :
    (V.modulesUnitsIso u M).inv = V.modulesSmul (↑u⁻¹ : Γ(X, V)) M := by rfl

/-- Open restriction of `V.modulesSmul r M` along `W ≤ V` is scalar multiplication by the
restricted section `r|_W`. -/
@[simp]
theorem restrictFunctor_map_modulesSmul {W V : X.Opens} (h : W ≤ V) (r : Γ(X, V))
    (M : V.toScheme.Modules) :
    (Scheme.Modules.restrictFunctor (X.homOfLE h)).map (V.modulesSmul r M) =
      W.modulesSmul (X.presheaf.map (homOfLE h).op r) (M.restrict (X.homOfLE h)) := by
  let f : W.toScheme ⟶ V.toScheme := X.homOfLE h
  let e := (Scheme.Modules.restrictFunctorIsoPullback f).app M
  have htop : f.appTop (V.topIso.inv r) = W.topIso.inv (X.presheaf.map (homOfLE h).op r) := by
    have hmap : W.topIso.hom (f.appTop (V.topIso.inv r)) = X.presheaf.map (homOfLE h).op r := by
      have h₁ : V.topIso.inv r = X.presheaf.map (eqToHom V.ι_image_top).op r :=
        ConcreteCategory.congr_hom V.topIso_inv r
      have h₂ : f.appTop (V.topIso.inv r) =
          X.presheaf.map (homOfLE (X.ι_image_homOfLE_le_ι_image h ⊤)).op (V.topIso.inv r) :=
        ConcreteCategory.congr_hom (Scheme.homOfLE_appTop h) (V.topIso.inv r)
      have h₃ : W.topIso.hom (f.appTop (V.topIso.inv r)) =
          X.presheaf.map (eqToHom W.ι_image_top.symm).op (f.appTop (V.topIso.inv r)) :=
        ConcreteCategory.congr_hom W.topIso_hom (f.appTop (V.topIso.inv r))
      erw [h₃, h₂, h₁, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
      congr 2
    have := congrArg W.topIso.inv hmap
    simpa only [Iso.hom_inv_id_apply] using this
  have hnat : (Scheme.Modules.restrictFunctor f).map (V.modulesSmul r M) ≫ e.hom =
      e.hom ≫ (Scheme.Modules.pullback f).map (V.modulesSmul r M) :=
    (Scheme.Modules.restrictFunctorIsoPullback f).hom.naturality (V.modulesSmul r M)
  rw [show (Scheme.Modules.pullback f).map (V.modulesSmul r M) =
      ((Scheme.Modules.pullback f).obj M).globalSectionsSmul (f.appTop (V.topIso.inv r)) from
    Scheme.Modules.pullback_map_globalSectionsSmul f M (V.topIso.inv r), htop] at hnat
  have hcomm := Scheme.Modules.globalSectionsSmul_naturality e.inv
    (W.topIso.inv (X.presheaf.map (homOfLE h).op r))
  calc (Scheme.Modules.restrictFunctor f).map (V.modulesSmul r M)
      = ((Scheme.Modules.restrictFunctor f).map (V.modulesSmul r M) ≫ e.hom) ≫ e.inv := by
        simp [e]
    _ = e.hom ≫ ((Scheme.Modules.pullback f).obj M).globalSectionsSmul
          (W.topIso.inv (X.presheaf.map (homOfLE h).op r)) ≫ e.inv := by
        rw [hnat, Category.assoc]
    _ = W.modulesSmul (X.presheaf.map (homOfLE h).op r) (M.restrict f) := by
        rw [hcomm, ← Category.assoc, e.hom_inv_id, Category.id_comp]; rfl

end Scheme.Opens

namespace Scheme.Modules

variable {X : Scheme.{u}}

/-- Canonical isomorphism identifying iterated open-subscheme restrictions along `A ≤ B ≤ C` with
restriction along `A ≤ C`. -/
noncomputable def restrictHomOfLEIso {A B C : X.Opens} (hAB : A ≤ B) (hBC : B ≤ C)
    (M : C.toScheme.Modules) :
    (M.restrict (X.homOfLE hBC)).restrict (X.homOfLE hAB) ≅
      M.restrict (X.homOfLE (hAB.trans hBC)) :=
  ((restrictFunctorComp (X.homOfLE hAB) (X.homOfLE hBC)).symm ≪≫
    restrictFunctorCongr (Scheme.homOfLE_homOfLE X hAB hBC)).app M

/-- Definitional unfolding of `restrictHomOfLEIso hAB hBC M`. -/
theorem restrictHomOfLEIso_def {A B C : X.Opens} (hAB : A ≤ B) (hBC : B ≤ C)
    (M : C.toScheme.Modules) :
    restrictHomOfLEIso hAB hBC M =
      ((restrictFunctorComp (X.homOfLE hAB) (X.homOfLE hBC)).symm ≪≫
        restrictFunctorCongr (Scheme.homOfLE_homOfLE X hAB hBC)).app M := by rfl

/-- Naturality of `(restrictHomOfLEIso hAB hBC _).hom` with respect to `𝒪_C`-module morphisms. -/
@[reassoc]
theorem restrictHomOfLEIso_hom_naturality {A B C : X.Opens} (hAB : A ≤ B) (hBC : B ≤ C)
    {M N : C.toScheme.Modules} (φ : M ⟶ N) :
    (restrictFunctor (X.homOfLE hAB)).map ((restrictFunctor (X.homOfLE hBC)).map φ) ≫
      (restrictHomOfLEIso hAB hBC N).hom =
    (restrictHomOfLEIso hAB hBC M).hom ≫
      (restrictFunctor (X.homOfLE (hAB.trans hBC))).map φ :=
  ((restrictFunctorComp (X.homOfLE hAB) (X.homOfLE hBC)).symm ≪≫
    restrictFunctorCongr (Scheme.homOfLE_homOfLE X hAB hBC)).hom.naturality φ

/-- Naturality of `(restrictHomOfLEIso hAB hBC _).inv` with respect to `𝒪_C`-module morphisms. -/
@[reassoc]
theorem restrictHomOfLEIso_inv_naturality {A B C : X.Opens} (hAB : A ≤ B) (hBC : B ≤ C)
    {M N : C.toScheme.Modules} (φ : M ⟶ N) :
    (restrictFunctor (X.homOfLE (hAB.trans hBC))).map φ ≫ (restrictHomOfLEIso hAB hBC N).inv =
    (restrictHomOfLEIso hAB hBC M).inv ≫
      (restrictFunctor (X.homOfLE hAB)).map ((restrictFunctor (X.homOfLE hBC)).map φ) :=
  ((restrictFunctorComp (X.homOfLE hAB) (X.homOfLE hBC)).symm ≪≫
    restrictFunctorCongr (Scheme.homOfLE_homOfLE X hAB hBC)).inv.naturality φ

/-- Restriction of a binary-overlap morphism `M₂|_{B₁ ⊓ B₂} ⟶ M₁|_{B₁ ⊓ B₂}` to a smaller open
`A ≤ B₁ ⊓ B₂`, transported across `restrictHomOfLEIso`. -/
noncomputable def restrictMapOver {A B₁ B₂ : X.Opens} (h : A ≤ B₁ ⊓ B₂)
    {M₁ : B₁.toScheme.Modules} {M₂ : B₂.toScheme.Modules}
    (g : M₂.restrict (X.homOfLE (inf_le_right : B₁ ⊓ B₂ ≤ B₂)) ⟶
      M₁.restrict (X.homOfLE (inf_le_left : B₁ ⊓ B₂ ≤ B₁))) :
    M₂.restrict (X.homOfLE (h.trans inf_le_right)) ⟶
      M₁.restrict (X.homOfLE (h.trans inf_le_left)) :=
  (restrictHomOfLEIso h inf_le_right M₂).inv ≫
    (restrictFunctor (X.homOfLE h)).map g ≫
    (restrictHomOfLEIso h inf_le_left M₁).hom

/-- Definitional unfolding of `restrictMapOver h g`. -/
theorem restrictMapOver_def {A B₁ B₂ : X.Opens} (h : A ≤ B₁ ⊓ B₂)
    {M₁ : B₁.toScheme.Modules} {M₂ : B₂.toScheme.Modules}
    (g : M₂.restrict (X.homOfLE (inf_le_right : B₁ ⊓ B₂ ≤ B₂)) ⟶
      M₁.restrict (X.homOfLE (inf_le_left : B₁ ⊓ B₂ ≤ B₁))) :
    restrictMapOver h g =
      (restrictHomOfLEIso h inf_le_right M₂).inv ≫
        (restrictFunctor (X.homOfLE h)).map g ≫
        (restrictHomOfLEIso h inf_le_left M₁).hom := by rfl

/-- `restrictMapOver h` pulls scalar multiplication by `r ∈ Γ(X, B₁ ⊓ B₂)` out as multiplication
by `r|_A`. -/
@[simp]
theorem restrictMapOver_modulesSmul {A B₁ B₂ : X.Opens} (h : A ≤ B₁ ⊓ B₂)
    {M₁ : B₁.toScheme.Modules} {M₂ : B₂.toScheme.Modules} (r : Γ(X, B₁ ⊓ B₂))
    (g : M₂.restrict (X.homOfLE inf_le_right) ⟶ M₁.restrict (X.homOfLE inf_le_left)) :
    restrictMapOver h ((B₁ ⊓ B₂).modulesSmul r _ ≫ g) =
      A.modulesSmul (X.presheaf.map (homOfLE h).op r) _ ≫ restrictMapOver h g := by
  simp only [restrictMapOver, Functor.map_comp, Scheme.Opens.restrictFunctor_map_modulesSmul]
  rw [← Category.assoc, ← Category.assoc, ← Scheme.Opens.modulesSmul_naturality,
    Category.assoc, Category.assoc]

/-- Naturality of `restrictMapOver` on the left with respect to `𝒪_{B₂}`-module morphisms. -/
@[reassoc]
theorem map_comp_restrictMapOver {A B₁ B₂ : X.Opens} (h : A ≤ B₁ ⊓ B₂)
    {N₂ M₂ : B₂.toScheme.Modules} {M₁ : B₁.toScheme.Modules} (φ₂ : N₂ ⟶ M₂)
    (g : M₂.restrict (X.homOfLE inf_le_right) ⟶ M₁.restrict (X.homOfLE inf_le_left)) :
    (restrictFunctor (X.homOfLE (h.trans inf_le_right))).map φ₂ ≫ restrictMapOver h g =
      restrictMapOver h ((restrictFunctor (X.homOfLE inf_le_right)).map φ₂ ≫ g) := by
  simp only [restrictMapOver, Functor.map_comp, Category.assoc]
  rw [restrictHomOfLEIso_inv_naturality_assoc]

/-- Naturality of `restrictMapOver` on the right with respect to `𝒪_{B₁}`-module morphisms. -/
@[reassoc]
theorem restrictMapOver_comp_map {A B₁ B₂ : X.Opens} (h : A ≤ B₁ ⊓ B₂)
    {M₁ N₁ : B₁.toScheme.Modules} {M₂ : B₂.toScheme.Modules}
    (g : M₂.restrict (X.homOfLE inf_le_right) ⟶ M₁.restrict (X.homOfLE inf_le_left))
    (φ₁ : M₁ ⟶ N₁) :
    restrictMapOver h g ≫ (restrictFunctor (X.homOfLE (h.trans inf_le_left))).map φ₁ =
      restrictMapOver h (g ≫ (restrictFunctor (X.homOfLE inf_le_left)).map φ₁) := by
  simp only [restrictMapOver, Functor.map_comp, Category.assoc]
  rw [← restrictHomOfLEIso_hom_naturality]

/-- Canonical isomorphism `(M|_{W})|_{V} ≅ M|_{V}` for `V ≤ W` on `X : Scheme.{u}`. -/
noncomputable def canRestrictIso {V W : X.Opens} (h : V ≤ W) (M : X.Modules) :
    (M.restrict W.ι).restrict (X.homOfLE h) ≅ M.restrict V.ι :=
  ((restrictFunctorComp (X.homOfLE h) W.ι).symm ≪≫
    restrictFunctorCongr (X.homOfLE_ι h)).app M

/-- Definitional unfolding of `canRestrictIso h M`. -/
theorem canRestrictIso_def {V W : X.Opens} (h : V ≤ W) (M : X.Modules) :
    canRestrictIso h M =
      ((restrictFunctorComp (X.homOfLE h) W.ι).symm ≪≫
        restrictFunctorCongr (X.homOfLE_ι h)).app M := by rfl

/-- Naturality of `(canRestrictIso h _).hom` with respect to global `𝒪_X`-module morphisms. -/
@[reassoc]
theorem canRestrictIso_hom_naturality {V W : X.Opens} (h : V ≤ W) {M N : X.Modules} (φ : M ⟶ N) :
    (restrictFunctor (X.homOfLE h)).map ((restrictFunctor W.ι).map φ) ≫
      (canRestrictIso h N).hom =
    (canRestrictIso h M).hom ≫ (restrictFunctor V.ι).map φ :=
  ((restrictFunctorComp (X.homOfLE h) W.ι).symm ≪≫
    restrictFunctorCongr (X.homOfLE_ι h)).hom.naturality φ

/-- Naturality of `(canRestrictIso h _).inv` with respect to global `𝒪_X`-module morphisms. -/
@[reassoc]
theorem canRestrictIso_inv_naturality {V W : X.Opens} (h : V ≤ W) {M N : X.Modules} (φ : M ⟶ N) :
    (restrictFunctor V.ι).map φ ≫ (canRestrictIso h N).inv =
    (canRestrictIso h M).inv ≫
      (restrictFunctor (X.homOfLE h)).map ((restrictFunctor W.ι).map φ) :=
  ((restrictFunctorComp (X.homOfLE h) W.ι).symm ≪≫
    restrictFunctorCongr (X.homOfLE_ι h)).inv.naturality φ

/-- Triple-overlap cocycle identity for `canRestrictIso` under `restrictMapOver`. -/
theorem restrictMapOver_canRestrictIso_comp {W₁ W₂ W₃ : X.Opens} (M : X.Modules) :
    restrictMapOver (inf_le_inf_right W₃ inf_le_right : (W₁ ⊓ W₂) ⊓ W₃ ≤ W₂ ⊓ W₃)
        (canRestrictIso inf_le_right M ≪≫ (canRestrictIso inf_le_left M).symm).hom ≫
      restrictMapOver (inf_le_left : (W₁ ⊓ W₂) ⊓ W₃ ≤ W₁ ⊓ W₂)
        (canRestrictIso inf_le_right M ≪≫ (canRestrictIso inf_le_left M).symm).hom =
    restrictMapOver (inf_le_inf_right W₃ inf_le_left : (W₁ ⊓ W₂) ⊓ W₃ ≤ W₁ ⊓ W₃)
      (canRestrictIso inf_le_right M ≪≫ (canRestrictIso inf_le_left M).symm).hom := by
  have hhom {Y₁ Y₂ Y₃ : Scheme.{u}} (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃) (h : Y₁ ⟶ Y₃)
      [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion h] (hfg : f ≫ g = h)
      (N : Y₃.Modules) (O : Y₁.Opens) :
      (((restrictFunctorComp f g).symm ≪≫ restrictFunctorCongr hfg).app N).hom.app O =
        ((N.restrict g).restrictAppIso f O).hom ≫ (N.restrictAppIso g (f ''ᵁ O)).hom ≫
          N.presheaf.map (eqToHom (by simp [← hfg, ← Scheme.Hom.comp_image])).op ≫
          (N.restrictAppIso h O).inv := by
    simp only [Iso.app_hom, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Hom.comp_app,
      restrictFunctorComp_inv_app_app, restrictFunctorCongr_hom_app_app]
    erw [← Functor.map_comp]; rfl
  have hinv {Y₁ Y₂ Y₃ : Scheme.{u}} (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃) (h : Y₁ ⟶ Y₃)
      [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion h] (hfg : f ≫ g = h)
      (N : Y₃.Modules) (O : Y₁.Opens) :
      (((restrictFunctorComp f g).symm ≪≫ restrictFunctorCongr hfg).app N).inv.app O =
        (N.restrictAppIso h O).hom ≫
          N.presheaf.map (eqToHom (by simp [← hfg, ← Scheme.Hom.comp_image])).op ≫
          (N.restrictAppIso g (f ''ᵁ O)).inv ≫ ((N.restrict g).restrictAppIso f O).inv := by
    simp only [Iso.app_inv, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Hom.comp_app,
      restrictFunctorCongr_inv_app_app, restrictFunctorComp_hom_app_app]
    erw [← Functor.map_comp]; rfl
  have hrmap {Y Z : Scheme.{u}} (f : Y ⟶ Z) [IsOpenImmersion f] {P Q : Z.Modules} (φ : P ⟶ Q)
      (O : Y.Opens) :
      ((restrictFunctor f).map φ).app O =
        (P.restrictAppIso f O).hom ≫ φ.app (f ''ᵁ O) ≫ (Q.restrictAppIso f O).inv := rfl
  refine hom_ext _ _ fun O ↦ ?_
  simp only [restrictMapOver, restrictHomOfLEIso, canRestrictIso, Iso.trans_hom, Iso.symm_hom,
    Functor.map_comp, Hom.comp_app, hrmap, hhom, hinv, Category.assoc, Iso.inv_hom_id_assoc,
    map_restrictAppIso_hom_assoc]
  simp only [← Functor.map_comp_assoc]
  simp only [restrictAppIso_inv_map_assoc]
  simp only [← Functor.map_comp_assoc]
  congr 2

end Scheme.Modules

/-! ### Nontriviality on `Spec ℤ` -/

section SpecInt

/-- `UnitTwoCocycle` on `Spec (.of ℤ)` with the `Bool`-indexed constant open cover is nontrivial:
the coboundary `unitOneCoboundaryHom` of `u i j := if i = true ∧ j = false then -1 else 1` is a
multiplicative `2`-cocycle different from `1`. -/
theorem nontrivial_unitTwoCocycle_specInt :
    Nontrivial (UnitTwoCocycle (fun _ : Bool ↦ (⊤ : (Spec (.of ℤ)).Opens))) := by
  let X : Scheme.{0} := Spec (.of ℤ)
  let U : Bool → X.Opens := fun _ ↦ ⊤
  let u : ∀ i j : Bool, Γ(X, U i ⊓ U j)ˣ := fun i j ↦
    if i = true ∧ j = false then -1 else 1
  refine ⟨⟨unitOneCoboundaryHom U u, 1, fun h1 ↦ ?_⟩⟩
  have hval := congrArg (fun c : UnitTwoCocycle U ↦ (c.1 true false true : Γ(X, (⊤ ⊓ ⊤) ⊓ ⊤))) h1
  simp only [unitOneCoboundaryHom_apply_coe, Subgroup.coe_one, Pi.one_apply, Units.val_one, u,
    ite_true, and_self, Bool.false_eq_true, Bool.true_eq_false, and_false, ite_false,
    map_one, inv_one, mul_one] at hval
  have htop := congrArg (X.presheaf.map (eqToHom (by simp : (⊤ : X.Opens) = (⊤ ⊓ ⊤) ⊓ ⊤)).op) hval
  rw [Scheme.resUnits_coe, Units.val_neg, Units.val_one, map_neg, map_one, map_neg,
    map_one] at htop
  have hZ := congrArg (Scheme.ΓSpecIso (.of ℤ)).hom htop
  rw [map_neg, map_one] at hZ
  exact absurd hZ (by decide)

end SpecInt

end AlgebraicGeometry
