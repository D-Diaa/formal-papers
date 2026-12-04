module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.LocalBasis
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct

/-!
# Multiplicative Čech `1`-Cocycles and Glued Invertible Sheaves

For an arbitrary scheme `X` and an indexed family `U : ι → X.Opens` of open subsets of `X`, this
module develops multiplicative Čech `1`-cocycles and coboundaries of the unit sheaf `𝒪_X^×`,
constructs invertible `𝒪_X`-modules by gluing along `1`-cocycles on an open cover, and proves the
canonical triviality, tensor-product multiplicativity, refinement compatibility, and cohomologous
classification of glued invertible sheaves.

## Main declarations

* `AlgebraicGeometry.Scheme.resUnits`: unit restriction homomorphism `Γ(X, V)ˣ →* Γ(X, U)ˣ` along
  `U ≤ V`.
* `AlgebraicGeometry.unitOneCocycleSubgroup`, `AlgebraicGeometry.UnitOneCocycle`,
  `AlgebraicGeometry.UnitOneCocycle.pullbackHom`: commutative group of multiplicative Čech
  `1`-cocycles of `𝒪_X^×` on `U : ι → X.Opens` and contravariant pullback along refinements.
* `AlgebraicGeometry.unitCoboundaryHom`, `AlgebraicGeometry.IsUnitCohomologous`,
  `AlgebraicGeometry.CoverUnitCechH1`, `AlgebraicGeometry.CoverUnitCechH1.mk_eq_mk_iff`,
  `AlgebraicGeometry.CoverUnitCechH1.pullbackHom`: coboundary homomorphism, cohomology equivalence
  relation, cover-level first Čech cohomology group `Ȟ¹_mult(U, 𝒪_X^×)`, and its refinement map.
* `AlgebraicGeometry.gluedModuleOfCocycle`, `AlgebraicGeometry.gluedOverTrivialization`,
  `AlgebraicGeometry.isInvertible_gluedModuleOfCocycle`, `AlgebraicGeometry.gluedInvertibleSheaf`:
  gluing an invertible `𝒪_X`-module `𝓛_g` from a multiplicative `1`-cocycle `g` on an open cover
  `U`.
* `AlgebraicGeometry.gluedInvertibleSheafOneIso`,
  `AlgebraicGeometry.gluedInvertibleSheafTensorIso`,
  `AlgebraicGeometry.nonempty_iso_gluedInvertibleSheaf_iff`,
  `AlgebraicGeometry.gluedInvertibleSheafPullbackIso`: triviality for `1`, multiplicativity under
  tensor product, classification of isomorphisms `𝓛_g ≅ 𝓛_h` by cohomologous cocycles, and
  compatibility with cover refinement.
* `AlgebraicGeometry.subsingleton_coverUnitCechH1_top`,
  `AlgebraicGeometry.one_mem_unitOneCocycleSubgroup_specInt`,
  `AlgebraicGeometry.neg_one_notMem_unitOneCocycleSubgroup_specInt`,
  `AlgebraicGeometry.unitCoboundaryHom_ne_one_and_isUnitCohomologous_specInt`,
  `AlgebraicGeometry.isCocycleSectionTuple_one_const_one_specInt`,
  `AlgebraicGeometry.not_isCocycleSectionTuple_one_indicator_specInt`: single-member cover
  vanishing and concrete positive/negative witnesses on `Spec (.of ℤ)`.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite MonoidalCategory TensorProduct
open TauCeti.AlgebraicGeometry

universe u v

namespace AlgebraicGeometry

namespace Scheme

variable {X : Scheme.{u}}

/-- Restriction of invertible regular functions `Γ(X, V)ˣ →* Γ(X, U)ˣ` along `U ≤ V`. -/
noncomputable def resUnits {U V : X.Opens} (h : U ≤ V) : Γ(X, V)ˣ →* Γ(X, U)ˣ :=
  Units.map (X.presheaf.map (homOfLE h).op).hom.toMonoidHom

/-- Definitional formula for `Scheme.resUnits`. -/
theorem resUnits_def {U V : X.Opens} (h : U ≤ V) :
    Scheme.resUnits h = Units.map (X.presheaf.map (homOfLE h).op).hom.toMonoidHom := by rfl

/-- Coercing `Scheme.resUnits h u` to `Γ(X, U)` agrees with `X.presheaf.map`. -/
@[simp, grind =]
theorem resUnits_coe {U V : X.Opens} (h : U ≤ V) (u : Γ(X, V)ˣ) :
    ((Scheme.resUnits h u : Γ(X, U)ˣ) : Γ(X, U)) = X.presheaf.map (homOfLE h).op u := by rfl

/-- Restricting units along the reflexive inclusion `U ≤ U` is the identity homomorphism. -/
@[simp, grind =]
theorem resUnits_id {U : X.Opens} (h : U ≤ U) :
    Scheme.resUnits h = MonoidHom.id Γ(X, U)ˣ := by
  ext u
  rw [resUnits_coe, MonoidHom.id_apply, show homOfLE h = 𝟙 U from Subsingleton.elim _ _, op_id,
    X.presheaf.map_id, CommRingCat.id_apply]

/-- Restriction of units along nested open inclusions is functorial under composition. -/
@[simp, grind =]
theorem resUnits_comp {U V W : X.Opens} (hUV : U ≤ V) (hVW : V ≤ W) :
    (Scheme.resUnits hUV).comp (Scheme.resUnits hVW) = Scheme.resUnits (hUV.trans hVW) := by
  ext u
  rw [MonoidHom.comp_apply, resUnits_coe, resUnits_coe, resUnits_coe, ← CommRingCat.comp_apply,
    ← X.presheaf.map_comp]; rfl

/-- Iterated restriction of a unit along `U ≤ V ≤ W` equals direct restriction along `U ≤ W`. -/
@[simp, grind =]
theorem resUnits_resUnits {U V W : X.Opens} (hUV : U ≤ V) (hVW : V ≤ W) (u : Γ(X, W)ˣ) :
    Scheme.resUnits hUV (Scheme.resUnits hVW u) = Scheme.resUnits (hUV.trans hVW) u :=
  DFunLike.congr_fun (resUnits_comp hUV hVW) u

end Scheme

/-! ### Multiplicative Čech `1`-cocycles and coboundaries -/

section Cocycles

variable {X : Scheme.{u}} {ι : Type v} (U : ι → X.Opens)

/-- Subgroup of multiplicative Čech `1`-cocycles of `𝒪_X^×` on `U : ι → X.Opens`, cut out by
`g_{ik}|_{U_{ijk}} = g_{ij}|_{U_{ijk}} * g_{jk}|_{U_{ijk}}` on `(U i ⊓ U j) ⊓ U k`. -/
noncomputable def unitOneCocycleSubgroup : Subgroup (∀ i j : ι, Γ(X, U i ⊓ U j)ˣ) where
  carrier := {g | ∀ i j k : ι,
    Scheme.resUnits (inf_le_inf_right (U k) inf_le_left) (g i k) =
      Scheme.resUnits inf_le_left (g i j) *
        Scheme.resUnits (inf_le_inf_right (U k) inf_le_right) (g j k)}
  one_mem' _ _ _ := by simp
  mul_mem' ha hb i j k := by
    simp only [Pi.mul_apply, map_mul, ha i j k, hb i j k]; exact mul_mul_mul_comm _ _ _ _
  inv_mem' ha i j k := by simp only [Pi.inv_apply, map_inv, ha i j k, mul_inv]

/-- Underlying carrier set of `unitOneCocycleSubgroup U`. -/
theorem unitOneCocycleSubgroup_def :
    (unitOneCocycleSubgroup U : Set (∀ i j : ι, Γ(X, U i ⊓ U j)ˣ)) =
      {g | ∀ i j k : ι,
        Scheme.resUnits (inf_le_inf_right (U k) inf_le_left) (g i k) =
          Scheme.resUnits inf_le_left (g i j) *
            Scheme.resUnits (inf_le_inf_right (U k) inf_le_right) (g j k)} := by rfl

/-- Membership criterion for `unitOneCocycleSubgroup U` via the triple-overlap cocycle identity. -/
@[grind =]
theorem mem_unitOneCocycleSubgroup_iff {g : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ} :
    g ∈ unitOneCocycleSubgroup U ↔ ∀ i j k : ι,
      Scheme.resUnits (inf_le_inf_right (U k) inf_le_left) (g i k) =
        Scheme.resUnits inf_le_left (g i j) *
          Scheme.resUnits (inf_le_inf_right (U k) inf_le_right) (g j k) := Iff.rfl

/-- The commutative group `Ž¹(U, 𝒪_X^×)` of multiplicative Čech `1`-cocycles on `U`. -/
abbrev UnitOneCocycle : Type (max u v) := unitOneCocycleSubgroup U

namespace UnitOneCocycle

variable {U}

/-- Every multiplicative Čech `1`-cocycle satisfies `g_{ii} = 1` on `U i ⊓ U i`. -/
@[simp, grind =]
theorem apply_self (g : UnitOneCocycle U) (i : ι) : g.1 i i = 1 := by
  have h := congrArg (Scheme.resUnits (le_inf le_rfl inf_le_left : U i ⊓ U i ≤ (U i ⊓ U i) ⊓ U i))
    (g.2 i i i)
  simp only [map_mul, Scheme.resUnits_resUnits, Scheme.resUnits_id, MonoidHom.id_apply] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

/-- Every multiplicative Čech `1`-cocycle satisfies `g_{ji}|_{U_i ⊓ U_j} = g_{ij}⁻¹`. -/
theorem apply_symm (g : UnitOneCocycle U) (i j : ι) :
    Scheme.resUnits (le_of_eq (inf_comm (U i) (U j))) (g.1 j i) = (g.1 i j)⁻¹ := by
  have h := congrArg (Scheme.resUnits (le_inf le_rfl inf_le_left : U i ⊓ U j ≤ (U i ⊓ U j) ⊓ U i))
    (g.2 i j i)
  simp only [apply_self, map_one, map_mul, Scheme.resUnits_resUnits, Scheme.resUnits_id,
    MonoidHom.id_apply] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- Pullback of multiplicative Čech `1`-cocycles along a refinement morphism of open families. -/
noncomputable def pullbackHom {κ : Type v} {V : κ → X.Opens}
    (φ : FormalCoproduct.mk κ V ⟶ FormalCoproduct.mk ι U) :
    UnitOneCocycle U →* UnitOneCocycle V where
  toFun g := ⟨fun k l ↦ Scheme.resUnits (inf_le_inf (φ.φ k).le (φ.φ l).le) (g.1 (φ.f k) (φ.f l)),
    fun k l m ↦ by
      simpa only [map_mul, Scheme.resUnits_resUnits] using congrArg
        (Scheme.resUnits (inf_le_inf (inf_le_inf (φ.φ k).le (φ.φ l).le) (φ.φ m).le))
        (g.2 (φ.f k) (φ.f l) (φ.f m))⟩
  map_one' := Subtype.ext <| funext₂ fun _ _ ↦ map_one _
  map_mul' _ _ := Subtype.ext <| funext₂ fun _ _ ↦ map_mul _ _ _

/-- Definitional formula for the underlying cocycle family of `UnitOneCocycle.pullbackHom φ g`. -/
theorem pullbackHom_def {κ : Type v} {V : κ → X.Opens}
    (φ : FormalCoproduct.mk κ V ⟶ FormalCoproduct.mk ι U) (g : UnitOneCocycle U) :
    (pullbackHom φ g).1 = fun k l ↦
      Scheme.resUnits (inf_le_inf (φ.φ k).le (φ.φ l).le) (g.1 (φ.f k) (φ.f l)) := by rfl

/-- Componentwise evaluation of `UnitOneCocycle.pullbackHom φ g` on `V k ⊓ V l`. -/
@[simp, grind =]
theorem pullbackHom_apply_coe {κ : Type v} {V : κ → X.Opens}
    (φ : FormalCoproduct.mk κ V ⟶ FormalCoproduct.mk ι U) (g : UnitOneCocycle U) (k l : κ) :
    (pullbackHom φ g).1 k l =
      Scheme.resUnits (inf_le_inf (φ.φ k).le (φ.φ l).le) (g.1 (φ.f k) (φ.f l)) := by rfl

/-- Pulling back `1`-cocycles along the identity refinement morphism is the identity. -/
@[simp, grind =]
theorem pullbackHom_id :
    pullbackHom (𝟙 (FormalCoproduct.mk ι U)) = MonoidHom.id (UnitOneCocycle U) :=
  MonoidHom.ext fun g ↦ Subtype.ext <| funext₂ fun k l ↦ by
    simp only [pullbackHom_apply_coe, MonoidHom.id_apply, Scheme.resUnits_id]; rfl

/-- Pullback of `1`-cocycles is contravariantly functorial under composition of refinements. -/
@[simp, grind =]
theorem pullbackHom_comp {κ μ : Type v} {V : κ → X.Opens} {W : μ → X.Opens}
    (ψ : FormalCoproduct.mk μ W ⟶ FormalCoproduct.mk κ V)
    (φ : FormalCoproduct.mk κ V ⟶ FormalCoproduct.mk ι U) :
    (pullbackHom ψ).comp (pullbackHom φ) = pullbackHom (ψ ≫ φ) :=
  MonoidHom.ext fun g ↦ Subtype.ext <| funext₂ fun m n ↦ by
    simp only [MonoidHom.comp_apply, pullbackHom_apply_coe, Scheme.resUnits_resUnits]; rfl

end UnitOneCocycle

/-- Multiplicative Čech coboundary `d⁰ : (∀ i, Γ(X, U i)ˣ) →* UnitOneCocycle U` sending `u` to
`(i, j) ↦ u_i|_{U_{ij}} * u_j|_{U_{ij}}⁻¹`. -/
noncomputable def unitCoboundaryHom : (∀ i : ι, Γ(X, U i)ˣ) →* UnitOneCocycle U where
  toFun u := ⟨fun i j ↦ Scheme.resUnits inf_le_left (u i) * (Scheme.resUnits inf_le_right (u j))⁻¹,
    fun i j k ↦ by
      simp only [map_mul, map_inv, Scheme.resUnits_resUnits]
      rw [mul_assoc (Scheme.resUnits _ (u i)), inv_mul_cancel_left (Scheme.resUnits _ (u j))]⟩
  map_one' := Subtype.ext <| funext₂ fun _ _ ↦ by simp
  map_mul' _ _ := Subtype.ext <| funext₂ fun _ _ ↦ by
    simp only [Pi.mul_apply, map_mul, mul_inv]; exact mul_mul_mul_comm _ _ _ _

/-- Definitional formula for the underlying cocycle family of `unitCoboundaryHom U u`. -/
theorem unitCoboundaryHom_def (u : ∀ i : ι, Γ(X, U i)ˣ) :
    (unitCoboundaryHom U u).1 =
      fun i j ↦ Scheme.resUnits inf_le_left (u i) * (Scheme.resUnits inf_le_right (u j))⁻¹ := by rfl

/-- Componentwise evaluation of `unitCoboundaryHom U u` on `U i ⊓ U j`. -/
@[simp, grind =]
theorem unitCoboundaryHom_apply_coe (u : ∀ i : ι, Γ(X, U i)ˣ) (i j : ι) :
    (unitCoboundaryHom U u).1 i j =
      Scheme.resUnits inf_le_left (u i) * (Scheme.resUnits inf_le_right (u j))⁻¹ := by rfl

/-- Two multiplicative Čech `1`-cocycles `g, h` on `U` are cohomologous if there exists
`u : ∀ i, Γ(X, U i)ˣ` with `u_i|_{U_{ij}} * h_{ij} = g_{ij} * u_j|_{U_{ij}}` for all `i, j`. -/
def IsUnitCohomologous (g h : UnitOneCocycle U) : Prop :=
  ∃ u : ∀ i : ι, Γ(X, U i)ˣ, ∀ i j : ι,
    Scheme.resUnits inf_le_left (u i) * h.1 i j = g.1 i j * Scheme.resUnits inf_le_right (u j)

/-- Definitional equality for the cohomology relation `IsUnitCohomologous U g h`. -/
theorem isUnitCohomologous_def (g h : UnitOneCocycle U) :
    IsUnitCohomologous U g h = ∃ u : ∀ i : ι, Γ(X, U i)ˣ, ∀ i j : ι,
      Scheme.resUnits inf_le_left (u i) * h.1 i j =
        g.1 i j * Scheme.resUnits inf_le_right (u j) := by rfl

/-- Characterization of `IsUnitCohomologous U g h` via a `0`-cochain `u` of local units. -/
@[grind =]
theorem isUnitCohomologous_iff {g h : UnitOneCocycle U} :
    IsUnitCohomologous U g h ↔ ∃ u : ∀ i : ι, Γ(X, U i)ˣ, ∀ i j : ι,
      Scheme.resUnits inf_le_left (u i) * h.1 i j =
        g.1 i j * Scheme.resUnits inf_le_right (u j) := Iff.rfl

/-- Two multiplicative `1`-cocycles `g, h` are cohomologous on `U` if and only if `g / h` lies in
the range of `unitCoboundaryHom U`. -/
theorem isUnitCohomologous_iff_div_mem_range {g h : UnitOneCocycle U} :
    IsUnitCohomologous U g h ↔ g / h ∈ (unitCoboundaryHom U).range := by
  rw [isUnitCohomologous_iff, MonoidHom.mem_range]
  refine exists_congr fun u ↦ ?_
  simp only [Subtype.ext_iff, funext_iff, unitCoboundaryHom_apply_coe, Subgroup.coe_mul,
    InvMemClass.coe_inv, div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply]
  exact forall₂_congr fun i j ↦ by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, mul_comm (h.1 i j)⁻¹, ← mul_assoc,
      eq_mul_inv_iff_mul_eq]

/-- Every multiplicative `1`-cocycle is cohomologous to itself. -/
theorem isUnitCohomologous_refl (g : UnitOneCocycle U) : IsUnitCohomologous U g g :=
  (isUnitCohomologous_iff_div_mem_range U).mpr <| by
    rw [div_self']; exact one_mem _

/-- The cohomology relation `IsUnitCohomologous U` is symmetric. -/
theorem isUnitCohomologous_symm {g h : UnitOneCocycle U} (hgh : IsUnitCohomologous U g h) :
    IsUnitCohomologous U h g := by
  rw [isUnitCohomologous_iff_div_mem_range] at hgh ⊢
  simpa only [inv_div] using inv_mem hgh

/-- The cohomology relation `IsUnitCohomologous U` is transitive. -/
theorem isUnitCohomologous_trans {f g h : UnitOneCocycle U}
    (hfg : IsUnitCohomologous U f g) (hgh : IsUnitCohomologous U g h) :
    IsUnitCohomologous U f h := by
  rw [isUnitCohomologous_iff_div_mem_range] at hfg hgh ⊢
  simpa only [div_mul_div_cancel] using mul_mem hfg hgh

/-- A `1`-cocycle `g` is cohomologous to `1` if and only if it is a coboundary. -/
theorem isUnitCohomologous_one_iff {g : UnitOneCocycle U} :
    IsUnitCohomologous U g 1 ↔ g ∈ (unitCoboundaryHom U).range := by
  rw [isUnitCohomologous_iff_div_mem_range, div_one]

/-- The multiplicative first Čech cohomology group `Ȟ¹_mult(U, 𝒪_X^×)` of an open family `U`. -/
abbrev CoverUnitCechH1 : Type (max u v) := UnitOneCocycle U ⧸ (unitCoboundaryHom U).range

namespace CoverUnitCechH1

variable {U}

/-- Two multiplicative `1`-cocycles represent the same class in `CoverUnitCechH1 U` if and only if
they are cohomologous on `U`. -/
theorem mk_eq_mk_iff {g h : UnitOneCocycle U} :
    (QuotientGroup.mk g : CoverUnitCechH1 U) = QuotientGroup.mk h ↔ IsUnitCohomologous U g h := by
  rw [QuotientGroup.eq, isUnitCohomologous_iff_div_mem_range]
  have heq : (g⁻¹ * h)⁻¹ = g / h := by rw [mul_inv_rev, inv_inv, mul_comm, div_eq_mul_inv]
  exact ⟨fun hm ↦ heq ▸ inv_mem hm, fun hm ↦ (inv_inv (g⁻¹ * h)).symm ▸ heq ▸ inv_mem hm⟩

/-- Refinement pullbacks map Čech `1`-coboundaries into `1`-coboundaries. -/
theorem range_unitCoboundaryHom_le_comap {κ : Type v} {V : κ → X.Opens}
    (φ : FormalCoproduct.mk κ V ⟶ FormalCoproduct.mk ι U) :
    (unitCoboundaryHom U).range ≤
      (unitCoboundaryHom V).range.comap (UnitOneCocycle.pullbackHom φ) := fun g hg ↦ by
  obtain ⟨u, rfl⟩ := MonoidHom.mem_range.mp hg
  refine Subgroup.mem_comap.mpr (MonoidHom.mem_range.mpr
    ⟨fun k ↦ Scheme.resUnits (φ.φ k).le (u (φ.f k)), Subtype.ext <| funext₂ fun _ _ ↦ ?_⟩)
  simp only [UnitOneCocycle.pullbackHom_apply_coe, unitCoboundaryHom_apply_coe, map_mul,
    map_inv, Scheme.resUnits_resUnits]

/-- Contravariant refinement homomorphism on `CoverUnitCechH1` induced by a morphism of families. -/
noncomputable def pullbackHom {κ : Type v} {V : κ → X.Opens}
    (φ : FormalCoproduct.mk κ V ⟶ FormalCoproduct.mk ι U) :
    CoverUnitCechH1 U →* CoverUnitCechH1 V :=
  QuotientGroup.map (unitCoboundaryHom U).range (unitCoboundaryHom V).range
    (UnitOneCocycle.pullbackHom φ) (range_unitCoboundaryHom_le_comap φ)

/-- Definitional formula unfolding `CoverUnitCechH1.pullbackHom φ` as the quotient map induced by
`UnitOneCocycle.pullbackHom φ`. -/
theorem pullbackHom_def {κ : Type v} {V : κ → X.Opens}
    (φ : FormalCoproduct.mk κ V ⟶ FormalCoproduct.mk ι U) :
    pullbackHom φ = QuotientGroup.map (unitCoboundaryHom U).range (unitCoboundaryHom V).range
      (UnitOneCocycle.pullbackHom φ) (range_unitCoboundaryHom_le_comap φ) := by rfl

/-- Action of `CoverUnitCechH1.pullbackHom φ` on quotient classes of `1`-cocycles. -/
@[simp, grind =]
theorem pullbackHom_mk {κ : Type v} {V : κ → X.Opens}
    (φ : FormalCoproduct.mk κ V ⟶ FormalCoproduct.mk ι U) (g : UnitOneCocycle U) :
    pullbackHom φ (QuotientGroup.mk g) =
      QuotientGroup.mk (UnitOneCocycle.pullbackHom φ g) := by rfl

/-- Pulling back `CoverUnitCechH1` along the identity refinement morphism is the identity. -/
@[simp, grind =]
theorem pullbackHom_id :
    pullbackHom (𝟙 (FormalCoproduct.mk ι U)) = MonoidHom.id (CoverUnitCechH1 U) :=
  MonoidHom.ext fun x ↦ QuotientGroup.induction_on x fun g ↦ by
    change pullbackHom (𝟙 (FormalCoproduct.mk ι U)) (QuotientGroup.mk g) = QuotientGroup.mk g
    rw [pullbackHom_mk, UnitOneCocycle.pullbackHom_id, MonoidHom.id_apply]

/-- Pullback on `CoverUnitCechH1` is contravariantly functorial under composition of refinements. -/
@[simp, grind =]
theorem pullbackHom_comp {κ μ : Type v} {V : κ → X.Opens} {W : μ → X.Opens}
    (ψ : FormalCoproduct.mk μ W ⟶ FormalCoproduct.mk κ V)
    (φ : FormalCoproduct.mk κ V ⟶ FormalCoproduct.mk ι U) :
    (pullbackHom ψ).comp (pullbackHom φ) = pullbackHom (ψ ≫ φ) :=
  MonoidHom.ext fun x ↦ QuotientGroup.induction_on x fun g ↦ by
    simp only [MonoidHom.comp_apply]
    change pullbackHom ψ (pullbackHom φ (QuotientGroup.mk g)) =
      pullbackHom (ψ ≫ φ) (QuotientGroup.mk g)
    rw [pullbackHom_mk, pullbackHom_mk, pullbackHom_mk, ← UnitOneCocycle.pullbackHom_comp,
      MonoidHom.comp_apply]

end CoverUnitCechH1

end Cocycles

/-! ### Gluing invertible sheaves from multiplicative `1`-cocycles -/

section Gluing

variable {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)

private theorem opens_op_comp {V₁ V₂ V₃ : X.Opens} (f : V₂ ⟶ V₁) (g : V₃ ⟶ V₂) (h : V₃ ⟶ V₁) :
    f.op ≫ g.op = h.op := by
  rw [← op_comp]; exact congrArg Quiver.Hom.op (Subsingleton.elim _ _)

private theorem resUnits_coe_congr {W V : X.Opens} (h : W ≤ V) {u v : Γ(X, V)ˣ} (huv : u = v) :
    ((Scheme.resUnits h u : Γ(X, W)ˣ) : Γ(X, W)) =
      ((Scheme.resUnits h v : Γ(X, W)ˣ) : Γ(X, W)) :=
  congrArg (fun x : Γ(X, V)ˣ ↦ ((Scheme.resUnits h x : Γ(X, W)ˣ) : Γ(X, W))) huv

private noncomputable def coverSectionModule (V : X.Opens) :
    ModuleCat.{u} ↑(X.ringCatSheaf.obj.obj (op V)) :=
  let _ : ∀ i : ι, Module ↑(X.ringCatSheaf.obj.obj (op V)) Γ(X, V ⊓ U i) := fun i ↦
    Module.compHom Γ(X, V ⊓ U i) (X.presheaf.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op).hom
  ModuleCat.of ↑(X.ringCatSheaf.obj.obj (op V)) (∀ i : ι, Γ(X, V ⊓ U i))

private noncomputable def coverSectionRestrict {V W : X.Opens} (f : W ⟶ V) :
    (coverSectionModule U V : Type u) →ₛₗ[(X.ringCatSheaf.obj.map f.op).hom]
      (coverSectionModule U W : Type u) where
  toFun s i := X.presheaf.map (homOfLE (inf_le_inf_right (U i) f.le)).op (s i)
  map_add' s t := funext fun i ↦ map_add _ (s i) (t i)
  map_smul' r s := funext fun i ↦ by
    let r' : Γ(X, V) := r
    change X.presheaf.map _ (X.presheaf.map (homOfLE inf_le_left).op r' * s i) =
      X.presheaf.map (homOfLE inf_le_left).op (X.presheaf.map f.op r') * X.presheaf.map _ (s i)
    rw [map_mul, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← X.presheaf.map_comp,
      ← X.presheaf.map_comp]; rfl

private noncomputable def coverProductPresheaf : PresheafOfModules.{u} X.ringCatSheaf.obj where
  obj V := coverSectionModule U V.unop
  map {V W} f := ModuleCat.semilinearMapAddEquiv (X.ringCatSheaf.obj.map f).hom
    (coverSectionModule U V.unop) (coverSectionModule U W.unop) (coverSectionRestrict U f.unop)
  map_id V := by
    ext s; funext i; change X.presheaf.map (𝟙 (op (V.unop ⊓ U i))) (s i) = s i
    rw [X.presheaf.map_id]; rfl
  map_comp _ _ := by
    ext s; funext i; change X.presheaf.map _ (s i) = X.presheaf.map _ (X.presheaf.map _ (s i))
    rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp]; rfl

private theorem isSheaf_coverProductPresheaf :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) (coverProductPresheaf U).presheaf := by
  change TopCat.Presheaf.IsSheaf (C := AddCommGrpCat.{u}) (X := X.toTopCat)
    (coverProductPresheaf U).presheaf
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro κ W sf hsf
  have hcompat (i : ι) :
      TopCat.Presheaf.IsCompatible X.presheaf (fun a : κ ↦ W a ⊓ U i) (fun a ↦ sf a i) := by
    intro a b
    have hab : X.presheaf.map (homOfLE (inf_le_inf_right (U i) inf_le_left)).op (sf a i) =
        X.presheaf.map (homOfLE (inf_le_inf_right (U i) inf_le_right)).op (sf b i) :=
      congrFun (hsf a b) i
    let e : (W a ⊓ U i) ⊓ (W b ⊓ U i) ⟶ (W a ⊓ W b) ⊓ U i :=
      homOfLE (le_inf (inf_le_inf inf_le_left inf_le_left) (inf_le_left.trans inf_le_right))
    rw [← opens_op_comp (homOfLE (inf_le_inf_right (U i) inf_le_left)) e,
      ← opens_op_comp (homOfLE (inf_le_inf_right (U i) inf_le_right)) e,
      X.presheaf.map_comp, X.presheaf.map_comp, CommRingCat.comp_apply, CommRingCat.comp_apply, hab]
  have hgl (i : ι) := X.sheaf.existsUnique_gluing' (fun a : κ ↦ W a ⊓ U i) ((⨆ a, W a) ⊓ U i)
    (fun a ↦ homOfLE (inf_le_inf_right (U i) (le_iSup W a))) (by rw [iSup_inf_eq])
    (fun a ↦ sf a i) (hcompat i)
  exact ⟨fun i ↦ (hgl i).choose, fun a ↦ funext fun i ↦ (hgl i).choose_spec.1 a,
    fun t ht ↦ funext fun i ↦ (hgl i).choose_spec.2 (t i) fun a ↦ congrFun (ht a) i⟩

private noncomputable def coverProductModule : X.Modules :=
  ⟨coverProductPresheaf U, isSheaf_coverProductPresheaf U⟩

/-- Cocycle compatibility condition for a tuple `s : ∀ i : ι, Γ(X, V ⊓ U i)` on `V : X.Opens`. -/
def IsCocycleSectionTuple (g : UnitOneCocycle U) {V : X.Opens}
    (s : ∀ i : ι, Γ(X, V ⊓ U i)) : Prop :=
  ∀ i j : ι,
    X.presheaf.map (homOfLE (inf_le_left : (V ⊓ U i) ⊓ U j ≤ V ⊓ U i)).op (s i) =
      X.presheaf.map (homOfLE (inf_le_inf inf_le_right le_rfl :
        (V ⊓ U i) ⊓ U j ≤ U i ⊓ U j)).op (g.1 i j : Γ(X, U i ⊓ U j)) *
        X.presheaf.map (homOfLE (inf_le_inf_right (U j) inf_le_left :
          (V ⊓ U i) ⊓ U j ≤ V ⊓ U j)).op (s j)

/-- Definitional equality for `IsCocycleSectionTuple U g s`. -/
theorem isCocycleSectionTuple_def (g : UnitOneCocycle U) {V : X.Opens}
    (s : ∀ i : ι, Γ(X, V ⊓ U i)) :
    IsCocycleSectionTuple U g s = ∀ i j : ι,
      X.presheaf.map (homOfLE (inf_le_left : (V ⊓ U i) ⊓ U j ≤ V ⊓ U i)).op (s i) =
        X.presheaf.map (homOfLE (inf_le_inf inf_le_right le_rfl :
          (V ⊓ U i) ⊓ U j ≤ U i ⊓ U j)).op (g.1 i j : Γ(X, U i ⊓ U j)) *
          X.presheaf.map (homOfLE (inf_le_inf_right (U j) inf_le_left :
            (V ⊓ U i) ⊓ U j ≤ V ⊓ U j)).op (s j) := by rfl

/-- Characterization of `IsCocycleSectionTuple U g s` via overlap compatibility equations. -/
@[grind =]
theorem isCocycleSectionTuple_iff (g : UnitOneCocycle U) {V : X.Opens}
    {s : ∀ i : ι, Γ(X, V ⊓ U i)} :
    IsCocycleSectionTuple U g s ↔ ∀ i j : ι,
      X.presheaf.map (homOfLE (inf_le_left : (V ⊓ U i) ⊓ U j ≤ V ⊓ U i)).op (s i) =
        X.presheaf.map (homOfLE (inf_le_inf inf_le_right le_rfl :
          (V ⊓ U i) ⊓ U j ≤ U i ⊓ U j)).op (g.1 i j : Γ(X, U i ⊓ U j)) *
          X.presheaf.map (homOfLE (inf_le_inf_right (U j) inf_le_left :
            (V ⊓ U i) ⊓ U j ≤ V ⊓ U j)).op (s j) := Iff.rfl

private noncomputable def gluedCocycleSections (g : UnitOneCocycle U) (V : X.Opens) :
    Submodule ↑(X.ringCatSheaf.obj.obj (op V)) (coverSectionModule U V) where
  carrier := {s | IsCocycleSectionTuple U g s}
  zero_mem' i j := by
    change X.presheaf.map _ (0 : Γ(X, V ⊓ U i)) = _ * X.presheaf.map _ (0 : Γ(X, V ⊓ U j))
    rw [map_zero, map_zero, mul_zero]
  add_mem' {s t} hs ht i j := by
    change X.presheaf.map _ (s i + t i) = _ * X.presheaf.map _ (s j + t j)
    rw [map_add, map_add, mul_add, hs i j, ht i j]
  smul_mem' r s hs i j := by
    let r' : Γ(X, V) := r
    change X.presheaf.map _ (X.presheaf.map (homOfLE inf_le_left).op r' * s i) =
      _ * X.presheaf.map _ (X.presheaf.map (homOfLE inf_le_left).op r' * s j)
    rw [map_mul, map_mul, hs i j, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
      ← X.presheaf.map_comp, ← X.presheaf.map_comp,
      opens_op_comp (homOfLE inf_le_left) (homOfLE inf_le_left)
        (homOfLE (inf_le_left.trans inf_le_left)),
      opens_op_comp (homOfLE inf_le_left) (homOfLE (inf_le_inf_right (U j) inf_le_left))
        (homOfLE (inf_le_left.trans inf_le_left))]
    exact mul_left_comm _ _ _

private noncomputable def gluedCocycleSubmodule (g : UnitOneCocycle U) :
    (coverProductModule U).Submodule where
  obj V := gluedCocycleSections U g V.unop
  map {V W} f s hs i j := by
    have hij := congrArg
      (X.presheaf.map (homOfLE (inf_le_inf_right (U j) (inf_le_inf_right (U i) f.unop.le))).op)
      (hs i j)
    change X.presheaf.map _ (X.presheaf.map _ (s i)) =
      _ * X.presheaf.map _ (X.presheaf.map _ (s j))
    rw [map_mul] at hij
    simpa only [← CommRingCat.comp_apply, ← X.presheaf.map_comp, ← op_comp, homOfLE_comp] using hij
  isSheaf {V} s hs i j := by
    let s' : ∀ k : ι, Γ(X, V.unop ⊓ U k) := s
    let T : X.Opens := (V.unop ⊓ U i) ⊓ U j
    choose W f hf hxW using fun x : T ↦ hs x.1 x.2.1.1
    refine X.sheaf.eq_of_locally_eq' (fun x : T ↦ (W x ⊓ U i) ⊓ U j) T
      (fun x ↦ homOfLE (inf_le_inf_right (U j) (inf_le_inf_right (U i) (f x).le)))
      (fun y hy ↦ Opens.mem_iSup.mpr ⟨⟨y, hy⟩, ⟨⟨hxW ⟨y, hy⟩, hy.1.2⟩, hy.2⟩⟩) _ _ fun x ↦ ?_
    have hx : X.presheaf.map (homOfLE inf_le_left).op
        (X.presheaf.map (homOfLE (inf_le_inf_right (U i) (f x).le)).op (s' i)) =
        X.presheaf.map (homOfLE (inf_le_inf inf_le_right le_rfl)).op (g.1 i j : Γ(X, U i ⊓ U j)) *
          X.presheaf.map (homOfLE (inf_le_inf_right (U j) inf_le_left)).op
            (X.presheaf.map (homOfLE (inf_le_inf_right (U j) (f x).le)).op (s' j)) := hf x i j
    change X.presheaf.map _ (X.presheaf.map _ (s' i)) =
      X.presheaf.map _ (X.presheaf.map _ (g.1 i j : Γ(X, U i ⊓ U j)) * X.presheaf.map _ (s' j))
    rw [map_mul]
    simpa only [← CommRingCat.comp_apply, ← X.presheaf.map_comp, ← op_comp, homOfLE_comp] using hx

/-- The `𝒪_X`-module `𝓛_g` glued from a multiplicative Čech `1`-cocycle `g` on `U : ι → X.Opens`. -/
noncomputable def gluedModuleOfCocycle (g : UnitOneCocycle U) : X.Modules :=
  (gluedCocycleSubmodule U g).toSheafOfModules

/-- Extract the `i`-th local coordinate `s_i ∈ Γ(X, V ⊓ U i)` of a section `s` of `𝓛_g` over `V`. -/
noncomputable def gluedSectionVal {g : UnitOneCocycle U} {V : X.Opens}
    (s : Γ(gluedModuleOfCocycle U g, V)) (i : ι) : Γ(X, V ⊓ U i) := s.1 i

/-- Extensionality for sections of `gluedModuleOfCocycle U g` by local coordinates. -/
@[ext]
theorem gluedSection_ext {g : UnitOneCocycle U} {V : X.Opens}
    {s t : Γ(gluedModuleOfCocycle U g, V)}
    (h : ∀ i : ι, gluedSectionVal U s i = gluedSectionVal U t i) : s = t := Subtype.ext (funext h)

/-- Every local coordinate of the zero section of `gluedModuleOfCocycle U g` is `0`. -/
@[simp, grind =]
theorem gluedSectionVal_zero (g : UnitOneCocycle U) (V : X.Opens) (i : ι) :
    gluedSectionVal U (0 : Γ(gluedModuleOfCocycle U g, V)) i = 0 := by rfl

/-- Local coordinates of sections of `gluedModuleOfCocycle U g` are additive. -/
@[simp, grind =]
theorem gluedSectionVal_add {g : UnitOneCocycle U} {V : X.Opens}
    (s t : Γ(gluedModuleOfCocycle U g, V)) (i : ι) :
    gluedSectionVal U (s + t) i = gluedSectionVal U s i + gluedSectionVal U t i := by rfl

/-- Local coordinates of sections of `gluedModuleOfCocycle U g` preserve negation. -/
@[simp, grind =]
theorem gluedSectionVal_neg {g : UnitOneCocycle U} {V : X.Opens}
    (s : Γ(gluedModuleOfCocycle U g, V)) (i : ι) :
    gluedSectionVal U (-s) i = -gluedSectionVal U s i := by rfl

/-- Local coordinates of sections of `gluedModuleOfCocycle U g` preserve subtraction. -/
@[simp, grind =]
theorem gluedSectionVal_sub {g : UnitOneCocycle U} {V : X.Opens}
    (s t : Γ(gluedModuleOfCocycle U g, V)) (i : ι) :
    gluedSectionVal U (s - t) i = gluedSectionVal U s i - gluedSectionVal U t i := by
  rw [sub_eq_add_neg, gluedSectionVal_add, gluedSectionVal_neg, sub_eq_add_neg]

/-- Local coordinates of `r • s` multiply by the restriction of `r` to `V ⊓ U i`. -/
@[simp, grind =]
theorem gluedSectionVal_smul {g : UnitOneCocycle U} {V : X.Opens} (r : Γ(X, V))
    (s : Γ(gluedModuleOfCocycle U g, V)) (i : ι) :
    gluedSectionVal U (r • s) i =
      X.presheaf.map (homOfLE inf_le_left).op r * gluedSectionVal U s i := by rfl

/-- Restriction of a section of `gluedModuleOfCocycle U g` restricts each local coordinate. -/
@[simp, grind =]
theorem gluedSectionVal_map {g : UnitOneCocycle U} {V W : X.Opens} (f : W ⟶ V)
    (s : Γ(gluedModuleOfCocycle U g, V)) (i : ι) :
    gluedSectionVal U ((gluedModuleOfCocycle U g).presheaf.map f.op s) i =
      X.presheaf.map (homOfLE (inf_le_inf_right (U i) f.le)).op (gluedSectionVal U s i) := by rfl

/-- Overlap compatibility between local coordinates `s_i` and `s_j` on `(V ⊓ U i) ⊓ U j`. -/
theorem gluedSectionVal_overlap {g : UnitOneCocycle U} {V : X.Opens}
    (s : Γ(gluedModuleOfCocycle U g, V)) (i j : ι) :
    X.presheaf.map (homOfLE (inf_le_left : (V ⊓ U i) ⊓ U j ≤ V ⊓ U i)).op (gluedSectionVal U s i) =
      X.presheaf.map (homOfLE (inf_le_inf inf_le_right le_rfl :
        (V ⊓ U i) ⊓ U j ≤ U i ⊓ U j)).op (g.1 i j : Γ(X, U i ⊓ U j)) *
        X.presheaf.map (homOfLE (inf_le_inf_right (U j) inf_le_left :
          (V ⊓ U i) ⊓ U j ≤ V ⊓ U j)).op (gluedSectionVal U s j) := s.2 i j

/-- Construct a morphism `M ⟶ gluedModuleOfCocycle U g` from natural `𝒪_X`-linear local coordinate
maps satisfying `IsCocycleSectionTuple U g`. -/
noncomputable def liftToGluedModule {M : X.Modules} (g : UnitOneCocycle U)
    (F : ∀ (V : X.Opens), Γ(M, V) → ∀ i : ι, Γ(X, V ⊓ U i))
    (hadd : ∀ (V : X.Opens) (s t : Γ(M, V)) (i : ι), F V (s + t) i = F V s i + F V t i)
    (hsmul : ∀ (V : X.Opens) (r : Γ(X, V)) (s : Γ(M, V)) (i : ι),
      F V (r • s) i = X.presheaf.map (homOfLE inf_le_left).op r * F V s i)
    (hnat : ∀ {V W : X.Opens} (f : W ⟶ V) (s : Γ(M, V)) (i : ι),
      F W (M.presheaf.map f.op s) i =
        X.presheaf.map (homOfLE (inf_le_inf_right (U i) f.le)).op (F V s i))
    (hmem : ∀ (V : X.Opens) (s : Γ(M, V)), IsCocycleSectionTuple U g (F V s)) :
    M ⟶ gluedModuleOfCocycle U g :=
  ⟨PresheafOfModules.homMk
    { app V := AddCommGrpCat.ofHom
        { toFun s := ⟨F V.unop s, hmem V.unop s⟩
          map_zero' := Subtype.ext <| funext fun i ↦ by
            have h0 := hadd V.unop 0 0 i; rw [add_zero] at h0
            exact add_left_cancel (h0.symm.trans (add_zero (F V.unop 0 i)).symm)
          map_add' s t := Subtype.ext <| funext (hadd V.unop s t) }
      naturality _ _ f := by ext s; exact Subtype.ext <| funext (hnat f.unop s) }
    fun V r s ↦ Subtype.ext <| funext (hsmul V.unop r s)⟩

/-- Local coordinates of `liftToGluedModule` agree with the defining coordinate family `F`. -/
@[simp, grind =]
theorem gluedSectionVal_liftToGluedModule_app {M : X.Modules} (g : UnitOneCocycle U)
    (F : ∀ (V : X.Opens), Γ(M, V) → ∀ i : ι, Γ(X, V ⊓ U i))
    (hadd : ∀ (V : X.Opens) (s t : Γ(M, V)) (i : ι), F V (s + t) i = F V s i + F V t i)
    (hsmul : ∀ (V : X.Opens) (r : Γ(X, V)) (s : Γ(M, V)) (i : ι),
      F V (r • s) i = X.presheaf.map (homOfLE inf_le_left).op r * F V s i)
    (hnat : ∀ {V W : X.Opens} (f : W ⟶ V) (s : Γ(M, V)) (i : ι),
      F W (M.presheaf.map f.op s) i =
        X.presheaf.map (homOfLE (inf_le_inf_right (U i) f.le)).op (F V s i))
    (hmem : ∀ (V : X.Opens) (s : Γ(M, V)), IsCocycleSectionTuple U g (F V s))
    (V : X.Opens) (s : Γ(M, V)) (i : ι) :
    gluedSectionVal U ((liftToGluedModule U g F hadd hsmul hnat hmem).app V s) i =
      F V s i := by rfl

/-- Canonical local basis section `e_k = (g_{ik}|_{U_k ⊓ U_i})_{i ∈ ι}` of `𝓛_g` over `U k`. -/
noncomputable def gluedBasisSection (g : UnitOneCocycle U) (k : ι) :
    Γ(gluedModuleOfCocycle U g, U k) :=
  ⟨fun i ↦ (Scheme.resUnits (le_of_eq (inf_comm (U k) (U i))) (g.1 i k) : Γ(X, U k ⊓ U i)),
    fun i j ↦ by
      have h := resUnits_coe_congr
        (le_inf (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
          (inf_le_left.trans inf_le_left) : (U k ⊓ U i) ⊓ U j ≤ (U i ⊓ U j) ⊓ U k) (g.2 i j k)
      simp only [map_mul, Units.val_mul, Scheme.resUnits_resUnits] at h
      simpa only [← Scheme.resUnits_coe, Scheme.resUnits_resUnits] using h⟩

/-- Local coordinate of the canonical basis section `gluedBasisSection U g k` on `U k ⊓ U i`. -/
@[simp, grind =]
theorem gluedSectionVal_gluedBasisSection (g : UnitOneCocycle U) (k i : ι) :
    gluedSectionVal U (gluedBasisSection U g k) i =
      (Scheme.resUnits (le_of_eq (inf_comm (U k) (U i))) (g.1 i k) : Γ(X, U k ⊓ U i)) := by rfl

/-- On every overlap `U i ⊓ U j`, `e_j|_{U_i ⊓ U_j} = g_{ij} • e_i|_{U_i ⊓ U_j}`. -/
theorem map_gluedBasisSection_eq_smul (g : UnitOneCocycle U) (i j : ι) :
    (gluedModuleOfCocycle U g).presheaf.map (homOfLE inf_le_right).op (gluedBasisSection U g j) =
      (g.1 i j : Γ(X, U i ⊓ U j)) •
        (gluedModuleOfCocycle U g).presheaf.map (homOfLE inf_le_left).op
          (gluedBasisSection U g i) := by
  ext l
  simp only [gluedSectionVal_map, gluedSectionVal_smul, gluedSectionVal_gluedBasisSection,
    ← Scheme.resUnits_coe, Scheme.resUnits_resUnits]
  have h := resUnits_coe_congr
    (le_inf (le_inf inf_le_right (inf_le_left.trans inf_le_left))
      (inf_le_left.trans inf_le_right) : (U i ⊓ U j) ⊓ U l ≤ (U l ⊓ U i) ⊓ U j) (g.2 l i j)
  simp only [map_mul, Units.val_mul, Scheme.resUnits_resUnits] at h
  exact h.trans (mul_comm _ _)

/-- Over every `W ≤ U k`, scalar multiplication by `gluedBasisSection U g k` restricted to `W` is
bijective. -/
theorem bijective_smul_gluedBasisSection (g : UnitOneCocycle U) (k : ι) (W : X.Opens)
    (f : W ⟶ U k) :
    Function.Bijective fun r : Γ(X, W) ↦
      r • (gluedModuleOfCocycle U g).presheaf.map f.op (gluedBasisSection U g k) := by
  have hWk : W ≤ W ⊓ U k := le_inf le_rfl f.le
  constructor
  · intro r₁ r₂ hr
    have hk := congrArg (fun s ↦ X.presheaf.map (homOfLE hWk).op (gluedSectionVal U s k)) hr
    have key (r : Γ(X, W)) :
        X.presheaf.map (homOfLE hWk).op (gluedSectionVal U
          (r • (gluedModuleOfCocycle U g).presheaf.map f.op (gluedBasisSection U g k)) k) = r := by
      simp only [gluedSectionVal_smul, gluedSectionVal_map, gluedSectionVal_gluedBasisSection,
        UnitOneCocycle.apply_self, map_one, Units.val_one, mul_one, ← CommRingCat.comp_apply,
        ← X.presheaf.map_comp, opens_op_comp (homOfLE inf_le_left) (homOfLE hWk) (𝟙 W), op_id,
        X.presheaf.map_id, CommRingCat.id_apply]
    rwa [key r₁, key r₂] at hk
  · intro s
    refine ⟨X.presheaf.map (homOfLE hWk).op (gluedSectionVal U s k), ?_⟩
    ext i
    simp only [gluedSectionVal_smul, gluedSectionVal_map, gluedSectionVal_gluedBasisSection,
      ← Scheme.resUnits_coe, Scheme.resUnits_resUnits, ← CommRingCat.comp_apply,
      ← X.presheaf.map_comp]
    have hWi : W ⊓ U i ≤ (W ⊓ U i) ⊓ U k := le_inf le_rfl (inf_le_left.trans f.le)
    have hov := congrArg (X.presheaf.map (homOfLE hWi).op) (gluedSectionVal_overlap U s i k)
    rw [map_mul, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
      ← X.presheaf.map_comp, ← X.presheaf.map_comp, ← X.presheaf.map_comp,
      opens_op_comp (homOfLE inf_le_left) (homOfLE hWi) (𝟙 (W ⊓ U i)), op_id, X.presheaf.map_id,
      CommRingCat.id_apply,
      opens_op_comp (homOfLE (inf_le_inf inf_le_right le_rfl)) (homOfLE hWi)
        (homOfLE (inf_le_inf_right (U i) f.le) ≫ homOfLE (le_of_eq (inf_comm (U k) (U i)))),
      op_comp] at hov
    rw [opens_op_comp (homOfLE hWk) (homOfLE inf_le_left)
        (homOfLE hWi ≫ homOfLE (inf_le_inf_right (U k) inf_le_left)), op_comp, hov, mul_comm]; rfl

/-- Canonical rank-one trivialization of `gluedModuleOfCocycle U g` over `U k`. -/
noncomputable def gluedOverTrivialization (g : UnitOneCocycle U) (k : ι) :
    _root_.SheafOfModules.unit (X.ringCatSheaf.over (U k)) ≅
      (gluedModuleOfCocycle U g).over (U k) := by
  let σ : ((gluedModuleOfCocycle U g).over (U k)).sections :=
    { val Y := (gluedModuleOfCocycle U g).presheaf.map Y.unop.hom.op (gluedBasisSection U g k)
      property {Y Z} φ := by
        change (gluedModuleOfCocycle U g).presheaf.map ((Over.forget (U k)).map φ.unop).op
          ((gluedModuleOfCocycle U g).presheaf.map Y.unop.hom.op (gluedBasisSection U g k)) = _
        rw [← ConcreteCategory.comp_apply, ← (gluedModuleOfCocycle U g).presheaf.map_comp,
          ← op_comp, Over.forget_map, Over.w φ.unop] }
  have hIso := TauCeti.SheafOfModules.isIso_unitHomEquiv_symm σ fun Y ↦
    bijective_smul_gluedBasisSection U g k Y.unop.left Y.unop.hom
  exact @asIso _ _ _ _ _ hIso

/-- When `U : ι → X.Opens` covers `X`, `gluedModuleOfCocycle U g` is invertible. -/
theorem isInvertible_gluedModuleOfCocycle (hU : IsOpenCover U) (g : UnitOneCocycle U) :
    SheafOfModules.isInvertible X (gluedModuleOfCocycle U g) :=
  (SheafOfModules.LocalTrivializations.ofIsOpenCover X U hU
    (gluedOverTrivialization U g)).isInvertible

/-- The invertible sheaf `𝓛_g` on `X` glued from `g : UnitOneCocycle U` on an open cover `U`. -/
noncomputable abbrev gluedInvertibleSheaf (hU : IsOpenCover U) (g : UnitOneCocycle U) :
    InvertibleSheaf X :=
  ⟨gluedModuleOfCocycle U g, isInvertible_gluedModuleOfCocycle U hU g⟩

/-! ### Triviality for `1`, tensor-product multiplicativity, and cohomologous classification -/

/-- Canonical isomorphism `𝓛_1 ≅ 𝒪_X` for the unit `1`-cocycle on an open cover `U`. -/
noncomputable def gluedInvertibleSheafOneIso (hU : IsOpenCover U) :
    (gluedInvertibleSheaf U hU 1).obj ≅ 𝟙_ X.Modules := by
  let φ : 𝟙_ X.Modules ⟶ gluedModuleOfCocycle U 1 :=
    liftToGluedModule U 1 (fun V (r : Γ(X, V)) _ ↦ X.presheaf.map (homOfLE inf_le_left).op r)
      (fun _ s t _ ↦ map_add (X.presheaf.map (homOfLE inf_le_left).op).hom s t)
      (fun _ r s _ ↦ map_mul (X.presheaf.map (homOfLE inf_le_left).op).hom r s)
      (fun f s _ ↦ by
        let s' : Γ(X, _) := s
        change X.presheaf.map _ (X.presheaf.map f.op s') =
          X.presheaf.map _ (X.presheaf.map _ s')
        rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← X.presheaf.map_comp,
          ← X.presheaf.map_comp]; rfl)
      (fun _ s i j ↦ by
        let s' : Γ(X, _) := s
        change X.presheaf.map _ (X.presheaf.map _ s') =
          X.presheaf.map _ (((1 : UnitOneCocycle U).1 i j : Γ(X, U i ⊓ U j)ˣ) : Γ(X, U i ⊓ U j)) *
            X.presheaf.map _ (X.presheaf.map _ s')
        simp only [Subgroup.coe_one, Pi.one_apply, Units.val_one, map_one, one_mul,
          ← CommRingCat.comp_apply, ← X.presheaf.map_comp]; rfl)
  have hIso : IsIso φ := Scheme.Modules.isIso_of_forall_exists_bijective_smul φ fun x ↦ by
    obtain ⟨k, hxk⟩ := hU.exists_mem x
    refine ⟨U k, hxk, (1 : Γ(X, U k)), fun W f ↦ ?_⟩
    have h1 : φ.app (U k) (1 : Γ(X, U k)) = gluedBasisSection U 1 k := by
      refine gluedSection_ext U fun i ↦
        (gluedSectionVal_liftToGluedModule_app U 1 _ _ _ _ _ (U k) _ i).trans ?_
      change X.presheaf.map (homOfLE inf_le_left).op (1 : Γ(X, U k)) = _; simp
    rw [h1]; exact bijective_smul_gluedBasisSection U 1 k W f
  exact (@asIso _ _ _ _ φ hIso).symm

private noncomputable def gluedSectionMul (g h : UnitOneCocycle U) (V : X.Opens)
    (s : Γ(gluedModuleOfCocycle U g, V)) (t : Γ(gluedModuleOfCocycle U h, V)) :
    Γ(gluedModuleOfCocycle U (g * h), V) :=
  ⟨fun i ↦ gluedSectionVal U s i * gluedSectionVal U t i, fun i j ↦ by
    rw [map_mul, map_mul, gluedSectionVal_overlap U s i j, gluedSectionVal_overlap U t i j,
      Subgroup.coe_mul, Pi.mul_apply, Pi.mul_apply, Units.val_mul, map_mul]
    exact mul_mul_mul_comm _ _ _ _⟩

@[simp]
private theorem gluedSectionVal_mul (g h : UnitOneCocycle U) (V : X.Opens)
    (s : Γ(gluedModuleOfCocycle U g, V)) (t : Γ(gluedModuleOfCocycle U h, V)) (i : ι) :
    gluedSectionVal U (gluedSectionMul U g h V s t) i =
      gluedSectionVal U s i * gluedSectionVal U t i := rfl

private noncomputable def gluedTensorPresheafHom (g h : UnitOneCocycle U) :
    PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := X.sheaf.obj)
      (gluedModuleOfCocycle U g).val (gluedModuleOfCocycle U h).val ⟶
      (gluedModuleOfCocycle U (g * h)).val where
  app V := ModuleCat.MonoidalCategory.tensorLift (fun s t ↦ gluedSectionMul U g h V.unop s t)
    (fun _ _ _ ↦ gluedSection_ext U fun _ ↦ add_mul _ _ _)
    (fun _ _ _ ↦ gluedSection_ext U fun _ ↦ mul_assoc _ _ _)
    (fun _ _ _ ↦ gluedSection_ext U fun _ ↦ mul_add _ _ _)
    (fun _ _ _ ↦ gluedSection_ext U fun _ ↦ mul_left_comm _ _ _)
  naturality {V W} f := ModuleCat.MonoidalCategory.tensor_ext fun s t ↦
    gluedSection_ext U fun i ↦ by
      let s' : Γ(gluedModuleOfCocycle U g, V.unop) := s
      let t' : Γ(gluedModuleOfCocycle U h, V.unop) := t
      change gluedSectionVal U (gluedSectionMul U g h W.unop
        ((gluedModuleOfCocycle U g).presheaf.map f.unop.op s')
        ((gluedModuleOfCocycle U h).presheaf.map f.unop.op t')) i =
        gluedSectionVal U ((gluedModuleOfCocycle U (g * h)).presheaf.map f.unop.op
          (gluedSectionMul U g h V.unop s' t')) i
      simp only [gluedSectionVal_mul, gluedSectionVal_map, map_mul]

/-- Canonical isomorphism `𝓛_g ⊗ 𝓛_h ≅ 𝓛_{g * h}` for `1`-cocycles `g, h` on an open cover `U`. -/
noncomputable def gluedInvertibleSheafTensorIso (hU : IsOpenCover U) (g h : UnitOneCocycle U) :
    (InvertibleSheaf.tensorProduct (gluedInvertibleSheaf U hU g)
      (gluedInvertibleSheaf U hU h)).obj ≅
      (gluedInvertibleSheaf U hU (g * h)).obj := by
  let P := PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := X.sheaf.obj)
    (gluedModuleOfCocycle U g).val (gluedModuleOfCocycle U h).val
  let F := PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)
  let adj := PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)
  let eTensor : (InvertibleSheaf.tensorProduct (gluedInvertibleSheaf U hU g)
      (gluedInvertibleSheaf U hU h)).obj ≅ F.obj P :=
    eqToIso (InvertibleSheaf.tensorProduct_obj _ _) ≪≫
      TauCeti.SheafOfModules.tensorProductIso X.sheaf
        (gluedModuleOfCocycle U g) (gluedModuleOfCocycle U h)
  let ψ : @Quiver.Hom X.Modules _ (F.obj P) (gluedModuleOfCocycle U (g * h)) :=
    ⟨(F.map (gluedTensorPresheafHom U g h) ≫
      (TauCeti.SheafOfModules.sheafificationIso X.ringCatSheaf
        (gluedModuleOfCocycle U (g * h))).hom).val⟩
  let φ : (InvertibleSheaf.tensorProduct (gluedInvertibleSheaf U hU g)
      (gluedInvertibleSheaf U hU h)).obj ⟶ gluedModuleOfCocycle U (g * h) := eTensor.hom ≫ ψ
  have hL := (InvertibleSheaf.tensorProduct (gluedInvertibleSheaf U hU g)
    (gluedInvertibleSheaf U hU h)).property
  have hIso : IsIso φ := @Scheme.Modules.isIso_of_forall_exists_bijective_smul X _ _ hL φ fun x ↦ by
    obtain ⟨k, hxk⟩ := hU.exists_mem x
    let raw_k :=
      (adj.unit.app P).app (op (U k)) (gluedBasisSection U g k ⊗ₜ gluedBasisSection U h k)
    let pure_k : Γ((InvertibleSheaf.tensorProduct (gluedInvertibleSheaf U hU g)
        (gluedInvertibleSheaf U hU h)).obj, U k) := eTensor.inv.app (U k) raw_k
    refine ⟨U k, hxk, pure_k, fun W f ↦ ?_⟩
    have hunit : adj.unit.app P ≫
        (SheafOfModules.forget X.ringCatSheaf ⋙
          PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)).map
          (F.map (gluedTensorPresheafHom U g h) ≫
            (TauCeti.SheafOfModules.sheafificationIso X.ringCatSheaf
              (gluedModuleOfCocycle U (g * h))).hom) =
        gluedTensorPresheafHom U g h :=
      (adj.unit_comp_map_eq_iff _ _).mpr <|
        congrArg (fun α ↦ F.map (gluedTensorPresheafHom U g h) ≫ α)
          (TauCeti.SheafOfModules.sheafificationIso_hom X.ringCatSheaf
            (gluedModuleOfCocycle U (g * h)))
    have happ : φ.app (U k) pure_k = gluedBasisSection U (g * h) k := by
      have hk := congrArg (fun α ↦ α.app (op (U k))
        (gluedBasisSection U g k ⊗ₜ gluedBasisSection U h k)) hunit
      have hev : eTensor.hom.app (U k) (eTensor.inv.app (U k) raw_k) = raw_k :=
        ConcreteCategory.congr_hom
          ((Scheme.Modules.Hom.comp_app (U := U k) eTensor.inv eTensor.hom).symm.trans
            (congrArg (fun α ↦ Scheme.Modules.Hom.app α (U k)) eTensor.inv_hom_id)) raw_k
      have hmul : (gluedTensorPresheafHom U g h).app (op (U k))
          (gluedBasisSection U g k ⊗ₜ gluedBasisSection U h k) = gluedBasisSection U (g * h) k := by
        change gluedSectionMul U g h (U k) (gluedBasisSection U g k) (gluedBasisSection U h k) = _
        ext i; simp
      exact (congrArg (Scheme.Modules.Hom.app ψ (U k)) hev).trans (hk.trans hmul)
    rw [happ]; exact bijective_smul_gluedBasisSection U (g * h) k W f
  exact @asIso _ _ _ _ φ hIso

/-- Two glued invertible sheaves `𝓛_g, 𝓛_h` on an open cover `U` are isomorphic if and only if
`g` and `h` are cohomologous on `U`. -/
theorem nonempty_iso_gluedInvertibleSheaf_iff (hU : IsOpenCover U) (g h : UnitOneCocycle U) :
    Nonempty ((gluedInvertibleSheaf U hU g).obj ≅ (gluedInvertibleSheaf U hU h).obj) ↔
      IsUnitCohomologous U g h := by
  constructor
  · rintro ⟨e⟩
    have hex (k : ι) : ∃ u : Γ(X, U k)ˣ,
        e.inv.app (U k) (gluedBasisSection U h k) = (u : Γ(X, U k)) • gluedBasisSection U g k := by
      obtain ⟨r, hr⟩ := (bijective_smul_gluedBasisSection U g k (U k) (𝟙 (U k))).2
        (e.inv.app (U k) (gluedBasisSection U h k))
      obtain ⟨w, hw⟩ := (bijective_smul_gluedBasisSection U h k (U k) (𝟙 (U k))).2
        (e.hom.app (U k) (gluedBasisSection U g k))
      dsimp only at hr hw
      rw [op_id, (gluedModuleOfCocycle U g).presheaf.map_id, ConcreteCategory.id_apply] at hr
      rw [op_id, (gluedModuleOfCocycle U h).presheaf.map_id, ConcreteCategory.id_apply] at hw
      have hrw : r * w = 1 := (bijective_smul_gluedBasisSection U h k (U k) (𝟙 (U k))).1 <| by
        beta_reduce
        rw [op_id, (gluedModuleOfCocycle U h).presheaf.map_id, ConcreteCategory.id_apply,
          one_smul, mul_smul, hw, ← Scheme.Modules.Hom.app_smul, hr]
        have hid : e.inv.app (U k) ≫ e.hom.app (U k) = 𝟙 _ := by
          rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id, Scheme.Modules.Hom.id_app]
        exact ConcreteCategory.congr_hom hid (gluedBasisSection U h k)
      exact ⟨Units.mkOfMulEqOne r w hrw, hr.symm⟩
    choose u hu using hex
    refine ⟨u, fun i j ↦ Units.ext ?_⟩
    have hnat {V W : X.Opens} (f : W ⟶ V) (y : Γ(gluedModuleOfCocycle U h, V)) :
        e.inv.app W ((gluedModuleOfCocycle U h).presheaf.map f.op y) =
          (gluedModuleOfCocycle U g).presheaf.map f.op (e.inv.app V y) := by
      simpa only [Scheme.Modules.mapPresheaf_app, unop_op] using
        e.inv.mapPresheaf.naturality_apply f.op y
    have heq := congrArg (e.inv.app (U i ⊓ U j)) (map_gluedBasisSection_eq_smul U h i j)
    rw [Scheme.Modules.Hom.app_smul, hnat, hnat, hu i, hu j, Scheme.Modules.map_smul,
      Scheme.Modules.map_smul, map_gluedBasisSection_eq_smul U g i j, smul_smul, smul_smul] at heq
    have hinj := (bijective_smul_gluedBasisSection U g i (U i ⊓ U j) (homOfLE inf_le_left)).1
      heq.symm
    simp only [Units.val_mul, Scheme.resUnits_coe]
    exact (mul_comm _ _).trans (hinj.trans (mul_comm _ _))
  · rintro ⟨u, hu⟩
    let φ : gluedModuleOfCocycle U h ⟶ gluedModuleOfCocycle U g :=
      liftToGluedModule U g
        (fun V s i ↦ (Scheme.resUnits (inf_le_right : V ⊓ U i ≤ U i) (u i) : Γ(X, V ⊓ U i)) *
          gluedSectionVal U s i)
        (fun _ _ _ _ ↦ mul_add _ _ _)
        (fun _ _ _ _ ↦ by rw [gluedSectionVal_smul]; exact mul_left_comm _ _ _)
        (fun _ _ _ ↦ by
          rw [gluedSectionVal_map, map_mul, ← Scheme.resUnits_coe, Scheme.resUnits_resUnits])
        (fun V s i j ↦ by
          rw [map_mul, gluedSectionVal_overlap U s i j, ← Scheme.resUnits_coe,
            Scheme.resUnits_resUnits]
          have hij := resUnits_coe_congr
            (inf_le_inf inf_le_right le_rfl : (V ⊓ U i) ⊓ U j ≤ U i ⊓ U j) (hu i j)
          simp only [map_mul, Units.val_mul, Scheme.resUnits_resUnits] at hij
          rw [← Scheme.resUnits_coe, ← mul_assoc, hij, mul_assoc, map_mul, ← Scheme.resUnits_coe,
            ← Scheme.resUnits_coe, Scheme.resUnits_resUnits])
    have := isInvertible_gluedModuleOfCocycle U hU h
    have hIso : IsIso φ := Scheme.Modules.isIso_of_forall_exists_bijective_smul φ fun x ↦ by
      obtain ⟨k, hxk⟩ := hU.exists_mem x
      refine ⟨U k, hxk, (((u k)⁻¹ : Γ(X, U k)ˣ) : Γ(X, U k)) • gluedBasisSection U h k,
        fun W f ↦ ?_⟩
      have hk : φ.app (U k) ((((u k)⁻¹ : Γ(X, U k)ˣ) : Γ(X, U k)) • gluedBasisSection U h k) =
          gluedBasisSection U g k := by
        refine gluedSection_ext U fun i ↦
          (gluedSectionVal_liftToGluedModule_app U g _ _ _ _ _ (U k) _ i).trans ?_
        rw [gluedSectionVal_smul, gluedSectionVal_gluedBasisSection, ← Scheme.resUnits_coe]
        rw [← Units.val_mul, ← Units.val_mul]
        refine congrArg Units.val ?_
        have hik := congrArg (Scheme.resUnits (le_of_eq (inf_comm (U k) (U i)))) (hu i k)
        simp only [map_mul, Scheme.resUnits_resUnits] at hik
        rw [mul_left_comm, hik, mul_comm (Scheme.resUnits _ (g.1 i k)), map_inv,
          inv_mul_cancel_left]
      rw [hk]; exact bijective_smul_gluedBasisSection U g k W f
    exact ⟨(@asIso _ _ _ _ φ hIso).symm⟩

/-- Refinement of open covers preserves the glued invertible sheaf up to canonical isomorphism. -/
noncomputable def gluedInvertibleSheafPullbackIso {κ : Type u} {V : κ → X.Opens}
    (hU : IsOpenCover U) (hV : IsOpenCover V)
    (φ : FormalCoproduct.mk κ V ⟶ FormalCoproduct.mk ι U) (g : UnitOneCocycle U) :
    (gluedInvertibleSheaf U hU g).obj ≅
      (gluedInvertibleSheaf V hV (UnitOneCocycle.pullbackHom φ g)).obj := by
  let ψ : gluedModuleOfCocycle U g ⟶ gluedModuleOfCocycle V (UnitOneCocycle.pullbackHom φ g) :=
    liftToGluedModule V (UnitOneCocycle.pullbackHom φ g)
      (fun W s k ↦ X.presheaf.map (homOfLE (inf_le_inf_left W (φ.φ k).le)).op
        (gluedSectionVal U s (φ.f k)))
      (fun _ _ _ _ ↦ map_add _ _ _)
      (fun _ _ _ _ ↦ by
        rw [gluedSectionVal_smul, map_mul, ← CommRingCat.comp_apply, ← X.presheaf.map_comp]; rfl)
      (fun _ _ _ ↦ by
        rw [gluedSectionVal_map, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
          ← X.presheaf.map_comp, ← X.presheaf.map_comp]; rfl)
      (fun W s k l ↦ by
        have hov := congrArg
          (X.presheaf.map (homOfLE (inf_le_inf (inf_le_inf_left W (φ.φ k).le) (φ.φ l).le)).op)
          (gluedSectionVal_overlap U s (φ.f k) (φ.f l))
        rw [map_mul] at hov
        simpa only [UnitOneCocycle.pullbackHom_apply_coe, Scheme.resUnits_coe,
          ← CommRingCat.comp_apply, ← X.presheaf.map_comp, ← op_comp, homOfLE_comp] using hov)
  have := isInvertible_gluedModuleOfCocycle U hU g
  have hIso : IsIso ψ := Scheme.Modules.isIso_of_forall_exists_bijective_smul ψ fun x ↦ by
    obtain ⟨k, hxk⟩ := hV.exists_mem x
    let s_k := (gluedModuleOfCocycle U g).presheaf.map (φ.φ k).op (gluedBasisSection U g (φ.f k))
    refine ⟨V k, hxk, s_k, fun W f ↦ ?_⟩
    have hk : ψ.app (V k) s_k = gluedBasisSection V (UnitOneCocycle.pullbackHom φ g) k := by
      refine gluedSection_ext V fun l ↦
        (gluedSectionVal_liftToGluedModule_app V _ _ _ _ _ _ (V k) s_k l).trans ?_
      dsimp only [s_k]
      rw [gluedSectionVal_map, gluedSectionVal_gluedBasisSection,
        gluedSectionVal_gluedBasisSection]
      simp only [UnitOneCocycle.pullbackHom_apply_coe, ← Scheme.resUnits_coe,
        Scheme.resUnits_resUnits]
    rw [hk]; exact bijective_smul_gluedBasisSection V (UnitOneCocycle.pullbackHom φ g) k W f
  exact @asIso _ _ _ _ ψ hIso

end Gluing

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- On the single-member cover `PUnit → {⊤}`, `CoverUnitCechH1` is a subsingleton. -/
theorem subsingleton_coverUnitCechH1_top (X : Scheme.{u}) :
    Subsingleton (CoverUnitCechH1 (fun _ : PUnit.{u + 1} ↦ (⊤ : X.Opens))) :=
  ⟨fun a b ↦ QuotientGroup.induction_on a fun g ↦ QuotientGroup.induction_on b fun h ↦ by
    have hg : g = 1 := Subtype.ext <| funext₂ fun ⟨⟩ ⟨⟩ ↦ UnitOneCocycle.apply_self g PUnit.unit
    have hh : h = 1 := Subtype.ext <| funext₂ fun ⟨⟩ ⟨⟩ ↦ UnitOneCocycle.apply_self h PUnit.unit
    rw [hg, hh]⟩

private noncomputable def evalIntOfTopLe {W : (Spec (.of ℤ)).Opens} (hW : ⊤ ≤ W) :
    Γ(Spec (.of ℤ), W) →+* ℤ :=
  ((Spec (.of ℤ)).presheaf.map (homOfLE hW).op ≫ (Scheme.ΓSpecIso (.of ℤ)).hom).hom

private theorem neg_one_ne_one_specInt {W : (Spec (.of ℤ)).Opens} (hW : ⊤ ≤ W) :
    (-1 : Γ(Spec (.of ℤ), W)) ≠ 1 := by
  intro h
  have hZ := congrArg (evalIntOfTopLe hW) h
  rw [map_neg, map_one] at hZ
  exact (by decide : (-1 : ℤ) ≠ 1) hZ

private theorem one_ne_zero_specInt {W : (Spec (.of ℤ)).Opens} (hW : ⊤ ≤ W) :
    (1 : Γ(Spec (.of ℤ), W)) ≠ 0 := by
  intro h
  have hZ := congrArg (evalIntOfTopLe hW) h
  rw [map_one, map_zero] at hZ
  exact (by decide : (1 : ℤ) ≠ 0) hZ

/-- Positive non-vacuity witness: the constant unit tuple `1` lies in `unitOneCocycleSubgroup`
for the two-member cover `fun _ : Bool ↦ ⊤` of `Spec (.of ℤ)`. -/
theorem one_mem_unitOneCocycleSubgroup_specInt :
    (1 : ∀ _ _ : Bool, Γ(Spec (.of ℤ), (⊤ : (Spec (.of ℤ)).Opens) ⊓ ⊤)ˣ) ∈
      unitOneCocycleSubgroup (fun _ : Bool ↦ (⊤ : (Spec (.of ℤ)).Opens)) :=
  one_mem _

/-- Negative non-tautology witness: a concrete tuple with `(false, false)` entry `-1` does not lie
in `unitOneCocycleSubgroup` on `Spec (.of ℤ)`, since `-1 ≠ 1` in `ℤ` violates `g_{ii} = 1`. -/
theorem neg_one_notMem_unitOneCocycleSubgroup_specInt :
    (fun _ _ : Bool ↦ (-1 : Γ(Spec (.of ℤ), (⊤ : (Spec (.of ℤ)).Opens) ⊓ ⊤)ˣ)) ∉
      unitOneCocycleSubgroup (fun _ : Bool ↦ (⊤ : (Spec (.of ℤ)).Opens)) := by
  intro hmem
  have hself := UnitOneCocycle.apply_self
    (U := fun _ : Bool ↦ (⊤ : (Spec (.of ℤ)).Opens)) ⟨_, hmem⟩ false
  exact neg_one_ne_one_specInt (le_inf le_rfl le_rfl) (congrArg Units.val hself)

/-- Positive nontrivial witness for `unitCoboundaryHom` and `IsUnitCohomologous`: on
`Spec (.of ℤ)` with `U = fun _ : Bool ↦ ⊤`, the coboundary of `(true ↦ -1, false ↦ 1)` is
distinct from `1` and cohomologous to `1`. -/
theorem unitCoboundaryHom_ne_one_and_isUnitCohomologous_specInt :
    unitCoboundaryHom (fun _ : Bool ↦ (⊤ : (Spec (.of ℤ)).Opens))
        (fun b ↦ if b then -1 else 1) ≠ 1 ∧
      IsUnitCohomologous (fun _ : Bool ↦ (⊤ : (Spec (.of ℤ)).Opens))
        (unitCoboundaryHom (fun _ : Bool ↦ (⊤ : (Spec (.of ℤ)).Opens))
          (fun b ↦ if b then -1 else 1)) 1 := by
  refine ⟨fun h ↦ ?_, (isUnitCohomologous_one_iff _).mpr (MonoidHom.mem_range.mpr ⟨_, rfl⟩)⟩
  have htf := congrArg (fun g : UnitOneCocycle _ ↦ (g.1 true false).val) h
  simp only [unitCoboundaryHom_apply_coe, ↓reduceIte, Bool.false_eq_true, map_one, inv_one,
    mul_one, Scheme.resUnits_coe, Units.val_neg, Units.val_one, map_neg, Subgroup.coe_one,
    Pi.one_apply] at htf
  exact neg_one_ne_one_specInt (le_inf le_rfl le_rfl) htf

/-- Positive non-vacuity witness: the constant tuple `(1, 1)` satisfies
`IsCocycleSectionTuple` for the trivial cocycle `1` on `Spec (.of ℤ)`. -/
theorem isCocycleSectionTuple_one_const_one_specInt :
    IsCocycleSectionTuple (fun _ : Bool ↦ (⊤ : (Spec (.of ℤ)).Opens)) 1
      (V := ⊤) (fun _ : Bool ↦ (1 : Γ(Spec (.of ℤ), ⊤ ⊓ ⊤))) := by
  intro i j
  simp only [Subgroup.coe_one, Pi.one_apply, Units.val_one, map_one, mul_one]

/-- Negative non-tautology witness: the tuple `(false ↦ 1, true ↦ 0)` does not satisfy
`IsCocycleSectionTuple` for the trivial cocycle `1` on `Spec (.of ℤ)`. -/
theorem not_isCocycleSectionTuple_one_indicator_specInt :
    ¬ IsCocycleSectionTuple (fun _ : Bool ↦ (⊤ : (Spec (.of ℤ)).Opens)) 1
      (V := ⊤) (fun b : Bool ↦ if b then (0 : Γ(Spec (.of ℤ), ⊤ ⊓ ⊤)) else 1) := by
  intro h
  have hft := h false true
  simp only [Bool.false_eq_true, ↓reduceIte, Subgroup.coe_one, Pi.one_apply, Units.val_one,
    map_one, map_zero, mul_zero] at hft
  exact one_ne_zero_specInt (le_inf (le_inf le_rfl le_rfl) le_rfl) hft

end Witnesses

end AlgebraicGeometry
