module

public import PaperLib.AlgebraicTopology.Equivariant.MackeyFunctor
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Bredon Coefficient Systems and the Linear Orbit Yoneda Lemma

This module defines contravariant and covariant Bredon coefficient systems on
`MulAction.OrbitCat G`, together with constant, representation-hom, and free representable orbit
presheaves. It establishes the representation fixed-point evaluation isomorphism
$\mathrm{Hom}_G(G / H, V) \simeq_R V^H$ intertwining orbit morphisms with group action, and
proves the $R$-linear orbit Yoneda isomorphism
$\mathrm{Hom}_{\mathrm{Orb}_G^{\mathrm{op}}}(R[\mathrm{Hom}_{\mathrm{Orb}_G}(-, H)], M)
\simeq_R M(H)$ with its bifunctorial naturality in both the coefficient presheaf $M$ and the orbit
object $H$.

## Main declarations

- `Representation.instDistribMulActionAsModule`, `Representation.instSMulCommClassAsModule`,
  `Representation.equivariantCosetHomLinearEquivFixed`,
  `Representation.equivariantCosetHomLinearEquivFixed_comp_eq`: $G$-action on `ρ.asModule` and
  representation fixed-point evaluation $\mathrm{Hom}_G(G / H, V) \simeq_R V^H$.
- `AlgebraicTopology.BredonContravariantCoeff`, `AlgebraicTopology.BredonCovariantCoeff`,
  `AlgebraicTopology.constBredonContravariantCoeff`, `AlgebraicTopology.constBredonCovariantCoeff`,
  `AlgebraicTopology.repEquivariantHomCoeff`: Bredon coefficient systems, constant coefficient
  systems, and representation-hom coefficient systems.
- `AlgebraicTopology.freeOrbitPresheaf`, `AlgebraicTopology.freeOrbitPresheafι`,
  `AlgebraicTopology.freeOrbitPresheafMap`, `AlgebraicTopology.orbitLinearYonedaEquiv`,
  `AlgebraicTopology.orbitLinearYonedaEquiv_naturality_coeff`,
  `AlgebraicTopology.orbitLinearYonedaEquiv_naturality_orbit`: free representable orbit presheaves
  and the $R$-linear orbit Yoneda isomorphism with covariant and contravariant naturality.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits Opposite

universe u v w

/-! ### 1. Representation Equivariant Coset Homomorphisms and Fixed-Point Identification -/

namespace Representation
section AsModuleAction
variable {R : Type v} [Semiring R] {G : Type u} [Group G]
  {V : Type w} [AddCommMonoid V] [Module R V]

/-- Distributive `G`-action on `ρ.asModule` induced by `ρ : Representation R G V`. -/
scoped instance instDistribMulActionAsModule (ρ : Representation R G V) :
    DistribMulAction G ρ.asModule where
  smul g v := ρ.asModuleEquiv.symm (ρ g (ρ.asModuleEquiv v))
  one_smul v := by
    change ρ.asModuleEquiv.symm (ρ 1 (ρ.asModuleEquiv v)) = v
    rw [map_one, one_apply_eq_self, LinearEquiv.symm_apply_apply]
  mul_smul g₁ g₂ v := by
    change ρ.asModuleEquiv.symm (ρ (g₁ * g₂) (ρ.asModuleEquiv v)) =
      ρ.asModuleEquiv.symm (ρ g₁ (ρ.asModuleEquiv (ρ.asModuleEquiv.symm (ρ g₂ _))))
    rw [LinearEquiv.apply_symm_apply, map_mul, mul_apply_eq_comp]
  smul_zero g := by
    change ρ.asModuleEquiv.symm (ρ g (ρ.asModuleEquiv 0)) = 0; rw [map_zero, map_zero, map_zero]
  smul_add g v₁ v₂ := by
    change ρ.asModuleEquiv.symm (ρ g (ρ.asModuleEquiv (v₁ + v₂))) =
      ρ.asModuleEquiv.symm (ρ g (ρ.asModuleEquiv v₁)) + ρ.asModuleEquiv.symm (ρ g _)
    rw [map_add, map_add, map_add]

/-- `ρ.asModuleEquiv` intertwines the `G`-action on `ρ.asModule` with `ρ`. -/
@[grind =] theorem asModuleEquiv_smul (ρ : Representation R G V) (g : G) (v : ρ.asModule) :
    ρ.asModuleEquiv (g • v) = ρ g (ρ.asModuleEquiv v) := ρ.asModuleEquiv.apply_symm_apply _

/-- Commutativity of the `G`-action and `R`-scalar action on `ρ.asModule`. -/
scoped instance instSMulCommClassAsModule (ρ : Representation R G V) :
    SMulCommClass G R ρ.asModule where
  smul_comm g r v := ρ.asModuleEquiv.injective <| by
    rw [asModuleEquiv_smul, map_smul, LinearMap.map_smul, map_smul, asModuleEquiv_smul]

/-- Evaluating `φ : (G ⧸ H) →[G] ρ.asModule` at `1 H` lands in `ρ.subgroupFixedSubmodule H`. -/
theorem apply_one_mem_subgroupFixedSubmodule {ρ : Representation R G V} {H : Subgroup G}
    (φ : (G ⧸ H) →[G] ρ.asModule) :
    ρ.asModuleEquiv (φ ((1 : G) : G ⧸ H)) ∈ ρ.subgroupFixedSubmodule H := by
  rw [mem_subgroupFixedSubmodule_iff]; intro h hh
  have hc : h • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
    change ((h * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H); rw [mul_one]
    exact QuotientGroup.eq.mpr (by simpa using hh)
  rw [← asModuleEquiv_smul, ← map_smul φ, hc]

/-- Representation fixed-point evaluation isomorphism `((G ⧸ H) →[G] ρ.asModule) ≃ₗ[R] V^H`. -/
def equivariantCosetHomLinearEquivFixed (ρ : Representation R G V) (H : Subgroup G) :
    ((G ⧸ H) →[G] ρ.asModule) ≃ₗ[R] ρ.subgroupFixedSubmodule H where
  toFun φ := ⟨ρ.asModuleEquiv (φ ((1 : G) : G ⧸ H)), apply_one_mem_subgroupFixedSubmodule φ⟩
  map_add' _ _ := Subtype.ext (map_add ρ.asModuleEquiv _ _)
  map_smul' r _ := Subtype.ext (map_smul ρ.asModuleEquiv r _)
  invFun v :=
    { toFun := fun q ↦ Quotient.liftOn' q (fun g : G ↦ ρ.asModuleEquiv.symm (ρ g v.1))
        fun g₁ g₂ hrel ↦ ρ.asModuleEquiv.injective <| by
          have hf : ρ (g₁⁻¹ * g₂) v.1 = v.1 :=
            v.2 (g₁⁻¹ * g₂) (QuotientGroup.leftRel_apply.mp hrel)
          simp only [LinearEquiv.apply_symm_apply]
          calc ρ g₁ v.1 = (ρ g₁ * ρ (g₁⁻¹ * g₂)) v.1 := by rw [mul_apply_eq_comp, hf]
            _ = ρ g₂ v.1 := by rw [← map_mul, mul_inv_cancel_left]
      map_smul' := fun g q ↦ QuotientGroup.induction_on q fun x ↦ ρ.asModuleEquiv.injective <| by
        change ρ.asModuleEquiv (ρ.asModuleEquiv.symm (ρ (g * x) v.1)) =
          ρ.asModuleEquiv (g • ρ.asModuleEquiv.symm (ρ x v.1))
        rw [asModuleEquiv_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
          map_mul, mul_apply_eq_comp] }
  left_inv φ := by
    ext q; refine QuotientGroup.induction_on q fun g ↦ ρ.asModuleEquiv.injective ?_
    change ρ.asModuleEquiv (ρ.asModuleEquiv.symm (ρ g (ρ.asModuleEquiv (φ ((1 : G) : G ⧸ H))))) =
      ρ.asModuleEquiv (φ (g : G ⧸ H))
    have hc : g • ((1 : G) : G ⧸ H) = (g : G ⧸ H) := by
      change ((g * 1 : G) : G ⧸ H) = (g : G ⧸ H); rw [mul_one]
    rw [LinearEquiv.apply_symm_apply, ← asModuleEquiv_smul, ← map_smul φ, hc]
  right_inv v := Subtype.ext <| by
    change ρ.asModuleEquiv (ρ.asModuleEquiv.symm (ρ (1 : G) v.1)) = v.1
    rw [LinearEquiv.apply_symm_apply, map_one, one_apply_eq_self]

/-- Definitional formula for `equivariantCosetHomLinearEquivFixed` evaluating at `1 H`. -/
theorem equivariantCosetHomLinearEquivFixed_def (ρ : Representation R G V) (H : Subgroup G)
    (φ : (G ⧸ H) →[G] ρ.asModule) : ρ.equivariantCosetHomLinearEquivFixed H φ =
      ⟨ρ.asModuleEquiv (φ ((1 : G) : G ⧸ H)), apply_one_mem_subgroupFixedSubmodule φ⟩ := rfl

/-- Underlying vector of `equivariantCosetHomLinearEquivFixed ρ H φ` in `V`. -/
@[simp, grind =] theorem coe_equivariantCosetHomLinearEquivFixed_apply (ρ : Representation R G V)
    (H : Subgroup G) (φ : (G ⧸ H) →[G] ρ.asModule) :
    ((ρ.equivariantCosetHomLinearEquivFixed H φ : ρ.subgroupFixedSubmodule H) : V) =
      ρ.asModuleEquiv (φ ((1 : G) : G ⧸ H)) := rfl

/-- The inverse of `equivariantCosetHomLinearEquivFixed` sends `v ∈ V^H` to the map
`g H ↦ ρ g v`. -/
@[grind =] theorem equivariantCosetHomLinearEquivFixed_symm_apply_mk
    (ρ : Representation R G V) (H : Subgroup G) (v : ρ.subgroupFixedSubmodule H) (g : G) :
    ρ.asModuleEquiv ((ρ.equivariantCosetHomLinearEquivFixed H).symm v (g : G ⧸ H)) = ρ g v.1 :=
  ρ.asModuleEquiv.apply_symm_apply _

/-- Orbit-morphism intertwining identity: if `f (1 H) = g K`, then evaluating `φ.comp f` at `1 H`
acts on `φ (1 K) ∈ V^K` by `ρ g`. -/
theorem equivariantCosetHomLinearEquivFixed_comp_eq (ρ : Representation R G V) {H K : Subgroup G}
    (f : (G ⧸ H) →[G] (G ⧸ K)) {g : G} (hf : f ((1 : G) : G ⧸ H) = (g : G ⧸ K))
    (φ : (G ⧸ K) →[G] ρ.asModule) :
    ((ρ.equivariantCosetHomLinearEquivFixed H (φ.comp f) : ρ.subgroupFixedSubmodule H) : V) =
      ρ g (ρ.equivariantCosetHomLinearEquivFixed K φ : V) := by
  rw [coe_equivariantCosetHomLinearEquivFixed_apply,
    coe_equivariantCosetHomLinearEquivFixed_apply, MulActionHom.comp_apply, hf]
  have hc : (g : G ⧸ K) = g • ((1 : G) : G ⧸ K) := by
    change (g : G ⧸ K) = ((g * 1 : G) : G ⧸ K); rw [mul_one]
  rw [hc, map_smul φ, asModuleEquiv_smul]
end AsModuleAction
end Representation

/-! ### 2. Bredon Coefficient Systems and the Linear Orbit Yoneda Lemma -/

namespace AlgebraicTopology
open scoped Representation
section CoeffSystems
variable (R : Type v) [Ring R] (G : Type u) [Group G]

/-- Contravariant Bredon coefficient system `M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat R`. -/
abbrev BredonContravariantCoeff := (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{w} R

/-- Covariant Bredon coefficient system `N : MulAction.OrbitCat G ⥤ ModuleCat R`. -/
abbrev BredonCovariantCoeff := MulAction.OrbitCat G ⥤ ModuleCat.{w} R

variable {R} in
/-- The constant contravariant Bredon coefficient system sending every orbit to `A`. -/
def constBredonContravariantCoeff (A : ModuleCat.{w} R) :
    BredonContravariantCoeff.{u, v, w} R G := (Functor.const (MulAction.OrbitCat G)ᵒᵖ).obj A

variable {R G} in
/-- Definitional formula for `constBredonContravariantCoeff G A` as a constant functor. -/
theorem constBredonContravariantCoeff_def (A : ModuleCat.{w} R) :
    constBredonContravariantCoeff G A = (Functor.const (MulAction.OrbitCat G)ᵒᵖ).obj A := rfl

variable {R G} in
/-- Object value of `constBredonContravariantCoeff G A` at an orbit `H`. -/
@[simp, grind =] theorem constBredonContravariantCoeff_obj (A : ModuleCat.{w} R)
    (H : (MulAction.OrbitCat G)ᵒᵖ) : (constBredonContravariantCoeff G A).obj H = A := rfl

variable {R G} in
/-- Morphism action of `constBredonContravariantCoeff G A` is the identity on `A`. -/
@[simp, grind =] theorem constBredonContravariantCoeff_map (A : ModuleCat.{w} R)
    {H K : (MulAction.OrbitCat G)ᵒᵖ} (f : H ⟶ K) :
    (constBredonContravariantCoeff G A).map f = 𝟙 A := rfl

variable {R} in
/-- The constant covariant Bredon coefficient system sending every orbit to `A`. -/
def constBredonCovariantCoeff (A : ModuleCat.{w} R) :
    BredonCovariantCoeff.{u, v, w} R G := (Functor.const (MulAction.OrbitCat G)).obj A

variable {R G} in
/-- Definitional formula for `constBredonCovariantCoeff G A` as a constant functor. -/
theorem constBredonCovariantCoeff_def (A : ModuleCat.{w} R) :
    constBredonCovariantCoeff G A = (Functor.const (MulAction.OrbitCat G)).obj A := rfl

variable {R G} in
/-- Object value of `constBredonCovariantCoeff G A` at an orbit `H`. -/
@[simp, grind =] theorem constBredonCovariantCoeff_obj (A : ModuleCat.{w} R)
    (H : MulAction.OrbitCat G) : (constBredonCovariantCoeff G A).obj H = A := rfl

variable {R G} in
/-- Morphism action of `constBredonCovariantCoeff G A` is the identity on `A`. -/
@[simp, grind =] theorem constBredonCovariantCoeff_map (A : ModuleCat.{w} R)
    {H K : MulAction.OrbitCat G} (f : H ⟶ K) :
    (constBredonCovariantCoeff G A).map f = 𝟙 A := rfl

variable {R G} in
/-- Contravariant Bredon coefficient system `H ↦ ModuleCat.of R ((G ⧸ H) →[G] ρ.asModule)`
associated to `ρ : Representation R G V`, acting on orbit morphisms by precomposition. -/
def repEquivariantHomCoeff {V : Type w} [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{max u w} R where
  obj H := ModuleCat.of R ((G ⧸ H.unop.subgroup) →[G] ρ.asModule)
  map f := ModuleCat.ofHom
    { toFun := fun φ ↦ φ.comp f.unop
      map_add' := fun _ _ ↦ MulActionHom.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ MulActionHom.ext fun _ ↦ rfl }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ MulActionHom.ext fun _ ↦ rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ MulActionHom.ext fun _ ↦ rfl)

variable {R G} in
/-- Object formula for `repEquivariantHomCoeff ρ` at `op H`. -/
theorem repEquivariantHomCoeff_obj
    {V : Type w} [AddCommGroup V] [Module R V] (ρ : Representation R G V)
    (H : MulAction.OrbitCat G) : (repEquivariantHomCoeff ρ).obj (op H) =
      ModuleCat.of R ((G ⧸ H.subgroup) →[G] ρ.asModule) := rfl

variable {R G} in
/-- Morphism action of `repEquivariantHomCoeff ρ` on `f.op` acts by precomposition with `f`. -/
@[simp, grind =] theorem repEquivariantHomCoeff_map_apply
    {V : Type w} [AddCommGroup V] [Module R V] (ρ : Representation R G V)
    {H K : MulAction.OrbitCat G} (f : H ⟶ K) (φ : (G ⧸ K.subgroup) →[G] ρ.asModule) :
    ((repEquivariantHomCoeff ρ).map f.op).hom φ = φ.comp f := rfl
end CoeffSystems

section OrbitYoneda
variable (R : Type u) [CommRing R] {G : Type u} [Group G]

/-- The free representable orbit presheaf `R[Hom_{Orb_G}(-, H)] : (OrbitCat G)ᵒᵖ ⥤ ModuleCat R`. -/
def freeOrbitPresheaf (H : MulAction.OrbitCat G) :
    (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R where
  obj K := ∐ fun _ : K.unop ⟶ H ↦ ModuleCat.of R R
  map {K₁ _} u := Sigma.map' (fun f : K₁.unop ⟶ H ↦ u.unop ≫ f) fun _ ↦ 𝟙 (ModuleCat.of R R)
  map_id _ := by ext; simp only [unop_id, Category.id_comp, Sigma.ι_comp_map', Category.comp_id]
  map_comp _ _ := by
    ext; simp only [unop_comp, Category.assoc, Sigma.ι_comp_map', Sigma.ι_comp_map'_assoc,
      Category.id_comp]

/-- Object formula for `freeOrbitPresheaf R H` at `K : (MulAction.OrbitCat G)ᵒᵖ`. -/
theorem freeOrbitPresheaf_obj (H : MulAction.OrbitCat G) (K : (MulAction.OrbitCat G)ᵒᵖ) :
    (freeOrbitPresheaf R H).obj K = ∐ fun _ : K.unop ⟶ H ↦ ModuleCat.of R R := rfl

/-- Canonical `f`-th coproduct summand injection `R ⟶ (freeOrbitPresheaf R H).obj K`. -/
def freeOrbitPresheafι {H : MulAction.OrbitCat G} {K : (MulAction.OrbitCat G)ᵒᵖ}
    (f : K.unop ⟶ H) : ModuleCat.of R R ⟶ (freeOrbitPresheaf R H).obj K :=
  Sigma.ι (fun _ : K.unop ⟶ H ↦ ModuleCat.of R R) f

/-- Definitional formula for `freeOrbitPresheafι R f` as a coproduct inclusion `Sigma.ι`. -/
theorem freeOrbitPresheafι_def {H : MulAction.OrbitCat G} {K : (MulAction.OrbitCat G)ᵒᵖ}
    (f : K.unop ⟶ H) :
    freeOrbitPresheafι R f = Sigma.ι (fun _ : K.unop ⟶ H ↦ ModuleCat.of R R) f := rfl

/-- Action of `(freeOrbitPresheaf R H).map u` on the `f`-th summand injection
`freeOrbitPresheafι`. -/
@[reassoc (attr := simp), grind =]
theorem freeOrbitPresheafι_map {H : MulAction.OrbitCat G} {K₁ K₂ : (MulAction.OrbitCat G)ᵒᵖ}
    (u : K₁ ⟶ K₂) (f : K₁.unop ⟶ H) :
    freeOrbitPresheafι R f ≫ (freeOrbitPresheaf R H).map u = freeOrbitPresheafι R (u.unop ≫ f) := by
  dsimp only [freeOrbitPresheaf, freeOrbitPresheafι]; rw [Sigma.ι_comp_map', Category.id_comp]

/-- Covariant functoriality `freeOrbitPresheaf R H ⟶ freeOrbitPresheaf R H'` along `w : H ⟶ H'`. -/
def freeOrbitPresheafMap {H H' : MulAction.OrbitCat G} (w : H ⟶ H') :
    freeOrbitPresheaf R H ⟶ freeOrbitPresheaf R H' where
  app K := Sigma.map' (fun f : K.unop ⟶ H ↦ f ≫ w) fun _ ↦ 𝟙 (ModuleCat.of R R)
  naturality {_ _} _ := Limits.Sigma.hom_ext _ _ fun _ ↦ by
    dsimp only [freeOrbitPresheaf]
    simp only [Sigma.ι_comp_map'_assoc, Category.id_comp, Sigma.ι_comp_map', Category.assoc]

/-- Action of `(freeOrbitPresheafMap R w).app K` on the `f`-th summand injection
`freeOrbitPresheafι`. -/
@[reassoc (attr := simp), grind =]
theorem freeOrbitPresheafι_freeOrbitPresheafMap {H H' : MulAction.OrbitCat G} (w : H ⟶ H')
    {K : (MulAction.OrbitCat G)ᵒᵖ} (f : K.unop ⟶ H) :
    freeOrbitPresheafι R f ≫ (freeOrbitPresheafMap R w).app K = freeOrbitPresheafι R (f ≫ w) := by
  dsimp only [freeOrbitPresheaf, freeOrbitPresheafι, freeOrbitPresheafMap]
  rw [Sigma.ι_comp_map', Category.id_comp]

/-- The `R`-linear Yoneda isomorphism `Hom(R[Hom_{Orb_G}(-, H)], M) ≃ₗ[R] M(H)` on
`MulAction.OrbitCat G`, evaluating `η` at `1 ∈ R` in the `𝟙 H`-summand of component `op H`. -/
def orbitLinearYonedaEquiv (H : MulAction.OrbitCat G)
    (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R) :
    (freeOrbitPresheaf R H ⟶ M) ≃ₗ[R] M.obj (op H) where
  toFun η := (freeOrbitPresheafι R (K := op H) (𝟙 H) ≫ η.app (op H)).hom (1 : R)
  map_add' η₁ η₂ := by
    change (freeOrbitPresheafι R (K := op H) (𝟙 H) ≫
      (η₁.app (op H) + η₂.app (op H))).hom (1 : R) = _
    rw [Preadditive.comp_add, ModuleCat.hom_add, LinearMap.add_apply]
  map_smul' r η := by
    change (freeOrbitPresheafι R (K := op H) (𝟙 H) ≫ (r • η.app (op H))).hom (1 : R) = _
    rw [Linear.comp_smul, ModuleCat.hom_smul, LinearMap.smul_apply, RingHom.id_apply]
  invFun m :=
    { app := fun K ↦ Sigma.desc fun f : K.unop ⟶ H ↦
        ModuleCat.ofHom (LinearMap.toSpanSingleton R (M.obj K) ((M.map f.op).hom m))
      naturality := fun {_ _} u ↦ Limits.Sigma.hom_ext _ _ fun f ↦ by
        dsimp only [freeOrbitPresheaf]
        rw [Sigma.ι_comp_map'_assoc, Category.id_comp, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc]
        refine ModuleCat.hom_ext (LinearMap.ext fun r ↦ ?_)
        have hcomp : (u.unop ≫ f).op = f.op ≫ u := rfl
        rw [hcomp, M.map_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_comp,
          ModuleCat.hom_ofHom]
        simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, map_smul] }
  left_inv η := NatTrans.ext <| funext fun K ↦ Limits.Sigma.hom_ext _ _ fun f ↦ by
    have hmapf : freeOrbitPresheafι R (K := op H) (𝟙 H) ≫ (freeOrbitPresheaf R H).map f.op =
        freeOrbitPresheafι R f := by
      rw [freeOrbitPresheafι_map]; exact congrArg (freeOrbitPresheafι R) (Category.comp_id f)
    have heval : ((freeOrbitPresheafι R (K := op H) (𝟙 H) ≫ η.app (op H)) ≫ M.map f.op).hom
        (1 : R) = (freeOrbitPresheafι R f ≫ η.app K).hom (1 : R) := by
      rw [Category.assoc, ← η.naturality f.op, ← Category.assoc, hmapf]
    rw [ModuleCat.hom_comp, LinearMap.comp_apply] at heval
    change freeOrbitPresheafι R f ≫ _ = freeOrbitPresheafι R f ≫ η.app K
    have hdesc : freeOrbitPresheafι R f ≫ (Sigma.desc fun g : K.unop ⟶ H ↦ ModuleCat.ofHom
        (LinearMap.toSpanSingleton R (M.obj K) ((M.map g.op).hom
          ((freeOrbitPresheafι R (K := op H) (𝟙 H) ≫ η.app (op H)).hom (1 : R))))) =
        ModuleCat.ofHom (LinearMap.toSpanSingleton R (M.obj K)
          ((M.map f.op).hom ((freeOrbitPresheafι R (K := op H) (𝟙 H) ≫ η.app (op H)).hom
            (1 : R)))) := Sigma.ι_comp_desc _ f
    rw [hdesc]
    refine ModuleCat.hom_ext (LinearMap.ext fun r ↦ ?_)
    rw [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, heval]
    conv_rhs => rw [← mul_one r, ← smul_eq_mul, map_smul]
  right_inv m := by
    dsimp only [freeOrbitPresheaf, freeOrbitPresheafι]
    rw [Sigma.ι_comp_desc, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul,
      op_id, M.map_id, ModuleCat.hom_id, LinearMap.id_apply]

/-- Evaluation formula for `orbitLinearYonedaEquiv R H M` on a natural transformation `η`. -/
theorem orbitLinearYonedaEquiv_apply (H : MulAction.OrbitCat G)
    (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R) (η : freeOrbitPresheaf R H ⟶ M) :
    orbitLinearYonedaEquiv R H M η =
      (freeOrbitPresheafι R (K := op H) (𝟙 H) ≫ η.app (op H)).hom (1 : R) := rfl

/-- On the `f`-th summand of component `K`, `(orbitLinearYonedaEquiv R H M).symm m` sends `1` to
`(M.map f.op).hom m`. -/
@[reassoc (attr := simp), grind =]
theorem freeOrbitPresheafι_orbitLinearYonedaEquiv_symm_app
    (H : MulAction.OrbitCat G) (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R) (m : M.obj (op H))
    {K : (MulAction.OrbitCat G)ᵒᵖ} (f : K.unop ⟶ H) :
    freeOrbitPresheafι R f ≫ ((orbitLinearYonedaEquiv R H M).symm m).app K =
      ModuleCat.ofHom (LinearMap.toSpanSingleton R (M.obj K) ((M.map f.op).hom m)) :=
  Sigma.ι_comp_desc (fun g : K.unop ⟶ H ↦
    ModuleCat.ofHom (LinearMap.toSpanSingleton R (M.obj K) ((M.map g.op).hom m))) f

/-- Pointwise evaluation of `(orbitLinearYonedaEquiv R H M).symm m` on the `f`-th summand of
component `K`. -/
@[simp, grind =] theorem freeOrbitPresheafι_orbitLinearYonedaEquiv_symm_app_apply
    (H : MulAction.OrbitCat G) (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R) (m : M.obj (op H))
    {K : (MulAction.OrbitCat G)ᵒᵖ} (f : K.unop ⟶ H) (r : R) :
    (((orbitLinearYonedaEquiv R H M).symm m).app K).hom ((freeOrbitPresheafι R f).hom r) =
      r • (M.map f.op).hom m := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    freeOrbitPresheafι_orbitLinearYonedaEquiv_symm_app, ModuleCat.hom_ofHom,
    LinearMap.toSpanSingleton_apply]

/-- Covariant naturality of `orbitLinearYonedaEquiv` in the coefficient presheaf `M`. -/
theorem orbitLinearYonedaEquiv_naturality_coeff (H : MulAction.OrbitCat G)
    {M M' : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R} (θ : M ⟶ M')
    (η : freeOrbitPresheaf R H ⟶ M) :
    orbitLinearYonedaEquiv R H M' (η ≫ θ) =
      (θ.app (op H)).hom (orbitLinearYonedaEquiv R H M η) := by
  rw [orbitLinearYonedaEquiv_apply, orbitLinearYonedaEquiv_apply, NatTrans.comp_app,
    ← Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- Contravariant naturality of `orbitLinearYonedaEquiv` along an orbit morphism `w : H ⟶ H'`. -/
theorem orbitLinearYonedaEquiv_naturality_orbit {H H' : MulAction.OrbitCat G} (w : H ⟶ H')
    (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R) (η : freeOrbitPresheaf R H' ⟶ M) :
    orbitLinearYonedaEquiv R H M (freeOrbitPresheafMap R w ≫ η) =
      (M.map w.op).hom (orbitLinearYonedaEquiv R H' M η) := by
  rw [orbitLinearYonedaEquiv_apply, orbitLinearYonedaEquiv_apply, NatTrans.comp_app,
    freeOrbitPresheafι_freeOrbitPresheafMap_assoc, Category.id_comp]
  have hmapw : freeOrbitPresheafι R (K := op H') (𝟙 H') ≫ (freeOrbitPresheaf R H').map w.op =
      freeOrbitPresheafι R (K := op H) w := by
    rw [freeOrbitPresheafι_map]; exact congrArg (freeOrbitPresheafι R) (Category.comp_id w)
  have hnat : freeOrbitPresheafι R (K := op H) w ≫ η.app (op H) =
      (freeOrbitPresheafι R (K := op H') (𝟙 H') ≫ η.app (op H')) ≫ M.map w.op := by
    rw [Category.assoc, ← η.naturality w.op, ← Category.assoc, hmapw]
  rw [hnat, ModuleCat.hom_comp, LinearMap.comp_apply]
end OrbitYoneda
end AlgebraicTopology
