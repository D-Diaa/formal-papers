module

public import PaperLib.AlgebraicTopology.LocalCoefficient.GlobalSection.CohomologyZero
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.AlgebraicTopology.LocalCoefficient.Representation

/-!
# Path-Connected Monodromy Invariants and Constant-System Witnesses

For a ring $R$, a topological space $X$, and a local coefficient system
$L : \Pi_1(X) \to \mathsf{Mod}_R$, this module defines basepoint monodromy invariants
$L(x)^{\pi_1(X, x)}$, proves the path-connected identifications
$H^0(X; L) \cong \Gamma(X, L) \cong L(x)^{\pi_1(X, x)}$ over both general and commutative rings,
specializes to constant local systems, and provides non-vacuity and non-parallel witnesses on
$\mathbb{R}$.

## Main declarations

- `TauCeti.LocalCoefficientSystem.monodromyInvariants`,
  `TauCeti.LocalCoefficientSystem.monodromyInvariantsMap`,
  `TauCeti.LocalCoefficientSystem.parallelSectionsEquivMonodromyInvariants`,
  `TauCeti.LocalCoefficientSystem.cohomologyZeroIsoMonodromyInvariants`: basepoint monodromy
  invariants and path-connected identifications over an arbitrary ring $R$.
- `TauCeti.LocalCoefficientSystem.parallelSectionsConstantEquiv`,
  `TauCeti.LocalCoefficientSystem.cohomologyZeroConstantIso`: constant-system specializations
  $\Gamma(X, \underline{M}) \simeq_R M$ and $H^0(X; \underline{M}) \cong M$ on path-connected
  spaces.
- `TauCeti.LocalCoefficientSystem.monodromyInvariants_eq_invariants`,
  `TauCeti.LocalCoefficientSystem.parallelSectionsEquivInvariants`,
  `TauCeti.LocalCoefficientSystem.cohomologyZeroIsoInvariants`: comparison with Mathlib's
  `Representation.invariants` and `Rep.invariantsFunctor` over a commutative ring $R$.
- `TauCeti.LocalCoefficientSystem.instNontrivialParallelSectionsConstantRealInt`,
  `TauCeti.LocalCoefficientSystem.instNontrivialCohomologyZeroConstantRealInt`,
  `TauCeti.LocalCoefficientSystem.exists_not_mem_parallelSections_constant_real_int`: non-vacuity
  and non-parallel witnesses on $\mathbb{R}$.
-/

public section

noncomputable section

open CategoryTheory

universe u v w

namespace TauCeti.LocalCoefficientSystem

/-! ### Path-connected monodromy invariants and constant-system specializations -/

section MonodromyInvariantsRing

variable {R : Type u} [Ring R] {X : TopCat.{v}}

/-- The $R$-submodule $L(x)^{\pi_1(X, x)} \subseteq L(x)$ of basepoint monodromy invariants of a
local coefficient system $L$ at $x \in X$, defined over an arbitrary ring $R$. -/
def monodromyInvariants (L : LocalCoefficientSystem.{u, v, w} R X) (x : X) :
    Submodule R (L.obj (FundamentalGroupoid.mk x)) where
  carrier := Set.ofPred fun v ↦ ∀ g : FundamentalGroup X x, monodromyRepresentation L x g v = v
  zero_mem' _ := map_zero _
  add_mem' hv hw g := by rw [map_add, hv g, hw g]
  smul_mem' r v hv g := by rw [map_smul, hv g]

/-- Defining carrier equation for `monodromyInvariants`. -/
theorem monodromyInvariants_def (L : LocalCoefficientSystem.{u, v, w} R X) (x : X) :
    (monodromyInvariants L x : Set (L.obj (FundamentalGroupoid.mk x))) =
      {v | ∀ g : FundamentalGroup X x, monodromyRepresentation L x g v = v} := by rfl

/-- Membership characterization for `monodromyInvariants L x`: a fibre vector is invariant iff
fixed by `monodromyRepresentation L x g` for every loop class `g`. -/
@[simp, grind =]
theorem mem_monodromyInvariants_iff {L : LocalCoefficientSystem.{u, v, w} R X} {x : X}
    {v : L.obj (FundamentalGroupoid.mk x)} :
    v ∈ monodromyInvariants L x ↔
      ∀ g : FundamentalGroup X x, monodromyRepresentation L x g v = v := by rfl

/-- Covariant $R$-linear map $L(x)^{\pi_1(X, x)} \to K(x)^{\pi_1(X, x)}$ induced by a morphism
$\eta : L \to K$ of local coefficient systems. -/
def monodromyInvariantsMap {L K : LocalCoefficientSystem.{u, v, w} R X} (η : L ⟶ K) (x : X) :
    monodromyInvariants L x →ₗ[R] monodromyInvariants K x where
  toFun v := ⟨η.app (FundamentalGroupoid.mk x) v.1, fun g ↦ by
    have h := (monodromyMap η x).isIntertwining' g
    have hv := congrArg (fun f ↦ f v.1) h
    simpa [v.2 g] using hv.symm⟩
  map_add' u v := Subtype.ext (map_add (η.app (FundamentalGroupoid.mk x)).hom u.1 v.1)
  map_smul' r v := Subtype.ext (map_smul (η.app (FundamentalGroupoid.mk x)).hom r v.1)

/-- Coercing `monodromyInvariantsMap η x v` to the fibre `K(x)` returns
`η.app (FundamentalGroupoid.mk x) v.1`. -/
@[simp] theorem monodromyInvariantsMap_apply_coe {L K : LocalCoefficientSystem.{u, v, w} R X}
    (η : L ⟶ K) (x : X) (v : monodromyInvariants L x) :
    (monodromyInvariantsMap η x v : K.obj (FundamentalGroupoid.mk x)) =
      η.app (FundamentalGroupoid.mk x) v.1 := by rfl

section PathConnected

variable [PathConnectedSpace X]

private lemma parallel_of_mem_monodromyInvariants (L : LocalCoefficientSystem.{u, v, w} R X)
    (x : X) {v : L.obj (FundamentalGroupoid.mk x)}
    (hv : ∀ g : FundamentalGroup X x, monodromyRepresentation L x g v = v) :
    (fun y : X ↦ transport L (pathFromBase x (FundamentalGroupoid.mk y)) v) ∈
      parallelSections L := by
  rw [mem_parallelSections_iff]
  intro y z q
  dsimp only
  let loop : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x :=
    pathFromBase x (FundamentalGroupoid.mk y) ≫ q ≫
      inv (pathFromBase x (FundamentalGroupoid.mk z))
  have hloop : L.map loop v = v := hv (FundamentalGroup.fromArrow loop)
  have hcomp : pathFromBase x (FundamentalGroupoid.mk y) ≫ q =
      loop ≫ pathFromBase x (FundamentalGroupoid.mk z) := by
    simp [loop]
  rw [transport_apply, transport_apply, transport_apply, ← L.map_comp_apply, hcomp,
    L.map_comp_apply, hloop]

/-- On a path-connected space $X$ with basepoint $x \in X$, evaluation $\mathrm{ev}_x$ restricts to
an $R$-linear isomorphism $\Gamma(X, L) \simeq_R L(x)^{\pi_1(X, x)}$. -/
def parallelSectionsEquivMonodromyInvariants (L : LocalCoefficientSystem.{u, v, w} R X) (x : X) :
    parallelSections L ≃ₗ[R] monodromyInvariants L x where
  toFun s := ⟨s.1 x, fun g ↦ by
    rw [monodromyRepresentation_apply, ← transport_apply]
    exact mem_parallelSections_iff.1 s.2 g.asHom⟩
  invFun v := ⟨fun y ↦ transport L (pathFromBase x (FundamentalGroupoid.mk y)) v.1,
    parallel_of_mem_monodromyInvariants L x v.2⟩
  left_inv s := by
    ext y
    exact mem_parallelSections_iff.1 s.2 (pathFromBase x (FundamentalGroupoid.mk y))
  right_inv v := by
    apply Subtype.ext
    change transport L (pathFromBase x (FundamentalGroupoid.mk x)) v.1 = v.1
    rw [pathFromBase_mk, transport_apply, L.map_id_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Defining evaluation formula for `parallelSectionsEquivMonodromyInvariants`. -/
@[simp, grind =]
theorem parallelSectionsEquivMonodromyInvariants_apply_coe
    (L : LocalCoefficientSystem.{u, v, w} R X) (x : X) (s : parallelSections L) :
    (parallelSectionsEquivMonodromyInvariants L x s : L.obj (FundamentalGroupoid.mk x)) =
      s.1 x := by rfl

/-- The inverse of `parallelSectionsEquivMonodromyInvariants L x` transports `v` from `x` to `y`
along `pathFromBase x (FundamentalGroupoid.mk y)`. -/
@[simp] theorem parallelSectionsEquivMonodromyInvariants_symm_apply
    (L : LocalCoefficientSystem.{u, v, w} R X) (x : X) (v : monodromyInvariants L x) (y : X) :
    ((parallelSectionsEquivMonodromyInvariants L x).symm v).1 y =
      transport L (pathFromBase x (FundamentalGroupoid.mk y)) v.1 := by rfl

/-- Naturality of `parallelSectionsEquivMonodromyInvariants` with respect to morphisms of local
coefficient systems. -/
theorem parallelSectionsEquivMonodromyInvariants_naturality
    {L K : LocalCoefficientSystem.{u, v, w} R X} (η : L ⟶ K) (x : X) (s : parallelSections L) :
    parallelSectionsEquivMonodromyInvariants K x (parallelSectionsMap η s) =
      monodromyInvariantsMap η x (parallelSectionsEquivMonodromyInvariants L x s) := by
  apply Subtype.ext
  exact parallelSectionsMap_apply η s x

/-- On a path-connected space $X$, zeroth direct singular cohomology $H^0(X; L)$ is canonically
isomorphic to the basepoint monodromy invariants $L(x)^{\pi_1(X, x)}$ over any ring $R$. -/
def cohomologyZeroIsoMonodromyInvariants (L : LocalCoefficientSystem.{u, v, max v w} R X)
    (x : X) :
    cohomology L 0 ≅ ModuleCat.of R (monodromyInvariants L x) :=
  cohomologyZeroIsoParallelSections L ≪≫
    (parallelSectionsEquivMonodromyInvariants L x).toModuleIso

/-- Composing `(cohomologyZeroIsoMonodromyInvariants L x).hom` with the submodule inclusion
recovers `cohomologyZeroEval L x`. -/
@[reassoc (attr := simp)] theorem cohomologyZeroIsoMonodromyInvariants_hom_subtype
    (L : LocalCoefficientSystem.{u, v, max v w} R X) (x : X) :
    (cohomologyZeroIsoMonodromyInvariants L x).hom ≫
        ModuleCat.ofHom (monodromyInvariants L x).subtype =
      ModuleCat.ofHom (cohomologyZeroEval L x) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro u
  simp only [cohomologyZeroIsoMonodromyInvariants, Iso.trans_hom, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom, Submodule.coe_subtype,
    LinearEquiv.coe_coe, parallelSectionsEquivMonodromyInvariants_apply_coe]
  exact cohomologyZeroIsoParallelSections_hom_apply L u x

/-- Naturality of `cohomologyZeroIsoMonodromyInvariants` in the local coefficient system $L$. -/
@[reassoc] theorem cohomologyZeroIsoMonodromyInvariants_hom_naturality
    {L K : LocalCoefficientSystem.{u, v, max v w} R X} (η : L ⟶ K) (x : X) :
    cohomologyCoefficientMap η 0 ≫ (cohomologyZeroIsoMonodromyInvariants K x).hom =
      (cohomologyZeroIsoMonodromyInvariants L x).hom ≫
        ModuleCat.ofHom (monodromyInvariantsMap η x) := by
  simp only [cohomologyZeroIsoMonodromyInvariants, Iso.trans_hom,
    cohomologyZeroIsoParallelSections_hom_naturality_assoc]
  rw [Category.assoc]
  congr 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact parallelSectionsEquivMonodromyInvariants_naturality η x s

/-- On a path-connected space $X$ with basepoint $x \in X$, parallel global sections of a constant
local system $\underline{M}$ are canonically $R$-linearly isomorphic to $M$. -/
def parallelSectionsConstantEquiv (M : ModuleCat.{w} R) (x : X) :
    parallelSections ((constantFunctor X).obj M) ≃ₗ[R] M :=
  (parallelSectionsEquivMonodromyInvariants ((constantFunctor X).obj M) x).trans
    { toFun v := v.1
      invFun m := ⟨m, fun g ↦ by
        change (((constantFunctor X).obj M).map g.asHom) m = m
        rw [constantFunctor_obj_map]
        rfl⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

/-- Defining evaluation formula for `parallelSectionsConstantEquiv`. -/
@[simp↓] theorem parallelSectionsConstantEquiv_apply (M : ModuleCat.{w} R) (x : X)
    (s : parallelSections ((constantFunctor X).obj M)) :
    parallelSectionsConstantEquiv M x s = s.1 x := by rfl

/-- The inverse of `parallelSectionsConstantEquiv M x` sends `m : M` to the constant section at
`m`. -/
@[simp↓]
theorem parallelSectionsConstantEquiv_symm_apply (M : ModuleCat.{w} R) (x : X) (m : M) (y : X) :
    ((parallelSectionsConstantEquiv M x).symm m).1 y = m := by
  dsimp only [parallelSectionsConstantEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.coe_symm_mk]
  rw [parallelSectionsEquivMonodromyInvariants_symm_apply, transport_apply,
    constantFunctor_obj_map]
  rfl

/-- On a path-connected space $X$ with basepoint $x \in X$, zeroth direct singular cohomology
$H^0(X; \underline{M})$ of a constant local system $\underline{M}$ is canonically isomorphic to $M$
in $\mathsf{Mod}_R$. -/
def cohomologyZeroConstantIso (M : ModuleCat.{max v w} R) (x : X) :
    cohomology ((constantFunctor X).obj M) 0 ≅ M :=
  cohomologyZeroIsoParallelSections ((constantFunctor X).obj M) ≪≫
    (parallelSectionsConstantEquiv M x).toModuleIso

/-- The forward map of `cohomologyZeroConstantIso M x` equals
`ModuleCat.ofHom (cohomologyZeroEval ((constantFunctor X).obj M) x)`. -/
@[simp] theorem cohomologyZeroConstantIso_hom_eq (M : ModuleCat.{max v w} R) (x : X) :
    (cohomologyZeroConstantIso M x).hom =
      ModuleCat.ofHom (cohomologyZeroEval ((constantFunctor X).obj M) x) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro u
  simp only [cohomologyZeroConstantIso, Iso.trans_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom, LinearEquiv.coe_coe,
    parallelSectionsConstantEquiv_apply]
  exact cohomologyZeroIsoParallelSections_hom_apply ((constantFunctor X).obj M) u x

/-- Naturality of `cohomologyZeroConstantIso` in the coefficient $R$-module $M$. -/
@[reassoc]
theorem cohomologyZeroConstantIso_hom_naturality {M N : ModuleCat.{max v w} R} (φ : M ⟶ N)
    (x : X) :
    cohomologyCoefficientMap ((constantFunctor X).map φ) 0 ≫
        (cohomologyZeroConstantIso N x).hom =
      (cohomologyZeroConstantIso M x).hom ≫ φ := by
  simp only [cohomologyZeroConstantIso, Iso.trans_hom,
    cohomologyZeroIsoParallelSections_hom_naturality_assoc]
  rw [Category.assoc]
  congr 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
    ModuleCat.hom_ofHom, LinearEquiv.coe_coe, parallelSectionsConstantEquiv_apply,
    parallelSectionsMap_apply]
  rfl

end PathConnected

end MonodromyInvariantsRing

section MonodromyInvariantsCommRing

variable {R : Type u} [CommRing R] {X : TopCat.{v}}

/-- Over a commutative ring $R$, `monodromyInvariants L x` coincides definitionally with Mathlib's
`(monodromyRepresentation L x).invariants`. -/
@[simp]
theorem monodromyInvariants_eq_invariants (L : LocalCoefficientSystem.{u, v, w} R X) (x : X) :
    monodromyInvariants L x = (monodromyRepresentation L x).invariants := by rfl

section PathConnected

variable [PathConnectedSpace X]

/-- On a path-connected space $X$ over a commutative ring $R$, evaluation at $x \in X$ restricts to
an $R$-linear isomorphism $\Gamma(X, L) \simeq_R (L(x))^{\pi_1(X, x)}$ with
`(monodromyRepresentation L x).invariants`. -/
def parallelSectionsEquivInvariants (L : LocalCoefficientSystem.{u, v, w} R X) (x : X) :
    parallelSections L ≃ₗ[R] (monodromyRepresentation L x).invariants :=
  parallelSectionsEquivMonodromyInvariants L x

/-- Defining evaluation formula for `parallelSectionsEquivInvariants`. -/
@[simp, grind =]
theorem parallelSectionsEquivInvariants_apply_coe (L : LocalCoefficientSystem.{u, v, w} R X)
    (x : X) (s : parallelSections L) :
    (parallelSectionsEquivInvariants L x s : L.obj (FundamentalGroupoid.mk x)) = s.1 x := by rfl

/-- The inverse of `parallelSectionsEquivInvariants L x` transports `v` from `x` to `y` along
`pathFromBase x (FundamentalGroupoid.mk y)`. -/
@[simp]
theorem parallelSectionsEquivInvariants_symm_apply (L : LocalCoefficientSystem.{u, v, w} R X)
    (x : X) (v : (monodromyRepresentation L x).invariants) (y : X) :
    ((parallelSectionsEquivInvariants L x).symm v).1 y =
      transport L (pathFromBase x (FundamentalGroupoid.mk y)) v.1 := by rfl

/-- Naturality of `parallelSectionsEquivInvariants` with respect to morphisms of local systems,
expressed via `Rep.invariantsFunctor` and `monodromyFunctor`. -/
theorem parallelSectionsEquivInvariants_naturality
    {L K : LocalCoefficientSystem.{u, v, w} R X} (η : L ⟶ K) (x : X) (s : parallelSections L) :
    parallelSectionsEquivInvariants K x (parallelSectionsMap η s) =
      ((Rep.invariantsFunctor R (FundamentalGroup X x)).map
        ((monodromyFunctor R X x).map η)).hom (parallelSectionsEquivInvariants L x s) := by
  apply Subtype.ext
  exact parallelSectionsMap_apply η s x

/-- On a path-connected space $X$ over a commutative ring $R$, zeroth direct singular cohomology
$H^0(X; L)$ is canonically isomorphic to `ModuleCat.of R (monodromyRepresentation L x).invariants`,
naturally in $L$. -/
def cohomologyZeroIsoInvariants (L : LocalCoefficientSystem.{u, v, max v w} R X) (x : X) :
    cohomology L 0 ≅ ModuleCat.of R (monodromyRepresentation L x).invariants :=
  cohomologyZeroIsoParallelSections L ≪≫ (parallelSectionsEquivInvariants L x).toModuleIso

/-- Composing `(cohomologyZeroIsoInvariants L x).hom` with the invariants-submodule inclusion
recovers `cohomologyZeroEval L x`. -/
@[reassoc (attr := simp)] theorem cohomologyZeroIsoInvariants_hom_subtype
    (L : LocalCoefficientSystem.{u, v, max v w} R X) (x : X) :
    (cohomologyZeroIsoInvariants L x).hom ≫
        ModuleCat.ofHom (monodromyRepresentation L x).invariants.subtype =
      ModuleCat.ofHom (cohomologyZeroEval L x) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro u
  simp only [cohomologyZeroIsoInvariants, Iso.trans_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom, Submodule.coe_subtype, LinearEquiv.coe_coe,
    parallelSectionsEquivInvariants_apply_coe]
  exact cohomologyZeroIsoParallelSections_hom_apply L u x

/-- Composing `(cohomologyZeroIsoInvariants L x).inv` with `cohomologyZeroEval L x` recovers the
invariants-submodule inclusion. -/
@[simp, reassoc] theorem cohomologyZeroIsoInvariants_inv_eval
    (L : LocalCoefficientSystem.{u, v, max v w} R X) (x : X) :
    (cohomologyZeroIsoInvariants L x).inv ≫ ModuleCat.ofHom (cohomologyZeroEval L x) =
      ModuleCat.ofHom (monodromyRepresentation L x).invariants.subtype :=
  (Iso.inv_comp_eq (cohomologyZeroIsoInvariants L x)).2
    (cohomologyZeroIsoInvariants_hom_subtype L x).symm

/-- Naturality of `cohomologyZeroIsoInvariants` in $L$ via `monodromyFunctor` and
`Rep.invariantsFunctor`. -/
@[reassoc] theorem cohomologyZeroIsoInvariants_hom_naturality
    {L K : LocalCoefficientSystem.{u, v, max v w} R X} (η : L ⟶ K) (x : X) :
    cohomologyCoefficientMap η 0 ≫ (cohomologyZeroIsoInvariants K x).hom =
      (cohomologyZeroIsoInvariants L x).hom ≫
        (Rep.invariantsFunctor R (FundamentalGroup X x)).map
          ((monodromyFunctor R X x).map η) := by
  simp only [cohomologyZeroIsoInvariants, Iso.trans_hom,
    cohomologyZeroIsoParallelSections_hom_naturality_assoc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro u
  exact parallelSectionsEquivInvariants_naturality η x ((cohomologyZeroIsoParallelSections L).hom u)

end PathConnected

end MonodromyInvariantsCommRing

/-! ### Non-vacuity and non-parallel witnesses -/

section Witnesses

/-- Non-vacuity witness: the $\mathbb{Z}$-module of parallel global sections of the constant
$\mathbb{Z}$-system on $\mathbb{R}$ is nontrivial. -/
instance instNontrivialParallelSectionsConstantRealInt :
    Nontrivial (parallelSections ((constantFunctor (TopCat.of ℝ)).obj (ModuleCat.of ℤ ℤ))) :=
  (parallelSectionsConstantEquiv (X := TopCat.of ℝ) (ModuleCat.of ℤ ℤ)
    (0 : ℝ)).toEquiv.nontrivial

/-- Non-vacuity witness: zeroth direct singular cohomology $H^0(\mathbb{R}; \underline{\mathbb{Z}})$
is nontrivial. -/
instance instNontrivialCohomologyZeroConstantRealInt :
    Nontrivial (cohomology ((constantFunctor (TopCat.of ℝ)).obj (ModuleCat.of ℤ ℤ)) 0) :=
  (cohomologyZeroConstantIso (X := TopCat.of ℝ) (ModuleCat.of ℤ ℤ)
    (0 : ℝ)).toLinearEquiv.toEquiv.nontrivial

/-- Non-tautology witness: on $\mathbb{R}$, there exists a section of the constant
$\mathbb{Z}$-system that is not parallel. -/
theorem exists_not_mem_parallelSections_constant_real_int :
    ∃ s : ∀ x : TopCat.of ℝ,
        ((constantFunctor (TopCat.of ℝ)).obj (ModuleCat.of ℤ ℤ)).obj
          (FundamentalGroupoid.mk x),
      s ∉ parallelSections ((constantFunctor (TopCat.of ℝ)).obj (ModuleCat.of ℤ ℤ)) := by
  classical
  let s : ∀ x : TopCat.of ℝ,
      ((constantFunctor (TopCat.of ℝ)).obj (ModuleCat.of ℤ ℤ)).obj
        (FundamentalGroupoid.mk x) :=
    fun t : ℝ ↦ (if t = 0 then (1 : ℤ) else 0 : ℤ)
  refine ⟨s, ?_⟩
  rw [mem_parallelSections_iff]
  push Not
  refine ⟨(0 : ℝ), (1 : ℝ),
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (0 : ℝ) 1), ?_⟩
  rw [transport_apply]
  change (((constantFunctor (TopCat.of ℝ)).obj (ModuleCat.of ℤ ℤ)).map
    (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (0 : ℝ) 1))) (s (0 : ℝ)) ≠
    s (1 : ℝ)
  rw [constantFunctor_obj_map]
  change (if (0 : ℝ) = 0 then (1 : ℤ) else 0) ≠ (if (1 : ℝ) = 0 then (1 : ℤ) else 0)
  norm_num

end Witnesses

end TauCeti.LocalCoefficientSystem
