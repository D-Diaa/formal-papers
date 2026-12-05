module

public import PaperLib.NumberTheory.GaloisDeformation.BlockGMA
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Basic
public import PaperLib.NumberTheory.Selmer.Cocycle
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.RepresentationTheory.Basic
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Unramified Inertia Cocycle Purity and Tame Monodromy Vanishing

This module develops functorial pullback on `FirstCohomology`, the unramified cohomology submodule
`unramifiedH1` for an inertia homomorphism `ι : I →* D`, inflation–restriction exactness, local
unramified purity of Bellaïche–Chenevier GMA extension cocycle classes, tame Frobenius–inertia
monodromy vanishing under `q`-ratio disjointness, monodromy vanishing on `LocalWeilDeligneRep`
over canonical `TauCeti.ClassFieldTheory.WeilGroup`, and weight-purity `H¹_f = H¹_ur` from
vanishing dual invariants, strictly under standard Lean axioms.

## Main declarations

* `PullbackAction`, `cocyclePullbackLinearMap`, `cohomPullbackLinearMap`,
  `cohomPullbackLinearMap_id`, `cohomPullbackLinearMap_comp`: functorial cohomology pullback.
* `unramifiedH1`, `inflation_restriction_exact`: unramified `H¹` and inflation–restriction.
* `gmaCocycleClass_mem_unramifiedH1_of_upperRight_zero`,
  `gmaCocycleClass_mem_unramifiedH1_of_inertia_trivial`,
  `gmaCocycleClass_pullback_mem_unramifiedH1_of_upperRight_zero`,
  `gmaCocycleClass_pullback_mem_unramifiedH1_of_inertia_trivial`: GMA unramified purity.
* `tame_monodromy_commutation`, `frobTwistedIntertwiner`,
  `tame_monodromy_eq_zero_of_q_ratio_disjoint`,
  `frobTwistedIntertwiner_injective_of_ne_q_mul`,
  `frobTwistedIntertwiner_injective_of_diag_eigenvalue_disjoint`: tame splitting under `q`-ratio
  disjointness.
* `localWeilNormChar`, `chosenGeomFrob`, `LocalWeilDeligneRep`,
  `localWeilDeligneRep_intertwiner_eq_zero_of_q_ratio_disjoint`,
  `localWeilDeligneRep_intertwiner_eq_zero_at_chosenGeomFrob`: Weil–Deligne monodromy vanishing.
* `h1f_eq_unramifiedH1_of_dual_invariants_zero`: weight-purity `H¹_f = H¹_ur`.
* `exists_tame_q_ratio_disjoint_splitting_and_sharpness_witness`,
  `exists_unramified_blockGMA_cocycle_witness`,
  `exists_localWeilDeligneRep_monodromy_vanishing_and_sharpness_witness`: non-vacuity and
  sharpness witnesses.
-/

public section

namespace NumberTheory.CrystallineGMASelmerFitting

open NumberTheory GaloisDeformation

/-! ### Section 1: Pullback Action, Cohomology Restriction, and Inflation–Restriction -/

/-- Carrier `M` equipped with the pullback `H`-action `h • ⟨m⟩ = ⟨f h • m⟩` along `f : H →* G`. -/
@[ext]
structure PullbackAction {H G : Type*} [Group H] [Group G] (f : H →* G) (M : Type*) where
  /-- Construct an element of `PullbackAction f M` from `M`. -/
  of ::
  /-- Underlying element of `M`. -/
  val : M

namespace PullbackAction

section AddGroup
variable {H G M : Type*} [Group H] [Group G] {f : H →* G} [AddCommGroup M]

/-- Pointwise additive commutative group structure on `PullbackAction f M`. -/
instance instAddCommGroup : AddCommGroup (PullbackAction f M) where
  add x y := ⟨x.val + y.val⟩; zero := ⟨0⟩; neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩
  nsmul k x := ⟨k • x.val⟩; zsmul k x := ⟨k • x.val⟩
  add_assoc _ _ _ := PullbackAction.ext (add_assoc _ _ _)
  zero_add _ := PullbackAction.ext (zero_add _)
  add_zero _ := PullbackAction.ext (add_zero _)
  nsmul_zero _ := PullbackAction.ext (zero_smul ℕ _)
  nsmul_succ _ _ := PullbackAction.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := PullbackAction.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := PullbackAction.ext (zero_zsmul _)
  zsmul_succ' _ _ := PullbackAction.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := PullbackAction.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := PullbackAction.ext (neg_add_cancel _)
  add_comm _ _ := PullbackAction.ext (add_comm _ _)

/-- Zero in `PullbackAction f M` has underlying value `0`. -/
@[simp, grind =] theorem val_zero : (0 : PullbackAction f M).val = 0 := rfl

/-- Addition in `PullbackAction f M` is pointwise. -/
@[simp, grind =] theorem val_add (x y : PullbackAction f M) : (x + y).val = x.val + y.val := rfl

/-- Negation in `PullbackAction f M` is pointwise. -/
@[simp, grind =] theorem val_neg (x : PullbackAction f M) : (-x).val = -x.val := rfl

/-- Subtraction in `PullbackAction f M` is pointwise. -/
@[simp, grind =] theorem val_sub (x y : PullbackAction f M) : (x - y).val = x.val - y.val := rfl

/-- `PullbackAction.of 0` equals `0`. -/
@[simp, grind =] theorem of_zero : (of (0 : M) : PullbackAction f M) = 0 := rfl

/-- `PullbackAction.of` preserves addition. -/
@[simp, grind =] theorem of_add (x y : M) :
    (of (x + y) : PullbackAction f M) = of x + of y := rfl

/-- `PullbackAction.of` preserves negation. -/
@[simp, grind =] theorem of_neg (x : M) : (of (-x) : PullbackAction f M) = -(of x) := rfl

/-- `PullbackAction.of` preserves subtraction. -/
@[simp, grind =] theorem of_sub (x y : M) :
    (of (x - y) : PullbackAction f M) = of x - of y := rfl
end AddGroup

section ModuleAction
variable {R H G M : Type*} [Semiring R] [Group H] [Group G] {f : H →* G}
  [AddCommGroup M] [Module R M]

/-- Pointwise `R`-module structure on `PullbackAction f M`. -/
instance instModule : Module R (PullbackAction f M) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := PullbackAction.ext (one_smul R _)
  mul_smul _ _ _ := PullbackAction.ext (mul_smul _ _ _)
  smul_zero _ := PullbackAction.ext (smul_zero _)
  smul_add _ _ _ := PullbackAction.ext (smul_add _ _ _)
  add_smul _ _ _ := PullbackAction.ext (add_smul _ _ _)
  zero_smul _ := PullbackAction.ext (zero_smul R _)

/-- Scalar multiplication by `R` on `PullbackAction f M` acts on the underlying value. -/
@[simp, grind =] theorem val_smul (r : R) (x : PullbackAction f M) : (r • x).val = r • x.val := rfl

/-- `PullbackAction.of` commutes with `R`-scalar multiplication. -/
@[simp, grind =] theorem of_smul (r : R) (x : M) :
    (of (r • x) : PullbackAction f M) = r • of x := rfl
end ModuleAction

section GroupAction
variable {R H G M : Type*} [Group H] [Group G] {f : H →* G}
  [AddCommGroup M] [DistribMulAction G M]

/-- Pullback `H`-action `h • x = ⟨f h • x.val⟩` on `PullbackAction f M`. -/
instance instDistribMulAction : DistribMulAction H (PullbackAction f M) where
  smul h x := ⟨f h • x.val⟩
  one_smul x := PullbackAction.ext <| by change f 1 • x.val = x.val; rw [map_one, one_smul]
  mul_smul h₁ h₂ x := PullbackAction.ext <| by
    change f (h₁ * h₂) • x.val = f h₁ • (f h₂ • x.val); rw [map_mul, mul_smul]
  smul_zero h := PullbackAction.ext <| by change f h • (0 : M) = 0; exact smul_zero _
  smul_add h x y := PullbackAction.ext <| by
    change f h • (x.val + y.val) = f h • x.val + f h • y.val; exact smul_add _ _ _

/-- Group scalar multiplication on `PullbackAction f M` pulls back along `f`. -/
@[simp, grind =] theorem val_smul_group (h : H) (x : PullbackAction f M) :
    (h • x).val = f h • x.val := rfl

/-- The pullback `H`-action commutes with `R`-scalars whenever the `G`-action does. -/
instance instSMulCommClass [Semiring R] [Module R M] [SMulCommClass G R M] :
    SMulCommClass H R (PullbackAction f M) where
  smul_comm h r x := PullbackAction.ext <| by
    change f h • (r • x.val) = r • (f h • x.val); exact smul_comm (f h) r x.val
end GroupAction

end PullbackAction

section PullbackCohomology
variable (R : Type*) [Ring R]

section PullbackMaps
variable {H G : Type*} [Group H] [Group G] (f : H →* G)
  (M : Type*) [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]

/-- Pulling back a `1`-cocycle along `f : H →* G` yields a `1`-cocycle in `PullbackAction f M`. -/
def cocyclePullbackLinearMap :
    oneCocycleSubmodule R G M →ₗ[R] oneCocycleSubmodule R H (PullbackAction f M) where
  toFun c :=
    ⟨fun h ↦ PullbackAction.of (c.1 (f h)), fun h₁ h₂ ↦ PullbackAction.ext <| by
      simp only [PullbackAction.val_add, PullbackAction.val_smul_group, map_mul]
      exact c.2 (f h₁) (f h₂)⟩
  map_add' _ _ := by ext h; rfl
  map_smul' _ _ := by ext h; rfl

/-- Definitional characterization of `cocyclePullbackLinearMap`. -/
theorem cocyclePullbackLinearMap_def (c : oneCocycleSubmodule R G M) (h : H) :
    (cocyclePullbackLinearMap R f M c : H → PullbackAction f M) h =
      PullbackAction.of ((c : G → M) (f h)) := by rfl

/-- Evaluating a pulled-back `1`-cocycle yields the original cocycle composed with `f`. -/
@[simp, grind =] theorem cocyclePullbackLinearMap_apply_val
    (c : oneCocycleSubmodule R G M) (h : H) :
    ((cocyclePullbackLinearMap R f M c : H → PullbackAction f M) h).val =
      (c : G → M) (f h) := by rfl

private lemma cocyclePullback_coboundary_le :
    (oneCoboundarySubmodule R G M).comap (oneCocycleSubmodule R G M).subtype ≤
      LinearMap.ker ((firstCohomologyLinearMk R H (PullbackAction f M)).comp
        (cocyclePullbackLinearMap R f M)) := by
  intro c hc
  rw [Submodule.mem_comap, Submodule.coe_subtype, mem_oneCoboundarySubmodule_iff] at hc
  obtain ⟨m, hm⟩ := hc
  rw [LinearMap.mem_ker, LinearMap.comp_apply, firstCohomologyLinearMk_apply,
    firstCohomologyMk_eq_zero_iff_exists]
  refine ⟨PullbackAction.of m, fun h ↦ PullbackAction.ext ?_⟩
  change (c : G → M) (f h) = f h • m - m; rw [← hm, principalOneCoboundary_apply]

/-- Functorial `R`-linear pullback `H¹(G, M) →ₗ[R] H¹(H, PullbackAction f M)` along `f`. -/
def cohomPullbackLinearMap :
    FirstCohomology G M →ₗ[R] FirstCohomology H (PullbackAction f M) :=
  Submodule.liftQ ((oneCoboundarySubmodule R G M).comap (oneCocycleSubmodule R G M).subtype)
    ((firstCohomologyLinearMk R H (PullbackAction f M)).comp (cocyclePullbackLinearMap R f M))
    (cocyclePullback_coboundary_le R f M)

/-- Definitional characterization of `cohomPullbackLinearMap` on `firstCohomologyLinearMk`. -/
theorem cohomPullbackLinearMap_def :
    (cohomPullbackLinearMap R f M).comp (firstCohomologyLinearMk R G M) =
      (firstCohomologyLinearMk R H (PullbackAction f M)).comp
        (cocyclePullbackLinearMap R f M) := by ext c; rfl

/-- Applying `cohomPullbackLinearMap` to `firstCohomologyLinearMk R G M c`. -/
@[grind =] theorem cohomPullbackLinearMap_apply_mk (c : oneCocycleSubmodule R G M) :
    cohomPullbackLinearMap R f M (firstCohomologyLinearMk R G M c) =
      firstCohomologyLinearMk R H (PullbackAction f M) (cocyclePullbackLinearMap R f M c) := by rfl

/-- Applying `cohomPullbackLinearMap` to `firstCohomologyMk G M c`. -/
@[simp] theorem cohomPullbackLinearMap_apply_firstCohomologyMk (c : oneCocycleAddSubgroup G M) :
    cohomPullbackLinearMap R f M (firstCohomologyMk G M c) =
      firstCohomologyLinearMk R H (PullbackAction f M)
        (cocyclePullbackLinearMap R f M ⟨c.1, c.2⟩) := by rfl
end PullbackMaps

section Functoriality

private def cohomMapOfEquiv {H M₁ M₂ : Type*} [Group H]
    [AddCommGroup M₁] [Module R M₁] [DistribMulAction H M₁] [SMulCommClass H R M₁]
    [AddCommGroup M₂] [Module R M₂] [DistribMulAction H M₂] [SMulCommClass H R M₂]
    (e : M₁ ≃ₗ[R] M₂) (he : ∀ (h : H) (m : M₁), e (h • m) = h • e m) :
    FirstCohomology H M₁ →ₗ[R] FirstCohomology H M₂ :=
  let cocycleMap : oneCocycleSubmodule R H M₁ →ₗ[R] oneCocycleSubmodule R H M₂ :=
    { toFun := fun c ↦ ⟨fun h ↦ e (c.1 h), fun h₁ h₂ ↦ by dsimp only; rw [c.2 h₁ h₂, map_add, he]⟩
      map_add' := fun _ _ ↦ by ext h; exact map_add e _ _
      map_smul' := fun r _ ↦ by ext h; exact map_smul e r _ }
  Submodule.liftQ ((oneCoboundarySubmodule R H M₁).comap (oneCocycleSubmodule R H M₁).subtype)
    ((firstCohomologyLinearMk R H M₂).comp cocycleMap) (by
    intro c hc
    rw [Submodule.mem_comap, Submodule.coe_subtype, mem_oneCoboundarySubmodule_iff] at hc
    obtain ⟨m, hm⟩ := hc
    rw [LinearMap.mem_ker, LinearMap.comp_apply, firstCohomologyLinearMk_apply,
      firstCohomologyMk_eq_zero_iff_exists]
    refine ⟨e m, fun h ↦ ?_⟩
    change e ((c : H → M₁) h) = h • e m - e m
    rw [← hm, principalOneCoboundary_apply, map_sub, he])

private def cohomEquivOfEquiv {H M₁ M₂ : Type*} [Group H]
    [AddCommGroup M₁] [Module R M₁] [DistribMulAction H M₁] [SMulCommClass H R M₁]
    [AddCommGroup M₂] [Module R M₂] [DistribMulAction H M₂] [SMulCommClass H R M₂]
    (e : M₁ ≃ₗ[R] M₂) (he : ∀ (h : H) (m : M₁), e (h • m) = h • e m) :
    FirstCohomology H M₁ ≃ₗ[R] FirstCohomology H M₂ :=
  have he_symm : ∀ (h : H) (m : M₂), e.symm (h • m) = h • e.symm m := fun h m ↦
    e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])
  LinearEquiv.ofLinearMap (cohomMapOfEquiv R e he) (cohomMapOfEquiv R e.symm he_symm)
    (by
      ext x; obtain ⟨c, rfl⟩ := firstCohomologyLinearMk_surjective (R := R) (G := H) (M := M₂) x
      exact congrArg (firstCohomologyLinearMk R H M₂) (by ext h; exact e.apply_symm_apply _))
    (by
      ext x; obtain ⟨c, rfl⟩ := firstCohomologyLinearMk_surjective (R := R) (G := H) (M := M₁) x
      exact congrArg (firstCohomologyLinearMk R H M₁) (by ext h; exact e.symm_apply_apply _))

/-- Natural `R`-linear equivalence `H¹(G, PullbackAction id M) ≃ₗ[R] H¹(G, M)`. -/
def cohomPullbackIdEquiv (G M : Type*) [Group G]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M] :
    FirstCohomology G (PullbackAction (MonoidHom.id G) M) ≃ₗ[R] FirstCohomology G M :=
  cohomEquivOfEquiv R
    { toFun := PullbackAction.val, invFun := PullbackAction.of,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

/-- Applying `cohomPullbackIdEquiv` to a `1`-cocycle class. -/
@[simp] theorem cohomPullbackIdEquiv_apply_firstCohomologyMk (G M : Type*) [Group G]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    (c : oneCocycleAddSubgroup G (PullbackAction (MonoidHom.id G) M)) :
    cohomPullbackIdEquiv R G M (firstCohomologyMk G _ c) =
      firstCohomologyMk G M ⟨fun g ↦ (c.1 g).val, fun g₁ g₂ ↦ by
        simpa using congrArg PullbackAction.val (c.2 g₁ g₂)⟩ := by rfl

/-- Applying `(cohomPullbackIdEquiv R G M).symm` to a `1`-cocycle class. -/
@[simp] theorem cohomPullbackIdEquiv_symm_apply_firstCohomologyMk (G M : Type*) [Group G]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    (c : oneCocycleAddSubgroup G M) :
    (cohomPullbackIdEquiv R G M).symm (firstCohomologyMk G M c) =
      firstCohomologyMk G (PullbackAction (MonoidHom.id G) M)
        ⟨fun g ↦ PullbackAction.of (c.1 g), fun g₁ g₂ ↦ PullbackAction.ext (c.2 g₁ g₂)⟩ := by rfl

/-- Natural `R`-linear equivalence
`H¹(K, PullbackAction f₁ (PullbackAction f₂ M)) ≃ₗ[R] H¹(K, PullbackAction (f₂.comp f₁) M)`. -/
def cohomPullbackCompEquiv {K H G : Type*} [Group K] [Group H] [Group G]
    (f₁ : K →* H) (f₂ : H →* G) (M : Type*)
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M] :
    FirstCohomology K (PullbackAction f₁ (PullbackAction f₂ M)) ≃ₗ[R]
      FirstCohomology K (PullbackAction (f₂.comp f₁) M) :=
  cohomEquivOfEquiv R
    { toFun := fun x ↦ PullbackAction.of x.val.val,
      invFun := fun x ↦ PullbackAction.of (PullbackAction.of x.val),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

/-- Applying `cohomPullbackCompEquiv` to a `1`-cocycle class. -/
@[simp] theorem cohomPullbackCompEquiv_apply_firstCohomologyMk {K H G : Type*}
    [Group K] [Group H] [Group G] (f₁ : K →* H) (f₂ : H →* G) (M : Type*)
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    (c : oneCocycleAddSubgroup K (PullbackAction f₁ (PullbackAction f₂ M))) :
    cohomPullbackCompEquiv R f₁ f₂ M (firstCohomologyMk K _ c) =
      firstCohomologyMk K (PullbackAction (f₂.comp f₁) M)
        ⟨fun k ↦ PullbackAction.of (c.1 k).val.val, fun k₁ k₂ ↦ PullbackAction.ext (by
          simpa using congrArg (fun x ↦ x.val.val) (c.2 k₁ k₂))⟩ := by rfl

/-- Applying `(cohomPullbackCompEquiv R f₁ f₂ M).symm` to a `1`-cocycle class. -/
@[simp] theorem cohomPullbackCompEquiv_symm_apply_firstCohomologyMk {K H G : Type*}
    [Group K] [Group H] [Group G] (f₁ : K →* H) (f₂ : H →* G) (M : Type*)
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    (c : oneCocycleAddSubgroup K (PullbackAction (f₂.comp f₁) M)) :
    (cohomPullbackCompEquiv R f₁ f₂ M).symm (firstCohomologyMk K _ c) =
      firstCohomologyMk K (PullbackAction f₁ (PullbackAction f₂ M))
        ⟨fun k ↦ PullbackAction.of (PullbackAction.of (c.1 k).val), fun k₁ k₂ ↦
          PullbackAction.ext (PullbackAction.ext (by
            simpa using congrArg PullbackAction.val (c.2 k₁ k₂)))⟩ := by rfl

/-- Functoriality at the identity: pulling back along `MonoidHom.id G` is the identity up to
`cohomPullbackIdEquiv`. -/
theorem cohomPullbackLinearMap_id (G M : Type*) [Group G]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M] :
    (cohomPullbackIdEquiv R G M).toLinearMap.comp (cohomPullbackLinearMap R (MonoidHom.id G) M) =
      LinearMap.id := by
  ext x; obtain ⟨c, rfl⟩ := firstCohomologyLinearMk_surjective (R := R) (G := G) (M := M) x
  dsimp [cohomPullbackIdEquiv, cohomEquivOfEquiv, cohomMapOfEquiv, cohomPullbackLinearMap]
  rfl

/-- Functoriality under composition: pulling back along `f₂` then `f₁` agrees with pulling back
along `f₂.comp f₁` up to `cohomPullbackCompEquiv`. -/
theorem cohomPullbackLinearMap_comp {K H G : Type*} [Group K] [Group H] [Group G]
    (f₁ : K →* H) (f₂ : H →* G) (M : Type*)
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M] :
    (cohomPullbackCompEquiv R f₁ f₂ M).toLinearMap.comp
        ((cohomPullbackLinearMap R f₁ (PullbackAction f₂ M)).comp
          (cohomPullbackLinearMap R f₂ M)) =
      cohomPullbackLinearMap R (f₂.comp f₁) M := by
  ext x; obtain ⟨c, rfl⟩ := firstCohomologyLinearMk_surjective (R := R) (G := G) (M := M) x
  dsimp [cohomPullbackCompEquiv, cohomEquivOfEquiv, cohomMapOfEquiv, cohomPullbackLinearMap]
  rfl
end Functoriality

/-- The unramified cohomology submodule `H¹_ur(D, I; M) = ker(H¹(D, M) → H¹(I, M))` associated to
a group homomorphism `ι : I →* D`. -/
def unramifiedH1 {I D : Type*} [Group I] [Group D] (ι : I →* D)
    (M : Type*) [AddCommGroup M] [Module R M] [DistribMulAction D M] [SMulCommClass D R M] :
    Submodule R (FirstCohomology D M) :=
  LinearMap.ker (cohomPullbackLinearMap R ι M)

/-- Definitional characterization of `unramifiedH1`. -/
theorem unramifiedH1_def {I D : Type*} [Group I] [Group D] (ι : I →* D)
    (M : Type*) [AddCommGroup M] [Module R M] [DistribMulAction D M] [SMulCommClass D R M] :
    unramifiedH1 R ι M = LinearMap.ker (cohomPullbackLinearMap R ι M) := by rfl

/-- A cohomology class lies in `unramifiedH1 R ι M` iff its restriction along `ι` vanishes. -/
@[simp, grind =] theorem mem_unramifiedH1_iff {I D : Type*} [Group I] [Group D]
    {ι : I →* D} {M : Type*} [AddCommGroup M] [Module R M] [DistribMulAction D M]
    [SMulCommClass D R M] {x : FirstCohomology D M} :
    x ∈ unramifiedH1 R ι M ↔ cohomPullbackLinearMap R ι M x = 0 := by rfl

/-- A `1`-cocycle vanishing identically on `ι(I)` represents a class in `unramifiedH1 R ι M`. -/
theorem firstCohomologyMk_mem_unramifiedH1_of_eq_zero {I D : Type*} [Group I] [Group D]
    (ι : I →* D) {M : Type*} [AddCommGroup M] [Module R M] [DistribMulAction D M]
    [SMulCommClass D R M] (c : oneCocycleAddSubgroup D M) (hc : ∀ σ : I, (c : D → M) (ι σ) = 0) :
    firstCohomologyMk D M c ∈ unramifiedH1 R ι M := by
  rw [mem_unramifiedH1_iff, cohomPullbackLinearMap_apply_firstCohomologyMk,
    firstCohomologyLinearMk_apply, firstCohomologyMk_eq_zero_iff_exists]
  exact ⟨0, fun σ ↦ PullbackAction.ext <| by simp [hc σ]⟩

/-- **Inflation–Restriction Exact Sequence**: for a surjective homomorphism `π : D ↠ Q` with
`ker π = range ι` and a `Q`-module `M`, inflation `H¹(Q, M) → H¹(D, PullbackAction π M)` is
injective and its image equals `unramifiedH1 R ι (PullbackAction π M) = ker(res_ι)`. -/
theorem inflation_restriction_exact {I D Q M : Type*} [Group I] [Group D] [Group Q]
    [AddCommGroup M] [Module R M] [DistribMulAction Q M] [SMulCommClass Q R M]
    (ι : I →* D) (π : D →* Q) (hπ : Function.Surjective π) (hker : π.ker = ι.range) :
    Function.Injective (cohomPullbackLinearMap R π M) ∧
      LinearMap.range (cohomPullbackLinearMap R π M) =
        unramifiedH1 R ι (PullbackAction π M) ∧
      Function.Exact (cohomPullbackLinearMap R π M)
        (cohomPullbackLinearMap R ι (PullbackAction π M)) := by
  have hπι : ∀ σ : I, π (ι σ) = 1 := fun σ ↦ by
    have : ι σ ∈ π.ker := by rw [hker]; exact ⟨σ, rfl⟩
    exact this
  have hinj : Function.Injective (cohomPullbackLinearMap R π M) := by
    rw [injective_iff_map_eq_zero]; intro x hx
    obtain ⟨c, rfl⟩ := firstCohomologyLinearMk_surjective (R := R) (G := Q) (M := M) x
    rw [cohomPullbackLinearMap_apply_mk, firstCohomologyLinearMk_apply,
      firstCohomologyMk_eq_zero_iff_exists] at hx
    obtain ⟨m, hm⟩ := hx
    rw [firstCohomologyLinearMk_apply, firstCohomologyMk_eq_zero_iff_exists]
    refine ⟨m.val, fun q ↦ ?_⟩
    obtain ⟨d, rfl⟩ := hπ q
    simpa [PullbackAction.val_sub, PullbackAction.val_smul_group] using
      congrArg PullbackAction.val (hm d)
  have hrange :
      LinearMap.range (cohomPullbackLinearMap R π M) =
        unramifiedH1 R ι (PullbackAction π M) := by
    ext x; constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨c, rfl⟩ := firstCohomologyLinearMk_surjective (R := R) (G := Q) (M := M) y
      rw [cohomPullbackLinearMap_apply_mk, firstCohomologyLinearMk_apply]
      refine firstCohomologyMk_mem_unramifiedH1_of_eq_zero R ι _ fun σ ↦ PullbackAction.ext ?_
      change (c : Q → M) (π (ι σ)) = 0; rw [hπι σ, c.2.map_one]
    · intro hx
      obtain ⟨c, rfl⟩ := firstCohomologyLinearMk_surjective (R := R) (G := D)
        (M := PullbackAction π M) x
      rw [mem_unramifiedH1_iff, cohomPullbackLinearMap_apply_mk, firstCohomologyLinearMk_apply,
        firstCohomologyMk_eq_zero_iff_exists] at hx
      obtain ⟨m, hm⟩ := hx
      have hcI : ∀ σ : I, (c : D → PullbackAction π M) (ι σ) = 0 := fun σ ↦
        PullbackAction.ext <| by
          simpa [PullbackAction.val_sub, PullbackAction.val_smul_group, hπι σ] using
            congrArg (fun y : PullbackAction ι (PullbackAction π M) ↦ y.val.val) (hm σ)
      have hdesc : ∀ d₁ d₂ : D, π d₁ = π d₂ →
          (c : D → PullbackAction π M) d₁ = (c : D → PullbackAction π M) d₂ := fun d₁ d₂ h12 ↦ by
        have hmem : d₁⁻¹ * d₂ ∈ ι.range := by
          rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, h12, inv_mul_cancel]
        obtain ⟨σ, hσ⟩ := hmem
        have hd₂ : d₂ = d₁ * ι σ := by rw [hσ, mul_inv_cancel_left]
        rw [hd₂, c.2 d₁ (ι σ), hcI σ, smul_zero, add_zero]
      let cQ : Q → M := fun q ↦ ((c : D → PullbackAction π M) (hπ q).choose).val
      have hcQ_eq : ∀ d : D, cQ (π d) = ((c : D → PullbackAction π M) d).val := fun d ↦
        congrArg PullbackAction.val (hdesc _ d (hπ (π d)).choose_spec)
      have hcQ_cocycle : IsOneCocycle Q M cQ := fun q₁ q₂ ↦ by
        obtain ⟨d₁, rfl⟩ := hπ q₁; obtain ⟨d₂, rfl⟩ := hπ q₂
        rw [← map_mul, hcQ_eq, hcQ_eq, hcQ_eq, c.2 d₁ d₂, PullbackAction.val_add,
          PullbackAction.val_smul_group]
      refine ⟨firstCohomologyLinearMk R Q M ⟨cQ, hcQ_cocycle⟩, ?_⟩
      rw [cohomPullbackLinearMap_apply_mk]
      exact congrArg (firstCohomologyLinearMk R D (PullbackAction π M))
        (Subtype.ext <| funext fun d ↦ PullbackAction.ext (hcQ_eq d))
  exact ⟨hinj, hrange, LinearMap.exact_iff.mpr hrange.symm⟩

end PullbackCohomology

/-! ### Section 2: Unramified Purity of GMA Extension Classes -/

private lemma matMulRight_zero {S d₁ d₂ M : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    [Fintype d₂] (D : Matrix d₂ d₂ S) : matMulRight (0 : Matrix d₁ d₂ M) D = 0 := by
  ext i j; simp [matMulRight_apply]

section GMAPurity
variable {R K S G : Type*} [CommRing R] [CommRing K] [Algebra R K] [CommRing S] [Algebra R S]
  [Group G] {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
  {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}

private lemma gmaCocycle_eq_zero_of_upperRight_eq_zero {M : Type*} [AddCommGroup M]
    [Module S M] [Module R M] (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ) (φ : B →ₗ[R] M) {g : G}
    (hUR : blockGMAUpperRight (ρ g : blockGMA d₁ d₂ B C hBC) = 0) :
    gmaCocycle hinj hI hIS ρ φ g = 0 := by
  apply BlockGMAAdjoint.ext
  rw [toMatrix_gmaCocycle, hUR, BlockGMAAdjoint.toMatrix_zero]
  have hmap : (0 : Matrix d₁ d₂ B).map φ = 0 := by ext i j; simp
  rw [hmap, matMulRight_zero]

private lemma blockGMAUpperRight_one :
    blockGMAUpperRight (1 : blockGMA d₁ d₂ B C hBC) = 0 := by
  ext i j; change (blockGMAUpperRight (1 : blockGMA d₁ d₂ B C hBC) i j : K) = 0
  rw [coe_blockGMAUpperRight]
  change (1 : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) K) (Sum.inl i) (Sum.inr j) = 0; simp

/-- If `blockGMAUpperRight (ρ (ι σ)) = 0` for all `σ : I`, then `gmaCocycleClass` lies in
`unramifiedH1 R ι`. -/
theorem gmaCocycleClass_mem_unramifiedH1_of_upperRight_zero {I_grp : Type*} [Group I_grp]
    (ι : I_grp →* G) (M : Type*) [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
    (hinj : Function.Injective (algebraMap R K)) {I : Ideal R} (hI : reducibilityIdeal B C ≤ I)
    (hIS : ∀ r ∈ I, algebraMap R S r = 0) (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ) (φ : B →ₗ[R] M)
    (hUR : ∀ σ : I_grp, blockGMAUpperRight (ρ (ι σ) : blockGMA d₁ d₂ B C hBC) = 0) :
    gmaCocycleClass M hinj hI hIS ρ φ ∈ unramifiedH1 R ι _ := by
  rw [gmaCocycleClass_apply]
  exact firstCohomologyMk_mem_unramifiedH1_of_eq_zero R ι _ fun σ ↦
    gmaCocycle_eq_zero_of_upperRight_eq_zero hinj hI hIS ρ φ (hUR σ)

/-- If `ρ (ι σ) = 1` for all `σ : I`, then `gmaCocycleClass` lies in `unramifiedH1 R ι`. -/
theorem gmaCocycleClass_mem_unramifiedH1_of_inertia_trivial {I_grp : Type*} [Group I_grp]
    (ι : I_grp →* G) (M : Type*) [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
    (hinj : Function.Injective (algebraMap R K)) {I : Ideal R} (hI : reducibilityIdeal B C ≤ I)
    (hIS : ∀ r ∈ I, algebraMap R S r = 0) (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ) (φ : B →ₗ[R] M)
    (htriv : ∀ σ : I_grp, ρ (ι σ) = 1) :
    gmaCocycleClass M hinj hI hIS ρ φ ∈ unramifiedH1 R ι _ :=
  gmaCocycleClass_mem_unramifiedH1_of_upperRight_zero ι M hinj hI hIS ρ φ fun σ ↦ by
    rw [htriv σ]; exact blockGMAUpperRight_one

/-- **GMA Unramified Purity at a Decomposition Group (Upper-Right Vanishing)**: if
`blockGMAUpperRight (ρ (δ (ι σ))) = 0` on `I`, the pulled-back class lies in `unramifiedH1`. -/
theorem gmaCocycleClass_pullback_mem_unramifiedH1_of_upperRight_zero {I_grp D : Type*}
    [Group I_grp] [Group D] (δ : D →* G) (ι : I_grp →* D) (M : Type*) [AddCommGroup M]
    [Module S M] [Module R M] [IsScalarTower R S M]
    (hinj : Function.Injective (algebraMap R K)) {I : Ideal R} (hI : reducibilityIdeal B C ≤ I)
    (hIS : ∀ r ∈ I, algebraMap R S r = 0) (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ) (φ : B →ₗ[R] M)
    (hUR : ∀ σ : I_grp, blockGMAUpperRight (ρ (δ (ι σ)) : blockGMA d₁ d₂ B C hBC) = 0) :
    cohomPullbackLinearMap R δ _ (gmaCocycleClass M hinj hI hIS ρ φ) ∈ unramifiedH1 R ι _ := by
  rw [gmaCocycleClass_apply, cohomPullbackLinearMap_apply_firstCohomologyMk,
    firstCohomologyLinearMk_apply]
  refine firstCohomologyMk_mem_unramifiedH1_of_eq_zero R ι _ fun σ ↦ PullbackAction.ext ?_
  exact gmaCocycle_eq_zero_of_upperRight_eq_zero hinj hI hIS ρ φ (hUR σ)

/-- **GMA Unramified Purity at a Decomposition Group (Trivial Inertia)**: if `ρ (δ (ι σ)) = 1`
on `I`, the pulled-back GMA extension class lies in `unramifiedH1 R ι`. -/
theorem gmaCocycleClass_pullback_mem_unramifiedH1_of_inertia_trivial {I_grp D : Type*}
    [Group I_grp] [Group D] (δ : D →* G) (ι : I_grp →* D) (M : Type*) [AddCommGroup M]
    [Module S M] [Module R M] [IsScalarTower R S M]
    (hinj : Function.Injective (algebraMap R K)) {I : Ideal R} (hI : reducibilityIdeal B C ≤ I)
    (hIS : ∀ r ∈ I, algebraMap R S r = 0) (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ) (φ : B →ₗ[R] M)
    (htriv : ∀ σ : I_grp, ρ (δ (ι σ)) = 1) :
    cohomPullbackLinearMap R δ _ (gmaCocycleClass M hinj hI hIS ρ φ) ∈ unramifiedH1 R ι _ :=
  gmaCocycleClass_pullback_mem_unramifiedH1_of_upperRight_zero δ ι M hinj hI hIS ρ φ fun σ ↦ by
    rw [htriv σ]; exact blockGMAUpperRight_one
end GMAPurity

/-! ### Section 3: Tame Frobenius–Inertia Commutation, `q`-Ratio Disjointness, and Weight-Purity -/

section TameMonodromy

section MatAux
variable {S M d₁ d₂ : Type*} [CommRing S] [AddCommGroup M] [Module S M]

private lemma matMulLeft_one_aux [Fintype d₁] [DecidableEq d₁] (X : Matrix d₁ d₂ M) :
    matMulLeft (1 : Matrix d₁ d₁ S) X = X := by ext i j; simp [matMulLeft_apply, Matrix.one_apply]

private lemma matMulRight_one_aux [Fintype d₂] [DecidableEq d₂] (X : Matrix d₁ d₂ M) :
    matMulRight X (1 : Matrix d₂ d₂ S) = X := by ext i j; simp [matMulRight_apply, Matrix.one_apply]

private lemma matMulLeft_mul_aux [Fintype d₁] (A₁ A₂ : Matrix d₁ d₁ S) (X : Matrix d₁ d₂ M) :
    matMulLeft (A₁ * A₂) X = matMulLeft A₁ (matMulLeft A₂ X) := by
  ext i j; simp only [matMulLeft_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum,
    mul_smul]; rw [Finset.sum_comm]

private lemma matMulRight_mul_aux [Fintype d₂] (X : Matrix d₁ d₂ M) (D₁ D₂ : Matrix d₂ d₂ S) :
    matMulRight X (D₁ * D₂) = matMulRight (matMulRight X D₁) D₂ := by
  ext i j; simp only [matMulRight_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm, mul_smul]

private lemma matMulLeft_matMulRight_comm_aux [Fintype d₁] [Fintype d₂]
    (A : Matrix d₁ d₁ S) (X : Matrix d₁ d₂ M) (D : Matrix d₂ d₂ S) :
    matMulLeft A (matMulRight X D) = matMulRight (matMulLeft A X) D := by
  ext i j; simp only [matMulLeft_apply, matMulRight_apply, Finset.smul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

private lemma matMulLeft_add_aux [Fintype d₁] (A : Matrix d₁ d₁ S) (X Y : Matrix d₁ d₂ M) :
    matMulLeft A (X + Y) = matMulLeft A X + matMulLeft A Y := by
  ext i j; simp [matMulLeft_apply, smul_add, Finset.sum_add_distrib]

private lemma matMulRight_add_aux [Fintype d₂] (X Y : Matrix d₁ d₂ M) (D : Matrix d₂ d₂ S) :
    matMulRight (X + Y) D = matMulRight X D + matMulRight Y D := by
  ext i j; simp [matMulRight_apply, smul_add, Finset.sum_add_distrib]

private lemma matMulLeft_smul_aux [Fintype d₁] (A : Matrix d₁ d₁ S) (s : S) (X : Matrix d₁ d₂ M) :
    matMulLeft A (s • X) = s • matMulLeft A X := by
  ext i j; simp only [matMulLeft_apply, Matrix.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

private lemma matMulRight_smul_aux [Fintype d₂] (s : S) (X : Matrix d₁ d₂ M) (D : Matrix d₂ d₂ S) :
    matMulRight (s • X) D = s • matMulRight X D := by
  ext i j; simp only [matMulRight_apply, Matrix.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
end MatAux

section CommutationAndIntertwiner
variable {S I D : Type*} [CommRing S] [Group I] [Group D]
  {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
  {ρ₁ : D →* Matrix.GeneralLinearGroup d₁ S} {ρ₂ : D →* Matrix.GeneralLinearGroup d₂ S}
  {M : Type*} [AddCommGroup M] [Module S M]

/-- **Tame Frobenius–Inertia Commutation Law**: if `ρ₁, ρ₂` are trivial on `ι(I)`,
`c (ι σ) = t σ • N` on `I`, and `Φ * ι σ * Φ⁻¹ = ι σ'` with `t σ' = q * t σ` where `t σ • ·` is
injective on `M`, then `Φ • N = q • N`. -/
theorem tame_monodromy_commutation (ι : I →* D) (Φ : D) (q : S)
    {c : D → BlockGMAAdjoint ρ₁ ρ₂ M} (hc : IsOneCocycle D (BlockGMAAdjoint ρ₁ ρ₂ M) c)
    (hρ₁ : ∀ σ : I, ρ₁ (ι σ) = 1) (hρ₂ : ∀ σ : I, ρ₂ (ι σ) = 1)
    (t : I → S) (N : BlockGMAAdjoint ρ₁ ρ₂ M) (hcI : ∀ σ : I, c (ι σ) = t σ • N)
    {σ σ' : I} (hconj : Φ * ι σ * Φ⁻¹ = ι σ') (ht : t σ' = q * t σ)
    (hreg : Function.Injective (fun m : M ↦ t σ • m)) : Φ • N = q • N := by
  have htriv : ∀ (τ : I) (X : BlockGMAAdjoint ρ₁ ρ₂ M), ι τ • X = X := fun τ X ↦ by
    apply BlockGMAAdjoint.ext; rw [BlockGMAAdjoint.toMatrix_smul_group, hρ₁ τ, hρ₂ τ, inv_one]
    exact (matMulRight_one_aux _).trans (matMulLeft_one_aux _)
  have hmul : Φ * ι σ = ι σ' * Φ := by rw [← hconj, inv_mul_cancel_right]
  have h1 : c (Φ * ι σ) = c Φ + t σ • (Φ • N) := by rw [hc Φ (ι σ), hcI σ, smul_comm]
  have h2 : c (Φ * ι σ) = c Φ + t σ • (q • N) := by
    rw [hmul, hc (ι σ') Φ, htriv σ', hcI σ', ht, mul_comm q (t σ), mul_smul, add_comm]
  have heq : t σ • (Φ • N) = t σ • (q • N) := add_left_cancel (h1.symm.trans h2)
  apply BlockGMAAdjoint.ext; ext i j
  have hij := congrArg (fun X : BlockGMAAdjoint ρ₁ ρ₂ M ↦ X.toMatrix i j) heq
  exact hreg (by simpa [BlockGMAAdjoint.toMatrix_smul] using hij)

/-- The `q`-twisted Frobenius intertwining operator `X ↦ A X B⁻¹ - q • X`. -/
def frobTwistedIntertwiner
    (A : Matrix.GeneralLinearGroup d₁ S) (B : Matrix.GeneralLinearGroup d₂ S) (q : S) :
    BlockGMAAdjoint ρ₁ ρ₂ M →ₗ[S] BlockGMAAdjoint ρ₁ ρ₂ M where
  toFun X :=
    ⟨matMulRight (matMulLeft (A : Matrix d₁ d₁ S) X.toMatrix) (↑B⁻¹ : Matrix d₂ d₂ S)⟩ - q • X
  map_add' X Y := by
    apply BlockGMAAdjoint.ext
    simp only [BlockGMAAdjoint.toMatrix_sub, BlockGMAAdjoint.toMatrix_add,
      BlockGMAAdjoint.toMatrix_smul, matMulLeft_add_aux, matMulRight_add_aux, smul_add]; abel
  map_smul' s X := by
    apply BlockGMAAdjoint.ext
    simp only [RingHom.id_apply, BlockGMAAdjoint.toMatrix_sub, BlockGMAAdjoint.toMatrix_smul,
      matMulLeft_smul_aux, matMulRight_smul_aux, smul_sub, smul_comm q s]

/-- Definitional characterization of `frobTwistedIntertwiner`. -/
theorem frobTwistedIntertwiner_def (A : Matrix.GeneralLinearGroup d₁ S)
    (B : Matrix.GeneralLinearGroup d₂ S) (q : S) (X : BlockGMAAdjoint ρ₁ ρ₂ M) :
    frobTwistedIntertwiner (ρ₁ := ρ₁) (ρ₂ := ρ₂) (M := M) A B q X =
      ⟨matMulRight (matMulLeft (A : Matrix d₁ d₁ S) X.toMatrix) (↑B⁻¹ : Matrix d₂ d₂ S)⟩ -
        q • X := by rfl

/-- Evaluating `frobTwistedIntertwiner` at `ρ₁ Φ` and `ρ₂ Φ` gives `Φ • X - q • X`. -/
@[simp, grind =] theorem frobTwistedIntertwiner_apply_frob (Φ : D) (q : S)
    (X : BlockGMAAdjoint ρ₁ ρ₂ M) :
    frobTwistedIntertwiner (ρ₁ := ρ₁) (ρ₂ := ρ₂) (M := M) (ρ₁ Φ) (ρ₂ Φ) q X =
      Φ • X - q • X := by rfl

/-- **Automatic Tame Splitting under `q`-Ratio Disjointness**: if `frobTwistedIntertwiner` at `Φ`
is injective, then `N = 0`, `c ∘ ι = 0`, and `[c] ∈ unramifiedH1 S ι`. -/
theorem tame_monodromy_eq_zero_of_q_ratio_disjoint (ι : I →* D) (Φ : D) (q : S)
    {c : D → BlockGMAAdjoint ρ₁ ρ₂ M} (hc : IsOneCocycle D (BlockGMAAdjoint ρ₁ ρ₂ M) c)
    (hρ₁ : ∀ σ : I, ρ₁ (ι σ) = 1) (hρ₂ : ∀ σ : I, ρ₂ (ι σ) = 1)
    (t : I → S) (N : BlockGMAAdjoint ρ₁ ρ₂ M) (hcI : ∀ σ : I, c (ι σ) = t σ • N)
    {σ σ' : I} (hconj : Φ * ι σ * Φ⁻¹ = ι σ') (ht : t σ' = q * t σ)
    (hreg : Function.Injective (fun m : M ↦ t σ • m))
    (hinj : Function.Injective
      (frobTwistedIntertwiner (ρ₁ := ρ₁) (ρ₂ := ρ₂) (M := M) (ρ₁ Φ) (ρ₂ Φ) q)) :
    N = 0 ∧ (∀ τ : I, c (ι τ) = 0) ∧
      firstCohomologyMk D (BlockGMAAdjoint ρ₁ ρ₂ M) ⟨c, hc⟩ ∈
        unramifiedH1 S ι (BlockGMAAdjoint ρ₁ ρ₂ M) := by
  have hcomm := tame_monodromy_commutation ι Φ q hc hρ₁ hρ₂ t N hcI hconj ht hreg
  have hN : N = 0 := hinj <| by rw [frobTwistedIntertwiner_apply_frob, hcomm, sub_self, map_zero]
  have hc0 : ∀ τ : I, c (ι τ) = 0 := fun τ ↦ by rw [hcI τ, hN, smul_zero]
  exact ⟨hN, hc0, firstCohomologyMk_mem_unramifiedH1_of_eq_zero S ι ⟨c, hc⟩ hc0⟩

/-- In the `1 × 1` case over a domain `S` with torsion-free module `M`, `frobTwistedIntertwiner`
is injective whenever `A 0 0 ≠ q * B 0 0`. -/
theorem frobTwistedIntertwiner_injective_of_ne_q_mul [IsDomain S] [Module.IsTorsionFree S M]
    (ρ₁ : D →* Matrix.GeneralLinearGroup (Fin 1) S)
    (ρ₂ : D →* Matrix.GeneralLinearGroup (Fin 1) S)
    (A B : Matrix.GeneralLinearGroup (Fin 1) S) (q : S)
    (hne : (A : Matrix (Fin 1) (Fin 1) S) 0 0 ≠ q * (B : Matrix (Fin 1) (Fin 1) S) 0 0) :
    Function.Injective (frobTwistedIntertwiner (ρ₁ := ρ₁) (ρ₂ := ρ₂) (M := M) A B q) := by
  rw [injective_iff_map_eq_zero]; intro X hX
  have h00 : ((↑B⁻¹ : Matrix (Fin 1) (Fin 1) S) 0 0 *
      (A : Matrix (Fin 1) (Fin 1) S) 0 0 - q) • X.toMatrix 0 0 = 0 := by
    have h := congrArg (fun Y : BlockGMAAdjoint ρ₁ ρ₂ M ↦ Y.toMatrix 0 0) hX
    simp only [frobTwistedIntertwiner_def, BlockGMAAdjoint.toMatrix_sub,
      BlockGMAAdjoint.toMatrix_smul, BlockGMAAdjoint.toMatrix_zero, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.zero_apply, matMulRight_apply, matMulLeft_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_smul, ← sub_smul] at h
    exact h
  have hBinv : (B : Matrix (Fin 1) (Fin 1) S) 0 0 * (↑B⁻¹ : Matrix (Fin 1) (Fin 1) S) 0 0 = 1 := by
    simpa [Matrix.mul_apply] using congrArg (fun Z : Matrix (Fin 1) (Fin 1) S ↦ Z 0 0)
      (Units.mul_inv B)
  have hscaled : ((A : Matrix (Fin 1) (Fin 1) S) 0 0 - q * (B : Matrix (Fin 1) (Fin 1) S) 0 0) •
      X.toMatrix 0 0 = 0 := by
    have h := congrArg ((B : Matrix (Fin 1) (Fin 1) S) 0 0 • ·) h00
    rw [smul_zero, smul_smul, mul_sub, ← mul_assoc, hBinv, one_mul, mul_comm _ q] at h; exact h
  have hX00 : X.toMatrix 0 0 = 0 := (smul_eq_zero.mp hscaled).resolve_left (sub_ne_zero.mpr hne)
  apply BlockGMAAdjoint.ext; ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; exact hX00

/-- For general dimensions `d₁, d₂` over a field `k`, if `A` and `B` are diagonalizable with
eigenvalues `μ₁, μ₂` satisfying `μ₁ i ≠ q * μ₂ j` for all `i, j`, then `frobTwistedIntertwiner`
is injective. -/
theorem frobTwistedIntertwiner_injective_of_diag_eigenvalue_disjoint {k : Type*} [Field k]
    {N_mod : Type*} [AddCommGroup N_mod] [Module k N_mod]
    (ρ₁ : D →* Matrix.GeneralLinearGroup d₁ k) (ρ₂ : D →* Matrix.GeneralLinearGroup d₂ k)
    (A P₁ : Matrix.GeneralLinearGroup d₁ k) (B P₂ : Matrix.GeneralLinearGroup d₂ k)
    (μ₁ : d₁ → k) (μ₂ : d₂ → k) (q : k)
    (hA : (A : Matrix d₁ d₁ k) =
      (P₁ : Matrix d₁ d₁ k) * Matrix.diagonal μ₁ * (↑P₁⁻¹ : Matrix d₁ d₁ k))
    (hB : (B : Matrix d₂ d₂ k) =
      (P₂ : Matrix d₂ d₂ k) * Matrix.diagonal μ₂ * (↑P₂⁻¹ : Matrix d₂ d₂ k))
    (hdisj : ∀ (i : d₁) (j : d₂), μ₁ i ≠ q * μ₂ j) :
    Function.Injective (frobTwistedIntertwiner (ρ₁ := ρ₁) (ρ₂ := ρ₂) (M := N_mod) A B q) := by
  rw [injective_iff_map_eq_zero]; intro X hX
  have hAXB : matMulLeft (A : Matrix d₁ d₁ k) X.toMatrix =
      q • matMulRight X.toMatrix (B : Matrix d₂ d₂ k) := by
    have h1 : matMulRight (matMulLeft (A : Matrix d₁ d₁ k) X.toMatrix) (↑B⁻¹ : Matrix d₂ d₂ k) =
        q • X.toMatrix := sub_eq_zero.mp (congrArg BlockGMAAdjoint.toMatrix hX)
    have h2 := congrArg (fun Z ↦ matMulRight Z (B : Matrix d₂ d₂ k)) h1
    rw [← matMulRight_mul_aux, Units.inv_mul B, matMulRight_one_aux, matMulRight_smul_aux] at h2
    exact h2
  let Y : Matrix d₁ d₂ N_mod :=
    matMulRight (matMulLeft (↑P₁⁻¹ : Matrix d₁ d₁ k) X.toMatrix) (P₂ : Matrix d₂ d₂ k)
  have hdiag : matMulLeft (Matrix.diagonal μ₁) Y = q • matMulRight Y (Matrix.diagonal μ₂) := by
    have hP1A : (↑P₁⁻¹ : Matrix d₁ d₁ k) * (A : Matrix d₁ d₁ k) =
        Matrix.diagonal μ₁ * (↑P₁⁻¹ : Matrix d₁ d₁ k) := by
      rw [hA, ← mul_assoc, ← mul_assoc, Units.inv_mul P₁, one_mul]
    have hBP2 : (B : Matrix d₂ d₂ k) * (P₂ : Matrix d₂ d₂ k) =
        (P₂ : Matrix d₂ d₂ k) * Matrix.diagonal μ₂ := by
      rw [hB, mul_assoc, Units.inv_mul P₂, mul_one]
    calc matMulLeft (Matrix.diagonal μ₁) Y
        = matMulRight (matMulLeft (Matrix.diagonal μ₁ * (↑P₁⁻¹ : Matrix d₁ d₁ k)) X.toMatrix)
            (P₂ : Matrix d₂ d₂ k) := by rw [matMulLeft_matMulRight_comm_aux, ← matMulLeft_mul_aux]
      _ = matMulRight (matMulLeft (↑P₁⁻¹ : Matrix d₁ d₁ k)
            (matMulLeft (A : Matrix d₁ d₁ k) X.toMatrix)) (P₂ : Matrix d₂ d₂ k) := by
          rw [← hP1A, matMulLeft_mul_aux]
      _ = q • matMulRight (matMulLeft (↑P₁⁻¹ : Matrix d₁ d₁ k) X.toMatrix)
            ((B : Matrix d₂ d₂ k) * (P₂ : Matrix d₂ d₂ k)) := by
          rw [hAXB, matMulLeft_smul_aux, matMulRight_smul_aux,
            matMulLeft_matMulRight_comm_aux, ← matMulRight_mul_aux]
      _ = q • matMulRight Y (Matrix.diagonal μ₂) := by rw [hBP2, matMulRight_mul_aux]
  have hY : Y = 0 := by
    ext i j; have hij := congrArg (fun Z : Matrix d₁ d₂ N_mod ↦ Z i j) hdiag
    simp only [matMulLeft_apply, matMulRight_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      ite_smul, zero_smul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      smul_smul] at hij
    exact (smul_eq_zero.mp (by rw [sub_smul, hij, sub_self])).resolve_left
      (sub_ne_zero.mpr (hdisj i j))
  apply BlockGMAAdjoint.ext
  calc X.toMatrix
      = matMulRight (matMulLeft (P₁ : Matrix d₁ d₁ k) Y) (↑P₂⁻¹ : Matrix d₂ d₂ k) := by
        rw [matMulLeft_matMulRight_comm_aux, ← matMulLeft_mul_aux, Units.mul_inv P₁,
          matMulLeft_one_aux, ← matMulRight_mul_aux, Units.mul_inv P₂, matMulRight_one_aux]
    _ = 0 := by rw [hY]; ext i j; simp [matMulLeft_apply, matMulRight_apply]
end CommutationAndIntertwiner

section WeilDeligneVanishing
open TauCeti TauCeti.ClassFieldTheory
open scoped ValuativeRel

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Unramified norm character `w ↦ (q_F : E) ^ deg_F(w)` on `WeilGroup F`. -/
noncomputable def localWeilNormChar (E : Type*) [Field E] [CharZero E] : WeilGroup F →* Eˣ where
  toFun w := Units.mk0 ((Nat.card 𝓀[F] : E) ^ (weilDegree F w).toAdd) <| by
    have hq : (Nat.card 𝓀[F] : E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos.ne')
    exact zpow_ne_zero _ hq
  map_one' := by ext; simp
  map_mul' w₁ w₂ := by
    ext
    have hq : (Nat.card 𝓀[F] : E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos.ne')
    simp [map_mul, toAdd_mul, zpow_add₀ hq]

/-- Evaluation of `localWeilNormChar F E` on any `w : WeilGroup F`. -/
@[simp, grind =] theorem coe_localWeilNormChar (E : Type*) [Field E] [CharZero E]
    (w : WeilGroup F) :
    (localWeilNormChar F E w : E) = (Nat.card 𝓀[F] : E) ^ (weilDegree F w).toAdd := by rfl

/-- Evaluation of `localWeilNormChar` at a geometric Frobenius lift (`deg_F(Φ) = -1`). -/
theorem localWeilNormChar_of_weilDegree_neg_one {E : Type*} [Field E] [CharZero E]
    {Φ : WeilGroup F} (hΦ : (weilDegree F Φ).toAdd = -1) :
    (localWeilNormChar F E Φ : E) = (Nat.card 𝓀[F] : E)⁻¹ := by
  change (Nat.card 𝓀[F] : E) ^ (weilDegree F Φ).toAdd = (Nat.card 𝓀[F] : E)⁻¹
  rw [hΦ, zpow_neg_one]

/-- Canonical choice of geometric Frobenius lift `Φ_geom ∈ W_F` with `deg_F(Φ_geom) = -1`. -/
noncomputable def chosenGeomFrob : WeilGroup F :=
  (surjective_weilDegree F (Multiplicative.ofAdd (-1))).choose

/-- Degree characterization of `chosenGeomFrob F`. -/
@[simp]
theorem toAdd_weilDegree_chosenGeomFrob :
    (weilDegree F (chosenGeomFrob F)).toAdd = -1 :=
  congrArg Multiplicative.toAdd
    (surjective_weilDegree F (Multiplicative.ofAdd (-1))).choose_spec

/-- **Arithmetic Weil–Deligne representation** `(r, N)` of `WeilGroup F` on an `E`-vector space
`V` (`CharZero E`): `r|_{I_F}` has open kernel, `N` is nilpotent, and
`r(w) ∘ N ∘ r(w)⁻¹ = (q_F : E) ^ deg_F(w) • N` for all `w ∈ W_F`. -/
@[ext]
structure LocalWeilDeligneRep (E V : Type*) [Field E] [CharZero E]
    [AddCommGroup V] [Module E V] where
  /-- Underlying `W_F`-representation on `V`. -/
  r : Representation E (WeilGroup F) V
  /-- Open-kernel continuity of `r` on `inertiaSubgroup F`. -/
  open_inertia_ker :
    ∃ J : Subgroup (inertiaSubgroup F), IsOpen (J : Set (inertiaSubgroup F)) ∧
      ∀ u ∈ J, r (inertiaToWeil F u) = 1
  /-- Monodromy endomorphism `N ∈ End_E(V)`. -/
  N : Module.End E V
  /-- Nilpotence of `N`. -/
  nilpotent_N : IsNilpotent N
  /-- Monodromy commutation `r(w) ∘ N ∘ r(w)⁻¹ = ‖w‖_F • N`. -/
  comm : ∀ w : WeilGroup F, r w ∘ₗ N ∘ₗ r w⁻¹ = (localWeilNormChar F E w : E) • N

variable {E V : Type*} [Field E] [CharZero E] [AddCommGroup V] [Module E V]

/-- Applied form `r(w)(N v) = ‖w‖_F • N(r(w) v)` of monodromy commutation. -/
theorem LocalWeilDeligneRep.apply_N_eq (wd : LocalWeilDeligneRep F E V) (w : WeilGroup F) (v : V) :
    wd.r w (wd.N v) = (localWeilNormChar F E w : E) • wd.N (wd.r w v) := by
  simpa only [LinearMap.comp_apply, Representation.inv_self_apply, LinearMap.smul_apply] using
    LinearMap.congr_fun (wd.comm w) (wd.r w v)

/-- **Weil–Deligne Monodromy Vanishing**: for a `LocalWeilDeligneRep` extension with `wd.r`-stable
`V₁` satisfying `range wd.N ≤ V₁ ≤ ker wd.N`, if there is no nonzero `q_F⁻¹`-twisted intertwiner
between geometric Frobenius actions on `V ⧸ V₁` and `V₁`, then `wd.N = 0`. -/
theorem localWeilDeligneRep_intertwiner_eq_zero_of_q_ratio_disjoint
    (wd : LocalWeilDeligneRep F E V) (V₁ : Submodule E V)
    (hstab : ∀ w : WeilGroup F, V₁ ≤ V₁.comap (wd.r w))
    (hNrange : LinearMap.range wd.N ≤ V₁) (hNker : V₁ ≤ LinearMap.ker wd.N)
    (Φ : WeilGroup F) (hΦ : (weilDegree F Φ).toAdd = -1)
    (hdisj : ∀ f : (V ⧸ V₁) →ₗ[E] V₁,
      (wd.r Φ).restrict (hstab Φ) ∘ₗ f =
        ((Nat.card 𝓀[F] : E)⁻¹) • (f ∘ₗ Submodule.mapQ V₁ V₁ (wd.r Φ) (hstab Φ)) →
      f = 0) : wd.N = 0 := by
  let f : (V ⧸ V₁) →ₗ[E] V₁ :=
    Submodule.liftQ V₁ (wd.N.codRestrict V₁ fun v ↦ hNrange ⟨v, rfl⟩)
      (fun v hv ↦ LinearMap.mem_ker.mpr (Subtype.ext (hNker hv)))
  have hf_eq : (wd.r Φ).restrict (hstab Φ) ∘ₗ f =
      ((Nat.card 𝓀[F] : E)⁻¹) • (f ∘ₗ Submodule.mapQ V₁ V₁ (wd.r Φ) (hstab Φ)) := by
    apply LinearMap.ext; intro x
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      apply Subtype.ext
      have hnorm := localWeilNormChar_of_weilDegree_neg_one (E := E) F hΦ
      simpa [f, hnorm] using LocalWeilDeligneRep.apply_N_eq F wd Φ v
  ext v
  simpa [f] using congrArg (fun g : (V ⧸ V₁) →ₗ[E] V₁ ↦ (g (Submodule.Quotient.mk v) : V))
    (hdisj f hf_eq)

/-- Specialization of `localWeilDeligneRep_intertwiner_eq_zero_of_q_ratio_disjoint` to
`chosenGeomFrob F`. -/
theorem localWeilDeligneRep_intertwiner_eq_zero_at_chosenGeomFrob
    (wd : LocalWeilDeligneRep F E V) (V₁ : Submodule E V)
    (hstab : ∀ w : WeilGroup F, V₁ ≤ V₁.comap (wd.r w))
    (hNrange : LinearMap.range wd.N ≤ V₁) (hNker : V₁ ≤ LinearMap.ker wd.N)
    (hdisj : ∀ f : (V ⧸ V₁) →ₗ[E] V₁,
      (wd.r (chosenGeomFrob F)).restrict (hstab (chosenGeomFrob F)) ∘ₗ f =
        ((Nat.card 𝓀[F] : E)⁻¹) •
          (f ∘ₗ Submodule.mapQ V₁ V₁ (wd.r (chosenGeomFrob F)) (hstab (chosenGeomFrob F))) →
      f = 0) : wd.N = 0 :=
  localWeilDeligneRep_intertwiner_eq_zero_of_q_ratio_disjoint F wd V₁ hstab hNrange hNker
    (chosenGeomFrob F) (toAdd_weilDegree_chosenGeomFrob F) hdisj

/-- **Non-Vacuity and Sharpness Witness for `LocalWeilDeligneRep` and Monodromy Vanishing**:
for any non-archimedean local field `F` and any field `E` of characteristic zero:
1. *(Steinberg sharpness)* There exists `wd : LocalWeilDeligneRep F E (E × E)` with `wd.N ≠ 0`
   (Frobenius eigenvalues `q_F⁻¹` and `1` at `chosenGeomFrob F`, showing `q_F`-ratio disjointness
   is sharp).
2. *(Monodromy vanishing)* With `V₁ = E × {0}` (nontrivial and proper), there exists a
   `LocalWeilDeligneRep F E (E × E)` with trivial `W_F`-action preserving `V₁`, and every such
   `LocalWeilDeligneRep` with `range wd.N ≤ V₁ ≤ ker wd.N` satisfies `wd.N = 0` via
   `localWeilDeligneRep_intertwiner_eq_zero_at_chosenGeomFrob`. -/
theorem exists_localWeilDeligneRep_monodromy_vanishing_and_sharpness_witness :
    (∃ wd : LocalWeilDeligneRep F E (E × E), wd.N ≠ 0) ∧
    (∃ (V₁ : Submodule E (E × E)), V₁ ≠ ⊥ ∧ V₁ ≠ ⊤ ∧
      (∃ wd : LocalWeilDeligneRep F E (E × E),
        wd.r = Representation.trivial E (WeilGroup F) (E × E) ∧
        (∀ w : WeilGroup F, V₁ ≤ V₁.comap (wd.r w)) ∧
        LinearMap.range wd.N ≤ V₁ ∧ V₁ ≤ LinearMap.ker wd.N) ∧
      ∀ wd : LocalWeilDeligneRep F E (E × E),
        wd.r = Representation.trivial E (WeilGroup F) (E × E) →
        LinearMap.range wd.N ≤ V₁ → V₁ ≤ LinearMap.ker wd.N → wd.N = 0) := by
  let rSt : Representation E (WeilGroup F) (E × E) :=
    { toFun := fun w ↦
        { toFun := fun p ↦ ((localWeilNormChar F E w : E) * p.1, p.2)
          map_add' := fun p q ↦ Prod.ext (mul_add _ _ _) rfl
          map_smul' := fun a p ↦ Prod.ext (by simp [mul_left_comm]) rfl }
      map_one' := by
        apply LinearMap.ext; rintro ⟨x, y⟩; exact Prod.ext (by simp) rfl
      map_mul' := fun w₁ w₂ ↦ by
        apply LinearMap.ext; rintro ⟨x, y⟩
        exact Prod.ext (by simp [map_mul, Units.val_mul, mul_assoc]) rfl }
  let NSt : Module.End E (E × E) :=
    { toFun := fun p ↦ (p.2, 0)
      map_add' := fun _ _ ↦ Prod.ext rfl (add_zero 0).symm
      map_smul' := fun _ _ ↦ Prod.ext rfl (smul_zero _).symm }
  let wdSt : LocalWeilDeligneRep F E (E × E) :=
    { r := rSt
      open_inertia_ker := ⟨⊤, isOpen_univ, fun u _ ↦ by
        apply LinearMap.ext; rintro ⟨x, y⟩
        refine Prod.ext ?_ rfl
        change (localWeilNormChar F E (inertiaToWeil F u) : E) * x = x
        rw [coe_localWeilNormChar, weilDegree_inertiaToWeil, toAdd_one, zpow_zero, one_mul]⟩
      N := NSt
      nilpotent_N := ⟨2, by
        apply LinearMap.ext; rintro ⟨x, y⟩
        exact Prod.ext rfl rfl⟩
      comm := fun w ↦ by
        apply LinearMap.ext; rintro ⟨x, y⟩
        refine Prod.ext rfl ?_
        change (0 : E) = (localWeilNormChar F E w : E) * 0
        simp }
  have hNSt_ne : wdSt.N ≠ 0 := fun h0 ↦
    one_ne_zero (congrArg (fun f : Module.End E (E × E) ↦ (f (0, 1)).1) h0)
  let V₁ : Submodule E (E × E) := LinearMap.range (LinearMap.inl E E E)
  have hV₁_ne_bot : V₁ ≠ ⊥ := fun hbot ↦ by
    have hmem : ((1 : E), (0 : E)) ∈ V₁ := ⟨1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.fst hmem)
  have hV₁_ne_top : V₁ ≠ ⊤ := fun htop ↦ by
    have hmem : ((0 : E), (1 : E)) ∈ V₁ := htop ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := hmem
    exact one_ne_zero (congrArg Prod.snd ha).symm
  let wdTriv : LocalWeilDeligneRep F E (E × E) :=
    { r := Representation.trivial E (WeilGroup F) (E × E)
      open_inertia_ker := ⟨⊤, isOpen_univ, fun _ _ ↦ rfl⟩
      N := 0
      nilpotent_N := ⟨1, pow_one 0⟩
      comm := fun _ ↦ by simp }
  refine ⟨⟨wdSt, hNSt_ne⟩, V₁, hV₁_ne_bot, hV₁_ne_top,
    ⟨wdTriv, rfl, fun _ _ hv ↦ hv, by simp [wdTriv], by simp [wdTriv]⟩,
    fun wd hr hrange hker ↦ ?_⟩
  have hstab : ∀ w : WeilGroup F, V₁ ≤ V₁.comap (wd.r w) := fun w v hv ↦ by
    change wd.r w v ∈ V₁; rw [hr]; exact hv
  refine localWeilDeligneRep_intertwiner_eq_zero_at_chosenGeomFrob F wd V₁ hstab hrange hker
    fun f hf ↦ ?_
  have hq_gt : 1 < Nat.card 𝓀[F] := Finite.one_lt_card
  have hq_inv_ne : (Nat.card 𝓀[F] : E)⁻¹ ≠ 1 := by
    intro h1
    have hq_ne0 : (Nat.card 𝓀[F] : E) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq_eq1 : (Nat.card 𝓀[F] : E) = ((1 : ℕ) : E) := by
      have hmul := congrArg (fun z : E ↦ (Nat.card 𝓀[F] : E) * z) h1
      rw [mul_inv_cancel₀ hq_ne0, mul_one] at hmul
      simpa using hmul.symm
    exact (Nat.ne_of_gt hq_gt) (Nat.cast_injective (R := E) hq_eq1)
  apply LinearMap.ext; intro x; apply Subtype.ext
  have hfx := congrArg (fun g : ((E × E) ⧸ V₁) →ₗ[E] V₁ ↦ (g x : E × E)) hf
  have hr_id : wd.r (chosenGeomFrob F) = LinearMap.id := by rw [hr]; rfl
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.restrict_apply,
    hr_id, LinearMap.id_apply, Submodule.coe_smul] at hfx
  have hmapQ_id : ∀ h, V₁.mapQ V₁ LinearMap.id h x = x := fun h ↦ by
    induction x using Submodule.Quotient.induction_on with
    | H v => rfl
  rw [hmapQ_id] at hfx
  have hsub : (1 - (Nat.card 𝓀[F] : E)⁻¹) • (f x : E × E) = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]; exact hfx
  have hcoef : (1 : E) - (Nat.card 𝓀[F] : E)⁻¹ ≠ 0 := sub_ne_zero.mpr hq_inv_ne.symm
  exact (smul_eq_zero.mp hsub).resolve_left hcoef
end WeilDeligneVanishing

section WeightPurity
/-- **Weight-Purity `H¹_f = H¹_ur`**: if `H¹_ur(D, I; V) ≤ H¹_f ≤ H¹(D, V)`, the ramified quotient
embeds linearly into `Hom_k(H⁰(D, W_dual), k)`, and `H⁰(D, W_dual) = 0`, then `H¹_ur = ⊤` and
`H¹_f = H¹_ur`. -/
theorem h1f_eq_unramifiedH1_of_dual_invariants_zero {k I D V W_dual : Type*} [CommRing k]
    [Group I] [Group D]
    [AddCommGroup V] [Module k V] [DistribMulAction D V] [SMulCommClass D k V]
    [AddCommGroup W_dual] [Module k W_dual] [DistribMulAction D W_dual] [SMulCommClass D k W_dual]
    (ι : I →* D) (H1f : Submodule k (FirstCohomology D V)) (hle : unramifiedH1 k ι V ≤ H1f)
    (ψ : (FirstCohomology D V ⧸ unramifiedH1 k ι V) →ₗ[k]
      (fixedPointsSubmodule k D W_dual →ₗ[k] k))
    (hψ : Function.Injective ψ) (hH0 : fixedPointsSubmodule k D W_dual = ⊥) :
    unramifiedH1 k ι V = ⊤ ∧ H1f = unramifiedH1 k ι V := by
  have hur : unramifiedH1 k ι V = ⊤ := by
    rw [eq_top_iff]; intro x _; rw [← Submodule.Quotient.mk_eq_zero]
    apply hψ; ext ⟨w, hw⟩
    have hw0 : (⟨w, hw⟩ : fixedPointsSubmodule k D W_dual) = 0 :=
      Subtype.ext (by rwa [hH0, Submodule.mem_bot] at hw)
    simp [hw0]
  exact ⟨hur, le_antisymm (hur.symm ▸ le_top) hle⟩
end WeightPurity

end TameMonodromy

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def tameMulTwoAut : Multiplicative ℤ →* MulAut (Multiplicative ℚ) where
  toFun n :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((2 : ℚ) ^ (Multiplicative.toAdd n) *
        Multiplicative.toAdd x)
      invFun := fun x ↦ Multiplicative.ofAdd ((2 : ℚ) ^ (-(Multiplicative.toAdd n)) *
        Multiplicative.toAdd x)
      left_inv := fun x ↦ by
        change Multiplicative.ofAdd ((2 : ℚ) ^ (-(Multiplicative.toAdd n)) *
          ((2 : ℚ) ^ (Multiplicative.toAdd n) * Multiplicative.toAdd x)) = x
        rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), neg_add_cancel, zpow_zero,
          one_mul]; rfl
      right_inv := fun x ↦ by
        change Multiplicative.ofAdd ((2 : ℚ) ^ (Multiplicative.toAdd n) *
          ((2 : ℚ) ^ (-(Multiplicative.toAdd n)) * Multiplicative.toAdd x)) = x
        rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), add_neg_cancel, zpow_zero,
          one_mul]; rfl
      map_mul' := fun x y ↦ by
        change Multiplicative.ofAdd ((2 : ℚ) ^ (Multiplicative.toAdd n) *
          (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
          Multiplicative.ofAdd ((2 : ℚ) ^ (Multiplicative.toAdd n) * Multiplicative.toAdd x +
            (2 : ℚ) ^ (Multiplicative.toAdd n) * Multiplicative.toAdd y)
        rw [mul_add] }
  map_one' := by
    ext x; change (2 : ℚ) ^ (0 : ℤ) * Multiplicative.toAdd x = Multiplicative.toAdd x; simp
  map_mul' m n := by
    ext x
    change (2 : ℚ) ^ (Multiplicative.toAdd m + Multiplicative.toAdd n) * Multiplicative.toAdd x =
      (2 : ℚ) ^ (Multiplicative.toAdd m) *
        ((2 : ℚ) ^ (Multiplicative.toAdd n) * Multiplicative.toAdd x)
    rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), mul_assoc]

private def tameScalarRep (α : ℚˣ) :
    (Multiplicative ℚ ⋊[tameMulTwoAut] Multiplicative ℤ) →*
      Matrix.GeneralLinearGroup (Fin 1) ℚ :=
  let toGL : ℚˣ →* Matrix.GeneralLinearGroup (Fin 1) ℚ :=
    { toFun := fun u ↦
        ⟨Matrix.of fun _ _ ↦ (u : ℚ), Matrix.of fun _ _ ↦ (↑u⁻¹ : ℚ),
          by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [Matrix.mul_apply],
          by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [Matrix.mul_apply]⟩
      map_one' := by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
      map_mul' := fun u v ↦ by ext i j; simp [Matrix.mul_apply] }
  let zpowHom : Multiplicative ℤ →* ℚˣ :=
    { toFun := fun n ↦ α ^ (Multiplicative.toAdd n), map_one' := zpow_zero α,
      map_mul' := fun m n ↦ zpow_add α _ _ }
  (toGL.comp zpowHom).comp SemidirectProduct.rightHom

private lemma tameScalarRep_inl (α : ℚˣ) (σ : Multiplicative ℚ) :
    tameScalarRep α (SemidirectProduct.inl σ) = 1 := by
  ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [tameScalarRep]

private lemma tameScalarRep_apply (α : ℚˣ) (g : Multiplicative ℚ ⋊[tameMulTwoAut] Multiplicative ℤ)
    (i j : Fin 1) :
    (tameScalarRep α g : Matrix (Fin 1) (Fin 1) ℚ) i j =
      (α : ℚ) ^ (Multiplicative.toAdd g.right) := by
  simp [tameScalarRep, Units.val_zpow_eq_zpow_val]

private lemma tameScalarRep_inv_apply (α : ℚˣ)
    (g : Multiplicative ℚ ⋊[tameMulTwoAut] Multiplicative ℤ) (i j : Fin 1) :
    (↑(tameScalarRep α g)⁻¹ : Matrix (Fin 1) (Fin 1) ℚ) i j =
      ((α : ℚ) ^ (Multiplicative.toAdd g.right))⁻¹ := by
  simp [tameScalarRep, Units.val_zpow_eq_zpow_val]

/-- **Concrete Tame Splitting and Sharpness Witness**: on `Multiplicative ℚ ⋊ Multiplicative ℤ`
with Frobenius acting by `q = 2` on inertia, every tame `1`-cocycle splits (`N = 0` and
`[c] ∈ unramifiedH1`) whenever `α₁ ≠ 2 * α₂`, whereas at `α₁ = 2`, `α₂ = 1` there exists a
nonzero ramified tame cocycle whose class does not lie in `unramifiedH1`. -/
theorem exists_tame_q_ratio_disjoint_splitting_and_sharpness_witness :
    ∃ (I D : Type) (_ : Group I) (_ : Group D) (ι : I →* D) (Φ : D)
      (rep : ℚˣ → D →* Matrix.GeneralLinearGroup (Fin 1) ℚ),
      (∀ α : ℚˣ, ∀ σ : I, rep α (ι σ) = 1) ∧
      (∀ α : ℚˣ, (rep α Φ : Matrix (Fin 1) (Fin 1) ℚ) 0 0 = (α : ℚ)) ∧
      (∀ (α₁ α₂ : ℚˣ), (α₁ : ℚ) ≠ 2 * (α₂ : ℚ) →
        ∀ (c : D → BlockGMAAdjoint (rep α₁) (rep α₂) ℚ)
          (hc : IsOneCocycle D (BlockGMAAdjoint (rep α₁) (rep α₂) ℚ) c)
          (t : I → ℚ) (N : BlockGMAAdjoint (rep α₁) (rep α₂) ℚ),
          (∀ σ : I, c (ι σ) = t σ • N) →
          (∃ σ σ' : I, Φ * ι σ * Φ⁻¹ = ι σ' ∧ t σ' = 2 * t σ ∧ t σ ≠ 0) →
          N = 0 ∧
            firstCohomologyMk D (BlockGMAAdjoint (rep α₁) (rep α₂) ℚ) ⟨c, hc⟩ ∈
              unramifiedH1 ℚ ι (BlockGMAAdjoint (rep α₁) (rep α₂) ℚ)) ∧
      (∃ (α₁ α₂ : ℚˣ) (c : D → BlockGMAAdjoint (rep α₁) (rep α₂) ℚ)
          (hc : IsOneCocycle D (BlockGMAAdjoint (rep α₁) (rep α₂) ℚ) c),
        (α₁ : ℚ) = 2 * (α₂ : ℚ) ∧
        firstCohomologyMk D (BlockGMAAdjoint (rep α₁) (rep α₂) ℚ) ⟨c, hc⟩ ∉
          unramifiedH1 ℚ ι (BlockGMAAdjoint (rep α₁) (rep α₂) ℚ)) := by
  let D := Multiplicative ℚ ⋊[tameMulTwoAut] Multiplicative ℤ
  let ι : Multiplicative ℚ →* D := SemidirectProduct.inl
  let Φ : D := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))
  refine ⟨Multiplicative ℚ, D, inferInstance, inferInstance, ι, Φ, tameScalarRep,
    tameScalarRep_inl, fun α ↦ by rw [tameScalarRep_apply]; simp [Φ], ?_, ?_⟩
  · intro α₁ α₂ hne c hc t N hcI ⟨σ, σ', hconj, ht, htne⟩
    have hreg : Function.Injective (fun m : ℚ ↦ t σ • m) := fun _ _ hxy ↦ mul_left_cancel₀ htne hxy
    have hne' : (tameScalarRep α₁ Φ : Matrix (Fin 1) (Fin 1) ℚ) 0 0 ≠
        2 * (tameScalarRep α₂ Φ : Matrix (Fin 1) (Fin 1) ℚ) 0 0 := by
      rw [tameScalarRep_apply, tameScalarRep_apply]; simpa [Φ] using hne
    have hsplit := tame_monodromy_eq_zero_of_q_ratio_disjoint ι Φ 2 hc
      (tameScalarRep_inl α₁) (tameScalarRep_inl α₂) t N hcI hconj ht hreg
      (frobTwistedIntertwiner_injective_of_ne_q_mul _ _ _ _ 2 hne')
    exact ⟨hsplit.1, hsplit.2.2⟩
  · let α₁ : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num); let α₂ : ℚˣ := 1
    let c : D → BlockGMAAdjoint (tameScalarRep α₁) (tameScalarRep α₂) ℚ :=
      fun g ↦ ⟨Matrix.of fun _ _ ↦ Multiplicative.toAdd g.left⟩
    have hc : IsOneCocycle D (BlockGMAAdjoint (tameScalarRep α₁) (tameScalarRep α₂) ℚ) c := by
      intro g₁ g₂; apply BlockGMAAdjoint.ext; ext i j
      simp only [c, BlockGMAAdjoint.toMatrix_add, BlockGMAAdjoint.toMatrix_smul_group,
        Matrix.add_apply, Matrix.of_apply, matMulRight_apply, matMulLeft_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_eq_mul,
        tameScalarRep_apply, tameScalarRep_inv_apply]
      change Multiplicative.toAdd g₁.left +
          (2 : ℚ) ^ (Multiplicative.toAdd g₁.right) * Multiplicative.toAdd g₂.left = _
      simp [α₁, α₂]
    refine ⟨α₁, α₂, c, hc, by simp [α₁, α₂], ?_⟩
    rw [mem_unramifiedH1_iff, cohomPullbackLinearMap_apply_firstCohomologyMk,
      firstCohomologyLinearMk_apply, firstCohomologyMk_eq_zero_iff_exists]
    rintro ⟨m, hm⟩
    have h1 := congrArg (fun X : PullbackAction ι _ ↦ X.val.toMatrix 0 0)
      (hm (Multiplicative.ofAdd (1 : ℚ)))
    simp only [cocyclePullbackLinearMap_apply_val, PullbackAction.val_sub,
      PullbackAction.val_smul_group, BlockGMAAdjoint.toMatrix_sub,
      BlockGMAAdjoint.toMatrix_smul_group, Matrix.sub_apply] at h1
    change (c (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ℚ)))).toMatrix 0 0 =
      matMulRight (matMulLeft (tameScalarRep α₁ (SemidirectProduct.inl _) : Matrix (Fin 1) _ ℚ)
        m.val.toMatrix) (↑(tameScalarRep α₂ (SemidirectProduct.inl _))⁻¹ : Matrix (Fin 1) _ ℚ)
        0 0 - m.val.toMatrix 0 0 at h1
    rw [tameScalarRep_inl, tameScalarRep_inl, inv_one, Units.val_one, matMulLeft_one_aux,
      matMulRight_one_aux, sub_self] at h1
    simp [c] at h1

/-- **Concrete `blockGMA` Unramified Cocycle Witness**: over `ℤ`, there exists a nontrivial
representation `ρ` of `Multiplicative ℤ × Multiplicative ℤ` into a `blockGMA` unit group trivial
on the inertia factor `MonoidHom.inl`, yielding a nonzero unramified class in `unramifiedH1`. -/
theorem exists_unramified_blockGMA_cocycle_witness :
    ∃ (B C : Submodule ℤ ℤ)
      (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap ℤ ℤ))
      (hI : reducibilityIdeal B C ≤ (⊥ : Ideal ℤ))
      (ρ : (Multiplicative ℤ × Multiplicative ℤ) →* (blockGMA (Fin 1) (Fin 1) B C hBC)ˣ)
      (φ : B →ₗ[ℤ] ℤ),
      (∀ σ : Multiplicative ℤ, ρ (MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℤ) σ) = 1) ∧
      gmaCocycleClass (S := ℤ) ℤ Function.injective_id hI (by simp) ρ φ ∈
        unramifiedH1 ℤ (MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℤ)) _ ∧
      gmaCocycleClass (S := ℤ) ℤ Function.injective_id hI (by simp) ρ φ ≠ 0 := by
  let B : Submodule ℤ ℤ := ⊤; let C : Submodule ℤ ℤ := ⊥
  have hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap ℤ ℤ) := fun b _ c _ ↦ ⟨b * c, rfl⟩
  have hI : reducibilityIdeal B C ≤ (⊥ : Ideal ℤ) := fun r hr ↦ by
    rw [mem_reducibilityIdeal_iff] at hr
    have hmul : B * C = ⊥ := by simp [C]
    rw [hmul, Submodule.mem_bot] at hr; simpa using hr
  let mkUnip : ℤ → blockGMA (Fin 1) (Fin 1) B C hBC := fun n ↦
    blockGMAMk (hBC := hBC) 1 (Matrix.of fun _ _ ↦ ⟨n, trivial⟩) 0 1
  have hmk_mul : ∀ m n : ℤ, mkUnip (m + n) = mkUnip m * mkUnip n := fun m n ↦ by
    apply Subtype.ext; ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [mkUnip, coe_blockGMAMk, Matrix.mul_apply, Fintype.sum_sum_type, Fin.eq_zero, add_comm]
  have hmk_zero : mkUnip 0 = 1 := by
    apply Subtype.ext; ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [mkUnip, coe_blockGMAMk, Fin.eq_zero]
  let ρ : (Multiplicative ℤ × Multiplicative ℤ) →* (blockGMA (Fin 1) (Fin 1) B C hBC)ˣ :=
    { toFun := fun g ↦
        ⟨mkUnip (Multiplicative.toAdd g.2), mkUnip (-Multiplicative.toAdd g.2),
          by rw [← hmk_mul, add_neg_cancel, hmk_zero],
          by rw [← hmk_mul, neg_add_cancel, hmk_zero]⟩
      map_one' := by ext : 1; exact hmk_zero
      map_mul' := fun g₁ g₂ ↦ by ext : 1; exact hmk_mul _ _ }
  let φ : B →ₗ[ℤ] ℤ := B.subtype
  have htriv : ∀ σ : Multiplicative ℤ,
      ρ (MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℤ) σ) = 1 := fun _ ↦ by
    ext : 1; exact hmk_zero
  refine ⟨B, C, hBC, hI, ρ, φ, htriv,
    gmaCocycleClass_mem_unramifiedH1_of_inertia_trivial _ ℤ Function.injective_id hI (by simp)
      ρ φ htriv, ?_⟩
  intro hzero
  rw [gmaCocycleClass_apply, firstCohomologyMk_eq_zero_iff_exists] at hzero
  obtain ⟨m, hm⟩ := hzero
  have hval := congrArg (fun X : BlockGMAAdjoint _ _ ℤ ↦ X.toMatrix 0 0)
    (hm (1, Multiplicative.ofAdd (1 : ℤ)))
  have hL : blockGMADiagLeftRep (S := ℤ) Function.injective_id hI (by simp) ρ
      (1, Multiplicative.ofAdd (1 : ℤ)) = 1 := by
    ext i j; rw [coe_blockGMADiagLeftRep]
    change blockGMADiagLeft (mkUnip 1) i j = (1 : Matrix (Fin 1) (Fin 1) ℤ) i j
    rw [blockGMADiagLeft_blockGMAMk Function.injective_id]
  have hR : blockGMADiagRightRep (S := ℤ) Function.injective_id hI (by simp) ρ
      (1, Multiplicative.ofAdd (1 : ℤ)) = 1 := by
    ext i j; rw [coe_blockGMADiagRightRep]
    change blockGMADiagRight (mkUnip 1) i j = (1 : Matrix (Fin 1) (Fin 1) ℤ) i j
    rw [blockGMADiagRight_blockGMAMk Function.injective_id]
  simp only [toMatrix_gmaCocycle, BlockGMAAdjoint.toMatrix_sub,
    BlockGMAAdjoint.toMatrix_smul_group, hL, hR, inv_one, Units.val_one, Matrix.sub_apply] at hval
  rw [matMulLeft_one_aux, matMulRight_one_aux, matMulRight_one_aux, sub_self] at hval
  have hUR : blockGMAUpperRight (ρ (1, Multiplicative.ofAdd (1 : ℤ)) :
      blockGMA (Fin 1) (Fin 1) B C hBC) = Matrix.of fun _ _ ↦ ⟨(1 : ℤ), trivial⟩ :=
    blockGMAUpperRight_blockGMAMk _ _ _ _
  rw [hUR] at hval
  simp [φ] at hval

end Witnesses

end NumberTheory.CrystallineGMASelmerFitting
