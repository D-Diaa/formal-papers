module

public import PaperLib.RingTheory.NovikovModule.FilteredHomology.IsomorphismLifting
public import PaperLib.RingTheory.NovikovModule.Perturbation.Contraction

/-!
# Coproducts, Mapping Cones, and Filtered Quasi-Isomorphism Lifting

On binary coproducts of potential-weighted generator sets `Sum.elim F₁ F₀`, the completed Novikov
module splits canonically as a continuous $R$-linear homeomorphism
$\widehat{M}_R(F_1 \sqcup F_0) \simeq_{L, R} \widehat{M}_R(F_1) \times \widehat{M}_R(F_0)$
(`sumPotentialsContinuousLinearEquiv`), preserving every potential stage $U_C^R$ and every
finite-window quotient $U_C^R / U_{C - \eta}^R$ (`sumWindowQuotientLinearEquiv`). Transporting
`LinearMap.mappingCone d₁ d₀ φ` across this splitting yields the filtered mapping cone
`sumMappingCone d₁ d₀ φ`, reducing filtered quasi-isomorphism lifting
(`bijective_homologyMap_of_forall_bijective_windowMap`, `homologyEquivOfBijectiveWindowMap`) to
global acyclicity of `sumMappingCone`.

The module closes with active `[Nontrivial]` witnesses on `NovikovModule ℤ pairNatPotential` and
`NovikovModule ℤ negNatPotential`, exhibiting an exact deformed differential
`pairLevelwiseDiff + pairContractingPerturb` and a filtered quasi-isomorphism
`LinearMap.id + negDownwardShift` acting on concrete nontrivial homology.

## Main declarations

* `NovikovModule.sumPotentialsLinearEquiv`,
  `NovikovModule.mem_potentialFiltration_sum_iff`,
  `NovikovModule.mem_potentialSubmodule_sum_iff`,
  `NovikovModule.map_sumPotentialsLinearEquiv_potentialSubmodule`,
  `NovikovModule.continuous_sumPotentialsLinearEquiv`,
  `NovikovModule.continuous_sumPotentialsLinearEquiv_symm`,
  `NovikovModule.sumPotentialsContinuousLinearEquiv`,
  `NovikovModule.sumPotentialSubmoduleLinearEquiv`,
  `NovikovModule.sumWindowQuotientLinearEquiv`,
  `NovikovModule.sumMappingCone`,
  `NovikovModule.sumMappingCone_comp_self`,
  `NovikovModule.hasPotentialShift_sumMappingCone`,
  `NovikovModule.ker_le_range_sumMappingCone_iff`,
  `NovikovModule.windowMap_sumMappingCone`,
  `NovikovModule.bijective_homologyMap_of_forall_bijective_windowMap`,
  `NovikovModule.homologyEquivOfBijectiveWindowMap`,
  `NovikovModule.homologyEquivOfBijectiveWindowMap_mk`: binary coproduct splittings,
  filtered mapping cone, and filtered quasi-isomorphism lifting from window slices.
* `NovikovModule.pairNatPotential`, `NovikovModule.pairLevelwiseDiff`,
  `NovikovModule.pairLevelwiseHomotopy`, `NovikovModule.pairContractingPerturb`,
  `NovikovModule.ker_eq_range_pairDeformedDiff`,
  `NovikovModule.subsingleton_homology_pairDeformedDiff`,
  `NovikovModule.instNontrivialZeroHomologyNegNatPotential`,
  `NovikovModule.bijective_homologyMap_id_add_negDownwardShift`: active `[Nontrivial]`
  acyclicity and quasi-isomorphism witnesses.
-/

@[expose] public section

noncomputable section

namespace NovikovModule

open TauCeti (NovikovModule)
open TauCeti.NovikovModule
open PaperLib.NovikovModule

/-! ### 1. Binary coproducts, mapping cones, and filtered quasi-isomorphism lifting -/

section CoproductAndQuasiIsomorphism

variable {R S₁ S₀ : Type*} [Ring R] {F₁ : S₁ → ℝ} {F₀ : S₀ → ℝ}

variable (R F₁ F₀) in
/-- Explicit $R$-linear equivalence
$\widehat{M}_R(F_1 \sqcup F_0) \simeq_R \widehat{M}_R(F_1) \times \widehat{M}_R(F_0)$. -/
def sumPotentialsLinearEquiv :
    NovikovModule R (Sum.elim F₁ F₀) ≃ₗ[R] NovikovModule R F₁ × NovikovModule R F₀ where
  toFun a :=
    (⟨a.val ∘ Sum.inl, mem_iff.2 fun C ↦
      ((finite_gt a C).preimage Sum.inl_injective.injOn).subset fun _ ⟨ha, hC⟩ ↦ ⟨ha, hC⟩⟩,
     ⟨a.val ∘ Sum.inr, mem_iff.2 fun C ↦
      ((finite_gt a C).preimage Sum.inr_injective.injOn).subset fun _ ⟨ha, hC⟩ ↦ ⟨ha, hC⟩⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p :=
    ⟨Sum.elim p.1.val p.2.val, mem_iff.2 fun C ↦ by
      refine (((finite_gt p.1 C).image Sum.inl).union
        ((finite_gt p.2 C).image Sum.inr)).subset ?_
      rintro (s₁ | s₀) ⟨ha, hC⟩
      · exact Set.mem_union_left _ ⟨s₁, ⟨ha, hC⟩, rfl⟩
      · exact Set.mem_union_right _ ⟨s₀, ⟨ha, hC⟩, rfl⟩⟩
  left_inv a := by ext (s₁ | s₀) <;> rfl
  right_inv p := by ext <;> rfl

/-- First component of `sumPotentialsLinearEquiv R F₁ F₀ a` evaluated at `s₁ : S₁`. -/
@[simp, grind =]
theorem sumPotentialsLinearEquiv_fst_val (a : NovikovModule R (Sum.elim F₁ F₀)) (s₁ : S₁) :
    (sumPotentialsLinearEquiv R F₁ F₀ a).1.val s₁ = a.val (Sum.inl s₁) := rfl

/-- Second component of `sumPotentialsLinearEquiv R F₁ F₀ a` evaluated at `s₀ : S₀`. -/
@[simp, grind =]
theorem sumPotentialsLinearEquiv_snd_val (a : NovikovModule R (Sum.elim F₁ F₀)) (s₀ : S₀) :
    (sumPotentialsLinearEquiv R F₁ F₀ a).2.val s₀ = a.val (Sum.inr s₀) := rfl

/-- Left summand evaluation of `(sumPotentialsLinearEquiv R F₁ F₀).symm p`. -/
@[simp, grind =]
theorem sumPotentialsLinearEquiv_symm_val_inl
    (p : NovikovModule R F₁ × NovikovModule R F₀) (s₁ : S₁) :
    ((sumPotentialsLinearEquiv R F₁ F₀).symm p).val (Sum.inl s₁) = p.1.val s₁ := rfl

/-- Right summand evaluation of `(sumPotentialsLinearEquiv R F₁ F₀).symm p`. -/
@[simp, grind =]
theorem sumPotentialsLinearEquiv_symm_val_inr
    (p : NovikovModule R F₁ × NovikovModule R F₀) (s₀ : S₀) :
    ((sumPotentialsLinearEquiv R F₁ F₀).symm p).val (Sum.inr s₀) = p.2.val s₀ := rfl

/-- Potential filtration decomposition on `Sum.elim F₁ F₀`. -/
theorem mem_potentialFiltration_sum_iff {C : ℝ} {a : NovikovModule R (Sum.elim F₁ F₀)} :
    a ∈ potentialFiltration R (Sum.elim F₁ F₀) C ↔
      (sumPotentialsLinearEquiv R F₁ F₀ a).1 ∈ potentialFiltration R F₁ C ∧
        (sumPotentialsLinearEquiv R F₁ F₀ a).2 ∈ potentialFiltration R F₀ C := by
  rw [mem_potentialFiltration, mem_potentialFiltration, mem_potentialFiltration]
  refine ⟨fun h ↦ ⟨fun s₁ hs₁ ↦ h (Sum.inl s₁) hs₁, fun s₀ hs₀ ↦ h (Sum.inr s₀) hs₀⟩, ?_⟩
  rintro ⟨h₁, h₀⟩ (s₁ | s₀) hs
  · exact h₁ s₁ hs
  · exact h₀ s₀ hs

/-- Potential submodule decomposition on `Sum.elim F₁ F₀`. -/
theorem mem_potentialSubmodule_sum_iff {C : ℝ} {a : NovikovModule R (Sum.elim F₁ F₀)} :
    a ∈ potentialSubmodule R (Sum.elim F₁ F₀) C ↔
      (sumPotentialsLinearEquiv R F₁ F₀ a).1 ∈ potentialSubmodule R F₁ C ∧
        (sumPotentialsLinearEquiv R F₁ F₀ a).2 ∈ potentialSubmodule R F₀ C := by
  simp only [mem_potentialSubmodule_iff_mem_potentialFiltration, mem_potentialFiltration_sum_iff]

/-- Under `sumPotentialsLinearEquiv`, `potentialSubmodule R (Sum.elim F₁ F₀) C` maps onto
`(potentialSubmodule R F₁ C).prod (potentialSubmodule R F₀ C)`. -/
theorem map_sumPotentialsLinearEquiv_potentialSubmodule (C : ℝ) :
    (potentialSubmodule R (Sum.elim F₁ F₀) C).map
        (sumPotentialsLinearEquiv R F₁ F₀).toLinearMap =
      (potentialSubmodule R F₁ C).prod (potentialSubmodule R F₀ C) := by
  ext p; rw [Submodule.mem_map_equiv]; exact mem_potentialSubmodule_sum_iff

/-- Continuity of `sumPotentialsLinearEquiv` for the potential-cutoff topologies. -/
theorem continuous_sumPotentialsLinearEquiv :
    Continuous (sumPotentialsLinearEquiv R F₁ F₀) :=
  Continuous.prodMk
    (continuous_of_mem_potentialFiltration_add (C := 0)
      (f := (LinearMap.fst R (NovikovModule R F₁) (NovikovModule R F₀)).comp
        (sumPotentialsLinearEquiv R F₁ F₀).toLinearMap)
      fun _ _ ha ↦ by rw [add_zero]; exact (mem_potentialFiltration_sum_iff.1 ha).1)
    (continuous_of_mem_potentialFiltration_add (C := 0)
      (f := (LinearMap.snd R (NovikovModule R F₁) (NovikovModule R F₀)).comp
        (sumPotentialsLinearEquiv R F₁ F₀).toLinearMap)
      fun _ _ ha ↦ by rw [add_zero]; exact (mem_potentialFiltration_sum_iff.1 ha).2)

/-- Continuity of `(sumPotentialsLinearEquiv R F₁ F₀).symm` for the potential-cutoff topologies. -/
theorem continuous_sumPotentialsLinearEquiv_symm :
    Continuous (sumPotentialsLinearEquiv R F₁ F₀).symm := by
  have heq : ⇑(sumPotentialsLinearEquiv R F₁ F₀).symm =
      fun p : NovikovModule R F₁ × NovikovModule R F₀ ↦
        (sumPotentialsLinearEquiv R F₁ F₀).symm (p.1, 0) +
          (sumPotentialsLinearEquiv R F₁ F₀).symm (0, p.2) := by
    funext p; rw [← map_add]; congr 1; ext <;> simp
  rw [heq]
  refine Continuous.add ?_ ?_
  · refine (continuous_of_mem_potentialFiltration_add (C := 0)
      (f := (sumPotentialsLinearEquiv R F₁ F₀).symm.toLinearMap.comp
        (LinearMap.inl R (NovikovModule R F₁) (NovikovModule R F₀)))
      fun _ _ ha₁ ↦ ?_).comp continuous_fst
    rw [add_zero, LinearMap.comp_apply, LinearEquiv.coe_coe, mem_potentialFiltration_sum_iff,
      LinearEquiv.apply_symm_apply]
    exact ⟨ha₁, zero_mem _⟩
  · refine (continuous_of_mem_potentialFiltration_add (C := 0)
      (f := (sumPotentialsLinearEquiv R F₁ F₀).symm.toLinearMap.comp
        (LinearMap.inr R (NovikovModule R F₁) (NovikovModule R F₀)))
      fun _ _ ha₀ ↦ ?_).comp continuous_snd
    rw [add_zero, LinearMap.comp_apply, LinearEquiv.coe_coe, mem_potentialFiltration_sum_iff,
      LinearEquiv.apply_symm_apply]
    exact ⟨zero_mem _, ha₀⟩

variable (R F₁ F₀) in
/-- Continuous $R$-linear homeomorphism
$\widehat{M}_R(F_1 \sqcup F_0) \simeq_{L, R} \widehat{M}_R(F_1) \times \widehat{M}_R(F_0)$. -/
def sumPotentialsContinuousLinearEquiv :
    NovikovModule R (Sum.elim F₁ F₀) ≃L[R] NovikovModule R F₁ × NovikovModule R F₀ where
  toLinearEquiv := sumPotentialsLinearEquiv R F₁ F₀
  continuous_toFun := continuous_sumPotentialsLinearEquiv
  continuous_invFun := continuous_sumPotentialsLinearEquiv_symm

/-- `sumPotentialsContinuousLinearEquiv` agrees pointwise with `sumPotentialsLinearEquiv`. -/
@[simp, grind =]
theorem sumPotentialsContinuousLinearEquiv_apply (a : NovikovModule R (Sum.elim F₁ F₀)) :
    sumPotentialsContinuousLinearEquiv R F₁ F₀ a = sumPotentialsLinearEquiv R F₁ F₀ a := rfl

/-- The inverse of `sumPotentialsContinuousLinearEquiv` agrees pointwise with
`(sumPotentialsLinearEquiv R F₁ F₀).symm`. -/
@[simp, grind =]
theorem sumPotentialsContinuousLinearEquiv_symm_apply
    (p : NovikovModule R F₁ × NovikovModule R F₀) :
    (sumPotentialsContinuousLinearEquiv R F₁ F₀).symm p =
      (sumPotentialsLinearEquiv R F₁ F₀).symm p := rfl

variable (R F₁ F₀) in
/-- Stage $R$-linear equivalence $U_C^R(F_1 \sqcup F_0) \simeq_R U_C^R(F_1) \times U_C^R(F_0)$. -/
def sumPotentialSubmoduleLinearEquiv (C : ℝ) :
    potentialSubmodule R (Sum.elim F₁ F₀) C ≃ₗ[R]
      potentialSubmodule R F₁ C × potentialSubmodule R F₀ C where
  toFun x :=
    (⟨(sumPotentialsLinearEquiv R F₁ F₀ x.1).1, (mem_potentialSubmodule_sum_iff.1 x.2).1⟩,
     ⟨(sumPotentialsLinearEquiv R F₁ F₀ x.1).2, (mem_potentialSubmodule_sum_iff.1 x.2).2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p :=
    ⟨(sumPotentialsLinearEquiv R F₁ F₀).symm (p.1.1, p.2.1), by
      rw [mem_potentialSubmodule_sum_iff, LinearEquiv.apply_symm_apply]; exact ⟨p.1.2, p.2.2⟩⟩
  left_inv x := Subtype.ext ((sumPotentialsLinearEquiv R F₁ F₀).symm_apply_apply x.1)
  right_inv p := Prod.ext
    (Subtype.ext (congrArg Prod.fst ((sumPotentialsLinearEquiv R F₁ F₀).apply_symm_apply _)))
    (Subtype.ext (congrArg Prod.snd ((sumPotentialsLinearEquiv R F₁ F₀).apply_symm_apply _)))

/-- First component of `sumPotentialSubmoduleLinearEquiv R F₁ F₀ C x` coerced to `NovikovModule`. -/
@[simp, grind =]
theorem sumPotentialSubmoduleLinearEquiv_fst_coe (C : ℝ)
    (x : potentialSubmodule R (Sum.elim F₁ F₀) C) :
    ((sumPotentialSubmoduleLinearEquiv R F₁ F₀ C x).1 : NovikovModule R F₁) =
      (sumPotentialsLinearEquiv R F₁ F₀ x.1).1 := rfl

/-- Second component of `sumPotentialSubmoduleLinearEquiv R F₁ F₀ C x` coerced to
`NovikovModule`. -/
@[simp, grind =]
theorem sumPotentialSubmoduleLinearEquiv_snd_coe (C : ℝ)
    (x : potentialSubmodule R (Sum.elim F₁ F₀) C) :
    ((sumPotentialSubmoduleLinearEquiv R F₁ F₀ C x).2 : NovikovModule R F₀) =
      (sumPotentialsLinearEquiv R F₁ F₀ x.1).2 := rfl

/-- Underlying value in `NovikovModule` of `(sumPotentialSubmoduleLinearEquiv R F₁ F₀ C).symm p`. -/
@[simp, grind =]
theorem sumPotentialSubmoduleLinearEquiv_symm_coe (C : ℝ)
    (p : potentialSubmodule R F₁ C × potentialSubmodule R F₀ C) :
    ((sumPotentialSubmoduleLinearEquiv R F₁ F₀ C).symm p : NovikovModule R (Sum.elim F₁ F₀)) =
      (sumPotentialsLinearEquiv R F₁ F₀).symm (p.1.1, p.2.1) := rfl

variable (R F₁ F₀) in
/-- Window quotient $R$-linear equivalence between `WindowQuotient R (Sum.elim F₁ F₀) C η` and
`WindowQuotient R F₁ C η × WindowQuotient R F₀ C η`. -/
def sumWindowQuotientLinearEquiv (C η : ℝ) :
    WindowQuotient R (Sum.elim F₁ F₀) C η ≃ₗ[R]
      WindowQuotient R F₁ C η × WindowQuotient R F₀ C η :=
  (Submodule.Quotient.equiv
    ((potentialSubmodule R (Sum.elim F₁ F₀) (C - η)).comap
      (potentialSubmodule R (Sum.elim F₁ F₀) C).subtype)
    (((potentialSubmodule R F₁ (C - η)).comap (potentialSubmodule R F₁ C).subtype).prod
      ((potentialSubmodule R F₀ (C - η)).comap (potentialSubmodule R F₀ C).subtype))
    (sumPotentialSubmoduleLinearEquiv R F₁ F₀ C)
    (by ext p; rw [Submodule.mem_map_equiv]; exact mem_potentialSubmodule_sum_iff)).trans
    (Submodule.quotientProdEquiv _ _)

/-- Action of `sumWindowQuotientLinearEquiv` on quotient classes. -/
@[simp]
theorem sumWindowQuotientLinearEquiv_mk (C η : ℝ)
    (x : potentialSubmodule R (Sum.elim F₁ F₀) C) :
    sumWindowQuotientLinearEquiv R F₁ F₀ C η (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk (sumPotentialSubmoduleLinearEquiv R F₁ F₀ C x).1,
       Submodule.Quotient.mk (sumPotentialSubmoduleLinearEquiv R F₁ F₀ C x).2) := by
  simp [sumWindowQuotientLinearEquiv]

/-- Action of `(sumWindowQuotientLinearEquiv ...).symm` on pairs of quotient classes. -/
@[simp]
theorem sumWindowQuotientLinearEquiv_symm_mk (C η : ℝ)
    (x₁ : potentialSubmodule R F₁ C) (x₀ : potentialSubmodule R F₀ C) :
    (sumWindowQuotientLinearEquiv R F₁ F₀ C η).symm
        (Submodule.Quotient.mk x₁, Submodule.Quotient.mk x₀) =
      Submodule.Quotient.mk ((sumPotentialSubmoduleLinearEquiv R F₁ F₀ C).symm (x₁, x₀)) := by
  apply (sumWindowQuotientLinearEquiv R F₁ F₀ C η).injective; simp

/-- Mapping cone endomorphism on `NovikovModule R (Sum.elim F₁ F₀)` obtained by transporting
`LinearMap.mappingCone d₁ d₀ φ` across `sumPotentialsLinearEquiv`. -/
def sumMappingCone (d₁ : Module.End R (NovikovModule R F₁))
    (d₀ : Module.End R (NovikovModule R F₀))
    (φ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀) :
    Module.End R (NovikovModule R (Sum.elim F₁ F₀)) :=
  (sumPotentialsLinearEquiv R F₁ F₀).symm.conjRingEquiv (LinearMap.mappingCone d₁ d₀ φ)

/-- Unfolding characterization of `sumMappingCone`. -/
theorem sumMappingCone_def (d₁ : Module.End R (NovikovModule R F₁))
    (d₀ : Module.End R (NovikovModule R F₀))
    (φ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀) :
    sumMappingCone d₁ d₀ φ =
      (sumPotentialsLinearEquiv R F₁ F₀).symm.conjRingEquiv (LinearMap.mappingCone d₁ d₀ φ) := rfl

/-- Evaluating `sumMappingCone d₁ d₀ φ` at `a`. -/
@[simp, grind =]
theorem sumMappingCone_apply (d₁ : Module.End R (NovikovModule R F₁))
    (d₀ : Module.End R (NovikovModule R F₀))
    (φ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀)
    (a : NovikovModule R (Sum.elim F₁ F₀)) :
    sumMappingCone d₁ d₀ φ a = (sumPotentialsLinearEquiv R F₁ F₀).symm
      (LinearMap.mappingCone d₁ d₀ φ (sumPotentialsLinearEquiv R F₁ F₀ a)) := rfl

/-- If $d_1^2 = 0$, $d_0^2 = 0$, and $\varphi \circ d_1 = d_0 \circ \varphi$, then
`sumMappingCone d₁ d₀ φ` squares to zero. -/
theorem sumMappingCone_comp_self {d₁ : Module.End R (NovikovModule R F₁)}
    {d₀ : Module.End R (NovikovModule R F₀)}
    {φ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀}
    (hd₁ : d₁ ∘ₗ d₁ = 0) (hd₀ : d₀ ∘ₗ d₀ = 0) (hφ : φ ∘ₗ d₁ = d₀ ∘ₗ φ) :
    sumMappingCone d₁ d₀ φ ∘ₗ sumMappingCone d₁ d₀ φ = 0 := by
  rw [sumMappingCone_def, ← Module.End.mul_eq_comp, ← map_mul, Module.End.mul_eq_comp,
    LinearMap.mappingCone_comp_self φ hd₁ hd₀ hφ, map_zero]

/-- If $d_1$, $d_0$, and $\varphi$ each have potential shift at most $C$, then
`sumMappingCone d₁ d₀ φ` has potential shift at most $C$. -/
theorem hasPotentialShift_sumMappingCone {d₁ : Module.End R (NovikovModule R F₁)}
    {d₀ : Module.End R (NovikovModule R F₀)}
    {φ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} {C : ℝ}
    (hd₁ : HasPotentialShift d₁ C) (hd₀ : HasPotentialShift d₀ C)
    (hφ : HasPotentialShift φ C) : HasPotentialShift (sumMappingCone d₁ d₀ φ) C := by
  intro D a ha; rw [mem_potentialFiltration_sum_iff] at ha ⊢
  simp only [sumMappingCone_apply, LinearEquiv.apply_symm_apply, LinearMap.mappingCone_apply]
  exact ⟨neg_mem (hd₁ D _ ha.1), add_mem (hφ D _ ha.1) (hd₀ D _ ha.2)⟩

private theorem ker_le_range_conj_iff {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (e : M ≃ₗ[R] N) (f : Module.End R N) :
    LinearMap.ker (e.symm.toLinearMap ∘ₗ f ∘ₗ e.toLinearMap) ≤
        LinearMap.range (e.symm.toLinearMap ∘ₗ f ∘ₗ e.toLinearMap) ↔
      LinearMap.ker f ≤ LinearMap.range f := by
  rw [LinearEquiv.ker_comp, LinearMap.ker_comp, LinearMap.range_comp, LinearEquiv.range_comp,
    Submodule.map_equiv_eq_comap_symm, LinearEquiv.symm_symm]
  exact Submodule.comap_le_comap_iff_of_surjective (LinearEquiv.surjective _)

/-- Exactness of `sumMappingCone d₁ d₀ φ` is equivalent to exactness of
`LinearMap.mappingCone d₁ d₀ φ`. -/
theorem ker_le_range_sumMappingCone_iff {d₁ : Module.End R (NovikovModule R F₁)}
    {d₀ : Module.End R (NovikovModule R F₀)}
    {φ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} :
    LinearMap.ker (sumMappingCone d₁ d₀ φ) ≤ LinearMap.range (sumMappingCone d₁ d₀ φ) ↔
      LinearMap.ker (LinearMap.mappingCone d₁ d₀ φ) ≤
        LinearMap.range (LinearMap.mappingCone d₁ d₀ φ) := by
  rw [show sumMappingCone d₁ d₀ φ = (sumPotentialsLinearEquiv R F₁ F₀).symm.toLinearMap ∘ₗ
    LinearMap.mappingCone d₁ d₀ φ ∘ₗ (sumPotentialsLinearEquiv R F₁ F₀).toLinearMap from
    LinearMap.ext fun _ ↦ rfl]
  exact ker_le_range_conj_iff (sumPotentialsLinearEquiv R F₁ F₀) (LinearMap.mappingCone d₁ d₀ φ)

/-- The window slice of `sumMappingCone d₁ d₀ φ` corresponds under `sumWindowQuotientLinearEquiv`
to the mapping cone of the window slices. -/
theorem windowMap_sumMappingCone {d₁ : Module.End R (NovikovModule R F₁)}
    {d₀ : Module.End R (NovikovModule R F₀)}
    {φ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀}
    (hd₁ : HasPotentialShift d₁ 0) (hd₀ : HasPotentialShift d₀ 0)
    (hφ : HasPotentialShift φ 0) (C η : ℝ) :
    windowMap (sumMappingCone d₁ d₀ φ) (hasPotentialShift_sumMappingCone hd₁ hd₀ hφ) C η =
      (sumWindowQuotientLinearEquiv R F₁ F₀ C η).symm.toLinearMap ∘ₗ
        LinearMap.mappingCone (windowMap d₁ hd₁ C η) (windowMap d₀ hd₀ C η)
          (windowMap φ hφ C η) ∘ₗ (sumWindowQuotientLinearEquiv R F₁ F₀ C η).toLinearMap := by
  refine LinearMap.ext fun q ↦ Quotient.inductionOn' q fun x ↦ ?_
  apply (sumWindowQuotientLinearEquiv R F₁ F₀ C η).injective
  rw [Submodule.Quotient.mk''_eq_mk, windowMap_mk, sumWindowQuotientLinearEquiv_mk]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    sumWindowQuotientLinearEquiv_mk, LinearMap.mappingCone_apply,
    ← Submodule.Quotient.mk_neg, ← Submodule.Quotient.mk_add, windowMap_mk]
  exact Prod.ext (congrArg Submodule.Quotient.mk (Subtype.ext (by simp)))
    (congrArg Submodule.Quotient.mk (Subtype.ext (by simp)))

/-- **Filtered Quasi-Isomorphism Lifting.** If $\varphi$ is a shift-$0$ chain map between
square-zero shift-$0$ differentials $d_1, d_0$ whose width-$\eta$ window slices ($\eta > 0$)
induce bijections on homology at all cutoffs $C \in \mathbb{R}$, then `LinearMap.homologyMap φ`
is bijective on global homology. -/
theorem bijective_homologyMap_of_forall_bijective_windowMap
    {d₁ : Module.End R (NovikovModule R F₁)} {d₀ : Module.End R (NovikovModule R F₀)}
    {φ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀}
    (hd₁ : d₁ ∘ₗ d₁ = 0) (hd₀ : d₀ ∘ₗ d₀ = 0)
    (hd₁0 : HasPotentialShift d₁ 0) (hd₀0 : HasPotentialShift d₀ 0)
    (hφ0 : HasPotentialShift φ 0) (hcomm : φ ∘ₗ d₁ = d₀ ∘ₗ φ) {η : ℝ} (hη : 0 < η)
    (hbij : ∀ C : ℝ, Function.Bijective
      (LinearMap.homologyMap (windowMap φ hφ0 C η)
        (windowMap_comp_self hd₁ hd₁0 C η) (windowMap_comp_self hd₀ hd₀0 C η)
        (windowMap_comp_eq_of_comp_eq hd₁0 hd₀0 hφ0 hcomm C η))) :
    Function.Bijective (LinearMap.homologyMap φ hd₁ hd₀ hcomm) := by
  rw [← LinearMap.ker_le_range_mappingCone_iff φ hd₁ hd₀ hcomm, ← ker_le_range_sumMappingCone_iff]
  refine ker_le_range_of_forall_acyclic_windowMap (sumMappingCone_comp_self hd₁ hd₀ hcomm)
    (hasPotentialShift_sumMappingCone hd₁0 hd₀0 hφ0) hη fun C ↦ ?_
  rw [windowMap_sumMappingCone hd₁0 hd₀0 hφ0 C η, ker_le_range_conj_iff,
    LinearMap.ker_le_range_mappingCone_iff _ (windowMap_comp_self hd₁ hd₁0 C η)
      (windowMap_comp_self hd₀ hd₀0 C η) (windowMap_comp_eq_of_comp_eq hd₁0 hd₀0 hφ0 hcomm C η)]
  exact hbij C

/-- Bundled $R$-linear homology equivalence
$H(\widehat{M}_R(F_1), d_1) \simeq_R H(\widehat{M}_R(F_0), d_0)$ from bijective window slices. -/
def homologyEquivOfBijectiveWindowMap
    {d₁ : Module.End R (NovikovModule R F₁)} {d₀ : Module.End R (NovikovModule R F₀)}
    (φ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀)
    (hd₁ : d₁ ∘ₗ d₁ = 0) (hd₀ : d₀ ∘ₗ d₀ = 0)
    (hd₁0 : HasPotentialShift d₁ 0) (hd₀0 : HasPotentialShift d₀ 0)
    (hφ0 : HasPotentialShift φ 0) (hcomm : φ ∘ₗ d₁ = d₀ ∘ₗ φ) {η : ℝ} (hη : 0 < η)
    (hbij : ∀ C : ℝ, Function.Bijective
      (LinearMap.homologyMap (windowMap φ hφ0 C η)
        (windowMap_comp_self hd₁ hd₁0 C η) (windowMap_comp_self hd₀ hd₀0 C η)
        (windowMap_comp_eq_of_comp_eq hd₁0 hd₀0 hφ0 hcomm C η))) :
    d₁.homology hd₁ ≃ₗ[R] d₀.homology hd₀ :=
  LinearEquiv.ofBijective (LinearMap.homologyMap φ hd₁ hd₀ hcomm)
    (bijective_homologyMap_of_forall_bijective_windowMap hd₁ hd₀ hd₁0 hd₀0 hφ0 hcomm hη hbij)

/-- Action of `homologyEquivOfBijectiveWindowMap` on homology classes. -/
@[simp]
theorem homologyEquivOfBijectiveWindowMap_mk
    {d₁ : Module.End R (NovikovModule R F₁)} {d₀ : Module.End R (NovikovModule R F₀)}
    (φ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀)
    (hd₁ : d₁ ∘ₗ d₁ = 0) (hd₀ : d₀ ∘ₗ d₀ = 0)
    (hd₁0 : HasPotentialShift d₁ 0) (hd₀0 : HasPotentialShift d₀ 0)
    (hφ0 : HasPotentialShift φ 0) (hcomm : φ ∘ₗ d₁ = d₀ ∘ₗ φ) {η : ℝ} (hη : 0 < η)
    (hbij : ∀ C : ℝ, Function.Bijective
      (LinearMap.homologyMap (windowMap φ hφ0 C η)
        (windowMap_comp_self hd₁ hd₁0 C η) (windowMap_comp_self hd₀ hd₀0 C η)
        (windowMap_comp_eq_of_comp_eq hd₁0 hd₀0 hφ0 hcomm C η)))
    (z : LinearMap.ker d₁) :
    homologyEquivOfBijectiveWindowMap φ hd₁ hd₀ hd₁0 hd₀0 hφ0 hcomm hη hbij
        (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨φ z, LinearMap.map_mem_ker_of_comp_eq φ hcomm z.2⟩ := by
  simp [homologyEquivOfBijectiveWindowMap]

end CoproductAndQuasiIsomorphism

/-! ### 2. Active `[Nontrivial]` witnesses -/

section Witnesses

/-- Potential $F(n, b) = -(n : \mathbb{R})$ on $\mathbb{N} \times \mathrm{Bool}$. -/
def pairNatPotential (p : ℕ × Bool) : ℝ := -(p.1 : ℝ)

/-- Evaluating `pairNatPotential` at `p : ℕ × Bool` returns `-(p.1 : ℝ)`. -/
@[simp, grind =]
theorem pairNatPotential_apply (p : ℕ × Bool) : pairNatPotential p = -(p.1 : ℝ) := rfl

/-- Unperturbed levelwise differential $d_0$ sending
$(n, \mathrm{false}) \mapsto (n, \mathrm{true})$ and $(n, \mathrm{true}) \mapsto 0$. -/
def pairLevelwiseDiff : Module.End ℤ (NovikovModule ℤ pairNatPotential) where
  toFun a :=
    ⟨fun p ↦ match p.2 with | false => 0 | true => a.val (p.1, false), mem_iff.2 fun C ↦ by
      refine ((finite_gt a C).image fun q ↦ (q.1, true)).subset ?_
      rintro ⟨n, (_ | _)⟩ ⟨ha, hC⟩
      · exact absurd rfl ha
      · exact ⟨(n, false), ⟨ha, hC⟩, rfl⟩⟩
  map_add' _ _ := by ext ⟨_, (_ | _)⟩ <;> simp
  map_smul' _ _ := by ext ⟨_, (_ | _)⟩ <;> simp

/-- The `(n, false)` coordinate of `pairLevelwiseDiff a` vanishes. -/
@[simp, grind =]
theorem pairLevelwiseDiff_apply_val_false (a : NovikovModule ℤ pairNatPotential) (n : ℕ) :
    (pairLevelwiseDiff a).val (n, false) = 0 := rfl

/-- The `(n, true)` coordinate of `pairLevelwiseDiff a` equals `a.val (n, false)`. -/
@[simp, grind =]
theorem pairLevelwiseDiff_apply_val_true (a : NovikovModule ℤ pairNatPotential) (n : ℕ) :
    (pairLevelwiseDiff a).val (n, true) = a.val (n, false) := rfl

/-- Levelwise contracting homotopy $h_0$ for `pairLevelwiseDiff`, sending
$(n, \mathrm{true}) \mapsto (n, \mathrm{false})$ and $(n, \mathrm{false}) \mapsto 0$. -/
def pairLevelwiseHomotopy : Module.End ℤ (NovikovModule ℤ pairNatPotential) where
  toFun a :=
    ⟨fun p ↦ match p.2 with | false => a.val (p.1, true) | true => 0, mem_iff.2 fun C ↦ by
      refine ((finite_gt a C).image fun q ↦ (q.1, false)).subset ?_
      rintro ⟨n, (_ | _)⟩ ⟨ha, hC⟩
      · exact ⟨(n, true), ⟨ha, hC⟩, rfl⟩
      · exact absurd rfl ha⟩
  map_add' _ _ := by ext ⟨_, (_ | _)⟩ <;> simp
  map_smul' _ _ := by ext ⟨_, (_ | _)⟩ <;> simp

/-- The `(n, false)` coordinate of `pairLevelwiseHomotopy a` equals `a.val (n, true)`. -/
@[simp, grind =]
theorem pairLevelwiseHomotopy_apply_val_false (a : NovikovModule ℤ pairNatPotential) (n : ℕ) :
    (pairLevelwiseHomotopy a).val (n, false) = a.val (n, true) := rfl

/-- The `(n, true)` coordinate of `pairLevelwiseHomotopy a` vanishes. -/
@[simp, grind =]
theorem pairLevelwiseHomotopy_apply_val_true (a : NovikovModule ℤ pairNatPotential) (n : ℕ) :
    (pairLevelwiseHomotopy a).val (n, true) = 0 := rfl

/-- Strictly potential-contracting perturbation $\delta$ sending
$(n, \mathrm{false}) \mapsto (n + 1, \mathrm{true})$ and $(n, \mathrm{true}) \mapsto 0$. -/
def pairContractingPerturb : Module.End ℤ (NovikovModule ℤ pairNatPotential) where
  toFun a :=
    ⟨fun p ↦ match p with
      | (_, false) => 0 | (0, true) => 0 | (n + 1, true) => a.val (n, false),
      mem_iff.2 fun C ↦ by
        refine ((finite_gt a (C + 1)).image fun q ↦ (q.1 + 1, true)).subset ?_
        rintro ⟨(_ | n), (_ | _)⟩ ⟨ha, hC⟩
        · exact absurd rfl ha
        · exact absurd rfl ha
        · exact absurd rfl ha
        · refine ⟨(n, false), ⟨ha, ?_⟩, rfl⟩
          simp only [pairNatPotential_apply] at hC ⊢; push_cast at hC; linarith⟩
  map_add' _ _ := by ext ⟨(_ | _), (_ | _)⟩ <;> simp
  map_smul' _ _ := by ext ⟨(_ | _), (_ | _)⟩ <;> simp

/-- The `(n, false)` coordinate of `pairContractingPerturb a` vanishes. -/
@[simp, grind =]
theorem pairContractingPerturb_apply_val_false (a : NovikovModule ℤ pairNatPotential) (n : ℕ) :
    (pairContractingPerturb a).val (n, false) = 0 := by rcases n with _ | _ <;> rfl

/-- The `(0, true)` coordinate of `pairContractingPerturb a` vanishes. -/
@[simp, grind =]
theorem pairContractingPerturb_apply_val_zero_true (a : NovikovModule ℤ pairNatPotential) :
    (pairContractingPerturb a).val (0, true) = 0 := rfl

/-- The `(n + 1, true)` coordinate of `pairContractingPerturb a` equals `a.val (n, false)`. -/
@[simp, grind =]
theorem pairContractingPerturb_apply_val_succ_true (a : NovikovModule ℤ pairNatPotential) (n : ℕ) :
    (pairContractingPerturb a).val (n + 1, true) = a.val (n, false) := rfl

/-- `pairLevelwiseDiff` squares to zero. -/
theorem pairLevelwiseDiff_comp_self : pairLevelwiseDiff ∘ₗ pairLevelwiseDiff = 0 := by
  ext a ⟨_, (_ | _)⟩ <;> simp

/-- `pairLevelwiseDiff` has potential shift at most $0$. -/
theorem hasPotentialShift_pairLevelwiseDiff : HasPotentialShift pairLevelwiseDiff 0 := by
  intro D a ha; rw [mem_potentialFiltration] at ha ⊢
  rintro ⟨n, (_ | _)⟩ hn
  · rfl
  · exact ha (n, false) (by simpa using hn)

/-- `pairLevelwiseHomotopy` has potential shift at most $0$. -/
theorem hasPotentialShift_pairLevelwiseHomotopy : HasPotentialShift pairLevelwiseHomotopy 0 := by
  intro D a ha; rw [mem_potentialFiltration] at ha ⊢
  rintro ⟨n, (_ | _)⟩ hn
  · exact ha (n, true) (by simpa using hn)
  · rfl

/-- `pairContractingPerturb` lowers potentials by at least $1$. -/
theorem hasPotentialShift_pairContractingPerturb :
    HasPotentialShift pairContractingPerturb (-1) := by
  intro D a ha; rw [mem_potentialFiltration] at ha ⊢
  rintro ⟨(_ | n), (_ | _)⟩ hn
  · rfl
  · rfl
  · rfl
  · refine ha (n, false) ?_
    simp only [pairNatPotential_apply] at hn ⊢; push_cast at hn; linarith

/-- Contracting homotopy identity $d_0 \circ h_0 + h_0 \circ d_0 = \mathrm{id}$. -/
theorem pairLevelwiseDiff_comp_homotopy_add :
    pairLevelwiseDiff ∘ₗ pairLevelwiseHomotopy +
      pairLevelwiseHomotopy ∘ₗ pairLevelwiseDiff = LinearMap.id := by
  ext a ⟨_, (_ | _)⟩ <;> simp

/-- Deformed differential $(d_0 + \delta) \circ (d_0 + \delta) = 0$. -/
theorem pairDeformedDiff_comp_self :
    (pairLevelwiseDiff + pairContractingPerturb) ∘ₗ
      (pairLevelwiseDiff + pairContractingPerturb) = 0 := by
  ext a ⟨(_ | _), (_ | _)⟩ <;> simp

/-- Every window slice of the unperturbed differential `pairLevelwiseDiff` is acyclic. -/
theorem ker_le_range_windowMap_pairLevelwiseDiff (C η : ℝ) :
    LinearMap.ker (windowMap pairLevelwiseDiff hasPotentialShift_pairLevelwiseDiff C η) ≤
      LinearMap.range (windowMap pairLevelwiseDiff hasPotentialShift_pairLevelwiseDiff C η) := by
  intro q hq
  have hsum : (windowMap pairLevelwiseDiff hasPotentialShift_pairLevelwiseDiff C η ∘ₗ
        windowMap pairLevelwiseHomotopy hasPotentialShift_pairLevelwiseHomotopy C η +
        windowMap pairLevelwiseHomotopy hasPotentialShift_pairLevelwiseHomotopy C η ∘ₗ
          windowMap pairLevelwiseDiff hasPotentialShift_pairLevelwiseDiff C η) q = q := by
    rw [← windowMap_comp, ← windowMap_comp, ← windowMap_add]
    refine Quotient.inductionOn' q fun x ↦ ?_
    rw [Submodule.Quotient.mk''_eq_mk, windowMap_mk]
    exact congrArg Submodule.Quotient.mk
      (Subtype.ext congr($pairLevelwiseDiff_comp_homotopy_add x.1))
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.1 hq,
    map_zero, add_zero] at hsum
  exact ⟨windowMap pairLevelwiseHomotopy hasPotentialShift_pairLevelwiseHomotopy C η q, hsum⟩

/-- At window width $\eta = 1$, `pairLevelwiseDiff + pairContractingPerturb` induces the same
window slice as `pairLevelwiseDiff` at every cutoff $C \in \mathbb{R}$. -/
theorem windowMap_pairDeformedDiff_eq (C : ℝ) :
    windowMap (pairLevelwiseDiff + pairContractingPerturb)
      (hasPotentialShift_add_zero_of_neg hasPotentialShift_pairLevelwiseDiff
        hasPotentialShift_pairContractingPerturb zero_lt_one) C 1 =
      windowMap pairLevelwiseDiff hasPotentialShift_pairLevelwiseDiff C 1 :=
  windowMap_add_of_hasPotentialShift_neg hasPotentialShift_pairLevelwiseDiff
    hasPotentialShift_pairContractingPerturb zero_lt_one C

/-- Positive `[Nontrivial]` witness: `pairLevelwiseDiff + pairContractingPerturb` is globally exact
($\ker = \mathrm{im}$) on `NovikovModule ℤ pairNatPotential`. -/
theorem ker_eq_range_pairDeformedDiff :
    LinearMap.ker (pairLevelwiseDiff + pairContractingPerturb) =
      LinearMap.range (pairLevelwiseDiff + pairContractingPerturb) := by
  refine ker_eq_range_of_forall_acyclic_windowMap pairDeformedDiff_comp_self
    (hasPotentialShift_add_zero_of_neg hasPotentialShift_pairLevelwiseDiff
      hasPotentialShift_pairContractingPerturb zero_lt_one) zero_lt_one fun C ↦ ?_
  rw [windowMap_pairDeformedDiff_eq C]
  exact ker_le_range_windowMap_pairLevelwiseDiff C 1

/-- Global homology vanishing witness for `pairLevelwiseDiff + pairContractingPerturb`. -/
theorem subsingleton_homology_pairDeformedDiff :
    Subsingleton
      ((pairLevelwiseDiff + pairContractingPerturb).homology pairDeformedDiff_comp_self) :=
  (subsingleton_homology_iff_ker_le_range pairDeformedDiff_comp_self).2
    ker_eq_range_pairDeformedDiff.le

/-- Non-acyclic `[Nontrivial]` homology witness: the zero differential `0` on
`NovikovModule ℤ negNatPotential` has nontrivial concrete homology. -/
instance instNontrivialZeroHomologyNegNatPotential :
    Nontrivial ((0 : Module.End ℤ (NovikovModule ℤ negNatPotential)).homology (by simp)) := by
  refine ⟨⟨0, (0 : Module.End ℤ (NovikovModule ℤ negNatPotential)).homologyπ (by simp)
    ⟨single 0 1, by simp⟩, fun h ↦ ?_⟩⟩
  have hmem := ((0 : Module.End ℤ (NovikovModule ℤ negNatPotential)).homologyπ_eq_zero_iff
    (by simp) ⟨single 0 1, by simp⟩).1 h.symm
  rw [LinearMap.range_zero, Submodule.mem_bot] at hmem
  have h0 := congrArg (fun x : NovikovModule ℤ negNatPotential ↦ x.val 0) hmem
  simp at h0

/-- Active `[Nontrivial]` witness for filtered quasi-isomorphism lifting on nontrivial homology:
the deformed chain map `LinearMap.id + negDownwardShift` on
`(NovikovModule ℤ negNatPotential, 0)` has identity window slices at width $\eta = 1$ and induces a
bijection on the nontrivial homology of `0`. -/
theorem bijective_homologyMap_id_add_negDownwardShift :
    Function.Bijective
      (LinearMap.homologyMap
        (LinearMap.id + negDownwardShift : Module.End ℤ (NovikovModule ℤ negNatPotential))
        (d := (0 : Module.End ℤ (NovikovModule ℤ negNatPotential)))
        (e := (0 : Module.End ℤ (NovikovModule ℤ negNatPotential)))
        (by simp) (by simp) (by simp)) := by
  refine bijective_homologyMap_of_forall_bijective_windowMap
    (hd₁ := by simp) (hd₀ := by simp)
    (hd₁0 := HasPotentialShift.zero 0) (hd₀0 := HasPotentialShift.zero 0)
    (hφ0 := hasPotentialShift_add_zero_of_neg HasPotentialShift.id
      hasPotentialShift_negDownwardShift zero_lt_one)
    (hcomm := by simp) zero_lt_one fun C ↦ ?_
  have hwin : windowMap (LinearMap.id + negDownwardShift)
      (hasPotentialShift_add_zero_of_neg HasPotentialShift.id
        hasPotentialShift_negDownwardShift zero_lt_one) C 1 = LinearMap.id := by
    rw [windowMap_add_of_hasPotentialShift_neg HasPotentialShift.id
      hasPotentialShift_negDownwardShift zero_lt_one C, windowMap_id]
  have hhom : LinearMap.homologyMap
      (windowMap (LinearMap.id + negDownwardShift)
        (hasPotentialShift_add_zero_of_neg HasPotentialShift.id
          hasPotentialShift_negDownwardShift zero_lt_one) C 1)
      (windowMap_comp_self (by simp) (HasPotentialShift.zero 0) C 1)
      (windowMap_comp_self (by simp) (HasPotentialShift.zero 0) C 1)
      (windowMap_comp_eq_of_comp_eq (HasPotentialShift.zero 0) (HasPotentialShift.zero 0)
        (hasPotentialShift_add_zero_of_neg HasPotentialShift.id
          hasPotentialShift_negDownwardShift zero_lt_one) (by simp) C 1) =
      LinearMap.id :=
    LinearMap.ext fun z ↦ Quotient.inductionOn' z fun w ↦ by
      rw [Submodule.Quotient.mk''_eq_mk, LinearMap.id_apply, LinearMap.homologyMap_mk]
      exact congrArg Submodule.Quotient.mk (Subtype.ext congr($hwin w.1))
  rw [hhom]
  exact Function.bijective_id

end Witnesses

end NovikovModule
