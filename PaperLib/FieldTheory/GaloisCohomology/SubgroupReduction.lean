module

public import Mathlib.Algebra.GroupWithZero.Action.Prod
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Algebra.GroupAction.Trivial
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic
public import TauCeti.Topology.Algebra.Group.Perm

import PaperLib.FieldTheory.GaloisCohomology.ConjContinuousHom

/-!
# Normal Subgroup Reduction, Direct Products, and Twisting in Nonabelian Cohomology

This module develops structural reduction tools for continuous nonabelian first cohomology
`TauCeti.NonabelianH1`:

1. **Subgroup and normal quotient actions**:
   For a topological group `Γ` acting continuously by group automorphisms on a topological group
   `A`, any `Γ`-stable subgroup `H ≤ A` inherits a continuous `MulDistribMulAction Γ H`
   (`subgroupMulDistribMulAction`, `subgroupContinuousSMul`) and induces
   `subgroupInclMap : NonabelianH1 Γ H → NonabelianH1 Γ A`. Likewise, any `Γ`-stable normal
   subgroup `N ≤ A` induces `quotientMulDistribMulAction : MulDistribMulAction Γ (A ⧸ N)` and,
   for any topology on `A ⧸ N` making `QuotientGroup.mk' N` continuous,
   `quotientMkContinuousMonoidHom : A →ₜ* (A ⧸ N)` and
   `quotientMap : NonabelianH1 Γ A → NonabelianH1 Γ (A ⧸ N)`.
2. **Normal subgroup reduction**:
   For `Γ`-stable subgroups `N ≤ H ≤ A` with `N` normal, a cohomology class in
   `NonabelianH1 Γ A` lies in the image of `NonabelianH1 Γ H` if and only if its image in
   `NonabelianH1 Γ (A ⧸ N)` lies in the image of `NonabelianH1 Γ (H.map (QuotientGroup.mk' N))`
   (`mem_range_subgroupInclMap_iff_quotientMap`).
3. **Direct-product preservation**:
   Pointed bijection
   `prodEquiv : NonabelianH1 Γ (A₁ × A₂) ≃ NonabelianH1 Γ A₁ × NonabelianH1 Γ A₂`
   and compatibility with product subgroups `H₁.prod H₂`
   (`mem_range_subgroupInclMap_prod_iff`).
4. **Cocycle twisting**:
   For a continuous `1`-cocycle `f : Cocycle Γ A`, the twisted `Γ`-group `Twisted f` with action
   `γ • x = f γ * (γ • x) * (f γ)⁻¹` gives canonical bijections
   `twistedCocycleEquiv f : Cocycle Γ (Twisted f) ≃ Cocycle Γ A` and
   `twistedH1Equiv f : NonabelianH1 Γ (Twisted f) ≃ NonabelianH1 Γ A` sending `1` to `mk f`,
   compatible with subgroup reduction (`mem_range_subgroupInclMap_twistedSubgroup_iff`).
5. **Active `[Nontrivial]` witnesses**:
   Positive reduction and negative obstruction witnesses for `Multiplicative (ZMod 2)` acting
   trivially on `Equiv.Perm (Fin 4)` with normal subgroup `alternatingGroup (Fin 4)`.

## Main declarations

* `TauCeti.NonabelianH1.subgroupMulDistribMulAction`, `TauCeti.NonabelianH1.subgroupContinuousSMul`,
  `TauCeti.NonabelianH1.subgroupInclMap`, `TauCeti.NonabelianH1.mem_range_subgroupInclMap_iff`.
* `TauCeti.NonabelianH1.quotientMulDistribMulAction`, `TauCeti.NonabelianH1.quotientContinuousSMul`,
  `TauCeti.NonabelianH1.quotientMkContinuousMonoidHom`, `TauCeti.NonabelianH1.quotientMap`.
* `TauCeti.NonabelianH1.mem_range_subgroupInclMap_iff_quotientMap`.
* `TauCeti.NonabelianH1.prodCocycleEquiv`, `TauCeti.NonabelianH1.prodEquiv`,
  `TauCeti.NonabelianH1.mem_range_subgroupInclMap_prod_iff`.
* `TauCeti.NonabelianH1.Twisted`, `TauCeti.NonabelianH1.twistedCocycleEquiv`,
  `TauCeti.NonabelianH1.twistedH1Equiv`, `TauCeti.NonabelianH1.twistedSubgroup`,
  `TauCeti.NonabelianH1.mem_range_subgroupInclMap_twistedSubgroup_iff`.
-/

@[expose] public section

namespace TauCeti.NonabelianH1

/-! ### 1. Continuous `MulDistribMulAction` on `Γ`-stable subgroups and normal quotients -/

section SubgroupAndQuotient

variable {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [Group A] [TopologicalSpace A]
  [MulDistribMulAction Γ A]

/-- Restricted `MulDistribMulAction` of `Γ` on a `Γ`-stable subgroup `H ≤ A`. -/
@[instance_reducible]
def subgroupMulDistribMulAction (H : Subgroup A)
    (hH : ∀ (γ : Γ) {a : A}, a ∈ H → γ • a ∈ H) : MulDistribMulAction Γ H where
  smul γ x := ⟨γ • (x : A), hH γ x.2⟩
  one_smul x := Subtype.ext (one_smul Γ (x : A))
  mul_smul γ₁ γ₂ x := Subtype.ext (mul_smul γ₁ γ₂ (x : A))
  smul_one γ := Subtype.ext (smul_one γ)
  smul_mul γ x y := Subtype.ext (smul_mul' γ (x : A) (y : A))

omit [TopologicalSpace Γ] [TopologicalSpace A] in
/-- Coercion to `A` commutes with the restricted `Γ`-action on a `Γ`-stable subgroup. -/
@[simp]
theorem coe_subgroupMulDistribMulAction_smul (H : Subgroup A)
    (hH : ∀ (γ : Γ) {a : A}, a ∈ H → γ • a ∈ H) (γ : Γ) (x : H) :
    let _ := subgroupMulDistribMulAction H hH
    ((γ • x : H) : A) = γ • (x : A) := rfl

/-- When `Γ` acts continuously on `A`, the restricted action on any `Γ`-stable subgroup `H ≤ A`
(carrying the subspace topology) is continuous. -/
theorem subgroupContinuousSMul [ContinuousSMul Γ A] (H : Subgroup A)
    (hH : ∀ (γ : Γ) {a : A}, a ∈ H → γ • a ∈ H) :
    let _ := subgroupMulDistribMulAction H hH
    ContinuousSMul Γ H :=
  let _ := subgroupMulDistribMulAction H hH
  ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

omit [TopologicalSpace Γ] in
/-- The continuous inclusion `H →ₜ* A` is equivariant for the restricted `Γ`-action on `H`. -/
theorem subgroupSubtype_smul (H : Subgroup A)
    (hH : ∀ (γ : Γ) {a : A}, a ∈ H → γ • a ∈ H) (γ : Γ) (x : H) :
    let _ := subgroupMulDistribMulAction H hH
    ContinuousMonoidHom.subgroupSubtype H (γ • x) =
      γ • ContinuousMonoidHom.subgroupSubtype H x := rfl

/-- The pointed map `NonabelianH1 Γ H → NonabelianH1 Γ A` induced by the continuous inclusion of a
`Γ`-stable subgroup `H ≤ A`. -/
def subgroupInclMap (H : Subgroup A) (hH : ∀ (γ : Γ) {a : A}, a ∈ H → γ • a ∈ H) :
    let _ := subgroupMulDistribMulAction H hH
    NonabelianH1 Γ H → NonabelianH1 Γ A :=
  let _ := subgroupMulDistribMulAction H hH
  map (ContinuousMonoidHom.id Γ) (ContinuousMonoidHom.subgroupSubtype H)
    (fun γ x ↦ by simp [coe_subgroupMulDistribMulAction_smul])

/-- `subgroupInclMap` sends the basepoint `1` to `1`. -/
@[simp]
theorem subgroupInclMap_one (H : Subgroup A) (hH : ∀ (γ : Γ) {a : A}, a ∈ H → γ • a ∈ H) :
    let _ := subgroupMulDistribMulAction H hH
    subgroupInclMap H hH 1 = 1 :=
  let _ := subgroupMulDistribMulAction H hH
  map_one _ _ _

/-- Evaluation of `subgroupInclMap` on the cohomology class of a cocycle in `H`. -/
@[simp]
theorem subgroupInclMap_mk (H : Subgroup A) (hH : ∀ (γ : Γ) {a : A}, a ∈ H → γ • a ∈ H)
    (f : let _ := subgroupMulDistribMulAction H hH; Cocycle Γ H) :
    let _ := subgroupMulDistribMulAction H hH
    subgroupInclMap H hH (mk f) =
      mk (f.map (ContinuousMonoidHom.id Γ) (ContinuousMonoidHom.subgroupSubtype H)
        (fun γ x ↦ by simp [coe_subgroupMulDistribMulAction_smul])) :=
  let _ := subgroupMulDistribMulAction H hH
  map_mk _ _ _ f

/-- A cocycle class `mk f : NonabelianH1 Γ A` lies in the image of `NonabelianH1 Γ H` if and only
if some twist `a⁻¹ * f γ * γ • a` takes values entirely in `H`. -/
theorem mem_range_subgroupInclMap_iff [ContinuousMul A] [ContinuousSMul Γ A]
    (H : Subgroup A) (hH : ∀ (γ : Γ) {a : A}, a ∈ H → γ • a ∈ H) {f : Cocycle Γ A} :
    mk f ∈ Set.range (subgroupInclMap H hH) ↔
      ∃ a : A, ∀ γ : Γ, a⁻¹ * f γ * γ • a ∈ H := by
  let _ := subgroupMulDistribMulAction H hH
  constructor
  · rintro ⟨cH, hcH⟩
    induction cH using induction_on with | mk g =>
    rw [subgroupInclMap_mk] at hcH
    obtain ⟨a, ha⟩ := mk_eq_mk_iff.mp hcH
    refine ⟨a⁻¹, fun γ ↦ ?_⟩
    have hγ := ha γ
    rw [Cocycle.map_apply] at hγ
    simp only [ContinuousMonoidHom.id_toFun, ContinuousMonoidHom.subgroupSubtype_apply] at hγ
    have hinv : (a⁻¹)⁻¹ * f γ * γ • a⁻¹ = (g γ : A) := by
      rw [inv_inv, smul_inv', mul_assoc, hγ]
      simp [mul_assoc]
    rw [hinv]
    exact (g γ).2
  · rintro ⟨a, ha⟩
    let g : Cocycle Γ H :=
      { toFun := fun γ ↦ ⟨f.twist a γ, by rw [Cocycle.twist_apply]; exact ha γ⟩
        continuous_toFun :=
          (f.twist a).continuous.subtype_mk (fun γ ↦ by rw [Cocycle.twist_apply]; exact ha γ)
        map_mul' := fun γ₁ γ₂ ↦ Subtype.ext ((f.twist a).apply_mul γ₁ γ₂) }
    refine ⟨mk g, ?_⟩
    rw [subgroupInclMap_mk, ← mk_twist f a]
    congr 1
    ext γ
    rw [Cocycle.map_apply]
    simp [g]

/-- Induced `MulDistribMulAction` of `Γ` on the quotient `A ⧸ N` by a `Γ`-stable normal subgroup
`N ≤ A`. -/
@[instance_reducible]
def quotientMulDistribMulAction (N : Subgroup A) [N.Normal]
    (hN : ∀ (γ : Γ) {a : A}, a ∈ N → γ • a ∈ N) : MulDistribMulAction Γ (A ⧸ N) :=
  let _ : SMul Γ (A ⧸ N) :=
    ⟨fun γ ↦ QuotientGroup.map N N (MulDistribMulAction.toMonoidHom A γ) fun _ ha ↦ hN γ ha⟩
  (QuotientGroup.mk'_surjective N).mulDistribMulAction (QuotientGroup.mk' N) fun _ _ ↦ rfl

omit [TopologicalSpace Γ] [TopologicalSpace A] in
/-- Evaluation of `quotientMulDistribMulAction` on coset representatives. -/
theorem quotientMulDistribMulAction_smul_mk (N : Subgroup A) [N.Normal]
    (hN : ∀ (γ : Γ) {a : A}, a ∈ N → γ • a ∈ N) (γ : Γ) (a : A) :
    let _ := quotientMulDistribMulAction N hN
    γ • (a : A ⧸ N) = ((γ • a : A) : A ⧸ N) := rfl

/-- When `A` has continuous multiplication and continuous `Γ`-action, the induced `Γ`-action on
`A ⧸ N` (with the quotient topology) is continuous. -/
theorem quotientContinuousSMul [ContinuousMul A] [ContinuousSMul Γ A]
    (N : Subgroup A) [N.Normal] (hN : ∀ (γ : Γ) {a : A}, a ∈ N → γ • a ∈ N) :
    let _ := quotientMulDistribMulAction N hN
    ContinuousSMul Γ (A ⧸ N) := by
  let _ := quotientMulDistribMulAction N hN
  refine ⟨?_⟩
  have hq : IsOpenQuotientMap (Prod.map (id : Γ → Γ) (QuotientGroup.mk : A → A ⧸ N)) :=
    IsOpenQuotientMap.id.prodMap (QuotientGroup.isOpenQuotientMap_mk (N := N))
  rw [← hq.continuous_comp_iff]
  exact QuotientGroup.continuous_mk.comp (continuous_fst.smul continuous_snd)

/-- For any discrete topology on `A ⧸ N` making `QuotientGroup.mk' N` continuous, a continuous
`Γ`-action on `A` descends to a continuous `Γ`-action on `A ⧸ N`. -/
theorem quotientContinuousSMul_of_discreteTopology [ContinuousSMul Γ A]
    (N : Subgroup A) [N.Normal] [TopologicalSpace (A ⧸ N)] [DiscreteTopology (A ⧸ N)]
    (hcont : Continuous (QuotientGroup.mk' N))
    (hN : ∀ (γ : Γ) {a : A}, a ∈ N → γ • a ∈ N) :
    let _ := quotientMulDistribMulAction N hN
    ContinuousSMul Γ (A ⧸ N) := by
  let _ := quotientMulDistribMulAction N hN
  refine ⟨continuous_prod_of_discrete_right.mpr fun q ↦ ?_⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N q
  exact hcont.comp (continuous_id.smul continuous_const)

omit [Group Γ] [TopologicalSpace Γ] [MulDistribMulAction Γ A] in
/-- If `N ≤ A` is open and `A ⧸ N` carries the discrete topology, then `QuotientGroup.mk' N` is
continuous. -/
theorem continuous_quotientMk'_of_isOpen [SeparatelyContinuousMul A]
    (N : Subgroup A) [N.Normal] [TopologicalSpace (A ⧸ N)] [DiscreteTopology (A ⧸ N)]
    (hNopen : IsOpen (N : Set A)) :
    Continuous (QuotientGroup.mk' N) := by
  rw [continuous_discrete_rng]
  intro q
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N q
  have hpre : (QuotientGroup.mk' N) ⁻¹' {QuotientGroup.mk' N a} =
      (fun x : A ↦ a⁻¹ * x) ⁻¹' (N : Set A) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, QuotientGroup.mk'_apply, QuotientGroup.eq]
    rw [← N.inv_mem_iff]
    simp
  rw [hpre]
  exact hNopen.preimage (continuous_const_mul a⁻¹)

/-- The quotient projection `A →ₜ* (A ⧸ N)` packaged for any topology on `A ⧸ N` making
`QuotientGroup.mk' N` continuous. -/
def quotientMkContinuousMonoidHom (N : Subgroup A) [N.Normal]
    [TopologicalSpace (A ⧸ N)] (hcont : Continuous (QuotientGroup.mk' N)) :
    A →ₜ* (A ⧸ N) where
  __ := QuotientGroup.mk' N
  continuous_toFun := hcont

omit [Group Γ] [TopologicalSpace Γ] [MulDistribMulAction Γ A] in
/-- Underlying `MonoidHom` of `quotientMkContinuousMonoidHom`. -/
@[simp, grind =]
theorem coe_quotientMkContinuousMonoidHom (N : Subgroup A) [N.Normal]
    [TopologicalSpace (A ⧸ N)] (hcont : Continuous (QuotientGroup.mk' N)) :
    (quotientMkContinuousMonoidHom N hcont : A →* A ⧸ N) = QuotientGroup.mk' N := rfl

omit [Group Γ] [TopologicalSpace Γ] [MulDistribMulAction Γ A] in
/-- Evaluation of `quotientMkContinuousMonoidHom`. -/
@[simp, grind =]
theorem quotientMkContinuousMonoidHom_apply (N : Subgroup A) [N.Normal]
    [TopologicalSpace (A ⧸ N)] (hcont : Continuous (QuotientGroup.mk' N)) (a : A) :
    quotientMkContinuousMonoidHom N hcont a = (a : A ⧸ N) := rfl

/-- The pointed map `NonabelianH1 Γ A → NonabelianH1 Γ (A ⧸ N)` induced by the continuous quotient
projection onto `A ⧸ N`. -/
def quotientMap (N : Subgroup A) [N.Normal]
    [TopologicalSpace (A ⧸ N)] (hcont : Continuous (QuotientGroup.mk' N))
    (hN : ∀ (γ : Γ) {a : A}, a ∈ N → γ • a ∈ N) :
    let _ := quotientMulDistribMulAction N hN
    NonabelianH1 Γ A → NonabelianH1 Γ (A ⧸ N) :=
  let _ := quotientMulDistribMulAction N hN
  map (ContinuousMonoidHom.id Γ) (quotientMkContinuousMonoidHom N hcont)
    (fun γ a ↦
      show quotientMkContinuousMonoidHom N hcont (ContinuousMonoidHom.id Γ γ • a) =
        γ • quotientMkContinuousMonoidHom N hcont a from
      (quotientMulDistribMulAction_smul_mk N hN γ a).symm)

/-- `quotientMap` preserves the basepoint `1`. -/
@[simp, grind =]
theorem quotientMap_one (N : Subgroup A) [N.Normal]
    [TopologicalSpace (A ⧸ N)] (hcont : Continuous (QuotientGroup.mk' N))
    (hN : ∀ (γ : Γ) {a : A}, a ∈ N → γ • a ∈ N) :
    quotientMap N hcont hN 1 =
      (1 : let _ := quotientMulDistribMulAction N hN; NonabelianH1 Γ (A ⧸ N)) :=
  let _ := quotientMulDistribMulAction N hN
  map_one _ _ _

/-- Evaluation of `quotientMap` on a cocycle class. -/
@[simp, grind =]
theorem quotientMap_mk (N : Subgroup A) [N.Normal]
    [TopologicalSpace (A ⧸ N)] (hcont : Continuous (QuotientGroup.mk' N))
    (hN : ∀ (γ : Γ) {a : A}, a ∈ N → γ • a ∈ N) (f : Cocycle Γ A) :
    quotientMap N hcont hN (mk f) =
      @mk Γ (A ⧸ N) _ _ _ _ (quotientMulDistribMulAction N hN)
        (@Cocycle.map Γ A _ _ _ _ _ Γ (A ⧸ N) _ _ _ _ (quotientMulDistribMulAction N hN)
          (ContinuousMonoidHom.id Γ) (quotientMkContinuousMonoidHom N hcont)
          (let _ := quotientMulDistribMulAction N hN
           fun γ a ↦
             show quotientMkContinuousMonoidHom N hcont (ContinuousMonoidHom.id Γ γ • a) =
               γ • quotientMkContinuousMonoidHom N hcont a from
             (quotientMulDistribMulAction_smul_mk N hN γ a).symm) f) :=
  let _ := quotientMulDistribMulAction N hN
  map_mk _ _ _ f

omit [TopologicalSpace Γ] [TopologicalSpace A] in
/-- The image `H.map (QuotientGroup.mk' N)` of a `Γ`-stable subgroup `H ≤ A` in `A ⧸ N` is
`Γ`-stable under the quotient action. -/
theorem quotient_smul_mem_map (N H : Subgroup A) [N.Normal]
    (hN : ∀ (γ : Γ) {a : A}, a ∈ N → γ • a ∈ N)
    (hH : ∀ (γ : Γ) {a : A}, a ∈ H → γ • a ∈ H) :
    let _ := quotientMulDistribMulAction N hN
    ∀ (γ : Γ) {q : A ⧸ N},
      q ∈ H.map (QuotientGroup.mk' N) → γ • q ∈ H.map (QuotientGroup.mk' N) := by
  intro inst γ q hq
  obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hq
  exact ⟨γ • a, hH γ ha, rfl⟩

end SubgroupAndQuotient

/-! ### 2. Normal subgroup reduction theorem -/

section NormalSubgroupReduction

variable {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [Group A] [TopologicalSpace A]
  [MulDistribMulAction Γ A]

/-- **Normal subgroup reduction**: let `N ≤ H ≤ A` be `Γ`-stable subgroups with `N` normal, and
assume multiplication on `A` and the `Γ`-action on `A` are continuous. Then for any topology on
`A ⧸ N` making `QuotientGroup.mk' N` continuous, a cohomology class `c : NonabelianH1 Γ A` lies
in the image of `NonabelianH1 Γ H` if and only if its quotient image in `NonabelianH1 Γ (A ⧸ N)`
lies in the image of `NonabelianH1 Γ (H.map (QuotientGroup.mk' N))`. -/
theorem mem_range_subgroupInclMap_iff_quotientMap [ContinuousMul A] [ContinuousSMul Γ A]
    {N H : Subgroup A} [N.Normal] (hNH : N ≤ H)
    (hN : ∀ (γ : Γ) {a : A}, a ∈ N → γ • a ∈ N)
    (hH : ∀ (γ : Γ) {a : A}, a ∈ H → γ • a ∈ H)
    [TopologicalSpace (A ⧸ N)] (hcont : Continuous (QuotientGroup.mk' N))
    (c : NonabelianH1 Γ A) :
    c ∈ Set.range (subgroupInclMap H hH) ↔
      quotientMap N hcont hN c ∈
        Set.range (@subgroupInclMap Γ (A ⧸ N) _ _ _ _ (quotientMulDistribMulAction N hN)
          (H.map (QuotientGroup.mk' N)) (quotient_smul_mem_map N H hN hH)) := by
  let _ := subgroupMulDistribMulAction H hH
  let _ := quotientMulDistribMulAction N hN
  let hH' := quotient_smul_mem_map N H hN hH
  let _ := subgroupMulDistribMulAction (H.map (QuotientGroup.mk' N)) hH'
  induction c using induction_on with | mk f =>
  constructor
  · intro hcH
    rw [mem_range_subgroupInclMap_iff] at hcH
    obtain ⟨a, ha⟩ := hcH
    let gQ : Cocycle Γ (H.map (QuotientGroup.mk' N)) :=
      { toFun := fun γ ↦
          ⟨QuotientGroup.mk' N (f.twist a γ),
            ⟨f.twist a γ, by rw [Cocycle.twist_apply]; exact ha γ, rfl⟩⟩
        continuous_toFun := (hcont.comp (f.twist a).continuous).subtype_mk _
        map_mul' := fun γ₁ γ₂ ↦ Subtype.ext <| by
          change (QuotientGroup.mk' N (f.twist a (γ₁ * γ₂)) : A ⧸ N) =
            (QuotientGroup.mk' N (f.twist a γ₁) : A ⧸ N) *
              γ₁ • (QuotientGroup.mk' N (f.twist a γ₂) : A ⧸ N)
          rw [(f.twist a).apply_mul, map_mul]
          simp only [QuotientGroup.mk'_apply, quotientMulDistribMulAction_smul_mk] }
    refine ⟨mk gQ, ?_⟩
    rw [subgroupInclMap_mk, ← mk_twist f a, quotientMap_mk]
    congr 1
    ext γ
    rw [Cocycle.map_apply, Cocycle.map_apply]
    rfl
  · rintro ⟨cQ, hcQ⟩
    induction cQ using induction_on with | mk g =>
    rw [subgroupInclMap_mk, quotientMap_mk] at hcQ
    obtain ⟨q, hq⟩ := mk_eq_mk_iff.mp hcQ
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N q
    rw [mem_range_subgroupInclMap_iff]
    refine ⟨a⁻¹, fun γ ↦ ?_⟩
    have hγ := hq γ
    rw [Cocycle.map_apply, Cocycle.map_apply] at hγ
    simp only [ContinuousMonoidHom.id_toFun, ContinuousMonoidHom.subgroupSubtype_apply,
      quotientMkContinuousMonoidHom_apply, QuotientGroup.mk'_apply] at hγ
    have hmem : (((a⁻¹)⁻¹ * f γ * γ • a⁻¹ : A) : A ⧸ N) ∈ H.map (QuotientGroup.mk' N) := by
      have hlhs : (((a⁻¹)⁻¹ * f γ * γ • a⁻¹ : A) : A ⧸ N) =
          (a : A ⧸ N) * (f γ : A ⧸ N) * (γ • (a : A ⧸ N))⁻¹ := by
        simp only [inv_inv, smul_inv', QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        rw [← quotientMulDistribMulAction_smul_mk N hN]
      rw [hlhs, hγ]
      have hcancel : (a : A ⧸ N) * ((a : A ⧸ N)⁻¹ * (g γ : A ⧸ N) * γ • (a : A ⧸ N)) *
          (γ • (a : A ⧸ N))⁻¹ = (g γ : A ⧸ N) := by
        simp [mul_assoc]
      rw [hcancel]
      exact (g γ).2
    obtain ⟨h, hhH, hh_eq⟩ := hmem
    have hhn : h⁻¹ * ((a⁻¹)⁻¹ * f γ * γ • a⁻¹) ∈ N :=
      QuotientGroup.eq.mp hh_eq
    have hprod : (a⁻¹)⁻¹ * f γ * γ • a⁻¹ = h * (h⁻¹ * ((a⁻¹)⁻¹ * f γ * γ • a⁻¹)) := by
      simp [mul_assoc]
    rw [hprod]
    exact H.mul_mem hhH (hNH hhn)

end NormalSubgroupReduction

/-! ### 3. Direct-product preservation for `NonabelianH1` -/

section ProdEquiv

variable {Γ A₁ A₂ : Type*} [Group Γ] [TopologicalSpace Γ]
  [Group A₁] [TopologicalSpace A₁] [MulDistribMulAction Γ A₁]
  [Group A₂] [TopologicalSpace A₂] [MulDistribMulAction Γ A₂]

/-- Continuous `1`-cocycles into a product `A₁ × A₂` correspond bijectively to pairs of continuous
`1`-cocycles into `A₁` and `A₂`. -/
def prodCocycleEquiv : Cocycle Γ (A₁ × A₂) ≃ Cocycle Γ A₁ × Cocycle Γ A₂ where
  toFun f :=
    (f.map (ContinuousMonoidHom.id Γ) (ContinuousMonoidHom.fst A₁ A₂)
      (fun γ p ↦ show ContinuousMonoidHom.fst A₁ A₂ (ContinuousMonoidHom.id Γ γ • p) =
        γ • ContinuousMonoidHom.fst A₁ A₂ p from rfl),
     f.map (ContinuousMonoidHom.id Γ) (ContinuousMonoidHom.snd A₁ A₂)
      (fun γ p ↦ show ContinuousMonoidHom.snd A₁ A₂ (ContinuousMonoidHom.id Γ γ • p) =
        γ • ContinuousMonoidHom.snd A₁ A₂ p from rfl))
  invFun p :=
    { toFun := fun γ ↦ (p.1 γ, p.2 γ)
      continuous_toFun := p.1.continuous.prodMk p.2.continuous
      map_mul' := fun γ₁ γ₂ ↦ Prod.ext (p.1.apply_mul γ₁ γ₂) (p.2.apply_mul γ₁ γ₂) }
  left_inv f := Cocycle.ext fun γ ↦ by simp
  right_inv p := Prod.ext (Cocycle.ext fun γ ↦ by simp) (Cocycle.ext fun γ ↦ by simp)

/-- Forward first-coordinate evaluation of `prodCocycleEquiv`. -/
@[simp, grind =]
theorem prodCocycleEquiv_fst_apply (f : Cocycle Γ (A₁ × A₂)) (γ : Γ) :
    (prodCocycleEquiv f).1 γ = (f γ).1 := by
  dsimp [prodCocycleEquiv]
  rw [Cocycle.map_apply]
  rfl

/-- Forward second-coordinate evaluation of `prodCocycleEquiv`. -/
@[simp, grind =]
theorem prodCocycleEquiv_snd_apply (f : Cocycle Γ (A₁ × A₂)) (γ : Γ) :
    (prodCocycleEquiv f).2 γ = (f γ).2 := by
  dsimp [prodCocycleEquiv]
  rw [Cocycle.map_apply]
  rfl

/-- Inverse evaluation of `prodCocycleEquiv`. -/
@[simp, grind =]
theorem prodCocycleEquiv_symm_apply (f₁ : Cocycle Γ A₁) (f₂ : Cocycle Γ A₂) (γ : Γ) :
    prodCocycleEquiv.symm (f₁, f₂) γ = (f₁ γ, f₂ γ) := rfl

/-- `prodCocycleEquiv` sends the trivial cocycle `1` to `(1, 1)`. -/
@[simp]
theorem prodCocycleEquiv_one :
    prodCocycleEquiv (1 : Cocycle Γ (A₁ × A₂)) = (1, 1) :=
  Prod.ext (Cocycle.ext fun γ ↦ by simp) (Cocycle.ext fun γ ↦ by simp)

/-- `prodCocycleEquiv.symm` sends `(1, 1)` to the trivial cocycle `1`. -/
@[simp]
theorem prodCocycleEquiv_symm_one :
    prodCocycleEquiv.symm (1, 1) = (1 : Cocycle Γ (A₁ × A₂)) :=
  Cocycle.ext fun γ ↦ by simp

/-- Pointed bijection `NonabelianH1 Γ (A₁ × A₂) ≃ NonabelianH1 Γ A₁ × NonabelianH1 Γ A₂`. -/
noncomputable def prodEquiv : NonabelianH1 Γ (A₁ × A₂) ≃ NonabelianH1 Γ A₁ × NonabelianH1 Γ A₂ :=
  Equiv.ofBijective
    (fun c ↦
      (map (ContinuousMonoidHom.id Γ) (ContinuousMonoidHom.fst A₁ A₂)
        (fun γ p ↦ show ContinuousMonoidHom.fst A₁ A₂ (ContinuousMonoidHom.id Γ γ • p) =
          γ • ContinuousMonoidHom.fst A₁ A₂ p from rfl) c,
       map (ContinuousMonoidHom.id Γ) (ContinuousMonoidHom.snd A₁ A₂)
        (fun γ p ↦ show ContinuousMonoidHom.snd A₁ A₂ (ContinuousMonoidHom.id Γ γ • p) =
          γ • ContinuousMonoidHom.snd A₁ A₂ p from rfl) c))
    ⟨fun c₁ c₂ h ↦ by
        induction c₁ using induction_on with | mk f₁ =>
        induction c₂ using induction_on with | mk f₂ =>
        have h₁ := congrArg Prod.fst h
        have h₂ := congrArg Prod.snd h
        dsimp only at h₁ h₂
        rw [map_mk, map_mk] at h₁ h₂
        obtain ⟨a₁, ha₁⟩ := mk_eq_mk_iff.mp h₁
        obtain ⟨a₂, ha₂⟩ := mk_eq_mk_iff.mp h₂
        refine mk_eq_mk_iff.mpr ⟨(a₁, a₂), fun γ ↦ Prod.ext ?_ ?_⟩
        · simpa using ha₁ γ
        · simpa using ha₂ γ,
      fun ⟨c₁, c₂⟩ ↦ by
        induction c₁ using induction_on with | mk f₁ =>
        induction c₂ using induction_on with | mk f₂ =>
        refine ⟨mk (prodCocycleEquiv.symm (f₁, f₂)), ?_⟩
        dsimp only
        rw [map_mk, map_mk]
        exact Prod.ext (congrArg mk (Cocycle.ext fun γ ↦ by simp))
          (congrArg mk (Cocycle.ext fun γ ↦ by simp))⟩

/-- `prodEquiv` preserves the basepoint `1`. -/
@[simp, grind =]
theorem prodEquiv_one : prodEquiv (1 : NonabelianH1 Γ (A₁ × A₂)) = (1, 1) :=
  Prod.ext (map_one _ _ _) (map_one _ _ _)

/-- Evaluation of `prodEquiv` on a cocycle class. -/
@[simp, grind =]
theorem prodEquiv_mk (f : Cocycle Γ (A₁ × A₂)) :
    prodEquiv (mk f) = (mk (prodCocycleEquiv f).1, mk (prodCocycleEquiv f).2) :=
  Prod.ext (map_mk _ _ _ f) (map_mk _ _ _ f)

/-- Evaluation of `prodEquiv.symm` on a pair of cocycle classes. -/
@[simp, grind =]
theorem prodEquiv_symm_mk (f₁ : Cocycle Γ A₁) (f₂ : Cocycle Γ A₂) :
    prodEquiv.symm (mk f₁, mk f₂) = mk (prodCocycleEquiv.symm (f₁, f₂)) := by
  apply (prodEquiv (Γ := Γ) (A₁ := A₁) (A₂ := A₂)).injective
  rw [Equiv.apply_symm_apply, prodEquiv_mk]
  exact Prod.ext (congrArg mk (Cocycle.ext fun γ ↦ by simp))
    (congrArg mk (Cocycle.ext fun γ ↦ by simp))

/-- `prodEquiv.symm` preserves the basepoint `(1, 1)`. -/
@[simp, grind =]
theorem prodEquiv_symm_one : prodEquiv.symm (1, 1) = (1 : NonabelianH1 Γ (A₁ × A₂)) := by
  rw [← mk_one, ← mk_one, prodEquiv_symm_mk, prodCocycleEquiv_symm_one, mk_one]

/-- First coordinate of `prodEquiv c`. -/
@[grind =]
theorem fst_prodEquiv (c : NonabelianH1 Γ (A₁ × A₂)) :
    (prodEquiv c).1 =
      map (ContinuousMonoidHom.id Γ) (ContinuousMonoidHom.fst A₁ A₂)
        (fun γ p ↦ show ContinuousMonoidHom.fst A₁ A₂ (ContinuousMonoidHom.id Γ γ • p) =
          γ • ContinuousMonoidHom.fst A₁ A₂ p from rfl) c := rfl

/-- Second coordinate of `prodEquiv c`. -/
@[grind =]
theorem snd_prodEquiv (c : NonabelianH1 Γ (A₁ × A₂)) :
    (prodEquiv c).2 =
      map (ContinuousMonoidHom.id Γ) (ContinuousMonoidHom.snd A₁ A₂)
        (fun γ p ↦ show ContinuousMonoidHom.snd A₁ A₂ (ContinuousMonoidHom.id Γ γ • p) =
          γ • ContinuousMonoidHom.snd A₁ A₂ p from rfl) c := rfl

omit [TopologicalSpace Γ] [TopologicalSpace A₁] [TopologicalSpace A₂] in
/-- A product subgroup `H₁.prod H₂` is `Γ`-stable whenever `H₁` and `H₂` are `Γ`-stable. -/
theorem prod_smul_mem_prod {H₁ : Subgroup A₁} {H₂ : Subgroup A₂}
    (hH₁ : ∀ (γ : Γ) {a : A₁}, a ∈ H₁ → γ • a ∈ H₁)
    (hH₂ : ∀ (γ : Γ) {a : A₂}, a ∈ H₂ → γ • a ∈ H₂)
    (γ : Γ) {p : A₁ × A₂} (hp : p ∈ H₁.prod H₂) : γ • p ∈ H₁.prod H₂ :=
  ⟨hH₁ γ hp.1, hH₂ γ hp.2⟩

/-- Subgroup reduction for direct products: a class `c : NonabelianH1 Γ (A₁ × A₂)` comes from the
product subgroup `H₁.prod H₂` if and only if its two projections come from `H₁` and `H₂`. -/
theorem mem_range_subgroupInclMap_prod_iff {H₁ : Subgroup A₁} {H₂ : Subgroup A₂}
    (hH₁ : ∀ (γ : Γ) {a : A₁}, a ∈ H₁ → γ • a ∈ H₁)
    (hH₂ : ∀ (γ : Γ) {a : A₂}, a ∈ H₂ → γ • a ∈ H₂)
    (c : NonabelianH1 Γ (A₁ × A₂)) :
    c ∈ Set.range (subgroupInclMap (H₁.prod H₂) (prod_smul_mem_prod hH₁ hH₂)) ↔
      (prodEquiv c).1 ∈ Set.range (subgroupInclMap H₁ hH₁) ∧
        (prodEquiv c).2 ∈ Set.range (subgroupInclMap H₂ hH₂) := by
  let _ := subgroupMulDistribMulAction H₁ hH₁
  let _ := subgroupMulDistribMulAction H₂ hH₂
  let _ := subgroupMulDistribMulAction (H₁.prod H₂) (prod_smul_mem_prod hH₁ hH₂)
  induction c using induction_on with | mk f =>
  constructor
  · rintro ⟨cH, hcH⟩
    induction cH using induction_on with | mk g =>
    rw [subgroupInclMap_mk] at hcH
    obtain ⟨⟨a₁, a₂⟩, ha⟩ := mk_eq_mk_iff.mp hcH
    let g₁ : Cocycle Γ H₁ :=
      { toFun := fun γ ↦ ⟨(g γ : A₁ × A₂).1, (g γ).2.1⟩
        continuous_toFun :=
          (continuous_fst.comp (continuous_subtype_val.comp g.continuous)).subtype_mk _
        map_mul' := fun γ₁ γ₂ ↦ Subtype.ext <| by
          have hmul := congrArg (fun x : H₁.prod H₂ ↦ (x : A₁ × A₂).1) (g.apply_mul γ₁ γ₂)
          simpa [Subgroup.coe_mul, coe_subgroupMulDistribMulAction_smul] using hmul }
    let g₂ : Cocycle Γ H₂ :=
      { toFun := fun γ ↦ ⟨(g γ : A₁ × A₂).2, (g γ).2.2⟩
        continuous_toFun :=
          (continuous_snd.comp (continuous_subtype_val.comp g.continuous)).subtype_mk _
        map_mul' := fun γ₁ γ₂ ↦ Subtype.ext <| by
          have hmul := congrArg (fun x : H₁.prod H₂ ↦ (x : A₁ × A₂).2) (g.apply_mul γ₁ γ₂)
          simpa [Subgroup.coe_mul, coe_subgroupMulDistribMulAction_smul] using hmul }
    refine ⟨⟨mk g₁, ?_⟩, ⟨mk g₂, ?_⟩⟩
    · rw [subgroupInclMap_mk, prodEquiv_mk]
      refine mk_eq_mk_iff.mpr ⟨a₁, fun γ ↦ ?_⟩
      simpa [g₁] using congrArg Prod.fst (ha γ)
    · rw [subgroupInclMap_mk, prodEquiv_mk]
      refine mk_eq_mk_iff.mpr ⟨a₂, fun γ ↦ ?_⟩
      simpa [g₂] using congrArg Prod.snd (ha γ)
  · rintro ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
    induction c₁ using induction_on with | mk g₁ =>
    induction c₂ using induction_on with | mk g₂ =>
    rw [subgroupInclMap_mk, prodEquiv_mk] at hc₁ hc₂
    obtain ⟨a₁, ha₁⟩ := mk_eq_mk_iff.mp hc₁
    obtain ⟨a₂, ha₂⟩ := mk_eq_mk_iff.mp hc₂
    let g : Cocycle Γ (H₁.prod H₂) :=
      { toFun := fun γ ↦ ⟨((g₁ γ : A₁), (g₂ γ : A₂)), ⟨(g₁ γ).2, (g₂ γ).2⟩⟩
        continuous_toFun :=
          ((continuous_subtype_val.comp g₁.continuous).prodMk
            (continuous_subtype_val.comp g₂.continuous)).subtype_mk _
        map_mul' := fun γ₁ γ₂ ↦ Subtype.ext <| Prod.ext
          (by
            have h1 := congrArg (fun x : H₁ ↦ (x : A₁)) (g₁.apply_mul γ₁ γ₂)
            simpa [Subgroup.coe_mul, coe_subgroupMulDistribMulAction_smul] using h1)
          (by
            have h2 := congrArg (fun x : H₂ ↦ (x : A₂)) (g₂.apply_mul γ₁ γ₂)
            simpa [Subgroup.coe_mul, coe_subgroupMulDistribMulAction_smul] using h2) }
    refine ⟨mk g, ?_⟩
    rw [subgroupInclMap_mk]
    refine mk_eq_mk_iff.mpr ⟨(a₁, a₂), fun γ ↦ ?_⟩
    have h₁ := ha₁ γ
    have h₂ := ha₂ γ
    simp only [Cocycle.map_apply, ContinuousMonoidHom.id_toFun,
      ContinuousMonoidHom.subgroupSubtype_apply] at h₁ h₂ ⊢
    simp only [prodCocycleEquiv_fst_apply] at h₁
    simp only [prodCocycleEquiv_snd_apply] at h₂
    exact Prod.ext h₁ h₂

end ProdEquiv

/-! ### 4. Cocycle twisting of `Γ`-groups and `NonabelianH1` (Serre I.5.3) -/

section Twist

variable {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [Group A] [TopologicalSpace A]
  [MulDistribMulAction Γ A]

/-- Type synonym for `A` equipped with the `f`-twisted `Γ`-action
`γ • x = f γ * (γ • x) * (f γ)⁻¹` for a continuous `1`-cocycle `f : Cocycle Γ A`. -/
def Twisted (_f : Cocycle Γ A) : Type _ := A

namespace Twisted

variable {f : Cocycle Γ A}

instance instGroup (f : Cocycle Γ A) : Group (Twisted f) :=
  inferInstanceAs (Group A)

instance instInhabited (f : Cocycle Γ A) : Inhabited (Twisted f) := ⟨1⟩

instance instTopologicalSpace (f : Cocycle Γ A) : TopologicalSpace (Twisted f) :=
  inferInstanceAs (TopologicalSpace A)

instance instIsTopologicalGroup [IsTopologicalGroup A] (f : Cocycle Γ A) :
    IsTopologicalGroup (Twisted f) :=
  inferInstanceAs (IsTopologicalGroup A)

instance instDiscreteTopology [DiscreteTopology A] (f : Cocycle Γ A) :
    DiscreteTopology (Twisted f) :=
  inferInstanceAs (DiscreteTopology A)

instance instNontrivial [Nontrivial A] (f : Cocycle Γ A) : Nontrivial (Twisted f) :=
  inferInstanceAs (Nontrivial A)

/-- Canonical group isomorphism `Twisted f ≃* A` forgetting the twisted `Γ`-action. -/
def mulEquiv (f : Cocycle Γ A) : Twisted f ≃* A := MulEquiv.refl A

/-- Canonical topological group isomorphism `Twisted f ≃ₜ* A` forgetting the twisted `Γ`-action. -/
def continuousMulEquiv (f : Cocycle Γ A) : Twisted f ≃ₜ* A := ContinuousMulEquiv.refl A

/-- Extensionality for `Twisted f` via `Twisted.mulEquiv f`. -/
@[ext]
theorem ext {x y : Twisted f} (h : mulEquiv f x = mulEquiv f y) : x = y :=
  (mulEquiv f).injective h

/-- Twisted `Γ`-action on `Twisted f` defined by `γ • x = f γ * (γ • x) * (f γ)⁻¹`. -/
instance instMulDistribMulAction (f : Cocycle Γ A) : MulDistribMulAction Γ (Twisted f) where
  smul γ x := (mulEquiv f).symm (f γ * (γ • mulEquiv f x) * (f γ)⁻¹)
  one_smul x := by
    apply (mulEquiv f).injective
    change f 1 * ((1 : Γ) • mulEquiv f x) * (f 1)⁻¹ = mulEquiv f x
    simp
  mul_smul γ₁ γ₂ x := by
    apply (mulEquiv f).injective
    change f (γ₁ * γ₂) * ((γ₁ * γ₂) • mulEquiv f x) * (f (γ₁ * γ₂))⁻¹ =
      f γ₁ * (γ₁ • (f γ₂ * (γ₂ • mulEquiv f x) * (f γ₂)⁻¹)) * (f γ₁)⁻¹
    simp only [f.apply_mul, mul_smul, smul_mul', smul_inv', mul_inv_rev, mul_assoc]
  smul_one γ := by
    apply (mulEquiv f).injective
    change f γ * (γ • (1 : A)) * (f γ)⁻¹ = 1
    simp
  smul_mul γ x y := by
    apply (mulEquiv f).injective
    change f γ * (γ • (mulEquiv f x * mulEquiv f y)) * (f γ)⁻¹ =
      (f γ * (γ • mulEquiv f x) * (f γ)⁻¹) * (f γ * (γ • mulEquiv f y) * (f γ)⁻¹)
    simp [smul_mul', mul_assoc]

/-- Evaluating the twisted `Γ`-action through `Twisted.mulEquiv f`. -/
@[simp, grind =]
theorem mulEquiv_smul (f : Cocycle Γ A) (γ : Γ) (x : Twisted f) :
    mulEquiv f (γ • x) = f γ * (γ • mulEquiv f x) * (f γ)⁻¹ := rfl

/-- Evaluating the twisted `Γ`-action on `(Twisted.mulEquiv f).symm a`. -/
@[simp, grind =]
theorem smul_mulEquiv_symm (f : Cocycle Γ A) (γ : Γ) (a : A) :
    γ • (mulEquiv f).symm a = (mulEquiv f).symm (f γ * (γ • a) * (f γ)⁻¹) := rfl

/-- When `A` is a topological group with continuous `Γ`-action, the twisted `Γ`-action on
`Twisted f` is continuous. -/
instance instContinuousSMul [IsTopologicalGroup A] [ContinuousSMul Γ A] (f : Cocycle Γ A) :
    ContinuousSMul Γ (Twisted f) :=
  ⟨by
    change Continuous fun p : Γ × A ↦ f p.1 * (p.1 • p.2) * (f p.1)⁻¹
    fun_prop⟩

end Twisted

/-- A subgroup `H ≤ A` viewed inside `Twisted f` via `Twisted.mulEquiv f`. -/
def twistedSubgroup (f : Cocycle Γ A) (H : Subgroup A) : Subgroup (Twisted f) :=
  H.comap (Twisted.mulEquiv f : Twisted f →* A)

/-- Membership in `twistedSubgroup f H`. -/
@[simp, grind =]
theorem mem_twistedSubgroup (f : Cocycle Γ A) (H : Subgroup A) (x : Twisted f) :
    x ∈ twistedSubgroup f H ↔ Twisted.mulEquiv f x ∈ H := Iff.rfl

/-- If `H ≤ A` is `Γ`-stable and `f` takes values in `H`, then `twistedSubgroup f H` is `Γ`-stable
under the twisted action on `Twisted f`. -/
theorem twistedSubgroup_smul_mem {f : Cocycle Γ A} {H : Subgroup A}
    (hH : ∀ (γ : Γ) {a : A}, a ∈ H → γ • a ∈ H) (hf : ∀ γ : Γ, f γ ∈ H)
    (γ : Γ) {x : Twisted f} (hx : x ∈ twistedSubgroup f H) :
    γ • x ∈ twistedSubgroup f H := by
  rw [mem_twistedSubgroup, Twisted.mulEquiv_smul]
  exact H.mul_mem (H.mul_mem (hf γ) (hH γ hx)) (H.inv_mem (hf γ))

variable [IsTopologicalGroup A]

/-- Canonical bijection `Cocycle Γ (Twisted f) ≃ Cocycle Γ A` sending `g ↦ (γ ↦ g γ * f γ)`. -/
def twistedCocycleEquiv (f : Cocycle Γ A) : Cocycle Γ (Twisted f) ≃ Cocycle Γ A where
  toFun g :=
    ⟨fun γ ↦ Twisted.mulEquiv f (g γ) * f γ,
      ((Twisted.continuousMulEquiv f).continuous.comp g.continuous).mul f.continuous,
      fun γ₁ γ₂ ↦ by
        have hg := congrArg (Twisted.mulEquiv f) (g.apply_mul γ₁ γ₂)
        rw [_root_.map_mul (Twisted.mulEquiv f), Twisted.mulEquiv_smul] at hg
        rw [hg, f.apply_mul]
        simp [mul_assoc, smul_mul']⟩
  invFun h :=
    ⟨fun γ ↦ (Twisted.mulEquiv f).symm (h γ * (f γ)⁻¹),
      (Twisted.continuousMulEquiv f).symm.continuous.comp (h.continuous.mul f.continuous.inv),
      fun γ₁ γ₂ ↦ by
        apply (Twisted.mulEquiv f).injective
        simp only [MulEquiv.apply_symm_apply]
        rw [_root_.map_mul (Twisted.mulEquiv f), Twisted.mulEquiv_smul]
        simp only [MulEquiv.apply_symm_apply]
        rw [h.apply_mul, f.apply_mul]
        simp [mul_assoc, smul_mul', smul_inv']⟩
  left_inv g := Cocycle.ext fun γ ↦ by
    apply (Twisted.mulEquiv f).injective
    change Twisted.mulEquiv f ((Twisted.mulEquiv f).symm
      (Twisted.mulEquiv f (g γ) * f γ * (f γ)⁻¹)) = Twisted.mulEquiv f (g γ)
    simp
  right_inv h := Cocycle.ext fun γ ↦ by
    change Twisted.mulEquiv f ((Twisted.mulEquiv f).symm (h γ * (f γ)⁻¹)) * f γ = h γ
    simp

/-- Forward evaluation of `twistedCocycleEquiv`. -/
@[simp, grind =]
theorem twistedCocycleEquiv_apply (f : Cocycle Γ A) (g : Cocycle Γ (Twisted f)) (γ : Γ) :
    twistedCocycleEquiv f g γ = Twisted.mulEquiv f (g γ) * f γ := rfl

/-- Inverse evaluation of `twistedCocycleEquiv` through `Twisted.mulEquiv f`. -/
@[simp, grind =]
theorem twistedCocycleEquiv_symm_apply (f : Cocycle Γ A) (h : Cocycle Γ A) (γ : Γ) :
    Twisted.mulEquiv f ((twistedCocycleEquiv f).symm h γ) = h γ * (f γ)⁻¹ := rfl

/-- `twistedCocycleEquiv f` sends the trivial cocycle `1` to `f`. -/
@[simp]
theorem twistedCocycleEquiv_one (f : Cocycle Γ A) :
    twistedCocycleEquiv f 1 = f :=
  Cocycle.ext fun γ ↦ by simp

/-- `(twistedCocycleEquiv f).symm` sends `f` to the trivial cocycle `1`. -/
@[simp]
theorem twistedCocycleEquiv_symm_self (f : Cocycle Γ A) :
    (twistedCocycleEquiv f).symm f = 1 :=
  Cocycle.ext fun γ ↦ by
    apply (Twisted.mulEquiv f).injective
    simp

private theorem twistedH1Fun_mk (f : Cocycle Γ A) (g : Cocycle Γ (Twisted f)) :
    mk (twistedCocycleEquiv f (Classical.choose (mk_surjective (mk g)))) =
      mk (twistedCocycleEquiv f g) := by
  have hc := Classical.choose_spec (mk_surjective (mk g))
  obtain ⟨a, ha⟩ := mk_eq_mk_iff.mp hc
  refine mk_eq_mk_iff.mpr ⟨Twisted.mulEquiv f a, fun γ ↦ ?_⟩
  have hγ := congrArg (Twisted.mulEquiv f) (ha γ)
  rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, Twisted.mulEquiv_smul] at hγ
  simp only [twistedCocycleEquiv_apply, hγ, mul_assoc, inv_mul_cancel, mul_one]

/-- Serre's twisting bijection `NonabelianH1 Γ (Twisted f) ≃ NonabelianH1 Γ A`, sending the
basepoint `1` to `mk f`. -/
noncomputable def twistedH1Equiv (f : Cocycle Γ A) :
    NonabelianH1 Γ (Twisted f) ≃ NonabelianH1 Γ A :=
  Equiv.ofBijective
    (fun c ↦ mk (twistedCocycleEquiv f (Classical.choose (mk_surjective c))))
    ⟨fun c₁ c₂ h ↦ by
        induction c₁ using induction_on with | mk g₁ =>
        induction c₂ using induction_on with | mk g₂ =>
        dsimp only at h
        rw [twistedH1Fun_mk, twistedH1Fun_mk] at h
        obtain ⟨a, ha⟩ := mk_eq_mk_iff.mp h
        refine mk_eq_mk_iff.mpr ⟨(Twisted.mulEquiv f).symm a, fun γ ↦ ?_⟩
        apply (Twisted.mulEquiv f).injective
        rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, Twisted.mulEquiv_smul,
          MulEquiv.apply_symm_apply]
        have hγ := ha γ
        simp only [twistedCocycleEquiv_apply] at hγ
        calc Twisted.mulEquiv f (g₂ γ)
            = (Twisted.mulEquiv f (g₂ γ) * f γ) * (f γ)⁻¹ := by simp
          _ = (a⁻¹ * (Twisted.mulEquiv f (g₁ γ) * f γ) * γ • a) * (f γ)⁻¹ := by rw [hγ]
          _ = a⁻¹ * Twisted.mulEquiv f (g₁ γ) * (f γ * γ • a * (f γ)⁻¹) := by simp [mul_assoc],
      fun c ↦ by
        induction c using induction_on with | mk h =>
        refine ⟨mk ((twistedCocycleEquiv f).symm h), ?_⟩
        dsimp only
        rw [twistedH1Fun_mk, Equiv.apply_symm_apply]⟩

/-- Evaluation of `twistedH1Equiv f` on a cocycle class. -/
@[simp, grind =]
theorem twistedH1Equiv_mk (f : Cocycle Γ A) (g : Cocycle Γ (Twisted f)) :
    twistedH1Equiv f (mk g) = mk (twistedCocycleEquiv f g) :=
  twistedH1Fun_mk f g

/-- Evaluation of `(twistedH1Equiv f).symm` on a cocycle class. -/
@[simp, grind =]
theorem twistedH1Equiv_symm_mk (f : Cocycle Γ A) (h : Cocycle Γ A) :
    (twistedH1Equiv f).symm (mk h) = mk ((twistedCocycleEquiv f).symm h) := by
  apply (twistedH1Equiv f).injective
  rw [Equiv.apply_symm_apply, twistedH1Equiv_mk, Equiv.apply_symm_apply]

/-- `twistedH1Equiv f` sends the basepoint `1` to `mk f`. -/
@[simp, grind =]
theorem twistedH1Equiv_one (f : Cocycle Γ A) :
    twistedH1Equiv f 1 = mk f := by
  rw [one_def, twistedH1Equiv_mk, twistedCocycleEquiv_one]

/-- `(twistedH1Equiv f).symm` sends `mk f` to the basepoint `1`. -/
@[grind =]
theorem twistedH1Equiv_symm_mk_self (f : Cocycle Γ A) :
    (twistedH1Equiv f).symm (mk f) = 1 := by
  rw [twistedH1Equiv_symm_mk, twistedCocycleEquiv_symm_self, mk_one]

/-- Subgroup reduction equivariance under cocycle twisting: when `H ≤ A` is `Γ`-stable and `f`
takes values in `H`, a class `c : NonabelianH1 Γ (Twisted f)` reduces to `twistedSubgroup f H` if
and only if `twistedH1Equiv f c` reduces to `H`. -/
theorem mem_range_subgroupInclMap_twistedSubgroup_iff {f : Cocycle Γ A} {H : Subgroup A}
    (hH : ∀ (γ : Γ) {a : A}, a ∈ H → γ • a ∈ H) (hf : ∀ γ : Γ, f γ ∈ H)
    (c : NonabelianH1 Γ (Twisted f)) :
    c ∈ Set.range (subgroupInclMap (twistedSubgroup f H) (twistedSubgroup_smul_mem hH hf)) ↔
      twistedH1Equiv f c ∈ Set.range (subgroupInclMap H hH) := by
  let _ := subgroupMulDistribMulAction H hH
  let _ := subgroupMulDistribMulAction (twistedSubgroup f H) (twistedSubgroup_smul_mem hH hf)
  induction c using induction_on with | mk g =>
  constructor
  · rintro ⟨cH, hcH⟩
    induction cH using induction_on with | mk gH =>
    rw [subgroupInclMap_mk] at hcH
    obtain ⟨a, ha⟩ := mk_eq_mk_iff.mp hcH
    let k : Cocycle Γ H :=
      { toFun := fun γ ↦ ⟨Twisted.mulEquiv f (gH γ : Twisted f) * f γ, H.mul_mem (gH γ).2 (hf γ)⟩
        continuous_toFun :=
          (((Twisted.continuousMulEquiv f).continuous.comp
            (continuous_subtype_val.comp gH.continuous)).mul f.continuous).subtype_mk _
        map_mul' := fun γ₁ γ₂ ↦ Subtype.ext <| by
          have hgH := congrArg (fun x : twistedSubgroup f H ↦ Twisted.mulEquiv f (x : Twisted f))
            (gH.apply_mul γ₁ γ₂)
          simp only [Subgroup.coe_mul, coe_subgroupMulDistribMulAction_smul, _root_.map_mul,
            Twisted.mulEquiv_smul] at hgH
          change Twisted.mulEquiv f (gH (γ₁ * γ₂) : Twisted f) * f (γ₁ * γ₂) =
            (Twisted.mulEquiv f (gH γ₁ : Twisted f) * f γ₁) *
              (γ₁ • (Twisted.mulEquiv f (gH γ₂ : Twisted f) * f γ₂))
          rw [hgH, f.apply_mul]
          simp [mul_assoc, smul_mul'] }
    refine ⟨mk k, ?_⟩
    rw [subgroupInclMap_mk, twistedH1Equiv_mk]
    refine mk_eq_mk_iff.mpr ⟨Twisted.mulEquiv f a, fun γ ↦ ?_⟩
    have hγ := congrArg (Twisted.mulEquiv f) (ha γ)
    simp only [Cocycle.map_apply, ContinuousMonoidHom.id_toFun,
      ContinuousMonoidHom.subgroupSubtype_apply, _root_.map_mul, _root_.map_inv,
      Twisted.mulEquiv_smul] at hγ
    simp only [Cocycle.map_apply, ContinuousMonoidHom.id_toFun,
      ContinuousMonoidHom.subgroupSubtype_apply, twistedCocycleEquiv_apply]
    change Twisted.mulEquiv f (g γ) * f γ =
      (Twisted.mulEquiv f a)⁻¹ * ((k γ : H) : A) * γ • Twisted.mulEquiv f a
    change Twisted.mulEquiv f (g γ) * f γ =
      (Twisted.mulEquiv f a)⁻¹ * (Twisted.mulEquiv f (gH γ : Twisted f) * f γ) *
        γ • Twisted.mulEquiv f a
    rw [hγ]
    simp [mul_assoc]
  · rintro ⟨cH, hcH⟩
    induction cH using induction_on with | mk k =>
    rw [subgroupInclMap_mk, twistedH1Equiv_mk] at hcH
    obtain ⟨a, ha⟩ := mk_eq_mk_iff.mp hcH
    let kA : Cocycle Γ A :=
      k.map (ContinuousMonoidHom.id Γ) (ContinuousMonoidHom.subgroupSubtype H)
        (fun γ x ↦ show ContinuousMonoidHom.subgroupSubtype H (ContinuousMonoidHom.id Γ γ • x) =
          γ • ContinuousMonoidHom.subgroupSubtype H x from rfl)
    let kTw : Cocycle Γ (Twisted f) := (twistedCocycleEquiv f).symm kA
    let gH : Cocycle Γ (twistedSubgroup f H) :=
      { toFun := fun γ ↦ ⟨kTw γ, by
          rw [mem_twistedSubgroup, twistedCocycleEquiv_symm_apply]
          simp only [kA, Cocycle.map_apply, ContinuousMonoidHom.id_toFun,
            ContinuousMonoidHom.subgroupSubtype_apply]
          exact H.mul_mem (k γ).2 (H.inv_mem (hf γ))⟩
        continuous_toFun := kTw.continuous.subtype_mk fun γ ↦ by
          rw [mem_twistedSubgroup, twistedCocycleEquiv_symm_apply]
          simp only [kA, Cocycle.map_apply, ContinuousMonoidHom.id_toFun,
            ContinuousMonoidHom.subgroupSubtype_apply]
          exact H.mul_mem (k γ).2 (H.inv_mem (hf γ))
        map_mul' := fun γ₁ γ₂ ↦ Subtype.ext (kTw.apply_mul γ₁ γ₂) }
    refine ⟨mk gH, ?_⟩
    rw [subgroupInclMap_mk]
    refine mk_eq_mk_iff.mpr ⟨(Twisted.mulEquiv f).symm a, fun γ ↦ ?_⟩
    apply (Twisted.mulEquiv f).injective
    have hγ := ha γ
    simp only [Cocycle.map_apply, ContinuousMonoidHom.id_toFun,
      ContinuousMonoidHom.subgroupSubtype_apply, twistedCocycleEquiv_apply] at hγ
    simp only [Cocycle.map_apply, ContinuousMonoidHom.id_toFun,
      ContinuousMonoidHom.subgroupSubtype_apply, _root_.map_mul, _root_.map_inv,
      MulEquiv.apply_symm_apply, Twisted.mulEquiv_smul]
    change Twisted.mulEquiv f (g γ) =
      a⁻¹ * Twisted.mulEquiv f (gH γ : Twisted f) * (f γ * γ • a * (f γ)⁻¹)
    have hgH : Twisted.mulEquiv f (gH γ : Twisted f) = (k γ : A) * (f γ)⁻¹ := by
      change Twisted.mulEquiv f (kTw γ) = (k γ : A) * (f γ)⁻¹
      rw [show kTw = (twistedCocycleEquiv f).symm kA from rfl, twistedCocycleEquiv_symm_apply]
      simp [kA]
    rw [hgH]
    calc Twisted.mulEquiv f (g γ)
        = (Twisted.mulEquiv f (g γ) * f γ) * (f γ)⁻¹ := by simp
      _ = (a⁻¹ * (k γ : A) * γ • a) * (f γ)⁻¹ := by rw [hγ]
      _ = a⁻¹ * ((k γ : A) * (f γ)⁻¹) * (f γ * γ • a * (f γ)⁻¹) := by simp [mul_assoc]

end Twist

/-! ### 5. Active `[Nontrivial]` witnesses on `Equiv.Perm (Fin 4)` -/

section PermWitnesses

attribute [local instance] trivialMulDistribMulAction

private def zmodTwoPowerCocycle {A : Type*} [Group A] [TopologicalSpace A]
    [MulDistribMulAction (Multiplicative (ZMod 2)) A]
    (htriv : ∀ (γ : Multiplicative (ZMod 2)) (a : A), γ • a = a)
    (σ : A) (hsq : σ ^ 2 = 1) :
    Cocycle (Multiplicative (ZMod 2)) A :=
  ((cocycleEquivContinuousMonoidHom htriv).symm
    { toFun := fun x ↦ σ ^ x.toAdd.val
      map_one' := by simp
      map_mul' := fun x y ↦ by
        rw [toAdd_mul, ZMod.val_add, ← pow_add]
        set s := x.toAdd.val + y.toAdd.val
        conv_rhs => rw [← Nat.div_add_mod s 2, pow_add, pow_mul, hsq, one_pow, one_mul]
      continuous_toFun := continuous_of_discreteTopology })

private theorem zmodTwoPowerCocycle_apply_one {A : Type*} [Group A] [TopologicalSpace A]
    [MulDistribMulAction (Multiplicative (ZMod 2)) A]
    (htriv : ∀ (γ : Multiplicative (ZMod 2)) (a : A), γ • a = a)
    (σ : A) (hsq : σ ^ 2 = 1) :
    zmodTwoPowerCocycle htriv σ hsq (Multiplicative.ofAdd (1 : ZMod 2)) = σ := by
  change σ ^ (1 : ZMod 2).val = σ
  have hval : (1 : ZMod 2).val = 1 := rfl
  rw [hval, pow_one]

private theorem mk_zmodTwoPowerCocycle_ne_one {A : Type*} [Group A] [TopologicalSpace A]
    [MulDistribMulAction (Multiplicative (ZMod 2)) A]
    (htriv : ∀ (γ : Multiplicative (ZMod 2)) (a : A), γ • a = a)
    {σ : A} (hsq : σ ^ 2 = 1) (hne : σ ≠ 1) :
    mk (zmodTwoPowerCocycle htriv σ hsq) ≠ 1 := fun h ↦ by
  obtain ⟨a, ha⟩ := mk_eq_one_iff.mp h
  have h1 := ha (Multiplicative.ofAdd (1 : ZMod 2))
  rw [zmodTwoPowerCocycle_apply_one, htriv, inv_mul_cancel] at h1
  exact hne h1

private def doubleSwapPermFinFour : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 2 3

private theorem doubleSwapPermFinFour_sq : doubleSwapPermFinFour ^ 2 = 1 := by
  decide

private theorem doubleSwapPermFinFour_ne_one : doubleSwapPermFinFour ≠ 1 := by
  decide

private theorem doubleSwapPermFinFour_mem_alt :
    doubleSwapPermFinFour ∈ alternatingGroup (Fin 4) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  have h01 : Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1) = -1 :=
    Equiv.Perm.sign_swap (by decide)
  have h23 : Equiv.Perm.sign (Equiv.swap (2 : Fin 4) 3) = -1 :=
    Equiv.Perm.sign_swap (by decide)
  simp [doubleSwapPermFinFour, map_mul, h01, h23]

private def swapPermFinFour : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1

private theorem swapPermFinFour_sq : swapPermFinFour ^ 2 = 1 := by
  decide

private theorem swapPermFinFour_not_mem_alt :
    swapPermFinFour ∉ alternatingGroup (Fin 4) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  have h01 : Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1) = -1 :=
    Equiv.Perm.sign_swap (by decide)
  rw [swapPermFinFour, h01]
  decide

/-- Positive witness for normal subgroup reduction: for discrete `Multiplicative (ZMod 2)` acting
trivially on `Equiv.Perm (Fin 4)`, the double transposition `(0 1)(2 3)` defines a non-basepoint
cohomology class `c ≠ 1` in `NonabelianH1 (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 4))` whose
quotient image in `Equiv.Perm (Fin 4) ⧸ alternatingGroup (Fin 4)` is trivial and which therefore
reduces to `alternatingGroup (Fin 4)`. -/
theorem exists_mem_range_subgroupInclMap_ne_one_permFinFour :
    let hA4 : ∀ (γ : Multiplicative (ZMod 2)) {a : Equiv.Perm (Fin 4)},
        a ∈ alternatingGroup (Fin 4) → γ • a ∈ alternatingGroup (Fin 4) :=
      fun γ _ ha ↦ by simpa [trivialMulDistribMulAction_smul] using ha
    let _ := subgroupMulDistribMulAction (alternatingGroup (Fin 4)) hA4
    let _ := quotientMulDistribMulAction (alternatingGroup (Fin 4)) hA4
    ∃ c : NonabelianH1 (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 4)),
      c ≠ 1 ∧
      c ∈ Set.range (subgroupInclMap (alternatingGroup (Fin 4)) hA4) ∧
      quotientMap (alternatingGroup (Fin 4))
        (show Continuous (QuotientGroup.mk' (alternatingGroup (Fin 4))) from
          QuotientGroup.continuous_mk) hA4 c = 1 := by
  intro hA4 _ _
  let _ : ContinuousSMul (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 4)) :=
    ⟨continuous_of_discreteTopology⟩
  let f := zmodTwoPowerCocycle (trivialMulDistribMulAction_smul (G := Multiplicative (ZMod 2))
    (M := Equiv.Perm (Fin 4))) doubleSwapPermFinFour doubleSwapPermFinFour_sq
  refine ⟨mk f, mk_zmodTwoPowerCocycle_ne_one _ doubleSwapPermFinFour_sq
    doubleSwapPermFinFour_ne_one, ?_, ?_⟩
  · rw [mem_range_subgroupInclMap_iff]
    refine ⟨1, fun x ↦ ?_⟩
    rw [inv_one, one_mul, trivialMulDistribMulAction_smul, mul_one]
    change doubleSwapPermFinFour ^ x.toAdd.val ∈ alternatingGroup (Fin 4)
    exact (alternatingGroup (Fin 4)).pow_mem doubleSwapPermFinFour_mem_alt _
  · rw [quotientMap_mk, mk_eq_one_iff]
    refine ⟨1, fun x ↦ ?_⟩
    rw [Cocycle.map_apply]
    simp only [inv_one, smul_one, mul_one, ContinuousMonoidHom.id_toFun,
      quotientMkContinuousMonoidHom_apply]
    change ((doubleSwapPermFinFour ^ x.toAdd.val : Equiv.Perm (Fin 4)) :
      Equiv.Perm (Fin 4) ⧸ alternatingGroup (Fin 4)) = 1
    rw [QuotientGroup.eq_one_iff]
    exact (alternatingGroup (Fin 4)).pow_mem doubleSwapPermFinFour_mem_alt _

/-- Negative obstruction witness for normal subgroup reduction: for discrete
`Multiplicative (ZMod 2)` acting trivially on `Equiv.Perm (Fin 4)`, the transposition `(0 1)`
defines a cohomology class whose quotient image in `Equiv.Perm (Fin 4) ⧸ alternatingGroup (Fin 4)`
is non-trivial and therefore fails to reduce to `alternatingGroup (Fin 4)`. -/
theorem exists_not_mem_range_subgroupInclMap_permFinFour :
    let hA4 : ∀ (γ : Multiplicative (ZMod 2)) {a : Equiv.Perm (Fin 4)},
        a ∈ alternatingGroup (Fin 4) → γ • a ∈ alternatingGroup (Fin 4) :=
      fun γ _ ha ↦ by simpa [trivialMulDistribMulAction_smul] using ha
    let hA4Q : ∀ (γ : Multiplicative (ZMod 2))
        {q : Equiv.Perm (Fin 4) ⧸ alternatingGroup (Fin 4)},
        q ∈ (alternatingGroup (Fin 4)).map (QuotientGroup.mk' (alternatingGroup (Fin 4))) →
        let _ := quotientMulDistribMulAction (alternatingGroup (Fin 4)) hA4
        γ • q ∈ (alternatingGroup (Fin 4)).map
          (QuotientGroup.mk' (alternatingGroup (Fin 4))) :=
      quotient_smul_mem_map (alternatingGroup (Fin 4)) (alternatingGroup (Fin 4)) hA4 hA4
    let _ := subgroupMulDistribMulAction (alternatingGroup (Fin 4)) hA4
    let _ := quotientMulDistribMulAction (alternatingGroup (Fin 4)) hA4
    let _ := subgroupMulDistribMulAction
      ((alternatingGroup (Fin 4)).map (QuotientGroup.mk' (alternatingGroup (Fin 4)))) hA4Q
    ∃ c : NonabelianH1 (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 4)),
      c ∉ Set.range (subgroupInclMap (alternatingGroup (Fin 4)) hA4) ∧
      quotientMap (alternatingGroup (Fin 4))
        (show Continuous (QuotientGroup.mk' (alternatingGroup (Fin 4))) from
          QuotientGroup.continuous_mk) hA4 c ∉
        Set.range (subgroupInclMap
          ((alternatingGroup (Fin 4)).map (QuotientGroup.mk' (alternatingGroup (Fin 4))))
          hA4Q) := by
  intro hA4 hA4Q _ _ _
  let _ : ContinuousSMul (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 4)) :=
    ⟨continuous_of_discreteTopology⟩
  let f := zmodTwoPowerCocycle (trivialMulDistribMulAction_smul (G := Multiplicative (ZMod 2))
    (M := Equiv.Perm (Fin 4))) swapPermFinFour swapPermFinFour_sq
  have hnotQ : quotientMap (alternatingGroup (Fin 4))
      (show Continuous (QuotientGroup.mk' (alternatingGroup (Fin 4))) from
        QuotientGroup.continuous_mk) hA4 (mk f) ∉
      Set.range (subgroupInclMap
        ((alternatingGroup (Fin 4)).map (QuotientGroup.mk' (alternatingGroup (Fin 4))))
        hA4Q) := by
    rintro ⟨cQ, hcQ⟩
    induction cQ using induction_on with | mk g =>
    rw [subgroupInclMap_mk, quotientMap_mk] at hcQ
    obtain ⟨q, hq⟩ := mk_eq_mk_iff.mp hcQ
    have h1 := hq (Multiplicative.ofAdd (1 : ZMod 2))
    rw [Cocycle.map_apply, Cocycle.map_apply] at h1
    simp only [ContinuousMonoidHom.id_toFun, ContinuousMonoidHom.subgroupSubtype_apply,
      quotientMkContinuousMonoidHom_apply] at h1
    have htriv_q : ∀ (γ : Multiplicative (ZMod 2))
        (x : Equiv.Perm (Fin 4) ⧸ alternatingGroup (Fin 4)),
        γ • x = x := fun γ x ↦ by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (alternatingGroup (Fin 4)) x
      rw [QuotientGroup.mk'_apply, quotientMulDistribMulAction_smul_mk,
        trivialMulDistribMulAction_smul]
    rw [htriv_q, zmodTwoPowerCocycle_apply_one] at h1
    have hmem : (g (Multiplicative.ofAdd (1 : ZMod 2)) :
        Equiv.Perm (Fin 4) ⧸ alternatingGroup (Fin 4)) = 1 := by
      obtain ⟨σ, hσ, hσ_eq⟩ := (g (Multiplicative.ofAdd (1 : ZMod 2))).2
      rw [← hσ_eq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hσ
    rw [hmem] at h1
    have heq1 : (swapPermFinFour : Equiv.Perm (Fin 4) ⧸ alternatingGroup (Fin 4)) = 1 := by
      simpa using h1
    rw [QuotientGroup.eq_one_iff] at heq1
    exact swapPermFinFour_not_mem_alt heq1
  refine ⟨mk f, fun hmem ↦ hnotQ ?_, hnotQ⟩
  exact (mem_range_subgroupInclMap_iff_quotientMap le_rfl hA4 hA4
    (show Continuous (QuotientGroup.mk' (alternatingGroup (Fin 4))) from
      QuotientGroup.continuous_mk) (mk f)).mp hmem

/-- Positive and negative witness for product subgroup reduction on
`Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4)`. -/
theorem exists_prod_reduction_and_obstruction_permFinFour :
    let hA4 : ∀ (γ : Multiplicative (ZMod 2)) {a : Equiv.Perm (Fin 4)},
        a ∈ alternatingGroup (Fin 4) → γ • a ∈ alternatingGroup (Fin 4) :=
      fun γ _ ha ↦ by simpa [trivialMulDistribMulAction_smul] using ha
    let _ := subgroupMulDistribMulAction (alternatingGroup (Fin 4)) hA4
    let _ := subgroupMulDistribMulAction
      ((alternatingGroup (Fin 4)).prod (alternatingGroup (Fin 4)))
      (prod_smul_mem_prod hA4 hA4)
    ∃ c₁ c₂ : NonabelianH1 (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4)),
      c₁ ≠ 1 ∧
      c₁ ∈ Set.range (subgroupInclMap
        ((alternatingGroup (Fin 4)).prod (alternatingGroup (Fin 4)))
        (prod_smul_mem_prod hA4 hA4)) ∧
      c₂ ∉ Set.range (subgroupInclMap
        ((alternatingGroup (Fin 4)).prod (alternatingGroup (Fin 4)))
        (prod_smul_mem_prod hA4 hA4)) := by
  intro hA4 _ _
  let _ : ContinuousSMul (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 4)) :=
    ⟨continuous_of_discreteTopology⟩
  let fEven := zmodTwoPowerCocycle (trivialMulDistribMulAction_smul (G := Multiplicative (ZMod 2))
    (M := Equiv.Perm (Fin 4))) doubleSwapPermFinFour doubleSwapPermFinFour_sq
  let fOdd := zmodTwoPowerCocycle (trivialMulDistribMulAction_smul (G := Multiplicative (ZMod 2))
    (M := Equiv.Perm (Fin 4))) swapPermFinFour swapPermFinFour_sq
  let c₁ := prodEquiv.symm (mk fEven, (1 : NonabelianH1 (Multiplicative (ZMod 2))
    (Equiv.Perm (Fin 4))))
  let c₂ := prodEquiv.symm (mk fOdd, (1 : NonabelianH1 (Multiplicative (ZMod 2))
    (Equiv.Perm (Fin 4))))
  refine ⟨c₁, c₂, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun x ↦ (prodEquiv x).1) h
    simp only [c₁, Equiv.apply_symm_apply, prodEquiv_one] at h1
    exact mk_zmodTwoPowerCocycle_ne_one _ doubleSwapPermFinFour_sq
      doubleSwapPermFinFour_ne_one h1
  · rw [mem_range_subgroupInclMap_prod_iff hA4 hA4]
    simp only [c₁, Equiv.apply_symm_apply]
    refine ⟨?_, ⟨1, subgroupInclMap_one _ _⟩⟩
    rw [mem_range_subgroupInclMap_iff]
    refine ⟨1, fun x ↦ ?_⟩
    rw [inv_one, one_mul, trivialMulDistribMulAction_smul, mul_one]
    change doubleSwapPermFinFour ^ x.toAdd.val ∈ alternatingGroup (Fin 4)
    exact (alternatingGroup (Fin 4)).pow_mem doubleSwapPermFinFour_mem_alt _
  · rw [mem_range_subgroupInclMap_prod_iff hA4 hA4]
    simp only [c₂, Equiv.apply_symm_apply]
    rintro ⟨hodd, -⟩
    rw [mem_range_subgroupInclMap_iff] at hodd
    obtain ⟨a, ha⟩ := hodd
    have h1 := ha (Multiplicative.ofAdd (1 : ZMod 2))
    rw [zmodTwoPowerCocycle_apply_one, trivialMulDistribMulAction_smul,
      Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv] at h1
    rw [mul_comm (Equiv.Perm.sign a)⁻¹, inv_mul_cancel_right,
      ← Equiv.Perm.mem_alternatingGroup] at h1
    exact swapPermFinFour_not_mem_alt h1

/-- Active twisting witness: twisting `Equiv.Perm (Fin 4)` by the odd cocycle shifts the
basepoint `1` to a non-basepoint class `mk fOdd ≠ 1`, while twisting by the even cocycle sends `1`
to a nontrivial class reducing to `alternatingGroup (Fin 4)`. -/
theorem exists_twisted_basepoint_shift_permFinFour :
    let hA4 : ∀ (γ : Multiplicative (ZMod 2)) {a : Equiv.Perm (Fin 4)},
        a ∈ alternatingGroup (Fin 4) → γ • a ∈ alternatingGroup (Fin 4) :=
      fun γ _ ha ↦ by simpa [trivialMulDistribMulAction_smul] using ha
    let _ := subgroupMulDistribMulAction (alternatingGroup (Fin 4)) hA4
    ∃ fOdd fEven : Cocycle (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 4)),
      ∃ hfEven : ∀ γ, fEven γ ∈ alternatingGroup (Fin 4),
        twistedH1Equiv fOdd 1 ≠ 1 ∧
        let _ := subgroupMulDistribMulAction (twistedSubgroup fEven (alternatingGroup (Fin 4)))
          (twistedSubgroup_smul_mem hA4 hfEven)
        (1 : NonabelianH1 (Multiplicative (ZMod 2)) (Twisted fEven)) ∈
          Set.range (subgroupInclMap (twistedSubgroup fEven (alternatingGroup (Fin 4)))
            (twistedSubgroup_smul_mem hA4 hfEven)) ∧
        twistedH1Equiv fEven 1 ∈ Set.range (subgroupInclMap (alternatingGroup (Fin 4)) hA4) ∧
        twistedH1Equiv fEven 1 ≠ 1 := by
  intro hA4 _
  let fOdd := zmodTwoPowerCocycle (trivialMulDistribMulAction_smul (G := Multiplicative (ZMod 2))
    (M := Equiv.Perm (Fin 4))) swapPermFinFour swapPermFinFour_sq
  let fEven := zmodTwoPowerCocycle (trivialMulDistribMulAction_smul (G := Multiplicative (ZMod 2))
    (M := Equiv.Perm (Fin 4))) doubleSwapPermFinFour doubleSwapPermFinFour_sq
  have hfEven : ∀ γ, fEven γ ∈ alternatingGroup (Fin 4) := fun γ ↦ by
    change doubleSwapPermFinFour ^ γ.toAdd.val ∈ alternatingGroup (Fin 4)
    exact (alternatingGroup (Fin 4)).pow_mem doubleSwapPermFinFour_mem_alt _
  have h1_mem :
      let _ := subgroupMulDistribMulAction (twistedSubgroup fEven (alternatingGroup (Fin 4)))
        (twistedSubgroup_smul_mem hA4 hfEven)
      (1 : NonabelianH1 (Multiplicative (ZMod 2)) (Twisted fEven)) ∈
        Set.range (subgroupInclMap (twistedSubgroup fEven (alternatingGroup (Fin 4)))
          (twistedSubgroup_smul_mem hA4 hfEven)) :=
    ⟨1, subgroupInclMap_one _ _⟩
  refine ⟨fOdd, fEven, hfEven, ?_, h1_mem, ?_, ?_⟩
  · rw [twistedH1Equiv_one]
    exact mk_zmodTwoPowerCocycle_ne_one _ swapPermFinFour_sq (by decide)
  · exact (mem_range_subgroupInclMap_twistedSubgroup_iff hA4 hfEven 1).mp h1_mem
  · rw [twistedH1Equiv_one]
    exact mk_zmodTwoPowerCocycle_ne_one _ doubleSwapPermFinFour_sq doubleSwapPermFinFour_ne_one

end PermWitnesses

end TauCeti.NonabelianH1
