module

public import PaperLib.LinearAlgebra.HodgeStructure.TypedMorphism
public import TauCeti.Geometry.Hodge.Realification

/-!
# Griffiths Intermediate Jacobians and Odd-Weight Real Tori

Griffiths intermediate Jacobians of pure Hodge structures, typed functoriality along integral
bidegree-`(r, r)` morphisms, odd-weight real torus decompositions, and integral lattice
identifications:

1. **Griffiths intermediate Jacobians**: `intermediateJacobianSubgroup`, `IntermediateJacobian`,
   `intermediateJacobianMk`, and typed functoriality `intermediateJacobianMap` and
   `HodgeStructure.TypedHom.intermediateJacobianMap` along integral bidegree-`(r, r)` morphisms.
2. **Odd-weight real tori and lattices**: `IsCompl (hs.F p) (hs.conjF p)` and
   `hs.oddWeightRealTorusEquiv` in weight `2 * p - 1`, integral torus identifications
   `intermediateJacobianRealPointsEquiv` and `intermediateJacobianRealificationEquiv`, and lattice
   embedding under `[Module.Flat ℤ V]`.

## Main declarations

* `TauCeti.Hodge.intermediateJacobianSubgroup`, `TauCeti.Hodge.IntermediateJacobian`,
  `TauCeti.Hodge.intermediateJacobianMk`, `TauCeti.Hodge.intermediateJacobianMap`,
  `TauCeti.Hodge.HodgeStructure.TypedHom.intermediateJacobianMap`.
* `TauCeti.Hodge.HodgeStructureOn.isCompl_F_conjF_of_odd_weight`,
  `TauCeti.Hodge.HodgeStructureOn.oddWeightRealTorusEquiv`,
  `TauCeti.Hodge.realPoints_latticeConjugation_eq`,
  `TauCeti.Hodge.intermediateJacobianRealPointsEquiv`,
  `TauCeti.Hodge.realificationLinearEquivRealPoints`,
  `TauCeti.Hodge.intermediateJacobianRealificationEquiv`,
  `TauCeti.Hodge.injective_of_flat`, `TauCeti.Hodge.latticeRangeAddEquiv`.
-/

public section
namespace TauCeti.Hodge
open IsBaseChange
open scoped TensorProduct
universe u v u₁ u₂ u₃ v₁ v₂ v₃

/-! ### 1. Griffiths intermediate Jacobians and typed functoriality -/
section IntermediateJacobianDef
variable {V : Type u} {Vℂ : Type v} [AddCommGroup V] [AddCommGroup Vℂ] [Module ℂ Vℂ]
  {ιℂ : V →ₗ[ℤ] Vℂ}

/-- Subgroup $F^p V_{\mathbb{C}} + \iota_{\mathbb{C}}(V)$ cutting out $J^p(H)$. -/
noncomputable def intermediateJacobianSubgroup (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ}
    (hs : HodgeStructure hℂ n) (p : ℤ) : AddSubgroup Vℂ :=
  (hs.F p).toAddSubgroup ⊔ ιℂ.toAddMonoidHom.range

/-- Unfolding identity for `intermediateJacobianSubgroup`. -/
theorem intermediateJacobianSubgroup_def (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ}
    (hs : HodgeStructure hℂ n) (p : ℤ) :
    intermediateJacobianSubgroup hℂ hs p = (hs.F p).toAddSubgroup ⊔ ιℂ.toAddMonoidHom.range := by
  rw [intermediateJacobianSubgroup]

/-- Membership criterion for `intermediateJacobianSubgroup hℂ hs p`. -/
@[simp, grind =] theorem mem_intermediateJacobianSubgroup_iff (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ}
    (hs : HodgeStructure hℂ n) (p : ℤ) (z : Vℂ) :
    z ∈ intermediateJacobianSubgroup hℂ hs p ↔ ∃ w ∈ hs.F p, ∃ v : V, w + ιℂ v = z := by
  rw [intermediateJacobianSubgroup_def, AddSubgroup.mem_sup]
  exact ⟨fun ⟨w, hw, _, ⟨v, rfl⟩, h⟩ ↦ ⟨w, hw, v, h⟩, fun ⟨w, hw, v, h⟩ ↦ ⟨w, hw, _, ⟨v, rfl⟩, h⟩⟩

/-- Every lattice element `ιℂ v` belongs to `intermediateJacobianSubgroup hℂ hs p`. -/
theorem apply_mem_intermediateJacobianSubgroup (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ}
    (hs : HodgeStructure hℂ n) (p : ℤ) (v : V) :
    ιℂ v ∈ intermediateJacobianSubgroup hℂ hs p := by
  rw [intermediateJacobianSubgroup_def]; exact AddSubgroup.mem_sup_right ⟨v, rfl⟩

/-- The `p`-th **Griffiths intermediate Jacobian**
$J^p(H) = V_{\mathbb{C}} / (F^p V_{\mathbb{C}} + \iota_{\mathbb{C}}(V))$ of `hs`. -/
abbrev IntermediateJacobian (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ} (hs : HodgeStructure hℂ n)
    (p : ℤ) : Type v := Vℂ ⧸ intermediateJacobianSubgroup hℂ hs p

/-- Canonical surjective additive homomorphism $\pi_{H, p} : V_{\mathbb{C}} \to J^p(H)$. -/
noncomputable def intermediateJacobianMk (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ}
    (hs : HodgeStructure hℂ n) (p : ℤ) : Vℂ →+ IntermediateJacobian hℂ hs p :=
  QuotientAddGroup.mk' (intermediateJacobianSubgroup hℂ hs p)

/-- Unfolding identity for `intermediateJacobianMk`. -/
theorem intermediateJacobianMk_def (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ}
    (hs : HodgeStructure hℂ n) (p : ℤ) :
    intermediateJacobianMk hℂ hs p =
      QuotientAddGroup.mk' (intermediateJacobianSubgroup hℂ hs p) := by rw [intermediateJacobianMk]

/-- The kernel of `intermediateJacobianMk hℂ hs p` is `intermediateJacobianSubgroup hℂ hs p`. -/
@[simp] theorem ker_intermediateJacobianMk (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ}
    (hs : HodgeStructure hℂ n) (p : ℤ) :
    (intermediateJacobianMk hℂ hs p).ker = intermediateJacobianSubgroup hℂ hs p := by
  rw [intermediateJacobianMk_def, QuotientAddGroup.ker_mk']

/-- The quotient projection `intermediateJacobianMk hℂ hs p` onto $J^p(H)$ is surjective. -/
theorem intermediateJacobianMk_surjective (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ}
    (hs : HodgeStructure hℂ n) (p : ℤ) :
    Function.Surjective (intermediateJacobianMk hℂ hs p) := by
  rw [intermediateJacobianMk_def]; exact QuotientAddGroup.mk'_surjective _

/-- A vector `z : Vℂ` maps to `0` in $J^p(H)$ iff `z ∈ intermediateJacobianSubgroup hℂ hs p`. -/
@[simp, grind =] theorem intermediateJacobianMk_eq_zero_iff (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ}
    (hs : HodgeStructure hℂ n) (p : ℤ) (z : Vℂ) :
    intermediateJacobianMk hℂ hs p z = 0 ↔ z ∈ intermediateJacobianSubgroup hℂ hs p := by
  rw [intermediateJacobianMk_def, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]

/-- Two vectors agree in $J^p(H)$ iff `z₁ - z₂ ∈ intermediateJacobianSubgroup hℂ hs p`. -/
@[simp, grind =] theorem intermediateJacobianMk_eq_iff (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ}
    (hs : HodgeStructure hℂ n) (p : ℤ) (z₁ z₂ : Vℂ) :
    intermediateJacobianMk hℂ hs p z₁ = intermediateJacobianMk hℂ hs p z₂ ↔
      z₁ - z₂ ∈ intermediateJacobianSubgroup hℂ hs p := by
  rw [intermediateJacobianMk_def, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_iff_sub_mem]

/-- Every lattice element `ιℂ v` vanishes in the Griffiths intermediate Jacobian $J^p(H)$. -/
@[simp] theorem intermediateJacobianMk_apply_ι (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ}
    (hs : HodgeStructure hℂ n) (p : ℤ) (v : V) :
    intermediateJacobianMk hℂ hs p (ιℂ v) = 0 :=
  (intermediateJacobianMk_eq_zero_iff hℂ hs p _).mpr
    (apply_mem_intermediateJacobianSubgroup hℂ hs p v)
end IntermediateJacobianDef

section IntermediateJacobianFunctoriality
variable {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type u₃} {W₁ : Type v₁} {W₂ : Type v₂} {W₃ : Type v₃}
  [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃]
  [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂] [AddCommGroup W₃] [Module ℂ W₃]
  {ι₁ : V₁ →ₗ[ℤ] W₁} {ι₂ : V₂ →ₗ[ℤ] W₂} {ι₃ : V₃ →ₗ[ℤ] W₃}
  {h₁ : IsBaseChange ℂ ι₁} {h₂ : IsBaseChange ℂ ι₂} {h₃ : IsBaseChange ℂ ι₃} {n₁ n₂ n₃ : ℤ}

/-- An integral bidegree-`(r, r)` morphism maps `intermediateJacobianSubgroup` into step `p + r`. -/
theorem map_intermediateJacobianSubgroup_le {r : ℤ} {hs₁ : HodgeStructure h₁ n₁}
    {hs₂ : HodgeStructure h₂ n₂} {g : V₁ →ₗ[ℤ] V₂}
    (hg : HodgeStructureOn.IsTypedMorphism r hs₁ hs₂ (integralMapToComplex h₁ ι₂ g)) (p : ℤ) :
    intermediateJacobianSubgroup h₁ hs₁ p ≤
      (intermediateJacobianSubgroup h₂ hs₂ (p + r)).comap
        (integralMapToComplex h₁ ι₂ g).toAddMonoidHom := by
  rw [intermediateJacobianSubgroup_def, intermediateJacobianSubgroup_def]
  refine sup_le (fun _ hw ↦ AddSubgroup.mem_sup_left (hg.map_mem_F hw)) ?_
  rintro _ ⟨v, rfl⟩
  exact AddSubgroup.mem_sup_right ⟨g v, (integralMapToComplex_apply_ι h₁ ι₂ g v).symm⟩

/-- Group homomorphism $J^p(H_1) \to J^{p + r}(H_2)$ induced by `g : V₁ →ₗ[ℤ] V₂` of bidegree
`(r, r)`. -/
noncomputable def intermediateJacobianMap {r : ℤ} {hs₁ : HodgeStructure h₁ n₁}
    {hs₂ : HodgeStructure h₂ n₂} (g : V₁ →ₗ[ℤ] V₂)
    (hg : HodgeStructureOn.IsTypedMorphism r hs₁ hs₂ (integralMapToComplex h₁ ι₂ g)) (p : ℤ) :
    IntermediateJacobian h₁ hs₁ p →+ IntermediateJacobian h₂ hs₂ (p + r) :=
  QuotientAddGroup.map _ _ (integralMapToComplex h₁ ι₂ g).toAddMonoidHom
    (map_intermediateJacobianSubgroup_le hg p)

/-- Unfolding identity for `intermediateJacobianMap`. -/
theorem intermediateJacobianMap_def {r : ℤ} {hs₁ : HodgeStructure h₁ n₁}
    {hs₂ : HodgeStructure h₂ n₂} (g : V₁ →ₗ[ℤ] V₂)
    (hg : HodgeStructureOn.IsTypedMorphism r hs₁ hs₂ (integralMapToComplex h₁ ι₂ g)) (p : ℤ) :
    intermediateJacobianMap g hg p =
      QuotientAddGroup.map _ _ (integralMapToComplex h₁ ι₂ g).toAddMonoidHom
        (map_intermediateJacobianSubgroup_le hg p) := by rw [intermediateJacobianMap]

/-- Evaluation of `intermediateJacobianMap` on a quotient class `intermediateJacobianMk`. -/
@[simp, grind =] theorem intermediateJacobianMap_mk {r : ℤ} {hs₁ : HodgeStructure h₁ n₁}
    {hs₂ : HodgeStructure h₂ n₂} (g : V₁ →ₗ[ℤ] V₂)
    (hg : HodgeStructureOn.IsTypedMorphism r hs₁ hs₂ (integralMapToComplex h₁ ι₂ g))
    (p : ℤ) (z : W₁) :
    intermediateJacobianMap g hg p (intermediateJacobianMk h₁ hs₁ p z) =
      intermediateJacobianMk h₂ hs₂ (p + r) (integralMapToComplex h₁ ι₂ g z) := by
  rw [intermediateJacobianMap_def, intermediateJacobianMk_def, intermediateJacobianMk_def,
    QuotientAddGroup.map_mk', LinearMap.toAddMonoidHom_coe, QuotientAddGroup.mk'_apply]

namespace HodgeStructure.TypedHom
/-- Group homomorphism $J^p(f) : J^p(H_1) \to J^{p + r}(H_2)$ for `f : TypedHom r hs₁ hs₂`. -/
noncomputable def intermediateJacobianMap {r : ℤ} {hs₁ : HodgeStructure h₁ n₁}
    {hs₂ : HodgeStructure h₂ n₂} (f : TypedHom r hs₁ hs₂) (p : ℤ) :
    IntermediateJacobian h₁ hs₁ p →+ IntermediateJacobian h₂ hs₂ (p + r) :=
  TauCeti.Hodge.intermediateJacobianMap f.toIntLinearMap f.isTypedMorphism p

/-- Unfolding identity for `HodgeStructure.TypedHom.intermediateJacobianMap`. -/
theorem intermediateJacobianMap_def {r : ℤ} {hs₁ : HodgeStructure h₁ n₁}
    {hs₂ : HodgeStructure h₂ n₂} (f : TypedHom r hs₁ hs₂) (p : ℤ) :
    f.intermediateJacobianMap p =
      TauCeti.Hodge.intermediateJacobianMap f.toIntLinearMap f.isTypedMorphism p := by
  rw [intermediateJacobianMap]

/-- Evaluation of `HodgeStructure.TypedHom.intermediateJacobianMap` on a quotient class. -/
@[simp, grind =] theorem intermediateJacobianMap_mk {r : ℤ} {hs₁ : HodgeStructure h₁ n₁}
    {hs₂ : HodgeStructure h₂ n₂} (f : TypedHom r hs₁ hs₂) (p : ℤ) (z : W₁) :
    f.intermediateJacobianMap p (intermediateJacobianMk h₁ hs₁ p z) =
      intermediateJacobianMk h₂ hs₂ (p + r) (f z) := by
  change TauCeti.Hodge.intermediateJacobianMap f.toIntLinearMap f.isTypedMorphism p
      (intermediateJacobianMk h₁ hs₁ p z) = intermediateJacobianMk h₂ hs₂ (p + r) (f.toLinearMap z)
  rw [TauCeti.Hodge.intermediateJacobianMap_mk, TypedHom.toLinearMap_def]

/-- Identity functoriality $J^p(\mathrm{id}) = \mathrm{id}_{J^p(H)}$ up to `p + 0 = p`. -/
theorem intermediateJacobianMap_id (hs : HodgeStructure h₁ n₁) (p : ℤ) :
    (QuotientAddGroup.map (intermediateJacobianSubgroup h₁ hs (p + 0))
        (intermediateJacobianSubgroup h₁ hs p) (AddMonoidHom.id W₁)
        (fun _ hz ↦ by
          simpa only [add_zero, AddSubgroup.mem_comap, AddMonoidHom.id_apply] using hz)).comp
      ((TypedHom.id hs).intermediateJacobianMap p) = AddMonoidHom.id _ := by
  refine AddMonoidHom.ext fun x ↦ ?_; obtain ⟨z, rfl⟩ := intermediateJacobianMk_surjective h₁ hs p x
  rw [AddMonoidHom.comp_apply, intermediateJacobianMap_mk, TypedHom.id_apply,
    intermediateJacobianMk_def, intermediateJacobianMk_def, QuotientAddGroup.map_mk',
    AddMonoidHom.id_apply, AddMonoidHom.id_apply, QuotientAddGroup.mk'_apply]

/-- Composition functoriality $J^p(g \circ f) = J^{p + r_1}(g) \circ J^p(f)$ up to `add_assoc`. -/
theorem intermediateJacobianMap_comp {r₁ r₂ : ℤ} {hs₁ : HodgeStructure h₁ n₁}
    {hs₂ : HodgeStructure h₂ n₂} {hs₃ : HodgeStructure h₃ n₃}
    (g : TypedHom r₂ hs₂ hs₃) (f : TypedHom r₁ hs₁ hs₂) (p : ℤ) :
    (QuotientAddGroup.map (intermediateJacobianSubgroup h₃ hs₃ (p + r₁ + r₂))
        (intermediateJacobianSubgroup h₃ hs₃ (p + (r₁ + r₂))) (AddMonoidHom.id W₃)
        (fun _ hz ↦ by
          simpa only [add_assoc, AddSubgroup.mem_comap, AddMonoidHom.id_apply] using hz)).comp
      ((g.intermediateJacobianMap (p + r₁)).comp (f.intermediateJacobianMap p)) =
      (g.comp f).intermediateJacobianMap p := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨z, rfl⟩ := intermediateJacobianMk_surjective h₁ hs₁ p x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, intermediateJacobianMap_mk,
    intermediateJacobianMap_mk, intermediateJacobianMap_mk, TypedHom.comp_apply,
    intermediateJacobianMk_def, intermediateJacobianMk_def, QuotientAddGroup.map_mk',
    AddMonoidHom.id_apply, QuotientAddGroup.mk'_apply]
end HodgeStructure.TypedHom
end IntermediateJacobianFunctoriality

/-! ### 2. Odd-weight real torus decomposition and lattice disjointness -/
namespace HodgeStructureOn
section OddWeightTorus
variable {W : Type u} [AddCommGroup W] [Module ℂ W] {ω : Conjugation W} {n p : ℤ}

/-- In odd weight `n = 2 * p - 1`, `hs.F p` and `hs.conjF p` are complementary subspaces of `W`. -/
theorem isCompl_F_conjF_of_odd_weight (hs : HodgeStructureOn W ω n) (hn : n = 2 * p - 1) :
    IsCompl (hs.F p) (hs.conjF p) := by
  simpa only [show n + 1 - p = p by omega] using hs.isCompl_F_conjF p

/-- In odd weight `n = 2 * p - 1`, `F^p` meets the real fixed subspace `W^{ω = 1}` trivially. -/
theorem F_restrictScalars_inf_realPoints_eq_bot (hs : HodgeStructureOn W ω n)
    (hn : n = 2 * p - 1) :
    (hs.F p).restrictScalars ℝ ⊓ realPoints ω.toEquiv.toLinearMap = ⊥ := by
  refine eq_bot_iff.mpr fun x ⟨hxF, hxR⟩ ↦ ?_
  have hxEq : ω.toEquiv x = x := by simpa only [LinearEquiv.coe_coe] using mem_realPoints.mp hxR
  exact Disjoint.le_bot (hs.isCompl_F_conjF_of_odd_weight hn).disjoint
    ⟨hxF, (hs.mem_conjF_iff p x).mpr (hxEq.symm ▸ hxF)⟩

private def conjRealLinearMap (ω : Conjugation W) : W →ₗ[ℝ] W where
  toFun := ω.toEquiv
  map_add' := ω.toEquiv.map_add
  map_smul' r x := by
    rw [RingHom.id_apply, ← Complex.coe_smul, ω.toEquiv.map_smulₛₗ, Complex.conj_ofReal,
      Complex.coe_smul]

/-- For every `z : W`, `z + ω.toEquiv z` lies in the real fixed subspace `W^{ω = 1}`. -/
theorem add_conj_mem_realPoints (ω : Conjugation W) (z : W) :
    z + ω.toEquiv z ∈ realPoints ω.toEquiv.toLinearMap := by
  rw [mem_realPoints, LinearEquiv.coe_coe, map_add, ω.apply_apply, add_comm]

/-- Canonical `ℝ`-linear isomorphism $\Psi_{H, p} : W^{\omega = 1} \xrightarrow{\sim} W / F^p$ in
odd weight `n = 2 * p - 1`. -/
noncomputable def oddWeightRealTorusEquiv (hs : HodgeStructureOn W ω n) (hn : n = 2 * p - 1) :
    realPoints ω.toEquiv.toLinearMap ≃ₗ[ℝ] (W ⧸ (hs.F p).restrictScalars ℝ) where
  toLinearMap := ((hs.F p).restrictScalars ℝ).mkQ ∘ₗ (realPoints ω.toEquiv.toLinearMap).subtype
  invFun := ((hs.F p).restrictScalars ℝ).liftQ
    (LinearMap.codRestrict (realPoints ω.toEquiv.toLinearMap)
      ((LinearMap.id + conjRealLinearMap ω) ∘ₗ
        ((hs.conjF p).projection (hs.F p)
          (hs.isCompl_F_conjF_of_odd_weight hn).symm).restrictScalars ℝ)
      fun _ ↦ add_conj_mem_realPoints ω _)
    fun _ hz ↦ Subtype.ext (by
      simp [conjRealLinearMap, Submodule.projection_apply_of_mem_right
        (hs.isCompl_F_conjF_of_odd_weight hn).symm hz])
  left_inv x := Subtype.ext (by
    have hxR : ω.toEquiv x.1 = x.1 := by
      simpa only [LinearEquiv.coe_coe] using mem_realPoints.mp x.2
    let y := (hs.conjF p).projection (hs.F p) (hs.isCompl_F_conjF_of_odd_weight hn).symm x.1
    let u := x.1 - y
    have hu : u ∈ hs.F p := Submodule.sub_projection_mem _ x.1
    have hy : y ∈ hs.conjF p := Submodule.projection_apply_mem _ x.1
    have hdiff : ω.toEquiv y - u = y - ω.toEquiv u := sub_eq_sub_iff_add_eq_add.mpr (by
      have h1 : ω.toEquiv u + ω.toEquiv y = u + y := by rw [← map_add, sub_add_cancel, hxR]
      rw [add_comm (ω.toEquiv y), h1, add_comm])
    have h0 : ω.toEquiv y - u = 0 :=
      Disjoint.le_bot (hs.isCompl_F_conjF_of_odd_weight hn).disjoint
        ⟨Submodule.sub_mem _ ((hs.mem_conjF_iff p y).mp hy) hu,
          hdiff ▸ Submodule.sub_mem _ hy
            ((hs.mem_conjF_iff p _).mpr (by simpa only [ω.apply_apply] using hu))⟩
    change y + ω.toEquiv y = x.1; rw [sub_eq_zero.mp h0, add_sub_cancel])
  right_inv q := Submodule.Quotient.induction_on _ q fun z ↦ by
    let y := (hs.conjF p).projection (hs.F p) (hs.isCompl_F_conjF_of_odd_weight hn).symm z
    change Submodule.Quotient.mk (p := (hs.F p).restrictScalars ℝ) (y + ω.toEquiv y) =
      Submodule.Quotient.mk z
    rw [Submodule.Quotient.eq]; change (y + ω.toEquiv y) - z ∈ hs.F p
    rw [show (y + ω.toEquiv y) - z = ω.toEquiv y - (z - y) by abel]
    exact Submodule.sub_mem _ ((hs.mem_conjF_iff p y).mp (Submodule.projection_apply_mem _ z))
      (Submodule.sub_projection_mem _ z)

/-- Unfolding identity for `(hs.oddWeightRealTorusEquiv hn).toLinearMap`. -/
theorem oddWeightRealTorusEquiv_def (hs : HodgeStructureOn W ω n) (hn : n = 2 * p - 1) :
    (hs.oddWeightRealTorusEquiv hn).toLinearMap =
      ((hs.F p).restrictScalars ℝ).mkQ ∘ₗ (realPoints ω.toEquiv.toLinearMap).subtype := by
  rw [oddWeightRealTorusEquiv]

/-- Evaluation of `hs.oddWeightRealTorusEquiv hn` on a real point `x`. -/
@[simp, grind =] theorem oddWeightRealTorusEquiv_apply (hs : HodgeStructureOn W ω n)
    (hn : n = 2 * p - 1) (x : realPoints ω.toEquiv.toLinearMap) :
    hs.oddWeightRealTorusEquiv hn x = Submodule.Quotient.mk x.1 := by
  change (hs.oddWeightRealTorusEquiv hn).toLinearMap x = _; rw [oddWeightRealTorusEquiv_def]; rfl

/-- Inverse formula for `oddWeightRealTorusEquiv` on `u + ω.toEquiv w` (`u, w ∈ hs.F p`). -/
theorem oddWeightRealTorusEquiv_symm_mk_add_conj (hs : HodgeStructureOn W ω n)
    (hn : n = 2 * p - 1) {u w : W} (hu : u ∈ hs.F p) (hw : w ∈ hs.F p) :
    (hs.oddWeightRealTorusEquiv hn).symm
        (Submodule.Quotient.mk (p := (hs.F p).restrictScalars ℝ) (u + ω.toEquiv w)) =
      ⟨w + ω.toEquiv w, add_conj_mem_realPoints ω w⟩ := by
  apply (hs.oddWeightRealTorusEquiv hn).injective
  rw [LinearEquiv.apply_symm_apply, oddWeightRealTorusEquiv_apply, Submodule.Quotient.eq]
  change (u + ω.toEquiv w) - (w + ω.toEquiv w) ∈ hs.F p
  rw [show (u + ω.toEquiv w) - (w + ω.toEquiv w) = u - w by abel]; exact Submodule.sub_mem _ hu hw
end OddWeightTorus
end HodgeStructureOn

section IntegralOddWeightTorus
variable {V : Type u} {Vℂ : Type v} [AddCommGroup V] [AddCommGroup Vℂ] [Module ℂ Vℂ]
  {ιℂ : V →ₗ[ℤ] Vℂ}

/-- The real fixed subspace of the bundled conjugation `latticeConjugation hℂ` coincides with
`realPoints (latticeConj hℂ)`. -/
theorem realPoints_latticeConjugation_eq (hℂ : IsBaseChange ℂ ιℂ) :
    realPoints (latticeConjugation hℂ).toEquiv.toLinearMap = realPoints (latticeConj hℂ) := by
  rw [latticeConjugation_toLinearMap]

/-- In odd weight `n = 2 * p - 1`, `F^p V_ℂ` meets `ιℂ(V)` trivially. -/
theorem F_toAddSubgroup_inf_range_eq_bot (hℂ : IsBaseChange ℂ ιℂ) {n p : ℤ}
    (hs : HodgeStructure hℂ n) (hn : n = 2 * p - 1) :
    (hs.F p).toAddSubgroup ⊓ ιℂ.toAddMonoidHom.range = ⊥ := by
  refine eq_bot_iff.mpr fun z ⟨hzF, v, hv⟩ ↦ ?_; subst hv
  have hzR : ιℂ v ∈ realPoints (latticeConjugation hℂ).toEquiv.toLinearMap := by
    rw [mem_realPoints, LinearEquiv.coe_coe, latticeConjugation_toEquiv_ι]
  have hm : ιℂ v ∈ (hs.F p).restrictScalars ℝ ⊓
      realPoints (latticeConjugation hℂ).toEquiv.toLinearMap := ⟨hzF, hzR⟩
  rwa [hs.F_restrictScalars_inf_realPoints_eq_bot hn, Submodule.mem_bot] at hm

/-- The integral lattice map into `realPoints (latticeConj hℂ)`. -/
noncomputable def latticeToRealPoints (hℂ : IsBaseChange ℂ ιℂ) :
    V →+ realPoints (latticeConj hℂ) where
  toFun v := ⟨ιℂ v, mem_realPoints.mpr (latticeConj_ι hℂ v)⟩
  map_zero' := Subtype.ext (map_zero ιℂ)
  map_add' x y := Subtype.ext (map_add ιℂ x y)

/-- Underlying vector in `Vℂ` of `latticeToRealPoints hℂ v`. -/
@[simp, grind =] theorem coe_latticeToRealPoints_apply (hℂ : IsBaseChange ℂ ιℂ) (v : V) :
    (latticeToRealPoints hℂ v : Vℂ) = ιℂ v := by rw [latticeToRealPoints]; rfl

private noncomputable def oddWeightLatticeRealTorusEquiv (hℂ : IsBaseChange ℂ ιℂ) {n p : ℤ}
    (hs : HodgeStructure hℂ n) (hn : n = 2 * p - 1) :
    realPoints (latticeConj hℂ) ≃ₗ[ℝ] (Vℂ ⧸ (hs.F p).restrictScalars ℝ) :=
  (LinearEquiv.ofEq _ _ (realPoints_latticeConjugation_eq hℂ).symm).trans
    (hs.oddWeightRealTorusEquiv hn)

@[simp] private theorem oddWeightLatticeRealTorusEquiv_apply (hℂ : IsBaseChange ℂ ιℂ) {n p : ℤ}
    (hs : HodgeStructure hℂ n) (hn : n = 2 * p - 1) (x : realPoints (latticeConj hℂ)) :
    oddWeightLatticeRealTorusEquiv hℂ hs hn x = Submodule.Quotient.mk x.1 := by
  simp [oddWeightLatticeRealTorusEquiv]

private noncomputable def oddWeightRealPointsProj (hℂ : IsBaseChange ℂ ιℂ) {n p : ℤ}
    (hs : HodgeStructure hℂ n) (hn : n = 2 * p - 1) : Vℂ →+ realPoints (latticeConj hℂ) :=
  ((oddWeightLatticeRealTorusEquiv hℂ hs hn).symm.toLinearMap ∘ₗ
    ((hs.F p).restrictScalars ℝ).mkQ).toAddMonoidHom

private theorem oddWeightRealPointsProj_real (hℂ : IsBaseChange ℂ ιℂ) {n p : ℤ}
    (hs : HodgeStructure hℂ n) (hn : n = 2 * p - 1) (x : realPoints (latticeConj hℂ)) :
    oddWeightRealPointsProj hℂ hs hn x.1 = x := by
  change (oddWeightLatticeRealTorusEquiv hℂ hs hn).symm (Submodule.Quotient.mk x.1) = x
  rw [← oddWeightLatticeRealTorusEquiv_apply hℂ hs hn x, LinearEquiv.symm_apply_apply]

private theorem ker_oddWeightRealPointsQuotMap (hℂ : IsBaseChange ℂ ιℂ) {n p : ℤ}
    (hs : HodgeStructure hℂ n) (hn : n = 2 * p - 1) :
    intermediateJacobianSubgroup hℂ hs p =
      ((QuotientAddGroup.mk' (latticeToRealPoints hℂ).range).comp
        (oddWeightRealPointsProj hℂ hs hn)).ker := by
  refine le_antisymm ?_ fun z hz ↦ ?_
  · rw [intermediateJacobianSubgroup_def]; refine sup_le (fun w hw ↦ ?_) ?_
    · rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply]
      have hw0 : oddWeightRealPointsProj hℂ hs hn w = 0 := by
        change (oddWeightLatticeRealTorusEquiv hℂ hs hn).symm (Submodule.Quotient.mk w) = 0
        rw [(Submodule.Quotient.mk_eq_zero ((hs.F p).restrictScalars ℝ)).mpr hw, map_zero]
      rw [hw0, map_zero]
    · rintro _ ⟨v, rfl⟩; rw [AddMonoidHom.mem_ker]
      change QuotientAddGroup.mk' (latticeToRealPoints hℂ).range
        (oddWeightRealPointsProj hℂ hs hn (ιℂ v)) = 0
      rw [← coe_latticeToRealPoints_apply hℂ v,
        oddWeightRealPointsProj_real hℂ hs hn (latticeToRealPoints hℂ v),
        QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact ⟨v, rfl⟩
  · rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff] at hz
    obtain ⟨v, hv⟩ := hz
    have hmk : oddWeightLatticeRealTorusEquiv hℂ hs hn (oddWeightRealPointsProj hℂ hs hn z) =
        Submodule.Quotient.mk (p := (hs.F p).restrictScalars ℝ) z :=
      (oddWeightLatticeRealTorusEquiv hℂ hs hn).apply_symm_apply (Submodule.Quotient.mk z)
    rw [oddWeightLatticeRealTorusEquiv_apply, Submodule.Quotient.eq] at hmk
    have hv_coe : (oddWeightRealPointsProj hℂ hs hn z).1 = ιℂ v := by
      simpa only [coe_latticeToRealPoints_apply] using congrArg Subtype.val hv.symm
    exact (mem_intermediateJacobianSubgroup_iff hℂ hs p z).mpr
      ⟨z - ιℂ v, hv_coe ▸ by simpa only [neg_sub] using (hs.F p).neg_mem hmk, v,
        sub_add_cancel z (ιℂ v)⟩

/-- Canonical additive isomorphism
$J^p(H) \xrightarrow{\sim} V_{\mathbb{C}}^{\mathrm{conj} = 1} / \iota_{\mathbb{C}}(V)$ in odd
weight `n = 2 * p - 1`. -/
noncomputable def intermediateJacobianRealPointsEquiv (hℂ : IsBaseChange ℂ ιℂ) {n p : ℤ}
    (hs : HodgeStructure hℂ n) (hn : n = 2 * p - 1) :
    IntermediateJacobian hℂ hs p ≃+
      (realPoints (latticeConj hℂ) ⧸ (latticeToRealPoints hℂ).range) :=
  QuotientAddGroup.liftEquiv (intermediateJacobianSubgroup hℂ hs p)
    (fun q ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (latticeToRealPoints hℂ).range q
      exact ⟨x.1, by rw [AddMonoidHom.comp_apply, oddWeightRealPointsProj_real hℂ hs hn x]⟩)
    (ker_oddWeightRealPointsQuotMap hℂ hs hn)

/-- Evaluation of `intermediateJacobianRealPointsEquiv` on the class of a real point `x`. -/
@[simp] theorem intermediateJacobianRealPointsEquiv_mk (hℂ : IsBaseChange ℂ ιℂ) {n p : ℤ}
    (hs : HodgeStructure hℂ n) (hn : n = 2 * p - 1) (x : realPoints (latticeConj hℂ)) :
    intermediateJacobianRealPointsEquiv hℂ hs hn (intermediateJacobianMk hℂ hs p x.1) =
      QuotientAddGroup.mk' (latticeToRealPoints hℂ).range x := by
  change QuotientAddGroup.lift (intermediateJacobianSubgroup hℂ hs p)
      ((QuotientAddGroup.mk' (latticeToRealPoints hℂ).range).comp
        (oddWeightRealPointsProj hℂ hs hn)) (ker_oddWeightRealPointsQuotMap hℂ hs hn).le
      (intermediateJacobianMk hℂ hs p x.1) = _
  rw [intermediateJacobianMk_def, QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk,
    AddMonoidHom.comp_apply, oddWeightRealPointsProj_real]

/-- Evaluation of `(intermediateJacobianRealPointsEquiv hℂ hs hn).symm` on a quotient class. -/
@[simp] theorem intermediateJacobianRealPointsEquiv_symm_mk (hℂ : IsBaseChange ℂ ιℂ) {n p : ℤ}
    (hs : HodgeStructure hℂ n) (hn : n = 2 * p - 1) (x : realPoints (latticeConj hℂ)) :
    (intermediateJacobianRealPointsEquiv hℂ hs hn).symm
        (x : realPoints (latticeConj hℂ) ⧸ (latticeToRealPoints hℂ).range) =
      intermediateJacobianMk hℂ hs p x.1 :=
  (intermediateJacobianRealPointsEquiv hℂ hs hn).symm_apply_eq.mpr
    (intermediateJacobianRealPointsEquiv_mk hℂ hs hn x).symm

/-- Canonical `ℝ`-linear isomorphism `Realification V ≃ₗ[ℝ] realPoints (latticeConj hℂ)`. -/
noncomputable def realificationLinearEquivRealPoints (hℂ : IsBaseChange ℂ ιℂ) :
    Realification V ≃ₗ[ℝ] realPoints (latticeConj hℂ) where
  toFun x := ⟨realificationComplexEquiv hℂ (1 ⊗ₜ[ℝ] x),
    mem_realPoints.mpr (latticeConj_realificationComplexEquiv_one_tmul hℂ x)⟩
  invFun y := realPart (Realification V) ((realificationComplexEquiv hℂ).symm y.1)
  map_add' x y := Subtype.ext (by simp [TensorProduct.tmul_add])
  map_smul' r x := Subtype.ext (by
    change realificationComplexEquiv hℂ (1 ⊗ₜ[ℝ] (r • x)) =
      (r : ℂ) • realificationComplexEquiv hℂ (1 ⊗ₜ[ℝ] x)
    have hsmul : (1 : ℂ) ⊗ₜ[ℝ] (r • x) = (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] x) := by
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        Complex.real_smul, mul_one]
    rw [hsmul, map_smul])
  left_inv x := by simp
  right_inv y := Subtype.ext (by
    obtain ⟨x, hx⟩ := exists_eq_realificationComplexEquiv_one_tmul hℂ y.2
    change realificationComplexEquiv hℂ
      (1 ⊗ₜ[ℝ] realPart (Realification V) ((realificationComplexEquiv hℂ).symm y.1)) = y.1
    rw [hx, LinearEquiv.symm_apply_apply, realPart_one_tmul])

/-- Underlying vector in `Vℂ` of `realificationLinearEquivRealPoints hℂ x`. -/
@[simp, grind =] theorem coe_realificationLinearEquivRealPoints_apply (hℂ : IsBaseChange ℂ ιℂ)
    (x : Realification V) :
    (realificationLinearEquivRealPoints hℂ x : Vℂ) =
      realificationComplexEquiv hℂ (1 ⊗ₜ[ℝ] x) := by rw [realificationLinearEquivRealPoints]; rfl

private theorem realificationLinearEquivRealPoints_realificationMap (hℂ : IsBaseChange ℂ ιℂ)
    (v : V) :
    realificationLinearEquivRealPoints hℂ (realificationMap v) = latticeToRealPoints hℂ v :=
  Subtype.ext (by rw [coe_realificationLinearEquivRealPoints_apply, coe_latticeToRealPoints_apply,
    realificationComplexEquiv_one_tmul_realificationMap])

private noncomputable def realPointsQuotEquivRealifQuot (hℂ : IsBaseChange ℂ ιℂ) :
    (realPoints (latticeConj hℂ) ⧸ (latticeToRealPoints hℂ).range) ≃+
      (Realification V ⧸ realificationMap.toAddMonoidHom.range) :=
  let f := (realificationLinearEquivRealPoints hℂ).symm.toLinearMap.toAddMonoidHom
  let g := (realificationLinearEquivRealPoints hℂ).toLinearMap.toAddMonoidHom
  have hf : (latticeToRealPoints hℂ).range ≤ realificationMap.toAddMonoidHom.range.comap f := by
    rintro _ ⟨v, rfl⟩
    exact ⟨v, ((realificationLinearEquivRealPoints hℂ).symm_apply_eq.mpr
      (realificationLinearEquivRealPoints_realificationMap hℂ v).symm).symm⟩
  have hg : realificationMap.toAddMonoidHom.range ≤ (latticeToRealPoints hℂ).range.comap g := by
    rintro _ ⟨v, rfl⟩; exact ⟨v, (realificationLinearEquivRealPoints_realificationMap hℂ v).symm⟩
  { toFun := QuotientAddGroup.map _ _ f hf
    invFun := QuotientAddGroup.map _ _ g hg
    left_inv := fun q ↦ QuotientAddGroup.induction_on q fun y ↦
      congrArg (QuotientAddGroup.mk' _) ((realificationLinearEquivRealPoints hℂ).apply_symm_apply y)
    right_inv := fun q ↦ QuotientAddGroup.induction_on q fun x ↦
      congrArg (QuotientAddGroup.mk' _) ((realificationLinearEquivRealPoints hℂ).symm_apply_apply x)
    map_add' := map_add _ }

/-- Canonical additive isomorphism identifying $J^p(H)$ with
$(\mathbb{R} \otimes_{\mathbb{Z}} V) / \mathrm{im}(1 \otimes \mathrm{id}_V)$ in weight
`2 * p - 1`. -/
noncomputable def intermediateJacobianRealificationEquiv (hℂ : IsBaseChange ℂ ιℂ) {n p : ℤ}
    (hs : HodgeStructure hℂ n) (hn : n = 2 * p - 1) :
    IntermediateJacobian hℂ hs p ≃+
      (Realification V ⧸ realificationMap.toAddMonoidHom.range) :=
  (intermediateJacobianRealPointsEquiv hℂ hs hn).trans (realPointsQuotEquivRealifQuot hℂ)

/-- Evaluation of `intermediateJacobianRealificationEquiv` on a realification vector `x`. -/
@[simp] theorem intermediateJacobianRealificationEquiv_mk (hℂ : IsBaseChange ℂ ιℂ) {n p : ℤ}
    (hs : HodgeStructure hℂ n) (hn : n = 2 * p - 1) (x : Realification V) :
    intermediateJacobianRealificationEquiv hℂ hs hn
        (intermediateJacobianMk hℂ hs p (realificationComplexEquiv hℂ (1 ⊗ₜ[ℝ] x))) =
      QuotientAddGroup.mk' (realificationMap (V := V)).toAddMonoidHom.range x := by
  rw [intermediateJacobianRealificationEquiv, AddEquiv.trans_apply,
    ← coe_realificationLinearEquivRealPoints_apply hℂ x, intermediateJacobianRealPointsEquiv_mk]
  change QuotientAddGroup.mk' (realificationMap (V := V)).toAddMonoidHom.range
      ((realificationLinearEquivRealPoints hℂ).symm (realificationLinearEquivRealPoints hℂ x)) = _
  rw [(realificationLinearEquivRealPoints hℂ).symm_apply_apply]

/-- Evaluation of `(intermediateJacobianRealificationEquiv hℂ hs hn).symm` on a quotient class. -/
@[simp] theorem intermediateJacobianRealificationEquiv_symm_mk (hℂ : IsBaseChange ℂ ιℂ) {n p : ℤ}
    (hs : HodgeStructure hℂ n) (hn : n = 2 * p - 1) (x : Realification V) :
    (intermediateJacobianRealificationEquiv hℂ hs hn).symm
        (x : Realification V ⧸ (realificationMap (V := V)).toAddMonoidHom.range) =
      intermediateJacobianMk hℂ hs p (realificationComplexEquiv hℂ (1 ⊗ₜ[ℝ] x)) :=
  (intermediateJacobianRealificationEquiv hℂ hs hn).symm_apply_eq.mpr
    (intermediateJacobianRealificationEquiv_mk hℂ hs hn x).symm

/-- When `V` is flat over `ℤ`, the complexification map `ιℂ : V →ₗ[ℤ] Vℂ` is injective. -/
theorem injective_of_flat [Module.Flat ℤ V] (hℂ : IsBaseChange ℂ ιℂ) :
    Function.Injective ιℂ :=
  hℂ.injective_of_tensorProduct_mk_injective (Module.Flat.tensorProduct_mk_injective ℤ V ℂ)

/-- When `V` is flat over `ℤ`, `ιℂ` embeds `V` isomorphically onto `ιℂ.toAddMonoidHom.range`. -/
noncomputable def latticeRangeAddEquiv [Module.Flat ℤ V] (hℂ : IsBaseChange ℂ ιℂ) :
    V ≃+ ιℂ.toAddMonoidHom.range :=
  AddEquiv.ofBijective ιℂ.toAddMonoidHom.rangeRestrict
    ⟨fun _ _ h ↦ injective_of_flat hℂ (congrArg Subtype.val h),
      fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩

/-- Underlying vector in `Vℂ` of `latticeRangeAddEquiv hℂ v`. -/
@[simp, grind =] theorem coe_latticeRangeAddEquiv_apply [Module.Flat ℤ V] (hℂ : IsBaseChange ℂ ιℂ)
    (v : V) : (latticeRangeAddEquiv hℂ v : Vℂ) = ιℂ v := by
  change (ιℂ.toAddMonoidHom.rangeRestrict v : Vℂ) = ιℂ v; rfl
end IntegralOddWeightTorus
end TauCeti.Hodge
