/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_2_2.ModulatedAction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Schwartz Spaces on Closed Subgroups of `ℝ≥0ˣ`

Logarithmic identification `ℝ≥0ˣ ≃ₜ ℝ`, the dichotomy for closed subgroups of `ℝ≥0ˣ` (either `⊤` or
discrete and countable), and the complete locally convex Schwartz spaces on `ℝ≥0ˣ`, on discrete
subgroups `Γ ≤ ℝ≥0ˣ`, and uniformly on arbitrary subgroups `Γ ≤ ℝ≥0ˣ`, with left actions.

## Main declarations

* `SchwartzBruhat.posRealLogEquiv`: homeomorphism `ℝ≥0ˣ ≃ₜ ℝ` given by `Real.log`, with
  `posRealLogEquiv_mul`, `posRealLogEquiv_inv`, `posRealLogEquiv_one`.
* `SchwartzBruhat.isClosed_subgroup_posReal_eq_top_or_discrete`,
  `SchwartzBruhat.countable_of_isClosed_ne_top`: closed subgroups of `ℝ≥0ˣ` are `⊤` or discrete
  and countable.
* `SchwartzBruhat.SchwartzPosReal`, `SchwartzBruhat.schwartzPosRealEquiv`,
  `SchwartzBruhat.schwartzPosRealUniformEquiv`, `SchwartzBruhat.schwartzPosRealSeminormFamily`,
  `SchwartzBruhat.schwartzPosReal_withSeminorms`, `SchwartzBruhat.schwartzPosRealLeftAction`:
  Schwartz space of `ℝ≥0ˣ`, Fréchet completeness, and strongly/uniformly continuous left action.
* `SchwartzBruhat.SchwartzDiscreteRange`, `SchwartzBruhat.SchwartzDiscreteRange.seminorm`,
  `SchwartzBruhat.schwartzDiscreteSeminormFamily`, `SchwartzBruhat.schwartzDiscrete_withSeminorms`,
  `SchwartzBruhat.schwartzDiscreteLeftAction`: rapidly decreasing functions on `Γ ≤ ℝ≥0ˣ`.
* `SchwartzBruhat.SchwartzModuleRange`, `SchwartzBruhat.schwartzModuleRangeSeminormFamily`,
  `SchwartzBruhat.schwartzModuleRange_withSeminorms`,
  `SchwartzBruhat.SchwartzModuleRange.equivPosReal`,
  `SchwartzBruhat.SchwartzModuleRange.equivSchwartzMap`,
  `SchwartzBruhat.SchwartzModuleRange.equivDiscrete`,
  `SchwartzBruhat.schwartzModuleRangeLeftAction`: unified Schwartz space on any `Γ ≤ ℝ≥0ˣ`.

## Source correspondence

* Schwartz spaces on the module range `|G|_G ≤ ℝ≥0ˣ` of a modulated locally compact abelian group.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal SchwartzMap Uniformity

namespace SchwartzBruhat

/-! ### Section 1: Logarithmic equivalence `ℝ≥0ˣ ≃ₜ ℝ` and closed subgroups of `ℝ≥0ˣ` -/

section PosRealLog

/-- The homeomorphism `ℝ≥0ˣ ≃ₜ ℝ` sending `t` to `Real.log (t : ℝ)`. -/
noncomputable def posRealLogEquiv : ℝ≥0ˣ ≃ₜ ℝ where
  toFun t := Real.log (t : ℝ)
  invFun x := Units.mk0 (⟨Real.exp x, (Real.exp_pos x).le⟩ : ℝ≥0)
    (Subtype.coe_ne_coe.mp (Real.exp_pos x).ne')
  left_inv t := Units.ext (NNReal.coe_injective
    (Real.exp_log (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero t)))))
  right_inv x := Real.log_exp x
  continuous_toFun := (NNReal.continuous_coe.comp Units.continuous_val).log fun t ↦
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero t))).ne'
  continuous_invFun := by
    refine Units.continuous_iff.mpr ⟨Real.continuous_exp.subtype_mk _, ?_⟩
    have hinv : (fun x : ℝ ↦ (((Units.mk0 (⟨Real.exp x, (Real.exp_pos x).le⟩ : ℝ≥0)
        (Subtype.coe_ne_coe.mp (Real.exp_pos x).ne'))⁻¹ : ℝ≥0ˣ) : ℝ≥0)) =
        fun x : ℝ ↦ (⟨Real.exp (-x), (Real.exp_pos (-x)).le⟩ : ℝ≥0) := by
      funext x; apply NNReal.coe_injective
      rw [Units.val_inv_eq_inv_val, NNReal.coe_inv]
      change (Real.exp x)⁻¹ = Real.exp (-x); exact (Real.exp_neg x).symm
    exact hinv ▸ (Real.continuous_exp.comp continuous_neg).subtype_mk _

/-- Application formula for `posRealLogEquiv`. -/
@[simp] theorem posRealLogEquiv_apply (t : ℝ≥0ˣ) : posRealLogEquiv t = Real.log (t : ℝ) := rfl

/-- Coercion formula for `posRealLogEquiv.symm`. -/
@[simp] theorem posRealLogEquiv_symm_apply (x : ℝ) :
    ((posRealLogEquiv.symm x : ℝ≥0ˣ) : ℝ) = Real.exp x := rfl

/-- `posRealLogEquiv` converts multiplication in `ℝ≥0ˣ` to addition in `ℝ`. -/
theorem posRealLogEquiv_mul (s t : ℝ≥0ˣ) :
    posRealLogEquiv (s * t) = posRealLogEquiv s + posRealLogEquiv t := by
  simp only [posRealLogEquiv_apply, Units.val_mul, NNReal.coe_mul]
  exact Real.log_mul (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero s))).ne'
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero t))).ne'

/-- `posRealLogEquiv` converts inversion in `ℝ≥0ˣ` to negation in `ℝ`. -/
theorem posRealLogEquiv_inv (s : ℝ≥0ˣ) : posRealLogEquiv s⁻¹ = -posRealLogEquiv s := by
  simp only [posRealLogEquiv_apply, Units.val_inv_eq_inv_val, NNReal.coe_inv]
  exact Real.log_inv _

/-- `posRealLogEquiv` sends `1` to `0`. -/
theorem posRealLogEquiv_one : posRealLogEquiv 1 = 0 := by
  simp only [posRealLogEquiv_apply, Units.val_one, NNReal.coe_one, Real.log_one]

private noncomputable def logAddSubgroup (Γ : Subgroup ℝ≥0ˣ) : AddSubgroup ℝ where
  carrier := posRealLogEquiv '' (Γ : Set ℝ≥0ˣ)
  add_mem' := by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨s * t, Γ.mul_mem hs ht, posRealLogEquiv_mul s t⟩
  zero_mem' := ⟨1, Γ.one_mem, posRealLogEquiv_one⟩
  neg_mem' := by
    rintro _ ⟨s, hs, rfl⟩; exact ⟨s⁻¹, Γ.inv_mem hs, posRealLogEquiv_inv s⟩

private noncomputable def subgroupLogHomeomorph (Γ : Subgroup ℝ≥0ˣ) : Γ ≃ₜ logAddSubgroup Γ where
  toFun γ := ⟨posRealLogEquiv γ.1, γ.1, γ.2, rfl⟩
  invFun x := ⟨posRealLogEquiv.symm x.1, by
    rcases x.2 with ⟨γ, hγ, heq⟩; rw [← heq, posRealLogEquiv.symm_apply_apply]; exact hγ⟩
  left_inv γ := Subtype.ext (posRealLogEquiv.symm_apply_apply γ.1)
  right_inv x := Subtype.ext (posRealLogEquiv.apply_symm_apply x.1)
  continuous_toFun := (posRealLogEquiv.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (posRealLogEquiv.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Every closed subgroup `Γ` of `ℝ≥0ˣ` is either `⊤` or carries the discrete topology. -/
theorem isClosed_subgroup_posReal_eq_top_or_discrete (Γ : Subgroup ℝ≥0ˣ)
    (hΓ : IsClosed (Γ : Set ℝ≥0ˣ)) : Γ = ⊤ ∨ DiscreteTopology Γ := by
  let H : AddSubgroup ℝ := logAddSubgroup Γ
  have hHclosed : IsClosed (H : Set ℝ) := posRealLogEquiv.isClosedMap _ hΓ
  rcases H.dense_or_isCyclic with hdense | hcyc
  · left
    have hHuniv : (H : Set ℝ) = Set.univ := by rw [← hHclosed.closure_eq, hdense.closure_eq]
    rw [eq_top_iff]; intro t _
    rcases (hHuniv ▸ Set.mem_univ (posRealLogEquiv t)) with ⟨s, hs, hst⟩
    rwa [← posRealLogEquiv.injective hst]
  · exact Or.inr ((subgroupLogHomeomorph Γ).discreteTopology_iff.mpr
      (AddSubgroup.isAddCyclic_iff_discreteTopology.mp hcyc))

/-- Every proper closed subgroup of `ℝ≥0ˣ` is countable (indeed cyclic). -/
theorem countable_of_isClosed_ne_top (Γ : Subgroup ℝ≥0ˣ)
    (hΓ : IsClosed (Γ : Set ℝ≥0ˣ)) (hne : Γ ≠ ⊤) : Countable Γ := by
  let H : AddSubgroup ℝ := logAddSubgroup Γ
  have hdisc := (isClosed_subgroup_posReal_eq_top_or_discrete Γ hΓ).resolve_left hne
  obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_discreteTopology.mpr
    ((subgroupLogHomeomorph Γ).discreteTopology_iff.mp hdisc)).exists_generator
  exact (subgroupLogHomeomorph Γ).toEquiv.countable_iff.mpr
    (Function.Surjective.countable (f := fun n : ℤ ↦ n • g) hg)

end PosRealLog

/-! ### Section 2: Schwartz space `SchwartzPosReal` of `ℝ≥0ˣ` -/

/-- The Schwartz space of `ℝ≥0ˣ`, representing `t ↦ toSchwartz (posRealLogEquiv t)`. -/
structure SchwartzPosReal where
  /-- The underlying Schwartz function on `(ℝ, +)` obtained via `posRealLogEquiv`. -/
  toSchwartz : 𝓢(ℝ, ℂ)

namespace SchwartzPosReal

/-- Coerce `f : SchwartzPosReal` to `t ↦ f.toSchwartz (posRealLogEquiv t)` on `ℝ≥0ˣ`. -/
noncomputable instance instFunLike : FunLike SchwartzPosReal ℝ≥0ˣ ℂ where
  coe f t := f.toSchwartz (posRealLogEquiv t)
  coe_injective f g h := by
    cases f; cases g; congr 1; ext x
    simpa only [Homeomorph.apply_symm_apply] using congr_fun h (posRealLogEquiv.symm x)

/-- Evaluation formula for `SchwartzPosReal`. -/
@[simp] theorem coe_apply (f : SchwartzPosReal) (t : ℝ≥0ˣ) :
    f t = f.toSchwartz (posRealLogEquiv t) := rfl

/-- Evaluation of the underlying Schwartz function on `ℝ`. -/
theorem toSchwartz_apply (f : SchwartzPosReal) (x : ℝ) :
    f.toSchwartz x = f (posRealLogEquiv.symm x) := by
  simp only [coe_apply, Homeomorph.apply_symm_apply]

/-- Extensionality for `SchwartzPosReal`. -/
@[ext] theorem ext {f g : SchwartzPosReal} (h : ∀ t : ℝ≥0ˣ, f t = g t) : f = g :=
  DFunLike.ext f g h

/-- Every element of `SchwartzPosReal` is continuous on `ℝ≥0ˣ`. -/
instance instContinuousMapClass : ContinuousMapClass SchwartzPosReal ℝ≥0ˣ ℂ where
  map_continuous f := f.toSchwartz.continuous.comp posRealLogEquiv.continuous

noncomputable instance instZero : Zero SchwartzPosReal := ⟨⟨0⟩⟩

noncomputable instance instAdd : Add SchwartzPosReal :=
  ⟨fun f g ↦ ⟨f.toSchwartz + g.toSchwartz⟩⟩

noncomputable instance instNeg : Neg SchwartzPosReal := ⟨fun f ↦ ⟨-f.toSchwartz⟩⟩

noncomputable instance instSub : Sub SchwartzPosReal :=
  ⟨fun f g ↦ ⟨f.toSchwartz - g.toSchwartz⟩⟩

noncomputable instance instNSMul : SMul ℕ SchwartzPosReal := ⟨fun n f ↦ ⟨n • f.toSchwartz⟩⟩

noncomputable instance instZSMul : SMul ℤ SchwartzPosReal := ⟨fun n f ↦ ⟨n • f.toSchwartz⟩⟩

noncomputable instance instSMulReal : SMul ℝ SchwartzPosReal := ⟨fun c f ↦ ⟨c • f.toSchwartz⟩⟩

noncomputable instance instSMulComplex : SMul ℂ SchwartzPosReal := ⟨fun c f ↦ ⟨c • f.toSchwartz⟩⟩

instance : IsZeroApply SchwartzPosReal where

instance : IsAddApply SchwartzPosReal where

instance : IsNegApply SchwartzPosReal where

instance : IsSubApply SchwartzPosReal where

instance : IsSMulApply ℕ SchwartzPosReal where

instance : IsSMulApply ℤ SchwartzPosReal where

instance : IsSMulApply ℝ SchwartzPosReal where

instance : IsSMulApply ℂ SchwartzPosReal where

/-- `toSchwartz` preserves `0`. -/
@[simp] theorem zero_toSchwartz : (0 : SchwartzPosReal).toSchwartz = 0 := rfl

/-- `toSchwartz` preserves addition. -/
@[simp] theorem add_toSchwartz (f g : SchwartzPosReal) :
    (f + g).toSchwartz = f.toSchwartz + g.toSchwartz := rfl

/-- `toSchwartz` preserves negation. -/
@[simp] theorem neg_toSchwartz (f : SchwartzPosReal) : (-f).toSchwartz = -f.toSchwartz := rfl

/-- `toSchwartz` preserves subtraction. -/
@[simp] theorem sub_toSchwartz (f g : SchwartzPosReal) :
    (f - g).toSchwartz = f.toSchwartz - g.toSchwartz := rfl

/-- `toSchwartz` preserves real scalar multiplication. -/
@[simp] theorem smul_real_toSchwartz (c : ℝ) (f : SchwartzPosReal) :
    (c • f).toSchwartz = c • f.toSchwartz := rfl

/-- `toSchwartz` preserves complex scalar multiplication. -/
@[simp] theorem smul_complex_toSchwartz (c : ℂ) (f : SchwartzPosReal) :
    (c • f).toSchwartz = c • f.toSchwartz := rfl

/-- Additive commutative group structure on `SchwartzPosReal`. -/
noncomputable instance instAddCommGroup : AddCommGroup SchwartzPosReal :=
  fast_instance% FunLike.addCommGroup

/-- Real vector space structure on `SchwartzPosReal`. -/
noncomputable instance instModuleReal : Module ℝ SchwartzPosReal := fast_instance% FunLike.module

/-- Complex vector space structure on `SchwartzPosReal`. -/
noncomputable instance instModuleComplex : Module ℂ SchwartzPosReal :=
  fast_instance% FunLike.module

/-- Scalar tower compatibility between `ℝ` and `ℂ` on `SchwartzPosReal`. -/
instance instIsScalarTower : IsScalarTower ℝ ℂ SchwartzPosReal := FunLike.isScalarTower

/-- Uniform structure on `SchwartzPosReal` induced by `toSchwartz`. -/
noncomputable instance instUniformSpace : UniformSpace SchwartzPosReal :=
  UniformSpace.comap SchwartzPosReal.toSchwartz inferInstance

/-- The canonical uniform equivalence `SchwartzPosReal ≃ᵤ 𝓢(ℝ, ℂ)`. -/
noncomputable def toUniformEquiv : SchwartzPosReal ≃ᵤ 𝓢(ℝ, ℂ) where
  toFun := SchwartzPosReal.toSchwartz; invFun := SchwartzPosReal.mk
  left_inv _ := rfl; right_inv _ := rfl
  uniformContinuous_toFun := uniformContinuous_comap
  uniformContinuous_invFun := uniformContinuous_comap' uniformContinuous_id

/-- The canonical continuous `ℂ`-linear equivalence `SchwartzPosReal ≃L[ℂ] 𝓢(ℝ, ℂ)`. -/
noncomputable def toContinuousLinearEquiv : SchwartzPosReal ≃L[ℂ] 𝓢(ℝ, ℂ) where
  toFun := SchwartzPosReal.toSchwartz; invFun := SchwartzPosReal.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  continuous_toFun := toUniformEquiv.continuous
  continuous_invFun := toUniformEquiv.symm.continuous

/-- The `ℝ`-linear map `SchwartzPosReal →ₗ[ℝ] 𝓢(ℝ, ℂ)` underlying `toSchwartz`. -/
noncomputable def toSchwartzLinearMapReal : SchwartzPosReal →ₗ[ℝ] 𝓢(ℝ, ℂ) :=
  ⟨⟨SchwartzPosReal.toSchwartz, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- The defining family of real seminorms on `SchwartzPosReal`. -/
noncomputable def seminormFamily : SeminormFamily ℝ SchwartzPosReal (ℕ × ℕ) :=
  (schwartzSeminormFamily ℝ ℝ ℂ).comp toSchwartzLinearMapReal

/-- Evaluation of `SchwartzPosReal.seminormFamily`. -/
@[simp] theorem seminormFamily_apply (m : ℕ × ℕ) (f : SchwartzPosReal) :
    seminormFamily m f = schwartzSeminormFamily ℝ ℝ ℂ m f.toSchwartz := rfl

/-- `SchwartzPosReal` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup SchwartzPosReal :=
  ⟨toUniformEquiv.symm.uniformContinuous.comp (uniformContinuous_sub.comp
    (toUniformEquiv.uniformContinuous.prodMap toUniformEquiv.uniformContinuous))⟩

/-- `SchwartzPosReal` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup SchwartzPosReal := inferInstance

/-- Scalar multiplication by `ℝ` is jointly continuous on `SchwartzPosReal`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ SchwartzPosReal :=
  ⟨toUniformEquiv.symm.continuous.comp
    (continuous_fst.smul (toUniformEquiv.continuous.comp continuous_snd))⟩

/-- Scalar multiplication by `ℂ` is jointly continuous on `SchwartzPosReal`. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ SchwartzPosReal :=
  ⟨toUniformEquiv.symm.continuous.comp
    (continuous_fst.smul (toUniformEquiv.continuous.comp continuous_snd))⟩

/-- The topology on `SchwartzPosReal` is induced by `SchwartzPosReal.seminormFamily`. -/
theorem withSeminorms : WithSeminorms seminormFamily := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  have hS := (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).mp (schwartz_withSeminorms ℝ ℝ ℂ)
  rw [show 𝓝 (0 : SchwartzPosReal) = Filter.comap SchwartzPosReal.toSchwartz (𝓝 0) from
    toUniformEquiv.toHomeomorph.isInducing.nhds_eq_comap 0, hS, Filter.comap_iInf]
  refine iInf_congr fun m ↦ ?_; rw [Filter.comap_comap]; rfl

/-- `SchwartzPosReal` is a real locally convex topological vector space. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ SchwartzPosReal :=
  withSeminorms.toLocallyConvexSpace

/-- `SchwartzPosReal` is Hausdorff. -/
instance instT2Space : T2Space SchwartzPosReal :=
  toUniformEquiv.toHomeomorph.isEmbedding.t2Space

/-- `SchwartzPosReal` is a complete uniform space. -/
instance instCompleteSpace : CompleteSpace SchwartzPosReal :=
  toUniformEquiv.completeSpace_iff.mpr inferInstance

/-- Pointwise values of `f : SchwartzPosReal` are bounded by the `(0, 0)` seminorm. -/
theorem norm_apply_le_seminorm (f : SchwartzPosReal) (t : ℝ≥0ˣ) :
    ‖f t‖ ≤ seminormFamily (0, 0) f := by
  simpa only [coe_apply, seminormFamily_apply, SchwartzMap.schwartzSeminormFamily_apply] using
    SchwartzMap.norm_le_seminorm ℝ f.toSchwartz (posRealLogEquiv t)

end SchwartzPosReal

/-- Alias for `SchwartzPosReal.toContinuousLinearEquiv`. -/
noncomputable abbrev schwartzPosRealEquiv : SchwartzPosReal ≃L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzPosReal.toContinuousLinearEquiv

/-- Alias for `SchwartzPosReal.toUniformEquiv`. -/
noncomputable abbrev schwartzPosRealUniformEquiv : SchwartzPosReal ≃ᵤ 𝓢(ℝ, ℂ) :=
  SchwartzPosReal.toUniformEquiv

/-- Alias for `SchwartzPosReal.seminormFamily`. -/
noncomputable abbrev schwartzPosRealSeminormFamily : SeminormFamily ℝ SchwartzPosReal (ℕ × ℕ) :=
  SchwartzPosReal.seminormFamily

/-- Alias for `SchwartzPosReal.withSeminorms`. -/
theorem schwartzPosReal_withSeminorms : WithSeminorms schwartzPosRealSeminormFamily :=
  SchwartzPosReal.withSeminorms

/-! #### Left translation action on `SchwartzPosReal` -/

section SchwartzPosRealAction

private theorem schwartzMap_seminorm_compSubConst_le (m : ℕ × ℕ) (a : ℝ) (g : 𝓢(ℝ, ℂ)) :
    schwartzSeminormFamily ℝ ℝ ℂ m (g.compSubConstCLM ℂ a) ≤
      (1 + |a|) ^ m.1 * 2 ^ m.1 * (Finset.Iic m).sup (schwartzSeminormFamily ℝ ℝ ℂ) g := by
  refine SchwartzMap.seminorm_le_bound ℝ m.1 m.2 _ (by positivity) fun x ↦ ?_
  have hderiv : iteratedFDeriv ℝ m.2 (fun y ↦ g (y - a)) x =
      iteratedFDeriv ℝ m.2 (⇑g) (x - a) := by
    simpa only [Function.comp_def] using
      congr_fun (iteratedFDeriv_comp_sub' (𝕜 := ℝ) (f := ⇑g) m.2 a) x
  have hnorm_x : ‖x‖ ≤ (1 + |a|) * (1 + ‖x - a‖) := by
    have h1 : ‖x‖ ≤ ‖x - a‖ + |a| := by
      simpa only [Real.norm_eq_abs, sub_add_cancel] using abs_add_le (x - a) a
    nlinarith [norm_nonneg (x - a), abs_nonneg a]
  have hpow : ‖x‖ ^ m.1 ≤ (1 + |a|) ^ m.1 * (1 + ‖x - a‖) ^ m.1 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg x) hnorm_x m.1
  have hsup :=
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := m) le_rfl le_rfl g (x - a)
  calc ‖x‖ ^ m.1 * ‖iteratedFDeriv ℝ m.2 (g.compSubConstCLM ℂ a) x‖
      = ‖x‖ ^ m.1 * ‖iteratedFDeriv ℝ m.2 g (x - a)‖ := by
        rw [show (⇑(g.compSubConstCLM ℂ a)) = fun y ↦ g (y - a) from rfl, hderiv]
    _ ≤ (1 + |a|) ^ m.1 * ((1 + ‖x - a‖) ^ m.1 * ‖iteratedFDeriv ℝ m.2 g (x - a)‖) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ (1 + |a|) ^ m.1 * (2 ^ m.1 * (Finset.Iic m).sup (schwartzSeminormFamily ℝ ℝ ℂ) g) :=
        mul_le_mul_of_nonneg_left hsup (by positivity)
    _ = (1 + |a|) ^ m.1 * 2 ^ m.1 * (Finset.Iic m).sup (schwartzSeminormFamily ℝ ℝ ℂ) g := by
        ring

private theorem schwartzMap_seminorm_compSubConst_sub_le (m : ℕ × ℕ) (a : ℝ) (g : 𝓢(ℝ, ℂ)) :
    schwartzSeminormFamily ℝ ℝ ℂ m (g.compSubConstCLM ℂ a - g) ≤
      |a| * (1 + |a|) ^ m.1 * 2 ^ m.1 *
        (Finset.Iic (m.1, m.2 + 1)).sup (schwartzSeminormFamily ℝ ℝ ℂ) g := by
  set S : ℝ := (Finset.Iic (m.1, m.2 + 1)).sup (schwartzSeminormFamily ℝ ℝ ℂ) g
  set M : ℝ := (1 + |a|) ^ m.1 * 2 ^ m.1 * S
  refine SchwartzMap.seminorm_le_bound ℝ m.1 m.2 _ (by positivity) fun x ↦ ?_
  have hsub_deriv : iteratedFDeriv ℝ m.2 (⇑(g.compSubConstCLM ℂ a - g)) x =
      iteratedFDeriv ℝ m.2 g (x - a) - iteratedFDeriv ℝ m.2 g x := by
    have hfun : (⇑(g.compSubConstCLM ℂ a - g) : ℝ → ℂ) = ⇑(g.compSubConstCLM ℂ a) - ⇑g := rfl
    have h1 := iteratedFDeriv_sub_apply
      (((g.compSubConstCLM ℂ a).smooth ⊤).contDiffAt.of_le (mod_cast le_top))
      ((g.smooth ⊤).contDiffAt.of_le (mod_cast le_top)) (x := x) (i := m.2)
    have h2 : iteratedFDeriv ℝ m.2 (⇑(g.compSubConstCLM ℂ a)) x =
        iteratedFDeriv ℝ m.2 (⇑g) (x - a) := by
      rw [show (⇑(g.compSubConstCLM ℂ a) : ℝ → ℂ) = fun y ↦ g (y - a) from rfl]
      simpa only [Function.comp_def] using
        congr_fun (iteratedFDeriv_comp_sub' (𝕜 := ℝ) (f := ⇑g) m.2 a) x
    rw [hfun, h1, h2]
  have hdiff : ∀ z ∈ Set.uIcc (x - a) x, DifferentiableAt ℝ (iteratedFDeriv ℝ m.2 (⇑g)) z :=
    fun z _ ↦ ((g.smooth ⊤).contDiffAt.iteratedFDeriv_right
      (m := 1) (mod_cast le_top)).differentiableAt one_ne_zero
  set C : ℝ := M / (1 + ‖x‖) ^ m.1
  have hbound : ∀ z ∈ Set.uIcc (x - a) x, ‖fderiv ℝ (iteratedFDeriv ℝ m.2 (⇑g)) z‖ ≤ C := by
    intro z hz; rw [norm_fderiv_iteratedFDeriv]
    have hz_dist : |x - z| ≤ |a| := by
      have hmem : z ∈ Set.Icc (min (x - a) x) (max (x - a) x) := hz
      rcases le_total (x - a) x with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hmem
        rw [abs_of_nonneg (by linarith [hmem.2]), abs_of_nonneg (by linarith)]; linarith [hmem.1]
      · rw [min_eq_right hle, max_eq_left hle] at hmem
        rw [abs_of_nonpos (by linarith [hmem.1]), abs_of_nonpos (by linarith)]; linarith [hmem.2]
    have hx_le : 1 + ‖x‖ ≤ (1 + |a|) * (1 + ‖z‖) := by
      have h1 : ‖x‖ ≤ ‖z‖ + |x - z| := by
        simpa only [Real.norm_eq_abs, add_sub_cancel] using abs_add_le z (x - z)
      nlinarith [norm_nonneg z, abs_nonneg a]
    have hpow : (1 + ‖x‖) ^ m.1 ≤ (1 + |a|) ^ m.1 * (1 + ‖z‖) ^ m.1 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hx_le m.1
    have hsup :=
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m.1, m.2 + 1)) le_rfl le_rfl g z
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (1 + ‖x‖) ^ m.1)]
    calc ‖iteratedFDeriv ℝ (m.2 + 1) g z‖ * (1 + ‖x‖) ^ m.1
        = (1 + ‖x‖) ^ m.1 * ‖iteratedFDeriv ℝ (m.2 + 1) g z‖ := mul_comm _ _
      _ ≤ (1 + |a|) ^ m.1 * ((1 + ‖z‖) ^ m.1 * ‖iteratedFDeriv ℝ (m.2 + 1) g z‖) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ (1 + |a|) ^ m.1 * (2 ^ m.1 * S) := mul_le_mul_of_nonneg_left hsup (by positivity)
      _ = M := by dsimp only [M]; ring
  have hmvt := (convex_uIcc (x - a) x).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (Set.right_mem_uIcc (a := x - a) (b := x)) (Set.left_mem_uIcc (a := x - a) (b := x))
  rw [show ‖(x - a) - x‖ = |a| by rw [sub_sub_cancel_left, norm_neg, Real.norm_eq_abs]] at hmvt
  have hxk_le : ‖x‖ ^ m.1 ≤ (1 + ‖x‖) ^ m.1 :=
    pow_le_pow_left₀ (norm_nonneg x) (by linarith) m.1
  calc ‖x‖ ^ m.1 * ‖iteratedFDeriv ℝ m.2 (⇑(g.compSubConstCLM ℂ a - g)) x‖
      = ‖x‖ ^ m.1 * ‖iteratedFDeriv ℝ m.2 g (x - a) - iteratedFDeriv ℝ m.2 g x‖ := by
        rw [hsub_deriv]
    _ ≤ (1 + ‖x‖) ^ m.1 * (C * |a|) := mul_le_mul hxk_le hmvt (norm_nonneg _) (by positivity)
    _ = ((1 + ‖x‖) ^ m.1 * C) * |a| := by ring
    _ = M * |a| := by congr 1; exact mul_div_cancel₀ M (by positivity)
    _ = |a| * (1 + |a|) ^ m.1 * 2 ^ m.1 * S := by dsimp only [M]; ring

/-- Left translation action of `ℝ≥0ˣ` on `SchwartzPosReal`, `(L_s f) t = f (s⁻¹ * t)`. -/
noncomputable def schwartzPosRealLeftAction : ContLinAction ℝ≥0ˣ SchwartzPosReal where
  toMonoidHom :=
    { toFun := fun s ↦ (schwartzPosRealEquiv.symm.toContinuousLinearMap.comp
        (SchwartzMap.compSubConstCLM ℂ (posRealLogEquiv s))).comp
          schwartzPosRealEquiv.toContinuousLinearMap
      map_one' := by
        ext f t
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          one_apply_eq_self]
        change (f.toSchwartz.compSubConstCLM ℂ (posRealLogEquiv 1)) (posRealLogEquiv t) =
          f.toSchwartz (posRealLogEquiv t)
        simp only [posRealLogEquiv_one, SchwartzMap.compSubConstCLM_apply, sub_zero]
      map_mul' := fun s₁ s₂ ↦ by
        ext f t
        simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe]
        change (f.toSchwartz.compSubConstCLM ℂ (posRealLogEquiv (s₁ * s₂))) (posRealLogEquiv t) =
          ((f.toSchwartz.compSubConstCLM ℂ (posRealLogEquiv s₂)).compSubConstCLM ℂ
            (posRealLogEquiv s₁)) (posRealLogEquiv t)
        simp only [SchwartzMap.compSubConstCLM_apply, posRealLogEquiv_mul]; congr 1; ring }

/-- `toSchwartz` turns `schwartzPosRealLeftAction` into additive translation on `𝓢(ℝ, ℂ)`. -/
@[simp] theorem schwartzPosRealLeftAction_toSchwartz (s : ℝ≥0ˣ) (f : SchwartzPosReal) :
    (schwartzPosRealLeftAction s f).toSchwartz =
      f.toSchwartz.compSubConstCLM ℂ (posRealLogEquiv s) := rfl

/-- Evaluation formula for `schwartzPosRealLeftAction`. -/
theorem schwartzPosRealLeftAction_apply (s : ℝ≥0ˣ) (f : SchwartzPosReal) (t : ℝ≥0ˣ) :
    schwartzPosRealLeftAction s f t = f (s⁻¹ * t) := by
  rw [SchwartzPosReal.coe_apply, schwartzPosRealLeftAction_toSchwartz,
    SchwartzMap.compSubConstCLM_apply, SchwartzPosReal.coe_apply]
  congr 1; rw [posRealLogEquiv_mul, posRealLogEquiv_inv]; ring

/-- Explicit seminorm bound for left translation on `SchwartzPosReal`. -/
theorem schwartzPosRealSeminormFamily_leftAction_le (m : ℕ × ℕ) (s : ℝ≥0ˣ)
    (f : SchwartzPosReal) :
    schwartzPosRealSeminormFamily m (schwartzPosRealLeftAction s f) ≤
      (1 + |Real.log (s : ℝ)|) ^ m.1 * 2 ^ m.1 *
        (Finset.Iic m).sup schwartzPosRealSeminormFamily f := by
  have hsup : (Finset.Iic m).sup (schwartzSeminormFamily ℝ ℝ ℂ) f.toSchwartz =
      (Finset.Iic m).sup schwartzPosRealSeminormFamily f := by
    simp only [Seminorm.finset_sup_apply]; rfl
  rw [← hsup, SchwartzPosReal.seminormFamily_apply, schwartzPosRealLeftAction_toSchwartz]
  exact schwartzMap_seminorm_compSubConst_le m (posRealLogEquiv s) f.toSchwartz

/-- Left translation on `SchwartzPosReal` is uniformly continuous on compact subsets. -/
theorem schwartzPosRealLeftAction_isUniformlyContinuousOn_compact {K : Set ℝ≥0ˣ}
    (hK : IsCompact K) : schwartzPosRealLeftAction.IsUniformlyContinuousOn K := by
  rw [ContLinAction.isUniformlyContinuousOn_iff_withSeminorms schwartzPosReal_withSeminorms]
  intro m
  have hcont : Continuous (fun s : ℝ≥0ˣ ↦ (1 + |Real.log (s : ℝ)|) ^ m.1 * 2 ^ m.1) :=
    ((continuous_const.add (continuous_abs.comp posRealLogEquiv.continuous)).pow m.1).mul
      continuous_const
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨Finset.Iic m, ⟨max M 0, le_max_right _ _⟩, fun s hs f ↦ ?_⟩
  have hbound : (1 + |Real.log (s : ℝ)|) ^ m.1 * 2 ^ m.1 ≤ max M 0 := by
    have h1 := hM s hs; rw [Real.norm_of_nonneg (by positivity)] at h1
    exact h1.trans (le_max_left M 0)
  exact (schwartzPosRealSeminormFamily_leftAction_le m s f).trans
    (mul_le_mul_of_nonneg_right hbound (apply_nonneg _ _))

/-- Left translation on `SchwartzPosReal` is strongly continuous. -/
theorem schwartzPosRealLeftAction_isStronglyContinuous :
    schwartzPosRealLeftAction.IsStronglyContinuous := by
  intro f; rw [continuous_iff_continuousAt]; intro s₀
  rw [ContinuousAt, schwartzPosReal_withSeminorms.tendsto_nhds]; intro m ε hε
  have h_eq : ∀ s : ℝ≥0ˣ, schwartzPosRealLeftAction s f - schwartzPosRealLeftAction s₀ f =
      schwartzPosRealLeftAction s₀ (schwartzPosRealLeftAction (s₀⁻¹ * s) f - f) := fun s ↦ by
    rw [map_sub (schwartzPosRealLeftAction s₀), ← ContLinAction.act_mul, mul_inv_cancel_left]
  set C₀ : ℝ := (1 + |Real.log (s₀ : ℝ)|) ^ m.1 * 2 ^ m.1
  have hlim : Tendsto (fun s : ℝ≥0ˣ ↦ posRealLogEquiv (s₀⁻¹ * s)) (𝓝 s₀) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ≥0ˣ ↦ posRealLogEquiv (s₀⁻¹ * s)) :=
      posRealLogEquiv.continuous.comp (continuous_const.mul continuous_id)
    simpa only [inv_mul_cancel, posRealLogEquiv_one] using hc.tendsto s₀
  set S : ℝ := (Finset.Iic (m.1, m.2 + 1)).sup (schwartzSeminormFamily ℝ ℝ ℂ) f.toSchwartz
  have hprod : Tendsto (fun s : ℝ≥0ˣ ↦ C₀ * (|posRealLogEquiv (s₀⁻¹ * s)| *
      (1 + |posRealLogEquiv (s₀⁻¹ * s)|) ^ m.1 * 2 ^ m.1 * S)) (𝓝 s₀) (𝓝 0) := by
    have hcg : Continuous (fun a : ℝ ↦ C₀ * (|a| * (1 + |a|) ^ m.1 * 2 ^ m.1 * S)) := by fun_prop
    have h0 : C₀ * (|(0 : ℝ)| * (1 + |(0 : ℝ)|) ^ m.1 * 2 ^ m.1 * S) = 0 := by simp
    simpa only [Function.comp_def, h0] using (hcg.tendsto 0).comp hlim
  filter_upwards [hprod (Iio_mem_nhds hε)] with s hs
  rw [h_eq s]; set g : SchwartzPosReal := schwartzPosRealLeftAction (s₀⁻¹ * s) f - f
  have h1 := schwartzPosRealSeminormFamily_leftAction_le m s₀ g
  set a : ℝ := posRealLogEquiv (s₀⁻¹ * s)
  have h2 : (Finset.Iic m).sup schwartzPosRealSeminormFamily g ≤
      |a| * (1 + |a|) ^ m.1 * 2 ^ m.1 * S := by
    refine Seminorm.finset_sup_apply_le (by positivity) fun m' hm' ↦ ?_
    have hm'1 : m'.1 ≤ m.1 := (Prod.le_def.mp (Finset.mem_Iic.mp hm')).1
    have hm'2 : m'.2 ≤ m.2 := (Prod.le_def.mp (Finset.mem_Iic.mp hm')).2
    have hsub := schwartzMap_seminorm_compSubConst_sub_le m' a f.toSchwartz
    have hpow1 : (1 + |a|) ^ m'.1 ≤ (1 + |a|) ^ m.1 :=
      pow_le_pow_right₀ (by linarith [abs_nonneg a]) hm'1
    have hpow2 : (2 : ℝ) ^ m'.1 ≤ (2 : ℝ) ^ m.1 := pow_le_pow_right₀ (by norm_num) hm'1
    have hS' : (Finset.Iic (m'.1, m'.2 + 1)).sup (schwartzSeminormFamily ℝ ℝ ℂ) f.toSchwartz ≤ S :=
      Seminorm.le_def.mp (Finset.sup_mono (Finset.Iic_subset_Iic.mpr
        (Prod.mk_le_mk.mpr ⟨hm'1, Nat.add_le_add_right hm'2 1⟩))) f.toSchwartz
    exact hsub.trans (by gcongr)
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_lt hs

end SchwartzPosRealAction

/-! ### Section 3: Schwartz space `SchwartzDiscreteRange Γ` on a subgroup `Γ ≤ ℝ≥0ˣ` -/

/-- Rapidly decreasing complex functions on `Γ ≤ ℝ≥0ˣ` with respect to `1 + |log γ|`. -/
structure SchwartzDiscreteRange (Γ : Subgroup ℝ≥0ˣ) where
  /-- The underlying complex-valued function on `Γ`. -/
  toFun : Γ → ℂ
  /-- Rapid decay of `toFun` against every polynomial power of `1 + |log γ|`. -/
  decay' : ∀ k : ℕ, ∃ C : ℝ, ∀ γ : Γ, (1 + |Real.log ((γ : ℝ≥0ˣ) : ℝ)|) ^ k * ‖toFun γ‖ ≤ C

namespace SchwartzDiscreteRange

section Algebraic

variable {Γ : Subgroup ℝ≥0ˣ}

/-- Coerce `f : SchwartzDiscreteRange Γ` to a function `Γ → ℂ`. -/
instance instFunLike : FunLike (SchwartzDiscreteRange Γ) Γ ℂ where
  coe f := f.toFun; coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for `SchwartzDiscreteRange Γ`. -/
@[ext] theorem ext {f g : SchwartzDiscreteRange Γ} (h : ∀ γ : Γ, f γ = g γ) : f = g :=
  DFunLike.ext f g h

/-- Every `f : SchwartzDiscreteRange Γ` satisfies a positive polynomial decay bound. -/
theorem decay (f : SchwartzDiscreteRange Γ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : Γ, (1 + |Real.log ((γ : ℝ≥0ˣ) : ℝ)|) ^ k * ‖f γ‖ ≤ C := by
  obtain ⟨C, hC⟩ := f.decay' k
  exact ⟨max C 1, by positivity, fun γ ↦ (hC γ).trans (le_max_left _ _)⟩

private theorem logWeight_mul_le (s t : ℝ≥0ˣ) :
    1 + |Real.log ((s * t : ℝ≥0ˣ) : ℝ)| ≤ (1 + |Real.log (s : ℝ)|) * (1 + |Real.log (t : ℝ)|) := by
  have hlog : Real.log ((s * t : ℝ≥0ˣ) : ℝ) = Real.log (s : ℝ) + Real.log (t : ℝ) :=
    posRealLogEquiv_mul s t
  rw [hlog]
  nlinarith [abs_add_le (Real.log (s : ℝ)) (Real.log (t : ℝ)),
    abs_nonneg (Real.log (s : ℝ)), abs_nonneg (Real.log (t : ℝ))]

private theorem decay_add_sub {u v : Γ → ℂ} {Cf Cg : ℝ} {k : ℕ}
    (hu : ∀ γ : Γ, (1 + |Real.log ((γ : ℝ≥0ˣ) : ℝ)|) ^ k * ‖u γ‖ ≤ Cf)
    (hv : ∀ γ : Γ, (1 + |Real.log ((γ : ℝ≥0ˣ) : ℝ)|) ^ k * ‖v γ‖ ≤ Cg)
    (w : Γ → ℂ) (hw : ∀ γ, ‖w γ‖ ≤ ‖u γ‖ + ‖v γ‖) (γ : Γ) :
    (1 + |Real.log ((γ : ℝ≥0ˣ) : ℝ)|) ^ k * ‖w γ‖ ≤ Cf + Cg :=
  (mul_le_mul_of_nonneg_left (hw γ) (by positivity)).trans
    ((mul_add _ _ _).le.trans (add_le_add (hu γ) (hv γ)))

instance instZero : Zero (SchwartzDiscreteRange Γ) := ⟨⟨0, fun _ ↦ ⟨0, fun _ ↦ by simp⟩⟩⟩

instance instAdd : Add (SchwartzDiscreteRange Γ) :=
  ⟨fun f g ↦ ⟨fun γ ↦ f γ + g γ, fun k ↦ by
    obtain ⟨Cf, hCf⟩ := f.decay' k; obtain ⟨Cg, hCg⟩ := g.decay' k
    exact ⟨Cf + Cg, decay_add_sub hCf hCg _ fun γ ↦ norm_add_le _ _⟩⟩⟩

instance instNeg : Neg (SchwartzDiscreteRange Γ) :=
  ⟨fun f ↦ ⟨fun γ ↦ -f γ, fun k ↦ by
    obtain ⟨Cf, hCf⟩ := f.decay' k; exact ⟨Cf, fun γ ↦ by rw [norm_neg]; exact hCf γ⟩⟩⟩

instance instSub : Sub (SchwartzDiscreteRange Γ) :=
  ⟨fun f g ↦ ⟨fun γ ↦ f γ - g γ, fun k ↦ by
    obtain ⟨Cf, hCf⟩ := f.decay' k; obtain ⟨Cg, hCg⟩ := g.decay' k
    exact ⟨Cf + Cg, decay_add_sub hCf hCg _ fun γ ↦ norm_sub_le _ _⟩⟩⟩

noncomputable instance instSMulReal : SMul ℝ (SchwartzDiscreteRange Γ) :=
  ⟨fun c f ↦ ⟨fun γ ↦ c • f γ, fun k ↦ by
    obtain ⟨Cf, _, hCf⟩ := f.decay k
    exact ⟨‖c‖ * Cf, fun γ ↦ by
      rw [norm_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hCf γ) (norm_nonneg c)⟩⟩⟩

instance instSMulComplex : SMul ℂ (SchwartzDiscreteRange Γ) :=
  ⟨fun c f ↦ ⟨fun γ ↦ c • f γ, fun k ↦ by
    obtain ⟨Cf, _, hCf⟩ := f.decay k
    exact ⟨‖c‖ * Cf, fun γ ↦ by
      rw [norm_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hCf γ) (norm_nonneg c)⟩⟩⟩

noncomputable instance instNSMul : SMul ℕ (SchwartzDiscreteRange Γ) :=
  ⟨fun n f ↦ ⟨fun γ ↦ n • f γ, fun k ↦ by
    obtain ⟨Cf, _, hCf⟩ := f.decay k
    exact ⟨(n : ℝ) * Cf, fun γ ↦ by
      rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hCf γ) (Nat.cast_nonneg n)⟩⟩⟩

noncomputable instance instZSMul : SMul ℤ (SchwartzDiscreteRange Γ) :=
  ⟨fun n f ↦ ⟨fun γ ↦ n • f γ, fun k ↦ by
    obtain ⟨Cf, _, hCf⟩ := f.decay k
    exact ⟨|(n : ℝ)| * Cf, fun γ ↦ by
      rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hCf γ) (abs_nonneg _)⟩⟩⟩

instance : IsZeroApply (SchwartzDiscreteRange Γ) where

instance : IsAddApply (SchwartzDiscreteRange Γ) where

instance : IsNegApply (SchwartzDiscreteRange Γ) where

instance : IsSubApply (SchwartzDiscreteRange Γ) where

instance : IsSMulApply ℕ (SchwartzDiscreteRange Γ) where

instance : IsSMulApply ℤ (SchwartzDiscreteRange Γ) where

instance : IsSMulApply ℝ (SchwartzDiscreteRange Γ) where

instance : IsSMulApply ℂ (SchwartzDiscreteRange Γ) where

/-- Additive commutative group structure on `SchwartzDiscreteRange Γ`. -/
noncomputable instance instAddCommGroup : AddCommGroup (SchwartzDiscreteRange Γ) :=
  fast_instance% FunLike.addCommGroup

/-- Real vector space structure on `SchwartzDiscreteRange Γ`. -/
noncomputable instance instModuleReal : Module ℝ (SchwartzDiscreteRange Γ) :=
  fast_instance% FunLike.module

/-- Complex vector space structure on `SchwartzDiscreteRange Γ`. -/
noncomputable instance instModuleComplex : Module ℂ (SchwartzDiscreteRange Γ) :=
  fast_instance% FunLike.module

/-- Scalar tower compatibility between `ℝ` and `ℂ` on `SchwartzDiscreteRange Γ`. -/
instance instIsScalarTower : IsScalarTower ℝ ℂ (SchwartzDiscreteRange Γ) := FunLike.isScalarTower

/-- Every function in `SchwartzDiscreteRange Γ` is continuous when `Γ` is discrete. -/
instance instContinuousMapClass [DiscreteTopology Γ] :
    ContinuousMapClass (SchwartzDiscreteRange Γ) Γ ℂ where
  map_continuous _ := continuous_of_discreteTopology

end Algebraic

/-! #### Seminorms, locally convex topology, and completeness of `SchwartzDiscreteRange Γ` -/

section SeminormsAndTopology

variable {Γ : Subgroup ℝ≥0ˣ}

private noncomputable def seminormAux (k : ℕ) (f : SchwartzDiscreteRange Γ) : ℝ :=
  ⨆ γ : Γ, (1 + |Real.log ((γ : ℝ≥0ˣ) : ℝ)|) ^ k * ‖f γ‖

private theorem bddAbove_weight_mul_norm (k : ℕ) (f : SchwartzDiscreteRange Γ) :
    BddAbove (Set.range fun γ : Γ ↦ (1 + |Real.log ((γ : ℝ≥0ˣ) : ℝ)|) ^ k * ‖f γ‖) := by
  obtain ⟨C, hC⟩ := f.decay' k; exact ⟨C, by rintro _ ⟨γ, rfl⟩; exact hC γ⟩

private theorem seminormAux_zero (k : ℕ) : seminormAux k (0 : SchwartzDiscreteRange Γ) = 0 := by
  simp only [seminormAux, zero_apply, norm_zero, mul_zero, ciSup_const]

private theorem seminormAux_add_le (k : ℕ) (f g : SchwartzDiscreteRange Γ) :
    seminormAux k (f + g) ≤ seminormAux k f + seminormAux k g :=
  ciSup_le fun γ ↦ decay_add_sub (fun γ' ↦ le_ciSup (bddAbove_weight_mul_norm k f) γ')
    (fun γ' ↦ le_ciSup (bddAbove_weight_mul_norm k g) γ') _ (fun γ' ↦ norm_add_le (f γ') (g γ')) γ

private theorem seminormAux_smul_le (k : ℕ) (c : ℝ) (f : SchwartzDiscreteRange Γ) :
    seminormAux k (c • f) ≤ ‖c‖ * seminormAux k f :=
  ciSup_le fun γ ↦ by
    rw [smul_apply, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_weight_mul_norm k f) γ) (norm_nonneg c)

/-- The `k`-th weighted supremum `ℝ`-seminorm `⨆ γ : Γ, (1 + |log γ|)^k * ‖f γ‖`. -/
@[no_expose] noncomputable def seminorm (k : ℕ) : Seminorm ℝ (SchwartzDiscreteRange Γ) :=
  Seminorm.ofSMulLE (seminormAux k) (seminormAux_zero k) (seminormAux_add_le k)
    (seminormAux_smul_le k)

/-- Explicit formula for `SchwartzDiscreteRange.seminorm`. -/
theorem seminorm_apply (k : ℕ) (f : SchwartzDiscreteRange Γ) :
    seminorm k f = ⨆ γ : Γ, (1 + |Real.log ((γ : ℝ≥0ˣ) : ℝ)|) ^ k * ‖f γ‖ := by rfl

/-- Every weighted value `(1 + |log γ|)^k * ‖f γ‖` is bounded by `seminorm k f`. -/
theorem le_seminorm (k : ℕ) (f : SchwartzDiscreteRange Γ) (γ : Γ) :
    (1 + |Real.log ((γ : ℝ≥0ˣ) : ℝ)|) ^ k * ‖f γ‖ ≤ seminorm k f :=
  le_ciSup (bddAbove_weight_mul_norm k f) γ

/-- Pointwise values `‖f γ‖` are bounded by `seminorm 0 f`. -/
theorem norm_apply_le_seminorm_zero (f : SchwartzDiscreteRange Γ) (γ : Γ) :
    ‖f γ‖ ≤ seminorm 0 f := by
  simpa only [pow_zero, one_mul] using le_seminorm 0 f γ

/-- Upper bound criterion for `SchwartzDiscreteRange.seminorm`. -/
theorem seminorm_le_bound (k : ℕ) (f : SchwartzDiscreteRange Γ) {M : ℝ}
    (h : ∀ γ : Γ, (1 + |Real.log ((γ : ℝ≥0ˣ) : ℝ)|) ^ k * ‖f γ‖ ≤ M) : seminorm k f ≤ M :=
  ciSup_le h

/-- Complex scalar homogeneity of `SchwartzDiscreteRange.seminorm`. -/
theorem seminorm_smul_complex (k : ℕ) (c : ℂ) (f : SchwartzDiscreteRange Γ) :
    seminorm k (c • f) = ‖c‖ * seminorm k f := by
  apply le_antisymm
  · refine seminorm_le_bound k (c • f) fun γ ↦ ?_
    rw [smul_apply, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_seminorm k f γ) (norm_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hcpos]; refine seminorm_le_bound k f fun γ ↦ ?_
      rw [le_div_iff₀' hcpos, ← mul_left_comm, ← norm_smul]; exact le_seminorm k (c • f) γ

/-- Monotonicity of `SchwartzDiscreteRange.seminorm` in the degree `k`. -/
theorem seminorm_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (f : SchwartzDiscreteRange Γ) :
    seminorm k₁ f ≤ seminorm k₂ f :=
  seminorm_le_bound k₁ f fun γ ↦ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) hk) (norm_nonneg _)).trans
    (le_seminorm k₂ f γ)

variable (Γ) in
/-- The `ℕ × ℕ`-indexed real seminorm family on `SchwartzDiscreteRange Γ`. -/
noncomputable def seminormFamily : SeminormFamily ℝ (SchwartzDiscreteRange Γ) (ℕ × ℕ) :=
  fun m ↦ seminorm m.1

/-- Evaluation of `SchwartzDiscreteRange.seminormFamily`. -/
@[simp] theorem seminormFamily_apply (m : ℕ × ℕ) (f : SchwartzDiscreteRange Γ) :
    seminormFamily Γ m f = seminorm m.1 f := rfl

/-- Uniform structure on `SchwartzDiscreteRange Γ` generated by `seminormFamily Γ`. -/
noncomputable instance instUniformSpace : UniformSpace (SchwartzDiscreteRange Γ) :=
  fast_instance% (seminormFamily Γ).addGroupFilterBasis.uniformSpace

/-- `SchwartzDiscreteRange Γ` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (SchwartzDiscreteRange Γ) :=
  (seminormFamily Γ).addGroupFilterBasis.isUniformAddGroup

/-- `SchwartzDiscreteRange Γ` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (SchwartzDiscreteRange Γ) :=
  (seminormFamily Γ).addGroupFilterBasis.isTopologicalAddGroup

/-- The topology on `SchwartzDiscreteRange Γ` is generated by `seminormFamily Γ`. -/
theorem withSeminorms : WithSeminorms (seminormFamily Γ) := ⟨rfl⟩

/-- Scalar multiplication by `ℝ` is jointly continuous on `SchwartzDiscreteRange Γ`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (SchwartzDiscreteRange Γ) :=
  withSeminorms.continuousSMul

/-- Scalar multiplication by `ℂ` is jointly continuous on `SchwartzDiscreteRange Γ`. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (SchwartzDiscreteRange Γ) := by
  let q : SeminormFamily ℂ (SchwartzDiscreteRange Γ) (ℕ × ℕ) := fun m ↦
    Seminorm.ofSMulLE (fun f ↦ seminorm m.1 f) (map_zero _) (map_add_le_add _)
      (fun c f ↦ (seminorm_smul_complex m.1 c f).le)
  have hq : WithSeminorms q := by
    rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf,
      (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).mp (withSeminorms (Γ := Γ))]; rfl
  exact hq.continuousSMul

/-- `SchwartzDiscreteRange Γ` is a real locally convex topological vector space. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (SchwartzDiscreteRange Γ) :=
  withSeminorms.toLocallyConvexSpace

/-- `SchwartzDiscreteRange Γ` is Hausdorff. -/
instance instT2Space : T2Space (SchwartzDiscreteRange Γ) := by
  have ht1 : T1Space (SchwartzDiscreteRange Γ) :=
    withSeminorms.T1_of_separating fun f hf ↦ ⟨(0, 0), fun h0 ↦ hf (ext fun γ ↦
      norm_le_zero_iff.mp ((norm_apply_le_seminorm_zero f γ).trans_eq h0))⟩
  exact IsTopologicalAddGroup.t2Space_iff_zero_closed.mpr isClosed_singleton

private theorem uniformContinuous_eval (γ : Γ) :
    UniformContinuous (fun f : SchwartzDiscreteRange Γ ↦ f γ) := by
  let L : SchwartzDiscreteRange Γ →ₗ[ℝ] ℂ := ⟨⟨fun f ↦ f γ, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hcont : Continuous L := WithSeminorms.continuous_normedSpace_rng ℂ (withSeminorms (Γ := Γ)) L
    ⟨{(0, 0)}, 1, fun f ↦ by
      rw [Finset.sup_singleton]; change ‖f γ‖ ≤ (1 : ℝ) * seminorm 0 f
      rw [one_mul]; exact norm_apply_le_seminorm_zero f γ⟩
  exact uniformContinuous_addMonoidHom_of_continuous (f := L.toAddMonoidHom) hcont

/-- `SchwartzDiscreteRange Γ` is a complete uniform space. -/
instance instCompleteSpace : CompleteSpace (SchwartzDiscreteRange Γ) := by
  refine ⟨fun {l} hl ↦ ?_⟩; have := hl.1
  choose g hg using fun γ : Γ ↦ CompleteSpace.complete (hl.map (uniformContinuous_eval γ))
  have hcauchy_k : ∀ (k : ℕ) (ε : ℝ), 0 < ε →
      ∃ s ∈ l, ∀ f₁ ∈ s, ∀ f₂ ∈ s, seminorm k (f₁ - f₂) < ε := fun k ε hε ↦ by
    have hU : (seminormFamily Γ (k, 0)).ball 0 ε ∈ 𝓝 (0 : SchwartzDiscreteRange Γ) :=
      (withSeminorms.mem_nhds_iff 0 _).mpr ⟨{(k, 0)}, ε, hε, by simp⟩
    have hV : {p : SchwartzDiscreteRange Γ × SchwartzDiscreteRange Γ | p.2 - p.1 ∈
        (seminormFamily Γ (k, 0)).ball 0 ε} ∈ 𝓤 (SchwartzDiscreteRange Γ) := by
      rw [uniformity_eq_comap_nhds_zero]; exact Filter.preimage_mem_comap hU
    obtain ⟨s, hs, hss⟩ := (cauchy_iff.mp hl).2 _ hV
    refine ⟨s, hs, fun f₁ hf₁ f₂ hf₂ ↦ ?_⟩
    have hmem : (f₂, f₁) ∈ {p : SchwartzDiscreteRange Γ × SchwartzDiscreteRange Γ | p.2 - p.1 ∈
        (seminormFamily Γ (k, 0)).ball 0 ε} := hss (Set.mk_mem_prod hf₂ hf₁)
    simpa only [Set.mem_ofPred_eq, Seminorm.mem_ball_zero, seminormFamily_apply] using hmem
  have hlim_le : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ s ∈ l, ∀ f ∈ s, ∀ γ : Γ,
      (1 + |Real.log ((γ : ℝ≥0ˣ) : ℝ)|) ^ k * ‖f γ - g γ‖ ≤ ε := fun k ε hε ↦ by
    obtain ⟨s, hs, hss⟩ := hcauchy_k k ε hε
    refine ⟨s, hs, fun f hf γ ↦
      le_of_tendsto (((tendsto_const_nhds.sub (hg γ)).norm).const_mul _) ?_⟩
    filter_upwards [hs] with f' hf'; exact (le_seminorm k (f - f') γ).trans (hss f hf f' hf').le
  have hg_decay : ∀ k : ℕ, ∃ C : ℝ, ∀ γ : Γ,
      (1 + |Real.log ((γ : ℝ≥0ˣ) : ℝ)|) ^ k * ‖g γ‖ ≤ C := fun k ↦ by
    obtain ⟨s, hs, hbound⟩ := hlim_le k 1 one_pos; obtain ⟨f₀, hf₀⟩ := hl.1.nonempty_of_mem hs
    exact ⟨seminorm k f₀ + 1, decay_add_sub (le_seminorm k f₀) (hbound f₀ hf₀) g fun γ ↦ by
      simpa only [sub_sub_cancel] using norm_sub_le (f₀ γ) (f₀ γ - g γ)⟩
  let g₀ : SchwartzDiscreteRange Γ := ⟨g, hg_decay⟩
  refine ⟨g₀, ?_⟩
  rw [show l ≤ 𝓝 g₀ ↔ Tendsto id l (𝓝 g₀) from Iff.rfl, withSeminorms.tendsto_nhds]; intro m ε hε
  obtain ⟨s, hs, hbound⟩ := hlim_le m.1 (ε / 2) (half_pos hε)
  filter_upwards [hs] with f hf
  exact (seminorm_le_bound m.1 (f - g₀) (hbound f hf)).trans_lt (half_lt_self hε)

end SeminormsAndTopology

/-! #### Left translation action on `SchwartzDiscreteRange Γ` -/

section LeftAction

variable {Γ : Subgroup ℝ≥0ˣ}

private theorem logWeight_pow_le_mul (k : ℕ) (s γ : Γ) :
    (1 + |Real.log ((γ : ℝ≥0ˣ) : ℝ)|) ^ k ≤
      (1 + |Real.log ((s : ℝ≥0ˣ) : ℝ)|) ^ k *
        (1 + |Real.log (((s⁻¹ * γ : Γ) : ℝ≥0ˣ) : ℝ)|) ^ k := by
  rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ k
  have hmul : (γ : ℝ≥0ˣ) = (s : ℝ≥0ˣ) * ((s⁻¹ * γ : Γ) : ℝ≥0ˣ) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left]
  conv_lhs => rw [hmul]
  exact logWeight_mul_le s.1 (s⁻¹ * γ).1

/-- Left translation `(leftTranslate s f) γ = f (s⁻¹ * γ)` on `SchwartzDiscreteRange Γ`. -/
def leftTranslate (s : Γ) (f : SchwartzDiscreteRange Γ) : SchwartzDiscreteRange Γ where
  toFun γ := f (s⁻¹ * γ)
  decay' k := by
    obtain ⟨C, _, hC⟩ := f.decay k
    exact ⟨(1 + |Real.log ((s : ℝ≥0ˣ) : ℝ)|) ^ k * C, fun γ ↦
      ((mul_le_mul_of_nonneg_right (logWeight_pow_le_mul k s γ) (norm_nonneg _)).trans_eq
        (mul_assoc _ _ _)).trans (mul_le_mul_of_nonneg_left (hC (s⁻¹ * γ)) (by positivity))⟩

/-- Evaluation formula for `SchwartzDiscreteRange.leftTranslate`. -/
@[simp] theorem leftTranslate_apply (s : Γ) (f : SchwartzDiscreteRange Γ) (γ : Γ) :
    leftTranslate s f γ = f (s⁻¹ * γ) := rfl

/-- Exact seminorm bound for left translation on `SchwartzDiscreteRange Γ`. -/
theorem seminorm_leftTranslate_le (k : ℕ) (s : Γ) (f : SchwartzDiscreteRange Γ) :
    seminorm k (leftTranslate s f) ≤ (1 + |Real.log ((s : ℝ≥0ˣ) : ℝ)|) ^ k * seminorm k f :=
  seminorm_le_bound k (leftTranslate s f) fun γ ↦
    ((mul_le_mul_of_nonneg_right (logWeight_pow_le_mul k s γ) (norm_nonneg _)).trans_eq
      (mul_assoc _ _ _)).trans
      (mul_le_mul_of_nonneg_left (le_seminorm k f (s⁻¹ * γ)) (by positivity))

/-- Left translation as a continuous `ℂ`-linear endomorphism of `SchwartzDiscreteRange Γ`. -/
noncomputable def leftTranslateCLM (s : Γ) :
    SchwartzDiscreteRange Γ →L[ℂ] SchwartzDiscreteRange Γ where
  toFun := leftTranslate s; map_add' _ _ := ext fun _ ↦ rfl; map_smul' _ _ := ext fun _ ↦ rfl
  cont := by
    let L : SchwartzDiscreteRange Γ →ₗ[ℝ] SchwartzDiscreteRange Γ :=
      ⟨⟨leftTranslate s, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    refine WithSeminorms.continuous_of_isBounded (withSeminorms (Γ := Γ)) (withSeminorms (Γ := Γ))
      L fun m ↦ ⟨{m}, ⟨(1 + |Real.log ((s : ℝ≥0ˣ) : ℝ)|) ^ m.1, by positivity⟩, fun f ↦ ?_⟩
    rw [Finset.sup_singleton]
    change seminorm m.1 (leftTranslate s f) ≤
      (1 + |Real.log ((s : ℝ≥0ˣ) : ℝ)|) ^ m.1 * seminorm m.1 f
    exact seminorm_leftTranslate_le m.1 s f

variable (Γ) in
/-- Left translation action of `Γ` on `SchwartzDiscreteRange Γ`. -/
noncomputable def leftAction : ContLinAction Γ (SchwartzDiscreteRange Γ) where
  toMonoidHom :=
    { toFun := leftTranslateCLM
      map_one' := by ext f γ; change f ((1 : Γ)⁻¹ * γ) = f γ; simp only [inv_one, one_mul]
      map_mul' := fun s₁ s₂ ↦ by
        ext f γ; change f ((s₁ * s₂)⁻¹ * γ) = f (s₂⁻¹ * (s₁⁻¹ * γ)); rw [mul_inv_rev, mul_assoc] }

/-- Evaluation formula for `SchwartzDiscreteRange.leftAction`. -/
@[simp] theorem leftAction_apply (s : Γ) (f : SchwartzDiscreteRange Γ) (γ : Γ) :
    leftAction Γ s f γ = f (s⁻¹ * γ) := rfl

/-- Exact seminorm bound for `SchwartzDiscreteRange.leftAction`. -/
theorem seminorm_leftAction_le (k : ℕ) (s : Γ) (f : SchwartzDiscreteRange Γ) :
    seminorm k (leftAction Γ s f) ≤ (1 + |Real.log ((s : ℝ≥0ˣ) : ℝ)|) ^ k * seminorm k f :=
  seminorm_leftTranslate_le k s f

/-- Left translation on `SchwartzDiscreteRange Γ` is uniformly continuous on compact subsets. -/
theorem leftAction_isUniformlyContinuousOn_compact {K : Set Γ} (hK : IsCompact K) :
    (leftAction Γ).IsUniformlyContinuousOn K := by
  rw [ContLinAction.isUniformlyContinuousOn_iff_withSeminorms (withSeminorms (Γ := Γ))]; intro m
  have hcont : Continuous (fun s : Γ ↦ (1 + |Real.log ((s : ℝ≥0ˣ) : ℝ)|) ^ m.1) :=
    (continuous_const.add
      (continuous_abs.comp (posRealLogEquiv.continuous.comp continuous_subtype_val))).pow m.1
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨{m}, ⟨max M 0, le_max_right _ _⟩, fun s hs f ↦ ?_⟩
  have hbound : (1 + |Real.log ((s : ℝ≥0ˣ) : ℝ)|) ^ m.1 ≤ max M 0 := by
    have h1 := hM s hs; rw [Real.norm_of_nonneg (by positivity)] at h1
    exact h1.trans (le_max_left M 0)
  change seminorm m.1 (leftAction Γ s f) ≤ max M 0 * (Finset.sup {m} (seminormFamily Γ)) f
  rw [Finset.sup_singleton, seminormFamily_apply]
  exact (seminorm_leftAction_le m.1 s f).trans
    (mul_le_mul_of_nonneg_right hbound (apply_nonneg _ _))

/-- Left translation on `SchwartzDiscreteRange Γ` is strongly continuous when `Γ` is discrete. -/
theorem leftAction_isStronglyContinuous [DiscreteTopology Γ] :
    (leftAction Γ).IsStronglyContinuous := fun _ ↦ continuous_of_discreteTopology

end LeftAction

end SchwartzDiscreteRange

/-- Alias for `SchwartzDiscreteRange.seminormFamily`. -/
noncomputable abbrev schwartzDiscreteSeminormFamily (Γ : Subgroup ℝ≥0ˣ) :
    SeminormFamily ℝ (SchwartzDiscreteRange Γ) (ℕ × ℕ) := SchwartzDiscreteRange.seminormFamily Γ

/-- Alias for `SchwartzDiscreteRange.withSeminorms`. -/
theorem schwartzDiscrete_withSeminorms (Γ : Subgroup ℝ≥0ˣ) :
    WithSeminorms (schwartzDiscreteSeminormFamily Γ) := SchwartzDiscreteRange.withSeminorms

/-- Alias for `SchwartzDiscreteRange.leftAction`. -/
noncomputable abbrev schwartzDiscreteLeftAction (Γ : Subgroup ℝ≥0ˣ) :
    ContLinAction Γ (SchwartzDiscreteRange Γ) := SchwartzDiscreteRange.leftAction Γ

/-! ### Section 4: Unified Schwartz space `SchwartzModuleRange Γ` -/

/-- Unified Schwartz space on any subgroup `Γ ≤ ℝ≥0ˣ`: `SchwartzPosReal` when `Γ = ⊤`, and
`SchwartzDiscreteRange Γ` when `Γ ≠ ⊤`. -/
structure SchwartzModuleRange (Γ : Subgroup ℝ≥0ˣ) where
  /-- The underlying complex-valued function on `Γ`. -/
  toFun : Γ → ℂ
  /-- When `Γ = ⊤`, `toFun` is the restriction of a Schwartz function on `ℝ≥0ˣ`. -/
  isSchwartz' : Γ = ⊤ → ∃ g : SchwartzPosReal, ∀ γ : Γ, toFun γ = g γ
  /-- When `Γ ≠ ⊤`, `toFun` decays faster than every power of `1 + |log γ|`. -/
  decay' : Γ ≠ ⊤ → ∀ k : ℕ, ∃ C : ℝ, ∀ γ : Γ,
    (1 + |Real.log ((γ : ℝ≥0ˣ) : ℝ)|) ^ k * ‖toFun γ‖ ≤ C

namespace SchwartzModuleRange

section Algebraic

variable {Γ : Subgroup ℝ≥0ˣ}

/-- Coerce `f : SchwartzModuleRange Γ` to a function `Γ → ℂ`. -/
instance instFunLike : FunLike (SchwartzModuleRange Γ) Γ ℂ where
  coe f := f.toFun; coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for `SchwartzModuleRange Γ`. -/
@[ext] theorem ext {f g : SchwartzModuleRange Γ} (h : ∀ γ : Γ, f γ = g γ) : f = g :=
  DFunLike.ext f g h

/-- Unique `SchwartzPosReal` witness for `f : SchwartzModuleRange Γ` when `Γ = ⊤`. -/
noncomputable def toPosReal (hΓ : Γ = ⊤) (f : SchwartzModuleRange Γ) : SchwartzPosReal :=
  (f.isSchwartz' hΓ).choose

/-- Evaluation of `toPosReal` matches `f`. -/
theorem toPosReal_apply (hΓ : Γ = ⊤) (f : SchwartzModuleRange Γ) (γ : Γ) :
    f.toPosReal hΓ γ = f γ := ((f.isSchwartz' hΓ).choose_spec γ).symm

/-- Uniqueness of the `SchwartzPosReal` representative when `Γ = ⊤`. -/
theorem toPosReal_eq_of_eq (hΓ : Γ = ⊤) {f : SchwartzModuleRange Γ} {g : SchwartzPosReal}
    (hg : ∀ γ : Γ, f γ = g γ) : f.toPosReal hΓ = g := by
  ext t; have ht : t ∈ Γ := by rw [hΓ]; trivial
  exact (toPosReal_apply hΓ f ⟨t, ht⟩).trans (hg ⟨t, ht⟩)

/-- Construct `SchwartzModuleRange Γ` from `g : SchwartzPosReal` when `Γ = ⊤`. -/
noncomputable def ofPosReal (hΓ : Γ = ⊤) (g : SchwartzPosReal) : SchwartzModuleRange Γ :=
  ⟨fun γ ↦ g γ, fun _ ↦ ⟨g, fun _ ↦ rfl⟩, fun hne ↦ absurd hΓ hne⟩

/-- Evaluation of `ofPosReal`. -/
@[simp] theorem ofPosReal_apply (hΓ : Γ = ⊤) (g : SchwartzPosReal) (γ : Γ) :
    ofPosReal hΓ g γ = g γ := rfl

/-- `toPosReal ∘ ofPosReal = id`. -/
@[simp] theorem toPosReal_ofPosReal (hΓ : Γ = ⊤) (g : SchwartzPosReal) :
    (ofPosReal hΓ g).toPosReal hΓ = g := toPosReal_eq_of_eq hΓ fun _ ↦ rfl

/-- `ofPosReal ∘ toPosReal = id`. -/
@[simp] theorem ofPosReal_toPosReal (hΓ : Γ = ⊤) (f : SchwartzModuleRange Γ) :
    ofPosReal hΓ (f.toPosReal hΓ) = f := ext fun γ ↦ toPosReal_apply hΓ f γ

/-- Convert `f : SchwartzModuleRange Γ` to `SchwartzDiscreteRange Γ` when `Γ ≠ ⊤`. -/
def toDiscrete (hΓ : Γ ≠ ⊤) (f : SchwartzModuleRange Γ) : SchwartzDiscreteRange Γ :=
  ⟨f.toFun, f.decay' hΓ⟩

/-- Convert `g : SchwartzDiscreteRange Γ` to `SchwartzModuleRange Γ` when `Γ ≠ ⊤`. -/
def ofDiscrete (hΓ : Γ ≠ ⊤) (g : SchwartzDiscreteRange Γ) : SchwartzModuleRange Γ :=
  ⟨g.toFun, fun htop ↦ absurd htop hΓ, fun _ ↦ g.decay'⟩

/-- Evaluation of `toDiscrete`. -/
@[simp] theorem toDiscrete_apply (hΓ : Γ ≠ ⊤) (f : SchwartzModuleRange Γ) (γ : Γ) :
    f.toDiscrete hΓ γ = f γ := rfl

/-- Evaluation of `ofDiscrete`. -/
@[simp] theorem ofDiscrete_apply (hΓ : Γ ≠ ⊤) (g : SchwartzDiscreteRange Γ) (γ : Γ) :
    ofDiscrete hΓ g γ = g γ := rfl

/-- `toDiscrete ∘ ofDiscrete = id`. -/
@[simp] theorem toDiscrete_ofDiscrete (hΓ : Γ ≠ ⊤) (g : SchwartzDiscreteRange Γ) :
    (ofDiscrete hΓ g).toDiscrete hΓ = g := rfl

/-- `ofDiscrete ∘ toDiscrete = id`. -/
@[simp] theorem ofDiscrete_toDiscrete (hΓ : Γ ≠ ⊤) (f : SchwartzModuleRange Γ) :
    ofDiscrete hΓ (f.toDiscrete hΓ) = f := rfl

noncomputable instance instZero : Zero (SchwartzModuleRange Γ) :=
  ⟨⟨0, fun _ ↦ ⟨0, fun _ ↦ rfl⟩, fun _ _ ↦ ⟨0, fun _ ↦ by simp⟩⟩⟩

noncomputable instance instAdd : Add (SchwartzModuleRange Γ) :=
  ⟨fun f g ↦ ⟨fun γ ↦ f γ + g γ,
    fun hΓ ↦ ⟨f.toPosReal hΓ + g.toPosReal hΓ, fun γ ↦ by simp only [add_apply, toPosReal_apply]⟩,
    fun hΓ ↦ (f.toDiscrete hΓ + g.toDiscrete hΓ).decay'⟩⟩

noncomputable instance instNeg : Neg (SchwartzModuleRange Γ) :=
  ⟨fun f ↦ ⟨fun γ ↦ -f γ,
    fun hΓ ↦ ⟨-f.toPosReal hΓ, fun γ ↦ by simp only [neg_apply, toPosReal_apply]⟩,
    fun hΓ ↦ (-f.toDiscrete hΓ).decay'⟩⟩

noncomputable instance instSub : Sub (SchwartzModuleRange Γ) :=
  ⟨fun f g ↦ ⟨fun γ ↦ f γ - g γ,
    fun hΓ ↦ ⟨f.toPosReal hΓ - g.toPosReal hΓ, fun γ ↦ by simp only [sub_apply, toPosReal_apply]⟩,
    fun hΓ ↦ (f.toDiscrete hΓ - g.toDiscrete hΓ).decay'⟩⟩

noncomputable instance instSMulReal : SMul ℝ (SchwartzModuleRange Γ) :=
  ⟨fun c f ↦ ⟨fun γ ↦ c • f γ,
    fun hΓ ↦ ⟨c • f.toPosReal hΓ, fun γ ↦ by simp only [smul_apply, toPosReal_apply]⟩,
    fun hΓ ↦ (c • f.toDiscrete hΓ).decay'⟩⟩

noncomputable instance instSMulComplex : SMul ℂ (SchwartzModuleRange Γ) :=
  ⟨fun c f ↦ ⟨fun γ ↦ c • f γ,
    fun hΓ ↦ ⟨c • f.toPosReal hΓ, fun γ ↦ by simp only [smul_apply, toPosReal_apply]⟩,
    fun hΓ ↦ (c • f.toDiscrete hΓ).decay'⟩⟩

noncomputable instance instNSMul : SMul ℕ (SchwartzModuleRange Γ) :=
  ⟨fun n f ↦ ⟨fun γ ↦ n • f γ,
    fun hΓ ↦ ⟨n • f.toPosReal hΓ, fun γ ↦ by simp only [smul_apply, toPosReal_apply]⟩,
    fun hΓ ↦ (n • f.toDiscrete hΓ).decay'⟩⟩

noncomputable instance instZSMul : SMul ℤ (SchwartzModuleRange Γ) :=
  ⟨fun n f ↦ ⟨fun γ ↦ n • f γ,
    fun hΓ ↦ ⟨n • f.toPosReal hΓ, fun γ ↦ by simp only [smul_apply, toPosReal_apply]⟩,
    fun hΓ ↦ (n • f.toDiscrete hΓ).decay'⟩⟩

instance : IsZeroApply (SchwartzModuleRange Γ) where

instance : IsAddApply (SchwartzModuleRange Γ) where

instance : IsNegApply (SchwartzModuleRange Γ) where

instance : IsSubApply (SchwartzModuleRange Γ) where

instance : IsSMulApply ℕ (SchwartzModuleRange Γ) where

instance : IsSMulApply ℤ (SchwartzModuleRange Γ) where

instance : IsSMulApply ℝ (SchwartzModuleRange Γ) where

instance : IsSMulApply ℂ (SchwartzModuleRange Γ) where

/-- Additive commutative group structure on `SchwartzModuleRange Γ`. -/
noncomputable instance instAddCommGroup : AddCommGroup (SchwartzModuleRange Γ) :=
  fast_instance% FunLike.addCommGroup

/-- Real vector space structure on `SchwartzModuleRange Γ`. -/
noncomputable instance instModuleReal : Module ℝ (SchwartzModuleRange Γ) :=
  fast_instance% FunLike.module

/-- Complex vector space structure on `SchwartzModuleRange Γ`. -/
noncomputable instance instModuleComplex : Module ℂ (SchwartzModuleRange Γ) :=
  fast_instance% FunLike.module

/-- Scalar tower compatibility between `ℝ` and `ℂ` on `SchwartzModuleRange Γ`. -/
instance instIsScalarTower : IsScalarTower ℝ ℂ (SchwartzModuleRange Γ) := FunLike.isScalarTower

/-- Additivity of `SchwartzModuleRange.toPosReal`. -/
theorem toPosReal_add (hΓ : Γ = ⊤) (f g : SchwartzModuleRange Γ) :
    (f + g).toPosReal hΓ = f.toPosReal hΓ + g.toPosReal hΓ :=
  toPosReal_eq_of_eq hΓ fun γ ↦ by simp only [add_apply, toPosReal_apply]

/-- Real scalar linearity of `SchwartzModuleRange.toPosReal`. -/
theorem toPosReal_smul_real (hΓ : Γ = ⊤) (c : ℝ) (f : SchwartzModuleRange Γ) :
    (c • f).toPosReal hΓ = c • f.toPosReal hΓ :=
  toPosReal_eq_of_eq hΓ fun γ ↦ by simp only [smul_apply, toPosReal_apply]

/-- Complex scalar linearity of `SchwartzModuleRange.toPosReal`. -/
theorem toPosReal_smul_complex (hΓ : Γ = ⊤) (c : ℂ) (f : SchwartzModuleRange Γ) :
    (c • f).toPosReal hΓ = c • f.toPosReal hΓ :=
  toPosReal_eq_of_eq hΓ fun γ ↦ by simp only [smul_apply, toPosReal_apply]

/-- Linear map `SchwartzModuleRange Γ →ₗ[ℝ] SchwartzPosReal` when `Γ = ⊤`. -/
noncomputable def toPosRealLinearMapReal (hΓ : Γ = ⊤) :
    SchwartzModuleRange Γ →ₗ[ℝ] SchwartzPosReal :=
  ⟨⟨toPosReal hΓ, toPosReal_add hΓ⟩, toPosReal_smul_real hΓ⟩

/-- Linear map `SchwartzModuleRange Γ →ₗ[ℝ] SchwartzDiscreteRange Γ` when `Γ ≠ ⊤`. -/
def toDiscreteLinearMapReal (hΓ : Γ ≠ ⊤) : SchwartzModuleRange Γ →ₗ[ℝ] SchwartzDiscreteRange Γ :=
  ⟨⟨toDiscrete hΓ, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

end Algebraic

/-! #### Seminorms, topology, equivalences, and completeness of `SchwartzModuleRange Γ` -/

section SeminormsAndTopology

variable (Γ : Subgroup ℝ≥0ˣ)

/-- The defining `ℕ × ℕ`-indexed real seminorm family on `SchwartzModuleRange Γ`. -/
noncomputable def seminormFamily : SeminormFamily ℝ (SchwartzModuleRange Γ) (ℕ × ℕ) := by
  classical
  exact if hΓ : Γ = ⊤ then schwartzPosRealSeminormFamily.comp (toPosRealLinearMapReal hΓ)
  else (schwartzDiscreteSeminormFamily Γ).comp (toDiscreteLinearMapReal hΓ)

variable {Γ}

/-- When `Γ = ⊤`, `seminormFamily Γ` agrees with `schwartzPosRealSeminormFamily`. -/
theorem seminormFamily_apply_of_eq_top (hΓ : Γ = ⊤) (m : ℕ × ℕ) (f : SchwartzModuleRange Γ) :
    seminormFamily Γ m f = schwartzPosRealSeminormFamily m (f.toPosReal hΓ) := by
  classical simp only [seminormFamily, dite_eq_left, hΓ]; rfl

/-- When `Γ ≠ ⊤`, `seminormFamily Γ` agrees with `schwartzDiscreteSeminormFamily Γ`. -/
theorem seminormFamily_apply_of_ne_top (hΓ : Γ ≠ ⊤) (m : ℕ × ℕ) (f : SchwartzModuleRange Γ) :
    seminormFamily Γ m f = schwartzDiscreteSeminormFamily Γ m (f.toDiscrete hΓ) := by
  classical simp only [seminormFamily, hΓ, ↓reduceDIte]; rfl

/-- Pointwise values of `f : SchwartzModuleRange Γ` are bounded by the `(0, 0)` seminorm. -/
theorem norm_apply_le_seminorm (f : SchwartzModuleRange Γ) (γ : Γ) :
    ‖f γ‖ ≤ seminormFamily Γ (0, 0) f := by
  by_cases hΓ : Γ = ⊤
  · rw [seminormFamily_apply_of_eq_top hΓ, ← toPosReal_apply hΓ f γ]
    exact SchwartzPosReal.norm_apply_le_seminorm (f.toPosReal hΓ) γ.1
  · rw [seminormFamily_apply_of_ne_top hΓ, SchwartzDiscreteRange.seminormFamily_apply]
    exact SchwartzDiscreteRange.norm_apply_le_seminorm_zero (f.toDiscrete hΓ) γ

/-- Uniform structure on `SchwartzModuleRange Γ` generated by `seminormFamily Γ`. -/
noncomputable instance instUniformSpace : UniformSpace (SchwartzModuleRange Γ) :=
  fast_instance% (seminormFamily Γ).addGroupFilterBasis.uniformSpace

/-- `SchwartzModuleRange Γ` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (SchwartzModuleRange Γ) :=
  (seminormFamily Γ).addGroupFilterBasis.isUniformAddGroup

/-- `SchwartzModuleRange Γ` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (SchwartzModuleRange Γ) :=
  (seminormFamily Γ).addGroupFilterBasis.isTopologicalAddGroup

/-- The topology on `SchwartzModuleRange Γ` is generated by `seminormFamily Γ`. -/
theorem withSeminorms : WithSeminorms (seminormFamily Γ) := ⟨rfl⟩

/-- Scalar multiplication by `ℝ` is jointly continuous on `SchwartzModuleRange Γ`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (SchwartzModuleRange Γ) :=
  withSeminorms.continuousSMul

/-- `SchwartzModuleRange Γ` is a real locally convex topological vector space. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (SchwartzModuleRange Γ) :=
  withSeminorms.toLocallyConvexSpace

/-- `SchwartzModuleRange Γ` is Hausdorff. -/
instance instT2Space : T2Space (SchwartzModuleRange Γ) := by
  have ht1 : T1Space (SchwartzModuleRange Γ) :=
    withSeminorms.T1_of_separating fun f hf ↦ ⟨(0, 0), fun h0 ↦ hf (ext fun γ ↦
      norm_le_zero_iff.mp ((norm_apply_le_seminorm f γ).trans_eq h0))⟩
  exact IsTopologicalAddGroup.t2Space_iff_zero_closed.mpr isClosed_singleton

/-- Canonical uniform equivalence `SchwartzModuleRange Γ ≃ᵤ SchwartzPosReal` when `Γ = ⊤`. -/
noncomputable def uniformEquivPosReal (hΓ : Γ = ⊤) : SchwartzModuleRange Γ ≃ᵤ SchwartzPosReal where
  toFun := toPosReal hΓ; invFun := ofPosReal hΓ
  left_inv := ofPosReal_toPosReal hΓ; right_inv := toPosReal_ofPosReal hΓ
  uniformContinuous_toFun := uniformContinuous_addMonoidHom_of_continuous
    (f := (toPosRealLinearMapReal hΓ).toAddMonoidHom)
    (WithSeminorms.continuous_of_isBounded (withSeminorms (Γ := Γ)) schwartzPosReal_withSeminorms
      (toPosRealLinearMapReal hΓ) fun m ↦ ⟨{m}, 1, fun f ↦ by
        change schwartzPosRealSeminormFamily m (f.toPosReal hΓ) ≤
          (1 : ℝ) * (Finset.sup {m} (seminormFamily Γ)) f
        rw [one_mul, Finset.sup_singleton, seminormFamily_apply_of_eq_top hΓ]⟩)
  uniformContinuous_invFun := by
    let invL : SchwartzPosReal →ₗ[ℝ] SchwartzModuleRange Γ :=
      ⟨⟨ofPosReal hΓ, fun _ _ ↦ ext fun _ ↦ rfl⟩, fun _ _ ↦ ext fun _ ↦ rfl⟩
    exact uniformContinuous_addMonoidHom_of_continuous (f := invL.toAddMonoidHom)
      (WithSeminorms.continuous_of_isBounded schwartzPosReal_withSeminorms (withSeminorms (Γ := Γ))
        invL fun m ↦ ⟨{m}, 1, fun g ↦ by
          change seminormFamily Γ m (ofPosReal hΓ g) ≤
            (1 : ℝ) * (Finset.sup {m} schwartzPosRealSeminormFamily) g
          rw [one_mul, Finset.sup_singleton, seminormFamily_apply_of_eq_top hΓ,
            toPosReal_ofPosReal]⟩)

/-- Uniform equivalence `SchwartzModuleRange Γ ≃ᵤ SchwartzDiscreteRange Γ` when `Γ ≠ ⊤`. -/
noncomputable def uniformEquivDiscrete (hΓ : Γ ≠ ⊤) :
    SchwartzModuleRange Γ ≃ᵤ SchwartzDiscreteRange Γ where
  toFun := toDiscrete hΓ; invFun := ofDiscrete hΓ
  left_inv := ofDiscrete_toDiscrete hΓ; right_inv := toDiscrete_ofDiscrete hΓ
  uniformContinuous_toFun := uniformContinuous_addMonoidHom_of_continuous
    (f := (toDiscreteLinearMapReal hΓ).toAddMonoidHom)
    (WithSeminorms.continuous_of_isBounded (withSeminorms (Γ := Γ))
      (schwartzDiscrete_withSeminorms Γ) (toDiscreteLinearMapReal hΓ) fun m ↦ ⟨{m}, 1, fun f ↦ by
        change schwartzDiscreteSeminormFamily Γ m (f.toDiscrete hΓ) ≤
          (1 : ℝ) * (Finset.sup {m} (seminormFamily Γ)) f
        rw [one_mul, Finset.sup_singleton, seminormFamily_apply_of_ne_top hΓ]⟩)
  uniformContinuous_invFun := by
    let invL : SchwartzDiscreteRange Γ →ₗ[ℝ] SchwartzModuleRange Γ :=
      ⟨⟨ofDiscrete hΓ, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    exact uniformContinuous_addMonoidHom_of_continuous (f := invL.toAddMonoidHom)
      (WithSeminorms.continuous_of_isBounded (schwartzDiscrete_withSeminorms Γ)
        (withSeminorms (Γ := Γ)) invL fun m ↦ ⟨{m}, 1, fun g ↦ by
          change seminormFamily Γ m (ofDiscrete hΓ g) ≤
            (1 : ℝ) * (Finset.sup {m} (schwartzDiscreteSeminormFamily Γ)) g
          rw [one_mul, Finset.sup_singleton, seminormFamily_apply_of_ne_top hΓ]; rfl⟩)

/-- Continuous `ℂ`-linear equivalence `SchwartzModuleRange Γ ≃L[ℂ] SchwartzPosReal` (`Γ = ⊤`). -/
noncomputable def equivPosReal (hΓ : Γ = ⊤) : SchwartzModuleRange Γ ≃L[ℂ] SchwartzPosReal where
  toFun := toPosReal hΓ; invFun := ofPosReal hΓ
  left_inv := ofPosReal_toPosReal hΓ; right_inv := toPosReal_ofPosReal hΓ
  map_add' := toPosReal_add hΓ; map_smul' := toPosReal_smul_complex hΓ
  continuous_toFun := (uniformEquivPosReal hΓ).continuous
  continuous_invFun := (uniformEquivPosReal hΓ).symm.continuous

/-- Evaluation of `equivPosReal`. -/
theorem equivPosReal_apply (hΓ : Γ = ⊤) (f : SchwartzModuleRange Γ) (γ : Γ) :
    equivPosReal hΓ f γ = f γ := toPosReal_apply hΓ f γ

/-- Evaluation of `(equivPosReal hΓ).symm`. -/
@[simp] theorem equivPosReal_symm_apply (hΓ : Γ = ⊤) (g : SchwartzPosReal) (γ : Γ) :
    (equivPosReal hΓ).symm g γ = g γ := rfl

/-- Continuous `ℂ`-linear equivalence `SchwartzModuleRange Γ ≃L[ℂ] 𝓢(ℝ, ℂ)` when `Γ = ⊤`. -/
noncomputable def equivSchwartzMap (hΓ : Γ = ⊤) : SchwartzModuleRange Γ ≃L[ℂ] 𝓢(ℝ, ℂ) :=
  (equivPosReal hΓ).trans schwartzPosRealEquiv

/-- Evaluation of `equivSchwartzMap`. -/
theorem equivSchwartzMap_apply (hΓ : Γ = ⊤) (f : SchwartzModuleRange Γ) (γ : Γ) :
    equivSchwartzMap hΓ f (posRealLogEquiv γ.1) = f γ := toPosReal_apply hΓ f γ

/-- Continuous `ℂ`-linear equivalence `SchwartzModuleRange Γ ≃L[ℂ] SchwartzDiscreteRange Γ`. -/
noncomputable def equivDiscrete (hΓ : Γ ≠ ⊤) :
    SchwartzModuleRange Γ ≃L[ℂ] SchwartzDiscreteRange Γ where
  toFun := toDiscrete hΓ; invFun := ofDiscrete hΓ
  left_inv := ofDiscrete_toDiscrete hΓ; right_inv := toDiscrete_ofDiscrete hΓ
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  continuous_toFun := (uniformEquivDiscrete hΓ).continuous
  continuous_invFun := (uniformEquivDiscrete hΓ).symm.continuous

/-- Evaluation of `equivDiscrete`. -/
@[simp] theorem equivDiscrete_apply (hΓ : Γ ≠ ⊤) (f : SchwartzModuleRange Γ) (γ : Γ) :
    equivDiscrete hΓ f γ = f γ := rfl

/-- Evaluation of `(equivDiscrete hΓ).symm`. -/
@[simp] theorem equivDiscrete_symm_apply (hΓ : Γ ≠ ⊤) (g : SchwartzDiscreteRange Γ) (γ : Γ) :
    (equivDiscrete hΓ).symm g γ = g γ := rfl

/-- Scalar multiplication by `ℂ` is jointly continuous on `SchwartzModuleRange Γ`. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (SchwartzModuleRange Γ) := by
  by_cases hΓ : Γ = ⊤
  · refine ⟨?_⟩
    have h2 : Continuous (fun p : ℂ × SchwartzModuleRange Γ ↦
        (equivPosReal hΓ).symm (p.1 • equivPosReal hΓ p.2)) :=
      (equivPosReal hΓ).symm.continuous.comp
        (continuous_fst.smul ((equivPosReal hΓ).continuous.comp continuous_snd))
    convert h2 using 1; funext ⟨c, f⟩; rw [← map_smul, ContinuousLinearEquiv.symm_apply_apply]
  · refine ⟨?_⟩
    have h2 : Continuous (fun p : ℂ × SchwartzModuleRange Γ ↦
        (equivDiscrete hΓ).symm (p.1 • equivDiscrete hΓ p.2)) :=
      (equivDiscrete hΓ).symm.continuous.comp
        (continuous_fst.smul ((equivDiscrete hΓ).continuous.comp continuous_snd))
    convert h2 using 1; funext ⟨c, f⟩; rw [← map_smul, ContinuousLinearEquiv.symm_apply_apply]

/-- `SchwartzModuleRange Γ` is a complete uniform space for every subgroup `Γ ≤ ℝ≥0ˣ`. -/
instance instCompleteSpace : CompleteSpace (SchwartzModuleRange Γ) := by
  by_cases hΓ : Γ = ⊤
  · exact (uniformEquivPosReal hΓ).completeSpace_iff.mpr inferInstance
  · exact (uniformEquivDiscrete hΓ).completeSpace_iff.mpr inferInstance

/-- Every element of `SchwartzModuleRange Γ` is continuous on `Γ` when `Γ` is closed. -/
theorem continuous_of_isClosed (hΓ : IsClosed (Γ : Set ℝ≥0ˣ)) (f : SchwartzModuleRange Γ) :
    Continuous f := by
  rcases isClosed_subgroup_posReal_eq_top_or_discrete Γ hΓ with htop | hdisc
  · have heq : (f : Γ → ℂ) = (fun t : ℝ≥0ˣ ↦ f.toPosReal htop t) ∘ Subtype.val :=
      funext fun γ ↦ (toPosReal_apply htop f γ).symm
    rw [heq]; exact (map_continuous (f.toPosReal htop)).comp continuous_subtype_val
  · exact continuous_of_discreteTopology

end SeminormsAndTopology

/-! #### Left translation action on `SchwartzModuleRange Γ` -/

section LeftAction

variable {Γ : Subgroup ℝ≥0ˣ}

/-- Left translation `(leftTranslate s f) γ = f (s⁻¹ * γ)` on `SchwartzModuleRange Γ`. -/
noncomputable def leftTranslate (s : Γ) (f : SchwartzModuleRange Γ) : SchwartzModuleRange Γ where
  toFun γ := f (s⁻¹ * γ)
  isSchwartz' hΓ :=
    ⟨schwartzPosRealLeftAction s.1 (f.toPosReal hΓ), fun γ ↦ by
      simp only [schwartzPosRealLeftAction_apply]
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using
        (toPosReal_apply hΓ f (s⁻¹ * γ)).symm⟩
  decay' hΓ := (SchwartzDiscreteRange.leftTranslate s (f.toDiscrete hΓ)).decay'

/-- Evaluation formula for `SchwartzModuleRange.leftTranslate`. -/
@[simp] theorem leftTranslate_apply (s : Γ) (f : SchwartzModuleRange Γ) (γ : Γ) :
    leftTranslate s f γ = f (s⁻¹ * γ) := rfl

/-- Explicit seminorm bound for left translation on `SchwartzModuleRange Γ`. -/
theorem seminormFamily_leftTranslate_le (m : ℕ × ℕ) (s : Γ) (f : SchwartzModuleRange Γ) :
    seminormFamily Γ m (leftTranslate s f) ≤
      (1 + |Real.log ((s : ℝ≥0ˣ) : ℝ)|) ^ m.1 * 2 ^ m.1 *
        (Finset.Iic m).sup (seminormFamily Γ) f := by
  by_cases hΓ : Γ = ⊤
  · rw [seminormFamily_apply_of_eq_top hΓ]
    have hrep : (leftTranslate s f).toPosReal hΓ =
        schwartzPosRealLeftAction s.1 (f.toPosReal hΓ) :=
      toPosReal_eq_of_eq hΓ fun γ ↦ by
        simp only [leftTranslate_apply, schwartzPosRealLeftAction_apply]
        simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using
          (toPosReal_apply hΓ f (s⁻¹ * γ)).symm
    rw [hrep]
    have hsup : (Finset.Iic m).sup schwartzPosRealSeminormFamily (f.toPosReal hΓ) =
        (Finset.Iic m).sup (seminormFamily Γ) f := by
      simp only [Seminorm.finset_sup_apply]; congr 1
      refine Finset.sup_congr rfl fun j _ ↦
        Subtype.ext (seminormFamily_apply_of_eq_top hΓ j f).symm
    rw [← hsup]; exact schwartzPosRealSeminormFamily_leftAction_le m s.1 (f.toPosReal hΓ)
  · rw [seminormFamily_apply_of_ne_top hΓ]
    have h1 := SchwartzDiscreteRange.seminorm_leftTranslate_le m.1 s (f.toDiscrete hΓ)
    have h2 : schwartzDiscreteSeminormFamily Γ m (f.toDiscrete hΓ) ≤
        (Finset.Iic m).sup (seminormFamily Γ) f := by
      rw [← seminormFamily_apply_of_ne_top hΓ m f]
      exact Seminorm.le_def.mp (Finset.le_sup (Finset.mem_Iic.mpr le_rfl)) f
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ m.1 := one_le_pow₀ (by norm_num)
    calc schwartzDiscreteSeminormFamily Γ m ((leftTranslate s f).toDiscrete hΓ)
        ≤ (1 + |Real.log ((s : ℝ≥0ˣ) : ℝ)|) ^ m.1 *
            schwartzDiscreteSeminormFamily Γ m (f.toDiscrete hΓ) := h1
      _ ≤ (1 + |Real.log ((s : ℝ≥0ˣ) : ℝ)|) ^ m.1 *
            (2 ^ m.1 * (Finset.Iic m).sup (seminormFamily Γ) f) :=
          mul_le_mul_of_nonneg_left ((h2.trans_eq (one_mul _).symm).trans
            (mul_le_mul_of_nonneg_right hpow (apply_nonneg _ _))) (by positivity)
      _ = (1 + |Real.log ((s : ℝ≥0ˣ) : ℝ)|) ^ m.1 * 2 ^ m.1 *
            (Finset.Iic m).sup (seminormFamily Γ) f := by ring

/-- Left translation as a continuous `ℂ`-linear endomorphism of `SchwartzModuleRange Γ`. -/
noncomputable def leftTranslateCLM (s : Γ) :
    SchwartzModuleRange Γ →L[ℂ] SchwartzModuleRange Γ where
  toFun := leftTranslate s; map_add' _ _ := ext fun _ ↦ rfl; map_smul' _ _ := ext fun _ ↦ rfl
  cont := by
    let L : SchwartzModuleRange Γ →ₗ[ℝ] SchwartzModuleRange Γ :=
      ⟨⟨leftTranslate s, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    refine WithSeminorms.continuous_of_isBounded (withSeminorms (Γ := Γ)) (withSeminorms (Γ := Γ))
      L fun m ↦ ⟨Finset.Iic m,
        ⟨(1 + |Real.log ((s : ℝ≥0ˣ) : ℝ)|) ^ m.1 * 2 ^ m.1, by positivity⟩,
        fun f ↦ seminormFamily_leftTranslate_le m s f⟩

variable (Γ) in
/-- Left translation action of `Γ` on `SchwartzModuleRange Γ`. -/
noncomputable def leftAction : ContLinAction Γ (SchwartzModuleRange Γ) where
  toMonoidHom :=
    { toFun := leftTranslateCLM
      map_one' := by ext f γ; change f ((1 : Γ)⁻¹ * γ) = f γ; simp only [inv_one, one_mul]
      map_mul' := fun s₁ s₂ ↦ by
        ext f γ; change f ((s₁ * s₂)⁻¹ * γ) = f (s₂⁻¹ * (s₁⁻¹ * γ)); rw [mul_inv_rev, mul_assoc] }

/-- Evaluation formula for `SchwartzModuleRange.leftAction`. -/
@[simp] theorem leftAction_apply (s : Γ) (f : SchwartzModuleRange Γ) (γ : Γ) :
    leftAction Γ s f γ = f (s⁻¹ * γ) := rfl

/-- Explicit seminorm bound for `SchwartzModuleRange.leftAction`. -/
theorem seminormFamily_leftAction_le (m : ℕ × ℕ) (s : Γ) (f : SchwartzModuleRange Γ) :
    seminormFamily Γ m (leftAction Γ s f) ≤
      (1 + |Real.log ((s : ℝ≥0ˣ) : ℝ)|) ^ m.1 * 2 ^ m.1 *
        (Finset.Iic m).sup (seminormFamily Γ) f :=
  seminormFamily_leftTranslate_le m s f

/-- Left translation on `SchwartzModuleRange Γ` is uniformly continuous on compact subsets. -/
theorem leftAction_isUniformlyContinuousOn_compact {K : Set Γ} (hK : IsCompact K) :
    (leftAction Γ).IsUniformlyContinuousOn K := by
  rw [ContLinAction.isUniformlyContinuousOn_iff_withSeminorms (withSeminorms (Γ := Γ))]; intro m
  have hcont : Continuous (fun s : Γ ↦ (1 + |Real.log ((s : ℝ≥0ˣ) : ℝ)|) ^ m.1 * 2 ^ m.1) :=
    ((continuous_const.add
      (continuous_abs.comp (posRealLogEquiv.continuous.comp continuous_subtype_val))).pow m.1).mul
      continuous_const
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨Finset.Iic m, ⟨max M 0, le_max_right _ _⟩, fun s hs f ↦ ?_⟩
  have hbound : (1 + |Real.log ((s : ℝ≥0ˣ) : ℝ)|) ^ m.1 * 2 ^ m.1 ≤ max M 0 := by
    have h1 := hM s hs; rw [Real.norm_of_nonneg (by positivity)] at h1
    exact h1.trans (le_max_left M 0)
  exact (seminormFamily_leftAction_le m s f).trans
    (mul_le_mul_of_nonneg_right hbound (apply_nonneg _ _))

/-- Left translation on `SchwartzModuleRange Γ` is strongly continuous when `Γ` is closed. -/
theorem leftAction_isStronglyContinuous (hΓ : IsClosed (Γ : Set ℝ≥0ˣ)) :
    (leftAction Γ).IsStronglyContinuous := by
  rcases isClosed_subgroup_posReal_eq_top_or_discrete Γ hΓ with htop | hdisc
  · intro f
    have hfun : (fun s : Γ ↦ leftAction Γ s f) =
        fun s : Γ ↦ (equivPosReal htop).symm
          (schwartzPosRealLeftAction s.1 (equivPosReal htop f)) := by
      funext s; ext γ
      simp only [leftAction_apply, equivPosReal_symm_apply, schwartzPosRealLeftAction_apply]
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using
        (equivPosReal_apply htop f (s⁻¹ * γ)).symm
    rw [hfun]
    exact (equivPosReal htop).symm.continuous.comp
      ((schwartzPosRealLeftAction_isStronglyContinuous (equivPosReal htop f)).comp
        continuous_subtype_val)
  · intro _; exact continuous_of_discreteTopology

end LeftAction

end SchwartzModuleRange

/-- Alias for `SchwartzModuleRange.seminormFamily`. -/
noncomputable abbrev schwartzModuleRangeSeminormFamily (Γ : Subgroup ℝ≥0ˣ) :
    SeminormFamily ℝ (SchwartzModuleRange Γ) (ℕ × ℕ) := SchwartzModuleRange.seminormFamily Γ

/-- Alias for `SchwartzModuleRange.withSeminorms`. -/
theorem schwartzModuleRange_withSeminorms (Γ : Subgroup ℝ≥0ˣ) :
    WithSeminorms (schwartzModuleRangeSeminormFamily Γ) := SchwartzModuleRange.withSeminorms

/-- Alias for `SchwartzModuleRange.leftAction`. -/
noncomputable abbrev schwartzModuleRangeLeftAction (Γ : Subgroup ℝ≥0ˣ) :
    ContLinAction Γ (SchwartzModuleRange Γ) := SchwartzModuleRange.leftAction Γ

end SchwartzBruhat
