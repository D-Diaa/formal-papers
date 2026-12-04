module

public import PaperLib.AlgebraicTopology.Homotopy.CofiberSequence.Defs

import PaperLib.AlgebraicTopology.Homotopy.Basic

/-!
# Iterated Cofiber Equivalence `C_* i_f ≃_* Σ(X, x₀)`

Iterating the reduced mapping cone along the target inclusion `i_f = ReducedMappingCone.mkBase f hf`
yields an explicit pointed homotopy equivalence
`TauCeti.ReducedMappingCone.iteratedCofiberEquiv : C_* i_f ≃_* Σ(X, x₀)` whose forward map
`iteratedCofiberToFun f hf` collapses the cone on `Y` to the basepoint and extends
`ReducedMappingCone.pinch f hf` strictly along `mkBase (mkBase f hf) _`.

## Main declarations

* `TauCeti.ReducedMappingCone.iteratedCofiberToFun`,
  `TauCeti.ReducedMappingCone.iteratedCofiberInvFun`: forward collapse map
  `C_* i_f → Σ(X, x₀)` and explicit pointed-homotopy inverse `Σ(X, x₀) → C_* i_f`.
* `TauCeti.ReducedMappingCone.iteratedCofiberEquiv`,
  `TauCeti.ReducedMappingCone.iteratedCofiberEquiv_toFun_comp_mkBase`: pointed homotopy
  equivalence `C_* i_f ≃_* Σ(X, x₀)` strictly extending `pinch f hf`.
-/

public section

noncomputable section

open Set Topology unitInterval

namespace TauCeti

namespace ReducedMappingCone

section IteratedCofiber
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}

/-- Forward map `Ψ^f : C(C_* (mkBase f hf), ReducedSuspension X x₀)` collapsing the cone `I × Y` to
`ReducedSuspension.basepoint x₀` and acting as `pinch f hf` on `ReducedMappingCone f hf`. -/
def iteratedCofiberToFun (f : C(X, Y)) (hf : f x₀ = y₀) :
    C(ReducedMappingCone (mkBase f hf) (mkBase_basepoint f hf), ReducedSuspension X x₀) :=
  lift (hf := mkBase_basepoint f hf) (ContinuousMap.const (I × Y) (ReducedSuspension.basepoint x₀))
    (pinch f hf)
    (fun y ↦ (ContinuousMap.const_apply _ (0, y)).trans (pinch_basepoint f hf).symm)
    (fun y ↦ (ContinuousMap.const_apply _ (1, y)).trans (pinch_mkBase f hf y).symm)
    (fun u ↦ (ContinuousMap.const_apply _ (u, y₀)).trans (pinch_basepoint f hf).symm)

/-- Definitional unfolding of `iteratedCofiberToFun f hf`. -/
theorem iteratedCofiberToFun_def (f : C(X, Y)) (hf : f x₀ = y₀) :
    iteratedCofiberToFun f hf = lift (hf := mkBase_basepoint f hf)
      (ContinuousMap.const (I × Y) (ReducedSuspension.basepoint x₀)) (pinch f hf)
      (fun y ↦ (ContinuousMap.const_apply _ (0, y)).trans (pinch_basepoint f hf).symm)
      (fun y ↦ (ContinuousMap.const_apply _ (1, y)).trans (pinch_mkBase f hf y).symm)
      (fun u ↦ (ContinuousMap.const_apply _ (u, y₀)).trans (pinch_basepoint f hf).symm) := by
  rw [iteratedCofiberToFun]

/-- `iteratedCofiberToFun f hf` collapses the outer cylinder `mkCyl` to `basepoint x₀`. -/
@[simp, grind =] theorem iteratedCofiberToFun_mkCyl (f : C(X, Y)) (hf : f x₀ = y₀) (p : I × Y) :
    iteratedCofiberToFun f hf (mkCyl (mkBase f hf) (mkBase_basepoint f hf) p) =
      ReducedSuspension.basepoint x₀ := by
  rw [iteratedCofiberToFun_def, lift_mkCyl, ContinuousMap.const_apply]

/-- On `mkBase (mkBase f hf) _ c`, `iteratedCofiberToFun f hf` reduces to `pinch f hf c`. -/
@[simp, grind =] theorem iteratedCofiberToFun_mkBase (f : C(X, Y)) (hf : f x₀ = y₀)
    (c : ReducedMappingCone f hf) :
    iteratedCofiberToFun f hf (mkBase (mkBase f hf) (mkBase_basepoint f hf) c) =
      pinch f hf c := by
  rw [iteratedCofiberToFun_def, lift_mkBase]

/-- `iteratedCofiberToFun f hf` preserves the basepoint. -/
@[simp, grind =] theorem iteratedCofiberToFun_basepoint (f : C(X, Y)) (hf : f x₀ = y₀) :
    iteratedCofiberToFun f hf (basepoint (mkBase f hf) (mkBase_basepoint f hf)) =
      ReducedSuspension.basepoint x₀ := by
  rw [iteratedCofiberToFun_def, lift_basepoint, pinch_basepoint]

/-- `iteratedCofiberToFun f hf` extends `pinch f hf` strictly along `mkBase (mkBase f hf) _`. -/
@[simp, grind =] theorem iteratedCofiberToFun_comp_mkBase (f : C(X, Y)) (hf : f x₀ = y₀) :
    (iteratedCofiberToFun f hf).comp (mkBase (mkBase f hf) (mkBase_basepoint f hf)) =
      pinch f hf :=
  ContinuousMap.ext fun c ↦ iteratedCofiberToFun_mkBase f hf c

private def iteratedCofiberInvCyl (f : C(X, Y)) (hf : f x₀ = y₀) :
    C(I × X, ReducedMappingCone (mkBase f hf) (mkBase_basepoint f hf)) := by
  classical
  exact
    ⟨fun p ↦
      if (p.1 : ℝ) ≤ 1 / 2 then
        mkBase (mkBase f hf) (mkBase_basepoint f hf)
          (mkCyl f hf (firstHalf p.1, p.2))
      else
        mkCyl (mkBase f hf) (mkBase_basepoint f hf)
          (firstHalf (σ p.1), f p.2),
      Continuous.if_le
        ((mkBase (mkBase f hf) (mkBase_basepoint f hf)).continuous.comp
          ((mkCyl f hf).continuous.comp
            ((continuous_firstHalf.comp continuous_fst).prodMk continuous_snd)))
        ((mkCyl (mkBase f hf) (mkBase_basepoint f hf)).continuous.comp
          (((continuous_firstHalf.comp continuous_symm).comp continuous_fst).prodMk
            (f.continuous.comp continuous_snd)))
        (continuous_subtype_val.comp continuous_fst) continuous_const
        fun p hp ↦ by
          have hsymm : 1 / 2 ≤ ((σ p.1 : I) : ℝ) := by rw [coe_symm_eq, hp]; norm_num
          rw [firstHalf_of_ge_half hp.symm.le, firstHalf_of_ge_half hsymm, mkCyl_one, mkCyl_one]⟩

/-- Pointed-homotopy inverse `Ξ^f : C(ReducedSuspension X x₀, C_* (mkBase f hf))` sending
`q_{Σ X}(t, x)` to `mkBase _ (mkCyl f hf (2t, x))` on `[0, 1 / 2]` and to
`mkCyl _ (2 - 2t, f x)` on `[1 / 2, 1]`. -/
def iteratedCofiberInvFun (f : C(X, Y)) (hf : f x₀ = y₀) :
    C(ReducedSuspension X x₀, ReducedMappingCone (mkBase f hf) (mkBase_basepoint f hf)) :=
  ReducedSuspension.lift (x₀ := x₀) (iteratedCofiberInvCyl f hf)
    (basepoint (mkBase f hf) (mkBase_basepoint f hf))
    (fun x ↦ by
      change (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2) h,
        firstHalf_zero, mkCyl_zero, mkBase_basepoint])
    (fun x ↦ by
      change (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num : ¬ (((1 : I) : ℝ) ≤ 1 / 2)),
        symm_one, firstHalf_zero, mkCyl_zero])
    (fun t ↦ by
      change (if (t : ℝ) ≤ 1 / 2 then _ else _) = _
      split_ifs
      · rw [mkCyl_basepoint, mkBase_basepoint]
      · rw [hf, mkCyl_basepoint])

/-- `iteratedCofiberInvFun f hf` preserves the basepoint. -/
@[simp, grind =] theorem iteratedCofiberInvFun_basepoint (f : C(X, Y)) (hf : f x₀ = y₀) :
    iteratedCofiberInvFun f hf (ReducedSuspension.basepoint x₀) =
      basepoint (mkBase f hf) (mkBase_basepoint f hf) := by
  rw [iteratedCofiberInvFun, ReducedSuspension.lift_basepoint]

/-- Lower-half evaluation (`t ≤ 1/2`) of `iteratedCofiberInvFun f hf` on `ReducedSuspension.mk`. -/
theorem iteratedCofiberInvFun_mk_of_le (f : C(X, Y)) (hf : f x₀ = y₀)
    {t : I} (ht : (t : ℝ) ≤ 1 / 2) (x : X) :
    iteratedCofiberInvFun f hf (ReducedSuspension.mk x₀ (t, x)) =
      mkBase (mkBase f hf) (mkBase_basepoint f hf)
        (mkCyl f hf (projIcc 0 1 zero_le_one (2 * (t : ℝ)), x)) := by
  rw [iteratedCofiberInvFun, ReducedSuspension.lift_mk]
  change (if (t : ℝ) ≤ 1 / 2 then _ else _) = _
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, firstHalf_def]

/-- Upper-half evaluation (`¬ t ≤ 1/2`) of `iteratedCofiberInvFun f hf` on
`ReducedSuspension.mk`. -/
theorem iteratedCofiberInvFun_mk_of_not_le (f : C(X, Y)) (hf : f x₀ = y₀)
    {t : I} (ht : ¬ (t : ℝ) ≤ 1 / 2) (x : X) :
    iteratedCofiberInvFun f hf (ReducedSuspension.mk x₀ (t, x)) =
      mkCyl (mkBase f hf) (mkBase_basepoint f hf)
        (projIcc 0 1 zero_le_one (2 - 2 * (t : ℝ)), f x) := by
  rw [iteratedCofiberInvFun, ReducedSuspension.lift_mk]
  change (if (t : ℝ) ≤ 1 / 2 then _ else _) = _
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht, firstHalf_def, coe_symm_eq]
  refine congrArg (fun r : ℝ ↦ mkCyl _ _ (projIcc 0 1 zero_le_one r, f x)) (by ring)

/-- Explicit piecewise formula for `iteratedCofiberInvFun f hf` on `ReducedSuspension.mk`. -/
theorem iteratedCofiberInvFun_def (f : C(X, Y)) (hf : f x₀ = y₀) (t : I) (x : X) :
    iteratedCofiberInvFun f hf (ReducedSuspension.mk x₀ (t, x)) =
      if (t : ℝ) ≤ 1 / 2 then
        mkBase (mkBase f hf) (mkBase_basepoint f hf)
          (mkCyl f hf (projIcc 0 1 zero_le_one (2 * (t : ℝ)), x))
      else
        mkCyl (mkBase f hf) (mkBase_basepoint f hf)
          (projIcc 0 1 zero_le_one (2 - 2 * (t : ℝ)), f x) := by
  split_ifs with ht
  · exact iteratedCofiberInvFun_mk_of_le f hf ht x
  · exact iteratedCofiberInvFun_mk_of_not_le f hf ht x

private theorem iteratedCofiberToFun_invFun_mk (f : C(X, Y)) (hf : f x₀ = y₀) (t : I) (x : X) :
    iteratedCofiberToFun f hf (iteratedCofiberInvFun f hf (ReducedSuspension.mk x₀ (t, x))) =
      ReducedSuspension.mk x₀ (firstHalf t, x) := by
  rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
  · rw [iteratedCofiberInvFun_mk_of_le f hf ht, iteratedCofiberToFun_mkBase, pinch_mkCyl,
      firstHalf_def]
  · rw [iteratedCofiberInvFun_mk_of_not_le f hf (not_le.mpr ht), iteratedCofiberToFun_mkCyl,
      firstHalf_of_ge_half ht.le, ReducedSuspension.mk_one]

private theorem iteratedCofiber_right_inv (f : C(X, Y)) (hf : f x₀ = y₀) :
    ((iteratedCofiberToFun f hf).comp (iteratedCofiberInvFun f hf)).HomotopicRel
      (ContinuousMap.id (ReducedSuspension X x₀)) {ReducedSuspension.basepoint x₀} := by
  let K : C(I × (I × X), ReducedSuspension X x₀) :=
    ⟨fun sp ↦ ReducedSuspension.mk x₀
        (projIcc 0 1 zero_le_one ((2 - (sp.1 : ℝ)) * (sp.2.1 : ℝ)), sp.2.2),
      (ReducedSuspension.mk x₀).continuous.comp
        ((by fun_prop : Continuous fun sp : I × (I × X) ↦
          projIcc 0 1 zero_le_one ((2 - (sp.1 : ℝ)) * (sp.2.1 : ℝ))).prodMk
          (continuous_snd.comp continuous_snd))⟩
  have hK0 (s : I) (x : X) :
      K (s, (0, x)) = ContinuousMap.const I (ReducedSuspension.basepoint x₀) s := by
    change ReducedSuspension.mk x₀ (projIcc 0 1 zero_le_one ((2 - (s : ℝ)) * (0 : ℝ)), x) = _
    have h0 : projIcc 0 1 zero_le_one ((2 - (s : ℝ)) * (0 : ℝ)) = (0 : I) :=
      Subtype.ext (by simp)
    rw [h0, ReducedSuspension.mk_zero, ContinuousMap.const_apply]
  have hK1 (s : I) (x : X) :
      K (s, (1, x)) = ContinuousMap.const I (ReducedSuspension.basepoint x₀) s := by
    change ReducedSuspension.mk x₀ (projIcc 0 1 zero_le_one ((2 - (s : ℝ)) * (1 : ℝ)), x) = _
    have h1 : projIcc 0 1 zero_le_one ((2 - (s : ℝ)) * (1 : ℝ)) = (1 : I) := by
      apply Subtype.ext
      rw [coe_projIcc, Set.Icc.coe_one, min_eq_left (by linarith [s.2.2]), max_eq_right zero_le_one]
    rw [h1, ReducedSuspension.mk_one, ContinuousMap.const_apply]
  have hKx (s t : I) :
      K (s, (t, x₀)) = ContinuousMap.const I (ReducedSuspension.basepoint x₀) s :=
    (ReducedSuspension.mk_basepoint x₀ _).trans (ContinuousMap.const_apply _ s).symm
  refine ⟨{
    toContinuousMap := ReducedSuspension.liftProd (x₀ := x₀) K
      (ContinuousMap.const I (ReducedSuspension.basepoint x₀)) hK0 hK1 hKx
    map_zero_left c := by
      induction c with
      | hmk p =>
        rcases p with ⟨t, x⟩
        change ReducedSuspension.liftProd (x₀ := x₀) K _ hK0 hK1 hKx
            (0, ReducedSuspension.mk x₀ (t, x)) =
          iteratedCofiberToFun f hf (iteratedCofiberInvFun f hf (ReducedSuspension.mk x₀ (t, x)))
        rw [ReducedSuspension.liftProd_mk, iteratedCofiberToFun_invFun_mk, firstHalf_def]
        change ReducedSuspension.mk x₀ (projIcc 0 1 zero_le_one ((2 - ((0 : I) : ℝ)) * (t : ℝ)), x)
          = _
        rw [Set.Icc.coe_zero, sub_zero]
    map_one_left c := by
      induction c with
      | hmk p =>
        rcases p with ⟨t, x⟩
        change ReducedSuspension.liftProd (x₀ := x₀) K _ hK0 hK1 hKx
            (1, ReducedSuspension.mk x₀ (t, x)) = ReducedSuspension.mk x₀ (t, x)
        rw [ReducedSuspension.liftProd_mk]
        refine congrArg (fun u : I ↦ ReducedSuspension.mk x₀ (u, x)) (Subtype.ext ?_)
        rw [coe_projIcc, Set.Icc.coe_one, show (2 - (1 : ℝ)) * (t : ℝ) = (t : ℝ) by ring,
          min_eq_right t.2.2, max_eq_right t.2.1]
    prop' s c hc := by
      rw [mem_singleton_iff.mp hc]
      change ReducedSuspension.liftProd (x₀ := x₀) K _ hK0 hK1 hKx
          (s, ReducedSuspension.basepoint x₀) =
        iteratedCofiberToFun f hf (iteratedCofiberInvFun f hf (ReducedSuspension.basepoint x₀))
      rw [ReducedSuspension.liftProd_basepoint, ContinuousMap.const_apply,
        iteratedCofiberInvFun_basepoint, iteratedCofiberToFun_basepoint] }⟩

private def coneDeformScale₁ : C(I × (I × X), I) :=
  ⟨fun sp ↦ projIcc 0 1 zero_le_one ((2 - (sp.1 : ℝ)) * (sp.2.1 : ℝ)), by fun_prop⟩

private def coneDeformScale₂ : C(I × (I × X), I) :=
  ⟨fun sp ↦ projIcc 0 1 zero_le_one (2 * (1 - (sp.2.1 : ℝ)) + (sp.1 : ℝ)), by fun_prop⟩

private def coneCylDeform (f : C(X, Y)) (hf : f x₀ = y₀) :
    C(I × (I × X), ReducedMappingCone (mkBase f hf) (mkBase_basepoint f hf)) := by
  classical
  exact
    ⟨fun sp ↦
      if (2 - (sp.1 : ℝ)) * (sp.2.1 : ℝ) ≤ 1 then
        mkBase (mkBase f hf) (mkBase_basepoint f hf) (mkCyl f hf (coneDeformScale₁ sp, sp.2.2))
      else
        mkCyl (mkBase f hf) (mkBase_basepoint f hf) (coneDeformScale₂ sp, f sp.2.2),
      Continuous.if_le
        ((mkBase (mkBase f hf) (mkBase_basepoint f hf)).continuous.comp
          ((mkCyl f hf).continuous.comp (coneDeformScale₁.continuous.prodMk
            (continuous_snd.comp continuous_snd))))
        ((mkCyl (mkBase f hf) (mkBase_basepoint f hf)).continuous.comp
          (coneDeformScale₂.continuous.prodMk
            (f.continuous.comp (continuous_snd.comp continuous_snd))))
        (by fun_prop) continuous_const
        fun sp hsp ↦ by
          have hφ₁ : coneDeformScale₁ sp = 1 := Subtype.ext (by simp [coneDeformScale₁, hsp])
          have hφ₂ : coneDeformScale₂ sp = 1 := by
            apply Subtype.ext
            change (projIcc 0 1 zero_le_one (2 * (1 - (sp.2.1 : ℝ)) + (sp.1 : ℝ)) : ℝ) = 1
            rw [coe_projIcc]
            have hge : 1 ≤ 2 * (1 - (sp.2.1 : ℝ)) + (sp.1 : ℝ) := by
              nlinarith [sp.1.2.1, sp.1.2.2, sp.2.1.2.1, sp.2.1.2.2, hsp]
            rw [min_eq_left hge, max_eq_right zero_le_one]
          rw [hφ₁, hφ₂, mkCyl_one, mkCyl_one]⟩

private def iteratedCofiberGbase (f : C(X, Y)) (hf : f x₀ = y₀) :
    C(I × ReducedMappingCone f hf, ReducedMappingCone (mkBase f hf) (mkBase_basepoint f hf)) :=
  liftProd (hf := hf) (coneCylDeform f hf) (mkCyl (mkBase f hf) (mkBase_basepoint f hf))
    (fun s x ↦ by
      change (if (2 - (s : ℝ)) * ((0 : I) : ℝ) ≤ 1 then _ else _) = _
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by simp : (2 - (s : ℝ)) * ((0 : I) : ℝ) ≤ 1) h]
      have hz : coneDeformScale₁ (s, (0, x)) = (0 : I) := Subtype.ext (by simp [coneDeformScale₁])
      rw [hz, mkCyl_zero, mkBase_basepoint, mkCyl_basepoint])
    (fun s x ↦ by
      change (if (2 - (s : ℝ)) * ((1 : I) : ℝ) ≤ 1 then _ else _) = _
      rcases eq_or_lt_of_le s.2.2 with hs1 | hs1
      · obtain rfl : s = 1 := Subtype.ext hs1
        rw [ite_eq_left_iff.mpr
          fun h ↦ absurd (by norm_num : (2 - ((1 : I) : ℝ)) * ((1 : I) : ℝ) ≤ 1) h]
        have ho : coneDeformScale₁ (1, (1, x)) = (1 : I) :=
          Subtype.ext (by norm_num [coneDeformScale₁])
        rw [ho, mkCyl_one, mkCyl_one]
      · have hcond : ¬ (2 - (s : ℝ)) * ((1 : I) : ℝ) ≤ 1 := by
          rw [Set.Icc.coe_one, mul_one]; linarith
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
        refine congrArg (fun u : I ↦ mkCyl _ _ (u, f x)) (Subtype.ext ?_)
        change (projIcc 0 1 zero_le_one (2 * (1 - ((1 : I) : ℝ)) + (s : ℝ)) : ℝ) = (s : ℝ)
        rw [coe_projIcc, Set.Icc.coe_one, show 2 * (1 - (1 : ℝ)) + (s : ℝ) = (s : ℝ) by ring,
          min_eq_right s.2.2, max_eq_right s.2.1])
    (fun s t ↦ by
      change (if (2 - (s : ℝ)) * (t : ℝ) ≤ 1 then _ else _) = _
      split_ifs
      · rw [mkCyl_basepoint, mkBase_basepoint, mkCyl_basepoint]
      · rw [hf, mkCyl_basepoint, mkCyl_basepoint])

private theorem iteratedCofiber_left_inv (f : C(X, Y)) (hf : f x₀ = y₀) :
    ((iteratedCofiberInvFun f hf).comp (iteratedCofiberToFun f hf)).HomotopicRel
      (ContinuousMap.id (ReducedMappingCone (mkBase f hf) (mkBase_basepoint f hf)))
      {basepoint (mkBase f hf) (mkBase_basepoint f hf)} := by
  let bp := basepoint (mkBase f hf) (mkBase_basepoint f hf)
  let Gcyl : C(I × (I × Y), ReducedMappingCone (mkBase f hf) (mkBase_basepoint f hf)) :=
    ⟨fun sp ↦ mkCyl (mkBase f hf) (mkBase_basepoint f hf)
        (projIcc 0 1 zero_le_one ((sp.1 : ℝ) * (sp.2.1 : ℝ)), sp.2.2),
      (mkCyl (mkBase f hf) (mkBase_basepoint f hf)).continuous.comp
        ((by fun_prop : Continuous fun sp : I × (I × Y) ↦
          projIcc 0 1 zero_le_one ((sp.1 : ℝ) * (sp.2.1 : ℝ))).prodMk
          (continuous_snd.comp continuous_snd))⟩
  have hG0 (s : I) (y : Y) : Gcyl (s, (0, y)) = iteratedCofiberGbase f hf (s, basepoint f hf) := by
    have h0 : projIcc 0 1 zero_le_one ((s : ℝ) * ((0 : I) : ℝ)) = (0 : I) := Subtype.ext (by simp)
    change mkCyl _ _ (projIcc 0 1 zero_le_one ((s : ℝ) * ((0 : I) : ℝ)), y) = _
    rw [h0, mkCyl_zero, iteratedCofiberGbase, liftProd_basepoint, mkCyl_basepoint]
  have hG1 (s : I) (y : Y) : Gcyl (s, (1, y)) = iteratedCofiberGbase f hf (s, mkBase f hf y) := by
    have h1 : projIcc 0 1 zero_le_one ((s : ℝ) * ((1 : I) : ℝ)) = s := Subtype.ext <| by
      rw [coe_projIcc, Set.Icc.coe_one, mul_one, min_eq_right s.2.2, max_eq_right s.2.1]
    change mkCyl _ _ (projIcc 0 1 zero_le_one ((s : ℝ) * ((1 : I) : ℝ)), y) = _
    rw [h1, iteratedCofiberGbase, liftProd_mkBase]
  have hGy (s u : I) : Gcyl (s, (u, y₀)) = iteratedCofiberGbase f hf (s, basepoint f hf) := by
    change mkCyl _ _ (_, y₀) = _
    rw [mkCyl_basepoint, iteratedCofiberGbase, liftProd_basepoint, mkCyl_basepoint]
  refine ⟨{
    toContinuousMap := liftProd (hf := mkBase_basepoint f hf) Gcyl (iteratedCofiberGbase f hf)
      hG0 hG1 hGy
    map_zero_left q := by
      induction q with
      | cyl py =>
        rcases py with ⟨u, y⟩
        change liftProd (hf := mkBase_basepoint f hf) Gcyl _ hG0 hG1 hGy (0, mkCyl _ _ (u, y)) =
          iteratedCofiberInvFun f hf (iteratedCofiberToFun f hf (mkCyl _ _ (u, y)))
        rw [liftProd_mkCyl, iteratedCofiberToFun_mkCyl, iteratedCofiberInvFun_basepoint]
        have h0 : projIcc 0 1 zero_le_one (((0 : I) : ℝ) * (u : ℝ)) = (0 : I) :=
          Subtype.ext (by simp)
        change mkCyl _ _ (projIcc 0 1 zero_le_one (((0 : I) : ℝ) * (u : ℝ)), y) = _
        rw [h0, mkCyl_zero]
      | base c =>
        change liftProd (hf := mkBase_basepoint f hf) Gcyl _ hG0 hG1 hGy (0, mkBase _ _ c) =
          iteratedCofiberInvFun f hf (iteratedCofiberToFun f hf (mkBase _ _ c))
        rw [liftProd_mkBase, iteratedCofiberToFun_mkBase]
        induction c with
        | cyl px =>
          rcases px with ⟨t, x⟩
          rw [iteratedCofiberGbase, liftProd_mkCyl, pinch_mkCyl, iteratedCofiberInvFun_def]
          change (if (2 - ((0 : I) : ℝ)) * (t : ℝ) ≤ 1 then _ else _) = _
          rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
          · have hc1 : (2 - ((0 : I) : ℝ)) * (t : ℝ) ≤ 1 := by rw [Set.Icc.coe_zero]; linarith
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hc1 h, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
            refine congrArg (fun u : I ↦ mkBase _ _ (mkCyl f hf (u, x))) (Subtype.ext ?_)
            simp [coneDeformScale₁]
          · have ht' : ¬ (t : ℝ) ≤ 1 / 2 := not_le.mpr ht
            have hc1 : ¬ (2 - ((0 : I) : ℝ)) * (t : ℝ) ≤ 1 := by rw [Set.Icc.coe_zero]; linarith
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc1,
              ite_eq_right_iff.mpr fun h ↦ absurd h ht']
            refine congrArg (fun u : I ↦ mkCyl _ _ (u, f x)) (Subtype.ext ?_)
            change (projIcc 0 1 zero_le_one (2 * (1 - (t : ℝ)) + ((0 : I) : ℝ)) : ℝ) =
              (projIcc 0 1 zero_le_one (2 - 2 * (t : ℝ)) : ℝ)
            rw [Set.Icc.coe_zero, add_zero, show 2 * (1 - (t : ℝ)) = 2 - 2 * (t : ℝ) by ring]
        | base y =>
          rw [iteratedCofiberGbase, liftProd_mkBase, pinch_mkBase, iteratedCofiberInvFun_basepoint]
          exact mkCyl_zero _ _ y
    map_one_left q := by
      induction q with
      | cyl py =>
        rcases py with ⟨u, y⟩
        change liftProd (hf := mkBase_basepoint f hf) Gcyl _ hG0 hG1 hGy (1, mkCyl _ _ (u, y)) =
          mkCyl _ _ (u, y)
        rw [liftProd_mkCyl]
        refine congrArg (fun v : I ↦ mkCyl _ _ (v, y)) (Subtype.ext ?_)
        rw [coe_projIcc, Set.Icc.coe_one, one_mul, min_eq_right u.2.2, max_eq_right u.2.1]
      | base c =>
        change liftProd (hf := mkBase_basepoint f hf) Gcyl _ hG0 hG1 hGy (1, mkBase _ _ c) =
          mkBase _ _ c
        rw [liftProd_mkBase]
        induction c with
        | cyl px =>
          rcases px with ⟨t, x⟩
          rw [iteratedCofiberGbase, liftProd_mkCyl]
          change (if (2 - ((1 : I) : ℝ)) * (t : ℝ) ≤ 1 then _ else _) = _
          have hc1 : (2 - ((1 : I) : ℝ)) * (t : ℝ) ≤ 1 := by
            rw [Set.Icc.coe_one]; linarith [t.2.2]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hc1 h]
          refine congrArg (fun v : I ↦ mkBase _ _ (mkCyl f hf (v, x))) (Subtype.ext ?_)
          change (projIcc 0 1 zero_le_one ((2 - ((1 : I) : ℝ)) * (t : ℝ)) : ℝ) = (t : ℝ)
          rw [coe_projIcc, Set.Icc.coe_one, show (2 - (1 : ℝ)) * (t : ℝ) = (t : ℝ) by ring,
            min_eq_right t.2.2, max_eq_right t.2.1]
        | base y =>
          rw [iteratedCofiberGbase, liftProd_mkBase]
          exact mkCyl_one _ _ y
    prop' s q hq := by
      rw [mem_singleton_iff.mp hq]
      change liftProd (hf := mkBase_basepoint f hf) Gcyl _ hG0 hG1 hGy (s, bp) =
        iteratedCofiberInvFun f hf (iteratedCofiberToFun f hf bp)
      rw [liftProd_basepoint, iteratedCofiberGbase, liftProd_basepoint, mkCyl_basepoint,
        iteratedCofiberToFun_basepoint, iteratedCofiberInvFun_basepoint] }⟩

/-- Explicit pointed homotopy equivalence `Ψ^f : C_* (mkBase f hf) ≃_* Σ(X, x₀)` whose forward map
satisfies `Ψ^f ∘ mkBase (mkBase f hf) _ = pinch f hf` strictly. -/
def iteratedCofiberEquiv (f : C(X, Y)) (hf : f x₀ = y₀) :
    PointedHomotopyEquiv
      (ReducedMappingCone (mkBase f hf) (mkBase_basepoint f hf))
      (basepoint (mkBase f hf) (mkBase_basepoint f hf))
      (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) where
  toFun := iteratedCofiberToFun f hf
  map_basepoint_toFun := iteratedCofiberToFun_basepoint f hf
  invFun := iteratedCofiberInvFun f hf
  map_basepoint_invFun := iteratedCofiberInvFun_basepoint f hf
  left_inv := iteratedCofiber_left_inv f hf
  right_inv := iteratedCofiber_right_inv f hf

/-- The forward map of `iteratedCofiberEquiv f hf` is `iteratedCofiberToFun f hf`. -/
@[simp, grind =] theorem iteratedCofiberEquiv_toFun (f : C(X, Y)) (hf : f x₀ = y₀) :
    (iteratedCofiberEquiv f hf).toFun = iteratedCofiberToFun f hf := by rw [iteratedCofiberEquiv]

/-- The homotopy inverse map of `iteratedCofiberEquiv f hf` is `iteratedCofiberInvFun f hf`. -/
@[simp, grind =] theorem iteratedCofiberEquiv_invFun (f : C(X, Y)) (hf : f x₀ = y₀) :
    (iteratedCofiberEquiv f hf).invFun = iteratedCofiberInvFun f hf := by rw [iteratedCofiberEquiv]

/-- The forward map of `iteratedCofiberEquiv f hf` extends `pinch f hf` strictly along `mkBase`. -/
@[grind =] theorem iteratedCofiberEquiv_toFun_comp_mkBase (f : C(X, Y)) (hf : f x₀ = y₀) :
    (iteratedCofiberEquiv f hf).toFun.comp (mkBase (mkBase f hf) (mkBase_basepoint f hf)) =
      pinch f hf :=
  iteratedCofiberToFun_comp_mkBase f hf

end IteratedCofiber

end ReducedMappingCone

end TauCeti
