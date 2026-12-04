module

public import PaperLib.AlgebraicTopology.Homotopy.CofiberSequence.Defs

import PaperLib.AlgebraicTopology.Homotopy.Basic

/-!
# Pinch Cofiber Equivalence `C_* q_f ≃_* Σ(Y, y₀)`

Iterating the reduced mapping cone along the pinch map `q_f = ReducedMappingCone.pinch f hf` yields
an explicit pointed homotopy equivalence
`TauCeti.ReducedMappingCone.pinchCofiberEquiv : C_* q_f ≃_* Σ(Y, y₀)` whose forward map
`pinchCofiberToFun f hf` extends `(ReducedSuspension.coinv y₀).comp (ReducedSuspension.map f hf)`
strictly along `mkBase (pinch f hf) _` and admits a strict right inverse `pinchCofiberInvFun f hf`.

## Main declarations

* `TauCeti.ReducedMappingCone.pinchCofiberToFun`,
  `TauCeti.ReducedMappingCone.pinchCofiberInvFun`: forward map `C_* q_f → Σ(Y, y₀)` and strict
  right inverse `Σ(Y, y₀) → C_* q_f`.
* `TauCeti.ReducedMappingCone.pinchCofiberEquiv`,
  `TauCeti.ReducedMappingCone.pinchCofiberEquiv_toFun_comp_mkBase`: pointed homotopy equivalence
  `C_* q_f ≃_* Σ(Y, y₀)` strictly extending `coinv y₀ ∘ Σ f`.
-/

public section

noncomputable section

open Set Topology unitInterval

namespace TauCeti

namespace ReducedMappingCone

section PinchCofiber
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}

private def pinchConeInner (f : C(X, Y)) (hf : f x₀ = y₀) :
    C(I × ReducedMappingCone f hf, ReducedSuspension Y y₀) :=
  liftProd (hf := hf)
    ⟨fun up : I × (I × X) ↦ ReducedSuspension.mk y₀ (σ (min up.1 up.2.1), f up.2.2),
      (ReducedSuspension.mk y₀).continuous.comp
        ((unitInterval.continuous_symm.comp
          (continuous_fst.min (continuous_fst.comp continuous_snd))).prodMk
          (f.continuous.comp (continuous_snd.comp continuous_snd)))⟩
    ⟨fun uy : I × Y ↦ ReducedSuspension.mk y₀ (σ uy.1, uy.2),
      (ReducedSuspension.mk y₀).continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩
    (fun u x ↦ by
      change ReducedSuspension.mk y₀ (σ (min u 0), f x) = ReducedSuspension.mk y₀ (σ u, y₀)
      rw [min_eq_right unitInterval.nonneg', symm_zero, ReducedSuspension.mk_one,
        ReducedSuspension.mk_basepoint])
    (fun u x ↦ by
      change ReducedSuspension.mk y₀ (σ (min u 1), f x) = ReducedSuspension.mk y₀ (σ u, f x)
      rw [min_eq_left unitInterval.le_one'])
    (fun u t ↦ by
      change ReducedSuspension.mk y₀ (σ (min u t), f x₀) = ReducedSuspension.mk y₀ (σ u, y₀)
      rw [hf, ReducedSuspension.mk_basepoint, ReducedSuspension.mk_basepoint])

/-- Forward map `Θ^f : C(C_* (pinch f hf), ReducedSuspension Y y₀)` sending `(u, mkBase f hf y)` to
`q_{Σ Y}(σ u, y)`, `(u, mkCyl f hf (t, x))` to `q_{Σ Y}(σ (min u t), f x)`, and
`mkBase _ (q_{Σ X}(t, x))` to `(coinv y₀ ∘ map f hf)(q_{Σ X}(t, x))`. -/
def pinchCofiberToFun (f : C(X, Y)) (hf : f x₀ = y₀) :
    C(ReducedMappingCone (pinch f hf) (pinch_basepoint f hf), ReducedSuspension Y y₀) :=
  lift (hf := pinch_basepoint f hf)
    (pinchConeInner f hf)
    ((ReducedSuspension.coinv y₀).comp (ReducedSuspension.map f hf))
    (fun c ↦ by
      change pinchConeInner f hf (0, c) =
        ReducedSuspension.coinv y₀ (ReducedSuspension.map f hf (ReducedSuspension.basepoint x₀))
      rw [ReducedSuspension.map_basepoint, ReducedSuspension.coinv_basepoint]
      induction c with
      | cyl px =>
        rcases px with ⟨t, x⟩
        rw [pinchConeInner, liftProd_mkCyl]
        change ReducedSuspension.mk y₀ (σ (min (0 : I) t), f x) = _
        rw [min_eq_left unitInterval.nonneg', symm_zero, ReducedSuspension.mk_one]
      | base y =>
        rw [pinchConeInner, liftProd_mkBase]
        change ReducedSuspension.mk y₀ (σ 0, y) = _
        rw [symm_zero, ReducedSuspension.mk_one])
    (fun c ↦ by
      change pinchConeInner f hf (1, c) =
        ReducedSuspension.coinv y₀ (ReducedSuspension.map f hf (pinch f hf c))
      induction c with
      | cyl px =>
        rcases px with ⟨t, x⟩
        rw [pinchConeInner, liftProd_mkCyl]
        change ReducedSuspension.mk y₀ (σ (min (1 : I) t), f x) = _
        rw [min_eq_right unitInterval.le_one', pinch_mkCyl, ReducedSuspension.map_mk,
          ReducedSuspension.coinv_mk]
      | base y =>
        rw [pinchConeInner, liftProd_mkBase]
        change ReducedSuspension.mk y₀ (σ 1, y) = _
        rw [symm_one, ReducedSuspension.mk_zero, pinch_mkBase,
          ReducedSuspension.map_basepoint, ReducedSuspension.coinv_basepoint])
    (fun u ↦ by
      change pinchConeInner f hf (u, basepoint f hf) =
        ReducedSuspension.coinv y₀ (ReducedSuspension.map f hf (ReducedSuspension.basepoint x₀))
      rw [pinchConeInner, liftProd_basepoint, ReducedSuspension.map_basepoint,
        ReducedSuspension.coinv_basepoint]
      exact ReducedSuspension.mk_basepoint y₀ (σ u))

/-- On `mkBase (pinch f hf) _ s`, `pinchCofiberToFun f hf` equals `coinv y₀ (Σ f s)`. -/
@[simp, grind =] theorem pinchCofiberToFun_mkBase (f : C(X, Y)) (hf : f x₀ = y₀)
    (s : ReducedSuspension X x₀) :
    pinchCofiberToFun f hf (mkBase (pinch f hf) (pinch_basepoint f hf) s) =
      ReducedSuspension.coinv y₀ (ReducedSuspension.map f hf s) := by
  rw [pinchCofiberToFun, lift_mkBase]; rfl

/-- Evaluation of `pinchCofiberToFun f hf` on `(u, mkBase f hf y)`. -/
@[simp, grind =]
theorem pinchCofiberToFun_mkCyl_mkBase (f : C(X, Y)) (hf : f x₀ = y₀) (u : I) (y : Y) :
    pinchCofiberToFun f hf (mkCyl (pinch f hf) (pinch_basepoint f hf) (u, mkBase f hf y)) =
      ReducedSuspension.mk y₀ (σ u, y) := by
  rw [pinchCofiberToFun, lift_mkCyl, pinchConeInner, liftProd_mkBase]; rfl

/-- Evaluation of `pinchCofiberToFun f hf` on `(u, mkCyl f hf (t, x))`. -/
@[simp, grind =]
theorem pinchCofiberToFun_mkCyl_mkCyl (f : C(X, Y)) (hf : f x₀ = y₀) (u t : I) (x : X) :
    pinchCofiberToFun f hf (mkCyl (pinch f hf) (pinch_basepoint f hf) (u, mkCyl f hf (t, x))) =
      ReducedSuspension.mk y₀ (σ (min u t), f x) := by
  rw [pinchCofiberToFun, lift_mkCyl, pinchConeInner, liftProd_mkCyl]; rfl

/-- `pinchCofiberToFun f hf` preserves the basepoint. -/
@[simp, grind =] theorem pinchCofiberToFun_basepoint (f : C(X, Y)) (hf : f x₀ = y₀) :
    pinchCofiberToFun f hf (basepoint (pinch f hf) (pinch_basepoint f hf)) =
      ReducedSuspension.basepoint y₀ := by
  rw [← mkBase_basepoint (pinch f hf) (pinch_basepoint f hf), pinchCofiberToFun_mkBase,
    ReducedSuspension.map_basepoint, ReducedSuspension.coinv_basepoint]

/-- `pinchCofiberToFun f hf` extends `(coinv y₀).comp (ReducedSuspension.map f hf)` strictly along
`mkBase`. -/
@[simp, grind =] theorem pinchCofiberToFun_comp_mkBase (f : C(X, Y)) (hf : f x₀ = y₀) :
    (pinchCofiberToFun f hf).comp (mkBase (pinch f hf) (pinch_basepoint f hf)) =
      (ReducedSuspension.coinv y₀).comp (ReducedSuspension.map f hf) :=
  ContinuousMap.ext (pinchCofiberToFun_mkBase f hf)

/-- Pointed-homotopy inverse `Υ^f : C(ReducedSuspension Y y₀, C_* (pinch f hf))` sending
`q_{Σ Y}(u, y)` to `mkCyl (pinch f hf) _ (σ u, mkBase f hf y)`. -/
def pinchCofiberInvFun (f : C(X, Y)) (hf : f x₀ = y₀) :
    C(ReducedSuspension Y y₀, ReducedMappingCone (pinch f hf) (pinch_basepoint f hf)) :=
  ReducedSuspension.lift (x₀ := y₀)
    ⟨fun p : I × Y ↦ mkCyl (pinch f hf) (pinch_basepoint f hf) (σ p.1, mkBase f hf p.2),
      (mkCyl (pinch f hf) (pinch_basepoint f hf)).continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          ((mkBase f hf).continuous.comp continuous_snd))⟩
    (basepoint (pinch f hf) (pinch_basepoint f hf))
    (fun y ↦ by
      change mkCyl (pinch f hf) (pinch_basepoint f hf) (σ 0, mkBase f hf y) = _
      rw [symm_zero, mkCyl_one, pinch_mkBase, mkBase_basepoint])
    (fun y ↦ by
      change mkCyl (pinch f hf) (pinch_basepoint f hf) (σ 1, mkBase f hf y) = _
      rw [symm_one, mkCyl_zero])
    (fun u ↦ by
      change mkCyl (pinch f hf) (pinch_basepoint f hf) (σ u, mkBase f hf y₀) = _
      rw [mkBase_basepoint, mkCyl_basepoint])

/-- Evaluation of `pinchCofiberInvFun f hf` on `ReducedSuspension.mk y₀ (u, y)`. -/
@[simp, grind =] theorem pinchCofiberInvFun_mk (f : C(X, Y)) (hf : f x₀ = y₀) (u : I) (y : Y) :
    pinchCofiberInvFun f hf (ReducedSuspension.mk y₀ (u, y)) =
      mkCyl (pinch f hf) (pinch_basepoint f hf) (σ u, mkBase f hf y) := by
  rw [pinchCofiberInvFun, ReducedSuspension.lift_mk]; rfl

/-- `pinchCofiberInvFun f hf` preserves the basepoint. -/
@[simp, grind =] theorem pinchCofiberInvFun_basepoint (f : C(X, Y)) (hf : f x₀ = y₀) :
    pinchCofiberInvFun f hf (ReducedSuspension.basepoint y₀) =
      basepoint (pinch f hf) (pinch_basepoint f hf) := by
  rw [pinchCofiberInvFun, ReducedSuspension.lift_basepoint]

/-- `pinchCofiberInvFun f hf` is a strict right inverse to `pinchCofiberToFun f hf`. -/
@[simp, grind =] theorem pinchCofiberToFun_comp_invFun (f : C(X, Y)) (hf : f x₀ = y₀) :
    (pinchCofiberToFun f hf).comp (pinchCofiberInvFun f hf) =
      ContinuousMap.id (ReducedSuspension Y y₀) := by
  exact ReducedSuspension.hom_ext fun ⟨u, y⟩ ↦ by simp

private def pinchSqA : C((I × I) × I, I) :=
  ⟨fun sut ↦ projIcc 0 1 zero_le_one
      ((1 - (secondHalf sut.1.1 : ℝ)) * min (sut.1.2 : ℝ) (sut.2 : ℝ) +
        (secondHalf sut.1.1 : ℝ) * (sut.1.2 : ℝ)),
    by fun_prop⟩

private def pinchSqB : C(I × I, I) :=
  ⟨fun st ↦ projIcc 0 1 zero_le_one
      ((1 - (firstHalf st.1 : ℝ)) + (firstHalf st.1 : ℝ) * (st.2 : ℝ)),
    by fun_prop⟩

private theorem pinchSq_t0 (s u : I) :
    pinchSqA ((s, u), 0) = 0 ∨ pinchSqB (s, 0) = 0 := by
  rcases le_total (s : ℝ) (1 / 2) with hs | hs
  · refine Or.inl (Subtype.ext ?_)
    simp [pinchSqA, secondHalf_of_le_half hs, min_eq_right u.2.1]
  · refine Or.inr (Subtype.ext ?_)
    simp [pinchSqB, firstHalf_of_ge_half hs]

private theorem pinchSqA_u0 (s t : I) : pinchSqA ((s, 0), t) = 0 := by
  apply Subtype.ext
  have hm : min (0 : ℝ) (t : ℝ) = 0 := min_eq_left t.2.1
  simp [pinchSqA, hm]

private theorem pinchSqA_t1 (s u : I) : pinchSqA ((s, u), 1) = u := by
  apply Subtype.ext; rw [pinchSqA, ContinuousMap.coe_mk, coe_projIcc]
  have hval :
      (1 - (secondHalf s : ℝ)) * min (u : ℝ) (1 : I) + (secondHalf s : ℝ) * (u : ℝ) = (u : ℝ) := by
    rw [Set.Icc.coe_one, min_eq_left u.2.2]; ring
  rw [hval, min_eq_right u.2.2, max_eq_right u.2.1]

private theorem pinchSqB_t1 (s : I) : pinchSqB (s, 1) = 1 := by
  apply Subtype.ext; rw [pinchSqB, ContinuousMap.coe_mk, coe_projIcc, Set.Icc.coe_one]
  rw [show (1 - (firstHalf s : ℝ)) + (firstHalf s : ℝ) * (1 : ℝ) = 1 by ring, min_self,
    max_eq_right zero_le_one]

private theorem pinchSqA_s0 (u t : I) : pinchSqA ((0, u), t) = min u t := by
  apply Subtype.ext; rw [pinchSqA, ContinuousMap.coe_mk, coe_projIcc, secondHalf_zero,
    Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero,
    min_eq_right (min_le_iff.2 (.inl u.2.2)), max_eq_right (le_min u.2.1 t.2.1)]
  rfl

private theorem pinchSqB_s0 (t : I) : pinchSqB (0, t) = 1 := by
  apply Subtype.ext; rw [pinchSqB, ContinuousMap.coe_mk, coe_projIcc, Set.Icc.coe_one,
    firstHalf_zero, Set.Icc.coe_zero, sub_zero, zero_mul, add_zero, min_self,
    max_eq_right zero_le_one]

private theorem pinchSqA_s1 (u t : I) : pinchSqA ((1, u), t) = u := by
  apply Subtype.ext; rw [pinchSqA, ContinuousMap.coe_mk, coe_projIcc, secondHalf_one,
    Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, min_eq_right u.2.2,
    max_eq_right u.2.1]

private theorem pinchSqB_s1 (t : I) : pinchSqB (1, t) = t := by
  apply Subtype.ext; rw [pinchSqB, ContinuousMap.coe_mk, coe_projIcc, firstHalf_one,
    Set.Icc.coe_one, sub_self, one_mul, zero_add, min_eq_right t.2.2, max_eq_right t.2.1]

private def pinchMcylInner (f : C(X, Y)) (hf : f x₀ = y₀) :
    C((I × I) × (I × X), ReducedMappingCone (pinch f hf) (pinch_basepoint f hf)) :=
  ⟨fun sup ↦ mkCyl (pinch f hf) (pinch_basepoint f hf)
      (pinchSqA (sup.1, sup.2.1), mkCyl f hf (pinchSqB (sup.1.1, sup.2.1), sup.2.2)),
    (mkCyl (pinch f hf) (pinch_basepoint f hf)).continuous.comp
      ((pinchSqA.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
        ).prodMk ((mkCyl f hf).continuous.comp
          ((pinchSqB.continuous.comp
            ((continuous_fst.comp continuous_fst).prodMk
              (continuous_fst.comp continuous_snd))).prodMk
            (continuous_snd.comp continuous_snd))))⟩

private def pinchMconeProd (f : C(X, Y)) (hf : f x₀ = y₀) :
    C((I × I) × ReducedMappingCone f hf, ReducedMappingCone (pinch f hf) (pinch_basepoint f hf)) :=
  liftProd (hf := hf) (pinchMcylInner f hf)
    ⟨fun suy : (I × I) × Y ↦ mkCyl (pinch f hf) (pinch_basepoint f hf) (suy.1.2, mkBase f hf suy.2),
      (mkCyl (pinch f hf) (pinch_basepoint f hf)).continuous.comp
        ((continuous_snd.comp continuous_fst).prodMk ((mkBase f hf).continuous.comp
          continuous_snd))⟩
    (fun ⟨s, u⟩ x ↦ by
      change mkCyl _ _ (pinchSqA ((s, u), 0), mkCyl f hf (pinchSqB (s, 0), x)) =
        mkCyl _ _ (u, mkBase f hf y₀)
      rw [mkBase_basepoint, mkCyl_basepoint]
      rcases pinchSq_t0 s u with ha | hb
      · rw [ha, mkCyl_zero]
      · rw [hb, mkCyl_zero, mkCyl_basepoint])
    (fun ⟨s, u⟩ x ↦ by
      change mkCyl _ _ (pinchSqA ((s, u), 1), mkCyl f hf (pinchSqB (s, 1), x)) =
        mkCyl _ _ (u, mkBase f hf (f x))
      rw [pinchSqA_t1, pinchSqB_t1, mkCyl_one])
    (fun ⟨s, u⟩ t ↦ by
      change mkCyl _ _ (pinchSqA ((s, u), t), mkCyl f hf (pinchSqB (s, t), x₀)) =
        mkCyl _ _ (u, mkBase f hf y₀)
      rw [mkCyl_basepoint, mkBase_basepoint, mkCyl_basepoint, mkCyl_basepoint])

private def pinchMbase (f : C(X, Y)) (hf : f x₀ = y₀) :
    C(I × ReducedSuspension X x₀, ReducedMappingCone (pinch f hf) (pinch_basepoint f hf)) :=
  ReducedSuspension.liftProd (x₀ := x₀)
    ⟨fun sp : I × (I × X) ↦ pinchMcylInner f hf ((sp.1, 1), sp.2),
      (pinchMcylInner f hf).continuous.comp
        ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)⟩
    (ContinuousMap.const I (basepoint (pinch f hf) (pinch_basepoint f hf)))
    (fun s x ↦ by
      change mkCyl _ _ (pinchSqA ((s, 1), 0), mkCyl f hf (pinchSqB (s, 0), x)) = basepoint _ _
      rcases pinchSq_t0 s 1 with ha | hb
      · rw [ha, mkCyl_zero]
      · rw [hb, mkCyl_zero, mkCyl_basepoint])
    (fun s x ↦ by
      change mkCyl _ _ (pinchSqA ((s, 1), 1), mkCyl f hf (pinchSqB (s, 1), x)) = basepoint _ _
      rw [pinchSqA_t1, pinchSqB_t1, mkCyl_one, mkCyl_one, pinch_mkBase, mkBase_basepoint])
    (fun s t ↦ by
      change mkCyl _ _ (pinchSqA ((s, 1), t), mkCyl f hf (pinchSqB (s, t), x₀)) = basepoint _ _
      rw [mkCyl_basepoint, mkCyl_basepoint])

private theorem pinchCofiber_left_inv (f : C(X, Y)) (hf : f x₀ = y₀) :
    ((pinchCofiberInvFun f hf).comp (pinchCofiberToFun f hf)).HomotopicRel
      (ContinuousMap.id (ReducedMappingCone (pinch f hf) (pinch_basepoint f hf)))
      {basepoint (pinch f hf) (pinch_basepoint f hf)} := by
  let bp := basepoint (pinch f hf) (pinch_basepoint f hf)
  let Mcone : C(I × (I × ReducedMappingCone f hf),
      ReducedMappingCone (pinch f hf) (pinch_basepoint f hf)) :=
    ⟨fun p ↦ pinchMconeProd f hf ((p.1, p.2.1), p.2.2),
      (pinchMconeProd f hf).continuous.comp
        ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd))⟩
  have hM0 (s : I) (c : ReducedMappingCone f hf) :
      Mcone (s, (0, c)) = pinchMbase f hf (s, ReducedSuspension.basepoint x₀) := by
    rw [pinchMbase, ReducedSuspension.liftProd_basepoint, ContinuousMap.const_apply]
    induction c with
    | cyl px =>
      rcases px with ⟨t, x⟩
      change pinchMconeProd f hf ((s, 0), mkCyl f hf (t, x)) = bp
      rw [pinchMconeProd, liftProd_mkCyl]
      change mkCyl _ _ (pinchSqA ((s, 0), t), _) = bp
      rw [pinchSqA_u0, mkCyl_zero]
    | base y =>
      change pinchMconeProd f hf ((s, 0), mkBase f hf y) = bp
      rw [pinchMconeProd, liftProd_mkBase]
      exact mkCyl_zero _ _ _
  have hM1 (s : I) (c : ReducedMappingCone f hf) :
      Mcone (s, (1, c)) = pinchMbase f hf (s, pinch f hf c) := by
    induction c with
    | cyl px =>
      rcases px with ⟨t, x⟩
      change pinchMconeProd f hf ((s, 1), mkCyl f hf (t, x)) =
        pinchMbase f hf (s, pinch f hf (mkCyl f hf (t, x)))
      rw [pinchMconeProd, liftProd_mkCyl, pinch_mkCyl, pinchMbase, ReducedSuspension.liftProd_mk]
      rfl
    | base y =>
      change pinchMconeProd f hf ((s, 1), mkBase f hf y) =
        pinchMbase f hf (s, pinch f hf (mkBase f hf y))
      rw [pinchMconeProd, liftProd_mkBase, pinch_mkBase, pinchMbase,
        ReducedSuspension.liftProd_basepoint, ContinuousMap.const_apply]
      change mkCyl _ _ (1, mkBase f hf y) = bp
      rw [mkCyl_one, pinch_mkBase, mkBase_basepoint]
  have hMx (s u : I) :
      Mcone (s, (u, basepoint f hf)) = pinchMbase f hf (s, ReducedSuspension.basepoint x₀) := by
    rw [pinchMbase, ReducedSuspension.liftProd_basepoint, ContinuousMap.const_apply]
    change pinchMconeProd f hf ((s, u), basepoint f hf) = bp
    rw [pinchMconeProd, liftProd_basepoint]
    change mkCyl _ _ (u, mkBase f hf y₀) = bp
    rw [mkBase_basepoint, mkCyl_basepoint]
  refine ⟨{
    toContinuousMap := liftProd (hf := pinch_basepoint f hf) Mcone (pinchMbase f hf) hM0 hM1 hMx
    map_zero_left q := by
      induction q with
      | cyl pc =>
        rcases pc with ⟨u, c⟩
        change liftProd (hf := pinch_basepoint f hf) Mcone _ hM0 hM1 hMx (0, mkCyl _ _ (u, c)) =
          pinchCofiberInvFun f hf (pinchCofiberToFun f hf (mkCyl _ _ (u, c)))
        rw [liftProd_mkCyl]
        induction c with
        | cyl px =>
          rcases px with ⟨t, x⟩
          rw [pinchCofiberToFun_mkCyl_mkCyl, pinchCofiberInvFun_mk, symm_symm]
          change pinchMconeProd f hf ((0, u), mkCyl f hf (t, x)) = _
          rw [pinchMconeProd, liftProd_mkCyl]
          change mkCyl _ _ (pinchSqA ((0, u), t), mkCyl f hf (pinchSqB (0, t), x)) = _
          rw [pinchSqA_s0, pinchSqB_s0, mkCyl_one]
        | base y =>
          rw [pinchCofiberToFun_mkCyl_mkBase, pinchCofiberInvFun_mk, symm_symm]
          change pinchMconeProd f hf ((0, u), mkBase f hf y) = _
          rw [pinchMconeProd, liftProd_mkBase]; rfl
      | base sx =>
        change liftProd (hf := pinch_basepoint f hf) Mcone _ hM0 hM1 hMx (0, mkBase _ _ sx) =
          pinchCofiberInvFun f hf (pinchCofiberToFun f hf (mkBase _ _ sx))
        rw [liftProd_mkBase, pinchCofiberToFun_mkBase]
        induction sx with
        | hmk px =>
          rcases px with ⟨t, x⟩
          rw [pinchMbase, ReducedSuspension.liftProd_mk, ReducedSuspension.map_mk,
            ReducedSuspension.coinv_mk, pinchCofiberInvFun_mk, symm_symm]
          change mkCyl _ _ (pinchSqA ((0, 1), t), mkCyl f hf (pinchSqB (0, t), x)) = _
          rw [pinchSqA_s0, min_eq_right unitInterval.le_one', pinchSqB_s0, mkCyl_one]
    map_one_left q := by
      induction q with
      | cyl pc =>
        rcases pc with ⟨u, c⟩
        change liftProd (hf := pinch_basepoint f hf) Mcone _ hM0 hM1 hMx (1, mkCyl _ _ (u, c)) =
          mkCyl _ _ (u, c)
        rw [liftProd_mkCyl]
        induction c with
        | cyl px =>
          rcases px with ⟨t, x⟩
          change pinchMconeProd f hf ((1, u), mkCyl f hf (t, x)) = _
          rw [pinchMconeProd, liftProd_mkCyl]
          change mkCyl _ _ (pinchSqA ((1, u), t), mkCyl f hf (pinchSqB (1, t), x)) = _
          rw [pinchSqA_s1, pinchSqB_s1]
        | base y =>
          change pinchMconeProd f hf ((1, u), mkBase f hf y) = _
          rw [pinchMconeProd, liftProd_mkBase]; rfl
      | base sx =>
        change liftProd (hf := pinch_basepoint f hf) Mcone _ hM0 hM1 hMx (1, mkBase _ _ sx) =
          mkBase _ _ sx
        rw [liftProd_mkBase]
        induction sx with
        | hmk px =>
          rcases px with ⟨t, x⟩
          rw [pinchMbase, ReducedSuspension.liftProd_mk]
          change mkCyl _ _ (pinchSqA ((1, 1), t), mkCyl f hf (pinchSqB (1, t), x)) = _
          rw [pinchSqA_s1, pinchSqB_s1, mkCyl_one, pinch_mkCyl]
    prop' s q hq := by
      rw [mem_singleton_iff.mp hq]
      change liftProd (hf := pinch_basepoint f hf) Mcone _ hM0 hM1 hMx (s, bp) =
        pinchCofiberInvFun f hf (pinchCofiberToFun f hf bp)
      rw [liftProd_basepoint, pinchMbase, ReducedSuspension.liftProd_basepoint,
        ContinuousMap.const_apply, pinchCofiberToFun_basepoint, pinchCofiberInvFun_basepoint] }⟩

/-- Explicit pointed homotopy equivalence `Θ^f : C_* (pinch f hf) ≃_* Σ(Y, y₀)` whose forward map
satisfies `Θ^f ∘ mkBase (pinch f hf) _ = (coinv y₀).comp (ReducedSuspension.map f hf)` strictly. -/
def pinchCofiberEquiv (f : C(X, Y)) (hf : f x₀ = y₀) :
    PointedHomotopyEquiv
      (ReducedMappingCone (pinch f hf) (pinch_basepoint f hf))
      (basepoint (pinch f hf) (pinch_basepoint f hf))
      (ReducedSuspension Y y₀) (ReducedSuspension.basepoint y₀) where
  toFun := pinchCofiberToFun f hf
  map_basepoint_toFun := pinchCofiberToFun_basepoint f hf
  invFun := pinchCofiberInvFun f hf
  map_basepoint_invFun := pinchCofiberInvFun_basepoint f hf
  left_inv := pinchCofiber_left_inv f hf
  right_inv := (pinchCofiberToFun_comp_invFun f hf).symm ▸ ContinuousMap.HomotopicRel.refl _

/-- The forward map of `pinchCofiberEquiv f hf` is `pinchCofiberToFun f hf`. -/
@[simp, grind =] theorem pinchCofiberEquiv_toFun (f : C(X, Y)) (hf : f x₀ = y₀) :
    (pinchCofiberEquiv f hf).toFun = pinchCofiberToFun f hf := by rw [pinchCofiberEquiv]

/-- The homotopy inverse map of `pinchCofiberEquiv f hf` is `pinchCofiberInvFun f hf`. -/
@[simp, grind =] theorem pinchCofiberEquiv_invFun (f : C(X, Y)) (hf : f x₀ = y₀) :
    (pinchCofiberEquiv f hf).invFun = pinchCofiberInvFun f hf := by rw [pinchCofiberEquiv]

/-- `pinchCofiberEquiv f hf` extends `(coinv y₀).comp (ReducedSuspension.map f hf)` strictly along
`mkBase`. -/
@[grind =] theorem pinchCofiberEquiv_toFun_comp_mkBase (f : C(X, Y)) (hf : f x₀ = y₀) :
    (pinchCofiberEquiv f hf).toFun.comp (mkBase (pinch f hf) (pinch_basepoint f hf)) =
      (ReducedSuspension.coinv y₀).comp (ReducedSuspension.map f hf) :=
  pinchCofiberToFun_comp_mkBase f hf

end PinchCofiber

end ReducedMappingCone

end TauCeti
