/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.GaneaCofibration
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Topology.WedgeSum

import Mathlib.Topology.ContinuousMap.Compact
import PaperLib.AlgebraicTopology.Homotopy.WhiteheadProduct
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Topology.Circle.Degree

/-!
# Separating Examples for the Ganea Cofibration Tower and Inductive Cocategory

This module records concrete examples separating the low levels of inductive cocategory
`PaperLib.indcocatENat` and `PaperLib.indcocat`
(`PaperLib.AlgebraicTopology.Homotopy.GaneaCofibration`), proved under standard Lean axioms:

* `PUnit` and `(ℝ, 0)` satisfy `indcocatENat = 0` and `indcocat = 0`.
* `Circle` fails `HasGaneaRetraction Circle 1 0` because `Circle` is not contractible.
* Discrete `(Bool, false)` fails `HasGaneaRetraction Bool false 0` (disconnected) and admits an
  explicit stage-`1` retraction via the circle degree on `Σ Bool ≃ Circle`, yielding
  `indcocatENat Bool false = 1` and `indcocat Bool false = 1`.
* The figure-eight wedge sum `S¹ ∨ S¹` fails `HasGaneaRetraction _ _ 1`, obstructed by
  `PaperLib.nonempty_hSpace_of_hasGaneaRetraction_one` and the nonexistence of an `HSpace`
  structure on `S¹ ∨ S¹`.

## Main results

* `PaperLib.indcocatENat_punit`, `PaperLib.indcocat_punit`, `PaperLib.indcocatENat_real`,
  `PaperLib.indcocat_real`: level-`0` contractible examples.
* `PaperLib.not_hasGaneaRetraction_circle_zero`, `PaperLib.not_hasGaneaRetraction_bool_zero`:
  non-level-`0` obstructions.
* `PaperLib.hasGaneaRetraction_bool_one`, `PaperLib.indcocatENat_bool`,
  `PaperLib.indcocatENat_bool_ne_zero`, `PaperLib.indcocat_bool`: exact `indcocat = 1` example on
  `Bool`.
* `PaperLib.not_hasGaneaRetraction_wedgeSum_circle_fin_two_one`: `indcocat > 1` obstruction on
  `S¹ ∨ S¹`.

## References

* T. Ganea, "Fibrations and cocategory", *Commentarii Mathematici Helvetici* 35 (1961), 15–24,
  DOI `10.1007/bf02567000`.
* O. Cornea, G. Lupton, J. Oprea, and D. Tanré, *Lusternik–Schnirelmann Category*, Mathematical
  Surveys and Monographs 103, AMS (2003), DOI `10.1090/surv/103`.
-/

public section

noncomputable section

open Function Set Topology Topology.Homotopy unitInterval TauCeti

namespace PaperLib

section Examples

/-- `indcocatENat PUnit () = 0`. -/
@[simp] theorem indcocatENat_punit : indcocatENat PUnit () = 0 :=
  (indcocatENat_eq_zero_iff PUnit ()).2
    (by
      have heq : ContinuousMap.id PUnit = ContinuousMap.const PUnit () :=
        ContinuousMap.ext fun _ ↦ rfl
      rw [heq]; exact .refl _)

/-- `indcocat PUnit () = 0`. -/
@[simp] theorem indcocat_punit : indcocat PUnit () = 0 := by
  rw [indcocat_def, indcocatENat_punit, ENat.toNat_zero]

/-- Positive `[Nontrivial]` contractible example: `indcocatENat ℝ 0 = 0`. -/
theorem indcocatENat_real : indcocatENat ℝ (0 : ℝ) = 0 := by
  refine (indcocatENat_eq_zero_iff ℝ 0).2 ⟨{
    toContinuousMap := ⟨fun p : I × ℝ ↦ (σ p.1 : ℝ) * p.2, by fun_prop⟩
    map_zero_left x := by simp
    map_one_left x := by simp
    prop' s x hx := by simp [mem_singleton_iff.mp hx] }⟩

/-- Positive `[Nontrivial]` contractible example: `indcocat ℝ 0 = 0`. -/
theorem indcocat_real : indcocat ℝ (0 : ℝ) = 0 := by
  rw [indcocat_def, indcocatENat_real, ENat.toNat_zero]

/-- `Circle` does not admit a stage-0 Ganea retraction (`Circle` is not contractible). -/
theorem not_hasGaneaRetraction_circle_zero : ¬ HasGaneaRetraction Circle 1 0 := fun h ↦
  Circle.not_contractibleSpace <|
    (contractible_iff_id_nullhomotopic Circle).2
      ⟨1, ((hasGaneaRetraction_zero_iff Circle 1).1 h).homotopic⟩

/-- `Bool` does not admit a stage-0 Ganea retraction (`Bool` is disconnected). -/
theorem not_hasGaneaRetraction_bool_zero : ¬ HasGaneaRetraction Bool false 0 := by
  intro h
  obtain ⟨H⟩ := (hasGaneaRetraction_zero_iff Bool false).1 h
  have hconst : IsPreconnected (range fun s : I ↦ H (s, true)) :=
    isPreconnected_range (H.continuous.comp (continuous_id.prodMk continuous_const))
  have heq : (true : Bool) = false :=
    hconst.subsingleton ⟨0, H.apply_zero true⟩ ⟨1, H.apply_one true⟩
  exact Bool.noConfusion heq

/-- `Bool` admits an explicit stage-1 Ganea retraction via winding number on `Σ Bool ≃ S¹`. -/
theorem hasGaneaRetraction_bool_one : HasGaneaRetraction Bool false 1 := by
  classical
  let toCircle : C(ganeaCofiber Bool false 0, Circle) :=
    (ReducedSuspension.lift (x₀ := false)
      ⟨fun p : I × Bool ↦ if p.2 then Circle.exp (2 * Real.pi * (p.1 : ℝ)) else 1,
        Continuous.if
          (by
            intro a ha
            have hcl : frontier {p : I × Bool | p.2 = true} = ∅ :=
              (isClopen_discrete {true} |>.preimage continuous_snd).frontier_eq
            rw [hcl] at ha; exact absurd ha (notMem_empty a))
          (by fun_prop) continuous_const⟩
      (1 : Circle)
      (fun b ↦ by cases b <;> simp [Circle.exp_zero])
      (fun b ↦ by cases b <;> simp [Circle.exp_two_pi])
      (fun _ ↦ rfl)).comp (ReducedMappingCone.pinch (ganeaMap Bool false 0)
        (ganeaMap_basepoint Bool false 0))
  have htoCircle_bp : toCircle (ReducedMappingCone.basepoint (ganeaMap Bool false 0)
      (ganeaMap_basepoint Bool false 0)) = 1 := by
    change ReducedSuspension.lift _ _ _ _ _
      (ReducedMappingCone.pinch _ _ (ReducedMappingCone.basepoint _ _)) = 1
    rw [ReducedMappingCone.pinch_basepoint, ReducedSuspension.lift_basepoint]
  have htoCircle_base (y : ganeaSpace Bool false 0) :
      toCircle (ganeaCofiberIncl Bool false 0 y) = 1 := by
    change ReducedSuspension.lift _ _ _ _ _
      (ReducedMappingCone.pinch _ _ (ReducedMappingCone.mkBase _ _ y)) = 1
    rw [ReducedMappingCone.pinch_mkBase, ReducedSuspension.lift_basepoint]
  let fiberVal (p : ganeaSpace Bool false 1) :
      ganeaSpace Bool false 0 × C(I, ganeaCofiber Bool false 0) :=
    (p : MappingPathFiber (ganeaCofiberIncl Bool false 0)
      (ReducedMappingCone.basepoint (ganeaMap Bool false 0) (ganeaMap_basepoint Bool false 0))).val
  have hfiberPath_cont : Continuous fun p : ganeaSpace Bool false 1 ↦ (fiberVal p).2 :=
    continuous_snd.comp continuous_subtype_val
  let loopOf (p : ganeaSpace Bool false 1) : Path (1 : Circle) 1 :=
    ⟨toCircle.comp (fiberVal p).2,
      by
        have hp : (fiberVal p).2 0 = ganeaCofiberIncl Bool false 0 (fiberVal p).1 := p.property.1
        change toCircle ((fiberVal p).2 0) = 1; rw [hp, htoCircle_base],
      by
        have hp : (fiberVal p).2 1 = ReducedMappingCone.basepoint (ganeaMap Bool false 0)
            (ganeaMap_basepoint Bool false 0) := p.property.2
        change toCircle ((fiberVal p).2 1) = 1; rw [hp, htoCircle_bp]⟩
  have hcont_deg : Continuous fun p : ganeaSpace Bool false 1 ↦
      decide (Circle.degree (loopOf p) ≠ 0) := by
    refine continuous_discrete_rng.2 fun b ↦ isOpen_iff_mem_nhds.2 fun p hp ↦ ?_
    have hmap : Continuous fun q : ganeaSpace Bool false 1 ↦ toCircle.comp (fiberVal q).2 :=
      (ContinuousMap.continuous_postcomp toCircle).comp hfiberPath_cont
    have hball : {q : ganeaSpace Bool false 1 |
        dist (toCircle.comp (fiberVal q).2) (toCircle.comp (fiberVal p).2) < 1} ∈ 𝓝 p :=
      (Metric.isOpen_ball.preimage hmap).mem_nhds (Metric.mem_ball_self zero_lt_one)
    refine Filter.mem_of_superset hball fun q hq ↦ ?_
    have hdeg : Circle.degree (loopOf q) = Circle.degree (loopOf p) := by
      refine Circle.degree_eq_of_forall_ne_neg (loopOf q) (loopOf p) fun t hneg ↦ ?_
      have hdt : dist (loopOf q t) (loopOf p t) < 1 :=
        (ContinuousMap.dist_apply_le_dist t).trans_lt hq
      have h2 : dist (loopOf q t) (loopOf p t) = 2 := by
        rw [hneg]
        change dist (-(loopOf p t : ℂ)) (loopOf p t : ℂ) = 2
        rw [dist_eq_norm,
          show -(loopOf p t : ℂ) - (loopOf p t : ℂ) = (-2 : ℂ) * (loopOf p t : ℂ) by ring,
          norm_mul, Circle.norm_coe, mul_one, norm_neg, Complex.norm_ofNat]
      linarith
    change decide (Circle.degree (loopOf q) ≠ 0) = b
    rw [hdeg]; exact hp
  let r : BasedMap (ganeaSpace Bool false 1) Bool (ganeaBasepoint Bool false 1) false :=
    ⟨⟨fun p ↦ decide (Circle.degree (loopOf p) ≠ 0), hcont_deg⟩, by
      have hrefl : loopOf (ganeaBasepoint Bool false 1) = Path.refl 1 := by
        refine Path.ext (funext fun t ↦ ?_)
        have hval : fiberVal (ganeaBasepoint Bool false 1) =
            (ganeaBasepoint Bool false 0, ContinuousMap.const I
              (ReducedMappingCone.basepoint (ganeaMap Bool false 0)
                (ganeaMap_basepoint Bool false 0))) :=
          MappingPathFiber.basepoint_val (ganeaCofiberIncl Bool false 0)
            (ganeaCofiberIncl_basepoint Bool false 0)
        change toCircle ((fiberVal (ganeaBasepoint Bool false 1)).2 t) = 1
        rw [hval]; exact htoCircle_bp
      change decide (Circle.degree (loopOf (ganeaBasepoint Bool false 1)) ≠ 0) = false
      rw [hrefl, Circle.degree_refl]; decide⟩
  refine ⟨r, ?_⟩
  have hstrict : r.1.comp (ganeaMap Bool false 1) = ContinuousMap.id Bool := by
    refine ContinuousMap.ext fun b ↦ ?_
    cases b with
    | false => exact (congrArg r.1 (ganeaMap_basepoint Bool false 1)).trans r.2
    | true =>
      have hloop : loopOf (ganeaMap Bool false 1 true) = Circle.expLoop.symm := by
        refine Path.ext (funext fun t ↦ ?_)
        rw [Path.symm_apply, Function.comp_apply, Circle.expLoop_apply]
        change toCircle (ReducedMappingCone.mkCyl (ganeaMap Bool false 0)
            (ganeaMap_basepoint Bool false 0) (σ t, true)) =
          Circle.exp (2 * Real.pi * (σ t : ℝ))
        dsimp only [toCircle]
        rw [ContinuousMap.comp_apply, ReducedMappingCone.pinch_mkCyl, ReducedSuspension.lift_mk]
        simp
      change decide (Circle.degree (loopOf (ganeaMap Bool false 1 true)) ≠ 0) = true
      rw [hloop, Circle.degree_symm, Circle.degree_expLoop]; decide
  rw [isGaneaRetraction_iff, hstrict]; exact .refl _

/-- `indcocatENat Bool false = 1`. -/
theorem indcocatENat_bool : indcocatENat Bool false = 1 := by
  rw [← Nat.cast_one, indcocatENat_eq_coe_iff]
  refine ⟨hasGaneaRetraction_bool_one, fun m hm ↦ ?_⟩
  obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
  exact not_hasGaneaRetraction_bool_zero

/-- `indcocatENat Bool false ≠ 0`. -/
theorem indcocatENat_bool_ne_zero : indcocatENat Bool false ≠ 0 := by
  rw [indcocatENat_bool]; exact one_ne_zero

/-- `indcocat Bool false = 1`. -/
theorem indcocat_bool : indcocat Bool false = 1 := by
  rw [indcocat_def, indcocatENat_bool]; rfl

/-- The figure-eight `S¹ ∨ S¹` does not admit a stage-1 Ganea retraction (obstructed by the
H-space theorem and `TauCeti.isEmpty_hSpace_wedgeSum_circle_fin_two`). -/
theorem not_hasGaneaRetraction_wedgeSum_circle_fin_two_one :
    ¬ HasGaneaRetraction (WedgeSum (fun _ : Fin 2 ↦ (1 : Circle)))
      (WedgeSum.base (fun _ : Fin 2 ↦ (1 : Circle))) 1 := fun h ↦
  isEmpty_hSpace_wedgeSum_circle_fin_two.false
    (nonempty_hSpace_of_hasGaneaRetraction_one _ _ h).some

end Examples

end PaperLib

end
