module

public import PaperLib.Topology.ComplexProjectiveSpace.Subspace.Basic

import Mathlib.Topology.LocalAtTarget
import TauCeti.Topology.ComplexProjectiveSpace.Homogeneous

/-!
# Strong Deformation Retraction of Punctured `CPⁿ⁺¹` onto `CPⁿ`

The coordinate point at infinity `p_∞ = [0 : … : 0 : 1]` in `CPⁿ⁺¹`, the explicit linear
interpolation homotopy `(w_0, …, w_n, (1 - t) w_{n+1})` descending to a strong deformation
retraction of `CPⁿ⁺¹ \ {p_∞}` onto the coordinate hyperplane `CPⁿ`, and the resulting homotopy
equivalences `CPⁿ⁺¹ \ {p_∞} ≃ₕ CPⁿ` and `CPⁿ⁺¹ \ {p} ≃ₕ CPⁿ` for any `p ∈ CPⁿ⁺¹`.

## Main declarations

- `TauCeti.ComplexProjectiveSpace.infinityPoint`: the coordinate point `[0 : … : 0 : 1]` in
  `CPⁿ⁺¹`.
- `TauCeti.ComplexProjectiveSpace.puncturedInterp`: linear interpolation homotopy
  `(w_0, …, w_n, (1 - t) w_{n+1})` on `ℂⁿ⁺²`.
- `TauCeti.ComplexProjectiveSpace.puncturedCastSuccMap`: continuous inclusion
  `CPⁿ → CPⁿ⁺¹ \ {p_∞}`.
- `TauCeti.ComplexProjectiveSpace.puncturedRetraction`: continuous retraction
  `CPⁿ⁺¹ \ {p_∞} → CPⁿ`.
- `TauCeti.ComplexProjectiveSpace.puncturedDeformationHomotopy`: strong deformation retraction
  homotopy from `id` to `puncturedCastSuccMap n ∘ puncturedRetraction n`.
- `TauCeti.ComplexProjectiveSpace.puncturedHomotopyEquiv`: canonical homotopy equivalence
  `CPⁿ⁺¹ \ {p_∞} ≃ₕ CPⁿ`.
- `TauCeti.ComplexProjectiveSpace.nonempty_homeomorph_compl_singleton_infinityPoint`,
  `TauCeti.ComplexProjectiveSpace.nonempty_homotopyEquiv_compl_singleton`: homeomorphism
  `CPⁿ⁺¹ \ {p} ≃ₜ CPⁿ⁺¹ \ {p_∞}` and homotopy equivalence `CPⁿ⁺¹ \ {p} ≃ₕ CPⁿ` for any `p`.
-/

public section

noncomputable section

open Matrix Metric NormedSpace Set Topology

namespace TauCeti.ComplexProjectiveSpace

/-! ### Strong deformation retraction of punctured `CPⁿ⁺¹` onto `CPⁿ` -/

section PuncturedRetraction

/-- The coordinate point `p_∞ = [0 : … : 0 : 1] = affineParam (Fin.last (n + 1)) 0` of `CPⁿ⁺¹`. -/
def infinityPoint (n : ℕ) : ComplexProjectiveSpace (n + 1) :=
  affineParam (Fin.last (n + 1)) 0

/-- Explicit `affineParam` definition of `infinityPoint`. -/
theorem infinityPoint_def (n : ℕ) : infinityPoint n = affineParam (Fin.last (n + 1)) 0 := (rfl)

/-- `infinityPoint n` lies in `affineOpen (Fin.last (n + 1))`. -/
theorem infinityPoint_mem_affineOpen_last (n : ℕ) :
    infinityPoint n ∈ affineOpen (Fin.last (n + 1)) := by simp [infinityPoint_def]

/-- `infinityPoint n` equals the projective class of the last standard basis vector `e_{n+1}`. -/
theorem infinityPoint_eq_mk_single (n : ℕ) :
    infinityPoint n = mk (n + 1) ⟨EuclideanSpace.single (Fin.last (n + 1)) 1, by simp⟩ := by
  let eLast : sphere (0 : EuclideanSpace ℂ (Fin (n + 2))) 1 :=
    ⟨EuclideanSpace.single (Fin.last (n + 1)) 1, by simp⟩
  have hmem : mk (n + 1) eLast ∈ affineOpen (Fin.last (n + 1)) := by
    rw [mk_mem_affineOpen_iff]; simp [eLast]
  have hzero : (fun j : Fin (n + 1) ↦
      ratio (Fin.last (n + 1)) ((Fin.last (n + 1)).succAbove j) (mk (n + 1) eLast)) = 0 := by
    ext j; rw [ratio_mk, Fin.succAbove_last]; simp [eLast, Fin.castSucc_ne_last]
  rw [infinityPoint_def, ← hzero, affineParam_ratio (Fin.last (n + 1)) hmem]

/-- No point in the hyperplane image of `castSuccEmb n` equals `infinityPoint n`. -/
@[simp]
theorem castSuccEmb_ne_infinityPoint {n : ℕ} (q : ComplexProjectiveSpace n) :
    castSuccEmb n q ≠ infinityPoint n := fun h ↦
  (mem_hyperplane_iff (Fin.last (n + 1)) (castSuccEmb n q)).1
    (castSuccEmb_mem_hyperplane_last n q) (h ▸ infinityPoint_mem_affineOpen_last n)

/-- For every `w ∈ S²ⁿ⁺³` with `mk (n + 1) w ≠ infinityPoint n`, `(w_0, …, w_n)` is nonzero. -/
theorem truncate_ne_zero_of_mk_ne_infinityPoint {n : ℕ}
    {w : sphere (0 : EuclideanSpace ℂ (Fin (n + 2))) 1} (hw : mk (n + 1) w ≠ infinityPoint n) :
    (WithLp.toLp 2 (fun j : Fin (n + 1) ↦ w.1 j.castSucc) :
      EuclideanSpace ℂ (Fin (n + 1))) ≠ 0 := by
  intro hzero
  have hj (j : Fin (n + 1)) : w.1 j.castSucc = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℂ (Fin (n + 1)) ↦ v j) hzero
  have hnorm_last : ‖w.1 (Fin.last (n + 1))‖ = 1 := by
    have hsq : ‖w.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 w.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hsq
    simp only [hj, norm_zero, sq (0 : ℝ), mul_zero, Finset.sum_const_zero, zero_add] at hsq
    nlinarith [norm_nonneg (w.1 (Fin.last (n + 1)))]
  exact hw <| (infinityPoint_eq_mk_single n).symm ▸ (mk_eq_mk_iff (n + 1) _ _).2
    ⟨⟨w.1 (Fin.last (n + 1)), mem_sphere_zero_iff_norm.2 hnorm_last⟩,
      Subtype.ext <| PiLp.ext fun i ↦ Fin.lastCases
        (by simp [Sphere.coe_sphere_smul])
        (fun j ↦ by simp [Sphere.coe_sphere_smul, hj j, Fin.castSucc_ne_last]) i⟩

/-- Linear homotopy interpolation `(w_0, …, w_n, (1 - t) w_{n+1})` on `ℂⁿ⁺²` for `t ∈ [0, 1]`. -/
def puncturedInterp {n : ℕ} (t : unitInterval)
    (w : EuclideanSpace ℂ (Fin (n + 2))) : EuclideanSpace ℂ (Fin (n + 2)) :=
  WithLp.toLp 2 (Fin.snoc (fun j : Fin (n + 1) ↦ w j.castSucc)
    (((1 - (t : ℝ) : ℝ) : ℂ) * w (Fin.last (n + 1))))

/-- Explicit `Fin.snoc` formula for `puncturedInterp`. -/
theorem puncturedInterp_def {n : ℕ} (t : unitInterval) (w : EuclideanSpace ℂ (Fin (n + 2))) :
    puncturedInterp t w =
      WithLp.toLp 2 (Fin.snoc (fun j : Fin (n + 1) ↦ w j.castSucc)
        (((1 - (t : ℝ) : ℝ) : ℂ) * w (Fin.last (n + 1)))) := (rfl)

/-- `puncturedInterp t` leaves the first `n + 1` coordinates unchanged. -/
@[simp, grind =]
theorem puncturedInterp_apply_castSucc {n : ℕ} (t : unitInterval)
    (w : EuclideanSpace ℂ (Fin (n + 2))) (j : Fin (n + 1)) :
    puncturedInterp t w j.castSucc = w j.castSucc := by simp [puncturedInterp_def]

/-- `puncturedInterp t` scales the last coordinate by `1 - t`. -/
@[simp, grind =]
theorem puncturedInterp_apply_last {n : ℕ} (t : unitInterval)
    (w : EuclideanSpace ℂ (Fin (n + 2))) :
    puncturedInterp t w (Fin.last (n + 1)) =
      ((1 - (t : ℝ) : ℝ) : ℂ) * w (Fin.last (n + 1)) := by simp [puncturedInterp_def]

/-- At `t = 0`, `puncturedInterp 0` is the identity on `ℂⁿ⁺²`. -/
@[simp, grind =]
theorem puncturedInterp_zero {n : ℕ} (w : EuclideanSpace ℂ (Fin (n + 2))) :
    puncturedInterp 0 w = w :=
  PiLp.ext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i

/-- At `t = 1`, `puncturedInterp 1 w` extends `(w_0, …, w_n)` by zero in the last coordinate. -/
theorem puncturedInterp_one {n : ℕ} (w : EuclideanSpace ℂ (Fin (n + 2))) :
    puncturedInterp 1 w =
      castLELinearIsometry (Nat.le_succ n) (WithLp.toLp 2 fun j : Fin (n + 1) ↦ w j.castSucc) :=
  PiLp.ext fun i ↦ Fin.lastCases (by simp)
    (fun j ↦ by rw [puncturedInterp_apply_castSucc, castLELinearIsometry_succ_apply_castSucc]) i

/-- `puncturedInterp t` is `ℂ`-homogeneous. -/
theorem puncturedInterp_smul {n : ℕ} (t : unitInterval) (c : ℂ)
    (w : EuclideanSpace ℂ (Fin (n + 2))) :
    puncturedInterp t (c • w) = c • puncturedInterp t w :=
  PiLp.ext fun i ↦ Fin.lastCases
    (by simp only [puncturedInterp_apply_last, PiLp.smul_apply, smul_eq_mul]; ring)
    (fun _ ↦ by simp [puncturedInterp_apply_castSucc]) i

private theorem continuous_puncturedInterp (n : ℕ) :
    Continuous fun tw : unitInterval × EuclideanSpace ℂ (Fin (n + 2)) ↦
      puncturedInterp tw.1 tw.2 :=
  (PiLp.continuous_toLp 2 _).comp <| Continuous.finSnoc
    (continuous_pi fun j ↦ (PiLp.continuous_apply 2 _ j.castSucc).comp continuous_snd)
    ((Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul
      ((PiLp.continuous_apply 2 _ (Fin.last (n + 1))).comp continuous_snd))

/-- For `w ∈ S²ⁿ⁺³` with `mk (n + 1) w ≠ infinityPoint n`, `puncturedInterp t w.1` is nonzero. -/
theorem puncturedInterp_ne_zero_of_mk_ne_infinityPoint {n : ℕ} (t : unitInterval)
    {w : sphere (0 : EuclideanSpace ℂ (Fin (n + 2))) 1} (hw : mk (n + 1) w ≠ infinityPoint n) :
    puncturedInterp t w.1 ≠ 0 := fun hzero ↦
  truncate_ne_zero_of_mk_ne_infinityPoint hw <| PiLp.ext fun j ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℂ (Fin (n + 2)) ↦ v j.castSucc) hzero

/-- Normalizing `puncturedInterp t w.1` stays away from `infinityPoint n` throughout `[0, 1]`. -/
theorem mk_normalize_puncturedInterp_ne_infinityPoint {n : ℕ} (t : unitInterval)
    {w : sphere (0 : EuclideanSpace ℂ (Fin (n + 2))) 1} (hw : mk (n + 1) w ≠ infinityPoint n) :
    mk (n + 1) ⟨NormedSpace.normalize (puncturedInterp t w.1),
      mem_sphere_zero_iff_norm.2
        (norm_normalize (puncturedInterp_ne_zero_of_mk_ne_infinityPoint t hw))⟩ ≠
      infinityPoint n := by
  intro hmem
  have hn : ‖puncturedInterp t w.1‖ ≠ 0 :=
    norm_ne_zero_iff.2 (puncturedInterp_ne_zero_of_mk_ne_infinityPoint t hw)
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff (n + 1) _ _).1 (infinityPoint_eq_mk_single n ▸ hmem)
  refine truncate_ne_zero_of_mk_ne_infinityPoint hw (PiLp.ext fun j ↦ ?_)
  have hj := congrArg (fun v : sphere (0 : EuclideanSpace ℂ (Fin (n + 2))) 1 ↦ v.1 j.castSucc) hc
  have hprod : ((‖puncturedInterp t w.1‖⁻¹ : ℝ) : ℂ) * w.1 j.castSucc = 0 := by
    have hlhs : (c • (⟨EuclideanSpace.single (Fin.last (n + 1)) 1, by simp⟩ :
        sphere (0 : EuclideanSpace ℂ (Fin (n + 2))) 1)).1 j.castSucc = 0 := by
      simp [Sphere.coe_sphere_smul, Fin.castSucc_ne_last]
    have hrhs : (NormedSpace.normalize (puncturedInterp t w.1)) j.castSucc =
        ((‖puncturedInterp t w.1‖⁻¹ : ℝ) : ℂ) * w.1 j.castSucc := by
      simp [NormedSpace.normalize, Complex.real_smul]
    exact hrhs.symm.trans (hj.symm.trans hlhs)
  exact (mul_eq_zero.1 hprod).resolve_left (Complex.ofReal_ne_zero.2 (inv_ne_zero hn))

private abbrev PuncturedSphere (n : ℕ) : Type :=
  mk (n + 1) ⁻¹' ({infinityPoint n}ᶜ : Set (ComplexProjectiveSpace (n + 1)))

private def puncturedSphereProj (n : ℕ) :
    C(PuncturedSphere n, ({infinityPoint n}ᶜ : Set (ComplexProjectiveSpace (n + 1)))) :=
  (ContinuousMap.mk (mk (n + 1)) (continuous_mk (n + 1))).restrictPreimage ({infinityPoint n}ᶜ)

private theorem isOpenQuotientMap_puncturedSphereProj (n : ℕ) :
    IsOpenQuotientMap (puncturedSphereProj n) :=
  (isOpenQuotientMap_mk (n + 1)).restrictPreimage ({infinityPoint n}ᶜ)

private theorem normalize_smul_unitSphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : sphere (0 : ℂ) 1) (v : E) :
    NormedSpace.normalize ((c : ℂ) • v) = (c : ℂ) • NormedSpace.normalize v := by
  simp only [NormedSpace.normalize, norm_smul, mem_sphere_zero_iff_norm.1 c.2, one_mul]
  rw [smul_comm]

/-- Continuous inclusion `CPⁿ → CPⁿ⁺¹ \ {infinityPoint n}` induced by `castSuccEmb n`. -/
def puncturedCastSuccMap (n : ℕ) :
    C(ComplexProjectiveSpace n, ({infinityPoint n}ᶜ : Set (ComplexProjectiveSpace (n + 1)))) where
  toFun q := ⟨castSuccEmb n q, castSuccEmb_ne_infinityPoint q⟩
  continuous_toFun := Continuous.subtype_mk (continuous_castSuccEmb n) _

/-- Explicit subtype formula for `puncturedCastSuccMap`. -/
theorem puncturedCastSuccMap_def (n : ℕ) (q : ComplexProjectiveSpace n) :
    puncturedCastSuccMap n q = ⟨castSuccEmb n q, castSuccEmb_ne_infinityPoint q⟩ := (rfl)

/-- Coercion of `puncturedCastSuccMap n q` to `CPⁿ⁺¹` equals `castSuccEmb n q`. -/
@[simp, grind =]
theorem coe_puncturedCastSuccMap_apply (n : ℕ) (q : ComplexProjectiveSpace n) :
    (puncturedCastSuccMap n q : ComplexProjectiveSpace (n + 1)) = castSuccEmb n q := (rfl)

private def puncturedTruncToSphere (n : ℕ) :
    C(PuncturedSphere n, sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
  normalizeToSphere
    (fun w : PuncturedSphere n ↦ WithLp.toLp 2 fun j : Fin (n + 1) ↦ w.1.1 j.castSucc)
    ((PiLp.continuous_toLp 2 _).comp <| continuous_pi fun j ↦
      (PiLp.continuous_apply 2 _ j.castSucc).comp
        (continuous_subtype_val.comp continuous_subtype_val))
    fun w ↦ truncate_ne_zero_of_mk_ne_infinityPoint w.2

private def puncturedRetractionSphereMap (n : ℕ) :
    C(PuncturedSphere n, ComplexProjectiveSpace n) :=
  (ContinuousMap.mk (mk n) (continuous_mk n)).comp (puncturedTruncToSphere n)

private theorem factorsThrough_puncturedRetractionSphereMap (n : ℕ) :
    Function.FactorsThrough (puncturedRetractionSphereMap n) (puncturedSphereProj n) := by
  intro w₁ w₂ hw
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff (n + 1) w₁.1 w₂.1).1 (congrArg Subtype.val hw)
  have htrunc : (WithLp.toLp 2 (fun j : Fin (n + 1) ↦ w₁.1.1 j.castSucc) :
      EuclideanSpace ℂ (Fin (n + 1))) =
      (c : ℂ) • WithLp.toLp 2 fun j : Fin (n + 1) ↦ w₂.1.1 j.castSucc :=
    PiLp.ext fun j ↦ by
      simpa [Sphere.coe_sphere_smul] using
        (congrArg (fun u : sphere (0 : EuclideanSpace ℂ (Fin (n + 2))) 1 ↦ u.1 j.castSucc) hc).symm
  change mk n (puncturedTruncToSphere n w₁) = mk n (puncturedTruncToSphere n w₂)
  rw [show puncturedTruncToSphere n w₁ = c • puncturedTruncToSphere n w₂ from
    Subtype.ext (by
      simp only [puncturedTruncToSphere, coe_normalizeToSphere_apply, Sphere.coe_sphere_smul]
      rw [htrunc, normalize_smul_unitSphere]), mk_smul]

/-- Continuous retraction `CPⁿ⁺¹ \ {infinityPoint n} → CPⁿ` normalizing the first `n + 1` slots. -/
def puncturedRetraction (n : ℕ) :
    C(({infinityPoint n}ᶜ : Set (ComplexProjectiveSpace (n + 1))), ComplexProjectiveSpace n) :=
  (isOpenQuotientMap_puncturedSphereProj n).isQuotientMap.lift
    (puncturedRetractionSphereMap n) (factorsThrough_puncturedRetractionSphereMap n)

/-- Explicit characterization of `puncturedRetraction` on unit-sphere representatives. -/
@[simp, grind =]
theorem puncturedRetraction_mk (n : ℕ)
    {w : sphere (0 : EuclideanSpace ℂ (Fin (n + 2))) 1} (hw : mk (n + 1) w ≠ infinityPoint n) :
    puncturedRetraction n ⟨mk (n + 1) w, hw⟩ =
      mk n ⟨NormedSpace.normalize (WithLp.toLp 2 fun j : Fin (n + 1) ↦ w.1 j.castSucc),
        mem_sphere_zero_iff_norm.2
          (norm_normalize (truncate_ne_zero_of_mk_ne_infinityPoint hw))⟩ := by
  let wp : PuncturedSphere n := ⟨w, hw⟩
  exact (ContinuousMap.congr_fun
    ((isOpenQuotientMap_puncturedSphereProj n).isQuotientMap.lift_comp
      (puncturedRetractionSphereMap n) (factorsThrough_puncturedRetractionSphereMap n)) wp).trans
    (congrArg (mk n) (Subtype.ext (coe_normalizeToSphere_apply _ _ _ wp)))

/-- `puncturedRetraction n` is a strict retraction onto `CPⁿ`: `r_n (ι_n (q)) = q`. -/
@[simp, grind =]
theorem puncturedRetraction_puncturedCastSuccMap {n : ℕ} (q : ComplexProjectiveSpace n) :
    puncturedRetraction n (puncturedCastSuccMap n q) = q := by
  induction q using ComplexProjectiveSpace.inductionOn with | h v => ?_
  have hw : mk (n + 1) ((castLELinearIsometry (Nat.le_succ n)).unitSphereMap v) ≠
      infinityPoint n := (castSuccEmb_mk n v) ▸ castSuccEmb_ne_infinityPoint (mk n v)
  rw [show puncturedCastSuccMap n (mk n v) =
      ⟨mk (n + 1) ((castLELinearIsometry (Nat.le_succ n)).unitSphereMap v), hw⟩ from
      Subtype.ext (castSuccEmb_mk n v), puncturedRetraction_mk]
  refine congrArg (mk n) (Subtype.ext ?_)
  have htrunc : (WithLp.toLp 2 (fun j : Fin (n + 1) ↦
      (((castLELinearIsometry (Nat.le_succ n)).unitSphereMap v :
        EuclideanSpace ℂ (Fin (n + 2))) j.castSucc)) : EuclideanSpace ℂ (Fin (n + 1))) = v.1 :=
    PiLp.ext fun j ↦ by
      simpa [LinearIsometry.coe_unitSphereMap_apply] using
        castLELinearIsometry_succ_apply_castSucc n v.1 j
  change NormedSpace.normalize _ = v.1
  rw [htrunc, normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.1 v.2)]

private def puncturedHomotopySphereMap (n : ℕ) :
    C(unitInterval × PuncturedSphere n,
      ({infinityPoint n}ᶜ : Set (ComplexProjectiveSpace (n + 1)))) where
  toFun tw :=
    ⟨mk (n + 1) ⟨NormedSpace.normalize (puncturedInterp tw.1 tw.2.1.1),
        mem_sphere_zero_iff_norm.2
          (norm_normalize (puncturedInterp_ne_zero_of_mk_ne_infinityPoint tw.1 tw.2.2))⟩,
      mk_normalize_puncturedInterp_ne_infinityPoint tw.1 tw.2.2⟩
  continuous_toFun := by
    let rawInterp : unitInterval × PuncturedSphere n → EuclideanSpace ℂ (Fin (n + 2)) :=
      fun tw ↦ puncturedInterp tw.1 tw.2.1.1
    have hraw_cont : Continuous rawInterp :=
      (continuous_puncturedInterp n).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp
          (continuous_subtype_val.comp continuous_snd)))
    have hraw_ne : ∀ tw, rawInterp tw ≠ 0 :=
      fun tw ↦ puncturedInterp_ne_zero_of_mk_ne_infinityPoint tw.1 tw.2.2
    exact Continuous.subtype_mk
      (((continuous_mk (n + 1)).comp
        (normalizeToSphere rawInterp hraw_cont hraw_ne).continuous).congr fun tw ↦
        congrArg (mk (n + 1)) (Subtype.ext (coe_normalizeToSphere_apply _ _ _ tw))) _

private theorem factorsThrough_puncturedHomotopySphereMap (n : ℕ) :
    Function.FactorsThrough (puncturedHomotopySphereMap n)
      ((ContinuousMap.id unitInterval).prodMap (puncturedSphereProj n)) := by
  rintro ⟨t₁, w₁⟩ ⟨t₂, w₂⟩ htw
  obtain rfl : t₁ = t₂ := congrArg Prod.fst htw
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff (n + 1) w₁.1 w₂.1).1 (congrArg (Subtype.val ∘ Prod.snd) htw)
  refine Subtype.ext ?_
  have hvec : NormedSpace.normalize (puncturedInterp t₁ w₁.1.1) =
      (c : ℂ) • NormedSpace.normalize (puncturedInterp t₁ w₂.1.1) := by
    rw [show w₁.1.1 = (c : ℂ) • w₂.1.1 by
      simpa [Sphere.coe_sphere_smul] using (congrArg Subtype.val hc).symm,
      puncturedInterp_smul, normalize_smul_unitSphere]
  have hsub : (⟨NormedSpace.normalize (puncturedInterp t₁ w₁.1.1),
      mem_sphere_zero_iff_norm.2
        (norm_normalize (puncturedInterp_ne_zero_of_mk_ne_infinityPoint t₁ w₁.2))⟩ :
        sphere (0 : EuclideanSpace ℂ (Fin (n + 2))) 1) =
      c • ⟨NormedSpace.normalize (puncturedInterp t₁ w₂.1.1),
        mem_sphere_zero_iff_norm.2
          (norm_normalize (puncturedInterp_ne_zero_of_mk_ne_infinityPoint t₁ w₂.2))⟩ :=
    Subtype.ext <| by simpa [Sphere.coe_sphere_smul] using hvec
  change mk (n + 1) _ = mk (n + 1) _
  rw [hsub, mk_smul]

private def puncturedHomotopyBaseMap (n : ℕ) :
    C(unitInterval × ({infinityPoint n}ᶜ : Set (ComplexProjectiveSpace (n + 1))),
      ({infinityPoint n}ᶜ : Set (ComplexProjectiveSpace (n + 1)))) :=
  (((IsOpenQuotientMap.id (X := unitInterval)).prodMap
    (isOpenQuotientMap_puncturedSphereProj n)).isQuotientMap).lift
    (puncturedHomotopySphereMap n) (factorsThrough_puncturedHomotopySphereMap n)

private theorem coe_puncturedHomotopyBaseMap_mk (n : ℕ) (t : unitInterval)
    {w : sphere (0 : EuclideanSpace ℂ (Fin (n + 2))) 1} (hw : mk (n + 1) w ≠ infinityPoint n) :
    (puncturedHomotopyBaseMap n (t, ⟨mk (n + 1) w, hw⟩) : ComplexProjectiveSpace (n + 1)) =
      mk (n + 1) ⟨NormedSpace.normalize (puncturedInterp t w.1),
        mem_sphere_zero_iff_norm.2
          (norm_normalize (puncturedInterp_ne_zero_of_mk_ne_infinityPoint t hw))⟩ :=
  congrArg Subtype.val <| ContinuousMap.congr_fun
    ((((IsOpenQuotientMap.id (X := unitInterval)).prodMap
      (isOpenQuotientMap_puncturedSphereProj n)).isQuotientMap).lift_comp
      (puncturedHomotopySphereMap n) (factorsThrough_puncturedHomotopySphereMap n))
    (t, (⟨w, hw⟩ : PuncturedSphere n))

/-- Strong deformation retraction homotopy from `id` to `puncturedCastSuccMap n ∘
puncturedRetraction n` on `CPⁿ⁺¹ \ {infinityPoint n}`. -/
def puncturedDeformationHomotopy (n : ℕ) :
    ContinuousMap.Homotopy
      (ContinuousMap.id ({infinityPoint n}ᶜ : Set (ComplexProjectiveSpace (n + 1))))
      ((puncturedCastSuccMap n).comp (puncturedRetraction n)) where
  toContinuousMap := puncturedHomotopyBaseMap n
  map_zero_left := by
    rintro ⟨p, hp⟩; obtain ⟨w, rfl⟩ := mk_surjective (n + 1) p
    refine Subtype.ext ((coe_puncturedHomotopyBaseMap_mk n 0 hp).trans ?_)
    refine congrArg (mk (n + 1)) (Subtype.ext ?_)
    change NormedSpace.normalize (puncturedInterp 0 w.1) = w.1
    rw [puncturedInterp_zero, normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.1 w.2)]
  map_one_left := by
    rintro ⟨p, hp⟩; obtain ⟨w, rfl⟩ := mk_surjective (n + 1) p
    have hw : mk (n + 1) w ≠ infinityPoint n := hp
    refine Subtype.ext ((coe_puncturedHomotopyBaseMap_mk n 1 hw).trans ?_)
    change _ = castSuccEmb n (puncturedRetraction n ⟨mk (n + 1) w, hw⟩)
    rw [puncturedRetraction_mk, castSuccEmb_mk]
    refine congrArg (mk (n + 1)) (Subtype.ext ?_)
    rw [LinearIsometry.coe_unitSphereMap_apply]
    change NormedSpace.normalize (puncturedInterp 1 w.1) =
      castLELinearIsometry (Nat.le_succ n)
        (NormedSpace.normalize (WithLp.toLp 2 fun j : Fin (n + 1) ↦ w.1 j.castSucc))
    rw [puncturedInterp_one]
    simp only [NormedSpace.normalize, (castLELinearIsometry (Nat.le_succ n)).norm_map]
    exact (((castLELinearIsometry (Nat.le_succ n)).toLinearMap.restrictScalars ℝ).map_smul _ _).symm

/-- Explicit value of `puncturedDeformationHomotopy` on unit-sphere representatives. -/
@[simp, grind =]
theorem coe_puncturedDeformationHomotopy_mk (n : ℕ) (t : unitInterval)
    {w : sphere (0 : EuclideanSpace ℂ (Fin (n + 2))) 1} (hw : mk (n + 1) w ≠ infinityPoint n) :
    (puncturedDeformationHomotopy n (t, ⟨mk (n + 1) w, hw⟩) : ComplexProjectiveSpace (n + 1)) =
      mk (n + 1) ⟨NormedSpace.normalize (puncturedInterp t w.1),
        mem_sphere_zero_iff_norm.2
          (norm_normalize (puncturedInterp_ne_zero_of_mk_ne_infinityPoint t hw))⟩ :=
  coe_puncturedHomotopyBaseMap_mk n t hw

/-- `puncturedDeformationHomotopy n` fixes `puncturedCastSuccMap n q` at every `t ∈ [0, 1]`. -/
@[simp, grind =]
theorem puncturedDeformationHomotopy_puncturedCastSuccMap {n : ℕ} (t : unitInterval)
    (q : ComplexProjectiveSpace n) :
    puncturedDeformationHomotopy n (t, puncturedCastSuccMap n q) = puncturedCastSuccMap n q := by
  induction q using ComplexProjectiveSpace.inductionOn with | h v => ?_
  let w := (castLELinearIsometry (Nat.le_succ n)).unitSphereMap v
  have hw : mk (n + 1) w ≠ infinityPoint n :=
    (castSuccEmb_mk n v) ▸ castSuccEmb_ne_infinityPoint (mk n v)
  ext1
  rw [show puncturedCastSuccMap n (mk n v) = ⟨mk (n + 1) w, hw⟩ from
    Subtype.ext (castSuccEmb_mk n v), coe_puncturedDeformationHomotopy_mk]
  have hinterp : puncturedInterp t w.1 = w.1 :=
    PiLp.ext fun i ↦ Fin.lastCases (by simp [w]) (fun _ ↦ by simp) i
  refine congrArg (mk (n + 1)) (Subtype.ext ?_)
  change NormedSpace.normalize (puncturedInterp t w.1) = w.1
  rw [hinterp, normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.1 w.2)]

/-- Canonical homotopy equivalence between `CPⁿ⁺¹ \ {infinityPoint n}` and `CPⁿ`. -/
def puncturedHomotopyEquiv (n : ℕ) :
    ContinuousMap.HomotopyEquiv
      ({infinityPoint n}ᶜ : Set (ComplexProjectiveSpace (n + 1)))
      (ComplexProjectiveSpace n) where
  toFun := puncturedRetraction n
  invFun := puncturedCastSuccMap n
  left_inv := ⟨(puncturedDeformationHomotopy n).symm⟩
  right_inv := by
    rw [show (puncturedRetraction n).comp (puncturedCastSuccMap n) =
      ContinuousMap.id (ComplexProjectiveSpace n) from
      ContinuousMap.ext fun q ↦ puncturedRetraction_puncturedCastSuccMap q]

/-- Explicit forward-map formula for `puncturedHomotopyEquiv`. -/
@[simp, grind =]
theorem puncturedHomotopyEquiv_apply (n : ℕ)
    (x : ({infinityPoint n}ᶜ : Set (ComplexProjectiveSpace (n + 1)))) :
    puncturedHomotopyEquiv n x = puncturedRetraction n x := (rfl)

/-- Explicit inverse-map formula for `puncturedHomotopyEquiv`. -/
@[simp, grind =]
theorem puncturedHomotopyEquiv_symm_apply (n : ℕ) (q : ComplexProjectiveSpace n) :
    (puncturedHomotopyEquiv n).symm q = puncturedCastSuccMap n q := (rfl)

/-- For every `p ∈ CPⁿ⁺¹`, `CPⁿ⁺¹ \ {p}` is homeomorphic to `CPⁿ⁺¹ \ {infinityPoint n}`. -/
theorem nonempty_homeomorph_compl_singleton_infinityPoint (n : ℕ)
    (p : ComplexProjectiveSpace (n + 1)) :
    Nonempty (({p}ᶜ : Set (ComplexProjectiveSpace (n + 1))) ≃ₜ
      ({infinityPoint n}ᶜ : Set (ComplexProjectiveSpace (n + 1)))) := by
  obtain ⟨A, hA⟩ := MulAction.exists_smul_eq (unitaryGroup (Fin (n + 2)) ℂ) p (infinityPoint n)
  refine ⟨{
    toFun := fun x ↦ ⟨A • x.1, fun hmem ↦ x.2 <|
      mem_singleton_iff.2 (MulAction.injective A ((mem_singleton_iff.1 hmem).trans hA.symm))⟩
    invFun := fun y ↦ ⟨A⁻¹ • y.1, fun hmem ↦ y.2 <| mem_singleton_iff.2 <| by
      have hy : A • (A⁻¹ • y.1) = A • p := congrArg (A • ·) (mem_singleton_iff.1 hmem)
      rwa [smul_inv_smul, hA] at hy⟩
    left_inv := fun x ↦ Subtype.ext (inv_smul_smul A x.1)
    right_inv := fun y ↦ Subtype.ext (smul_inv_smul A y.1)
    continuous_toFun :=
      Continuous.subtype_mk ((continuous_const_smul A).comp continuous_subtype_val) _
    continuous_invFun :=
      Continuous.subtype_mk ((continuous_const_smul A⁻¹).comp continuous_subtype_val) _
  }⟩

/-- For every `p ∈ CPⁿ⁺¹`, the punctured space `CPⁿ⁺¹ \ {p}` is homotopy equivalent to `CPⁿ`. -/
theorem nonempty_homotopyEquiv_compl_singleton (n : ℕ) (p : ComplexProjectiveSpace (n + 1)) :
    Nonempty (ContinuousMap.HomotopyEquiv
      ({p}ᶜ : Set (ComplexProjectiveSpace (n + 1))) (ComplexProjectiveSpace n)) :=
  let ⟨e⟩ := nonempty_homeomorph_compl_singleton_infinityPoint n p
  ⟨e.toHomotopyEquiv.trans (puncturedHomotopyEquiv n)⟩

end PuncturedRetraction

end TauCeti.ComplexProjectiveSpace

end
