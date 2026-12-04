/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom
public import TauCeti.Topology.Homotopy.Cube.Radius

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjectiveFlagSplit
import all TauCeti.Topology.Homotopy.Cube.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

/-!
# Hopf Homeomorphism and `4 × 2` Orthogonal-Rotation Block Calculus

Provides the geometric and linear-algebraic machinery for the Bott external product on complex
Grassmannians:

1. **Hopf Homeomorphism `ℂP¹ ≃ₜ S²` and Base Sphere Bundle**: constructs the explicit Hopf
   homeomorphism `cp1HomeomorphSphereTwo` and exhibits the tautological line bundle on `S²` with
   nonzero first Newton power sum (`exists_sphere_bundle_base`).
2. **Collar Rescaling on Cubes**: defines `collarRescale` for iterated loops `Ω^(Fin k) X x₀` and
   proves homotopy to the original sphere map (`collarRescale_homotopic`).
3. **`4 × 2` Orthogonal-Rotation Block Operators**: defines continuous rotation weights
   `rotX, rotY, rotCos`, the isometric identification `fourBlockIso`, the `4 × 4` block rotation
   operator `blockRotCLM`, the partial-isometry orthogonal-projection identity
   `starProjection_map_of_inner_eq`, and ambient-coordinate permutation invariance of Chern classes
   (`chernClass_eq_of_coordEquiv`).
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Metric Module MonoidalCategory Set Topology TauCeti
open TauCeti.finiteGrassmannian
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexChernClass
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjectiveFlagSplit
open scoped BigOperators DirectSum InnerProductSpace Topology Topology.Homotopy unitInterval

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.BottBlockRotation

local notation "mZ" => intUnitMod

attribute [local instance high] ModuleCat.instLinear

/-! ### 1. Hopf Homeomorphism `ℂP¹ ≃ₜ S²` and Base Sphere Bundle -/

section HopfBaseCase

private def hopfMapRaw (z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 ![2 * (z.1 0 * star (z.1 1)).re,
      2 * (z.1 0 * star (z.1 1)).im, ‖z.1 0‖ ^ 2 - ‖z.1 1‖ ^ 2], by
    have hz : ‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 = 1 := by
      have h1 : ‖z.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp z.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
      simpa only [Real.norm_eq_abs, sq_abs] using h1
    rw [mem_sphere_zero_iff_norm]
    have hreim : (z.1 0 * star (z.1 1)).re ^ 2 + (z.1 0 * star (z.1 1)).im ^ 2 =
        ‖z.1 0‖ ^ 2 * ‖z.1 1‖ ^ 2 := by
      have hsq := Complex.sq_norm (z.1 0 * star (z.1 1))
      rw [Complex.normSq_apply, norm_mul, norm_star, mul_pow] at hsq
      linarith
    have hsq : ‖(WithLp.toLp 2 ![2 * (z.1 0 * star (z.1 1)).re,
        2 * (z.1 0 * star (z.1 1)).im, ‖z.1 0‖ ^ 2 - ‖z.1 1‖ ^ 2] :
        EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![2 * (z.1 0 * star (z.1 1)).re,
      2 * (z.1 0 * star (z.1 1)).im, ‖z.1 0‖ ^ 2 - ‖z.1 1‖ ^ 2] : EuclideanSpace ℝ (Fin 3))]⟩

private lemma hopfMapRaw_smul (c : sphere (0 : ℂ) 1)
    (z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    hopfMapRaw (c • z) = hopfMapRaw z := by
  have hc1 : ‖(c : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp c.2
  have hcs : (c : ℂ) * star (c : ℂ) = 1 := by
    change (c : ℂ) * starRingEnd ℂ (c : ℂ) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc1]; norm_num
  have hprod : ((c • z).1 0) * star ((c • z).1 1) = z.1 0 * star (z.1 1) := by
    change ((c : ℂ) * z.1 0) * star ((c : ℂ) * z.1 1) = z.1 0 * star (z.1 1)
    rw [star_mul]
    linear_combination (z.1 0 * star (z.1 1)) * hcs
  have hn0 : ‖(c • z).1 0‖ = ‖z.1 0‖ := by
    change ‖(c : ℂ) * z.1 0‖ = ‖z.1 0‖; rw [norm_mul, hc1, one_mul]
  have hn1 : ‖(c • z).1 1‖ = ‖z.1 1‖ := by
    change ‖(c : ℂ) * z.1 1‖ = ‖z.1 1‖; rw [norm_mul, hc1, one_mul]
  refine Subtype.ext (PiLp.ext fun i ↦ ?_)
  fin_cases i
  · change 2 * ((c • z).1 0 * star ((c • z).1 1)).re = 2 * (z.1 0 * star (z.1 1)).re
    rw [hprod]
  · change 2 * ((c • z).1 0 * star ((c • z).1 1)).im = 2 * (z.1 0 * star (z.1 1)).im
    rw [hprod]
  · change ‖(c • z).1 0‖ ^ 2 - ‖(c • z).1 1‖ ^ 2 = ‖z.1 0‖ ^ 2 - ‖z.1 1‖ ^ 2
    rw [hn0, hn1]

private lemma continuous_hopfMapRaw : Continuous hopfMapRaw := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have hc0 : Continuous (fun z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦ z.1 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
  have hc1 : Continuous (fun z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦ z.1 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
  fin_cases i
  · exact continuous_const.mul (Complex.continuous_re.comp (hc0.mul (continuous_star.comp hc1)))
  · exact continuous_const.mul (Complex.continuous_im.comp (hc0.mul (continuous_star.comp hc1)))
  · exact (hc0.norm.pow 2).sub (hc1.norm.pow 2)

/-- **Hopf Homeomorphism** `ℂP¹ ≃ₜ S²` via
`[z₀ : z₁] ↦ (2 Re(z₀ z̄₁), 2 Im(z₀ z̄₁), ‖z₀‖² - ‖z₁‖²)` (`\label{thm:sct-bbr-hopf}`). -/
def cp1HomeomorphSphereTwo :
    ComplexProjectiveSpace 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  let f : ComplexProjectiveSpace 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ComplexProjectiveSpace.lift 1 hopfMapRaw hopfMapRaw_smul
  have hf_cont : Continuous f :=
    (ComplexProjectiveSpace.isOpenQuotientMap_mk 1).isQuotientMap.continuous_iff.mpr
      (continuous_hopfMapRaw.congr fun z ↦
        (ComplexProjectiveSpace.lift_mk 1 hopfMapRaw hopfMapRaw_smul z).symm)
  have hf_bij : Function.Bijective f := by
    constructor
    · intro p q hpq
      induction p using ComplexProjectiveSpace.inductionOn with | h z =>
      induction q using ComplexProjectiveSpace.inductionOn with | h w =>
      simp only [f, ComplexProjectiveSpace.lift_mk] at hpq
      have h0 : 2 * (z.1 0 * star (z.1 1)).re = 2 * (w.1 0 * star (w.1 1)).re :=
        congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ v.1 0) hpq
      have h1 : 2 * (z.1 0 * star (z.1 1)).im = 2 * (w.1 0 * star (w.1 1)).im :=
        congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ v.1 1) hpq
      have h2 : ‖z.1 0‖ ^ 2 - ‖z.1 1‖ ^ 2 = ‖w.1 0‖ ^ 2 - ‖w.1 1‖ ^ 2 :=
        congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ v.1 2) hpq
      have hz : ‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 = 1 := by
        have hsq : ‖z.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp z.2, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
        simpa only [Real.norm_eq_abs, sq_abs] using hsq
      have hw : ‖w.1 0‖ ^ 2 + ‖w.1 1‖ ^ 2 = 1 := by
        have hsq : ‖w.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp w.2, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
        simpa only [Real.norm_eq_abs, sq_abs] using hsq
      have hn0 : ‖z.1 0‖ = ‖w.1 0‖ := by nlinarith [norm_nonneg (z.1 0), norm_nonneg (w.1 0)]
      have hn1 : ‖z.1 1‖ = ‖w.1 1‖ := by nlinarith [norm_nonneg (z.1 1), norm_nonneg (w.1 1)]
      have hprod : z.1 0 * star (z.1 1) = w.1 0 * star (w.1 1) :=
        Complex.ext (by linarith) (by linarith)
      rw [ComplexProjectiveSpace.mk_eq_mk_iff]
      by_cases hz0 : z.1 0 = 0
      · have hw0 : w.1 0 = 0 := norm_eq_zero.mp (hn0.symm.trans (by simp [hz0]))
        have hw1_ne : w.1 1 ≠ 0 := fun h ↦ by
          have : (1 : ℝ) = 0 := by rw [← hw, hw0, h]; simp
          norm_num at this
        let c : sphere (0 : ℂ) 1 := ⟨z.1 1 * (w.1 1)⁻¹, by
          rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, hn1,
            mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw1_ne)]⟩
        refine ⟨c, Subtype.ext ?_⟩
        ext i; fin_cases i
        · change (c : ℂ) * w.1 0 = z.1 0; simp [hz0, hw0]
        · change z.1 1 * (w.1 1)⁻¹ * w.1 1 = z.1 1; rw [inv_mul_cancel_right₀ hw1_ne]
      · have hw0_ne : w.1 0 ≠ 0 := fun h ↦ hz0 (norm_eq_zero.mp (hn0.trans (by simp [h])))
        let c : sphere (0 : ℂ) 1 := ⟨z.1 0 * (w.1 0)⁻¹, by
          rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, hn0,
            mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0_ne)]⟩
        have hc1 : (c : ℂ) * star (c : ℂ) = 1 := by
          change (c : ℂ) * starRingEnd ℂ (c : ℂ) = 1
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp c.2]
          norm_num
        refine ⟨c, Subtype.ext ?_⟩
        ext i; fin_cases i
        · change z.1 0 * (w.1 0)⁻¹ * w.1 0 = z.1 0; rw [inv_mul_cancel_right₀ hw0_ne]
        · change (c : ℂ) * w.1 1 = z.1 1
          have hcw0 : (c : ℂ) * w.1 0 = z.1 0 := inv_mul_cancel_right₀ hw0_ne _
          have hst : z.1 0 * star ((c : ℂ) * w.1 1) = z.1 0 * star (z.1 1) := by
            rw [star_mul, hprod, ← hcw0]
            calc (c : ℂ) * w.1 0 * (star (w.1 1) * star (c : ℂ))
                = ((c : ℂ) * star (c : ℂ)) * (w.1 0 * star (w.1 1)) := by ring
              _ = w.1 0 * star (w.1 1) := by rw [hc1, one_mul]
          exact star_injective (mul_left_cancel₀ hz0 hst)
    · intro y
      set a : ℝ := y.1 0; set b : ℝ := y.1 1; set d : ℝ := y.1 2
      have habd : a ^ 2 + b ^ 2 + d ^ 2 = 1 := by
        have h1 : ‖y.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp y.2, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
        simpa only [Real.norm_eq_abs, sq_abs] using h1
      by_cases hd : d = -1
      · have ha0 : a = 0 := by nlinarith
        have hb0 : b = 0 := by nlinarith
        let z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
          ⟨WithLp.toLp 2 ![0, 1], by
            rw [mem_sphere_zero_iff_norm]
            have hsq : ‖(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
            nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℂ (Fin 2))]⟩
        refine ⟨ComplexProjectiveSpace.mk 1 z, Subtype.ext ?_⟩
        ext i; fin_cases i
        · simp [f, hopfMapRaw, z, a, ha0]
        · simp [f, hopfMapRaw, z, b, hb0]
        · simp [f, hopfMapRaw, z, d, hd]
      · have hd1 : 0 < 1 + d := by
          have : d ≥ -1 := by nlinarith
          exact lt_of_le_of_ne (by linarith) (fun h ↦ hd (by linarith))
        set r : ℝ := Real.sqrt ((1 + d) / 2)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
        have hr_sq : r ^ 2 = (1 + d) / 2 := Real.sq_sqrt (by linarith)
        let z1 : ℂ := ⟨a / (2 * r), -b / (2 * r)⟩
        have hz1_sq : ‖z1‖ ^ 2 = (1 - d) / 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          change (a / (2 * r)) * (a / (2 * r)) + (-b / (2 * r)) * (-b / (2 * r)) = (1 - d) / 2
          have h4r : (2 * r) ^ 2 = 2 * (1 + d) := by nlinarith
          have hne : (2 * r) ^ 2 ≠ 0 := by positivity
          field_simp [hr_pos.ne']
          nlinarith
        let z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
          ⟨WithLp.toLp 2 ![(r : ℂ), z1], by
            rw [mem_sphere_zero_iff_norm]
            have hsq : ‖(WithLp.toLp 2 ![(r : ℂ), z1] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
                Complex.norm_real, Real.norm_eq_abs, sq_abs, hz1_sq]
              linarith
            nlinarith [norm_nonneg (WithLp.toLp 2 ![(r : ℂ), z1] : EuclideanSpace ℂ (Fin 2))]⟩
        refine ⟨ComplexProjectiveSpace.mk 1 z, Subtype.ext ?_⟩
        ext i; fin_cases i
        · simp only [f, ComplexProjectiveSpace.lift_mk, hopfMapRaw, z, WithLp.ofLp_toLp,
            Matrix.cons_val_zero, Matrix.cons_val_one, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          change 2 * (r * (a / (2 * r))) = a
          field_simp [hr_pos.ne']
        · simp only [f, ComplexProjectiveSpace.lift_mk, hopfMapRaw, z, WithLp.ofLp_toLp,
            Matrix.cons_val_zero, Matrix.cons_val_one, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
          change 2 * (r * -(-b / (2 * r))) = b
          field_simp [hr_pos.ne']
        · simp only [f, ComplexProjectiveSpace.lift_mk, hopfMapRaw, z, WithLp.ofLp_toLp,
            Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real,
            Real.norm_eq_abs, sq_abs, hz1_sq]
          change r ^ 2 - (1 - d) / 2 = d
          linarith
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont

/-- **Base Sphere Bundle (`m = 0`)**: the tautological line bundle over `S² ≃ₜ ℂP¹` defines a loop
`p : Ω^(Fin 2) (buStage 1) L₀` with nonzero first Newton power sum
(`\label{thm:sct-bbr-base}`). -/
theorem exists_sphere_bundle_base :
    ∃ (L₀ : buStage 1) (p : Ω^ (Fin 2) (buStage 1) L₀),
      newtonPowerSum (GenLoop.toSphere p) 1 ≠ 0 := by
  let e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ finiteGrassmannian ℂ 1 2 :=
    cp1HomeomorphSphereTwo.symm.trans (ComplexProjectiveSpace.grassmannianHomeomorph 1)
  let q : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, buStage 1) := ⟨e, e.continuous⟩
  let p : Ω^ (Fin 2) (buStage 1) (q (sphereNorthPole 2)) :=
    (GenLoop.sphereEquiv 2 (buStage 1) (q (sphereNorthPole 2))).symm ⟨q, rfl⟩
  refine ⟨q (sphereNorthPole 2), p, ?_⟩
  have hToS : GenLoop.toSphere p = q := by
    ext s; obtain ⟨z, rfl⟩ := cubeToSphere_surjective 2 s; simp [p]
  rw [hToS]
  have hs1 : newtonPowerSum q 1 = firstChernLine q := by
    have hE := evenHomog_newtonPowerSum q 1
    rw [newtonPoly_pos_eq (by omega), show Finset.Ioo 0 1 = ∅ by decide, Finset.sum_empty,
      sub_zero] at hE
    simp only [Nat.cast_one, mul_one, Even.neg_one_pow ⟨1, rfl⟩, one_mul,
      MvPolynomial.aeval_X] at hE
    have h1 := congrArg (fun w : (TopCat.of _).EvenSingularCohomologyRing ℤ ↦ w 1) hE
    simp only [evenHomog_apply_same] at h1
    exact h1.trans (chernClass_one_eq_firstChernLine q)
  rw [hs1]
  have hComp : q = (⟨ComplexProjectiveSpace.grassmannianHomeomorph 1,
        (ComplexProjectiveSpace.grassmannianHomeomorph 1).continuous⟩ :
      C(ComplexProjectiveSpace 1, finiteGrassmannian ℂ 1 2)).comp
      ⟨cp1HomeomorphSphereTwo.symm, cp1HomeomorphSphereTwo.symm.continuous⟩ :=
    ContinuousMap.ext fun _ ↦ rfl
  rw [hComp, firstChernLine_comp]
  intro h0
  let isoH : TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≅
      TopCat.of (ComplexProjectiveSpace 1) := TopCat.isoOfHomeo cp1HomeomorphSphereTwo.symm
  have _ : IsIso (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) isoH.hom 2) :=
    TopCat.isIso_singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      isoH.hom isoH.inv (by rw [isoH.hom_inv_id]; exact ContinuousMap.Homotopy.refl _)
      (by rw [isoH.inv_hom_id]; exact ContinuousMap.Homotopy.refl _) 2
  have hInj := (asIso (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
    isoH.hom 2)).toLinearEquiv.injective
  exact ground_and_sharpness_grassmannLineChern.1 (hInj (h0.trans (map_zero _).symm))

end HopfBaseCase

/-! ### 2. Collar Rescaling on Cubes -/

section CollarRescale

/-- Points of cube radius `≥ 1/2` are mapped into the cube boundary by `cubeScale 2`. -/
theorem cubeScale_two_mem_boundary {k : ℕ} {z : I^(Fin k)}
    (hz : (1 / 2 : ℝ) ≤ cubeRadius z) : cubeScale 2 z ∈ Cube.boundary (Fin k) := by
  have hex : ∃ i : Fin k, (1 / 4 : ℝ) ≤ |(z i : ℝ) - 1 / 2| := by
    by_contra hall; push Not at hall
    have hlt : dist z (cubeCenter : I^(Fin k)) < 1 / 4 :=
      (dist_pi_lt_iff (by norm_num)).mpr fun i ↦ by
        rw [dist_apply_cubeCenter]; exact hall i
    rw [cubeRadius_def] at hz
    linarith
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, ?_⟩
  rcases le_or_gt (1 / 2 : ℝ) (z i : ℝ) with hge | hlt
  · right; apply Subtype.ext
    rw [abs_of_nonneg (by linarith)] at hi
    exact congrArg Subtype.val (Set.projIcc_of_right_le zero_le_one (by linarith))
  · left; apply Subtype.ext
    rw [abs_of_neg (by linarith)] at hi
    exact congrArg Subtype.val (Set.projIcc_of_le_left zero_le_one (by linarith))

/-- Scaling a cube boundary point by `s ≥ 1` stays in the cube boundary. -/
theorem cubeScale_mem_boundary_of_mem_boundary {k : ℕ} {s : ℝ} (hs : 1 ≤ s)
    {z : I^(Fin k)} (hz : z ∈ Cube.boundary (Fin k)) :
    cubeScale s z ∈ Cube.boundary (Fin k) := by
  obtain ⟨i, h0 | h1⟩ := hz
  · refine ⟨i, Or.inl (Subtype.ext ?_)⟩
    have h0' : (z i : ℝ) = 0 := congrArg Subtype.val h0
    exact congrArg Subtype.val (Set.projIcc_of_le_left zero_le_one (by rw [h0']; linarith))
  · refine ⟨i, Or.inr (Subtype.ext ?_)⟩
    have h1' : (z i : ℝ) = 1 := congrArg Subtype.val h1
    exact congrArg Subtype.val (Set.projIcc_of_right_le zero_le_one (by rw [h1']; linarith))

/-- Collar-rescaled loop `z ↦ p (cubeScale 2 z)`, constant on the collar `cubeRadius z ≥ 1/2`
(`\label{def:sct-bbr-collar}`). -/
def collarRescale {k : ℕ} {X : Type} [TopologicalSpace X] {x₀ : X}
    (p : Ω^ (Fin k) X x₀) : Ω^ (Fin k) X x₀ :=
  ⟨⟨fun z ↦ p (cubeScale 2 z),
      p.1.continuous.comp (continuous_cubeScale.comp (continuous_const.prodMk continuous_id))⟩,
    fun z hz ↦ p.2 _ (cubeScale_mem_boundary_of_mem_boundary (by norm_num) hz)⟩

/-- Collar rescaling is homotopic to the original sphere map (`\label{lem:sct-bbr-collar-hom}`). -/
theorem collarRescale_homotopic {k : ℕ} [NeZero k] {X : Type} [TopologicalSpace X] {x₀ : X}
    (p : Ω^ (Fin k) X x₀) :
    (GenLoop.toSphere p).Homotopic (GenLoop.toSphere (collarRescale p)) := by
  let F : C(I × I^(Fin k), X) :=
    ⟨fun q ↦ p (cubeScale (1 + (q.1 : ℝ)) q.2),
      p.1.continuous.comp (continuous_cubeScale.comp
        ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk
          continuous_snd))⟩
  have hF : ∀ t, ∀ y ∈ Cube.boundary (Fin k), ∀ z ∈ Cube.boundary (Fin k), F (t, y) = F (t, z) :=
    fun t y hy z hz ↦ by
      have ht : 1 ≤ 1 + (t : ℝ) := by linarith [t.2.1]
      exact (p.2 _ (cubeScale_mem_boundary_of_mem_boundary ht hy)).trans
        (p.2 _ (cubeScale_mem_boundary_of_mem_boundary ht hz)).symm
  let H : C(I × sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, X) :=
    liftProdCubeToSphere F hF
  refine ⟨{ toContinuousMap := H, map_zero_left := fun s ↦ ?_, map_one_left := fun s ↦ ?_ }⟩
  · obtain ⟨z, rfl⟩ := cubeToSphere_surjective k s
    simp [H, F]
  · obtain ⟨z, rfl⟩ := cubeToSphere_surjective k s
    simp only [H, F, GenLoop.toSphere_cubeToSphere, collarRescale]
    norm_num; rfl

end CollarRescale

/-! ### 3. Continuous `4 × 2` Orthogonal-Rotation Block Operators -/

section BlockRotation

/-- Clamp to `[0, 1]`. -/
def rotClamp (t : ℝ) : ℝ := min 1 (max 0 t)

/-- Radial sine weight `max (rotClamp t₁) (rotClamp t₂)` on `[0, 1]²`. -/
def rotSin (t₁ t₂ : ℝ) : ℝ := max (rotClamp t₁) (rotClamp t₂)

/-- Radial cosine weight `√(1 - rotSin²)` on `[0, 1]²`. -/
def rotCos (t₁ t₂ : ℝ) : ℝ := Real.sqrt (1 - rotSin t₁ t₂ ^ 2)

/-- Euclidean norm of `(rotClamp t₁, rotClamp t₂)`. -/
def rotNorm (t₁ t₂ : ℝ) : ℝ := Real.sqrt (rotClamp t₁ ^ 2 + rotClamp t₂ ^ 2)

/-- First rotation coefficient `x(t₁, t₂)` vanishing when `t₂ = 0`. -/
def rotX (t₁ t₂ : ℝ) : ℝ :=
  if rotNorm t₁ t₂ = 0 then 0 else rotSin t₁ t₂ / rotNorm t₁ t₂ * rotClamp t₂

/-- Second rotation coefficient `y(t₁, t₂)` vanishing when `t₁ = 0`. -/
def rotY (t₁ t₂ : ℝ) : ℝ :=
  if rotNorm t₁ t₂ = 0 then 0 else rotSin t₁ t₂ / rotNorm t₁ t₂ * rotClamp t₁

private lemma rotClamp_nonneg (t : ℝ) : 0 ≤ rotClamp t := le_min zero_le_one (le_max_left 0 t)
private lemma rotClamp_le_one (t : ℝ) : rotClamp t ≤ 1 := min_le_left 1 _

private lemma continuous_rotClamp : Continuous rotClamp :=
  continuous_const.min (continuous_const.max continuous_id)

private lemma continuous_rotSin : Continuous (fun p : ℝ × ℝ ↦ rotSin p.1 p.2) :=
  (continuous_rotClamp.comp continuous_fst).max (continuous_rotClamp.comp continuous_snd)

/-- Continuity of `rotCos`. -/
theorem continuous_rotCos : Continuous (fun p : ℝ × ℝ ↦ rotCos p.1 p.2) :=
  Real.continuous_sqrt.comp (continuous_const.sub (continuous_rotSin.pow 2))

private lemma continuous_rotNorm : Continuous (fun p : ℝ × ℝ ↦ rotNorm p.1 p.2) :=
  Real.continuous_sqrt.comp
    (((continuous_rotClamp.comp continuous_fst).pow 2).add
      ((continuous_rotClamp.comp continuous_snd).pow 2))

/-- Unit-sphere identity `rotX² + rotY² + rotCos² = 1` (`\label{lem:sct-bbr-unit}`). -/
theorem rotX_sq_add_rotY_sq_add_rotCos_sq (t₁ t₂ : ℝ) :
    rotX t₁ t₂ ^ 2 + rotY t₁ t₂ ^ 2 + rotCos t₁ t₂ ^ 2 = 1 := by
  have hs0 : 0 ≤ rotSin t₁ t₂ := le_trans (rotClamp_nonneg t₁) (le_max_left _ _)
  have hs1 : rotSin t₁ t₂ ≤ 1 := max_le (rotClamp_le_one t₁) (rotClamp_le_one t₂)
  have hcos : rotCos t₁ t₂ ^ 2 = 1 - rotSin t₁ t₂ ^ 2 := Real.sq_sqrt (by nlinarith)
  by_cases hn : rotNorm t₁ t₂ = 0
  · have ha : rotClamp t₁ = 0 := by
      have hsq : rotClamp t₁ ^ 2 + rotClamp t₂ ^ 2 = 0 := by
        have := congrArg (· ^ 2) hn
        rwa [rotNorm, Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
      nlinarith
    have hb : rotClamp t₂ = 0 := by
      have hsq : rotClamp t₁ ^ 2 + rotClamp t₂ ^ 2 = 0 := by
        have := congrArg (· ^ 2) hn
        rwa [rotNorm, Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
      nlinarith
    simp [rotX, rotY, hn, hcos, rotSin, ha, hb]
  · have hnsq : rotNorm t₁ t₂ ^ 2 = rotClamp t₁ ^ 2 + rotClamp t₂ ^ 2 :=
      Real.sq_sqrt (by positivity)
    simp only [rotX, rotY, hn, ↓reduceIte, hcos]
    field_simp [hn]
    nlinarith

private lemma abs_rotX_le_rotSin (t₁ t₂ : ℝ) : |rotX t₁ t₂| ≤ rotSin t₁ t₂ := by
  have hs0 : 0 ≤ rotSin t₁ t₂ := le_trans (rotClamp_nonneg t₁) (le_max_left _ _)
  by_cases hn : rotNorm t₁ t₂ = 0
  · simp [rotX, hn, hs0]
  · have hn_pos : 0 < rotNorm t₁ t₂ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hn)
    have hb_le : rotClamp t₂ ≤ rotNorm t₁ t₂ := by
      have : rotClamp t₂ ^ 2 ≤ rotClamp t₁ ^ 2 + rotClamp t₂ ^ 2 := by nlinarith
      calc rotClamp t₂ = Real.sqrt (rotClamp t₂ ^ 2) := (Real.sqrt_sq (rotClamp_nonneg t₂)).symm
        _ ≤ rotNorm t₁ t₂ := Real.sqrt_le_sqrt this
    simp only [rotX, hn, ↓reduceIte]
    rw [abs_of_nonneg (mul_nonneg (div_nonneg hs0 hn_pos.le) (rotClamp_nonneg t₂))]
    calc rotSin t₁ t₂ / rotNorm t₁ t₂ * rotClamp t₂
        = rotSin t₁ t₂ * (rotClamp t₂ / rotNorm t₁ t₂) := by ring
      _ ≤ rotSin t₁ t₂ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hn_pos).mpr hb_le) hs0
      _ = rotSin t₁ t₂ := mul_one _

private lemma abs_rotY_le_rotSin (t₁ t₂ : ℝ) : |rotY t₁ t₂| ≤ rotSin t₁ t₂ := by
  have hs0 : 0 ≤ rotSin t₁ t₂ := le_trans (rotClamp_nonneg t₁) (le_max_left _ _)
  by_cases hn : rotNorm t₁ t₂ = 0
  · simp [rotY, hn, hs0]
  · have hn_pos : 0 < rotNorm t₁ t₂ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hn)
    have ha_le : rotClamp t₁ ≤ rotNorm t₁ t₂ := by
      have : rotClamp t₁ ^ 2 ≤ rotClamp t₁ ^ 2 + rotClamp t₂ ^ 2 := by nlinarith
      calc rotClamp t₁ = Real.sqrt (rotClamp t₁ ^ 2) := (Real.sqrt_sq (rotClamp_nonneg t₁)).symm
        _ ≤ rotNorm t₁ t₂ := Real.sqrt_le_sqrt this
    simp only [rotY, hn, ↓reduceIte]
    rw [abs_of_nonneg (mul_nonneg (div_nonneg hs0 hn_pos.le) (rotClamp_nonneg t₁))]
    calc rotSin t₁ t₂ / rotNorm t₁ t₂ * rotClamp t₁
        = rotSin t₁ t₂ * (rotClamp t₁ / rotNorm t₁ t₂) := by ring
      _ ≤ rotSin t₁ t₂ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hn_pos).mpr ha_le) hs0
      _ = rotSin t₁ t₂ := mul_one _

/-- Continuity of `rotX`. -/
theorem continuous_rotX : Continuous (fun p : ℝ × ℝ ↦ rotX p.1 p.2) := by
  rw [continuous_iff_continuousAt]; intro p
  by_cases hn : rotNorm p.1 p.2 = 0
  · have hsin0 : rotSin p.1 p.2 = 0 := by
      have hsq : rotClamp p.1 ^ 2 + rotClamp p.2 ^ 2 = 0 := by
        have := congrArg (· ^ 2) hn
        rwa [rotNorm, Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
      have ha : rotClamp p.1 = 0 := by nlinarith
      have hb : rotClamp p.2 = 0 := by nlinarith
      simp [rotSin, ha, hb]
    have hval0 : rotX p.1 p.2 = 0 := by simp [rotX, hn]
    rw [ContinuousAt, hval0]
    refine squeeze_zero_norm (a := fun q : ℝ × ℝ ↦ rotSin q.1 q.2) (fun q ↦ ?_) ?_
    · exact abs_rotX_le_rotSin q.1 q.2
    · simpa [ContinuousAt, hsin0] using continuous_rotSin.continuousAt (x := p)
  · have hopen : IsOpen {q : ℝ × ℝ | rotNorm q.1 q.2 ≠ 0} :=
      isOpen_ne.preimage continuous_rotNorm
    have hcont : ContinuousAt
        (fun q : ℝ × ℝ ↦ rotSin q.1 q.2 / rotNorm q.1 q.2 * rotClamp q.2) p :=
      ((continuous_rotSin.continuousAt.div continuous_rotNorm.continuousAt hn).mul
        (continuous_rotClamp.comp continuous_snd).continuousAt)
    refine hcont.congr ?_
    filter_upwards [hopen.mem_nhds hn] with q hq
    simp [rotX, hq]

/-- Continuity of `rotY`. -/
theorem continuous_rotY : Continuous (fun p : ℝ × ℝ ↦ rotY p.1 p.2) := by
  rw [continuous_iff_continuousAt]; intro p
  by_cases hn : rotNorm p.1 p.2 = 0
  · have hsin0 : rotSin p.1 p.2 = 0 := by
      have hsq : rotClamp p.1 ^ 2 + rotClamp p.2 ^ 2 = 0 := by
        have := congrArg (· ^ 2) hn
        rwa [rotNorm, Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
      have ha : rotClamp p.1 = 0 := by nlinarith
      have hb : rotClamp p.2 = 0 := by nlinarith
      simp [rotSin, ha, hb]
    have hval0 : rotY p.1 p.2 = 0 := by simp [rotY, hn]
    rw [ContinuousAt, hval0]
    refine squeeze_zero_norm (a := fun q : ℝ × ℝ ↦ rotSin q.1 q.2) (fun q ↦ ?_) ?_
    · exact abs_rotY_le_rotSin q.1 q.2
    · simpa [ContinuousAt, hsin0] using continuous_rotSin.continuousAt (x := p)
  · have hopen : IsOpen {q : ℝ × ℝ | rotNorm q.1 q.2 ≠ 0} :=
      isOpen_ne.preimage continuous_rotNorm
    have hcont : ContinuousAt
        (fun q : ℝ × ℝ ↦ rotSin q.1 q.2 / rotNorm q.1 q.2 * rotClamp q.1) p :=
      ((continuous_rotSin.continuousAt.div continuous_rotNorm.continuousAt hn).mul
        (continuous_rotClamp.comp continuous_fst).continuousAt)
    refine hcont.congr ?_
    filter_upwards [hopen.mem_nhds hn] with q hq
    simp [rotY, hq]

/-- Vanishing of `rotX` along `t₂ = 0`. -/
theorem rotX_eq_zero_of_snd_zero (t₁ : ℝ) : rotX t₁ 0 = 0 := by
  simp [rotX, rotClamp]

/-- Vanishing of `rotY` along `t₁ = 0`. -/
theorem rotY_eq_zero_of_fst_zero (t₂ : ℝ) : rotY 0 t₂ = 0 := by
  simp [rotY, rotClamp]

/-- Vanishing of `rotCos` whenever `t₁ = 1` or `t₂ = 1`. -/
theorem rotCos_eq_zero_of_one {t₁ t₂ : ℝ} (h : t₁ = 1 ∨ t₂ = 1) : rotCos t₁ t₂ = 0 := by
  have hs : rotSin t₁ t₂ = 1 := le_antisymm (max_le (rotClamp_le_one t₁) (rotClamp_le_one t₂)) <|
    by rcases h with rfl | rfl
       · exact le_trans (by simp [rotClamp]) (le_max_left _ _)
       · exact le_trans (by simp [rotClamp]) (le_max_right _ _)
  simp [rotCos, hs]

@[simp] theorem rotCos_zero_zero : rotCos 0 0 = 1 := by
  simp [rotCos, rotSin, rotClamp]

/-- Indexing equivalence `Fin 4 × Fin M ≃ Fin (4 * M)`. -/
def fourCopyEquiv (M : ℕ) : Fin 4 × Fin M ≃ Fin (4 * M) :=
  finProdFinEquiv

/-- Isometric equivalence identifying `(EuclideanSpace ℂ (Fin M))⁴` with
`EuclideanSpace ℂ (Fin (4 * M))`. -/
def fourBlockIso (M : ℕ) :
    (WithLp 2 (Fin 4 → EuclideanSpace ℂ (Fin M))) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (4 * M)) where
  toLinearEquiv :=
    { toFun := fun v ↦ WithLp.toLp 2 fun k ↦
        v ((fourCopyEquiv M).symm k).1 ((fourCopyEquiv M).symm k).2
      invFun := fun w ↦ WithLp.toLp 2 fun j ↦ WithLp.toLp 2 fun i ↦ w (fourCopyEquiv M (j, i))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ by ext j i; simp
      right_inv := fun w ↦ by ext k; simp }
  norm_map' := fun v ↦ by
    have hsq : ‖WithLp.toLp 2 (fun k ↦ v ((fourCopyEquiv M).symm k).1
        ((fourCopyEquiv M).symm k).2)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, PiLp.norm_sq_eq_of_L2]
      rw [← Equiv.sum_comp (fourCopyEquiv M)]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
    have hn1 : 0 ≤ ‖WithLp.toLp 2 (fun k ↦ v ((fourCopyEquiv M).symm k).1
        ((fourCopyEquiv M).symm k).2)‖ := norm_nonneg _
    have hn2 : 0 ≤ ‖v‖ := norm_nonneg _
    change ‖WithLp.toLp 2 (fun k ↦ v ((fourCopyEquiv M).symm k).1
        ((fourCopyEquiv M).symm k).2)‖ = ‖v‖
    nlinarith

/-- Evaluation of `(fourBlockIso M).symm` at block `(j, i)`. -/
@[simp] theorem fourBlockIso_symm_apply (M : ℕ) (w : EuclideanSpace ℂ (Fin (4 * M)))
    (j : Fin 4) (i : Fin M) :
    (fourBlockIso M).symm w j i = w (fourCopyEquiv M (j, i)) := by rfl

/-- The `4 × 4` block rotation operator `(a, b, c, d) ↦ (a + x c + y d, b - y c + x d, r c, r d)`
on `EuclideanSpace ℂ (Fin (4 * M))` (`\label{def:sct-bbr-rot}`). -/
def blockRotCLM (M : ℕ) (x y r : ℝ) :
    EuclideanSpace ℂ (Fin (4 * M)) →L[ℂ] EuclideanSpace ℂ (Fin (4 * M)) :=
  let raw : WithLp 2 (Fin 4 → EuclideanSpace ℂ (Fin M)) →ₗ[ℂ]
      WithLp 2 (Fin 4 → EuclideanSpace ℂ (Fin M)) :=
    { toFun := fun v ↦ WithLp.toLp 2 ![
        v 0 + (x : ℂ) • v 2 + (y : ℂ) • v 3,
        v 1 - (y : ℂ) • v 2 + (x : ℂ) • v 3,
        (r : ℂ) • v 2,
        (r : ℂ) • v 3]
      map_add' := fun u v ↦ by
        ext j i; fin_cases j <;> simp <;> ring
      map_smul' := fun c v ↦ by
        ext j i; fin_cases j <;> simp <;> ring }
  ((fourBlockIso M).toLinearEquiv.toLinearMap.comp
    (raw.comp (fourBlockIso M).symm.toLinearEquiv.toLinearMap)).toContinuousLinearMap

@[simp] theorem blockRotCLM_zero_zero_one (M : ℕ) : blockRotCLM M 0 0 1 = 1 := by
  apply ContinuousLinearMap.ext; intro z
  apply (fourBlockIso M).symm.injective
  ext j i; fin_cases j <;> simp [blockRotCLM]

/-- Continuity of `blockRotCLM M` in `(x, y, r)`. -/
theorem continuous_blockRotCLM (M : ℕ) :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ blockRotCLM M p.1 p.2.1 p.2.2) := by
  let e := (fourBlockIso M).toContinuousLinearEquiv
  let mk (f : WithLp 2 (Fin 4 → EuclideanSpace ℂ (Fin M)) →ₗ[ℂ]
      WithLp 2 (Fin 4 → EuclideanSpace ℂ (Fin M))) :
      EuclideanSpace ℂ (Fin (4 * M)) →L[ℂ] EuclideanSpace ℂ (Fin (4 * M)) :=
    e.toContinuousLinearMap.comp (f.toContinuousLinearMap.comp e.symm.toContinuousLinearMap)
  have hmk (f : WithLp 2 (Fin 4 → EuclideanSpace ℂ (Fin M)) →ₗ[ℂ]
      WithLp 2 (Fin 4 → EuclideanSpace ℂ (Fin M))) (w : EuclideanSpace ℂ (Fin (4 * M))) :
      (fourBlockIso M).symm (mk f w) = f ((fourBlockIso M).symm w) := by
    change (fourBlockIso M).symm (fourBlockIso M (f ((fourBlockIso M).symm w))) = _
    exact LinearIsometryEquiv.symm_apply_apply _ _
  let T0 : EuclideanSpace ℂ (Fin (4 * M)) →L[ℂ] EuclideanSpace ℂ (Fin (4 * M)) :=
    mk { toFun := fun v ↦ WithLp.toLp 2 ![v 0, v 1, 0, 0]
         map_add' := fun _ _ ↦ by ext j i; fin_cases j <;> simp
         map_smul' := fun _ _ ↦ by ext j i; fin_cases j <;> simp }
  let Tx : EuclideanSpace ℂ (Fin (4 * M)) →L[ℂ] EuclideanSpace ℂ (Fin (4 * M)) :=
    mk { toFun := fun v ↦ WithLp.toLp 2 ![v 2, v 3, 0, 0]
         map_add' := fun _ _ ↦ by ext j i; fin_cases j <;> simp
         map_smul' := fun _ _ ↦ by ext j i; fin_cases j <;> simp }
  let Ty : EuclideanSpace ℂ (Fin (4 * M)) →L[ℂ] EuclideanSpace ℂ (Fin (4 * M)) :=
    mk { toFun := fun v ↦ WithLp.toLp 2 ![v 3, -v 2, 0, 0]
         map_add' := fun _ _ ↦ by ext j i; fin_cases j <;> simp; abel
         map_smul' := fun _ _ ↦ by ext j i; fin_cases j <;> simp }
  let Tr : EuclideanSpace ℂ (Fin (4 * M)) →L[ℂ] EuclideanSpace ℂ (Fin (4 * M)) :=
    mk { toFun := fun v ↦ WithLp.toLp 2 ![0, 0, v 2, v 3]
         map_add' := fun _ _ ↦ by ext j i; fin_cases j <;> simp
         map_smul' := fun _ _ ↦ by ext j i; fin_cases j <;> simp }
  have hEq : (fun p : ℝ × ℝ × ℝ ↦ blockRotCLM M p.1 p.2.1 p.2.2) =
      fun p ↦ T0 + (p.1 : ℂ) • Tx + (p.2.1 : ℂ) • Ty + (p.2.2 : ℂ) • Tr := by
    funext ⟨x, y, r⟩
    apply ContinuousLinearMap.ext; intro w
    apply (fourBlockIso M).symm.injective
    have hL : (fourBlockIso M).symm (blockRotCLM M x y r w) =
        WithLp.toLp 2 ![(fourBlockIso M).symm w 0 + (x : ℂ) • (fourBlockIso M).symm w 2 +
          (y : ℂ) • (fourBlockIso M).symm w 3,
          (fourBlockIso M).symm w 1 - (y : ℂ) • (fourBlockIso M).symm w 2 +
          (x : ℂ) • (fourBlockIso M).symm w 3,
          (r : ℂ) • (fourBlockIso M).symm w 2,
          (r : ℂ) • (fourBlockIso M).symm w 3] := by
      change (fourBlockIso M).symm (fourBlockIso M _) = _
      exact LinearIsometryEquiv.symm_apply_apply _ _
    simp only [add_apply, smul_apply, map_add, map_smul,
      T0, Tx, Ty, Tr, hmk, hL]
    ext j i; fin_cases j <;> simp; ring
  rw [hEq]
  have hc1 : Continuous (fun p : ℝ × ℝ × ℝ ↦ (p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_fst
  have hc2 : Continuous (fun p : ℝ × ℝ × ℝ ↦ (p.2.1 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)
  have hc3 : Continuous (fun p : ℝ × ℝ × ℝ ↦ (p.2.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)
  exact ((continuous_const.add (hc1.smul continuous_const)).add
    (hc2.smul continuous_const)).add (hc3.smul continuous_const)

/-- The 4-block subspace `A × B × C × D` embedded inside `EuclideanSpace ℂ (Fin (4 * M))`. -/
def fourBlockSubspace {M : ℕ}
    (A B C D : Submodule ℂ (EuclideanSpace ℂ (Fin M))) :
    Submodule ℂ (EuclideanSpace ℂ (Fin (4 * M))) :=
  ({ carrier := {v : WithLp 2 (Fin 4 → EuclideanSpace ℂ (Fin M)) |
        v 0 ∈ A ∧ v 1 ∈ B ∧ v 2 ∈ C ∧ v 3 ∈ D}
     add_mem' := fun hu hv ↦ ⟨A.add_mem hu.1 hv.1, B.add_mem hu.2.1 hv.2.1,
       C.add_mem hu.2.2.1 hv.2.2.1, D.add_mem hu.2.2.2 hv.2.2.2⟩
     zero_mem' := ⟨A.zero_mem, B.zero_mem, C.zero_mem, D.zero_mem⟩
     smul_mem' := fun c _ hv ↦ ⟨A.smul_mem c hv.1, B.smul_mem c hv.2.1,
       C.smul_mem c hv.2.2.1, D.smul_mem c hv.2.2.2⟩ } :
    Submodule ℂ (WithLp 2 (Fin 4 → EuclideanSpace ℂ (Fin M)))).map
    (fourBlockIso M).toLinearEquiv.toLinearMap

theorem mem_fourBlockSubspace {M : ℕ}
    (A B C D : Submodule ℂ (EuclideanSpace ℂ (Fin M))) (z : EuclideanSpace ℂ (Fin (4 * M))) :
    z ∈ fourBlockSubspace A B C D ↔
      (fourBlockIso M).symm z 0 ∈ A ∧ (fourBlockIso M).symm z 1 ∈ B ∧
        (fourBlockIso M).symm z 2 ∈ C ∧ (fourBlockIso M).symm z 3 ∈ D := by
  simp only [fourBlockSubspace, Submodule.mem_map, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hsym : (fourBlockIso M).symm ((fourBlockIso M).toLinearEquiv.toLinearMap y) = y :=
      LinearIsometryEquiv.symm_apply_apply _ _
    rwa [hsym]
  · intro hz
    exact ⟨(fourBlockIso M).symm z, hz, LinearIsometryEquiv.apply_symm_apply _ _⟩

/-- Dimension additivity of `fourBlockSubspace`. -/
theorem finrank_fourBlockSubspace {M : ℕ}
    (A B C D : Submodule ℂ (EuclideanSpace ℂ (Fin M))) :
    finrank ℂ (fourBlockSubspace A B C D) =
      finrank ℂ A + finrank ℂ B + finrank ℂ C + finrank ℂ D := by
  let S0 : Submodule ℂ (WithLp 2 (Fin 4 → EuclideanSpace ℂ (Fin M))) :=
    { carrier := {v | v 0 ∈ A ∧ v 1 ∈ B ∧ v 2 ∈ C ∧ v 3 ∈ D}
      add_mem' := fun hu hv ↦ ⟨A.add_mem hu.1 hv.1, B.add_mem hu.2.1 hv.2.1,
        C.add_mem hu.2.2.1 hv.2.2.1, D.add_mem hu.2.2.2 hv.2.2.2⟩
      zero_mem' := ⟨A.zero_mem, B.zero_mem, C.zero_mem, D.zero_mem⟩
      smul_mem' := fun c _ hv ↦ ⟨A.smul_mem c hv.1, B.smul_mem c hv.2.1,
        C.smul_mem c hv.2.2.1, D.smul_mem c hv.2.2.2⟩ }
  have hmap : finrank ℂ (fourBlockSubspace A B C D) = finrank ℂ S0 :=
    LinearEquiv.finrank_map_eq (fourBlockIso M).toLinearEquiv S0
  rw [hmap]
  let e : S0 ≃ₗ[ℂ] ((A × B) × C) × D :=
    { toFun := fun v ↦ (((⟨v.1 0, v.2.1⟩, ⟨v.1 1, v.2.2.1⟩), ⟨v.1 2, v.2.2.2.1⟩),
        ⟨v.1 3, v.2.2.2.2⟩)
      invFun := fun p ↦ ⟨WithLp.toLp 2 ![p.1.1.1.1, p.1.1.2.1, p.1.2.1, p.2.1],
        ⟨p.1.1.1.2, p.1.1.2.2, p.1.2.2, p.2.2⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (by ext j i; fin_cases j <;> rfl)
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod]

/-- Block-diagonal operator `diag(PA, PB, PC, PD)` on `EuclideanSpace ℂ (Fin (4 * M))`. -/
def fourBlockProj {M : ℕ}
    (PA PB PC PD : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)) :
    EuclideanSpace ℂ (Fin (4 * M)) →L[ℂ] EuclideanSpace ℂ (Fin (4 * M)) :=
  let e := (fourBlockIso M).toContinuousLinearEquiv
  let raw : WithLp 2 (Fin 4 → EuclideanSpace ℂ (Fin M)) →ₗ[ℂ]
      WithLp 2 (Fin 4 → EuclideanSpace ℂ (Fin M)) :=
    { toFun := fun v ↦ WithLp.toLp 2 ![PA (v 0), PB (v 1), PC (v 2), PD (v 3)]
      map_add' := fun _ _ ↦ by ext j i; fin_cases j <;> simp
      map_smul' := fun _ _ ↦ by ext j i; fin_cases j <;> simp }
  e.toContinuousLinearMap.comp (raw.toContinuousLinearMap.comp e.symm.toContinuousLinearMap)

/-- Continuity of `fourBlockProj`. -/
theorem continuous_fourBlockProj (M : ℕ) :
    Continuous (fun p : (EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)) ×
        (EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)) ×
        (EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)) ×
        (EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)) ↦
      fourBlockProj p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let e := (fourBlockIso M).toContinuousLinearEquiv
  let inj (j : Fin 4) : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin (4 * M)) :=
    e.toContinuousLinearMap.comp
      ({ toFun := fun u ↦ WithLp.toLp 2 (fun k ↦ if k = j then u else 0)
         map_add' := fun _ _ ↦ by ext k i; by_cases h : k = j <;> simp [h]
         map_smul' := fun _ _ ↦ by ext k i; by_cases h : k = j <;> simp [h] } :
        EuclideanSpace ℂ (Fin M) →ₗ[ℂ] _).toContinuousLinearMap
  let prj (j : Fin 4) : EuclideanSpace ℂ (Fin (4 * M)) →L[ℂ] EuclideanSpace ℂ (Fin M) :=
    ({ toFun := fun v : WithLp 2 (Fin 4 → EuclideanSpace ℂ (Fin M)) ↦ v j
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : _ →ₗ[ℂ] EuclideanSpace ℂ (Fin M)).toContinuousLinearMap.comp
      e.symm.toContinuousLinearMap
  have hEq : (fun p : (EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)) ×
        (EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)) ×
        (EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)) ×
        (EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)) ↦
        fourBlockProj p.1 p.2.1 p.2.2.1 p.2.2.2) =
      fun p ↦ (inj 0).comp (p.1.comp (prj 0)) + (inj 1).comp (p.2.1.comp (prj 1)) +
        (inj 2).comp (p.2.2.1.comp (prj 2)) + (inj 3).comp (p.2.2.2.comp (prj 3)) := by
    funext ⟨PA, PB, PC, PD⟩
    apply ContinuousLinearMap.ext; intro w
    apply (fourBlockIso M).symm.injective
    have hL : (fourBlockIso M).symm (fourBlockProj PA PB PC PD w) =
        WithLp.toLp 2 ![PA ((fourBlockIso M).symm w 0), PB ((fourBlockIso M).symm w 1),
          PC ((fourBlockIso M).symm w 2), PD ((fourBlockIso M).symm w 3)] := by
      change (fourBlockIso M).symm (fourBlockIso M _) = _
      exact LinearIsometryEquiv.symm_apply_apply _ _
    have hInj (j : Fin 4) (u : EuclideanSpace ℂ (Fin M)) :
        (fourBlockIso M).symm (inj j u) = WithLp.toLp 2 (fun k ↦ if k = j then u else 0) := by
      change (fourBlockIso M).symm (fourBlockIso M _) = _
      exact LinearIsometryEquiv.symm_apply_apply _ _
    have hPrj (j : Fin 4) : prj j w = (fourBlockIso M).symm w j := rfl
    simp only [add_apply, ContinuousLinearMap.comp_apply, map_add, hL, hInj,
      hPrj]
    ext j i; fin_cases j <;> simp
  rw [hEq]
  have hL (j : Fin 4) : Continuous (fun T : EuclideanSpace ℂ (Fin M) →L[ℂ]
      EuclideanSpace ℂ (Fin M) ↦ (inj j).comp (T.comp (prj j))) := by
    have h1 : Continuous (fun S : EuclideanSpace ℂ (Fin (4 * M)) →L[ℂ]
        EuclideanSpace ℂ (Fin M) ↦ (inj j).comp S) :=
      (ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin (4 * M))) (EuclideanSpace ℂ (Fin M))
        (EuclideanSpace ℂ (Fin (4 * M))) (inj j)).continuous
    have h2 : Continuous (fun T : EuclideanSpace ℂ (Fin M) →L[ℂ]
        EuclideanSpace ℂ (Fin M) ↦ T.comp (prj j)) :=
      ((ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin (4 * M))) (EuclideanSpace ℂ (Fin M))
        (EuclideanSpace ℂ (Fin M))).flip (prj j)).continuous
    exact h1.comp h2
  exact ((((hL 0).comp continuous_fst).add
      ((hL 1).comp (continuous_fst.comp continuous_snd))).add
    ((hL 2).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))).add
      ((hL 3).comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))

/-- Orthogonal projection onto `fourBlockSubspace A B C D` is `fourBlockProj P_A P_B P_C P_D`. -/
theorem fourBlockSubspace_starProjection {M : ℕ}
    (A B C D : Submodule ℂ (EuclideanSpace ℂ (Fin M))) :
    (fourBlockSubspace A B C D).starProjection =
      fourBlockProj A.starProjection B.starProjection C.starProjection D.starProjection := by
  have hMem : ∀ w,
      fourBlockProj A.starProjection B.starProjection C.starProjection D.starProjection w ∈
        fourBlockSubspace A B C D := fun w ↦ by
    refine ⟨WithLp.toLp 2 ![A.starProjection ((fourBlockIso M).symm w 0),
        B.starProjection ((fourBlockIso M).symm w 1),
        C.starProjection ((fourBlockIso M).symm w 2),
        D.starProjection ((fourBlockIso M).symm w 3)],
      ⟨Submodule.starProjection_apply_mem A _, Submodule.starProjection_apply_mem B _,
       Submodule.starProjection_apply_mem C _, Submodule.starProjection_apply_mem D _⟩, rfl⟩
  apply ContinuousLinearMap.ext; intro w
  have hOrth : w - fourBlockProj A.starProjection B.starProjection C.starProjection
      D.starProjection w ∈ (fourBlockSubspace A B C D)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨u', ⟨hu0, hu1, hu2, hu3⟩, rfl⟩ := hu
    rw [show (fourBlockIso M).toLinearEquiv.toLinearMap u' = fourBlockIso M u' from rfl,
      ← (fourBlockIso M).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply, map_sub]
    have hP : (fourBlockIso M).symm (fourBlockProj A.starProjection B.starProjection
        C.starProjection D.starProjection w) =
        WithLp.toLp 2 ![A.starProjection ((fourBlockIso M).symm w 0),
          B.starProjection ((fourBlockIso M).symm w 1),
          C.starProjection ((fourBlockIso M).symm w 2),
          D.starProjection ((fourBlockIso M).symm w 3)] := by
      change (fourBlockIso M).symm (fourBlockIso M _) = _
      exact LinearIsometryEquiv.symm_apply_apply _ _
    rw [hP, PiLp.inner_apply, Fin.sum_univ_four]
    have h0 : ⟪u' 0, (fourBlockIso M).symm w 0 - A.starProjection ((fourBlockIso M).symm w 0)⟫_ℂ =
        0 :=
      (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal _) _ hu0
    have h1 : ⟪u' 1, (fourBlockIso M).symm w 1 - B.starProjection ((fourBlockIso M).symm w 1)⟫_ℂ =
        0 :=
      (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal _) _ hu1
    have h2 : ⟪u' 2, (fourBlockIso M).symm w 2 - C.starProjection ((fourBlockIso M).symm w 2)⟫_ℂ =
        0 :=
      (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal _) _ hu2
    have h3 : ⟪u' 3, (fourBlockIso M).symm w 3 - D.starProjection ((fourBlockIso M).symm w 3)⟫_ℂ =
        0 :=
      (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal _) _ hu3
    change ⟪u' 0, (fourBlockIso M).symm w 0 - A.starProjection ((fourBlockIso M).symm w 0)⟫_ℂ +
      ⟪u' 1, (fourBlockIso M).symm w 1 - B.starProjection ((fourBlockIso M).symm w 1)⟫_ℂ +
      ⟪u' 2, (fourBlockIso M).symm w 2 - C.starProjection ((fourBlockIso M).symm w 2)⟫_ℂ +
      ⟪u' 3, (fourBlockIso M).symm w 3 - D.starProjection ((fourBlockIso M).symm w 3)⟫_ℂ = 0
    rw [h0, h1, h2, h3]
    simp
  exact Submodule.eq_starProjection_of_mem_orthogonal' (hMem w) hOrth (by abel)

/-- **Exact Isometry Identity**: on `A × B × C × D`, whenever `x ≠ 0 → A ⊥ C ∧ B ⊥ D`,
`y ≠ 0 → A ⊥ D ∧ B ⊥ C`, and `x² + y² + r² = 1`, `blockRotCLM M x y r` preserves inner products
on `fourBlockSubspace A B C D` (`\label{thm:sct-bbr-iso}`). -/
theorem blockRotCLM_inner_eq {M : ℕ}
    {A B C D : Submodule ℂ (EuclideanSpace ℂ (Fin M))} {x y r : ℝ}
    (hunit : x ^ 2 + y ^ 2 + r ^ 2 = 1)
    (hx : x ≠ 0 → (∀ a ∈ A, ∀ c ∈ C, ⟪a, c⟫_ℂ = 0) ∧ (∀ b ∈ B, ∀ d ∈ D, ⟪b, d⟫_ℂ = 0))
    (hy : y ≠ 0 → (∀ a ∈ A, ∀ d ∈ D, ⟪a, d⟫_ℂ = 0) ∧ (∀ b ∈ B, ∀ c ∈ C, ⟪b, c⟫_ℂ = 0))
    {u v : EuclideanSpace ℂ (Fin (4 * M))}
    (hu : u ∈ fourBlockSubspace A B C D) (hv : v ∈ fourBlockSubspace A B C D) :
    ⟪blockRotCLM M x y r u, blockRotCLM M x y r v⟫_ℂ = ⟪u, v⟫_ℂ := by
  obtain ⟨u', ⟨hu0, hu1, hu2, hu3⟩, rfl⟩ := hu
  obtain ⟨v', ⟨hv0, hv1, hv2, hv3⟩, rfl⟩ := hv
  have hAC (a : EuclideanSpace ℂ (Fin M)) (ha : a ∈ A) (c : EuclideanSpace ℂ (Fin M))
      (hc : c ∈ C) : (x : ℂ) * ⟪a, c⟫_ℂ = 0 := by
    by_cases h0 : x = 0
    · simp [h0]
    · rw [(hx h0).1 a ha c hc, mul_zero]
  have hBD (b : EuclideanSpace ℂ (Fin M)) (hb : b ∈ B) (d : EuclideanSpace ℂ (Fin M))
      (hd : d ∈ D) : (x : ℂ) * ⟪b, d⟫_ℂ = 0 := by
    by_cases h0 : x = 0
    · simp [h0]
    · rw [(hx h0).2 b hb d hd, mul_zero]
  have hAD (a : EuclideanSpace ℂ (Fin M)) (ha : a ∈ A) (d : EuclideanSpace ℂ (Fin M))
      (hd : d ∈ D) : (y : ℂ) * ⟪a, d⟫_ℂ = 0 := by
    by_cases h0 : y = 0
    · simp [h0]
    · rw [(hy h0).1 a ha d hd, mul_zero]
  have hBC (b : EuclideanSpace ℂ (Fin M)) (hb : b ∈ B) (c : EuclideanSpace ℂ (Fin M))
      (hc : c ∈ C) : (y : ℂ) * ⟪b, c⟫_ℂ = 0 := by
    by_cases h0 : y = 0
    · simp [h0]
    · rw [(hy h0).2 b hb c hc, mul_zero]
  have hCA (a : EuclideanSpace ℂ (Fin M)) (ha : a ∈ A) (c : EuclideanSpace ℂ (Fin M))
      (hc : c ∈ C) : (x : ℂ) * ⟪c, a⟫_ℂ = 0 := by
    by_cases h0 : x = 0
    · simp [h0]
    · rw [← inner_conj_symm c a, (hx h0).1 a ha c hc]; simp
  have hDB (b : EuclideanSpace ℂ (Fin M)) (hb : b ∈ B) (d : EuclideanSpace ℂ (Fin M))
      (hd : d ∈ D) : (x : ℂ) * ⟪d, b⟫_ℂ = 0 := by
    by_cases h0 : x = 0
    · simp [h0]
    · rw [← inner_conj_symm d b, (hx h0).2 b hb d hd]; simp
  have hDA (a : EuclideanSpace ℂ (Fin M)) (ha : a ∈ A) (d : EuclideanSpace ℂ (Fin M))
      (hd : d ∈ D) : (y : ℂ) * ⟪d, a⟫_ℂ = 0 := by
    by_cases h0 : y = 0
    · simp [h0]
    · rw [← inner_conj_symm d a, (hy h0).1 a ha d hd]; simp
  have hCB (b : EuclideanSpace ℂ (Fin M)) (hb : b ∈ B) (c : EuclideanSpace ℂ (Fin M))
      (hc : c ∈ C) : (y : ℂ) * ⟪c, b⟫_ℂ = 0 := by
    by_cases h0 : y = 0
    · simp [h0]
    · rw [← inner_conj_symm c b, (hy h0).2 b hb c hc]; simp
  have hBlock (w : WithLp 2 (Fin 4 → EuclideanSpace ℂ (Fin M))) :
      (fourBlockIso M).symm (blockRotCLM M x y r ((fourBlockIso M).toLinearEquiv.toLinearMap w)) =
        WithLp.toLp 2 ![w 0 + (x : ℂ) • w 2 + (y : ℂ) • w 3,
          w 1 - (y : ℂ) • w 2 + (x : ℂ) • w 3, (r : ℂ) • w 2, (r : ℂ) • w 3] := by
    change (fourBlockIso M).symm (fourBlockIso M (WithLp.toLp 2 ![_, _, _, _])) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
    simp
  rw [← (fourBlockIso M).symm.inner_map_map, ← (fourBlockIso M).symm.inner_map_map,
    hBlock u', hBlock v',
    show (fourBlockIso M).symm ((fourBlockIso M).toLinearEquiv.toLinearMap u') = u' from
      LinearIsometryEquiv.symm_apply_apply _ _,
    show (fourBlockIso M).symm ((fourBlockIso M).toLinearEquiv.toLinearMap v') = v' from
      LinearIsometryEquiv.symm_apply_apply _ _]
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]
  have hunitC : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 + (r : ℂ) ^ 2 = 1 := by exact_mod_cast hunit
  have h1 := hAC (u' 0) hu0 (v' 2) hv2
  have h2 := hAD (u' 0) hu0 (v' 3) hv3
  have h3 := hCA (v' 0) hv0 (u' 2) hu2
  have h4 := hDA (v' 0) hv0 (u' 3) hu3
  have h5 := hBC (u' 1) hu1 (v' 2) hv2
  have h6 := hBD (u' 1) hu1 (v' 3) hv3
  have h7 := hCB (v' 1) hv1 (u' 2) hu2
  have h8 := hDB (v' 1) hv1 (u' 3) hu3
  linear_combination h1 + h2 + h3 + h4 - h5 + h6 - h7 + h8 +
    (⟪u' 2, v' 2⟫_ℂ + ⟪u' 3, v' 3⟫_ℂ) * hunitC

/-- Partial-isometry projection formula: if `Φ` preserves inner products on `S`, then
`(S.map Φ).starProjection = (Φ ∘ P_S) ∘ (Φ ∘ P_S)^*` (`\label{lem:sct-bbr-proj}`). -/
theorem starProjection_map_of_inner_eq {K : ℕ}
    (Φ : EuclideanSpace ℂ (Fin K) →L[ℂ] EuclideanSpace ℂ (Fin K))
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin K)))
    (hiso : ∀ u ∈ S, ∀ v ∈ S, ⟪Φ u, Φ v⟫_ℂ = ⟪u, v⟫_ℂ) :
    let T := Φ.comp S.starProjection
    (S.map Φ.toLinearMap).starProjection = T.comp (ContinuousLinearMap.adjoint T) := by
  intro T
  apply ContinuousLinearMap.ext; intro w
  have hTmem : ∀ z, T ((ContinuousLinearMap.adjoint T) z) ∈ S.map Φ.toLinearMap := fun z ↦
    ⟨S.starProjection ((ContinuousLinearMap.adjoint T) z),
      Submodule.starProjection_apply_mem S _, rfl⟩
  have hOrth : w - T ((ContinuousLinearMap.adjoint T) w) ∈ (S.map Φ.toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨v, hv, rfl⟩ := hu
    rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left T]
    have hTv : (ContinuousLinearMap.adjoint T) (Φ v) = v := by
      apply ext_inner_right ℂ; intro z
      rw [ContinuousLinearMap.adjoint_inner_left]
      change ⟪Φ v, Φ (S.starProjection z)⟫_ℂ = ⟪v, z⟫_ℂ
      rw [hiso v hv (S.starProjection z) (Submodule.starProjection_apply_mem S z)]
      have horth := (Submodule.mem_orthogonal _ _).mp
        (Submodule.sub_starProjection_mem_orthogonal z) v hv
      rw [inner_sub_right, sub_eq_zero] at horth
      exact horth.symm
    have hTTv : T v = Φ v := by
      change Φ (S.starProjection v) = Φ v
      rw [Submodule.starProjection_eq_self_iff.mpr hv]
    change ⟪Φ v, w⟫_ℂ - ⟪(ContinuousLinearMap.adjoint T) (Φ v),
      (ContinuousLinearMap.adjoint T) w⟫_ℂ = 0
    rw [hTv, ContinuousLinearMap.adjoint_inner_right, hTTv, sub_self]
  exact Submodule.eq_starProjection_of_mem_orthogonal' (hTmem w) hOrth (by
    change w = T ((ContinuousLinearMap.adjoint T) w) + (w - T ((ContinuousLinearMap.adjoint T) w))
    abel)

/-- **Coordinate-Permutation Invariance of Chern Classes**: reindexing ambient coordinates preserves
all Chern classes on any compact base (`\label{thm:sct-bbr-coord}`). -/
theorem chernClass_eq_of_coordEquiv {B : Type} [TopologicalSpace B] [CompactSpace B]
    {r₁ r₂ N₁ N₂ : ℕ} (hr : r₁ = r₂)
    (f : C(B, finiteGrassmannian ℂ r₁ N₁)) (g : C(B, finiteGrassmannian ℂ r₂ N₂))
    (e : Fin N₁ ≃ Fin N₂)
    (hmem : ∀ b (v : Fin N₁ → ℂ), v ∈ (f b).1 ↔ (fun j ↦ v (e.symm j)) ∈ (g b).1)
    (k : ℕ) : chernClass f k = chernClass g k := by
  subst hr
  refine chernClass_eq_of_fiberwise f g (fun b ↦ ?_) ?_ k
  · let L : Tautological ℂ r₁ N₁ (f b) →ₗ[ℂ] Tautological ℂ r₁ N₂ (g b) :=
      { toFun := fun v ↦ ⟨WithLp.toLp 2 fun j ↦ WithLp.ofLp v.1 (e.symm j), by
          rw [Submodule.range_starProjection, finiteGrassmannian.mem_toEuclidean, WithLp.ofLp_toLp]
          exact (hmem b (WithLp.ofLp v.1)).mp
            (finiteGrassmannian.mem_toEuclidean.mp
              ((SetLike.ext_iff.mp (Submodule.range_starProjection (f b).toEuclidean) _).mp v.2))⟩
        map_add' := fun _ _ ↦ Subtype.ext <| PiLp.ext fun _ ↦ rfl
        map_smul' := fun _ _ ↦ Subtype.ext <| PiLp.ext fun _ ↦ rfl }
    have hInj : Function.Injective L := fun u w huw ↦
      Subtype.ext <| PiLp.ext fun i ↦ by
        have h := congrFun (congrArg (fun z : Tautological ℂ r₁ N₂ (g b) ↦ WithLp.ofLp z.1) huw)
          (e i)
        simpa [L] using h
    have hFr : finrank ℂ (Tautological ℂ r₁ N₁ (f b)) = finrank ℂ (Tautological ℂ r₁ N₂ (g b)) := by
      rw [(tautologicalEquiv ℂ _ _ _).finrank_eq, (f b).2,
        (tautologicalEquiv ℂ _ _ _).finrank_eq, (g b).2]
    exact (LinearEquiv.ofBijective L
      ⟨hInj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hFr).1 hInj⟩)
        |>.toContinuousLinearEquiv
  · rw [(inducing_pullbackTotalSpaceEmbedding (B := _) (F := Fin r₁ → ℂ)
        (E := Tautological ℂ r₁ N₂) _).continuous_iff, continuous_prodMk]
    refine ⟨FiberBundle.continuous_proj _ _, ?_⟩
    let pGr1 : finiteGrassmannian ℂ r₁ N₁ →
        EuclideanSpace ℂ (Fin N₁) →L[ℂ] EuclideanSpace ℂ (Fin N₁) :=
      fun V ↦ V.toEuclidean.starProjection
    let pGr2 : finiteGrassmannian ℂ r₁ N₂ →
        EuclideanSpace ℂ (Fin N₂) →L[ℂ] EuclideanSpace ℂ (Fin N₂) :=
      fun V ↦ V.toEuclidean.starProjection
    rw [(isEmbedding_totalSpace_range (Fin r₁ → ℂ) pGr2).continuous_iff]
    have hE := (isEmbedding_totalSpace_range (Fin r₁ → ℂ) pGr1).continuous.comp
      (Pullback.continuous_lift _ (Tautological ℂ r₁ N₁) (⇑f))
    refine (g.continuous.comp (FiberBundle.continuous_proj _ _)).prodMk ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
    exact (continuous_apply (e.symm j)).comp
      ((PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp hE))

end BlockRotation

/-! ### 4. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `BottBlockRotation`:
1. `ℂP¹ ≃ₜ S²` is nonempty;
2. `rotX 0 1 ^ 2 + rotY 0 1 ^ 2 + rotCos 0 1 ^ 2 = 1` and `rotCos 1 0 = 0`;
3. Sharpness: `rotX 1 0 = 0` whereas `rotX 0 1 ≠ 0` (confirming the collar separation)
   (`\label{prop:sct-bbr-ground}`). -/
theorem ground_and_sharpness_bottBlockRotation :
    Nonempty (ComplexProjectiveSpace 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      rotX 0 1 ^ 2 + rotY 0 1 ^ 2 + rotCos 0 1 ^ 2 = 1 ∧
      rotCos 1 0 = 0 ∧
      rotX 1 0 = 0 ∧
      rotX 0 1 ≠ 0 := by
  refine ⟨⟨cp1HomeomorphSphereTwo⟩, rotX_sq_add_rotY_sq_add_rotCos_sq 0 1,
    rotCos_eq_zero_of_one (Or.inl rfl), rotX_eq_zero_of_snd_zero 1, ?_⟩
  simp [rotX, rotNorm, rotSin, rotClamp]

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.BottBlockRotation
