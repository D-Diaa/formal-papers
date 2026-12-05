module

public import PaperLib.KnotTheory.FloerHomology.BoundaryPush
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
public import TauCeti.Geometry.Manifold.Orientation.Basic
import PaperLib.KnotTheory.FloerHomology.SurfaceCollar
import Mathlib.Topology.Gluing
import Mathlib.Topology.Homotopy.Contractible
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced
import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.Geometry.Manifold.Gluing.GlueData
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Hemisphere
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Geometry.Manifold.Orientation.Glue
import TauCeti.Geometry.Manifold.Orientation.OpenSubset
import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Manifold.Orientation.Sphere
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import TauCeti.Geometry.Manifold.SmoothIsotopy.Orientation
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.Category.TopCat.GlueData

/-!
# Capping a Genus-0 Compact Surface with Circle Boundary

This module caps off a compact, connected, orientable smooth 2-manifold `M` with boundary
diffeomorphic to `Circle` and `surfaceGenus M = 0` to produce a closed, connected, orientable
smooth 2-manifold `Ŝ` with `dim_ℚ H₁(Ŝ; ℚ) ≤ 1`. Given a smooth diffeomorphism `Ŝ ≃ₘ S²`, it
applies the 2-dimensional Palais–Cerf ambient disc theorem to extract a smooth closed 2-disc
embedding `eD : closedBall (0 : E2) 1 → InteriorManifold M` whose boundary coincides with the
pushed-inward boundary `F 1 '' ∂M`.
-/

noncomputable section

open CategoryTheory AlgebraicTopology Bundle Filter Function Metric Module Set TopologicalSpace
open Topology
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private local instance : Fact (finrank ℝ E2 = 2) := ⟨finrank_euclideanSpace_fin⟩

private local instance : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

private local instance : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

/-! ### Section 1: Euclidean, annulus, radial squash, and hemisphere helpers -/

section Helpers

/-- Linear isometry equivalence `ℂ ≃ₗᵢ[ℝ] E2`. -/
private def complexToE2 : ℂ ≃ₗᵢ[ℝ] E2 where
  toFun z := WithLp.toLp 2 ![z.re, z.im]
  invFun v := ⟨v 0, v 1⟩
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' r z := by
    ext i
    fin_cases i <;> simp
  left_inv z := by
    apply Complex.ext <;> simp
  right_inv v := by
    ext i
    fin_cases i <;> simp
  norm_map' z := by
    rw [EuclideanSpace.norm_eq, Complex.norm_def]
    congr 1
    simp [Fin.sum_univ_two, Complex.normSq_apply, sq]

private theorem norm_complexToE2_circle (z : Circle) : ‖complexToE2 (z : ℂ)‖ = 1 := by
  rw [complexToE2.norm_map]
  exact Circle.norm_coe z

/-- Open ball of radius 3 in `E2`. -/
private def openBall3 : Opens E2 :=
  ⟨ball (0 : E2) 3, isOpen_ball⟩

/-- Open annulus inside `openBall3`. -/
private def openAnnulusInBall : Opens openBall3 :=
  ⟨{w : openBall3 | 1 < ‖w.1‖},
    isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)⟩

/-- Smooth diffeomorphism `(-δ, δ) × Circle ≃ₘ openAnnulusInBall` via the outward radial
parametrization `(t, z) ↦ (2 + t / δ) • complexToE2 z`. -/
private def annulusDiffeomorph {δ : ℝ} (hδ : 0 < δ) :
    ((⟨Ioo (-δ) δ, isOpen_Ioo⟩ : Opens ℝ) × Circle) ≃ₘ⟮𝓘(ℝ).prod (𝓡 1), 𝓡 2⟯
      openAnnulusInBall := by
  let U : Opens ℝ := ⟨Ioo (-δ) δ, isOpen_Ioo⟩
  let toF : U × Circle → E2 := fun p => (2 + p.1.1 / δ) • complexToE2 (p.2 : ℂ)
  have hnorm_toF : ∀ p : U × Circle, ‖toF p‖ = 2 + p.1.1 / δ := fun p => by
    have hpos : 0 < 2 + p.1.1 / δ := by
      have : -1 < p.1.1 / δ := by
        rw [lt_div_iff₀ hδ]
        linarith [p.1.2.1]
      linarith
    simp only [toF, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, norm_complexToE2_circle, mul_one]
  have hmem_toF : ∀ p : U × Circle, 1 < ‖toF p‖ ∧ ‖toF p‖ < 3 := fun p => by
    rw [hnorm_toF p]
    constructor
    · have : -1 < p.1.1 / δ := by rw [lt_div_iff₀ hδ]; linarith [p.1.2.1]
      linarith
    · have : p.1.1 / δ < 1 := by rw [div_lt_iff₀ hδ]; linarith [p.1.2.2]
      linarith
  let fwd : U × Circle → openAnnulusInBall := fun p =>
    ⟨⟨toF p, by
        change toF p ∈ ball (0 : E2) 3
        rw [mem_ball_zero_iff]
        exact (hmem_toF p).2⟩,
      (hmem_toF p).1⟩
  have hfwd_cd : ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 2) ∞ fwd := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff, ← TauCeti.ContMDiff.subtypeVal_comp_iff]
    have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ) ∞
        (fun p : U × Circle => 2 + p.1.1 / δ) := by
      have ht : ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ) ∞ (fun p : U × Circle => p.1.1) :=
        contMDiff_subtype_val.comp contMDiff_fst
      exact ((contDiff_const.add (contDiff_id.div_const δ)).contMDiff).comp ht
    have h2 : ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 2) ∞
        (fun p : U × Circle => complexToE2 (p.2 : ℂ)) :=
      complexToE2.contDiff.contMDiff.comp (contMDiff_coe_sphere.comp contMDiff_snd)
    exact h1.smul h2
  let invF : openAnnulusInBall → U × Circle := fun w =>
    let r : ℝ := ‖w.1.1‖
    have hr1 : 1 < r := w.2
    have hr3 : r < 3 := mem_ball_zero_iff.1 w.1.2
    have hrpos : 0 < r := zero_lt_one.trans hr1
    (⟨δ * (r - 2), by constructor <;> nlinarith⟩,
      ⟨r⁻¹ • complexToE2.symm w.1.1, by
        change r⁻¹ • complexToE2.symm w.1.1 ∈ sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrpos,
          complexToE2.symm.norm_map, inv_mul_cancel₀ hrpos.ne']⟩)
  have hval_cd : ContMDiff (𝓡 2) (𝓡 2) ∞ (fun u : openAnnulusInBall => u.1.1) :=
    contMDiff_subtype_val.comp contMDiff_subtype_val
  have hinv_cd : ContMDiff (𝓡 2) (𝓘(ℝ).prod (𝓡 1)) ∞ invF := by
    refine ContMDiff.prodMk ?_ ?_
    · rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
      intro w
      have hw0 : w.1.1 ≠ 0 := norm_ne_zero_iff.1 (zero_lt_one.trans w.2).ne'
      have hn : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ (fun u : openAnnulusInBall => ‖u.1.1‖) w :=
        (contDiffAt_norm ℝ hw0).contMDiffAt.comp w (hval_cd w)
      exact ((contDiff_const.mul (contDiff_id.sub contDiff_const)).contMDiff.contMDiffAt).comp w hn
    · refine ContMDiff.codRestrict_sphere (fun w => ?_) _
      have hw0 : w.1.1 ≠ 0 := norm_ne_zero_iff.1 (zero_lt_one.trans w.2).ne'
      have hnr : ContDiffAt ℝ ∞ (fun x : E2 => ‖x‖⁻¹) w.1.1 :=
        (contDiffAt_norm ℝ hw0).inv (norm_ne_zero_iff.2 hw0)
      have hn : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞
          (fun u : openAnnulusInBall => ‖u.1.1‖⁻¹) w :=
        ContMDiffAt.comp (g := fun x : E2 => ‖x‖⁻¹) w hnr.contMDiffAt (hval_cd w)
      have hc : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞
          (fun u : openAnnulusInBall => complexToE2.symm u.1.1) w :=
        complexToE2.symm.contDiff.contMDiff.contMDiffAt.comp w (hval_cd w)
      exact hn.smul hc
  exact
    { toFun := fwd
      invFun := invF
      left_inv := fun p => by
        have hpos : 0 < 2 + p.1.1 / δ := by
          have : -1 < p.1.1 / δ := by rw [lt_div_iff₀ hδ]; linarith [p.1.2.1]
          linarith
        ext
        · change δ * (‖toF p‖ - 2) = p.1.1
          rw [hnorm_toF p]
          field_simp [hδ.ne']
          ring
        · change (‖toF p‖⁻¹ • complexToE2.symm (toF p) : ℂ) = (p.2 : ℂ)
          rw [hnorm_toF p]
          simp only [toF, map_smul, complexToE2.symm_apply_apply, smul_smul,
            inv_mul_cancel₀ hpos.ne', one_smul]
      right_inv := fun w => by
        have hrpos : 0 < ‖w.1.1‖ := zero_lt_one.trans w.2
        apply Subtype.ext
        apply Subtype.ext
        change (2 + δ * (‖w.1.1‖ - 2) / δ) •
            complexToE2 (‖w.1.1‖⁻¹ • complexToE2.symm w.1.1) = w.1.1
        have hmul : 2 + δ * (‖w.1.1‖ - 2) / δ = ‖w.1.1‖ := by
          field_simp [hδ.ne']
          ring
        rw [hmul, map_smul, complexToE2.apply_symm_apply, smul_smul,
          mul_inv_cancel₀ hrpos.ne', one_smul]
      contMDiff_toFun := hfwd_cd
      contMDiff_invFun := hinv_cd }

private theorem norm_annulusDiffeomorph {δ : ℝ} (hδ : 0 < δ)
    (p : (⟨Ioo (-δ) δ, isOpen_Ioo⟩ : Opens ℝ) × Circle) :
    ‖(annulusDiffeomorph hδ p).1.1‖ = 2 + p.1.1 / δ := by
  change ‖(2 + p.1.1 / δ) • complexToE2 (p.2 : ℂ)‖ = 2 + p.1.1 / δ
  have hpos : 0 < 2 + p.1.1 / δ := by
    have : -1 < p.1.1 / δ := by rw [lt_div_iff₀ hδ]; linarith [p.1.2.1]
    linarith
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, norm_complexToE2_circle, mul_one]

/-- Smooth radial diffeomorphism `E2 ≃ₘ openBall3` mapping `ball 0 1` onto `ball 0 2` and
`sphere 0 1` onto `sphere 0 2`. -/
private def ballSquash : E2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ openBall3 := by
  let s : E2 → E2 := fun x => (3 / Real.sqrt (5 / 4 + ‖x‖ ^ 2)) • x
  have hden_pos : ∀ x : E2, 0 < 5 / 4 + ‖x‖ ^ 2 := fun x => by positivity
  have hnorm_s : ∀ x : E2,
      ‖s x‖ = 3 * ‖x‖ / Real.sqrt (5 / 4 + ‖x‖ ^ 2) := fun x => by
    have hsq : 0 < Real.sqrt (5 / 4 + ‖x‖ ^ 2) := Real.sqrt_pos.2 (hden_pos x)
    have h3 : (0 : ℝ) < 3 := by norm_num
    simp only [s, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h3 hsq)]
    ring
  have hs_lt3 : ∀ x : E2, ‖s x‖ < 3 := fun x => by
    rw [hnorm_s x, div_lt_iff₀ (Real.sqrt_pos.2 (hden_pos x))]
    have hlt : ‖x‖ < Real.sqrt (5 / 4 + ‖x‖ ^ 2) :=
      calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
        _ < Real.sqrt (5 / 4 + ‖x‖ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    linarith
  let fwd : E2 → openBall3 := fun x =>
    ⟨s x, by change s x ∈ ball (0 : E2) 3; rw [mem_ball_zero_iff]; exact hs_lt3 x⟩
  have hfwd_cd : ContMDiff (𝓡 2) (𝓡 2) ∞ fwd := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
    have hrad : ContDiff ℝ ∞ (fun x : E2 => 3 / Real.sqrt (5 / 4 + ‖x‖ ^ 2)) :=
      contDiff_const.div
        ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x => (hden_pos x).ne')
        fun x => (Real.sqrt_pos.2 (hden_pos x)).ne'
    exact (hrad.smul contDiff_id).contMDiff
  let inv : openBall3 → E2 := fun y =>
    (Real.sqrt (5 / 4) / Real.sqrt (9 - ‖y.1‖ ^ 2)) • y.1
  have h9_pos : ∀ y : openBall3, 0 < 9 - ‖y.1‖ ^ 2 := fun y => by
    have hy : ‖y.1‖ < 3 := mem_ball_zero_iff.1 y.2
    nlinarith [norm_nonneg y.1]
  have hinv_cd : ContMDiff (𝓡 2) (𝓡 2) ∞ inv := by
    intro y
    have hrad :
        ContDiffAt ℝ ∞ (fun u : E2 => Real.sqrt (5 / 4) / Real.sqrt (9 - ‖u‖ ^ 2)) y.1 :=
      contDiffAt_const.div
        (((contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffAt).sqrt (h9_pos y).ne')
        (Real.sqrt_pos.2 (h9_pos y)).ne'
    exact (hrad.smul contDiffAt_id).contMDiffAt.comp y contMDiff_subtype_val.contMDiffAt
  have hsqrt9 : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact
    { toFun := fwd
      invFun := inv
      left_inv := fun x => by
        have hpos : 0 < 5 / 4 + ‖x‖ ^ 2 := hden_pos x
        have hsq : 0 < Real.sqrt (5 / 4 + ‖x‖ ^ 2) := Real.sqrt_pos.2 hpos
        have h9 : 9 - ‖s x‖ ^ 2 = 9 * (5 / 4) / (5 / 4 + ‖x‖ ^ 2) := by
          rw [hnorm_s x, div_pow, mul_pow, Real.sq_sqrt hpos.le]
          field_simp [hpos.ne']
          ring
        have hsq9 : Real.sqrt (9 - ‖s x‖ ^ 2) =
            3 * Real.sqrt (5 / 4) / Real.sqrt (5 / 4 + ‖x‖ ^ 2) := by
          rw [h9, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), hsqrt9]
        change (Real.sqrt (5 / 4) / Real.sqrt (9 - ‖s x‖ ^ 2)) •
            ((3 / Real.sqrt (5 / 4 + ‖x‖ ^ 2)) • x) = x
        rw [smul_smul, hsq9]
        have h54 : Real.sqrt (5 / 4) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
        have h1 : Real.sqrt (5 / 4) / (3 * Real.sqrt (5 / 4) / Real.sqrt (5 / 4 + ‖x‖ ^ 2)) *
            (3 / Real.sqrt (5 / 4 + ‖x‖ ^ 2)) = 1 := by
          field_simp [h54, hsq.ne']
        rw [h1, one_smul]
      right_inv := fun y => by
        apply Subtype.ext
        have hy : 0 < 9 - ‖y.1‖ ^ 2 := h9_pos y
        have hsqy : 0 < Real.sqrt (9 - ‖y.1‖ ^ 2) := Real.sqrt_pos.2 hy
        have h54p : (0 : ℝ) < 5 / 4 := by norm_num
        have hsq54 : 0 < Real.sqrt (5 / 4) := Real.sqrt_pos.2 h54p
        have hnorm_inv : ‖inv y‖ ^ 2 = (5 / 4) * ‖y.1‖ ^ 2 / (9 - ‖y.1‖ ^ 2) := by
          simp only [inv, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hsq54 hsqy),
            mul_pow, div_pow, Real.sq_sqrt h54p.le, Real.sq_sqrt hy.le]
          ring
        have hden : 5 / 4 + ‖inv y‖ ^ 2 = 9 * (5 / 4) / (9 - ‖y.1‖ ^ 2) := by
          rw [hnorm_inv]
          field_simp [hy.ne']
          ring
        have hsqd : Real.sqrt (5 / 4 + ‖inv y‖ ^ 2) =
            3 * Real.sqrt (5 / 4) / Real.sqrt (9 - ‖y.1‖ ^ 2) := by
          rw [hden, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), hsqrt9]
        change (3 / Real.sqrt (5 / 4 + ‖inv y‖ ^ 2)) •
            ((Real.sqrt (5 / 4) / Real.sqrt (9 - ‖y.1‖ ^ 2)) • y.1) = y.1
        rw [smul_smul, hsqd]
        have h1 : 3 / (3 * Real.sqrt (5 / 4) / Real.sqrt (9 - ‖y.1‖ ^ 2)) *
            (Real.sqrt (5 / 4) / Real.sqrt (9 - ‖y.1‖ ^ 2)) = 1 := by
          field_simp [hsq54.ne', hsqy.ne']
        rw [h1, one_smul]
      contMDiff_toFun := hfwd_cd
      contMDiff_invFun := hinv_cd }

private theorem norm_ballSquash_sq (x : E2) :
    ‖(ballSquash x).1‖ ^ 2 = 9 * ‖x‖ ^ 2 / (5 / 4 + ‖x‖ ^ 2) := by
  have hpos : 0 < 5 / 4 + ‖x‖ ^ 2 := by positivity
  have hsq : 0 < Real.sqrt (5 / 4 + ‖x‖ ^ 2) := Real.sqrt_pos.2 hpos
  have h3 : (0 : ℝ) < 3 := by norm_num
  change ‖(3 / Real.sqrt (5 / 4 + ‖x‖ ^ 2)) • x‖ ^ 2 = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h3 hsq),
    mul_pow, div_pow, Real.sq_sqrt hpos.le]
  ring

private theorem norm_ballSquash_lt_two_iff (x : E2) :
    ‖(ballSquash x).1‖ < 2 ↔ ‖x‖ < 1 := by
  have hpos : 0 < 5 / 4 + ‖x‖ ^ 2 := by positivity
  have hsq : ‖(ballSquash x).1‖ < 2 ↔ ‖(ballSquash x).1‖ ^ 2 < 4 := by
    constructor
    · intro h; nlinarith [norm_nonneg (ballSquash x).1]
    · intro h; nlinarith [norm_nonneg (ballSquash x).1]
  have hx : ‖x‖ < 1 ↔ ‖x‖ ^ 2 < 1 := by
    constructor
    · intro h; nlinarith [norm_nonneg x]
    · intro h; nlinarith [norm_nonneg x]
  rw [hsq, hx, norm_ballSquash_sq, div_lt_iff₀ hpos]
  constructor <;> intro h <;> linarith

private theorem norm_ballSquash_eq_two_iff (x : E2) :
    ‖(ballSquash x).1‖ = 2 ↔ ‖x‖ = 1 := by
  have hpos : 0 < 5 / 4 + ‖x‖ ^ 2 := by positivity
  have hsq : ‖(ballSquash x).1‖ = 2 ↔ ‖(ballSquash x).1‖ ^ 2 = 4 := by
    constructor
    · intro h; rw [h]; norm_num
    · intro h; nlinarith [norm_nonneg (ballSquash x).1]
  have hx : ‖x‖ = 1 ↔ ‖x‖ ^ 2 = 1 := by
    constructor
    · intro h; rw [h]; norm_num
    · intro h; nlinarith [norm_nonneg x]
  rw [hsq, hx, norm_ballSquash_sq, div_eq_iff hpos.ne']
  constructor <;> intro h <;> linarith

/-- North pole `(0, 0, 1)` of `S²`. -/
private def northPole3 : sphere (0 : E3) 1 :=
  ⟨EuclideanSpace.single 2 1, by simp⟩

/-- South pole `(0, 0, -1)` of `S²`. -/
private def southPole3 : sphere (0 : E3) 1 := -northPole3

/-- Equatorial linear isometry `E2 →ₗᵢ[ℝ] E3`, `(x₀, x₁) ↦ (x₀, x₁, 0)`. -/
private def embed23 : E2 →ₗᵢ[ℝ] E3 where
  toFun x := WithLp.toLp 2 ![x 0, x 1, 0]
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' r x := by
    ext i
    fin_cases i <;> simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_three, Fin.sum_univ_two]

private theorem inner_southPole3_embed23 (x : E2) :
    ⟪(southPole3 : E3), embed23 x⟫_ℝ = 0 := by
  change ⟪-(EuclideanSpace.single (2 : Fin 3) (1 : ℝ)), embed23 x⟫_ℝ = 0
  rw [inner_neg_left, EuclideanSpace.inner_single_left]
  simp [embed23]

/-- Closed northern hemisphere map `closedBall (0 : E2) 1 → S²`. -/
private def northHemi : closedBall (0 : E2) 1 → sphere (0 : E3) 1 :=
  embed23.closedBallHemisphereMap southPole3 inner_southPole3_embed23

private theorem isSmoothEmbedding_northHemi :
    Manifold.IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ northHemi :=
  embed23.isSmoothEmbedding_closedBallHemisphereMap inner_southPole3_embed23

private theorem northHemi_coord2 (x : closedBall (0 : E2) 1) :
    (northHemi x : E3) 2 = (1 - ‖(x : E2)‖ ^ 2) / (1 + ‖(x : E2)‖ ^ 2) := by
  rw [northHemi, LinearIsometry.coe_closedBallHemisphereMap_apply]
  have he2 : (embed23 x) 2 = 0 := rfl
  change (1 + ‖(x : E2)‖ ^ 2)⁻¹ *
      (2 * (embed23 x) 2 +
        (‖(x : E2)‖ ^ 2 - 1) * (-(EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2)) = _
  rw [he2]
  simp only [PiLp.single_apply, ↓reduceIte]
  ring

private theorem range_northHemi :
    range northHemi = {u : sphere (0 : E3) 1 | 0 ≤ (u : E3) 2} := by
  ext u
  constructor
  · rintro ⟨x, rfl⟩
    rw [mem_ofPred_eq, northHemi_coord2]
    have hx : ‖(x : E2)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    have hnum : 0 ≤ 1 - ‖(x : E2)‖ ^ 2 := by nlinarith [norm_nonneg (x : E2)]
    exact div_nonneg hnum (by positivity)
  · intro hu
    have hu2 : 0 ≤ (u : E3) 2 := hu
    have hnormu : (u : E3) 0 ^ 2 + (u : E3) 1 ^ 2 + (u : E3) 2 ^ 2 = 1 := by
      have h1 : ‖(u : E3)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere u]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h1
    have hden : 0 < 1 + (u : E3) 2 := by linarith
    let x0 : E2 := (1 + (u : E3) 2)⁻¹ • WithLp.toLp 2 ![(u : E3) 0, (u : E3) 1]
    have hx0_sq : ‖x0‖ ^ 2 = (1 - (u : E3) 2) / (1 + (u : E3) 2) := by
      have h2 : ‖(WithLp.toLp 2 ![(u : E3) 0, (u : E3) 1] : E2)‖ ^ 2 =
          (u : E3) 0 ^ 2 + (u : E3) 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      simp only [x0, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hden, mul_pow, h2]
      have hsub : (u : E3) 0 ^ 2 + (u : E3) 1 ^ 2 = (1 - (u : E3) 2) * (1 + (u : E3) 2) := by
        nlinarith
      rw [hsub]
      field_simp [hden.ne']
    have hx0_mem : x0 ∈ closedBall (0 : E2) 1 := by
      rw [mem_closedBall_zero_iff]
      have hle : ‖x0‖ ^ 2 ≤ 1 := by
        rw [hx0_sq, div_le_one hden]
        linarith
      nlinarith [norm_nonneg x0]
    refine ⟨⟨x0, hx0_mem⟩, Subtype.ext ?_⟩
    rw [northHemi, LinearIsometry.coe_closedBallHemisphereMap_apply]
    have h1p : 1 + ‖x0‖ ^ 2 = 2 / (1 + (u : E3) 2) := by
      rw [hx0_sq]
      field_simp [hden.ne']
      ring
    have hm1 : ‖x0‖ ^ 2 - 1 = -(2 * (u : E3) 2) / (1 + (u : E3) 2) := by
      rw [hx0_sq]
      field_simp [hden.ne']
      ring
    have hx00 : x0 0 = (1 + (u : E3) 2)⁻¹ * (u : E3) 0 := rfl
    have hx01 : x0 1 = (1 + (u : E3) 2)⁻¹ * (u : E3) 1 := rfl
    ext i
    fin_cases i
    · change (1 + ‖x0‖ ^ 2)⁻¹ *
          (2 * (x0 0) + (‖x0‖ ^ 2 - 1) * (-(EuclideanSpace.single 2 1 : E3) 0)) = (u : E3) 0
      rw [hx00, h1p]
      simp only [PiLp.single_apply, Fin.reduceEq, ↓reduceIte, neg_zero, mul_zero, add_zero]
      field_simp [hden.ne']
    · change (1 + ‖x0‖ ^ 2)⁻¹ *
          (2 * (x0 1) + (‖x0‖ ^ 2 - 1) * (-(EuclideanSpace.single 2 1 : E3) 1)) = (u : E3) 1
      rw [hx01, h1p]
      simp only [PiLp.single_apply, Fin.reduceEq, ↓reduceIte, neg_zero, mul_zero, add_zero]
      field_simp [hden.ne']
    · change (1 + ‖x0‖ ^ 2)⁻¹ *
          (2 * 0 + (‖x0‖ ^ 2 - 1) * (-(EuclideanSpace.single 2 1 : E3) 2)) = (u : E3) 2
      simp only [h1p, hm1, PiLp.single_apply, ↓reduceIte, mul_zero, zero_add]
      field_simp [hden.ne']

private theorem image_boundary_northHemi :
    northHemi '' (𝓡∂ 2).boundary (closedBall (0 : E2) 1) =
      {u : sphere (0 : E3) 1 | (u : E3) 2 = 0} := by
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hnorm : ‖(x : E2)‖ = 1 := by
      rw [boundary_closedBall (E := E2) (n := 2)] at hx
      exact mem_sphere_zero_iff_norm.1 hx
    rw [mem_ofPred_eq, northHemi_coord2, hnorm]
    norm_num
  · intro hu
    have hu0 : (u : E3) 2 = 0 := hu
    have hmem : u ∈ range northHemi := by
      rw [range_northHemi]
      exact hu0.ge
    obtain ⟨x, rfl⟩ := hmem
    refine ⟨x, ?_, rfl⟩
    rw [boundary_closedBall (E := E2) (n := 2), Set.mem_preimage, mem_sphere_zero_iff_norm]
    rw [northHemi_coord2, div_eq_zero_iff] at hu0
    have hpos : (1 + ‖(x : E2)‖ ^ 2) ≠ 0 := by positivity
    have h1 : 1 - ‖(x : E2)‖ ^ 2 = 0 := hu0.resolve_right hpos
    nlinarith [norm_nonneg (x : E2)]

/-- Smooth embedding `E2 ↪ S²` via inverse stereographic projection from `northPole3` scaled by 2,
mapping `ball 0 1` onto the open southern hemisphere `{u : S² | u 2 < 0}`. -/
private def southStereo : SmoothEmbedding (𝓡 2) (𝓡 2) ∞ E2 (sphere (0 : E3) 1) :=
  let e2 : E2 ≃L[ℝ] E2 :=
    { toFun := fun x => (2 : ℝ) • x
      invFun := fun x => (2 : ℝ)⁻¹ • x
      map_add' := fun x y => smul_add 2 x y
      map_smul' := fun r x => smul_comm (2 : ℝ) r x
      left_inv := fun x => by simp [smul_smul]
      right_inv := fun x => by simp [smul_smul]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  SmoothEmbedding.ofIsSmoothEmbedding ((stereographic' 2 northPole3).symm ∘ e2)
    (isSmoothEmbedding_comp_continuousLinearEquiv e2
      (TauCeti.isSmoothEmbedding_stereographic'_symm northPole3 (k := ∞)))

private theorem southStereo_apply (x : E2) :
    southStereo x = (stereographic' 2 northPole3).symm ((2 : ℝ) • x) := by
  simp [southStereo]

private theorem southStereo_coord2 (x : E2) :
    (southStereo x : E3) 2 = (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) := by
  have hcoe :=
    congrFun (TauCeti.coe_comp_stereographic'_symm (n := 2) northPole3) ((2 : ℝ) • x)
  rw [southStereo_apply]
  have hrew :
      (((↑) : sphere (0 : E3) 1 → E3) ((stereographic' 2 northPole3).symm ((2 : ℝ) • x))) =
      (((↑) : sphere (0 : E3) 1 → E3) ∘ (stereographic' 2 northPole3).symm) ((2 : ℝ) • x) := rfl
  rw [hrew, hcoe]
  simp only [Function.comp_apply, stereoInvFunAux_apply, PiLp.smul_apply, PiLp.add_apply,
    smul_eq_mul]
  set w : (ℝ ∙ (northPole3 : E3))ᗮ :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
      (ne_zero_of_mem_unit_sphere northPole3)).repr.symm ((2 : ℝ) • x)
  have hw2 : (w : E3) 2 = 0 := by
    have hinner : ⟪(northPole3 : E3), (w : E3)⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2
    simpa [northPole3, EuclideanSpace.inner_single_left] using hinner
  have hwnorm : ‖(w : E3)‖ = 2 * ‖x‖ := by
    rw [Submodule.norm_coe]
    simp [w, norm_smul]
  rw [hw2, hwnorm]
  have hn2 : (northPole3 : E3) 2 = 1 := by simp [northPole3]
  rw [hn2]
  have hpos : ‖x‖ ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hpos]
  ring

private theorem image_ball_southStereo :
    southStereo '' ball (0 : E2) 1 = {u : sphere (0 : E3) 1 | (u : E3) 2 < 0} := by
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_ofPred_eq, southStereo_coord2]
    have hx' : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
    exact div_neg_of_neg_of_pos (by nlinarith [norm_nonneg x]) (by positivity)
  · intro hu
    have hu2 : (u : E3) 2 < 0 := hu
    have hne : u ≠ northPole3 := by
      intro h
      rw [h] at hu2
      have h1 : (northPole3 : E3) 2 = 1 := by simp [northPole3]
      linarith
    have hsrc : u ∈ (stereographic' 2 northPole3).source := by
      rw [stereographic'_source]
      exact hne
    let x : E2 := (2 : ℝ)⁻¹ • stereographic' 2 northPole3 u
    have hfx : southStereo x = u := by
      rw [southStereo_apply]
      dsimp only [x]
      rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul,
        (stereographic' 2 northPole3).left_inv hsrc]
    refine ⟨x, ?_, hfx⟩
    rw [mem_ball_zero_iff]
    have h2 : (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) < 0 := by
      rw [← southStereo_coord2 x, hfx]
      exact hu2
    have hnum : ‖x‖ ^ 2 - 1 < 0 := by
      have hpos : 0 < ‖x‖ ^ 2 + 1 := by positivity
      exact ((div_neg_iff.1 h2).resolve_left (fun h => hpos.not_gt h.2)).1
    nlinarith [norm_nonneg x]

private theorem image_sphere_southStereo :
    southStereo '' sphere (0 : E2) 1 = {u : sphere (0 : E3) 1 | (u : E3) 2 = 0} := by
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_ofPred_eq, southStereo_coord2, mem_sphere_zero_iff_norm.1 hx]
    norm_num
  · intro hu
    have hu2 : (u : E3) 2 = 0 := hu
    have hne : u ≠ northPole3 := by
      intro h
      rw [h] at hu2
      have h1 : (northPole3 : E3) 2 = 1 := by simp [northPole3]
      linarith
    have hsrc : u ∈ (stereographic' 2 northPole3).source := by
      rw [stereographic'_source]
      exact hne
    let x : E2 := (2 : ℝ)⁻¹ • stereographic' 2 northPole3 u
    have hfx : southStereo x = u := by
      rw [southStereo_apply]
      dsimp only [x]
      rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul,
        (stereographic' 2 northPole3).left_inv hsrc]
    refine ⟨x, ?_, hfx⟩
    rw [mem_sphere_zero_iff_norm]
    have h2 : (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) = 0 := by
      rw [← southStereo_coord2 x, hfx]
      exact hu2
    have hpos : ‖x‖ ^ 2 + 1 ≠ 0 := by positivity
    have h1 : ‖x‖ ^ 2 - 1 = 0 := (div_eq_zero_iff.1 h2).resolve_right hpos
    nlinarith [norm_nonneg x]

/-- Antipodal diffeomorphism of `S²`. -/
private def antipodalDiffeomorph2 :
    sphere (0 : E3) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯ sphere (0 : E3) 1 where
  toFun u := -u
  invFun u := -u
  left_inv u := neg_neg u
  right_inv u := neg_neg u
  contMDiff_toFun := contMDiff_neg_sphere
  contMDiff_invFun := contMDiff_neg_sphere

end Helpers

/-! ### Section 2: Two-piece gluing of `Ω` and `openBall3` -/

/-- Two-piece topological gluing data gluing `X` (index `false`) and `Y` (index `true`) along open
subsets `U ⊆ X` and `V ⊆ Y` via a homeomorphism `τ : U ≃ₜ V`. -/
private def twoPieceGlueData {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Opens X) (V : Opens Y) (τ : U ≃ₜ V) : TopCat.GlueData.{0} :=
  TopCat.GlueData.mk'
    { J := Bool
      U := fun b => match b with
        | false => TopCat.of X
        | true => TopCat.of Y
      V := fun i j => match i, j with
        | false, false => ⊤
        | false, true => U
        | true, false => V
        | true, true => ⊤
      t := fun i j => match i, j with
        | false, false => TopCat.ofHom (ContinuousMap.id _)
        | false, true => TopCat.ofHom ⟨τ, τ.continuous⟩
        | true, false => TopCat.ofHom ⟨τ.symm, τ.symm.continuous⟩
        | true, true => TopCat.ofHom (ContinuousMap.id _)
      V_id := fun i => by cases i <;> rfl
      t_id := fun i => by cases i <;> rfl
      t_inter := fun i j k x hx => by
        cases i <;> cases j <;> cases k
        · exact trivial
        · exact hx
        · exact (τ x).2
        · exact trivial
        · exact trivial
        · exact (τ.symm x).2
        · exact hx
        · exact trivial
      cocycle := fun i j k x h => by
        cases i <;> cases j <;> cases k
        · rfl
        · rfl
        · exact congrArg Subtype.val (τ.symm_apply_apply x)
        · rfl
        · rfl
        · exact congrArg Subtype.val (τ.apply_symm_apply x)
        · rfl
        · rfl }

private local instance instCountableTwoPieceJ
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Opens X} {V : Opens Y} {τ : U ≃ₜ V} :
    Countable (twoPieceGlueData U V τ).J :=
  inferInstanceAs (Countable Bool)

private local instance instNonemptyTwoPieceJ
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Opens X} {V : Opens Y} {τ : U ≃ₜ V} :
    Nonempty (twoPieceGlueData U V τ).J :=
  inferInstanceAs (Nonempty Bool)

private local instance instChartedSpaceTwoPieceU
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Opens X} {V : Opens Y} {τ : U ≃ₜ V}
    [ChartedSpace E2 X] [ChartedSpace E2 Y] (i : (twoPieceGlueData U V τ).J) :
    ChartedSpace E2 ((twoPieceGlueData U V τ).U i) :=
  match i with
  | false => inferInstanceAs (ChartedSpace E2 X)
  | true => inferInstanceAs (ChartedSpace E2 Y)

private local instance instChartedSpaceTwoPieceV
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Opens X} {V : Opens Y} {τ : U ≃ₜ V}
    [ChartedSpace E2 X] [ChartedSpace E2 Y]
    (ij : (twoPieceGlueData U V τ).J × (twoPieceGlueData U V τ).J) :
    ChartedSpace E2 ((twoPieceGlueData U V τ).V ij) :=
  match ij with
  | (false, false) => inferInstanceAs (ChartedSpace E2 (⊤ : Opens X))
  | (false, true) => inferInstanceAs (ChartedSpace E2 U)
  | (true, false) => inferInstanceAs (ChartedSpace E2 V)
  | (true, true) => inferInstanceAs (ChartedSpace E2 (⊤ : Opens Y))

private local instance instIsManifoldTwoPieceU
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Opens X} {V : Opens Y} {τ : U ≃ₜ V}
    [ChartedSpace E2 X] [ChartedSpace E2 Y]
    [IsManifold (𝓡 2) ∞ X] [IsManifold (𝓡 2) ∞ Y]
    (i : (twoPieceGlueData U V τ).J) :
    IsManifold (𝓡 2) ∞ ((twoPieceGlueData U V τ).U i) :=
  match i with
  | false => inferInstanceAs (IsManifold (𝓡 2) ∞ X)
  | true => inferInstanceAs (IsManifold (𝓡 2) ∞ Y)

private local instance instSecondCountableTwoPieceU
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Opens X} {V : Opens Y} {τ : U ≃ₜ V}
    [SecondCountableTopology X] [SecondCountableTopology Y]
    (i : (twoPieceGlueData U V τ).J) :
    SecondCountableTopology ((twoPieceGlueData U V τ).U i) :=
  match i with
  | false => inferInstanceAs (SecondCountableTopology X)
  | true => inferInstanceAs (SecondCountableTopology Y)

private local instance instConnectedTwoPieceU
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Opens X} {V : Opens Y} {τ : U ≃ₜ V}
    [ConnectedSpace X] [ConnectedSpace Y]
    (i : (twoPieceGlueData U V τ).J) :
    ConnectedSpace ((twoPieceGlueData U V τ).U i) :=
  match i with
  | false => inferInstanceAs (ConnectedSpace X)
  | true => inferInstanceAs (ConnectedSpace Y)

private theorem isCompatible_twoPieceGlueData
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace E2 X] [ChartedSpace E2 Y]
    {U : Opens X} {V : Opens Y} (τd : U ≃ₘ⟮𝓡 2, 𝓡 2⟯ V) :
    (twoPieceGlueData U V τd.toHomeomorph).IsCompatible (𝓡 2) ∞ := by
  refine TopCat.GlueData.IsCompatible.of_isLocalDiffeomorph_t (fun i j => ?_) (fun i j => ?_)
  · cases i <;> cases j
    · exact isLocalDiffeomorph_subtype_val (U := (⊤ : Opens X))
    · exact isLocalDiffeomorph_subtype_val (U := U)
    · exact isLocalDiffeomorph_subtype_val (U := V)
    · exact isLocalDiffeomorph_subtype_val (U := (⊤ : Opens Y))
  · cases i <;> cases j
    · exact (Diffeomorph.refl (𝓡 2) (⊤ : Opens X) ∞).isLocalDiffeomorph
    · exact τd.isLocalDiffeomorph
    · exact τd.symm.isLocalDiffeomorph
    · exact (Diffeomorph.refl (𝓡 2) (⊤ : Opens Y) ∞).isLocalDiffeomorph

private abbrev capTau {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {δ : ℝ} (hδ : 0 < δ) {Ω : Opens (InteriorManifold M)} {V_Ω : Opens Ω}
    (e_col : ((⟨Ioo (-δ) δ, isOpen_Ioo⟩ : Opens ℝ) × Circle)
      ≃ₘ⟮𝓘(ℝ).prod (𝓡 1), 𝓡 2⟯ V_Ω) :
    V_Ω ≃ₘ⟮𝓡 2, 𝓡 2⟯ openAnnulusInBall :=
  e_col.symm.trans (annulusDiffeomorph hδ)

private abbrev capGlue {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {δ : ℝ} (hδ : 0 < δ) {Ω : Opens (InteriorManifold M)} {V_Ω : Opens Ω}
    (e_col : ((⟨Ioo (-δ) δ, isOpen_Ioo⟩ : Opens ℝ) × Circle)
      ≃ₘ⟮𝓘(ℝ).prod (𝓡 1), 𝓡 2⟯ V_Ω) :
    TopCat.GlueData.{0} :=
  twoPieceGlueData V_Ω openAnnulusInBall (capTau hδ e_col).toHomeomorph

private lemma capGlue_glue_rel {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {δ : ℝ} (hδ : 0 < δ) {Ω : Opens (InteriorManifold M)} {V_Ω : Opens Ω}
    (e_col : ((⟨Ioo (-δ) δ, isOpen_Ioo⟩ : Opens ℝ) × Circle)
      ≃ₘ⟮𝓘(ℝ).prod (𝓡 1), 𝓡 2⟯ V_Ω) (z : V_Ω) :
    (capGlue hδ e_col).toGlueData.ι false z.1 =
      (capGlue hδ e_col).toGlueData.ι true (capTau hδ e_col z).1 :=
  ((capGlue hδ e_col).glue_condition_apply false true z).symm

/-- Homotopy equivalence between `(-δ, δ) × Circle` and `Circle`. -/
private def prodIooCircleHomotopyEquiv {δ : ℝ} (hδ : 0 < δ) :
    ContinuousMap.HomotopyEquiv ((⟨Ioo (-δ) δ, isOpen_Ioo⟩ : Opens ℝ) × Circle) Circle :=
  let Iδ : Opens ℝ := ⟨Ioo (-δ) δ, isOpen_Ioo⟩
  let z0 : Iδ := ⟨0, ⟨by linarith, hδ⟩⟩
  { toFun := ContinuousMap.snd
    invFun := ⟨fun z => (z0, z), continuous_const.prodMk continuous_id⟩
    left_inv := ⟨{
      toFun := fun p => (⟨(p.1 : ℝ) * p.2.1.1, by
        have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
        have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
        have hx1 : -δ < p.2.1.1 := p.2.1.2.1
        have hx2 : p.2.1.1 < δ := p.2.1.2.2
        constructor <;> nlinarith⟩, p.2.2)
      continuous_toFun := by
        refine Continuous.prodMk ?_ (continuous_snd.comp continuous_snd)
        refine Continuous.subtype_mk ?_ _
        exact (continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
      map_zero_left := fun p => Prod.ext (Subtype.ext (by simp [z0])) rfl
      map_one_left := fun p => Prod.ext (Subtype.ext (by simp)) rfl }⟩
    right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }

/-- `H₁(S; ℚ)` has finrank at most `finrank ℚ H₁(M; ℚ)` for a compact boundaryless 2-manifold `S`
covered by two open sets `U, V` with `U ≃ₕ M`, `V` contractible, and `U ∩ V` path-connected and
homotopy equivalent to `Circle`. -/
private theorem finrank_H1_le_of_cap_cover
    {S M : Type} [TopologicalSpace S] [TopologicalSpace M]
    [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
    {U V : Set S} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    [PathConnectedSpace ↥(U ∩ V)]
    (eU : ContinuousMap.HomotopyEquiv M U)
    (hV_contr : ContractibleSpace V)
    (eUV : ContinuousMap.HomotopyEquiv ↥(U ∩ V) Circle) :
    finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of S)) ≤
    finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of M)) := by
  let Q : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  -- Both `S` and `Circle` have finite CW type, so `H₁(S; ℚ)` and `H₁(U ∩ V; ℚ)` are finite.
  let _ : FiniteCWType S := FiniteCWType.of_isManifold (I := 𝓡 2) (M := S)
  let _ : Module.Finite ℚ ↥((TopCat.toSSet.obj (TopCat.of S)).homology Q 1) :=
    finite_singularHomology_of_finiteCWType S Q 1
  let _ : FiniteCWType Circle := FiniteCWType.of_isManifold (I := 𝓡 1) (M := Circle)
  let _ : Module.Finite ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj Q).obj (TopCat.of Circle)) :=
    finite_singularHomology_of_finiteCWType Circle Q 1
  let _ : Module.Finite ℚ ↥((TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))).homology Q 1) :=
    Module.Finite.equiv (eUV.singularHomologyIso Q 1).symm.toLinearEquiv
  -- `U ∩ V` is path-connected, so its reduced `H₀` vanishes and `mayerVietorisδ` is `0`.
  have hδ0 : TopCat.mayerVietorisδ (X := TopCat.of S) Q hU hV hUV 1 0 = 0 := by
    rw [← TopCat.reducedMayerVietorisδ_comp_ι (X := TopCat.of S) Q hU hV hUV 0]
    have hred0 :
        Limits.IsZero ((reducedSingularHomologyFunctor Q 0).obj (TopCat.of ↥(U ∩ V))) :=
      isZero_reducedSingularHomologyFunctor_zero Q (TopCat.of ↥(U ∩ V))
    have h0 : TopCat.reducedMayerVietorisδ (X := TopCat.of S) Q hU hV hUV 0 = 0 :=
      hred0.eq_of_tgt _ 0
    rw [h0, Limits.zero_comp]; rfl
  let fFrom := SSet.mayerVietorisFromBiprod Q
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) 1
  let fTo := SSet.mayerVietorisToBiprod Q
    (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := V)))))
    (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U)))))
    1
  have hex3 := TopCat.mayerVietoris_exact₃ (X := TopCat.of S) Q hU hV hUV 1 0
  have hrange_from : LinearMap.range fFrom.hom = ⊤ := by
    have hr := hex3.moduleCat_range_eq_ker
    change LinearMap.range fFrom.hom =
      LinearMap.ker (TopCat.mayerVietorisδ (X := TopCat.of S) Q hU hV hUV 1 0).hom at hr
    rw [hr, hδ0]; simp
  have hsurj_from : Surjective fFrom.hom := LinearMap.range_eq_top.1 hrange_from
  have hex2 := TopCat.mayerVietoris_exact₂ (X := TopCat.of S) Q hU hV hUV 1
  have hker_from : LinearMap.ker fFrom.hom = LinearMap.range fTo.hom :=
    hex2.moduleCat_range_eq_ker.symm
  let _ : Module.Finite ℚ (LinearMap.ker fFrom.hom) := by
    rw [hker_from]; exact Module.Finite.range fTo.hom
  let _ : Module.Finite ℚ (_ ⧸ LinearMap.ker fFrom.hom) :=
    Module.Finite.equiv (LinearMap.quotKerEquivOfSurjective fFrom.hom hsurj_from).symm
  let HU : ModuleCat.{0} ℚ := (TopCat.toSSet.obj (TopCat.of U)).homology Q 1
  let HV : ModuleCat.{0} ℚ := (TopCat.toSSet.obj (TopCat.of V)).homology Q 1
  let _ : Module.Finite ℚ (HU ⊞ HV : ModuleCat.{0} ℚ) :=
    Module.Finite.of_submodule_quotient (LinearMap.ker fFrom.hom)
  -- `V` is contractible, so `H₁(V; ℚ) = 0`, identifying `H₁(U) ⊞ H₁(V) ≃ₗ[ℚ] H₁(U)`.
  have hHV0 : Limits.IsZero HV :=
    isZero_singularHomologyFunctor_of_contractibleSpace Q (TopCat.of V) one_ne_zero
  have hHV_sub : Subsingleton HV := ModuleCat.isZero_iff_subsingleton.1 hHV0
  let eProd := (ModuleCat.biprodIsoProd HU HV).toLinearEquiv
  let eProj : (↥HU × ↥HV) ≃ₗ[ℚ] ↥HU :=
    { toFun := Prod.fst, invFun := fun x => (x, 0),
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      left_inv := fun p => Prod.ext rfl (hHV_sub.elim 0 p.2), right_inv := fun _ => rfl }
  let eBip : ↥(HU ⊞ HV : ModuleCat.{0} ℚ) ≃ₗ[ℚ] ↥HU := eProd.trans eProj
  let _ : Module.Finite ℚ ↥HU := Module.Finite.equiv eBip
  have hsurj_U : Surjective (fFrom.hom.comp eBip.symm.toLinearMap) :=
    hsurj_from.comp eBip.symm.surjective
  have hle_U :
      finrank ℚ ↥((TopCat.toSSet.obj (TopCat.of S)).homology Q 1) ≤ finrank ℚ ↥HU :=
    LinearMap.finrank_le_finrank_of_surjective hsurj_U
  have heq_UM :
      finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj Q).obj (TopCat.of U)) =
      finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj Q).obj (TopCat.of M)) :=
    (eU.singularHomologyIso Q 1).symm.toLinearEquiv.finrank_eq
  exact hle_U.trans_eq heq_UM

/-! ### Section 3: Capping properties and 2D Palais–Cerf uncapping -/

/-- Hausdorffness of the capped surface glued from `Ω` and `openBall3`. -/
private theorem capGlue_t2
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M] [T2Space M]
    {fInt : M → InteriorManifold M} {δ : ℝ} (hδ : 0 < δ)
    {Ψ : ℝ × Circle → InteriorManifold M} {Ω : Opens (InteriorManifold M)}
    (hΨ_loc : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 1)) (𝓡 2) ∞ Ψ)
    (hΨ_neg : ∀ t ∈ Ioo (-2 * δ) 0, ∀ z : Circle, Ψ (t, z) ∉ range fInt)
    (hΩ_eq : (Ω : Set (InteriorManifold M)) = range fInt ∪ Ψ '' (Ioo (-δ) δ ×ˢ univ))
    {V_Ω : Opens Ω}
    (hVΩ_eq : (V_Ω : Set Ω) = {u : Ω | u.1 ∈ Ψ '' (Ioo (-δ) δ ×ˢ (univ : Set Circle))})
    (e_col : ((⟨Ioo (-δ) δ, isOpen_Ioo⟩ : Opens ℝ) × Circle)
      ≃ₘ⟮𝓘(ℝ).prod (𝓡 1), 𝓡 2⟯ V_Ω)
    (he_col_apply : ∀ p, (e_col p).1.1 = Ψ (p.1.1, p.2)) :
    T2Space (capGlue hδ e_col).toGlueData.glued := by
  have hsep : ∀ (x : Ω), x ∉ range ((capGlue hδ e_col).f false true) →
      ∀ (y : openBall3), y ∉ range ((capGlue hδ e_col).f true false) →
      ∃ A ∈ 𝓝 x, ∃ B ∈ 𝓝 y, ∀ z : (capGlue hδ e_col).V (false, true),
        (capGlue hδ e_col).f false true z ∈ A →
        (capGlue hδ e_col).f true false ((capGlue hδ e_col).t false true z) ∉ B := by
    intro x hx y hy
    have hx_notV : x ∉ (V_Ω : Set Ω) := fun h => hx ⟨⟨x, h⟩, rfl⟩
    have hx_range : x.1 ∈ range fInt := by
      have hxΩ : x.1 ∈ (Ω : Set (InteriorManifold M)) := x.2
      rw [hΩ_eq] at hxΩ
      rw [hVΩ_eq] at hx_notV
      exact hxΩ.resolve_right hx_notV
    have hy_le1 : ‖y.1‖ ≤ 1 := by
      by_contra hlt
      push Not at hlt
      exact hy ⟨⟨y, hlt⟩, rfl⟩
    let Kneg : Set (InteriorManifold M) := Ψ '' (Icc (-δ) (-δ / 2) ×ˢ (univ : Set Circle))
    have hKneg_closed : IsClosed Kneg :=
      ((isCompact_Icc.prod isCompact_univ).image hΨ_loc.contMDiff.continuous).isClosed
    have hx_notK : x.1 ∉ Kneg := by
      rintro ⟨⟨t, z⟩, ⟨ht, -⟩, hEq⟩
      have ht_neg : t ∈ Ioo (-2 * δ) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact hΨ_neg t ht_neg z (hEq.symm ▸ hx_range)
    let A : Set Ω := {u : Ω | u.1 ∉ Kneg}
    have hA_open : IsOpen A := hKneg_closed.isOpen_compl.preimage continuous_subtype_val
    let B : Set openBall3 := {w : openBall3 | ‖w.1‖ < 3 / 2}
    have hB_open : IsOpen B :=
      isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
    have hyB : y ∈ B := by
      change ‖y.1‖ < 3 / 2
      linarith
    refine ⟨A, hA_open.mem_nhds hx_notK, B, hB_open.mem_nhds hyB, fun z hzA hzB => ?_⟩
    let zV : V_Ω := z
    let p := e_col.symm zV
    have hzp : e_col p = zV := e_col.apply_symm_apply zV
    have hnorm_τ : ‖(capTau hδ e_col zV).1.1‖ = 2 + p.1.1 / δ := norm_annulusDiffeomorph hδ p
    have hlt32 : 2 + p.1.1 / δ < 3 / 2 := by
      rw [← hnorm_τ]
      exact hzB
    have hp_le : p.1.1 ≤ -δ / 2 := by
      have : p.1.1 / δ < -1 / 2 := by linarith
      have := (div_lt_iff₀ hδ).1 this
      linarith
    have hz_inK : zV.1.1 ∈ Kneg := by
      refine ⟨(p.1.1, p.2), ⟨⟨p.1.2.1.le, hp_le⟩, mem_univ _⟩, ?_⟩
      rw [← he_col_apply p, hzp]
    exact hzA hz_inK
  exact (capGlue hδ e_col).t2Space_iff_forall_nhds.2 ⟨fun i => by
    cases i
    · exact inferInstanceAs (T2Space Ω)
    · exact inferInstanceAs (T2Space openBall3),
    fun i j x hx y hy => by
      cases i <;> cases j
      · exact (hx ⟨⟨x, trivial⟩, rfl⟩).elim
      · exact hsep x hx y hy
      · obtain ⟨A, hA, B, hB, hAB⟩ := hsep y hy x hx
        refine ⟨B, hB, A, hA, fun z hzB hzA => ?_⟩
        have hinv : (capGlue hδ e_col).t false true ((capGlue hδ e_col).t true false z) = z :=
          (capTau hδ e_col).apply_symm_apply z
        exact hAB ((capGlue hδ e_col).t true false z) hzA (by rwa [hinv])
      · exact (hx ⟨⟨x, trivial⟩, rfl⟩).elim⟩

/-- Compactness of the capped surface glued from `Ω` and `openBall3`. -/
private theorem capGlue_compact
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M] [CompactSpace M]
    {fInt : M → InteriorManifold M} (hfInt_cd : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ fInt)
    {δ : ℝ} (hδ : 0 < δ)
    {Ψ : ℝ × Circle → InteriorManifold M} {Ω : Opens (InteriorManifold M)}
    (hΨ_pos : ∀ t ∈ Ioo 0 (2 * δ), ∀ z : Circle, Ψ (t, z) ∈ fInt '' (𝓡∂ 2).interior M)
    (hΩ_eq : (Ω : Set (InteriorManifold M)) = range fInt ∪ Ψ '' (Ioo (-δ) δ ×ˢ univ))
    {V_Ω : Opens Ω}
    (e_col : ((⟨Ioo (-δ) δ, isOpen_Ioo⟩ : Opens ℝ) × Circle)
      ≃ₘ⟮𝓘(ℝ).prod (𝓡 1), 𝓡 2⟯ V_Ω)
    (he_col_apply : ∀ p, (e_col p).1.1 = Ψ (p.1.1, p.2)) :
    CompactSpace (capGlue hδ e_col).toGlueData.glued := by
  let S : Type := (capGlue hδ e_col).toGlueData.glued
  let ιΩ : Ω → S := (capGlue hδ e_col).toGlueData.ι false
  let ιB : openBall3 → S := (capGlue hδ e_col).toGlueData.ι true
  rw [← isCompact_univ_iff]
  let fΩ : M → Ω := fun y => ⟨fInt y, by
    change fInt y ∈ (Ω : Set (InteriorManifold M))
    rw [hΩ_eq]
    exact Or.inl ⟨y, rfl⟩⟩
  have hfΩ_cont : Continuous fΩ := hfInt_cd.continuous.subtype_mk _
  have hK1 : IsCompact ((ιΩ ∘ fΩ) '' (univ : Set M)) :=
    isCompact_univ.image (((capGlue hδ e_col).ι_isOpenEmbedding false).continuous.comp hfΩ_cont)
  let K2B : Set openBall3 := {w : openBall3 | ‖w.1‖ ≤ 2}
  have hK2B_comp : IsCompact K2B := by
    have hsub : Subtype.val '' K2B = closedBall (0 : E2) 2 := by
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact mem_closedBall_zero_iff.2 hw
      · intro hv
        have hv2 : ‖v‖ ≤ 2 := mem_closedBall_zero_iff.1 hv
        exact ⟨⟨v, mem_ball_zero_iff.2 (by linarith)⟩, hv2, rfl⟩
    exact (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : openBall3 → E2)).isCompact_iff.2
      (by rw [hsub]; exact isCompact_closedBall (0 : E2) 2)
  have hK2 : IsCompact (ιB '' K2B) :=
    hK2B_comp.image ((capGlue hδ e_col).ι_isOpenEmbedding true).continuous
  have huniv : (univ : Set S) = (ιΩ ∘ fΩ) '' univ ∪ ιB '' K2B := by
    ext s
    simp only [mem_univ, true_iff, mem_union]
    obtain ⟨i, u, rfl⟩ := (capGlue hδ e_col).ι_jointly_surjective s
    cases i
    · have huΩ : u.1 ∈ (Ω : Set (InteriorManifold M)) := u.2
      rw [hΩ_eq] at huΩ
      rcases huΩ with ⟨y, hyEq⟩ | ⟨⟨t, ζ⟩, ⟨ht, -⟩, hEq⟩
      · exact Or.inl ⟨y, mem_univ _, congrArg ιΩ (Subtype.ext hyEq)⟩
      · by_cases ht0 : t ≤ 0
        · let p : (⟨Ioo (-δ) δ, isOpen_Ioo⟩ : Opens ℝ) × Circle := (⟨t, ht⟩, ζ)
          have hu_eq : u = (e_col p).1 := Subtype.ext (hEq.symm.trans (he_col_apply p).symm)
          have hτp : capTau hδ e_col (e_col p) = annulusDiffeomorph hδ p := by
            simp only [capTau, Diffeomorph.coe_trans, Function.comp_apply, e_col.symm_apply_apply]
          have hnorm_τ : ‖(capTau hδ e_col (e_col p)).1.1‖ ≤ 2 := by
            rw [hτp, norm_annulusDiffeomorph hδ p]
            have : t / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht0 hδ.le
            linarith
          refine Or.inr ⟨(capTau hδ e_col (e_col p)).1, hnorm_τ, ?_⟩
          dsimp only [ιΩ, ιB]
          rw [← capGlue_glue_rel hδ e_col (e_col p), ← hu_eq]
        · push Not at ht0
          obtain ⟨y, -, hyEq⟩ := hΨ_pos t ⟨ht0, by linarith [ht.2]⟩ ζ
          exact Or.inl ⟨y, mem_univ _, congrArg ιΩ (Subtype.ext (hyEq.trans hEq))⟩
    · by_cases hu2 : ‖u.1‖ ≤ 2
      · exact Or.inr ⟨u, hu2, rfl⟩
      · push Not at hu2
        let wA : openAnnulusInBall := ⟨u, show 1 < ‖u.1‖ by linarith⟩
        let zV : V_Ω := (capTau hδ e_col).symm wA
        let p := e_col.symm zV
        have hzV_eq : e_col p = zV := e_col.apply_symm_apply zV
        have hτp : annulusDiffeomorph hδ p = wA := by
          have h := (capTau hδ e_col).apply_symm_apply wA
          simpa only [capTau, Diffeomorph.coe_trans, Function.comp_apply, zV, p] using h
        have hnorm_u : ‖u.1‖ = 2 + p.1.1 / δ := by
          rw [← norm_annulusDiffeomorph hδ p, hτp]
        have hp_pos : 0 < p.1.1 := (div_pos_iff_of_pos_right hδ).1 (by linarith)
        obtain ⟨y, -, hyEq⟩ := hΨ_pos p.1.1 ⟨hp_pos, by linarith [p.1.2.2]⟩ p.2
        have hz_eq : zV.1 = fΩ y :=
          Subtype.ext (by rw [← hzV_eq, he_col_apply p]; exact hyEq.symm)
        refine Or.inl ⟨y, mem_univ _, ?_⟩
        change ιΩ (fΩ y) = ιB u
        dsimp only [ιΩ, ιB]
        rw [← hz_eq, capGlue_glue_rel hδ e_col zV]
        exact congrArg (fun q : openAnnulusInBall => (capGlue hδ e_col).toGlueData.ι true q.1)
          ((capTau hδ e_col).apply_symm_apply wA)
  rw [huniv]
  exact hK1.union hK2

/-- Orientability of the capped surface glued from `Ω` and `openBall3`. -/
private theorem capGlue_orientable
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M]
    (hO : Orientable (𝓡∂ 2) M)
    {δ : ℝ} (hδ : 0 < δ) {Ω : Opens (InteriorManifold M)} {V_Ω : Opens Ω}
    (e_col : ((⟨Ioo (-δ) δ, isOpen_Ioo⟩ : Opens ℝ) × Circle)
      ≃ₘ⟮𝓘(ℝ).prod (𝓡 1), 𝓡 2⟯ V_Ω) :
    let _ : ChartedSpace E2 (capGlue hδ e_col).toGlueData.glued :=
      (capGlue hδ e_col).chartedSpace E2
    Orientable (𝓡 2) (capGlue hδ e_col).toGlueData.glued := by
  intro _
  let S : Type := (capGlue hδ e_col).toGlueData.glued
  have hcompat : (capGlue hδ e_col).IsCompatible (𝓡 2) ∞ :=
    isCompatible_twoPieceGlueData (capTau hδ e_col)
  let _ : IsManifold (𝓡 2) ∞ S := hcompat.isManifold
  let _ : IsManifold (𝓡∂ 2) 1 M := IsManifold.of_le (n := ∞) (m := 1) (by simp)
  let _ : IsManifold (𝓡 2) 1 (InteriorManifold M) := IsManifold.of_le (n := ∞) (m := 1) (by simp)
  let _ : IsManifold (𝓡 2) 1 S := IsManifold.of_le (n := ∞) (m := 1) (by simp)
  let _ : IsManifold (𝓡 2) 1 V_Ω := IsManifold.of_le (n := ∞) (m := 1) (by simp)
  let _ : IsManifold (𝓡 2) 1 openAnnulusInBall := IsManifold.of_le (n := ∞) (m := 1) (by simp)
  let ιΩ : Ω → S := (capGlue hδ e_col).toGlueData.ι false
  let ιB : openBall3 → S := (capGlue hδ e_col).toGlueData.ι true
  obtain ⟨⟨oM⟩⟩ := hO
  let oInt : Manifold.Orientation (𝓡 2) (InteriorManifold M) (Fin (finrank ℝ E2)) :=
    oM.pullback (InteriorManifold.contMDiff_coeM.of_le (by simp))
      InteriorManifold.isInvertible_mfderiv_coeM (by simp)
  let oΩ : Manifold.Orientation (𝓡 2) Ω (Fin (finrank ℝ E2)) := oInt.restrict Ω
  let oE2 : Manifold.Orientation (𝓡 2) E2 (Fin (finrank ℝ E2)) :=
    Manifold.Orientation.model
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation (by simp)
  let oB0 : Manifold.Orientation (𝓡 2) openBall3 (Fin (finrank ℝ E2)) := oE2.restrict openBall3
  let oB0_pull : Manifold.Orientation (𝓡 2) V_Ω (Fin (finrank ℝ E2)) :=
    (oB0.restrict openAnnulusInBall).pullback ((capTau hδ e_col).contMDiff.of_le (by simp))
      (fun z => ((capTau hδ e_col).isLocalDiffeomorph z).isInvertible_mfderiv (by simp)) (by simp)
  let Iδ : Opens ℝ := ⟨Ioo (-δ) δ, isOpen_Ioo⟩
  let _ : ConnectedSpace Iδ :=
    isConnected_iff_connectedSpace.1
      ⟨⟨0, ⟨by linarith, hδ⟩⟩, (convex_Ioo (-δ) δ).isPreconnected⟩
  let _ : ConnectedSpace Circle :=
    isConnected_iff_connectedSpace.1
      (isConnected_sphere (E := ℂ) (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one)
  let _ : ConnectedSpace V_Ω := e_col.toHomeomorph.surjective.connectedSpace e_col.continuous
  obtain ⟨oB, hτ_op⟩ : ∃ oB : Manifold.Orientation (𝓡 2) openBall3 (Fin (finrank ℝ E2)),
      ∀ z : V_Ω, (oΩ.restrict V_Ω).IsOrientationPreservingAt
        (oB.restrict openAnnulusInBall) (capTau hδ e_col) z := by
    rcases (oΩ.restrict V_Ω).eq_or_eq_neg oB0_pull with hpos | hneg
    · refine ⟨oB0, fun z => ?_⟩
      rw [hpos]
      exact Manifold.Orientation.isOrientationPreservingAt_pullback _ _ _ _ z
    · refine ⟨-oB0, fun z => ?_⟩
      have hpull_neg : oΩ.restrict V_Ω =
          ((-oB0).restrict openAnnulusInBall).pullback ((capTau hδ e_col).contMDiff.of_le (by simp))
            (fun w => ((capTau hδ e_col).isLocalDiffeomorph w).isInvertible_mfderiv (by simp))
            (by simp) := by
        rw [Manifold.Orientation.restrict_neg, Manifold.Orientation.pullback_neg]
        exact hneg
      rw [hpull_neg]
      exact Manifold.Orientation.isOrientationPreservingAt_pullback _ _ _ _ z
  have hιΩ_loc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ ιΩ := hcompat.isLocalDiffeomorph_ι false
  have hιB_loc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ ιB := hcompat.isLocalDiffeomorph_ι true
  have hcov : range ιΩ ∪ range ιB = univ := by
    ext s
    simp only [mem_union, mem_range, mem_univ, iff_true]
    obtain ⟨i, u, rfl⟩ := (capGlue hδ e_col).ι_jointly_surjective s
    cases i
    · exact Or.inl ⟨u, rfl⟩
    · exact Or.inr ⟨u, rfl⟩
  have hagree : ∀ (u : Ω) (w : openBall3), ιΩ u = ιB w →
      _root_.Orientation.map (Fin (finrank ℝ E2))
        ((hιΩ_loc u).mfderivToContinuousLinearEquiv
          (NeZero.ne (∞ : WithTop ℕ∞))).toLinearEquiv
        (oΩ.orientationAt u) =
      _root_.Orientation.map (Fin (finrank ℝ E2))
        ((hιB_loc w).mfderivToContinuousLinearEquiv
          (NeZero.ne (∞ : WithTop ℕ∞))).toLinearEquiv
        (oB.orientationAt w) := by
    intro u w hEq
    obtain ⟨z, rfl, rfl⟩ : ∃ z : V_Ω, z.1 = u ∧ (capTau hδ e_col z).1 = w :=
      ((capGlue hδ e_col).ι_eq_iff_rel false true u w).1 hEq
    refine Manifold.Orientation.map_orientationAt_eq_of_comp_eventuallyEq
      (I := 𝓡 2) (I' := 𝓡 2) (n := ∞) (oP := oΩ.restrict V_Ω)
      (ρ₁ := Subtype.val) (ρ₂ := Subtype.val ∘ capTau hδ e_col) (w := z)
      hιΩ_loc hιB_loc (oΩ.isOrientationPreservingAt_restrict V_Ω z)
      ((oB.isOrientationPreservingAt_restrict openAnnulusInBall (capTau hδ e_col z)).comp
        (hτ_op z))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (((contMDiff_subtype_val (n := ∞)).comp (capTau hδ e_col).contMDiff).mdifferentiableAt
        (by simp))
      (.of_forall fun z' => capGlue_glue_rel hδ e_col z')
  exact ⟨⟨Manifold.Orientation.glue hιΩ_loc hιB_loc
    ((capGlue hδ e_col).ι_isOpenEmbedding false).injective
    ((capGlue hδ e_col).ι_isOpenEmbedding true).injective hcov hagree⟩⟩

/-- Given a diffeomorphism `φ : S ≃ₘ S²` from the capped surface `S`, align the cap onto the
southern hemisphere via 2D Palais–Cerf and extract the closed northern hemisphere as a smooth disc
embedding `eD : closedBall (0 : E2) 1 → InteriorManifold M` with `eD '' ∂D² = fInt '' ∂M`. -/
private theorem uncapDisc_of_diffeomorph_sphere_two
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M]
    {fInt : M → InteriorManifold M}
    {σ : ↥((𝓡∂ 2).boundary M) ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle}
    {δ : ℝ} (hδ : 0 < δ)
    {Ψ : ℝ × Circle → InteriorManifold M} {Ω : Opens (InteriorManifold M)}
    (hΨ_zero : ∀ z : Circle, Ψ (0, z) = fInt (σ.symm z).1)
    {V_Ω : Opens Ω}
    (e_col : ((⟨Ioo (-δ) δ, isOpen_Ioo⟩ : Opens ℝ) × Circle)
      ≃ₘ⟮𝓘(ℝ).prod (𝓡 1), 𝓡 2⟯ V_Ω)
    (he_col_apply : ∀ p, (e_col p).1.1 = Ψ (p.1.1, p.2))
    (φ : let _ : ChartedSpace E2 (capGlue hδ e_col).toGlueData.glued :=
        (capGlue hδ e_col).chartedSpace E2
      (capGlue hδ e_col).toGlueData.glued ≃ₘ⟮𝓡 2, 𝓡 2⟯ sphere (0 : E3) 1) :
    ∃ eD : closedBall (0 : E2) 1 → InteriorManifold M,
      Manifold.IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ eD ∧
      eD '' (𝓡∂ 2).boundary (closedBall (0 : E2) 1) = fInt '' (𝓡∂ 2).boundary M := by
  let S : Type := (capGlue hδ e_col).toGlueData.glued
  let _ : ChartedSpace E2 S := (capGlue hδ e_col).chartedSpace E2
  have hcompat : (capGlue hδ e_col).IsCompatible (𝓡 2) ∞ :=
    isCompatible_twoPieceGlueData (capTau hδ e_col)
  let _ : IsManifold (𝓡 2) ∞ S := hcompat.isManifold
  let ιΩ : Ω → S := (capGlue hδ e_col).toGlueData.ι false
  let ιB : openBall3 → S := (capGlue hδ e_col).toGlueData.ι true
  have hιΩ_open : IsOpenEmbedding ιΩ := (capGlue hδ e_col).ι_isOpenEmbedding false
  have hιB_open : IsOpenEmbedding ιB := (capGlue hδ e_col).ι_isOpenEmbedding true
  have hιB_emb : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 2) ∞ ιB :=
    isSmoothEmbedding_comp_isLocalDiffeomorph (f := id) (hcompat.isLocalDiffeomorph_ι true)
      hιB_open.isEmbedding (isSmoothEmbedding_diffeomorph (Diffeomorph.refl (𝓡 2) S ∞))
  let e_cap : SmoothEmbedding (𝓡 2) (𝓡 2) ∞ E2 (sphere (0 : E3) 1) :=
    SmoothEmbedding.ofIsSmoothEmbedding (φ ∘ (ιB ∘ ballSquash))
      (isSmoothEmbedding_diffeomorph_comp
        (isSmoothEmbedding_comp_diffeomorph ballSquash hιB_emb) φ)
  let oE2 : Manifold.Orientation (𝓡 2) E2 (Fin 2) :=
    Manifold.Orientation.model (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation (by simp)
  let oS2 : Manifold.Orientation (𝓡 2) (sphere (0 : E3) 1) (Fin 2) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
  obtain ⟨oS2', hs_op, hanti_rev⟩ :
      ∃ oS2' : Manifold.Orientation (𝓡 2) (sphere (0 : E3) 1) (Fin 2),
        oE2.IsOrientationPreservingAt oS2' southStereo 0 ∧
        ∀ u, oS2'.IsOrientationReversingAt oS2' antipodalDiffeomorph2 u := by
    have hloc_s : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ southStereo 0 :=
      southStereo.isLocalDiffeomorph rfl (by simp) 0
    have hrev0 : ∀ u, oS2.IsOrientationReversingAt oS2 antipodalDiffeomorph2 u := fun u =>
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.isOrientationReversingAt_neg_sphere
        even_two u
    rcases hloc_s.isOrientationPreservingAt_or_isOrientationReversingAt (by simp) oE2 oS2 with
        hp | hr
    · exact ⟨oS2, hp, hrev0⟩
    · refine ⟨-oS2, (Manifold.Orientation.isOrientationPreservingAt_neg_right _ _ _ _).2 hr,
        fun u => ?_⟩
      rw [Manifold.Orientation.isOrientationReversingAt_neg_left,
        Manifold.Orientation.isOrientationPreservingAt_neg_right]
      exact hrev0 u
  obtain ⟨φ', he_op⟩ :
      ∃ φ' : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ sphere (0 : E3) 1,
        oE2.IsOrientationPreservingAt oS2'
          (SmoothEmbedding.ofIsSmoothEmbedding (φ' ∘ (ιB ∘ ballSquash))
            (isSmoothEmbedding_diffeomorph_comp
              (isSmoothEmbedding_comp_diffeomorph ballSquash hιB_emb) φ')) 0 := by
    have hloc_c : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e_cap 0 :=
      e_cap.isLocalDiffeomorph rfl (by simp) 0
    rcases hloc_c.isOrientationPreservingAt_or_isOrientationReversingAt (by simp) oE2 oS2' with
        hp | hr
    · exact ⟨φ, hp⟩
    · refine ⟨φ.trans antipodalDiffeomorph2, ?_⟩
      have hcomp := (hanti_rev (e_cap 0)).comp hr
      simpa only [e_cap, SmoothEmbedding.coe_ofIsSmoothEmbedding, Diffeomorph.coe_trans,
        Function.comp_assoc] using hcomp
  let e_cap' : SmoothEmbedding (𝓡 2) (𝓡 2) ∞ E2 (sphere (0 : E3) 1) :=
    SmoothEmbedding.ofIsSmoothEmbedding (φ' ∘ (ιB ∘ ballSquash))
      (isSmoothEmbedding_diffeomorph_comp
        (isSmoothEmbedding_comp_diffeomorph ballSquash hιB_emb) φ')
  let _ : ConnectedSpace (sphere (0 : E3) 1) :=
    isConnected_iff_connectedSpace.1
      (isConnected_sphere (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_cast)
        0 zero_le_one)
  obtain ⟨Φ, -, -, -, hΦ⟩ := e_cap'.exists_diffeotopy_eqOn_of_isOrientationPreservingAt
    southStereo oE2 oS2' he_op hs_op (isCompact_closedBall (0 : E2) 1)
  let ψS2 : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ sphere (0 : E3) 1 := φ'.trans Φ.final
  have hψS2_eq : ∀ x ∈ closedBall (0 : E2) 1, ψS2 (ιB (ballSquash x)) = southStereo x :=
    fun x hx => by
      simpa only [Function.comp_apply, e_cap', SmoothEmbedding.ofIsSmoothEmbedding_apply,
        ψS2, Diffeomorph.coe_trans] using hΦ hx
  let UΩ : Opens S := ⟨range ιΩ, hιΩ_open.isOpen_range⟩
  have hnorth_in_UΩ : ∀ x : closedBall (0 : E2) 1, ψS2.symm (northHemi x) ∈ UΩ := by
    intro x
    have hcoord_ge : 0 ≤ (northHemi x : E3) 2 := by
      have hx : northHemi x ∈ range northHemi := mem_range_self x
      rwa [range_northHemi] at hx
    obtain ⟨i, u, hu⟩ := (capGlue hδ e_col).ι_jointly_surjective (ψS2.symm (northHemi x))
    cases i
    · exact ⟨u, hu⟩
    · by_cases hlt2 : ‖u.1‖ < 2
      · exfalso
        let y : E2 := ballSquash.symm u
        have hy1 : ‖y‖ < 1 :=
          (norm_ballSquash_lt_two_iff y).1 (by rwa [ballSquash.apply_symm_apply u])
        have hy_cl : y ∈ closedBall (0 : E2) 1 := mem_closedBall_zero_iff.2 hy1.le
        have hEq : northHemi x = southStereo y := by
          have := congrArg ψS2 hu
          rw [ψS2.apply_symm_apply] at this
          rw [← this, ← ballSquash.apply_symm_apply u, hψS2_eq y hy_cl]
        have hlt0 : (northHemi x : E3) 2 < 0 := by
          rw [hEq]
          have : southStereo y ∈ southStereo '' ball (0 : E2) 1 :=
            ⟨y, mem_ball_zero_iff.2 hy1, rfl⟩
          rwa [image_ball_southStereo] at this
        linarith
      · push Not at hlt2
        let wA : openAnnulusInBall := ⟨u, show 1 < ‖u.1‖ by linarith⟩
        refine ⟨((capTau hδ e_col).symm wA).1, ?_⟩
        dsimp only [ιΩ, ιB]
        rw [capGlue_glue_rel hδ e_col ((capTau hδ e_col).symm wA),
          congrArg Subtype.val ((capTau hδ e_col).apply_symm_apply wA)]
        exact hu
  let ιΩ_cod : Ω → UΩ := fun u => ⟨ιΩ u, mem_range_self u⟩
  have hιΩ_cod_loc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ ιΩ_cod := fun u => by
    have hloc : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (Subtype.val ∘ ιΩ_cod) u :=
      hcompat.isLocalDiffeomorph_ι false u
    exact hloc.of_comp_left (isLocalDiffeomorph_subtype_val (ιΩ_cod u))
      (hιΩ_open.continuous.subtype_mk _).continuousAt
  have hιΩ_cod_bij : Bijective ιΩ_cod :=
    ⟨fun _ _ h => hιΩ_open.injective (congrArg Subtype.val h), fun ⟨_, u, rfl⟩ => ⟨u, rfl⟩⟩
  let eUΩ : Ω ≃ₘ⟮𝓡 2, 𝓡 2⟯ UΩ := hιΩ_cod_loc.diffeomorphOfBijective hιΩ_cod_bij
  have heUΩ_val : ∀ u : Ω, (eUΩ u).1 = ιΩ u := fun u =>
    congrArg Subtype.val (congrFun (hιΩ_cod_loc.coe_diffeomorphOfBijective hιΩ_cod_bij) u)
  let hdisc_S : closedBall (0 : E2) 1 → S := ψS2.symm ∘ northHemi
  have hhdisc_S_emb : Manifold.IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ hdisc_S :=
    isSmoothEmbedding_diffeomorph_comp isSmoothEmbedding_northHemi ψS2.symm
  let hdisc_UΩ : closedBall (0 : E2) 1 → UΩ := fun x => ⟨hdisc_S x, hnorth_in_UΩ x⟩
  have hhdisc_UΩ_emb : Manifold.IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ hdisc_UΩ :=
    hhdisc_S_emb.codRestrict UΩ hnorth_in_UΩ
  let hdisc_Ω : closedBall (0 : E2) 1 → Ω := eUΩ.symm ∘ hdisc_UΩ
  have hhdisc_Ω_emb : Manifold.IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ hdisc_Ω :=
    isSmoothEmbedding_diffeomorph_comp hhdisc_UΩ_emb eUΩ.symm
  let eD : closedBall (0 : E2) 1 → InteriorManifold M := Subtype.val ∘ hdisc_Ω
  have heD_emb : Manifold.IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ eD :=
    isSmoothEmbedding_isLocalDiffeomorphAt_comp
      (fun x => isLocalDiffeomorph_subtype_val (hdisc_Ω x)) (subset_univ _)
      (IsEmbedding.subtypeVal.comp
        (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : ↥(univ : Set Ω) → Ω)))
      hhdisc_Ω_emb
  have heD_ιΩ : ∀ x : closedBall (0 : E2) 1, ιΩ (hdisc_Ω x) = ψS2.symm (northHemi x) := fun x => by
    rw [← heUΩ_val (hdisc_Ω x)]
    change (eUΩ (eUΩ.symm (hdisc_UΩ x))).1 = ψS2.symm (northHemi x)
    rw [eUΩ.apply_symm_apply]; rfl
  refine ⟨eD, heD_emb, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hxB, rfl⟩
    have hnx : northHemi x ∈ {u : sphere (0 : E3) 1 | (u : E3) 2 = 0} := by
      rw [← image_boundary_northHemi]; exact ⟨x, hxB, rfl⟩
    rw [← image_sphere_southStereo] at hnx
    obtain ⟨v, hvS, hvEq⟩ := hnx
    have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hvS
    have hv_cl : v ∈ closedBall (0 : E2) 1 := mem_closedBall_zero_iff.2 hv1.le
    have hball2 : ‖(ballSquash v).1‖ = 2 := (norm_ballSquash_eq_two_iff v).2 hv1
    let wA : openAnnulusInBall := ⟨ballSquash v, show 1 < ‖(ballSquash v).1‖ by linarith⟩
    have hEqS : ιΩ (hdisc_Ω x) = ιB wA.1 := by
      rw [heD_ιΩ x, ← hvEq, ← hψS2_eq v hv_cl, ψS2.symm_apply_apply]
    have hΩeq : hdisc_Ω x = ((capTau hδ e_col).symm wA).1 := by
      apply hιΩ_open.injective
      rw [hEqS]
      dsimp only [ιΩ, ιB]
      rw [capGlue_glue_rel hδ e_col ((capTau hδ e_col).symm wA)]
      exact congrArg (fun q : openAnnulusInBall => (capGlue hδ e_col).toGlueData.ι true q.1)
        ((capTau hδ e_col).apply_symm_apply wA).symm
    set p := (annulusDiffeomorph hδ).symm wA
    have hp_t0 : p.1.1 = 0 := by
      change δ * (‖wA.1.1‖ - 2) = 0; rw [show ‖wA.1.1‖ = 2 from hball2]; ring
    have hy_val : eD x = Ψ (0, p.2) := by
      change (hdisc_Ω x).1 = Ψ (0, p.2)
      rw [hΩeq, ← show e_col p = (capTau hδ e_col).symm wA from rfl, he_col_apply p, hp_t0]
    rw [hy_val, hΨ_zero p.2]
    exact ⟨(σ.symm p.2).1, (σ.symm p.2).2, rfl⟩
  · rintro ⟨m, hmB, rfl⟩
    let ζ : Circle := σ ⟨m, hmB⟩
    let p : (⟨Ioo (-δ) δ, isOpen_Ioo⟩ : Opens ℝ) × Circle := (⟨0, ⟨by linarith, hδ⟩⟩, ζ)
    let wA : openAnnulusInBall := annulusDiffeomorph hδ p
    have hwA_norm : ‖wA.1.1‖ = 2 := by rw [norm_annulusDiffeomorph hδ p]; simp [p]
    let v : E2 := ballSquash.symm wA.1
    have hv1 : ‖v‖ = 1 :=
      (norm_ballSquash_eq_two_iff v).1 (by rwa [ballSquash.apply_symm_apply wA.1])
    have hv_cl : v ∈ closedBall (0 : E2) 1 := mem_closedBall_zero_iff.2 hv1.le
    have hsv_eq0 : southStereo v ∈ {u : sphere (0 : E3) 1 | (u : E3) 2 = 0} := by
      rw [← image_sphere_southStereo]; exact ⟨v, mem_sphere_zero_iff_norm.2 hv1, rfl⟩
    rw [← image_boundary_northHemi] at hsv_eq0
    obtain ⟨x, hxB, hxEq⟩ := hsv_eq0
    refine ⟨x, hxB, ?_⟩
    have hEqS : ιΩ (hdisc_Ω x) = ιΩ (e_col p).1 := by
      rw [heD_ιΩ x, hxEq, ← hψS2_eq v hv_cl, ψS2.symm_apply_apply,
        ballSquash.apply_symm_apply wA.1]
      dsimp only [ιΩ, ιB]
      rw [capGlue_glue_rel hδ e_col (e_col p)]
      have hτp : capTau hδ e_col (e_col p) = wA := by
        simp only [capTau, Diffeomorph.coe_trans, Function.comp_apply, e_col.symm_apply_apply, wA]
      rw [hτp]
    have hΩeq : hdisc_Ω x = (e_col p).1 := hιΩ_open.injective hEqS
    change (hdisc_Ω x).1 = fInt m
    rw [hΩeq, he_col_apply p]
    change Ψ (0, ζ) = fInt m
    rw [hΨ_zero ζ]; simp [ζ]

/-! ### Section 4: Main theorem -/

/-- Given a compact, connected, orientable smooth 2-manifold `M` with boundary diffeomorphic to
`Circle` and `surfaceGenus M = 0`, together with smooth recognition of closed orientable surfaces
with `dim_ℚ H₁ ≤ 1` as `S²`, there exists a smooth inward isotopy `F` of `M` into its interior and
a smooth closed 2-disc embedding `eD : closedBall (0 : E2) 1 → InteriorManifold M` whose boundary
maps onto `F 1 '' ∂M`. -/
public theorem exists_inwardDisc_of_surfaceGenus_eq_zero
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M]
    (hO : Orientable (𝓡∂ 2) M)
    (hσ : Nonempty (↥((𝓡∂ 2).boundary M) ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle))
    (hg : surfaceGenus M = 0)
    (hRec : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
      [IsManifold (𝓡 2) ∞ S] [T2Space S] [SecondCountableTopology S]
      [CompactSpace S] [ConnectedSpace S],
      Orientable (𝓡 2) S →
      finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of S)) ≤ 1 →
      Nonempty (S ≃ₘ⟮𝓡 2, 𝓡 2⟯ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ (F : ℝ → M → M)
      (eD : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → InteriorManifold M),
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × M => F p.1 p.2) ∧
      (∀ x, F 0 x = x) ∧
      (∀ t, Injective (F t)) ∧
      (∀ t x, (mfderiv (𝓡∂ 2) (𝓡∂ 2) (F t) x).IsInvertible) ∧
      Manifold.IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ eD ∧
      InteriorManifold.coeM ''
          (eD '' (𝓡∂ 2).boundary (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
        F 1 '' (𝓡∂ 2).boundary M := by
  obtain ⟨σ⟩ := hσ
  obtain ⟨F, fInt, hF_cd, hF0, hF_inj, hF_inv, hF1_coe, hfInt_cd, hfInt_emb, hfInt_inv⟩ :=
    exists_globalInwardPush (M := M)
  obtain ⟨δ, hδ, Ψ, Ω, hΨ_loc, hΨ_inj, hΨ_zero, hΨ_neg, hΨ_pos, hΩ_eq, hΩ_conn, ⟨hMΩ⟩⟩ :=
    PaperLib.exists_collarFlowOut_circle hfInt_cd hfInt_emb hfInt_inv σ
  let Iδ : Opens ℝ := ⟨Ioo (-δ) δ, isOpen_Ioo⟩
  let hΨ_col_open : IsOpen (Ψ '' (Ioo (-δ) δ ×ˢ (univ : Set Circle))) :=
    hΨ_loc.isOpenMap _ (isOpen_Ioo.prod isOpen_univ)
  let V_Ω : Opens Ω :=
    ⟨{u : Ω | u.1 ∈ Ψ '' (Ioo (-δ) δ ×ˢ (univ : Set Circle))},
      hΨ_col_open.preimage continuous_subtype_val⟩
  let g_col : Iδ × Circle → V_Ω := fun p =>
    ⟨⟨Ψ (p.1.1, p.2), by
        change Ψ (p.1.1, p.2) ∈ (Ω : Set (InteriorManifold M))
        rw [hΩ_eq]
        exact Or.inr ⟨(p.1.1, p.2), ⟨p.1.2, mem_univ _⟩, rfl⟩⟩,
      ⟨(p.1.1, p.2), ⟨p.1.2, mem_univ _⟩, rfl⟩⟩
  have hg_col_loc : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 1)) (𝓡 2) ∞ g_col := by
    intro p
    have h1 : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ).prod (𝓡 1)) ∞
        (fun q : Iδ × Circle => (q.1.1, q.2)) p :=
      isLocalDiffeomorph_subtype_val.prodMap (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p
    have hcomp : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 1)) (𝓡 2) ∞
        (Subtype.val ∘ (Subtype.val ∘ g_col)) p :=
      h1.comp (hg := hΨ_loc (p.1.1, p.2))
    have hcont_g : Continuous g_col :=
      (hΨ_loc.contMDiff.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
        |>.subtype_mk _
    have hmid :
        IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 1)) (𝓡 2) ∞ (Subtype.val ∘ g_col) p :=
      hcomp.of_comp_left (isLocalDiffeomorph_subtype_val (g_col p).1)
        (continuous_subtype_val.comp hcont_g).continuousAt
    exact hmid.of_comp_left (isLocalDiffeomorph_subtype_val (g_col p)) hcont_g.continuousAt
  have hg_col_bij : Bijective g_col := by
    constructor
    · intro p₁ p₂ hEq
      have hval : Ψ (p₁.1.1, p₁.2) = Ψ (p₂.1.1, p₂.2) := congrArg (fun u => u.1.1) hEq
      have hp1 : (p₁.1.1, p₁.2) ∈ Ioo (-2 * δ) (2 * δ) ×ˢ (univ : Set Circle) :=
        ⟨⟨by linarith [p₁.1.2.1], by linarith [p₁.1.2.2]⟩, mem_univ _⟩
      have hp2 : (p₂.1.1, p₂.2) ∈ Ioo (-2 * δ) (2 * δ) ×ˢ (univ : Set Circle) :=
        ⟨⟨by linarith [p₂.1.2.1], by linarith [p₂.1.2.2]⟩, mem_univ _⟩
      have hpair := hΨ_inj hp1 hp2 hval
      exact Prod.ext (Subtype.ext (congrArg (fun q : ℝ × Circle => q.1) hpair))
        (congrArg (fun q : ℝ × Circle => q.2) hpair)
    · rintro ⟨⟨y, hyΩ⟩, ⟨⟨t, z⟩, ⟨ht, -⟩, hty⟩⟩
      exact ⟨(⟨t, ht⟩, z), Subtype.ext (Subtype.ext hty)⟩
  let e_col : (Iδ × Circle) ≃ₘ⟮𝓘(ℝ).prod (𝓡 1), 𝓡 2⟯ V_Ω :=
    hg_col_loc.diffeomorphOfBijective hg_col_bij
  have he_col_apply : ∀ p : Iδ × Circle, (e_col p).1.1 = Ψ (p.1.1, p.2) := fun p =>
    congrArg (fun u => u.1.1) (congrFun (hg_col_loc.coe_diffeomorphOfBijective hg_col_bij) p)
  let S : Type := (capGlue hδ e_col).toGlueData.glued
  have hcompat : (capGlue hδ e_col).IsCompatible (𝓡 2) ∞ :=
    isCompatible_twoPieceGlueData (capTau hδ e_col)
  let _ : ChartedSpace E2 S := (capGlue hδ e_col).chartedSpace E2
  let _ : IsManifold (𝓡 2) ∞ S := hcompat.isManifold
  let _ : SecondCountableTopology S := (capGlue hδ e_col).secondCountableTopology
  let _ : ConnectedSpace openBall3 :=
    isConnected_iff_connectedSpace.1
      ⟨⟨0, mem_ball_self (by norm_num)⟩, (convex_ball (0 : E2) 3).isPreconnected⟩
  let _ : ConnectedSpace Ω := hΩ_conn
  have hVΩ_ne : Nonempty V_Ω := ⟨e_col (⟨0, ⟨by linarith, hδ⟩⟩, 1)⟩
  have hAnn_ne : Nonempty openAnnulusInBall := ⟨capTau hδ e_col hVΩ_ne.some⟩
  let _ : ConnectedSpace S := (capGlue hδ e_col).connectedSpace_iff_reflTransGen.2 fun i j => by
    cases i <;> cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single hVΩ_ne
    · exact Relation.ReflTransGen.single hAnn_ne
    · exact Relation.ReflTransGen.refl
  let _ : T2Space S := capGlue_t2 hδ hΨ_loc hΨ_neg hΩ_eq rfl e_col he_col_apply
  let _ : CompactSpace S := capGlue_compact hfInt_cd hδ hΨ_pos hΩ_eq e_col he_col_apply
  have hS_orient : Orientable (𝓡 2) S := capGlue_orientable hO hδ e_col
  have hb1 : finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of S)) ≤ 1 := by
    let ιΩ : Ω → S := (capGlue hδ e_col).toGlueData.ι false
    let ιB : openBall3 → S := (capGlue hδ e_col).toGlueData.ι true
    have hιΩ_open : IsOpenEmbedding ιΩ := (capGlue hδ e_col).ι_isOpenEmbedding false
    have hιB_open : IsOpenEmbedding ιB := (capGlue hδ e_col).ι_isOpenEmbedding true
    let U : Set S := range ιΩ
    let V : Set S := range ιB
    have hUV : U ∪ V = univ := by
      ext s
      simp only [mem_union, mem_univ, iff_true, U, V, mem_range]
      obtain ⟨i, u, rfl⟩ := (capGlue hδ e_col).ι_jointly_surjective s
      cases i
      · exact Or.inl ⟨u, rfl⟩
      · exact Or.inr ⟨u, rfl⟩
    let eΩU : Ω ≃ₜ U := hιΩ_open.isEmbedding.toHomeomorph
    let eMU : ContinuousMap.HomotopyEquiv M U := hMΩ.trans eΩU.toHomotopyEquiv
    let eBV : openBall3 ≃ₜ V := hιB_open.isEmbedding.toHomeomorph
    have hV_contr : ContractibleSpace V :=
      (ballSquash.toHomeomorph.trans eBV).symm.contractibleSpace
    have hUV_eq_range : U ∩ V = range (fun w : openAnnulusInBall => ιB w.1) := by
      rw [inter_comm]
      exact (capGlue hδ e_col).image_inter true false
    have hAnn_emb : IsEmbedding (fun w : openAnnulusInBall => ιB w.1) :=
      hιB_open.isEmbedding.comp IsEmbedding.subtypeVal
    let eAnnUV : openAnnulusInBall ≃ₜ ↥(U ∩ V) :=
      hAnn_emb.toHomeomorph.trans (Homeomorph.setCongr hUV_eq_range.symm)
    let eColUV : (Iδ × Circle) ≃ₜ ↥(U ∩ V) :=
      (annulusDiffeomorph hδ).toHomeomorph.trans eAnnUV
    let _ : PathConnectedSpace Iδ :=
      isPathConnected_iff_pathConnectedSpace.1
        ((convex_Ioo (-δ) δ).isPathConnected ⟨0, ⟨by linarith, hδ⟩⟩)
    let _ : PathConnectedSpace Circle := (𝓡 1).pathConnectedSpace Circle
    let _ : PathConnectedSpace ↥(U ∩ V) :=
      eColUV.surjective.pathConnectedSpace eColUV.continuous
    let eUV_circ : ContinuousMap.HomotopyEquiv ↥(U ∩ V) Circle :=
      eColUV.symm.toHomotopyEquiv.trans (prodIooCircleHomotopyEquiv hδ)
    have hle := finrank_H1_le_of_cap_cover hιΩ_open.isOpen_range hιB_open.isOpen_range
      hUV eMU hV_contr eUV_circ
    have hM1 : finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of M)) ≤ 1 := by
      rw [surfaceGenus_def] at hg
      omega
    exact hle.trans hM1
  obtain ⟨φ⟩ := hRec S hS_orient hb1
  obtain ⟨eD, heD_emb, heD_bdry⟩ :=
    uncapDisc_of_diffeomorph_sphere_two hδ hΨ_zero e_col he_col_apply φ
  have hcoe_bdry :
      InteriorManifold.coeM '' (eD '' (𝓡∂ 2).boundary (closedBall (0 : E2) 1)) =
        F 1 '' (𝓡∂ 2).boundary M := by
    rw [heD_bdry, ← image_comp]
    have hcomp : InteriorManifold.coeM ∘ fInt = F 1 := funext hF1_coe
    rw [hcomp]
  exact ⟨F, eD, hF_cd, hF0, hF_inj, hF_inv, heD_emb, hcoe_bdry⟩

end TauCeti
