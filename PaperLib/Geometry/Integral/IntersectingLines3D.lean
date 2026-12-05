module

public import PaperLib.Geometry.Integral.Crofton3D
public import PaperLib.Geometry.Sphere.EquatorialFrame

import PaperLib.Geometry.Sphere.Girard
import PaperLib.Geometry.Sphere.PairJacobian
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Three-Dimensional Intersecting-Lines Kinematic Identity

On `IntegralGeometry.E3` (`EuclideanSpace ℝ (Fin 3)`) and `IntegralGeometry.S2`
(`Metric.sphere (0 : E3) 1`), this module defines the rigid-motion-invariant planar unoriented
line kinematic integral `planeLineLIntegral2D` / `planeLineIntegral2D` on 2D affine planes
`E ⊂ E3`, proves consistency with `croftonPerimeter2D`, and establishes the Blaschke–Santaló
intersecting-lines kinematic identity, the squared slice-perimeter identity for convex bodies, and
the closed unit-ball evaluation equating both sides to `(32 / 3) * π ^ 3`.

## Main declarations

- `IntegralGeometry.planeLineLIntegral2D`, `IntegralGeometry.planeLineIntegral2D`,
  `IntegralGeometry.planeLineLIntegral2D_zero`, `IntegralGeometry.planeLineIntegral2D_zero`,
  `IntegralGeometry.planeLineLIntegral2D_eq_of_chart`,
  `IntegralGeometry.planeLineLIntegral2D_planeSubspace3D`
- `IntegralGeometry.planeLineIntegral2D_hit_eq_croftonPerimeter2D`,
  `IntegralGeometry.planeLineLIntegral2D_hit_eq_ofReal_croftonPerimeter2D`
- `IntegralGeometry.lintegral_intersecting_lines_eq_plane_lines`,
  `IntegralGeometry.integral_intersecting_lines_sq_eq_plane_lines`
- `IntegralGeometry.integral_sq_line_hit_eq_planeIntegral3D_sq_croftonPerimeter2D`,
  `IntegralGeometry.planeIntegral3D_sq_croftonPerimeter2D_unitBall`
-/

public section
noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal InnerProductSpace Matrix RealInnerProductSpace Topology

namespace IntegralGeometry

open Geometry.Sphere (equatorVec equatorVec_measurable coe_equatorVec orthBasisFrame)
open Real (two_pi_pos cos sin cos_add sin_add cos_add_pi_div_two sin_add_pi_div_two
  cos_sq_add_sin_sq continuous_sin)

/-! ### Section 1: Planar Unoriented Line Kinematic Integral in a 2D Affine Plane -/

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private abbrev S2m := (volume : Measure E3).toSphere

private abbrev A3 := AffineSubspace ℝ E3

private abbrev I2π : Set ℝ := Ioo 0 (2 * Real.pi)

private abbrev hitSet (K : ConvexBody E3) : Set A3 := {G | ((G : Set E3) ∩ K).Nonempty}

private abbrev mC {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (a : β) :
    Measurable (fun _ : α ↦ a) := measurable_const

private abbrev mF := @measurable_fst

private abbrev mS := @measurable_snd

private abbrev uV := polarUnitVec

private abbrev hP : ℝ := Real.pi / 2

private abbrev P3 := planeSubspace3D

private abbrev L3 := lineSubspace3D

private lemma finS2 : IsFiniteMeasure S2m :=
  ⟨by rw [InnerProductGeometry.toSphere_volume_univ_fin3]; exact ENNReal.ofReal_lt_top⟩

private lemma one_fourth_enn : (1 / 4 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) ^ 2 := by
  rw [one_div, show (1 / 2 : ℝ≥0∞) = 2⁻¹ from one_div _, ← ENNReal.inv_pow]; norm_num

private lemma oR_ind_hit (K : ConvexBody E3) :
    (fun G ↦ ENNReal.ofReal (indicator (hitSet K) (1 : A3 → ℝ) G)) = indicator (hitSet K) 1 := by
  funext G; by_cases hG : G ∈ hitSet K <;> simp [hG]

private def chartDir {W : Submodule ℝ E3} (e : R2 ≃ₗᵢ[ℝ] W) (θ : ℝ) : S2 :=
  ⟨(e (uV θ) : E3), mem_sphere_zero_iff_norm.mpr ((e.norm_map _).trans (norm_polarUnitVec θ))⟩

private def pLine (p₀ : E3) {W : Submodule ℝ E3} (e : R2 ≃ₗᵢ[ℝ] W) (θ p : ℝ) : A3 :=
  L3 (chartDir e θ) (p₀ + p • (e (uV (θ + hP)) : E3))

private def cP (E : A3) (h : finrank ℝ E.direction = 2) : R2 ≃ₗᵢ[ℝ] E.direction :=
  ((stdOrthonormalBasis ℝ E.direction).reindex (finCongr h)).repr.symm

private lemma uPol_orth (θ : ℝ) : ⟪uV (θ + hP), uV θ⟫_ℝ = 0 := by
  dsimp [uV, hP]; rw [← polarOrthVec_eq_polarUnitVec]; exact inner_polarOrthVec_polarUnitVec θ

private lemma uPol_expand (α : ℝ) (q : R2) :
    q = ⟪uV α, q⟫_ℝ • uV α + ⟪uV (α + hP), q⟫_ℝ • uV (α + hP) := by
  have hid (β : ℝ) : ⟪uV β, q⟫_ℝ = q 0 * cos β + q 1 * sin β := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, uV,
      polarUnitVec_apply_zero, polarUnitVec_apply_one, mul_comm]
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, uV, hP, polarUnitVec_apply_zero, polarUnitVec_apply_one, hid α,
    hid (α + Real.pi / 2), cos_add_pi_div_two, sin_add_pi_div_two] <;>
    linear_combination -q _ * cos_sq_add_sin_sq α

private lemma lintegral_Ioo_2pi_add {h : ℝ → ℝ≥0∞} (hh : ∀ t, h (t + 2 * Real.pi) = h t) (c : ℝ) :
    ∫⁻ t in I2π, h (c + t) ∂volume = ∫⁻ t in I2π, h t ∂volume := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, setLIntegral_congr Ioo_ae_eq_Ioc]
  have hs := (measurePreserving_add_right volume c).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight c) h (Ioc c (c + 2 * Real.pi))
  rw [show (· + c) ⁻¹' Ioc c (c + 2 * Real.pi) = Ioc 0 (2 * Real.pi) by ext; simp [add_comm c]]
    at hs; simp_rw [add_comm c]
  have hf := (isAddFundamentalDomain_Ioc two_pi_pos c).setLIntegral_eq
    (isAddFundamentalDomain_Ioc two_pi_pos 0) h (Function.Periodic.map_vadd_zmultiples hh)
  rw [zero_add] at hf; exact hs.trans hf

private lemma lintegral_Ioo_2pi_neg {h : ℝ → ℝ≥0∞} (hh : ∀ t, h (t + 2 * Real.pi) = h t) :
    ∫⁻ t in I2π, h (-t) ∂volume = ∫⁻ t in I2π, h t ∂volume := by
  have hi (t : ℝ) : I2π.indicator (fun s ↦ h (2 * Real.pi - s)) t =
      I2π.indicator h (2 * Real.pi + -t) := by
    by_cases ht : t ∈ I2π
    · rw [indicator_of_mem ht, indicator_of_mem (s := I2π) ⟨by linarith [ht.2],
        by linarith [ht.1]⟩, sub_eq_add_neg]
    · rw [indicator_of_notMem ht, indicator_of_notMem fun h' ↦ ht ⟨by linarith [h'.2],
        by linarith [h'.1]⟩]
  rw [setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ show h (-t) = h (2 * Real.pi - t) from
      by rw [← hh (-t), add_comm (-t), ← sub_eq_add_neg], ← lintegral_indicator measurableSet_Ioo,
    lintegral_congr hi, lintegral_neg_eq_self (fun s ↦ I2π.indicator h (2 * Real.pi + s)),
    lintegral_add_left_eq_self _ (2 * Real.pi), lintegral_indicator measurableSet_Ioo]

private lemma exists_angle_of_iso2 (L : R2 ≃ₗᵢ[ℝ] R2) : ∃ (φ s : ℝ), s ^ 2 = 1 ∧
    (∀ θ, L (uV θ) = uV (φ + s * θ)) ∧ (∀ θ, L (uV (θ + hP)) = s • uV (φ + s * θ + hP)) := by
  let a₀ := L (uV 0) 0; let c₀ := L (uV 0) 1; let a₁ := L (uV hP) 0; let c₁ := L (uV hP) 1
  have hsq (θ : ℝ) : (L (uV θ) 0) ^ 2 + (L (uV θ) 1) ^ 2 = 1 := by
    have hn : ‖L (uV θ)‖ ^ 2 = 1 := by rw [L.norm_map, norm_polarUnitVec, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
    simpa [Real.norm_eq_abs, sq_abs] using hn
  have hdot : a₀ * a₁ + c₀ * c₁ = 0 := by
    have hi : ⟪L (uV 0), L (uV hP)⟫_ℝ = 0 := by
      rw [L.inner_map_map, real_inner_comm]; simpa using uPol_orth 0
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at hi
    simpa [a₀, c₀, a₁, c₁, mul_comm] using hi
  let z : ℂ := ⟨a₀, c₀⟩; let φ := Complex.arg z; let s := a₀ * c₁ - c₀ * a₁
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq, show z.re ^ 2 + z.im ^ 2 = 1 from
      hsq 0, Real.sqrt_one]
  have hcosφ : cos φ = a₀ := by
    rw [Complex.cos_arg (norm_ne_zero_iff.mp (hz ▸ one_ne_zero)), hz, div_one]
  have hsinφ : sin φ = c₀ := by rw [Complex.sin_arg z, hz, div_one]
  have hs_sq : s ^ 2 = 1 := by dsimp [s]; nlinarith [hsq 0, hsq hP, hdot]
  have hac : a₁ = -s * c₀ ∧ c₁ = s * a₀ := by
    dsimp [s]; constructor <;>
      nlinarith [sq_nonneg (a₁ + s * c₀), sq_nonneg (c₁ - s * a₀), hsq 0, hsq hP, hs_sq]
  have hL_pol (θ : ℝ) : L (uV θ) = uV (φ + s * θ) := by
    rw [show uV θ = cos θ • uV 0 + sin θ • uV hP by ext i; fin_cases i <;>
      simp [uV, hP, polarUnitVec_apply_zero, polarUnitVec_apply_one], map_add, map_smul, map_smul]
    ext i; rcases eq_or_eq_neg_of_sq_eq_sq s 1 (by linarith) with hs1 | hs1 <;> fin_cases i <;>
      simp [uV, hP, polarUnitVec_apply_zero, polarUnitVec_apply_one, hac.1, hac.2, ← hcosφ,
        ← hsinφ, hs1, cos_add, sin_add, a₀, c₀, a₁, c₁] <;> ring
  refine ⟨φ, s, hs_sq, hL_pol, fun θ ↦ ?_⟩; rw [hL_pol (θ + hP)]; ext i
  rcases eq_or_eq_neg_of_sq_eq_sq s 1 (by linarith) with hs1 | hs1 <;> fin_cases i <;>
    simp [uV, hP, polarUnitVec_apply_zero, polarUnitVec_apply_one, hs1, cos_add, sin_add] <;> ring

private lemma lintegral_pLine_eq_of_chart {E : A3} {p₀ p₁ : E3} (hp₀ : p₀ ∈ E) (hp₁ : p₁ ∈ E)
    (e₀ e₁ : R2 ≃ₗᵢ[ℝ] E.direction) (f : A3 → ℝ≥0∞) :
    ∫⁻ θ in I2π, ∫⁻ p : ℝ, f (pLine p₀ e₀ θ p) ∂volume ∂volume =
      ∫⁻ θ in I2π, ∫⁻ p : ℝ, f (pLine p₁ e₁ θ p) ∂volume ∂volume := by
  obtain ⟨φ, s, hs_sq, hL_pol, hL_nrm⟩ := exists_angle_of_iso2 (e₀.trans e₁.symm)
  let d : E.direction := ⟨p₀ - p₁, (AffineSubspace.vsub_right_mem_direction_iff_mem hp₁ p₀).mpr hp₀⟩
  have hinner_eq (θ : ℝ) : ∫⁻ p : ℝ, f (pLine p₀ e₀ θ p) ∂volume =
      ∫⁻ p : ℝ, f (pLine p₁ e₁ (φ + s * θ) p) ∂volume := by
    let α := φ + s * θ; let dir₁ := chartDir e₁ α; let nrm₁ : E3 := (e₁ (uV (α + hP)) : E3)
    have hdir_eq : chartDir e₀ θ = dir₁ :=
      Subtype.ext (congrArg ((↑) : E.direction → E3) (by simpa [α] using congrArg e₁ (hL_pol θ)))
    have hnrm_eq : (e₀ (uV (θ + hP)) : E3) = s • nrm₁ := (congrArg ((↑) : E.direction → E3)
      (by simpa [α, map_smul] using congrArg e₁ (hL_nrm θ))).trans (Submodule.coe_smul _ _)
    let q := e₁.symm d; let c₀ := ⟪(d : E3), (dir₁ : E3)⟫_ℝ; let c₁ := ⟪(d : E3), nrm₁⟫_ℝ
    have hc_gen (β : ℝ) : ⟪(d : E3), (e₁ (uV β) : E3)⟫_ℝ = ⟪uV β, q⟫_ℝ := by
      rw [real_inner_comm, ← e₁.inner_map_map, e₁.apply_symm_apply]; rfl
    have hd_decomp : (d : E3) = c₀ • (dir₁ : E3) + c₁ • nrm₁ := by
      have hq := uPol_expand α q; rw [← hc_gen α, ← hc_gen (α + hP)] at hq
      simpa [q, dir₁, nrm₁, chartDir, c₀, c₁] using congrArg (fun w : R2 ↦ (e₁ w : E3)) hq
    have hline_eq (p : ℝ) : pLine p₀ e₀ θ p = pLine p₁ e₁ (φ + s * θ) (c₁ + s * p) := by
      dsimp only [pLine]; rw [hdir_eq, hnrm_eq, show p₀ + p • (s • nrm₁) = (p₁ + (c₁ + s * p) •
          nrm₁) + c₀ • (dir₁ : E3) by rw [show p₀ = p₁ + (d : E3) by dsimp [d]; abel, hd_decomp,
        add_smul, smul_smul, mul_comm p s]; abel]
      exact lineSubspace3D_add_smul dir₁ _ c₀
    simp_rw [hline_eq]; rcases eq_or_eq_neg_of_sq_eq_sq s 1 (by linarith) with rfl | rfl
    · simpa using lintegral_add_left_eq_self (μ := volume) (fun p ↦ f (pLine p₁ e₁ (φ + θ) p)) c₁
    · simpa [neg_one_mul] using (lintegral_neg_eq_self (μ := volume) (fun p ↦ f (pLine p₁ e₁
        (φ + -θ) (c₁ + p)))).trans (lintegral_add_left_eq_self (μ := volume)
        (fun p ↦ f (pLine p₁ e₁ (φ + -θ) p)) c₁)
  simp_rw [hinner_eq]; let h : ℝ → ℝ≥0∞ := fun θ ↦ ∫⁻ p : ℝ, f (pLine p₁ e₁ θ p)
  have hh : ∀ θ, h (θ + 2 * Real.pi) = h θ := fun θ ↦ by
    dsimp [h]; have hu (α : ℝ) : uV (α + 2 * Real.pi) = uV α := by
      ext i; fin_cases i <;> simp [polarUnitVec_apply_zero, polarUnitVec_apply_one]
    simp_rw [show ∀ p, pLine p₁ e₁ (θ + 2 * Real.pi) p = pLine p₁ e₁ θ p from fun p ↦ by
      dsimp only [pLine]; rw [show chartDir e₁ (θ + 2 * Real.pi) = chartDir e₁ θ from Subtype.ext <|
        congrArg ((↑) : E.direction → E3) (congrArg e₁ (hu θ)), add_right_comm, hu]]
  rcases eq_or_eq_neg_of_sq_eq_sq s 1 (by linarith) with rfl | rfl
  · simp only [one_mul]; exact lintegral_Ioo_2pi_add hh φ
  · simp only [neg_one_mul]; exact (lintegral_Ioo_2pi_neg (fun t ↦ by
      rw [← add_assoc]; exact hh (φ + t))).trans (lintegral_Ioo_2pi_add hh φ)

/-- Extended-real unoriented planar line kinematic integral `∫_{G ⊂ E} f(G) dG_E` on a
`2`-dimensional affine subspace `E : AffineSubspace ℝ E3` (returning `0` when `E` is empty or
`finrank ℝ E.direction ≠ 2`), normalized by `1 / 2` over `(θ, p) ∈ (0, 2π) × ℝ`. -/
def planeLineLIntegral2D (E : AffineSubspace ℝ E3) (f : AffineSubspace ℝ E3 → ℝ≥0∞) : ℝ≥0∞ := by
  classical exact if h : Nonempty E ∧ Module.finrank ℝ E.direction = 2 then (1 / 2 : ℝ≥0∞) *
    (∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ p : ℝ,
      f (pLine ((Classical.choice h.1 : E) : E3) (cP E h.2) θ p) ∂volume ∂volume) else 0

/-- Definitional unfolding of `IntegralGeometry.planeLineLIntegral2D`. -/
theorem planeLineLIntegral2D_def (E : AffineSubspace ℝ E3) (f : AffineSubspace ℝ E3 → ℝ≥0∞) :
    planeLineLIntegral2D E f = by
      classical exact if h : Nonempty E ∧ Module.finrank ℝ E.direction = 2 then
        let p₀ : E3 := ((Classical.choice h.1 : E) : E3)
        let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] E.direction :=
          ((stdOrthonormalBasis ℝ E.direction).reindex (finCongr h.2)).repr.symm
        (1 / 2 : ℝ≥0∞) * (∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ p : ℝ, f (lineSubspace3D
          (⟨(e (polarUnitVec θ) : E3), mem_sphere_zero_iff_norm.mpr (by
            change ‖(e (polarUnitVec θ) : E.direction)‖ = 1; rw [e.norm_map, norm_polarUnitVec])⟩)
          (p₀ + p • (e (polarUnitVec (θ + Real.pi / 2)) : E3))) ∂volume ∂volume) else 0 := by
  unfold planeLineLIntegral2D; rfl

/-- Real-valued unoriented planar line kinematic integral `∫_{G ⊂ E} f(G) dG_E` on a
`2`-dimensional affine subspace `E : AffineSubspace ℝ E3`. -/
def planeLineIntegral2D (E : AffineSubspace ℝ E3) (f : AffineSubspace ℝ E3 → ℝ) : ℝ := by
  classical exact if h : Nonempty E ∧ Module.finrank ℝ E.direction = 2 then (1 / 2 : ℝ) *
    (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫ p : ℝ,
      f (pLine ((Classical.choice h.1 : E) : E3) (cP E h.2) θ p) ∂volume ∂volume) else 0

/-- Definitional unfolding of `IntegralGeometry.planeLineIntegral2D`. -/
theorem planeLineIntegral2D_def (E : AffineSubspace ℝ E3) (f : AffineSubspace ℝ E3 → ℝ) :
    planeLineIntegral2D E f = by
      classical exact if h : Nonempty E ∧ Module.finrank ℝ E.direction = 2 then
        let p₀ : E3 := ((Classical.choice h.1 : E) : E3)
        let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] E.direction :=
          ((stdOrthonormalBasis ℝ E.direction).reindex (finCongr h.2)).repr.symm
        (1 / 2 : ℝ) * (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫ p : ℝ, f (lineSubspace3D
          (⟨(e (polarUnitVec θ) : E3), mem_sphere_zero_iff_norm.mpr (by
            change ‖(e (polarUnitVec θ) : E.direction)‖ = 1; rw [e.norm_map, norm_polarUnitVec])⟩)
          (p₀ + p • (e (polarUnitVec (θ + Real.pi / 2)) : E3))) ∂volume ∂volume) else 0 := by
  unfold planeLineIntegral2D; rfl

private abbrev p2L := planeLineLIntegral2D

private abbrev p2I := planeLineIntegral2D

@[simp] theorem planeLineLIntegral2D_zero (E : AffineSubspace ℝ E3) :
    planeLineLIntegral2D E (0 : AffineSubspace ℝ E3 → ℝ≥0∞) = 0 := by
  classical rw [planeLineLIntegral2D_def]; split_ifs <;> simp

@[simp] theorem planeLineIntegral2D_zero (E : AffineSubspace ℝ E3) :
    planeLineIntegral2D E (0 : AffineSubspace ℝ E3 → ℝ) = 0 := by
  classical rw [planeLineIntegral2D_def]; split_ifs <;> simp

/-- Chart-independence of `planeLineLIntegral2D`: evaluating on any basepoint `p₀ ∈ E` and
orthonormal chart `e : ℝ² ≃ₗᵢ E.direction` yields the exact same integral. -/
theorem planeLineLIntegral2D_eq_of_chart {E : AffineSubspace ℝ E3} {p₀ : E3} (hp₀ : p₀ ∈ E)
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] E.direction) (f : AffineSubspace ℝ E3 → ℝ≥0∞) :
    planeLineLIntegral2D E f = (1 / 2 : ℝ≥0∞) * ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ p : ℝ,
      f (lineSubspace3D ⟨(e (polarUnitVec θ) : E3), mem_sphere_zero_iff_norm.mpr (by
          change ‖(e (polarUnitVec θ) : E.direction)‖ = 1; rw [e.norm_map, norm_polarUnitVec])⟩
        (p₀ + p • (e (polarUnitVec (θ + Real.pi / 2)) : E3))) ∂volume ∂volume := by
  classical have h : Nonempty E ∧ finrank ℝ E.direction = 2 :=
    ⟨⟨⟨p₀, hp₀⟩⟩, by rw [← e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]⟩
  rw [planeLineLIntegral2D_def, dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg ((1 / 2 : ℝ≥0∞) * ·)
    (lintegral_pLine_eq_of_chart (Classical.choice h.1).2 hp₀ (cP E h.2) e f)

private lemma coe_orthBasisFrame_uV (v : S2) (α : ℝ) :
    (((orthBasisFrame v).repr.symm (uV α) : (ℝ ∙ (v : E3))ᗮ) : E3) = (equatorVec v α : E3) := by
  rw [show uV α = cos α • EuclideanSpace.single 0 1 + sin α • EuclideanSpace.single 1 1 by
    ext i; fin_cases i <;> simp [uV, polarUnitVec_apply_zero, polarUnitVec_apply_one]]
  simp [map_add, map_smul, coe_equatorVec]

/-- Evaluation of `planeLineLIntegral2D` on `planeSubspace3D v t` using the measurable equatorial
frame `Geometry.Sphere.equatorVec v`. -/
theorem planeLineLIntegral2D_planeSubspace3D (v : S2) (t : ℝ) (f : AffineSubspace ℝ E3 → ℝ≥0∞) :
    planeLineLIntegral2D (planeSubspace3D v t) f =
      (1 / 2 : ℝ≥0∞) * ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ p : ℝ,
        f (lineSubspace3D (Geometry.Sphere.equatorVec v θ)
          (t • (v : E3) + p • (Geometry.Sphere.equatorVec v (θ + Real.pi / 2) : E3)))
            ∂volume ∂volume := by
  let e : R2 ≃ₗᵢ[ℝ] (P3 v t).direction := (orthBasisFrame v).repr.symm.trans
    (LinearIsometryEquiv.ofEq _ _ (direction_planeSubspace3D v t).symm)
  rw [planeLineLIntegral2D_eq_of_chart (smul_mem_planeSubspace3D v t) e f]; congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ lintegral_congr fun p ↦ congrArg f ?_
  exact congrArg₂ L3 (Subtype.ext (coe_orthBasisFrame_uV v θ))
    (by dsimp [e]; rw [coe_orthBasisFrame_uV])

/-! ### Section 2: Consistency of `planeLineIntegral2D` with `croftonPerimeter2D` -/

private lemma chart_slice_compact_convex (p₀ : E3) {W : Submodule ℝ E3} (e : R2 ≃ₗᵢ[ℝ] W)
    (K : ConvexBody E3) : IsCompact {x : R2 | p₀ + (e x : E3) ∈ (K : Set E3)} ∧
      Convex ℝ {x : R2 | p₀ + (e x : E3) ∈ (K : Set E3)} := by
  refine ⟨((isometry_add_left p₀).comp (isometry_subtype_coe.comp e.isometry)).isClosedEmbedding
    |>.isCompact_preimage K.isCompact, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simpa [smul_add, add_add_add_comm, ← add_smul, hab] using K.convex hx hy ha hb hab

private lemma lineHit_iff_mem_lineProjCoord (p₀ : E3) {W : Submodule ℝ E3} (e : R2 ≃ₗᵢ[ℝ] W)
    (K : ConvexBody E3) (θ p : ℝ) : ((pLine p₀ e θ p : Set E3) ∩ K).Nonempty ↔ p ∈ lineProjCoord
      (θ + hP) '' (complexEuclideanEquiv.symm '' {x : R2 | p₀ + (e x : E3) ∈ (K : Set E3)}) := by
  simp only [Set.Nonempty, mem_inter_iff, SetLike.mem_coe, pLine, mem_lineSubspace3D_iff,
    mem_ofPred_eq, mem_image, lineProjCoord_eq_inner_polarUnitVec]; constructor
  · rintro ⟨_, ⟨y, rfl⟩, hxK⟩; refine ⟨_, ⟨p • uV (θ + hP) + y • uV θ, ?_, rfl⟩, ?_⟩
    · simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, ← add_assoc]; exact hxK
    · rw [LinearIsometryEquiv.apply_symm_apply, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, norm_polarUnitVec, uPol_orth]; ring
  · rintro ⟨_, ⟨q, hqC, rfl⟩, hqp⟩; rw [LinearIsometryEquiv.apply_symm_apply] at hqp
    have hq := uPol_expand θ q; rw [hqp] at hq
    refine ⟨p₀ + p • (e (uV (θ + hP)) : E3) + ⟪uV θ, q⟫_ℝ • (e (uV θ) : E3), ⟨_, rfl⟩, ?_⟩
    change p₀ + p • (e (uV (θ + hP)) : E3) + ⟪uV θ, q⟫_ℝ • (e (uV θ) : E3) ∈ (K : Set E3)
    rw [add_assoc, ← Submodule.coe_smul, ← Submodule.coe_smul, ← Submodule.coe_add, ← map_smul,
      ← map_smul, ← map_add, add_comm (p • _), ← hq]; exact hqC

private lemma hit_chart_bound (p₀ : E3) {W : Submodule ℝ E3} (e : R2 ≃ₗᵢ[ℝ] W)
    (K : ConvexBody E3) : ∃ R : ℝ, 0 < R ∧ ∀ θ p y : ℝ,
      p₀ + p • (e (uV (θ + hP)) : E3) + y • (e (uV θ) : E3) ∈ (K : Set E3) → |p| ≤ R := by
  obtain ⟨R₀, hR₀⟩ := K.isCompact.isBounded.subset_closedBall (0 : E3)
  refine ⟨max (R₀ + ‖p₀‖) 1, by positivity, fun θ p y hxK ↦ ?_⟩
  let d : E3 := p • (e (uV (θ + hP)) : E3) + y • (e (uV θ) : E3)
  have hnx : ‖p₀ + d‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hR₀ (by dsimp [d]; rwa [← add_assoc]))
  have horth : ⟪p • (e (uV (θ + hP)) : E3), y • (e (uV θ) : E3)⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right,
      show ⟪(e (uV (θ + hP)) : E3), (e (uV θ) : E3)⟫_ℝ = 0 from
        (e.inner_map_map _ _).trans (uPol_orth θ), mul_zero, mul_zero]
  have htri : ‖d‖ ≤ R₀ + ‖p₀‖ := by
    have := norm_sub_le (p₀ + d) p₀; simp only [add_sub_cancel_left] at this; linarith
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  have he (α : ℝ) : ‖(e (uV α) : E3)‖ = 1 := (e.norm_map _).trans (norm_polarUnitVec _)
  simp only [← sq, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs] at hp
  exact (sq_le_sq₀ (abs_nonneg p) (by positivity)).mp
    (by rw [sq_abs]; nlinarith [le_max_left (R₀ + ‖p₀‖) 1, norm_nonneg d, hp, sq_nonneg y])

/-- For every convex body `K : ConvexBody E3` and affine plane `planeSubspace3D v t`, the planar
unoriented line hitting integral equals `croftonPerimeter2D (planeSubspace3D v t) K`. -/
theorem planeLineIntegral2D_hit_eq_croftonPerimeter2D (v : S2) (t : ℝ) (K : ConvexBody E3) :
    planeLineIntegral2D (planeSubspace3D v t)
        (Set.indicator {G : AffineSubspace ℝ E3 | ((G : Set E3) ∩ K).Nonempty} 1) =
      croftonPerimeter2D (planeSubspace3D v t) (K : Set E3) := by
  classical have h : Nonempty (P3 v t) ∧ finrank ℝ (P3 v t).direction = 2 :=
    ⟨inferInstance, finrank_direction_planeSubspace3D v t⟩
  rw [planeLineIntegral2D, croftonPerimeter2D_def, dite_eq_left_of_eq_true (eq_true h),
    dite_eq_left_of_eq_true (eq_true h)]
  let p₀ : E3 := ((Classical.choice h.1 : P3 v t) : E3); let e := cP (P3 v t) h.2
  let C : Set R2 := {x | p₀ + (e x : E3) ∈ (K : Set E3)}
  obtain ⟨hC_comp, hC_conv⟩ := chart_slice_compact_convex p₀ e K
  have hinner_eq (θ : ℝ) : (∫ p : ℝ, (indicator (hitSet K) 1) (pLine p₀ e θ p)) =
      ∫ s : ℝ, (lineSliceEuler C (θ + hP) s : ℝ) := integral_congr_ae (ae_of_all _ fun p ↦ by
    dsimp only; rw [lineSliceEuler_of_isCompact_convex hC_comp hC_conv (θ + hP) p]
    have hiff := lineHit_iff_mem_lineProjCoord p₀ e K θ p
    by_cases hm : p ∈ lineProjCoord (θ + hP) '' (complexEuclideanEquiv.symm '' C)
    · rw [indicator_of_mem (hiff.mpr hm), indicator_of_mem hm]; rfl
    · rw [indicator_of_notMem (mt hiff.mp hm), indicator_of_notMem hm])
  change (1 / 2 : ℝ) * ∫ θ in I2π, ∫ p : ℝ, (indicator (hitSet K) 1) (pLine p₀ e θ p) =
    croftonPerimeter C
  simp_rw [hinner_eq]; let w : ℝ → ℝ := fun α ↦ ∫ s : ℝ, (lineSliceEuler C α s : ℝ)
  have hw_per : Function.Periodic w Real.pi := fun α ↦ by
    dsimp only [w]; rw [integral_lineSliceEuler_of_isCompact_convex hC_comp hC_conv,
      integral_lineSliceEuler_of_isCompact_convex hC_comp hC_conv, measureReal_def, measureReal_def]
    exact congrArg ENNReal.toReal (periodic_volume_image_lineProjCoord _ α)
  have hii (a : ℝ) : IntervalIntegrable w volume a (a + Real.pi) := hw_per.intervalIntegrable₀
    Real.pi_pos.ne' ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mpr
      ((integrableOn_integral_lineSliceEuler (isConvexRing_of_isCompact_convex hC_comp
        hC_conv)).congr_set_ae Ioo_ae_eq_Ioc.symm)) a _
  rw [croftonPerimeter_def, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
    two_pi_pos.le, intervalIntegral.integral_comp_add_right w hP, zero_add, show 2 * Real.pi + hP =
    (hP + Real.pi) + Real.pi by ring, ← intervalIntegral.integral_add_adjacent_intervals (hii hP)
    (hii (hP + Real.pi)), hw_per.intervalIntegral_add_eq hP 0, hw_per.intervalIntegral_add_eq
    (hP + Real.pi) 0, zero_add, intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_Ioc_eq_integral_Ioo]; ring

private lemma int_toReal_ne_top {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    {g : α → ℝ≥0∞} (hg_m : Measurable g) (hg_f : ∫⁻ x, g x ∂μ ≠ ⊤)
    (hf_eq : ∀ᵐ x ∂μ, f x = (g x).toReal) : ∫ x, f x ∂μ = (∫⁻ x, g x ∂μ).toReal := by
  rw [integral_congr_ae hf_eq, integral_toReal hg_m.aemeasurable (ae_lt_top hg_m hg_f)]

private lemma p2I_eq_toReal {v : S2} {t : ℝ} {ψ : A3 → ℝ} (hψ_nn : ∀ G, 0 ≤ ψ G)
    (hψ_meas : Measurable fun p : S2 × E3 ↦ ψ (L3 p.1 p.2))
    (ht_ne : p2L (P3 v t) (fun G ↦ ENNReal.ofReal (ψ G)) ≠ ⊤) :
    p2I (P3 v t) ψ = (p2L (P3 v t) (fun G ↦ ENNReal.ofReal (ψ G))).toReal := by
  classical have h : Nonempty (P3 v t) ∧ finrank ℝ (P3 v t).direction = 2 :=
    ⟨inferInstance, finrank_direction_planeSubspace3D v t⟩
  dsimp only [p2I, p2L]; rw [planeLineIntegral2D, planeLineLIntegral2D,
    dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h), ENNReal.toReal_mul,
    show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by norm_num]; congr 1
  let p₀ : E3 := ((Classical.choice h.1 : P3 v t) : E3); let e := cP (P3 v t) h.2
  have hg : Continuous fun α : ℝ ↦ (e (uV α) : E3) :=
    continuous_subtype_val.comp (e.continuous.comp continuous_polarUnitVec)
  have hm_θp : Measurable fun q : ℝ × ℝ ↦ ψ (pLine p₀ e q.1 q.2) := hψ_meas.comp
    (((hg.comp continuous_fst).subtype_mk _).measurable.prodMk
      ((mC p₀).add (mS.smul (hg.comp (continuous_fst.add continuous_const)).measurable)))
  refine int_toReal_ne_top hm_θp.ennreal_ofReal.lintegral_prod_right' (fun htop ↦ ht_ne <| by
    rw [p2L, planeLineLIntegral2D, dite_eq_left_of_eq_true (eq_true h), htop,
      ENNReal.mul_top (by norm_num)]) (ae_of_all _ fun θ ↦ integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ ↦ hψ_nn _) (hm_θp.comp ((mC θ).prodMk measurable_id)).aestronglyMeasurable)

private lemma measurable_line_hit_indicator (K : ConvexBody E3) :
    Measurable fun p : S2 × E3 ↦ indicator (hitSet K) (1 : A3 → ℝ) (L3 p.1 p.2) := by
  let C (n : ℕ) : Set ((S2 × E3) × Icc (-(n : ℝ)) n) :=
    {q | q.1.2 + (q.2 : ℝ) • (q.1.1 : E3) ∈ (K : Set E3)}
  let hit : Set (S2 × E3) := {p | ((L3 p.1 p.2 : Set E3) ∩ K).Nonempty}
  have hm : hit = ⋃ n : ℕ, Prod.fst '' C n := by
    ext ⟨u, P⟩; simp only [hit, C, mem_ofPred_eq, Set.Nonempty, mem_inter_iff, SetLike.mem_coe,
      mem_lineSubspace3D_iff, mem_iUnion, mem_image]
    exact ⟨fun ⟨_, ⟨s, rfl⟩, hx⟩ ↦ let ⟨n, hn⟩ := exists_nat_ge |s|; ⟨n, ((u, P), ⟨s,
      abs_le.mp hn⟩), hx, rfl⟩, fun ⟨_, ⟨⟨_, ⟨s, _⟩⟩, hx, rfl⟩⟩ ↦ ⟨_, ⟨s, rfl⟩, hx⟩⟩
  have hms : MeasurableSet hit := hm ▸ MeasurableSet.iUnion fun n ↦
    (isClosedMap_fst_of_compactSpace (C n) (K.isClosed.preimage (by fun_prop))).measurableSet
  rw [show (fun p : S2 × E3 ↦ indicator (hitSet K) (1 : A3 → ℝ) (L3 p.1 p.2)) = hit.indicator 1
    from funext fun p ↦ by by_cases hp : p ∈ hit <;>
      [exact (indicator_of_mem (s := hitSet K) hp 1).trans (indicator_of_mem hp 1).symm;
       exact (indicator_of_notMem (s := hitSet K) hp 1).trans (indicator_of_notMem hp 1).symm]]
  exact measurable_one.indicator hms

/-- Extended-real consistency of `planeLineLIntegral2D` on the hitting indicator with
`ENNReal.ofReal (croftonPerimeter2D (planeSubspace3D v t) K)`. -/
theorem planeLineLIntegral2D_hit_eq_ofReal_croftonPerimeter2D (v : S2) (t : ℝ) (K : ConvexBody E3) :
    planeLineLIntegral2D (planeSubspace3D v t)
        (Set.indicator {G : AffineSubspace ℝ E3 | ((G : Set E3) ∩ K).Nonempty} 1) =
      ENNReal.ofReal (croftonPerimeter2D (planeSubspace3D v t) (K : Set E3)) := by
  classical let ψ : A3 → ℝ := indicator (hitSet K) 1
  have h : Nonempty (P3 v t) ∧ finrank ℝ (P3 v t).direction = 2 :=
    ⟨inferInstance, finrank_direction_planeSubspace3D v t⟩
  let p₀ : E3 := ((Classical.choice h.1 : P3 v t) : E3); let e := cP (P3 v t) h.2
  obtain ⟨R, _, hmem_bound⟩ := hit_chart_bound p₀ e K
  have hfin : p2L (P3 v t) (fun G ↦ ENNReal.ofReal (ψ G)) ≠ ⊤ := by
    dsimp only [p2L]; rw [oR_ind_hit K, planeLineLIntegral2D, dite_eq_left_of_eq_true (eq_true h)]
    refine ENNReal.mul_ne_top (by norm_num) (ne_top_of_le_ne_top (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) <| (setLIntegral_mono_ae
      measurable_const.aemeasurable (ae_of_all _ fun θ _ ↦ lintegral_mono fun p ↦ ?_)).trans_eq
      (by rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc,
        show R - -R = 2 * R by ring, lintegral_const, Measure.restrict_apply_univ,
        Real.volume_Ioo, sub_zero, mul_comm]))
    by_cases hp : pLine p₀ e θ p ∈ hitSet K
    · obtain ⟨_, hL, hxK⟩ := hp; have hL' := hL
      rw [SetLike.mem_coe, pLine, mem_lineSubspace3D_iff] at hL; rcases hL with ⟨y, rfl⟩
      rw [indicator_of_mem (show pLine p₀ e θ p ∈ hitSet K from ⟨_, hL', hxK⟩),
        indicator_of_mem (abs_le.mp (hmem_bound θ p y hxK))]; rfl
    · rw [indicator_of_notMem hp]; exact bot_le
  change p2L (P3 v t) (indicator (hitSet K) 1) = _
  rw [← oR_ind_hit K, ← ENNReal.ofReal_toReal hfin, ← p2I_eq_toReal (ψ := ψ) (fun G ↦
    indicator_nonneg (fun _ _ ↦ zero_le_one) G) (measurable_line_hit_indicator K) hfin]
  exact congrArg ENNReal.ofReal (planeLineIntegral2D_hit_eq_croftonPerimeter2D v t K)

/-! ### Section 3: Blaschke–Santaló Intersecting-Lines Kinematic Identity -/

private abbrev eqLine (v : S2) (t θ p : ℝ) : A3 :=
  L3 (equatorVec v θ) (t • (v : E3) + p • (equatorVec v (θ + hP) : E3))

private lemma measurable_eqLine_pair : Measurable fun r : ((S2 × ℝ) × ℝ) × ℝ ↦
    (equatorVec r.1.1.1 r.1.2, r.1.1.2 • (r.1.1.1 : E3) +
      r.2 • (equatorVec r.1.1.1 (r.1.2 + hP) : E3)) :=
  (equatorVec_measurable.comp (mF.fst.fst.prodMk mF.snd)).prodMk ((mF.fst.snd.smul
    (continuous_subtype_val.measurable.comp mF.fst.fst)).add (mS.smul
    (continuous_subtype_val.measurable.comp (equatorVec_measurable.comp
      (mF.fst.fst.prodMk (mF.snd.add measurable_const))))))

private lemma ob_inner_eqV (v : S2) (z : Fin 2 → ℝ) (θ : ℝ) :
    ⟪((orthBasisFrame v).repr.symm (WithLp.toLp 2 z) : E3), (equatorVec v θ : E3)⟫_ℝ =
      cos θ * z 0 + sin θ * z 1 := by
  rw [← coe_orthBasisFrame_uV v θ]; change ⟪((orthBasisFrame v).repr.symm (WithLp.toLp 2 z) :
    (ℝ ∙ (v : E3))ᗮ), (orthBasisFrame v).repr.symm (uV θ)⟫_ℝ = _
  rw [(orthBasisFrame v).repr.symm.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two]
  simp [uV, polarUnitVec_apply_zero, polarUnitVec_apply_one, mul_comm]

private lemma finI2π : IsFiniteMeasure (volume.restrict I2π) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩

private lemma lintegral_plane_2d_jacobian (v : S2) {θ₁ θ₂ : ℝ} (hsin : sin (θ₂ - θ₁) ≠ 0)
    {g : ℝ → ℝ → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    ENNReal.ofReal |sin (θ₂ - θ₁)| * ∫⁻ x : (ℝ ∙ (v : E3))ᗮ,
        g ⟪(x : E3), (equatorVec v (θ₁ + hP) : E3)⟫_ℝ
          ⟪(x : E3), (equatorVec v (θ₂ + hP) : E3)⟫_ℝ ∂volume =
      ∫⁻ p₁ : ℝ, ∫⁻ p₂ : ℝ, g p₁ p₂ ∂volume ∂volume := by
  let e := (orthBasisFrame v).repr.symm
  let n₁ : E3 := (equatorVec v (θ₁ + hP) : E3); let n₂ : E3 := (equatorVec v (θ₂ + hP) : E3)
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-sin θ₁, cos θ₁], ![-sin θ₂, cos θ₂]]
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' M
  have hM : M.det = sin (θ₂ - θ₁) := by rw [Matrix.det_fin_two]; simp [M, Real.sin_sub]; ring
  have hLd : LinearMap.det L ≠ 0 := by rw [LinearMap.det_toLin', hM]; exact hsin
  have hLa (z : Fin 2 → ℝ) : L z = ![⟪(e (WithLp.toLp 2 z) : E3), n₁⟫_ℝ,
      ⟪(e (WithLp.toLp 2 z) : E3), n₂⟫_ℝ] := by
    have hr (θ : ℝ) : -sin θ * z 0 + cos θ * z 1 = ⟪(e (WithLp.toLp 2 z) : E3),
        (equatorVec v (θ + hP) : E3)⟫_ℝ := by rw [ob_inner_eqV,
      show θ + hP = θ + Real.pi / 2 from rfl, cos_add_pi_div_two, sin_add_pi_div_two]
    ext i; fin_cases i <;> [have := hr θ₁; have := hr θ₂] <;>
      simpa [e, n₁, n₂, L, M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  let G : (Fin 2 → ℝ) → ℝ≥0∞ := fun p ↦ g (p 0) (p 1)
  have hRHS : ∫⁻ p₁ : ℝ, ∫⁻ p₂ : ℝ, g p₁ p₂ ∂volume ∂volume = ∫⁻ p : Fin 2 → ℝ, G p ∂volume :=
    (lintegral_prod _ hg.aemeasurable).symm.trans ((volume_preserving_finTwoArrow
      ℝ).lintegral_comp_emb (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding _).symm
  have hmap := @lintegral_map (Fin 2 → ℝ) (Fin 2 → ℝ) _ _ volume G L (hg.comp
    (MeasurableEquiv.finTwoArrow (α := ℝ)).measurable) L.continuous_of_finiteDimensional.measurable
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (Fin 2 → ℝ))) hLd,
    lintegral_smul_measure, smul_eq_mul] at hmap
  have hxm : Measurable fun x : (ℝ ∙ (v : E3))ᗮ ↦ g ⟪(x : E3), n₁⟫_ℝ ⟪(x : E3), n₂⟫_ℝ :=
    hg.comp ((continuous_subtype_val.inner continuous_const).measurable.prodMk
      (continuous_subtype_val.inner continuous_const).measurable)
  rw [hRHS, show ∫⁻ p : Fin 2 → ℝ, G p ∂volume = ENNReal.ofReal |LinearMap.det L| *
      ∫⁻ z : Fin 2 → ℝ, G (L z) ∂volume from by rw [← hmap, ← mul_assoc, ← ENNReal.ofReal_mul
      (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hLd, abs_one, ENNReal.ofReal_one, one_mul],
    LinearMap.det_toLin', hM, ← (e.measurePreserving.comp
      (PiLp.volume_preserving_toLp (Fin 2))).lintegral_comp hxm]
  exact congrArg (ENNReal.ofReal |sin (θ₂ - θ₁)| * ·)
    (lintegral_congr fun z ↦ by dsimp [G]; rw [hLa z]; rfl)

private lemma intersecting_lines_step1_abstract (w : ℝ → ℝ → ℝ≥0∞) (hw_top : ∀ a b, w a b ≠ ⊤)
    (G : E3 → S2 → ℝ → ℝ → ℝ≥0∞)
    (hG : Measurable fun q : (E3 × S2) × (ℝ × ℝ) ↦ w q.2.1 q.2.2 * G q.1.1 q.1.2 q.2.1 q.2.2) :
    ((1 / 2 : ℝ≥0∞) * ∫⁻ P : E3, ∫⁻ v : S2, ∫⁻ θ₁ in I2π, ∫⁻ θ₂ in I2π, w θ₁ θ₂ * G P v θ₁ θ₂
        ∂volume ∂volume ∂S2m ∂volume) = (1 / 2 : ℝ≥0∞) * ∫⁻ v : S2, ∫⁻ t : ℝ, ∫⁻ θ₁ in I2π,
      ∫⁻ θ₂ in I2π, w θ₁ θ₂ * ∫⁻ x : (ℝ ∙ (v : E3))ᗮ, G ((x : E3) + t • (v : E3)) v θ₁ θ₂
        ∂volume ∂volume ∂volume ∂volume ∂S2m := by
  let K : E3 → S2 → ℝ → ℝ → ℝ≥0∞ := fun P v θ₁ θ₂ ↦ w θ₁ θ₂ * G P v θ₁ θ₂
  have := finS2; have := finI2π; let μθ : Measure ℝ := volume.restrict I2π
  have hswapP : (∫⁻ P : E3, ∫⁻ v : S2, ∫⁻ θ₁, ∫⁻ θ₂, K P v θ₁ θ₂ ∂μθ ∂μθ ∂S2m ∂volume) =
      ∫⁻ v : S2, ∫⁻ P : E3, ∫⁻ θ₁, ∫⁻ θ₂, K P v θ₁ θ₂ ∂μθ ∂μθ ∂volume ∂S2m := by
    have hf (P : E3) (v : S2) : (∫⁻ θ₁, ∫⁻ θ₂, K P v θ₁ θ₂ ∂μθ ∂μθ) =
        ∫⁻ θ : ℝ × ℝ, K P v θ.1 θ.2 ∂(μθ.prod μθ) :=
      (lintegral_prod _ (hG.comp ((mC (P, v)).prodMk measurable_id)).aemeasurable).symm
    simp_rw [hf]; exact lintegral_lintegral_swap hG.lintegral_prod_right'.aemeasurable
  refine congrArg ((1 / 2 : ℝ≥0∞) * ·) (hswapP.trans (lintegral_congr fun v ↦ ?_))
  have hKv : Measurable fun q : (E3 × ℝ) × ℝ ↦ K q.1.1 v q.1.2 q.2 :=
    hG.comp ((mF.fst.prodMk (mC v)).prodMk (mF.snd.prodMk mS))
  have hm_v : Measurable fun q : (((ℝ ∙ (v : E3))ᗮ × ℝ) × ℝ) × ℝ ↦ K ((q.1.1.1 : E3) +
      q.1.1.2 • (v : E3)) v q.1.2 q.2 := hKv.comp ((((continuous_subtype_val.comp
    continuous_fst.fst.fst).add (continuous_fst.fst.snd.smul continuous_const)).measurable.prodMk
    mF.snd).prodMk mS)
  change (∫⁻ P : E3, ∫⁻ θ₁ : ℝ, ∫⁻ θ₂ : ℝ, K P v θ₁ θ₂ ∂μθ ∂μθ ∂volume) = _
  rw [TauCeti.lintegral_eq_lintegral_lintegral_line (v : E3) (mem_sphere_zero_iff_norm.mp v.2)
      hKv.lintegral_prod_right'.lintegral_prod_right'.aemeasurable,
    lintegral_lintegral_swap hm_v.lintegral_prod_right'.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun t ↦ ?_
  have hm_xθ1 : Measurable fun q : ((ℝ ∙ (v : E3))ᗮ × ℝ) × ℝ ↦ K ((q.1.1 : E3) + t • (v : E3)) v
      q.1.2 q.2 := hm_v.comp ((((mF.prodMk (mC t)).prodMk mS).comp mF).prodMk mS)
  rw [lintegral_lintegral_swap hm_xθ1.lintegral_prod_right'.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ₁ _ ↦ (lintegral_lintegral_swap
    (show Measurable (Function.uncurry fun (x : (ℝ ∙ (v : E3))ᗮ) (θ₂ : ℝ) ↦
        K ((x : E3) + t • (v : E3)) v θ₁ θ₂) from
      hm_xθ1.comp ((mF.prodMk (mC θ₁)).prodMk mS)).aemeasurable).trans
    (setLIntegral_congr_fun measurableSet_Ioo fun θ₂ _ ↦ lintegral_const_mul' _ _ (hw_top θ₁ θ₂))

private lemma intersecting_lines_step2 {Φ : A3 → A3 → ℝ≥0∞}
    (hΦ : Measurable fun p : (S2 × E3) × (S2 × E3) ↦ Φ (L3 p.1.1 p.1.2) (L3 p.2.1 p.2.2))
    (v : S2) (t : ℝ) :
    ∫⁻ θ₁ in I2π, ∫⁻ θ₂ in I2π, ENNReal.ofReal |sin (θ₂ - θ₁)| * ∫⁻ x : (ℝ ∙ (v : E3))ᗮ,
        Φ (L3 (equatorVec v θ₁) ((x : E3) + t • (v : E3)))
          (L3 (equatorVec v θ₂) ((x : E3) + t • (v : E3))) ∂volume ∂volume ∂volume =
      ∫⁻ θ₁ in I2π, ∫⁻ p₁ : ℝ, ∫⁻ θ₂ in I2π, ∫⁻ p₂ : ℝ,
        Φ (eqLine v t θ₁ p₁) (eqLine v t θ₂ p₂) ∂volume ∂volume ∂volume ∂volume := by
  have := finI2π
  have hline_x (θ : ℝ) (x : (ℝ ∙ (v : E3))ᗮ) : L3 (equatorVec v θ) ((x : E3) + t • (v : E3)) =
      eqLine v t θ ⟪(x : E3), (equatorVec v (θ + hP) : E3)⟫_ℝ := by
    let e := (orthBasisFrame v).repr.symm; let q := (orthBasisFrame v).repr x
    have hc (α : ℝ) : ⟪uV α, q⟫_ℝ = ⟪(x : E3), (equatorVec v α : E3)⟫_ℝ := by
      rw [← e.inner_map_map, (orthBasisFrame v).repr.symm_apply_apply]
      change ⟪(e (uV α) : E3), (x : E3)⟫_ℝ = _; rw [coe_orthBasisFrame_uV, real_inner_comm]
    have hx := congrArg (fun w : R2 ↦ ((e w : (ℝ ∙ (v : E3))ᗮ) : E3)) (uPol_expand θ q)
    rw [(orthBasisFrame v).repr.symm_apply_apply, map_add, map_smul, map_smul, Submodule.coe_add,
      Submodule.coe_smul, Submodule.coe_smul, coe_orthBasisFrame_uV, coe_orthBasisFrame_uV, hc,
      hc] at hx
    conv_lhs => rw [hx, add_assoc, add_comm (⟪(x : E3), (equatorVec v θ : E3)⟫_ℝ • _),
      add_comm _ (t • (v : E3))]
    exact lineSubspace3D_add_smul (equatorVec v θ) _ _
  have hinner_θ (θ₁ : ℝ) : ∫⁻ θ₂ in I2π, ENNReal.ofReal |sin (θ₂ - θ₁)| *
        ∫⁻ x : (ℝ ∙ (v : E3))ᗮ, Φ (L3 (equatorVec v θ₁) ((x : E3) + t • (v : E3)))
          (L3 (equatorVec v θ₂) ((x : E3) + t • (v : E3))) ∂volume ∂volume =
      ∫⁻ θ₂ in I2π, ∫⁻ p₁ : ℝ, ∫⁻ p₂ : ℝ, Φ (eqLine v t θ₁ p₁) (eqLine v t θ₂ p₂)
        ∂volume ∂volume ∂volume := by
    have hsin_ae : ∀ᵐ θ₂ ∂volume.restrict I2π, sin (θ₂ - θ₁) ≠ 0 := ae_iff.mpr <| measure_mono_null
      (fun θ₂ h ↦ let ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp (not_not.mp h); mem_iUnion.mpr ⟨k, by
        simp; linarith⟩) (measure_iUnion_null fun k : ℤ ↦ le_antisymm
      ((Measure.restrict_le_self {θ₁ + k * Real.pi}).trans_eq Real.volume_singleton) bot_le)
    refine lintegral_congr_ae (hsin_ae.mono fun θ₂ hsin ↦ ?_); simp_rw [hline_x θ₁, hline_x θ₂]
    exact lintegral_plane_2d_jacobian v hsin (show Measurable (Function.uncurry fun p₁ p₂ : ℝ ↦
        Φ (eqLine v t θ₁ p₁) (eqLine v t θ₂ p₂)) from hΦ.comp ((measurable_eqLine_pair.comp
      ((mC (v, t)).prodMk (mC θ₁) |>.prodMk mF)).prodMk (measurable_eqLine_pair.comp
      ((mC (v, t)).prodMk (mC θ₂) |>.prodMk mS))))
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ₁ _ ↦ (hinner_θ θ₁).trans
    (lintegral_lintegral_swap (hΦ.comp ((measurable_eqLine_pair.comp ((mC (v, t)).prodMk
      (mC θ₁) |>.prodMk mF.snd)).prodMk (measurable_eqLine_pair.comp
        (((mC (v, t)).prodMk mF.fst).prodMk mS)))).lintegral_prod_right'.aemeasurable)

/-- **Blaschke–Santaló intersecting-lines kinematic identity (lower Lebesgue integral)**:
`(1 / 4) * ∫⁻ P, ∫⁻ u₁, ∫⁻ u₂, Φ (G(u₁, P)) (G(u₂, P))` equals
`planeLIntegral3D (fun E ↦ planeLineLIntegral2D E (fun G₁ ↦ planeLineLIntegral2D E (Φ G₁)))`. -/
theorem lintegral_intersecting_lines_eq_plane_lines
    {Φ : AffineSubspace ℝ E3 → AffineSubspace ℝ E3 → ℝ≥0∞}
    (hΦ : Measurable fun p : (S2 × E3) × (S2 × E3) ↦
      Φ (lineSubspace3D p.1.1 p.1.2) (lineSubspace3D p.2.1 p.2.2)) :
    (1 / 4 : ℝ≥0∞) * ∫⁻ P : E3, ∫⁻ u₁ : S2, ∫⁻ u₂ : S2,
        Φ (lineSubspace3D u₁ P) (lineSubspace3D u₂ P)
          ∂(volume : Measure E3).toSphere ∂(volume : Measure E3).toSphere ∂volume =
      planeLIntegral3D (fun E ↦ planeLineLIntegral2D E (fun G₁ ↦
        planeLineLIntegral2D E (fun G₂ ↦ Φ G₁ G₂))) := by
  let w : ℝ → ℝ → ℝ≥0∞ := fun θ₁ θ₂ ↦ ENNReal.ofReal |sin (θ₂ - θ₁)|
  let G : E3 → S2 → ℝ → ℝ → ℝ≥0∞ :=
    fun P v θ₁ θ₂ ↦ Φ (L3 (equatorVec v θ₁) P) (L3 (equatorVec v θ₂) P)
  have hG : Measurable fun q : (E3 × S2) × (ℝ × ℝ) ↦ w q.2.1 q.2.2 * G q.1.1 q.1.2 q.2.1 q.2.2 :=
    ((continuous_sin.comp (continuous_snd.sub continuous_fst)).abs.measurable.ennreal_ofReal.comp
      mS).mul (hΦ.comp (((equatorVec_measurable.comp (mF.snd.prodMk mS.fst)).prodMk mF.fst).prodMk
      ((equatorVec_measurable.comp (mF.snd.prodMk mS.snd)).prodMk mF.fst)))
  have hP_pj (P : E3) : ∫⁻ u₁ : S2, ∫⁻ u₂ : S2, Φ (L3 u₁ P) (L3 u₂ P) ∂S2m ∂S2m =
      (1 / 2 : ℝ≥0∞) * ∫⁻ v : S2, ∫⁻ θ₁ in I2π, ∫⁻ θ₂ in I2π, w θ₁ θ₂ * G P v θ₁ θ₂
        ∂volume ∂volume ∂S2m := Geometry.Sphere.lintegral_sphere_prod_eq_lintegral_equator
      (hΦ.comp ((mF.prodMk (mC P)).prodMk (mS.prodMk (mC P))))
  rw [((lintegral_congr hP_pj).trans (lintegral_const_mul' (1 / 2 : ℝ≥0∞) _ (by norm_num))).trans
    (intersecting_lines_step1_abstract w (fun _ _ ↦ ENNReal.ofReal_ne_top) G hG)]
  dsimp only [w, G]; simp_rw [intersecting_lines_step2 hΦ]
  rw [← mul_assoc, show (1 / 4 : ℝ≥0∞) * (1 / 2) = (1 / 2) * ((1 / 2) * (1 / 2)) by
    rw [one_fourth_enn, sq, mul_assoc], planeLIntegral3D_def]
  have hrhs_in (v : S2) (t : ℝ) : p2L (P3 v t) (fun G₁ ↦ p2L (P3 v t) (Φ G₁)) = (1 / 2 : ℝ≥0∞) *
      ((1 / 2 : ℝ≥0∞) * ∫⁻ θ₁ in I2π, ∫⁻ p₁ : ℝ, ∫⁻ θ₂ in I2π, ∫⁻ p₂ : ℝ,
        Φ (eqLine v t θ₁ p₁) (eqLine v t θ₂ p₂) ∂volume ∂volume ∂volume ∂volume) := by
    simp_rw [fun G₁ ↦ planeLineLIntegral2D_planeSubspace3D v t (Φ G₁),
      planeLineLIntegral2D_planeSubspace3D v t _, lintegral_const_mul' (1 / 2 : ℝ≥0∞) _
      (by norm_num)]
  simp_rw [hrhs_in, lintegral_const_mul' (1 / 2 : ℝ≥0∞) _ (by norm_num)]; ring

/-- **Blaschke–Santaló intersecting-lines kinematic identity (nonnegative Bochner integral)**:
for measurable nonnegative `ψ : AffineSubspace ℝ E3 → ℝ` whose planar integral has finite squared
kinematic integral, `∫ P, ((1 / 2) * ∫ u : S2, ψ (G(u, P))) ^ 2` equals
`planeIntegral3D (fun E ↦ (planeLineIntegral2D E ψ) ^ 2)`. -/
theorem integral_intersecting_lines_sq_eq_plane_lines {ψ : AffineSubspace ℝ E3 → ℝ}
    (hψ_nn : ∀ G, 0 ≤ ψ G) (hψ_meas : Measurable fun p : S2 × E3 ↦ ψ (lineSubspace3D p.1 p.2))
    (hfin : planeLIntegral3D (fun E ↦
      (planeLineLIntegral2D E (fun G ↦ ENNReal.ofReal (ψ G))) ^ 2) ≠ ⊤) :
    ∫ P : E3, ((1 / 2 : ℝ) * ∫ u : S2, ψ (lineSubspace3D u P)
        ∂(volume : Measure E3).toSphere) ^ 2 ∂volume =
      planeIntegral3D (fun E ↦ (planeLineIntegral2D E ψ) ^ 2) := by
  have := finS2; let ψₑ : A3 → ℝ≥0∞ := fun G ↦ ENNReal.ofReal (ψ G)
  have hψₑ_meas : Measurable fun p : S2 × E3 ↦ ψₑ (L3 p.1 p.2) := hψ_meas.ennreal_ofReal
  let Φₑ : A3 → A3 → ℝ≥0∞ := fun G₁ G₂ ↦ ψₑ G₁ * ψₑ G₂
  have hkin := lintegral_intersecting_lines_eq_plane_lines (Φ := Φₑ)
    ((hψₑ_meas.comp mF).mul (hψₑ_meas.comp mS))
  have hLHS_enn : (1 / 4 : ℝ≥0∞) * ∫⁻ P : E3, ∫⁻ u₁ : S2, ∫⁻ u₂ : S2, Φₑ (L3 u₁ P) (L3 u₂ P)
      ∂S2m ∂S2m ∂volume =
      ∫⁻ P : E3, ((1 / 2 : ℝ≥0∞) * ∫⁻ u : S2, ψₑ (L3 u P) ∂S2m) ^ 2 ∂volume := by
    rw [one_fourth_enn, ← lintegral_const_mul' ((1 / 2 : ℝ≥0∞) ^ 2) _ (by norm_num)]
    refine lintegral_congr fun P ↦ ?_
    have hmP : Measurable fun u : S2 ↦ ψₑ (L3 u P) := hψₑ_meas.comp (measurable_id.prodMk (mC P))
    rw [lintegral_congr fun u₁ ↦ lintegral_const_mul' (ψₑ (L3 u₁ P)) _ ENNReal.ofReal_ne_top,
      lintegral_mul_const _ hmP, ← sq, mul_pow]
  have hRHS_enn : planeLIntegral3D (fun E ↦ p2L E (fun G₁ ↦ p2L E (fun G₂ ↦ Φₑ G₁ G₂))) =
      planeLIntegral3D (fun E ↦ (p2L E ψₑ) ^ 2) := by
    rw [planeLIntegral3D_def, planeLIntegral3D_def]; congr 1
    refine lintegral_congr fun v ↦ lintegral_congr fun t ↦ ?_
    have hm_G : Measurable fun q : ℝ × ℝ ↦ ψₑ (eqLine v t q.1 q.2) :=
      hψₑ_meas.comp (measurable_eqLine_pair.comp (((mC (v, t)).prodMk mF).prodMk mS))
    have hpull (G₁ : A3) : p2L (P3 v t) (fun G₂ ↦ ψₑ G₁ * ψₑ G₂) = ψₑ G₁ * p2L (P3 v t) ψₑ := by
      dsimp only [p2L, P3]; simp_rw [planeLineLIntegral2D_planeSubspace3D,
        lintegral_const_mul' (ψₑ G₁) _ ENNReal.ofReal_ne_top]; rw [mul_left_comm]
    dsimp only [Φₑ]; simp_rw [hpull]; dsimp only [p2L, P3]
    rw [planeLineLIntegral2D_planeSubspace3D]
    have h1 (θ : ℝ) : (∫⁻ p : ℝ, ψₑ (eqLine v t θ p) * p2L (P3 v t) ψₑ) =
        (∫⁻ p : ℝ, ψₑ (eqLine v t θ p)) * p2L (P3 v t) ψₑ :=
      lintegral_mul_const _ (hm_G.comp ((mC θ).prodMk measurable_id))
    simp_rw [h1]; rw [lintegral_mul_const _ hm_G.lintegral_prod_right', ← mul_assoc,
      ← planeLineLIntegral2D_planeSubspace3D, sq]
  have henn := hLHS_enn.symm.trans (hkin.trans hRHS_enn)
  have h12 : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  have hLHS_real : ∫ P : E3, ((1 / 2 : ℝ) * ∫ u : S2, ψ (L3 u P) ∂S2m) ^ 2 ∂volume =
      (∫⁻ P : E3, ((1 / 2 : ℝ≥0∞) * ∫⁻ u : S2, ψₑ (L3 u P) ∂S2m) ^ 2 ∂volume).toReal := by
    have hm_P2 : Measurable fun P : E3 ↦ ((1 / 2 : ℝ≥0∞) * ∫⁻ u : S2, ψₑ (L3 u P) ∂S2m) ^ 2 :=
      ((mC _).mul (hψₑ_meas.comp (mS.prodMk mF)).lintegral_prod_right').pow_const 2
    refine int_toReal_ne_top hm_P2 (henn ▸ hfin) ?_
    filter_upwards [ae_lt_top hm_P2 (henn ▸ hfin)] with P _
    rw [ENNReal.toReal_pow, ENNReal.toReal_mul, h12]; congr 2
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ hψ_nn _)
      (hψ_meas.comp (measurable_id.prodMk (mC P))).aestronglyMeasurable
  have hm_vt : Measurable fun q : S2 × ℝ ↦ (p2L (P3 q.1 q.2) ψₑ) ^ 2 := by
    simp_rw [planeLineLIntegral2D_planeSubspace3D]; exact ((mC _).mul (hψₑ_meas.comp
      measurable_eqLine_pair).lintegral_prod_right'.lintegral_prod_right').pow_const 2
  have hfin_v : ∫⁻ v : S2, ∫⁻ t : ℝ, (p2L (P3 v t) ψₑ) ^ 2 ∂volume ∂S2m ≠ ⊤ := fun htop ↦
    hfin (by rw [planeLIntegral3D_def, htop, ENNReal.mul_top (by norm_num)])
  have hRHS_real : planeIntegral3D (fun E ↦ (p2I E ψ) ^ 2) =
      (planeLIntegral3D (fun E ↦ (p2L E ψₑ) ^ 2)).toReal := by
    rw [planeIntegral3D_def, planeLIntegral3D_def, ENNReal.toReal_mul, h12]; congr 1
    refine int_toReal_ne_top hm_vt.lintegral_prod_right' hfin_v ?_
    filter_upwards [ae_lt_top hm_vt.lintegral_prod_right' hfin_v] with v hv_lt
    have hm_t := hm_vt.comp ((mC v).prodMk measurable_id)
    refine int_toReal_ne_top hm_t hv_lt.ne ?_; filter_upwards [ae_lt_top hm_t hv_lt.ne] with t ht
    rw [ENNReal.toReal_pow, p2I_eq_toReal hψ_nn hψ_meas fun (h : p2L (P3 v t) ψₑ = ⊤) ↦
      lt_irrefl (⊤ : ℝ≥0∞) (by simp [h, ENNReal.top_pow two_ne_zero] at ht)]
  rw [hLHS_real, hRHS_real, henn]

/-! ### Section 4: Squared Slice-Perimeter Formula and Unit-Ball Witness -/

private lemma norm_sq_plane_chart_add (v : S2) (t : ℝ) (e : R2 ≃ₗᵢ[ℝ] (P3 v t).direction)
    (x : R2) : ‖t • (v : E3) + (e x : E3)‖ ^ 2 = t ^ 2 + ‖x‖ ^ 2 := by
  have horth : ⟪t • (v : E3), (e x : E3)⟫_ℝ = 0 := by
    rw [real_inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (direction_planeSubspace3D v t ▸ (e x).2), mul_zero]
  simpa [← sq, norm_smul, mem_sphere_zero_iff_norm.mp v.2, show ‖(e x : E3)‖ = ‖x‖ from
    e.norm_map x] using norm_add_sq_eq_norm_sq_add_norm_sq_real horth

private lemma plane_slice_empty_of_closedBall {R : ℝ} {S : Set E3} (hS : S ⊆ closedBall 0 R)
    {v : S2} {t : ℝ} (ht : t ∉ Icc (-R) R) : (S ∩ P3 v t) = ∅ := by
  ext x; simp only [mem_inter_iff, SetLike.mem_coe, mem_planeSubspace3D_iff, mem_empty_iff_false,
    iff_false, not_and]; refine fun hxS hvx ↦ ht <| abs_le.mp <| hvx ▸
    (abs_real_inner_le_norm (v : E3) x).trans ?_
  simpa [mem_sphere_zero_iff_norm.mp v.2] using mem_closedBall_zero_iff.mp (hS hxS)

/-- **Squared slice-perimeter identity for convex bodies**:
`planeIntegral3D (fun E ↦ croftonPerimeter2D E (K : Set E3) ^ 2) =`
`∫ P, ((1 / 2) * ∫ u : S2, 1_{G(u, P) ∩ K ≠ ∅} dσ(u)) ^ 2 dP`. -/
theorem integral_sq_line_hit_eq_planeIntegral3D_sq_croftonPerimeter2D (K : ConvexBody E3) :
    ∫ P : E3, ((1 / 2 : ℝ) * ∫ u : S2,
        Set.indicator {G : AffineSubspace ℝ E3 | ((G : Set E3) ∩ K).Nonempty} 1
          (lineSubspace3D u P) ∂(volume : Measure E3).toSphere) ^ 2 ∂volume =
      planeIntegral3D (fun E ↦ croftonPerimeter2D E (K : Set E3) ^ 2) := by
  let ψ : A3 → ℝ := indicator (hitSet K) 1
  obtain ⟨R₀, hR₀⟩ := K.isCompact.isBounded.subset_closedBall (0 : E3); let R : ℝ := max R₀ 0
  have hK_sub : (K : Set E3) ⊆ closedBall 0 R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ 0))
  have hfin : planeLIntegral3D (fun E ↦ (p2L E (fun G ↦ ENNReal.ofReal (ψ G))) ^ 2) ≠ ⊤ := by
    rw [planeLIntegral3D_def]; refine ENNReal.mul_ne_top (by norm_num) ?_
    have hbound (v : S2) (t : ℝ) : (p2L (P3 v t) (fun G ↦ ENNReal.ofReal (ψ G))) ^ 2 ≤
        (Icc (-R) R).indicator (fun _ ↦ ENNReal.ofReal (2 * Real.pi * R) ^ 2) t := by
      rw [oR_ind_hit K]; dsimp only [p2L, P3, hitSet]
      rw [planeLineLIntegral2D_hit_eq_ofReal_croftonPerimeter2D v t K]; by_cases ht : t ∈ Icc (-R) R
      · rw [indicator_of_mem ht]; gcongr
        let e := cP (P3 v t) (finrank_direction_planeSubspace3D v t)
        let C := {x : R2 | t • (v : E3) + (e x : E3) ∈ (K : Set E3)}
        obtain ⟨hC_comp, hC_conv⟩ := chart_slice_compact_convex (t • (v : E3)) e K
        have hsub : C ⊆ closedBall 0 R := fun x hx ↦ mem_closedBall_zero_iff.mpr <| by
          have := norm_sq_plane_chart_add v t e x; nlinarith [norm_nonneg x,
            norm_nonneg (t • (v : E3) + (e x : E3)), mem_closedBall_zero_iff.mp (hK_sub hx)]
        rw [croftonPerimeter2D_eq_croftonPerimeter_of_isConvexRing2D (smul_mem_planeSubspace3D v t)
            e (isConvexRing_of_isCompact_convex hC_comp hC_conv),
          croftonPerimeter_of_isCompact_convex hC_comp hC_conv, ← croftonPerimeter_closedBall 0
            (le_max_right R₀ 0), croftonPerimeter_of_isCompact_convex (isCompact_closedBall 0 R)
            (convex_closedBall 0 R)]
        refine mul_le_mul_of_nonneg_left (favardLength_mono (image_mono hsub) ?_) Real.pi_pos.le
        rw [show complexEuclideanEquiv.symm '' closedBall (0 : R2) R = closedBall 0 R from
          (complexEuclideanEquiv.symm.toIsometryEquiv.image_closedBall 0 R).trans (by simp),
          favardLengthENNReal_closedBall 0 R]; exact ENNReal.ofReal_ne_top
      · rw [indicator_of_notMem ht, ← croftonPerimeter2D_inter_self,
          plane_slice_empty_of_closedBall hK_sub ht, croftonPerimeter2D_empty, ENNReal.ofReal_zero,
          zero_pow two_ne_zero]
    refine (lt_of_le_of_lt ((lintegral_mono fun v ↦ lintegral_mono (hbound v)).trans_eq <| by
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
        show R - -R = 2 * R by ring, lintegral_const,
        InnerProductGeometry.toSphere_volume_univ_fin3, mul_comm]) (ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
        ENNReal.ofReal_lt_top))).ne
  refine (integral_intersecting_lines_sq_eq_plane_lines (fun _ ↦ indicator_nonneg
    (fun _ _ ↦ zero_le_one) _) (measurable_line_hit_indicator K) hfin).trans ?_
  rw [planeIntegral3D_def, planeIntegral3D_def]; exact congrArg ((1 / 2 : ℝ) * ·)
    (integral_congr_ae (ae_of_all _ fun v ↦ integral_congr_ae (ae_of_all _ fun t ↦
      congrArg (· ^ 2) (planeLineIntegral2D_hit_eq_croftonPerimeter2D v t K))))

/-- Concrete unit-ball witness: the plane kinematic integral of squared slice Crofton perimeter
for the closed unit ball equals `(32 / 3) * π ^ 3`. -/
theorem planeIntegral3D_sq_croftonPerimeter2D_unitBall :
    let B := ConvexBody.closedBall (0 : E3) 1 zero_le_one
    planeIntegral3D (fun E ↦ croftonPerimeter2D E (B : Set E3) ^ 2) =
      (32 / 3 : ℝ) * Real.pi ^ 3 ∧
    ∫ P : E3, ((1 / 2 : ℝ) * ∫ u : S2,
        Set.indicator {G : AffineSubspace ℝ E3 | ((G : Set E3) ∩ B).Nonempty} 1
          (lineSubspace3D u P) ∂(volume : Measure E3).toSphere) ^ 2 ∂volume =
      (32 / 3 : ℝ) * Real.pi ^ 3 := by
  intro B; have hplane : planeIntegral3D (fun E ↦ croftonPerimeter2D E (B : Set E3) ^ 2) =
      (32 / 3 : ℝ) * Real.pi ^ 3 := by
    rw [planeIntegral3D_def]
    have hinner (v : S2) : ∫ t : ℝ, croftonPerimeter2D (P3 v t) (B : Set E3) ^ 2 =
        (16 / 3 : ℝ) * Real.pi ^ 2 := by
      have hslice (t : ℝ) : croftonPerimeter2D (P3 v t) (B : Set E3) ^ 2 =
          (Icc (-1 : ℝ) 1).indicator (fun s ↦ 4 * Real.pi ^ 2 * (1 - s ^ 2)) t := by
        by_cases ht : t ∈ Icc (-1 : ℝ) 1
        · rw [indicator_of_mem ht]; have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
          let e := cP (P3 v t) (finrank_direction_planeSubspace3D v t)
          have hset : {x : R2 | t • (v : E3) + (e x : E3) ∈ (B : Set E3)} =
              closedBall 0 (√(1 - t ^ 2)) := by
            ext x; rw [ConvexBody.coe_closedBall 0 1 zero_le_one, mem_ofPred_eq,
              mem_closedBall_zero_iff, mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _)
                zero_le_one, one_pow, norm_sq_plane_chart_add, ← sq_le_sq₀ (norm_nonneg _)
                (Real.sqrt_nonneg _), Real.sq_sqrt h1t, le_sub_iff_add_le']
          rw [croftonPerimeter2D_eq_croftonPerimeter_of_isConvexRing2D
              (smul_mem_planeSubspace3D v t) e (hset.symm ▸ isConvexRing_of_isCompact_convex
                (isCompact_closedBall 0 _) (convex_closedBall 0 _)), hset,
            croftonPerimeter_closedBall 0 (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt h1t]; ring
        · rw [indicator_of_notMem ht, ← croftonPerimeter2D_inter_self,
            plane_slice_empty_of_closedBall (ConvexBody.coe_closedBall 0 1 zero_le_one).le ht,
            croftonPerimeter2D_empty, zero_pow two_ne_zero]
      simp_rw [hslice]; rw [integral_indicator measurableSet_Icc, setIntegral_congr_set
        Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ 4 * Real.pi ^ 2 *
          (x - x ^ 3 / 3)) (fun s _ ↦ by simpa using ((hasDerivAt_id s).sub (by
        convert ((hasDerivAt_pow 3 s).div_const 3) using 1; ring)).const_mul (4 * Real.pi ^ 2))
        (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring
    simp_rw [hinner, integral_const, smul_eq_mul, Measure.real,
      InnerProductGeometry.toSphere_volume_univ_fin3_toReal]; ring
  exact ⟨hplane, (integral_sq_line_hit_eq_planeIntegral3D_sq_croftonPerimeter2D B).trans hplane⟩

end IntegralGeometry

end
