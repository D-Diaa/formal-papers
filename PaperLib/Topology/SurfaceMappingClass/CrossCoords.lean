module

public import PaperLib.Topology.SurfaceMappingClass.PantsCollar
public import PaperLib.Topology.SurfaceMappingClass.RectPlanarModel

import PaperLib.Topology.SurfaceMappingClass.HyperbolicGeodesic

/-!
# Global Hyperbolic Cross-Coordinates and Exact Collar Crossing Boxes

Provides the hyperbolic coordinate and collar-intersection infrastructure used to build exact
tubular ribbon neighborhoods around pairs of intersecting simple closed geodesics on
`HyperbolicSurface g hg`:

1. **Global hyperbolic cross-coordinates**: for any two distinct intersecting geodesics
   `geodesicLine hA`, `geodesicLine hB` in `ℍ`, an explicit algebraic global homeomorphism
   `crossCoordsHomeo : ℝ × ℝ ≃ₜ ℍ` inverse to
   `z ↦ (geodesicCoordR hA z, geodesicCoordR hB z)`, together with exact monotonicity of
   longitudinal coordinates and the canonical crossing sign `crossingSign` (which negates when
   swapping `A ↔ B` and is invariant under axis translations).
2. **Exact collar crossing boxes**: for two distinct simple closed geodesics `A, B` on
   `HyperbolicSurface g hg` inside an open set `U_avoid`, arbitrarily thin collars whose
   intersection is the exact disjoint union of the embedded cross-coordinate boxes around `A ∩ B`,
   plus deck-element nontriviality helpers.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup
  TauCeti TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups Pointwise Real unitInterval

namespace TopologicalSpace

/-! ### Section 1: Geodesic Coordinates and Global Cross-Coordinate Homeomorphism -/

section GlobalCrossCoords

/-- Longitudinal geodesic coordinate `s(z) = log (h⁻¹ • z).im` for frame `h : PSL(2, ℝ)`. -/
def geodesicCoordS (h : PSL(2, ℝ)) (z : ℍ) : ℝ :=
  Real.log (h⁻¹ • z).im

/-- Transverse geodesic coordinate `r(z) = (h⁻¹ • z).re / (h⁻¹ • z).im` for frame `h`. -/
def geodesicCoordR (h : PSL(2, ℝ)) (z : ℍ) : ℝ :=
  (h⁻¹ • z).re / (h⁻¹ • z).im

/-- Inverse map from geodesic coordinates `(s, r)` to `ℍ` relative to frame `h : PSL(2, ℝ)`. -/
def geodesicCoordInv (h : PSL(2, ℝ)) (p : ℝ × ℝ) : ℍ :=
  h • ⟨⟨p.2 * Real.exp p.1, Real.exp p.1⟩, Real.exp_pos p.1⟩

@[simp] theorem geodesicCoordS_geodesicCoordInv (h : PSL(2, ℝ)) (p : ℝ × ℝ) :
    geodesicCoordS h (geodesicCoordInv h p) = p.1 := by
  simp only [geodesicCoordS, geodesicCoordInv, inv_smul_smul]
  exact Real.log_exp p.1

@[simp] theorem geodesicCoordR_geodesicCoordInv (h : PSL(2, ℝ)) (p : ℝ × ℝ) :
    geodesicCoordR h (geodesicCoordInv h p) = p.2 := by
  simp only [geodesicCoordR, geodesicCoordInv, inv_smul_smul]
  exact mul_div_cancel_right₀ p.2 (Real.exp_pos p.1).ne'

@[simp] theorem geodesicCoordInv_geodesicCoord (h : PSL(2, ℝ)) (z : ℍ) :
    geodesicCoordInv h (geodesicCoordS h z, geodesicCoordR h z) = z := by
  simp only [geodesicCoordInv, geodesicCoordS, geodesicCoordR]
  have him : 0 < (h⁻¹ • z).im := (h⁻¹ • z).im_pos
  have heq : (⟨⟨(h⁻¹ • z).re / (h⁻¹ • z).im * Real.exp (Real.log (h⁻¹ • z).im),
      Real.exp (Real.log (h⁻¹ • z).im)⟩, Real.exp_pos _⟩ : ℍ) = h⁻¹ • z := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · change (h⁻¹ • z).re / (h⁻¹ • z).im * Real.exp (Real.log (h⁻¹ • z).im) = (h⁻¹ • z).re
      rw [Real.exp_log him, div_mul_cancel₀ _ him.ne']
    · change Real.exp (Real.log (h⁻¹ • z).im) = (h⁻¹ • z).im
      exact Real.exp_log him
  rw [heq, smul_inv_smul]

/-- Global geodesic-coordinate homeomorphism `ℍ ≃ₜ ℝ × ℝ` for frame `h : PSL(2, ℝ)`. -/
def geodesicCoordsHomeo (h : PSL(2, ℝ)) : ℍ ≃ₜ ℝ × ℝ where
  toFun z := (geodesicCoordS h z, geodesicCoordR h z)
  invFun := geodesicCoordInv h
  left_inv := geodesicCoordInv_geodesicCoord h
  right_inv p :=
    Prod.ext (geodesicCoordS_geodesicCoordInv h p) (geodesicCoordR_geodesicCoordInv h p)
  continuous_toFun := by
    have hact : Continuous (fun z : ℍ ↦ h⁻¹ • z) := continuous_const_smul h⁻¹
    have hre : Continuous (fun z : ℍ ↦ (h⁻¹ • z).re) :=
      Complex.continuous_re.comp (UpperHalfPlane.continuous_coe.comp hact)
    have him : Continuous (fun z : ℍ ↦ (h⁻¹ • z).im) :=
      Complex.continuous_im.comp (UpperHalfPlane.continuous_coe.comp hact)
    exact (him.log fun z ↦ (h⁻¹ • z).im_pos.ne').prodMk
      (hre.div him fun z ↦ (h⁻¹ • z).im_pos.ne')
  continuous_invFun := by
    have hmk_c : Continuous (fun p : ℝ × ℝ ↦ (⟨p.2 * Real.exp p.1, Real.exp p.1⟩ : ℂ)) := by
      have h1 : Continuous (fun p : ℝ × ℝ ↦
          ((p.2 * Real.exp p.1 : ℝ) : ℂ) + ((Real.exp p.1 : ℝ) : ℂ) * Complex.I) :=
        (Complex.continuous_ofReal.comp
          (continuous_snd.mul (Real.continuous_exp.comp continuous_fst))).add
          ((Complex.continuous_ofReal.comp
            (Real.continuous_exp.comp continuous_fst)).mul continuous_const)
      convert h1 using 1
      funext p
      apply Complex.ext <;> simp [-Complex.ofReal_exp]
    have hmk : Continuous (fun p : ℝ × ℝ ↦
        (⟨⟨p.2 * Real.exp p.1, Real.exp p.1⟩, Real.exp_pos p.1⟩ : ℍ)) :=
      continuous_induced_rng.mpr hmk_c
    exact (continuous_const_smul h).comp hmk

@[simp] theorem geodesicCoordInv_zero (h : PSL(2, ℝ)) (s : ℝ) :
    geodesicCoordInv h (s, 0) = geodesicLine h s := by
  dsimp only [geodesicCoordInv]
  have h1 : geodesicLine h s = h • geodesicLine 1 s := by rw [smul_geodesicLine, mul_one]
  rw [h1]; congr 1
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change (0 : ℝ) * Real.exp s = (geodesicLine 1 s).re
    rw [zero_mul, geodesicLine_one_apply]
    simp [UpperHalfPlane.re]
  · change Real.exp s = (geodesicLine 1 s).im
    rw [geodesicLine_one_apply]
    simp [UpperHalfPlane.im]

theorem mem_range_geodesicLine_iff (h : PSL(2, ℝ)) (z : ℍ) :
    z ∈ Set.range (geodesicLine h) ↔ geodesicCoordR h z = 0 := by
  constructor
  · rintro ⟨s, rfl⟩
    rw [← geodesicCoordInv_zero, geodesicCoordR_geodesicCoordInv]
  · intro hr
    refine ⟨geodesicCoordS h z, ?_⟩
    rw [← geodesicCoordInv_zero, ← hr, geodesicCoordInv_geodesicCoord]

@[simp] theorem geodesicCoordS_mul_smul (δ h : PSL(2, ℝ)) (z : ℍ) :
    geodesicCoordS (δ * h) (δ • z) = geodesicCoordS h z := by
  simp only [geodesicCoordS, mul_inv_rev, mul_smul, inv_smul_smul]

@[simp] theorem geodesicCoordR_mul_smul (δ h : PSL(2, ℝ)) (z : ℍ) :
    geodesicCoordR (δ * h) (δ • z) = geodesicCoordR h z := by
  simp only [geodesicCoordR, mul_inv_rev, mul_smul, inv_smul_smul]

theorem geodesicCoordS_zpow_smul {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (n : ℤ) (z : ℍ) :
    geodesicCoordS (hyperbolicAxisFrame g hg γ hγ hne) ((γ ^ n) • z) =
      geodesicCoordS (hyperbolicAxisFrame g hg γ hγ hne) z +
        (n : ℝ) * hyperbolicTranslationLength g hg γ hγ hne := by
  set h := hyperbolicAxisFrame g hg γ hγ hne
  set ℓ := hyperbolicTranslationLength g hg γ hγ hne
  have hconj : h⁻¹ * γ * h = ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) := by
    have h0 := eq_conj_dilation_hyperbolicAxisFrame g hg γ hγ hne
    change γ = h * ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * h⁻¹ at h0
    rw [h0]; group
  have hpow : h⁻¹ * (γ ^ n) * h =
      ((dilation ((n : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
    have hcp : (h⁻¹ * γ * h) ^ n = h⁻¹ * (γ ^ n) * h := by
      induction n using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rw [zpow_add, zpow_one, zpow_add, zpow_one, ih]; group
      | pred k ih =>
        rw [zpow_sub, zpow_one, zpow_sub, zpow_one, ih]; group
    rw [← hcp, hconj]
    clear hcp
    induction n using Int.induction_on with
    | zero => simp [Matrix.SpecialLinearGroup.dilation_zero]
    | succ k ih =>
      rw [zpow_add, zpow_one, ih, ← QuotientGroup.mk_mul,
        ← Matrix.SpecialLinearGroup.dilation_add]
      congr 2; push_cast; ring
    | pred k ih =>
      have hdinv : (((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)))⁻¹ =
          ((dilation (-ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
        rw [inv_eq_iff_mul_eq_one, ← QuotientGroup.mk_mul,
          ← Matrix.SpecialLinearGroup.dilation_add,
          add_neg_cancel, Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one]
      rw [zpow_sub, zpow_one, ih, hdinv, ← QuotientGroup.mk_mul,
        ← Matrix.SpecialLinearGroup.dilation_add]
      congr 2; push_cast; ring
  have hact : h⁻¹ • ((γ ^ n) • z) =
      ((dilation ((n : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) • (h⁻¹ • z) := by
    rw [← hpow]; simp [mul_smul, smul_inv_smul]
  have hcoe :
      ((((dilation ((n : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) • (h⁻¹ • z) : ℍ) : ℂ) =
      (Real.exp ((n : ℝ) * ℓ) : ℂ) * ((h⁻¹ • z : ℍ) : ℂ) := by
    rw [UpperHalfPlane.pslMk_smul, coe_dilation_smul]
  have him : (h⁻¹ • ((γ ^ n) • z)).im = Real.exp ((n : ℝ) * ℓ) * (h⁻¹ • z).im := by
    rw [hact, UpperHalfPlane.im, hcoe, Complex.im_ofReal_mul]; rfl
  simp only [geodesicCoordS, him]
  rw [Real.log_mul (Real.exp_ne_zero _) (h⁻¹ • z).im_pos.ne', Real.log_exp, add_comm]

theorem geodesicCoordR_zpow_smul {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (n : ℤ) (z : ℍ) :
    geodesicCoordR (hyperbolicAxisFrame g hg γ hγ hne) ((γ ^ n) • z) =
      geodesicCoordR (hyperbolicAxisFrame g hg γ hγ hne) z := by
  have h1 := annularCoverHomeo_apply_quot hg hγ hne ((γ ^ n) • z)
  have h2 := annularCoverHomeo_apply_quot hg hγ hne z
  have hq : annularCoverQuot hg γ hγ hne ((γ ^ n) • z) = annularCoverQuot hg γ hγ hne z :=
    Quotient.sound ⟨⟨(⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg) ^ n,
      Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) n⟩, rfl⟩
  rw [hq] at h1
  exact congrArg Prod.snd (h1.symm.trans h2)

theorem annularCoverHomeo_apply_geodesicCoord {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (z : ℍ) :
    annularCoverHomeo hg γ hγ hne (annularCoverQuot hg γ hγ hne z) =
      (Circle.exp (2 * Real.pi * (geodesicCoordS (hyperbolicAxisFrame g hg γ hγ hne) z /
          hyperbolicTranslationLength g hg γ hγ hne)),
        geodesicCoordR (hyperbolicAxisFrame g hg γ hγ hne) z) :=
  annularCoverHomeo_apply_quot hg hγ hne z

/-- Descent of an even function `f : SL(2, ℝ) → ℝ` (`f (-A) = f A`) to `PSL(2, ℝ)`. -/
def liftPSL2Even (f : SL(2, ℝ) → ℝ) (hneg : ∀ A, f (-A) = f A) :
    PSL(2, ℝ) → ℝ :=
  fun g ↦ Quotient.liftOn' g f fun A B h ↦ by
    rw [QuotientGroup.leftRel_apply,
      Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at h
    rcases h with h1 | h1
    · have hBA : B = A := by calc B = A * (A⁻¹ * B) := by group
        _ = A * 1 := by rw [h1]
        _ = A := mul_one A
      rw [hBA]
    · have hBA : B = -A := by calc B = A * (A⁻¹ * B) := by group
        _ = A * (-1) := by rw [h1]
        _ = -A := by simp
      rw [hBA, hneg]

/-- Sign-invariant quadratic entry `a * c` of a representative `[[a, b], [c, d]] ∈ SL(2, ℝ)` of
`M ∈ PSL(2, ℝ)`. -/
def pslAlpha (M : PSL(2, ℝ)) : ℝ :=
  liftPSL2Even (fun A ↦ A 0 0 * A 1 0) (fun A ↦ by simp) M

/-- Sign-invariant quadratic entry `a * d + b * c` of a representative of `M ∈ PSL(2, ℝ)`. -/
def pslBeta (M : PSL(2, ℝ)) : ℝ :=
  liftPSL2Even (fun A ↦ A 0 0 * A 1 1 + A 0 1 * A 1 0) (fun A ↦ by simp) M

/-- Sign-invariant quadratic entry `b * d` of a representative of `M ∈ PSL(2, ℝ)`. -/
def pslGamma (M : PSL(2, ℝ)) : ℝ :=
  liftPSL2Even (fun A ↦ A 0 1 * A 1 1) (fun A ↦ by simp) M

@[simp] theorem pslAlpha_mk (A : SL(2, ℝ)) : pslAlpha (A : PSL(2, ℝ)) = A 0 0 * A 1 0 := rfl

@[simp] theorem pslBeta_mk (A : SL(2, ℝ)) :
    pslBeta (A : PSL(2, ℝ)) = A 0 0 * A 1 1 + A 0 1 * A 1 0 := rfl

@[simp] theorem pslGamma_mk (A : SL(2, ℝ)) : pslGamma (A : PSL(2, ℝ)) = A 0 1 * A 1 1 := rfl

private theorem det_sl2_eq (A : SL(2, ℝ)) : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  have h := A.prop
  rw [Matrix.det_fin_two] at h
  exact h

private theorem sl2_coordR_apply (A : SL(2, ℝ)) (w : ℍ) :
    ((A : PSL(2, ℝ)) • w).re / ((A : PSL(2, ℝ)) • w).im =
      A 0 0 * A 1 0 * (((w.re / w.im) ^ 2 + 1) * w.im) +
        (A 0 0 * A 1 1 + A 0 1 * A 1 0) * (w.re / w.im) +
        A 0 1 * A 1 1 / w.im := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := det_sl2_eq A
  have hcoe : (((A : PSL(2, ℝ)) • w : ℍ) : ℂ) =
      ((A 0 0 : ℂ) * (w : ℂ) + (A 0 1 : ℂ)) /
        ((A 1 0 : ℂ) * (w : ℂ) + (A 1 1 : ℂ)) := by
    rw [UpperHalfPlane.pslMk_smul]
    simpa [Algebra.algebraMap_self] using UpperHalfPlane.coe_specialLinearGroup_apply A w
  set num : ℂ := (A 0 0 : ℂ) * (w : ℂ) + (A 0 1 : ℂ)
  set den : ℂ := (A 1 0 : ℂ) * (w : ℂ) + (A 1 1 : ℂ)
  have hden_ne : den ≠ 0 := by
    simpa [UpperHalfPlane.denom, den] using
      UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ A) w
  have hns_pos : 0 < Complex.normSq den := Complex.normSq_pos.mpr hden_ne
  have hdiv : num / den = (num * starRingEnd ℂ den) / (Complex.normSq den : ℂ) := by
    rw [div_eq_mul_inv, Complex.inv_def, div_eq_mul_inv, mul_assoc, Complex.ofReal_inv]
  have hre_div : (((A : PSL(2, ℝ)) • w : ℍ) : ℂ).re =
      (num * starRingEnd ℂ den).re / Complex.normSq den := by
    rw [hcoe, hdiv, Complex.div_ofReal_re]
  have him_div : (((A : PSL(2, ℝ)) • w : ℍ) : ℂ).im =
      (num * starRingEnd ℂ den).im / Complex.normSq den := by
    rw [hcoe, hdiv, Complex.div_ofReal_im]
  have hnum_re : (num * starRingEnd ℂ den).re =
      A 0 0 * A 1 0 * (w.re ^ 2 + w.im ^ 2) +
        (A 0 0 * A 1 1 + A 0 1 * A 1 0) * w.re + A 0 1 * A 1 1 := by
    simp only [num, den, map_add, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.mul_im,
      Complex.add_im]
    simp only [UpperHalfPlane.re, UpperHalfPlane.im]
    ring
  have hnum_im : (num * starRingEnd ℂ den).im = w.im := by
    have hcalc : (num * starRingEnd ℂ den).im = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * w.im := by
      simp only [num, den, map_add, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.mul_im,
        Complex.add_im]
      simp only [UpperHalfPlane.im]
      ring
    rw [hcalc, hdet, one_mul]
  change (((A : PSL(2, ℝ)) • w : ℍ) : ℂ).re / (((A : PSL(2, ℝ)) • w : ℍ) : ℂ).im = _
  rw [hre_div, him_div, div_div_div_cancel_right₀ hns_pos.ne', hnum_re, hnum_im]
  have hwim : w.im ≠ 0 := w.im_pos.ne'
  field_simp [hwim]

theorem psl_coordR_apply (hA hB : PSL(2, ℝ)) (w : ℍ) :
    geodesicCoordR hA (hB • w) =
      pslAlpha (hA⁻¹ * hB) * (((w.re / w.im) ^ 2 + 1) * w.im) +
        pslBeta (hA⁻¹ * hB) * (w.re / w.im) +
        pslGamma (hA⁻¹ * hB) / w.im := by
  have hact : hA⁻¹ • (hB • w) = (hA⁻¹ * hB) • w := by rw [mul_smul]
  dsimp only [geodesicCoordR]
  rw [hact]
  obtain ⟨A, hAeq⟩ := QuotientGroup.mk_surjective (hA⁻¹ * hB)
  rw [← hAeq, pslAlpha_mk, pslBeta_mk, pslGamma_mk]
  exact sl2_coordR_apply A w

theorem pslAlpha_ne_zero_and_mul_pslGamma_neg {hA hB : PSL(2, ℝ)}
    (hne : Set.range (geodesicLine hA) ≠ Set.range (geodesicLine hB))
    (hint : (Set.range (geodesicLine hA) ∩ Set.range (geodesicLine hB)).Nonempty) :
    pslAlpha (hA⁻¹ * hB) ≠ 0 ∧ pslAlpha (hA⁻¹ * hB) * pslGamma (hA⁻¹ * hB) < 0 := by
  obtain ⟨z₀, hzA, hzB⟩ := hint
  obtain ⟨s₀, rfl⟩ := hzB
  have hrA0 : geodesicCoordR hA (geodesicLine hB s₀) = 0 :=
    (mem_range_geodesicLine_iff hA _).mp hzA
  have hline : geodesicLine hB s₀ = hB • geodesicLine 1 s₀ := by
    rw [smul_geodesicLine, mul_one]
  rw [hline, psl_coordR_apply] at hrA0
  have hre0 : (geodesicLine 1 s₀).re = 0 := by
    rw [geodesicLine_one_apply]; simp [UpperHalfPlane.re]
  have him0 : (geodesicLine 1 s₀).im = Real.exp s₀ := by
    rw [geodesicLine_one_apply]; simp [UpperHalfPlane.im]
  rw [hre0, him0, zero_div] at hrA0
  have ht0 : 0 < Real.exp s₀ := Real.exp_pos s₀
  have hgam : pslGamma (hA⁻¹ * hB) = -(pslAlpha (hA⁻¹ * hB) * (Real.exp s₀) ^ 2) := by
    have h1 :
        pslAlpha (hA⁻¹ * hB) * Real.exp s₀ + pslGamma (hA⁻¹ * hB) / Real.exp s₀ = 0 := by
      linarith
    have h2 : (pslAlpha (hA⁻¹ * hB) * Real.exp s₀ + pslGamma (hA⁻¹ * hB) / Real.exp s₀) *
        Real.exp s₀ = 0 := by rw [h1, zero_mul]
    field_simp [ht0.ne'] at h2
    linarith
  have halph_ne : pslAlpha (hA⁻¹ * hB) ≠ 0 := by
    intro h0
    have hg0 : pslGamma (hA⁻¹ * hB) = 0 := by rw [hgam, h0, zero_mul, neg_zero]
    apply hne
    have hsub : Set.range (geodesicLine hB) ⊆ Set.range (geodesicLine hA) := by
      rintro _ ⟨s, rfl⟩
      rw [mem_range_geodesicLine_iff]
      have hl : geodesicLine hB s = hB • geodesicLine 1 s := by rw [smul_geodesicLine, mul_one]
      rw [hl, psl_coordR_apply, h0, hg0]
      have hre : (geodesicLine 1 s).re = 0 := by
        rw [geodesicLine_one_apply]; simp [UpperHalfPlane.re]
      rw [hre, zero_div]; ring
    by_contra hne'
    have hsub1 := geodesicLine_inter_subsingleton hne'
    have h0mem : geodesicLine hB 0 ∈
        Set.range (geodesicLine hA) ∩ Set.range (geodesicLine hB) :=
      ⟨hsub ⟨0, rfl⟩, ⟨0, rfl⟩⟩
    have h1mem : geodesicLine hB 1 ∈
        Set.range (geodesicLine hA) ∩ Set.range (geodesicLine hB) :=
      ⟨hsub ⟨1, rfl⟩, ⟨1, rfl⟩⟩
    have heq := hsub1 h0mem h1mem
    have h01 : (0 : ℝ) = 1 := geodesicLine_injective hB heq
    norm_num at h01
  refine ⟨halph_ne, ?_⟩
  rw [hgam]
  have hsq : 0 < (pslAlpha (hA⁻¹ * hB)) ^ 2 := sq_pos_of_ne_zero halph_ne
  have ht2 : 0 < (Real.exp s₀) ^ 2 := sq_pos_of_pos ht0
  nlinarith

theorem pslAlpha_mul_inv_neg {hA hB : PSL(2, ℝ)}
    (hne : Set.range (geodesicLine hA) ≠ Set.range (geodesicLine hB))
    (hint : (Set.range (geodesicLine hA) ∩ Set.range (geodesicLine hB)).Nonempty) :
    pslAlpha (hA⁻¹ * hB) * pslAlpha (hB⁻¹ * hA) < 0 := by
  obtain ⟨halph_ne, hmul_neg⟩ := pslAlpha_ne_zero_and_mul_pslGamma_neg hne hint
  obtain ⟨A, hAeq⟩ := QuotientGroup.mk_surjective (hA⁻¹ * hB)
  have hinv_eq : hB⁻¹ * hA = ((A⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) := by
    rw [QuotientGroup.mk_inv, hAeq]; group
  rw [← hAeq, pslAlpha_mk] at halph_ne
  rw [← hAeq, pslAlpha_mk, pslGamma_mk] at hmul_neg
  rw [← hAeq, hinv_eq, pslAlpha_mk, pslAlpha_mk]
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := det_sl2_eq A
  have had_pos : 0 < A 0 0 * A 1 1 := by
    have hprod : (A 0 0 * A 1 1) * (A 0 1 * A 1 0) < 0 := by linarith
    by_contra hle
    push Not at hle
    have hbc : A 0 1 * A 1 0 < 0 := by linarith
    nlinarith
  have hc_ne : A 1 0 ≠ 0 := right_ne_zero_of_mul halph_ne
  have hinv00 : (A⁻¹ : SL(2, ℝ)) 0 0 = A 1 1 := by
    simp
  have hinv10 : (A⁻¹ : SL(2, ℝ)) 1 0 = -A 1 0 := by
    simp
  rw [hinv00, hinv10]
  have hc2 : 0 < (A 1 0) ^ 2 := sq_pos_of_ne_zero hc_ne
  nlinarith

private theorem quad_root_strictMono {C : ℝ} (hC : 0 < C) :
    StrictMono (fun u : ℝ ↦ u + Real.sqrt (u ^ 2 + C)) := by
  intro u₁ u₂ hlt
  have h1 : 0 < Real.sqrt (u₁ ^ 2 + C) := Real.sqrt_pos.mpr (by nlinarith)
  have h2 : 0 < Real.sqrt (u₂ ^ 2 + C) := Real.sqrt_pos.mpr (by nlinarith)
  have hsum_pos : 0 < Real.sqrt (u₂ ^ 2 + C) + Real.sqrt (u₁ ^ 2 + C) := add_pos h2 h1
  have habs1 : |u₁| < Real.sqrt (u₁ ^ 2 + C) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg u₁) (by linarith)
  have habs2 : |u₂| < Real.sqrt (u₂ ^ 2 + C) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg u₂) (by linarith)
  have hdiff_sq : (Real.sqrt (u₂ ^ 2 + C) - Real.sqrt (u₁ ^ 2 + C)) *
      (Real.sqrt (u₂ ^ 2 + C) + Real.sqrt (u₁ ^ 2 + C)) = (u₂ - u₁) * (u₂ + u₁) := by
    have hs1 : Real.sqrt (u₁ ^ 2 + C) ^ 2 = u₁ ^ 2 + C := Real.sq_sqrt (by nlinarith)
    have hs2 : Real.sqrt (u₂ ^ 2 + C) ^ 2 = u₂ ^ 2 + C := Real.sq_sqrt (by nlinarith)
    nlinarith
  have hbound : -(u₂ + u₁) < Real.sqrt (u₂ ^ 2 + C) + Real.sqrt (u₁ ^ 2 + C) := by
    linarith [neg_le_abs u₁, neg_le_abs u₂]
  have hprod : 0 < ((u₂ + Real.sqrt (u₂ ^ 2 + C)) - (u₁ + Real.sqrt (u₁ ^ 2 + C))) *
      (Real.sqrt (u₂ ^ 2 + C) + Real.sqrt (u₁ ^ 2 + C)) := by
    have hfac : ((u₂ + Real.sqrt (u₂ ^ 2 + C)) - (u₁ + Real.sqrt (u₁ ^ 2 + C))) *
        (Real.sqrt (u₂ ^ 2 + C) + Real.sqrt (u₁ ^ 2 + C)) =
        (u₂ - u₁) *
          ((Real.sqrt (u₂ ^ 2 + C) + Real.sqrt (u₁ ^ 2 + C)) + (u₂ + u₁)) := by
      linarith
    rw [hfac]
    exact mul_pos (sub_pos.mpr hlt) (by linarith)
  nlinarith

/-- Positive imaginary coordinate `t(r, ρ)` solving
`geodesicCoordR hA (hB • ((ρ + i) t)) = r`. -/
def crossCoordT (hA hB : PSL(2, ℝ)) (p : ℝ × ℝ) : ℝ :=
  let α := pslAlpha (hA⁻¹ * hB)
  let β := pslBeta (hA⁻¹ * hB)
  let κ := -(pslAlpha (hA⁻¹ * hB) * pslGamma (hA⁻¹ * hB))
  let s : ℝ := if 0 < α then 1 else -1
  (s * (p.1 - β * p.2) + Real.sqrt ((p.1 - β * p.2) ^ 2 + 4 * κ * (p.2 ^ 2 + 1))) /
    (2 * |α| * (p.2 ^ 2 + 1))

theorem crossCoordT_pos {hA hB : PSL(2, ℝ)}
    (hne : Set.range (geodesicLine hA) ≠ Set.range (geodesicLine hB))
    (hint : (Set.range (geodesicLine hA) ∩ Set.range (geodesicLine hB)).Nonempty)
    (p : ℝ × ℝ) : 0 < crossCoordT hA hB p := by
  obtain ⟨halph_ne, hmul_neg⟩ := pslAlpha_ne_zero_and_mul_pslGamma_neg hne hint
  dsimp only [crossCoordT]
  set α := pslAlpha (hA⁻¹ * hB)
  set β := pslBeta (hA⁻¹ * hB)
  set κ := -(α * pslGamma (hA⁻¹ * hB))
  set s : ℝ := if 0 < α then 1 else -1
  have hκ : 0 < κ := neg_pos.mpr hmul_neg
  have habs_α : 0 < |α| := abs_pos.mpr halph_ne
  have hρ : 0 < p.2 ^ 2 + 1 := by positivity
  have hden : 0 < 2 * |α| * (p.2 ^ 2 + 1) := by positivity
  have hsq : |p.1 - β * p.2| < Real.sqrt ((p.1 - β * p.2) ^ 2 + 4 * κ * (p.2 ^ 2 + 1)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  have hs_abs : |s * (p.1 - β * p.2)| = |p.1 - β * p.2| := by
    rw [abs_mul]; dsimp only [s]; split_ifs <;> simp
  have hnum : 0 < s * (p.1 - β * p.2) +
      Real.sqrt ((p.1 - β * p.2) ^ 2 + 4 * κ * (p.2 ^ 2 + 1)) := by
    linarith [neg_le_abs (s * (p.1 - β * p.2))]
  exact div_pos hnum hden

theorem continuous_crossCoordT (hA hB : PSL(2, ℝ)) :
    Continuous (crossCoordT hA hB) := by
  unfold crossCoordT
  set α := pslAlpha (hA⁻¹ * hB)
  set β := pslBeta (hA⁻¹ * hB)
  set κ := -(α * pslGamma (hA⁻¹ * hB))
  set s : ℝ := if 0 < α then 1 else -1
  have hlin : Continuous (fun p : ℝ × ℝ ↦ p.1 - β * p.2) :=
    continuous_fst.sub (continuous_const.mul continuous_snd)
  have hrad : Continuous (fun p : ℝ × ℝ ↦ (p.1 - β * p.2) ^ 2 + 4 * κ * (p.2 ^ 2 + 1)) :=
    (hlin.pow 2).add (continuous_const.mul ((continuous_snd.pow 2).add continuous_const))
  have hnum : Continuous (fun p : ℝ × ℝ ↦ s * (p.1 - β * p.2) +
      Real.sqrt ((p.1 - β * p.2) ^ 2 + 4 * κ * (p.2 ^ 2 + 1))) :=
    (continuous_const.mul hlin).add (Real.continuous_sqrt.comp hrad)
  have hden : Continuous (fun p : ℝ × ℝ ↦ 2 * |α| * (p.2 ^ 2 + 1)) :=
    continuous_const.mul ((continuous_snd.pow 2).add continuous_const)
  by_cases hα : α = 0
  · have hzero : (fun p : ℝ × ℝ ↦
        (s * (p.1 - β * p.2) + Real.sqrt ((p.1 - β * p.2) ^ 2 + 4 * κ * (p.2 ^ 2 + 1))) /
          (2 * |α| * (p.2 ^ 2 + 1))) = fun _ ↦ 0 := by
      ext p; simp [hα]
    rw [hzero]; exact continuous_const
  · exact hnum.div hden fun p ↦ by
      have h1 : 0 < |α| := abs_pos.mpr hα
      have h2 : 0 < p.2 ^ 2 + 1 := by positivity
      positivity

/-- Global cross-coordinate homeomorphism `ℝ × ℝ ≃ₜ ℍ` for two distinct intersecting
geodesic frames `hA, hB : PSL(2, ℝ)`, inverse to
`z ↦ (geodesicCoordR hA z, geodesicCoordR hB z)`. -/
def crossCoordsHomeo (hA hB : PSL(2, ℝ))
    (hne : Set.range (geodesicLine hA) ≠ Set.range (geodesicLine hB))
    (hint : (Set.range (geodesicLine hA) ∩ Set.range (geodesicLine hB)).Nonempty) :
    ℝ × ℝ ≃ₜ ℍ where
  toFun p := hB •
    ⟨⟨p.2 * crossCoordT hA hB p, crossCoordT hA hB p⟩, crossCoordT_pos hne hint p⟩
  invFun z := (geodesicCoordR hA z, geodesicCoordR hB z)
  left_inv p := by
    obtain ⟨halph_ne, hmul_neg⟩ := pslAlpha_ne_zero_and_mul_pslGamma_neg hne hint
    set t := crossCoordT hA hB p
    have ht : 0 < t := crossCoordT_pos hne hint p
    set w : ℍ := ⟨⟨p.2 * t, t⟩, ht⟩
    have hw_div : w.re / w.im = p.2 := by
      change (p.2 * t) / t = p.2
      exact mul_div_cancel_right₀ p.2 ht.ne'
    have hrB : geodesicCoordR hB (hB • w) = p.2 := by
      simp only [geodesicCoordR, inv_smul_smul]; exact hw_div
    have hrA : geodesicCoordR hA (hB • w) = p.1 := by
      rw [psl_coordR_apply, hw_div]
      change pslAlpha (hA⁻¹ * hB) * ((p.2 ^ 2 + 1) * t) + pslBeta (hA⁻¹ * hB) * p.2 +
        pslGamma (hA⁻¹ * hB) / t = p.1
      set α := pslAlpha (hA⁻¹ * hB)
      set β := pslBeta (hA⁻¹ * hB)
      set γ₀ := pslGamma (hA⁻¹ * hB)
      set κ := -(α * γ₀)
      set s : ℝ := if 0 < α then 1 else -1
      have hs_sq : s ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
      have hsα : s * α = |α| := by
        dsimp only [s]
        split_ifs with hpos
        · rw [one_mul, abs_of_pos hpos]
        · push Not at hpos
          rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne hpos halph_ne)]
      have hsγ : s * γ₀ = -κ / |α| := by
        have habs_ne : |α| ≠ 0 := abs_ne_zero.mpr halph_ne
        have h1 : s * α * (s * γ₀) = -κ := by
          have : s * α * (s * γ₀) = s ^ 2 * (α * γ₀) := by ring
          rw [this, hs_sq, one_mul]; dsimp only [κ]; ring
        rw [hsα] at h1
        exact eq_div_of_mul_eq habs_ne (by linarith)
      have hΔ_nn : 0 ≤ (p.1 - β * p.2) ^ 2 + 4 * κ * (p.2 ^ 2 + 1) := by
        have hκ : 0 < κ := neg_pos.mpr hmul_neg
        positivity
      have hden_ne : 2 * |α| * (p.2 ^ 2 + 1) ≠ 0 := by
        have h1 : 0 < |α| := abs_pos.mpr halph_ne
        have h2 : 0 < p.2 ^ 2 + 1 := by positivity
        positivity
      have h2t : 2 * |α| * (p.2 ^ 2 + 1) * t - s * (p.1 - β * p.2) =
          Real.sqrt ((p.1 - β * p.2) ^ 2 + 4 * κ * (p.2 ^ 2 + 1)) := by
        have ht_eq : 2 * |α| * (p.2 ^ 2 + 1) * t =
            s * (p.1 - β * p.2) + Real.sqrt ((p.1 - β * p.2) ^ 2 + 4 * κ * (p.2 ^ 2 + 1)) := by
          dsimp only [t, crossCoordT]
          exact mul_div_cancel₀ _ hden_ne
        linarith
      have hsq : (2 * |α| * (p.2 ^ 2 + 1) * t - s * (p.1 - β * p.2)) ^ 2 =
          (p.1 - β * p.2) ^ 2 + 4 * κ * (p.2 ^ 2 + 1) := by
        rw [h2t, Real.sq_sqrt hΔ_nn]
      have hquad : |α| * (p.2 ^ 2 + 1) * t ^ 2 - s * (p.1 - β * p.2) * t - κ / |α| = 0 := by
        have habs_ne : |α| ≠ 0 := abs_ne_zero.mpr halph_ne
        have hρ_ne : p.2 ^ 2 + 1 ≠ 0 := by positivity
        have hmul : 4 * |α| * (p.2 ^ 2 + 1) *
            (|α| * (p.2 ^ 2 + 1) * t ^ 2 - s * (p.1 - β * p.2) * t - κ / |α|) = 0 := by
          have hexp : (2 * |α| * (p.2 ^ 2 + 1) * t - s * (p.1 - β * p.2)) ^ 2 -
              ((p.1 - β * p.2) ^ 2 + 4 * κ * (p.2 ^ 2 + 1)) = 0 := sub_eq_zero.mpr hsq
          have hrel : 4 * |α| * (p.2 ^ 2 + 1) *
              (|α| * (p.2 ^ 2 + 1) * t ^ 2 - s * (p.1 - β * p.2) * t - κ / |α|) =
              (2 * |α| * (p.2 ^ 2 + 1) * t - s * (p.1 - β * p.2)) ^ 2 -
                (s ^ 2 * (p.1 - β * p.2) ^ 2 + 4 * κ * (p.2 ^ 2 + 1)) := by
            field_simp [habs_ne]; ring
          rw [hrel, hs_sq, one_mul]; exact hexp
        have hfac_ne : 4 * |α| * (p.2 ^ 2 + 1) ≠ 0 := by positivity
        exact (mul_eq_zero.mp hmul).resolve_left hfac_ne
      have hmul_s : s * (α * ((p.2 ^ 2 + 1) * t) + β * p.2 + γ₀ / t - p.1) = 0 := by
        have hstep : s * (α * ((p.2 ^ 2 + 1) * t) + β * p.2 + γ₀ / t - p.1) =
            (|α| * (p.2 ^ 2 + 1) * t ^ 2 - s * (p.1 - β * p.2) * t - κ / |α|) / t := by
          have h1 : s * (α * ((p.2 ^ 2 + 1) * t) + β * p.2 + γ₀ / t - p.1) =
              (s * α) * ((p.2 ^ 2 + 1) * t) - s * (p.1 - β * p.2) + (s * γ₀) / t := by ring
          rw [h1, hsα, hsγ]
          field_simp [ht.ne']; ring
        rw [hstep, hquad, zero_div]
      have hs_ne : s ≠ 0 := by dsimp only [s]; split_ifs <;> norm_num
      linarith [(mul_eq_zero.mp hmul_s).resolve_left hs_ne]
    exact Prod.ext hrA hrB
  right_inv z := by
    obtain ⟨halph_ne, hmul_neg⟩ := pslAlpha_ne_zero_and_mul_pslGamma_neg hne hint
    set w : ℍ := hB⁻¹ • z
    have hzw : z = hB • w := (smul_inv_smul hB z).symm
    set r := geodesicCoordR hA z
    set ρ := geodesicCoordR hB z
    have hρ_eq : w.re / w.im = ρ := rfl
    have ht_eq : crossCoordT hA hB (r, ρ) = w.im := by
      have hr_eq : r = pslAlpha (hA⁻¹ * hB) * ((ρ ^ 2 + 1) * w.im) +
          pslBeta (hA⁻¹ * hB) * ρ + pslGamma (hA⁻¹ * hB) / w.im := by
        dsimp only [r]; rw [hzw, psl_coordR_apply, hρ_eq]
      set α := pslAlpha (hA⁻¹ * hB)
      set β := pslBeta (hA⁻¹ * hB)
      set γ₀ := pslGamma (hA⁻¹ * hB)
      set κ := -(α * γ₀)
      set s : ℝ := if 0 < α then 1 else -1
      have hs_sq : s ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
      have hsα : s * α = |α| := by
        dsimp only [s]
        split_ifs with hpos
        · rw [one_mul, abs_of_pos hpos]
        · push Not at hpos
          rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne hpos halph_ne)]
      have hsγ : s * γ₀ = -κ / |α| := by
        have habs_ne : |α| ≠ 0 := abs_ne_zero.mpr halph_ne
        have h1 : s * α * (s * γ₀) = -κ := by
          have : s * α * (s * γ₀) = s ^ 2 * (α * γ₀) := by ring
          rw [this, hs_sq, one_mul]; dsimp only [κ]; ring
        rw [hsα] at h1
        exact eq_div_of_mul_eq habs_ne (by linarith)
      have hwim : 0 < w.im := w.im_pos
      have hquad : |α| * (ρ ^ 2 + 1) * w.im ^ 2 - s * (r - β * ρ) * w.im - κ / |α| = 0 := by
        have h0 : s * (α * ((ρ ^ 2 + 1) * w.im) + β * ρ + γ₀ / w.im - r) = 0 := by
          rw [← hr_eq, sub_self, mul_zero]
        have hstep : s * (α * ((ρ ^ 2 + 1) * w.im) + β * ρ + γ₀ / w.im - r) =
            (|α| * (ρ ^ 2 + 1) * w.im ^ 2 - s * (r - β * ρ) * w.im - κ / |α|) / w.im := by
          have h1 : s * (α * ((ρ ^ 2 + 1) * w.im) + β * ρ + γ₀ / w.im - r) =
              (s * α) * ((ρ ^ 2 + 1) * w.im) - s * (r - β * ρ) + (s * γ₀) / w.im := by ring
          rw [h1, hsα, hsγ]
          field_simp [hwim.ne']; ring
        rw [hstep, div_eq_zero_iff] at h0
        exact h0.resolve_right hwim.ne'
      have habs_pos : 0 < |α| := abs_pos.mpr halph_ne
      have hκ : 0 < κ := neg_pos.mpr hmul_neg
      have hsq : (2 * |α| * (ρ ^ 2 + 1) * w.im - s * (r - β * ρ)) ^ 2 =
          (r - β * ρ) ^ 2 + 4 * κ * (ρ ^ 2 + 1) := by
        have hrel : (2 * |α| * (ρ ^ 2 + 1) * w.im - s * (r - β * ρ)) ^ 2 -
            (s ^ 2 * (r - β * ρ) ^ 2 + 4 * κ * (ρ ^ 2 + 1)) =
            4 * |α| * (ρ ^ 2 + 1) *
              (|α| * (ρ ^ 2 + 1) * w.im ^ 2 - s * (r - β * ρ) * w.im - κ / |α|) := by
          field_simp [habs_pos.ne']; ring
        rw [hquad, mul_zero, hs_sq, one_mul] at hrel
        linarith
      have hrt_gt :
          |s * (r - β * ρ)| < Real.sqrt ((r - β * ρ) ^ 2 + 4 * κ * (ρ ^ 2 + 1)) := by
        have hs_abs : |s * (r - β * ρ)| = |r - β * ρ| := by
          rw [abs_mul]; dsimp only [s]; split_ifs <;> simp
        rw [hs_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
      have hsq_eq : (2 * |α| * (ρ ^ 2 + 1) * w.im - s * (r - β * ρ)) ^ 2 =
          (Real.sqrt ((r - β * ρ) ^ 2 + 4 * κ * (ρ ^ 2 + 1))) ^ 2 := by
        rw [hsq, Real.sq_sqrt (by positivity)]
      have hlin : 2 * |α| * (ρ ^ 2 + 1) * w.im - s * (r - β * ρ) =
          Real.sqrt ((r - β * ρ) ^ 2 + 4 * κ * (ρ ^ 2 + 1)) := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
        · exact hpos
        · exfalso
          have hpos_lhs : 0 < 2 * |α| * (ρ ^ 2 + 1) * w.im := by positivity
          have hle_rhs : s * (r - β * ρ) ≤ |s * (r - β * ρ)| := le_abs_self _
          linarith
      dsimp only [crossCoordT]
      have hden_ne : 2 * |α| * (ρ ^ 2 + 1) ≠ 0 := by positivity
      exact (div_eq_iff hden_ne).mpr (by linarith)
    refine Eq.trans ?_ hzw.symm
    dsimp only; congr 1
    apply UpperHalfPlane.ext
    apply Complex.ext
    · change ρ * crossCoordT hA hB (r, ρ) = w.re
      rw [ht_eq, ← hρ_eq, div_mul_cancel₀ _ w.im_pos.ne']
    · change crossCoordT hA hB (r, ρ) = w.im
      exact ht_eq
  continuous_toFun := by
    have hmk_c : Continuous (fun p : ℝ × ℝ ↦
        (⟨p.2 * crossCoordT hA hB p, crossCoordT hA hB p⟩ : ℂ)) := by
      have h1 : Continuous (fun p : ℝ × ℝ ↦
          ((p.2 * crossCoordT hA hB p : ℝ) : ℂ) +
            ((crossCoordT hA hB p : ℝ) : ℂ) * Complex.I) :=
        (Complex.continuous_ofReal.comp
          (continuous_snd.mul (continuous_crossCoordT hA hB))).add
          ((Complex.continuous_ofReal.comp (continuous_crossCoordT hA hB)).mul continuous_const)
      convert h1 using 1
      funext p
      apply Complex.ext <;> simp
    have hmk : Continuous (fun p : ℝ × ℝ ↦
        (⟨⟨p.2 * crossCoordT hA hB p, crossCoordT hA hB p⟩,
          crossCoordT_pos hne hint p⟩ : ℍ)) :=
      continuous_induced_rng.mpr hmk_c
    exact (continuous_const_smul hB).comp hmk
  continuous_invFun :=
    (continuous_snd.comp (geodesicCoordsHomeo hA).continuous).prodMk
      (continuous_snd.comp (geodesicCoordsHomeo hB).continuous)

@[simp] theorem crossCoordsHomeo_symm_apply {hA hB : PSL(2, ℝ)}
    (hne : Set.range (geodesicLine hA) ≠ Set.range (geodesicLine hB))
    (hint : (Set.range (geodesicLine hA) ∩ Set.range (geodesicLine hB)).Nonempty) (z : ℍ) :
    (crossCoordsHomeo hA hB hne hint).symm z = (geodesicCoordR hA z, geodesicCoordR hB z) := rfl

@[simp] theorem geodesicCoordR_crossCoordsHomeo_left {hA hB : PSL(2, ℝ)}
    (hne : Set.range (geodesicLine hA) ≠ Set.range (geodesicLine hB))
    (hint : (Set.range (geodesicLine hA) ∩ Set.range (geodesicLine hB)).Nonempty)
    (p : ℝ × ℝ) :
    geodesicCoordR hA (crossCoordsHomeo hA hB hne hint p) = p.1 :=
  congrArg Prod.fst ((crossCoordsHomeo hA hB hne hint).symm_apply_apply p)

@[simp] theorem geodesicCoordR_crossCoordsHomeo_right {hA hB : PSL(2, ℝ)}
    (hne : Set.range (geodesicLine hA) ≠ Set.range (geodesicLine hB))
    (hint : (Set.range (geodesicLine hA) ∩ Set.range (geodesicLine hB)).Nonempty)
    (p : ℝ × ℝ) :
    geodesicCoordR hB (crossCoordsHomeo hA hB hne hint p) = p.2 :=
  congrArg Prod.snd ((crossCoordsHomeo hA hB hne hint).symm_apply_apply p)

theorem crossCoordsHomeo_zero_mem {hA hB : PSL(2, ℝ)}
    (hne : Set.range (geodesicLine hA) ≠ Set.range (geodesicLine hB))
    (hint : (Set.range (geodesicLine hA) ∩ Set.range (geodesicLine hB)).Nonempty) :
    crossCoordsHomeo hA hB hne hint (0, 0) ∈
      Set.range (geodesicLine hA) ∩ Set.range (geodesicLine hB) :=
  ⟨(mem_range_geodesicLine_iff hA _).mpr (geodesicCoordR_crossCoordsHomeo_left hne hint (0, 0)),
    (mem_range_geodesicLine_iff hB _).mpr (geodesicCoordR_crossCoordsHomeo_right hne hint (0, 0))⟩

theorem crossCoordsHomeo_swap {hA hB : PSL(2, ℝ)}
    (hne : Set.range (geodesicLine hA) ≠ Set.range (geodesicLine hB))
    (hint : (Set.range (geodesicLine hA) ∩ Set.range (geodesicLine hB)).Nonempty)
    (r ρ : ℝ) :
    crossCoordsHomeo hB hA hne.symm (Set.inter_comm _ _ ▸ hint) (ρ, r) =
      crossCoordsHomeo hA hB hne hint (r, ρ) := by
  apply (crossCoordsHomeo hA hB hne hint).symm.injective
  simp [crossCoordsHomeo_symm_apply]

theorem geodesicCoordS_crossCoordsHomeo_right {hA hB : PSL(2, ℝ)}
    (hne : Set.range (geodesicLine hA) ≠ Set.range (geodesicLine hB))
    (hint : (Set.range (geodesicLine hA) ∩ Set.range (geodesicLine hB)).Nonempty)
    (p : ℝ × ℝ) :
    geodesicCoordS hB (crossCoordsHomeo hA hB hne hint p) = Real.log (crossCoordT hA hB p) := by
  change Real.log (hB⁻¹ • (hB • (⟨⟨p.2 * crossCoordT hA hB p, crossCoordT hA hB p⟩,
    crossCoordT_pos hne hint p⟩ : ℍ))).im = Real.log (crossCoordT hA hB p)
  rw [inv_smul_smul]; rfl

/-- Canonical crossing sign of two geodesic frames `hA, hB : PSL(2, ℝ)`. -/
def crossingSign (hA hB : PSL(2, ℝ)) : Prop :=
  0 < pslAlpha (hA⁻¹ * hB)

theorem crossingSign_swap {hA hB : PSL(2, ℝ)}
    (hne : Set.range (geodesicLine hA) ≠ Set.range (geodesicLine hB))
    (hint : (Set.range (geodesicLine hA) ∩ Set.range (geodesicLine hB)).Nonempty) :
    crossingSign hB hA ↔ ¬ crossingSign hA hB := by
  have hneg := pslAlpha_mul_inv_neg hne hint
  dsimp only [crossingSign]
  constructor
  · intro hpos hposA; nlinarith
  · intro hnot
    push Not at hnot
    by_contra hle
    push Not at hle
    nlinarith

theorem crossingSign_mul_left (δ hA hB : PSL(2, ℝ)) :
    crossingSign (δ * hA) (δ * hB) ↔ crossingSign hA hB := by
  dsimp only [crossingSign]
  have heq : (δ * hA)⁻¹ * (δ * hB) = hA⁻¹ * hB := by group
  rw [heq]

theorem crossingSign_mul_dilation_left (hA hB : PSL(2, ℝ)) (t : ℝ) :
    crossingSign (hA * ((dilation t : SL(2, ℝ)) : PSL(2, ℝ))) hB ↔ crossingSign hA hB := by
  dsimp only [crossingSign]
  obtain ⟨A, hAeq⟩ := QuotientGroup.mk_surjective (hA⁻¹ * hB)
  have h1 : (hA * ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)))⁻¹ * hB =
      (((dilation (-t) : SL(2, ℝ)) * A : SL(2, ℝ)) : PSL(2, ℝ)) := by
    rw [mul_inv_rev, mul_assoc, ← hAeq, ← QuotientGroup.mk_inv,
      Matrix.SpecialLinearGroup.dilation_inv, QuotientGroup.mk_mul]
  rw [h1, ← hAeq, pslAlpha_mk, pslAlpha_mk]
  have h00 : ((dilation (-t) : SL(2, ℝ)) * A) 0 0 = Real.exp (-t / 2) * A 0 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : ((dilation (-t) : SL(2, ℝ)) * A) 1 0 = Real.exp (t / 2) * A 1 0 := by
    have h : ((dilation (-t) : SL(2, ℝ)) * A) 1 0 = Real.exp (-(-t / 2)) * A 1 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hneg : -(-t / 2) = t / 2 := by ring
    rw [h, hneg]
  rw [h00, h10]
  have hexp : Real.exp (-t / 2) * Real.exp (t / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hprod : Real.exp (-t / 2) * A 0 0 * (Real.exp (t / 2) * A 1 0) = A 0 0 * A 1 0 := by
    calc Real.exp (-t / 2) * A 0 0 * (Real.exp (t / 2) * A 1 0) =
          (Real.exp (-t / 2) * Real.exp (t / 2)) * (A 0 0 * A 1 0) := by ring
      _ = A 0 0 * A 1 0 := by rw [hexp, one_mul]
  rw [hprod]

theorem crossingSign_mul_dilation_right (hA hB : PSL(2, ℝ)) (u : ℝ) :
    crossingSign hA (hB * ((dilation u : SL(2, ℝ)) : PSL(2, ℝ))) ↔ crossingSign hA hB := by
  dsimp only [crossingSign]
  obtain ⟨A, hAeq⟩ := QuotientGroup.mk_surjective (hA⁻¹ * hB)
  have h1 : hA⁻¹ * (hB * ((dilation u : SL(2, ℝ)) : PSL(2, ℝ))) =
      ((A * (dilation u : SL(2, ℝ)) : SL(2, ℝ)) : PSL(2, ℝ)) := by
    rw [← mul_assoc, ← hAeq, QuotientGroup.mk_mul]
  rw [h1, ← hAeq, pslAlpha_mk, pslAlpha_mk]
  have h00 : (A * (dilation u : SL(2, ℝ))) 0 0 = A 0 0 * Real.exp (u / 2) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : (A * (dilation u : SL(2, ℝ))) 1 0 = A 1 0 * Real.exp (u / 2) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [h00, h10]
  have hhexp : 0 < Real.exp (u / 2) * Real.exp (u / 2) :=
    mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hprod : A 0 0 * Real.exp (u / 2) * (A 1 0 * Real.exp (u / 2)) =
      (Real.exp (u / 2) * Real.exp (u / 2)) * (A 0 0 * A 1 0) := by ring
  rw [hprod]
  exact mul_pos_iff_of_pos_left hhexp

theorem strictMono_geodesicCoordS_right_of_crossingSign {hA hB : PSL(2, ℝ)}
    (hne : Set.range (geodesicLine hA) ≠ Set.range (geodesicLine hB))
    (hint : (Set.range (geodesicLine hA) ∩ Set.range (geodesicLine hB)).Nonempty)
    (hpos : crossingSign hA hB) (ρ : ℝ) :
    StrictMono (fun r : ℝ ↦ geodesicCoordS hB (crossCoordsHomeo hA hB hne hint (r, ρ))) := by
  intro r₁ r₂ hlt
  dsimp only
  rw [geodesicCoordS_crossCoordsHomeo_right, geodesicCoordS_crossCoordsHomeo_right]
  refine Real.log_lt_log (crossCoordT_pos hne hint _) ?_
  obtain ⟨halph_ne, hmul_neg⟩ := pslAlpha_ne_zero_and_mul_pslGamma_neg hne hint
  dsimp only [crossCoordT]
  have hs : (if 0 < pslAlpha (hA⁻¹ * hB) then (1 : ℝ) else -1) = 1 := by
    split_ifs with hp
    · rfl
    · exact absurd hpos hp
  simp only [hs, one_mul]
  have hden : 0 < 2 * |pslAlpha (hA⁻¹ * hB)| * (ρ ^ 2 + 1) := by
    have h1 : 0 < |pslAlpha (hA⁻¹ * hB)| := abs_pos.mpr halph_ne
    have h2 : 0 < ρ ^ 2 + 1 := by positivity
    positivity
  have hC : 0 < 4 * -(pslAlpha (hA⁻¹ * hB) * pslGamma (hA⁻¹ * hB)) * (ρ ^ 2 + 1) := by
    have hκ : 0 < -(pslAlpha (hA⁻¹ * hB) * pslGamma (hA⁻¹ * hB)) := neg_pos.mpr hmul_neg
    have h2 : 0 < ρ ^ 2 + 1 := by positivity
    positivity
  exact div_lt_div_of_pos_right (quad_root_strictMono hC (by linarith)) hden

theorem strictAnti_geodesicCoordS_right_of_not_crossingSign {hA hB : PSL(2, ℝ)}
    (hne : Set.range (geodesicLine hA) ≠ Set.range (geodesicLine hB))
    (hint : (Set.range (geodesicLine hA) ∩ Set.range (geodesicLine hB)).Nonempty)
    (hneg : ¬ crossingSign hA hB) (ρ : ℝ) :
    StrictAnti (fun r : ℝ ↦ geodesicCoordS hB (crossCoordsHomeo hA hB hne hint (r, ρ))) := by
  intro r₁ r₂ hlt
  dsimp only
  rw [geodesicCoordS_crossCoordsHomeo_right, geodesicCoordS_crossCoordsHomeo_right]
  refine Real.log_lt_log (crossCoordT_pos hne hint _) ?_
  obtain ⟨halph_ne, hmul_neg⟩ := pslAlpha_ne_zero_and_mul_pslGamma_neg hne hint
  dsimp only [crossCoordT]
  have hs : (if 0 < pslAlpha (hA⁻¹ * hB) then (1 : ℝ) else -1) = -1 := by
    split_ifs with hp
    · exact absurd hp hneg
    · rfl
  simp only [hs, neg_one_mul]
  have hden : 0 < 2 * |pslAlpha (hA⁻¹ * hB)| * (ρ ^ 2 + 1) := by
    have h1 : 0 < |pslAlpha (hA⁻¹ * hB)| := abs_pos.mpr halph_ne
    have h2 : 0 < ρ ^ 2 + 1 := by positivity
    positivity
  have hC : 0 < 4 * -(pslAlpha (hA⁻¹ * hB) * pslGamma (hA⁻¹ * hB)) * (ρ ^ 2 + 1) := by
    have hκ : 0 < -(pslAlpha (hA⁻¹ * hB) * pslGamma (hA⁻¹ * hB)) := neg_pos.mpr hmul_neg
    have h2 : 0 < ρ ^ 2 + 1 := by positivity
    positivity
  have hsq1 : (r₁ - pslBeta (hA⁻¹ * hB) * ρ) ^ 2 =
      (-(r₁ - pslBeta (hA⁻¹ * hB) * ρ)) ^ 2 := by ring
  have hsq2 : (r₂ - pslBeta (hA⁻¹ * hB) * ρ) ^ 2 =
      (-(r₂ - pslBeta (hA⁻¹ * hB) * ρ)) ^ 2 := by ring
  rw [hsq1, hsq2]
  exact div_lt_div_of_pos_right (quad_root_strictMono hC (by linarith)) hden

theorem strictAnti_geodesicCoordS_left_of_crossingSign {hA hB : PSL(2, ℝ)}
    (hne : Set.range (geodesicLine hA) ≠ Set.range (geodesicLine hB))
    (hint : (Set.range (geodesicLine hA) ∩ Set.range (geodesicLine hB)).Nonempty)
    (hpos : crossingSign hA hB) (r : ℝ) :
    StrictAnti (fun ρ : ℝ ↦ geodesicCoordS hA (crossCoordsHomeo hA hB hne hint (r, ρ))) := by
  intro ρ₁ ρ₂ hlt
  dsimp only
  rw [← crossCoordsHomeo_swap hne hint r ρ₁, ← crossCoordsHomeo_swap hne hint r ρ₂]
  have hnot : ¬ crossingSign hB hA := fun h ↦ (crossingSign_swap hne hint).mp h hpos
  exact strictAnti_geodesicCoordS_right_of_not_crossingSign hne.symm (Set.inter_comm _ _ ▸ hint)
    hnot r hlt

theorem strictMono_geodesicCoordS_left_of_not_crossingSign {hA hB : PSL(2, ℝ)}
    (hne : Set.range (geodesicLine hA) ≠ Set.range (geodesicLine hB))
    (hint : (Set.range (geodesicLine hA) ∩ Set.range (geodesicLine hB)).Nonempty)
    (hneg : ¬ crossingSign hA hB) (r : ℝ) :
    StrictMono (fun ρ : ℝ ↦ geodesicCoordS hA (crossCoordsHomeo hA hB hne hint (r, ρ))) := by
  intro ρ₁ ρ₂ hlt
  dsimp only
  rw [← crossCoordsHomeo_swap hne hint r ρ₁, ← crossCoordsHomeo_swap hne hint r ρ₂]
  have hpos : crossingSign hB hA := (crossingSign_swap hne hint).mpr hneg
  exact strictMono_geodesicCoordS_right_of_crossingSign hne.symm (Set.inter_comm _ _ ▸ hint)
    hpos r hlt

end GlobalCrossCoords

/-! ### Section 2: Exact Collar Crossing Boxes and Deck-Element Nontriviality -/

section CollarCrossingBoxes

/-- Open tubular `ε`-collar around a closed geodesic on `HyperbolicSurface g hg`, defined as the
projection of `{z : ℍ | |geodesicCoordR h z| < ε}`. -/
def geodesicCollarSet {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (ε : ℝ) :
    Set (HyperbolicSurface g hg) :=
  hyperbolicSurfaceProj g hg ''
    {z : ℍ | |geodesicCoordR (hyperbolicAxisFrame g hg γ hγ hne) z| < ε}

theorem geodesicCollarSet_eq_annularCoverProj {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (ε : ℝ) :
    geodesicCollarSet hg hγ hne ε =
      annularCoverProj hg γ hγ hne ''
        ((annularCoverHomeo hg γ hγ hne) ⁻¹' (Set.univ ×ˢ Set.Ioo (-ε) ε)) := by
  ext x; simp only [geodesicCollarSet, Set.mem_image, Set.mem_preimage, Set.mem_prod,
    Set.mem_univ, Set.mem_Ioo, true_and]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨annularCoverQuot hg γ hγ hne z, ?_, rfl⟩
    rw [annularCoverHomeo_apply_geodesicCoord]
    exact abs_lt.mp hz
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨z, rfl⟩ := Quotient.exists_rep a
    change -ε < (annularCoverHomeo hg γ hγ hne (annularCoverQuot hg γ hγ hne z)).2 ∧
      (annularCoverHomeo hg γ hγ hne (annularCoverQuot hg γ hγ hne z)).2 < ε at ha
    rw [annularCoverHomeo_apply_geodesicCoord] at ha
    exact ⟨z, abs_lt.mpr ha, rfl⟩

theorem isOpen_geodesicCollarSet {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (ε : ℝ) :
    IsOpen (geodesicCollarSet hg hγ hne ε) := by
  rw [geodesicCollarSet_eq_annularCoverProj]
  exact (isCoveringMap_annularCoverProj hg hγ hne).isOpenMap _
    ((isOpen_univ.prod isOpen_Ioo).preimage (annularCoverHomeo hg γ hγ hne).continuous)

theorem closedGeodesicSet_subset_geodesicCollarSet {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    closedGeodesicSet hg γ hγ hne ⊆ geodesicCollarSet hg hγ hne ε := by
  rw [closedGeodesicSet_eq_image_hyperbolicAxis]
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨z, ?_, rfl⟩
  have hr0 : geodesicCoordR (hyperbolicAxisFrame g hg γ hγ hne) z = 0 :=
    (mem_range_geodesicLine_iff _ z).mp hz
  change |geodesicCoordR (hyperbolicAxisFrame g hg γ hγ hne) z| < ε
  rw [hr0, abs_zero]; exact hε

theorem exists_geodesicCollarSet_subset_of_isOpen {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1)
    {U : Set (HyperbolicSurface g hg)} (hU : IsOpen U)
    (hGU : closedGeodesicSet hg γ hγ hne ⊆ U) :
    ∃ ε > 0, geodesicCollarSet hg hγ hne ε ⊆ U := by
  let pe : Circle × ℝ → HyperbolicSurface g hg :=
    annularCoverProj hg γ hγ hne ∘ (annularCoverHomeo hg γ hγ hne).symm
  have hpe_cont : Continuous pe :=
    (isCoveringMap_annularCoverProj hg hγ hne).continuous.comp
      (annularCoverHomeo hg γ hγ hne).symm.continuous
  have hpre_open : IsOpen (pe ⁻¹' U) := hU.preimage hpe_cont
  have hcore_sub : Set.univ ×ˢ ({(0 : ℝ)} : Set ℝ) ⊆ pe ⁻¹' U := by
    rintro p hp
    have hcore := annularCoverHomeo_image_axis hg hγ hne
    rw [← hcore] at hp
    obtain ⟨a, ⟨z, hz, rfl⟩, hap⟩ := hp
    change annularCoverProj hg γ hγ hne ((annularCoverHomeo hg γ hγ hne).symm p) ∈ U
    rw [← hap, (annularCoverHomeo hg γ hγ hne).symm_apply_apply]
    exact hGU (closedGeodesicSet_eq_image_hyperbolicAxis hg hγ hne ▸ ⟨z, hz, rfl⟩)
  have htube : ∀ u : Circle, ∃ (V : Set Circle) (δ : ℝ),
      IsOpen V ∧ u ∈ V ∧ 0 < δ ∧ V ×ˢ Set.Ioo (-δ) δ ⊆ pe ⁻¹' U := by
    intro u
    obtain ⟨V, W, hVo, hWo, huV, h0W, hsub⟩ :=
      isOpen_prod_iff.mp hpre_open u 0 (hcore_sub ⟨trivial, rfl⟩)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hWo 0 h0W
    refine ⟨V, δ, hVo, huV, hδ, fun p hp ↦ hsub ⟨hp.1, hball ?_⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hp.2
  choose V δ hVo huV hδpos hVsub using htube
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hVo
    (fun u _ ↦ Set.mem_iUnion.mpr ⟨u, huV u⟩)
  by_cases hte : t.Nonempty
  · let ε := (t.image δ).min' (hte.image δ)
    have hε : 0 < ε := by
      rw [Finset.lt_min'_iff]
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨u, _, rfl⟩ := hy
      exact hδpos u
    refine ⟨ε, hε, ?_⟩
    rw [geodesicCollarSet_eq_annularCoverProj]
    rintro _ ⟨a, ha, rfl⟩
    have hu_mem : (annularCoverHomeo hg γ hγ hne a).1 ∈ ⋃ u ∈ t, V u := ht trivial
    rw [Set.mem_iUnion₂] at hu_mem
    obtain ⟨u, hut, huVu⟩ := hu_mem
    have hεle : ε ≤ δ u := Finset.min'_le _ _ (Finset.mem_image_of_mem δ hut)
    have hp_mem : annularCoverHomeo hg γ hγ hne a ∈ V u ×ˢ Set.Ioo (-(δ u)) (δ u) :=
      ⟨huVu, by linarith [ha.2.1], by linarith [ha.2.2]⟩
    have hres := hVsub u hp_mem
    change annularCoverProj hg γ hγ hne
      ((annularCoverHomeo hg γ hγ hne).symm (annularCoverHomeo hg γ hγ hne a)) ∈ U at hres
    rwa [(annularCoverHomeo hg γ hγ hne).symm_apply_apply] at hres
  · exfalso
    have heq : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hte
    have hmem : (1 : Circle) ∈ ⋃ u ∈ t, V u := ht trivial
    simp [heq] at hmem

/-- **Exact Collar Crossing Boxes**: given two distinct simple closed geodesics `A, B` on
`HyperbolicSurface g hg`, a finite indexing family `ι` of cross-coordinate lifts
`(z_i, δ_i)` covering every point of `A ∩ B`, an open neighborhood `U_avoid ⊇ A ∪ B`, and
prescribed longitudinal oscillation bounds `dA > 0`, `dB > 0`, there exist `ε > 0`, `δ > 0` such
that:
1. the `2ε`-collar of `A` and `2δ`-collar of `B` embed via `annularCoverProj` inside `U_avoid`;
2. on every closed box `[-2ε, 2ε] × [-2δ, 2δ]`, `geodesicCoordS` varies by `< dA` and `< dB`;
3. `geodesicCollarSet A (2ε) ∩ geodesicCollarSet B (2δ)` equals the exact union over `i : ι` of
   the projected open boxes `hyperbolicSurfaceProj '' (Φ_i '' ((-2ε, 2ε) × (-2δ, 2δ)))`. -/
theorem exists_collar_crossing_boxes {g : ℕ} (hg : 2 ≤ g)
    {γA γB : PSL(2, ℝ)}
    (hγA : γA ∈ hyperbolicSurfaceGroup g hg) (hneA : γA ≠ 1)
    (hprimA : IsPrimitiveHyp g hg γA)
    (hdisjA : ∀ η ∈ hyperbolicSurfaceGroup g hg,
      η • hyperbolicAxis g hg γA hγA hneA = hyperbolicAxis g hg γA hγA hneA ∨
        Disjoint (η • hyperbolicAxis g hg γA hγA hneA) (hyperbolicAxis g hg γA hγA hneA))
    (hγB : γB ∈ hyperbolicSurfaceGroup g hg) (hneB : γB ≠ 1)
    (hprimB : IsPrimitiveHyp g hg γB)
    (hdisjB : ∀ η ∈ hyperbolicSurfaceGroup g hg,
      η • hyperbolicAxis g hg γB hγB hneB = hyperbolicAxis g hg γB hγB hneB ∨
        Disjoint (η • hyperbolicAxis g hg γB hγB hneB) (hyperbolicAxis g hg γB hγB hneB))
    {ι : Type*} [Finite ι] (δB : ι → PSL(2, ℝ))
    (hδB_mem : ∀ i, δB i ∈ hyperbolicSurfaceGroup g hg)
    (hne_ax : ∀ i, Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ≠
      Set.range (geodesicLine (δB i * hyperbolicAxisFrame g hg γB hγB hneB)))
    (hint_ax : ∀ i, (Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ∩
      Set.range (geodesicLine (δB i * hyperbolicAxisFrame g hg γB hγB hneB))).Nonempty)
    (hcover : closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB ⊆
      ⋃ i : ι, Set.singleton (hyperbolicSurfaceProj g hg
        (crossCoordsHomeo (hyperbolicAxisFrame g hg γA hγA hneA)
          (δB i * hyperbolicAxisFrame g hg γB hγB hneB) (hne_ax i) (hint_ax i) (0, 0))))
    {U_avoid : Set (HyperbolicSurface g hg)} (hU_open : IsOpen U_avoid)
    (hAB_sub :
      closedGeodesicSet hg γA hγA hneA ∪ closedGeodesicSet hg γB hγB hneB ⊆ U_avoid)
    {dA dB : ℝ} (hdA : 0 < dA) (hdB : 0 < dB) :
    let hA := hyperbolicAxisFrame g hg γA hγA hneA
    let hB := hyperbolicAxisFrame g hg γB hγB hneB
    let Φ : ι → (ℝ × ℝ ≃ₜ ℍ) := fun i ↦
      crossCoordsHomeo hA (δB i * hB) (hne_ax i) (hint_ax i)
    ∃ ε > 0, ∃ δ > 0,
      Topology.IsOpenEmbedding
        (((annularCoverHomeo hg γA hγA hneA) ⁻¹'
          (Set.univ ×ˢ Set.Ioo (-(2 * ε)) (2 * ε))).domRestrict
          (annularCoverProj hg γA hγA hneA)) ∧
      Topology.IsOpenEmbedding
        (((annularCoverHomeo hg γB hγB hneB) ⁻¹'
          (Set.univ ×ˢ Set.Ioo (-(2 * δ)) (2 * δ))).domRestrict
          (annularCoverProj hg γB hγB hneB)) ∧
      geodesicCollarSet hg hγA hneA (2 * ε) ⊆ U_avoid ∧
      geodesicCollarSet hg hγB hneB (2 * δ) ⊆ U_avoid ∧
      (∀ i (p : ℝ × ℝ), |p.1| ≤ 2 * ε → |p.2| ≤ 2 * δ →
        |geodesicCoordS hA (Φ i p) - geodesicCoordS hA (Φ i (0, 0))| < dA ∧
        |geodesicCoordS (δB i * hB) (Φ i p) - geodesicCoordS (δB i * hB) (Φ i (0, 0))| < dB) ∧
      geodesicCollarSet hg hγA hneA (2 * ε) ∩ geodesicCollarSet hg hγB hneB (2 * δ) =
        ⋃ i : ι, hyperbolicSurfaceProj g hg ''
          (Φ i '' (Set.Ioo (-(2 * ε)) (2 * ε) ×ˢ Set.Ioo (-(2 * δ)) (2 * δ))) := by
  intro hA hB Φ
  obtain ⟨rA1, hrA1, hembA1⟩ := exists_geodesicCollar_openEmbedding hg hγA hneA hprimA hdisjA
  obtain ⟨rB1, hrB1, hembB1⟩ := exists_geodesicCollar_openEmbedding hg hγB hneB hprimB hdisjB
  obtain ⟨rA2, hrA2, hUA2⟩ := exists_geodesicCollarSet_subset_of_isOpen hg hγA hneA hU_open
    (Set.subset_union_left.trans hAB_sub)
  obtain ⟨rB2, hrB2, hUB2⟩ := exists_geodesicCollarSet_subset_of_isOpen hg hγB hneB hU_open
    (Set.subset_union_right.trans hAB_sub)
  -- For each `i : ι`, choose a box radius on which `sA` and `sB` oscillate by `< dA`, `< dB`.
  have hosc : ∀ i : ι, ∃ r > 0, ∀ p : ℝ × ℝ, |p.1| ≤ r → |p.2| ≤ r →
      |geodesicCoordS hA (Φ i p) - geodesicCoordS hA (Φ i (0, 0))| < dA ∧
      |geodesicCoordS (δB i * hB) (Φ i p) - geodesicCoordS (δB i * hB) (Φ i (0, 0))| < dB := by
    intro i
    have hcA : Continuous (fun p : ℝ × ℝ ↦ geodesicCoordS hA (Φ i p)) :=
      (continuous_fst.comp (geodesicCoordsHomeo hA).continuous).comp (Φ i).continuous
    have hcB : Continuous (fun p : ℝ × ℝ ↦ geodesicCoordS (δB i * hB) (Φ i p)) :=
      (continuous_fst.comp (geodesicCoordsHomeo (δB i * hB)).continuous).comp (Φ i).continuous
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.continuousAt_iff.mp hcA.continuousAt dA hdA
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.mp hcB.continuousAt dB hdB
    refine ⟨min r₁ r₂ / 2, by positivity, fun p hp1 hp2 ↦ ?_⟩
    have hlt1 : dist p (0, 0) < r₁ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      exact max_lt (lt_of_le_of_lt hp1 (by linarith [min_le_left r₁ r₂]))
        (lt_of_le_of_lt hp2 (by linarith [min_le_left r₁ r₂]))
    have hlt2 : dist p (0, 0) < r₂ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      exact max_lt (lt_of_le_of_lt hp1 (by linarith [min_le_right r₁ r₂]))
        (lt_of_le_of_lt hp2 (by linarith [min_le_right r₁ r₂]))
    exact ⟨by simpa [Real.dist_eq] using hball₁ hlt1,
      by simpa [Real.dist_eq] using hball₂ hlt2⟩
  choose rOsc hrOsc_pos hrOsc using hosc
  let S : Finset ℝ := (Set.finite_range rOsc).toFinset
  let rOscMin : ℝ := if hS : S.Nonempty then S.min' hS else 1
  have hrOscMin_pos : 0 < rOscMin := by
    dsimp only [rOscMin]
    split_ifs with hS
    · rw [Finset.lt_min'_iff]
      intro y hy
      rw [Set.Finite.mem_toFinset] at hy
      obtain ⟨i, rfl⟩ := hy
      exact hrOsc_pos i
    · norm_num
  have hrOscMin_le : ∀ i : ι, rOscMin ≤ rOsc i := fun i ↦ by
    have hmem : rOsc i ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨i, rfl⟩
    have hS : S.Nonempty := ⟨rOsc i, hmem⟩
    dsimp only [rOscMin]
    simp only [hS, ↓reduceDIte]
    exact Finset.min'_le S (rOsc i) hmem
  let rA0 : ℝ := min (min rA1 rA2) rOscMin
  let rB0 : ℝ := min (min rB1 rB2) rOscMin
  have hrA0 : 0 < rA0 := lt_min (lt_min hrA1 hrA2) hrOscMin_pos
  have hrB0 : 0 < rB0 := lt_min (lt_min hrB1 hrB2) hrOscMin_pos
  -- Open neighborhood `W₀` of `A ∩ B` given by the union of the `(rA0, rB0)` crossing boxes.
  let W₀ : Set (HyperbolicSurface g hg) :=
    ⋃ i : ι, hyperbolicSurfaceProj g hg '' (Φ i '' (Set.Ioo (-rA0) rA0 ×ˢ Set.Ioo (-rB0) rB0))
  have hW₀_open : IsOpen W₀ := isOpen_iUnion fun i ↦
    (isCoveringMap_hyperbolicSurfaceProj g hg).isOpenMap _
      ((Φ i).isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo))
  have hAB_inter_W₀ :
      closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB ⊆ W₀ := by
    intro x hx
    have hmem := hcover hx
    rw [Set.mem_iUnion] at hmem ⊢
    obtain ⟨i, hi⟩ := hmem
    have hxeq : x = hyperbolicSurfaceProj g hg (Φ i (0, 0)) := Set.mem_singleton_iff.mp hi
    refine ⟨i, Φ i (0, 0),
      ⟨(0, 0), ⟨⟨by linarith, hrA0⟩, ⟨by linarith, hrB0⟩⟩, rfl⟩, hxeq.symm⟩
  -- Separate compact disjoint `A \ W₀` and `B \ W₀` in compact Hausdorff `HyperbolicSurface`.
  have hA_comp : IsCompact (closedGeodesicSet hg γA hγA hneA) := by
    rw [closedGeodesicSet_eq_range]
    exact isCompact_range (closedGeodesicMap hg γA hγA hneA).continuous
  have hB_comp : IsCompact (closedGeodesicSet hg γB hγB hneB) := by
    rw [closedGeodesicSet_eq_range]
    exact isCompact_range (closedGeodesicMap hg γB hγB hneB).continuous
  have hKA_cl : IsClosed (closedGeodesicSet hg γA hγA hneA \ W₀) :=
    hA_comp.isClosed.sdiff hW₀_open
  have hKB_cl : IsClosed (closedGeodesicSet hg γB hγB hneB \ W₀) :=
    hB_comp.isClosed.sdiff hW₀_open
  have hK_disj : Disjoint (closedGeodesicSet hg γA hγA hneA \ W₀)
      (closedGeodesicSet hg γB hγB hneB \ W₀) :=
    Set.disjoint_left.mpr fun x hxA hxB ↦ hxA.2 (hAB_inter_W₀ ⟨hxA.1, hxB.1⟩)
  obtain ⟨VA, VB, hVA_open, hVB_open, hKA_sub, hKB_sub, hV_disj⟩ :=
    normal_separation hKA_cl hKB_cl hK_disj
  have hA_sub_VW : closedGeodesicSet hg γA hγA hneA ⊆ VA ∪ W₀ := fun x hx ↦ by
    by_cases hw : x ∈ W₀
    · exact Or.inr hw
    · exact Or.inl (hKA_sub ⟨hx, hw⟩)
  have hB_sub_VW : closedGeodesicSet hg γB hγB hneB ⊆ VB ∪ W₀ := fun x hx ↦ by
    by_cases hw : x ∈ W₀
    · exact Or.inr hw
    · exact Or.inl (hKB_sub ⟨hx, hw⟩)
  obtain ⟨rA3, hrA3, hUA3⟩ :=
    exists_geodesicCollarSet_subset_of_isOpen hg hγA hneA (hVA_open.union hW₀_open) hA_sub_VW
  obtain ⟨rB3, hrB3, hUB3⟩ :=
    exists_geodesicCollarSet_subset_of_isOpen hg hγB hneB (hVB_open.union hW₀_open) hB_sub_VW
  let ε := min rA0 rA3 / 2
  let δ := min rB0 rB3 / 2
  have hε : 0 < ε := by positivity
  have hδ : 0 < δ := by positivity
  have h2ε_le0 : 2 * ε ≤ rA0 := by dsimp only [ε]; linarith [min_le_left rA0 rA3]
  have h2ε_le3 : 2 * ε ≤ rA3 := by dsimp only [ε]; linarith [min_le_right rA0 rA3]
  have h2δ_le0 : 2 * δ ≤ rB0 := by dsimp only [δ]; linarith [min_le_left rB0 rB3]
  have h2δ_le3 : 2 * δ ≤ rB3 := by dsimp only [δ]; linarith [min_le_right rB0 rB3]
  have h2ε_le1 : 2 * ε ≤ rA1 := h2ε_le0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2ε_le2 : 2 * ε ≤ rA2 := h2ε_le0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h2δ_le1 : 2 * δ ≤ rB1 := h2δ_le0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2δ_le2 : 2 * δ ≤ rB2 := h2δ_le0.trans ((min_le_left _ _).trans (min_le_right _ _))
  -- Open embeddings on the shrunk collars follow from restriction of `hembA1`, `hembB1`.
  have hembA : Topology.IsOpenEmbedding
      (((annularCoverHomeo hg γA hγA hneA) ⁻¹'
        (Set.univ ×ˢ Set.Ioo (-(2 * ε)) (2 * ε))).domRestrict
        (annularCoverProj hg γA hγA hneA)) := by
    refine isOpenEmbedding_restrict_of_isLocalHomeomorph_injOn
      (isCoveringMap_annularCoverProj hg hγA hneA).isLocalHomeomorph
      ((isOpen_univ.prod isOpen_Ioo).preimage (annularCoverHomeo hg γA hγA hneA).continuous) ?_
    intro a₁ ha₁ a₂ ha₂ hab
    have h1 : a₁ ∈ (annularCoverHomeo hg γA hγA hneA) ⁻¹'
        (Set.univ ×ˢ Set.Ioo (-rA1) rA1) :=
      ⟨trivial, by linarith [ha₁.2.1], by linarith [ha₁.2.2]⟩
    have h2 : a₂ ∈ (annularCoverHomeo hg γA hγA hneA) ⁻¹'
        (Set.univ ×ˢ Set.Ioo (-rA1) rA1) :=
      ⟨trivial, by linarith [ha₂.2.1], by linarith [ha₂.2.2]⟩
    exact congrArg Subtype.val
      (hembA1.injective (a₁ := ⟨a₁, h1⟩) (a₂ := ⟨a₂, h2⟩) hab)
  have hembB : Topology.IsOpenEmbedding
      (((annularCoverHomeo hg γB hγB hneB) ⁻¹'
        (Set.univ ×ˢ Set.Ioo (-(2 * δ)) (2 * δ))).domRestrict
        (annularCoverProj hg γB hγB hneB)) := by
    refine isOpenEmbedding_restrict_of_isLocalHomeomorph_injOn
      (isCoveringMap_annularCoverProj hg hγB hneB).isLocalHomeomorph
      ((isOpen_univ.prod isOpen_Ioo).preimage (annularCoverHomeo hg γB hγB hneB).continuous) ?_
    intro a₁ ha₁ a₂ ha₂ hab
    have h1 : a₁ ∈ (annularCoverHomeo hg γB hγB hneB) ⁻¹'
        (Set.univ ×ˢ Set.Ioo (-rB1) rB1) :=
      ⟨trivial, by linarith [ha₁.2.1], by linarith [ha₁.2.2]⟩
    have h2 : a₂ ∈ (annularCoverHomeo hg γB hγB hneB) ⁻¹'
        (Set.univ ×ˢ Set.Ioo (-rB1) rB1) :=
      ⟨trivial, by linarith [ha₂.2.1], by linarith [ha₂.2.2]⟩
    exact congrArg Subtype.val
      (hembB1.injective (a₁ := ⟨a₁, h1⟩) (a₂ := ⟨a₂, h2⟩) hab)
  refine ⟨ε, hε, δ, hδ, hembA, hembB, ?_, ?_, ?_, ?_⟩
  · exact (Set.image_mono fun z hz ↦ lt_of_lt_of_le hz h2ε_le2).trans hUA2
  · exact (Set.image_mono fun z hz ↦ lt_of_lt_of_le hz h2δ_le2).trans hUB2
  · intro i p hp1 hp2
    exact hrOsc i p (hp1.trans (h2ε_le0.trans ((min_le_right _ _).trans (hrOscMin_le i))))
      (hp2.trans (h2δ_le0.trans ((min_le_right _ _).trans (hrOscMin_le i))))
  · ext x; constructor
    · rintro ⟨hxA, hxB⟩
      have hxVA : x ∈ VA ∪ W₀ :=
        hUA3 (Set.image_mono (fun z hz ↦ lt_of_lt_of_le hz h2ε_le3) hxA)
      have hxVB : x ∈ VB ∪ W₀ :=
        hUB3 (Set.image_mono (fun z hz ↦ lt_of_lt_of_le hz h2δ_le3) hxB)
      have hxW₀ : x ∈ W₀ := by
        rcases hxVA with h1 | h1
        · rcases hxVB with h2 | h2
          · exact absurd h2 (Set.disjoint_left.mp hV_disj h1)
          · exact h2
        · exact h1
      rw [Set.mem_iUnion] at hxW₀ ⊢
      obtain ⟨i, z, ⟨p, hp, rfl⟩, rfl⟩ := hxW₀
      refine ⟨i, Φ i p, ⟨p, ⟨?_, ?_⟩, rfl⟩, rfl⟩
      · -- By injectivity of `pA` on the `rA1`-collar, `|p.1| < 2 * ε`.
        obtain ⟨zA, hzA, hzA_eq⟩ := hxA
        have ha1 : annularCoverQuot hg γA hγA hneA (Φ i p) ∈
            (annularCoverHomeo hg γA hγA hneA) ⁻¹' (Set.univ ×ˢ Set.Ioo (-rA1) rA1) := by
          refine ⟨trivial, ?_⟩
          rw [annularCoverHomeo_apply_geodesicCoord, geodesicCoordR_crossCoordsHomeo_left]
          have hr01 : rA0 ≤ rA1 := (min_le_left _ _).trans (min_le_left _ _)
          exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
        have ha2 : annularCoverQuot hg γA hγA hneA zA ∈
            (annularCoverHomeo hg γA hγA hneA) ⁻¹' (Set.univ ×ˢ Set.Ioo (-rA1) rA1) := by
          refine ⟨trivial, ?_⟩
          rw [annularCoverHomeo_apply_geodesicCoord]
          exact abs_lt.mp (lt_of_lt_of_le hzA h2ε_le1)
        have hqeq : annularCoverQuot hg γA hγA hneA (Φ i p) =
            annularCoverQuot hg γA hγA hneA zA :=
          congrArg Subtype.val (hembA1.injective
            (a₁ := ⟨annularCoverQuot hg γA hγA hneA (Φ i p), ha1⟩)
            (a₂ := ⟨annularCoverQuot hg γA hγA hneA zA, ha2⟩) hzA_eq.symm)
        have hr_eq : p.1 = geodesicCoordR hA zA := by
          have h1 := congrArg (fun a ↦ (annularCoverHomeo hg γA hγA hneA a).2) hqeq
          rw [annularCoverHomeo_apply_geodesicCoord, annularCoverHomeo_apply_geodesicCoord,
            geodesicCoordR_crossCoordsHomeo_left] at h1
          exact h1
        rw [hr_eq]; exact abs_lt.mp hzA
      · -- By injectivity of `pB` on the `rB1`-collar, `|p.2| < 2 * δ`.
        obtain ⟨zB, hzB, hzB_eq⟩ := hxB
        set wB : ℍ := (δB i)⁻¹ • Φ i p
        have hproj_wB : hyperbolicSurfaceProj g hg wB = hyperbolicSurfaceProj g hg (Φ i p) :=
          hyperbolicSurfaceProj_smul g hg ⟨(δB i)⁻¹, Subgroup.inv_mem _ (hδB_mem i)⟩ (Φ i p)
        have hr_wB : geodesicCoordR hB wB = p.2 := by
          have h1 : geodesicCoordR (δB i * hB) (δB i • wB) = geodesicCoordR hB wB :=
            geodesicCoordR_mul_smul (δB i) hB wB
          rw [smul_inv_smul, geodesicCoordR_crossCoordsHomeo_right] at h1
          exact h1.symm
        have hb1 : annularCoverQuot hg γB hγB hneB wB ∈
            (annularCoverHomeo hg γB hγB hneB) ⁻¹' (Set.univ ×ˢ Set.Ioo (-rB1) rB1) := by
          refine ⟨trivial, ?_⟩
          rw [annularCoverHomeo_apply_geodesicCoord, hr_wB]
          have hr01 : rB0 ≤ rB1 := (min_le_left _ _).trans (min_le_left _ _)
          exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
        have hb2 : annularCoverQuot hg γB hγB hneB zB ∈
            (annularCoverHomeo hg γB hγB hneB) ⁻¹' (Set.univ ×ˢ Set.Ioo (-rB1) rB1) := by
          refine ⟨trivial, ?_⟩
          rw [annularCoverHomeo_apply_geodesicCoord]
          exact abs_lt.mp (lt_of_lt_of_le hzB h2δ_le1)
        have hqeq : annularCoverQuot hg γB hγB hneB wB =
            annularCoverQuot hg γB hγB hneB zB :=
          congrArg Subtype.val (hembB1.injective
            (a₁ := ⟨annularCoverQuot hg γB hγB hneB wB, hb1⟩)
            (a₂ := ⟨annularCoverQuot hg γB hγB hneB zB, hb2⟩)
            (hproj_wB.trans hzB_eq.symm))
        have hr_eq : p.2 = geodesicCoordR hB zB := by
          have h1 := congrArg (fun a ↦ (annularCoverHomeo hg γB hγB hneB a).2) hqeq
          rw [annularCoverHomeo_apply_geodesicCoord, annularCoverHomeo_apply_geodesicCoord,
            hr_wB] at h1
          exact h1
        rw [hr_eq]; exact abs_lt.mp hzB
    · intro hx
      rw [Set.mem_iUnion] at hx
      obtain ⟨i, z, ⟨p, hp, rfl⟩, rfl⟩ := hx
      constructor
      · refine ⟨Φ i p, ?_, rfl⟩
        change |geodesicCoordR hA (Φ i p)| < 2 * ε
        rw [geodesicCoordR_crossCoordsHomeo_left]
        exact abs_lt.mpr hp.1
      · refine ⟨(δB i)⁻¹ • Φ i p, ?_, ?_⟩
        · change |geodesicCoordR hB ((δB i)⁻¹ • Φ i p)| < 2 * δ
          have h1 := geodesicCoordR_mul_smul (δB i) hB ((δB i)⁻¹ • Φ i p)
          rw [smul_inv_smul, geodesicCoordR_crossCoordsHomeo_right] at h1
          rw [← h1]; exact abs_lt.mpr hp.2
        · exact hyperbolicSurfaceProj_smul g hg ⟨(δB i)⁻¹, Subgroup.inv_mem _ (hδB_mem i)⟩ (Φ i p)

/-- Two nontrivial hyperbolic deck transformations with distinct axes do not commute. -/
theorem commutator_ne_one_of_distinct_axes {g : ℕ} (hg : 2 ≤ g) {γA γB : PSL(2, ℝ)}
    (hγA : γA ∈ hyperbolicSurfaceGroup g hg) (hneA : γA ≠ 1)
    (hγB : γB ∈ hyperbolicSurfaceGroup g hg) (hneB : γB ≠ 1)
    (hne_ax : hyperbolicAxis g hg γA hγA hneA ≠ hyperbolicAxis g hg γB hγB hneB) :
    γA * γB * γA⁻¹ * γB⁻¹ ≠ 1 := by
  intro hcomm
  have hAB : γA * γB = γB * γA := by
    calc γA * γB = (γA * γB * γA⁻¹ * γB⁻¹) * (γB * γA) := by group
      _ = 1 * (γB * γA) := by rw [hcomm]
      _ = γB * γA := one_mul _
  have hinvA : γA • (γB • hyperbolicAxis g hg γA hγA hneA) =
      γB • hyperbolicAxis g hg γA hγA hneA := by
    rw [← mul_smul, hAB, mul_smul, smul_hyperbolicAxis_self]
  have hsmul_rng : γB • hyperbolicAxis g hg γA hγA hneA =
      Set.range (geodesicLine (γB * hyperbolicAxisFrame g hg γA hγA hneA)) := by
    rw [hyperbolicAxis_def]
    ext z; simp only [Set.mem_smul_set, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, (smul_geodesicLine γB _ t).symm⟩
    · rintro ⟨t, ht⟩
      refine ⟨geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA) t, ⟨t, rfl⟩, ?_⟩
      rw [← smul_geodesicLine γB _ t] at ht
      exact ht
  rw [hsmul_rng] at hinvA
  have hBA : γB • hyperbolicAxis g hg γA hγA hneA = hyperbolicAxis g hg γA hγA hneA := by
    rw [hsmul_rng]; exact hyperbolicAxis_eq_of_smul_eq hg hγA hneA hinvA
  exact hne_ax (hyperbolicAxis_eq_of_smul_eq hg hγB hneB hBA)

/-- If a geodesic `LA` meets two lifts `LB₁, LB₂` at distinct points `z₁ ≠ z₂`, then any
deck transformation `η` sending `LB₁` to `LB₂` is nontrivial (`η ≠ 1`). -/
theorem deck_ne_one_of_two_crossings {hA hB₁ hB₂ : PSL(2, ℝ)}
    (hne₁ : Set.range (geodesicLine hA) ≠ Set.range (geodesicLine hB₁))
    {z₁ z₂ : ℍ}
    (hz₁ : z₁ ∈ Set.range (geodesicLine hA) ∩ Set.range (geodesicLine hB₁))
    (hz₂ : z₂ ∈ Set.range (geodesicLine hA) ∩ Set.range (geodesicLine hB₂))
    (hne_z : z₁ ≠ z₂) {η : PSL(2, ℝ)}
    (hη : η • Set.range (geodesicLine hB₁) = Set.range (geodesicLine hB₂)) :
    η ≠ 1 := by
  intro h1
  rw [h1, one_smul] at hη
  rw [← hη] at hz₂
  exact hne_z (geodesicLine_inter_subsingleton hne₁ hz₁ hz₂)

end CollarCrossingBoxes

end TopologicalSpace
