/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PaperLib.AlgebraicGeometry.Cohomology.KodairaVanishing
public import PaperLib.Analysis.SeveralComplexVariables.MixedPartialDeriv
public import PaperLib.Analysis.SeveralComplexVariables.OhsawaTakegoshi.BlockiWeight
public import PaperLib.Analysis.SeveralComplexVariables.OhsawaTakegoshi.PshSmoothing
public import PaperLib.Analysis.SeveralComplexVariables.OhsawaTakegoshi.SharpExtension
public import PaperLib.Analysis.SeveralComplexVariables.OhsawaTakegoshi.TwistedHormander
public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexHormander
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PaperLib.Analysis.SeveralComplexVariablesDbar.BargmannExtension
import PaperLib.Geometry.BoundedSymmetricDomain.BergmanKernel
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.QuadraticLeviForm
/-!
# $L^2$-Norm-Controlled Holomorphic Jet Extension from Log-Canonical Centers
Establishes $L^2$- and Bergman sup-norm-controlled holomorphic jet extension from smooth
log-canonical centers $Z \subset \Omega \subseteq \mathbb{C}^d$ under positive curvature
$i\Theta(L) + i\partial\bar\partial\varphi \ge \varepsilon\omega$ (Ohsawa–Takegoshi 1987;
Błocki 2013; Demailly 1992, 1993; Kawamata 1982; Esnault–Viehweg 1992; Kollár 1997, 2007).
-/
public section
noncomputable section
open AlgebraicGeometry CategoryTheory Complex ComplexConjugate Filter Finset MeasureTheory
  Metric PaperLib.SeveralComplexVariables Set TauCeti TauCeti.AlgebraicGeometry
open PaperLib.Analysis.SeveralComplexVariablesDbar (bargmannFockWeight bargmannFockWeight_def
  contDiff_bargmannFockWeight re_leviForm_bargmannFockWeight_self)
open scoped ContDiff ENNReal NNReal Topology
namespace PaperLib.AlgebraicGeometry.Positivity.ComplexVanishing
/-! ### 1. Data-Only Jet Extension Parameters, Monotonicity, and Composition Bounds -/
/-- Data-only parameters for $L^2$-controlled holomorphic jet extension (`0` `Prop` fields). -/
@[ext] structure LogCanonicalJetEstimate where
  /-- Ambient complex dimension `d`. -/
  d : ℕ
  /-- Prescribed normal holomorphic jet order `ord`. -/
  ord : ℕ
  /-- Strict curvature lower bound `curvPos` (`ε > 0` in `iΘ(L) + i∂∂̄φ ≥ εω`). -/
  curvPos : ℝ
  /-- Explicit Ohsawa–Takegoshi / Demailly weighted `L²` extension constant. -/
  cL2 : ℝ
  /-- Explicit Bergman / mean-value sup-norm constant on interior balls. -/
  cSup : ℝ

/-- Canonical alias exposing the public interface name `LogCanonicalJetDatum`. -/
abbrev LogCanonicalJetDatum := LogCanonicalJetEstimate

/-- Explicit Ohsawa–Takegoshi / Demailly weighted $L^2$ extension constant. -/
@[expose] def demaillyL2Const (d ord : ℕ) (curvPos ρ R : ℝ) : ℝ :=
  2 + 16 / (curvPos * ρ ^ 2) * (2 * R / ρ) ^ (2 * (d + ord + 1))

/-- Explicit Bergman sup-norm constant `exp Mφ / (π * δSup ^ 2) ^ d * cL2`. -/
@[expose] def bergmanSupConst (d : ℕ) (cL2 δSup Mφ : ℝ) : ℝ :=
  Real.exp Mφ / (Real.pi * δSup ^ 2) ^ d * cL2

/-- Canonical constructor assembling a `LogCanonicalJetDatum` from geometric/curvature data. -/
@[expose] def mkLogCanonicalJetDatum (d ord : ℕ) (curvPos ρ R δSup Mφ : ℝ) :
    LogCanonicalJetDatum where
  d := d; ord := ord; curvPos := curvPos; cL2 := demaillyL2Const d ord curvPos ρ R
  cSup := bergmanSupConst d (demaillyL2Const d ord curvPos ρ R) δSup Mφ

/-- Positivity of `demaillyL2Const`. -/
theorem demaillyL2Const_pos {d ord : ℕ} {curvPos ρ R : ℝ} (hcurv : 0 < curvPos) (hρ : 0 < ρ)
    (hR : 0 < R) : 0 < demaillyL2Const d ord curvPos ρ R := by unfold demaillyL2Const; positivity

/-- Positivity of `bergmanSupConst`. -/
theorem bergmanSupConst_pos {d : ℕ} {cL2 δSup Mφ : ℝ} (hcL2 : 0 < cL2) (hδ : 0 < δSup) :
    0 < bergmanSupConst d cL2 δSup Mφ := by
  unfold bergmanSupConst; have := Real.pi_pos; positivity

/-- **Curvature monotonicity of `demaillyL2Const`:** `0 < ε₁ ≤ ε₂` tightens the constant. -/
theorem demaillyL2Const_antitone_curvPos {d ord : ℕ} {ε₁ ε₂ ρ R : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂)
    (hρ : 0 < ρ) (hR : 0 ≤ R) : demaillyL2Const d ord ε₂ ρ R ≤ demaillyL2Const d ord ε₁ ρ R := by
  unfold demaillyL2Const
  linarith [mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 16)
    (by positivity : 0 < ε₁ * ρ ^ 2) (mul_le_mul_of_nonneg_right hε (sq_nonneg ρ)))
    (by positivity : 0 ≤ (2 * R / ρ) ^ (2 * (d + ord + 1)))]

/-- **Curvature monotonicity of `cSup`:** `0 < ε₁ ≤ ε₂` tightens `cSup`. -/
theorem cSup_antitone_curvPos {d ord : ℕ} {ε₁ ε₂ ρ R δSup Mφ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂)
    (hρ : 0 < ρ) (hR : 0 ≤ R) (hδ : 0 < δSup) :
    (mkLogCanonicalJetDatum d ord ε₂ ρ R δSup Mφ).cSup ≤
      (mkLogCanonicalJetDatum d ord ε₁ ρ R δSup Mφ).cSup := by
  dsimp only [mkLogCanonicalJetDatum, bergmanSupConst]; have := Real.pi_pos
  exact mul_le_mul_of_nonneg_left (demaillyL2Const_antitone_curvPos hε₁ hε hρ hR) (by positivity)

/-- Monotonicity of `demaillyL2Const` in jet order `ord₁ ≤ ord₂` when `ρ ≤ R`. -/
theorem demaillyL2Const_mono_ord {d ord₁ ord₂ : ℕ} (hord : ord₁ ≤ ord₂) {curvPos ρ R : ℝ}
    (hcurv : 0 < curvPos) (hρ : 0 < ρ) (hρR : ρ ≤ R) :
    demaillyL2Const d ord₁ curvPos ρ R ≤ demaillyL2Const d ord₂ curvPos ρ R := by
  unfold demaillyL2Const; have h1 : 1 ≤ 2 * R / ρ := by rw [one_le_div hρ]; linarith
  have hp := pow_le_pow_right₀ h1 (by omega : 2 * (d + ord₁ + 1) ≤ 2 * (d + ord₂ + 1))
  linarith [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 16 / (curvPos * ρ ^ 2))]

/-- Monotonicity of `demaillyL2Const` in complex dimension `d₁ ≤ d₂` when `ρ ≤ R`. -/
theorem demaillyL2Const_mono_dim {d₁ d₂ ord : ℕ} (hd : d₁ ≤ d₂) {curvPos ρ R : ℝ}
    (hcurv : 0 < curvPos) (hρ : 0 < ρ) (hρR : ρ ≤ R) :
    demaillyL2Const d₁ ord curvPos ρ R ≤ demaillyL2Const d₂ ord curvPos ρ R := by
  unfold demaillyL2Const; have h1 : 1 ≤ 2 * R / ρ := by rw [one_le_div hρ]; linarith
  have hp := pow_le_pow_right₀ h1 (by omega : 2 * (d₁ + ord + 1) ≤ 2 * (d₂ + ord + 1))
  linarith [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 16 / (curvPos * ρ ^ 2))]

/-- **Jet-order composition bound:** raising order to `ord₁ + ord₂` scales by `(2R/ρ)^(2 ord₂)`. -/
theorem demaillyL2Const_add_ord_le {d ord₁ ord₂ : ℕ} {curvPos ρ R : ℝ} (hcurv : 0 < curvPos)
    (hρ : 0 < ρ) (hρR : ρ ≤ R) : demaillyL2Const d (ord₁ + ord₂) curvPos ρ R ≤
      (2 * R / ρ) ^ (2 * ord₂) * demaillyL2Const d ord₁ curvPos ρ R := by
  unfold demaillyL2Const
  have hge1 : 1 ≤ (2 * R / ρ) ^ (2 * ord₂) := one_le_pow₀ (by rw [one_le_div hρ]; linarith)
  have hcoef : 0 < 16 / (curvPos * ρ ^ 2) := by positivity
  rw [show (2 * R / ρ) ^ (2 * (d + (ord₁ + ord₂) + 1)) = (2 * R / ρ) ^ (2 * ord₂) *
    (2 * R / ρ) ^ (2 * (d + ord₁ + 1)) by rw [← pow_add]; congr 1; omega]; nlinarith

/-- **Jet-order composition bound on `LogCanonicalJetDatum`:** scales both `cL2` and `cSup`. -/
theorem logCanonicalJetDatum_comp_ord_bound {d ord₁ ord₂ : ℕ} {curvPos ρ R δSup Mφ : ℝ}
    (hcurv : 0 < curvPos) (hρ : 0 < ρ) (hρR : ρ ≤ R) (hδ : 0 < δSup) :
    let J₁ := mkLogCanonicalJetDatum d ord₁ curvPos ρ R δSup Mφ
    let J₁₂ := mkLogCanonicalJetDatum d (ord₁ + ord₂) curvPos ρ R δSup Mφ
    J₁₂.cL2 ≤ (2 * R / ρ) ^ (2 * ord₂) * J₁.cL2 ∧
      J₁₂.cSup ≤ (2 * R / ρ) ^ (2 * ord₂) * J₁.cSup := by
  have hcL2 := demaillyL2Const_add_ord_le (d := d) (ord₁ := ord₁) (ord₂ := ord₂) hcurv hρ hρR
  refine ⟨hcL2, ?_⟩; dsimp only [mkLogCanonicalJetDatum, bergmanSupConst]; have := Real.pi_pos
  have hf : 0 ≤ Real.exp Mφ / (Real.pi * δSup ^ 2) ^ d := by positivity
  linarith [mul_le_mul_of_nonneg_left hcL2 hf]

/-! ### 2. Analytic Nadel–Kawamata–Viehweg Vanishing, Twisted Hörmander, and Kodaira Bridge -/

/-- **Analytic Nadel–Kawamata–Viehweg $L^2$ $\bar\partial$-vanishing** on `Ω ⊆ Fin d → ℂ` with
weight `φ`, center `{z | ∀ a : Fin r, z a = 0}`, multiplicity `m`, and curvature `curvPos > 0`. -/
@[expose] def HasNadelKawamataVanishing {d : ℕ} (Ω : Set (Fin d → ℂ))
    (φ : (Fin d → ℂ) → ℝ) (r : ℕ) (hr : r ≤ d) (m : ℕ) (curvPos : ℝ) : Prop :=
  0 < curvPos ∧ ∀ {δ : ℝ}, 0 < δ →
    let Φ : (Fin d → ℂ) → ℝ := fun z ↦
      φ z + (m : ℝ) * Real.log ((∑ a : Fin r, ‖z (Fin.castLE hr a)‖ ^ 2) + δ ^ 2)
    ∀ {f : Fin d → (Fin d → ℂ) → ℂ}, Complex.IsWeakDelBarClosedOn volume Ω f →
      (∀ j, IntegrableOn (fun z ↦ ‖f j z‖ ^ 2 * Real.exp (-Φ z)) Ω volume) →
      ∃ u : (Fin d → ℂ) → ℂ, Complex.HasWeakDelBarOn volume Ω u f ∧
        IntegrableOn (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-Φ z)) Ω volume ∧
        ∫ z in Ω, ‖u z‖ ^ 2 * Real.exp (-Φ z) ∂volume ≤
          curvPos⁻¹ * ∑ j : Fin d, ∫ z in Ω, ‖f j z‖ ^ 2 * Real.exp (-Φ z) ∂volume

/-- **Curvature monotonicity of `HasNadelKawamataVanishing`:** stronger curvature `ε₂` implies
vanishing for every smaller positive curvature margin `0 < ε₁ ≤ ε₂`. -/
theorem HasNadelKawamataVanishing.mono_curvPos {d r m : ℕ} {hr : r ≤ d}
    {Ω : Set (Fin d → ℂ)} {φ : (Fin d → ℂ) → ℝ} {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) (hvan : HasNadelKawamataVanishing Ω φ r hr m ε₂) :
    HasNadelKawamataVanishing Ω φ r hr m ε₁ := by
  refine ⟨hε₁, ?_⟩; intro δ hδ Φ f hf_cl hf_int
  obtain ⟨u, hu_w, hu_int, hu_le⟩ := hvan.2 hδ hf_cl hf_int
  exact ⟨u, hu_w, hu_int, hu_le.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hε₁ hε)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity))⟩

private lemma hasFDerivAt_partialNormSq {d r : ℕ} (hr : r ≤ d) (z : Fin d → ℂ) :
    HasFDerivAt (fun y : Fin d → ℂ ↦ ∑ a : Fin r, ‖y (Fin.castLE hr a)‖ ^ 2)
      (∑ a : Fin r, (2 • innerSL ℝ (z (Fin.castLE hr a))).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) (Fin.castLE hr a))) z :=
  HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.comp (g := fun t : ℂ ↦ ‖t‖ ^ 2) z
    (hasStrictFDerivAt_norm_sq (z (Fin.castLE hr a))).hasFDerivAt
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) (Fin.castLE hr a)).hasFDerivAt

private lemma fderiv_partialNormSq_eval {d r : ℕ} (hr : r ≤ d) (z v : Fin d → ℂ) :
    (∑ a : Fin r, (2 • innerSL ℝ (z (Fin.castLE hr a))).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) (Fin.castLE hr a))) v =
      2 * ∑ a : Fin r, (conj (z (Fin.castLE hr a)) * v (Fin.castLE hr a)).re := by
  simp only [sum_apply, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    ContinuousLinearMap.proj_apply, Complex.inner, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by simp only [mul_re, conj_re, conj_im]; ring

/-- **Plurisubharmonicity of the regularized codimension-`r` log-canonical weight.** -/
theorem re_leviForm_log_partialNormSq_add_nonneg {d r : ℕ} (hr : r ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (z v : Fin d → ℂ) : δ ^ 2 / ((∑ a : Fin r, ‖z (Fin.castLE hr a)‖ ^ 2) + δ ^ 2) ^ 2 *
      (∑ a : Fin r, ‖v (Fin.castLE hr a)‖ ^ 2) ≤ (TauCeti.leviForm (fun y : Fin d → ℂ ↦
        Real.log ((∑ a : Fin r, ‖y (Fin.castLE hr a)‖ ^ 2) + δ ^ 2)) z v v).re := by
  let π : (Fin d → ℂ) →L[ℂ] (Fin r → ℂ) := ContinuousLinearMap.pi fun a ↦
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) (Fin.castLE hr a)
  set s : (Fin d → ℂ) → ℝ := fun y ↦ (∑ a : Fin r, ‖y (Fin.castLE hr a)‖ ^ 2) + δ ^ 2
  have hs_eq : s = (bargmannFockWeight (ι := Fin r) 1 ∘ π) + fun _ ↦ δ ^ 2 := by
    ext y; simp [s, π, bargmannFockWeight_def]
  have hbf : ContDiff ℝ 2 (bargmannFockWeight (ι := Fin r) 1 ∘ π) :=
    (contDiff_bargmannFockWeight 1).comp (π.contDiff.restrict_scalars ℝ)
  have hs_c2 : ContDiffAt ℝ 2 s z := hs_eq ▸ (hbf.add contDiff_const).contDiffAt
  have hs_pos : 0 < s z := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (sq_pos_of_pos hδ)
  have hlog_c2 : ContDiffAt ℝ 2 Real.log (s z) := (Real.contDiffAt_log.mpr hs_pos.ne').of_le le_top
  have hd2 : iteratedDeriv 2 Real.log (s z) = -((s z) ^ 2)⁻¹ := by
    have hev : deriv Real.log =ᶠ[𝓝 (s z)] fun t : ℝ ↦ t⁻¹ :=
      Filter.mem_of_superset (isOpen_ne.mem_nhds hs_pos.ne') fun t _ ↦ Real.deriv_log t
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, deriv_inv]
  have hlevi_s : (fderiv ℝ (fderiv ℝ s) z v v + fderiv ℝ (fderiv ℝ s) z (I • v) (I • v)) / 4 =
      ∑ a : Fin r, ‖v (Fin.castLE hr a)‖ ^ 2 := by
    have hconst0 : TauCeti.leviForm (fun _ : Fin d → ℂ ↦ δ ^ 2) z = 0 := by
      simpa only [Complex.ofReal_re] using TauCeti.leviForm_re_eq_zero
        (g := fun _ : Fin d → ℂ ↦ ((δ ^ 2 : ℝ) : ℂ)) (x := z) contDiffAt_const
    rw [← TauCeti.re_leviForm_apply, hs_eq, TauCeti.leviForm_add hbf.contDiffAt contDiffAt_const,
      hconst0, add_zero, TauCeti.leviForm_comp_apply
        (contDiff_bargmannFockWeight 1).contDiffAt (π.contDiff (n := 2)).contDiffAt,
      π.fderiv, re_leviForm_bargmannFockWeight_self]; simp [π]
  set w : ℂ := ∑ a : Fin r, conj (z (Fin.castLE hr a)) * v (Fin.castLE hr a)
  have hfd_s (u : Fin d → ℂ) : fderiv ℝ s z u =
      2 * ∑ a : Fin r, (conj (z (Fin.castLE hr a)) * u (Fin.castLE hr a)).re := by
    rw [((hasFDerivAt_partialNormSq hr z).add_const (δ ^ 2)).fderiv, fderiv_partialNormSq_eval]
  have hsq : (fderiv ℝ s z v ^ 2 + fderiv ℝ s z (I • v) ^ 2) / 4 = ‖w‖ ^ 2 := by
    have h2 : fderiv ℝ s z (I • v) = -2 * w.im := by
      rw [hfd_s (I • v), Complex.im_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_re, mul_im, I_re, I_im]; ring
    have hns := Complex.normSq_apply w; rw [Complex.normSq_eq_norm_sq] at hns
    rw [hfd_s v, ← Complex.re_sum, h2]; nlinarith
  have hcs : ‖w‖ ^ 2 ≤ (∑ a : Fin r, ‖z (Fin.castLE hr a)‖ ^ 2) *
      (∑ a : Fin r, ‖v (Fin.castLE hr a)‖ ^ 2) := by
    simpa only [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using
      pow_le_pow_left₀ (norm_nonneg w) (((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ by
        rw [norm_mul, norm_conj])).trans (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun a : Fin r ↦ ‖z (Fin.castLE hr a)‖) (fun a : Fin r ↦ ‖v (Fin.castLE hr a)‖))) 2
  change _ ≤ (TauCeti.leviForm (Real.log ∘ s) z v v).re
  rw [TauCeti.re_leviForm_apply, TauCeti.fderiv_fderiv_scalar_comp_apply hlog_c2 hs_c2,
    TauCeti.fderiv_fderiv_scalar_comp_apply hlog_c2 hs_c2, Real.deriv_log (s z), hd2]
  simp only [smul_eq_mul]
  rw [show ((fderiv ℝ s z v * fderiv ℝ s z v * -((s z) ^ 2)⁻¹ +
        fderiv ℝ (fderiv ℝ s) z v v * (s z)⁻¹) +
      (fderiv ℝ s z (I • v) * fderiv ℝ s z (I • v) * -((s z) ^ 2)⁻¹ +
        fderiv ℝ (fderiv ℝ s) z (I • v) (I • v) * (s z)⁻¹)) / 4 =
      (s z)⁻¹ * (∑ a : Fin r, ‖v (Fin.castLE hr a)‖ ^ 2) - ((s z) ^ 2)⁻¹ * ‖w‖ ^ 2 by
        linear_combination -((s z) ^ 2)⁻¹ * hsq + (s z)⁻¹ * hlevi_s]
  linarith [mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (sq_nonneg (s z))),
    show (s z)⁻¹ * (∑ a : Fin r, ‖v (Fin.castLE hr a)‖ ^ 2) - ((s z) ^ 2)⁻¹ *
      ((∑ a : Fin r, ‖z (Fin.castLE hr a)‖ ^ 2) * (∑ a : Fin r, ‖v (Fin.castLE hr a)‖ ^ 2)) =
      δ ^ 2 / (s z) ^ 2 * (∑ a : Fin r, ‖v (Fin.castLE hr a)‖ ^ 2) by
        field_simp [hs_pos.ne']; dsimp only [s]; ring]

/-- **Unconditional Analytic Nadel–Kawamata–Viehweg Vanishing** on pseudoconvex domains `Ω`. -/
theorem hasNadelKawamataVanishing_of_isPseudoconvex {d r m : ℕ} (hr : r ≤ d)
    {Ω : Set (Fin d → ℂ)} (hΩ : Complex.IsPseudoconvex Ω) {φ : (Fin d → ℂ) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ Ω) {curvPos : ℝ} (hcurv : 0 < curvPos)
    (hlevi : ∀ z ∈ Ω, ∀ v : Fin d → ℂ,
      curvPos * ∑ j : Fin d, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm φ z v v).re) :
    HasNadelKawamataVanishing Ω φ r hr m curvPos := by
  refine ⟨hcurv, ?_⟩; intro δ hδ Φ f hf_cl hf_int
  let logS : (Fin d → ℂ) → ℝ := fun z ↦ Real.log ((∑ a : Fin r, ‖z (Fin.castLE hr a)‖ ^ 2) + δ ^ 2)
  have hsm_c2 : ContDiff ℝ 2 ((m : ℝ) • logS) := (((ContDiff.sum fun a _ ↦
    (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℂ) (Fin.castLE hr a))).add
    contDiff_const).log fun _ ↦ (add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_pos_of_pos hδ)).ne').const_smul (m : ℝ)
  have hΦ_eq : Φ = φ + (m : ℝ) • logS := rfl
  obtain ⟨u, hu_w, hu_int, -, hu_le⟩ :=
    Complex.exists_hasWeakDelBarOn_hormander_l2_const_of_isPseudoconvex hΩ
      (hΦ_eq ▸ hφ.add hsm_c2.contDiffOn) hcurv (fun z hz v ↦ by
        rw [hΦ_eq, TauCeti.leviForm_add (hφ.contDiffAt (hΩ.isOpen.mem_nhds hz)) hsm_c2.contDiffAt,
          TauCeti.leviForm_smul (m : ℝ) logS z]
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Complex.add_re,
          Complex.re_ofReal_mul]
        have hnn := (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
          (re_leviForm_log_partialNormSq_add_nonneg hr hδ z v)
        nlinarith [hlevi z hz v, Nat.cast_nonneg (α := ℝ) m]) hf_cl hf_int
  exact ⟨u, hu_w, hu_int, hu_le⟩

/-- **Curvature-enhanced Błocki–Ohsawa–Takegoshi twisted Hörmander $\bar\partial$-solvability.** -/
theorem exists_twisted_l2_dbar_logCanonical_center {n : ℕ} {D : Set (Fin (n + 1) → ℂ)}
    (hD : IsOpen D) {η : (Fin (n + 1) → ℂ) → ℝ} (hη_sm : ContDiffOn ℝ ∞ η D)
    (hη_nn : ∀ z ∈ D, 0 ≤ η z) {c_η : ℝ} (hc_η : 0 < c_η)
    (hη_levi : ∀ z ∈ D, ∀ v : Fin (n + 1) → ℂ,
      c_η * ∑ j : Fin (n + 1), ‖v j‖ ^ 2 ≤ (TauCeti.leviForm η z v v).re)
    (hη_exh : ∀ r : ℝ, IsCompact {z ∈ D | η z ≤ r}) {φ : (Fin (n + 1) → ℂ) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ D) {curvPos δ ε : ℝ} (hcurv : 0 < curvPos) (hδ : 0 < δ) (hε : 0 < ε)
    (hD_slice : ∀ z ∈ D, ‖z 0‖ ^ 2 + ε ^ 2 < 1)
    (hφ_levi : ∀ z ∈ D, ∀ v : Fin (n + 1) → ℂ,
      curvPos * ∑ j : Fin (n + 1), ‖v j‖ ^ 2 ≤ (TauCeti.leviForm φ z v v).re)
    {M₀ γ : ℝ} (hM₀ : 0 ≤ M₀) (hγ : 0 < γ) {f : Fin (n + 1) → (Fin (n + 1) → ℂ) → ℂ}
    (hf_zero : ∀ j, j ≠ 0 → ∀ z ∈ D, f j z = 0)
    (hf_closed : Complex.IsWeakDelBarClosedOn volume D f)
    (hf_var : IntegrableOn (fun z ↦ ‖f 0 z‖ ^ 2 /
      (blockiTau (‖z 0‖ ^ 2 + ε ^ 2) * curvPos + ε ^ 2 / (‖z 0‖ ^ 2 + ε ^ 2) ^ 2) *
      Real.exp (-(φ z + Real.log (‖z 0‖ ^ 2 + δ ^ 2) + blockiG (‖z 0‖ ^ 2 + ε ^ 2)))) D volume)
    (hf_l2 : ∀ j, IntegrableOn (fun z ↦ ‖f j z‖ ^ 2 *
      Real.exp (-(φ z + Real.log (‖z 0‖ ^ 2 + δ ^ 2) + blockiG (‖z 0‖ ^ 2 + ε ^ 2)))) D volume) :
    let s : (Fin (n + 1) → ℂ) → ℝ := fun z ↦ ‖z 0‖ ^ 2 + ε ^ 2
    let Φ : (Fin (n + 1) → ℂ) → ℝ := fun z ↦ φ z + Real.log (‖z 0‖ ^ 2 + δ ^ 2) + blockiG (s z)
    ∃ (ρ : (Fin (n + 1) → ℂ) → ℝ) (u : (Fin (n + 1) → ℂ) → ℂ),
      ContDiffOn ℝ 2 ρ D ∧ (∀ z ∈ D, 0 ≤ ρ z) ∧ (∀ z ∈ D, η z ≤ M₀ → ρ z = 0) ∧
      AEStronglyMeasurable u (volume.restrict D) ∧ Complex.HasWeakDelBarOn volume D u f ∧
      IntegrableOn (fun z ↦ ‖u z‖ ^ 2 / (blockiTau (s z) + blockiA (s z)) *
        Real.exp (-(Φ z + ρ z))) D volume ∧
      ∫ z in D, ‖u z‖ ^ 2 / (blockiTau (s z) + blockiA (s z)) * Real.exp (-(Φ z + ρ z)) ∂volume ≤
        (1 + γ) * ∫ z in D, ‖f 0 z‖ ^ 2 / (blockiTau (s z) * curvPos + ε ^ 2 / (s z) ^ 2) *
          Real.exp (-Φ z) ∂volume := by
  intro s Φ
  have hs_mem z hz : s z ∈ Ioo (0 : ℝ) 1 :=
    ⟨add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε), hD_slice z hz⟩
  have hs_c2 : ContDiff ℝ 2 s :=
    ((contDiff_norm_sq ℂ).comp (contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ ℂ) 0)).add contDiff_const
  have hlog_c2 : ContDiff ℝ 2 (fun y : Fin (n + 1) → ℂ ↦ Real.log (‖y 0‖ ^ 2 + δ ^ 2)) :=
    (((contDiff_norm_sq ℂ).comp (contDiff_apply ℝ _ 0)).add contDiff_const).log fun _ ↦
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hδ)).ne'
  have hG_c2 : ContDiffOn ℝ 2 (fun y ↦ blockiG (s y)) D :=
    contDiffOn_blockiG.comp hs_c2.contDiffOn hs_mem
  have hτ_c2 : ContDiffOn ℝ 2 (fun y ↦ blockiTau (s y)) D :=
    contDiffOn_blockiTau.comp hs_c2.contDiffOn hs_mem
  refine exists_hasWeakDelBarOn_twisted_exhausted_domain hD hη_sm hη_nn hc_η hη_levi hη_exh
    ((hφ.add hlog_c2.contDiffOn).add hG_c2) hτ_c2 (fun z hz ↦ blockiTau_pos (hs_mem z hz))
    (continuousOn_blockiA.comp hs_c2.continuous.continuousOn hs_mem)
    (fun z hz ↦ blockiA_pos (hs_mem z hz))
    ((hτ_c2.continuousOn.mul continuousOn_const).add (continuousOn_const.div
      (hs_c2.continuous.pow 2).continuousOn fun z hz ↦ pow_ne_zero 2 (hs_mem z hz).1.ne'))
    (fun z hz ↦ add_pos (mul_pos (blockiTau_pos (hs_mem z hz)) hcurv)
      (div_pos (sq_pos_of_pos hε) (sq_pos_of_pos (hs_mem z hz).1))) 0 (fun z hz v ↦ ?_)
    hM₀ hγ hf_zero hf_closed hf_var hf_l2
  let bf : (Fin (n + 1) → ℂ) → ℝ := bargmannFockWeight curvPos
  let φ₀ : (Fin (n + 1) → ℂ) → ℝ := fun y ↦ φ y - bf y
  have hbf : ContDiff ℝ 2 bf := contDiff_bargmannFockWeight curvPos
  have hneg_bf : ContDiff ℝ 2 (-bf) := hbf.neg
  have hφ₀_c2 : ContDiffAt ℝ 2 φ₀ z := (hφ.contDiffAt (hD.mem_nhds hz)).sub hbf.contDiffAt
  have hbl := blocki_twisted_levi_lower_bound hδ hε (0 : Fin (n + 1)) (hD_slice z hz) hφ₀_c2 v
    (by rw [show φ₀ = φ + -bf by ext y; simp [φ₀, sub_eq_add_neg],
          TauCeti.leviForm_add (hφ.contDiffAt (hD.mem_nhds hz)) hneg_bf.contDiffAt,
          TauCeti.leviForm_neg]
        simp only [LinearMap.add_apply, LinearMap.neg_apply, Complex.add_re, Complex.neg_re, bf,
          re_leviForm_bargmannFockWeight_self]; linarith [hφ_levi z hz v])
  change (blockiTau (s z) * curvPos + ε ^ 2 / (s z) ^ 2) * ‖v 0‖ ^ 2 + (blockiA (s z))⁻¹ *
    ‖∑ j, TauCeti.wirtingerDeriv (fun y ↦ (blockiTau (s y) : ℂ)) z (Pi.single j 1) * v j‖ ^ 2 ≤
    blockiTau (s z) * (TauCeti.leviForm Φ z v v).re -
      (TauCeti.leviForm (fun y ↦ blockiTau (s y)) z v v).re
  rw [show Φ = (fun y ↦ φ₀ y + Real.log (‖y 0‖ ^ 2 + δ ^ 2) + blockiG (s y)) + bf by
      ext y; dsimp only [Φ, φ₀, Pi.add_apply]; ring,
    TauCeti.leviForm_add ((hφ₀_c2.add hlog_c2.contDiffAt).add (hG_c2.contDiffAt (hD.mem_nhds hz)))
      hbf.contDiffAt, LinearMap.add_apply, LinearMap.add_apply, Complex.add_re,
    re_leviForm_bargmannFockWeight_self]
  have h0le := mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j ↦ ‖v j‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin (n + 1)))) hcurv.le
  nlinarith [hbl, blockiTau_pos (hs_mem z hz)]

/-- **Algebraic Kodaira–Kawamata vanishing bridge over `ℂ`.** -/
theorem kodaira_vanishing_of_smooth_proper_complex (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [Smooth (X ↘ Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))] :
    Scheme.SatisfiesKodairaVanishing X (canonicalClass ℂ X) ∧ Scheme.HasUniformTwistVanishing X :=
  ⟨PaperLib.AlgebraicGeometry.kodaira_vanishing ℂ X,
    PaperLib.AlgebraicGeometry.hasUniformTwistVanishing_of_smooth_proper_charZero ℂ X⟩

/-! ### 3. Bergman Mean-Value Sup-Norm Bound and Higher-Order Log-Canonical Pole Forcing -/

private lemma mul_exp_neg_le_of_exp_le {a M x : ℝ} (hM : Real.exp a ≤ M) (hx : 0 ≤ x) :
    x ≤ M * (x * Real.exp (-a)) := by
  have he : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  conv_lhs => rw [show x = Real.exp a * (x * Real.exp (-a)) by linear_combination -x * he]
  exact mul_le_mul_of_nonneg_right hM (by positivity)

private lemma exp_neg_add_mul_log {a s : ℝ} {m : ℕ} (hs : 0 < s) :
    Real.exp (-(a + (m : ℝ) * Real.log s)) = Real.exp (-a) / s ^ m := by
  rw [neg_add, Real.exp_add, Real.exp_neg ((m : ℝ) * _), Real.exp_nat_mul, Real.exp_log hs,
    div_eq_mul_inv]

private lemma setIntegral_le_mul_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : MeasurableSet S) {f g : α → ℝ} {c B : ℝ} (hc : 0 ≤ c)
    (hf : IntegrableOn f S μ) (hg : IntegrableOn g S μ) (hpt : ∀ z ∈ S, f z ≤ c * g z)
    (hB : ∫ z in S, g z ∂μ ≤ B) : ∫ z in S, f z ∂μ ≤ c * B := by
  have h := setIntegral_mono_on hf (hg.const_mul c) hS hpt
  rw [integral_const_mul] at h; exact h.trans (mul_le_mul_of_nonneg_left hB hc)

private lemma integrableOn_norm_sq_exp_neg_of_le {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [BorelSpace α] {μ : Measure α} {Ω : Set α} (hΩ : MeasurableSet Ω)
    {u : α → ℂ} {φ b : α → ℝ} (hb : IntegrableOn b Ω μ)
    (hu : AEStronglyMeasurable u (μ.restrict Ω)) (hφ : ContinuousOn φ Ω)
    (hpt : ∀ z ∈ Ω, ‖u z‖ ^ 2 * Real.exp (-φ z) ≤ b z) :
    IntegrableOn (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z)) Ω μ :=
  hb.mono' ((hu.norm.pow 2).mul ((Real.continuous_exp.comp_continuousOn hφ.neg).aestronglyMeasurable
    hΩ)) ((ae_restrict_mem hΩ).mono fun z hz ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]; exact hpt z hz)

private lemma integral_norm_sq_exp_neg_le_of_weak_lsc {d : ℕ} {S : Set (Fin d → ℂ)}
    (hS : IsCompact S) {ρ : (Fin d → ℂ) → ℝ} (hρ : ContinuousOn ρ S)
    {ρ_seq : ℕ → (Fin d → ℂ) → ℝ} (hρ_seq : ∀ k, ContinuousOn (ρ_seq k) S)
    (hρ_lim : ∀ z ∈ S, Tendsto (fun k ↦ ρ_seq k z) atTop (𝓝 (ρ z)))
    {u_seq : ℕ → (Fin d → ℂ) → ℂ} {u : (Fin d → ℂ) → ℂ}
    (hu : MemLp u 2 (volume.restrict S)) (hu_seq : ∀ k, MemLp (u_seq k) 2 (volume.restrict S))
    (hw : ∀ q, MemLp q 2 (volume.restrict S) →
      Tendsto (fun k ↦ ∫ z in S, conj (q z) * u_seq k z ∂volume) atTop
        (𝓝 (∫ z in S, conj (q z) * u z ∂volume))) {B : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ᶠ k in atTop, ∫ z in S, ‖u_seq k z‖ ^ 2 * Real.exp (-ρ_seq k z) ∂volume ≤ B) :
    ∫ z in S, ‖u z‖ ^ 2 * Real.exp (-ρ z) ∂volume ≤ B := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_nsmul] using
    Complex.sum_integral_norm_sq_exp_neg_le_of_weak_tendsto_weight (α := Unit) (μ := volume) hS
      (ρ := ρ) hρ (ρ_seq := ρ_seq) (.of_forall hρ_seq) hρ_lim (u_seq := fun k _ ↦ u_seq k)
      (u := fun _ ↦ u) (fun _ ↦ hu) (.of_forall fun k _ ↦ hu_seq k) (fun _ q hq ↦ hw q hq) hB
      (hbd.mono fun k hk ↦ by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_nsmul] using hk)

private lemma sq_norm_setIntegral_le_volume_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : μ S ≠ ⊤) (hV : 0 < μ.real S) {u : α → ℂ}
    (hu : IntegrableOn (fun x ↦ ‖u x‖ ^ 2) S μ) (hu1 : IntegrableOn (fun x ↦ ‖u x‖) S μ) :
    ‖∫ x in S, u x ∂μ‖ ^ 2 ≤ μ.real S * ∫ x in S, ‖u x‖ ^ 2 ∂μ := by
  set A := ∫ x in S, ‖u x‖ ^ 2 ∂μ; set I := ∫ x in S, ‖u x‖ ∂μ; set t := I / μ.real S
  have hnn : 0 ≤ ∫ x in S, (t - ‖u x‖) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hc : IntegrableOn (fun _ : α ↦ t ^ 2) S μ := integrableOn_const hS
  have hsub : IntegrableOn (fun x ↦ t ^ 2 - 2 * t * ‖u x‖) S μ := hc.sub (hu1.const_mul (2 * t))
  rw [show (fun x ↦ (t - ‖u x‖) ^ 2) = fun x ↦ (t ^ 2 - 2 * t * ‖u x‖) + ‖u x‖ ^ 2 by ext x; ring,
    integral_add hsub hu, integral_sub hc (hu1.const_mul (2 * t)), setIntegral_const, smul_eq_mul,
    integral_const_mul, show μ.real S * t ^ 2 - 2 * t * I + A = (μ.real S * A - I ^ 2) / μ.real S
      by dsimp only [t]; field_simp [hV.ne']; ring, div_nonneg_iff] at hnn
  have hsq : ‖∫ x in S, u x ∂μ‖ ^ 2 ≤ I ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm u) 2
  rcases hnn with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith

/-- **Bergman / Polydisc Mean-Value $L^2 \to L^\infty$ Bound.** -/
theorem norm_sq_le_bergmanSupConst_mul_l2 {d : ℕ} {Ω : Set (Fin d → ℂ)} {F : (Fin d → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F Ω) {φ : (Fin d → ℂ) → ℝ} {z₀ : Fin d → ℂ} {δSup Mφ cL2 E₀ : ℝ}
    (hδ : 0 < δSup) (hcb : closedBall z₀ δSup ⊆ Ω) (hφ_le : ∀ w ∈ closedBall z₀ δSup, φ w ≤ Mφ)
    (hF_int : IntegrableOn (fun w ↦ ‖F w‖ ^ 2 * Real.exp (-φ w)) Ω volume)
    (hF_le : ∫ w in Ω, ‖F w‖ ^ 2 * Real.exp (-φ w) ∂volume ≤ cL2 * E₀) :
    ‖F z₀‖ ^ 2 ≤ bergmanSupConst d cL2 δSup Mφ * E₀ := by
  have hvol : volume.real (ball z₀ δSup) = (Real.pi * δSup ^ 2) ^ d := by
    rw [show ball z₀ δSup = Set.univ.pi fun i ↦ ball (z₀ i) δSup by
        ext w; simp only [mem_ball, dist_pi_lt_iff hδ, Set.mem_pi, Set.mem_univ, true_imp_iff],
      Measure.real, MeasureTheory.volume_pi, Measure.pi_pi, ENNReal.toReal_prod]
    trans ∏ _i : Fin d, (Real.pi * δSup ^ 2)
    · refine Finset.prod_congr rfl fun _ _ ↦ ?_
      rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hδ.le, ENNReal.coe_toReal, NNReal.coe_real_pi]; ring
    · simp
  have hvol_pos : 0 < volume.real (ball z₀ δSup) := by rw [hvol]; have := Real.pi_pos; positivity
  have hsq_int : IntegrableOn (fun w ↦ ‖F w‖ ^ 2) (ball z₀ δSup) volume :=
    (((hF.continuousOn.mono hcb).norm.pow 2).integrableOn_compact
      (isCompact_closedBall z₀ δSup)).mono_set ball_subset_closedBall
  have hcs := sq_norm_setIntegral_le_volume_mul measure_ball_lt_top.ne hvol_pos hsq_int
    (((hF.continuousOn.mono hcb).norm.integrableOn_compact (isCompact_closedBall z₀ δSup)).mono_set
      ball_subset_closedBall)
  rw [integral_piBall_eq_volumeReal_smul hF hδ hcb, norm_smul, Real.norm_of_nonneg hvol_pos.le,
    mul_pow] at hcs
  have hbound : volume.real (ball z₀ δSup) * ‖F z₀‖ ^ 2 ≤ Real.exp Mφ * (cL2 * E₀) :=
    (by nlinarith : volume.real (ball z₀ δSup) * ‖F z₀‖ ^ 2 ≤ _).trans
      (setIntegral_le_mul_of_le measurableSet_ball (Real.exp_nonneg _) hsq_int
        (hF_int.mono_set (ball_subset_closedBall.trans hcb)) (fun w hw ↦ mul_exp_neg_le_of_exp_le
          (Real.exp_le_exp.mpr (hφ_le w (ball_subset_closedBall hw))) (sq_nonneg _))
        ((setIntegral_mono_set hF_int (ae_of_all _ fun _ ↦ by positivity)
          (Eventually.of_forall (ball_subset_closedBall.trans hcb))).trans hF_le))
  rw [hvol] at hbound hvol_pos
  rw [bergmanSupConst, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hvol_pos]; linarith

private def normalAnnulus {d : ℕ} (r : ℕ) (z₀ : Fin d → ℂ) (η t : ℝ) : Set (Fin d → ℂ) :=
  Set.univ.pi fun i : Fin d ↦ if i.1 < r then
    closedBall (0 : ℂ) (η * t) \ ball (0 : ℂ) (η * t / 2) else closedBall (z₀ i) (η / 2)

private lemma normalAnnulus_props {d r : ℕ} (hr_pos : 0 < r) (hr : r ≤ d) {z₀ : Fin d → ℂ}
    (hz₀ : ∀ a : Fin r, z₀ (Fin.castLE hr a) = 0) {η t : ℝ} (hη : 0 < η) (ht0 : 0 < t)
    (ht1 : t < 1 / 2) : IsCompact (normalAnnulus r z₀ η t) ∧ normalAnnulus r z₀ η t ⊆ ball z₀ η ∧
      ∀ w ∈ normalAnnulus r z₀ η t, 0 < ∑ a : Fin r, ‖w (Fin.castLE hr a)‖ ^ 2 :=
  ⟨isCompact_univ_pi fun i ↦ by split_ifs <;>
      [exact (isCompact_closedBall _ _).diff isOpen_ball; exact isCompact_closedBall _ _],
    fun w hw ↦ by
      rw [mem_ball, dist_pi_lt_iff hη]; intro i; have hwi := hw i trivial
      by_cases hi : i.1 < r
      · simp only [hi, ↓reduceIte, Set.mem_sdiff, mem_closedBall_zero_iff] at hwi
        rw [show z₀ i = 0 by simpa only [Fin.castLE_mk] using hz₀ ⟨i.1, hi⟩, dist_zero_right]
        nlinarith
      · simp only [hi, ↓reduceIte, mem_closedBall] at hwi; linarith,
    fun w hw ↦ by
      let a₀ : Fin r := ⟨0, hr_pos⟩; have h0 := hw (Fin.castLE hr a₀) trivial
      simp only [Fin.val_castLE, a₀.2, ↓reduceIte, Set.mem_sdiff, mem_ball_zero_iff, not_lt] at h0
      exact lt_of_lt_of_le (sq_pos_of_pos (lt_of_lt_of_le (by positivity) h0.2))
        (Finset.single_le_sum (f := fun a : Fin r ↦ ‖w (Fin.castLE hr a)‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a₀))⟩

private lemma iteratedDeriv_comp_const_add_mul (g : ℂ → ℂ) (a c : ℂ) : ∀ (k : ℕ) (w : ℂ),
    iteratedDeriv k (fun ζ : ℂ ↦ g (c + a * ζ)) w = a ^ k * iteratedDeriv k g (c + a * w)
  | 0, _ => by simp
  | k + 1, w => by
      have hd : deriv (fun ζ : ℂ ↦ g (c + a * ζ)) = fun ζ ↦ a * deriv g (c + a * ζ) := funext
        fun ζ ↦ by simpa only [smul_eq_mul, deriv_comp_const_add] using
          deriv_comp_mul_left (f := fun x : ℂ ↦ g (c + x)) (c := a) (x := ζ)
      rw [iteratedDeriv_succ', iteratedDeriv_succ', hd, iteratedDeriv_const_mul_field,
        iteratedDeriv_comp_const_add_mul, pow_succ', mul_assoc]

private lemma foldr_coordIteratedDeriv_comp_affine :
    ∀ {m n : ℕ} (idx : Fin m → Fin n) (ord : Fin m → ℕ) (u : (Fin n → ℂ) → ℂ) (a : ℂ)
      (z₀ w : Fin n → ℂ), Fin.foldr m (fun j g ↦ Complex.coordIteratedDeriv (idx j) (ord j) g)
        (fun y ↦ u (fun i ↦ z₀ i + a * y i)) w = a ^ (∑ j : Fin m, ord j) *
        Fin.foldr m (fun j g ↦ Complex.coordIteratedDeriv (idx j) (ord j) g) u
          (fun i ↦ z₀ i + a * w i)
  | 0, _, _, _, _, _, _, _ => by simp
  | m + 1, _, idx, ord, u, a, z₀, w => by
      have hupd (ζ : ℂ) : (fun i ↦ z₀ i + a * Function.update w (idx 0) ζ i) =
          Function.update (fun i ↦ z₀ i + a * w i) (idx 0) (z₀ (idx 0) + a * ζ) :=
        funext fun i ↦ by
          by_cases hi : i = idx 0
          · subst hi; simp
          · simp [Function.update_of_ne hi]
      simp_rw [Fin.foldr_succ, Complex.coordIteratedDeriv_apply,
        foldr_coordIteratedDeriv_comp_affine (fun j ↦ idx j.succ) (fun j ↦ ord j.succ), hupd,
        iteratedDeriv_const_mul_field]
      rw [iteratedDeriv_comp_const_add_mul (g := fun ζ : ℂ ↦
          Fin.foldr m (fun j g ↦ Complex.coordIteratedDeriv (idx j.succ) (ord j.succ) g) u
            (Function.update (fun i ↦ z₀ i + a * w i) (idx 0) ζ)),
        Fin.sum_univ_succ, pow_add]; ring

/-- **Higher-order log-canonical pole forcing (Nadel multiplier ideal vanishing).** -/
theorem mixedPartialDeriv_eq_zero_of_singular_l2_bound {d r ord : ℕ} (hr_pos : 0 < r) (hr : r ≤ d)
    {z₀ : Fin d → ℂ} (hz₀ : ∀ a : Fin r, z₀ (Fin.castLE hr a) = 0) {η : ℝ} (hη : 0 < η)
    {u : (Fin d → ℂ) → ℂ} (hu : DifferentiableOn ℂ u (ball z₀ η)) {B : ℝ}
    (hbdd : ∀ t : ℝ, 0 < t → t < 1 / 2 →
      let A : Set (Fin d → ℂ) := Set.univ.pi fun i : Fin d ↦
        if i.1 < r then closedBall (0 : ℂ) (η * t) \ ball (0 : ℂ) (η * t / 2)
        else closedBall (z₀ i) (η / 2)
      ∫ w in A, ‖u w‖ ^ 2 / (∑ a : Fin r, ‖w (Fin.castLE hr a)‖ ^ 2) ^ (d + ord + 1) ∂volume ≤ B)
    {α : Fin d → ℕ} (hα_supp : ∀ j : Fin d, r ≤ j.1 → α j = 0) (hα_ord : ∑ j : Fin d, α j ≤ ord) :
    Complex.mixedPartialDeriv α u z₀ = 0 := by
  let v : (Fin d → ℂ) → ℂ := fun y ↦ u (fun i ↦ z₀ i + (η : ℂ) * y i)
  have hv_holo : DifferentiableOn ℂ v (unitPolydisc d) :=
    hu.comp (differentiable_pi.mpr fun i ↦ (differentiable_const (z₀ i)).add
      ((differentiable_const (η : ℂ)).mul (differentiable_apply i))).differentiableOn fun y hy ↦ by
      rw [mem_ball, dist_pi_lt_iff hη]; intro i
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le]
      exact (mul_lt_iff_lt_one_right hη).mpr (mem_unitPolydisc_iff.mp hy i)
  let c_vol : ℝ := (Real.pi * (η / 8) ^ 2) ^ d
  have hc_vol_pos : 0 < c_vol := by have := Real.pi_pos; positivity
  let C_bd : ℝ := (4 / 3 : ℝ) ^ (∑ i : Fin d, α i) *
    Real.sqrt ((((r : ℝ) * η ^ 2) ^ (d + ord + 1) / c_vol) * max 0 B)
  have htc_le (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1 / 2) :
      ‖Complex.holomorphicTaylorCoeff v 0 α‖ ≤ C_bd * t := by
    let A := normalAnnulus r z₀ η t
    obtain ⟨hA_cpt, hA_sub, hA_pos⟩ := normalAnnulus_props hr_pos hr hz₀ hη ht0 ht1
    have hu_sq_int : IntegrableOn (fun w ↦ ‖u w‖ ^ 2) A volume :=
      ((hu.continuousOn.mono hA_sub).norm.pow 2).integrableOn_compact hA_cpt
    have hsing_int : IntegrableOn (fun w ↦
        ‖u w‖ ^ 2 / (∑ a : Fin r, ‖w (Fin.castLE hr a)‖ ^ 2) ^ (d + ord + 1)) A volume :=
      (((hu.continuousOn.mono hA_sub).norm.pow 2).div (by fun_prop : Continuous fun w : Fin d → ℂ ↦
        (∑ a : Fin r, ‖w (Fin.castLE hr a)‖ ^ 2) ^ (d + ord + 1)).continuousOn
        fun w hw ↦ (pow_pos (hA_pos w hw) _).ne').integrableOn_compact hA_cpt
    have hA_l2_le : ∫ w in A, ‖u w‖ ^ 2 * Real.exp (-0) ∂volume ≤
        1 * (((r : ℝ) * (η * t) ^ 2) ^ (d + ord + 1) * max 0 B) := by
      simp only [one_mul, neg_zero, Real.exp_zero, mul_one]
      refine setIntegral_le_mul_of_le hA_cpt.isClosed.measurableSet (by positivity) hu_sq_int
        hsing_int (fun w hw ↦ by
          have hsum_le : ∑ a : Fin r, ‖w (Fin.castLE hr a)‖ ^ 2 ≤ (r : ℝ) * (η * t) ^ 2 :=
            (Finset.sum_le_sum fun a _ ↦ by
              have ha := hw (Fin.castLE hr a) trivial
              simp only [Fin.val_castLE, a.2, ↓reduceIte, Set.mem_sdiff,
                mem_closedBall_zero_iff] at ha
              exact pow_le_pow_left₀ (norm_nonneg _) ha.1 2).trans_eq (by simp)
          rw [mul_div_assoc', le_div_iff₀ (pow_pos (hA_pos w hw) _), mul_comm]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hA_pos w hw).le hsum_le _)
            (sq_nonneg _)) ((hbdd t ht0 ht1).trans (le_max_right 0 B))
    let ρ : Fin d → ℝ := fun i ↦ if i.1 < r then (3 / 4) * t else 1 / 4
    have hρ_pos (i : Fin d) : 0 < ρ i := by dsimp only [ρ]; split_ifs <;> positivity
    have htorus : ∀ y ∈ Set.univ.pi (fun i ↦ sphere ((0 : Fin d → ℂ) i) (ρ i)), ‖v y‖ ≤
        Real.sqrt ((((r : ℝ) * η ^ 2) ^ (d + ord + 1) / c_vol) * max 0 B) * t ^ (ord + 1) := by
      intro y hy; let ζ : Fin d → ℂ := fun i ↦ z₀ i + (η : ℂ) * y i
      have hcb_sub : closedBall ζ ((η / 8) * t) ⊆ A := fun w hw i _ ↦ by
        have hwi : ‖w i - ζ i‖ ≤ (η / 8) * t := by
          have h := (dist_pi_le_iff (by positivity)).mp (mem_closedBall.mp hw) i
          simpa only [dist_eq_norm] using h
        have hζi : ‖ζ i - z₀ i‖ = η * ρ i := by
          have hyi : ‖y i‖ = ρ i := by
            simpa only [Pi.zero_apply, mem_sphere_zero_iff_norm] using hy i trivial
          simp only [ζ, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hη.le, hyi]
        by_cases hi : i.1 < r
        · simp only [hi, ↓reduceIte, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff,
            not_lt]
          have hζn : ‖ζ i‖ = (3 / 4) * (η * t) := by
            rw [show z₀ i = 0 by simpa only [Fin.castLE_mk] using hz₀ ⟨i.1, hi⟩, sub_zero] at hζi
            simp only [ρ, hi, ↓reduceIte] at hζi; linarith
          constructor <;> nlinarith [norm_sub_norm_le (w i) (ζ i), norm_sub_norm_le (ζ i) (w i),
            norm_sub_rev (ζ i) (w i)]
        · simp only [hi, ↓reduceIte, mem_closedBall, dist_eq_norm]
          simp only [ρ, hi, ↓reduceIte] at hζi
          nlinarith [show ‖w i - z₀ i‖ ≤ ‖w i - ζ i‖ + ‖ζ i - z₀ i‖ from
            norm_sub_le_norm_sub_add_norm_sub (w i) (ζ i) (z₀ i)]
      have hsq_le : ‖v y‖ ^ 2 ≤
          ((((r : ℝ) * η ^ 2) ^ (d + ord + 1) / c_vol) * max 0 B) * (t ^ (ord + 1)) ^ 2 := by
        refine (norm_sq_le_bergmanSupConst_mul_l2 (hu.mono hA_sub) (by positivity : 0 < (η / 8) * t)
          hcb_sub (fun _ _ ↦ le_rfl) (by simpa only [neg_zero, Real.exp_zero, mul_one] using
            hu_sq_int) hA_l2_le).trans_eq ?_
        dsimp only [bergmanSupConst, c_vol]; rw [Real.exp_zero, mul_one,
          show (Real.pi * ((η / 8) * t) ^ 2) ^ d = (Real.pi * (η / 8) ^ 2) ^ d * t ^ (2 * d) by
            rw [mul_pow (η / 8) t 2, ← mul_assoc, mul_pow, ← pow_mul],
          show ((r : ℝ) * (η * t) ^ 2) ^ (d + ord + 1) = ((r : ℝ) * η ^ 2) ^ (d + ord + 1) *
            (t ^ (2 * d) * (t ^ (ord + 1)) ^ 2) by
              rw [mul_pow η t 2, ← mul_assoc, mul_pow, ← pow_mul, show t ^ (2 * (d + ord + 1)) =
                t ^ (2 * d) * (t ^ (ord + 1)) ^ 2 by rw [← pow_mul, ← pow_add]; congr 1; omega]]
        field_simp [(pow_pos ht0 (2 * d)).ne', hc_vol_pos.ne']
      have hrt := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)] at hrt
    have hce := Complex.norm_cauchyPowerCoeff_le hρ_pos htorus α
    rw [← Complex.holomorphicTaylorCoeff_eq_cauchyPowerCoeff (isOpen_unitPolydisc d) hv_holo
      hρ_pos (fun y hy ↦ mem_unitPolydisc_iff.mpr fun i ↦ by
        have hi : ‖y i‖ ≤ ρ i := by
          simpa only [Pi.zero_apply, mem_closedBall, dist_zero_right] using hy i trivial
        dsimp only [ρ] at hi; split_ifs at hi <;> linarith) α,
      show ∏ i : Fin d, (ρ i)⁻¹ ^ α i = (4 / 3 : ℝ) ^ (∑ i : Fin d, α i) *
        t⁻¹ ^ (∑ i : Fin d, α i) by
          rw [← mul_pow, ← Finset.prod_pow_eq_pow_sum]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          by_cases hi : i.1 < r
          · simp only [ρ, hi, ↓reduceIte]; congr 1; field_simp [ht0.ne']
          · simp only [hα_supp i (not_lt.mp hi), pow_zero]] at hce
    have hpow_t : t ^ (ord + 1) * t⁻¹ ^ (∑ i : Fin d, α i) ≤ t := by
      rw [show t ^ (ord + 1) * t⁻¹ ^ (∑ i : Fin d, α i) = t ^ (ord - ∑ i : Fin d, α i) * t by
        rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_pos ht0 _).ne', mul_right_comm, ← pow_add,
          Nat.sub_add_cancel hα_ord, pow_succ]]
      exact mul_le_of_le_one_left ht0.le (pow_le_one₀ ht0.le (by linarith))
    exact (by dsimp only [C_bd]; linarith [hce] : _ ≤ C_bd * _).trans
      (mul_le_mul_of_nonneg_left hpow_t (by positivity))
  have htc0 : Complex.holomorphicTaylorCoeff v 0 α = 0 :=
    norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ by
      have hC_nn : 0 ≤ C_bd := by positivity
      let t : ℝ := min (1 / 4) (ε / (C_bd + 1))
      have htε : C_bd * t ≤ ε := (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_nn).trans
        (by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith)
      linarith [htc_le t (lt_min (by norm_num) (div_pos hε (by linarith)))
        ((min_le_left _ _).trans_lt (by norm_num))])
  have hv0 : Complex.mixedPartialDeriv α v 0 = 0 := by
    rw [Complex.mixedPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff hv_holo α, htc0,
      mul_zero]
  rw [show Complex.mixedPartialDeriv α v 0 = ((η : ℂ) ^ (∑ j : Fin d, α j)) *
    Complex.mixedPartialDeriv α u z₀ by
      simpa only [Complex.mixedPartialDeriv_def, v, id_eq, Pi.zero_apply, mul_zero, add_zero] using
        foldr_coordIteratedDeriv_comp_affine id α u (η : ℂ) z₀ 0] at hv0
  exact (mul_eq_zero.mp hv0).resolve_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hη.ne'))

/-! ### 4. Main Theorem: $L^2$- and Sup-Norm-Controlled Holomorphic Jet Extension -/

private def hermiteUnit (u : ℝ) : ℝ :=
  if u ≤ 0 then 1 else if 1 ≤ u then 0 else 1 - 3 * u ^ 2 + 2 * u ^ 3

private def hermiteUnitDeriv (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 0 else 6 * u * (u - 1)

private lemma hermiteUnit_symm (u : ℝ) : hermiteUnit (1 - u) = 1 - hermiteUnit u := by
  dsimp only [hermiteUnit]
  rcases le_or_gt u 0 with h0 | h0
  · simp [h0, show ¬ (1 - u ≤ 0) by linarith, show (1 : ℝ) ≤ 1 - u by linarith]
  · rcases le_or_gt 1 u with h1 | h1
    · simp [not_le.mpr h0, h1, show 1 - u ≤ 0 by linarith]
    · simp only [not_le.mpr h0, not_le.mpr h1, show ¬ (1 - u ≤ 0) by linarith,
        show ¬ ((1 : ℝ) ≤ 1 - u) by linarith, ↓reduceIte]; ring

private lemma hermiteUnitDeriv_symm (u : ℝ) : hermiteUnitDeriv (1 - u) = hermiteUnitDeriv u := by
  dsimp only [hermiteUnitDeriv]
  rcases le_or_gt u 0 with h0 | h0
  · simp [h0, show ¬ (1 - u ≤ 0) by linarith, show (1 : ℝ) ≤ 1 - u by linarith]
  · rcases le_or_gt 1 u with h1 | h1
    · simp [not_le.mpr h0, h1, show 1 - u ≤ 0 by linarith]
    · simp only [not_le.mpr h0, not_le.mpr h1, show ¬ (1 - u ≤ 0) by linarith,
        show ¬ ((1 : ℝ) ≤ 1 - u) by linarith, ↓reduceIte]; ring

private lemma hermiteUnit_bounds (u : ℝ) : 0 ≤ hermiteUnit u ∧ hermiteUnit u ≤ 1 := by
  dsimp only [hermiteUnit]; split_ifs with h1 h2
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · push Not at h1 h2
    exact ⟨by rw [show 1 - 3 * u ^ 2 + 2 * u ^ 3 = (1 - u) ^ 2 * (1 + 2 * u) by ring]; positivity,
      by nlinarith [sq_nonneg u]⟩

private lemma abs_hermiteUnitDeriv_le (u : ℝ) : |hermiteUnitDeriv u| ≤ 3 / 2 := by
  dsimp only [hermiteUnitDeriv]; split_ifs with h1 h2
  · norm_num
  · norm_num
  · push Not at h1 h2; rw [abs_le]; exact ⟨by nlinarith [sq_nonneg (2 * u - 1)], by nlinarith⟩

private lemma hasDerivAt_hermiteUnit_lt_one {u : ℝ} (hu : u < 1) :
    HasDerivAt hermiteUnit (hermiteUnitDeriv u) u := by
  let p : ℝ → ℝ := fun s ↦ 1 - 3 * s ^ 2 + 2 * s ^ 3
  have hp (s : ℝ) : HasDerivAt p (6 * s * (s - 1)) s :=
    (((hasDerivAt_const s (1 : ℝ)).sub (((hasDerivAt_id s).pow 2).const_mul 3)).add
      (((hasDerivAt_id s).pow 3).const_mul 2)).congr_deriv (by dsimp; ring)
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · rw [show hermiteUnitDeriv u = 0 by simp [hermiteUnitDeriv, hlt.le]]
    exact (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq (Filter.mem_of_superset
      (isOpen_Iio.mem_nhds hlt) fun s hs ↦ show hermiteUnit s = 1 by simp [hermiteUnit, hs.le])
  · rw [show hermiteUnitDeriv 0 = 0 by simp [hermiteUnitDeriv]]
    exact (((hasDerivWithinAt_const (0 : ℝ) (Iic 0) (1 : ℝ)).congr (fun s hs ↦ by
        simp [hermiteUnit, Set.mem_Iic.mp hs]) (by simp [hermiteUnit])).union
      ((by simpa using hp 0 : HasDerivAt p 0 0).hasDerivWithinAt.congr_of_eventuallyEq (by
        filter_upwards [Ico_mem_nhdsGE (zero_lt_one' ℝ)] with s hs
        by_cases h0 : s ≤ 0
        · obtain rfl : s = 0 := le_antisymm h0 hs.1; norm_num [hermiteUnit, p]
        · simp [hermiteUnit, h0, not_le.mpr hs.2, p])
        (by norm_num [hermiteUnit, p]))).hasDerivAt (by rw [Set.Iic_union_Ici]; exact univ_mem)
  · rw [show hermiteUnitDeriv u = 6 * u * (u - 1) by
      simp [hermiteUnitDeriv, not_le.mpr hgt, not_le.mpr hu]]
    exact (hp u).congr_of_eventuallyEq (Filter.mem_of_superset
      ((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).mem_nhds ⟨hgt, hu⟩) fun s hs ↦ show hermiteUnit s = p s
        by simp [hermiteUnit, not_le.mpr hs.1, not_le.mpr hs.2, p])

private lemma hasDerivAt_hermiteUnit (u : ℝ) : HasDerivAt hermiteUnit (hermiteUnitDeriv u) u := by
  by_cases hu : u < 1
  · exact hasDerivAt_hermiteUnit_lt_one hu
  · simpa only [hermiteUnitDeriv_symm, zero_sub, mul_neg, mul_one, neg_neg] using
      ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_hermiteUnit_lt_one (by linarith : 1 - u < 1))
        |>.comp u ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)))).congr_of_eventuallyEq
        (.of_forall fun s ↦ by dsimp only [Pi.sub_apply, Function.comp_apply]
                               rw [hermiteUnit_symm]; ring)

private lemma contDiff_hermiteUnit : ContDiff ℝ 1 hermiteUnit := by
  rw [contDiff_one_iff_deriv, show deriv hermiteUnit = hermiteUnitDeriv from
    funext fun u ↦ (hasDerivAt_hermiteUnit u).deriv]
  exact ⟨fun u ↦ (hasDerivAt_hermiteUnit u).differentiableAt,
    Continuous.if_le continuous_const (Continuous.if_le continuous_const (by fun_prop)
      continuous_const continuous_id fun u hu ↦ by rw [← hu]; norm_num) continuous_id
      continuous_const fun u hu ↦ by simp [hu]⟩

private lemma dbar_cutoff_norm_sq_le {d r : ℕ} (hr : r ≤ d) {T : Set (Fin d → ℂ)} (hT : IsOpen T)
    {ρ : ℝ} (hρ : 0 < ρ) {h g : (Fin d → ℂ) → ℂ} (hh : DifferentiableOn ℂ h T)
    (hg : ∀ y ∈ T, g y = (hermiteUnit
      (2 * ((∑ a : Fin r, ‖y (Fin.castLE hr a)‖ ^ 2) / ρ ^ 2) - 1 / 2) : ℂ) * h y)
    {z : Fin d → ℂ} (hzT : z ∈ T)
    (hle : ∑ a : Fin r, ‖z (Fin.castLE hr a)‖ ^ 2 ≤ (3 / 4 : ℝ) * ρ ^ 2) :
    ∑ j : Fin d, ‖TauCeti.conjWirtingerDeriv g z (Pi.single j 1)‖ ^ 2 ≤
      (7 / ρ ^ 2) * ‖h z‖ ^ 2 := by
  let u : (Fin d → ℂ) → ℝ := fun y ↦ 2 * ((∑ a : Fin r, ‖y (Fin.castLE hr a)‖ ^ 2) / ρ ^ 2) - 1 / 2
  let χ : (Fin d → ℂ) → ℝ := fun y ↦ hermiteUnit (u y)
  have hχ_c1 : ContDiff ℝ 1 χ := contDiff_hermiteUnit.comp ((((ContDiff.sum fun a _ ↦
    (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℂ)
      (Fin.castLE hr a))).div_const _).const_smul (2 : ℝ)).sub contDiff_const)
  let L := ∑ a : Fin r, (2 • innerSL ℝ (z (Fin.castLE hr a))).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) (Fin.castLE hr a))
  have hcomp : HasFDerivAt (fun y : Fin d → ℂ ↦ (χ y : ℂ))
      (ofRealCLM.comp (hermiteUnitDeriv (u z) • ((2 / ρ ^ 2 : ℝ) • L))) z :=
    ofRealCLM.hasFDerivAt.comp z ((hasDerivAt_hermiteUnit (u z)).comp_hasFDerivAt z
      (((hasFDerivAt_partialNormSq hr z).const_mul (2 / ρ ^ 2)).sub_const (1 / 2 : ℝ)
        |>.congr_of_eventuallyEq (.of_forall fun y ↦ by dsimp only [u]; ring)))
  have heval (v : Fin d → ℂ) : (ofRealCLM.comp (hermiteUnitDeriv (u z) • ((2 / ρ ^ 2 : ℝ) • L))) v =
      (((2 * hermiteUnitDeriv (u z) / ρ ^ 2) * (2 * ∑ a : Fin r,
        (conj (z (Fin.castLE hr a)) * v (Fin.castLE hr a)).re) : ℝ) : ℂ) := by
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ofRealCLM_apply, smul_eq_mul, L,
      fderiv_partialNormSq_eval hr z v]; congr 1; ring
  have hfj (j : Fin d) : ‖TauCeti.conjWirtingerDeriv g z (Pi.single j 1)‖ ^ 2 ≤
      (9 / ρ ^ 4) * (if j.1 < r then ‖z j‖ ^ 2 else 0) * ‖h z‖ ^ 2 := by
    have hev : g =ᶠ[𝓝 z] fun y ↦ (ofRealCLM ∘ χ) y * h y :=
      Filter.mem_of_superset (hT.mem_nhds hzT) fun y hy ↦ hg y hy
    rw [hev.conjWirtingerDeriv_eq, DFunLike.congr_fun (TauCeti.conjWirtingerDeriv_fun_mul
      ((ofRealCLM.contDiff.comp hχ_c1).differentiable one_ne_zero z)
      ((hh.differentiableAt (hT.mem_nhds hzT)).restrictScalars ℝ)) (Pi.single j 1)]
    simp only [add_apply, smul_apply, smul_eq_mul,
      (hh.differentiableAt (hT.mem_nhds hzT)).conjWirtingerDeriv_eq_zero, zero_apply, mul_zero,
      zero_add]
    have hsum (c : ℂ) : ∑ a : Fin r, (conj (z (Fin.castLE hr a)) *
        ((c • Pi.single j (1 : ℂ)) : Fin d → ℂ) (Fin.castLE hr a)).re =
        if j.1 < r then (conj (z j) * c).re else 0 := by
      by_cases hj : j.1 < r
      · simp only [hj, ↓reduceIte]; let a₀ : Fin r := ⟨j.1, hj⟩
        rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [Pi.single_eq_of_ne
          (fun h : Fin.castLE hr a = j ↦ ha (Fin.ext (by simpa [a₀] using congrArg Fin.val h)))])
          (fun h ↦ absurd (Finset.mem_univ a₀) h), show Fin.castLE hr a₀ = j from Fin.ext rfl]
        simp
      · simp only [hj, ↓reduceIte]; exact Finset.sum_eq_zero fun a _ ↦ by
          simp [Pi.single_eq_of_ne (fun h : Fin.castLE hr a = j ↦ hj (h ▸ a.2))]
    have hcw : TauCeti.conjWirtingerDeriv (fun y ↦ (χ y : ℂ)) z (Pi.single j 1) =
        if j.1 < r then ((2 * hermiteUnitDeriv (u z) / ρ ^ 2 : ℝ) : ℂ) * z j else 0 := by
      rw [TauCeti.conjWirtingerDeriv_apply, hcomp.fderiv, heval (Pi.single j 1),
        heval (I • Pi.single j 1), hsum I,
        show (Pi.single j (1 : ℂ) : Fin d → ℂ) = (1 : ℂ) • Pi.single j 1 by simp, hsum 1]
      by_cases hj : j.1 < r; · simp only [hj, ↓reduceIte]; apply Complex.ext <;> simp <;> ring
      · simp [hj]
    change ‖h z * TauCeti.conjWirtingerDeriv (fun y ↦ (χ y : ℂ)) z (Pi.single j 1)‖ ^ 2 ≤ _
    rw [hcw]; by_cases hj : j.1 < r
    · simp only [hj, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, abs_div,
        abs_of_pos (sq_pos_of_pos hρ), abs_mul, abs_two]
      have hdiv : (2 * |hermiteUnitDeriv (u z)| / ρ ^ 2) ^ 2 ≤ 9 / ρ ^ 4 := by
        have h9 : (2 * |hermiteUnitDeriv (u z)|) ^ 2 ≤ 9 := by
          nlinarith [abs_hermiteUnitDeriv_le (u z), abs_nonneg (hermiteUnitDeriv (u z))]
        rw [div_pow, show (ρ ^ 2) ^ 2 = ρ ^ 4 by ring]
        exact div_le_div_of_nonneg_right h9 (by positivity)
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv (sq_nonneg ‖z j‖))
        (sq_nonneg ‖h z‖)
      nlinarith
    · simp [hj]
  have hsum_r : ∑ j : Fin d, (if j.1 < r then ‖z j‖ ^ 2 else 0) =
      ∑ a : Fin r, ‖z (Fin.castLE hr a)‖ ^ 2 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
      show Finset.univ.filter (fun i : Fin d ↦ i.1 < r) = Finset.univ.map (Fin.castLEEmb hr) by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castLEEmb_apply]; exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩,
      Finset.sum_map]; rfl
  have halg : (9 / ρ ^ 4) * ((3 / 4 : ℝ) * ρ ^ 2) ≤ 7 / ρ ^ 2 := by
    rw [show (9 / ρ ^ 4) * ((3 / 4 : ℝ) * ρ ^ 2) = (27 / 4) / ρ ^ 2 by field_simp [hρ.ne']; ring]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ρ)
  exact ((Finset.sum_le_sum fun j _ ↦ hfj j).trans_eq (by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_r])).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
      (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right halg (sq_nonneg _)))

/-- **Jet extension from `HasNadelKawamataVanishing`:** holomorphic extension from smooth
codimension-`r` centers matching all normal mixed partials of order `≤ ord` with `cL2`/`cSup`. -/
theorem logCanonical_l2_jet_extension_of_hasNadelKawamataVanishing {d r ord : ℕ}
    (hr_pos : 0 < r) (hr : r ≤ d) {Ω : Set (Fin d → ℂ)} (hΩ : IsOpen Ω)
    {φ : (Fin d → ℂ) → ℝ} (hφ_cont : ContinuousOn φ Ω)
    {curvPos ρ R δSup Mφ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) (hδ : 0 < δSup)
    (hΩ_norm : ∀ z ∈ Ω, ∑ a : Fin r, ‖z (Fin.castLE hr a)‖ ^ 2 < R ^ 2)
    (hvan : HasNadelKawamataVanishing Ω φ r hr (d + ord + 1) curvPos) {h : (Fin d → ℂ) → ℂ}
    (hh_holo : DifferentiableOn ℂ h {z ∈ Ω | ∑ a : Fin r, ‖z (Fin.castLE hr a)‖ ^ 2 < ρ ^ 2})
    (hh_int : IntegrableOn (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z))
      {z ∈ Ω | ∑ a : Fin r, ‖z (Fin.castLE hr a)‖ ^ 2 < ρ ^ 2} volume) :
    let J : LogCanonicalJetDatum := mkLogCanonicalJetDatum d ord curvPos ρ R δSup Mφ
    let T_ρ : Set (Fin d → ℂ) := {z ∈ Ω | ∑ a : Fin r, ‖z (Fin.castLE hr a)‖ ^ 2 < ρ ^ 2}
    ∃ F : (Fin d → ℂ) → ℂ, DifferentiableOn ℂ F Ω ∧
      (∀ z₀ ∈ Ω, (∀ a : Fin r, z₀ (Fin.castLE hr a) = 0) →
        ∀ α : Fin d → ℕ, (∀ j : Fin d, r ≤ j.1 → α j = 0) → (∑ j : Fin d, α j ≤ ord) →
          Complex.mixedPartialDeriv α F z₀ = Complex.mixedPartialDeriv α h z₀) ∧
      IntegrableOn (fun z ↦ ‖F z‖ ^ 2 * Real.exp (-φ z)) Ω volume ∧
      ∫ z in Ω, ‖F z‖ ^ 2 * Real.exp (-φ z) ∂volume ≤
        J.cL2 * ∫ z in T_ρ, ‖h z‖ ^ 2 * Real.exp (-φ z) ∂volume ∧
      (∀ z₀, closedBall z₀ δSup ⊆ Ω → (∀ w ∈ closedBall z₀ δSup, φ w ≤ Mφ) →
        ‖F z₀‖ ^ 2 ≤ J.cSup * ∫ z in T_ρ, ‖h z‖ ^ 2 * Real.exp (-φ z) ∂volume) := by
  classical
  intro J T_ρ
  have hcurv : 0 < curvPos := hvan.1; have hR_pos : 0 < R := lt_of_lt_of_le hρ hρR
  let normSqR : (Fin d → ℂ) → ℝ := fun z ↦ ∑ a : Fin r, ‖z (Fin.castLE hr a)‖ ^ 2
  have hnormSqR_cont : Continuous normSqR := by fun_prop
  have hT_open : IsOpen T_ρ := hΩ.inter (isOpen_lt hnormSqR_cont continuous_const)
  have hT_sub_Ω : T_ρ ⊆ Ω := fun _ hz ↦ hz.1
  let χ : (Fin d → ℂ) → ℝ := fun z ↦ hermiteUnit (2 * (normSqR z / ρ ^ 2) - 1 / 2)
  have hχ_c1 : ContDiff ℝ 1 χ := contDiff_hermiteUnit.comp ((((ContDiff.sum fun a _ ↦
    (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℂ)
      (Fin.castLE hr a))).div_const _).const_smul (2 : ℝ)).sub contDiff_const)
  let g : (Fin d → ℂ) → ℂ := fun z ↦ if z ∈ T_ρ then (χ z : ℂ) * h z else 0
  have hg_zero_out (z : Fin d → ℂ) (hgt : (3 / 4 : ℝ) * ρ ^ 2 < normSqR z) : g z = 0 := by
    by_cases hzT : z ∈ T_ρ
    · have hge : (3 / 4 : ℝ) ≤ normSqR z / ρ ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hρ)]; linarith
      simp only [g, χ, hermiteUnit, hzT, show ¬ 2 * (normSqR z / ρ ^ 2) - 1 / 2 ≤ 0 by linarith,
        show (1 : ℝ) ≤ 2 * (normSqR z / ρ ^ 2) - 1 / 2 by linarith, ↓reduceIte, ofReal_zero,
        zero_mul]
    · simp [g, hzT]
  have hg_c1 : ContDiffOn ℝ 1 g Ω := fun z hz ↦ by
    by_cases hzT : z ∈ T_ρ
    · exact (((ofRealCLM.contDiff.comp hχ_c1).contDiffAt.mul
        (((hh_holo.contDiffOn_of_finiteDimensional (n := 1) hT_open).restrict_scalars ℝ).contDiffAt
          (hT_open.mem_nhds hzT))).congr_of_eventuallyEq (Filter.mem_of_superset
        (hT_open.mem_nhds hzT) fun y hy ↦ by simp [g, hy])).contDiffWithinAt
    · have hge : ρ ^ 2 ≤ normSqR z := not_lt.mp fun hlt ↦ hzT ⟨hz, hlt⟩
      exact (contDiffAt_const.congr_of_eventuallyEq (Filter.mem_of_superset
        ((hΩ.inter (isOpen_lt (continuous_const (y := (3 / 4 : ℝ) * ρ ^ 2)) hnormSqR_cont)).mem_nhds
          ⟨hz, show (3 / 4 : ℝ) * ρ ^ 2 < normSqR z by nlinarith [sq_pos_of_pos hρ]⟩)
        fun y hy ↦ hg_zero_out y hy.2)).contDiffWithinAt
  let f : Fin d → (Fin d → ℂ) → ℂ := fun j z ↦ TauCeti.conjWirtingerDeriv g z (Pi.single j 1)
  have hg_weak : Complex.HasWeakDelBarOn volume Ω g f :=
    Complex.hasWeakDelBarOn_of_contDiffOn hΩ hg_c1
  have hf_closed : Complex.IsWeakDelBarClosedOn volume Ω f := hg_weak.isWeakDelBarClosedOn
  have hf_zero_gt {z : Fin d → ℂ} (hz : z ∈ Ω) (hgt : (3 / 4 : ℝ) * ρ ^ 2 < normSqR z) :
      ∑ j : Fin d, ‖f j z‖ ^ 2 = 0 := Finset.sum_eq_zero fun j _ ↦ by
    have hev : g =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := Filter.mem_of_superset ((hΩ.inter (isOpen_lt
      (continuous_const (y := (3 / 4 : ℝ) * ρ ^ 2)) hnormSqR_cont)).mem_nhds ⟨hz, hgt⟩)
      fun y hy ↦ hg_zero_out y hy.2
    dsimp only [f]; rw [hev.conjWirtingerDeriv_eq, TauCeti.conjWirtingerDeriv_apply]; simp
  let I_h : ℝ := ∫ z in T_ρ, ‖h z‖ ^ 2 * Real.exp (-φ z) ∂volume
  have hIh_nn : 0 ≤ I_h := setIntegral_nonneg hT_open.measurableSet fun _ _ ↦ by positivity
  have hT_ind_int (c : ℝ) : IntegrableOn (T_ρ.indicator fun z ↦ c * (‖h z‖ ^ 2 * Real.exp (-φ z)))
      Ω volume := (integrable_indicator_iff hT_open.measurableSet).mpr <| by
    rw [IntegrableOn, Measure.restrict_restrict_of_subset hT_sub_Ω]; exact hh_int.const_mul c
  have hT_ind_eq (c : ℝ) : ∫ z in Ω, T_ρ.indicator (fun z ↦ c * (‖h z‖ ^ 2 * Real.exp (-φ z))) z
      ∂volume = c * I_h := by
    rw [integral_indicator hT_open.measurableSet, Measure.restrict_restrict_of_subset hT_sub_Ω,
      integral_const_mul]
  let mOrd : ℕ := d + ord + 1; let δ_seq (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
  let Φ_seq (k : ℕ) (z : Fin d → ℂ) : ℝ := φ z + (mOrd : ℝ) * Real.log (normSqR z + (δ_seq k) ^ 2)
  have hpos_s (k : ℕ) (z : Fin d → ℂ) : 0 < normSqR z + (δ_seq k) ^ 2 :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (sq_pos_of_pos (by positivity : 0 < δ_seq k))
  have hΦ_cont (k : ℕ) : ContinuousOn (Φ_seq k) Ω := hφ_cont.add (continuousOn_const.mul
    ((hnormSqR_cont.add continuous_const).continuousOn.log fun z _ ↦ (hpos_s k z).ne'))
  have hexp_Φ (k : ℕ) (z : Fin d → ℂ) : Real.exp (-Φ_seq k z) =
      Real.exp (-φ z) / (normSqR z + (δ_seq k) ^ 2) ^ mOrd := exp_neg_add_mul_log (hpos_s k z)
  let B₀ : ℝ := (7 / (curvPos * ρ ^ 2)) * (4 / ρ ^ 2) ^ mOrd * I_h
  have hB₀_nn : 0 ≤ B₀ := by positivity
  have hg_eq_h_in (z : Fin d → ℂ) (hz : z ∈ Ω) (hlt : normSqR z < (1 / 4 : ℝ) * ρ ^ 2) :
      g z = h z := by
    have hzT : z ∈ T_ρ := ⟨hz, by nlinarith [sq_pos_of_pos hρ]⟩
    have hq : normSqR z / ρ ^ 2 ≤ 1 / 4 := by rw [div_le_iff₀ (sq_pos_of_pos hρ)]; linarith
    simp only [g, χ, hermiteUnit, hzT, show 2 * (normSqR z / ρ ^ 2) - 1 / 2 ≤ 0 by linarith,
      ↓reduceIte, ofReal_one, one_mul]
  have hstep_k (k : ℕ) : ∃ u : (Fin d → ℂ) → ℂ, Complex.HasWeakDelBarOn volume Ω u f ∧
      IntegrableOn (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-Φ_seq k z)) Ω volume ∧
      ∫ z in Ω, ‖u z‖ ^ 2 * Real.exp (-Φ_seq k z) ∂volume ≤ B₀ := by
    have hsum_pt (z : Fin d → ℂ) (hz : z ∈ Ω) : (∑ j : Fin d, ‖f j z‖ ^ 2) * Real.exp (-Φ_seq k z)
        ≤ T_ρ.indicator (fun z ↦
          ((7 / ρ ^ 2) * (4 / ρ ^ 2) ^ mOrd) * (‖h z‖ ^ 2 * Real.exp (-φ z))) z := by
      by_cases hzT : z ∈ T_ρ
      · rw [indicator_of_mem hzT]
        by_cases hlt : normSqR z < (1 / 4 : ℝ) * ρ ^ 2
        · rw [Finset.sum_eq_zero fun j _ ↦ by
            have hev : g =ᶠ[𝓝 z] h := Filter.mem_of_superset ((hΩ.inter (isOpen_lt hnormSqR_cont
              (continuous_const (y := (1 / 4 : ℝ) * ρ ^ 2)))).mem_nhds ⟨hz, hlt⟩)
              fun y hy ↦ hg_eq_h_in y hy.1 hy.2
            simp [f, hev.conjWirtingerDeriv_eq,
              (hh_holo.differentiableAt (hT_open.mem_nhds hzT)).conjWirtingerDeriv_eq_zero],
            zero_mul]; positivity
        · by_cases hgt : (3 / 4 : ℝ) * ρ ^ 2 < normSqR z
          · rw [hf_zero_gt hz hgt, zero_mul]; positivity
          · have hf7 : ∑ j : Fin d, ‖f j z‖ ^ 2 ≤ (7 / ρ ^ 2) * ‖h z‖ ^ 2 :=
              dbar_cutoff_norm_sq_le hr hT_open hρ hh_holo
                (fun y hy ↦ by simp only [g, hy, ↓reduceIte, χ, normSqR]) hzT (not_lt.mp hgt)
            have hpow_le : ((normSqR z + (δ_seq k) ^ 2) ^ mOrd)⁻¹ ≤ (4 / ρ ^ 2) ^ mOrd := by
              rw [← inv_pow]; refine pow_le_pow_left₀ (by positivity) ?_ _
              rw [inv_le_comm₀ (hpos_s k z) (by positivity)]
              linarith [not_lt.mp hlt, show (4 / ρ ^ 2)⁻¹ = ρ ^ 2 / 4 by field_simp [hρ.ne'],
                sq_nonneg (δ_seq k)]
            rw [hexp_Φ k z, div_eq_mul_inv]
            linarith [mul_le_mul hf7 (mul_le_mul_of_nonneg_left hpow_le (Real.exp_nonneg (-φ z)))
              (by positivity) (by positivity)]
      · rw [indicator_of_notMem hzT, hf_zero_gt hz (by
          have hge : ρ ^ 2 ≤ normSqR z := not_lt.mp fun hlt ↦ hzT ⟨hz, hlt⟩
          nlinarith [sq_pos_of_pos hρ]), zero_mul]
    have hf_int_k (j : Fin d) : IntegrableOn (fun z ↦ ‖f j z‖ ^ 2 * Real.exp (-Φ_seq k z)) Ω
        volume := integrableOn_norm_sq_exp_neg_of_le hΩ.measurableSet
      (hT_ind_int ((7 / ρ ^ 2) * (4 / ρ ^ 2) ^ mOrd)) (hf_closed.locallyIntegrableOn j
        |>.aestronglyMeasurable) (hΦ_cont k) fun z hz ↦ (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun i : Fin d ↦ ‖f i z‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ j)) (Real.exp_nonneg _)).trans (hsum_pt z hz)
    obtain ⟨u, hu_w, hu_int, hu_le⟩ := hvan.2 (by positivity : 0 < δ_seq k) hf_closed hf_int_k
    refine ⟨u, hu_w, hu_int, hu_le.trans ?_⟩
    rw [show ∑ j : Fin d, ∫ z in Ω, ‖f j z‖ ^ 2 * Real.exp (-Φ_seq k z) ∂volume =
        ∫ z in Ω, (∑ j : Fin d, ‖f j z‖ ^ 2) * Real.exp (-Φ_seq k z) ∂volume by
      rw [← integral_finsetSum Finset.univ fun j _ ↦ hf_int_k j]
      exact setIntegral_congr_fun hΩ.measurableSet fun z _ ↦ by rw [Finset.sum_mul]]
    have hmono := setIntegral_mono_on ((integrable_finsetSum Finset.univ fun j _ ↦ hf_int_k j).congr
      (.of_forall fun z ↦ by dsimp; rw [Finset.sum_mul]))
      (hT_ind_int ((7 / ρ ^ 2) * (4 / ρ ^ 2) ^ mOrd)) hΩ.measurableSet hsum_pt
    rw [hT_ind_eq] at hmono
    exact (mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hcurv.le)).trans_eq (by
      dsimp only [B₀]; field_simp [hcurv.ne', hρ.ne'])
  choose u_seq hu_w hu_int hu_le using hstep_k
  obtain ⟨K, hK_mono, hK_cpt, hK_sub, _, hK_union, hK_cov⟩ :=
    Complex.exists_compact_exhaustion_open hΩ
  have hu_φ_le (k : ℕ) : IntegrableOn (fun z ↦ ‖u_seq k z‖ ^ 2 * Real.exp (-φ z)) Ω volume ∧
      ∫ z in Ω, ‖u_seq k z‖ ^ 2 * Real.exp (-φ z) ∂volume ≤
        (R ^ 2 + (δ_seq k) ^ 2) ^ mOrd * B₀ := by
    have hpt (z : Fin d → ℂ) (hz : z ∈ Ω) : ‖u_seq k z‖ ^ 2 * Real.exp (-φ z) ≤
        (R ^ 2 + (δ_seq k) ^ 2) ^ mOrd * (‖u_seq k z‖ ^ 2 * Real.exp (-Φ_seq k z)) := by
      rw [hexp_Φ k z, ← mul_assoc, mul_div_assoc', le_div_iff₀ (pow_pos (hpos_s k z) _)]
      nlinarith [pow_le_pow_left₀ (hpos_s k z).le (by linarith [hΩ_norm z hz] :
        normSqR z + (δ_seq k) ^ 2 ≤ R ^ 2 + (δ_seq k) ^ 2) mOrd,
        mul_nonneg (sq_nonneg ‖u_seq k z‖) (Real.exp_nonneg (-φ z))]
    have hint := integrableOn_norm_sq_exp_neg_of_le hΩ.measurableSet ((hu_int k).const_mul _)
      (hu_w k).locallyIntegrableOn.aestronglyMeasurable hφ_cont hpt
    exact ⟨hint, setIntegral_le_mul_of_le hΩ.measurableSet (by positivity) hint (hu_int k) hpt
      (hu_le k)⟩
  have hKm_data (m : ℕ) : ∃ Mm : ℝ, ∀ k : ℕ, MemLp (u_seq k) 2 (volume.restrict (K m)) ∧
      ∫ z in K m, ‖u_seq k z‖ ^ 2 ∂volume ≤ Mm := by
    obtain ⟨Mφ, hMφ⟩ := (hK_cpt m).exists_bound_of_continuousOn
      (Real.continuous_exp.comp_continuousOn (hφ_cont.mono (hK_sub m)))
    refine ⟨max 0 Mφ * ((R ^ 2 + 1) ^ mOrd * B₀), fun k ↦ ?_⟩
    have hδ1 : (δ_seq k) ^ 2 ≤ 1 := by
      have hle : δ_seq k ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      nlinarith [show 0 < δ_seq k by positivity]
    have hsq_pt (z : Fin d → ℂ) (hz : z ∈ K m) :
        ‖u_seq k z‖ ^ 2 ≤ max 0 Mφ * (‖u_seq k z‖ ^ 2 * Real.exp (-φ z)) := by
      have hb : Real.exp (φ z) ≤ Mφ := by
        simpa [Real.norm_of_nonneg (Real.exp_nonneg _)] using hMφ z hz
      exact mul_exp_neg_le_of_exp_le (hb.trans (le_max_right _ _)) (sq_nonneg _)
    have hmeas_k := ((hu_w k).locallyIntegrableOn.mono_set (hK_sub m)).aestronglyMeasurable
    have hsq_int : IntegrableOn (fun z ↦ ‖u_seq k z‖ ^ 2) (K m) volume :=
      (((hu_φ_le k).1.mono_set (hK_sub m)).const_mul _).mono' (hmeas_k.norm.pow 2)
        ((ae_restrict_mem (hK_cpt m).isClosed.measurableSet).mono fun z hz ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq_pt z hz)
    exact ⟨(memLp_two_iff_integrable_sq_norm hmeas_k).2 hsq_int,
      setIntegral_le_mul_of_le (hK_cpt m).isClosed.measurableSet (le_max_left _ _) hsq_int
        ((hu_φ_le k).1.mono_set (hK_sub m)) hsq_pt ((setIntegral_mono_set (hu_φ_le k).1
          (ae_of_all _ fun _ ↦ by positivity) (Eventually.of_forall (hK_sub m))).trans
          ((hu_φ_le k).2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
            (by linarith) _) hB₀_nn)))⟩
  choose M_K hM_K using hKm_data
  obtain ⟨u_lim, σ, hσ_mono, hu_loc, hu_mem, hweak_Km, hweak_test⟩ :=
    Complex.exists_weak_l2_loc_subseq (α := Unit) (μ := volume) hΩ hK_mono hK_cpt hK_sub hK_union
      hK_cov (u := fun k _ ↦ u_seq k) (M := M_K) (N := fun _ ↦ 0) fun m k _ _ ↦ hM_K m k
  have hu_lim_weak : Complex.HasWeakDelBarOn volume Ω (u_lim ()) f :=
    ⟨hu_loc (), fun j ↦ hf_closed.locallyIntegrableOn j, fun η hη hηc hηΩ j ↦ by
      have hdf := (hη.of_le (by simp)).continuous_fderiv one_ne_zero
      have hcont : Continuous fun z ↦ TauCeti.conjWirtingerDeriv η z (Pi.single j 1) := by
        simp only [TauCeti.conjWirtingerDeriv_apply]
        exact (((hdf.clm_apply continuous_const).add ((hdf.clm_apply continuous_const).const_smul
          I)).const_smul (2 : ℂ)⁻¹)
      have hdbar_ts : tsupport (fun z ↦ TauCeti.conjWirtingerDeriv η z (Pi.single j 1)) ⊆
          tsupport η := closure_minimal (fun z hz ↦ by_contra fun hz0 ↦ hz <| by
        change TauCeti.conjWirtingerDeriv η z (Pi.single j 1) = 0
        simp [(notMem_tsupport_iff_eventuallyEq.1 hz0).conjWirtingerDeriv_eq]) (isClosed_tsupport η)
      exact tendsto_nhds_unique (hweak_test () _ hcont
        (HasCompactSupport.of_support_subset_isCompact hηc ((subset_tsupport _).trans hdbar_ts))
        (hdbar_ts.trans hηΩ)) (by
          simpa only [fun k ↦ (hu_w (σ k)).2.2 η hη hηc hηΩ j] using tendsto_const_nhds)⟩
  obtain ⟨F, hF_holo, hF_ae⟩ := (by simpa only [sub_self] using hg_weak.sub hu_lim_weak :
    Complex.HasWeakDelBarOn volume Ω (g - u_lim ()) 0).exists_differentiableOn_ae_eq hΩ
  let u_hol : (Fin d → ℂ) → ℂ := fun z ↦ g z - F z
  have hu_ae : u_lim () =ᵐ[volume.restrict Ω] u_hol :=
    hF_ae.mono fun z hz ↦ by dsimp only [u_hol, Pi.sub_apply] at hz ⊢; linear_combination -hz
  have hδσ0 : Tendsto (fun k ↦ δ_seq (σ k)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp
      hσ_mono.tendsto_atTop
  have hweak_sub {m : ℕ} {S : Set (Fin d → ℂ)} (hSm : S ⊆ K m) (hS_meas : MeasurableSet S)
      (q : (Fin d → ℂ) → ℂ) (hq : MemLp q 2 (volume.restrict S)) :
      Tendsto (fun k ↦ ∫ z in S, conj (q z) * u_seq (σ k) z ∂volume) atTop
        (𝓝 (∫ z in S, conj (q z) * u_hol z ∂volume)) := by
    have hq'_mem : MemLp (S.indicator q) 2 (volume.restrict (K m)) :=
      (memLp_two_iff_integrable_sq_norm (by rw [aestronglyMeasurable_indicator_iff hS_meas,
        Measure.restrict_restrict_of_subset hSm]; exact hq.aestronglyMeasurable)).2 (by
        rw [show (fun z ↦ ‖S.indicator q z‖ ^ 2) = S.indicator (fun z ↦ ‖q z‖ ^ 2) by
            ext z; by_cases hz : z ∈ S <;> simp [hz],
          integrable_indicator_iff hS_meas, IntegrableOn, Measure.restrict_restrict_of_subset hSm]
        exact (memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).1 hq)
    have hpair (v : (Fin d → ℂ) → ℂ) : ∫ z in K m, conj (S.indicator q z) * v z ∂volume =
        ∫ z in S, conj (q z) * v z ∂volume := by
      rw [show (fun z ↦ conj (S.indicator q z) * v z) = S.indicator (fun z ↦ conj (q z) * v z) by
          ext z; by_cases hz : z ∈ S <;> simp [hz],
        integral_indicator hS_meas, Measure.restrict_restrict_of_subset hSm]
    have heq_t : ∫ z in S, conj (q z) * u_lim () z ∂volume =
        ∫ z in S, conj (q z) * u_hol z ∂volume := integral_congr_ae ((hu_ae.filter_mono
      (ae_mono (Measure.restrict_mono (hSm.trans (hK_sub m)) le_rfl))).mono fun z hz ↦ by
        dsimp; rw [hz])
    simpa only [hpair, heq_t] using hweak_Km m () (S.indicator q) hq'_mem
  have hu_hol_mem (m : ℕ) : MemLp u_hol 2 (volume.restrict (K m)) :=
    (hu_mem m ()).ae_eq (hu_ae.filter_mono (ae_mono (Measure.restrict_mono (hK_sub m) le_rfl)))
  have hR_nn : 0 ≤ R ^ (2 * mOrd) * B₀ := by positivity
  obtain ⟨hu_hol_int, hu_hol_le⟩ :=
    Complex.integrableOn_and_integral_sum_norm_sq_exp_neg_le_of_compact_exhaustion (α := Unit)
      (μ := volume) hΩ hK_mono hK_cpt hK_sub hK_union hφ_cont (u := fun _ ↦ u_hol)
      (fun m _ ↦ hu_hol_mem m) hR_nn fun m ↦ by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_nsmul]
        refine le_of_forall_pos_le_add fun ε hε ↦ integral_norm_sq_exp_neg_le_of_weak_lsc
          (hK_cpt m) (hφ_cont.mono (hK_sub m)) (fun _ ↦ hφ_cont.mono (hK_sub m))
          (fun _ _ ↦ tendsto_const_nhds) (hu_hol_mem m) (fun k ↦ (hM_K m (σ k)).1)
          (hweak_sub Subset.rfl (hK_cpt m).isClosed.measurableSet) (add_nonneg hR_nn hε.le) (by
            have hlim_R : Tendsto (fun k ↦ (R ^ 2 + (δ_seq (σ k)) ^ 2) ^ mOrd * B₀) atTop
                (𝓝 (R ^ (2 * mOrd) * B₀)) := by
              have h1 := (((tendsto_const_nhds (x := R ^ 2)).add (hδσ0.pow 2)).pow mOrd).mul_const
                B₀
              rwa [zero_pow two_ne_zero, add_zero, ← pow_mul] at h1
            filter_upwards [hlim_R.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε))] with k hk
            exact (setIntegral_mono_set (hu_φ_le (σ k)).1 (ae_of_all _ fun _ ↦ by positivity)
              (Eventually.of_forall (hK_sub m))).trans ((hu_φ_le (σ k)).2.trans hk.le))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_nsmul]
    at hu_hol_int hu_hol_le
  have hg_pt (z : Fin d → ℂ) : ‖g z‖ ^ 2 * Real.exp (-φ z) ≤
      T_ρ.indicator (fun z ↦ 1 * (‖h z‖ ^ 2 * Real.exp (-φ z))) z := by
    by_cases hzT : z ∈ T_ρ
    · rw [indicator_of_mem hzT, one_mul]
      simp only [g, hzT, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hb := hermiteUnit_bounds (2 * (normSqR z / ρ ^ 2) - 1 / 2)
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith))
        (Real.exp_nonneg _)
    · rw [indicator_of_notMem hzT]; simp [g, hzT]
  have hg_int := integrableOn_norm_sq_exp_neg_of_le hΩ.measurableSet (hT_ind_int 1)
    (hg_c1.continuousOn.aestronglyMeasurable hΩ.measurableSet) hφ_cont fun z _ ↦ hg_pt z
  have hg_le : ∫ z in Ω, ‖g z‖ ^ 2 * Real.exp (-φ z) ∂volume ≤ I_h := by
    have hmono := setIntegral_mono_on hg_int (hT_ind_int 1) hΩ.measurableSet fun z _ ↦ hg_pt z
    rwa [hT_ind_eq, one_mul] at hmono
  have hF_pt (z : Fin d → ℂ) : ‖F z‖ ^ 2 * Real.exp (-φ z) ≤
      2 * (‖g z‖ ^ 2 * Real.exp (-φ z)) + 2 * (‖u_hol z‖ ^ 2 * Real.exp (-φ z)) := by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (g z) (u_hol z)) 2
    rw [show F z = g z - u_hol z by dsimp only [u_hol]; ring]
    nlinarith [sq_nonneg (‖g z‖ - ‖u_hol z‖), Real.exp_nonneg (-φ z)]
  have hsum2_int : IntegrableOn (fun z ↦ 2 * (‖g z‖ ^ 2 * Real.exp (-φ z)) +
      2 * (‖u_hol z‖ ^ 2 * Real.exp (-φ z))) Ω volume :=
    (hg_int.const_mul 2).add (hu_hol_int.const_mul 2)
  have hF_int := integrableOn_norm_sq_exp_neg_of_le hΩ.measurableSet hsum2_int
    (hF_holo.continuousOn.aestronglyMeasurable hΩ.measurableSet) hφ_cont fun z _ ↦ hF_pt z
  have hF_le : ∫ z in Ω, ‖F z‖ ^ 2 * Real.exp (-φ z) ∂volume ≤ J.cL2 * I_h := by
    have hmono := setIntegral_mono_on hF_int hsum2_int hΩ.measurableSet fun z _ ↦ hF_pt z
    rw [integral_add (hg_int.const_mul 2) (hu_hol_int.const_mul 2), integral_const_mul,
      integral_const_mul] at hmono
    have hcoeff : 2 * (R ^ (2 * mOrd) * B₀) ≤
        16 / (curvPos * ρ ^ 2) * (2 * R / ρ) ^ (2 * (d + ord + 1)) * I_h := by
      have halg : R ^ (2 * mOrd) * (4 / ρ ^ 2) ^ mOrd = (2 * R / ρ) ^ (2 * mOrd) := by
        rw [pow_mul, pow_mul, ← mul_pow]; congr 1; field_simp [hρ.ne']; ring
      have h14 : 2 * (7 / (curvPos * ρ ^ 2)) ≤ 16 / (curvPos * ρ ^ 2) := by
        rw [show 2 * (7 / (curvPos * ρ ^ 2)) = 14 / (curvPos * ρ ^ 2) by ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      exact (by rw [← halg]; dsimp only [B₀]; ring : 2 * (R ^ (2 * mOrd) * B₀) = _).trans_le
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h14 (by positivity)) hIh_nn)
    dsimp only [J, mkLogCanonicalJetDatum, demaillyL2Const]; linarith [hmono, hg_le, hu_hol_le]
  refine ⟨F, hF_holo, fun z₀ hz₀ hz₀_Z α hα_supp hα_ord ↦ ?_, hF_int, hF_le, fun z₀ hcb hφ_le ↦
    norm_sq_le_bergmanSupConst_mul_l2 hF_holo hδ hcb hφ_le hF_int hF_le⟩
  obtain ⟨η₀, hη₀_pos, hcb_η₀⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hΩ.inter (isOpen_lt hnormSqR_cont (continuous_const (y := (1 / 4 : ℝ) * ρ ^ 2)))).mem_nhds
      ⟨hz₀, by change normSqR z₀ < _; rw [show normSqR z₀ = 0 from
        Finset.sum_eq_zero fun a _ ↦ by simp [hz₀_Z a]]; positivity⟩)
  have hball_sub_T : ball z₀ η₀ ⊆ T_ρ := fun z hz ↦
    ⟨(hcb_η₀ (ball_subset_closedBall hz)).1, by
      have h2 : normSqR z < (1 / 4 : ℝ) * ρ ^ 2 := (hcb_η₀ (ball_subset_closedBall hz)).2
      nlinarith [sq_pos_of_pos hρ]⟩
  have hu_eq_sub : EqOn u_hol (h - F) (ball z₀ η₀) := fun z hz ↦ by
    have hz1 := hcb_η₀ (ball_subset_closedBall hz)
    simp only [u_hol, hg_eq_h_in z hz1.1 hz1.2, Pi.sub_apply]
  have hu_hol_diff : DifferentiableOn ℂ u_hol (ball z₀ η₀) :=
    ((hh_holo.mono hball_sub_T).sub
      (hF_holo.mono fun z hz ↦ (hcb_η₀ (ball_subset_closedBall hz)).1)).congr hu_eq_sub
  obtain ⟨Mφ_loc, hMφ_loc⟩ := (isCompact_closedBall z₀ η₀).exists_bound_of_continuousOn
    (Real.continuous_exp.comp_continuousOn (hφ_cont.mono fun z hz ↦ (hcb_η₀ hz).1))
  have hsing_bd (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1 / 2) :
      let A := normalAnnulus r z₀ η₀ t
      ∫ w in A, ‖u_hol w‖ ^ 2 / (normSqR w) ^ mOrd ∂volume ≤ max 0 Mφ_loc * B₀ := by
    intro A; obtain ⟨hA_cpt, hA_ball, hA_pos⟩ := normalAnnulus_props hr_pos hr hz₀_Z hη₀_pos ht0 ht1
    have hA_Ω : A ⊆ Ω := fun w hw ↦ (hcb_η₀ (ball_subset_closedBall (hA_ball hw))).1
    obtain ⟨m₀, hm₀⟩ := hK_cov A hA_Ω hA_cpt
    have hcont_unwt : ContinuousOn (fun w ↦ ‖u_hol w‖ ^ 2 / (normSqR w) ^ mOrd) A :=
      ((hu_hol_diff.continuousOn.mono hA_ball).norm.pow 2).div
        (hnormSqR_cont.pow mOrd).continuousOn fun w hw ↦ (pow_pos (hA_pos w hw) _).ne'
    have hexp_Φ₀ (w : Fin d → ℂ) (hw : w ∈ A) :
        ‖u_hol w‖ ^ 2 * Real.exp (-(φ w + (mOrd : ℝ) * Real.log (normSqR w))) =
          (‖u_hol w‖ ^ 2 / (normSqR w) ^ mOrd) * Real.exp (-φ w) := by
      rw [exp_neg_add_mul_log (hA_pos w hw)]; ring
    exact setIntegral_le_mul_of_le hA_cpt.isClosed.measurableSet (le_max_left _ _)
      (hcont_unwt.integrableOn_compact hA_cpt) (((hcont_unwt.mul
        (Real.continuous_exp.comp_continuousOn (hφ_cont.mono hA_Ω).neg)).integrableOn_compact
        hA_cpt).congr_fun (fun w hw ↦ (hexp_Φ₀ w hw).symm) hA_cpt.isClosed.measurableSet)
      (fun w hw ↦ by
        have hb : Real.exp (φ w) ≤ Mφ_loc := by
          simpa [Real.norm_of_nonneg (Real.exp_nonneg _)] using
            hMφ_loc w (ball_subset_closedBall (hA_ball hw))
        rw [hexp_Φ₀ w hw]; exact mul_exp_neg_le_of_exp_le (hb.trans (le_max_right _ _))
          (div_nonneg (sq_nonneg _) (pow_nonneg (hA_pos w hw).le _)))
      (integral_norm_sq_exp_neg_le_of_weak_lsc hA_cpt ((hφ_cont.mono hA_Ω).add
        (continuousOn_const.mul (hnormSqR_cont.continuousOn.log fun w hw ↦ (hA_pos w hw).ne')))
        (fun k ↦ (hΦ_cont (σ k)).mono hA_Ω) (fun w hw ↦ tendsto_const_nhds.add
          (tendsto_const_nhds.mul ((Real.continuousAt_log (hA_pos w hw).ne').tendsto.comp
            (by simpa only [zero_pow two_ne_zero, add_zero] using
              tendsto_const_nhds.add (hδσ0.pow 2)))))
        ((hu_hol_mem m₀).mono_measure (Measure.restrict_mono hm₀ le_rfl))
        (fun k ↦ (hM_K m₀ (σ k)).1.mono_measure (Measure.restrict_mono hm₀ le_rfl))
        (hweak_sub hm₀ hA_cpt.isClosed.measurableSet) hB₀_nn (.of_forall fun k ↦
          (setIntegral_mono_set (hu_int (σ k)) (ae_of_all _ fun _ ↦ by positivity)
            (Eventually.of_forall hA_Ω)).trans (hu_le (σ k))))
  have hu_van := mixedPartialDeriv_eq_zero_of_singular_l2_bound hr_pos hr hz₀_Z hη₀_pos
    hu_hol_diff hsing_bd hα_supp hα_ord
  rw [Complex.mixedPartialDeriv_congr_nhds (Filter.mem_of_superset (isOpen_ball.mem_nhds
      (mem_ball_self hη₀_pos)) hu_eq_sub) α, show Complex.mixedPartialDeriv α (h - F) z₀ =
      Complex.mixedPartialDeriv α h z₀ - Complex.mixedPartialDeriv α F z₀ by
      rw [show h - F = h + (-1 : ℂ) • F by ext w; simp [sub_eq_add_neg],
        Complex.mixedPartialDeriv_add_of_differentiableOn isOpen_ball (hh_holo.mono hball_sub_T)
          ((hF_holo.mono fun z hz ↦ (hcb_η₀ (ball_subset_closedBall hz)).1).const_smul (-1 : ℂ))
          α (mem_ball_self hη₀_pos)]
      change Complex.mixedPartialDeriv α h z₀ +
        Complex.mixedPartialDeriv α (fun w ↦ (-1 : ℂ) * F w) z₀ = _
      rw [Complex.mixedPartialDeriv_const_mul]; ring] at hu_van
  exact (sub_eq_zero.mp hu_van).symm

/-- **$L^2$-Norm-Controlled Holomorphic Jet Extension from Smooth Log-Canonical Centers.** -/
theorem logCanonical_l2_jet_extension_norm_bound {d r ord : ℕ}
    (hr_pos : 0 < r) (hr : r ≤ d) {Ω : Set (Fin d → ℂ)} (hΩ : Complex.IsPseudoconvex Ω)
    {φ : (Fin d → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω)
    {curvPos ρ R δSup Mφ : ℝ} (hcurv : 0 < curvPos) (hρ : 0 < ρ) (hρR : ρ ≤ R) (hδ : 0 < δSup)
    (hΩ_norm : ∀ z ∈ Ω, ∑ a : Fin r, ‖z (Fin.castLE hr a)‖ ^ 2 < R ^ 2)
    (hlevi : ∀ z ∈ Ω, ∀ v : Fin d → ℂ,
      curvPos * ∑ j : Fin d, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm φ z v v).re)
    {h : (Fin d → ℂ) → ℂ}
    (hh_holo : DifferentiableOn ℂ h {z ∈ Ω | ∑ a : Fin r, ‖z (Fin.castLE hr a)‖ ^ 2 < ρ ^ 2})
    (hh_int : IntegrableOn (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z))
      {z ∈ Ω | ∑ a : Fin r, ‖z (Fin.castLE hr a)‖ ^ 2 < ρ ^ 2} volume) :
    let J : LogCanonicalJetDatum := mkLogCanonicalJetDatum d ord curvPos ρ R δSup Mφ
    let T_ρ : Set (Fin d → ℂ) := {z ∈ Ω | ∑ a : Fin r, ‖z (Fin.castLE hr a)‖ ^ 2 < ρ ^ 2}
    ∃ F : (Fin d → ℂ) → ℂ, DifferentiableOn ℂ F Ω ∧
      (∀ z₀ ∈ Ω, (∀ a : Fin r, z₀ (Fin.castLE hr a) = 0) →
        ∀ α : Fin d → ℕ, (∀ j : Fin d, r ≤ j.1 → α j = 0) → (∑ j : Fin d, α j ≤ ord) →
          Complex.mixedPartialDeriv α F z₀ = Complex.mixedPartialDeriv α h z₀) ∧
      IntegrableOn (fun z ↦ ‖F z‖ ^ 2 * Real.exp (-φ z)) Ω volume ∧
      ∫ z in Ω, ‖F z‖ ^ 2 * Real.exp (-φ z) ∂volume ≤
        J.cL2 * ∫ z in T_ρ, ‖h z‖ ^ 2 * Real.exp (-φ z) ∂volume ∧
      (∀ z₀, closedBall z₀ δSup ⊆ Ω → (∀ w ∈ closedBall z₀ δSup, φ w ≤ Mφ) →
        ‖F z₀‖ ^ 2 ≤ J.cSup * ∫ z in T_ρ, ‖h z‖ ^ 2 * Real.exp (-φ z) ∂volume) :=
  logCanonical_l2_jet_extension_of_hasNadelKawamataVanishing hr_pos hr hΩ.isOpen hφ.continuousOn
    hρ hρR hδ hΩ_norm (hasNadelKawamataVanishing_of_isPseudoconvex hr hΩ hφ hcurv hlevi)
    hh_holo hh_int

/-! ### 5. Sharp Ohsawa–Takegoshi Curvature-Twisted Monomial Jet Extension -/

/-- **Curvature-twisted monomial jet extension along a hyperplane** via
`ohsawa_takegoshi_l2_extension_proof` with constant `π * R² * (ord! / curvPos ^ ord)`. -/
theorem ohsawaTakegoshi_monomial_jet_extension {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Set (ℂ × E)} (hΩ : Complex.IsPseudoconvex Ω)
    {R curvPos : ℝ} (hR : 0 < R) (hcurv : 0 < curvPos) (hΩ_slice : ∀ z ∈ Ω, ‖z.1‖ < R)
    {φ : ℂ × E → ℝ} (hφ_cont : ContinuousOn φ Ω)
    (hφ_curv : Complex.IsPlurisubharmonicOn (fun z ↦ ((φ z - curvPos * ‖z.1‖ ^ 2 : ℝ) : EReal)) Ω)
    (ord : ℕ) {g : E → ℂ} (hg_holo : DifferentiableOn ℂ g {z' : E | ((0 : ℂ), z') ∈ Ω})
    (hg_int : IntegrableOn (fun z' ↦ ‖g z'‖ ^ 2 * Real.exp (-φ (0, z')))
      {z' : E | ((0 : ℂ), z') ∈ Ω} μ) :
    ∃ G : ℂ × E → ℂ, DifferentiableOn ℂ G Ω ∧ (∀ z' : E, ((0 : ℂ), z') ∈ Ω →
        (∀ j < ord, iteratedDeriv j (fun w : ℂ ↦ G (w, z')) 0 = 0) ∧
        iteratedDeriv ord (fun w : ℂ ↦ G (w, z')) 0 = (ord.factorial : ℂ) * g z') ∧
      IntegrableOn (fun z ↦ ‖G z‖ ^ 2 * Real.exp (-φ z)) Ω (volume.prod μ) ∧
      ∫ z in Ω, ‖G z‖ ^ 2 * Real.exp (-φ z) ∂(volume.prod μ) ≤
        Real.pi * R ^ 2 * ((ord.factorial : ℝ) / curvPos ^ ord) *
          ∫ z' in {z' : E | ((0 : ℂ), z') ∈ Ω}, ‖g z'‖ ^ 2 * Real.exp (-φ (0, z')) ∂μ := by
  let ψ : ℂ × E → ℝ := fun z ↦ φ z - curvPos * ‖z.1‖ ^ 2
  obtain ⟨H, hH_holo, hH_slice, hH_int, hH_le⟩ := ohsawa_takegoshi_l2_extension_proof (φ := ψ) μ
    hΩ hR hΩ_slice (hφ_cont.sub (continuousOn_const.mul (continuous_fst.norm.pow 2).continuousOn))
    hφ_curv hg_holo (by simpa only [ψ, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] using
      hg_int)
  simp only [ψ, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at hH_le
  let G : ℂ × E → ℂ := fun z ↦ z.1 ^ ord * H z
  have hG_holo : DifferentiableOn ℂ G Ω := (differentiable_fst.pow ord).differentiableOn.mul hH_holo
  have hpt (z : ℂ × E) : ‖G z‖ ^ 2 * Real.exp (-φ z) ≤
      ((ord.factorial : ℝ) / curvPos ^ ord) * (‖H z‖ ^ 2 * Real.exp (-ψ z)) := by
    have hpow_exp : ‖z.1‖ ^ (2 * ord) * Real.exp (-(curvPos * ‖z.1‖ ^ 2)) ≤
        (ord.factorial : ℝ) / curvPos ^ ord := by
      have hterm := (Finset.single_le_sum (fun _ _ ↦ by positivity) (Finset.mem_range.mpr
        (Nat.lt_succ_self ord))).trans (Real.sum_le_exp_of_nonneg (by positivity :
          0 ≤ curvPos * ‖z.1‖ ^ 2) (ord + 1))
      rw [mul_pow, ← pow_mul] at hterm
      have hmul := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos ord))).mp hterm
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith
    rw [show ‖G z‖ ^ 2 * Real.exp (-φ z) = (‖z.1‖ ^ (2 * ord) * Real.exp (-(curvPos * ‖z.1‖ ^ 2))) *
        (‖H z‖ ^ 2 * Real.exp (-ψ z)) by dsimp only [G, ψ]; rw [norm_mul, norm_pow, mul_pow,
          ← pow_mul, mul_comm ord 2, show -φ z = -(curvPos * ‖z.1‖ ^ 2) +
            -(φ z - curvPos * ‖z.1‖ ^ 2) by ring, Real.exp_add]; ring]
    exact mul_le_mul_of_nonneg_right hpow_exp (by positivity)
  have hG_int := integrableOn_norm_sq_exp_neg_of_le hΩ.isOpen.measurableSet (hH_int.const_mul _)
    (hG_holo.continuousOn.aestronglyMeasurable hΩ.isOpen.measurableSet) hφ_cont fun z _ ↦ hpt z
  refine ⟨G, hG_holo, fun z' hz' ↦ ?_, hG_int, (setIntegral_le_mul_of_le hΩ.isOpen.measurableSet
    (by positivity) hG_int hH_int (fun z _ ↦ hpt z) hH_le).trans_eq (by ring)⟩
  have hopen := hΩ.isOpen.preimage (continuous_id.prodMk (continuous_const (y := z')))
  have hleib (k : ℕ) : iteratedDeriv k (fun w : ℂ ↦ G (w, z')) 0 =
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * iteratedDeriv i (fun w : ℂ ↦ w ^ ord) 0 *
        iteratedDeriv (k - i) (fun w : ℂ ↦ H (w, z')) 0 := by
    have hpow_cd : ContDiffAt ℂ k (fun w : ℂ ↦ w ^ ord) 0 := (contDiff_id.pow ord).contDiffAt
    have hH_cd : ContDiffAt ℂ k (fun w : ℂ ↦ H (w, z')) 0 := ((hH_holo.comp
      (differentiable_id.prodMk (differentiable_const z')).differentiableOn fun _ h ↦ h)
      |>.contDiffOn_of_finiteDimensional hopen).contDiffAt (hopen.mem_nhds hz')
    change iteratedDeriv k ((fun w : ℂ ↦ w ^ ord) * (fun w : ℂ ↦ H (w, z'))) 0 = _
    simpa only [mul_assoc] using iteratedDeriv_mul hpow_cd hH_cd
  have hpow0 (i : ℕ) (hi : i < ord) : iteratedDeriv i (fun w : ℂ ↦ w ^ ord) 0 = 0 := by
    rw [iteratedDeriv_pow, zero_pow (Nat.sub_ne_zero_of_lt hi)]; simp
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · rw [hleib j]; exact Finset.sum_eq_zero fun i hi ↦ by
      rw [hpow0 i (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hj)]; simp
  · rw [hleib ord, Finset.sum_eq_single ord (fun i hi hne ↦ by
        rw [hpow0 i (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne)]; simp)
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self ord)) h), Nat.choose_self,
      Nat.sub_self, iteratedDeriv_zero, iteratedDeriv_pow, Nat.sub_self, pow_zero, mul_one,
      Nat.descFactorial_self, hH_slice z' hz']; simp

/-! ### 6. Concrete Closed `0`-Binder Ground Realizations and Sharpness Counterexamples -/

private lemma integrableOn_exp_bargmann {d : ℕ} {S : Set (Fin d → ℂ)} {R : ℝ}
    (hS : S ⊆ closedBall (0 : Fin d → ℂ) R) {h : (Fin d → ℂ) → ℂ} (hh : Continuous h) :
    IntegrableOn (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-bargmannFockWeight 1 z)) S volume :=
  (((hh.norm.pow 2).mul (Real.continuous_exp.comp
    ((contDiff_bargmannFockWeight (n := 2) 1).continuous.neg))).continuousOn
    |>.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hS

/-- **Concrete closed `0`-binder realization 1 (point `1`-jet extension in `ℂ¹`).** -/
theorem logCanonical_l2_jet_extension_point_complex_one :
    let Ω : Set (Fin 1 → ℂ) := ball (0 : Fin 1 → ℂ) 2
    let φ : (Fin 1 → ℂ) → ℝ := bargmannFockWeight 1
    let h : (Fin 1 → ℂ) → ℂ := fun z ↦ 1 + z 0
    let J : LogCanonicalJetDatum := mkLogCanonicalJetDatum 1 1 1 1 2 1 1
    let T : Set (Fin 1 → ℂ) := {z ∈ Ω | ∑ a : Fin 1, ‖z (Fin.castLE le_rfl a)‖ ^ 2 < 1 ^ 2}
    0 < J.cL2 ∧ 0 < J.cSup ∧ ∃ F : (Fin 1 → ℂ) → ℂ, DifferentiableOn ℂ F Ω ∧ F 0 = 1 ∧
      Complex.mixedPartialDeriv (fun _ : Fin 1 ↦ 1) F 0 = 1 ∧
      IntegrableOn (fun z ↦ ‖F z‖ ^ 2 * Real.exp (-φ z)) Ω volume ∧
      ∫ z in Ω, ‖F z‖ ^ 2 * Real.exp (-φ z) ∂volume ≤
        J.cL2 * ∫ z in T, ‖h z‖ ^ 2 * Real.exp (-φ z) ∂volume ∧
      ‖F 0‖ ^ 2 ≤ J.cSup * ∫ z in T, ‖h z‖ ^ 2 * Real.exp (-φ z) ∂volume := by
  intro Ω φ h J T
  obtain ⟨F, hF_holo, hF_jet, hF_int, hF_le, hF_sup⟩ :=
    logCanonical_l2_jet_extension_norm_bound (d := 1) (r := 1) (ord := 1) (ρ := 1) (R := 2)
      (δSup := 1) (Mφ := 1) (h := h) zero_lt_one le_rfl
      (Complex.isPseudoconvex_of_isOpen_fin_one isOpen_ball)
      (contDiff_bargmannFockWeight 1).contDiffOn zero_lt_one zero_lt_one (by norm_num)
      zero_lt_one (fun z hz ↦ by
        have hlt : ‖z 0‖ < 2 := (pi_norm_lt_iff two_pos).mp (mem_ball_zero_iff.mp hz) 0
        simpa [Finset.univ_unique] using pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero)
      (fun z _ v ↦ (re_leviForm_bargmannFockWeight_self 1 z v).ge)
      ((differentiable_const (1 : ℂ)).add (differentiable_apply 0)).differentiableOn
      (integrableOn_exp_bargmann (S := T) (R := 2) (fun _ hz ↦ ball_subset_closedBall hz.1)
        (by fun_prop))
  have h0 : (0 : Fin 1 → ℂ) ∈ Ω := mem_ball_self two_pos
  exact ⟨demaillyL2Const_pos zero_lt_one zero_lt_one two_pos,
    bergmanSupConst_pos (demaillyL2Const_pos zero_lt_one zero_lt_one two_pos) zero_lt_one, F,
    hF_holo, by simpa [h] using hF_jet 0 h0 (fun _ ↦ rfl) 0 (fun _ _ ↦ rfl) (by simp),
    (hF_jet 0 h0 (fun _ ↦ rfl) (fun _ ↦ 1) (fun j hj ↦ by omega) (by simp)).trans (by
      rw [Complex.mixedPartialDeriv_def, Fin.foldr_succ, Fin.foldr_zero,
        Complex.coordIteratedDeriv_apply, iteratedDeriv_one,
        show (fun ζ : ℂ ↦ h (Function.update (0 : Fin 1 → ℂ) 0 ζ)) = fun ζ ↦ 1 + ζ by
          ext ζ; simp [h]]; simp),
    hF_int, hF_le, hF_sup 0 (closedBall_subset_ball one_lt_two) fun w hw ↦ by
      have hw0 := (pi_norm_le_iff_of_nonneg zero_le_one).mp (mem_closedBall_zero_iff.mp hw) 0
      simp only [bargmannFockWeight_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, one_mul]; nlinarith [norm_nonneg (w 0)]⟩

/-- **Concrete closed `0`-binder realization 2 (hyperplane `1`-jet extension in `ℂ²`).** -/
theorem logCanonical_l2_jet_extension_hyperplane_complex_two :
    let Ω : Set (Fin 2 → ℂ) := Complex.euclideanBall (0 : Fin 2 → ℂ) 2
    let φ : (Fin 2 → ℂ) → ℝ := bargmannFockWeight 1
    let h : (Fin 2 → ℂ) → ℂ := fun z ↦ 1 + z 0 + z 1
    let J : LogCanonicalJetDatum := mkLogCanonicalJetDatum 2 1 1 1 2 1 2
    let T : Set (Fin 2 → ℂ) := {z ∈ Ω | ∑ a : Fin 1, ‖z (Fin.castLE (by omega) a)‖ ^ 2 < 1 ^ 2}
    ∃ F : (Fin 2 → ℂ) → ℂ, DifferentiableOn ℂ F Ω ∧ (∀ z₁ : ℂ, ‖z₁‖ < 2 →
        F (Fin.cons 0 (fun _ : Fin 1 ↦ z₁)) = 1 + z₁ ∧
        Complex.mixedPartialDeriv (Pi.single 0 1) F (Fin.cons 0 (fun _ : Fin 1 ↦ z₁)) = 1) ∧
      IntegrableOn (fun z ↦ ‖F z‖ ^ 2 * Real.exp (-φ z)) Ω volume ∧
      ∫ z in Ω, ‖F z‖ ^ 2 * Real.exp (-φ z) ∂volume ≤
        J.cL2 * ∫ z in T, ‖h z‖ ^ 2 * Real.exp (-φ z) ∂volume ∧
      ‖F 0‖ ^ 2 ≤ J.cSup * ∫ z in T, ‖h z‖ ^ 2 * Real.exp (-φ z) ∂volume := by
  intro Ω φ h J T
  obtain ⟨F, hF_holo, hF_jet, hF_int, hF_le, hF_sup⟩ :=
    logCanonical_l2_jet_extension_norm_bound (d := 2) (r := 1) (ord := 1) (ρ := 1) (R := 2)
      (δSup := 1) (Mφ := 2) (h := h) zero_lt_one (by omega)
      (Complex.isPseudoconvex_euclideanBall 0 two_pos)
      (contDiff_bargmannFockWeight 1).contDiffOn zero_lt_one zero_lt_one (by norm_num)
      zero_lt_one (fun z hz ↦ by
        simpa [Finset.univ_unique] using lt_of_le_of_lt
          (show ‖z 0‖ ^ 2 ≤ ∑ j : Fin 2, ‖z j - (0 : Fin 2 → ℂ) j‖ ^ 2 by simp [Fin.sum_univ_two])
          hz)
      (fun z _ v ↦ (re_leviForm_bargmannFockWeight_self 1 z v).ge)
      (((differentiable_const (1 : ℂ)).add (differentiable_apply 0)).add
        (differentiable_apply 1)).differentiableOn
      (integrableOn_exp_bargmann (R := 2) (fun z hz ↦ by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg two_pos.le]; intro i
        have h1 : ‖z i‖ ^ 2 < (2 : ℝ) ^ 2 := lt_of_le_of_lt
          (by simpa using Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖z j‖) (Finset.mem_univ i))
          hz.1
        nlinarith [norm_nonneg (z i)]) (by fun_prop))
  have hcb2 (w : Fin 2 → ℂ) (hw : w ∈ closedBall 0 1) : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 ≤ 2 := by
    have h := (pi_norm_le_iff_of_nonneg zero_le_one).mp (mem_closedBall_zero_iff.mp hw)
    nlinarith [h 0, h 1, norm_nonneg (w 0), norm_nonneg (w 1)]
  refine ⟨F, hF_holo, fun z₁ hz₁ ↦ ?_, hF_int, hF_le, hF_sup 0 (fun w hw ↦ by
      change ∑ j : Fin 2, ‖w j - 0‖ ^ 2 < 2 ^ 2; rw [Fin.sum_univ_two]; simp only [sub_zero]
      linarith [hcb2 w hw]) (fun w hw ↦ by
      simp only [bargmannFockWeight_def, one_mul, Fin.sum_univ_two]; exact hcb2 w hw)⟩
  let z₀ : Fin 2 → ℂ := Fin.cons 0 (fun _ : Fin 1 ↦ z₁)
  have hz₀_Ω : z₀ ∈ Ω := by
    change ∑ j : Fin 2, ‖z₀ j - 0‖ ^ 2 < 2 ^ 2; rw [Fin.sum_univ_two]
    simpa [z₀] using pow_lt_pow_left₀ hz₁ (norm_nonneg z₁) two_ne_zero
  have hz₀_Z : ∀ a : Fin 1, z₀ (Fin.castLE (by omega) a) = 0 := fun a ↦ by
    obtain rfl : a = 0 := Subsingleton.elim a 0; rfl
  refine ⟨by simpa [h, z₀] using hF_jet z₀ hz₀_Ω hz₀_Z 0 (fun _ _ ↦ rfl) (by simp),
    (hF_jet z₀ hz₀_Ω hz₀_Z (Pi.single 0 1) (fun j hj ↦ by
      have hj0 : j ≠ 0 := fun he ↦ by subst he; omega
      simp [hj0]) (by rw [Fin.sum_univ_two]; simp)).trans ?_⟩
  rw [Complex.mixedPartialDeriv_def, Fin.foldr_succ, Fin.foldr_succ, Fin.foldr_zero]
  change Complex.coordIteratedDeriv 0 ((Pi.single (0 : Fin 2) 1 : Fin 2 → ℕ) 0)
    (Complex.coordIteratedDeriv 1 ((Pi.single (0 : Fin 2) 1 : Fin 2 → ℕ) 1) h) z₀ = 1
  rw [show (Pi.single (0 : Fin 2) 1 : Fin 2 → ℕ) 1 = 0 by simp,
    show (Pi.single (0 : Fin 2) 1 : Fin 2 → ℕ) 0 = 1 by simp, Complex.coordIteratedDeriv_apply,
    iteratedDeriv_one, show (fun ζ : ℂ ↦ Complex.coordIteratedDeriv 1 0 h (Function.update z₀ 0 ζ))
      = fun ζ ↦ 1 + ζ + z₁ by ext ζ; simp [h, z₀]]; simp

/-- **Concrete closed `0`-binder realization 3 (algebraic Kodaira vanishing on `ℙ¹_ℂ`).** -/
theorem kodaira_vanishing_projectiveLine_complex :
    Scheme.SatisfiesKodairaVanishing (projectiveLine ℂ) (canonicalClass ℂ (projectiveLine ℂ)) ∧
      Scheme.HasUniformTwistVanishing (projectiveLine ℂ) :=
  ⟨PaperLib.AlgebraicGeometry.satisfiesKodairaVanishing_canonicalClass_projectiveLine ℂ,
    PaperLib.AlgebraicGeometry.hasUniformTwistVanishing_projectiveLine ℂ⟩

/-- **Sharpness counterexample 1 (necessity of pseudoconvexity on `hartogsShell 1 2`).** -/
theorem not_hasNadelKawamataVanishing_hartogsShell_complex_two :
    ¬ HasNadelKawamataVanishing (Complex.hartogsShell 1 2)
      (bargmannFockWeight 1) 0 (Nat.zero_le 2) 0 1 := fun hvan ↦ by
  obtain ⟨_, _, _, _, _, _, hf_cl, hf_int, hno⟩ :=
    Complex.hormander_l2_pseudoconvex_sharpness_hartogsShell
  obtain ⟨u, hu_w, hu_int, _⟩ := hvan.2 zero_lt_one hf_cl fun j ↦ by
    simp only [Nat.cast_zero, zero_mul, add_zero]; simp only [div_one] at hf_int
    refine hf_int.mono' (((hf_cl.locallyIntegrableOn j).aestronglyMeasurable.norm.pow 2).mul
      (Real.continuous_exp.comp (contDiff_bargmannFockWeight
        (n := 2) 1).continuous.neg).aestronglyMeasurable) (Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
      exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i : Fin 2 ↦
        ‖Complex.bochnerMartinelliForm i z‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
        (Real.exp_nonneg _))
  simp only [Nat.cast_zero, zero_mul, add_zero] at hu_int; exact hno ⟨u, hu_w, hu_int⟩

/-- **Sharpness counterexample 2 (necessity of strict curvature positivity `curvPos > 0`).** -/
theorem not_hasNadelKawamataVanishing_flat_weight_complex_one :
    ∀ ε : ℝ, 0 < ε → ¬ HasNadelKawamataVanishing (Set.univ : Set (Fin 1 → ℂ))
      (0 : (Fin 1 → ℂ) → ℝ) 0 (Nat.zero_le 1) 0 ε := fun _ _ hvan ↦ by
  obtain ⟨_, _, _, f, _, _, hf_cl, hf_int, hno⟩ :=
    Complex.hormander_l2_pseudoconvex_sharpness_flat_weight
  obtain ⟨u, hu_w, hu_int, _⟩ := hvan.2 zero_lt_one hf_cl fun j ↦ by
    simpa only [Nat.cast_zero, zero_mul, add_zero] using hf_int j
  simp only [Nat.cast_zero, zero_mul, add_zero] at hu_int; exact hno ⟨u, hu_w, hu_int⟩

/-- **Sharpness counterexample 3 (optimality of the Ohsawa–Takegoshi constant `π`).** -/
theorem ohsawaTakegoshi_constant_sharp_unit_disc {F : (Fin 1 → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (ball (0 : Fin 1 → ℂ) 1)) (hF0 : F 0 = 1)
    (hF_int : IntegrableOn (fun w ↦ ‖F w‖ ^ 2) (ball (0 : Fin 1 → ℂ) 1) volume) :
    Real.pi ≤ ∫ w in ball (0 : Fin 1 → ℂ) 1, ‖F w‖ ^ 2 ∂volume := by
  let r (k : ℕ) : ℝ := 1 - ((k : ℝ) + 2)⁻¹
  have hr_lim : Tendsto (fun k ↦ Real.pi * (r k) ^ 2) atTop (𝓝 Real.pi) := by
    simpa [r] using (tendsto_const_nhds (x := Real.pi)).mul (((tendsto_const_nhds (x := 1)).sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (2 : ℝ)))))).pow 2)
  refine le_of_tendsto hr_lim (.of_forall fun k ↦ ?_)
  have hinv_le : ((k : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ two_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hr_pos : 0 < r k := by dsimp only [r]; linarith
  have hr_lt : r k < 1 := by dsimp only [r]; linarith [show 0 < ((k : ℝ) + 2)⁻¹ by positivity]
  have hb := norm_sq_le_bergmanSupConst_mul_l2 (φ := 0) (Mφ := 0) (cL2 := 1)
    (E₀ := ∫ w in ball (0 : Fin 1 → ℂ) 1, ‖F w‖ ^ 2 ∂volume) hF hr_pos
    (closedBall_subset_ball hr_lt) (fun _ _ ↦ le_rfl) (by simpa using hF_int) (by simp)
  simp only [hF0, norm_one, one_pow, bergmanSupConst, Real.exp_zero, pow_one, mul_one] at hb
  have hpos : 0 < Real.pi * r k ^ 2 := by have := Real.pi_pos; positivity
  rwa [div_mul_eq_mul_div, one_mul, le_div_iff₀ hpos, one_mul] at hb

/-- **Sharpness counterexample 4 (ampleness necessity on `ℙ¹_ℂ`).** -/
theorem not_vanishing_canonical_trivial_projectiveLine_complex :
    (InvertibleSheaf.trivial (projectiveLine ℂ)).IsGloballyGenerated ∧
      ¬ (InvertibleSheaf.trivial (projectiveLine ℂ)).IsAmple ∧
      ¬ Subsingleton (Scheme.Modules.Cohomology (InvertibleSheaf.tensorProduct
        (canonicalSheaf ℂ (projectiveLine ℂ))
        (InvertibleSheaf.trivial (projectiveLine ℂ))).obj 1) :=
  PaperLib.AlgebraicGeometry.not_subsingleton_cohomology_one_canonical_mul_trivial_projectiveLine ℂ
end PaperLib.AlgebraicGeometry.Positivity.ComplexVanishing
