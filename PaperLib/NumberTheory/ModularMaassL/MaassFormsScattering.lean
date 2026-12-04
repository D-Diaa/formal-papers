module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ImaginaryOrder
public import PaperLib.NumberTheory.AutomorphicForm.GL3Newform
public import PaperLib.NumberTheory.Automorphic.SL3Maass.MaassCuspForm
public import PaperLib.NumberTheory.ModularForms.MaassForm.FourierWhittaker
public import PaperLib.NumberTheory.SelbergZeta.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

import PaperLib.NumberTheory.ModularForms.MaassForm.SpectralDiscrepancy
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

/-!
# Maass Waveforms, Hyperbolic Green Identities, Eisenstein Scattering, and Whittaker Modes

Reusable spectral and analytic theory on the Poincaré upper half-plane $\mathbb{H}$ proved under
standard Lean axioms:

1. **Hyperbolic Green's identities and spectral positivity**: horizontal/vertical partials
   `partialX`/`partialY`, compact rectangle support `IsSupportedInRect` (with smooth nonvanishing
   bump witnesses), periodic-Dirichlet rectangle boundary conditions `HasPeriodicDirichletBdry`,
   `hyperbolicGreen_first`, `hyperbolicGreen_second`, `hyperbolicGreen_first_periodicDirichlet`,
   `hyperbolicGreen_second_periodicDirichlet`, Dirichlet energy reality and nonnegativity,
   `eigenvalue_nonneg_real_of_periodicDirichlet` (with explicit smooth nonvanishing eigenfunction
   witness `exists_smooth_periodicDirichlet_eigenfunction`), and the boundary-decay sharpness
   witness $y^s$ ($s > 1$, $\lambda = s(1 - s) < 0$).
2. **Real-analytic Eisenstein series, scattering matrices, and Selberg parabolic products**:
   `epsteinEisenstein` and `levelOneRealAnalyticEisenstein`, absolute summability for
   $\mathrm{Re}(s) > 1$, $\mathrm{SL}_2(\mathbb{Z})$-invariance, Riemann-zeta factorization,
   `levelOneScattering` functional equation and critical-line unitarity, multi-cusp
   `IsScatteringMatrix`, and `selbergParabolicProduct_mul_one_sub`.
3. **Whittaker–Bessel eigenmodes, Maass parity, and $\mathrm{GL}_2/\mathrm{GL}_3$ bridges**:
   `whittakerBesselMode` smoothness, period-$1$ invariance, zero constant term, rapid decay, and
   exact Laplace eigenfunction equation $\Delta W_{r, n} = (1/4 + r^2) W_{r, n}$; horizontal
   reflection `maassReflect`; level-$N$ `IsNebentypusMaassCuspForm` and odd-character vanishing;
   and `AutomorphicForm.GL2MaassNewform.laplaceEigenvalue` ($\ge 975/4096$) together with
   `AutomorphicForm.IsSL3MaassCuspForm.parabolic_and_hecke_spec`.

## Main declarations

- `ModularForm.partialX`, `ModularForm.partialY`, `ModularForm.IsSupportedInRect`,
  `ModularForm.HasPeriodicDirichletBdry`, `ModularForm.hyperbolicGreen_first`,
  `ModularForm.hyperbolicGreen_second`, `ModularForm.hyperbolicGreen_first_periodicDirichlet`,
  `ModularForm.hyperbolicGreen_second_periodicDirichlet`,
  `ModularForm.eigenvalue_nonneg_real_of_periodicDirichlet`,
  `ModularForm.exists_smooth_periodicDirichlet_eigenfunction`
- `ModularForm.epsteinEisenstein`, `ModularForm.levelOneRealAnalyticEisenstein`,
  `ModularForm.levelOneScattering`, `ModularForm.IsScatteringMatrix`,
  `ModularForm.selbergParabolicProduct_mul_one_sub`
- `ModularForm.whittakerBesselMode`, `ModularForm.maassReflect`,
  `ModularForm.IsNebentypusMaassCuspForm`,
  `AutomorphicForm.GL2MaassNewform.laplaceEigenvalue`,
  `AutomorphicForm.IsSL3MaassCuspForm.parabolic_and_hecke_spec`
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate CongruenceSubgroup Filter Function Matrix Matrix.SpecialLinearGroup
open MeasureTheory Set Subgroup TauCeti
open scoped ContDiff MatrixGroups ModularForm Topology UpperHalfPlane

namespace ModularForm

/-! ### 1. Hyperbolic Green's Identities, Positivity, and Boundary Sharpness -/

/-- Horizontal real partial derivative $\partial_x u$ of $u : \mathbb{H} \to \mathbb{C}$. -/
def partialX (u : ℍ → ℂ) (z : ℍ) : ℂ :=
  deriv (fun x : ℝ ↦ (u ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (z.im : ℂ) * I)) z.re

theorem partialX_def (u : ℍ → ℂ) (z : ℍ) :
    partialX u z =
      deriv (fun x : ℝ ↦ (u ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (z.im : ℂ) * I)) z.re := rfl

/-- Vertical real partial derivative $\partial_y u$ of $u : \mathbb{H} \to \mathbb{C}$. -/
def partialY (u : ℍ → ℂ) (z : ℍ) : ℂ :=
  deriv (fun y : ℝ ↦ (u ∘ UpperHalfPlane.ofComplex) ((z.re : ℂ) + (y : ℂ) * I)) z.im

theorem partialY_def (u : ℍ → ℂ) (z : ℍ) :
    partialY u z =
      deriv (fun y : ℝ ↦ (u ∘ UpperHalfPlane.ofComplex) ((z.re : ℂ) + (y : ℂ) * I)) z.im := rfl

/-- Compact-support predicate inside $(a, b) \times (c, d) \subset \mathbb{H}$. -/
def IsSupportedInRect (a b c d : ℝ) (u : ℍ → ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℍ,
    z.re ≤ a + δ ∨ b - δ ≤ z.re ∨ z.im ≤ c + δ ∨ d - δ ≤ z.im → u z = 0

@[simp, grind =]
theorem isSupportedInRect_iff (a b c d : ℝ) (u : ℍ → ℂ) :
    IsSupportedInRect a b c d u ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℍ,
      z.re ≤ a + δ ∨ b - δ ≤ z.re ∨ z.im ≤ c + δ ∨ d - δ ≤ z.im → u z = 0 := Iff.rfl

/-- Horizontal periodicity on $[a, b]$ and vertical Dirichlet vanishing at $y = c, d$. -/
def HasPeriodicDirichletBdry (a b c d : ℝ) (u : ℍ → ℂ) : Prop :=
  (∀ x ∈ Icc a b,
      u (UpperHalfPlane.ofComplex ((x : ℂ) + (c : ℂ) * I)) = 0 ∧
      u (UpperHalfPlane.ofComplex ((x : ℂ) + (d : ℂ) * I)) = 0) ∧
  (∀ y ∈ Icc c d,
      u (UpperHalfPlane.ofComplex ((b : ℂ) + (y : ℂ) * I)) =
        u (UpperHalfPlane.ofComplex ((a : ℂ) + (y : ℂ) * I)) ∧
      partialX u (UpperHalfPlane.ofComplex ((b : ℂ) + (y : ℂ) * I)) =
        partialX u (UpperHalfPlane.ofComplex ((a : ℂ) + (y : ℂ) * I)))

@[simp, grind =]
theorem hasPeriodicDirichletBdry_iff (a b c d : ℝ) (u : ℍ → ℂ) :
    HasPeriodicDirichletBdry a b c d u ↔
      (∀ x ∈ Icc a b,
          u (UpperHalfPlane.ofComplex ((x : ℂ) + (c : ℂ) * I)) = 0 ∧
          u (UpperHalfPlane.ofComplex ((x : ℂ) + (d : ℂ) * I)) = 0) ∧
      (∀ y ∈ Icc c d,
          u (UpperHalfPlane.ofComplex ((b : ℂ) + (y : ℂ) * I)) =
            u (UpperHalfPlane.ofComplex ((a : ℂ) + (y : ℂ) * I)) ∧
          partialX u (UpperHalfPlane.ofComplex ((b : ℂ) + (y : ℂ) * I)) =
            partialX u (UpperHalfPlane.ofComplex ((a : ℂ) + (y : ℂ) * I))) := Iff.rfl

/-- Every nonempty rectangle in $\mathbb{H}$ admits a nonzero smooth `IsSupportedInRect` wave. -/
theorem exists_smooth_isSupportedInRect_ne_zero {a b c d : ℝ}
    (hab : a < b) (hc : 0 < c) (hcd : c < d) :
    ∃ (u : ℍ → ℂ) (z₀ : ℍ), IsSmoothOnUpperHalfPlane u ∧ IsSupportedInRect a b c d u ∧
      z₀.re ∈ Ioo a b ∧ z₀.im ∈ Ioo c d ∧ u z₀ ≠ 0 := by
  let r := min (b - a) (d - c) / 3
  have hr : 0 < r := by positivity
  let ctr : ℂ := (((a + b) / 2 : ℝ) : ℂ) + (((c + d) / 2 : ℝ) : ℂ) * I
  let φ : ContDiffBump ctr := ⟨r / 2, r, by positivity, by linarith⟩
  let z₀ : ℍ := ⟨ctr, by simp [ctr]; linarith⟩
  refine ⟨fun z ↦ (φ (z : ℂ) : ℂ), z₀, (isSmoothOnUpperHalfPlane_iff _).mpr
    ((Complex.ofRealCLM.contDiff.comp φ.contDiff).contDiffOn.congr fun w hw ↦ by
      simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw]), ⟨r / 2, by positivity, fun z hz ↦ ?_⟩,
    by simp [z₀, ctr]; constructor <;> linarith, by simp [z₀, ctr]; constructor <;> linarith,
    by
      have h1 : φ (z₀ : ℂ) = 1 := φ.one_of_mem_closedBall (by simp [z₀, φ.rIn_pos.le])
      simp [h1]⟩
  suffices r ≤ dist (z : ℂ) ctr by simp [φ.zero_of_le_dist this]
  have h1 : 3 * r ≤ b - a := by dsimp [r]; linarith [min_le_left (b - a) (d - c)]
  have h2 : 3 * r ≤ d - c := by dsimp [r]; linarith [min_le_right (b - a) (d - c)]
  have hre : ((z : ℂ) - ctr).re = z.re - (a + b) / 2 := by simp [ctr]
  have him : ((z : ℂ) - ctr).im = z.im - (c + d) / 2 := by simp [ctr]
  rw [Complex.dist_eq]; rcases hz with h | h | h | h
  · exact (Complex.abs_re_le_norm _).trans' (by rw [hre, abs_of_nonpos (by linarith)]; linarith)
  · exact (Complex.abs_re_le_norm _).trans' (by rw [hre, abs_of_nonneg (by linarith)]; linarith)
  · exact (Complex.abs_im_le_norm _).trans' (by rw [him, abs_of_nonpos (by linarith)]; linarith)
  · exact (Complex.abs_im_le_norm _).trans' (by rw [him, abs_of_nonneg (by linarith)]; linarith)

private def uhpPlane (u : ℍ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (u ∘ UpperHalfPlane.ofComplex) ((p.1 : ℂ) + (p.2 : ℂ) * I)

private lemma uhp_ofC {x y : ℝ} (hy : 0 < y) :
    (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)).re = x ∧
    (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)).im = y := by
  have him : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simpa using hy
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]; simp

private lemma isOpen_upperHalfProd : IsOpen {p : ℝ × ℝ | 0 < p.2} :=
  isOpen_lt continuous_const continuous_snd

private lemma contDiffOn_uhpPlane {u : ℍ → ℂ} (hu : IsC2OnUpperHalfPlane u) :
    ContDiffOn ℝ 2 (uhpPlane u) {p : ℝ × ℝ | 0 < p.2} :=
  ((isC2OnUpperHalfPlane_iff u).mp hu).comp ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).contDiffOn fun _ hp ↦ by
    simpa using hp

private lemma contDiffOn_fderiv_dir {F : ℝ × ℝ → ℂ} {n : WithTop ℕ∞}
    (hF : ContDiffOn ℝ (n + 1) F {p : ℝ × ℝ | 0 < p.2}) (v : ℝ × ℝ) :
    ContDiffOn ℝ n (fun p ↦ fderiv ℝ F p v) {p : ℝ × ℝ | 0 < p.2} :=
  (hF.fderiv_of_isOpen isOpen_upperHalfProd (le_refl _)).clm_apply contDiffOn_const

private lemma uhp_slice_deriv {u : ℍ → ℂ} (hu : IsC2OnUpperHalfPlane u) {x y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ uhpPlane u (t, y)) (fderiv ℝ (uhpPlane u) (x, y) (1, 0)) x ∧
    HasDerivAt (fun t : ℝ ↦ uhpPlane u (x, t)) (fderiv ℝ (uhpPlane u) (x, y) (0, 1)) y ∧
    HasDerivAt (deriv (fun t : ℝ ↦ uhpPlane u (t, y)))
      (fderiv ℝ (fun p ↦ fderiv ℝ (uhpPlane u) p (1, 0)) (x, y) (1, 0)) x ∧
    HasDerivAt (deriv (fun t : ℝ ↦ uhpPlane u (x, t)))
      (fderiv ℝ (fun p ↦ fderiv ℝ (uhpPlane u) p (0, 1)) (x, y) (0, 1)) y := by
  have hd : ∀ t s, 0 < s →
      HasDerivAt (fun r : ℝ ↦ uhpPlane u (r, s)) (fderiv ℝ (uhpPlane u) (t, s) (1, 0)) t ∧
      HasDerivAt (fun r : ℝ ↦ uhpPlane u (t, r)) (fderiv ℝ (uhpPlane u) (t, s) (0, 1)) s :=
    fun t s hs ↦ by
      have hdf : DifferentiableAt ℝ (uhpPlane u) (t, s) :=
        ((contDiffOn_uhpPlane hu).contDiffAt (isOpen_upperHalfProd.mem_nhds
          (show (t, s) ∈ {p : ℝ × ℝ | 0 < p.2} from hs))).differentiableAt two_ne_zero
      have hf := hdf.hasFDerivAt
      have h1 : HasDerivAt (fun r : ℝ ↦ (r, s)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
      have h2 : HasDerivAt (fun r : ℝ ↦ (t, r)) (0, 1) s :=
        (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
      have hd1 := hf.comp_hasDerivAt t h1
      have hd2 := hf.comp_hasDerivAt s h2
      exact ⟨hd1, hd2⟩
  have hm : (x, y) ∈ {p : ℝ × ℝ | 0 < p.2} := hy
  have h1 : HasDerivAt (fun t : ℝ ↦ (t, y)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have h2 : HasDerivAt (fun t : ℝ ↦ (x, t)) (0, 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have hx := (((contDiffOn_fderiv_dir (n := 1) (contDiffOn_uhpPlane hu) (1, 0)).contDiffAt
    (isOpen_upperHalfProd.mem_nhds hm)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
    x h1
  have hy' := (((contDiffOn_fderiv_dir (n := 1) (contDiffOn_uhpPlane hu) (0, 1)).contDiffAt
    (isOpen_upperHalfProd.mem_nhds hm)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
    y h2
  exact ⟨(hd x y hy).1, (hd x y hy).2,
    hx.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (hd t y hy).1.deriv),
    hy'.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht; exact (hd x t ht).2.deriv)⟩

private lemma uhp_rect_int {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hc : 0 < c)
    {G : ℝ × ℝ → ℂ} (hG : ContinuousOn G {p : ℝ × ℝ | 0 < p.2}) :
    (∀ y, 0 < y → IntervalIntegrable (fun x ↦ G (x, y)) volume a b) ∧
      (∀ x, IntervalIntegrable (fun y ↦ G (x, y)) volume c d) ∧
      IntervalIntegrable (fun y ↦ ∫ x in a..b, G (x, y)) volume c d ∧
      ((∫ y in c..d, ∫ x in a..b, G (x, y)) = ∫ x in a..b, ∫ y in c..d, G (x, y)) := by
  have hi_xy : Integrable (fun p : ℝ × ℝ ↦ G (p.1, p.2))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact ((hG.mono fun p hp ↦ lt_of_lt_of_le hc
      (mem_prod.mp hp).2.1).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hi_yx : Integrable (fun q : ℝ × ℝ ↦ G (q.2, q.1))
      ((volume.restrict (Ioc c d)).prod (volume.restrict (Ioc a b))) := by
    rw [Measure.prod_restrict]
    exact ((hG.comp (continuousOn_snd.prodMk continuousOn_fst)
      fun q hq ↦ lt_of_lt_of_le hc (mem_prod.mp hq).1.1).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  refine ⟨fun y hy ↦ ContinuousOn.intervalIntegrable (Set.uIcc_of_le hab ▸ hG.comp
      (continuousOn_id.prodMk continuousOn_const) fun _ _ ↦ hy),
    fun x ↦ ContinuousOn.intervalIntegrable (Set.uIcc_of_le hcd ▸ hG.comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ lt_of_lt_of_le hc hy.1),
    ?_, by
      simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
      exact (MeasureTheory.integral_integral_swap hi_xy).symm⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
  simpa [IntegrableOn, intervalIntegral.integral_of_le hab] using hi_yx.integral_prod_left

private lemma ibp_eq_bdry {a b : ℝ} {f f' g' g'' : ℝ → ℂ}
    (hf : ∀ t ∈ Set.uIcc a b, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Set.uIcc a b, HasDerivAt g' (g'' t) t)
    (hi1 : IntervalIntegrable (fun t ↦ star (f' t) * g' t) volume a b)
    (hi2 : IntervalIntegrable (fun t ↦ star (f t) * g'' t) volume a b)
    (hbdy : star (f b) * g' b = star (f a) * g' a) :
    (∫ t in a..b, -(star (f t) * g'' t)) = ∫ t in a..b, star (f' t) * g' t := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ (hf t ht).star.mul (hg t ht)) (hi1.add hi2)
  change _ = star (f b) * g' b - star (f a) * g' a at hftc
  rw [hbdy, sub_self, intervalIntegral.integral_add hi1 hi2] at hftc
  rw [intervalIntegral.integral_neg]
  linear_combination -hftc

private lemma hyperbolicGreen_first_aux {a b c d : ℝ} (hab : a < b) (hc : 0 < c) (hcd : c < d)
    {u v : ℍ → ℂ} (hu : IsC2OnUpperHalfPlane u) (hv : IsC2OnUpperHalfPlane v)
    (hx : ∀ y ∈ Icc c d,
      star (uhpPlane u (b, y)) * fderiv ℝ (uhpPlane v) (b, y) (1, 0) =
        star (uhpPlane u (a, y)) * fderiv ℝ (uhpPlane v) (a, y) (1, 0))
    (hy_bdy : ∀ x ∈ Icc a b,
      star (uhpPlane u (x, d)) * fderiv ℝ (uhpPlane v) (x, d) (0, 1) =
        star (uhpPlane u (x, c)) * fderiv ℝ (uhpPlane v) (x, c) (0, 1)) :
    (∫ y in c..d, ∫ x in a..b,
        star (u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) *
          hyperbolicLaplacian v (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) / (y : ℂ) ^ 2) =
      ∫ y in c..d, ∫ x in a..b,
        (star (partialX u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) *
            partialX v (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) +
          star (partialY u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) *
            partialY v (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) := by
  let ux := fun p ↦ fderiv ℝ (uhpPlane u) p (1, 0)
  let uy := fun p ↦ fderiv ℝ (uhpPlane u) p (0, 1)
  let vx := fun p ↦ fderiv ℝ (uhpPlane v) p (1, 0)
  let vy := fun p ↦ fderiv ℝ (uhpPlane v) p (0, 1)
  let P1 := fun p ↦ star (uhpPlane u p) * fderiv ℝ vx p (1, 0)
  let P2 := fun p ↦ star (uhpPlane u p) * fderiv ℝ vy p (0, 1)
  let G1 := fun p ↦ -P1 p; let G2 := fun p ↦ -P2 p
  let H1 := fun p ↦ star (ux p) * vx p; let H2 := fun p ↦ star (uy p) * vy p
  have hcU := continuous_star.comp_continuousOn (contDiffOn_uhpPlane hu).continuousOn
  have hcP1 : ContinuousOn P1 {p : ℝ × ℝ | 0 < p.2} := hcU.mul (contDiffOn_fderiv_dir (n := 0)
    (contDiffOn_fderiv_dir (n := 1) (contDiffOn_uhpPlane hv) (1, 0)) (1, 0)).continuousOn
  have hcP2 : ContinuousOn P2 {p : ℝ × ℝ | 0 < p.2} := hcU.mul (contDiffOn_fderiv_dir (n := 0)
    (contDiffOn_fderiv_dir (n := 1) (contDiffOn_uhpPlane hv) (0, 1)) (0, 1)).continuousOn
  have hcH1 : ContinuousOn H1 {p : ℝ × ℝ | 0 < p.2} := (continuous_star.comp_continuousOn
    (contDiffOn_fderiv_dir (n := 1) (contDiffOn_uhpPlane hu) (1, 0)).continuousOn).mul
    (contDiffOn_fderiv_dir (n := 1) (contDiffOn_uhpPlane hv) (1, 0)).continuousOn
  have hcH2 : ContinuousOn H2 {p : ℝ × ℝ | 0 < p.2} := (continuous_star.comp_continuousOn
    (contDiffOn_fderiv_dir (n := 1) (contDiffOn_uhpPlane hu) (0, 1)).continuousOn).mul
    (contDiffOn_fderiv_dir (n := 1) (contDiffOn_uhpPlane hv) (0, 1)).continuousOn
  have hiP1 := uhp_rect_int hab.le hcd.le hc hcP1
  have hiP2 := uhp_rect_int hab.le hcd.le hc hcP2
  have hiG1 := uhp_rect_int hab.le hcd.le hc (show ContinuousOn G1 _ from hcP1.neg)
  have hiG2 := uhp_rect_int hab.le hcd.le hc (show ContinuousOn G2 _ from hcP2.neg)
  have hiH1 := uhp_rect_int hab.le hcd.le hc hcH1
  have hiH2 := uhp_rect_int hab.le hcd.le hc hcH2
  have hpart1 : (∫ y in c..d, ∫ x in a..b, G1 (x, y)) = ∫ y in c..d, ∫ x in a..b, H1 (x, y) :=
    intervalIntegral.integral_congr fun y hy_u ↦ by
      have hy_icc : y ∈ Icc c d := Set.uIcc_of_le hcd.le ▸ hy_u
      have hy : 0 < y := lt_of_lt_of_le hc hy_icc.1
      exact ibp_eq_bdry (fun x _ ↦ (uhp_slice_deriv hu hy).1)
        (fun x _ ↦ ((uhp_slice_deriv hv hy).2.2.1).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ (uhp_slice_deriv hv hy).1.deriv.symm))
        (hiH1.1 y hy) (hiP1.1 y hy) (hx y hy_icc)
  have hpart2 : (∫ y in c..d, ∫ x in a..b, G2 (x, y)) = ∫ y in c..d, ∫ x in a..b, H2 (x, y) := by
    rw [hiG2.2.2.2, hiH2.2.2.2]
    refine intervalIntegral.integral_congr fun x hx_u ↦ ibp_eq_bdry
      (fun y hy_u ↦ (uhp_slice_deriv hu
        (lt_of_lt_of_le hc (Set.uIcc_of_le hcd.le ▸ hy_u).1)).2.1)
      (fun y hy_u ↦ by
        have hy : 0 < y := lt_of_lt_of_le hc (Set.uIcc_of_le hcd.le ▸ hy_u).1
        refine ((uhp_slice_deriv hv hy).2.2.2).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
        exact (uhp_slice_deriv hv ht).2.1.deriv.symm)
      (hiH2.2.1 x) (hiP2.2.1 x) (hy_bdy x (Set.uIcc_of_le hab.le ▸ hx_u))
  calc (∫ y in c..d, ∫ x in a..b, star (u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) *
          hyperbolicLaplacian v (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) / (y : ℂ) ^ 2)
      = ∫ y in c..d, ∫ x in a..b, (G1 (x, y) + G2 (x, y)) :=
          intervalIntegral.integral_congr fun y hy_m ↦ intervalIntegral.integral_congr fun x _ ↦ by
            have hy : 0 < y := lt_of_lt_of_le hc (Set.uIcc_of_le hcd.le ▸ hy_m).1
            have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
            have hlap : hyperbolicLaplacian v (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) =
                -((y : ℂ) ^ 2) * (fderiv ℝ vx (x, y) (1, 0) + fderiv ℝ vy (x, y) (0, 1)) := by
              rw [hyperbolicLaplacian_def, (uhp_ofC hy).1, (uhp_ofC hy).2]
              change -((y : ℂ) ^ 2) * (deriv (deriv (fun t ↦ uhpPlane v (t, y))) x +
                deriv (deriv (fun t ↦ uhpPlane v (x, t))) y) = _
              rw [(uhp_slice_deriv hv hy).2.2.1.deriv, (uhp_slice_deriv hv hy).2.2.2.deriv]
            change star (uhpPlane u (x, y)) * hyperbolicLaplacian v _ / _ = _
            rw [hlap]; dsimp only [G1, G2, P1, P2]; field_simp [hy0]; ring
    _ = (∫ y in c..d, ∫ x in a..b, G1 (x, y)) + ∫ y in c..d, ∫ x in a..b, G2 (x, y) := by
          rw [← intervalIntegral.integral_add hiG1.2.2.1 hiG2.2.2.1]
          exact intervalIntegral.integral_congr fun y hy_u ↦ intervalIntegral.integral_add
            (hiG1.1 y (lt_of_lt_of_le hc (Set.uIcc_of_le hcd.le ▸ hy_u).1))
            (hiG2.1 y (lt_of_lt_of_le hc (Set.uIcc_of_le hcd.le ▸ hy_u).1))
    _ = (∫ y in c..d, ∫ x in a..b, H1 (x, y)) + ∫ y in c..d, ∫ x in a..b, H2 (x, y) := by
          rw [hpart1, hpart2]
    _ = ∫ y in c..d, ∫ x in a..b, (H1 (x, y) + H2 (x, y)) := by
          rw [← intervalIntegral.integral_add hiH1.2.2.1 hiH2.2.2.1]
          exact intervalIntegral.integral_congr fun y hy_u ↦ (intervalIntegral.integral_add
            (hiH1.1 y (lt_of_lt_of_le hc (Set.uIcc_of_le hcd.le ▸ hy_u).1))
            (hiH2.1 y (lt_of_lt_of_le hc (Set.uIcc_of_le hcd.le ▸ hy_u).1))).symm
    _ = _ := intervalIntegral.integral_congr fun y hy_u ↦
          intervalIntegral.integral_congr fun x _ ↦ by
            have hy : 0 < y := lt_of_lt_of_le hc (Set.uIcc_of_le hcd.le ▸ hy_u).1
            have hp : ∀ w, IsC2OnUpperHalfPlane w →
                partialX w (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) =
                  fderiv ℝ (uhpPlane w) (x, y) (1, 0) ∧
                partialY w (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) =
                  fderiv ℝ (uhpPlane w) (x, y) (0, 1) := fun w hw ↦ by
              rw [partialX_def, partialY_def, (uhp_ofC hy).1, (uhp_ofC hy).2]
              exact ⟨(uhp_slice_deriv hw hy).1.deriv, (uhp_slice_deriv hw hy).2.1.deriv⟩
            dsimp only [H1, H2]; rw [(hp u hu).1, (hp v hv).1, (hp u hu).2, (hp v hv).2]

/-- **Hyperbolic Green's first identity** on $[a, b] \times [c, d]$ ($a < b$, $0 < c < d$) for
compactly supported $u$. -/
theorem hyperbolicGreen_first {a b c d : ℝ} (hab : a < b) (hc : 0 < c) (hcd : c < d)
    {u v : ℍ → ℂ} (hu : IsC2OnUpperHalfPlane u) (hv : IsC2OnUpperHalfPlane v)
    (hsupp : IsSupportedInRect a b c d u) :
    (∫ y in c..d, ∫ x in a..b,
        star (u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) *
          hyperbolicLaplacian v (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) / (y : ℂ) ^ 2) =
      ∫ y in c..d, ∫ x in a..b,
        (star (partialX u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) *
            partialX v (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) +
          star (partialY u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) *
            partialY v (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) := by
  obtain ⟨δ, hδ, hzero⟩ := hsupp
  have hbdy : ∀ x y, 0 < y → (x ≤ a + δ ∨ b - δ ≤ x ∨ y ≤ c + δ ∨ d - δ ≤ y) →
      uhpPlane u (x, y) = 0 := fun x y hy hxy ↦ by
    rw [uhpPlane, Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hy)]
    exact hzero _ (by simpa using hxy)
  refine hyperbolicGreen_first_aux hab hc hcd hu hv (fun y hy_icc ↦ ?_) (fun x _ ↦ ?_)
  · have hy : 0 < y := lt_of_lt_of_le hc hy_icc.1
    rw [hbdy b y hy (Or.inr (Or.inl (by linarith))), hbdy a y hy (Or.inl (by linarith))]; simp
  · rw [hbdy x d (hc.trans hcd) (Or.inr (Or.inr (Or.inr (by linarith)))),
      hbdy x c hc (Or.inr (Or.inr (Or.inl (by linarith))))]; simp

/-- **Hyperbolic Green's first identity** under periodic-Dirichlet boundary conditions on
$[a, b] \times [c, d]$ ($a < b$, $0 < c < d$). -/
theorem hyperbolicGreen_first_periodicDirichlet {a b c d : ℝ} (hab : a < b) (hc : 0 < c)
    (hcd : c < d) {u v : ℍ → ℂ} (hu : IsC2OnUpperHalfPlane u) (hv : IsC2OnUpperHalfPlane v)
    (hbu : HasPeriodicDirichletBdry a b c d u) (hbv : HasPeriodicDirichletBdry a b c d v) :
    (∫ y in c..d, ∫ x in a..b,
        star (u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) *
          hyperbolicLaplacian v (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) / (y : ℂ) ^ 2) =
      ∫ y in c..d, ∫ x in a..b,
        (star (partialX u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) *
            partialX v (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) +
          star (partialY u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) *
            partialY v (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) := by
  refine hyperbolicGreen_first_aux hab hc hcd hu hv (fun y hy_icc ↦ ?_) (fun x hx_icc ↦ ?_)
  · have hy : 0 < y := lt_of_lt_of_le hc hy_icc.1
    have hpx : ∀ x : ℝ, fderiv ℝ (uhpPlane v) (x, y) (1, 0) =
        partialX v (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) := fun x ↦ by
      rw [partialX_def, (uhp_ofC hy).1, (uhp_ofC hy).2]
      exact (uhp_slice_deriv hv hy).1.deriv.symm
    rw [hpx b, hpx a]; change star (u _) * _ = star (u _) * _
    rw [(hbu.2 y hy_icc).1, (hbv.2 y hy_icc).2]
  · change star (u _) * _ = star (u _) * _
    rw [(hbu.1 x hx_icc).1, (hbu.1 x hx_icc).2]; simp

/-- **Hyperbolic Green's second identity** on $[a, b] \times [c, d]$ under standard Lean axioms. -/
theorem hyperbolicGreen_second {a b c d : ℝ} (hab : a < b) (hc : 0 < c) (hcd : c < d)
    {u v : ℍ → ℂ} (hu : IsC2OnUpperHalfPlane u) (hv : IsC2OnUpperHalfPlane v)
    (hsu : IsSupportedInRect a b c d u) (hsv : IsSupportedInRect a b c d v) :
    (∫ y in c..d, ∫ x in a..b,
        star (u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) *
          hyperbolicLaplacian v (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) / (y : ℂ) ^ 2) =
      ∫ y in c..d, ∫ x in a..b,
        star (hyperbolicLaplacian u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) *
          v (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) / (y : ℂ) ^ 2 := by
  have h2 := congrArg star (hyperbolicGreen_first hab hc hcd hv hu hsv)
  have hst : ∀ F : ℝ → ℝ → ℂ,
      star (∫ y in c..d, ∫ x in a..b, F x y) = ∫ y in c..d, ∫ x in a..b, star (F x y) := by
    intro F; change conj _ = _; rw [← intervalIntegral.intervalIntegral_conj]
    exact intervalIntegral.integral_congr fun y _ ↦ (intervalIntegral.intervalIntegral_conj).symm
  rw [hst, hst] at h2; rw [hyperbolicGreen_first hab hc hcd hu hv hsu]
  exact ((intervalIntegral.integral_congr fun y _ ↦ intervalIntegral.integral_congr fun x _ ↦ by
    simp [mul_comm]).trans h2.symm).trans (intervalIntegral.integral_congr fun y _ ↦
    intervalIntegral.integral_congr fun x _ ↦ by simp [Complex.conj_ofReal, mul_comm])

/-- **Hyperbolic Green's second identity** under periodic-Dirichlet boundary conditions. -/
theorem hyperbolicGreen_second_periodicDirichlet {a b c d : ℝ} (hab : a < b) (hc : 0 < c)
    (hcd : c < d) {u v : ℍ → ℂ} (hu : IsC2OnUpperHalfPlane u) (hv : IsC2OnUpperHalfPlane v)
    (hbu : HasPeriodicDirichletBdry a b c d u) (hbv : HasPeriodicDirichletBdry a b c d v) :
    (∫ y in c..d, ∫ x in a..b,
        star (u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) *
          hyperbolicLaplacian v (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) / (y : ℂ) ^ 2) =
      ∫ y in c..d, ∫ x in a..b,
        star (hyperbolicLaplacian u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) *
          v (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) / (y : ℂ) ^ 2 := by
  have h2 := congrArg star (hyperbolicGreen_first_periodicDirichlet hab hc hcd hv hu hbv hbu)
  have hst : ∀ F : ℝ → ℝ → ℂ,
      star (∫ y in c..d, ∫ x in a..b, F x y) = ∫ y in c..d, ∫ x in a..b, star (F x y) := by
    intro F; change conj _ = _; rw [← intervalIntegral.intervalIntegral_conj]
    exact intervalIntegral.integral_congr fun y _ ↦ (intervalIntegral.intervalIntegral_conj).symm
  rw [hst, hst] at h2; rw [hyperbolicGreen_first_periodicDirichlet hab hc hcd hu hv hbu hbv]
  exact ((intervalIntegral.integral_congr fun y _ ↦ intervalIntegral.integral_congr fun x _ ↦ by
    simp [mul_comm]).trans h2.symm).trans (intervalIntegral.integral_congr fun y _ ↦
    intervalIntegral.integral_congr fun x _ ↦ by simp [Complex.conj_ofReal, mul_comm])

private lemma dirichlet_integral_eq_ofReal {a b c d : ℝ} {u : ℍ → ℂ} :
    (∫ y in c..d, ∫ x in a..b,
      (star (partialX u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) *
          partialX u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) +
        star (partialY u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) *
          partialY u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)))) =
      (((∫ y in c..d, ∫ x in a..b,
        (‖partialX u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))‖ ^ 2 +
          ‖partialY u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))‖ ^ 2)) : ℝ) : ℂ) := by
  refine (intervalIntegral.integral_congr fun y _ ↦ (intervalIntegral.integral_congr fun x _ ↦
    ?_).trans (Complex.ofRealLI.intervalIntegral_comp_comm _)).trans
    (Complex.ofRealLI.intervalIntegral_comp_comm _)
  change _ = (((‖partialX u _‖ ^ 2 + ‖partialY u _‖ ^ 2 : ℝ) : ℂ))
  simp [RCLike.conj_mul]

/-- **Dirichlet energy reality** on compactly supported waves under standard Lean axioms. -/
theorem hyperbolicGreen_self_im_eq_zero {a b c d : ℝ} (hab : a < b) (hc : 0 < c) (hcd : c < d)
    {u : ℍ → ℂ} (hu : IsC2OnUpperHalfPlane u) (hsu : IsSupportedInRect a b c d u) :
    (∫ y in c..d, ∫ x in a..b, star (u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) *
        hyperbolicLaplacian u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) /
        (y : ℂ) ^ 2).im = 0 := by
  rw [hyperbolicGreen_first hab hc hcd hu hu hsu, dirichlet_integral_eq_ofReal, ofReal_im]

/-- **Dirichlet energy nonnegativity** on compactly supported waves under standard Lean axioms. -/
theorem hyperbolicGreen_self_re_nonneg {a b c d : ℝ} (hab : a < b) (hc : 0 < c) (hcd : c < d)
    {u : ℍ → ℂ} (hu : IsC2OnUpperHalfPlane u) (hsu : IsSupportedInRect a b c d u) :
    0 ≤ (∫ y in c..d, ∫ x in a..b, star (u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) *
        hyperbolicLaplacian u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) /
        (y : ℂ) ^ 2).re := by
  rw [hyperbolicGreen_first hab hc hcd hu hu hsu, dirichlet_integral_eq_ofReal, ofReal_re]
  exact intervalIntegral.integral_nonneg hcd.le fun y _ ↦
    intervalIntegral.integral_nonneg hab.le fun x _ ↦ by positivity

/-- Any nonzero $C^2$ periodic-Dirichlet eigenwave on $[a, b] \times [c, d]$ has real nonnegative
eigenvalue. -/
theorem eigenvalue_nonneg_real_of_periodicDirichlet {a b c d : ℝ}
    (hab : a < b) (hc : 0 < c) (hcd : c < d) {u : ℍ → ℂ} {lam : ℂ}
    (hu : IsC2OnUpperHalfPlane u) (hbdry : HasPeriodicDirichletBdry a b c d u)
    (heig : ∀ z : ℍ, hyperbolicLaplacian u z = lam * u z)
    {z₀ : ℍ} (hz_re : z₀.re ∈ Ioo a b) (hz_im : z₀.im ∈ Ioo c d) (hne : u z₀ ≠ 0) :
    0 ≤ lam.re ∧ lam.im = 0 := by
  have hself : (∫ y in c..d, ∫ x in a..b,
      star (u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) *
        hyperbolicLaplacian u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) / (y : ℂ) ^ 2) =
      (((∫ y in c..d, ∫ x in a..b,
        (‖partialX u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))‖ ^ 2 +
          ‖partialY u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))‖ ^ 2)) : ℝ) : ℂ) := by
    rw [hyperbolicGreen_first_periodicDirichlet hab hc hcd hu hu hbdry hbdry,
      dirichlet_integral_eq_ofReal]
  have him0 : (∫ y in c..d, ∫ x in a..b,
      star (u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) *
        hyperbolicLaplacian u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) /
        (y : ℂ) ^ 2).im = 0 := by rw [hself, ofReal_im]
  have hre0 : 0 ≤ (∫ y in c..d, ∫ x in a..b,
      star (u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) *
        hyperbolicLaplacian u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) /
        (y : ℂ) ^ 2).re := by
    rw [hself, ofReal_re]
    exact intervalIntegral.integral_nonneg hcd.le fun y _ ↦
      intervalIntegral.integral_nonneg hab.le fun x _ ↦ by positivity
  let N_int : ℝ := ∫ y in c..d, ∫ x in a..b, ‖uhpPlane u (x, y)‖ ^ 2 / y ^ 2
  have hint_eq : (∫ y in c..d, ∫ x in a..b,
      star (u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) *
        hyperbolicLaplacian u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) /
        (y : ℂ) ^ 2) = lam * (N_int : ℂ) := by
    refine (intervalIntegral.integral_congr fun y _ ↦ ((intervalIntegral.integral_congr fun x _ ↦
      ?_).trans (intervalIntegral.integral_const_mul lam _)).trans (congrArg (lam * ·)
      (Complex.ofRealLI.intervalIntegral_comp_comm _))).trans ((intervalIntegral.integral_const_mul
      lam _).trans (congrArg (lam * ·) (Complex.ofRealLI.intervalIntegral_comp_comm _)))
    rw [heig]; change star (uhpPlane u (x, y)) * (lam * uhpPlane u (x, y)) / (y : ℂ) ^ 2 = _
    rw [show star (uhpPlane u (x, y)) * (lam * uhpPlane u (x, y)) =
      lam * (star (uhpPlane u (x, y)) * uhpPlane u (x, y)) by ring, mul_div_assoc]
    congr 1; simp [RCLike.conj_mul]
  let F : ℝ → ℝ → ℝ := fun y x ↦ ‖uhpPlane u (x, max c y)‖ ^ 2 / (max c y) ^ 2
  have hF_cont : Continuous F.uncurry :=
    ((continuous_norm.comp ((contDiffOn_uhpPlane hu).continuousOn.comp_continuous
      (continuous_snd.prodMk (continuous_const.max continuous_fst))
      fun q ↦ lt_of_lt_of_le hc (le_max_left c q.1))).pow 2).div
      ((continuous_const.max continuous_fst).pow 2)
      fun q ↦ pow_ne_zero 2 (lt_of_lt_of_le hc (le_max_left c q.1)).ne'
  have hy0_pos : 0 < ∫ x in a..b, F z₀.im x := intervalIntegral.integral_pos hab
    (hF_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun x _ ↦ by dsimp [F]; positivity) ⟨z₀.re, ⟨hz_re.1.le, hz_re.2.le⟩, by
      have hz_eq : uhpPlane u (z₀.re, z₀.im) = u z₀ := by
        simp [uhpPlane, UpperHalfPlane.ofComplex_apply_of_im_pos z₀.im_pos,
          UpperHalfPlane.re_add_im]
      dsimp [F]; rw [max_eq_right hz_im.1.le, hz_eq]
      exact div_pos (pow_pos (norm_pos_iff.mpr hne) 2) (pow_pos z₀.im_pos 2)⟩
  have hN_pos : 0 < N_int := (intervalIntegral.integral_pos hcd
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hF_cont a b).continuousOn
    (fun y _ ↦ intervalIntegral.integral_nonneg hab.le fun x _ ↦ by dsimp [F]; positivity)
    ⟨z₀.im, ⟨hz_im.1.le, hz_im.2.le⟩, hy0_pos⟩).trans_eq (intervalIntegral.integral_congr
      fun y hy ↦ by simp [F, max_eq_right (Set.uIcc_of_le hcd.le ▸ hy).1])
  rw [hint_eq] at him0 hre0
  simp only [mul_im, ofReal_re, ofReal_im, mul_zero, mul_re, sub_zero] at him0 hre0
  constructor <;> nlinarith

/-- Explicit smooth nonvanishing eigenfunction witnessing
`eigenvalue_nonneg_real_of_periodicDirichlet` on every rectangle $[a, b] \times [c, d] \subset
\mathbb{H}$: $u(x + i y) = \sqrt{y}\,\sin(\pi \log(y / c) / \log(d / c))$ with
$\lambda = \frac{1}{4} + (\pi / \log(d / c))^2 > 0$. -/
theorem exists_smooth_periodicDirichlet_eigenfunction {a b c d : ℝ}
    (hab : a < b) (hc : 0 < c) (hcd : c < d) :
    ∃ (u : ℍ → ℂ) (lam : ℂ) (z₀ : ℍ),
      IsSmoothOnUpperHalfPlane u ∧ HasPeriodicDirichletBdry a b c d u ∧
      (∀ z : ℍ, hyperbolicLaplacian u z = lam * u z) ∧
      z₀.re ∈ Ioo a b ∧ z₀.im ∈ Ioo c d ∧ u z₀ ≠ 0 := by
  have hd : 0 < d := hc.trans hcd
  have hL : 0 < Real.log (d / c) := Real.log_pos ((one_lt_div hc).mpr hcd)
  let freq : ℝ := Real.pi / Real.log (d / c)
  let f : ℝ → ℝ := fun y ↦ Real.sqrt y * Real.sin (freq * Real.log (y / c))
  let u : ℍ → ℂ := fun z ↦ (f z.im : ℂ)
  let lam : ℂ := ((1 / 4 + freq ^ 2 : ℝ) : ℂ)
  let z₀ : ℍ := ⟨(((a + b) / 2 : ℝ) : ℂ) + ((Real.sqrt (c * d) : ℝ) : ℂ) * I,
    by simpa using Real.sqrt_pos.mpr (mul_pos hc hd)⟩
  have hzim : z₀.im = Real.sqrt (c * d) := by simp [z₀]
  have hf_d1 : ∀ {y : ℝ}, 0 < y → HasDerivAt f
      (1 / (2 * Real.sqrt y) * Real.sin (freq * Real.log (y / c)) +
        freq / Real.sqrt y * Real.cos (freq * Real.log (y / c))) y := fun {y} hy ↦ by
    have hlog : HasDerivAt (fun t : ℝ ↦ freq * Real.log (t / c)) (freq / y) y := by
      have h1 := ((hasDerivAt_id' y).div_const c).log (div_pos hy hc).ne'
      convert h1.const_mul freq using 1; field_simp [hc.ne', hy.ne']
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (freq * Real.log (t / c)))
        (Real.cos (freq * Real.log (y / c)) * (freq / y)) y := (Real.hasDerivAt_sin _).comp y hlog
    have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
    have hsq0 : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    convert (Real.hasDerivAt_sqrt hy.ne').mul hsin using 1
    field_simp [hy.ne', hsq0]; rw [hsq]; ring
  have hf_d2 : ∀ {y : ℝ}, 0 < y → HasDerivAt
      (fun t : ℝ ↦ 1 / (2 * Real.sqrt t) * Real.sin (freq * Real.log (t / c)) +
        freq / Real.sqrt t * Real.cos (freq * Real.log (t / c)))
      (-((1 / 4 + freq ^ 2) / y ^ 2) * f y) y := fun {y} hy ↦ by
    have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
    have hsq0 : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    have hlog : HasDerivAt (fun t : ℝ ↦ freq * Real.log (t / c)) (freq / y) y := by
      have h1 := ((hasDerivAt_id' y).div_const c).log (div_pos hy hc).ne'
      convert h1.const_mul freq using 1; field_simp [hc.ne', hy.ne']
    have hinv : HasDerivAt (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (-(1 / (2 * y * Real.sqrt y))) y := by
      convert (Real.hasDerivAt_sqrt hy.ne').inv hsq0 using 1
      field_simp [hy.ne', hsq0]; rw [hsq]
    have ht1 : HasDerivAt (fun t : ℝ ↦ (1 / 2) * (Real.sqrt t)⁻¹ *
        Real.sin (freq * Real.log (t / c)))
        ((1 / 2) * (-(1 / (2 * y * Real.sqrt y))) * Real.sin (freq * Real.log (y / c)) +
          (1 / 2) * (Real.sqrt y)⁻¹ * (Real.cos (freq * Real.log (y / c)) * (freq / y))) y :=
      (hinv.const_mul (1 / 2)).mul ((Real.hasDerivAt_sin _).comp y hlog)
    have ht2 : HasDerivAt (fun t : ℝ ↦ freq * (Real.sqrt t)⁻¹ *
        Real.cos (freq * Real.log (t / c)))
        (freq * (-(1 / (2 * y * Real.sqrt y))) * Real.cos (freq * Real.log (y / c)) +
          freq * (Real.sqrt y)⁻¹ * (-Real.sin (freq * Real.log (y / c)) * (freq / y))) y :=
      (hinv.const_mul freq).mul ((Real.hasDerivAt_cos _).comp y hlog)
    have heq : (fun t : ℝ ↦ 1 / (2 * Real.sqrt t) * Real.sin (freq * Real.log (t / c)) +
          freq / Real.sqrt t * Real.cos (freq * Real.log (t / c))) =
        (fun t : ℝ ↦ (1 / 2) * (Real.sqrt t)⁻¹ * Real.sin (freq * Real.log (t / c)) +
          freq * (Real.sqrt t)⁻¹ * Real.cos (freq * Real.log (t / c))) := by
      ext t; ring
    rw [heq]; convert ht1.add ht2 using 1
    dsimp only [f]; field_simp [hy.ne', hsq0]; rw [hsq]; ring
  refine ⟨u, lam, z₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isSmoothOnUpperHalfPlane_iff]
    have hIm : ContDiffOn ℝ ∞ (fun w : ℂ ↦ w.im) {w : ℂ | 0 < w.im} :=
      Complex.imCLM.contDiff.contDiffOn
    have hSqrt : ContDiffOn ℝ ∞ (fun w : ℂ ↦ w.im ^ (1 / 2 : ℝ)) {w : ℂ | 0 < w.im} :=
      hIm.rpow_const_of_ne (fun w hw ↦ hw.ne')
    have hLog : ContDiffOn ℝ ∞ (fun w : ℂ ↦ Real.log (w.im / c)) {w : ℂ | 0 < w.im} :=
      (hIm.div_const c).log fun w hw ↦ (div_pos hw hc).ne'
    have hSin : ContDiffOn ℝ ∞ (fun w : ℂ ↦ Real.sin (freq * Real.log (w.im / c)))
        {w : ℂ | 0 < w.im} := Real.contDiff_sin.comp_contDiffOn (contDiffOn_const.mul hLog)
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (hSqrt.mul hSin)).congr fun w hw ↦ by
      simp [u, f, UpperHalfPlane.ofComplex_apply_of_im_pos hw, Real.sqrt_eq_rpow]
  · refine ⟨fun x _ ↦ ⟨?_, ?_⟩, fun y hy_icc ↦ ⟨?_, ?_⟩⟩
    · simp [u, f, (uhp_ofC hc).2, div_self hc.ne']
    · simp only [u, f, (uhp_ofC hd).2, freq, div_mul_cancel₀ _ hL.ne', Real.sin_pi, mul_zero,
        ofReal_zero]
    · have hy : 0 < y := lt_of_lt_of_le hc hy_icc.1
      simp [u, (uhp_ofC hy).2]
    · have hy : 0 < y := lt_of_lt_of_le hc hy_icc.1
      have hpx : ∀ x : ℝ, partialX u (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) = 0 := by
        intro x; rw [partialX_def, (uhp_ofC hy).2]
        have hconst : (fun t : ℝ ↦ (u ∘ UpperHalfPlane.ofComplex) ((t : ℂ) + (y : ℂ) * I)) =
            fun _ ↦ (f y : ℂ) := by ext t; simp [u, (uhp_ofC hy).2]
        rw [hconst, deriv_const]
      rw [hpx b, hpx a]
  · intro z
    have hy : 0 < z.im := z.im_pos
    rw [hyperbolicLaplacian_def]
    have hx0 : deriv (deriv (fun x : ℝ ↦ (u ∘ UpperHalfPlane.ofComplex)
        ((x : ℂ) + (z.im : ℂ) * I))) z.re = 0 := by
      have hconst : (fun x : ℝ ↦ (u ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (z.im : ℂ) * I)) =
          fun _ ↦ (f z.im : ℂ) := by ext x; simp [u, (uhp_ofC hy).2]
      rw [hconst]; simp
    have hd1_ev : deriv (fun y : ℝ ↦ (u ∘ UpperHalfPlane.ofComplex) ((z.re : ℂ) + (y : ℂ) * I)) =ᶠ[
        𝓝 z.im] fun y : ℝ ↦ ((1 / (2 * Real.sqrt y) * Real.sin (freq * Real.log (y / c)) +
        freq / Real.sqrt y * Real.cos (freq * Real.log (y / c)) : ℝ) : ℂ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with y hy'
      have hev : (fun t : ℝ ↦ (u ∘ UpperHalfPlane.ofComplex) ((z.re : ℂ) + (t : ℂ) * I)) =ᶠ[𝓝 y]
          fun t : ℝ ↦ (f t : ℂ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hy'] with t ht
        simp [u, (uhp_ofC ht).2]
      rw [hev.deriv_eq]
      exact (hf_d1 hy').ofReal_comp.deriv
    have hy2 : deriv (deriv (fun y : ℝ ↦ (u ∘ UpperHalfPlane.ofComplex)
        ((z.re : ℂ) + (y : ℂ) * I))) z.im =
        ((-((1 / 4 + freq ^ 2) / z.im ^ 2) * f z.im : ℝ) : ℂ) := by
      rw [hd1_ev.deriv_eq]
      exact (hf_d2 hy).ofReal_comp.deriv
    rw [hx0, hy2, zero_add]
    have hy0 : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    dsimp only [lam, u]; push_cast; field_simp [hy0]
  · have hzre : z₀.re = (a + b) / 2 := by simp [z₀]
    rw [hzre]; exact ⟨by linarith, by linarith⟩
  · rw [hzim]
    exact ⟨Real.lt_sqrt_of_sq_lt (by nlinarith), (Real.sqrt_lt' hd).mpr (by nlinarith)⟩
  · have hrat : Real.sqrt (c * d) / c = Real.sqrt (d / c) := by
      rw [Real.sqrt_div hd.le, Real.sqrt_mul hc.le]
      have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
      have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
      field_simp [hsc]; nlinarith [hsq]
    have harg : freq * Real.log (z₀.im / c) = Real.pi / 2 := by
      rw [hzim, hrat, Real.log_sqrt (div_pos hd hc).le]
      dsimp only [freq]; field_simp [hL.ne']
    have hpos : 0 < Real.sqrt z₀.im := Real.sqrt_pos.mpr z₀.im_pos
    simp only [u, f, harg, Real.sin_pi_div_two, mul_one, ne_eq, Complex.ofReal_eq_zero]
    exact hpos.ne'

/-- Boundary-decay sharpness: $z \mapsto (\mathrm{Im}\,z)^s$ ($s > 1$) has eigenvalue
$s(1 - s) < 0$. -/
theorem hyperbolicLaplacian_im_rpow_neg_of_one_lt {s : ℝ} (hs : 1 < s) :
    s * (1 - s) < 0 ∧ ∀ z : ℍ, (z.im : ℂ) ^ (s : ℂ) ≠ 0 ∧
      hyperbolicLaplacian (fun w : ℍ ↦ (w.im : ℂ) ^ (s : ℂ)) z =
        ((s * (1 - s) : ℝ) : ℂ) * (z.im : ℂ) ^ (s : ℂ) := by
  refine ⟨by nlinarith, fun z ↦ ⟨?_, by simpa using hyperbolicLaplacian_im_cpow (s : ℂ) z⟩⟩
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr z.im_pos.ne')]
  exact Complex.exp_ne_zero _

/-! ### 2. Real-Analytic Eisenstein Series, Scattering Matrices, and Selberg Zeta -/

/-- **Epstein real-analytic Eisenstein series**
$\sum_{(c,d)\neq(0,0)} (\mathrm{Im}\,z)^s/|c z+d|^{2s}$. -/
def epsteinEisenstein (s : ℂ) (z : ℍ) : ℂ := ∑' p : ℤ × ℤ,
  if p = (0, 0) then 0 else (z.im : ℂ) ^ s / ((‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ : ℂ) ^ (2 * s))

theorem epsteinEisenstein_def (s : ℂ) (z : ℍ) : epsteinEisenstein s z = ∑' p : ℤ × ℤ,
    if p = (0, 0) then 0
    else (z.im : ℂ) ^ s / ((‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ : ℂ) ^ (2 * s)) := rfl

/-- **Level-one real-analytic Eisenstein series**
$\frac12\sum_{\gcd(c,d)=1}(\mathrm{Im}\,z)^s/|c z+d|^{2s}$. -/
def levelOneRealAnalyticEisenstein (s : ℂ) (z : ℍ) : ℂ := (1 / 2 : ℂ) * ∑' p : ℤ × ℤ,
  if Int.gcd p.1 p.2 = 1
    then (z.im : ℂ) ^ s / ((‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ : ℂ) ^ (2 * s))
    else 0

theorem levelOneRealAnalyticEisenstein_def (s : ℂ) (z : ℍ) :
    levelOneRealAnalyticEisenstein s z = (1 / 2 : ℂ) *
      ∑' p : ℤ × ℤ, if Int.gcd p.1 p.2 = 1
        then (z.im : ℂ) ^ s / ((‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ : ℂ) ^ (2 * s)) else 0 := rfl

private lemma lattice_linear_ne_zero {z : ℍ} {c d : ℤ} (h : (c, d) ≠ (0, 0)) :
    (c : ℂ) * (z : ℂ) + (d : ℂ) ≠ 0 := fun h0 ↦ by
  have hc0 : c = 0 := by
    exact_mod_cast (mul_eq_zero.mp (by simpa using congrArg Complex.im h0 :
      (c : ℝ) * z.im = 0)).resolve_right z.im_pos.ne'
  subst hc0
  exact h (Prod.ext rfl (by exact_mod_cast (by simpa using h0 : (d : ℂ) = 0)))

/-- Absolute summability of `epsteinEisenstein` for $\mathrm{Re}(s) > 1$. -/
theorem summable_norm_epsteinEisenstein {s : ℂ} (hs : 1 < s.re) (z : ℍ) :
    Summable fun p : ℤ × ℤ ↦ ‖if p = (0, 0) then (0 : ℂ)
      else (z.im : ℂ) ^ s / ((‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ : ℂ) ^ (2 * s))‖ := by
  let e : (ℤ × ℤ) ≃ (Fin 2 → ℤ) :=
    ⟨fun p ↦ ![p.1, p.2], fun v ↦ (v 0, v 1), fun _ ↦ rfl, fun v ↦ by ext i; fin_cases i <;> rfl⟩
  have hsum : Summable fun v : Fin 2 → ℤ ↦
      z.im ^ s.re * (EisensteinSeries.r z ^ (-(2 * s.re)) * ‖v‖ ^ (-(2 * s.re))) :=
    ((EisensteinSeries.summable_one_div_norm_rpow
      (by linarith : 2 < 2 * s.re)).mul_left _).mul_left _
  refine (e.summable_iff.mpr hsum).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  by_cases hp : p = (0, 0)
  · simp only [hp, ↓reduceIte, norm_zero]
    exact mul_nonneg (Real.rpow_nonneg z.im_pos.le _) (mul_nonneg
      (Real.rpow_nonneg (EisensteinSeries.r_pos z).le _) (Real.rpow_nonneg (norm_nonneg _) _))
  · simp only [hp, ↓reduceIte, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos z.im_pos]
    have hpos : 0 < ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ :=
      norm_pos_iff.mpr (lattice_linear_ne_zero hp)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, show (2 * s).re = 2 * s.re by simp,
      div_eq_mul_inv, ← Real.rpow_neg hpos.le]
    exact mul_le_mul_of_nonneg_left
      (EisensteinSeries.summand_bound (z := z) (by linarith) ![p.1, p.2])
      (Real.rpow_pos_of_pos z.im_pos _).le

/-- Absolute summability of `levelOneRealAnalyticEisenstein` for $\mathrm{Re}(s) > 1$. -/
theorem summable_norm_levelOneRealAnalyticEisenstein {s : ℂ} (hs : 1 < s.re) (z : ℍ) :
    Summable fun p : ℤ × ℤ ↦ ‖if Int.gcd p.1 p.2 = 1
      then (z.im : ℂ) ^ s / ((‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ : ℂ) ^ (2 * s)) else 0‖ :=
  (summable_norm_epsteinEisenstein hs z).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ by
    by_cases hg : Int.gcd p.1 p.2 = 1
    · have hp : p ≠ (0, 0) := by rintro rfl; simp at hg
      simp [hg, hp]
    · simp [hg]

private lemma cpow_div_norm_sq_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℂ) :
    (x : ℂ) ^ s / ((y : ℂ) ^ (2 * s)) = ((x / y ^ 2 : ℝ) : ℂ) ^ s := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
    ← Complex.ofReal_log hx.le, ← Complex.ofReal_log hy.le,
    ← Complex.ofReal_log (by positivity : 0 ≤ x / y ^ 2),
    Real.log_div hx.ne' (pow_ne_zero 2 hy.ne'), Real.log_pow, ← Complex.exp_sub]
  congr 1; push_cast; ring

/-- Exact $\mathrm{SL}_2(\mathbb{Z})$-invariance $E(\gamma \cdot z, s) = E(z, s)$. -/
theorem levelOneRealAnalyticEisenstein_smul (s : ℂ) (γ : SL(2, ℤ)) (z : ℍ) :
    levelOneRealAnalyticEisenstein s (γ • z) = levelOneRealAnalyticEisenstein s z := by
  rw [levelOneRealAnalyticEisenstein_def, levelOneRealAnalyticEisenstein_def]; congr 1
  let a := γ.1 0 0; let b := γ.1 0 1; let c₀ := γ.1 1 0; let d₀ := γ.1 1 1
  have hdet : a * d₀ - b * c₀ = 1 := by have hd := γ.2; rw [Matrix.det_fin_two] at hd; exact hd
  let ψ : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    { toFun := fun p ↦ (p.1 * a + p.2 * c₀, p.1 * b + p.2 * d₀)
      invFun := fun q ↦ (q.1 * d₀ - q.2 * c₀, -q.1 * b + q.2 * a)
      left_inv := fun p ↦ by
        ext <;> dsimp <;> [linear_combination p.1 * hdet; linear_combination p.2 * hdet]
      right_inv := fun q ↦ by
        ext <;> dsimp <;> [linear_combination q.1 * hdet; linear_combination q.2 * hdet] }
  conv_rhs => rw [← ψ.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have hgcd : Int.gcd (ψ p).1 (ψ p).2 = Int.gcd p.1 p.2 := Nat.dvd_antisymm (Int.dvd_gcd
    (by
      have h := dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left (ψ p).1 (ψ p).2) d₀)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right (ψ p).1 (ψ p).2) c₀)
      rwa [show (ψ p).1 * d₀ - (ψ p).2 * c₀ = p.1 by dsimp [ψ]; linear_combination p.1 * hdet]
        at h)
    (by
      have h := dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left (ψ p).1 (ψ p).2) (-b))
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right (ψ p).1 (ψ p).2) a)
      rwa [show (ψ p).1 * -b + (ψ p).2 * a = p.2 by dsimp [ψ]; linear_combination p.2 * hdet]
        at h))
    (Int.dvd_gcd (dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left p.1 p.2) a)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right p.1 p.2) c₀))
      (dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left p.1 p.2) b)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right p.1 p.2) d₀)))
  by_cases hg : Int.gcd p.1 p.2 = 1
  · have hgψ : Int.gcd (ψ p).1 (ψ p).2 = 1 := hgcd.trans hg
    have hp : p ≠ (0, 0) := by rintro rfl; simp at hg
    have hψp : ψ p ≠ (0, 0) := by rintro h0; simp [h0] at hgψ
    have hden_ne : (c₀ : ℂ) * (z : ℂ) + (d₀ : ℂ) ≠ 0 := lattice_linear_ne_zero fun h0 ↦ by
      rcases Prod.mk.inj h0 with ⟨hc, hd⟩
      have : a * d₀ - b * c₀ = 0 := by rw [hc, hd]; ring
      linarith
    have hsmul_coe : ((γ • z : ℍ) : ℂ) =
        ((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((c₀ : ℂ) * (z : ℂ) + (d₀ : ℂ)) := by
      simpa [a, b, c₀, d₀] using UpperHalfPlane.coe_specialLinearGroup_apply γ z
    have hsmul_im : (γ • z).im = z.im / ‖(c₀ : ℂ) * (z : ℂ) + (d₀ : ℂ)‖ ^ 2 := by
      have h := ModularGroup.im_smul_eq_div_normSq (g := γ) (z := z)
      have hden_eq : UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z =
          (c₀ : ℂ) * (z : ℂ) + (d₀ : ℂ) := by
        simp [UpperHalfPlane.denom, c₀, d₀]
      rwa [hden_eq, Complex.normSq_eq_norm_sq] at h
    have hlin : (p.1 : ℂ) * ((γ • z : ℍ) : ℂ) + (p.2 : ℂ) =
        (((ψ p).1 : ℂ) * (z : ℂ) + ((ψ p).2 : ℂ)) / ((c₀ : ℂ) * (z : ℂ) + (d₀ : ℂ)) := by
      rw [hsmul_coe, mul_div_assoc', div_add' _ _ _ hden_ne, div_eq_div_iff hden_ne hden_ne]
      dsimp [ψ]; push_cast; ring
    have hn1 : 0 < ‖(p.1 : ℂ) * ((γ • z : ℍ) : ℂ) + (p.2 : ℂ)‖ :=
      norm_pos_iff.mpr (lattice_linear_ne_zero hp)
    have hn2 : 0 < ‖((ψ p).1 : ℂ) * (z : ℂ) + ((ψ p).2 : ℂ)‖ :=
      norm_pos_iff.mpr (lattice_linear_ne_zero hψp)
    simp only [hg, hgψ, ↓reduceIte]
    rw [cpow_div_norm_sq_eq (γ • z).im_pos hn1 s, cpow_div_norm_sq_eq z.im_pos hn2 s]
    congr 2; rw [hsmul_im, hlin, norm_div, div_pow]
    have hden_pos : 0 < ‖(c₀ : ℂ) * (z : ℂ) + (d₀ : ℂ)‖ ^ 2 := pow_pos (norm_pos_iff.mpr hden_ne) 2
    field_simp [hden_pos.ne', hn2.ne']
  · have hgψ : Int.gcd (ψ p).1 (ψ p).2 ≠ 1 := hgcd.symm ▸ hg; simp [hg, hgψ]

/-- `levelOneRealAnalyticEisenstein s` is `IsGroupInvariant` under $\mathcal{SL}$. -/
theorem isGroupInvariant_levelOneRealAnalyticEisenstein (s : ℂ) :
    IsGroupInvariant 𝒮ℒ (levelOneRealAnalyticEisenstein s) := by
  rw [isGroupInvariant_def]; rintro _ ⟨γ, -, rfl⟩ z
  exact levelOneRealAnalyticEisenstein_smul s γ z

/-- **Zeta factorization**: $E^{\mathrm{Ep}}(z, s) = 2\,\zeta(2 s)\,E(z, s)$ for
$\mathrm{Re}(s) > 1$. -/
theorem epsteinEisenstein_eq_two_mul_riemannZeta_mul {s : ℂ} (hs : 1 < s.re) (z : ℍ) :
    epsteinEisenstein s z = 2 * riemannZeta (2 * s) * levelOneRealAnalyticEisenstein s z := by
  classical
  let g : ℤ × ℤ → ℂ := fun p ↦ (z.im : ℂ) ^ s / ((‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ : ℂ) ^ (2 * s))
  let PosSet : Set ℕ := {k : ℕ | 0 < k}
  let PrimSet : Set (ℤ × ℤ) := {q : ℤ × ℤ | Int.gcd q.1 q.2 = 1}
  let NzSet : Set (ℤ × ℤ) := {p : ℤ × ℤ | p ≠ (0, 0)}
  have h2s : 1 < (2 * s).re := by simp; linarith
  have h2s_ne : 2 * s ≠ 0 := mul_ne_zero two_ne_zero fun h0 ↦ by rw [h0] at hs; simp at hs; linarith
  have hzeta_norm : Summable fun k : PosSet ↦ ‖1 / (k.1 : ℂ) ^ (2 * s)‖ :=
    ((Real.summable_nat_rpow_inv.mpr h2s).comp_injective Subtype.val_injective).congr fun k ↦ by
      rw [Function.comp_apply, one_div, norm_inv, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr k.2)]
  let bij : (PosSet × PrimSet) ≃ NzSet :=
    { toFun := fun ⟨k, q⟩ ↦ ⟨((k.1 : ℤ) * q.1.1, (k.1 : ℤ) * q.1.2), fun h0 ↦ by
        have hk0 : (k.1 : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr k.2.ne'
        have hg : Int.gcd q.1.1 q.1.2 = 1 := q.2
        rw [(mul_eq_zero.mp (Prod.mk.inj h0).1).resolve_left hk0,
          (mul_eq_zero.mp (Prod.mk.inj h0).2).resolve_left hk0] at hg
        simp at hg⟩
      invFun := fun p ↦
        let d := Int.gcd p.1.1 p.1.2
        have hd : 0 < d := Int.gcd_pos_iff.mpr (not_and_or.mp fun ⟨h1, h2⟩ ↦ p.2 (Prod.ext h1 h2))
        ⟨⟨d, hd⟩, ⟨(p.1.1 / (d : ℤ), p.1.2 / (d : ℤ)), Int.gcd_div_gcd_div_gcd hd⟩⟩
      left_inv := fun ⟨k, q⟩ ↦ by
        have hd : Int.gcd ((k.1 : ℤ) * q.1.1) ((k.1 : ℤ) * q.1.2) = k.1 := by
          rw [Int.gcd_mul_left, Int.natAbs_natCast, q.2, mul_one]
        have hk0 : (k.1 : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr k.2.ne'
        ext <;> dsimp <;> [exact hd; rw [hd, Int.mul_ediv_cancel_left _ hk0];
          rw [hd, Int.mul_ediv_cancel_left _ hk0]]
      right_inv := fun p ↦ by
        ext <;> [exact Int.mul_ediv_cancel' (Int.gcd_dvd_left p.1.1 p.1.2);
          exact Int.mul_ediv_cancel' (Int.gcd_dvd_right p.1.1 p.1.2)] }
  have htsum_nz : epsteinEisenstein s z = ∑' p : NzSet, g p.1 := by
    change (∑' p : ℤ × ℤ, if p = (0, 0) then 0 else g p) = _
    rw [← tsum_subtype_eq_of_support_subset (s := NzSet) fun p hp ↦ by
      by_contra h0; exact hp (by simp [not_not.mp h0])]
    exact tsum_congr fun p ↦ ite_eq_right_iff.mpr fun h ↦ absurd h p.2
  have htsum_prim : (∑' q : ℤ × ℤ, if Int.gcd q.1 q.2 = 1 then g q else 0) =
      ∑' q : PrimSet, g q.1 := by
    rw [← tsum_subtype_eq_of_support_subset (s := PrimSet) fun q hq ↦ by
      by_contra h0; have : Int.gcd q.1 q.2 ≠ 1 := h0; exact hq (by simp [this])]
    exact tsum_congr fun q ↦ ite_eq_left_iff.mpr fun h ↦ absurd q.2 h
  have hterm : ∀ x : PosSet × PrimSet, g (bij x).1 = (1 / (x.1.1 : ℂ) ^ (2 * s)) * g x.2.1 :=
    fun ⟨k, q⟩ ↦ by
      have hq_nz : q.1 ≠ (0, 0) := fun h0 ↦ by
        have hg : Int.gcd q.1.1 q.1.2 = 1 := q.2
        simp [(Prod.mk.inj h0).1, (Prod.mk.inj h0).2] at hg
      have hnorm : ‖(((bij ⟨k, q⟩).1.1 : ℂ) * (z : ℂ) + ((bij ⟨k, q⟩).1.2 : ℂ))‖ =
          (k.1 : ℝ) * ‖(q.1.1 : ℂ) * (z : ℂ) + (q.1.2 : ℂ)‖ := by
        rw [show (((bij ⟨k, q⟩).1.1 : ℂ) * (z : ℂ) + ((bij ⟨k, q⟩).1.2 : ℂ)) =
          (k.1 : ℂ) * ((q.1.1 : ℂ) * (z : ℂ) + (q.1.2 : ℂ)) by dsimp [bij]; push_cast; ring,
          norm_mul, Complex.norm_natCast]
      have hcpow : (((k.1 : ℝ) * ‖(q.1.1 : ℂ) * (z : ℂ) + (q.1.2 : ℂ)‖ : ℝ) : ℂ) ^ (2 * s) =
          (k.1 : ℂ) ^ (2 * s) * (‖(q.1.1 : ℂ) * (z : ℂ) + (q.1.2 : ℂ)‖ : ℂ) ^ (2 * s) := by
        simpa using Complex.mul_cpow_ofReal_nonneg (Nat.cast_pos.mpr k.2).le
          (norm_pos_iff.mpr (lattice_linear_ne_zero hq_nz)).le (2 * s)
      dsimp only [g]; rw [hnorm, hcpow]; ring
  have hzeta_eq : riemannZeta (2 * s) = ∑' k : PosSet, 1 / (k.1 : ℂ) ^ (2 * s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow h2s]; symm
    exact tsum_subtype_eq_of_support_subset (f := fun n : ℕ ↦ 1 / (n : ℂ) ^ (2 * s)) (s := PosSet)
      fun n hn ↦ Nat.pos_of_ne_zero fun h0 ↦ hn (by simp [h0, Complex.zero_cpow h2s_ne])
  have hsub_prim : Summable fun q : PrimSet ↦ ‖g q.1‖ :=
    ((summable_norm_levelOneRealAnalyticEisenstein hs z).comp_injective
      Subtype.val_injective).congr fun q ↦ by
      have hq : Int.gcd q.1.1 q.1.2 = 1 := q.2; simp [Function.comp_apply, g, hq]
  rw [htsum_nz, ← bij.tsum_eq]; simp_rw [hterm]
  rw [← tsum_mul_tsum_of_summable_norm hzeta_norm hsub_prim, ← hzeta_eq, ← htsum_prim,
    levelOneRealAnalyticEisenstein_def]
  change _ = 2 * riemannZeta (2 * s) * ((1 / 2 : ℂ) * _); ring

/-- **Level-one Eisenstein scattering factor**
$\Lambda_{\mathbb{Q}}(2 - 2 s) / \Lambda_{\mathbb{Q}}(2 s)$. -/
def levelOneScattering (s : ℂ) : ℂ :=
  completedRiemannZeta (2 - 2 * s) / completedRiemannZeta (2 * s)

theorem levelOneScattering_def (s : ℂ) :
    levelOneScattering s = completedRiemannZeta (2 - 2 * s) / completedRiemannZeta (2 * s) := rfl

/-- Functional equation $\varphi(s)\,\varphi(1 - s) = 1$ away from zeros. -/
theorem levelOneScattering_mul_one_sub {s : ℂ}
    (h1 : completedRiemannZeta (2 * s) ≠ 0) (h2 : completedRiemannZeta (2 - 2 * s) ≠ 0) :
    levelOneScattering s * levelOneScattering (1 - s) = 1 := by
  rw [levelOneScattering_def, levelOneScattering_def, show 2 - 2 * (1 - s) = 2 * s by ring,
    show 2 * (1 - s) = 2 - 2 * s by ring, div_mul_div_comm,
    mul_comm (completedRiemannZeta (2 - 2 * s)), div_self (mul_ne_zero h1 h2)]

/-- Critical-line regularity and unitarity of `levelOneScattering` for $t \neq 0$. -/
theorem norm_levelOneScattering_criticalLine {t : ℝ} (ht : t ≠ 0) :
    DifferentiableAt ℂ levelOneScattering ((1 / 2 : ℂ) + (t : ℂ) * I) ∧
      ‖levelOneScattering ((1 / 2 : ℂ) + (t : ℂ) * I)‖ = 1 := by
  let s₀ : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have harg1 : (2 : ℂ) * s₀ = 1 + ((2 * t : ℝ) : ℂ) * I := by dsimp [s₀]; push_cast; ring
  have harg2 : (2 : ℂ) - 2 * s₀ = 1 + ((-2 * t : ℝ) : ℂ) * I := by dsimp [s₀]; push_cast; ring
  have hne := completedRiemannZeta_one_add_mul_I_ne_zero (2 * t)
  refine ⟨DifferentiableAt.div ((show DifferentiableAt ℂ completedRiemannZeta (2 - 2 * s₀) by
      rw [harg2]; exact differentiableAt_completedRiemannZeta_one_add_mul_I
        (mul_ne_zero (by norm_num) ht)).comp s₀
      ((differentiableAt_const (2 : ℂ)).sub (differentiableAt_id.const_mul (2 : ℂ))))
    ((show DifferentiableAt ℂ completedRiemannZeta (2 * s₀) by
      rw [harg1]; exact differentiableAt_completedRiemannZeta_one_add_mul_I
        (mul_ne_zero two_ne_zero ht)).comp s₀ (differentiableAt_id.const_mul (2 : ℂ)))
    (by rwa [harg1]), ?_⟩
  have hconj : (1 : ℂ) + ((-2 * t : ℝ) : ℂ) * I = conj (1 + ((2 * t : ℝ) : ℂ) * I) := by
    apply Complex.ext <;> simp
  change ‖levelOneScattering s₀‖ = 1
  rw [levelOneScattering_def, harg2, harg1, hconj, completedRiemannZeta_conj, norm_div,
    Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hne)]

/-- Abstract **multi-cusp Eisenstein scattering matrix** on $S \subseteq \mathbb{C}$. -/
def IsScatteringMatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Φ : ℂ → Matrix κ κ ℂ) (S : Set ℂ) : Prop :=
  (∀ s ∈ S, Φ s * Φ (1 - s) = 1) ∧ ∀ s ∈ S, (Φ (star s)).conjTranspose = Φ s

@[simp, grind =]
theorem isScatteringMatrix_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Φ : ℂ → Matrix κ κ ℂ) (S : Set ℂ) : IsScatteringMatrix Φ S ↔
      (∀ s ∈ S, Φ s * Φ (1 - s) = 1) ∧ ∀ s ∈ S, (Φ (star s)).conjTranspose = Φ s := Iff.rfl

/-- Determinant functional equation $(\det \Phi(s))(\det \Phi(1 - s)) = 1$. -/
theorem IsScatteringMatrix.det_mul_one_sub {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Φ : ℂ → Matrix κ κ ℂ} {S : Set ℂ} (hΦ : IsScatteringMatrix Φ S) {s : ℂ} (hs : s ∈ S) :
    (Φ s).det * (Φ (1 - s)).det = 1 := by rw [← Matrix.det_mul, hΦ.1 s hs, Matrix.det_one]

/-- Critical-line unitarity $\Phi(1/2 + i t)\,\Phi(1/2 + i t)^* = I$. -/
theorem IsScatteringMatrix.mul_conjTranspose_criticalLine {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Φ : ℂ → Matrix κ κ ℂ} {S : Set ℂ} (hΦ : IsScatteringMatrix Φ S) {t : ℝ}
    (ht : ((1 / 2 : ℂ) + (t : ℂ) * I) ∈ S) :
    Φ ((1 / 2 : ℂ) + (t : ℂ) * I) * (Φ ((1 / 2 : ℂ) + (t : ℂ) * I)).conjTranspose = 1 := by
  have hconj : (1 : ℂ) - ((1 / 2 : ℂ) + (t : ℂ) * I) = star ((1 / 2 : ℂ) + (t : ℂ) * I) := by
    apply Complex.ext <;> simp; norm_num
  have hrefl : (Φ ((1 / 2 : ℂ) + (t : ℂ) * I)).conjTranspose =
      Φ (star ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    simpa [star_star] using congrArg Matrix.conjTranspose (hΦ.2 _ ht).symm
  rw [hrefl, ← hconj]; exact hΦ.1 _ ht

/-- Unimodularity $\|\det \Phi(1/2 + i t)\| = 1$ on the critical line. -/
theorem IsScatteringMatrix.norm_det_criticalLine {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Φ : ℂ → Matrix κ κ ℂ} {S : Set ℂ} (hΦ : IsScatteringMatrix Φ S) {t : ℝ}
    (ht : ((1 / 2 : ℂ) + (t : ℂ) * I) ∈ S) : ‖(Φ ((1 / 2 : ℂ) + (t : ℂ) * I)).det‖ = 1 := by
  have hu := congrArg Matrix.det (hΦ.mul_conjTranspose_criticalLine ht)
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hu
  have hsq : ‖(Φ ((1 / 2 : ℂ) + (t : ℂ) * I)).det‖ ^ 2 = 1 := by
    simpa [norm_mul, Complex.norm_conj, sq] using congrArg Norm.norm hu
  nlinarith [norm_nonneg (Φ ((1 / 2 : ℂ) + (t : ℂ) * I)).det]

/-- `levelOneScattering` satisfies `IsScatteringMatrix` on its nonvanishing locus. -/
theorem isScatteringMatrix_levelOne :
    IsScatteringMatrix (fun s ↦ Matrix.scalar (Fin 1) (levelOneScattering s))
      {s : ℂ | completedRiemannZeta (2 * s) ≠ 0 ∧ completedRiemannZeta (2 - 2 * s) ≠ 0} := by
  refine ⟨fun s hs ↦ by rw [← map_mul, levelOneScattering_mul_one_sub hs.1 hs.2, map_one],
    fun s _ ↦ ?_⟩
  ext i j; fin_cases i; fin_cases j
  simp only [Matrix.conjTranspose_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    levelOneScattering_def]
  change conj (completedRiemannZeta (2 - 2 * conj s) / completedRiemannZeta (2 * conj s)) = _
  rw [map_div₀, ← completedRiemannZeta_conj, ← completedRiemannZeta_conj]; simp [map_ofNat]

/-- **Cofinite Selberg parabolic-hyperbolic product inversion** and Euler-product specialization. -/
theorem selbergParabolicProduct_mul_one_sub {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Γ : Subgroup PSL(2, ℝ)) {Φ : ℂ → Matrix κ κ ℂ} {S : Set ℂ}
    (hΦ : IsScatteringMatrix Φ S) {s : ℂ} (hs : s ∈ S)
    (hZ1 : TauCeti.Fuchsian.selbergZeta Γ s ≠ 0)
    (hZ2 : TauCeti.Fuchsian.selbergZeta Γ (1 - s) ≠ 0) :
    ((Φ s).det * (TauCeti.Fuchsian.selbergZeta Γ s / TauCeti.Fuchsian.selbergZeta Γ (1 - s))) *
      ((Φ (1 - s)).det *
        (TauCeti.Fuchsian.selbergZeta Γ (1 - s) / TauCeti.Fuchsian.selbergZeta Γ s)) = 1 ∧
      (∀ (Z : ℂ → ℂ), Differentiable ℂ Z →
        (∀ w : ℂ, 1 < w.re → Z w = TauCeti.Fuchsian.selbergEulerProduct Γ w) → 1 < s.re →
        (Φ s).det * TauCeti.Fuchsian.selbergZeta Γ s =
          (Φ s).det * TauCeti.Fuchsian.selbergEulerProduct Γ s) := by
  refine ⟨?_, fun Z hZ heq hs_re ↦ by
    rw [TauCeti.Fuchsian.selbergZeta_eq_of_differentiable hZ heq, heq s hs_re]⟩
  have hdet := hΦ.det_mul_one_sub hs; field_simp [hZ1, hZ2]; exact hdet

/-! ### 3. Whittaker–Bessel Eigenmodes, Maass Parity, and $\mathrm{GL}_2/\mathrm{GL}_3$ Bridges -/

/-- **$(r, n)$ Whittaker Macdonald–Bessel mode** $\sqrt{y}\,K_{i r}(2\pi |n| y)\,e^{2\pi i n x}$. -/
def whittakerBesselMode (r : ℝ) (n : ℤ) (z : ℍ) : ℂ :=
  (Real.sqrt z.im : ℂ) * (Real.besselKImag r (2 * Real.pi * |(n : ℝ)| * z.im) : ℂ) *
    Complex.exp (2 * Real.pi * I * (n : ℂ) * (z.re : ℂ))

theorem whittakerBesselMode_def (r : ℝ) (n : ℤ) (z : ℍ) : whittakerBesselMode r n z =
    (Real.sqrt z.im : ℂ) * (Real.besselKImag r (2 * Real.pi * |(n : ℝ)| * z.im) : ℂ) *
      Complex.exp (2 * Real.pi * I * (n : ℂ) * (z.re : ℂ)) := rfl

@[simp, grind =]
theorem whittakerBesselMode_neg_left (r : ℝ) (n : ℤ) (z : ℍ) :
    whittakerBesselMode (-r) n z = whittakerBesselMode r n z := by
  simp [whittakerBesselMode_def, Real.besselKImag_neg_left]

/-- Integer horizontal translation invariance $W_{r, n}(z + k) = W_{r, n}(z)$. -/
@[simp]
theorem whittakerBesselMode_vadd_int (r : ℝ) (n k : ℤ) (z : ℍ) :
    whittakerBesselMode r n ((k : ℝ) +ᵥ z) = whittakerBesselMode r n z := by
  have hre : ((k : ℝ) +ᵥ z).re = (k : ℝ) + z.re := by
    change (((k : ℝ) +ᵥ z : ℍ) : ℂ).re = _; rw [UpperHalfPlane.coe_vadd]; simp
  have him : ((k : ℝ) +ᵥ z).im = z.im := by
    change (((k : ℝ) +ᵥ z : ℍ) : ℂ).im = _; rw [UpperHalfPlane.coe_vadd]; simp
  rw [whittakerBesselMode_def, whittakerBesselMode_def, hre, him]; congr 1
  rw [show 2 * (Real.pi : ℂ) * I * (n : ℂ) * (((k : ℝ) + z.re : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * I * (n : ℂ) * (z.re : ℂ) + ((n * k : ℤ) : ℂ) * (2 * Real.pi * I) by
    push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Period-$1$ invariance $W_{r, n}(z + 1) = W_{r, n}(z)$ under standard Lean axioms. -/
@[simp]
theorem whittakerBesselMode_add_one (r : ℝ) (n : ℤ) (z : ℍ) (hz : 0 < ((z : ℂ) + 1).im) :
    whittakerBesselMode r n ⟨(z : ℂ) + 1, hz⟩ = whittakerBesselMode r n z := by
  rw [show (⟨(z : ℂ) + 1, hz⟩ : ℍ) = ((1 : ℤ) : ℝ) +ᵥ z by
    ext; simp [UpperHalfPlane.coe_vadd, add_comm], whittakerBesselMode_vadd_int]

/-- Smoothness ($C^\infty$) of `whittakerBesselMode r n` for $n \neq 0$. -/
theorem isSmoothOnUpperHalfPlane_whittakerBesselMode (r : ℝ) {n : ℤ} (hn : n ≠ 0) :
    IsSmoothOnUpperHalfPlane (whittakerBesselMode r n) := by
  rw [isSmoothOnUpperHalfPlane_iff]
  let c : ℝ := 2 * Real.pi * |(n : ℝ)|
  have hc : 0 < c := mul_pos (by positivity) (abs_pos.mpr (Int.cast_ne_zero.mpr hn))
  have hsqrt : ContDiffOn ℝ ∞ (fun w : ℂ ↦ (Real.sqrt w.im : ℂ)) {w : ℂ | 0 < w.im} :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn fun w hw ↦
      ((Real.contDiffAt_sqrt (ne_of_gt hw)).comp w
        Complex.imCLM.contDiff.contDiffAt).contDiffWithinAt
  have hbess : ContDiffOn ℝ ∞ (fun w : ℂ ↦ (Real.besselKImag r (c * w.im) : ℂ))
      {w : ℂ | 0 < w.im} :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn ((Real.contDiffOn_besselKImag_Ioi r).comp
      (contDiff_const.mul Complex.imCLM.contDiff).contDiffOn fun w hw ↦ mul_pos hc hw)
  have hexp : ContDiffOn ℝ ∞ (fun w : ℂ ↦ Complex.exp (2 * Real.pi * I * (n : ℂ) * (w.re : ℂ)))
      {w : ℂ | 0 < w.im} := (Complex.contDiff_exp.comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff))).contDiffOn
  exact ((hsqrt.mul hbess).mul hexp).congr fun w hw ↦ by
    simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
      whittakerBesselMode_def, c]

/-- Vanishing constant Fourier term for $n \neq 0$ under standard Lean axioms. -/
theorem hasZeroConstantTermAtInfty_whittakerBesselMode (r : ℝ) {n : ℤ} (hn : n ≠ 0) :
    HasZeroConstantTermAtInfty (whittakerBesselMode r n) := by
  rw [hasZeroConstantTermAtInfty_def]; intro y hy
  let A : ℂ := (Real.sqrt y : ℂ) * (Real.besselKImag r (2 * Real.pi * |(n : ℝ)| * y) : ℂ)
  let α : ℂ := 2 * Real.pi * I * (n : ℂ)
  have hα : α ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) (Int.cast_ne_zero.mpr hn)
  have hcongr : (fun x : ℝ ↦ (whittakerBesselMode r n ∘ UpperHalfPlane.ofComplex)
      ((x : ℂ) + (y : ℂ) * I)) = fun x : ℝ ↦ A * Complex.exp (α * (x : ℂ)) := by
    ext x; simp [Function.comp_apply, whittakerBesselMode_def, (uhp_ofC hy).1, (uhp_ofC hy).2,
      A, α, mul_assoc]
  rw [hcongr]
  have hcont : Continuous fun x : ℝ ↦ Complex.exp (α * (x : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  refine ⟨(continuous_const.mul hcont).intervalIntegrable 0 1, ?_⟩
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ Complex.exp (α * (t : ℂ)) / α)
      (Complex.exp (α * (x : ℂ))) x := fun x _ ↦ by
    have hx : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x :=
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).congr_deriv
        (by simp [Complex.ofRealCLM_apply])).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ (Complex.ofRealCLM_apply t).symm)
    simpa [mul_one, mul_div_cancel_right₀ _ hα] using ((hx.const_mul α).cexp).div_const α
  have hexp1 : Complex.exp α = 1 := by
    rw [show α = (n : ℂ) * (2 * Real.pi * I) by dsimp [α]; ring, Complex.exp_int_mul_two_pi_mul_I]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable 0 1)]
  simp [hexp1, div_eq_mul_inv]

/-- Rapid exponential decay of `whittakerBesselMode r n` for $n \neq 0$. -/
theorem hasRapidDecayAtInfty_whittakerBesselMode (r : ℝ) {n : ℤ} (hn : n ≠ 0) :
    HasRapidDecayAtInfty (whittakerBesselMode r n) := by
  rw [hasRapidDecayAtInfty_def]; intro N
  obtain ⟨C, Y, hC, hY, hexp_dec⟩ :=
    (hasRapidDecayAtInfty_def _).mp hasRapidDecayAtInfty_exp_neg_im N
  let c : ℝ := 2 * Real.pi * |(n : ℝ)|; let K : ℝ := Real.sqrt (Real.pi / (2 * c))
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hc1 : 1 ≤ c := by have := Real.two_le_pi; dsimp [c]; nlinarith
  have hc : 0 < c := by linarith
  refine ⟨K * C, Y, by positivity, hY, fun z hz ↦ ?_⟩
  have hexp_norm : ‖Complex.exp (2 * Real.pi * I * (n : ℂ) * (z.re : ℂ))‖ = 1 := by
    rw [show 2 * (Real.pi : ℂ) * I * (n : ℂ) * (z.re : ℂ) =
      ((2 * Real.pi * (n : ℝ) * z.re : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hw_norm : ‖whittakerBesselMode r n z‖ ≤ K * Real.exp (-z.im) := by
    rw [whittakerBesselMode_def, norm_mul, hexp_norm, mul_one, ← Complex.ofReal_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact (Real.abs_sqrt_mul_besselKImag_mul_le r c hc z.im_pos).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [z.im_pos]))
        (Real.sqrt_nonneg _))
  have hbase := hexp_dec z hz
  rw [Complex.norm_exp, show (-(z.im : ℂ)).re = -z.im by simp] at hbase
  calc ‖whittakerBesselMode r n z‖ * z.im ^ N ≤ (K * Real.exp (-z.im)) * z.im ^ N :=
        mul_le_mul_of_nonneg_right hw_norm (pow_nonneg z.im_pos.le N)
    _ = K * (Real.exp (-z.im) * z.im ^ N) := by ring
    _ ≤ K * C := mul_le_mul_of_nonneg_left hbase (Real.sqrt_nonneg _)

/-- **Exact Laplace eigenfunction identity**: $\Delta W_{r, n} = (1/4 + r^2) W_{r, n}$ for
$n \neq 0$. -/
theorem hyperbolicLaplacian_whittakerBesselMode (r : ℝ) {n : ℤ} (hn : n ≠ 0) (z : ℍ) :
    hyperbolicLaplacian (whittakerBesselMode r n) z =
      ((1 / 4 + r ^ 2 : ℝ) : ℂ) * whittakerBesselMode r n z := by
  let c : ℝ := 2 * Real.pi * |(n : ℝ)|
  have hc : 0 < c := mul_pos (by positivity) (abs_pos.mpr (Int.cast_ne_zero.mpr hn))
  let w : ℝ → ℝ := fun u ↦ Real.sqrt u * Real.besselKImag r (c * u)
  let α : ℂ := 2 * Real.pi * I * (n : ℂ); let ex : ℂ := Complex.exp (α * (z.re : ℂ))
  have hx_eq : (fun x : ℝ ↦ (whittakerBesselMode r n ∘ UpperHalfPlane.ofComplex)
      ((x : ℂ) + (z.im : ℂ) * I)) = fun x : ℝ ↦ (w z.im : ℂ) * Complex.exp (α * (x : ℂ)) := by
    ext x; simp [Function.comp_apply, whittakerBesselMode_def, (uhp_ofC z.im_pos).1,
      (uhp_ofC z.im_pos).2, w, c, α, mul_assoc]
  have hofR : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := fun x ↦
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).congr_deriv
      (by simp [Complex.ofRealCLM_apply])).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ (Complex.ofRealCLM_apply t).symm)
  have hdx1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (w z.im : ℂ) * Complex.exp (α * (t : ℂ)))
      ((w z.im : ℂ) * α * Complex.exp (α * (x : ℂ))) x :=
    fun x ↦ ((((hofR x).const_mul α).cexp).const_mul (w z.im : ℂ)).congr_deriv (by ring)
  have hdx2 : HasDerivAt (deriv (fun t : ℝ ↦ (w z.im : ℂ) * Complex.exp (α * (t : ℂ))))
      ((w z.im : ℂ) * α ^ 2 * ex) z.re :=
    (((((hofR z.re).const_mul α).cexp).const_mul ((w z.im : ℂ) * α)).congr_deriv
      (by dsimp [ex]; ring)).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (hdx1 x).deriv)
  have hsq : ContDiffOn ℝ 2 Real.sqrt (Ioi 0) :=
    fun u hu ↦ (Real.contDiffAt_sqrt (ne_of_gt hu)).contDiffWithinAt
  have hw_smooth : ContDiffOn ℝ 2 w (Ioi 0) :=
    hsq.mul (((Real.contDiffOn_besselKImag_Ioi r).of_le (by simp)).comp
      (contDiff_const.mul contDiff_id).contDiffOn fun u hu ↦ mul_pos hc hu)
  have hw_diff2 : DifferentiableAt ℝ (deriv w) z.im :=
    ((hw_smooth.deriv_of_isOpen isOpen_Ioi (by norm_num)).contDiffAt
      (isOpen_Ioi.mem_nhds z.im_pos)).differentiableAt one_ne_zero
  let fy : ℝ → ℂ := fun y ↦ (whittakerBesselMode r n ∘ UpperHalfPlane.ofComplex)
    ((z.re : ℂ) + (y : ℂ) * I)
  have hfy_ev : fy =ᶠ[𝓝 z.im] fun y : ℝ ↦ (w y : ℂ) * ex := by
    filter_upwards [isOpen_Ioi.mem_nhds z.im_pos] with y hy
    simp [fy, Function.comp_apply, whittakerBesselMode_def, (uhp_ofC hy).1, (uhp_ofC hy).2,
      w, c, ex, α, mul_assoc]
  have hdy_ev : deriv fy =ᶠ[𝓝 z.im] fun u : ℝ ↦ ((deriv w u : ℝ) : ℂ) * ex := by
    filter_upwards [hfy_ev.deriv, isOpen_Ioi.mem_nhds z.im_pos] with u hu hu_pos
    exact hu.trans (by
      simpa [Complex.ofRealCLM_apply] using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u
        ((hw_smooth.contDiffAt (isOpen_Ioi.mem_nhds hu_pos)).differentiableAt
          (by norm_num)).hasDerivAt).mul_const ex).deriv)
  have hdy2 : HasDerivAt (deriv fy) (((deriv (deriv w) z.im : ℝ) : ℂ) * ex) z.im :=
    (by simpa [Complex.ofRealCLM_apply] using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z.im
      hw_diff2.hasDerivAt).mul_const ex) :
      HasDerivAt (fun u : ℝ ↦ ((deriv w u : ℝ) : ℂ) * ex) _ z.im).congr_of_eventuallyEq hdy_ev
  have hα_sq : α ^ 2 = -((c ^ 2 : ℝ) : ℂ) := by
    dsimp [α, c]; rw [show ((2 * Real.pi * |(n : ℝ)|) ^ 2 : ℝ) = 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 by
      linear_combination 4 * Real.pi ^ 2 * sq_abs (n : ℝ)]
    push_cast; ring_nf; rw [I_sq]; ring
  have hode := Real.sq_mul_deriv_deriv_sqrt_mul_besselKImag r hc z.im_pos
  change z.im ^ 2 * (deriv (deriv w) z.im - c ^ 2 * w z.im) + (r ^ 2 + 1 / 4) * w z.im = 0 at hode
  rw [hyperbolicLaplacian_def, hx_eq, hdx2.deriv, hdy2.deriv, hα_sq,
    show whittakerBesselMode r n z = (w z.im : ℂ) * ex by
      simp [whittakerBesselMode_def, w, c, ex, α, Complex.ofReal_mul, mul_assoc]]
  calc -((z.im : ℂ) ^ 2) * ((w z.im : ℂ) * -((c ^ 2 : ℝ) : ℂ) * ex +
        ((deriv (deriv w) z.im : ℝ) : ℂ) * ex)
      = ((-(z.im ^ 2 * (deriv (deriv w) z.im - c ^ 2 * w z.im)) : ℝ) : ℂ) * ex := by
          push_cast; ring
    _ = (((1 / 4 + r ^ 2 : ℝ) : ℂ) * ((w z.im : ℂ) * ex)) := by
        rw [show -(z.im ^ 2 * (deriv (deriv w) z.im - c ^ 2 * w z.im)) =
          (1 / 4 + r ^ 2) * w z.im by linarith]
        push_cast; ring

/-- Equivalence between `HasFourierWhittakerExpansion` and modewise expansion when $a_0 = 0$. -/
theorem hasFourierWhittakerExpansion_iff_whittakerBesselMode (f : ℍ → ℂ) (a : ℤ → ℂ) (r : ℝ)
    (ha0 : a 0 = 0) :
    HasFourierWhittakerExpansion f a (fun u ↦ (Real.besselKImag r (2 * Real.pi * u) : ℂ)) ↔
      ∀ z : ℍ, HasSum (fun k : ℤ ↦ a k * whittakerBesselMode r k z) (f z) := by
  rw [hasFourierWhittakerExpansion_def]
  refine forall_congr' fun z ↦ iff_of_eq (congrArg (HasSum · (f z)) (funext fun k ↦ ?_))
  rcases eq_or_ne k 0 with rfl | hk
  · simp [ha0]
  · simp only [whittakerBesselMode_def]
    rw [show (|k| : ℝ) = |(k : ℝ)| by exact_mod_cast Int.cast_abs]; ring_nf

/-- Horizontal reflection involution $(R u)(x + i y) := u(-x + i y)$ on $\mathbb{H}$. -/
def maassReflect (u : ℍ → ℂ) (z : ℍ) : ℂ :=
  u ⟨-(z.re : ℂ) + (z.im : ℂ) * I, by simpa using z.im_pos⟩

theorem maassReflect_def (u : ℍ → ℂ) (z : ℍ) :
    maassReflect u z = u ⟨-(z.re : ℂ) + (z.im : ℂ) * I, by simpa using z.im_pos⟩ := rfl

@[simp, grind =]
theorem maassReflect_maassReflect (u : ℍ → ℂ) : maassReflect (maassReflect u) = u := by
  ext z; simp only [maassReflect_def]; congr 1; ext; simpa using UpperHalfPlane.re_add_im z

private lemma contDiffOn_maassReflect {n : WithTop ℕ∞} {u : ℍ → ℂ}
    (hu : ContDiffOn ℝ n (u ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im}) :
    ContDiffOn ℝ n ((maassReflect u) ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im} := by
  let reflC : ℂ → ℂ := fun w ↦ -(w.re : ℂ) + (w.im : ℂ) * I
  have hrefl : ContDiff ℝ n reflC :=
    (Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).neg.add
      ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul contDiff_const)
  refine (hu.comp hrefl.contDiffOn fun w hw ↦ by simpa [reflC] using hw).congr fun w hw ↦ ?_
  have hw' : 0 < (reflC w).im := by simpa [reflC] using hw
  simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
    UpperHalfPlane.ofComplex_apply_of_im_pos hw', maassReflect_def, reflC]

/-- Preservation of $C^2$ regularity under `maassReflect`. -/
theorem isC2OnUpperHalfPlane_maassReflect {u : ℍ → ℂ} (hu : IsC2OnUpperHalfPlane u) :
    IsC2OnUpperHalfPlane (maassReflect u) :=
  (isC2OnUpperHalfPlane_iff _).mpr (contDiffOn_maassReflect ((isC2OnUpperHalfPlane_iff _).mp hu))

/-- Preservation of $C^\infty$ smoothness under `maassReflect`. -/
theorem isSmoothOnUpperHalfPlane_maassReflect {u : ℍ → ℂ} (hu : IsSmoothOnUpperHalfPlane u) :
    IsSmoothOnUpperHalfPlane (maassReflect u) :=
  (isSmoothOnUpperHalfPlane_iff _).mpr
    (contDiffOn_maassReflect ((isSmoothOnUpperHalfPlane_iff _).mp hu))

/-- Exact commutation $\Delta(R u) = R(\Delta u)$ under standard Lean axioms. -/
theorem hyperbolicLaplacian_maassReflect (u : ℍ → ℂ) (z : ℍ) :
    hyperbolicLaplacian (maassReflect u) z = maassReflect (hyperbolicLaplacian u) z := by
  let z' : ℍ := ⟨-(z.re : ℂ) + (z.im : ℂ) * I, by simpa using z.im_pos⟩
  let gx : ℝ → ℂ := fun x ↦ (u ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (z.im : ℂ) * I)
  have hx_eq : (fun x : ℝ ↦ (maassReflect u ∘ UpperHalfPlane.ofComplex)
      ((x : ℂ) + (z.im : ℂ) * I)) = fun x : ℝ ↦ gx (-x) := by
    ext x
    have h1 : 0 < ((x : ℂ) + (z.im : ℂ) * I).im := by simpa using z.im_pos
    have h2 : 0 < (((-x : ℝ) : ℂ) + (z.im : ℂ) * I).im := by simpa using z.im_pos
    simp only [gx, Function.comp_apply, maassReflect_def,
      UpperHalfPlane.ofComplex_apply_of_im_pos h1]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos h2]
    congr 1; ext; simp
  have hdx : deriv (deriv (fun x : ℝ ↦ gx (-x))) z.re = deriv (deriv gx) (-z.re) := by
    rw [show deriv (fun x : ℝ ↦ gx (-x)) = -(fun x : ℝ ↦ deriv gx (-x)) by
      ext t; exact deriv_comp_neg (f := gx) t, deriv.neg, deriv_comp_neg, neg_neg]
  have hy_ev : (fun y : ℝ ↦ (maassReflect u ∘ UpperHalfPlane.ofComplex)
      ((z.re : ℂ) + (y : ℂ) * I)) =ᶠ[𝓝 z.im]
      fun y : ℝ ↦ (u ∘ UpperHalfPlane.ofComplex) ((z'.re : ℂ) + (y : ℂ) * I) := by
    filter_upwards [isOpen_Ioi.mem_nhds z.im_pos] with y hy
    have h1 : 0 < ((z.re : ℂ) + (y : ℂ) * I).im := by simpa using hy
    have h2 : 0 < ((z'.re : ℂ) + (y : ℂ) * I).im := by simpa using hy
    simp only [Function.comp_apply, maassReflect_def, UpperHalfPlane.ofComplex_apply_of_im_pos h1]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos h2]
    congr 1; ext; simp [z']
  change hyperbolicLaplacian (maassReflect u) z = hyperbolicLaplacian u z'
  rw [hyperbolicLaplacian_def, hyperbolicLaplacian_def, hx_eq, hdx, hy_ev.deriv.deriv_eq,
    show z'.re = -z.re by simp [z'], show z'.im = z.im by simp [z']]

/-- Modewise action $R(W_{r, n}) = W_{r, -n}$ under standard Lean axioms. -/
@[simp]
theorem maassReflect_whittakerBesselMode (r : ℝ) (n : ℤ) (z : ℍ) :
    maassReflect (whittakerBesselMode r n) z = whittakerBesselMode r (-n) z := by
  simp only [maassReflect_def, whittakerBesselMode_def]
  have hre : (⟨-(z.re : ℂ) + (z.im : ℂ) * I, by simpa using z.im_pos⟩ : ℍ).re = -z.re := by simp
  have him : (⟨-(z.re : ℂ) + (z.im : ℂ) * I, by simpa using z.im_pos⟩ : ℍ).im = z.im := by simp
  rw [hre, him, Int.cast_neg, abs_neg]; congr 1; push_cast; ring_nf

/-- Level-$N$ **Nebentypus Maass cusp form** on $\Gamma_0(N)$ with character $\chi$ and eigenvalue
$\lambda$. -/
def IsNebentypusMaassCuspForm (N : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) (lam : ℂ) (u : ℍ → ℂ) : Prop :=
  IsSmoothOnUpperHalfPlane u ∧
    (∀ g : ↥(Gamma0 N), ∀ z : ℍ,
      u ((g : SL(2, ℤ)) • z) = (χ ((Gamma0Map N).toHomUnits g) : ℂ) * u z) ∧
    (∀ z : ℍ, hyperbolicLaplacian u z = lam * u z) ∧
    HasRapidDecayAtInfty u ∧ HasZeroConstantTermAtInfty u

@[simp, grind =]
theorem isNebentypusMaassCuspForm_iff (N : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) (lam : ℂ) (u : ℍ → ℂ) :
    IsNebentypusMaassCuspForm N χ lam u ↔ IsSmoothOnUpperHalfPlane u ∧
      (∀ g : ↥(Gamma0 N), ∀ z : ℍ,
        u ((g : SL(2, ℤ)) • z) = (χ ((Gamma0Map N).toHomUnits g) : ℂ) * u z) ∧
      (∀ z : ℍ, hyperbolicLaplacian u z = lam * u z) ∧
      HasRapidDecayAtInfty u ∧ HasZeroConstantTermAtInfty u := Iff.rfl

/-- Every Nebentypus Maass cusp form restricts to `IsMaassCuspForm` on $\Gamma_1(N)$. -/
theorem IsNebentypusMaassCuspForm.isMaassCuspForm_gamma1 {N : ℕ}
    {χ : (ZMod N)ˣ →* ℂˣ} {lam : ℂ} {u : ℍ → ℂ} (hu : IsNebentypusMaassCuspForm N χ lam u) :
    IsMaassCuspForm ((Gamma1 N).map (mapGL ℝ)) lam u := by
  rcases hu with ⟨hsmooth, htrans, heig, hdec, hzero⟩
  rw [isMaassCuspForm_def, isMaassForm_def]
  refine ⟨⟨hsmooth, (isGroupInvariant_def _ _).mpr fun g ⟨γ, hγ, h⟩ z ↦ ?_, heig,
    hdec.hasPolynomialGrowthAtInfty⟩, hdec, hzero⟩
  subst h; obtain ⟨hγ0, hγ11⟩ := mem_Gamma1_iff.mp hγ
  have hunit : (Gamma0Map N).toHomUnits ⟨γ, hγ0⟩ = 1 := by
    ext; rw [MonoidHom.coe_toHomUnits, Gamma0Map_apply]; exact hγ11
  change u (γ • z) = u z; rw [htrans ⟨γ, hγ0⟩ z, hunit, map_one, Units.val_one, one_mul]

/-- At $\chi = 1$, `IsNebentypusMaassCuspForm N 1 lam u` matches `IsMaassCuspForm` on
$\Gamma_0(N)$. -/
theorem isNebentypusMaassCuspForm_one_iff (N : ℕ) (lam : ℂ) (u : ℍ → ℂ) :
    IsNebentypusMaassCuspForm N 1 lam u ↔ IsMaassCuspForm ((Gamma0 N).map (mapGL ℝ)) lam u := by
  rw [isNebentypusMaassCuspForm_iff, isMaassCuspForm_def, isMaassForm_def, isGroupInvariant_def]
  refine ⟨fun ⟨hs, htr, heig, hd, hz⟩ ↦ ⟨⟨hs, fun g ⟨γ, hγ, h⟩ z ↦ by
      subst h; have h1 := htr ⟨γ, hγ⟩ z; rwa [MonoidHom.one_apply, Units.val_one, one_mul] at h1,
    heig, hd.hasPolynomialGrowthAtInfty⟩, hd, hz⟩,
    fun ⟨⟨hs, hinv, heig, _⟩, hd, hz⟩ ↦ ⟨hs, fun g z ↦ by
      have h1 := hinv (mapGL ℝ (g : SL(2, ℤ))) ⟨g, g.2, rfl⟩ z
      rwa [MonoidHom.one_apply, Units.val_one, one_mul], heig, hd, hz⟩⟩

/-- **Odd-character vanishing** for weight-$0$ Nebentypus Maass cusp forms. -/
theorem IsNebentypusMaassCuspForm.eq_zero_of_chi_neg_one_ne_one {N : ℕ}
    {χ : (ZMod N)ˣ →* ℂˣ} {lam : ℂ} {u : ℍ → ℂ}
    (hu : IsNebentypusMaassCuspForm N χ lam u) (hodd : χ (-1) ≠ 1) : u = 0 := by
  ext z; have hneg : (-1 : SL(2, ℤ)) ∈ Gamma0 N := by rw [mem_Gamma0_iff_dvd]; simp
  have htr := hu.2.1 ⟨-1, hneg⟩ z
  rw [show (Gamma0Map N).toHomUnits ⟨-1, hneg⟩ = -1 by ext; simp [Gamma0Map_apply],
    show (-1 : SL(2, ℤ)) • z = z by ext; simp] at htr
  exact (mul_eq_zero.mp (by linear_combination htr : (1 - (χ (-1) : ℂ)) * u z = 0)).resolve_left
    (sub_ne_zero.mpr fun heq ↦ hodd (Units.ext (by simpa using heq.symm)))

end ModularForm

namespace AutomorphicForm

open PaperLib.AutomorphicForm

/-- Hyperbolic Laplace eigenvalue $\lambda_\phi := 1/4 - t_\phi^2$ attached to a
$\mathrm{GL}_2$ Maass newform. -/
def GL2MaassNewform.laplaceEigenvalue {M : ℕ} (φ : GL2MaassNewform M) : ℂ :=
  (1 / 4 : ℂ) - φ.langlandsParam ^ 2

theorem GL2MaassNewform.laplaceEigenvalue_def {M : ℕ} (φ : GL2MaassNewform M) :
    φ.laplaceEigenvalue = (1 / 4 : ℂ) - φ.langlandsParam ^ 2 := rfl

/-- **Kim–Sarnak positivity** $\lambda_\phi \in [975/4096, \infty)$ under standard Lean axioms. -/
theorem GL2MaassNewform.laplaceEigenvalue_pos_real {M : ℕ} (φ : GL2MaassNewform M) :
    φ.laplaceEigenvalue.im = 0 ∧ (975 / 4096 : ℝ) ≤ φ.laplaceEigenvalue.re := by
  have hspec := φ.langlandsParam_spec; rw [theta2_def] at hspec
  have hsq : φ.langlandsParam ^ 2 = (((φ.langlandsParam.re ^ 2 - φ.langlandsParam.im ^ 2 : ℝ) : ℂ) +
      ((2 * φ.langlandsParam.re * φ.langlandsParam.im : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← Complex.re_add_im φ.langlandsParam]
    push_cast; ring_nf; rw [I_sq]; ring
  rw [GL2MaassNewform.laplaceEigenvalue_def, hsq]
  rcases hspec with hre0 | ⟨him0, hbd⟩
  · refine ⟨by simp [hre0, -Complex.ofReal_pow], ?_⟩
    simp only [sub_re, div_ofNat_re, one_re, add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, hre0]
    nlinarith [sq_nonneg φ.langlandsParam.im]
  · have hsq_le : φ.langlandsParam.re ^ 2 ≤ (7 / 64 : ℝ) ^ 2 := by
      have h1 := abs_le.mp hbd; nlinarith
    refine ⟨by simp [him0, -Complex.ofReal_pow], ?_⟩
    simp only [sub_re, div_ofNat_re, one_re, add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, him0]
    linarith

/-- Tempered eigenvalue specialization $t_\phi = i r \implies \lambda_\phi = 1/4 + r^2$. -/
theorem GL2MaassNewform.laplaceEigenvalue_of_tempered {M : ℕ} (φ : GL2MaassNewform M) (r : ℝ)
    (ht : φ.langlandsParam = (r : ℂ) * I) : φ.laplaceEigenvalue = ((1 / 4 + r ^ 2 : ℝ) : ℂ) := by
  rw [GL2MaassNewform.laplaceEigenvalue_def, ht]; push_cast; ring_nf; rw [I_sq]; ring

/-- Bridge from `IsSL3MaassCuspForm` to spectral plane, Jacquet–Shalika, cuspidality, and Hecke. -/
theorem IsSL3MaassCuspForm.parabolic_and_hecke_spec (π : HeckeWhittakerForm)
    [hπ : IsSL3MaassCuspForm π] :
    InSpectralPlane π.langlandsParam ∧ SatisfiesJacquetShalika π ∧
      (∀ g : SL(3, ℝ), parabolicConstantTerm21 π.waveFn g = 0 ∧
        parabolicConstantTerm12 π.waveFn g = 0) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ g : SL(3, ℝ), sl3HeckeOp n π.waveFn g = π.coeff 1 n * π.waveFn g :=
  ⟨(inSpectralPlane_iff _).mpr π.add_langlandsParam, hπ.satisfiesJacquetShalika,
    fun g ↦ ⟨hπ.cuspidal_parabolic21 g, hπ.cuspidal_parabolic12 g⟩,
    fun n hn g ↦ hπ.hecke_eigen (n := n) hn g⟩

end AutomorphicForm

end
