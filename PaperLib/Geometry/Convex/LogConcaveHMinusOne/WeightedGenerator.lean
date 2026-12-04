module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.FDeriv.Integral
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Weighted Drift-Diffusion Generator, Shifted Bochner Inequality, and $L^2$-Density

This module provides the smooth weighted-operator foundations for the unconditional proof of the
Klartag (2009) and Barthe–Klartag (2020) log-concave $H^{-1}$ variance inequality:

1. Weighted integration by parts for $L_V u = \Delta u - \langle \nabla V, \nabla u \rangle$
   with respect to $\mathrm{e}^{-V(x)}\,dx$.
2. The shifted Bochner inequality for smooth convex potentials $V \in C^\infty(E)$ and
   $u \in C_c^\infty(E)$.
3. Elementary $L^2(\mathrm{e}^{-V}\,dx)$-density of $\{(-L_V + \alpha) u : u \in C_c^\infty(E)\}$
   for every $V \in C^\infty(E)$ and $\alpha > 0$, proved via ground-state conjugation
   $w = h\,\mathrm{e}^{-V/2}$, mollification, and cutoff energy estimates.

## Main declarations

- `PaperLib.MeasureTheory.weightedGen`: drift-diffusion generator $L_V u$.
- `PaperLib.MeasureTheory.integral_mul_neg_weightedGen`: weighted integration by parts.
- `PaperLib.MeasureTheory.bochner_shifted_weightedGen_ge`: shifted Bochner inequality on
  $C_c^\infty(E)$.
- `PaperLib.MeasureTheory.exists_shifted_weightedGen_l2_close`: $L^2(\mathrm{e}^{-V}\,dx)$-density
  of $(-L_V + \alpha)(C_c^\infty(E))$.

Corresponds 1-to-1
(`\label{sec:gc-weighted-gen}`):
- `\label{def:gc-weighted-gen}`: `PaperLib.MeasureTheory.weightedGen`.
- `\label{lem:gc-weighted-ibp}`: `PaperLib.MeasureTheory.integral_mul_neg_weightedGen`.
- `\label{lem:gc-shifted-bochner}`: `PaperLib.MeasureTheory.bochner_shifted_weightedGen_ge`.
- `\label{prop:gc-weighted-gen-dense}`:
  `PaperLib.MeasureTheory.exists_shifted_weightedGen_l2_close`.

## References

- F. Barthe and B. Klartag (2020), "Spectral gaps, symmetries and log-concave perturbations",
  *Bull. Hellenic Math. Soc.* **64**, 1–31.
- B. Klartag (2009), "A Berry–Esseen type inequality for convex bodies with an unconditional
  basis", *Probab. Theory Related Fields* **145**, no. 1–2, 1–33
  (DOI: `10.1007/s00440-008-0158-6`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff Convolution ENNReal NNReal RealInnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### 1. Weighted Generator, Integration by Parts, and Shifted Bochner Inequality -/

section SmoothHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The drift-diffusion generator $L_V u = \Delta u - \langle \nabla V, \nabla u \rangle$
associated to a potential $V : E \to \mathbb{R}$. -/
@[expose] def weightedGen (V u : E → ℝ) (x : E) : ℝ :=
  Δ u x - ⟪gradient V x, gradient u x⟫

private lemma contDiff_gradient_one {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (gradient f) :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hf.fderiv_right (by norm_num))

private lemma contDiff_gradient_top {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (gradient f) :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hf.fderiv_right (by simp))

private lemma contDiff_weightedGen {V u : E → ℝ} (hV : ContDiff ℝ ∞ V) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (weightedGen V u) := by
  have h1 : ContDiff ℝ ∞ (Δ u) := hu.laplacian (by simp)
  exact h1.sub ((contDiff_gradient_top hV).inner ℝ (contDiff_gradient_top hu))

private lemma hasCompactSupport_gradient {u : E → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (gradient u) :=
  HasCompactSupport.comp_left (g := (InnerProductSpace.toDual ℝ E).symm) (hu.fderiv ℝ) (map_zero _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma hasCompactSupport_sq {u : E → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (fun x ↦ u x ^ 2) :=
  HasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) hu (by norm_num)

private lemma hasCompactSupport_weightedGen {V u : E → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (weightedGen V u) := by
  refine hu.laplacian.sub ?_
  refine HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_gradient hu).isCompact
    fun x hx ↦ subset_tsupport _ (Function.mem_support.mpr fun h0 ↦ ?_)
  exact Function.mem_support.mp hx (by simp [h0])

/-- Second directional derivative of a $C^2$ convex function is nonnegative. -/
private lemma inner_fderiv_gradient_nonneg_of_convexOn {V : E → ℝ}
    (hV : ContDiff ℝ 2 V) (hV_conv : ConvexOn ℝ Set.univ V) (x v : E) :
    0 ≤ ⟪fderiv ℝ (gradient V) x v, v⟫ := by
  let g : ℝ → ℝ := fun t ↦ V (x + t • v)
  let g' : ℝ → ℝ := fun t ↦ ⟪gradient V (x + t • v), v⟫
  have hVd := hV.differentiable (by norm_num)
  have hgV_d := (contDiff_gradient_one hV).differentiable one_ne_zero
  have hray : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • v) v t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hc := (hVd (x + t • v)).hasFDerivAt.comp_hasDerivAt t (hray t)
    simpa [g, g', Function.comp_def, inner_gradient_left] using hc
  have hg'_deriv : HasDerivAt g' ⟪fderiv ℝ (gradient V) x v, v⟫ 0 := by
    have h1 := (hgV_d (x + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 (hray 0)
    simpa [g'] using h1.inner ℝ (hasDerivAt_const (0 : ℝ) v)
  have hg_conv : ConvexOn ℝ Set.univ g := ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ by
    have haff : x + (a * s + b * t) • v = a • (x + s • v) + b • (x + t • v) := by
      have h1 : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
      calc x + (a * s + b * t) • v = (a • x + b • x) + (a * s) • v + (b * t) • v := by
            rw [h1, add_smul, add_assoc]
        _ = a • (x + s • v) + b • (x + t • v) := by
            rw [smul_add, smul_add, mul_smul, mul_smul]; abel
    simpa [g, haff, smul_eq_mul] using hV_conv.2 trivial trivial ha hb hab (x := x + s • v)
      (y := x + t • v)⟩
  have hg'_mono : Monotone g' := by
    have hm := hg_conv.monotoneOn_deriv (fun t _ ↦ (hg_deriv t).differentiableAt)
    intro s t hst
    have := hm (Set.mem_univ s) (Set.mem_univ t) hst
    rwa [(hg_deriv s).deriv, (hg_deriv t).deriv] at this
  have hnn := hg'_mono.deriv_nonneg (x := 0)
  rwa [hg'_deriv.deriv] at hnn

/-- Pointwise commutator
$\partial_v(L_V u) = L_V(\partial_v u) - \langle \nabla^2 V(v), \nabla u\rangle$
for $V, u \in C^\infty(E)$. -/
private lemma inner_gradient_weightedGen {V u : E → ℝ} (hV : ContDiff ℝ ∞ V)
    (hu : ContDiff ℝ ∞ u) (x v : E) :
    ⟪gradient (weightedGen V u) x, v⟫ =
      weightedGen V (fun y ↦ ⟪gradient u y, v⟫) x -
        ⟪fderiv ℝ (gradient V) x v, gradient u x⟫ := by
  have hgu : ContDiff ℝ ∞ (gradient u) := contDiff_gradient_top hu
  have hgV : ContDiff ℝ ∞ (gradient V) := contDiff_gradient_top hV
  have hlap_cd : ContDiff ℝ ∞ (Δ u) := hu.laplacian (by simp)
  have h1 : DifferentiableAt ℝ (Δ u) x := hlap_cd.differentiable (by simp) x
  have h2 : DifferentiableAt ℝ (fun y ↦ ⟪gradient V y, gradient u y⟫) x :=
    (hgV.inner ℝ hgu).differentiable (by simp) x
  rw [inner_gradient_left]
  change (fderiv ℝ (fun y ↦ Δ u y - ⟪gradient V y, gradient u y⟫) x) v = _
  rw [fderiv_fun_sub h1 h2, sub_apply,
    fderiv_inner_apply ℝ (hgV.differentiable (by simp) x) (hgu.differentiable (by simp) x)]
  have hcomm_lap : fderiv ℝ (Δ u) x v = Δ (fun y ↦ ⟪gradient u y, v⟫) x := by
    have hlf : Δ (fderiv ℝ u) x = fderiv ℝ (Δ u) x :=
      (hu.contDiffAt.of_le (by simp)).laplacian_fderiv
    have hclm : Δ (fun y ↦ fderiv ℝ u y v) x = (Δ (fderiv ℝ u) x) v := by
      have heval : (fun y ↦ fderiv ℝ u y v) =
          (ContinuousLinearMap.apply ℝ ℝ v) ∘ (fderiv ℝ u) := rfl
      rw [heval]
      have hfd : ContDiffAt ℝ 2 (fderiv ℝ u) x :=
        (hu.fderiv_right (m := 2) (by simp)).contDiffAt
      exact hfd.laplacian_CLM_comp_left (l := ContinuousLinearMap.apply ℝ ℝ v)
    have hfun : (fun y ↦ ⟪gradient u y, v⟫) = fun y ↦ fderiv ℝ u y v :=
      funext fun y ↦ inner_gradient_left
    rw [hfun, hclm, hlf]
  have hcomm_grad : ⟪gradient V x, fderiv ℝ (gradient u) x v⟫ =
      ⟪gradient V x, gradient (fun y ↦ ⟪gradient u y, v⟫) x⟫ := by
    have hsymm : ∀ w, ⟪fderiv ℝ (gradient u) x v, w⟫ =
        ⟪gradient (fun y ↦ ⟪gradient u y, v⟫) x, w⟫ := fun w ↦ by
      rw [inner_gradient_left]
      have hdu_fd : fderiv ℝ (fun y ↦ ⟪gradient u y, v⟫) x w =
          ⟪fderiv ℝ (gradient u) x w, v⟫ := by
        rw [fderiv_inner_apply ℝ (hgu.differentiable (by simp) x) (differentiableAt_const v)]
        simp
      rw [hdu_fd]
      have hfd_grad : ∀ a b, ⟪fderiv ℝ (gradient u) x a, b⟫ = fderiv ℝ (fderiv ℝ u) x a b := by
        intro a b
        have hdu2 : DifferentiableAt ℝ (fderiv ℝ u) x :=
          (hu.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
        have hgr : HasFDerivAt (gradient u)
            (((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap).comp
              (fderiv ℝ (fderiv ℝ u) x)) x :=
          ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.hasFDerivAt).comp x
            hdu2.hasFDerivAt
        rw [hgr.fderiv, ContinuousLinearMap.comp_apply]
        change ⟪(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ u) x a), b⟫ = _
        rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
      rw [hfd_grad v w, hfd_grad w v]
      exact (hu.contDiffAt.isSymmSndFDerivAt (by simp)) v w
    rw [real_inner_comm (fderiv ℝ (gradient u) x v) (gradient V x), hsymm (gradient V x),
      real_inner_comm]
  rw [hcomm_lap, hcomm_grad, weightedGen]
  ring

/-- Ground-state conjugation identity:
$L_V(\psi\,\mathrm{e}^{V/2}) = (\Delta \psi - Q \psi)\,\mathrm{e}^{V/2}$ with
$Q = \frac{1}{4}\|\nabla V\|^2 - \frac{1}{2}\Delta V$. -/
private lemma weightedGen_mul_exp_half {V ψ : E → ℝ} (hV : ContDiff ℝ 2 V)
    (hψ : ContDiff ℝ 2 ψ) (x : E) :
    weightedGen V (fun y ↦ ψ y * Real.exp (V y / 2)) x =
      (Δ ψ x - ((1 / 4 : ℝ) * ‖gradient V x‖ ^ 2 - (1 / 2 : ℝ) * Δ V x) * ψ x) *
        Real.exp (V x / 2) := by
  let e : E → ℝ := fun y ↦ Real.exp (V y / 2)
  have hF : ContDiff ℝ 2 (fun t : ℝ ↦ Real.exp (t / 2)) :=
    Real.contDiff_exp.comp (contDiff_id.div_const 2)
  have he_c2 : ContDiff ℝ 2 e := hF.comp hV
  have hderiv1 : ∀ t : ℝ, deriv (fun s : ℝ ↦ Real.exp (s / 2)) t = (1 / 2 : ℝ) * Real.exp (t / 2) :=
    fun t ↦ by
      have hd := (Real.hasDerivAt_exp (t / 2)).comp t ((hasDerivAt_id' t).div_const 2)
      have hfun : (fun s : ℝ ↦ Real.exp (s / 2)) = Real.exp ∘ fun s : ℝ ↦ s / 2 := rfl
      rw [hfun, hd.deriv]; ring
  have hderiv2 : deriv (deriv (fun s : ℝ ↦ Real.exp (s / 2))) (V x) =
      (1 / 4 : ℝ) * Real.exp (V x / 2) := by
    have hfun : deriv (fun s : ℝ ↦ Real.exp (s / 2)) =
        fun s ↦ (1 / 2 : ℝ) * Real.exp (s / 2) := funext hderiv1
    rw [hfun]
    have hd := ((Real.hasDerivAt_exp (V x / 2)).comp (V x)
      ((hasDerivAt_id' (V x)).div_const 2)).const_mul (1 / 2 : ℝ)
    have hfun2 : (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.exp (s / 2)) =
        fun s ↦ (1 / 2 : ℝ) * (Real.exp ∘ fun r : ℝ ↦ r / 2) s := rfl
    rw [hfun2, hd.deriv]; ring
  have hlap_e : Δ e x = ((1 / 4 : ℝ) * ‖gradient V x‖ ^ 2 + (1 / 2 : ℝ) * Δ V x) * e x := by
    have h := hF.contDiffAt.laplacian_comp hV.contDiffAt (x := x)
    change Δ e x = _ at h
    rw [h, hderiv2, hderiv1 (V x)]
    dsimp only [e]; ring
  have hgrad_e : gradient e x = ((1 / 2 : ℝ) * e x) • gradient V x := by
    apply ext_inner_right ℝ; intro w
    have h1 : HasFDerivAt e (Real.exp (V x / 2) • ((1 / 2 : ℝ) • fderiv ℝ V x)) x := by
      have hv : HasFDerivAt (fun y ↦ V y / 2) ((1 / 2 : ℝ) • fderiv ℝ V x) x := by
        have hmul := (hV.differentiable (by norm_num) x).hasFDerivAt.const_mul (1 / 2 : ℝ)
        have hfun : (fun y ↦ V y / 2) = fun y ↦ (1 / 2 : ℝ) * V y := funext fun y ↦ by ring
        rw [hfun]; exact hmul
      exact (Real.hasDerivAt_exp (V x / 2)).comp_hasFDerivAt x hv
    rw [inner_gradient_left, h1.fderiv, inner_smul_left, inner_gradient_left]
    simp only [smul_apply, smul_eq_mul, RCLike.conj_to_real, e]; ring
  have hgrad_prod : gradient (fun y ↦ ψ y * e y) x =
      ψ x • gradient e x + e x • gradient ψ x := by
    apply ext_inner_right ℝ; intro w
    have h1 := (hψ.differentiable (by norm_num) x).hasFDerivAt.mul
      (he_c2.differentiable (by norm_num) x).hasFDerivAt
    rw [inner_gradient_left]
    change (fderiv ℝ (ψ * e) x) w = _
    rw [h1.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, inner_add_left, inner_smul_left,
      inner_gradient_left, RCLike.conj_to_real]
  rw [weightedGen, hψ.contDiffAt.laplacian_fun_mul he_c2.contDiffAt, hlap_e, hgrad_prod, hgrad_e]
  simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (gradient V x) (gradient ψ x), e]
  ring

end SmoothHelpers

section SmoothBochner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integral_inner_gradient_eq_zero {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (v : E) :
    ∫ x, ⟪gradient g x, v⟫ = 0 := by
  have h0 := TauCeti.integral_apply_eq_zero_of_hasFDerivAt_off_countable
    (μ := (volume : Measure E)) (f := g) (D := fderiv ℝ g) (s := ∅)
    Set.countable_empty hg.continuous hgc
    (fun x _ ↦ (hg.differentiable one_ne_zero x).hasFDerivAt) v
  simpa [inner_gradient_left] using h0

/-- Unified weighted integration by parts for $L_V$ when either $u$ or $f$ has compact support. -/
private lemma integral_mul_neg_weightedGen_aux {V u f : E → ℝ}
    (hV : ContDiff ℝ 2 V) (hu : ContDiff ℝ 2 u) (hf : ContDiff ℝ 1 f)
    (hsupp : HasCompactSupport u ∨ HasCompactSupport f) :
    ∫ x, f x * (-weightedGen V u x) * Real.exp (-V x) =
      ∫ x, ⟪gradient f x, gradient u x⟫ * Real.exp (-V x) := by
  set b := stdOrthonormalBasis ℝ E
  have hVd : Differentiable ℝ V := hV.differentiable (by norm_num)
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hgu_c1 : ContDiff ℝ 1 (gradient u) := contDiff_gradient_one hu
  have hexp_c1 : ContDiff ℝ 1 (fun x ↦ Real.exp (-V x)) :=
    Real.contDiff_exp.comp (hV.of_le (by norm_num)).neg
  have hdu_c1 : ∀ i, ContDiff ℝ 1 (fun x ↦ ⟪gradient u x, b i⟫) := fun i ↦
    hgu_c1.inner ℝ contDiff_const
  have hterm : ∀ i,
      ∫ x, (⟪gradient f x, b i⟫ * ⟪gradient u x, b i⟫ +
        f x * fderiv ℝ (fun y ↦ ⟪gradient u y, b i⟫) x (b i) -
        f x * ⟪gradient u x, b i⟫ * ⟪gradient V x, b i⟫) * Real.exp (-V x) = 0 := by
    intro i
    let g : E → ℝ := fun x ↦ f x * ⟪gradient u x, b i⟫ * Real.exp (-V x)
    have hg_c1 : ContDiff ℝ 1 g := (hf.mul (hdu_c1 i)).mul hexp_c1
    have hg_supp : HasCompactSupport g := by
      rcases hsupp with huc | hfc
      · have hdu_s : HasCompactSupport (fun x ↦ ⟪gradient u x, b i⟫) :=
          HasCompactSupport.comp_left (g := fun w : E ↦ ⟪w, b i⟫) (hasCompactSupport_gradient huc)
            (inner_zero_left _)
        exact (hdu_s.mul_left).mul_right
      · exact (hfc.mul_right).mul_right
    have hzero := integral_inner_gradient_eq_zero hg_c1 hg_supp (b i)
    rw [← hzero]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hdu_d : DifferentiableAt ℝ (fun y ↦ ⟪gradient u y, b i⟫) x :=
      (hdu_c1 i).differentiable one_ne_zero x
    have hfdu : HasFDerivAt (fun y ↦ f y * ⟪gradient u y, b i⟫)
        (f x • fderiv ℝ (fun y ↦ ⟪gradient u y, b i⟫) x +
          ⟪gradient u x, b i⟫ • fderiv ℝ f x) x :=
      (hfd x).hasFDerivAt.mul hdu_d.hasFDerivAt
    have hexp_at : HasFDerivAt (fun y ↦ Real.exp (-V y))
        (Real.exp (-V x) • (-fderiv ℝ V x)) x := by
      have hneg : HasFDerivAt (fun y ↦ -V y) (-fderiv ℝ V x) x := (hVd x).hasFDerivAt.neg
      change HasFDerivAt (Real.exp ∘ fun y ↦ -V y) _ x
      exact (Real.hasDerivAt_exp (-V x)).comp_hasFDerivAt x hneg
    have hprod := hfdu.mul hexp_at
    change _ = ⟪gradient g x, b i⟫
    rw [inner_gradient_left]
    change _ = (fderiv ℝ ((fun y ↦ f y * ⟪gradient u y, b i⟫) * fun y ↦ Real.exp (-V y)) x) (b i)
    rw [hprod.fderiv]
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, ← inner_gradient_left]
    ring
  have hsum_zero : ∑ i, ∫ x, (⟪gradient f x, b i⟫ * ⟪gradient u x, b i⟫ +
      f x * fderiv ℝ (fun y ↦ ⟪gradient u y, b i⟫) x (b i) -
      f x * ⟪gradient u x, b i⟫ * ⟪gradient V x, b i⟫) * Real.exp (-V x) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hterm i
  have hint_i : ∀ i, Integrable (fun x ↦ (⟪gradient f x, b i⟫ * ⟪gradient u x, b i⟫ +
      f x * fderiv ℝ (fun y ↦ ⟪gradient u y, b i⟫) x (b i) -
      f x * ⟪gradient u x, b i⟫ * ⟪gradient V x, b i⟫) * Real.exp (-V x)) volume := by
    intro i
    have hcont : Continuous (fun x ↦ (⟪gradient f x, b i⟫ * ⟪gradient u x, b i⟫ +
        f x * fderiv ℝ (fun y ↦ ⟪gradient u y, b i⟫) x (b i) -
        f x * ⟪gradient u x, b i⟫ * ⟪gradient V x, b i⟫) * Real.exp (-V x)) := by
      have h1 : Continuous (gradient f) := (InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (hf.continuous_fderiv one_ne_zero)
      have h2 : Continuous (gradient u) := hgu_c1.continuous
      have h3 : Continuous (gradient V) := (contDiff_gradient_one hV).continuous
      have h4 : Continuous (fun x ↦ fderiv ℝ (fun y ↦ ⟪gradient u y, b i⟫) x (b i)) :=
        ((hdu_c1 i).continuous_fderiv one_ne_zero).clm_apply continuous_const
      fun_prop
    have hsupp_i : HasCompactSupport (fun x ↦ (⟪gradient f x, b i⟫ * ⟪gradient u x, b i⟫ +
        f x * fderiv ℝ (fun y ↦ ⟪gradient u y, b i⟫) x (b i) -
        f x * ⟪gradient u x, b i⟫ * ⟪gradient V x, b i⟫) * Real.exp (-V x)) := by
      rcases hsupp with huc | hfc
      · have hdu_s : HasCompactSupport (fun x ↦ ⟪gradient u x, b i⟫) :=
          HasCompactSupport.comp_left (g := fun w : E ↦ ⟪w, b i⟫) (hasCompactSupport_gradient huc)
            (inner_zero_left _)
        have hs1 : HasCompactSupport (fun x ↦ ⟪gradient f x, b i⟫ * ⟪gradient u x, b i⟫) :=
          hdu_s.mul_left
        have hs2 : HasCompactSupport
            (fun x ↦ f x * fderiv ℝ (fun y ↦ ⟪gradient u y, b i⟫) x (b i)) :=
          (HasCompactSupport.comp_left (g := fun A : E →L[ℝ] ℝ ↦ A (b i))
            (hdu_s.fderiv ℝ) (zero_apply (b i))).mul_left
        have hs3 : HasCompactSupport
            (fun x ↦ f x * ⟪gradient u x, b i⟫ * ⟪gradient V x, b i⟫) :=
          (hdu_s.mul_left).mul_right
        exact ((hs1.add hs2).sub hs3).mul_right
      · have hs1 : HasCompactSupport (fun x ↦ ⟪gradient f x, b i⟫ * ⟪gradient u x, b i⟫) :=
          (HasCompactSupport.comp_left (g := fun w : E ↦ ⟪w, b i⟫) (hasCompactSupport_gradient hfc)
            (inner_zero_left _)).mul_right
        have hs2 : HasCompactSupport
            (fun x ↦ f x * fderiv ℝ (fun y ↦ ⟪gradient u y, b i⟫) x (b i)) := hfc.mul_right
        have hs3 : HasCompactSupport
            (fun x ↦ f x * ⟪gradient u x, b i⟫ * ⟪gradient V x, b i⟫) := (hfc.mul_right).mul_right
        exact ((hs1.add hs2).sub hs3).mul_right
    exact hcont.integrable_of_hasCompactSupport hsupp_i
  rw [← integral_finsetSum _ fun i _ ↦ hint_i i] at hsum_zero
  have hpoint : ∀ x,
      (∑ i, (⟪gradient f x, b i⟫ * ⟪gradient u x, b i⟫ +
        f x * fderiv ℝ (fun y ↦ ⟪gradient u y, b i⟫) x (b i) -
        f x * ⟪gradient u x, b i⟫ * ⟪gradient V x, b i⟫) * Real.exp (-V x)) =
      ⟪gradient f x, gradient u x⟫ * Real.exp (-V x) -
        f x * (-weightedGen V u x) * Real.exp (-V x) := by
    intro x
    have hlap : Δ u x = ∑ i, fderiv ℝ (fun y ↦ ⟪gradient u y, b i⟫) x (b i) := by
      have hdf : DifferentiableAt ℝ (fderiv ℝ u) x :=
        (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdf]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2; funext y; exact inner_gradient_left.symm
    have hinner1 : ⟪gradient f x, gradient u x⟫ =
        ∑ i, ⟪gradient f x, b i⟫ * ⟪gradient u x, b i⟫ := by
      rw [← b.sum_inner_mul_inner (gradient f x) (gradient u x)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_comm (b i) (gradient u x)]
    have hinner2 : ⟪gradient V x, gradient u x⟫ =
        ∑ i, ⟪gradient u x, b i⟫ * ⟪gradient V x, b i⟫ := by
      rw [← b.sum_inner_mul_inner (gradient V x) (gradient u x)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_comm (b i) (gradient u x), mul_comm]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← hlap, ← hinner1, weightedGen]
    have h3 : ∑ i, f x * ⟪gradient u x, b i⟫ * ⟪gradient V x, b i⟫ =
        f x * ⟪gradient V x, gradient u x⟫ := by
      rw [hinner2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h3]; ring
  simp_rw [hpoint] at hsum_zero
  have hint_rhs : Integrable (fun x ↦ ⟪gradient f x, gradient u x⟫ * Real.exp (-V x)) volume := by
    have hcont : Continuous (fun x ↦ ⟪gradient f x, gradient u x⟫ * Real.exp (-V x)) := by
      have h1 : Continuous (gradient f) := (InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (hf.continuous_fderiv one_ne_zero)
      have h2 : Continuous (gradient u) := hgu_c1.continuous
      fun_prop
    have hsupp_r : HasCompactSupport (fun x ↦ ⟪gradient f x, gradient u x⟫ * Real.exp (-V x)) := by
      refine HasCompactSupport.mul_right ?_
      rcases hsupp with huc | hfc
      · refine HasCompactSupport.of_support_subset_isCompact
          (hasCompactSupport_gradient huc).isCompact fun x hx ↦
            subset_tsupport _ (Function.mem_support.mpr fun h0 ↦
              Function.mem_support.mp hx (by simp [h0]))
      · refine HasCompactSupport.of_support_subset_isCompact
          (hasCompactSupport_gradient hfc).isCompact fun x hx ↦
            subset_tsupport _ (Function.mem_support.mpr fun h0 ↦
              Function.mem_support.mp hx (by simp [h0]))
    exact hcont.integrable_of_hasCompactSupport hsupp_r
  have hint_lhs :
      Integrable (fun x ↦ f x * (-weightedGen V u x) * Real.exp (-V x)) volume := by
    have hcont : Continuous (fun x ↦ f x * (-weightedGen V u x) * Real.exp (-V x)) := by
      have hlap_c : Continuous (Δ u) := hu.continuous_laplacian
      have hgu_c : Continuous (gradient u) := hgu_c1.continuous
      have hgV_c : Continuous (gradient V) := (contDiff_gradient_one hV).continuous
      have hL_c : Continuous (weightedGen V u) := hlap_c.sub (hgV_c.inner hgu_c)
      fun_prop
    have hsupp_l : HasCompactSupport (fun x ↦ f x * (-weightedGen V u x) * Real.exp (-V x)) := by
      rcases hsupp with huc | hfc
      · exact ((hasCompactSupport_weightedGen huc).neg.mul_left).mul_right
      · exact (hfc.mul_right).mul_right
    exact hcont.integrable_of_hasCompactSupport hsupp_l
  rw [integral_sub hint_rhs hint_lhs] at hsum_zero
  linarith

/-- **Weighted integration by parts for $L_V$**: for $V \in C^2(E)$, $u \in C_c^2(E)$, and
$f \in C^1(E)$,
$$\int f (-L_V u)\,\mathrm{e}^{-V} = \int \langle \nabla f, \nabla u \rangle\,\mathrm{e}^{-V}.$$ -/
theorem integral_mul_neg_weightedGen {V u f : E → ℝ}
    (hV : ContDiff ℝ 2 V) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    (hf : ContDiff ℝ 1 f) :
    ∫ x, f x * (-weightedGen V u x) * Real.exp (-V x) =
      ∫ x, ⟪gradient f x, gradient u x⟫ * Real.exp (-V x) :=
  integral_mul_neg_weightedGen_aux hV hu hf (Or.inl huc)

/-- **Shifted Bochner inequality on $C_c^\infty(E)$**: for smooth convex $V \in C^\infty(E)$,
$\alpha \in \mathbb{R}$, orthonormal basis $b$, and $u \in C_c^\infty(E)$,
$$\sum_i \int \|\nabla(\partial_i u)\|^2\,\mathrm{e}^{-V}
  + 2\alpha \int \|\nabla u\|^2\,\mathrm{e}^{-V}
  + \alpha^2 \int u^2\,\mathrm{e}^{-V}
  \le \int (-L_V u + \alpha u)^2\,\mathrm{e}^{-V}.$$ -/
theorem bochner_shifted_weightedGen_ge {V : E → ℝ} (hV : ContDiff ℝ ∞ V)
    (hV_conv : ConvexOn ℝ Set.univ V) (α : ℝ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
    (∑ i, ∫ x, ‖gradient (fun y ↦ ⟪gradient u y, b i⟫) x‖ ^ 2 * Real.exp (-V x)) +
      2 * α * (∫ x, ‖gradient u x‖ ^ 2 * Real.exp (-V x)) +
      α ^ 2 * (∫ x, u x ^ 2 * Real.exp (-V x)) ≤
    ∫ x, (-weightedGen V u x + α * u x) ^ 2 * Real.exp (-V x) := by
  have hV2 : ContDiff ℝ 2 V := hV.of_le (by simp)
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by simp)
  have hLu_smooth : ContDiff ℝ ∞ (weightedGen V u) := contDiff_weightedGen hV hu
  have hLu_supp : HasCompactSupport (weightedGen V u) := hasCompactSupport_weightedGen huc
  have hgu_smooth : ContDiff ℝ ∞ (gradient u) := contDiff_gradient_top hu
  have hgu_supp : HasCompactSupport (gradient u) := hasCompactSupport_gradient huc
  have hInt1 : Integrable (fun x ↦ weightedGen V u x ^ 2 * Real.exp (-V x)) volume :=
    ((hLu_smooth.continuous.pow 2).mul (Real.continuous_exp.comp hV.continuous.neg))
      |>.integrable_of_hasCompactSupport ((hasCompactSupport_sq hLu_supp).mul_right)
  have hInt2 : Integrable (fun x ↦ u x * (-weightedGen V u x) * Real.exp (-V x)) volume :=
    ((hu.continuous.mul hLu_smooth.continuous.neg).mul (Real.continuous_exp.comp hV.continuous.neg))
      |>.integrable_of_hasCompactSupport ((huc.mul_right).mul_right)
  have hInt3 : Integrable (fun x ↦ u x ^ 2 * Real.exp (-V x)) volume :=
    ((hu.continuous.pow 2).mul (Real.continuous_exp.comp hV.continuous.neg))
      |>.integrable_of_hasCompactSupport ((hasCompactSupport_sq huc).mul_right)
  have hInt2c : Integrable (fun x ↦ (2 * α) * (u x * (-weightedGen V u x) * Real.exp (-V x)))
      volume := hInt2.const_mul (2 * α)
  have hInt3c : Integrable (fun x ↦ (α ^ 2) * (u x ^ 2 * Real.exp (-V x))) volume :=
    hInt3.const_mul (α ^ 2)
  have hInt12 : Integrable (fun x ↦ weightedGen V u x ^ 2 * Real.exp (-V x) +
      (2 * α) * (u x * (-weightedGen V u x) * Real.exp (-V x))) volume := hInt1.add hInt2c
  have hexpand : ∫ x, (-weightedGen V u x + α * u x) ^ 2 * Real.exp (-V x) =
      (∫ x, weightedGen V u x ^ 2 * Real.exp (-V x)) +
      2 * α * (∫ x, u x * (-weightedGen V u x) * Real.exp (-V x)) +
      α ^ 2 * (∫ x, u x ^ 2 * Real.exp (-V x)) := by
    have hpt : (fun x ↦ (-weightedGen V u x + α * u x) ^ 2 * Real.exp (-V x)) =
        fun x ↦ (weightedGen V u x ^ 2 * Real.exp (-V x) +
          (2 * α) * (u x * (-weightedGen V u x) * Real.exp (-V x))) +
          (α ^ 2) * (u x ^ 2 * Real.exp (-V x)) := funext fun x ↦ by ring
    rw [hpt, integral_add hInt12 hInt3c, integral_add hInt1 hInt2c, integral_const_mul,
      integral_const_mul]
  have hibp_u : ∫ x, u x * (-weightedGen V u x) * Real.exp (-V x) =
      ∫ x, ‖gradient u x‖ ^ 2 * Real.exp (-V x) := by
    simpa [real_inner_self_eq_norm_sq] using
      integral_mul_neg_weightedGen hV2 hu2 huc (hu.of_le (by simp))
  have hboch : ∑ i, ∫ x, ‖gradient (fun y ↦ ⟪gradient u y, b i⟫) x‖ ^ 2 * Real.exp (-V x) ≤
      ∫ x, weightedGen V u x ^ 2 * Real.exp (-V x) := by
    have h1 : ∫ x, weightedGen V u x ^ 2 * Real.exp (-V x) =
        ∫ x, ⟪gradient (fun y ↦ -weightedGen V u y) x, gradient u x⟫ * Real.exp (-V x) := by
      have hneg_c1 : ContDiff ℝ 1 (fun y ↦ -weightedGen V u y) := hLu_smooth.neg.of_le (by simp)
      have := integral_mul_neg_weightedGen hV2 hu2 huc hneg_c1
      simpa [neg_mul_neg, sq] using this
    have hgrad_neg : ∀ x, gradient (fun y ↦ -weightedGen V u y) x =
        -gradient (weightedGen V u) x := fun x ↦ by
      apply ext_inner_right ℝ; intro w
      rw [inner_gradient_left, inner_neg_left, inner_gradient_left]
      have hd := (hLu_smooth.differentiable (by simp) x).hasFDerivAt.neg
      change (fderiv ℝ (-weightedGen V u) x) w = _
      rw [hd.fderiv, neg_apply]
    have h2 : ∀ x, ⟪gradient (fun y ↦ -weightedGen V u y) x, gradient u x⟫ * Real.exp (-V x) =
        (∑ i, ⟪gradient u x, b i⟫ * (-weightedGen V (fun y ↦ ⟪gradient u y, b i⟫) x) *
            Real.exp (-V x)) +
          ⟪fderiv ℝ (gradient V) x (gradient u x), gradient u x⟫ * Real.exp (-V x) := by
      intro x
      rw [hgrad_neg x, inner_neg_left, ← b.sum_inner_mul_inner (gradient (weightedGen V u) x)
        (gradient u x)]
      have hterm_i : ∀ i, -(⟪gradient (weightedGen V u) x, b i⟫ * ⟪b i, gradient u x⟫) =
          ⟪gradient u x, b i⟫ * (-weightedGen V (fun y ↦ ⟪gradient u y, b i⟫) x) +
            ⟪gradient u x, b i⟫ * ⟪fderiv ℝ (gradient V) x (b i), gradient u x⟫ := fun i ↦ by
        rw [inner_gradient_weightedGen hV hu x (b i), real_inner_comm (b i) (gradient u x)]
        ring
      rw [← Finset.sum_neg_distrib]
      simp_rw [hterm_i, Finset.sum_add_distrib, add_mul, Finset.sum_mul]
      congr 1
      have hhess : (∑ i, ⟪gradient u x, b i⟫ * ⟪fderiv ℝ (gradient V) x (b i), gradient u x⟫) =
          ⟪fderiv ℝ (gradient V) x (gradient u x), gradient u x⟫ := by
        have hlin : ∑ i, ⟪gradient u x, b i⟫ • fderiv ℝ (gradient V) x (b i) =
            fderiv ℝ (gradient V) x (gradient u x) := by
          simp_rw [← map_smul]
          rw [← map_sum]
          congr 1
          have hrep := b.sum_repr' (gradient u x)
          simpa [real_inner_comm] using hrep
        rw [← hlin, sum_inner]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]
      rw [← Finset.sum_mul, hhess]
    have hint_di : ∀ i, Integrable (fun x ↦ ⟪gradient u x, b i⟫ *
        (-weightedGen V (fun y ↦ ⟪gradient u y, b i⟫) x) * Real.exp (-V x)) volume := by
      intro i
      have hdu : ContDiff ℝ ∞ (fun y ↦ ⟪gradient u y, b i⟫) := hgu_smooth.inner ℝ contDiff_const
      have hduc : HasCompactSupport (fun y ↦ ⟪gradient u y, b i⟫) :=
        HasCompactSupport.comp_left (g := fun w : E ↦ ⟪w, b i⟫) hgu_supp (inner_zero_left _)
      exact ((hdu.continuous.mul (contDiff_weightedGen hV hdu).continuous.neg).mul
          (Real.continuous_exp.comp hV.continuous.neg)).integrable_of_hasCompactSupport
        ((hduc.mul_right).mul_right)
    have hint_hess : Integrable
        (fun x ↦ ⟪fderiv ℝ (gradient V) x (gradient u x), gradient u x⟫ * Real.exp (-V x))
        volume := by
      have hgV_c1 : ContDiff ℝ 1 (gradient V) := contDiff_gradient_one hV2
      have hcont : Continuous
          (fun x ↦ ⟪fderiv ℝ (gradient V) x (gradient u x), gradient u x⟫ * Real.exp (-V x)) :=
        (((hgV_c1.continuous_fderiv one_ne_zero).clm_apply hgu_smooth.continuous).inner
          hgu_smooth.continuous).mul (Real.continuous_exp.comp hV.continuous.neg)
      have hsupp : HasCompactSupport
          (fun x ↦ ⟪fderiv ℝ (gradient V) x (gradient u x), gradient u x⟫ * Real.exp (-V x)) := by
        refine HasCompactSupport.mul_right ?_
        refine HasCompactSupport.of_support_subset_isCompact hgu_supp.isCompact fun x hx ↦
          subset_tsupport _ (Function.mem_support.mpr fun h0 ↦
            Function.mem_support.mp hx (by simp [h0]))
      exact hcont.integrable_of_hasCompactSupport hsupp
    rw [h1]
    simp_rw [h2]
    rw [integral_add (integrable_finsetSum _ fun i _ ↦ hint_di i) hint_hess,
      integral_finsetSum _ fun i _ ↦ hint_di i]
    have hnn_hess : 0 ≤ ∫ x, ⟪fderiv ℝ (gradient V) x (gradient u x), gradient u x⟫ *
        Real.exp (-V x) :=
      integral_nonneg fun x ↦ mul_nonneg
        (inner_fderiv_gradient_nonneg_of_convexOn hV2 hV_conv x (gradient u x))
        (Real.exp_pos _).le
    have hsum_eq : ∑ i, ∫ x, ⟪gradient u x, b i⟫ *
          (-weightedGen V (fun y ↦ ⟪gradient u y, b i⟫) x) * Real.exp (-V x) =
        ∑ i, ∫ x, ‖gradient (fun y ↦ ⟪gradient u y, b i⟫) x‖ ^ 2 * Real.exp (-V x) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdu : ContDiff ℝ ∞ (fun y ↦ ⟪gradient u y, b i⟫) := hgu_smooth.inner ℝ contDiff_const
      have hduc : HasCompactSupport (fun y ↦ ⟪gradient u y, b i⟫) :=
        HasCompactSupport.comp_left (g := fun w : E ↦ ⟪w, b i⟫) hgu_supp (inner_zero_left _)
      simpa [real_inner_self_eq_norm_sq] using
        integral_mul_neg_weightedGen hV2 (hdu.of_le (by simp)) hduc (hdu.of_le (by simp))
    linarith
  rw [hexpand, hibp_u]
  linarith

end SmoothBochner

/-! ### 2. Elementary $L^2(\nu)$-Density of $\{(-L_V + \alpha) u : u \in C_c^\infty(E)\}$ -/

section SmoothDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma memLp_mul_exp_neg_half {V : E → ℝ} (hV : Continuous V) {h : E → ℝ}
    (hh : MemLp h 2 (volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x)))) :
    MemLp (fun x ↦ h x * Real.exp (-V x / 2)) 2 volume := by
  let ρnn : E → ℝ≥0 := fun x ↦ Real.toNNReal (Real.exp (-V x))
  have hρnn_m : Measurable ρnn := (Real.continuous_exp.comp hV.neg).measurable.real_toNNReal
  have hdens_eq : (fun x ↦ ENNReal.ofReal (Real.exp (-V x))) = fun x ↦ (ρnn x : ℝ≥0∞) :=
    funext fun x ↦ rfl
  have hmeas : AEStronglyMeasurable (fun x ↦ h x * Real.exp (-V x / 2)) volume := by
    have h1 : AEStronglyMeasurable h (volume.withDensity fun x ↦ (ρnn x : ℝ≥0∞)) := by
      simpa [hdens_eq] using hh.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun x ↦ (ρnn x : ℝ) • h x) volume :=
      (aestronglyMeasurable_withDensity_iff hρnn_m).mp h1
    have h3 : AEStronglyMeasurable (fun x ↦ Real.exp (V x / 2) * ((ρnn x : ℝ) • h x)) volume :=
      (Real.continuous_exp.comp (hV.div_const 2)).aestronglyMeasurable.mul h2
    refine h3.congr (ae_of_all _ fun x ↦ ?_)
    simp only [ρnn, smul_eq_mul, Real.coe_toNNReal _ (Real.exp_pos _).le]
    have hexp : Real.exp (V x / 2) * Real.exp (-V x) = Real.exp (-V x / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (V x / 2) * (Real.exp (-V x) * h x)
        = h x * (Real.exp (V x / 2) * Real.exp (-V x)) := by ring
      _ = h x * Real.exp (-V x / 2) := by rw [hexp]
  rw [← integrable_norm_rpow_iff hmeas two_ne_zero ENNReal.ofNat_ne_top]
  have hsq : Integrable (fun x ↦ ‖h x‖ ^ (2 : ℝ))
      (volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x))) := by
    simpa [ENNReal.toReal_ofNat] using
      (integrable_norm_rpow_iff hh.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top).mpr hh
  have hmeas_d : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (-V x))) :=
    (Real.continuous_exp.comp hV.neg).measurable.ennreal_ofReal
  rw [integrable_withDensity_iff hmeas_d (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hsq
  refine hsq.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofNat, Real.rpow_two,
    Real.rpow_two, norm_mul, mul_pow, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_nat_mul]
  congr 2; ring

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma integral_sq_eq_eLpNorm_sq {μ : Measure E} {g : E → ℝ} (hg : MemLp g 2 μ) :
    ∫ x, g x ^ 2 ∂μ = (eLpNorm g 2 μ).toReal ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hg.aestronglyMeasurable,
    ← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num [ENNReal.toReal_ofNat]
  have hint : Integrable (fun x ↦ g x ^ 2) μ := hg.integrable_sq
  have h1 := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)
  have h2' : ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ = ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ :=
    lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [h2', ← h1, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

private lemma convolution_lsmul_comm (f g : E → ℝ) (x : E) :
    (f ⋆[lsmul ℝ ℝ, volume] g) x = (g ⋆[lsmul ℝ ℝ, volume] f) x := by
  rw [convolution_eq_swap, convolution_def]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [lsmul_apply, smul_eq_mul, mul_comm]

private lemma orthogonal_shifted_weightedGen_eq_zero {V : E → ℝ} (hV : ContDiff ℝ ∞ V)
    {α : ℝ} (hα : 0 < α) {h : E → ℝ}
    (hh : MemLp h 2 (volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x))))
    (horth : ∀ u : E → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
      ∫ x, h x * (-weightedGen V u x + α * u x) * Real.exp (-V x) = 0) :
    h =ᵐ[volume] 0 := by
  have hV2 : ContDiff ℝ 2 V := hV.of_le (by simp)
  have hV_cont : Continuous V := hV.continuous
  let w : E → ℝ := fun x ↦ h x * Real.exp (-V x / 2)
  have hw_lp : MemLp w 2 volume := memLp_mul_exp_neg_half hV_cont hh
  have hw_loc : LocallyIntegrable w volume := hw_lp.locallyIntegrable (by norm_num)
  let Q : E → ℝ := fun x ↦ (1 / 4 : ℝ) * ‖gradient V x‖ ^ 2 - (1 / 2 : ℝ) * Δ V x
  have hQ_cont : Continuous Q :=
    (continuous_const.mul ((contDiff_gradient_one hV2).continuous.norm.pow 2)).sub
      (continuous_const.mul hV2.continuous_laplacian)
  -- Conjugated orthogonality: `∫ w (-Δ ψ + (Q + α) ψ) = 0` for all `ψ ∈ C_c^∞(E)`.
  have horth_w : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ y, w y * Δ ψ y = ∫ y, w y * ((Q y + α) * ψ y) := by
    intro ψ hψ hψc
    let u : E → ℝ := fun y ↦ ψ y * Real.exp (V y / 2)
    have hu : ContDiff ℝ ∞ u := hψ.mul (Real.contDiff_exp.comp (hV.div_const 2))
    have huc : HasCompactSupport u := hψc.mul_right
    have h0 := horth u hu huc
    have hpt : ∀ y, h y * (-weightedGen V u y + α * u y) * Real.exp (-V y) =
        w y * ((Q y + α) * ψ y) - w y * Δ ψ y := fun y ↦ by
      rw [weightedGen_mul_exp_half hV2 (hψ.of_le (by simp)) y]
      have hexp : Real.exp (V y / 2) * Real.exp (-V y) = Real.exp (-V y / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp only [w, u, Q]
      calc h y * (-((Δ ψ y - ((1 / 4 : ℝ) * ‖gradient V y‖ ^ 2 - (1 / 2 : ℝ) * Δ V y) * ψ y) *
              Real.exp (V y / 2)) + α * (ψ y * Real.exp (V y / 2))) * Real.exp (-V y)
          = h y * (-Δ ψ y + (((1 / 4 : ℝ) * ‖gradient V y‖ ^ 2 - (1 / 2 : ℝ) * Δ V y) + α) *
              ψ y) * (Real.exp (V y / 2) * Real.exp (-V y)) := by ring
        _ = h y * (-Δ ψ y + (((1 / 4 : ℝ) * ‖gradient V y‖ ^ 2 - (1 / 2 : ℝ) * Δ V y) + α) *
              ψ y) * Real.exp (-V y / 2) := by rw [hexp]
        _ = _ := by ring
    simp_rw [hpt] at h0
    have hQψ_lp : MemLp (fun y ↦ (Q y + α) * ψ y) 2 volume :=
      ((hQ_cont.add continuous_const).mul hψ.continuous).memLp_of_hasCompactSupport hψc.mul_left
    have hΔψ_lp : MemLp (Δ ψ) 2 volume :=
      (hψ.of_le (by simp)).continuous_laplacian.memLp_of_hasCompactSupport hψc.laplacian
    have hint1 : Integrable (fun y ↦ w y * ((Q y + α) * ψ y)) volume :=
      hw_lp.integrable_mul hQψ_lp
    have hint2 : Integrable (fun y ↦ w y * Δ ψ y) volume := hw_lp.integrable_mul hΔψ_lp
    rw [integral_sub hint1 hint2] at h0
    linarith
  -- Shrinking mollifiers `ρ n` of outer radius `1 / (n + 1)`.
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking zero_lt_one
  let η : ℕ → E → ℝ := fun n ↦ (ρ n).normed volume
  let wn : ℕ → E → ℝ := fun n ↦ η n ⋆[lsmul ℝ ℝ, volume] w
  have hwn_smooth : ∀ n, ContDiff ℝ ∞ (wn n) := fun n ↦
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (ρ n).contDiff_normed hw_loc
  have hwn_lp : ∀ n, MemLp (wn n) 2 volume := fun n ↦ by
    have hae := TauCeti.normedBumpLp_ae_eq_convolution (p := 2) ENNReal.ofNat_ne_top (ρ n) hw_lp
    exact (Lp.memLp _).ae_eq hae
  have hwn_norm_le : ∀ n, ∫ x, wn n x ^ 2 ≤ ∫ x, w x ^ 2 := fun n ↦ by
    rw [integral_sq_eq_eLpNorm_sq (hwn_lp n), integral_sq_eq_eLpNorm_sq hw_lp]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hw_lp.eLpNorm_lt_top.ne
        (TauCeti.eLpNorm_normed_convolution_le (p := 2) ENNReal.ofNat_ne_top (ρ n) hw_lp)) 2
  -- Pointwise Laplacian identity: `Δ (wn n) x = (η n ⋆ ((Q + α) * w)) x`.
  have hΔwn : ∀ n x, Δ (wn n) x = (η n ⋆[lsmul ℝ ℝ, volume] fun y ↦ (Q y + α) * w y) x := by
    intro n x
    have hflip : wn n = w ⋆[lsmul ℝ ℝ, volume] η n :=
      funext fun z ↦ convolution_lsmul_comm (η n) w z
    have hlap := congrFun
      ((ρ n).hasCompactSupport_normed.laplacian_convolution_right (lsmul ℝ ℝ) hw_loc
        ((ρ n).contDiff_normed (μ := volume) (n := 2))) x
    rw [← hflip] at hlap
    let ψ : E → ℝ := fun y ↦ η n (x - y)
    have hψ_smooth : ContDiff ℝ ∞ ψ :=
      (ρ n).contDiff_normed.comp (contDiff_const.sub contDiff_id)
    have hψ_supp : HasCompactSupport ψ :=
      (ρ n).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)
    have hΔψ : Δ ψ = fun y ↦ Δ (η n) (x - y) := TauCeti.laplacian_comp_sub_left (η n) x
    have hstep1 : Δ (wn n) x = ∫ y, w y * Δ ψ y := by
      rw [hlap, convolution_def, hΔψ]; rfl
    rw [hstep1, horth_w ψ hψ_smooth hψ_supp]
    rw [convolution_lsmul_comm (η n) (fun y ↦ (Q y + α) * w y) x, convolution_def]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [ψ, lsmul_apply, smul_eq_mul]; ring
  -- Fix a reference cutoff `χ₁` with `χ₁ = 1` on `closedBall 0 1`, `supp χ₁ ⊆ closedBall 0 2`.
  let χ₁ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  obtain ⟨C₀, hC₀_bound⟩ :=
    (hasCompactSupport_gradient χ₁.hasCompactSupport).exists_bound_of_continuous
      (contDiff_gradient_top χ₁.contDiff).continuous
  set C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hC_le : ∀ z : E, ‖gradient χ₁ z‖ ≤ C := fun z ↦ (hC₀_bound z).trans (le_max_left _ _)
  -- Main energy estimate on `ball 0 R` for every `R ≥ 1`.
  have hball_bound : ∀ R : ℝ, 1 ≤ R →
      α * (∫ x in Metric.ball (0 : E) R, w x ^ 2) ≤ (C / R) ^ 2 * (∫ x, w x ^ 2) := by
    intro R hR1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    let χ : E → ℝ := fun x ↦ χ₁ (R⁻¹ • x)
    have hχ_smooth : ContDiff ℝ ∞ χ := χ₁.contDiff.comp (contDiff_const.smul contDiff_id)
    have hχ_supp : HasCompactSupport χ :=
      χ₁.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR_pos.ne'))
    have hχ_nonneg : ∀ x, 0 ≤ χ x := fun x ↦ χ₁.nonneg
    have hχ_le_one : ∀ x, χ x ≤ 1 := fun x ↦ χ₁.le_one
    have hχ_one_ball : ∀ x ∈ Metric.ball (0 : E) R, χ x = 1 := fun x hx ↦ by
      refine χ₁.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
      have hx' : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have h1 : R⁻¹ * ‖x‖ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hx'.le (inv_nonneg.mpr hR_pos.le)
      rwa [inv_mul_cancel₀ hR_pos.ne'] at h1
    have hχ_zero_out : ∀ x, 2 * R ≤ ‖x‖ → χ x = 0 := fun x hx ↦ by
      refine χ₁.zero_of_le_dist ?_
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
      have : R⁻¹ * (2 * R) ≤ R⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hR_pos.le)
      have h2 : R⁻¹ * (2 * R) = 2 := by field_simp [hR_pos.ne']
      linarith
    have hgrad_χ : ∀ x, ‖gradient χ x‖ ≤ C / R := fun x ↦ by
      have hgr : gradient χ x = R⁻¹ • gradient χ₁ (R⁻¹ • x) := by
        apply ext_inner_right ℝ; intro v
        have hχ₁_cd : ContDiff ℝ ∞ (χ₁ : E → ℝ) := χ₁.contDiff
        have hd : HasFDerivAt χ (fderiv ℝ χ₁ (R⁻¹ • x) ∘L (R⁻¹ • ContinuousLinearMap.id ℝ E)) x :=
          (hχ₁_cd.differentiable (by simp) _).hasFDerivAt.comp x
            ((hasFDerivAt_id x).const_smul R⁻¹)
        rw [inner_gradient_left, hd.fderiv, ContinuousLinearMap.comp_apply, smul_apply, id_apply,
          map_smul, inner_smul_left, inner_gradient_left]
        simp
      rw [hgr, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hC_le _) (inv_nonneg.mpr hR_pos.le)
    -- Cutoff `Qcut = 1_{closedBall 0 (2*R + 1)} * Q` agrees with `Q` in convolutions on `supp χ`.
    let B₂ : Set E := Metric.closedBall (0 : E) (2 * R + 1)
    let Qcut : E → ℝ := B₂.indicator Q
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : E) (2 * R + 1)).exists_bound_of_continuousOn
      hQ_cont.continuousOn
    set M : ℝ := max M₀ 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    have hQcut_bdd : ∀ y, ‖Qcut y‖ ≤ M := fun y ↦ by
      dsimp only [Qcut]
      by_cases hy : y ∈ B₂
      · rw [indicator_of_mem hy]; exact (hM₀ y hy).trans (le_max_left _ _)
      · rw [indicator_of_notMem hy, norm_zero]; exact hM_nn
    have hQcutw_lp : MemLp (fun y ↦ Qcut y * w y) 2 volume := by
      have hmeas : AEStronglyMeasurable (fun y ↦ Qcut y * w y) volume :=
        (hQ_cont.aestronglyMeasurable.indicator isClosed_closedBall.measurableSet).mul
          hw_lp.aestronglyMeasurable
      exact (hw_lp.const_mul M).mono hmeas (ae_of_all _ fun y ↦ by
        rw [norm_mul (Qcut y), norm_mul M, Real.norm_of_nonneg hM_nn]
        exact mul_le_mul_of_nonneg_right (hQcut_bdd y) (norm_nonneg _))
    -- For each `n`, test `(-L_V + α) h_n` with `χ^2 * h_n`.
    have hstep : ∀ n : ℕ,
        α * (∫ x, χ x ^ 2 * wn n x ^ 2) ≤
          (C / R) ^ 2 * (∫ x, w x ^ 2) +
            ∫ x, χ x ^ 2 * wn n x *
              (Qcut x * wn n x - (η n ⋆[lsmul ℝ ℝ, volume] (fun y ↦ Qcut y * w y)) x) := by
      intro n
      let hn : E → ℝ := fun x ↦ wn n x * Real.exp (V x / 2)
      have hhn_smooth : ContDiff ℝ ∞ hn :=
        (hwn_smooth n).mul (Real.contDiff_exp.comp (hV.div_const 2))
      have hhn2 : ContDiff ℝ 2 hn := hhn_smooth.of_le (by simp)
      let test : E → ℝ := fun x ↦ χ x ^ 2 * hn x
      have htest_c1 : ContDiff ℝ 1 test := ((hχ_smooth.pow 2).mul hhn_smooth).of_le (by simp)
      have htest_supp : HasCompactSupport test := (hasCompactSupport_sq hχ_supp).mul_right
      have hibp := integral_mul_neg_weightedGen_aux hV2 hhn2 htest_c1 (Or.inr htest_supp)
      -- Compute `(-L_V + α) hn x` from `hΔwn`.
      have hAhn : ∀ x, (-weightedGen V hn x + α * hn x) =
          (Q x * wn n x - (η n ⋆[lsmul ℝ ℝ, volume] fun y ↦ Q y * w y) x) *
            Real.exp (V x / 2) := by
        intro x
        rw [weightedGen_mul_exp_half hV2 ((hwn_smooth n).of_le (by simp)) x, hΔwn n x]
        have hsplit : (η n ⋆[lsmul ℝ ℝ, volume] fun y ↦ (Q y + α) * w y) x =
            (η n ⋆[lsmul ℝ ℝ, volume] fun y ↦ Q y * w y) x + α * wn n x := by
          have hQw_loc : LocallyIntegrable (fun y ↦ Q y * w y) volume :=
            locallyIntegrableOn_univ.1 ((hw_loc.locallyIntegrableOn univ).continuousOn_mul
              hQ_cont.continuousOn isOpen_univ.isLocallyClosed)
          have hαw_loc : LocallyIntegrable (fun y ↦ α * w y) volume := hw_loc.smul α
          have h1 : ConvolutionExistsAt (η n) (fun y ↦ Q y * w y) x (lsmul ℝ ℝ) volume :=
            (ρ n).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
              (ρ n).continuous_normed hQw_loc x
          have h2 : ConvolutionExistsAt (η n) (fun y ↦ α * w y) x (lsmul ℝ ℝ) volume :=
            (ρ n).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
              (ρ n).continuous_normed hαw_loc x
          have hfun : (fun y ↦ (Q y + α) * w y) = (fun y ↦ Q y * w y) + (fun y ↦ α * w y) :=
            funext fun y ↦ by simp only [Pi.add_apply]; ring
          rw [hfun, h1.distrib_add h2]
          congr 1
          dsimp only [wn]
          rw [convolution_def, convolution_def, ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          simp only [lsmul_apply, smul_eq_mul]; ring
        rw [hsplit]
        dsimp only [hn, Q]; ring
      -- On `supp χ`, `Q` and `Qcut` agree both pointwise and inside `η n ⋆ ·`.
      have hcomm_eq : ∀ x, test x * (-weightedGen V hn x + α * hn x) * Real.exp (-V x) =
          χ x ^ 2 * wn n x *
            (Qcut x * wn n x - (η n ⋆[lsmul ℝ ℝ, volume] fun y ↦ Qcut y * w y) x) := by
        intro x
        by_cases hx : 2 * R ≤ ‖x‖
        · simp [test, hχ_zero_out x hx]
        · push Not at hx
          have hxB : x ∈ B₂ := by
            rw [Metric.mem_closedBall, dist_zero_right]; linarith
          have hQx : Q x = Qcut x := (indicator_of_mem hxB Q).symm
          have hconv_eq : (η n ⋆[lsmul ℝ ℝ, volume] fun y ↦ Q y * w y) x =
              (η n ⋆[lsmul ℝ ℝ, volume] fun y ↦ Qcut y * w y) x := by
            rw [convolution_def, convolution_def]
            refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
            by_cases ht : ‖t‖ < (ρ n).rOut
            · have hxt : x - t ∈ B₂ := by
                rw [Metric.mem_closedBall, dist_zero_right]
                have hr : (ρ n).rOut ≤ 1 := by
                  simp only [ρ, ContDiffBump.rOut_shrinking]
                  exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
                    (by positivity)
                calc ‖x - t‖ ≤ ‖x‖ + ‖t‖ := norm_sub_le x t
                  _ ≤ 2 * R + 1 := by linarith
              simp [Qcut, indicator_of_mem hxt]
            · push Not at ht
              have hη0 : η n t = 0 := by
                dsimp only [η, ContDiffBump.normed]
                have : ρ n t = 0 := (ρ n).zero_of_le_dist (by simpa [dist_zero_right] using ht)
                simp [this]
              simp [hη0]
          rw [hAhn x, hQx, hconv_eq]
          have hexp : Real.exp (V x / 2) * Real.exp (V x / 2) * Real.exp (-V x) = 1 := by
            rw [← Real.exp_add, ← Real.exp_add]
            have : V x / 2 + V x / 2 + -V x = 0 := by ring
            rw [this, Real.exp_zero]
          dsimp only [test, hn]
          calc χ x ^ 2 * (wn n x * Real.exp (V x / 2)) *
                ((Qcut x * wn n x - (η n ⋆[lsmul ℝ ℝ, volume] fun y ↦ Qcut y * w y) x) *
                  Real.exp (V x / 2)) * Real.exp (-V x)
              = χ x ^ 2 * wn n x *
                (Qcut x * wn n x - (η n ⋆[lsmul ℝ ℝ, volume] fun y ↦ Qcut y * w y) x) *
                (Real.exp (V x / 2) * Real.exp (V x / 2) * Real.exp (-V x)) := by ring
            _ = _ := by rw [hexp, mul_one]
      -- Expand LHS `∫ test * (-L_V hn + α hn) e^{-V}` using `hibp` and `0 ≤ ‖χ ∇hn + hn ∇χ‖^2`.
      have hgrad_test : ∀ x, ⟪gradient test x, gradient hn x⟫ =
          χ x ^ 2 * ‖gradient hn x‖ ^ 2 + 2 * χ x * hn x * ⟪gradient χ x, gradient hn x⟫ := by
        intro x
        have hgt : gradient test x =
            (2 * χ x * hn x) • gradient χ x + χ x ^ 2 • gradient hn x := by
          apply ext_inner_right ℝ; intro v
          have hdχ2 : HasFDerivAt (fun y ↦ χ y ^ 2) ((2 * χ x) • fderiv ℝ χ x) x := by
            convert (hχ_smooth.differentiable (by simp) x).hasFDerivAt.pow 2 using 1
            ext z; simp [smul_eq_mul]
          have hd := hdχ2.mul (hhn_smooth.differentiable (by simp) x).hasFDerivAt
          rw [inner_gradient_left]
          change (fderiv ℝ ((fun y ↦ χ y ^ 2) * hn) x) v = _
          rw [hd.fderiv]
          simp only [add_apply, smul_apply, smul_eq_mul, inner_add_left, inner_smul_left,
            inner_gradient_left, RCLike.conj_to_real]
          ring
        rw [hgt, inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq]
        simp; ring
      have hpt_lower : ∀ x,
          -‖gradient χ x‖ ^ 2 * wn n x ^ 2 ≤ ⟪gradient test x, gradient hn x⟫ * Real.exp (-V x) :=
        fun x ↦ by
          rw [hgrad_test x]
          have hsq_nn : 0 ≤ ‖χ x • gradient hn x + hn x • gradient χ x‖ ^ 2 := sq_nonneg _
          rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
            Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
            real_inner_comm (gradient χ x) (gradient hn x)] at hsq_nn
          simp only [RCLike.conj_to_real] at hsq_nn
          have hexp : hn x ^ 2 * Real.exp (-V x) = wn n x ^ 2 := by
            dsimp only [hn]
            rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
            have : (2 : ℕ) * (V x / 2) + -V x = 0 := by push_cast; ring
            rw [this, Real.exp_zero, mul_one]
          have h1 : -(hn x ^ 2 * ‖gradient χ x‖ ^ 2) ≤
              χ x ^ 2 * ‖gradient hn x‖ ^ 2 + 2 * χ x * hn x * ⟪gradient χ x, gradient hn x⟫ := by
            linarith
          have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-V x)).le
          calc -‖gradient χ x‖ ^ 2 * wn n x ^ 2
              = -(hn x ^ 2 * ‖gradient χ x‖ ^ 2) * Real.exp (-V x) := by rw [← hexp]; ring
            _ ≤ _ := h2
      have hint_a : Integrable (fun x ↦ test x * (-weightedGen V hn x) * Real.exp (-V x)) volume :=
        ((htest_c1.continuous.mul (contDiff_weightedGen hV hhn_smooth).continuous.neg).mul
          (Real.continuous_exp.comp hV_cont.neg)).integrable_of_hasCompactSupport
          ((htest_supp.mul_right).mul_right)
      have hint_b : Integrable (fun x ↦ test x * (α * hn x) * Real.exp (-V x)) volume :=
        ((htest_c1.continuous.mul (continuous_const.mul hhn_smooth.continuous)).mul
          (Real.continuous_exp.comp hV_cont.neg)).integrable_of_hasCompactSupport
          ((htest_supp.mul_right).mul_right)
      have hint_g :
          Integrable (fun x ↦ ⟪gradient test x, gradient hn x⟫ * Real.exp (-V x)) volume := by
        have hcont : Continuous (fun x ↦ ⟪gradient test x, gradient hn x⟫ * Real.exp (-V x)) :=
          (((InnerProductSpace.toDual ℝ E).symm.continuous.comp
            (htest_c1.continuous_fderiv one_ne_zero)).inner
            (contDiff_gradient_top hhn_smooth).continuous).mul
            (Real.continuous_exp.comp hV_cont.neg)
        have hsupp : HasCompactSupport
            (fun x ↦ ⟪gradient test x, gradient hn x⟫ * Real.exp (-V x)) := by
          refine HasCompactSupport.mul_right ?_
          refine HasCompactSupport.of_support_subset_isCompact
            (hasCompactSupport_gradient htest_supp).isCompact fun x hx ↦
              subset_tsupport _ (Function.mem_support.mpr fun h0 ↦
                Function.mem_support.mp hx (by simp [h0]))
        exact hcont.integrable_of_hasCompactSupport hsupp
      have hint_low : Integrable (fun x ↦ -‖gradient χ x‖ ^ 2 * wn n x ^ 2) volume := by
        have hcont : Continuous (fun x ↦ -‖gradient χ x‖ ^ 2 * wn n x ^ 2) :=
          ((contDiff_gradient_top hχ_smooth).continuous.norm.pow 2).neg.mul
            ((hwn_smooth n).continuous.pow 2)
        have hsupp : HasCompactSupport (fun x ↦ -‖gradient χ x‖ ^ 2 * wn n x ^ 2) :=
          ((hasCompactSupport_sq (hasCompactSupport_gradient hχ_supp).norm).neg).mul_right
        exact hcont.integrable_of_hasCompactSupport hsupp
      have hsplit_lhs : ∫ x, test x * (-weightedGen V hn x + α * hn x) * Real.exp (-V x) =
          (∫ x, ⟪gradient test x, gradient hn x⟫ * Real.exp (-V x)) +
            α * ∫ x, χ x ^ 2 * wn n x ^ 2 := by
        have heq1 : (fun x ↦ test x * (-weightedGen V hn x + α * hn x) * Real.exp (-V x)) =
            fun x ↦ test x * (-weightedGen V hn x) * Real.exp (-V x) +
              test x * (α * hn x) * Real.exp (-V x) := funext fun x ↦ by ring
        have heq2 : (fun x ↦ test x * (α * hn x) * Real.exp (-V x)) =
            fun x ↦ α * (χ x ^ 2 * wn n x ^ 2) := funext fun x ↦ by
          dsimp only [test, hn]
          have hexp : Real.exp (V x / 2) * Real.exp (V x / 2) * Real.exp (-V x) = 1 := by
            rw [← Real.exp_add, ← Real.exp_add]
            have : V x / 2 + V x / 2 + -V x = 0 := by ring
            rw [this, Real.exp_zero]
          calc χ x ^ 2 * (wn n x * Real.exp (V x / 2)) * (α * (wn n x * Real.exp (V x / 2))) *
                Real.exp (-V x)
              = α * (χ x ^ 2 * wn n x ^ 2) *
                (Real.exp (V x / 2) * Real.exp (V x / 2) * Real.exp (-V x)) := by ring
            _ = _ := by rw [hexp, mul_one]
        rw [heq1, integral_add hint_a hint_b, hibp, heq2, integral_const_mul]
      have hlow_int : -(C / R) ^ 2 * ∫ x, w x ^ 2 ≤
          ∫ x, ⟪gradient test x, gradient hn x⟫ * Real.exp (-V x) := by
        have h1 : ∫ x, -‖gradient χ x‖ ^ 2 * wn n x ^ 2 ≤
            ∫ x, ⟪gradient test x, gradient hn x⟫ * Real.exp (-V x) :=
          integral_mono hint_low hint_g hpt_lower
        have h2 : ∫ x, -(C / R) ^ 2 * wn n x ^ 2 ≤ ∫ x, -‖gradient χ x‖ ^ 2 * wn n x ^ 2 := by
          refine integral_mono ((hwn_lp n).integrable_sq.const_mul _) hint_low fun x ↦ ?_
          have hle : ‖gradient χ x‖ ^ 2 ≤ (C / R) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hgrad_χ x) 2
          nlinarith [sq_nonneg (wn n x)]
        rw [integral_const_mul] at h2
        have h3 := hwn_norm_le n
        nlinarith [sq_nonneg (C / R)]
      have hcomm_int : ∫ x, test x * (-weightedGen V hn x + α * hn x) * Real.exp (-V x) =
          ∫ x, χ x ^ 2 * wn n x *
            (Qcut x * wn n x - (η n ⋆[lsmul ℝ ℝ, volume] fun y ↦ Qcut y * w y) x) :=
        integral_congr_ae (ae_of_all _ hcomm_eq)
      linarith
    -- Pass to the limit `n → ∞` using `TauCeti.tendsto_eLpNorm_normed_convolution_sub`.
    have hrOut_tend : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) :=
      ContDiffBump.tendsto_rOut_shrinking (c := (0 : E)) zero_lt_one
    have hwn_tend : Tendsto (fun n ↦ (eLpNorm (wn n - w) 2 volume).toReal) atTop (𝓝 0) := by
      have h0 := TauCeti.tendsto_eLpNorm_normed_convolution_sub (p := 2) ENNReal.ofNat_ne_top
        hrOut_tend hw_lp
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h0
    have hQcutw_tend : Tendsto (fun n ↦
        (eLpNorm ((η n ⋆[lsmul ℝ ℝ, volume] fun y ↦ Qcut y * w y) -
          fun y ↦ Qcut y * w y) 2 volume).toReal) atTop (𝓝 0) := by
      have h0 := TauCeti.tendsto_eLpNorm_normed_convolution_sub (p := 2) ENNReal.ofNat_ne_top
        hrOut_tend hQcutw_lp
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h0
    -- Bound the commutator integral by `‖w‖₂ * (M * ‖wn - w‖₂ + ‖η n ⋆ (Qcut w) - Qcut w‖₂)`.
    have hcomm_tend : Tendsto (fun n ↦ ∫ x, χ x ^ 2 * wn n x *
        (Qcut x * wn n x - (η n ⋆[lsmul ℝ ℝ, volume] fun y ↦ Qcut y * w y) x)) atTop (𝓝 0) := by
      set W₂ : ℝ := (eLpNorm w 2 volume).toReal
      have hW₂_nn : 0 ≤ W₂ := ENNReal.toReal_nonneg
      have hbound : ∀ n, |∫ x, χ x ^ 2 * wn n x *
          (Qcut x * wn n x - (η n ⋆[lsmul ℝ ℝ, volume] fun y ↦ Qcut y * w y) x)| ≤
          W₂ * (M * (eLpNorm (wn n - w) 2 volume).toReal +
            (eLpNorm ((η n ⋆[lsmul ℝ ℝ, volume] fun y ↦ Qcut y * w y) -
              fun y ↦ Qcut y * w y) 2 volume).toReal) := by
        intro n
        set g1 : E → ℝ := fun x ↦ Qcut x * (wn n x - w x)
        set g2 : E → ℝ := fun x ↦ Qcut x * w x - (η n ⋆[lsmul ℝ ℝ, volume] fun y ↦ Qcut y * w y) x
        have hg1_lp : MemLp g1 2 volume := by
          have hmeas : AEStronglyMeasurable g1 volume :=
            (hQ_cont.aestronglyMeasurable.indicator isClosed_closedBall.measurableSet).mul
              ((hwn_lp n).sub hw_lp).aestronglyMeasurable
          exact (((hwn_lp n).sub hw_lp).const_mul M).mono hmeas (ae_of_all _ fun x ↦ by
            dsimp only [g1]; rw [norm_mul, norm_mul, Real.norm_of_nonneg hM_nn]
            exact mul_le_mul_of_nonneg_right (hQcut_bdd x) (norm_nonneg _))
        have hconv_lp : MemLp (η n ⋆[lsmul ℝ ℝ, volume] fun y ↦ Qcut y * w y) 2 volume := by
          have hae := TauCeti.normedBumpLp_ae_eq_convolution (p := 2) ENNReal.ofNat_ne_top (ρ n)
            hQcutw_lp
          exact (Lp.memLp _).ae_eq hae
        have hg2_lp : MemLp g2 2 volume := hQcutw_lp.sub hconv_lp
        have hdiff_lp : MemLp (fun x ↦ g1 x + g2 x) 2 volume := hg1_lp.add hg2_lp
        have hwnχ_lp : MemLp (fun x ↦ χ x ^ 2 * wn n x) 2 volume := by
          refine (hwn_lp n).mono ((hχ_smooth.continuous.pow 2).aestronglyMeasurable.mul
            (hwn_lp n).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
          rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
          have hχ2 : χ x ^ 2 ≤ 1 := by nlinarith [hχ_nonneg x, hχ_le_one x]
          exact mul_le_of_le_one_left (norm_nonneg _) hχ2
        have hsplit : (fun x ↦ χ x ^ 2 * wn n x *
            (Qcut x * wn n x - (η n ⋆[lsmul ℝ ℝ, volume] fun y ↦ Qcut y * w y) x)) =
            fun x ↦ (χ x ^ 2 * wn n x) * (g1 x + g2 x) := funext fun x ↦ by
          dsimp only [g1, g2]; ring
        rw [hsplit]
        have hcs1 : |∫ x, (χ x ^ 2 * wn n x) * (g1 x + g2 x)| ≤
            Real.sqrt (∫ x, (χ x ^ 2 * wn n x) ^ 2) * Real.sqrt (∫ x, (g1 x + g2 x) ^ 2) := by
          have hinner : ⟪hwnχ_lp.toLp _, hdiff_lp.toLp _⟫_ℝ =
              ∫ x, (χ x ^ 2 * wn n x) * (g1 x + g2 x) := by
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hwnχ_lp.coeFn_toLp, hdiff_lp.coeFn_toLp] with x hx1 hx2
            simp [hx1, hx2, mul_comm]
          have habs := abs_real_inner_le_norm (hwnχ_lp.toLp _) (hdiff_lp.toLp _)
          rw [hinner] at habs
          have hn1 : ‖hwnχ_lp.toLp _‖ = Real.sqrt (∫ x, (χ x ^ 2 * wn n x) ^ 2) := by
            rw [Lp.norm_toLp, integral_sq_eq_eLpNorm_sq hwnχ_lp,
              Real.sqrt_sq ENNReal.toReal_nonneg]
          have hn2 : ‖hdiff_lp.toLp _‖ = Real.sqrt (∫ x, (g1 x + g2 x) ^ 2) := by
            rw [Lp.norm_toLp, integral_sq_eq_eLpNorm_sq hdiff_lp,
              Real.sqrt_sq ENNReal.toReal_nonneg]
          rwa [hn1, hn2] at habs
        have hnorm_wnχ : Real.sqrt (∫ x, (χ x ^ 2 * wn n x) ^ 2) ≤ W₂ := by
          rw [integral_sq_eq_eLpNorm_sq hwnχ_lp, Real.sqrt_sq ENNReal.toReal_nonneg]
          have h1 : eLpNorm (fun x ↦ χ x ^ 2 * wn n x) 2 volume ≤ eLpNorm (wn n) 2 volume :=
            eLpNorm_mono_ae hwnχ_lp.aestronglyMeasurable (ae_of_all _ fun x ↦ by
              rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
              have hχ2 : χ x ^ 2 ≤ 1 := by nlinarith [hχ_nonneg x, hχ_le_one x]
              exact mul_le_of_le_one_left (norm_nonneg _) hχ2)
          have h2 : eLpNorm (wn n) 2 volume ≤ eLpNorm w 2 volume :=
            TauCeti.eLpNorm_normed_convolution_le (p := 2) ENNReal.ofNat_ne_top (ρ n) hw_lp
          exact ENNReal.toReal_mono hw_lp.eLpNorm_lt_top.ne (h1.trans h2)
        have hnorm_diff : Real.sqrt (∫ x, (g1 x + g2 x) ^ 2) ≤
            M * (eLpNorm (wn n - w) 2 volume).toReal +
              (eLpNorm ((η n ⋆[lsmul ℝ ℝ, volume] fun y ↦ Qcut y * w y) -
                fun y ↦ Qcut y * w y) 2 volume).toReal := by
          rw [integral_sq_eq_eLpNorm_sq hdiff_lp, Real.sqrt_sq ENNReal.toReal_nonneg]
          have htri : eLpNorm (fun x ↦ g1 x + g2 x) 2 volume ≤
              eLpNorm g1 2 volume + eLpNorm g2 2 volume :=
            eLpNorm_add_le (f := g1) (g := g2) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          have htri' : (eLpNorm (fun x ↦ g1 x + g2 x) 2 volume).toReal ≤
              (eLpNorm g1 2 volume).toReal + (eLpNorm g2 2 volume).toReal := by
            rw [← ENNReal.toReal_add hg1_lp.eLpNorm_lt_top.ne hg2_lp.eLpNorm_lt_top.ne]
            exact ENNReal.toReal_mono
              (ENNReal.add_ne_top.mpr ⟨hg1_lp.eLpNorm_lt_top.ne, hg2_lp.eLpNorm_lt_top.ne⟩) htri
          have hg1_le : (eLpNorm g1 2 volume).toReal ≤
              M * (eLpNorm (wn n - w) 2 volume).toReal := by
            have h1 : eLpNorm g1 2 volume ≤ eLpNorm (M • (wn n - w)) 2 volume :=
              eLpNorm_mono_ae hg1_lp.aestronglyMeasurable (ae_of_all _ fun x ↦ by
                dsimp only [g1]
                rw [Pi.smul_apply, smul_eq_mul, norm_mul (Qcut x), norm_mul M,
                  Real.norm_of_nonneg hM_nn]
                exact mul_le_mul_of_nonneg_right (hQcut_bdd x) (norm_nonneg _))
            have h2 : eLpNorm (M • (wn n - w)) 2 volume =
                ENNReal.ofReal M * eLpNorm (wn n - w) 2 volume := by
              simpa [Real.eNorm_eq_ofReal hM_nn] using
                eLpNorm_const_smul M (wn n - w) (p := 2) (μ := volume)
            rw [h2] at h1
            have hfin : ENNReal.ofReal M * eLpNorm (wn n - w) 2 volume ≠ ⊤ :=
              ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((hwn_lp n).sub hw_lp).eLpNorm_lt_top.ne
            have h3 := ENNReal.toReal_mono hfin h1
            rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_nn] at h3
          have hg2_eq : eLpNorm g2 2 volume =
              eLpNorm ((η n ⋆[lsmul ℝ ℝ, volume] fun y ↦ Qcut y * w y) -
                fun y ↦ Qcut y * w y) 2 volume := by
            have : g2 = -((η n ⋆[lsmul ℝ ℝ, volume] fun y ↦ Qcut y * w y) -
                fun y ↦ Qcut y * w y) := funext fun x ↦ by simp [g2]
            rw [this, eLpNorm_neg]
          rw [hg2_eq] at htri'; linarith
        exact hcs1.trans (mul_le_mul hnorm_wnχ hnorm_diff (Real.sqrt_nonneg _) hW₂_nn)
      refine squeeze_zero_norm hbound ?_
      simpa using tendsto_const_nhds.mul ((tendsto_const_nhds.mul hwn_tend).add hQcutw_tend)
    -- Also `∫ χ^2 wn^2 → ∫ χ^2 w^2`.
    have hlhs_tend : Tendsto (fun n ↦ ∫ x, χ x ^ 2 * wn n x ^ 2) atTop
        (𝓝 (∫ x, χ x ^ 2 * w x ^ 2)) := by
      have hdiff_le : ∀ n, |(∫ x, χ x ^ 2 * wn n x ^ 2) - (∫ x, χ x ^ 2 * w x ^ 2)| ≤
          2 * (eLpNorm w 2 volume).toReal * (eLpNorm (wn n - w) 2 volume).toReal := by
        intro n
        have hi1 : Integrable (fun x ↦ χ x ^ 2 * wn n x ^ 2) volume :=
          (hwn_lp n).integrable_sq.mono'
            ((hχ_smooth.continuous.pow 2).aestronglyMeasurable.mul
              ((hwn_lp n).aestronglyMeasurable.pow 2))
            (ae_of_all _ fun x ↦ by
              rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
              have hχ2 : χ x ^ 2 ≤ 1 := by nlinarith [hχ_nonneg x, hχ_le_one x]
              exact mul_le_of_le_one_left (sq_nonneg _) hχ2)
        have hi2 : Integrable (fun x ↦ χ x ^ 2 * w x ^ 2) volume :=
          hw_lp.integrable_sq.mono'
            ((hχ_smooth.continuous.pow 2).aestronglyMeasurable.mul
              (hw_lp.aestronglyMeasurable.pow 2))
            (ae_of_all _ fun x ↦ by
              rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
              have hχ2 : χ x ^ 2 ≤ 1 := by nlinarith [hχ_nonneg x, hχ_le_one x]
              exact mul_le_of_le_one_left (sq_nonneg _) hχ2)
        rw [← integral_sub hi1 hi2]
        have hsub : (fun x ↦ χ x ^ 2 * wn n x ^ 2 - χ x ^ 2 * w x ^ 2) =
            fun x ↦ (χ x ^ 2 * (wn n x + w x)) * (wn n x - w x) := funext fun x ↦ by ring
        rw [hsub]
        have hsum_lp : MemLp (fun x ↦ χ x ^ 2 * (wn n x + w x)) 2 volume := by
          refine ((hwn_lp n).add hw_lp).mono
            ((hχ_smooth.continuous.pow 2).aestronglyMeasurable.mul
              ((hwn_lp n).add hw_lp).aestronglyMeasurable)
            (ae_of_all _ fun x ↦ by
              rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
              have hχ2 : χ x ^ 2 ≤ 1 := by nlinarith [hχ_nonneg x, hχ_le_one x]
              exact mul_le_of_le_one_left (norm_nonneg _) hχ2)
        have hdiff_lp : MemLp (wn n - w) 2 volume := (hwn_lp n).sub hw_lp
        have hinner : ⟪hsum_lp.toLp _, hdiff_lp.toLp _⟫_ℝ =
            ∫ x, (χ x ^ 2 * (wn n x + w x)) * (wn n x - w x) := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hsum_lp.coeFn_toLp, hdiff_lp.coeFn_toLp] with x hx1 hx2
          simp [hx1, hx2, mul_comm]
        have habs := abs_real_inner_le_norm (hsum_lp.toLp _) (hdiff_lp.toLp _)
        rw [hinner, Lp.norm_toLp, Lp.norm_toLp] at habs
        have hsum_le : (eLpNorm (fun x ↦ χ x ^ 2 * (wn n x + w x)) 2 volume).toReal ≤
            2 * (eLpNorm w 2 volume).toReal := by
          have h1 : eLpNorm (fun x ↦ χ x ^ 2 * (wn n x + w x)) 2 volume ≤
              eLpNorm (wn n + w) 2 volume :=
            eLpNorm_mono_ae hsum_lp.aestronglyMeasurable (ae_of_all _ fun x ↦ by
              rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
              have hχ2 : χ x ^ 2 ≤ 1 := by nlinarith [hχ_nonneg x, hχ_le_one x]
              exact mul_le_of_le_one_left (norm_nonneg _) hχ2)
          have h2 : eLpNorm (wn n + w) 2 volume ≤ eLpNorm (wn n) 2 volume + eLpNorm w 2 volume :=
            eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          have h3 : eLpNorm (wn n) 2 volume ≤ eLpNorm w 2 volume :=
            TauCeti.eLpNorm_normed_convolution_le (p := 2) ENNReal.ofNat_ne_top (ρ n) hw_lp
          have h4 : eLpNorm (fun x ↦ χ x ^ 2 * (wn n x + w x)) 2 volume ≤
              eLpNorm w 2 volume + eLpNorm w 2 volume := h1.trans (h2.trans (add_le_add h3 le_rfl))
          have h5 := ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨hw_lp.eLpNorm_lt_top.ne, hw_lp.eLpNorm_lt_top.ne⟩) h4
          rw [ENNReal.toReal_add hw_lp.eLpNorm_lt_top.ne hw_lp.eLpNorm_lt_top.ne] at h5
          linarith
        exact habs.trans (mul_le_mul_of_nonneg_right hsum_le ENNReal.toReal_nonneg)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero_norm (fun n ↦ by simpa [Real.norm_eq_abs] using hdiff_le n)
        (by simpa using tendsto_const_nhds.mul hwn_tend)
    have hlim : α * (∫ x, χ x ^ 2 * w x ^ 2) ≤ (C / R) ^ 2 * (∫ x, w x ^ 2) :=
      le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hlhs_tend)
        (by simpa using tendsto_const_nhds.add hcomm_tend) (Eventually.of_forall hstep)
    have hball_le : ∫ x in Metric.ball (0 : E) R, w x ^ 2 ≤ ∫ x, χ x ^ 2 * w x ^ 2 := by
      rw [← integral_indicator Metric.isOpen_ball.measurableSet]
      refine integral_mono (hw_lp.integrable_sq.indicator Metric.isOpen_ball.measurableSet)
        (hw_lp.integrable_sq.mono'
          ((hχ_smooth.continuous.pow 2).aestronglyMeasurable.mul
            (hw_lp.aestronglyMeasurable.pow 2))
          (ae_of_all _ fun x ↦ by
            rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
            have hχ2 : χ x ^ 2 ≤ 1 := by nlinarith [hχ_nonneg x, hχ_le_one x]
            exact mul_le_of_le_one_left (sq_nonneg _) hχ2)) fun x ↦ ?_
      by_cases hx : x ∈ Metric.ball (0 : E) R
      · rw [indicator_of_mem hx, hχ_one_ball x hx, one_pow, one_mul]
      · rw [indicator_of_notMem hx]; exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    nlinarith
  -- Send `R → ∞`: `∫ w^2 = 0`, hence `w = 0` a.e., hence `h = 0` a.e.
  have hint_ball_tend : Tendsto (fun k : ℕ ↦ ∫ x in Metric.ball (0 : E) ((k : ℝ) + 1), w x ^ 2)
      atTop (𝓝 (∫ x, w x ^ 2)) := by
    simp_rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ w x ^ 2)
      (fun _ ↦ hw_lp.integrable_sq.aestronglyMeasurable.indicator Metric.isOpen_ball.measurableSet)
      hw_lp.integrable_sq
      (fun _ ↦ ae_of_all _ fun x ↦
        (norm_indicator_le_norm_self _ _).trans (by rw [Real.norm_of_nonneg (sq_nonneg _)]))
      (ae_of_all _ fun x ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    have hx : x ∈ Metric.ball (0 : E) ((k : ℝ) + 1) := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [show (N : ℝ) ≤ (k : ℝ) from Nat.cast_le.mpr hk]
    simp [hx]
  have hrhs_tend : Tendsto (fun k : ℕ ↦ (C / ((k : ℝ) + 1)) ^ 2 * ∫ x, w x ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ C / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    simpa using (h0.pow 2).mul_const (∫ x, w x ^ 2)
  have hle0 : α * ∫ x, w x ^ 2 ≤ 0 :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hint_ball_tend) hrhs_tend
      (Eventually.of_forall fun k ↦
        hball_bound ((k : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have hw2_eq0 : ∫ x, w x ^ 2 = 0 :=
    le_antisymm (by nlinarith) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hw_ae0 : (fun x ↦ w x ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hw_lp.integrable_sq).mp hw2_eq0
  refine hw_ae0.mono fun x hx ↦ ?_
  have hwx : w x = 0 := sq_eq_zero_iff.mp hx
  exact (mul_eq_zero.mp hwx).resolve_right (Real.exp_pos _).ne'

/-- **Density of $(-L_V + \alpha)(C_c^\infty(E))$ in $L^2(\mathrm{e}^{-V}\,dx)$**: for
$V \in C^\infty(E)$ and $\alpha > 0$, every $\varphi \in L^2(\mathrm{e}^{-V}\,dx)$ can be
approximated arbitrarily closely in $L^2(\mathrm{e}^{-V}\,dx)$ by $(-L_V + \alpha) u$ with
$u \in C_c^\infty(E)$. -/
theorem exists_shifted_weightedGen_l2_close {V : E → ℝ} (hV : ContDiff ℝ ∞ V)
    {α : ℝ} (hα : 0 < α)
    {φ : E → ℝ}
    (hφ : MemLp φ 2 (volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : E → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      ∫ x, (-weightedGen V u x + α * u x - φ x) ^ 2
        ∂(volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x))) < ε := by
  set ν : Measure E := volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x))
  have hV_cont : Continuous V := hV.continuous
  have hmeas_d : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (-V x))) :=
    (Real.continuous_exp.comp hV_cont.neg).measurable.ennreal_ofReal
  let A : (E → ℝ) → (E → ℝ) := fun u x ↦ -weightedGen V u x + α * u x
  have hA_mem : ∀ {u : E → ℝ}, ContDiff ℝ ∞ u → HasCompactSupport u → MemLp (A u) 2 ν := by
    intro u hu huc
    have hAc : Continuous (A u) := (contDiff_weightedGen hV hu).continuous.neg.add
      (continuous_const.mul hu.continuous)
    have hAs : HasCompactSupport (A u) := (hasCompactSupport_weightedGen huc).neg.add huc.mul_left
    rw [← integrable_norm_rpow_iff hAc.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top]
    rw [integrable_withDensity_iff hmeas_d (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcont : Continuous (fun x ↦ ‖A u x‖ ^ ENNReal.toReal 2 *
        (ENNReal.ofReal (Real.exp (-V x))).toReal) := by
      have heq : (fun x ↦ ‖A u x‖ ^ ENNReal.toReal 2 *
          (ENNReal.ofReal (Real.exp (-V x))).toReal) =
          fun x ↦ A u x ^ 2 * Real.exp (-V x) := funext fun x ↦ by
        rw [ENNReal.toReal_ofNat, Real.rpow_two, ENNReal.toReal_ofReal (Real.exp_pos _).le,
          Real.norm_eq_abs, sq_abs]
      rw [heq]; exact (hAc.pow 2).mul (Real.continuous_exp.comp hV_cont.neg)
    have hsupp : HasCompactSupport (fun x ↦ ‖A u x‖ ^ ENNReal.toReal 2 *
        (ENNReal.ofReal (Real.exp (-V x))).toReal) := by
      have heq : (fun x ↦ ‖A u x‖ ^ ENNReal.toReal 2 *
          (ENNReal.ofReal (Real.exp (-V x))).toReal) =
          fun x ↦ A u x ^ 2 * Real.exp (-V x) := funext fun x ↦ by
        rw [ENNReal.toReal_ofNat, Real.rpow_two, ENNReal.toReal_ofReal (Real.exp_pos _).le,
          Real.norm_eq_abs, sq_abs]
      rw [heq]; exact (hasCompactSupport_sq hAs).mul_right
    exact hcont.integrable_of_hasCompactSupport hsupp
  let S : Submodule ℝ (Lp ℝ 2 ν) :=
    { carrier := {f | ∃ (u : E → ℝ) (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u),
        f = (hA_mem hu huc).toLp (A u)}
      zero_mem' := by
        have h0cd : ContDiff ℝ ∞ (0 : E → ℝ) := contDiff_const
        refine ⟨0, h0cd, HasCompactSupport.zero, ?_⟩
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 ν,
          (hA_mem h0cd HasCompactSupport.zero).coeFn_toLp] with x h0 hx
        rw [h0, hx]
        have hlap0 : Δ (0 : E → ℝ) x = 0 := by
          have h0eq : (0 : E → ℝ) = (0 : ℝ) • fun _ : E ↦ (0 : ℝ) := by ext; simp
          rw [h0eq, laplacian_smul (0 : ℝ) contDiffAt_const, zero_smul]
        simp [A, weightedGen, hlap0]
      add_mem' := by
        rintro _ _ ⟨u₁, hu₁, huc₁, rfl⟩ ⟨u₂, hu₂, huc₂, rfl⟩
        have hadd_cd : ContDiff ℝ ∞ (u₁ + u₂) := hu₁.add hu₂
        have hadd_cs : HasCompactSupport (u₁ + u₂) := huc₁.add huc₂
        refine ⟨u₁ + u₂, hadd_cd, hadd_cs, ?_⟩
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_add ((hA_mem hu₁ huc₁).toLp (A u₁))
            ((hA_mem hu₂ huc₂).toLp (A u₂)),
          (hA_mem hu₁ huc₁).coeFn_toLp, (hA_mem hu₂ huc₂).coeFn_toLp,
          (hA_mem hadd_cd hadd_cs).coeFn_toLp] with x hadd h1 h2 h12
        rw [hadd, Pi.add_apply, h1, h2, h12]
        have hlap : Δ (u₁ + u₂) x = Δ u₁ x + Δ u₂ x :=
          (hu₁.of_le (by simp)).contDiffAt.laplacian_add (hu₂.of_le (by simp)).contDiffAt
        have hgrad : gradient (u₁ + u₂) x = gradient u₁ x + gradient u₂ x := by
          apply ext_inner_right ℝ; intro w
          rw [inner_gradient_left, inner_add_left, inner_gradient_left, inner_gradient_left,
            fderiv_add (hu₁.differentiable (by simp) x) (hu₂.differentiable (by simp) x), add_apply]
        simp only [A, weightedGen, Pi.add_apply, hlap, hgrad, inner_add_right]
        ring
      smul_mem' := by
        rintro c _ ⟨u, hu, huc, rfl⟩
        have hsm_cd : ContDiff ℝ ∞ (c • u) := contDiff_const.smul hu
        have hsm_cs : HasCompactSupport (c • u) := huc.smul_left
        refine ⟨c • u, hsm_cd, hsm_cs, ?_⟩
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_smul c ((hA_mem hu huc).toLp (A u)),
          (hA_mem hu huc).coeFn_toLp,
          (hA_mem hsm_cd hsm_cs).coeFn_toLp] with x hsm h1 h2
        rw [hsm, Pi.smul_apply, h1, h2]
        have hlap : Δ (c • u) x = c * Δ u x := by
          simpa [smul_eq_mul] using laplacian_smul c (hu.of_le (by simp)).contDiffAt
        have hgrad : gradient (c • u) x = c • gradient u x := by
          apply ext_inner_right ℝ; intro w
          rw [inner_gradient_left, inner_smul_left, inner_gradient_left,
            fderiv_const_smul (hu.differentiable (by simp) x), smul_apply]
          simp
        simp only [A, weightedGen, Pi.smul_apply, smul_eq_mul, hlap, hgrad, inner_smul_right]
        ring }
  have horth_bot : S.topologicalClosureᗮ = ⊥ := by
    rw [Submodule.orthogonal_closure, eq_bot_iff]
    intro h hh
    rw [Submodule.mem_bot]
    have horth : ∀ u : E → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
        ∫ x, h x * A u x * Real.exp (-V x) = 0 := by
      intro u hu huc
      have hmem : (hA_mem hu huc).toLp (A u) ∈ S := ⟨u, hu, huc, rfl⟩
      have h0 : ⟪(hA_mem hu huc).toLp (A u), h⟫_ℝ = 0 := hh _ hmem
      rw [L2.inner_def] at h0
      have h1 : ∫ x, h x * A u x ∂ν = 0 := by
        rw [← h0]
        refine integral_congr_ae ?_
        filter_upwards [(hA_mem hu huc).coeFn_toLp] with x hx
        simp [hx]
      rw [integral_withDensity_eq_integral_toReal_smul hmeas_d
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
      rw [← h1]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]; ring
    have hae_vol : (h : E → ℝ) =ᵐ[volume] 0 :=
      orthogonal_shifted_weightedGen_eq_zero hV hα (Lp.memLp h) horth
    have hae_ν : (h : E → ℝ) =ᵐ[ν] 0 :=
      (withDensity_absolutelyContinuous volume _).ae_eq hae_vol
    exact Lp.ext (hae_ν.trans (Lp.coeFn_zero ℝ 2 ν).symm)
  have hdense : S.topologicalClosure = ⊤ := Submodule.orthogonal_eq_bot_iff.mp horth_bot
  have hmem_clos : hφ.toLp φ ∈ closure (S : Set (Lp ℝ 2 ν)) := by
    change hφ.toLp φ ∈ S.topologicalClosure; rw [hdense]; trivial
  obtain ⟨y, hyS, hy_dist⟩ :=
    Metric.mem_closure_iff.mp hmem_clos (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  rcases hyS with ⟨u, hu, huc, rfl⟩
  refine ⟨u, hu, huc, ?_⟩
  have hdiff_lp : MemLp (fun x ↦ A u x - φ x) 2 ν := (hA_mem hu huc).sub hφ
  have hdist_sq : ∫ x, (A u x - φ x) ^ 2 ∂ν =
      dist (hφ.toLp φ) ((hA_mem hu huc).toLp (A u)) ^ 2 := by
    rw [dist_comm, dist_eq_norm, Lp.norm_def]
    have hsub_ae : (((hA_mem hu huc).toLp (A u) - hφ.toLp φ : Lp ℝ 2 ν) : E → ℝ) =ᵐ[ν]
        fun x ↦ A u x - φ x := by
      filter_upwards [Lp.coeFn_sub ((hA_mem hu huc).toLp (A u)) (hφ.toLp φ),
          (hA_mem hu huc).coeFn_toLp, hφ.coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    rw [eLpNorm_congr_ae hsub_ae, integral_sq_eq_eLpNorm_sq hdiff_lp]
  rw [hdist_sq]
  calc dist (hφ.toLp φ) ((hA_mem hu huc).toLp (A u)) ^ 2 < Real.sqrt ε ^ 2 :=
        pow_lt_pow_left₀ hy_dist dist_nonneg two_ne_zero
    _ = ε := Real.sq_sqrt hε.le

end SmoothDensity

end PaperLib.MeasureTheory
