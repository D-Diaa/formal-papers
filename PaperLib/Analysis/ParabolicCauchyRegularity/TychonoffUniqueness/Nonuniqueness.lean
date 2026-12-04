module

public import PaperLib.Analysis.ParabolicCauchyRegularity.TychonoffUniqueness.Uniqueness
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Viscous Heat-Kernel Uniqueness and Tychonoff Null-Solution Non-Uniqueness

Building on `PaperLib.Analysis.ParabolicCauchyRegularity.TychonoffUniqueness.Uniqueness` and
`TauCeti.Analysis.PDE.HeatKernel.CauchyPotential`, this module develops two complementary halves
of the parabolic Cauchy uniqueness theory for the viscous heat equation `∂ₜ w = ν Δ w` (`ν > 0`):

1. **Viscous heat kernel, Cauchy potential, and shifted-time Tychonoff uniqueness**: rescaling
   time by `ν` yields `viscousHeatKernel ν t x = TauCeti.heatKernel (ν * t) x` and
   `viscousHeatCauchyPotential ν g t x = TauCeti.heatCauchyPotential g (ν * t) x`. Any classical
   solution `w` of `∂ₜ w = ν Δ w` on `(t', T) × ℝⁿ`, continuous on `[t', T] × ℝⁿ`, with bounded
   initial datum `w(t', ·)` and Tychonoff growth on `[t', T] × ℝⁿ`, coincides with
   `viscousHeatCauchyPotential ν (w t') (t - t')`. Both scalar (`ℝ`-valued) and vector
   (`EuclideanSpace ℝ κ`-valued, e.g. `Fin 3`) forms are proved, plus the bounded-slab corollary.
2. **Tychonoff's classical smooth zero-initial-data non-uniqueness solutions**: starting from the
   flat Gevrey-2 profile `tychonoffFlatProfile t = exp (-(t ^ 2)⁻¹)` for `t > 0` (`0` for
   `t ≤ 0`), Cauchy's estimate in `ℂ` yields the uniform derivative bound
   `‖iteratedDeriv n tychonoffFlatProfile t‖ ≤ n! * √(n!) * 9 ^ n` for all `n : ℕ` and `t : ℝ`.
   The even and odd infinite-series solutions `tychonoffHeatSolEven` and `tychonoffHeatSolOdd` are
   jointly `C^∞` on `ℝ × ℝ`, vanish for `t ≤ t'`, solve `∂ₜ u = ν ∂ₓ² u` everywhere, satisfy
   `∂ₓ tychonoffHeatSolOdd = tychonoffHeatSolEven`, are non-trivial for every `t > t'`, and fail
   `HasTychonoffGrowthOn` on every slab `[t', T]` with `t' < T`.

## Main declarations

* `TauCeti.PDE.viscousHeatKernel`, `TauCeti.PDE.viscousHeatCauchyPotential`: viscous heat kernel
  and Cauchy potential for viscosity `ν`, with `_def`, positivity, unit mass, convolution formula,
  sup-norm contraction, joint continuity, spatial `C^∞` smoothing, exact PDE `∂ₜ u = ν • Δ u`, and
  `HasTychonoffGrowthOn`.
* `TauCeti.PDE.eq_viscousHeatCauchyPotential_of_hasTychonoffGrowthOn`,
  `TauCeti.PDE.eq_viscousHeatCauchyPotential_of_bddOn`,
  `TauCeti.PDE.vec_eq_viscousHeatCauchyPotential_of_hasTychonoffGrowthOn`: shifted-time viscous
  Tychonoff uniqueness identifying scalar and vector solutions with the viscous Cauchy potential.
* `TauCeti.PDE.tychonoffFlatProfile`, `TauCeti.PDE.contDiff_tychonoffFlatProfile`,
  `TauCeti.PDE.norm_iteratedDeriv_tychonoffFlatProfile_le`: the flat Gevrey-2 profile, its
  smoothness, and its uniform Cauchy derivative bound.
* `TauCeti.PDE.tychonoffHeatSolEven`, `TauCeti.PDE.tychonoffHeatSolOdd`: the classical even and
  odd 1D Tychonoff null-solution series, with vanishing on `t ≤ t'`, values at `x = 0`, spatial
  derivative relation `hasDerivAt_tychonoffHeatSolOdd_space`, joint `C^∞` smoothness, and exact
  1D viscous heat equations.
* `TauCeti.PDE.not_hasTychonoffGrowthOn_tychonoffHeatSolEven`,
  `TauCeti.PDE.not_hasTychonoffGrowthOn_tychonoffHeatSolOdd`: sharpness witnesses showing both
  Tychonoff null solutions violate quadratic-exponential growth on every positive-length slab.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Polynomial Real Set
open scoped Convolution ContDiff Nat Topology

/-! ### Part A: Viscous heat kernel, Cauchy potential, and Tychonoff uniqueness -/

section ViscousHeatKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **viscous heat kernel** for viscosity `ν` at time `t`:
`K_{ν, t}(x) = TauCeti.heatKernel (ν * t) x`. Meaningful for `0 < ν` and `0 < t`. -/
def viscousHeatKernel (ν t : ℝ) (x : E) : ℝ :=
  TauCeti.heatKernel (ν * t) x

/-- Defining formula for `viscousHeatKernel`. -/
theorem viscousHeatKernel_def (ν t : ℝ) (x : E) :
    viscousHeatKernel ν t x = TauCeti.heatKernel (ν * t) x := by rfl

@[simp, grind =]
theorem viscousHeatKernel_one (t : ℝ) (x : E) :
    viscousHeatKernel 1 t x = TauCeti.heatKernel t x := by
  simp [viscousHeatKernel_def]

@[simp, grind =]
theorem viscousHeatKernel_neg (ν t : ℝ) (x : E) :
    viscousHeatKernel ν t (-x) = viscousHeatKernel ν t x := by
  simp [viscousHeatKernel_def]

/-- Positivity of the viscous heat kernel for `0 < ν` and `0 < t`. -/
theorem viscousHeatKernel_pos {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : E) :
    0 < viscousHeatKernel ν t x :=
  TauCeti.heatKernel_pos (mul_pos hν ht) x

/-- Spatial smoothness (`C^k`) of the viscous heat kernel. -/
theorem contDiff_viscousHeatKernel (ν t : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (viscousHeatKernel ν t : E → ℝ) :=
  TauCeti.contDiff_heatKernel (ν * t)

variable [FiniteDimensional ℝ E]

/-- Exact viscous heat equation for `viscousHeatKernel`: `∂ₜ K_{ν, t} = ν Δ K_{ν, t}`. -/
theorem hasDerivAt_viscousHeatKernel {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : E) :
    HasDerivAt (fun s ↦ viscousHeatKernel ν s x)
      (ν * Δ (viscousHeatKernel ν t : E → ℝ) x) t := by
  have hslice : (viscousHeatKernel ν t : E → ℝ) = TauCeti.heatKernel (ν * t) :=
    funext fun y ↦ viscousHeatKernel_def ν t y
  have hfun : (fun s ↦ viscousHeatKernel ν s x) = (fun r ↦ TauCeti.heatKernel r x) ∘ (ν * ·) :=
    funext fun s ↦ viscousHeatKernel_def ν s x
  rw [hfun, hslice]
  have hlin : HasDerivAt (ν * ·) ν t := by simpa using (hasDerivAt_id t).const_mul ν
  simpa [smul_eq_mul] using (TauCeti.hasDerivAt_heatKernel (mul_pos hν ht) x).scomp t hlin

variable [MeasurableSpace E] [BorelSpace E]

/-- The viscous heat kernel has total mass `1` for `0 < ν` and `0 < t`. -/
theorem integral_viscousHeatKernel {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    ∫ x : E, viscousHeatKernel ν t x = 1 :=
  TauCeti.integral_heatKernel (mul_pos hν ht)

/-- Integrability of the viscous heat kernel for `0 < ν` and `0 < t`. -/
theorem integrable_viscousHeatKernel {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    Integrable (viscousHeatKernel ν t : E → ℝ) :=
  TauCeti.integrable_heatKernel (mul_pos hν ht)

end ViscousHeatKernel

section ViscousHeatCauchyPotential

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **viscous Cauchy heat potential** for viscosity `ν` and initial datum `g`:
`u(t, x) = TauCeti.heatCauchyPotential g (ν * t) x`. For `0 < ν` and `0 < t`, this is the
convolution `∫ y, viscousHeatKernel ν t (x - y) • g y`. -/
def viscousHeatCauchyPotential (ν : ℝ) (g : E → F) (t : ℝ) (x : E) : F :=
  TauCeti.heatCauchyPotential g (ν * t) x

/-- Defining formula for `viscousHeatCauchyPotential`. -/
theorem viscousHeatCauchyPotential_def (ν : ℝ) (g : E → F) (t : ℝ) (x : E) :
    viscousHeatCauchyPotential ν g t x = TauCeti.heatCauchyPotential g (ν * t) x := by rfl

@[simp, grind =]
theorem viscousHeatCauchyPotential_one (g : E → F) (t : ℝ) (x : E) :
    viscousHeatCauchyPotential 1 g t x = TauCeti.heatCauchyPotential g t x := by
  simp [viscousHeatCauchyPotential_def]

/-- For `ν ≥ 0` and `t ≤ 0` (with complete target `F`), the viscous Cauchy potential equals `g`. -/
theorem viscousHeatCauchyPotential_of_nonpos [CompleteSpace F] {ν t : ℝ} (hν : 0 ≤ ν)
    (ht : t ≤ 0) (g : E → F) (x : E) :
    viscousHeatCauchyPotential ν g t x = g x :=
  TauCeti.heatCauchyPotential_of_nonpos g (mul_nonpos_of_nonneg_of_nonpos hν ht) x

@[simp, grind =]
theorem viscousHeatCauchyPotential_zero [CompleteSpace F] (ν : ℝ) (g : E → F) (x : E) :
    viscousHeatCauchyPotential ν g 0 x = g x := by
  rw [viscousHeatCauchyPotential_def, mul_zero, TauCeti.heatCauchyPotential_zero]

@[simp, grind =]
theorem viscousHeatCauchyPotential_zero_fun (ν t : ℝ) (x : E) :
    viscousHeatCauchyPotential ν (0 : E → F) t x = 0 := by
  simp [viscousHeatCauchyPotential_def, TauCeti.heatCauchyPotential_def]

/-- For `0 < ν` and `0 < t`, the viscous Cauchy potential equals the convolution integral
`∫ y, viscousHeatKernel ν t (x - y) • g y`. -/
theorem viscousHeatCauchyPotential_eq_convolution {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (g : E → F) (x : E) :
    viscousHeatCauchyPotential ν g t x = ∫ y, viscousHeatKernel ν t (x - y) • g y := by
  rw [viscousHeatCauchyPotential_def, TauCeti.heatCauchyPotential_eq_convolution g (mul_pos hν ht),
    convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply]
  rw [← integral_sub_left_eq_self (fun y ↦ TauCeti.heatKernel (ν * t) y • g (x - y)) volume x]
  simp only [sub_sub_cancel, viscousHeatKernel_def]

/-- Sup-norm contraction: if `‖g y‖ ≤ M` everywhere, then
`‖viscousHeatCauchyPotential ν g t x‖ ≤ M`. -/
theorem norm_viscousHeatCauchyPotential_le {g : E → F} {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M)
    (ν t : ℝ) (x : E) : ‖viscousHeatCauchyPotential ν g t x‖ ≤ M :=
  TauCeti.norm_heatCauchyPotential_le hM (ν * t) x

/-- Joint continuity of `viscousHeatCauchyPotential` for bounded continuous data. -/
theorem continuous_viscousHeatCauchyPotential {g : E → F} {M : ℝ} (hg : Continuous g)
    (hM : ∀ y, ‖g y‖ ≤ M) (ν : ℝ) :
    Continuous fun z : ℝ × E ↦ viscousHeatCauchyPotential ν g z.1 z.2 :=
  (TauCeti.continuous_heatCauchyPotential hg hM).comp
    ((continuous_const.mul continuous_fst).prodMk continuous_snd)

/-- Spatial `C^∞` smoothing of `viscousHeatCauchyPotential` for measurable essentially bounded
data at positive viscosity and time. -/
theorem contDiff_viscousHeatCauchyPotential_of_aestronglyMeasurable {g : E → F} {M ν t : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (hg : AEStronglyMeasurable g) (hM : ∀ᵐ y, ‖g y‖ ≤ M) :
    ContDiff ℝ ∞ (viscousHeatCauchyPotential ν g t) := by
  let _ := hg
  have hfun : viscousHeatCauchyPotential ν g t = TauCeti.heatCauchyPotential g (ν * t) :=
    funext fun _ ↦ viscousHeatCauchyPotential_def _ _ _ _
  rw [hfun, TauCeti.heatCauchyPotential_eq_convolution_fun g (mul_pos hν ht)]
  exact TauCeti.contDiff_heatKernel_convolution (mul_pos hν ht) hM

/-- Spatial `C^∞` smoothing of `viscousHeatCauchyPotential` for bounded continuous data at
positive viscosity and time. -/
theorem contDiff_viscousHeatCauchyPotential {g : E → F} {M ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (hg : Continuous g) (hM : ∀ y, ‖g y‖ ≤ M) :
    ContDiff ℝ ∞ (viscousHeatCauchyPotential ν g t) :=
  contDiff_viscousHeatCauchyPotential_of_aestronglyMeasurable hν ht hg.aestronglyMeasurable
    (ae_of_all _ hM)

/-- Exact viscous heat equation `∂ₜ u = ν • Δ u` for measurable essentially bounded data at
positive viscosity and time. -/
theorem hasDerivAt_viscousHeatCauchyPotential_of_aestronglyMeasurable [CompleteSpace F]
    {g : E → F} {M ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (hg : AEStronglyMeasurable g)
    (hM : ∀ᵐ y, ‖g y‖ ≤ M) (x : E) :
    HasDerivAt (fun s ↦ viscousHeatCauchyPotential ν g s x)
      (ν • Δ (viscousHeatCauchyPotential ν g t) x) t := by
  let _ := hg
  have hslice : viscousHeatCauchyPotential ν g t = TauCeti.heatCauchyPotential g (ν * t) :=
    funext fun _ ↦ viscousHeatCauchyPotential_def _ _ _ _
  have hfun : (fun s ↦ viscousHeatCauchyPotential ν g s x) =
      (fun r ↦ TauCeti.heatCauchyPotential g r x) ∘ (ν * ·) :=
    funext fun s ↦ viscousHeatCauchyPotential_def ν g s x
  rw [hfun, hslice]
  have hlin : HasDerivAt (ν * ·) ν t := by simpa using (hasDerivAt_id t).const_mul ν
  exact (TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le hM (mul_pos hν ht) x)
    |>.scomp t hlin

/-- Exact viscous heat equation `∂ₜ u = ν • Δ u` for bounded continuous data at positive viscosity
and time. -/
theorem hasDerivAt_viscousHeatCauchyPotential [CompleteSpace F] {g : E → F} {M ν t : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (hg : Continuous g) (hM : ∀ y, ‖g y‖ ≤ M) (x : E) :
    HasDerivAt (fun s ↦ viscousHeatCauchyPotential ν g s x)
      (ν • Δ (viscousHeatCauchyPotential ν g t) x) t :=
  hasDerivAt_viscousHeatCauchyPotential_of_aestronglyMeasurable hν ht hg.aestronglyMeasurable
    (ae_of_all _ hM) x

/-- A continuous linear map commutes with the viscous Cauchy heat potential of bounded continuous
data. -/
theorem map_viscousHeatCauchyPotential {G : Type*} [CompleteSpace F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] (L : F →L[ℝ] G) {g : E → F} {M : ℝ} (hg : Continuous g)
    (hM : ∀ y, ‖g y‖ ≤ M) (ν t : ℝ) (x : E) :
    L (viscousHeatCauchyPotential ν g t x) =
      viscousHeatCauchyPotential ν (fun y ↦ L (g y)) t x := by
  rw [viscousHeatCauchyPotential_def, viscousHeatCauchyPotential_def,
    TauCeti.heatCauchyPotential_def, TauCeti.heatCauchyPotential_def,
    ← L.integral_comp_comm (TauCeti.integrable_heatKernel_one_smul_sub_smul_of_norm_le hg hM x _)]
  simp only [map_smul]

end ViscousHeatCauchyPotential

section ViscousTychonoffUniqueness

variable {ι : Type*} [Fintype ι]

/-- Any real-valued viscous Cauchy potential of a bounded datum satisfies `HasTychonoffGrowthOn`
on every horizon `T`. -/
theorem hasTychonoffGrowthOn_viscousHeatCauchyPotential {g : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hM : ∀ y, |g y| ≤ M) (ν T : ℝ) :
    HasTychonoffGrowthOn (viscousHeatCauchyPotential ν g) T := by
  rw [hasTychonoffGrowthOn_iff]
  refine ⟨max M 0, le_max_right M 0, 0, le_rfl, fun t _ x ↦ ?_⟩
  simp only [zero_mul, Real.exp_zero, mul_one]
  have hb := norm_viscousHeatCauchyPotential_le (g := g) (M := M)
    (fun y ↦ (Real.norm_eq_abs (g y)).trans_le (hM y)) ν t x
  exact ((Real.norm_eq_abs _).symm.trans_le hb).trans (le_max_left M 0)

/-- **Shifted-time viscous Tychonoff uniqueness (scalar).** If `w` is continuous on
`[t', T] × ℝⁿ`, satisfies two-sided Tychonoff growth in shifted time on `[0, T - t']`, solves
`∂ₜ w = ν Δ w` (`ν > 0`) classically on `(t', T) × ℝⁿ`, and has bounded initial slice `w t'`,
then `w t x = viscousHeatCauchyPotential ν (w t') (t - t') x` for all `t ∈ [t', T]` and `x`. -/
theorem eq_viscousHeatCauchyPotential_of_hasTychonoffGrowthOn {ν t' T : ℝ} (hν : 0 < ν)
    {w : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hcont : ContinuousOn (Function.uncurry w) (Icc t' T ×ˢ univ))
    (hgrowth : HasTychonoffGrowthOn (fun s x ↦ w (t' + s) x) (T - t'))
    (hcd : ∀ t ∈ Ioo t' T, ∀ x, ContDiffAt ℝ 2 (w t) x)
    (hdiff : ∀ t ∈ Ioo t' T, ∀ x, DifferentiableAt ℝ (fun s ↦ w s x) t)
    (hheat : ∀ t ∈ Ioo t' T, ∀ x, deriv (fun s ↦ w s x) t = ν * Δ (w t) x)
    (hbdd : ∃ M, ∀ x, |w t' x| ≤ M) :
    ∀ t ∈ Icc t' T, ∀ x, w t x = viscousHeatCauchyPotential ν (w t') (t - t') x := by
  intro t ht x
  rcases lt_trichotomy T t' with hlt | rfl | hgt
  · linarith [ht.1, ht.2]
  · obtain rfl : t = T := le_antisymm ht.2 ht.1; simp
  obtain ⟨M, hM⟩ := hbdd
  have hwt'_cont : Continuous (w t') :=
    hcont.comp_continuous (continuous_const.prodMk continuous_id)
      fun y ↦ ⟨⟨le_rfl, hgt.le⟩, mem_univ y⟩
  have hM' : ∀ y, ‖w t' y‖ ≤ M := fun y ↦ by simpa [Real.norm_eq_abs] using hM y
  set S : ℝ := ν * (T - t')
  set u : ℝ → EuclideanSpace ℝ ι → ℝ := fun τ y ↦ w (t' + τ / ν) y
  set v : ℝ → EuclideanSpace ℝ ι → ℝ := TauCeti.heatCauchyPotential (w t')
  have hmem_Icc : ∀ ⦃τ⦄, τ ∈ Icc 0 S → t' + τ / ν ∈ Icc t' T := fun τ hτ ↦
    ⟨by linarith [div_nonneg hτ.1 hν.le],
      by linarith [(div_le_iff₀ hν).mpr (by simpa [S, mul_comm] using hτ.2)]⟩
  have hmem_Ioo : ∀ ⦃τ⦄, τ ∈ Ioo 0 S → t' + τ / ν ∈ Ioo t' T := fun τ hτ ↦
    ⟨by linarith [div_pos hτ.1 hν],
      by linarith [(div_lt_iff₀ hν).mpr (by simpa [S, mul_comm] using hτ.2)]⟩
  have hucont : ContinuousOn (Function.uncurry u) (Icc 0 S ×ˢ univ) :=
    hcont.comp (f := fun p : ℝ × EuclideanSpace ℝ ι ↦ (t' + p.1 / ν, p.2))
      (by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ ι ↦ (t' + p.1 / ν, p.2)).continuousOn
      (fun p hp ↦ ⟨hmem_Icc hp.1, mem_univ _⟩)
  have hvcont : ContinuousOn (Function.uncurry v) (Icc 0 S ×ˢ univ) :=
    (TauCeti.continuous_heatCauchyPotential hwt'_cont hM').continuousOn
  have hu_growth : HasTychonoffGrowthOn u S := by
    obtain ⟨M₀, hM₀, A, hA, hub⟩ := hasTychonoffGrowthOn_iff.mp hgrowth
    refine hasTychonoffGrowthOn_iff.mpr ⟨M₀, hM₀, A, hA, fun τ hτ y ↦ ?_⟩
    exact hub ⟨div_nonneg hτ.1 hν.le, (div_le_iff₀ hν).mpr (by simpa [S, mul_comm] using hτ.2)⟩ y
  have hv_eq : v = viscousHeatCauchyPotential 1 (w t') :=
    funext fun τ ↦ funext fun y ↦ (viscousHeatCauchyPotential_one (w t') τ y).symm
  have hv_growth : HasTychonoffGrowthOn v S :=
    hv_eq ▸ hasTychonoffGrowthOn_viscousHeatCauchyPotential hM 1 S
  have hudiff_deriv : ∀ τ ∈ Ioo 0 S, ∀ y,
      HasDerivAt (fun r ↦ u r y) (Δ (u τ) y) τ := fun τ hτ y ↦ by
    have h1 : HasDerivAt (fun r ↦ t' + r / ν) (1 / ν) τ := by
      simpa using ((hasDerivAt_id τ).div_const ν).const_add t'
    have h2 : HasDerivAt (fun s ↦ w s y) (ν * Δ (w (t' + τ / ν)) y) (t' + τ / ν) := by
      rw [← hheat (t' + τ / ν) (hmem_Ioo hτ) y]
      exact (hdiff (t' + τ / ν) (hmem_Ioo hτ) y).hasDerivAt
    refine (h2.comp τ h1).congr_deriv ?_
    change ν * Δ (u τ) y * (1 / ν) = Δ (u τ) y
    field_simp [hν.ne']
  have hvdiff_deriv : ∀ τ ∈ Ioo 0 S, ∀ y, HasDerivAt (fun r ↦ v r y) (Δ (v τ) y) τ :=
    fun τ hτ y ↦ TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le (ae_of_all _ hM') hτ.1 y
  have heq := eq_of_deriv_eq_laplacian_of_hasTychonoffGrowthOn hucont hvcont hu_growth hv_growth
    (fun τ hτ y ↦ hcd (t' + τ / ν) (hmem_Ioo hτ) y)
    (fun τ hτ y ↦ by
      have hs : ContDiff ℝ ∞ (v τ) := by
        rw [hv_eq]; exact contDiff_viscousHeatCauchyPotential zero_lt_one hτ.1 hwt'_cont hM'
      exact (hs.of_le (by simp)).contDiffAt)
    (fun τ hτ y ↦ (hudiff_deriv τ hτ y).differentiableAt)
    (fun τ hτ y ↦ (hvdiff_deriv τ hτ y).differentiableAt)
    (fun τ hτ y ↦ (hudiff_deriv τ hτ y).deriv)
    (fun τ hτ y ↦ (hvdiff_deriv τ hτ y).deriv)
    (fun y ↦ by simp [u, v])
  have hτ : ν * (t - t') ∈ Icc 0 S :=
    ⟨mul_nonneg hν.le (sub_nonneg.mpr ht.1),
      mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 t') hν.le⟩
  have ht_eq : t' + ν * (t - t') / ν = t := by field_simp [hν.ne']; ring
  simpa [u, v, ht_eq, viscousHeatCauchyPotential_def] using heq hτ x

/-- **Bounded-slab corollary of viscous Tychonoff uniqueness.** If `w` is uniformly bounded on
`[t', T] × ℝⁿ` and solves `∂ₜ w = ν Δ w` classically on `(t', T) × ℝⁿ`, then `w` equals the
viscous Cauchy potential of `w(t', ·)`. -/
theorem eq_viscousHeatCauchyPotential_of_bddOn {ν t' T M : ℝ} (hν : 0 < ν)
    {w : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hcont : ContinuousOn (Function.uncurry w) (Icc t' T ×ˢ univ))
    (hbdd : ∀ t ∈ Icc t' T, ∀ x, |w t x| ≤ M)
    (hcd : ∀ t ∈ Ioo t' T, ∀ x, ContDiffAt ℝ 2 (w t) x)
    (hdiff : ∀ t ∈ Ioo t' T, ∀ x, DifferentiableAt ℝ (fun s ↦ w s x) t)
    (hheat : ∀ t ∈ Ioo t' T, ∀ x, deriv (fun s ↦ w s x) t = ν * Δ (w t) x) :
    ∀ t ∈ Icc t' T, ∀ x, w t x = viscousHeatCauchyPotential ν (w t') (t - t') x := by
  intro t ht x
  have hgrowth : HasTychonoffGrowthOn (fun s y ↦ w (t' + s) y) (T - t') := by
    refine hasTychonoffGrowthOn_iff.mpr ⟨max M 0, le_max_right M 0, 0, le_rfl, fun s hs y ↦ ?_⟩
    simp only [zero_mul, Real.exp_zero, mul_one]
    exact (hbdd (t' + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ y).trans (le_max_left M 0)
  exact eq_viscousHeatCauchyPotential_of_hasTychonoffGrowthOn hν hcont hgrowth hcd hdiff hheat
    ⟨M, fun y ↦ hbdd t' ⟨le_rfl, ht.1.trans ht.2⟩ y⟩ t ht x

/-- **Coordinatewise vector-valued viscous Tychonoff uniqueness** on `EuclideanSpace ℝ κ` (in
particular `EuclideanSpace ℝ (Fin d)`, including `Fin 3`). -/
theorem vec_eq_viscousHeatCauchyPotential_of_hasTychonoffGrowthOn {κ : Type*} [Fintype κ]
    {ν t' T : ℝ} (hν : 0 < ν) {w : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hcont : ContinuousOn (Function.uncurry w) (Icc t' T ×ˢ univ))
    (hgrowth : HasTychonoffGrowthOn (fun s x ↦ ‖w (t' + s) x‖) (T - t'))
    (hcd : ∀ t ∈ Ioo t' T, ∀ x, ContDiffAt ℝ 2 (w t) x)
    (hdiff : ∀ t ∈ Ioo t' T, ∀ x, DifferentiableAt ℝ (fun s ↦ w s x) t)
    (hheat : ∀ t ∈ Ioo t' T, ∀ x, deriv (fun s ↦ w s x) t = ν • Δ (w t) x)
    (hbdd : ∃ M, ∀ x, ‖w t' x‖ ≤ M) :
    ∀ t ∈ Icc t' T, ∀ x, w t x = viscousHeatCauchyPotential ν (w t') (t - t') x := by
  intro t ht x
  rcases lt_trichotomy T t' with hlt | rfl | hgt
  · linarith [ht.1, ht.2]
  · obtain rfl : t = T := le_antisymm ht.2 ht.1; simp
  obtain ⟨M, hM⟩ := hbdd
  have hwt'_cont : Continuous (w t') :=
    hcont.comp_continuous (continuous_const.prodMk continuous_id)
      fun y ↦ ⟨⟨le_rfl, hgt.le⟩, mem_univ y⟩
  ext k
  set L : EuclideanSpace ℝ κ →L[ℝ] ℝ := EuclideanSpace.proj k
  have hLcont : ContinuousOn (Function.uncurry fun s y ↦ L (w s y)) (Icc t' T ×ˢ univ) :=
    L.continuous.comp_continuousOn hcont
  have hproj_growth : HasTychonoffGrowthOn (fun s y ↦ L (w (t' + s) y)) (T - t') := by
    obtain ⟨M₀, hM₀, A, hA, hub⟩ := hasTychonoffGrowthOn_iff.mp hgrowth
    refine hasTychonoffGrowthOn_iff.mpr ⟨M₀, hM₀, A, hA, fun s hs y ↦ ?_⟩
    exact (PiLp.norm_apply_le (w (t' + s) y) k).trans (by simpa [abs_norm] using hub hs y)
  have hcoord := eq_viscousHeatCauchyPotential_of_hasTychonoffGrowthOn (w := fun s y ↦ L (w s y))
    hν hLcont hproj_growth
    (fun s hs y ↦ L.contDiff.contDiffAt.comp y (hcd s hs y))
    (fun s hs y ↦ (L.hasFDerivAt.comp_hasDerivAt s (hdiff s hs y).hasDerivAt).differentiableAt)
    (fun s hs y ↦ by
      have hd : deriv (fun r ↦ L (w r y)) s = L (deriv (fun r ↦ w r y) s) :=
        (L.hasFDerivAt.comp_hasDerivAt s (hdiff s hs y).hasDerivAt).deriv
      have hLΔ : Δ (fun z ↦ L (w s z)) y = L (Δ (w s) y) :=
        (hcd s hs y).laplacian_CLM_comp_left (l := L)
      rw [hd, hheat s hs y, map_smul, smul_eq_mul, ← hLΔ])
    ⟨M, fun y ↦ (PiLp.norm_apply_le (w t' y) k).trans (hM y)⟩ t ht x
  simpa [L] using hcoord.trans (map_viscousHeatCauchyPotential L hwt'_cont hM ν (t - t') x).symm

end ViscousTychonoffUniqueness

/-! ### Part B: Tychonoff's flat Gevrey-2 profile and Cauchy estimate -/

section TychonoffFlatProfile

/-- The classical flat Gevrey-2 profile `g(t) = exp (-(t ^ 2)⁻¹)` for `t > 0` and `0` for `t ≤ 0`.
It is `C^∞` on `ℝ`, vanishes identically on `(-∞, 0]`, and satisfies
`‖g⁽ⁿ⁾(t)‖ ≤ n! * √(n!) * 9 ^ n` uniformly for all `n : ℕ` and `t : ℝ`. -/
def tychonoffFlatProfile (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else Real.exp (-(t ^ 2)⁻¹)

/-- Defining formula for `tychonoffFlatProfile`. -/
theorem tychonoffFlatProfile_def (t : ℝ) :
    tychonoffFlatProfile t = if t ≤ 0 then 0 else Real.exp (-(t ^ 2)⁻¹) := by rfl

/-- `tychonoffFlatProfile` vanishes on `(-∞, 0]`. -/
theorem tychonoffFlatProfile_of_nonpos {t : ℝ} (ht : t ≤ 0) : tychonoffFlatProfile t = 0 := by
  simp [tychonoffFlatProfile_def, ht]

@[simp, grind =]
theorem tychonoffFlatProfile_zero : tychonoffFlatProfile 0 = 0 :=
  tychonoffFlatProfile_of_nonpos le_rfl

/-- Formula for `tychonoffFlatProfile` on `(0, ∞)`. -/
theorem tychonoffFlatProfile_of_pos {t : ℝ} (ht : 0 < t) :
    tychonoffFlatProfile t = Real.exp (-(t ^ 2)⁻¹) := by
  simp [tychonoffFlatProfile_def, not_le.mpr ht]

/-- Positivity of `tychonoffFlatProfile` on `(0, ∞)`. -/
theorem tychonoffFlatProfile_pos {t : ℝ} (ht : 0 < t) : 0 < tychonoffFlatProfile t := by
  rw [tychonoffFlatProfile_of_pos ht]; exact Real.exp_pos _

/-- Nonnegativity of `tychonoffFlatProfile` everywhere on `ℝ`. -/
theorem tychonoffFlatProfile_nonneg (t : ℝ) : 0 ≤ tychonoffFlatProfile t := by
  rcases le_or_gt t 0 with ht | ht
  · simp [tychonoffFlatProfile_of_nonpos ht]
  · exact (tychonoffFlatProfile_pos ht).le

@[simp, grind =]
theorem tychonoffFlatProfile_eq_zero_iff {t : ℝ} : tychonoffFlatProfile t = 0 ↔ t ≤ 0 :=
  ⟨fun h ↦ not_lt.mp fun hpos ↦ (tychonoffFlatProfile_pos hpos).ne' h,
    tychonoffFlatProfile_of_nonpos⟩

private theorem tendsto_polynomial_inv_mul_tychonoffFlatProfile_zero (p : ℝ[X]) :
    Tendsto (fun t ↦ p.eval t⁻¹ * tychonoffFlatProfile t) (𝓝 0) (𝓝 0) := by
  simp only [tychonoffFlatProfile_def, mul_ite, mul_zero]
  refine tendsto_const_nhds.if ?_
  simp only [not_le]
  have hexp : Tendsto (fun t : ℝ ↦ |p.eval t⁻¹ / Real.exp t⁻¹|) (𝓝[>] 0) (𝓝 0) := by
    simpa using (p.tendsto_div_exp_atTop.comp tendsto_inv_nhdsGT_zero).abs
  refine squeeze_zero_norm' ?_ hexp
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (inv_anti₀ (pow_pos ht.1 2) (by nlinarith [ht.1, ht.2]))))
    (abs_nonneg _)

private theorem hasDerivAt_polynomial_inv_mul_tychonoffFlatProfile (p : ℝ[X]) (t : ℝ) :
    HasDerivAt (fun x ↦ p.eval x⁻¹ * tychonoffFlatProfile x)
      ((2 * X ^ 3 * p - X ^ 2 * derivative (R := ℝ) p).eval t⁻¹ * tychonoffFlatProfile t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [tychonoffFlatProfile_of_nonpos ht.le, mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with y hy
    rw [tychonoffFlatProfile_of_nonpos hy.le, mul_zero]
  · rw [tychonoffFlatProfile_zero, mul_zero, hasDerivAt_iff_tendsto_slope]
    refine ((tendsto_polynomial_inv_mul_tychonoffFlatProfile_zero (X * p)).mono_left
      inf_le_left).congr fun x ↦ ?_
    simp only [slope_def_field, eval_mul, eval_X, tychonoffFlatProfile_zero, mul_zero, sub_zero,
      div_eq_mul_inv]; ring
  · have hp : HasDerivAt (fun x ↦ p.eval x⁻¹)
        ((derivative (R := ℝ) p).eval t⁻¹ * -(t ^ 2)⁻¹) t :=
      (p.hasDerivAt t⁻¹).comp t (hasDerivAt_inv ht.ne')
    have hsq : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)⁻¹) (2 * t⁻¹ ^ 3) t := by
      refine ((by simpa using hasDerivAt_pow 2 t : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t).inv
        (pow_ne_zero 2 ht.ne')).neg.congr_deriv ?_
      field_simp [ht.ne']
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2)⁻¹))
        (Real.exp (-(t ^ 2)⁻¹) * (2 * t⁻¹ ^ 3)) t := by simpa [mul_comm] using hsq.exp
    refine ((hp.fun_mul hexp).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds ht] with y hy
      rw [tychonoffFlatProfile_of_pos hy]
    · rw [tychonoffFlatProfile_of_pos ht]
      simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
      field_simp [ht.ne']; ring

private theorem contDiff_polynomial_inv_mul_tychonoffFlatProfile {n : ℕ∞} (p : ℝ[X]) :
    ContDiff ℝ n (fun x ↦ p.eval x⁻¹ * tychonoffFlatProfile x) := by
  refine contDiff_all_iff_nat.mpr (fun m ↦ ?_) n
  induction m generalizing p with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_polynomial_inv_mul_tychonoffFlatProfile p x).continuousAt)
  | succ m ihm =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
    refine contDiff_succ_iff_deriv.mpr
      ⟨fun x ↦ (hasDerivAt_polynomial_inv_mul_tychonoffFlatProfile p x).differentiableAt,
        by simp, ?_⟩
    convert ihm (2 * X ^ 3 * p - X ^ 2 * derivative (R := ℝ) p) using 2
    exact (hasDerivAt_polynomial_inv_mul_tychonoffFlatProfile p _).deriv

private theorem exists_poly_iteratedDeriv_tychonoffFlatProfile (n : ℕ) :
    ∃ p : ℝ[X], iteratedDeriv n tychonoffFlatProfile =
      fun x ↦ p.eval x⁻¹ * tychonoffFlatProfile x := by
  induction n with
  | zero => exact ⟨1, funext fun x ↦ by simp⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨2 * X ^ 3 * p - X ^ 2 * derivative (R := ℝ) p, funext fun x ↦ ?_⟩
    rw [iteratedDeriv_succ, hp]
    exact (hasDerivAt_polynomial_inv_mul_tychonoffFlatProfile p x).deriv

/-- `tychonoffFlatProfile` is infinitely smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_tychonoffFlatProfile : ContDiff ℝ ∞ tychonoffFlatProfile := by
  simpa using contDiff_polynomial_inv_mul_tychonoffFlatProfile (n := (⊤ : ℕ∞)) 1

/-- Every iterated derivative of `tychonoffFlatProfile` is `C^∞` on `ℝ`. -/
private theorem contDiff_iteratedDeriv_tychonoffFlatProfile (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n tychonoffFlatProfile) := by
  obtain ⟨p, hp⟩ := exists_poly_iteratedDeriv_tychonoffFlatProfile n
  rw [hp]
  exact contDiff_polynomial_inv_mul_tychonoffFlatProfile (n := (⊤ : ℕ∞)) p

/-- Every derivative of `tychonoffFlatProfile` vanishes identically on `(-∞, 0]`. -/
theorem iteratedDeriv_tychonoffFlatProfile_of_nonpos (n : ℕ) {t : ℝ} (ht : t ≤ 0) :
    iteratedDeriv n tychonoffFlatProfile t = 0 := by
  obtain ⟨p, hp⟩ := exists_poly_iteratedDeriv_tychonoffFlatProfile n
  rw [hp]; dsimp only; rw [tychonoffFlatProfile_of_nonpos ht, mul_zero]

private theorem complex_ofReal_iteratedDeriv_eq {f : ℂ → ℂ} {g : ℝ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : DifferentiableOn ℂ f s)
    (hfg : ∀ r : ℝ, (r : ℂ) ∈ s → (g r : ℂ) = f r) (n : ℕ) :
    ∀ r : ℝ, (r : ℂ) ∈ s → ((iteratedDeriv n g r : ℝ) : ℂ) = iteratedDeriv n f r := by
  have hdiff_on : ∀ m, DifferentiableOn ℂ (iteratedDeriv m f) s := by
    intro m; induction m with
    | zero => simpa using hf
    | succ m ihm => simpa [iteratedDeriv_succ] using ihm.deriv hs
  induction n with
  | zero => intro r hr; simpa using hfg r hr
  | succ n ih =>
    intro r hr
    have hdiff_f : DifferentiableAt ℂ (iteratedDeriv n f) r :=
      (hdiff_on n).differentiableAt (hs.mem_nhds hr)
    have hreal : HasDerivAt (fun x : ℝ ↦ iteratedDeriv n f x) (iteratedDeriv (n + 1) f r) r := by
      rw [iteratedDeriv_succ]; exact hdiff_f.hasDerivAt.comp_ofReal
    have hev : (fun x : ℝ ↦ ((iteratedDeriv n g x : ℝ) : ℂ)) =ᶠ[𝓝 r]
        fun x : ℝ ↦ iteratedDeriv n f x := by
      filter_upwards [Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (hs.mem_nhds hr)]
        with x hx using ih x hx
    have hderiv_c : HasDerivAt (fun x : ℝ ↦ ((iteratedDeriv n g x : ℝ) : ℂ))
        (iteratedDeriv (n + 1) f r) r := hreal.congr_of_eventuallyEq hev
    have hderiv_r : HasDerivAt (iteratedDeriv n g) (iteratedDeriv (n + 1) f r).re r :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hderiv_c).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hzero_im : (iteratedDeriv (n + 1) f r).im = 0 := by
      have him : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (iteratedDeriv (n + 1) f r).im r :=
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hderiv_c).congr_of_eventuallyEq
          (Eventually.of_forall fun x ↦ by simp)
      exact him.unique (hasDerivAt_const r 0)
    rw [iteratedDeriv_succ, hderiv_r.deriv]
    exact Complex.ext rfl (by simp [hzero_im])

/-- Pointwise Cauchy bound for derivatives of `tychonoffFlatProfile` at `t > 0`:
`‖iteratedDeriv n tychonoffFlatProfile t‖ ≤ n! * (2 / t) ^ n * exp (-4 / (81 * t ^ 2))`. -/
theorem norm_iteratedDeriv_tychonoffFlatProfile_le_of_pos (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖iteratedDeriv n tychonoffFlatProfile t‖ ≤
      (n.factorial : ℝ) * (2 / t) ^ n * Real.exp (-4 / (81 * t ^ 2)) := by
  let f : ℂ → ℂ := fun z ↦ Complex.exp (-(z ^ 2)⁻¹)
  let U : Set ℂ := {z : ℂ | z ≠ 0}
  have hf_diff : DifferentiableOn ℂ f U := fun z hz ↦
    (((differentiableAt_id.pow 2).inv (pow_ne_zero 2 hz)).neg.cexp).differentiableWithinAt
  have hball_sub : closedBall (t : ℂ) (t / 2) ⊆ U := fun z hz h0 ↦ by
    rw [h0, mem_closedBall, dist_zero_left, Complex.norm_real, Real.norm_of_nonneg ht.le] at hz
    linarith
  have hf_dc : DiffContOnCl ℂ f (ball (t : ℂ) (t / 2)) :=
    (hf_diff.mono (closure_ball_subset_closedBall.trans hball_sub)).diffContOnCl
  have hbound : ∀ z ∈ sphere (t : ℂ) (t / 2), ‖f z‖ ≤ Real.exp (-4 / (81 * t ^ 2)) := by
    intro z hz
    have hdist : ‖z - (t : ℂ)‖ = t / 2 := mem_sphere_iff_norm.mp hz
    have hsq_dist : (z.re - t) ^ 2 + z.im ^ 2 = t ^ 2 / 4 := by
      have h1 : Complex.normSq (z - (t : ℂ)) = ‖z - (t : ℂ)‖ ^ 2 := Complex.normSq_eq_norm_sq _
      rw [hdist] at h1
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
        Complex.ofReal_im, sub_zero] at h1
      nlinarith
    have hdiff_re : t ^ 2 / 4 ≤ z.re ^ 2 - z.im ^ 2 := by
      have : 0 ≤ 2 * (z.re - t / 2) ^ 2 := by positivity
      nlinarith
    have hnorm_le : ‖z‖ ≤ 3 * t / 2 := by
      have htri := norm_le_insert' z (t : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg ht.le] at htri; linarith
    have hnormSq_pos : 0 < Complex.normSq z :=
      Complex.normSq_pos.mpr (hball_sub (sphere_subset_closedBall hz))
    have hnormSq_le : Complex.normSq z ≤ 9 * t ^ 2 / 4 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    rw [Complex.neg_re, Complex.inv_re, show (z ^ 2).re = z.re ^ 2 - z.im ^ 2 by
      simp [sq, Complex.mul_re], map_pow, Complex.normSq_eq_norm_sq, neg_div]
    have hden_pos : 0 < (‖z‖ ^ 2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]; exact pow_pos hnormSq_pos 2
    have hden_le : (‖z‖ ^ 2) ^ 2 ≤ (9 * t ^ 2 / 4) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]; exact pow_le_pow_left₀ hnormSq_pos.le hnormSq_le 2
    have hfrac : 4 / (81 * t ^ 2) ≤ (z.re ^ 2 - z.im ^ 2) / (‖z‖ ^ 2) ^ 2 := by
      calc 4 / (81 * t ^ 2) = (t ^ 2 / 4) / (9 * t ^ 2 / 4) ^ 2 := by field_simp [ht.ne']; ring
        _ ≤ (t ^ 2 / 4) / (‖z‖ ^ 2) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
        _ ≤ (z.re ^ 2 - z.im ^ 2) / (‖z‖ ^ 2) ^ 2 :=
            div_le_div_of_nonneg_right hdiff_re hden_pos.le
    linarith
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (half_pos ht)
    hf_dc hbound
  have hreal_eq : ((iteratedDeriv n tychonoffFlatProfile t : ℝ) : ℂ) = iteratedDeriv n f t := by
    let V : Set ℂ := {z : ℂ | 0 < z.re}
    have hV : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
    have hVU : V ⊆ U := fun z hz h0 ↦ by
      have hz' : 0 < z.re := hz
      rw [h0] at hz'; simp at hz'
    exact complex_ofReal_iteratedDeriv_eq hV (hf_diff.mono hVU)
      (fun r hr ↦ by
        rw [tychonoffFlatProfile_of_pos (by simpa [V] using hr)]
        simp [f, Complex.ofReal_exp])
      n t (by simpa [V] using ht)
  rw [show ‖iteratedDeriv n tychonoffFlatProfile t‖ = ‖iteratedDeriv n f t‖ by
    rw [← hreal_eq, Complex.norm_real]]
  refine hcauchy.trans_eq ?_
  rw [div_pow, div_pow, div_div_eq_mul_div]; field_simp [ht.ne']

/-- **Uniform Gevrey-2 Cauchy derivative bound**: for ALL `n : ℕ` and ALL `t : ℝ`,
`‖iteratedDeriv n tychonoffFlatProfile t‖ ≤ n! * √(n!) * 9 ^ n`. -/
theorem norm_iteratedDeriv_tychonoffFlatProfile_le (n : ℕ) (t : ℝ) :
    ‖iteratedDeriv n tychonoffFlatProfile t‖ ≤
      (n.factorial : ℝ) * Real.sqrt (n.factorial : ℝ) * 9 ^ n := by
  rcases le_or_gt t 0 with ht | ht
  · rw [iteratedDeriv_tychonoffFlatProfile_of_nonpos n ht, norm_zero]; positivity
  refine (norm_iteratedDeriv_tychonoffFlatProfile_le_of_pos n ht).trans ?_
  rw [mul_assoc (n.factorial : ℝ) ((2 / t) ^ n), mul_assoc (n.factorial : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine le_of_sq_le_sq ?_ (by positivity)
  have hu : 0 ≤ 8 / (81 * t ^ 2) := by positivity
  have hexp_bound : (8 / (81 * t ^ 2)) ^ n * Real.exp (-(8 / (81 * t ^ 2))) ≤
      (n.factorial : ℝ) := by
    have hpow := Real.pow_div_factorial_le_exp (8 / (81 * t ^ 2)) hu n
    have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have h1 : (8 / (81 * t ^ 2)) ^ n ≤ Real.exp (8 / (81 * t ^ 2)) * (n.factorial : ℝ) := by
      rwa [div_le_iff₀ hfac] at hpow
    calc (8 / (81 * t ^ 2)) ^ n * Real.exp (-(8 / (81 * t ^ 2)))
        ≤ Real.exp (8 / (81 * t ^ 2)) * (n.factorial : ℝ) * Real.exp (-(8 / (81 * t ^ 2))) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (n.factorial : ℝ) * (Real.exp (8 / (81 * t ^ 2)) * Real.exp (-(8 / (81 * t ^ 2)))) := by
          ring
      _ = (n.factorial : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  calc ((2 / t) ^ n * Real.exp (-4 / (81 * t ^ 2))) ^ 2
      = ((2 / t) ^ 2) ^ n * (Real.exp (-4 / (81 * t ^ 2))) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
    _ = (4 / t ^ 2) ^ n * Real.exp (-(8 / (81 * t ^ 2))) := by
        rw [show (Real.exp (-4 / (81 * t ^ 2))) ^ 2 = Real.exp (-(8 / (81 * t ^ 2))) by
          rw [sq, ← Real.exp_add]; congr 1; ring, div_pow]; norm_num
    _ = (81 / 2 : ℝ) ^ n * ((8 / (81 * t ^ 2)) ^ n * Real.exp (-(8 / (81 * t ^ 2)))) := by
        rw [show (4 / t ^ 2 : ℝ) = (81 / 2) * (8 / (81 * t ^ 2)) by field_simp [ht.ne']; ring,
          mul_pow, mul_assoc]
    _ ≤ (81 : ℝ) ^ n * (n.factorial : ℝ) :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) n) hexp_bound (by positivity)
          (by positivity)
    _ = (Real.sqrt (n.factorial : ℝ) * 9 ^ n) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm n 2, pow_mul]
        norm_num; ring

end TychonoffFlatProfile

/-! ### Part C: Tychonoff even and odd null solutions of the 1D viscous heat equation -/

section TychonoffHeatSolutions

/-- Universal Gevrey-2 majorant `(n + k)! * √((n + k)!) * 9 ^ (n + k) / (2 n)! * C ^ n`. -/
private def tychonoffMajorant (k : ℕ) (C : ℝ) (n : ℕ) : ℝ :=
  ((n + k).factorial : ℝ) * Real.sqrt ((n + k).factorial : ℝ) * 9 ^ (n + k) /
    ((2 * n).factorial : ℝ) * C ^ n

private theorem summable_tychonoffMajorant (k : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    Summable (tychonoffMajorant k C) := by
  rcases hC.eq_or_lt with rfl | hCpos
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    simp [tychonoffMajorant, zero_pow (show n ≠ 0 by simpa using hn)]
  have ha_pos : ∀ n, 0 < tychonoffMajorant k C n := fun n ↦ by
    unfold tychonoffMajorant; positivity
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  obtain ⟨N, hN⟩ := exists_nat_gt ((18 * C) ^ 2)
  refine Filter.eventually_atTop.mpr ⟨max N (k + 1), fun n hn ↦ ?_⟩
  rw [Real.norm_of_nonneg (ha_pos n).le, Real.norm_of_nonneg (ha_pos (n + 1)).le]
  have hfac1 : ((n + 1 + k).factorial : ℝ) = ((n + k + 1 : ℕ) : ℝ) * ((n + k).factorial : ℝ) := by
    rw [show n + 1 + k = (n + k) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hfac2 : ((2 * (n + 1)).factorial : ℝ) =
      ((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) * ((2 * n).factorial : ℝ) := by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hratio : tychonoffMajorant k C (n + 1) = tychonoffMajorant k C n *
      (9 * C * ((n + k + 1 : ℕ) : ℝ) * Real.sqrt ((n + k + 1 : ℕ) : ℝ) /
        (((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ))) := by
    unfold tychonoffMajorant
    rw [hfac1, Real.sqrt_mul (Nat.cast_nonneg _), hfac2,
      show (9 : ℝ) ^ (n + 1 + k) = 9 * 9 ^ (n + k) by
        rw [show n + 1 + k = (n + k) + 1 by omega, pow_succ'], pow_succ' C n]
    have h1 : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : ((2 * n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have h3 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2, h3]
  rw [hratio, mul_comm (1 / 2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (ha_pos n).le
  rw [div_le_iff₀ (by positivity : 0 < ((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ))]
  have hgoal : 18 * C * ((n + k + 1 : ℕ) : ℝ) * Real.sqrt ((n + k + 1 : ℕ) : ℝ) ≤
      ((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hnr : (18 * C) ^ 2 ≤ (n : ℝ) := hN.le.trans (Nat.cast_le.mpr ((le_max_left _ _).trans hn))
    have hnk_r : ((n + k + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have : k + 1 ≤ n := (le_max_right _ _).trans hn
      exact_mod_cast (by omega : n + k + 1 ≤ 2 * n)
    have h1 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc (18 * C) ^ 2 * ((n + k + 1 : ℕ) : ℝ) ^ 2 * ((n + k + 1 : ℕ) : ℝ)
        = (18 * C) ^ 2 * ((n + k + 1 : ℕ) : ℝ) ^ 3 := by ring
      _ ≤ (n : ℝ) * (2 * (n : ℝ)) ^ 3 :=
          mul_le_mul hnr (pow_le_pow_left₀ (Nat.cast_nonneg _) hnk_r 3) (by positivity) h1
      _ = 8 * (n : ℝ) ^ 4 := by ring
      _ ≤ ((2 * (n : ℝ)) ^ 2) ^ 2 := by nlinarith [pow_nonneg h1 4]
      _ ≤ (((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by push_cast; nlinarith) 2
  linarith

/-- Unified pointwise norm bound for entries of the Tychonoff series and all shifted derivatives. -/
private theorem norm_tychonoff_entry_le {ν R : ℝ} (hν : 0 < ν) {y s : ℝ}
    (hy : |y| ≤ R) (k p j n : ℕ) :
    ‖iteratedDeriv (n + k) tychonoffFlatProfile s /
        (((2 * n + p).factorial : ℝ) * ν ^ (n + j)) * y ^ (2 * n + p)‖ ≤
      (R ^ p / ν ^ j) * tychonoffMajorant k (R ^ 2 / ν) n := by
  have hfac_le : ((2 * n).factorial : ℝ) ≤ ((2 * n + p).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (by omega))
  rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, Real.norm_eq_abs y,
    Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hν.le]
  calc ‖iteratedDeriv (n + k) tychonoffFlatProfile s‖ /
          (((2 * n + p).factorial : ℝ) * ν ^ (n + j)) * |y| ^ (2 * n + p)
      ≤ (((n + k).factorial : ℝ) * Real.sqrt ((n + k).factorial : ℝ) * 9 ^ (n + k)) /
          (((2 * n).factorial : ℝ) * ν ^ (n + j)) * R ^ (2 * n + p) :=
        mul_le_mul (div_le_div₀ (by positivity)
          (norm_iteratedDeriv_tychonoffFlatProfile_le (n + k) s) (by positivity)
          (mul_le_mul_of_nonneg_right hfac_le (by positivity)))
          (pow_le_pow_left₀ (abs_nonneg y) hy _) (by positivity) (by positivity)
    _ = (R ^ p / ν ^ j) * tychonoffMajorant k (R ^ 2 / ν) n := by
        unfold tychonoffMajorant
        rw [pow_add R (2 * n) p, pow_add ν n j, pow_mul R 2 n, div_pow]
        have h1 : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2 : ν ^ n ≠ 0 := pow_ne_zero n hν.ne'
        have h3 : ν ^ j ≠ 0 := pow_ne_zero j hν.ne'
        field_simp [h1, h2, h3]

/-- Parity-indexed term of the Tychonoff null-solution series (`p = 0` even, `p = 1` odd). -/
private def tychonoffTerm (ν t' : ℝ) (p n : ℕ) (q : ℝ × ℝ) : ℝ :=
  iteratedDeriv n tychonoffFlatProfile (q.2 - t') / (((2 * n + p).factorial : ℝ) * ν ^ n) *
    q.1 ^ (2 * n + p)

private theorem contDiff_tychonoffTerm (ν t' : ℝ) (p n : ℕ) :
    ContDiff ℝ ∞ (tychonoffTerm ν t' p n) :=
  (((contDiff_iteratedDeriv_tychonoffFlatProfile n).comp
    (contDiff_snd.sub contDiff_const)).div_const _).mul (contDiff_fst.pow (2 * n + p))

private theorem norm_iteratedFDeriv_tychonoffTerm_le {ν t' R : ℝ} (hν : 0 < ν) (hR : 1 ≤ R)
    (p m n : ℕ) {q : ℝ × ℝ} (hq : |q.1| ≤ R) :
    ‖iteratedFDeriv ℝ m (tychonoffTerm ν t' p n) q‖ ≤
      (2 ^ m * (m.factorial : ℝ) * (2 * R) ^ p) * tychonoffMajorant m ((2 * R) ^ 2 / ν) n := by
  let c : ℝ := (((2 * n + p).factorial : ℝ) * ν ^ n)⁻¹
  let g : ℝ → ℝ := fun s ↦ iteratedDeriv n tychonoffFlatProfile (s - t')
  let h : ℝ → ℝ := fun y ↦ y ^ (2 * n + p)
  have hg : ContDiff ℝ ∞ (g ∘ Prod.snd : ℝ × ℝ → ℝ) :=
    ((contDiff_iteratedDeriv_tychonoffFlatProfile n).comp
      (contDiff_id.sub contDiff_const)).comp contDiff_snd
  have hh : ContDiff ℝ ∞ (h ∘ Prod.fst : ℝ × ℝ → ℝ) :=
    (contDiff_id.pow (2 * n + p)).comp contDiff_fst
  have hfun : tychonoffTerm ν t' p n = c • fun z : ℝ × ℝ ↦ (g ∘ Prod.snd) z * (h ∘ Prod.fst) z := by
    ext z; simp only [tychonoffTerm, c, g, h, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
      div_eq_mul_inv]; ring
  rw [hfun, iteratedFDeriv_const_smul_apply ((hg.mul hh).of_le (by simp)).contDiffAt,
    norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ c)]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (m.choose j : ℝ) * ‖iteratedFDeriv ℝ j (g ∘ Prod.snd) q‖ *
        ‖iteratedFDeriv ℝ (m - j) (h ∘ Prod.fst) q‖ ≤
      (m.choose j : ℝ) *
        (((n + m).factorial : ℝ) * Real.sqrt ((n + m).factorial : ℝ) * 9 ^ (n + m)) *
        ((m.factorial : ℝ) * (2 * R) ^ (2 * n + p)) := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : ‖iteratedFDeriv ℝ j (g ∘ Prod.snd) q‖ ≤
        ((n + m).factorial : ℝ) * Real.sqrt ((n + m).factorial : ℝ) * 9 ^ (n + m) := by
      refine (TauCeti.norm_iteratedFDeriv_comp_snd_le q).trans ?_
      have hgd : iteratedDeriv j g q.2 =
          iteratedDeriv (n + j) tychonoffFlatProfile (q.2 - t') := by
        change iteratedDeriv j (fun s ↦ iteratedDeriv n tychonoffFlatProfile (s - t')) q.2 = _
        rw [iteratedDeriv_comp_sub_const]
        dsimp only
        rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
          ← Function.iterate_add_apply, Nat.add_comm j n]
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hgd]
      refine (norm_iteratedDeriv_tychonoffFlatProfile_le (n + j) (q.2 - t')).trans ?_
      have hf : ((n + j).factorial : ℝ) ≤ ((n + m).factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (by omega))
      exact mul_le_mul (mul_le_mul hf (Real.sqrt_le_sqrt hf) (by positivity) (by positivity))
        (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
    have h2 : ‖iteratedFDeriv ℝ (m - j) (h ∘ Prod.fst) q‖ ≤
        (m.factorial : ℝ) * (2 * R) ^ (2 * n + p) := by
      refine (TauCeti.norm_iteratedFDeriv_comp_fst_le q).trans ?_
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        show iteratedDeriv (m - j) h q.1 =
          ((2 * n + p).descFactorial (m - j) : ℝ) * q.1 ^ (2 * n + p - (m - j)) by
          simp [h],
        norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), norm_pow, Real.norm_eq_abs]
      have hdesc : ((2 * n + p).descFactorial (m - j) : ℝ) ≤
          (m.factorial : ℝ) * 2 ^ (2 * n + p) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast
        have hch : (((2 * n + p).choose (m - j) : ℕ) : ℝ) ≤ 2 ^ (2 * n + p) := by
          exact_mod_cast Nat.choose_le_two_pow (2 * n + p) (m - j)
        exact mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le (Nat.sub_le m j))) hch
          (by positivity) (by positivity)
      calc ((2 * n + p).descFactorial (m - j) : ℝ) * |q.1| ^ (2 * n + p - (m - j))
          ≤ (m.factorial : ℝ) * 2 ^ (2 * n + p) * R ^ (2 * n + p) :=
            mul_le_mul hdesc ((pow_le_pow_left₀ (abs_nonneg _) hq _).trans
              (pow_le_pow_right₀ hR (Nat.sub_le _ _))) (by positivity) (by positivity)
        _ = (m.factorial : ℝ) * (2 * R) ^ (2 * n + p) := by rw [mul_pow, mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
      (norm_nonneg _) (by positivity)
  have hle_sum : ‖iteratedFDeriv ℝ m (fun z : ℝ × ℝ ↦ (g ∘ Prod.snd) z * (h ∘ Prod.fst) z) q‖ ≤
      2 ^ m * (((n + m).factorial : ℝ) * Real.sqrt ((n + m).factorial : ℝ) * 9 ^ (n + m)) *
        ((m.factorial : ℝ) * (2 * R) ^ (2 * n + p)) := by
    refine (norm_iteratedFDeriv_mul_le hg hh q (by simp : (m : WithTop ℕ∞) ≤ ∞)).trans ?_
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul,
      show ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) = 2 ^ m by
        exact_mod_cast Nat.sum_range_choose m]
  have hc_le : c ≤ (((2 * n).factorial : ℝ) * ν ^ n)⁻¹ :=
    inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.factorial_le (by omega))) (by positivity))
  calc c * ‖iteratedFDeriv ℝ m (fun z : ℝ × ℝ ↦ (g ∘ Prod.snd) z * (h ∘ Prod.fst) z) q‖
      ≤ (((2 * n).factorial : ℝ) * ν ^ n)⁻¹ *
          (2 ^ m * (((n + m).factorial : ℝ) * Real.sqrt ((n + m).factorial : ℝ) * 9 ^ (n + m)) *
            ((m.factorial : ℝ) * (2 * R) ^ (2 * n + p))) :=
        mul_le_mul hc_le hle_sum (norm_nonneg _) (by positivity)
    _ = (2 ^ m * (m.factorial : ℝ) * (2 * R) ^ p) * tychonoffMajorant m ((2 * R) ^ 2 / ν) n := by
        unfold tychonoffMajorant
        rw [pow_add (2 * R) (2 * n) p, pow_mul (2 * R) 2 n, div_pow]
        have h1 : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2 : ν ^ n ≠ 0 := pow_ne_zero n hν.ne'
        field_simp [h1, h2]

/-- Open-set `contDiff_tsum`: a series of `C^∞` functions with uniform summable bounds on
`iteratedFDeriv` over an open preconnected set `s` is `C^∞` on `s`. -/
private theorem contDiffOn_tsum_of_isOpen {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {s : Set E} (hs : IsOpen s)
    (hconn : IsPreconnected s) {x₀ : E} (hx₀ : x₀ ∈ s) {f : ℕ → E → F} {v : ℕ → ℕ → ℝ}
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) (hv : ∀ k : ℕ, Summable (v k))
    (hbound : ∀ k n, ∀ x ∈ s, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ v k n) :
    ContDiffOn ℝ ∞ (fun x ↦ ∑' n, f n x) s := by
  have hfd_sum : ∀ (k : ℕ), ∀ x ∈ s,
      HasFDerivAt (fun y ↦ ∑' n, iteratedFDeriv ℝ k (f n) y)
        (∑' n, fderiv ℝ (iteratedFDeriv ℝ k (f n)) x) x := fun k x hx ↦
    hasFDerivAt_tsum_of_isPreconnected (hv (k + 1)) hs hconn
      (fun n y _ ↦ ((hf n).differentiable_iteratedFDeriv
        (by exact_mod_cast WithTop.coe_lt_top k)).differentiableAt.hasFDerivAt)
      (fun n y hy ↦ by
        rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
        exact hbound (k + 1) n y hy)
      hx₀ (.of_norm_bounded (hv k) fun n ↦ hbound k n x₀ hx₀) hx
  have hiter : ∀ k : ℕ, ∀ x ∈ s,
      iteratedFDeriv ℝ k (fun y ↦ ∑' n, f n y) x = ∑' n, iteratedFDeriv ℝ k (f n) x := by
    intro k
    induction k with
    | zero =>
      intro x _
      simp_rw [iteratedFDeriv_zero_eq_comp]
      exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.map_tsum
    | succ k ih =>
      intro x hx
      have hev : (fun y ↦ iteratedFDeriv ℝ k (fun z ↦ ∑' n, f n z) y) =ᶠ[𝓝 x]
          fun y ↦ ∑' n, iteratedFDeriv ℝ k (f n) y := by
        filter_upwards [hs.mem_nhds hx] with y hy using ih y hy
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
        ((hfd_sum k x hx).congr_of_eventuallyEq hev).fderiv]
      simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F)
        |>.symm.toContinuousLinearEquiv.map_tsum
  rw [contDiffOn_iff_continuousOn_differentiableOn hs.uniqueDiffOn]
  refine ⟨fun m _ ↦ ?_, fun m _ ↦ ?_⟩
  · refine ((continuousOn_tsum (fun n ↦
        ((hf n).continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn)
      (hv m) (fun n x hx ↦ hbound m n x hx)).congr fun x hx ↦ hiter m x hx).congr
      fun x hx ↦ iteratedFDerivWithin_of_isOpen m hs hx
  · refine DifferentiableOn.congr (fun x hx ↦ ?_) fun x hx ↦ iteratedFDerivWithin_of_isOpen m hs hx
    have hev : (fun y ↦ iteratedFDeriv ℝ m (fun z ↦ ∑' n, f n z) y) =ᶠ[𝓝 x]
        fun y ↦ ∑' n, iteratedFDeriv ℝ m (f n) y := by
      filter_upwards [hs.mem_nhds hx] with y hy using hiter m y hy
    exact ((hfd_sum m x hx).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt

private theorem contDiff_tsum_tychonoffTerm {ν : ℝ} (hν : 0 < ν) (t' : ℝ) (p : ℕ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ ∑' n : ℕ, tychonoffTerm ν t' p n q) := by
  rw [contDiff_iff_contDiffAt]
  intro q₀
  set R : ℝ := max (|q₀.1| + 1) 1
  set s : Set (ℝ × ℝ) := Ioo (-R) R ×ˢ univ
  have hs : IsOpen s := isOpen_Ioo.prod isOpen_univ
  have hq₀ : q₀ ∈ s := ⟨⟨by linarith [le_max_left (|q₀.1| + 1) 1, neg_le_abs q₀.1],
    by linarith [le_max_left (|q₀.1| + 1) 1, le_abs_self q₀.1]⟩, mem_univ _⟩
  have h0s : (0, 0) ∈ s := ⟨⟨by linarith [le_max_right (|q₀.1| + 1) 1],
    by linarith [le_max_right (|q₀.1| + 1) 1]⟩, mem_univ _⟩
  exact (contDiffOn_tsum_of_isOpen hs (isPreconnected_Ioo.prod isPreconnected_univ) h0s
    (fun n ↦ contDiff_tychonoffTerm ν t' p n)
    (fun m ↦ (summable_tychonoffMajorant m (by positivity)).mul_left _)
    (fun m n q hq ↦ norm_iteratedFDeriv_tychonoffTerm_le hν (le_max_right _ _) p m n
      (abs_le.mpr ⟨hq.1.1.le, hq.1.2.le⟩))).contDiffAt (hs.mem_nhds hq₀)

/-- **Tychonoff's even classical null solution** of `∂ₜ u = ν ∂ₓ² u` starting from `t'`:
`u(x, t) = ∑' n, g⁽ⁿ⁾(t - t') / ((2 n)! * ν ^ n) * x ^ (2 n)`. -/
def tychonoffHeatSolEven (ν t' x t : ℝ) : ℝ :=
  ∑' n : ℕ, iteratedDeriv n tychonoffFlatProfile (t - t') /
    (((2 * n).factorial : ℝ) * ν ^ n) * x ^ (2 * n)

/-- **Tychonoff's odd classical null solution** of `∂ₜ u = ν ∂ₓ² u` starting from `t'`:
`v(x, t) = ∑' n, g⁽ⁿ⁾(t - t') / ((2 n + 1)! * ν ^ n) * x ^ (2 n + 1)`. -/
def tychonoffHeatSolOdd (ν t' x t : ℝ) : ℝ :=
  ∑' n : ℕ, iteratedDeriv n tychonoffFlatProfile (t - t') /
    (((2 * n + 1).factorial : ℝ) * ν ^ n) * x ^ (2 * n + 1)

/-- Defining formula for `tychonoffHeatSolEven`. -/
theorem tychonoffHeatSolEven_def (ν t' x t : ℝ) :
    tychonoffHeatSolEven ν t' x t =
      ∑' n : ℕ, iteratedDeriv n tychonoffFlatProfile (t - t') /
        (((2 * n).factorial : ℝ) * ν ^ n) * x ^ (2 * n) := by rfl

/-- Defining formula for `tychonoffHeatSolOdd`. -/
theorem tychonoffHeatSolOdd_def (ν t' x t : ℝ) :
    tychonoffHeatSolOdd ν t' x t =
      ∑' n : ℕ, iteratedDeriv n tychonoffFlatProfile (t - t') /
        (((2 * n + 1).factorial : ℝ) * ν ^ n) * x ^ (2 * n + 1) := by rfl

/-- `tychonoffHeatSolEven` vanishes identically for `t ≤ t'`. -/
theorem tychonoffHeatSolEven_of_le {ν t' x t : ℝ} (ht : t ≤ t') :
    tychonoffHeatSolEven ν t' x t = 0 := by
  rw [tychonoffHeatSolEven_def]
  have h0 : ∀ n, iteratedDeriv n tychonoffFlatProfile (t - t') /
      (((2 * n).factorial : ℝ) * ν ^ n) * x ^ (2 * n) = 0 := fun n ↦ by
    rw [iteratedDeriv_tychonoffFlatProfile_of_nonpos n (sub_nonpos.mpr ht), zero_div, zero_mul]
  simp_rw [h0]; exact tsum_zero

/-- `tychonoffHeatSolOdd` vanishes identically for `t ≤ t'`. -/
theorem tychonoffHeatSolOdd_of_le {ν t' x t : ℝ} (ht : t ≤ t') :
    tychonoffHeatSolOdd ν t' x t = 0 := by
  rw [tychonoffHeatSolOdd_def]
  have h0 : ∀ n, iteratedDeriv n tychonoffFlatProfile (t - t') /
      (((2 * n + 1).factorial : ℝ) * ν ^ n) * x ^ (2 * n + 1) = 0 := fun n ↦ by
    rw [iteratedDeriv_tychonoffFlatProfile_of_nonpos n (sub_nonpos.mpr ht), zero_div, zero_mul]
  simp_rw [h0]; exact tsum_zero

/-- At `x = 0`, `tychonoffHeatSolEven` evaluates to `tychonoffFlatProfile (t - t')`. -/
@[simp, grind =]
theorem tychonoffHeatSolEven_zero (ν t' t : ℝ) :
    tychonoffHeatSolEven ν t' 0 t = tychonoffFlatProfile (t - t') := by
  rw [tychonoffHeatSolEven_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow (show 2 * n ≠ 0 by omega)]

/-- For `t > t'`, `tychonoffHeatSolEven` is strictly positive at `x = 0`. -/
theorem tychonoffHeatSolEven_zero_pos {ν t' t : ℝ} (ht : t' < t) :
    0 < tychonoffHeatSolEven ν t' 0 t := by
  rw [tychonoffHeatSolEven_zero]; exact tychonoffFlatProfile_pos (sub_pos.mpr ht)

/-- At `x = 0`, `tychonoffHeatSolOdd` vanishes for every time `t`. -/
@[simp, grind =]
theorem tychonoffHeatSolOdd_zero (ν t' t : ℝ) :
    tychonoffHeatSolOdd ν t' 0 t = 0 := by
  rw [tychonoffHeatSolOdd_def]; simp

/-- Joint `C^∞` smoothness of `tychonoffHeatSolEven` on `ℝ × ℝ` for `ν > 0`. -/
theorem contDiff_tychonoffHeatSolEven {ν : ℝ} (hν : 0 < ν) (t' : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ tychonoffHeatSolEven ν t' p.1 p.2) := by
  simpa [tychonoffHeatSolEven_def, tychonoffTerm] using contDiff_tsum_tychonoffTerm hν t' 0

/-- Joint `C^∞` smoothness of `tychonoffHeatSolOdd` on `ℝ × ℝ` for `ν > 0`. -/
theorem contDiff_tychonoffHeatSolOdd {ν : ℝ} (hν : 0 < ν) (t' : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ tychonoffHeatSolOdd ν t' p.1 p.2) := by
  simpa [tychonoffHeatSolOdd_def, tychonoffTerm] using contDiff_tsum_tychonoffTerm hν t' 1

/-- Termwise time differentiation of the parity-`p` Tychonoff series. -/
private theorem hasDerivAt_tychonoff_time_aux {ν : ℝ} (hν : 0 < ν) (t' x t : ℝ) (p : ℕ) :
    HasDerivAt (fun s ↦ ∑' n : ℕ, tychonoffTerm ν t' p n (x, s))
      (∑' n : ℕ, iteratedDeriv (n + 1) tychonoffFlatProfile (t - t') /
        (((2 * n + p).factorial : ℝ) * ν ^ n) * x ^ (2 * n + p)) t := by
  set R : ℝ := max |x| 1
  have hu : Summable fun n ↦ (R ^ p / ν ^ (0 : ℕ)) * tychonoffMajorant 1 (R ^ 2 / ν) n :=
    (summable_tychonoffMajorant 1 (by positivity)).mul_left _
  have hterm : ∀ n s, HasDerivAt (fun r ↦ tychonoffTerm ν t' p n (x, r))
      (iteratedDeriv (n + 1) tychonoffFlatProfile (s - t') /
        (((2 * n + p).factorial : ℝ) * ν ^ n) * x ^ (2 * n + p)) s := fun n s ↦ by
    have h1 : HasDerivAt (iteratedDeriv n tychonoffFlatProfile)
        (iteratedDeriv (n + 1) tychonoffFlatProfile (s - t')) (s - t') := by
      rw [iteratedDeriv_succ]
      exact ((contDiff_iteratedDeriv_tychonoffFlatProfile n).differentiable
        (by simp) (s - t')).hasDerivAt
    have hd : HasDerivAt (fun r ↦ iteratedDeriv n tychonoffFlatProfile (r - t'))
        (iteratedDeriv (n + 1) tychonoffFlatProfile (s - t')) s := by
      simpa [Function.comp_def] using h1.comp s ((hasDerivAt_id s).sub_const t')
    exact (hd.div_const (((2 * n + p).factorial : ℝ) * ν ^ n)).mul_const (x ^ (2 * n + p))
  have hbound : ∀ n s, ‖iteratedDeriv (n + 1) tychonoffFlatProfile (s - t') /
      (((2 * n + p).factorial : ℝ) * ν ^ n) * x ^ (2 * n + p)‖ ≤
      (R ^ p / ν ^ (0 : ℕ)) * tychonoffMajorant 1 (R ^ 2 / ν) n := fun n s ↦ by
    simpa using norm_tychonoff_entry_le hν (le_max_left |x| 1) 1 p 0 n
  have hsum0 : Summable fun n : ℕ ↦ tychonoffTerm ν t' p n (x, t') := by
    have h0 : ∀ n, tychonoffTerm ν t' p n (x, t') = 0 := fun n ↦ by
      simp [tychonoffTerm, iteratedDeriv_tychonoffFlatProfile_of_nonpos n le_rfl]
    simp_rw [h0]; exact summable_zero
  exact hasDerivAt_tsum hu hterm hbound (y₀ := t') hsum0 t

/-- Unified termwise spatial differentiation of odd-power Tychonoff series (`k, j : ℕ`). -/
private theorem hasDerivAt_tychonoff_space_odd {ν : ℝ} (hν : 0 < ν) (t' x t : ℝ) (k j : ℕ) :
    HasDerivAt (fun y ↦ ∑' n : ℕ, iteratedDeriv (n + k) tychonoffFlatProfile (t - t') /
        (((2 * n + 1).factorial : ℝ) * ν ^ (n + j)) * y ^ (2 * n + 1))
      (∑' n : ℕ, iteratedDeriv (n + k) tychonoffFlatProfile (t - t') /
        (((2 * n).factorial : ℝ) * ν ^ (n + j)) * x ^ (2 * n)) x := by
  set R : ℝ := max (|x| + 1) 1
  set s : Set ℝ := Ioo (-R) R
  have hxs : x ∈ s := ⟨by linarith [le_max_left (|x| + 1) 1, neg_le_abs x],
    by linarith [le_max_left (|x| + 1) 1, le_abs_self x]⟩
  have h0s : (0 : ℝ) ∈ s := ⟨by linarith [le_max_right (|x| + 1) 1],
    by linarith [le_max_right (|x| + 1) 1]⟩
  let g : ℕ → ℝ → ℝ := fun n y ↦ iteratedDeriv (n + k) tychonoffFlatProfile (t - t') /
    (((2 * n + 1).factorial : ℝ) * ν ^ (n + j)) * y ^ (2 * n + 1)
  let g' : ℕ → ℝ → ℝ := fun n y ↦ iteratedDeriv (n + k) tychonoffFlatProfile (t - t') /
    (((2 * n).factorial : ℝ) * ν ^ (n + j)) * y ^ (2 * n)
  have hu : Summable fun n ↦ (R ^ (0 : ℕ) / ν ^ j) * tychonoffMajorant k (R ^ 2 / ν) n :=
    (summable_tychonoffMajorant k (by positivity)).mul_left _
  have hterm : ∀ n y, y ∈ s → HasDerivAt (g n) (g' n y) y := fun n y _ ↦ by
    refine ((hasDerivAt_pow (2 * n + 1) y).const_mul _).congr_deriv ?_
    simp only [g', Nat.factorial_succ (2 * n)]
    push_cast
    have h1 : (2 * n + 1 : ℝ) ≠ 0 := by positivity
    have h2 : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h3 : ν ^ (n + j) ≠ 0 := pow_ne_zero (n + j) hν.ne'
    field_simp [h1, h2, h3]
  have hbound : ∀ n y, y ∈ s →
      ‖g' n y‖ ≤ (R ^ (0 : ℕ) / ν ^ j) * tychonoffMajorant k (R ^ 2 / ν) n :=
    fun n y hy ↦ norm_tychonoff_entry_le hν (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) k 0 j n
  exact hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g') hu isOpen_Ioo isPreconnected_Ioo
    hterm hbound h0s (by simp [g]) hxs

/-- The spatial derivative of `tychonoffHeatSolOdd` equals `tychonoffHeatSolEven` everywhere. -/
theorem hasDerivAt_tychonoffHeatSolOdd_space {ν : ℝ} (hν : 0 < ν) (t' x t : ℝ) :
    HasDerivAt (fun y ↦ tychonoffHeatSolOdd ν t' y t) (tychonoffHeatSolEven ν t' x t) x := by
  simpa [tychonoffHeatSolOdd_def, tychonoffHeatSolEven_def] using
    hasDerivAt_tychonoff_space_odd hν t' x t 0 0

/-- First spatial derivative of `tychonoffHeatSolEven`. -/
private theorem hasDerivAt_tychonoffHeatSolEven_space {ν : ℝ} (hν : 0 < ν) (t' x t : ℝ) :
    HasDerivAt (fun y ↦ tychonoffHeatSolEven ν t' y t)
      (∑' n : ℕ, iteratedDeriv (n + 1) tychonoffFlatProfile (t - t') /
        (((2 * n + 1).factorial : ℝ) * ν ^ (n + 1)) * x ^ (2 * n + 1)) x := by
  set R : ℝ := max (|x| + 1) 1
  set s : Set ℝ := Ioo (-R) R
  have hxs : x ∈ s := ⟨by linarith [le_max_left (|x| + 1) 1, neg_le_abs x],
    by linarith [le_max_left (|x| + 1) 1, le_abs_self x]⟩
  have h0s : (0 : ℝ) ∈ s := ⟨by linarith [le_max_right (|x| + 1) 1],
    by linarith [le_max_right (|x| + 1) 1]⟩
  let g : ℕ → ℝ → ℝ := fun n y ↦ iteratedDeriv n tychonoffFlatProfile (t - t') /
    (((2 * n).factorial : ℝ) * ν ^ n) * y ^ (2 * n)
  let g' : ℕ → ℝ → ℝ := fun n y ↦ match n with
    | 0 => 0
    | k + 1 => iteratedDeriv (k + 1) tychonoffFlatProfile (t - t') /
        (((2 * k + 1).factorial : ℝ) * ν ^ (k + 1)) * y ^ (2 * k + 1)
  let u : ℕ → ℝ := fun n ↦ match n with
    | 0 => 0
    | k + 1 => (R ^ 1 / ν ^ 1) * tychonoffMajorant 1 (R ^ 2 / ν) k
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (summable_tychonoffMajorant 1 (by positivity)).mul_left _
  have hbound : ∀ n y, y ∈ s → ‖g' n y‖ ≤ u n := by
    rintro (_ | k) y hy
    · simp [g', u]
    · exact norm_tychonoff_entry_le hν (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) 1 1 1 k
  have hsum0 : Summable fun n : ℕ ↦ g n 0 := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [g, zero_pow (show 2 * n ≠ 0 by omega)]
  have hterm : ∀ n y, y ∈ s → HasDerivAt (g n) (g' n y) y := by
    rintro (_ | k) y _
    · simpa [g, g'] using hasDerivAt_const y (tychonoffFlatProfile (t - t'))
    · refine ((hasDerivAt_pow (2 * (k + 1)) y).const_mul _).congr_deriv ?_
      change _ = iteratedDeriv (k + 1) tychonoffFlatProfile (t - t') /
        (((2 * k + 1).factorial : ℝ) * ν ^ (k + 1)) * y ^ (2 * k + 1)
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
        show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ]
      push_cast
      have h1 : ((2 * k + 1 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
      have h2 : ((2 * k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h3 : ν ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hν.ne'
      field_simp [h1, h2, h3]
  have hd := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g') hu isOpen_Ioo isPreconnected_Ioo
    hterm hbound h0s hsum0 hxs
  have hsg : Summable fun n ↦ g' n x := .of_norm_bounded hu fun n ↦ hbound n x hxs
  have htsum : (∑' n : ℕ, g' n x) = ∑' n : ℕ, iteratedDeriv (n + 1) tychonoffFlatProfile (t - t') /
      (((2 * n + 1).factorial : ℝ) * ν ^ (n + 1)) * x ^ (2 * n + 1) := by
    rw [hsg.tsum_eq_zero_add]; simp [g']
  simpa [tychonoffHeatSolEven_def, g, htsum] using hd

/-- **Exact 1D viscous heat equation for `tychonoffHeatSolEven`**:
`∂ₜ u(x, t) = ν ∂ₓ² u(x, t)` everywhere on `ℝ × ℝ` for `ν > 0`. -/
theorem deriv_tychonoffHeatSolEven_time {ν : ℝ} (hν : 0 < ν) (t' x t : ℝ) :
    deriv (fun s ↦ tychonoffHeatSolEven ν t' x s) t =
      ν * deriv (deriv (fun y ↦ tychonoffHeatSolEven ν t' y t)) x := by
  have htime : deriv (fun s ↦ tychonoffHeatSolEven ν t' x s) t =
      ∑' n : ℕ, iteratedDeriv (n + 1) tychonoffFlatProfile (t - t') /
        (((2 * n).factorial : ℝ) * ν ^ n) * x ^ (2 * n) := by
    simpa [tychonoffHeatSolEven_def, tychonoffTerm] using
      (hasDerivAt_tychonoff_time_aux hν t' x t 0).deriv
  have hd1 : deriv (fun y ↦ tychonoffHeatSolEven ν t' y t) =
      fun y ↦ ∑' n : ℕ, iteratedDeriv (n + 1) tychonoffFlatProfile (t - t') /
        (((2 * n + 1).factorial : ℝ) * ν ^ (n + 1)) * y ^ (2 * n + 1) :=
    funext fun y ↦ (hasDerivAt_tychonoffHeatSolEven_space hν t' y t).deriv
  rw [htime, hd1, (hasDerivAt_tychonoff_space_odd hν t' x t 1 1).deriv, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have h2 : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : ν ^ n ≠ 0 := pow_ne_zero n hν.ne'
  rw [pow_succ ν n]; field_simp [h2, h3, hν.ne']

/-- **Exact 1D viscous heat equation for `tychonoffHeatSolOdd`**:
`∂ₜ v(x, t) = ν ∂ₓ² v(x, t)` everywhere on `ℝ × ℝ` for `ν > 0`. -/
theorem deriv_tychonoffHeatSolOdd_time {ν : ℝ} (hν : 0 < ν) (t' x t : ℝ) :
    deriv (fun s ↦ tychonoffHeatSolOdd ν t' x s) t =
      ν * deriv (deriv (fun y ↦ tychonoffHeatSolOdd ν t' y t)) x := by
  have htime : deriv (fun s ↦ tychonoffHeatSolOdd ν t' x s) t =
      ∑' n : ℕ, iteratedDeriv (n + 1) tychonoffFlatProfile (t - t') /
        (((2 * n + 1).factorial : ℝ) * ν ^ n) * x ^ (2 * n + 1) := by
    simpa [tychonoffHeatSolOdd_def, tychonoffTerm] using
      (hasDerivAt_tychonoff_time_aux hν t' x t 1).deriv
  have hd1 : deriv (fun y ↦ tychonoffHeatSolOdd ν t' y t) =
      fun y ↦ tychonoffHeatSolEven ν t' y t :=
    funext fun y ↦ (hasDerivAt_tychonoffHeatSolOdd_space hν t' y t).deriv
  rw [htime, hd1, (hasDerivAt_tychonoffHeatSolEven_space hν t' x t).deriv, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have h2 : ((2 * n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : ν ^ n ≠ 0 := pow_ne_zero n hν.ne'
  rw [pow_succ ν n]; field_simp [h2, h3, hν.ne']

/-- For `t > t'`, `tychonoffHeatSolOdd` is non-trivial in space (since its spatial derivative at
`0` is `tychonoffFlatProfile (t - t') > 0`). -/
theorem exists_tychonoffHeatSolOdd_ne_zero {ν t' t : ℝ} (hν : 0 < ν) (ht : t' < t) :
    ∃ x : ℝ, tychonoffHeatSolOdd ν t' x t ≠ 0 := by
  by_contra h
  push Not at h
  have hzero : (fun y ↦ tychonoffHeatSolOdd ν t' y t) = fun _ ↦ 0 := funext h
  have hd : deriv (fun y ↦ tychonoffHeatSolOdd ν t' y t) 0 = 0 := by rw [hzero]; simp
  rw [(hasDerivAt_tychonoffHeatSolOdd_space hν t' 0 t).deriv] at hd
  exact (tychonoffHeatSolEven_zero_pos (ν := ν) ht).ne' hd

/-- On `EuclideanSpace ℝ (Fin 1)`, the Laplacian of `x ↦ f (x 0)` equals `f'' (x 0)`. -/
private theorem laplacian_finOne_comp {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin 1)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0)) x = deriv (deriv f) (x 0) := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hf1 : fderiv ℝ (f ∘ L) = fun y ↦ deriv f (L y) • L := funext fun y ↦ by
    have h := (hf.differentiable (by norm_num) (L y)).hasDerivAt.comp_hasFDerivAt y L.hasFDerivAt
    ext v; simpa [mul_comm] using congrFun (congrArg DFunLike.coe h.fderiv) v
  have hdf : DifferentiableAt ℝ (deriv f) (L x) := by
    have h1 := hf.differentiable_iteratedDeriv 1 (by norm_num : (1 : WithTop ℕ∞) < 2) (L x)
    simpa [iteratedDeriv_one] using h1
  have hf2 : HasFDerivAt (fun y ↦ deriv f (L y) • L)
      ((deriv (deriv f) (L x) • L).smulRight L) x := by
    have hcomp := hdf.hasDerivAt.comp_hasFDerivAt x L.hasFDerivAt
    exact (hcomp.smul_const L).congr_fderiv (by ext v w; simp [mul_comm])
  rw [show (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0)) = f ∘ L from rfl,
    laplacian_eq_sum_fderiv_fderiv_single, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, hf1, hf2.fderiv]
  simp [L]

/-- Factoring helper for sharpness of 1D smooth solutions with zero initial data. -/
private theorem finOne_eq_zero_of_hasTychonoffGrowthOn {ν t' T : ℝ} (hν : 0 < ν) (hT : t' ≤ T)
    {u : ℝ → ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ u p.1 p.2))
    (hheat : ∀ x t, deriv (fun s ↦ u x s) t = ν * deriv (deriv (fun y ↦ u y t)) x)
    (hinit : ∀ x, u x t' = 0)
    (hgrowth : HasTychonoffGrowthOn
      (fun s (x : EuclideanSpace ℝ (Fin 1)) ↦ u (x 0) (t' + s)) (T - t')) :
    ∀ x : ℝ, u x T = 0 := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  set w : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ u (L x) t
  have hw_smooth : ContDiff ℝ ∞ (Function.uncurry w) :=
    hsmooth.comp ((L.contDiff.comp contDiff_snd).prodMk contDiff_fst)
  have hslice_cd : ∀ t, ContDiff ℝ 2 (fun y ↦ u y t) := fun t ↦
    (hsmooth.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  have hwt' : w t' = 0 := funext fun x ↦ hinit (L x)
  intro y
  have heq := eq_viscousHeatCauchyPotential_of_hasTychonoffGrowthOn hν
    hw_smooth.continuous.continuousOn hgrowth
    (fun t _ x ↦ ((hslice_cd t).comp L.contDiff).contDiffAt)
    (fun t _ x ↦ (hsmooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t)
    (fun t _ x ↦ by
      change deriv (fun s ↦ u (x 0) s) t = ν * Δ (fun y : EuclideanSpace ℝ (Fin 1) ↦ u (y 0) t) x
      rw [laplacian_finOne_comp (hslice_cd t) x]
      exact hheat (x 0) t)
    ⟨0, fun x ↦ by simp [w, hinit]⟩ T ⟨hT, le_rfl⟩ (EuclideanSpace.single 0 y)
  rw [hwt', viscousHeatCauchyPotential_zero_fun] at heq
  simpa [w, L] using heq

/-- **Cauchy non-uniqueness & sharpness witness (even solution).** For `ν > 0` and `t' < T`,
`tychonoffHeatSolEven` fails `HasTychonoffGrowthOn` on `[t', T] × ℝ`. -/
theorem not_hasTychonoffGrowthOn_tychonoffHeatSolEven {ν t' T : ℝ} (hν : 0 < ν) (hT : t' < T) :
    ¬ HasTychonoffGrowthOn
        (fun s (x : EuclideanSpace ℝ (Fin 1)) ↦ tychonoffHeatSolEven ν t' (x 0) (t' + s))
        (T - t') := by
  intro hgrowth
  have h0 := finOne_eq_zero_of_hasTychonoffGrowthOn hν hT.le
    (contDiff_tychonoffHeatSolEven hν t') (deriv_tychonoffHeatSolEven_time hν t')
    (fun _ ↦ tychonoffHeatSolEven_of_le le_rfl) hgrowth 0
  exact (tychonoffHeatSolEven_zero_pos (ν := ν) hT).ne' h0

/-- **Cauchy non-uniqueness & sharpness witness (odd solution).** For `ν > 0` and `t' < T`,
`tychonoffHeatSolOdd` fails `HasTychonoffGrowthOn` on `[t', T] × ℝ`. -/
theorem not_hasTychonoffGrowthOn_tychonoffHeatSolOdd {ν t' T : ℝ} (hν : 0 < ν) (hT : t' < T) :
    ¬ HasTychonoffGrowthOn
        (fun s (x : EuclideanSpace ℝ (Fin 1)) ↦ tychonoffHeatSolOdd ν t' (x 0) (t' + s))
        (T - t') := by
  intro hgrowth
  have hzero := finOne_eq_zero_of_hasTychonoffGrowthOn hν hT.le
    (contDiff_tychonoffHeatSolOdd hν t') (deriv_tychonoffHeatSolOdd_time hν t')
    (fun _ ↦ tychonoffHeatSolOdd_of_le le_rfl) hgrowth
  obtain ⟨x, hx⟩ := exists_tychonoffHeatSolOdd_ne_zero (ν := ν) hν hT
  exact hx (hzero x)

end TychonoffHeatSolutions

end PDE

end TauCeti
