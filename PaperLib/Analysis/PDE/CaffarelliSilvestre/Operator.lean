module

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Analysis.PDE.CaffarelliSilvestre.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod


/-!
# Caffarelli–Silvestre Extension Operator and Green's Identity

Analytic theory of the Caffarelli–Silvestre extension operator
`L_a u = div (|x_{N+1}|^a ∇ u)` on `EuclideanSpace ℝ (Fin (N + 1))` (`a > -1`): classical
horizontal/vertical decomposition, Neumann-tested distributional `L_a`-harmonic functions,
supersolutions, and surface-measure equations, horizontal translation invariance, Green's
integration by parts for vertically even `C²` functions, horizontal second-difference supersolution
preservation, explicit quadratic non-vacuity witnesses, and jump-discontinuity insensitivity of the
Neumann-tested formulation (contrasting with `WeakSolutions`).

## Main definitions

Under `PaperLib.Analysis.PDE.CaffarelliSilvestre`:
- `horizontalLaplacian`, `weightedVerticalFlux`, `weightedVerticalDiv`, `caffarelliSilvestreOp`:
  horizontal Laplacian, weighted vertical flux/divergence, and Caffarelli–Silvestre operator.
- `IsVerticallyNeumannTestFun`, `IsNeumannDistributionalLaSupersol`,
  `IsNeumannDistributionalLaHarmonic`, `SatisfiesNeumannSurfaceMeasureLa`:
  Neumann-tested (`∂_N φ = 0` on `{x_{N+1} = 0}`) test-function class and distributional
  `L_a`-harmonicity, supersolutions, and surface-measure equations (for genuine weak
  `H¹_loc(|x_{N+1}|^a dx)` formulations, see `WeakSolutions`).

## Main results

- `weightedVerticalDiv_eq_of_verticalCoord_ne_zero`,
  `caffarelliSilvestreOp_eq_of_verticalCoord_ne_zero`, `caffarelliSilvestreOp_zero_eq_laplacian`:
  classical formulas off `{x_{N+1} = 0}` and reduction to `Δ` at `a = 0`.
- `IsNeumannDistributionalLaHarmonic.translate_horizontal`,
  `IsNeumannDistributionalLaSupersol.translate_horizontal`: horizontal translation invariance.
- `integral_mul_caffarelliSilvestreOp_eq`,
  `isNeumannDistributionalLaHarmonic_of_contDiff_of_even`,
  `isNeumannDistributionalLaSupersol_of_contDiff_of_even`,
  `isNeumannDistributionalLaHarmonic_const`:
  Green's integration by parts for vertically even `C²` functions and consequences.
- `isNeumannDistributionalLaSupersol_secondDiff`,
  `isNeumannDistributionalLaSupersol_secondDiffQuot`:
  supersolution preservation under horizontal second differences.
- `isNeumannDistributionalLaHarmonic_quadPoly`,
  `isNeumannDistributionalLaSupersol_neg_verticalCoord_sq`,
  `not_isNeumannDistributionalLaHarmonic_neg_verticalCoord_sq`,
  `isNeumannDistributionalLaHarmonic_verticalSign`:
  quadratic non-vacuity, strictness, and jump-discontinuity insensitivity witnesses.

## References

- L. Caffarelli and L. Silvestre, *An Extension Problem Related to the Fractional Laplacian*,
  Comm. Partial Differential Equations 32 (2007), no. 7–9, 1245–1260,
  `doi:10.1080/03605300600987306`.
- E. B. Fabes, C. E. Kenig, and R. P. Serapioni, *The local regularity of solutions of degenerate
  elliptic equations*, Comm. Partial Differential Equations 7 (1982), no. 1, 77–116,
  `doi:10.1080/03605308208820218`.
- L. Caffarelli and S. Salsa, *A Geometric Approach to Free Boundary Problems*, Graduate Studies in
  Mathematics 68, American Mathematical Society, 2005, `doi:10.1090/gsm/068`.
- A. Petrosyan, H. Shahgholian, and N. Uraltseva, *Regularity of Free Boundaries in Obstacle-Type
  Problems*, Graduate Studies in Mathematics 136, American Mathematical Society, 2012,
  `doi:10.1090/gsm/136`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.CaffarelliSilvestre

open Filter Laplacian MeasureTheory Metric Set TopologicalSpace
open PaperLib.Analysis.PDE (partialDeriv partialDeriv_def partialDeriv_apply partialDeriv_zero
  partialDeriv_const partialDeriv_neg partialDeriv_fun_mul partialDeriv_congr_nhds
  partialDeriv_clm laplacian_eq_sum_partialDeriv_of_contDiffAt)
open scoped _root_.ContDiff Topology


/-! ### Caffarelli–Silvestre Operator `L_a u = div (|x_{N+1}|^a ∇ u)` -/

section CaffarelliSilvestreOperator

variable {N : ℕ}

/-- The horizontal Laplacian `Δ_{x'} u = ∑_{i=0}^{N-1} ∂_i² u` on `ℝ^{N+1}`. -/
@[expose] def horizontalLaplacian (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (N + 1))) : ℝ :=
  ∑ i : Fin N, partialDeriv i.castSucc (partialDeriv i.castSucc u) x

/-- The weighted vertical flux `|x_{N+1}|^a ∂_N u` on `ℝ^{N+1}` (where `∂_N` is differentiation
in the vertical coordinate `x_{N+1}`). -/
@[expose] def weightedVerticalFlux (a : ℝ) (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (N + 1))) : ℝ :=
  |verticalCoord x| ^ a * partialDeriv (Fin.last N) u x

/-- The vertical divergence term `∂_N(|x_{N+1}|^a ∂_N u)` on `ℝ^{N+1}`. -/
@[expose] def weightedVerticalDiv (a : ℝ) (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (N + 1))) : ℝ :=
  partialDeriv (Fin.last N) (weightedVerticalFlux a u) x

/-- The Caffarelli–Silvestre operator
`L_a u = |x_{N+1}|^a Δ_{x'} u + ∂_N(|x_{N+1}|^a ∂_N u)`. -/
@[expose] def caffarelliSilvestreOp (a : ℝ) (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (N + 1))) : ℝ :=
  |verticalCoord x| ^ a * horizontalLaplacian u x + weightedVerticalDiv a u x

theorem horizontalLaplacian_def (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (N + 1))) :
    horizontalLaplacian u x =
      ∑ i : Fin N, partialDeriv i.castSucc (partialDeriv i.castSucc u) x := rfl

theorem weightedVerticalFlux_def (a : ℝ) (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (N + 1))) :
    weightedVerticalFlux a u x = |verticalCoord x| ^ a * partialDeriv (Fin.last N) u x := rfl

theorem weightedVerticalDiv_def (a : ℝ) (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (N + 1))) :
    weightedVerticalDiv a u x = partialDeriv (Fin.last N) (weightedVerticalFlux a u) x := rfl

theorem caffarelliSilvestreOp_def (a : ℝ) (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (N + 1))) :
    caffarelliSilvestreOp a u x =
      |verticalCoord x| ^ a * horizontalLaplacian u x + weightedVerticalDiv a u x := rfl

@[simp] theorem caffarelliSilvestreOp_const (a c : ℝ) (x : EuclideanSpace ℝ (Fin (N + 1))) :
    caffarelliSilvestreOp a (fun _ : EuclideanSpace ℝ (Fin (N + 1)) ↦ c) x = 0 := by
  have hpd : ∀ i : Fin (N + 1),
      partialDeriv i (fun _ : EuclideanSpace ℝ (Fin (N + 1)) ↦ c) = 0 :=
    fun i ↦ funext (partialDeriv_const i c)
  have hflux : weightedVerticalFlux a (fun _ : EuclideanSpace ℝ (Fin (N + 1)) ↦ c) = 0 := by
    ext y; simp [weightedVerticalFlux_def]
  simp [caffarelliSilvestreOp_def, horizontalLaplacian_def, weightedVerticalDiv_def, hpd, hflux]

@[simp, grind =] theorem caffarelliSilvestreOp_zero (a : ℝ) (x : EuclideanSpace ℝ (Fin (N + 1))) :
    caffarelliSilvestreOp a (0 : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) x = 0 :=
  caffarelliSilvestreOp_const a 0 x

private lemma hasDerivAt_abs_rpow {a t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ a) ((a / t) * |t| ^ a) t := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have hpos' : 0 < -t := neg_pos.mpr hneg
    have hval : a * (-t) ^ (a - 1) * (-1) = (a / t) * |t| ^ a := by
      rw [abs_of_neg hneg, Real.rpow_sub hpos', Real.rpow_one]; field_simp [ht]
    exact (hval ▸ (Real.hasDerivAt_rpow_const (p := a) (Or.inl hpos'.ne')).comp t
      (hasDerivAt_neg t)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hneg] with s hs; simp [abs_of_neg hs])
  · have hval : a * t ^ (a - 1) = (a / t) * |t| ^ a := by
      rw [abs_of_pos hpos, Real.rpow_sub hpos, Real.rpow_one]; field_simp [ht]
    exact (hval ▸ Real.hasDerivAt_rpow_const (p := a) (Or.inl hpos.ne')).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hpos] with s hs; rw [abs_of_pos hs])

/-- Off `{x_{N+1} = 0}`, the weighted vertical divergence of a `C²` function expands as
`|x_{N+1}|^a (∂_N² u + (a / x_{N+1}) ∂_N u)`. -/
theorem weightedVerticalDiv_eq_of_verticalCoord_ne_zero {a : ℝ}
    {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (N + 1))}
    (hu : ContDiffAt ℝ 2 u x) (hx : verticalCoord x ≠ 0) :
    weightedVerticalDiv a u x =
      |verticalCoord x| ^ a *
        (partialDeriv (Fin.last N) (partialDeriv (Fin.last N) u) x +
          (a / verticalCoord x) * partialDeriv (Fin.last N) u x) := by
  have hw_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (N + 1)) ↦ |verticalCoord y| ^ a)
      (((a / verticalCoord x) * |verticalCoord x| ^ a) •
        EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)) x :=
    (hasDerivAt_abs_rpow (a := a) hx).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)).hasFDerivAt
  have hu1_diff : DifferentiableAt ℝ (partialDeriv (Fin.last N) u) x :=
    (PaperLib.Analysis.PDE.ContDiffAt.partialDeriv hu (m := 1)
      (by norm_num) (Fin.last N)).differentiableAt (by norm_num)
  have hw_pd : partialDeriv (Fin.last N)
      (fun y : EuclideanSpace ℝ (Fin (N + 1)) ↦ |verticalCoord y| ^ a) x =
      (a / verticalCoord x) * |verticalCoord x| ^ a := by
    rw [partialDeriv_apply, hw_fd.fderiv]; simp
  rw [weightedVerticalDiv_def]
  change partialDeriv (Fin.last N)
    (fun y ↦ |verticalCoord y| ^ a * partialDeriv (Fin.last N) u y) x = _
  rw [partialDeriv_fun_mul (Fin.last N) hw_fd.differentiableAt hu1_diff, hw_pd]; ring

/-- Off `{x_{N+1} = 0}`, `L_a u = |x_{N+1}|^a (Δ u + (a / x_{N+1}) ∂_N u)` for `C²` `u`. -/
theorem caffarelliSilvestreOp_eq_of_verticalCoord_ne_zero {a : ℝ}
    {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (N + 1))}
    (hu : ContDiffAt ℝ 2 u x) (hx : verticalCoord x ≠ 0) :
    caffarelliSilvestreOp a u x =
      |verticalCoord x| ^ a *
        (Δ u x + (a / verticalCoord x) * partialDeriv (Fin.last N) u x) := by
  rw [caffarelliSilvestreOp_def, weightedVerticalDiv_eq_of_verticalCoord_ne_zero hu hx,
    laplacian_eq_sum_partialDeriv_of_contDiffAt hu, Fin.sum_univ_castSucc,
    ← horizontalLaplacian_def]; ring

/-- When `a = 0`, the Caffarelli–Silvestre operator reduces everywhere to `Δ u`. -/
theorem caffarelliSilvestreOp_zero_eq_laplacian {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (N + 1))} (hu : ContDiffAt ℝ 2 u x) :
    caffarelliSilvestreOp 0 u x = Δ u x := by
  have hflux : weightedVerticalFlux 0 u = partialDeriv (Fin.last N) u := by
    ext y; simp [weightedVerticalFlux_def]
  rw [caffarelliSilvestreOp_def, Real.rpow_zero, one_mul, weightedVerticalDiv_def, hflux,
    laplacian_eq_sum_partialDeriv_of_contDiffAt hu, Fin.sum_univ_castSucc,
    ← horizontalLaplacian_def]

/-! ### Neumann-Tested Distributional Formulations -/

/-- A smooth compactly supported test function on `U` satisfying the homogeneous vertical Neumann
condition `∂_N φ = 0` on `{x_{N+1} = 0}`. -/
@[expose] def IsVerticallyNeumannTestFun (U : Set (EuclideanSpace ℝ (Fin (N + 1))))
    (φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
    ∀ x', partialDeriv (Fin.last N) φ (thinEmbed x') = 0

/-- Neumann-tested distributional `L_a`-supersolution on `U`: `∫ u · L_a φ ≤ 0` for all
nonnegative `φ ∈ IsVerticallyNeumannTestFun U`.

Because `IsVerticallyNeumannTestFun` restricts to `∂_N φ = 0` on `{x_{N+1} = 0}`, this
pairing detects jumps in the weighted normal flux across `{x_{N+1} = 0}` while annihilating
value-jump dipoles across `{x_{N+1} = 0}`; for general functions, see `IsWeakLaSupersol`. -/
@[expose] def IsNeumannDistributionalLaSupersol (a : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin (N + 1))))
    (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) : Prop :=
  ∀ φ, IsVerticallyNeumannTestFun U φ → (∀ x, 0 ≤ φ x) →
    Integrable (fun x ↦ u x * caffarelliSilvestreOp a φ x) volume ∧
      ∫ x, u x * caffarelliSilvestreOp a φ x ≤ 0

/-- Neumann-tested distributional `L_a`-harmonicity on `U`: `∫ u · L_a φ = 0` for all
`φ ∈ IsVerticallyNeumannTestFun U`.

For functions in `H¹_loc(interior U, |x_{N+1}|^a dx)` or vertically even continuous functions,
this is implied by weak `L_a`-harmonicity; without `H¹_loc` regularity or vertical symmetry it is
insensitive to jump discontinuities across `{x_{N+1} = 0}` (see `IsWeakLaHarmonic`). -/
@[expose] def IsNeumannDistributionalLaHarmonic (a : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin (N + 1))))
    (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) : Prop :=
  ∀ φ, IsVerticallyNeumannTestFun U φ →
    Integrable (fun x ↦ u x * caffarelliSilvestreOp a φ x) volume ∧
      ∫ x, u x * caffarelliSilvestreOp a φ x = 0

/-- Neumann-tested distributional surface-measure equation `L_a u = g H^N ⌞ (thinEmbed '' K)` on
`U`: `∫ u · L_a φ = ∫_K g(y') φ(y', 0) dy'` for all `φ ∈ IsVerticallyNeumannTestFun U`.

For vertically even solutions with one-sided weighted normal flux `lim_{t → 0^+} t^a ∂_N u = f`,
the surface density is `g = 2 * f`. -/
@[expose] def SatisfiesNeumannSurfaceMeasureLa (a : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin (N + 1))))
    (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin N))) (g : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ φ, IsVerticallyNeumannTestFun U φ →
    Integrable (fun x ↦ u x * caffarelliSilvestreOp a φ x) volume ∧
      IntegrableOn (fun y' ↦ g y' * φ (thinEmbed y')) K volume ∧
      ∫ x, u x * caffarelliSilvestreOp a φ x = ∫ y' in K, g y' * φ (thinEmbed y')

section DistributionalAPI

variable {a : ℝ} {U V : Set (EuclideanSpace ℝ (Fin (N + 1)))}
  {u v φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
  {K : Set (EuclideanSpace ℝ (Fin N))} {g : EuclideanSpace ℝ (Fin N) → ℝ}
  {h : EuclideanSpace ℝ (Fin (N + 1))}

theorem isVerticallyNeumannTestFun_iff :
    IsVerticallyNeumannTestFun U φ ↔
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
        ∀ x', partialDeriv (Fin.last N) φ (thinEmbed x') = 0 := Iff.rfl

theorem isNeumannDistributionalLaSupersol_iff :
    IsNeumannDistributionalLaSupersol a U u ↔
      ∀ φ, IsVerticallyNeumannTestFun U φ → (∀ x, 0 ≤ φ x) →
        Integrable (fun x ↦ u x * caffarelliSilvestreOp a φ x) volume ∧
          ∫ x, u x * caffarelliSilvestreOp a φ x ≤ 0 := Iff.rfl

theorem isNeumannDistributionalLaHarmonic_iff :
    IsNeumannDistributionalLaHarmonic a U u ↔
      ∀ φ, IsVerticallyNeumannTestFun U φ →
        Integrable (fun x ↦ u x * caffarelliSilvestreOp a φ x) volume ∧
          ∫ x, u x * caffarelliSilvestreOp a φ x = 0 := Iff.rfl

theorem satisfiesNeumannSurfaceMeasureLa_iff :
    SatisfiesNeumannSurfaceMeasureLa a U u K g ↔
      ∀ φ, IsVerticallyNeumannTestFun U φ →
        Integrable (fun x ↦ u x * caffarelliSilvestreOp a φ x) volume ∧
          IntegrableOn (fun y' ↦ g y' * φ (thinEmbed y')) K volume ∧
          ∫ x, u x * caffarelliSilvestreOp a φ x = ∫ y' in K, g y' * φ (thinEmbed y') :=
  Iff.rfl

theorem IsVerticallyNeumannTestFun.mono (hφ : IsVerticallyNeumannTestFun U φ) (hUV : U ⊆ V) :
    IsVerticallyNeumannTestFun V φ := ⟨hφ.1, hφ.2.1, hφ.2.2.1.trans hUV, hφ.2.2.2⟩

theorem IsNeumannDistributionalLaHarmonic.isNeumannDistributionalLaSupersol
    (hu : IsNeumannDistributionalLaHarmonic a U u) : IsNeumannDistributionalLaSupersol a U u :=
  fun φ hφ _ ↦ let ⟨hi, heq⟩ := hu φ hφ; ⟨hi, heq.le⟩

theorem IsNeumannDistributionalLaHarmonic.mono (hu : IsNeumannDistributionalLaHarmonic a U u)
    (hVU : V ⊆ U) : IsNeumannDistributionalLaHarmonic a V u :=
  fun φ hφ ↦ hu φ (hφ.mono hVU)

theorem IsNeumannDistributionalLaSupersol.mono (hu : IsNeumannDistributionalLaSupersol a U u)
    (hVU : V ⊆ U) : IsNeumannDistributionalLaSupersol a V u :=
  fun φ hφ hnn ↦ hu φ (hφ.mono hVU) hnn

theorem SatisfiesNeumannSurfaceMeasureLa.mono
    (hu : SatisfiesNeumannSurfaceMeasureLa a U u K g) (hVU : V ⊆ U) :
    SatisfiesNeumannSurfaceMeasureLa a V u K g := fun φ hφ ↦ hu φ (hφ.mono hVU)

theorem isNeumannDistributionalLaHarmonic_zero (a : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin (N + 1)))) :
    IsNeumannDistributionalLaHarmonic a U (0 : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) :=
  fun _ _ ↦ by simp

theorem IsNeumannDistributionalLaHarmonic.add (hu : IsNeumannDistributionalLaHarmonic a U u)
    (hv : IsNeumannDistributionalLaHarmonic a U v) :
    IsNeumannDistributionalLaHarmonic a U (u + v) := fun φ hφ ↦ by
  obtain ⟨hiu, hequ⟩ := hu φ hφ; obtain ⟨hiv, heqv⟩ := hv φ hφ
  simp_rw [Pi.add_apply, add_mul]
  exact ⟨hiu.add hiv, by rw [integral_add hiu hiv, hequ, heqv, add_zero]⟩

theorem IsNeumannDistributionalLaHarmonic.neg (hu : IsNeumannDistributionalLaHarmonic a U u) :
    IsNeumannDistributionalLaHarmonic a U (-u) := fun φ hφ ↦ by
  obtain ⟨hiu, hequ⟩ := hu φ hφ; simp_rw [Pi.neg_apply, neg_mul]
  exact ⟨hiu.neg, by rw [integral_neg, hequ, neg_zero]⟩

theorem IsNeumannDistributionalLaHarmonic.sub (hu : IsNeumannDistributionalLaHarmonic a U u)
    (hv : IsNeumannDistributionalLaHarmonic a U v) :
    IsNeumannDistributionalLaHarmonic a U (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem IsNeumannDistributionalLaHarmonic.smul (c : ℝ)
    (hu : IsNeumannDistributionalLaHarmonic a U u) :
    IsNeumannDistributionalLaHarmonic a U (c • u) := fun φ hφ ↦ by
  obtain ⟨hiu, hequ⟩ := hu φ hφ; simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact ⟨hiu.const_mul c, by rw [integral_const_mul, hequ, mul_zero]⟩

theorem IsNeumannDistributionalLaSupersol.add (hu : IsNeumannDistributionalLaSupersol a U u)
    (hv : IsNeumannDistributionalLaSupersol a U v) :
    IsNeumannDistributionalLaSupersol a U (u + v) := fun φ hφ hnn ↦ by
  obtain ⟨hiu, hleu⟩ := hu φ hφ hnn; obtain ⟨hiv, hlev⟩ := hv φ hφ hnn
  simp_rw [Pi.add_apply, add_mul]
  exact ⟨hiu.add hiv, by rw [integral_add hiu hiv]; linarith⟩

theorem IsNeumannDistributionalLaSupersol.smul {c : ℝ} (hc : 0 ≤ c)
    (hu : IsNeumannDistributionalLaSupersol a U u) :
    IsNeumannDistributionalLaSupersol a U (c • u) := fun φ hφ hnn ↦ by
  obtain ⟨hiu, hleu⟩ := hu φ hφ hnn; simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact ⟨hiu.const_mul c,
    by rw [integral_const_mul]; exact mul_nonpos_of_nonneg_of_nonpos hc hleu⟩

theorem isNeumannDistributionalLaHarmonic_sub_of_satisfiesNeumannSurfaceMeasureLa
    (hu : SatisfiesNeumannSurfaceMeasureLa a U u K g)
    (hv : SatisfiesNeumannSurfaceMeasureLa a U v K g) :
    IsNeumannDistributionalLaHarmonic a U (u - v) := fun φ hφ ↦ by
  obtain ⟨hiu, _, hequ⟩ := hu φ hφ; obtain ⟨hiv, _, heqv⟩ := hv φ hφ
  simp_rw [Pi.sub_apply, sub_mul]
  exact ⟨hiu.sub hiv, by rw [integral_sub hiu hiv, hequ, heqv, sub_self]⟩

theorem SatisfiesNeumannSurfaceMeasureLa.isNeumannDistributionalLaHarmonic_of_disjoint
    (hu : SatisfiesNeumannSurfaceMeasureLa a U u K g)
    (hdisj : Disjoint U (thinEmbed '' K)) :
    IsNeumannDistributionalLaHarmonic a U u := fun φ hφ ↦ by
  obtain ⟨hiu, _, hequ⟩ := hu φ hφ
  refine ⟨hiu, hequ.trans (setIntegral_eq_zero_of_forall_eq_zero fun y' hy' ↦ ?_)⟩
  have hnot : thinEmbed y' ∉ tsupport φ :=
    fun hm ↦ Set.disjoint_left.mp hdisj (hφ.2.2.1 hm) ⟨y', hy', rfl⟩
  simp [image_eq_zero_of_notMem_tsupport hnot]

private lemma partialDeriv_translate {d : ℕ} (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (h x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun y ↦ f (y + h)) x = partialDeriv i f (x + h) := by
  simp only [partialDeriv_apply, fderiv_comp_add_right]

private lemma caffarelliSilvestreOp_translate (hh : h ∈ thinHyperplane N)
    (φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) (x : EuclideanSpace ℝ (Fin (N + 1))) :
    caffarelliSilvestreOp a (fun y ↦ φ (y + h)) x = caffarelliSilvestreOp a φ (x + h) := by
  have hv : ∀ y, verticalCoord (y + h) = verticalCoord y :=
    fun y ↦ by rw [verticalCoord_add, mem_thinHyperplane_iff.mp hh, add_zero]
  have hhl : horizontalLaplacian (fun y ↦ φ (y + h)) x = horizontalLaplacian φ (x + h) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [show partialDeriv i.castSucc (fun y ↦ φ (y + h)) =
        fun y ↦ partialDeriv i.castSucc φ (y + h) from
        funext (partialDeriv_translate i.castSucc φ h), partialDeriv_translate]
  have hflux : weightedVerticalFlux a (fun y ↦ φ (y + h)) =
      fun y ↦ weightedVerticalFlux a φ (y + h) :=
    funext fun y ↦ by simp only [weightedVerticalFlux_def, hv, partialDeriv_translate]
  rw [caffarelliSilvestreOp_def, caffarelliSilvestreOp_def, hv, hhl, weightedVerticalDiv_def,
    weightedVerticalDiv_def, hflux, partialDeriv_translate]

private lemma isVerticallyNeumannTestFun_translate_neg (hh : h ∈ thinHyperplane N)
    (hφ : IsVerticallyNeumannTestFun ((· + h) ⁻¹' U) φ) :
    IsVerticallyNeumannTestFun U (fun y ↦ φ (y + (-h))) := by
  let e := Homeomorph.addRight (-h)
  refine ⟨hφ.1.comp (contDiff_id.add contDiff_const), hφ.2.1.comp_homeomorph e, fun x hx ↦ ?_,
    fun x' ↦ ?_⟩
  · rw [show (fun y ↦ φ (y + (-h))) = φ ∘ e from rfl, tsupport_comp_eq_preimage φ e] at hx
    simpa [e, add_assoc] using hφ.2.2.1 hx
  · rw [partialDeriv_translate,
      show thinEmbed x' + (-h) = thinEmbed (x' - horizontalProj h) by
        rw [← sub_eq_add_neg, thinEmbed_sub, thinEmbed_horizontalProj_of_mem_thinHyperplane hh]]
    exact hφ.2.2.2 (x' - horizontalProj h)

private lemma integrable_and_integral_translate_horizontal (hh : h ∈ thinHyperplane N)
    (hi : Integrable (fun y ↦ u y * caffarelliSilvestreOp a (fun z ↦ φ (z + (-h))) y) volume) :
    Integrable (fun x ↦ u (x + h) * caffarelliSilvestreOp a φ x) volume ∧
      ∫ x, u (x + h) * caffarelliSilvestreOp a φ x =
        ∫ y, u y * caffarelliSilvestreOp a (fun z ↦ φ (z + (-h))) y := by
  have hneg : -h ∈ thinHyperplane N := by simp [mem_thinHyperplane_iff.mp hh]
  let F : EuclideanSpace ℝ (Fin (N + 1)) → ℝ :=
    fun y ↦ u y * caffarelliSilvestreOp a (fun z ↦ φ (z + (-h))) y
  have hrew : (fun x ↦ u (x + h) * caffarelliSilvestreOp a φ x) = fun x ↦ F (x + h) :=
    funext fun x ↦ by
      dsimp only [F]; rw [caffarelliSilvestreOp_translate hneg φ (x + h), add_neg_cancel_right]
  rw [hrew]; exact ⟨hi.comp_add_right h, integral_add_right_eq_self F h⟩

/-- Horizontal translation invariance of Neumann-tested distributional `L_a`-harmonicity. -/
theorem IsNeumannDistributionalLaHarmonic.translate_horizontal
    (hu : IsNeumannDistributionalLaHarmonic a U u) (hh : h ∈ thinHyperplane N) :
    IsNeumannDistributionalLaHarmonic a ((· + h) ⁻¹' U) (fun x ↦ u (x + h)) := fun φ hφ ↦ by
  obtain ⟨hi, heq⟩ := hu _ (isVerticallyNeumannTestFun_translate_neg hh hφ)
  obtain ⟨hi', heq'⟩ := integrable_and_integral_translate_horizontal hh hi
  exact ⟨hi', heq'.trans heq⟩

/-- Horizontal translation invariance of Neumann-tested distributional `L_a`-supersolutions. -/
theorem IsNeumannDistributionalLaSupersol.translate_horizontal
    (hu : IsNeumannDistributionalLaSupersol a U u) (hh : h ∈ thinHyperplane N) :
    IsNeumannDistributionalLaSupersol a ((· + h) ⁻¹' U) (fun x ↦ u (x + h)) :=
  fun φ hφ hnn ↦ by
    obtain ⟨hi, hle⟩ := hu _ (isVerticallyNeumannTestFun_translate_neg hh hφ)
      (fun y ↦ hnn (y + (-h)))
    obtain ⟨hi', heq'⟩ := integrable_and_integral_translate_horizontal hh hi
    exact ⟨hi', heq'.symm ▸ hle⟩

end DistributionalAPI

/-! ### Green's Identity for Vertically Even `C²` Functions (`-1 < a`) -/

private lemma hasDerivAt_comp_splitVec {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (x' : EuclideanSpace ℝ (Fin N)) (t : ℝ) (hu : DifferentiableAt ℝ u (splitVec x' t)) :
    HasDerivAt (fun s : ℝ ↦ u (splitVec x' s))
      (partialDeriv (Fin.last N) u (splitVec x' t)) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ splitVec x' s) (EuclideanSpace.single (Fin.last N) 1) t := by
    have hfun : (fun s : ℝ ↦ splitVec x' s) =
        fun s : ℝ ↦ thinEmbed x' + s • EuclideanSpace.single (Fin.last N) 1 := by
      ext s j; exact Fin.lastCases (by simp [thinEmbed_def])
        (fun i ↦ by simp [thinEmbed_def, Fin.castSucc_ne_last]) j
    rw [hfun]
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id t).smul_const (EuclideanSpace.single (Fin.last N) (1 : ℝ))).const_add
        (thinEmbed x')
  exact hu.hasFDerivAt.comp_hasDerivAt t hline

theorem partialDeriv_last_thinEmbed_eq_zero_of_isVerticallyEven
    {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hu_diff : Differentiable ℝ u)
    (heven : IsVerticallyEven u) (x' : EuclideanSpace ℝ (Fin N)) :
    partialDeriv (Fin.last N) u (thinEmbed x') = 0 := by
  let g : ℝ → ℝ := fun t ↦ u (splitVec x' t)
  have hg : HasDerivAt g (partialDeriv (Fin.last N) u (thinEmbed x')) 0 :=
    hasDerivAt_comp_splitVec x' 0 (hu_diff (thinEmbed x'))
  have hg_neg : HasDerivAt (fun t ↦ g (-t))
      (partialDeriv (Fin.last N) u (thinEmbed x') * (-1)) 0 :=
    (neg_zero (G := ℝ) ▸ hg).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have hge : (fun t ↦ g (-t)) = g :=
    funext fun t ↦ by dsimp [g]; rw [← reflectVertical_splitVec, heven]
  rw [hge] at hg_neg; linarith [hg.unique hg_neg]

theorem ae_verticalCoord_ne_zero :
    ∀ᵐ x : EuclideanSpace ℝ (Fin (N + 1)), verticalCoord x ≠ 0 := by
  rw [ae_iff, show {x : EuclideanSpace ℝ (Fin (N + 1)) | ¬verticalCoord x ≠ 0} = thinHyperplane N
    by ext x; simp only [mem_ofPred_eq, not_not, mem_thinHyperplane_iff]]
  have hpre : (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ splitVec p.1 p.2) ⁻¹' thinHyperplane N =
      Set.univ ×ˢ ({0} : Set ℝ) := by ext ⟨x', t⟩; simp
  rw [← measurePreserving_splitVec.measure_preimage
    isClosed_thinHyperplane.measurableSet.nullMeasurableSet, hpre, Measure.prod_prod]; simp

private lemma contDiff_deriv_of_two {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 (deriv g) := ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2

private lemma continuous_deriv_deriv_of_two {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    Continuous (deriv (deriv g)) :=
  ((contDiff_succ_iff_deriv (n := 0)).mp (contDiff_deriv_of_two hg)).2.2.continuous

private lemma abs_le_mul_of_deriv_bound {f f' : ℝ → ℝ} {R C t : ℝ} (hR : 0 ≤ R) (hf0 : f 0 = 0)
    (hderiv : ∀ s ∈ Icc (-R) R, HasDerivAt f (f' s) s)
    (hbound : ∀ s ∈ Icc (-R) R, |f' s| ≤ C) (ht : t ∈ Icc (-R) R) : |f t| ≤ C * |t| := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc (-R) R)
    (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) (fun s hs ↦ by simpa using hbound s hs)
    (convex_Icc _ _) ⟨by linarith, hR⟩ ht
  simpa [hf0, Real.norm_eq_abs] using hmv

private lemma abs_add_div_mul_le {a t d1 d2 C : ℝ} (ht : t ≠ 0) (hd2 : |d2| ≤ C)
    (hd1 : |d1| ≤ C * |t|) : |d2 + (a / t) * d1| ≤ (1 + |a|) * C := by
  calc |d2 + (a / t) * d1|
      ≤ |d2| + |a| / |t| * |d1| := by rw [← abs_div, ← abs_mul]; exact abs_add_le _ _
    _ ≤ C + |a| / |t| * (C * |t|) := add_le_add hd2 (mul_le_mul_of_nonneg_left hd1 (by positivity))
    _ = (1 + |a|) * C := by field_simp [abs_ne_zero.mpr ht]

theorem continuous_weightedVerticalFlux_1d {a : ℝ} (ha : -1 < a) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hg0 : deriv g 0 = 0) :
    Continuous (fun t : ℝ ↦ |t| ^ a * deriv g t) := by
  rw [continuous_iff_continuousAt]; intro t
  by_cases ht : t = 0
  · subst ht; rw [ContinuousAt, abs_zero, hg0, mul_zero]
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuous_deriv_deriv_of_two hg).continuousOn (s := Icc (-1) 1))
    let C : ℝ := max M 0
    have hcont : Continuous (fun s : ℝ ↦ C * |s| ^ (a + 1)) :=
      continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
    refine squeeze_zero_norm' ?_ (by
      simpa [ContinuousAt, Real.zero_rpow (by linarith : a + 1 ≠ 0)] using
        hcont.continuousAt (x := (0 : ℝ)))
    filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one] with s hs
    by_cases hs0 : s = 0
    · simp [hs0, hg0, Real.zero_rpow (by linarith : a + 1 ≠ 0)]
    · have hmv := abs_le_mul_of_deriv_bound (f := deriv g) (f' := deriv (deriv g)) (R := 1)
        (C := C) zero_le_one hg0
        (fun r _ ↦ ((contDiff_deriv_of_two hg).differentiable (by simp) r).hasDerivAt)
        (fun r hr ↦ (hM r hr).trans (le_max_left M (0 : ℝ))) hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) a)]
      calc |s| ^ a * |deriv g s|
          ≤ |s| ^ a * (C * |s|) := mul_le_mul_of_nonneg_left hmv (Real.rpow_nonneg (abs_nonneg s) a)
        _ = C * |s| ^ (a + 1) := by rw [Real.rpow_add_one (abs_ne_zero.mpr hs0)]; ring
  · exact (hasDerivAt_abs_rpow (a := a) ht).continuousAt.mul
      (contDiff_deriv_of_two hg).continuous.continuousAt

theorem intervalIntegrable_abs_rpow {a b c : ℝ} (ha : -1 < a) :
    IntervalIntegrable (fun t : ℝ ↦ |t| ^ a) volume b c := by
  have hpos : ∀ R : ℝ, IntervalIntegrable (fun t : ℝ ↦ |t| ^ a) volume 0 R := fun R ↦ by
    rcases le_total 0 R with hR | hR
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp
        (intervalIntegral.intervalIntegrable_rpow' ha)).congr_fun
        (fun t ht ↦ by rw [abs_of_pos ht.1]) measurableSet_Ioc
    · have h1 : IntervalIntegrable (fun t : ℝ ↦ (-t) ^ a) volume 0 R := by
        simpa using (IntervalIntegrable.iff_comp_neg (a := 0) (b := -R)
          (f := fun t : ℝ ↦ t ^ a) (by simp)).mp (intervalIntegral.intervalIntegrable_rpow' ha)
      refine IntervalIntegrable.symm ?_; rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp h1.symm).congr_fun
        (fun t ht ↦ by by_cases ht0 : t = 0; · simp [ht0]
                       · rw [abs_of_neg (lt_of_le_of_ne ht.2 ht0)]) measurableSet_Ioc
  exact (hpos b).symm.trans (hpos c)

theorem intervalIntegrable_weightedDiv_1d {a : ℝ} (ha : -1 < a) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hg0 : deriv g 0 = 0) (b c : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ |t| ^ a * (deriv (deriv g) t + (a / t) * deriv g t))
      volume b c := by
  let R : ℝ := max |b| |c|
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_deriv_deriv_of_two hg).continuousOn (s := Icc (-R) R))
  have hmeas : Measurable (fun t : ℝ ↦ |t| ^ a * (deriv (deriv g) t + (a / t) * deriv g t)) :=
    (continuous_abs.measurable.pow_const a).mul ((continuous_deriv_deriv_of_two hg).measurable.add
      ((measurable_const.div measurable_id).mul (contDiff_deriv_of_two hg).continuous.measurable))
  refine ((intervalIntegrable_abs_rpow ha).const_mul ((1 + |a|) * max M 0)).mono_fun'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae (show ∀ᵐ t : ℝ, t ≠ 0 from by rw [ae_iff]; simp)] with t ht ht0
  have htR : t ∈ Icc (-R) R :=
    ⟨(le_min (by linarith [neg_abs_le b, le_max_left |b| |c|])
      (by linarith [neg_abs_le c, le_max_right |b| |c|])).trans ht.1.le,
     ht.2.trans (max_le ((le_abs_self b).trans (le_max_left _ _))
      ((le_abs_self c).trans (le_max_right _ _)))⟩
  have hmv := abs_le_mul_of_deriv_bound (f := deriv g) (f' := deriv (deriv g)) (R := R)
    (C := max M 0) ((abs_nonneg b).trans (le_max_left _ _)) hg0
    (fun s _ ↦ ((contDiff_deriv_of_two hg).differentiable (by simp) s).hasDerivAt)
    (fun s hs ↦ (hM s hs).trans (le_max_left M (0 : ℝ))) htR
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) a),
    mul_comm ((1 + |a|) * max M 0)]
  exact mul_le_mul_of_nonneg_left
    (abs_add_div_mul_le ht0 ((hM t htR).trans (le_max_left _ _)) hmv)
    (Real.rpow_nonneg (abs_nonneg t) a)

private lemma vertical_ibp_side_1d {a b c : ℝ} (ha : -1 < a) (hbc : b ≤ c)
    (h0not : (0 : ℝ) ∉ Ioo b c) {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hf0 : deriv f 0 = 0) (hg0 : deriv g 0 = 0)
    (hb : f b * (|b| ^ a * deriv g b) = 0 ∧ (|b| ^ a * deriv f b) * g b = 0)
    (hc : f c * (|c| ^ a * deriv g c) = 0 ∧ (|c| ^ a * deriv f c) * g c = 0) :
    ∫ t in b..c, f t * (|t| ^ a * (deriv (deriv g) t + (a / t) * deriv g t)) =
      ∫ t in b..c, (|t| ^ a * (deriv (deriv f) t + (a / t) * deriv f t)) * g t := by
  have hfd : ∀ {h : ℝ → ℝ}, ContDiff ℝ 2 h → ∀ t ∈ Ioo b c,
      HasDerivAt (fun s ↦ |s| ^ a * deriv h s)
        (|t| ^ a * (deriv (deriv h) t + (a / t) * deriv h t)) t := fun {h} hh t ht ↦ by
    convert (hasDerivAt_abs_rpow (a := a) (fun h0 ↦ h0not (h0 ▸ ht))).mul
      ((contDiff_deriv_of_two hh).differentiable (by simp) t).hasDerivAt using 1; ring
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := f) (v := fun s ↦ |s| ^ a * deriv g s)
    hf.continuous.continuousOn (continuous_weightedVerticalFlux_1d ha hg hg0).continuousOn
    (fun t _ ↦ (hf.differentiable (by simp) t).hasDerivAt)
    (fun t ht ↦ hfd hg t (by rwa [min_eq_left hbc, max_eq_right hbc] at ht))
    ((contDiff_deriv_of_two hf).continuous.intervalIntegrable b c)
    (intervalIntegrable_weightedDiv_1d ha hg hg0 b c)
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun s ↦ |s| ^ a * deriv f s) (v := g)
    (continuous_weightedVerticalFlux_1d ha hf hf0).continuousOn hg.continuous.continuousOn
    (fun t ht ↦ hfd hf t (by rwa [min_eq_left hbc, max_eq_right hbc] at ht))
    (fun t _ ↦ (hg.differentiable (by simp) t).hasDerivAt)
    (intervalIntegrable_weightedDiv_1d ha hf hf0 b c)
    ((contDiff_deriv_of_two hg).continuous.intervalIntegrable b c)
  have hswap : (∫ t in b..c, deriv f t * (|t| ^ a * deriv g t)) =
      ∫ t in b..c, (|t| ^ a * deriv f t) * deriv g t :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [h1, hswap, h2, hc.1, hb.1, hc.2, hb.2]; ring

private lemma integral_eq_intervalIntegral_of_ae_vanish {R : ℝ} (hR : 0 ≤ R) {F G : ℝ → ℝ}
    (hae : F =ᵐ[volume] G) (hF : ∀ t, R ≤ |t| → F t = 0) :
    ∫ t : ℝ, F t = ∫ t in (-R)..R, G t := by
  rw [intervalIntegral.integral_of_le (by linarith),
    ← setIntegral_congr_ae measurableSet_Ioc (hae.mono fun t ht _ ↦ ht)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ hF t ?_).symm
  simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
  rcases ht with h | h
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

private lemma isCompact_splitBox (R : ℝ) :
    IsCompact {y : EuclideanSpace ℝ (Fin (N + 1)) |
      ‖horizontalProj y‖ ≤ R ∧ |verticalCoord y| ≤ R} := by
  have hEq : {y : EuclideanSpace ℝ (Fin (N + 1)) |
      ‖horizontalProj y‖ ≤ R ∧ |verticalCoord y| ≤ R} =
      splitVecCLE '' (closedBall (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Icc (-R) R) := by
    ext y; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(horizontalProj y, verticalCoord y),
        ⟨by simpa [mem_closedBall_zero_iff] using h1, abs_le.mp h2⟩,
        splitVec_horizontalProj_verticalCoord y⟩,
      fun ⟨⟨_, _⟩, ⟨h1, h2⟩, h⟩ ↦ h ▸ ⟨by simpa [mem_closedBall_zero_iff] using h1,
        by simpa [abs_le] using h2⟩⟩
  rw [hEq]; exact ((isCompact_closedBall 0 R).prod isCompact_Icc).image splitVecCLE.continuous

theorem integrable_of_box_rpow_bound {a R M : ℝ} (ha : -1 < a) (hR : 0 ≤ R)
    {F : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hmeas : AEStronglyMeasurable F volume)
    (hvan : ∀ x, ¬(‖horizontalProj x‖ ≤ R ∧ |verticalCoord x| ≤ R) → F x = 0)
    (hbound : ∀ x, ‖horizontalProj x‖ ≤ R → |verticalCoord x| ≤ R → verticalCoord x ≠ 0 →
      ‖F x‖ ≤ M * |verticalCoord x| ^ a) : Integrable F volume := by
  let B : Set (EuclideanSpace ℝ (Fin (N + 1))) :=
    {y | ‖horizontalProj y‖ ≤ R ∧ |verticalCoord y| ≤ R}
  have hint_x' : Integrable
      ((closedBall (0 : EuclideanSpace ℝ (Fin N)) R).indicator fun _ ↦ M) volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hint_t : Integrable ((Icc (-R) R).indicator fun t : ℝ ↦ |t| ^ a) volume := by
    have hi : IntegrableOn (fun t : ℝ ↦ |t| ^ a) (Ioc (-R) R) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
        (intervalIntegrable_abs_rpow ha)
    exact (by rwa [integrableOn_Icc_iff_integrableOn_Ioc] :
      IntegrableOn (fun t : ℝ ↦ |t| ^ a) (Icc (-R) R) volume).integrable_indicator measurableSet_Icc
  have hint_dom : Integrable (B.indicator (fun y ↦ M * |verticalCoord y| ^ a)) volume := by
    rw [← (measurePreserving_splitVec (N := N)).integrable_comp_emb
      (splitVecCLE (N := N)).toHomeomorph.measurableEmbedding]
    refine (hint_x'.mul_prod hint_t).congr (Eventually.of_forall fun ⟨x', t⟩ ↦ ?_)
    by_cases hx' : x' ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R <;>
      by_cases ht : t ∈ Icc (-R) R
    · have hmem : splitVec x' t ∈ B :=
        ⟨by simpa [mem_closedBall_zero_iff] using hx', by simpa [abs_le] using ht⟩
      simp [hx', ht, hmem]
    · simp [ht, show splitVec x' t ∉ B from fun h ↦ ht (abs_le.mp (by simpa using h.2))]
    · simp [hx', show splitVec x' t ∉ B from
        fun h ↦ hx' (by simpa [mem_closedBall_zero_iff] using h.1)]
    · simp [hx', ht, show splitVec x' t ∉ B from
        fun h ↦ hx' (by simpa [mem_closedBall_zero_iff] using h.1)]
  refine hint_dom.mono' hmeas (ae_verticalCoord_ne_zero.mono fun x hx ↦ ?_)
  by_cases hB : x ∈ B
  · rw [indicator_of_mem hB]; exact hbound x hB.1 hB.2 hx
  · rw [indicator_of_notMem hB, hvan x hB, norm_zero]

theorem continuous_horizontalLaplacian {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hu : ContDiff ℝ 2 u) : Continuous (horizontalLaplacian u) :=
  (ContDiff.sum fun i _ ↦
    PaperLib.Analysis.PDE.ContDiff.partialDeriv
      (PaperLib.Analysis.PDE.ContDiff.partialDeriv hu (m := 1) (by norm_num) i.castSucc)
      (m := 0) (by norm_num) i.castSucc).continuous

theorem exists_box_bound_of_contDiff_two {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hu : ContDiff ℝ 2 u) (hu0 : ∀ x', partialDeriv (Fin.last N) u (thinEmbed x') = 0)
    (a R : ℝ) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ x, ‖horizontalProj x‖ ≤ R → |verticalCoord x| ≤ R → |horizontalLaplacian u x| ≤ M₁) ∧
      (∀ x, ‖horizontalProj x‖ ≤ R → |verticalCoord x| ≤ R → verticalCoord x ≠ 0 →
        |weightedVerticalDiv a u x| ≤ M₂ * |verticalCoord x| ^ a) := by
  have hdd_cont : Continuous (partialDeriv (Fin.last N) (partialDeriv (Fin.last N) u)) :=
    (PaperLib.Analysis.PDE.ContDiff.partialDeriv
      (PaperLib.Analysis.PDE.ContDiff.partialDeriv hu (m := 1) (by norm_num) (Fin.last N))
      (m := 0) (by norm_num) (Fin.last N)).continuous
  obtain ⟨M₁, hM₁⟩ := (isCompact_splitBox R).exists_bound_of_continuousOn
    (continuous_horizontalLaplacian hu).continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_splitBox R).exists_bound_of_continuousOn hdd_cont.continuousOn
  refine ⟨max M₁ 0, (1 + |a|) * max M₂ 0, le_max_right _ _, by positivity,
    fun x h1 h2 ↦ (hM₁ x ⟨h1, h2⟩).trans (le_max_left _ _), fun x h1 h2 hne ↦ ?_⟩
  rw [weightedVerticalDiv_eq_of_verticalCoord_ne_zero hu.contDiffAt hne, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) a), mul_comm ((1 + |a|) * max M₂ 0)]
  have hdu := abs_le_mul_of_deriv_bound (f := fun s ↦ partialDeriv (Fin.last N) u
      (splitVec (horizontalProj x) s))
    (f' := fun s ↦ partialDeriv (Fin.last N) (partialDeriv (Fin.last N) u)
      (splitVec (horizontalProj x) s))
    (R := R) (C := max M₂ 0) ((abs_nonneg _).trans h2) (by simpa [← thinEmbed_def] using hu0 _)
    (fun s _ ↦ hasDerivAt_comp_splitVec (horizontalProj x) s
      ((PaperLib.Analysis.PDE.ContDiff.partialDeriv hu (m := 1) (by norm_num)
        (Fin.last N)).differentiable (by simp) _))
    (fun s hs ↦ (hM₂ _ ⟨by simpa using h1, by simpa [abs_le] using hs⟩).trans (le_max_left _ _))
    (abs_le.mp h2)
  rw [splitVec_horizontalProj_verticalCoord] at hdu
  exact mul_le_mul_of_nonneg_left
    (abs_add_div_mul_le hne ((hM₂ x ⟨h1, h2⟩).trans (le_max_left _ _)) hdu)
    (Real.rpow_nonneg (abs_nonneg _) a)

theorem aestronglyMeasurable_weightedVerticalDiv (a : ℝ)
    {f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hf : ContDiff ℝ 2 f) :
    AEStronglyMeasurable (weightedVerticalDiv a f) volume :=
  (((continuous_abs.comp continuous_verticalCoord).measurable.pow_const a).mul
    ((PaperLib.Analysis.PDE.ContDiff.partialDeriv
      (PaperLib.Analysis.PDE.ContDiff.partialDeriv hf (m := 1) (by norm_num) (Fin.last N))
      (m := 0) (by norm_num) (Fin.last N)).continuous.measurable.add
      ((measurable_const.div continuous_verticalCoord.measurable).mul
        ((PaperLib.Analysis.PDE.ContDiff.partialDeriv hf (m := 1) (by norm_num)
          (Fin.last N)).continuous.measurable)))).aestronglyMeasurable.congr
    (ae_verticalCoord_ne_zero.mono fun x hx ↦
      (weightedVerticalDiv_eq_of_verticalCoord_ne_zero hf.contDiffAt hx).symm)

theorem horizontalLaplacian_eq_zero_of_notMem_tsupport
    {φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (N + 1))}
    (hx : x ∉ tsupport φ) : horizontalLaplacian φ x = 0 := by
  have h0 := notMem_tsupport_iff_eventuallyEq.mp hx
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h1 : partialDeriv i.castSucc φ =ᶠ[𝓝 x] 0 :=
    h0.eventually_nhds.mono fun y hy ↦ by
      rw [partialDeriv_congr_nhds i.castSucc hy, partialDeriv_zero]; rfl
  rw [partialDeriv_congr_nhds i.castSucc h1, partialDeriv_zero]

theorem weightedVerticalDiv_eq_zero_of_notMem_tsupport (a : ℝ)
    {φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (N + 1))}
    (hx : x ∉ tsupport φ) : weightedVerticalDiv a φ x = 0 := by
  have h0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have hflux : weightedVerticalFlux a φ =ᶠ[𝓝 x] 0 :=
    h0.eventually_nhds.mono fun y hy ↦ by
      simp [weightedVerticalFlux_def, partialDeriv_congr_nhds (Fin.last N) hy]
  rw [weightedVerticalDiv_def, partialDeriv_congr_nhds (Fin.last N) hflux, partialDeriv_zero]

private lemma integrable_mul_partialDeriv_parts {a : ℝ} (ha : -1 < a)
    {u φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hu : ContDiff ℝ 2 u) (hu0 : ∀ x', partialDeriv (Fin.last N) u (thinEmbed x') = 0)
    (hφ : IsVerticallyNeumannTestFun Set.univ φ) :
    Integrable (fun x ↦ u x * (|verticalCoord x| ^ a * horizontalLaplacian φ x)) volume ∧
    Integrable (fun x ↦ u x * weightedVerticalDiv a φ x) volume ∧
    Integrable (fun x ↦ |verticalCoord x| ^ a * horizontalLaplacian u x * φ x) volume ∧
    Integrable (fun x ↦ weightedVerticalDiv a u x * φ x) volume := by
  obtain ⟨R₀, hR₀⟩ := hφ.2.1.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (N + 1)))
  let R : ℝ := max R₀ 1; have hR0 : 0 ≤ R := by positivity
  have hts : tsupport φ ⊆ {y | ‖horizontalProj y‖ ≤ R ∧ |verticalCoord y| ≤ R} := fun y hy ↦ by
    have hnorm : ‖y‖ ≤ R := (mem_closedBall_zero_iff.mp (hR₀ hy)).trans (le_max_left _ _)
    exact ⟨(norm_horizontalProj_le y).trans hnorm, (abs_verticalCoord_le_norm y).trans hnorm⟩
  have hφ2 : ContDiff ℝ 2 φ := hφ.1.of_le (by simp)
  obtain ⟨M₁φ, M₂φ, _, _, hhlφ, hvdφ⟩ := exists_box_bound_of_contDiff_two hφ2 hφ.2.2.2 a R
  obtain ⟨M₁u, M₂u, _, _, hhlu, hvdu⟩ := exists_box_bound_of_contDiff_two hu hu0 a R
  obtain ⟨Mu, hMu⟩ :=
    (isCompact_splitBox R).exists_bound_of_continuousOn hu.continuous.continuousOn
  obtain ⟨Mφ, hMφ⟩ :=
    (isCompact_splitBox R).exists_bound_of_continuousOn hφ2.continuous.continuousOn
  have hw_m : Measurable (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ |verticalCoord x| ^ a) :=
    (continuous_abs.comp continuous_verticalCoord).measurable.pow_const a
  have hmeas_vd := @aestronglyMeasurable_weightedVerticalDiv N a
  have hhlφ_zero : ∀ x, ¬(‖horizontalProj x‖ ≤ R ∧ |verticalCoord x| ≤ R) →
      horizontalLaplacian φ x = 0 := fun x hx ↦
    horizontalLaplacian_eq_zero_of_notMem_tsupport fun h ↦ hx (hts h)
  have hvdφ_zero : ∀ x, ¬(‖horizontalProj x‖ ≤ R ∧ |verticalCoord x| ≤ R) →
      weightedVerticalDiv a φ x = 0 := fun x hx ↦
    weightedVerticalDiv_eq_zero_of_notMem_tsupport a fun h ↦ hx (hts h)
  have hbox : ∀ {F G : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} {A B : ℝ}, 0 ≤ A →
      AEStronglyMeasurable F volume → AEStronglyMeasurable G volume →
      (∀ x, ¬(‖horizontalProj x‖ ≤ R ∧ |verticalCoord x| ≤ R) → F x * G x = 0) →
      (∀ x, ‖horizontalProj x‖ ≤ R → |verticalCoord x| ≤ R → verticalCoord x ≠ 0 →
        |F x| ≤ A ∧ |G x| ≤ B * |verticalCoord x| ^ a) →
      Integrable (fun x ↦ F x * G x) volume := fun {F G A B} hA hF hG hvan hbd ↦
    integrable_of_box_rpow_bound (R := R) (M := A * B) ha hR0 (hF.mul hG) hvan fun x h1 h2 hne ↦ by
      obtain ⟨hFA, hGB⟩ := hbd x h1 h2 hne; rw [Real.norm_eq_abs, abs_mul, mul_assoc]
      exact mul_le_mul hFA hGB (abs_nonneg _) hA
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hbox (le_max_right Mu 0) hu.continuous.aestronglyMeasurable
      (hw_m.mul (continuous_horizontalLaplacian hφ2).measurable).aestronglyMeasurable
      (fun x hx ↦ by rw [hhlφ_zero x hx, mul_zero, mul_zero]) fun x h1 h2 _ ↦
        ⟨(hMu x ⟨h1, h2⟩).trans (le_max_left Mu 0), by
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) a), mul_comm M₁φ]
          exact mul_le_mul_of_nonneg_left (hhlφ x h1 h2) (Real.rpow_nonneg (abs_nonneg _) a)⟩
  · exact hbox (le_max_right Mu 0) hu.continuous.aestronglyMeasurable (hmeas_vd hφ2)
      (fun x hx ↦ by rw [hvdφ_zero x hx, mul_zero]) fun x h1 h2 hne ↦
        ⟨(hMu x ⟨h1, h2⟩).trans (le_max_left Mu 0), hvdφ x h1 h2 hne⟩
  · simpa only [mul_comm (|verticalCoord _| ^ a * horizontalLaplacian u _) (φ _)] using
      hbox (G := fun x ↦ |verticalCoord x| ^ a * horizontalLaplacian u x) (le_max_right Mφ 0)
        hφ2.continuous.aestronglyMeasurable
        (hw_m.mul (continuous_horizontalLaplacian hu).measurable).aestronglyMeasurable
        (fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hts h), zero_mul])
        fun x h1 h2 _ ↦ ⟨(hMφ x ⟨h1, h2⟩).trans (le_max_left Mφ 0), by
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) a), mul_comm M₁u]
          exact mul_le_mul_of_nonneg_left (hhlu x h1 h2) (Real.rpow_nonneg (abs_nonneg _) a)⟩
  · simpa only [mul_comm (weightedVerticalDiv a u _) (φ _)] using
      hbox (le_max_right Mφ 0) hφ2.continuous.aestronglyMeasurable (hmeas_vd hu)
        (fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hts h), zero_mul])
        fun x h1 h2 hne ↦ ⟨(hMφ x ⟨h1, h2⟩).trans (le_max_left Mφ 0), hvdu x h1 h2 hne⟩

private lemma hasCompactSupport_partialDeriv {d : ℕ} (i : Fin d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hsupp : HasCompactSupport g) :
    HasCompactSupport (partialDeriv i g) := by
  rw [partialDeriv_def]
  exact HasCompactSupport.comp_left (g := fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single i 1)) (hsupp.fderiv ℝ) rfl

private lemma integral_mul_partialDeriv_eq_neg {d : ℕ} (i : Fin d)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsupp : HasCompactSupport g) :
    ∫ x, f x * partialDeriv i g x = -∫ x, partialDeriv i f x * g x := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ k =>
    obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (k + 1)))
    let R : ℝ := max R₀ 0 + 1; have hR0 : 0 ≤ R := by linarith [le_max_right R₀ 0]
    let emb : ℝ × (Fin k → ℝ) → EuclideanSpace ℝ (Fin (k + 1)) :=
      fun p ↦ WithLp.toLp 2 (i.insertNth p.1 p.2)
    have hmp : MeasurePreserving emb (volume.prod volume) volume :=
      (PiLp.volume_preserving_toLp (Fin (k + 1))).comp
        (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i).symm
    have hme : MeasurableEmbedding emb :=
      (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).measurableEmbedding.comp
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i).symm.measurableEmbedding
    have hi1 : Integrable (fun p ↦ f (emb p) * partialDeriv i g (emb p)) (volume.prod volume) :=
      (hmp.integrable_comp_emb hme).mpr
        ((hf.continuous.mul
          (PaperLib.Analysis.PDE.ContDiff.partialDeriv hg (m := 0) (by norm_num) i).continuous
          ).integrable_of_hasCompactSupport (hasCompactSupport_partialDeriv i hsupp).mul_left)
    have hi2 : Integrable (fun p ↦ partialDeriv i f (emb p) * g (emb p)) (volume.prod volume) :=
      (hmp.integrable_comp_emb hme).mpr
        (((PaperLib.Analysis.PDE.ContDiff.partialDeriv hf (m := 0)
            (by norm_num) i).continuous.mul hg.continuous
          ).integrable_of_hasCompactSupport hsupp.mul_left)
    rw [← hmp.integral_comp hme (fun x ↦ f x * partialDeriv i g x),
      ← hmp.integral_comp hme (fun x ↦ partialDeriv i f x * g x),
      integral_prod_symm _ hi1, integral_prod_symm _ hi2, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hline : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ emb (t, y)) (EuclideanSpace.single i 1) s := by
      intro s
      have hfun : (fun t : ℝ ↦ emb (t, y)) =
          fun t : ℝ ↦ emb (0, y) + t • EuclideanSpace.single i 1 := by
        ext t j; refine i.succAboveCases (by simp [emb])
          (fun m ↦ by simp [emb, Fin.succAbove_ne]) j
      rw [hfun]; simpa only [one_smul, id_eq] using
        ((hasDerivAt_id s).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add (emb (0, y))
    have hvan : ∀ s : ℝ, R ≤ |s| → g (emb (s, y)) = 0 ∧ partialDeriv i g (emb (s, y)) = 0 := by
      intro s hs
      have hnot : emb (s, y) ∉ tsupport g := fun hm ↦ by
        have hle : ‖emb (s, y)‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hR₀ hm)
        have hsi : |s| ≤ ‖emb (s, y)‖ := by simpa [emb] using PiLp.norm_apply_le (emb (s, y)) i
        linarith [le_max_left R₀ 0]
      exact ⟨image_eq_zero_of_notMem_tsupport hnot,
        by rw [partialDeriv_congr_nhds i (notMem_tsupport_iff_eventuallyEq.mp hnot),
          partialDeriv_zero]⟩
    dsimp only
    rw [integral_eq_intervalIntegral_of_ae_vanish hR0 EventuallyEq.rfl
          (fun s hs ↦ by rw [(hvan s hs).2, mul_zero]),
      integral_eq_intervalIntegral_of_ae_vanish hR0 EventuallyEq.rfl
          (fun s hs ↦ by rw [(hvan s hs).1, mul_zero])]
    have hcl : Continuous (fun s : ℝ ↦ emb (s, y)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
        i.succAboveCases (by simp only [Fin.insertNth_apply_same]; exact continuous_id)
          (fun _ ↦ by simp only [Fin.insertNth_apply_succAbove]; exact continuous_const) j)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -R) (b := R)
      (u := fun s ↦ f (emb (s, y))) (v := fun s ↦ g (emb (s, y)))
      (u' := fun s ↦ partialDeriv i f (emb (s, y))) (v' := fun s ↦ partialDeriv i g (emb (s, y)))
      (fun s _ ↦ (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hline s))
      (fun s _ ↦ (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hline s))
      (((PaperLib.Analysis.PDE.ContDiff.partialDeriv hf (m := 0)
        (by norm_num) i).continuous.comp hcl).intervalIntegrable _ _)
      (((PaperLib.Analysis.PDE.ContDiff.partialDeriv hg (m := 0)
        (by norm_num) i).continuous.comp hcl).intervalIntegrable _ _)
    rw [hibp, (hvan R (by rw [abs_of_nonneg hR0])).1,
      (hvan (-R) (by rw [abs_neg, abs_of_nonneg hR0])).1]; ring

private lemma contDiff_splitVec_slice (t : ℝ) :
    ContDiff ℝ 2 (fun x' : EuclideanSpace ℝ (Fin N) ↦ splitVec x' t) :=
  (splitVecCLE (N := N)).contDiff.comp (contDiff_id.prodMk contDiff_const)

private lemma hasCompactSupport_splitVec_slice {g : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hg : HasCompactSupport g) (t : ℝ) : HasCompactSupport (fun x' ↦ g (splitVec x' t)) := by
  obtain ⟨R, hR⟩ := hg.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (N + 1)))
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x' hx' ↦ ?_
  have hmem : ‖splitVec x' t‖ ≤ R := mem_closedBall_zero_iff.mp (hR (subset_tsupport g hx'))
  have hle : ‖x'‖ ≤ ‖splitVec x' t‖ := by simpa using norm_horizontalProj_le (splitVec x' t)
  exact mem_closedBall_zero_iff.mpr (hle.trans hmem)

private lemma partialDeriv_splitVec_slice (t : ℝ) {f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (i : Fin N) (x' : EuclideanSpace ℝ (Fin N)) (hf : DifferentiableAt ℝ f (splitVec x' t)) :
    partialDeriv i (fun y' ↦ f (splitVec y' t)) x' = partialDeriv i.castSucc f (splitVec x' t) := by
  have hfd : HasFDerivAt (fun y' ↦ splitVec y' t)
      (splitVecCLE.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))).prod 0)) x' :=
    splitVecCLE.hasFDerivAt.comp x' ((hasFDerivAt_id x').prodMk (hasFDerivAt_const t x'))
  have hcomp : HasFDerivAt (fun y' ↦ f (splitVec y' t))
      ((fderiv ℝ f (splitVec x' t)).comp
        (splitVecCLE.toContinuousLinearMap.comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))).prod 0))) x' :=
    hf.hasFDerivAt.comp x' hfd
  rw [partialDeriv_apply, hcomp.fderiv, partialDeriv_apply]
  change fderiv ℝ f (splitVec x' t) (splitVec (EuclideanSpace.single i 1) 0) = _
  congr 1; ext j; exact Fin.lastCases (by simp [Fin.castSucc_ne_last])
    (fun m ↦ by rw [splitVec_castSucc]; simp [PiLp.single_apply, Fin.castSucc_inj]) j

private lemma partialDeriv2_splitVec_slice (t : ℝ) {f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hf : ContDiff ℝ 2 f) (i : Fin N) :
    partialDeriv i (partialDeriv i (fun y' ↦ f (splitVec y' t))) =
      fun y' ↦ partialDeriv i.castSucc (partialDeriv i.castSucc f) (splitVec y' t) := by
  rw [show partialDeriv i (fun y' ↦ f (splitVec y' t)) =
      fun y' ↦ partialDeriv i.castSucc f (splitVec y' t) from
    funext fun y' ↦ partialDeriv_splitVec_slice t i y' (hf.differentiable (by simp) _)]
  exact funext fun y' ↦ partialDeriv_splitVec_slice t i y'
    ((PaperLib.Analysis.PDE.ContDiff.partialDeriv hf (m := 1) (by norm_num)
      i.castSucc).differentiable (by simp) _)

private lemma integral_horizontalLaplacian_slice_ibp (t : ℝ)
    {u φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hu : ContDiff ℝ 2 u) (hφ2 : ContDiff ℝ 2 φ)
    (hsupp : HasCompactSupport φ) :
    ∫ x', u (splitVec x' t) * horizontalLaplacian φ (splitVec x' t) =
      ∫ x', horizontalLaplacian u (splitVec x' t) * φ (splitVec x' t) := by
  let slice : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (N + 1)) := fun x' ↦ splitVec x' t
  have hslice_cd := contDiff_splitVec_slice (N := N) t
  have hsupp_slice := hasCompactSupport_splitVec_slice hsupp t
  simp_rw [horizontalLaplacian_def, Finset.mul_sum, Finset.sum_mul]
  have hintL : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun x' ↦ u (slice x') *
        partialDeriv i.castSucc (partialDeriv i.castSucc φ) (slice x')) volume := fun i _ ↦
    ((hu.continuous.comp hslice_cd.continuous).mul
      ((PaperLib.Analysis.PDE.ContDiff.partialDeriv
        (PaperLib.Analysis.PDE.ContDiff.partialDeriv hφ2 (m := 1) (by norm_num) i.castSucc)
        (m := 0) (by norm_num) i.castSucc).continuous.comp hslice_cd.continuous)
      ).integrable_of_hasCompactSupport
      (hasCompactSupport_splitVec_slice (hasCompactSupport_partialDeriv i.castSucc
        (hasCompactSupport_partialDeriv i.castSucc hsupp)) t).mul_left
  have hintR : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun x' ↦ partialDeriv i.castSucc (partialDeriv i.castSucc u) (slice x') *
        φ (slice x')) volume := fun i _ ↦
    (((PaperLib.Analysis.PDE.ContDiff.partialDeriv
        (PaperLib.Analysis.PDE.ContDiff.partialDeriv hu (m := 1) (by norm_num) i.castSucc)
        (m := 0) (by norm_num) i.castSucc).continuous.comp hslice_cd.continuous).mul
      (hφ2.continuous.comp hslice_cd.continuous)).integrable_of_hasCompactSupport
      hsupp_slice.mul_left
  rw [integral_finsetSum Finset.univ hintL, integral_finsetSum Finset.univ hintR]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := integral_mul_partialDeriv_eq_neg i ((hu.comp hslice_cd).of_le (by norm_num))
    (PaperLib.Analysis.PDE.ContDiff.partialDeriv (hφ2.comp hslice_cd) (m := 1) (by norm_num) i)
    (hasCompactSupport_partialDeriv i hsupp_slice)
  have h2 := integral_mul_partialDeriv_eq_neg i
    (PaperLib.Analysis.PDE.ContDiff.partialDeriv (hu.comp hslice_cd) (m := 1) (by norm_num) i)
    ((hφ2.comp hslice_cd).of_le (by norm_num)) hsupp_slice
  have hcomb : ∫ x', u (slice x') * partialDeriv i (partialDeriv i (fun y' ↦ φ (slice y'))) x' =
      ∫ x', partialDeriv i (partialDeriv i (fun y' ↦ u (slice y'))) x' * φ (slice x') := by
    change ∫ x', (u ∘ slice) x' * partialDeriv i (partialDeriv i (φ ∘ slice)) x' =
      ∫ x', partialDeriv i (partialDeriv i (u ∘ slice)) x' * (φ ∘ slice) x'
    rw [h1, h2, neg_neg]
  simpa only [slice, partialDeriv2_splitVec_slice t hφ2 i,
    partialDeriv2_splitVec_slice t hu i] using hcomb

private lemma integral_horizontalLaplacian_ibp {a : ℝ}
    {u φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hu : ContDiff ℝ 2 u)
    (hφ : IsVerticallyNeumannTestFun Set.univ φ)
    (hi1 : Integrable (fun x ↦ u x * (|verticalCoord x| ^ a * horizontalLaplacian φ x)) volume)
    (hi3 : Integrable (fun x ↦ |verticalCoord x| ^ a * horizontalLaplacian u x * φ x) volume) :
    ∫ x, u x * (|verticalCoord x| ^ a * horizontalLaplacian φ x) =
      ∫ x, |verticalCoord x| ^ a * horizontalLaplacian u x * φ x := by
  have hms : MeasurableEmbedding (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ splitVec p.1 p.2) :=
    (splitVecCLE (N := N)).toHomeomorph.measurableEmbedding
  have hφ2 : ContDiff ℝ 2 φ := hφ.1.of_le (by simp)
  have hi1' : Integrable (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
      u (splitVec p.1 p.2) * (|verticalCoord (splitVec p.1 p.2)| ^ a *
        horizontalLaplacian φ (splitVec p.1 p.2))) (volume.prod volume) :=
    (measurePreserving_splitVec.integrable_comp_emb hms).mpr hi1
  have hi3' : Integrable (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
      |verticalCoord (splitVec p.1 p.2)| ^ a *
        horizontalLaplacian u (splitVec p.1 p.2) * φ (splitVec p.1 p.2)) (volume.prod volume) :=
    (measurePreserving_splitVec.integrable_comp_emb hms).mpr hi3
  rw [← measurePreserving_splitVec.integral_comp hms,
    ← measurePreserving_splitVec.integral_comp hms,
    integral_prod_symm _ hi1', integral_prod_symm _ hi3']
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only; simp only [verticalCoord_splitVec]
  rw [show (fun x' ↦ u (splitVec x' t) * (|t| ^ a * horizontalLaplacian φ (splitVec x' t))) =
      fun x' ↦ |t| ^ a * (u (splitVec x' t) * horizontalLaplacian φ (splitVec x' t)) from
      funext fun _ ↦ by ring,
    show (fun x' ↦ |t| ^ a * horizontalLaplacian u (splitVec x' t) * φ (splitVec x' t)) =
      fun x' ↦ |t| ^ a * (horizontalLaplacian u (splitVec x' t) * φ (splitVec x' t)) from
      funext fun _ ↦ by ring,
    integral_const_mul, integral_const_mul,
    integral_horizontalLaplacian_slice_ibp t hu hφ2 hφ.2.1]

private lemma integral_weightedVerticalDiv_ibp {a : ℝ} (ha : -1 < a)
    {u φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hu : ContDiff ℝ 2 u)
    (hu0 : ∀ x', partialDeriv (Fin.last N) u (thinEmbed x') = 0)
    (hφ : IsVerticallyNeumannTestFun Set.univ φ)
    (hi2 : Integrable (fun x ↦ u x * weightedVerticalDiv a φ x) volume)
    (hi4 : Integrable (fun x ↦ weightedVerticalDiv a u x * φ x) volume) :
    ∫ x, u x * weightedVerticalDiv a φ x = ∫ x, weightedVerticalDiv a u x * φ x := by
  have hms : MeasurableEmbedding (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ splitVec p.1 p.2) :=
    (splitVecCLE (N := N)).toHomeomorph.measurableEmbedding
  have hφ2 : ContDiff ℝ 2 φ := hφ.1.of_le (by simp)
  have hi2' : Integrable (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
      u (splitVec p.1 p.2) * weightedVerticalDiv a φ (splitVec p.1 p.2)) (volume.prod volume) :=
    (measurePreserving_splitVec.integrable_comp_emb hms).mpr hi2
  have hi4' : Integrable (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
      weightedVerticalDiv a u (splitVec p.1 p.2) * φ (splitVec p.1 p.2)) (volume.prod volume) :=
    (measurePreserving_splitVec.integrable_comp_emb hms).mpr hi4
  rw [← measurePreserving_splitVec.integral_comp hms,
    ← measurePreserving_splitVec.integral_comp hms, integral_prod _ hi2', integral_prod _ hi4']
  obtain ⟨R₀, hR₀⟩ := hφ.2.1.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (N + 1)))
  let R : ℝ := max R₀ 0 + 1; have hR0 : 0 ≤ R := by linarith [le_max_right R₀ 0]
  refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
  let f : ℝ → ℝ := fun t ↦ u (splitVec x' t); let g : ℝ → ℝ := fun t ↦ φ (splitVec x' t)
  have hline_cd : ContDiff ℝ 2 (fun t : ℝ ↦ splitVec x' t) :=
    (splitVecCLE (N := N)).contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hf_cd : ContDiff ℝ 2 f := hu.comp hline_cd; have hg_cd : ContDiff ℝ 2 g := hφ2.comp hline_cd
  have hderiv1 : ∀ {h : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}, ContDiff ℝ 2 h → ∀ t,
      deriv (fun s ↦ h (splitVec x' s)) t = partialDeriv (Fin.last N) h (splitVec x' t) :=
    fun hh t ↦ (hasDerivAt_comp_splitVec x' t (hh.differentiable (by simp) _)).deriv
  have hderiv2 : ∀ {h : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}, ContDiff ℝ 2 h → ∀ t,
      deriv (deriv (fun s ↦ h (splitVec x' s))) t =
        partialDeriv (Fin.last N) (partialDeriv (Fin.last N) h) (splitVec x' t) :=
    fun {h} hh t ↦ by
      rw [show deriv (fun s ↦ h (splitVec x' s)) =
        fun s ↦ partialDeriv (Fin.last N) h (splitVec x' s) from funext (hderiv1 hh)]
      exact (hasDerivAt_comp_splitVec x' t
        ((PaperLib.Analysis.PDE.ContDiff.partialDeriv hh (m := 1) (by norm_num)
          (Fin.last N)).differentiable (by simp) _)).deriv
  have hvan : ∀ t : ℝ, R ≤ |t| →
      g t = 0 ∧ deriv g t = 0 ∧ weightedVerticalDiv a φ (splitVec x' t) = 0 := fun t ht ↦ by
    have hnot : splitVec x' t ∉ tsupport φ := fun hm ↦ by
      have hle : ‖splitVec x' t‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hR₀ hm)
      have hti : |t| ≤ ‖splitVec x' t‖ := by simpa using abs_verticalCoord_le_norm (splitVec x' t)
      linarith [le_max_left R₀ 0]
    have h0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hflux : weightedVerticalFlux a φ =ᶠ[𝓝 (splitVec x' t)] 0 := by
      filter_upwards [h0.eventually_nhds] with y hy
      simp [weightedVerticalFlux_def, partialDeriv_congr_nhds (Fin.last N) hy]
    exact ⟨show φ (splitVec x' t) = 0 from image_eq_zero_of_notMem_tsupport hnot,
      by rw [hderiv1 hφ2, partialDeriv_congr_nhds (Fin.last N) h0, partialDeriv_zero],
      by rw [weightedVerticalDiv_def, partialDeriv_congr_nhds (Fin.last N) hflux,
        partialDeriv_zero]⟩
  have hae0 : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
  have haeL : (fun t ↦ u (splitVec x' t) * weightedVerticalDiv a φ (splitVec x' t)) =ᵐ[volume]
      fun t ↦ f t * (|t| ^ a * (deriv (deriv g) t + (a / t) * deriv g t)) :=
    hae0.mono fun t ht ↦ by
      dsimp only
      rw [weightedVerticalDiv_eq_of_verticalCoord_ne_zero hφ2.contDiffAt (by simpa using ht),
        verticalCoord_splitVec, ← hderiv1 hφ2, ← hderiv2 hφ2]
  have haeR : (fun t ↦ weightedVerticalDiv a u (splitVec x' t) * φ (splitVec x' t)) =ᵐ[volume]
      fun t ↦ (|t| ^ a * (deriv (deriv f) t + (a / t) * deriv f t)) * g t :=
    hae0.mono fun t ht ↦ by
      dsimp only
      rw [weightedVerticalDiv_eq_of_verticalCoord_ne_zero hu.contDiffAt (by simpa using ht),
        verticalCoord_splitVec, ← hderiv1 hu, ← hderiv2 hu]
  dsimp only
  rw [integral_eq_intervalIntegral_of_ae_vanish hR0 haeL
        (fun t ht ↦ by rw [(hvan t ht).2.2, mul_zero]),
    integral_eq_intervalIntegral_of_ae_vanish hR0 haeR
        (fun t ht ↦ by rw [show φ (splitVec x' t) = g t from rfl, (hvan t ht).1, mul_zero])]
  have hf0 : deriv f 0 = 0 := by rw [hderiv1 hu]; exact hu0 x'
  have hg0 : deriv g 0 = 0 := by rw [hderiv1 hφ2]; exact hφ.2.2.2 x'
  have hneg := vertical_ibp_side_1d ha (by linarith : -R ≤ 0) (fun h ↦ lt_irrefl 0 h.2) hf_cd hg_cd
    hf0 hg0
    ⟨by rw [(hvan (-R) (by rw [abs_neg, abs_of_nonneg hR0])).2.1, mul_zero, mul_zero],
     by rw [(hvan (-R) (by rw [abs_neg, abs_of_nonneg hR0])).1, mul_zero]⟩
    ⟨by rw [hg0, mul_zero, mul_zero], by rw [hf0, mul_zero, zero_mul]⟩
  have hpos := vertical_ibp_side_1d ha hR0 (fun h ↦ lt_irrefl 0 h.1) hf_cd hg_cd hf0 hg0
    ⟨by rw [hg0, mul_zero, mul_zero], by rw [hf0, mul_zero, zero_mul]⟩
    ⟨by rw [(hvan R (by rw [abs_of_nonneg hR0])).2.1, mul_zero, mul_zero],
     by rw [(hvan R (by rw [abs_of_nonneg hR0])).1, mul_zero]⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_weightedDiv_1d ha hg_cd hg0 (-R) 0).continuousOn_mul
        hf_cd.continuous.continuousOn)
      ((intervalIntegrable_weightedDiv_1d ha hg_cd hg0 0 R).continuousOn_mul
        hf_cd.continuous.continuousOn),
    ← intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_weightedDiv_1d ha hf_cd hf0 (-R) 0).mul_continuousOn
        hg_cd.continuous.continuousOn)
      ((intervalIntegrable_weightedDiv_1d ha hf_cd hf0 0 R).mul_continuousOn
        hg_cd.continuous.continuousOn), hneg, hpos]

/-- **Green's integration by parts for `L_a`** (`-1 < a`): for every
vertically even `C²` function `u` and vertically Neumann test function `φ`, both `u · L_a φ` and
`L_a u · φ` are integrable on `ℝ^{N+1}` and have equal integrals. -/
theorem integral_mul_caffarelliSilvestreOp_eq {a : ℝ} (ha : -1 < a)
    {u φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hu : ContDiff ℝ 2 u) (heven : IsVerticallyEven u)
    (hφ : IsVerticallyNeumannTestFun Set.univ φ) :
    Integrable (fun x ↦ u x * caffarelliSilvestreOp a φ x) volume ∧
      Integrable (fun x ↦ caffarelliSilvestreOp a u x * φ x) volume ∧
      ∫ x, u x * caffarelliSilvestreOp a φ x = ∫ x, caffarelliSilvestreOp a u x * φ x := by
  have hu0 := partialDeriv_last_thinEmbed_eq_zero_of_isVerticallyEven
    (hu.differentiable (by simp)) heven
  obtain ⟨hi1, hi2, hi3, hi4⟩ := integrable_mul_partialDeriv_parts ha hu hu0 hφ
  simp_rw [caffarelliSilvestreOp_def, mul_add, add_mul]
  refine ⟨hi1.add hi2, hi3.add hi4, ?_⟩
  rw [integral_add hi1 hi2, integral_add hi3 hi4,
    integral_horizontalLaplacian_ibp hu hφ hi1 hi3,
    integral_weightedVerticalDiv_ibp ha hu hu0 hφ hi2 hi4]

/-- A vertically even `C²` function satisfying `L_a u = 0` off `{x_{N+1} = 0}` (`-1 < a`) is
globally Neumann-tested distributionally `L_a`-harmonic. -/
theorem isNeumannDistributionalLaHarmonic_of_contDiff_of_even {a : ℝ} (ha : -1 < a)
    {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hu : ContDiff ℝ 2 u) (heven : IsVerticallyEven u)
    (hzero : ∀ x, verticalCoord x ≠ 0 → caffarelliSilvestreOp a u x = 0) :
    IsNeumannDistributionalLaHarmonic a Set.univ u := fun φ hφ ↦ by
  obtain ⟨hiL, _, heq⟩ := integral_mul_caffarelliSilvestreOp_eq ha hu heven hφ
  refine ⟨hiL, heq.trans (integral_eq_zero_of_ae ?_)⟩
  filter_upwards [ae_verticalCoord_ne_zero] with x hx; simp [hzero x hx]

/-- A vertically even `C²` function satisfying `L_a u ≤ 0` off `{x_{N+1} = 0}` (`-1 < a`) is a
global Neumann-tested distributional `L_a`-supersolution. -/
theorem isNeumannDistributionalLaSupersol_of_contDiff_of_even {a : ℝ} (ha : -1 < a)
    {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hu : ContDiff ℝ 2 u) (heven : IsVerticallyEven u)
    (hnonpos : ∀ x, verticalCoord x ≠ 0 → caffarelliSilvestreOp a u x ≤ 0) :
    IsNeumannDistributionalLaSupersol a Set.univ u := fun φ hφ hnn ↦ by
  obtain ⟨hiL, _, heq⟩ := integral_mul_caffarelliSilvestreOp_eq ha hu heven hφ
  refine ⟨hiL, heq.le.trans (integral_nonpos_of_ae ?_)⟩
  filter_upwards [ae_verticalCoord_ne_zero] with x hx
  exact mul_nonpos_of_nonpos_of_nonneg (hnonpos x hx) (hnn x)

/-- Constant functions are Neumann-tested distributionally `L_a`-harmonic on every set when
`-1 < a`. -/
theorem isNeumannDistributionalLaHarmonic_const {a : ℝ} (ha : -1 < a)
    (U : Set (EuclideanSpace ℝ (Fin (N + 1)))) (c : ℝ) :
    IsNeumannDistributionalLaHarmonic a U (fun _ : EuclideanSpace ℝ (Fin (N + 1)) ↦ c) :=
  (isNeumannDistributionalLaHarmonic_of_contDiff_of_even ha contDiff_const
    (isVerticallyEven_const c) fun x _ ↦ caffarelliSilvestreOp_const a c x).mono (subset_univ U)

end CaffarelliSilvestreOperator

/-! ### Horizontal Second-Difference Supersolution Preservation -/

section SecondDiffPDE

variable {N : ℕ} {a : ℝ} {U V : Set (EuclideanSpace ℝ (Fin (N + 1)))}
  {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} {h : EuclideanSpace ℝ (Fin (N + 1))}

/-- Horizontal second differences of a Neumann-tested distributional `L_a`-supersolution on `U`
that is `L_a`-harmonic on `V` remain Neumann-tested distributional `L_a`-supersolutions on `V`
when `V ± h ⊆ U`. -/
theorem isNeumannDistributionalLaSupersol_secondDiff (hh : h ∈ thinHyperplane N)
    (hsuper : IsNeumannDistributionalLaSupersol a U u)
    (hharm : IsNeumannDistributionalLaHarmonic a V u)
    (hVplus : ∀ x ∈ V, x + h ∈ U) (hVminus : ∀ x ∈ V, x - h ∈ U) :
    IsNeumannDistributionalLaSupersol a V (secondDiff h u) := by
  have hneg : -h ∈ thinHyperplane N := by simp [mem_thinHyperplane_iff.mp hh]
  have hplus : IsNeumannDistributionalLaSupersol a V (fun x ↦ u (x + h)) :=
    (hsuper.translate_horizontal hh).mono fun x hx ↦ hVplus x hx
  have hminus : IsNeumannDistributionalLaSupersol a V (fun x ↦ u (x + (-h))) :=
    (hsuper.translate_horizontal hneg).mono fun x hx ↦ by
      simpa [sub_eq_add_neg] using hVminus x hx
  have hsum : (fun x ↦ u (x + h)) + (-2 : ℝ) • u + (fun x ↦ u (x + (-h))) = secondDiff h u := by
    ext x; simp [secondDiff_def, sub_eq_add_neg]
  rw [← hsum]
  exact (hplus.add (hharm.smul (-2 : ℝ)).isNeumannDistributionalLaSupersol).add hminus

/-- Horizontal second-difference quotients of a Neumann-tested distributional `L_a`-supersolution
on `U` that is `L_a`-harmonic on `V` remain Neumann-tested distributional `L_a`-supersolutions on
`V` when `V ± h ⊆ U`. -/
theorem isNeumannDistributionalLaSupersol_secondDiffQuot (hh : h ∈ thinHyperplane N)
    (hsuper : IsNeumannDistributionalLaSupersol a U u)
    (hharm : IsNeumannDistributionalLaHarmonic a V u)
    (hVplus : ∀ x ∈ V, x + h ∈ U) (hVminus : ∀ x ∈ V, x - h ∈ U) :
    IsNeumannDistributionalLaSupersol a V (secondDiffQuot h u) :=
  (isNeumannDistributionalLaSupersol_secondDiff hh hsuper hharm hVplus hVminus).smul
    (inv_nonneg.mpr (sq_nonneg ‖h‖))

end SecondDiffPDE

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

variable {N : ℕ}

private lemma partialDeriv_coord_sq (k j : Fin (N + 1)) (x : EuclideanSpace ℝ (Fin (N + 1))) :
    partialDeriv j (fun y : EuclideanSpace ℝ (Fin (N + 1)) ↦ (y k) ^ 2) x =
      if j = k then 2 * x k else 0 := by
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (N + 1)) ↦ (y k) ^ 2)
      ((2 * x k) • EuclideanSpace.proj (𝕜 := ℝ) k) x := by
    have h1 := (hasDerivAt_pow 2 (x k)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
    have h2 : (2 : ℝ) * x k ^ (2 - 1) = 2 * x k := by ring
    exact h2 ▸ h1
  rw [partialDeriv_apply, hfd.fderiv]
  change (2 * x k) * (EuclideanSpace.single j (1 : ℝ)) k = _
  rw [PiLp.single_apply]; by_cases h : j = k <;> simp [h, Ne.symm]

private lemma partialDeriv_const_mul_coord (c : ℝ) (k j : Fin (N + 1))
    (x : EuclideanSpace ℝ (Fin (N + 1))) :
    partialDeriv j (fun y : EuclideanSpace ℝ (Fin (N + 1)) ↦ c * y k) x =
      if j = k then c else 0 := by
  have h := partialDeriv_clm (c • EuclideanSpace.proj (𝕜 := ℝ) k) j x
  change partialDeriv j (fun y : EuclideanSpace ℝ (Fin (N + 1)) ↦ c * y k) x =
    c * (EuclideanSpace.single j (1 : ℝ)) k at h
  rw [h, PiLp.single_apply]; by_cases hjk : j = k <;> simp [hjk, Ne.symm]

theorem caffarelliSilvestreOp_quad {a c₁ c₂ : ℝ} (i₀ : Fin N)
    {x : EuclideanSpace ℝ (Fin (N + 1))} (hx : verticalCoord x ≠ 0) :
    caffarelliSilvestreOp a (fun y : EuclideanSpace ℝ (Fin (N + 1)) ↦
        c₁ * (y i₀.castSucc) ^ 2 + c₂ * (verticalCoord y) ^ 2) x =
      2 * (c₁ + c₂ * (1 + a)) * |verticalCoord x| ^ a := by
  let u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ :=
    fun y ↦ c₁ * (y i₀.castSucc) ^ 2 + c₂ * (verticalCoord y) ^ 2
  have hcd1 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin (N + 1)) ↦ (y i₀.castSucc) ^ 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i₀.castSucc).contDiff.pow 2
  have hcd2 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin (N + 1)) ↦ (y (Fin.last N)) ^ 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)).contDiff.pow 2
  have hu_cd : ContDiff ℝ 2 u := (contDiff_const.mul hcd1).add (contDiff_const.mul hcd2)
  have hpd1 : ∀ j : Fin (N + 1), partialDeriv j u = fun y ↦
      (if j = i₀.castSucc then 2 * c₁ * y i₀.castSucc else 0) +
        (if j = Fin.last N then 2 * c₂ * y (Fin.last N) else 0) := fun j ↦ funext fun y ↦ by
    change partialDeriv j (fun z : EuclideanSpace ℝ (Fin (N + 1)) ↦
        c₁ • (z i₀.castSucc) ^ 2 + c₂ • (z (Fin.last N)) ^ 2) y = _
    rw [partialDeriv_add j ((hcd1.const_smul c₁).differentiable (by simp) y)
        ((hcd2.const_smul c₂).differentiable (by simp) y),
      partialDeriv_const_smul j c₁ (hcd1.differentiable (by simp) y),
      partialDeriv_const_smul j c₂ (hcd2.differentiable (by simp) y),
      partialDeriv_coord_sq, partialDeriv_coord_sq]
    split_ifs <;> simp <;> ring
  have hhl : horizontalLaplacian u x = 2 * c₁ := by
    rw [horizontalLaplacian_def]
    have ht : ∀ j : Fin N, partialDeriv j.castSucc (partialDeriv j.castSucc u) x =
        if j = i₀ then 2 * c₁ else 0 := fun j ↦ by
      rw [hpd1 j.castSucc]
      by_cases hj : j = i₀
      · subst hj; simp only [Fin.castSucc_ne_last, ite_true, ite_false, add_zero]
        rw [partialDeriv_const_mul_coord]; simp
      · have hj' : j.castSucc ≠ i₀.castSucc := fun h ↦ hj (Fin.castSucc_injective N h)
        simp only [hj', Fin.castSucc_ne_last, ite_false, add_zero]
        rw [show (fun _ : EuclideanSpace ℝ (Fin (N + 1)) ↦ (0 : ℝ)) = 0 from rfl,
          partialDeriv_zero]; simp [hj]
    simp [ht]
  have hlast1 : partialDeriv (Fin.last N) u = fun y ↦ (2 * c₂) * y (Fin.last N) := by
    rw [hpd1]; ext y; simp [(Fin.castSucc_ne_last i₀).symm]
  rw [caffarelliSilvestreOp_def, hhl,
    weightedVerticalDiv_eq_of_verticalCoord_ne_zero hu_cd.contDiffAt hx, hlast1,
    partialDeriv_const_mul_coord]
  simp only [ite_true]
  change |verticalCoord x| ^ a * (2 * c₁) +
    |verticalCoord x| ^ a * (2 * c₂ + a / verticalCoord x * (2 * c₂ * verticalCoord x)) = _
  field_simp [hx]

theorem caffarelliSilvestreOp_neg_verticalCoord_sq {a : ℝ}
    {x : EuclideanSpace ℝ (Fin (N + 1))} (hx : verticalCoord x ≠ 0) :
    caffarelliSilvestreOp a (fun y : EuclideanSpace ℝ (Fin (N + 1)) ↦ -(verticalCoord y) ^ 2) x =
      -2 * (1 + a) * |verticalCoord x| ^ a := by
  let u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun y ↦ -(verticalCoord y) ^ 2
  have hu_cd : ContDiff ℝ 2 u := ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)).contDiff.pow 2).neg
  have hhl : horizontalLaplacian u x = 0 := Finset.sum_eq_zero fun i _ ↦ by
    have h0 : partialDeriv i.castSucc u = 0 := funext fun y ↦ by
      change partialDeriv i.castSucc (fun z : EuclideanSpace ℝ (Fin (N + 1)) ↦
        -(z (Fin.last N) ^ 2)) y = 0
      rw [partialDeriv_neg, partialDeriv_coord_sq]; simp [Fin.castSucc_ne_last]
    rw [h0, partialDeriv_zero]
  have hlast1 : partialDeriv (Fin.last N) u = fun y ↦ (-2 : ℝ) * y (Fin.last N) := funext fun y ↦ by
    change partialDeriv (Fin.last N) (fun z : EuclideanSpace ℝ (Fin (N + 1)) ↦
      -(z (Fin.last N) ^ 2)) y = _
    rw [partialDeriv_neg, partialDeriv_coord_sq]; simp
  rw [caffarelliSilvestreOp_def, hhl, mul_zero, zero_add,
    weightedVerticalDiv_eq_of_verticalCoord_ne_zero hu_cd.contDiffAt hx, hlast1,
    partialDeriv_const_mul_coord]
  simp only [ite_true]
  change |verticalCoord x| ^ a * (-2 + a / verticalCoord x * (-2 * verticalCoord x)) = _
  field_simp [hx]; ring

/-- Non-constant vertically even Neumann-tested distributionally `L_a`-harmonic quadratic polynomial
`u(x) = x₀² - (1 / (1 + a)) x_{N+1}²` on `ℝ^{N+1}` (`0 < N`, `-1 < a`). -/
theorem isNeumannDistributionalLaHarmonic_quadPoly {a : ℝ} (ha : -1 < a) (hN : 0 < N) :
    let i₀ : Fin (N + 1) := (⟨0, hN⟩ : Fin N).castSucc
    let u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ :=
      fun x ↦ (x i₀) ^ 2 - (1 / (1 + a)) * (verticalCoord x) ^ 2
    IsVerticallyEven u ∧ IsNeumannDistributionalLaHarmonic a Set.univ u ∧
      u (EuclideanSpace.single i₀ 1) ≠ u 0 := by
  intro i₀ u
  have h1a : 1 + a ≠ 0 := by linarith
  have heven : IsVerticallyEven u := fun x ↦ by
    dsimp only [u, i₀]; rw [verticalCoord_reflectVertical, neg_sq]
    rw [show reflectVertical x (⟨0, hN⟩ : Fin N).castSucc = x (⟨0, hN⟩ : Fin N).castSucc by
      rw [reflectVertical_def, splitVec_castSucc, horizontalProj_apply]]
  have hu_eq : u = fun y ↦ (1 : ℝ) * (y (⟨0, hN⟩ : Fin N).castSucc) ^ 2 +
      (-(1 / (1 + a))) * (verticalCoord y) ^ 2 := funext fun y ↦ by dsimp [u, i₀]; ring
  have hu_cd : ContDiff ℝ 2 u :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i₀).contDiff.pow 2).sub
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)).contDiff.pow 2))
  refine ⟨heven, isNeumannDistributionalLaHarmonic_of_contDiff_of_even ha hu_cd heven fun x hx ↦ ?_,
    ?_⟩
  · rw [hu_eq, caffarelliSilvestreOp_quad ⟨0, hN⟩ hx]; field_simp [h1a]; ring
  · have hv0 : verticalCoord (EuclideanSpace.single i₀ (1 : ℝ)) = 0 := by
      rw [verticalCoord_def, PiLp.single_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.castSucc_ne_last _)
    simp [u, hv0]

/-- The vertically even quadratic function `u(x) = -x_{N+1}²` is a global Neumann-tested
distributional `L_a`-supersolution whenever `-1 < a`. -/
theorem isNeumannDistributionalLaSupersol_neg_verticalCoord_sq {a : ℝ} (ha : -1 < a) :
    IsVerticallyEven (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ -(verticalCoord x) ^ 2) ∧
      IsNeumannDistributionalLaSupersol a Set.univ
        (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ -(verticalCoord x) ^ 2) := by
  have heven : IsVerticallyEven (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ -(verticalCoord x) ^ 2) :=
    fun x ↦ by simp
  have hu_cd : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ -(verticalCoord x) ^ 2) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)).contDiff.pow 2).neg
  refine ⟨heven, isNeumannDistributionalLaSupersol_of_contDiff_of_even ha hu_cd heven fun x hx ↦ ?_⟩
  rw [caffarelliSilvestreOp_neg_verticalCoord_sq hx]
  have hpos : 0 < (1 + a) * |verticalCoord x| ^ a :=
    mul_pos (by linarith) (Real.rpow_pos_of_pos (abs_pos.mpr hx) a)
  linarith

/-- The vertically even supersolution `u(x) = -x_{N+1}²` is NOT Neumann-tested distributionally
`L_a`-harmonic when `-1 < a`, witnessing non-vacuity of `IsVerticallyNeumannTestFun` and
strictness of
`IsNeumannDistributionalLaSupersol`. -/
theorem not_isNeumannDistributionalLaHarmonic_neg_verticalCoord_sq {a : ℝ} (ha : -1 < a) :
    ¬ IsNeumannDistributionalLaHarmonic a Set.univ
        (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ -(verticalCoord x) ^ 2) := by
  intro hharm
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin (N + 1))) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun x ↦ b x + b (reflectVertical x)
  have hφ_cd : ContDiff ℝ ∞ φ := b.contDiff.add (b.contDiff.comp reflectVerticalLIE.contDiff)
  have hφ_test : IsVerticallyNeumannTestFun Set.univ φ :=
    ⟨hφ_cd, b.hasCompactSupport.add
      (b.hasCompactSupport.comp_homeomorph reflectVerticalLIE.toHomeomorph),
      subset_univ _, partialDeriv_last_thinEmbed_eq_zero_of_isVerticallyEven
        (hφ_cd.differentiable (by simp))
        (fun x ↦ by dsimp only [φ]; rw [reflectVertical_reflectVertical, add_comm])⟩
  let u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun x ↦ -(verticalCoord x) ^ 2
  have hu_cd : ContDiff ℝ 2 u := ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)).contDiff.pow 2).neg
  obtain ⟨_, hiR, heq_ibp⟩ :=
    integral_mul_caffarelliSilvestreOp_eq ha hu_cd (fun x ↦ by simp [u]) hφ_test
  have hneg_nonneg : ∀ᵐ x, 0 ≤ -(caffarelliSilvestreOp a u x * φ x) := by
    filter_upwards [ae_verticalCoord_ne_zero] with x hx
    rw [caffarelliSilvestreOp_neg_verticalCoord_sq hx]
    have hφnn : 0 ≤ φ x := add_nonneg b.nonneg b.nonneg
    have h1 : 0 ≤ (1 + a) * |verticalCoord x| ^ a :=
      mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg _) a)
    nlinarith
  have hae_zero : (fun x ↦ -(caffarelliSilvestreOp a u x * φ x)) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hneg_nonneg hiR.neg).mp
      (by rw [integral_neg, heq_ibp.symm.trans (hharm φ hφ_test).2, neg_zero])
  let p : EuclideanSpace ℝ (Fin (N + 1)) := splitVec 0 (1 / 2)
  have hp_mem : p ∈ ball (0 : EuclideanSpace ℝ (Fin (N + 1))) 1 ∩ {x | 0 < verticalCoord x} := by
    refine ⟨mem_ball_zero_iff.mpr ?_, by simp [p]⟩
    have hsq : ‖p‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      simpa [p] using norm_splitVec_sq (0 : EuclideanSpace ℝ (Fin N)) (1 / 2)
    nlinarith [norm_nonneg p]
  have hpos_meas : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin (N + 1))) 1 ∩
      {x | 0 < verticalCoord x}) :=
    (isOpen_ball.inter (isOpen_lt continuous_const continuous_verticalCoord)).measure_pos
      volume ⟨p, hp_mem⟩
  have hcontra : ∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin (N + 1))) 1 ∩ {x | 0 < verticalCoord x},
      -(caffarelliSilvestreOp a u x * φ x) = 0 := by
    by_contra hall; push Not at hall; rw [Filter.EventuallyEq, ae_iff] at hae_zero
    exact hpos_meas.ne' (measure_mono_null (fun x hx ↦ hall x hx) hae_zero)
  obtain ⟨x, ⟨hxball, hxv⟩, hx0⟩ := hcontra
  have hφx : φ x = 2 := by
    have hbx : b x = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hxball)
    have hbrx : b (reflectVertical x) = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, norm_reflectVertical]; exact (mem_ball_zero_iff.mp hxball).le)
    dsimp only [φ]; linarith
  rw [caffarelliSilvestreOp_neg_verticalCoord_sq hxv.ne', hφx] at hx0
  have hpos' : 0 < (1 + a) * |verticalCoord x| ^ a :=
    mul_pos (by linarith) (Real.rpow_pos_of_pos (abs_pos.mpr hxv.ne') a)
  linarith

/-- The jump function `sign(x_{N+1})` satisfies `IsNeumannDistributionalLaHarmonic a Set.univ` for
every `a > -1`, because `IsVerticallyNeumannTestFun` enforces `∂_N φ = 0` on `{x_{N+1} = 0}` and
therefore annihilates value jumps across the thin hyperplane. -/
theorem isNeumannDistributionalLaHarmonic_verticalSign {a : ℝ} (ha : -1 < a) :
    IsNeumannDistributionalLaHarmonic a Set.univ
      (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ if 0 ≤ verticalCoord x then (1 : ℝ) else -1) := by
  let v : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun x ↦ if 0 ≤ verticalCoord x then 1 else -1
  have hv_m : Measurable v :=
    measurable_const.ite (measurableSet_le measurable_const continuous_verticalCoord.measurable)
      measurable_const
  have hv_abs : ∀ x, |v x| = 1 := fun x ↦ by dsimp [v]; split_ifs <;> norm_num
  intro φ hφ
  obtain ⟨R₀, hR₀⟩ := hφ.2.1.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (N + 1)))
  let R₁ : ℝ := max R₀ 0; let R : ℝ := R₁ + 1; have hR0 : 0 ≤ R := by positivity
  have hts1 : tsupport φ ⊆ {y | ‖horizontalProj y‖ ≤ R₁ ∧ |verticalCoord y| ≤ R₁} := fun y hy ↦ by
    have hnorm : ‖y‖ ≤ R₁ := (mem_closedBall_zero_iff.mp (hR₀ hy)).trans (le_max_left _ _)
    exact ⟨(norm_horizontalProj_le y).trans hnorm, (abs_verticalCoord_le_norm y).trans hnorm⟩
  have hts : tsupport φ ⊆ {y | ‖horizontalProj y‖ ≤ R ∧ |verticalCoord y| ≤ R} :=
    hts1.trans fun _ ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
  have hφ2 : ContDiff ℝ 2 φ := hφ.1.of_le (by simp)
  obtain ⟨M₁, M₂, _, _, hhl, hvd⟩ := exists_box_bound_of_contDiff_two hφ2 hφ.2.2.2 a R
  have hw_m : Measurable (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ |verticalCoord x| ^ a) :=
    (continuous_abs.comp continuous_verticalCoord).measurable.pow_const a
  have hi_hl : Integrable (fun x ↦ v x * (|verticalCoord x| ^ a * horizontalLaplacian φ x))
      volume := integrable_of_box_rpow_bound (R := R) (M := M₁) ha hR0
    (hv_m.aestronglyMeasurable.mul
      (hw_m.mul (continuous_horizontalLaplacian hφ2).measurable).aestronglyMeasurable)
    (fun x hx ↦ by rw [horizontalLaplacian_eq_zero_of_notMem_tsupport fun h ↦ hx (hts h),
      mul_zero, mul_zero])
    fun x h1 h2 _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, hv_abs, one_mul,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) a), mul_comm M₁]
      exact mul_le_mul_of_nonneg_left (hhl x h1 h2) (Real.rpow_nonneg (abs_nonneg _) a)
  have hi_vd : Integrable (fun x ↦ v x * weightedVerticalDiv a φ x) volume :=
    integrable_of_box_rpow_bound (R := R) (M := M₂) ha hR0
      (hv_m.aestronglyMeasurable.mul (aestronglyMeasurable_weightedVerticalDiv a hφ2))
      (fun x hx ↦ by rw [weightedVerticalDiv_eq_zero_of_notMem_tsupport a fun h ↦ hx (hts h),
        mul_zero])
      fun x h1 h2 hne ↦ by rw [Real.norm_eq_abs, abs_mul, hv_abs, one_mul]; exact hvd x h1 h2 hne
  have hrew_op : (fun x ↦ v x * caffarelliSilvestreOp a φ x) =
      fun x ↦ v x * (|verticalCoord x| ^ a * horizontalLaplacian φ x) +
        v x * weightedVerticalDiv a φ x := funext fun x ↦ by
    simp [caffarelliSilvestreOp_def, mul_add]
  refine ⟨by rw [hrew_op]; exact hi_hl.add hi_vd, ?_⟩
  have hms : MeasurableEmbedding (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ splitVec p.1 p.2) :=
    (splitVecCLE (N := N)).toHomeomorph.measurableEmbedding
  have hhoriz0 : ∫ x, v x * (|verticalCoord x| ^ a * horizontalLaplacian φ x) = 0 := by
    have hi_hl' : Integrable (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
        v (splitVec p.1 p.2) *
          (|verticalCoord (splitVec p.1 p.2)| ^ a * horizontalLaplacian φ (splitVec p.1 p.2)))
        (volume.prod volume) := (measurePreserving_splitVec.integrable_comp_emb hms).mpr hi_hl
    rw [← measurePreserving_splitVec.integral_comp hms, integral_prod_symm _ hi_hl']
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only; simp only [v, verticalCoord_splitVec]
    rw [show (fun x' ↦ (if 0 ≤ t then (1 : ℝ) else -1) *
          (|t| ^ a * horizontalLaplacian φ (splitVec x' t))) =
        fun x' ↦ ((if 0 ≤ t then (1 : ℝ) else -1) * |t| ^ a) *
          ((fun _ ↦ (1 : ℝ)) (splitVec x' t) * horizontalLaplacian φ (splitVec x' t)) from
        funext fun _ ↦ by ring,
      integral_const_mul, integral_horizontalLaplacian_slice_ibp t contDiff_const hφ2 hφ.2.1]
    have hpd0 : ∀ i : Fin (N + 1),
        partialDeriv i (fun _ : EuclideanSpace ℝ (Fin (N + 1)) ↦ (1 : ℝ)) = 0 :=
      fun i ↦ funext (partialDeriv_const i 1)
    simp [horizontalLaplacian_def, hpd0]
  have hvert0 : ∫ x, v x * weightedVerticalDiv a φ x = 0 := by
    have hi_vd' : Integrable (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
        v (splitVec p.1 p.2) * weightedVerticalDiv a φ (splitVec p.1 p.2)) (volume.prod volume) :=
      (measurePreserving_splitVec.integrable_comp_emb hms).mpr hi_vd
    rw [← measurePreserving_splitVec.integral_comp hms, integral_prod _ hi_vd']
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x' ↦ ?_)
    dsimp only
    let g : ℝ → ℝ := fun t ↦ φ (splitVec x' t)
    have hg_cd : ContDiff ℝ 2 g := hφ2.comp
      ((splitVecCLE (N := N)).contDiff.comp (contDiff_const.prodMk contDiff_id))
    have hderiv1 : ∀ t, deriv g t = partialDeriv (Fin.last N) φ (splitVec x' t) := fun t ↦
      (hasDerivAt_comp_splitVec x' t (hφ2.differentiable (by simp) _)).deriv
    have hderiv2 : ∀ t, deriv (deriv g) t =
        partialDeriv (Fin.last N) (partialDeriv (Fin.last N) φ) (splitVec x' t) := fun t ↦ by
      rw [show deriv g = fun s ↦ partialDeriv (Fin.last N) φ (splitVec x' s) from funext hderiv1]
      exact (hasDerivAt_comp_splitVec x' t
        ((PaperLib.Analysis.PDE.ContDiff.partialDeriv hφ2 (m := 1) (by norm_num)
          (Fin.last N)).differentiable one_ne_zero _)).deriv
    have hg0 : deriv g 0 = 0 := by rw [hderiv1]; exact hφ.2.2.2 x'
    have hvan : ∀ t : ℝ, R ≤ |t| → deriv g t = 0 ∧ weightedVerticalDiv a φ (splitVec x' t) = 0 :=
      fun t ht ↦ by
        have hnot : splitVec x' t ∉ tsupport φ := fun hm ↦ by
          have hvt := (hts1 hm).2; rw [verticalCoord_splitVec] at hvt; linarith
        exact ⟨by rw [hderiv1, partialDeriv_congr_nhds (Fin.last N)
            (notMem_tsupport_iff_eventuallyEq.mp hnot), partialDeriv_zero],
          weightedVerticalDiv_eq_zero_of_notMem_tsupport a hnot⟩
    have hae0 : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
    let D : ℝ → ℝ := fun t ↦ |t| ^ a * (deriv (deriv g) t + (a / t) * deriv g t)
    have hae_eq : (fun t ↦ v (splitVec x' t) * weightedVerticalDiv a φ (splitVec x' t)) =ᵐ[volume]
        fun t ↦ (if 0 ≤ t then (1 : ℝ) else -1) * D t :=
      hae0.mono fun t ht ↦ by
        dsimp only [v, D]
        rw [weightedVerticalDiv_eq_of_verticalCoord_ne_zero hφ2.contDiffAt (by simpa using ht),
          verticalCoord_splitVec, ← hderiv1, ← hderiv2]
    rw [integral_eq_intervalIntegral_of_ae_vanish hR0 hae_eq
      (fun t ht ↦ by rw [(hvan t ht).2, mul_zero])]
    have hInt : ∀ {c d : ℝ}, c ≤ d →
        IntervalIntegrable (fun t ↦ (if 0 ≤ t then (1 : ℝ) else -1) * D t) volume c d :=
      fun {c d} hcd ↦ (intervalIntegrable_weightedDiv_1d ha hg_cd hg0 c d).mono_fun
        ((measurable_const.ite measurableSet_Ici measurable_const).aestronglyMeasurable.mul
          (by rw [Set.uIoc_of_le hcd]
              exact (intervalIntegrable_weightedDiv_1d ha hg_cd hg0 c d).aestronglyMeasurable))
        (ae_of_all _ fun t ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_mul]
          have h1 : |if (0 : ℝ) ≤ t then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
          rw [h1, one_mul, Real.norm_eq_abs])
    rw [← intervalIntegral.integral_add_adjacent_intervals (hInt (by linarith : -R ≤ 0))
      (hInt hR0)]
    have hneg_side : ∫ t in (-R)..0, (if 0 ≤ t then (1 : ℝ) else -1) * D t = 0 := by
      have hcon : ∫ t in (-R)..0, (if 0 ≤ t then (1 : ℝ) else -1) * D t =
          ∫ t in (-R)..0, -((1 : ℝ) * D t) := intervalIntegral.integral_congr_ae <| by
        filter_upwards [hae0] with t ht hmem
        rw [Set.uIoc_of_le (by linarith : -R ≤ 0)] at hmem
        simp [(lt_of_le_of_ne hmem.2 ht).not_ge]
      rw [hcon, intervalIntegral.integral_neg,
        vertical_ibp_side_1d ha (by linarith : -R ≤ 0) (fun h ↦ lt_irrefl 0 h.2)
          (contDiff_const (c := (1 : ℝ))) hg_cd (by simp) hg0
          ⟨by simp [(hvan (-R) (by rw [abs_neg, abs_of_nonneg hR0])).1], by simp⟩
          ⟨by simp [hg0], by simp⟩]
      simp
    have hpos_side : ∫ t in (0 : ℝ)..R, (if 0 ≤ t then (1 : ℝ) else -1) * D t = 0 := by
      have hcon : ∫ t in (0 : ℝ)..R, (if 0 ≤ t then (1 : ℝ) else -1) * D t =
          ∫ t in (0 : ℝ)..R, (1 : ℝ) * D t := intervalIntegral.integral_congr fun t hmem ↦ by
        rw [Set.uIcc_of_le hR0] at hmem; simp [hmem.1]
      rw [hcon, vertical_ibp_side_1d ha hR0 (fun h ↦ lt_irrefl 0 h.1)
          (contDiff_const (c := (1 : ℝ))) hg_cd (by simp) hg0
          ⟨by simp [hg0], by simp⟩
          ⟨by simp [(hvan R (by rw [abs_of_nonneg hR0])).1], by simp⟩]
      simp
    rw [hneg_side, hpos_side, add_zero]; rfl
  rw [hrew_op, integral_add hi_hl hi_vd, hhoriz0, hvert0, add_zero]

end Witnesses

end PaperLib.Analysis.PDE.CaffarelliSilvestre
