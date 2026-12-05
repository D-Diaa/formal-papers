module

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.MeasureTheory.Group.OrthogonalHaar
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import TauCeti.RingTheory.MvPolynomial.Harmonic.Orthogonal

/-!
# Equator-Average Operator, Spherical Harmonics, and Frame Functions on $\mathbb{S}^2$

This module develops the equator-average operator on continuous real-valued functions on the
two-sphere $\mathbb{S}^2 \subset \mathbb{R}^3$, computes its exact eigenvalues on each space of
spherical harmonics via the polynomial Laplacian, establishes its self-adjointness on
$L^2(\mathbb{S}^2, \sigma)$, and deduces unconditionally under standard Lean axioms that every
continuous real frame function on $\mathbb{S}^2$ is a quadratic form
$u \mapsto \langle u, Tu \rangle$ for a symmetric continuous linear operator $T$ on $\mathbb{R}^3$.

## Main definitions

- `PaperLib.VonNeumannAlgebra.e2`, `PaperLib.VonNeumannAlgebra.equatorPt`: the north pole
  $(0, 0, 1)$ and standard equator parametrization $\theta \mapsto (\cos \theta, \sin \theta, 0)$
  on $\mathbb{S}^2$.
- `PaperLib.VonNeumannAlgebra.equatorAverage`: the continuous equator-average operator
  $f \mapsto \bar{f}$ on $C(\mathbb{S}^2, \mathbb{R})$.
- `PaperLib.VonNeumannAlgebra.equatorAverageEigenval`: the eigenvalue $c_d$ of the equator
  average on degree-$d$ spherical harmonics.

## Main results

- `PaperLib.VonNeumannAlgebra.equatorAverage_actSphere`: $O(3)$-equivariance of `equatorAverage`.
- `PaperLib.VonNeumannAlgebra.equatorAverageEigenval_two`,
  `PaperLib.VonNeumannAlgebra.equatorAverageEigenval_ne_neg_half`: $c_2 = -1/2$ and
  $c_d \neq -1/2$ for $d \neq 2$.
- `PaperLib.VonNeumannAlgebra.integral_equatorAverage_mul`: self-adjointness of `equatorAverage`
  with respect to `TauCeti.Probability.uniformSphereMeasure`.
- `PaperLib.VonNeumannAlgebra.equatorAverage_of_mem_sphericalHarmonicSubmodule`: spectral action
  `equatorAverage Y = equatorAverageEigenval d • Y` on degree-$d$ spherical harmonics.
- `PaperLib.VonNeumannAlgebra.exists_symmCLM_of_continuous_frameFunction`: every continuous real
  frame function on $\mathbb{S}^2$ is represented by a symmetric continuous linear operator on
  $\mathbb{R}^3$.

## References

- A. M. Gleason, *Measures on the closed subspaces of a Hilbert space*, J. Math. Mech. **6**
  (1957), 885–893.
-/

public section

noncomputable section

open scoped Real InnerProductSpace Matrix
open MeasureTheory Metric Set

namespace PaperLib.VonNeumannAlgebra

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private abbrev O3 := Matrix.orthogonalGroup (Fin 3) ℝ

/-! ### 1. Pole, Equator Parametrization, and $O(3)$ Geometry -/

/-- The standard third basis unit vector $(0, 0, 1) \in \mathbb{S}^2$. -/
def e2 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 ![0, 0, 1], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three]
    nlinarith [norm_nonneg (WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ))]⟩

@[simp, grind =]
theorem coe_e2 :
    (e2 : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![0, 0, 1] := by rfl

private theorem e2_ofLp : (e2 : E3).ofLp = ![0, 0, 1] := rfl

/-- The standard equator parametrization $\theta \mapsto (\cos \theta, \sin \theta, 0)$ on
$\mathbb{S}^2$. -/
def equatorPt (θ : ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖WithLp.toLp 2 (![Real.cos θ, Real.sin θ, 0] : Fin 3 → ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
      linarith [Real.cos_sq_add_sin_sq θ]
    nlinarith [norm_nonneg (WithLp.toLp 2 (![Real.cos θ, Real.sin θ, 0] : Fin 3 → ℝ))]⟩

@[simp, grind =]
theorem coe_equatorPt (θ : ℝ) :
    (equatorPt θ : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0] := by rfl

private theorem equatorPt_ofLp (θ : ℝ) :
    (equatorPt θ : E3).ofLp = ![Real.cos θ, Real.sin θ, 0] := rfl

private theorem continuous_equatorPt : Continuous equatorPt := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℝ).comp ?_) _
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin
  · exact continuous_const

private theorem equatorPt_periodic : Function.Periodic equatorPt (2 * Real.pi) := fun θ ↦ by
  apply Subtype.ext; apply PiLp.ext; intro i
  fin_cases i <;> simp [equatorPt, Real.cos_add_two_pi, Real.sin_add_two_pi]

private def e0 : S2 := equatorPt 0

private theorem e0_ofLp : (e0 : E3).ofLp = ![1, 0, 0] := by
  ext i; fin_cases i <;> simp [e0, equatorPt]

private def rotZ (θ : ℝ) : O3 :=
  ⟨Matrix.of ![![Real.cos θ, -Real.sin θ, 0], ![Real.sin θ, Real.cos θ, 0], ![0, 0, 1]], by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [Real.sin_sq_add_cos_sq θ]⟩

private theorem actSphere_rotZ_e0 (θ : ℝ) :
    Matrix.OrthogonalGroup.actSphere (rotZ θ) e0 = equatorPt θ := by
  apply Subtype.ext; apply PiLp.ext; intro i
  rw [Matrix.OrthogonalGroup.coe_actSphere, Matrix.OrthogonalGroup.toLinearIsometryEquiv_apply_ofLp]
  fin_cases i <;> simp [rotZ, e0, equatorPt, Fin.sum_univ_three]

private theorem actSphere_rotZ_e2 (θ : ℝ) :
    Matrix.OrthogonalGroup.actSphere (rotZ θ) e2 = e2 := by
  apply Subtype.ext; apply PiLp.ext; intro i
  rw [Matrix.OrthogonalGroup.coe_actSphere, Matrix.OrthogonalGroup.toLinearIsometryEquiv_apply_ofLp]
  fin_cases i <;> simp [rotZ, e2, Fin.sum_univ_three]

private def swap02 : O3 :=
  ⟨Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]], by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

private theorem actSphere_swap02_e0 :
    Matrix.OrthogonalGroup.actSphere swap02 e0 = e2 := by
  apply Subtype.ext; apply PiLp.ext; intro i
  rw [Matrix.OrthogonalGroup.coe_actSphere, Matrix.OrthogonalGroup.toLinearIsometryEquiv_apply_ofLp]
  fin_cases i <;> simp [swap02, e0_ofLp, e2, Fin.sum_univ_three]

private theorem actSphere_swap02_e2 :
    Matrix.OrthogonalGroup.actSphere swap02 e2 = e0 := by
  apply Subtype.ext; apply PiLp.ext; intro i
  rw [Matrix.OrthogonalGroup.coe_actSphere, Matrix.OrthogonalGroup.toLinearIsometryEquiv_apply_ofLp]
  fin_cases i <;> simp [swap02, e0_ofLp, e2, Fin.sum_univ_three]

private theorem exists_angle_of_sq_add_sq_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ α : ℝ, Real.cos α = a ∧ Real.sin α = b := by
  let z : ℂ := ⟨a, b⟩
  have hnorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, show a * a + b * b = 1 by nlinarith, Real.sqrt_one]
  refine ⟨z.arg, ?_, ?_⟩
  · simpa [z, hnorm] using Complex.cos_arg
      (show z ≠ 0 by intro hz; rw [hz, norm_zero] at hnorm; norm_num at hnorm)
  · simpa [z, hnorm] using Complex.sin_arg z

private theorem stabilizer_e2_actSphere_equatorPt {k : O3}
    (hk : Matrix.OrthogonalGroup.actSphere k e2 = e2) :
    ∃ α : ℝ, (∀ θ : ℝ, Matrix.OrthogonalGroup.actSphere k (equatorPt θ) = equatorPt (α + θ)) ∨
      (∀ θ : ℝ, Matrix.OrthogonalGroup.actSphere k (equatorPt θ) = equatorPt (α - θ)) := by
  have hcol2 : ∀ i : Fin 3, (k : Matrix (Fin 3) (Fin 3) ℝ) i 2 = if i = 2 then 1 else 0 := by
    intro i
    have hi := congrArg (fun u : S2 ↦ (u : E3).ofLp i) hk
    rw [Matrix.OrthogonalGroup.coe_actSphere,
      Matrix.OrthogonalGroup.toLinearIsometryEquiv_apply_ofLp] at hi
    simp only [Fin.sum_univ_three, e2_ofLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add] at hi
    fin_cases i <;> simpa using hi
  have hkkT : (k : Matrix (Fin 3) (Fin 3) ℝ) * (k : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp k.2
  have hkTk : (k : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (k : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp k.2
  have hrow2_sq : (k : Matrix (Fin 3) (Fin 3) ℝ) 2 0 ^ 2 +
      (k : Matrix (Fin 3) (Fin 3) ℝ) 2 1 ^ 2 + (k : Matrix (Fin 3) (Fin 3) ℝ) 2 2 ^ 2 = 1 := by
    have h := congrFun (congrFun hkkT 2) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_three] at h
    nlinarith
  have hk22 : (k : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = 1 := by simpa using hcol2 2
  have hk20 : (k : Matrix (Fin 3) (Fin 3) ℝ) 2 0 = 0 := by nlinarith
  have hk21 : (k : Matrix (Fin 3) (Fin 3) ℝ) 2 1 = 0 := by nlinarith
  have hcol0_sq : (k : Matrix (Fin 3) (Fin 3) ℝ) 0 0 ^ 2 +
      (k : Matrix (Fin 3) (Fin 3) ℝ) 1 0 ^ 2 = 1 := by
    have h := congrFun (congrFun hkTk 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_three, hk20] at h
    nlinarith
  have hcol1_sq : (k : Matrix (Fin 3) (Fin 3) ℝ) 0 1 ^ 2 +
      (k : Matrix (Fin 3) (Fin 3) ℝ) 1 1 ^ 2 = 1 := by
    have h := congrFun (congrFun hkTk 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_three, hk21] at h
    nlinarith
  have hcol01 : (k : Matrix (Fin 3) (Fin 3) ℝ) 0 0 * (k : Matrix (Fin 3) (Fin 3) ℝ) 0 1 +
      (k : Matrix (Fin 3) (Fin 3) ℝ) 1 0 * (k : Matrix (Fin 3) (Fin 3) ℝ) 1 1 = 0 := by
    have h := congrFun (congrFun hkTk 0) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1),
      Fin.sum_univ_three, hk20, hk21] at h
    nlinarith
  obtain ⟨α, hcos, hsin⟩ := exists_angle_of_sq_add_sq_eq_one hcol0_sq
  let c := (k : Matrix (Fin 3) (Fin 3) ℝ) 0 1
  let d := (k : Matrix (Fin 3) (Fin 3) ℝ) 1 1
  let s := -Real.sin α * c + Real.cos α * d
  have hs_sq : s ^ 2 = 1 := by
    have hsc := Real.sin_sq_add_cos_sq α
    have h1 : Real.cos α * c + Real.sin α * d = 0 := by rw [hcos, hsin]; exact hcol01
    have h2 : c ^ 2 + d ^ 2 = 1 := hcol1_sq
    nlinarith [sq_nonneg s]
  have hc_eq : c = -s * Real.sin α := by
    have hsc := Real.sin_sq_add_cos_sq α
    have h1 : Real.cos α * c + Real.sin α * d = 0 := by rw [hcos, hsin]; exact hcol01
    dsimp only [s]; nlinarith
  have hd_eq : d = s * Real.cos α := by
    have hsc := Real.sin_sq_add_cos_sq α
    have h1 : Real.cos α * c + Real.sin α * d = 0 := by rw [hcos, hsin]; exact hcol01
    dsimp only [s]; nlinarith
  have hact (θ β : ℝ)
      (h0 : (k : Matrix (Fin 3) (Fin 3) ℝ) 0 0 * Real.cos θ + c * Real.sin θ = Real.cos β)
      (h1 : (k : Matrix (Fin 3) (Fin 3) ℝ) 1 0 * Real.cos θ + d * Real.sin θ = Real.sin β) :
      Matrix.OrthogonalGroup.actSphere k (equatorPt θ) = equatorPt β := by
    apply Subtype.ext; apply PiLp.ext; intro i
    rw [Matrix.OrthogonalGroup.coe_actSphere,
      Matrix.OrthogonalGroup.toLinearIsometryEquiv_apply_ofLp]
    fin_cases i
    · simpa [Fin.sum_univ_three, equatorPt_ofLp, c] using h0
    · simpa [Fin.sum_univ_three, equatorPt_ofLp, d] using h1
    · simp [Fin.sum_univ_three, equatorPt, hk20, hk21]
  refine ⟨α, ?_⟩
  rcases sq_eq_one_iff.mp hs_sq with hs | hs
  · left; intro θ
    refine hact θ (α + θ) ?_ ?_
    · rw [← hcos, hc_eq, hs, Real.cos_add]; ring
    · rw [← hsin, hd_eq, hs, Real.sin_add]; ring
  · right; intro θ
    refine hact θ (α - θ) ?_ ?_
    · rw [← hcos, hc_eq, hs, Real.cos_sub]; ring
    · rw [← hsin, hd_eq, hs, Real.sin_sub]; ring

private theorem periodic_intervalIntegral_add_left {φ : ℝ → ℝ}
    (hφ : Function.Periodic φ (2 * Real.pi)) (α : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), φ (α + θ) = ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ := by
  rw [intervalIntegral.integral_comp_add_left]
  simpa using hφ.intervalIntegral_add_eq α 0

private theorem periodic_intervalIntegral_sub_left {φ : ℝ → ℝ}
    (hφ : Function.Periodic φ (2 * Real.pi)) (α : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), φ (α - θ) = ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ := by
  rw [intervalIntegral.integral_comp_sub_left]
  have h := hφ.intervalIntegral_add_eq (α - 2 * Real.pi) 0
  simpa [sub_add_cancel, zero_add] using h

private theorem equatorIntegral_eq_of_actSphere_eq (f : C(S2, ℝ)) {g₁ g₂ : O3}
    (h : Matrix.OrthogonalGroup.actSphere g₁ e2 = Matrix.OrthogonalGroup.actSphere g₂ e2) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Matrix.OrthogonalGroup.actSphere g₁ (equatorPt θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Matrix.OrthogonalGroup.actSphere g₂ (equatorPt θ)) := by
  have hk : Matrix.OrthogonalGroup.actSphere (g₁⁻¹ * g₂) e2 = e2 := by
    rw [Matrix.OrthogonalGroup.actSphere_mul, ← h, Matrix.OrthogonalGroup.actSphere_inv_actSphere]
  obtain ⟨α, hα | hα⟩ := stabilizer_e2_actSphere_equatorPt hk
  · have hper : Function.Periodic
        (fun θ ↦ f (Matrix.OrthogonalGroup.actSphere g₁ (equatorPt θ))) (2 * Real.pi) :=
      fun θ ↦ by dsimp only; rw [equatorPt_periodic θ]
    have hfun : (fun θ ↦ f (Matrix.OrthogonalGroup.actSphere g₂ (equatorPt θ))) =
        fun θ ↦ f (Matrix.OrthogonalGroup.actSphere g₁ (equatorPt (α + θ))) := by
      ext θ
      have hg2 : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
      rw [hg2, Matrix.OrthogonalGroup.actSphere_mul, hα θ]
    rw [hfun, periodic_intervalIntegral_add_left hper α]
  · have hper : Function.Periodic
        (fun θ ↦ f (Matrix.OrthogonalGroup.actSphere g₁ (equatorPt θ))) (2 * Real.pi) :=
      fun θ ↦ by dsimp only; rw [equatorPt_periodic θ]
    have hfun : (fun θ ↦ f (Matrix.OrthogonalGroup.actSphere g₂ (equatorPt θ))) =
        fun θ ↦ f (Matrix.OrthogonalGroup.actSphere g₁ (equatorPt (α - θ))) := by
      ext θ
      have hg2 : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
      rw [hg2, Matrix.OrthogonalGroup.actSphere_mul, hα θ]
    rw [hfun, periodic_intervalIntegral_sub_left hper α]

private def equatorAverageRaw (f : C(S2, ℝ)) (u : S2) : ℝ :=
  let g := (MulAction.exists_smul_eq O3 e2 u).choose
  (2 * Real.pi)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Matrix.OrthogonalGroup.actSphere g (equatorPt θ))

private theorem equatorAverageRaw_actSphere (f : C(S2, ℝ)) (g : O3) :
    equatorAverageRaw f (Matrix.OrthogonalGroup.actSphere g e2) =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Matrix.OrthogonalGroup.actSphere g (equatorPt θ)) := by
  dsimp only [equatorAverageRaw]
  congr 1
  exact equatorIntegral_eq_of_actSphere_eq f
    (MulAction.exists_smul_eq O3 e2 (Matrix.OrthogonalGroup.actSphere g e2)).choose_spec

private theorem continuous_equatorAverageRaw (f : C(S2, ℝ)) : Continuous (equatorAverageRaw f) := by
  let orb : O3 → S2 := fun g ↦ Matrix.OrthogonalGroup.actSphere g e2
  have horb_cont : Continuous orb := Matrix.OrthogonalGroup.continuous_actSphere_left e2
  have horb_surj : Function.Surjective orb := fun u ↦ MulAction.exists_smul_eq O3 e2 u
  have horb_quot : Topology.IsQuotientMap orb :=
    (horb_cont.isClosedMap).isQuotientMap horb_cont horb_surj
  rw [horb_quot.continuous_iff]
  have hcomp : (equatorAverageRaw f ∘ orb) = fun g : O3 ↦
      (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Matrix.OrthogonalGroup.actSphere g (equatorPt θ)) := by
    ext g; exact equatorAverageRaw_actSphere f g
  rw [hcomp]
  refine continuous_const.mul ?_
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * Real.pi)
  have hcont : Continuous (fun p : O3 × ℝ ↦
      f (Matrix.OrthogonalGroup.actSphere p.1 (equatorPt p.2))) :=
    f.continuous.comp (Matrix.OrthogonalGroup.continuous_actSphere.comp
      (continuous_fst.prodMk (continuous_equatorPt.comp continuous_snd)))
  exact hcont

/-- The equator-average operator on $C(\mathbb{S}^2, \mathbb{R})$, sending a continuous function
$f$ to the function whose value at $u \in \mathbb{S}^2$ is the uniform average of $f$ over the
great circle orthogonal to $u$. -/
def equatorAverage (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ) :=
  ⟨equatorAverageRaw f, continuous_equatorAverageRaw f⟩

/-- Explicit integral formula for `equatorAverage f` at any rotated pole `actSphere g e2`. -/
theorem equatorAverage_actSphere
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ))
    (g : Matrix.orthogonalGroup (Fin 3) ℝ) :
    equatorAverage f (Matrix.OrthogonalGroup.actSphere g e2) =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (Matrix.OrthogonalGroup.actSphere g (equatorPt θ)) :=
  equatorAverageRaw_actSphere f g

/-! ### 2. Self-Adjointness on $L^2(\mathbb{S}^2, \sigma)$ -/

private theorem integral_equatorAverage_mul_eq_haar (f h : C(S2, ℝ)) :
    ∫ u, equatorAverage f u * h u ∂TauCeti.Probability.uniformSphereMeasure E3 =
      ∫ g, f (Matrix.OrthogonalGroup.actSphere g e0) *
        h (Matrix.OrthogonalGroup.actSphere g e2) ∂Matrix.OrthogonalGroup.haarProbMeasure 3 := by
  let μ := Matrix.OrthogonalGroup.haarProbMeasure 3
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hν_fin : IsFiniteMeasure ν :=
    ⟨by simp only [ν, Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  rw [← Matrix.OrthogonalGroup.map_actSphere_haarProbMeasure 3 e2]
  have hcont_prod : Continuous (fun u : S2 ↦ equatorAverage f u * h u) :=
    (equatorAverage f).continuous.mul h.continuous
  rw [MeasureTheory.integral_map (Matrix.OrthogonalGroup.continuous_actSphere_left e2).aemeasurable
    hcont_prod.aestronglyMeasurable]
  have hstep1 :
      (∫ g, equatorAverage f (Matrix.OrthogonalGroup.actSphere g e2) *
          h (Matrix.OrthogonalGroup.actSphere g e2) ∂μ) =
        (2 * Real.pi)⁻¹ * ∫ g, (∫ θ, f (Matrix.OrthogonalGroup.actSphere g (equatorPt θ)) *
          h (Matrix.OrthogonalGroup.actSphere g e2) ∂ν) ∂μ := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    dsimp only
    rw [equatorAverage_actSphere, intervalIntegral.integral_of_le h2pi, mul_assoc,
      ← MeasureTheory.integral_mul_const]
  rw [hstep1]
  have hint : Integrable
      (Function.uncurry fun (g : O3) (θ : ℝ) ↦
        f (Matrix.OrthogonalGroup.actSphere g (equatorPt θ)) *
          h (Matrix.OrthogonalGroup.actSphere g e2)) (μ.prod ν) := by
    have hcont : Continuous (fun p : O3 × ℝ ↦
        f (Matrix.OrthogonalGroup.actSphere p.1 (equatorPt p.2)) *
          h (Matrix.OrthogonalGroup.actSphere p.1 e2)) :=
      (f.continuous.comp (Matrix.OrthogonalGroup.continuous_actSphere.comp
        (continuous_fst.prodMk (continuous_equatorPt.comp continuous_snd)))).mul
        (h.continuous.comp
          ((Matrix.OrthogonalGroup.continuous_actSphere_left e2).comp continuous_fst))
    refine Integrable.of_bound hcont.aestronglyMeasurable (‖f‖ * ‖h‖)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry]
    rw [norm_mul]
    exact mul_le_mul (ContinuousMap.norm_coe_le_norm f _) (ContinuousMap.norm_coe_le_norm h _)
      (norm_nonneg _) (norm_nonneg _)
  rw [MeasureTheory.integral_integral_swap hint]
  have hinner : ∀ θ : ℝ,
      (∫ g, f (Matrix.OrthogonalGroup.actSphere g (equatorPt θ)) *
        h (Matrix.OrthogonalGroup.actSphere g e2) ∂μ) =
      ∫ g, f (Matrix.OrthogonalGroup.actSphere g e0) *
        h (Matrix.OrthogonalGroup.actSphere g e2) ∂μ := fun θ ↦ by
    have hrew : (fun g : O3 ↦ f (Matrix.OrthogonalGroup.actSphere g (equatorPt θ)) *
        h (Matrix.OrthogonalGroup.actSphere g e2)) =
        fun g : O3 ↦ f (Matrix.OrthogonalGroup.actSphere (g * rotZ θ) e0) *
          h (Matrix.OrthogonalGroup.actSphere (g * rotZ θ) e2) := by
      ext g
      rw [Matrix.OrthogonalGroup.actSphere_mul, Matrix.OrthogonalGroup.actSphere_mul,
        actSphere_rotZ_e0, actSphere_rotZ_e2]
    rw [hrew]
    exact MeasureTheory.integral_mul_right_eq_self
      (fun g : O3 ↦ f (Matrix.OrthogonalGroup.actSphere g e0) *
        h (Matrix.OrthogonalGroup.actSphere g e2)) (rotZ θ)
  simp_rw [hinner]
  rw [MeasureTheory.integral_const, smul_eq_mul]
  have hvol : ν.real Set.univ = 2 * Real.pi := by
    simp [ν, Measure.real, Real.volume_Ioc, Real.pi_nonneg]
  rw [hvol, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- The equator-average operator is self-adjoint with respect to the uniform surface measure on
$\mathbb{S}^2$. -/
theorem integral_equatorAverage_mul
    (f h : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) :
    ∫ u, equatorAverage f u * h u ∂TauCeti.Probability.uniformSphereMeasure
      (EuclideanSpace ℝ (Fin 3)) =
    ∫ u, f u * equatorAverage h u ∂TauCeti.Probability.uniformSphereMeasure
      (EuclideanSpace ℝ (Fin 3)) := by
  rw [integral_equatorAverage_mul_eq_haar f h]
  have hswap :
      (∫ g, f (Matrix.OrthogonalGroup.actSphere g e0) *
        h (Matrix.OrthogonalGroup.actSphere g e2) ∂Matrix.OrthogonalGroup.haarProbMeasure 3) =
      ∫ g, h (Matrix.OrthogonalGroup.actSphere g e0) *
        f (Matrix.OrthogonalGroup.actSphere g e2) ∂Matrix.OrthogonalGroup.haarProbMeasure 3 := by
    rw [← MeasureTheory.integral_mul_right_eq_self
      (fun g : O3 ↦ f (Matrix.OrthogonalGroup.actSphere g e0) *
        h (Matrix.OrthogonalGroup.actSphere g e2)) swap02]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    dsimp only
    rw [Matrix.OrthogonalGroup.actSphere_mul, Matrix.OrthogonalGroup.actSphere_mul,
      actSphere_swap02_e0, actSphere_swap02_e2, mul_comm]
  rw [hswap, ← integral_equatorAverage_mul_eq_haar h f]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ mul_comm _ _)

/-! ### 3. Eigenvalues on Spherical Harmonics -/

/-- The eigenvalue of `equatorAverage` on degree-$d$ spherical harmonics on $\mathbb{S}^2$:
$0$ for odd $d$ and $(-1)^{d/2} \binom{d}{d/2} / 4^{d/2}$ for even $d$. -/
def equatorAverageEigenval (d : ℕ) : ℝ :=
  if d % 2 = 1 then 0
  else (-1 : ℝ) ^ (d / 2) * (Nat.choose d (d / 2) : ℝ) / (4 : ℝ) ^ (d / 2)

theorem equatorAverageEigenval_def (d : ℕ) :
    equatorAverageEigenval d =
      if d % 2 = 1 then 0
      else (-1 : ℝ) ^ (d / 2) * (Nat.choose d (d / 2) : ℝ) / (4 : ℝ) ^ (d / 2) := by
  unfold equatorAverageEigenval; rfl

@[simp]
theorem equatorAverageEigenval_two : equatorAverageEigenval 2 = -(1 / 2 : ℝ) := by
  rw [equatorAverageEigenval_def]
  norm_num

private theorem centralBinom_div_four_pow_le_three_eighths :
    ∀ m : ℕ, 2 ≤ m → (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m ≤ 3 / 8 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    have h42 : Nat.choose 4 2 = 6 := by decide
    norm_num [h42]
  | succ k hk ih =>
    have hrec_nat : Nat.choose (2 * (k + 1)) (k + 1) * (k + 1) =
        (4 * k + 2) * Nat.choose (2 * k) k := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * (k + 1) by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
      have hsub1 : 2 * (k + 1) - (k + 1) = k + 1 := by omega
      have hsub2 : 2 * k - k = k := by omega
      rw [hsub1] at h1
      rw [hsub2] at h2
      have hfac : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ,
          Nat.factorial_succ]
        ring
      have hfk : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
      have hpos : 0 < (k + 1) * k.factorial * k.factorial := by positivity
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc Nat.choose (2 * (k + 1)) (k + 1) * (k + 1) * ((k + 1) * k.factorial * k.factorial)
          = Nat.choose (2 * (k + 1)) (k + 1) * (k + 1).factorial * (k + 1).factorial := by
              rw [hfk]; ring
        _ = (2 * (k + 1)).factorial := h1
        _ = (2 * k + 2) * (2 * k + 1) * (Nat.choose (2 * k) k * k.factorial * k.factorial) := by
              rw [hfac, h2]
        _ = (4 * k + 2) * Nat.choose (2 * k) k * ((k + 1) * k.factorial * k.factorial) := by
              ring
    have hrec : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) / (4 : ℝ) ^ (k + 1) =
        ((4 * (k : ℝ) + 2) / (4 * ((k : ℝ) + 1))) *
          ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) := by
      have hcast : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) * ((k : ℝ) + 1) =
          (4 * (k : ℝ) + 2) * (Nat.choose (2 * k) k : ℝ) := by
        exact_mod_cast hrec_nat
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
      rw [pow_succ]
      field_simp
      linarith
    rw [hrec]
    have hfrac_le : (4 * (k : ℝ) + 2) / (4 * ((k : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hnonneg : 0 ≤ (Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k := by positivity
    calc ((4 * (k : ℝ) + 2) / (4 * ((k : ℝ) + 1))) *
            ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k)
        ≤ 1 * ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right hfrac_le hnonneg
      _ = (Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k := one_mul _
      _ ≤ 3 / 8 := ih

/-- For every degree $d \neq 2$, the equator-average eigenvalue $c_d$ is strictly distinct from
$-1/2$. -/
theorem equatorAverageEigenval_ne_neg_half {d : ℕ} (hd : d ≠ 2) :
    equatorAverageEigenval d ≠ -(1 / 2 : ℝ) := by
  rw [equatorAverageEigenval_def]
  split_ifs with hodd
  · norm_num
  · have heven : d % 2 = 0 := by omega
    set m := d / 2
    have hdm : d = 2 * m := by omega
    rcases m with _ | _ | m'
    · subst hdm; norm_num
    · exfalso; exact hd (by omega)
    · have hle := centralBinom_div_four_pow_le_three_eighths (m' + 2) (by omega)
      have habs : |(-1 : ℝ) ^ (m' + 2) * (Nat.choose d (m' + 2) : ℝ) / (4 : ℝ) ^ (m' + 2)| ≤
          3 / 8 := by
        rw [hdm, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
        exact hle
      intro heq
      rw [heq] at habs
      norm_num at habs

private def trigMoment (a b : ℕ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ a * Real.sin θ ^ b

private theorem trigMoment_zero_zero : trigMoment 0 0 = 1 := by
  simp [trigMoment]
  field_simp [Real.pi_ne_zero]

private theorem trigMoment_one_zero : trigMoment 1 0 = 0 := by
  simp only [trigMoment, pow_one, pow_zero, mul_one]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 2 * Real.pi)
    (f := Real.sin) (f' := Real.cos) (fun θ _ ↦ Real.hasDerivAt_sin θ)
    (Real.continuous_cos.intervalIntegrable _ _)
  rw [h, Real.sin_two_pi, Real.sin_zero, sub_self, mul_zero]

private theorem trigMoment_zero_one : trigMoment 0 1 = 0 := by
  simp only [trigMoment, pow_zero, pow_one, one_mul]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 2 * Real.pi)
    (f := fun θ ↦ -Real.cos θ) (f' := Real.sin)
    (fun θ _ ↦ by simpa using (Real.hasDerivAt_cos θ).fun_neg)
    (Real.continuous_sin.intervalIntegrable _ _)
  rw [h, Real.cos_two_pi, Real.cos_zero, sub_self, mul_zero]

private theorem hasDerivAt_trigTerm1 (a b : ℕ) (θ : ℝ) :
    HasDerivAt (fun t ↦ -(a : ℝ) * Real.cos t ^ (a - 1) * Real.sin t ^ (b + 1))
      (((a * (a - 1) : ℕ) : ℝ) * Real.cos θ ^ (a - 2) * Real.sin θ ^ b -
        (a : ℝ) * ((a : ℝ) + (b : ℝ)) * (Real.cos θ ^ a * Real.sin θ ^ b)) θ := by
  rcases a with _ | _ | n
  · simpa using hasDerivAt_const θ (0 : ℝ)
  · have h1 := ((Real.hasDerivAt_sin θ).fun_pow (b + 1)).fun_neg
    have hfn : (fun t ↦ -((1 : ℕ) : ℝ) * Real.cos t ^ (1 - 1) * Real.sin t ^ (b + 1)) =
        fun t ↦ -(Real.sin t ^ (b + 1)) := by ext t; simp
    rw [hfn]
    convert h1 using 1
    simp only [Nat.add_sub_cancel, Nat.sub_self, mul_zero, Nat.cast_zero, zero_mul, zero_sub]
    push_cast; ring
  · have hcos := (Real.hasDerivAt_cos θ).fun_pow (n + 1)
    have hsin := (Real.hasDerivAt_sin θ).fun_pow (b + 1)
    have hprod := (hcos.const_mul (-((n + 2 : ℕ) : ℝ))).fun_mul hsin
    have hfn : (fun t ↦ -((n + 2 : ℕ) : ℝ) * Real.cos t ^ (n + 2 - 1) * Real.sin t ^ (b + 1)) =
        fun t ↦ (-((n + 2 : ℕ) : ℝ) * Real.cos t ^ (n + 1)) * Real.sin t ^ (b + 1) := by
      ext t; rfl
    rw [hfn]
    convert hprod using 1
    have hsc := Real.sin_sq_add_cos_sq θ
    simp only [Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega]
    push_cast
    have hpowc : Real.cos θ ^ (n + 2) = Real.cos θ ^ n * Real.cos θ ^ 2 := by ring
    have hpows : Real.sin θ ^ (b + 1) = Real.sin θ ^ b * Real.sin θ := by ring
    have hpowc1 : Real.cos θ ^ (n + 1) = Real.cos θ ^ n * Real.cos θ := by ring
    rw [hpowc, hpows, hpowc1]
    linear_combination -((n + 2 : ℝ) * (n + 1 : ℝ) * Real.cos θ ^ n * Real.sin θ ^ b) * hsc

private theorem hasDerivAt_trigTerm2 (a b : ℕ) (θ : ℝ) :
    HasDerivAt (fun t ↦ (b : ℝ) * Real.cos t ^ (a + 1) * Real.sin t ^ (b - 1))
      (((b * (b - 1) : ℕ) : ℝ) * Real.cos θ ^ a * Real.sin θ ^ (b - 2) -
        (b : ℝ) * ((a : ℝ) + (b : ℝ)) * (Real.cos θ ^ a * Real.sin θ ^ b)) θ := by
  rcases b with _ | _ | m
  · simpa using hasDerivAt_const θ (0 : ℝ)
  · have h1 := (Real.hasDerivAt_cos θ).fun_pow (a + 1)
    have hfn : (fun t ↦ ((1 : ℕ) : ℝ) * Real.cos t ^ (a + 1) * Real.sin t ^ (1 - 1)) =
        fun t ↦ Real.cos t ^ (a + 1) := by ext t; simp
    rw [hfn]
    convert h1 using 1
    simp only [Nat.add_sub_cancel, Nat.sub_self, mul_zero, Nat.cast_zero, zero_mul, zero_sub]
    push_cast; ring
  · have hcos := (Real.hasDerivAt_cos θ).fun_pow (a + 1)
    have hsin := (Real.hasDerivAt_sin θ).fun_pow (m + 1)
    have hprod := (hcos.const_mul ((m + 2 : ℕ) : ℝ)).fun_mul hsin
    have hfn : (fun t ↦ ((m + 2 : ℕ) : ℝ) * Real.cos t ^ (a + 1) * Real.sin t ^ (m + 2 - 1)) =
        fun t ↦ (((m + 2 : ℕ) : ℝ) * Real.cos t ^ (a + 1)) * Real.sin t ^ (m + 1) := by
      ext t; rfl
    rw [hfn]
    convert hprod using 1
    have hsc := Real.sin_sq_add_cos_sq θ
    simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
    push_cast
    have hpows : Real.sin θ ^ (m + 2) = Real.sin θ ^ m * Real.sin θ ^ 2 := by ring
    have hpowc : Real.cos θ ^ (a + 1) = Real.cos θ ^ a * Real.cos θ := by ring
    have hpows1 : Real.sin θ ^ (m + 1) = Real.sin θ ^ m * Real.sin θ := by ring
    rw [hpows, hpowc, hpows1]
    linear_combination -((m + 2 : ℝ) * (m + 1 : ℝ) * Real.cos θ ^ a * Real.sin θ ^ m) * hsc

private theorem trigMoment_recurrence (a b : ℕ) :
    ((a : ℝ) + (b : ℝ)) ^ 2 * trigMoment a b =
      ((a * (a - 1) : ℕ) : ℝ) * trigMoment (a - 2) b +
        ((b * (b - 1) : ℕ) : ℝ) * trigMoment a (b - 2) := by
  let G : ℝ → ℝ := fun t ↦
    -(a : ℝ) * Real.cos t ^ (a - 1) * Real.sin t ^ (b + 1) +
      (b : ℝ) * Real.cos t ^ (a + 1) * Real.sin t ^ (b - 1)
  let H : ℝ → ℝ := fun θ ↦
    (((a * (a - 1) : ℕ) : ℝ) * Real.cos θ ^ (a - 2) * Real.sin θ ^ b +
      ((b * (b - 1) : ℕ) : ℝ) * Real.cos θ ^ a * Real.sin θ ^ (b - 2)) -
      ((a : ℝ) + (b : ℝ)) ^ 2 * (Real.cos θ ^ a * Real.sin θ ^ b)
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt G (H θ) θ := fun θ _ ↦ by
    have hsum := (hasDerivAt_trigTerm1 a b θ).add (hasDerivAt_trigTerm2 a b θ)
    convert hsum using 1
    dsimp only [H]; ring
  have hcont : Continuous H := by
    dsimp only [H]
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
  have hG : G (2 * Real.pi) - G 0 = 0 := by
    simp [G, Real.cos_two_pi, Real.sin_two_pi]
  rw [hG] at hint
  have hint1 : IntervalIntegrable
      (fun θ ↦ ((a * (a - 1) : ℕ) : ℝ) * Real.cos θ ^ (a - 2) * Real.sin θ ^ b)
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun θ ↦ ((b * (b - 1) : ℕ) : ℝ) * Real.cos θ ^ a * Real.sin θ ^ (b - 2))
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint3 : IntervalIntegrable
      (fun θ ↦ ((a : ℝ) + (b : ℝ)) ^ 2 * (Real.cos θ ^ a * Real.sin θ ^ b))
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hlin : (∫ θ in (0 : ℝ)..(2 * Real.pi), H θ) =
      ((a * (a - 1) : ℕ) : ℝ) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ (a - 2) * Real.sin θ ^ b) +
      ((b * (b - 1) : ℕ) : ℝ) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ a * Real.sin θ ^ (b - 2)) -
      ((a : ℝ) + (b : ℝ)) ^ 2 *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ a * Real.sin θ ^ b) := by
    dsimp only [H]
    rw [intervalIntegral.integral_sub (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2]
    have hr1 : (fun θ ↦ ((a * (a - 1) : ℕ) : ℝ) * Real.cos θ ^ (a - 2) * Real.sin θ ^ b) =
        fun θ ↦ ((a * (a - 1) : ℕ) : ℝ) * (Real.cos θ ^ (a - 2) * Real.sin θ ^ b) := by
      ext θ; ring
    have hr2 : (fun θ ↦ ((b * (b - 1) : ℕ) : ℝ) * Real.cos θ ^ a * Real.sin θ ^ (b - 2)) =
        fun θ ↦ ((b * (b - 1) : ℕ) : ℝ) * (Real.cos θ ^ a * Real.sin θ ^ (b - 2)) := by
      ext θ; ring
    rw [hr1, hr2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [hlin] at hint
  dsimp only [trigMoment]
  have hzero : (2 * Real.pi)⁻¹ *
      (((a * (a - 1) : ℕ) : ℝ) *
          (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ (a - 2) * Real.sin θ ^ b) +
       ((b * (b - 1) : ℕ) : ℝ) *
          (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ a * Real.sin θ ^ (b - 2)) -
       ((a : ℝ) + (b : ℝ)) ^ 2 *
          (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ a * Real.sin θ ^ b)) = 0 := by
    rw [hint, mul_zero]
  linarith

private def monom3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

private theorem monom3_apply_zero (a b c : ℕ) : monom3 a b c 0 = a := by
  simp [monom3]

private theorem monom3_apply_one (a b c : ℕ) : monom3 a b c 1 = b := by
  simp [monom3]

private theorem monom3_apply_two (a b c : ℕ) : monom3 a b c 2 = c := by
  simp [monom3]

private theorem eq_monom3 (m : Fin 3 →₀ ℕ) : m = monom3 (m 0) (m 1) (m 2) := by
  ext i
  fin_cases i <;> simp [monom3_apply_zero, monom3_apply_one, monom3_apply_two]

private theorem monom3_sum (a b c : ℕ) : (monom3 a b c).sum (fun _ k ↦ k) = a + b + c := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three,
    monom3_apply_zero, monom3_apply_one, monom3_apply_two]

private theorem coeff_pderiv_pderiv (p : MvPolynomial (Fin 3) ℝ) (i : Fin 3) (m : Fin 3 →₀ ℕ) :
    (MvPolynomial.pderiv i (MvPolynomial.pderiv i p)).coeff m =
      ((m i + 1 : ℕ) : ℝ) * ((m i + 2 : ℕ) : ℝ) *
        p.coeff (m + Finsupp.single i 2) := by
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
  have hsingle : m + Finsupp.single i 1 + Finsupp.single i 1 = m + Finsupp.single i 2 := by
    rw [add_assoc, ← Finsupp.single_add]
  rw [hsingle]
  simp
  ring

private theorem coeff_laplacian_monom3 (p : MvPolynomial (Fin 3) ℝ) (a b k : ℕ) :
    (MvPolynomial.laplacian p).coeff (monom3 a b k) =
      ((a + 1 : ℕ) : ℝ) * ((a + 2 : ℕ) : ℝ) * p.coeff (monom3 (a + 2) b k) +
      ((b + 1 : ℕ) : ℝ) * ((b + 2 : ℕ) : ℝ) * p.coeff (monom3 a (b + 2) k) +
      ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * p.coeff (monom3 a b (k + 2)) := by
  rw [MvPolynomial.laplacian_apply, MvPolynomial.coeff_sum, Fin.sum_univ_three,
    coeff_pderiv_pderiv, coeff_pderiv_pderiv, coeff_pderiv_pderiv,
    monom3_apply_zero, monom3_apply_one, monom3_apply_two]
  have h0 : monom3 a b k + Finsupp.single 0 2 = monom3 (a + 2) b k := by
    ext i; fin_cases i <;> simp [monom3]
  have h1 : monom3 a b k + Finsupp.single 1 2 = monom3 a (b + 2) k := by
    ext i; fin_cases i <;> simp [monom3]
  have h2 : monom3 a b k + Finsupp.single 2 2 = monom3 a b (k + 2) := by
    ext i; fin_cases i <;> simp [monom3]
  rw [h0, h1, h2]

private def harmSliceSum (p : MvPolynomial (Fin 3) ℝ) (d k : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1),
    p.coeff (monom3 a b k) * trigMoment a b

private theorem coeff_monom3_eq_zero_of_ne {p : MvPolynomial (Fin 3) ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) {a b k : ℕ} (h : a + b + k ≠ d) :
    p.coeff (monom3 a b k) = 0 := by
  by_contra hne
  have h1 := hp hne
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at h1
  exact h (by rw [← monom3_sum]; exact h1)

private theorem harmSliceSum_top {p : MvPolynomial (Fin 3) ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) :
    harmSliceSum p d d = MvPolynomial.eval ![0, 0, 1] p := by
  have h1 : harmSliceSum p d d = p.coeff (monom3 0 0 d) := by
    dsimp only [harmSliceSum]
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · rw [trigMoment_zero_zero, mul_one]
      · intro b _ hb
        rw [coeff_monom3_eq_zero_of_ne hp (by omega), zero_mul]
      · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [coeff_monom3_eq_zero_of_ne hp (by omega), zero_mul]
    · simp
  rw [h1, MvPolynomial.eval_eq']
  by_cases hmem : monom3 0 0 d ∈ p.support
  · rw [Finset.sum_eq_single (monom3 0 0 d)]
    · simp [Fin.prod_univ_three, monom3_apply_zero, monom3_apply_one, monom3_apply_two]
    · intro m hm hne
      have hsum : m 0 + m 1 + m 2 = d := by
        have := hp (MvPolynomial.mem_support_iff.mp hm)
        simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at this
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at this
        exact this
      have h01 : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
        by_contra hboth
        push Not at hboth
        apply hne
        rw [eq_monom3 m, hboth.1, hboth.2]
        have : m 2 = d := by omega
        rw [this]
      rw [Fin.prod_univ_three]
      rcases h01 with h0 | h1
      · simp [zero_pow h0]
      · simp [zero_pow h1]
    · intro habs; exact (habs hmem).elim
  · have hcoeff : p.coeff (monom3 0 0 d) = 0 :=
      MvPolynomial.notMem_support_iff.mp hmem
    rw [hcoeff]
    symm
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hsum : m 0 + m 1 + m 2 = d := by
      have := hp (MvPolynomial.mem_support_iff.mp hm)
      simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at this
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at this
      exact this
    have h01 : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hmem
      have hm_eq : m = monom3 0 0 d := by
        rw [eq_monom3 m, hboth.1, hboth.2]
        have : m 2 = d := by omega
        rw [this]
      rwa [← hm_eq]
    rw [Fin.prod_univ_three]
    rcases h01 with h0 | h1
    · simp [zero_pow h0]
    · simp [zero_pow h1]

private theorem harmSliceSum_pred {p : MvPolynomial (Fin 3) ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) (hd : 1 ≤ d) :
    harmSliceSum p d (d - 1) = 0 := by
  dsimp only [harmSliceSum]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hab : a + b + (d - 1) = d
  · have : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [trigMoment_one_zero, mul_zero]
    · rw [trigMoment_zero_one, mul_zero]
  · rw [coeff_monom3_eq_zero_of_ne hp hab, zero_mul]

private theorem harmSliceSum_zero {p : MvPolynomial (Fin 3) ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) :
    harmSliceSum p d 0 =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        MvPolynomial.eval ![Real.cos θ, Real.sin θ, 0] p := by
  have heval : ∀ θ : ℝ,
      MvPolynomial.eval ![Real.cos θ, Real.sin θ, 0] p =
        ∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1),
          p.coeff (monom3 a b 0) * (Real.cos θ ^ a * Real.sin θ ^ b) := fun θ ↦ by
    rw [MvPolynomial.eval_eq']
    have hsub : p.support.filter (fun m ↦ m 2 = 0) ⊆
        (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).image (fun ab ↦ monom3 ab.1 ab.2 0) := by
      intro m hm
      rw [Finset.mem_filter] at hm
      have hsum : m 0 + m 1 + m 2 = d := by
        have := hp (MvPolynomial.mem_support_iff.mp hm.1)
        simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at this
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at this
        exact this
      rw [Finset.mem_image]
      refine ⟨(m 0, m 1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩, ?_⟩
      rw [← hm.2]; exact (eq_monom3 m).symm
    have hfilt : (∑ m ∈ p.support, p.coeff m *
        ∏ i : Fin 3, ![Real.cos θ, Real.sin θ, 0] i ^ m i) =
      ∑ m ∈ p.support.filter (fun m ↦ m 2 = 0),
        p.coeff m * (Real.cos θ ^ m 0 * Real.sin θ ^ m 1) := by
      rw [← Finset.sum_filter_add_sum_filter_not p.support (fun m ↦ m 2 = 0)]
      have hzero : ∑ m ∈ p.support.filter (fun m ↦ ¬m 2 = 0),
          p.coeff m * ∏ i : Fin 3, ![Real.cos θ, Real.sin θ, 0] i ^ m i = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        rw [Finset.mem_filter] at hm
        simp [Fin.prod_univ_three, zero_pow hm.2]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_filter] at hm
      simp [Fin.prod_univ_three, hm.2]
    rw [hfilt]
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_image]
      · rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [monom3_apply_zero, monom3_apply_one]
      · intro x _ y _ hxy
        have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) hxy
        have h1 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) hxy
        simp only [monom3_apply_zero, monom3_apply_one] at h0 h1
        exact Prod.ext h0 h1
    · intro m hm_img hm
      have hm2 : m 2 = 0 := by
        rcases Finset.mem_image.mp hm_img with ⟨⟨a, b⟩, _, rfl⟩
        exact monom3_apply_two a b 0
      have hnot : m ∉ p.support := fun hmem ↦ hm (Finset.mem_filter.mpr ⟨hmem, hm2⟩)
      rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
  have hcont_sum : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous fun θ ↦ ∑ i ∈ s, f i θ := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert x t hx ih =>
      simp only [Finset.sum_insert hx]
      exact (hf x (Finset.mem_insert_self x t)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
  have hint_sum : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℝ),
      (∀ i ∈ s, Continuous (f i)) →
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ i ∈ s, f i θ) =
        ∑ i ∈ s, ∫ θ in (0 : ℝ)..(2 * Real.pi), f i θ := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert x t hx ih =>
      simp only [Finset.sum_insert hx]
      have hadd := intervalIntegral.integral_add
        ((hf x (Finset.mem_insert_self x t)).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
        ((hcont_sum t f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)).intervalIntegrable
          (μ := volume) 0 (2 * Real.pi))
      exact hadd.trans (congrArg _ (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))
  simp_rw [heval]
  have hI1 := hint_sum (Finset.range (d + 1))
    (fun a θ ↦ ∑ b ∈ Finset.range (d + 1),
      p.coeff (monom3 a b 0) * (Real.cos θ ^ a * Real.sin θ ^ b))
    (fun a _ ↦ hcont_sum (Finset.range (d + 1))
      (fun b θ ↦ p.coeff (monom3 a b 0) * (Real.cos θ ^ a * Real.sin θ ^ b))
      fun b _ ↦ by fun_prop)
  have hI2 : ∀ a, (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ b ∈ Finset.range (d + 1),
      p.coeff (monom3 a b 0) * (Real.cos θ ^ a * Real.sin θ ^ b)) =
      ∑ b ∈ Finset.range (d + 1), ∫ θ in (0 : ℝ)..(2 * Real.pi),
        p.coeff (monom3 a b 0) * (Real.cos θ ^ a * Real.sin θ ^ b) :=
    fun a ↦ hint_sum (Finset.range (d + 1))
      (fun b θ ↦ p.coeff (monom3 a b 0) * (Real.cos θ ^ a * Real.sin θ ^ b))
      (fun b _ ↦ by fun_prop)
  rw [hI1]
  simp_rw [hI2, intervalIntegral.integral_const_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  dsimp only [trigMoment]; ring

private theorem harmSliceSum_step {p : MvPolynomial (Fin 3) ℝ} {d : ℕ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ d) {k : ℕ} (hk : k + 2 ≤ d) :
    ((d - k : ℕ) : ℝ) ^ 2 * harmSliceSum p d k +
      ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * harmSliceSum p d (k + 2) = 0 := by
  obtain ⟨hhom, hlap⟩ := MvPolynomial.mem_harmonicSubmodule_iff.mp hp
  have h1 : ((d - k : ℕ) : ℝ) ^ 2 * harmSliceSum p d k =
      (∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1),
        p.coeff (monom3 a b k) *
          (((a * (a - 1) : ℕ) : ℝ) * trigMoment (a - 2) b)) +
      (∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1),
        p.coeff (monom3 a b k) *
          (((b * (b - 1) : ℕ) : ℝ) * trigMoment a (b - 2))) := by
    dsimp only [harmSliceSum]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : a + b + k = d
    · have hdk : ((d - k : ℕ) : ℝ) = (a : ℝ) + (b : ℝ) := by
        have : d - k = a + b := by omega
        rw [this, Nat.cast_add]
      rw [hdk, show ((a : ℝ) + (b : ℝ)) ^ 2 *
          (p.coeff (monom3 a b k) * trigMoment a b) =
          p.coeff (monom3 a b k) * (((a : ℝ) + (b : ℝ)) ^ 2 * trigMoment a b) by ring,
        trigMoment_recurrence a b, mul_add]
    · rw [coeff_monom3_eq_zero_of_ne hhom hab]; ring
  have hshiftA :
      (∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1),
        p.coeff (monom3 a b k) *
          (((a * (a - 1) : ℕ) : ℝ) * trigMoment (a - 2) b)) =
      ∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1),
        ((a + 1 : ℕ) : ℝ) * ((a + 2 : ℕ) : ℝ) *
          p.coeff (monom3 (a + 2) b k) * trigMoment a b := by
    have hd2 : d + 1 = (d - 1) + 2 := by omega
    have hsplit_lhs :
        (∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1),
          p.coeff (monom3 a b k) *
            (((a * (a - 1) : ℕ) : ℝ) * trigMoment (a - 2) b)) =
        ∑ a ∈ Finset.range (d - 1), ∑ b ∈ Finset.range (d + 1),
          ((a + 1 : ℕ) : ℝ) * ((a + 2 : ℕ) : ℝ) *
            p.coeff (monom3 (a + 2) b k) * trigMoment a b := by
      rw [hd2, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
        Nat.sub_self]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hsub2 : a + 1 + 1 - 2 = a := by omega
      have hsub1 : a + 1 + 1 - 1 = a + 1 := by omega
      rw [hsub2, hsub1, show a + 1 + 1 = a + 2 by omega, Nat.cast_mul]
      ring
    have htail1 : ∑ b ∈ Finset.range (d + 1),
        ((d - 1 + 1 : ℕ) : ℝ) * ((d - 1 + 2 : ℕ) : ℝ) *
          p.coeff (monom3 (d - 1 + 2) b k) * trigMoment (d - 1) b = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [coeff_monom3_eq_zero_of_ne hhom (by omega)]; ring
    have htail2 : ∑ b ∈ Finset.range (d + 1),
        ((d - 1 + 1 + 1 : ℕ) : ℝ) * ((d - 1 + 1 + 2 : ℕ) : ℝ) *
          p.coeff (monom3 (d - 1 + 1 + 2) b k) * trigMoment (d - 1 + 1) b = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [coeff_monom3_eq_zero_of_ne hhom (by omega)]; ring
    have hrhs_split : ∀ f : ℕ → ℝ,
        ∑ a ∈ Finset.range (d + 1), f a =
          (∑ a ∈ Finset.range (d - 1), f a) + f (d - 1) + f (d - 1 + 1) := fun f ↦ by
      rw [hd2, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [hsplit_lhs, hrhs_split, htail1, htail2, add_zero, add_zero]
  have hshiftB :
      (∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1),
        p.coeff (monom3 a b k) *
          (((b * (b - 1) : ℕ) : ℝ) * trigMoment a (b - 2))) =
      ∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1),
        ((b + 1 : ℕ) : ℝ) * ((b + 2 : ℕ) : ℝ) *
          p.coeff (monom3 a (b + 2) k) * trigMoment a b := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hd2 : d + 1 = (d - 1) + 2 := by omega
    have hsplit_lhs :
        (∑ b ∈ Finset.range (d + 1),
          p.coeff (monom3 a b k) *
            (((b * (b - 1) : ℕ) : ℝ) * trigMoment a (b - 2))) =
        ∑ b ∈ Finset.range (d - 1),
          ((b + 1 : ℕ) : ℝ) * ((b + 2 : ℕ) : ℝ) *
            p.coeff (monom3 a (b + 2) k) * trigMoment a b := by
      rw [hd2, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.sub_self]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hsub2 : b + 1 + 1 - 2 = b := by omega
      have hsub1 : b + 1 + 1 - 1 = b + 1 := by omega
      rw [hsub2, hsub1, show b + 1 + 1 = b + 2 by omega, Nat.cast_mul]
      ring
    rw [hsplit_lhs, hd2, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [coeff_monom3_eq_zero_of_ne hhom (by omega), coeff_monom3_eq_zero_of_ne hhom (by omega)]
    ring
  rw [h1, hshiftA, hshiftB]
  dsimp only [harmSliceSum]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  have hzero : (MvPolynomial.laplacian p).coeff (monom3 a b k) = 0 := by
    simp [hlap]
  rw [coeff_laplacian_monom3] at hzero
  have : (((a + 1 : ℕ) : ℝ) * ((a + 2 : ℕ) : ℝ) * p.coeff (monom3 (a + 2) b k) *
        trigMoment a b +
      ((b + 1 : ℕ) : ℝ) * ((b + 2 : ℕ) : ℝ) * p.coeff (monom3 a (b + 2) k) *
        trigMoment a b) +
      ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) *
        (p.coeff (monom3 a b (k + 2)) * trigMoment a b) =
      (((a + 1 : ℕ) : ℝ) * ((a + 2 : ℕ) : ℝ) * p.coeff (monom3 (a + 2) b k) +
       ((b + 1 : ℕ) : ℝ) * ((b + 2 : ℕ) : ℝ) * p.coeff (monom3 a (b + 2) k) +
       ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * p.coeff (monom3 a b (k + 2))) *
        trigMoment a b := by ring
  rw [this, hzero, zero_mul]

private theorem equatorIntegral_harmonic_at_e2 {d : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ d) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        MvPolynomial.eval ![Real.cos θ, Real.sin θ, 0] p =
      equatorAverageEigenval d * MvPolynomial.eval ![0, 0, 1] p := by
  obtain ⟨hhom, _⟩ := MvPolynomial.mem_harmonicSubmodule_iff.mp hp
  rw [← harmSliceSum_zero hhom, ← harmSliceSum_top hhom]
  rw [equatorAverageEigenval_def]
  split_ifs with hodd
  · rw [zero_mul]
    set m := d / 2
    have hdm : d = 2 * m + 1 := by omega
    have hind : ∀ j : ℕ, j ≤ m → harmSliceSum p d (2 * (m - j)) = 0 := by
      intro j hj
      induction j with
      | zero =>
        have heq : 2 * (m - 0) = d - 1 := by omega
        rw [heq]
        exact harmSliceSum_pred hhom (by omega)
      | succ j ih =>
        have hk : 2 * (m - (j + 1)) + 2 ≤ d := by omega
        have hstep := harmSliceSum_step hp hk
        have hnext : 2 * (m - (j + 1)) + 2 = 2 * (m - j) := by omega
        rw [hnext, ih (by omega), mul_zero, add_zero] at hstep
        have hne : ((d - 2 * (m - (j + 1)) : ℕ) : ℝ) ^ 2 ≠ 0 := by
          have : 0 < d - 2 * (m - (j + 1)) := by omega
          positivity
        exact (mul_eq_zero.mp hstep).resolve_left hne
    simpa using hind m le_rfl
  · set m := d / 2
    have hdm : d = 2 * m := by omega
    let ratio : ℕ → ℝ := fun j ↦
      (-1 : ℝ) ^ j * ((2 * m).factorial : ℝ) /
        (((2 * (m - j)).factorial : ℝ) * (4 : ℝ) ^ j * ((j.factorial : ℝ) ^ 2))
    have hind : ∀ j : ℕ, j ≤ m →
        harmSliceSum p d (2 * (m - j)) = ratio j * harmSliceSum p d d := by
      intro j hj
      induction j with
      | zero =>
        simp only [ratio, Nat.sub_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one,
          one_pow, mul_one, hdm]
        rw [div_self (by positivity), one_mul]
      | succ j ih =>
        have hk : 2 * (m - (j + 1)) + 2 ≤ d := by omega
        have hstep := harmSliceSum_step hp hk
        have hnext : 2 * (m - (j + 1)) + 2 = 2 * (m - j) := by omega
        rw [hnext, ih (by omega)] at hstep
        set k := 2 * (m - (j + 1))
        have hdk : d - k = 2 * (j + 1) := by omega
        have hne : ((2 * (j + 1) : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
        rw [hdk] at hstep
        have hrel : ((2 * (j + 1) : ℕ) : ℝ) ^ 2 * ratio (j + 1) =
            -((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * ratio j := by
          dsimp only [ratio]
          have hfac_m : (2 * (m - j)).factorial =
              (k + 2) * (k + 1) * (2 * (m - (j + 1))).factorial := by
            have h1 : 2 * (m - j) = (k + 1) + 1 := by omega
            have h2 : k + 1 = (2 * (m - (j + 1))) + 1 := by omega
            rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
            ring
          have hfac_j : (j + 1).factorial = (j + 1) * j.factorial := Nat.factorial_succ j
          have hcast_m : ((2 * (m - j)).factorial : ℝ) =
              ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((2 * (m - (j + 1))).factorial : ℝ) := by
            exact_mod_cast hfac_m
          have hcast_j : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
            exact_mod_cast hfac_j
          rw [hcast_m, hcast_j, pow_succ (-1 : ℝ) j, pow_succ (4 : ℝ) j]
          have hf1 : ((2 * (m - (j + 1))).factorial : ℝ) ≠ 0 := by positivity
          have hf2 : (j.factorial : ℝ) ≠ 0 := by positivity
          have hf3 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hf4 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hf5 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          have hf6 : (4 : ℝ) ^ j ≠ 0 := by positivity
          push_cast
          field_simp
          ring
        apply mul_left_cancel₀ hne
        rw [← hnext] at hstep
        calc ((2 * (j + 1) : ℕ) : ℝ) ^ 2 * harmSliceSum p d k
            = -(((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * (ratio j * harmSliceSum p d d)) := by
                linarith
          _ = (-((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * ratio j) * harmSliceSum p d d := by ring
          _ = ((2 * (j + 1) : ℕ) : ℝ) ^ 2 * (ratio (j + 1) * harmSliceSum p d d) := by
                rw [← hrel]; ring
    have hm := hind m le_rfl
    simp only [Nat.sub_self, Nat.mul_zero] at hm
    rw [hm]
    congr 1
    dsimp only [ratio]
    have hch : (Nat.choose (2 * m) m : ℝ) * ((m.factorial : ℝ) ^ 2) = ((2 * m).factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
      rw [show 2 * m - m = m by omega] at h
      have hcast : (Nat.choose (2 * m) m : ℝ) * (m.factorial : ℝ) * (m.factorial : ℝ) =
          ((2 * m).factorial : ℝ) := by exact_mod_cast h
      linarith
    have hfm : (m.factorial : ℝ) ≠ 0 := by positivity
    have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
    simp only [Nat.sub_self, Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, one_mul, hdm]
    field_simp
    nlinarith [hch]

/-- Every degree-$d$ spherical harmonic $Y$ on $\mathbb{S}^2$ is an eigenfunction of
`equatorAverage` with eigenvalue `equatorAverageEigenval d`. -/
theorem equatorAverage_of_mem_sphericalHarmonicSubmodule {d : ℕ}
    {Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 3) d) :
    equatorAverage Y = equatorAverageEigenval d • Y := by
  obtain ⟨p, hp, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY
  ext u
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq O3 e2 u
  change equatorAverage (MvPolynomial.sphereEval p) (Matrix.OrthogonalGroup.actSphere g e2) =
    equatorAverageEigenval d * MvPolynomial.sphereEval p (Matrix.OrthogonalGroup.actSphere g e2)
  rw [equatorAverage_actSphere]
  let q : MvPolynomial.harmonicSubmodule (Fin 3) ℝ d :=
    MvPolynomial.harmonicRep (Fin 3) ℝ d g⁻¹ ⟨p, hp⟩
  have heval_act : ∀ η : S2,
      MvPolynomial.sphereEval p (Matrix.OrthogonalGroup.actSphere g η) =
        MvPolynomial.eval (η : E3).ofLp (q : MvPolynomial (Fin 3) ℝ) := fun η ↦ by
    rw [MvPolynomial.sphereEval_apply, MvPolynomial.eval_harmonicRep_apply, inv_inv]
    have harg : (Matrix.OrthogonalGroup.actSphere g η : E3).ofLp =
        (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (η : E3).ofLp := by
      ext i
      rw [Matrix.OrthogonalGroup.coe_actSphere,
        Matrix.OrthogonalGroup.toLinearIsometryEquiv_apply_ofLp]
      rfl
    rw [harg]
  have h1 : (fun θ ↦ MvPolynomial.sphereEval p (Matrix.OrthogonalGroup.actSphere g (equatorPt θ))) =
      fun θ ↦ MvPolynomial.eval ![Real.cos θ, Real.sin θ, 0] (q : MvPolynomial (Fin 3) ℝ) := by
    ext θ; exact heval_act (equatorPt θ)
  rw [h1, heval_act e2, e2_ofLp]
  exact equatorIntegral_harmonic_at_e2 q.2

/-! ### 4. Continuous Frame Functions on $\mathbb{S}^2$ Are Quadratic Forms -/

private theorem inner_e2_equatorPt (θ : ℝ) :
    ⟪(e2 : E3), (equatorPt θ : E3)⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, e2_ofLp, equatorPt_ofLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem inner_equatorPt_add_pi_div_two (θ : ℝ) :
    ⟪(equatorPt θ : E3), (equatorPt (θ + Real.pi / 2) : E3)⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, equatorPt_ofLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ring

private theorem equatorAverage_eq_neg_half_smul_of_frameFunction
    {f : C(S2, ℝ)} {W : ℝ}
    (hframe : ∀ u₁ u₂ u₃ : S2,
      ⟪(u₁ : E3), (u₂ : E3)⟫_ℝ = 0 →
      ⟪(u₁ : E3), (u₃ : E3)⟫_ℝ = 0 →
      ⟪(u₂ : E3), (u₃ : E3)⟫_ℝ = 0 →
      f u₁ + f u₂ + f u₃ = W) :
    let g : C(S2, ℝ) := f - ContinuousMap.const _ (W / 3)
    equatorAverage g = -(1 / 2 : ℝ) • g := by
  intro g
  ext u
  obtain ⟨Q, rfl⟩ := MulAction.exists_smul_eq O3 e2 u
  change equatorAverage g (Matrix.OrthogonalGroup.actSphere Q e2) =
    -(1 / 2 : ℝ) * g (Matrix.OrthogonalGroup.actSphere Q e2)
  have hsum : ∀ θ : ℝ,
      g (Matrix.OrthogonalGroup.actSphere Q e2) +
        g (Matrix.OrthogonalGroup.actSphere Q (equatorPt θ)) +
        g (Matrix.OrthogonalGroup.actSphere Q (equatorPt (θ + Real.pi / 2))) = 0 := fun θ ↦ by
    have hf := hframe
      (Matrix.OrthogonalGroup.actSphere Q e2)
      (Matrix.OrthogonalGroup.actSphere Q (equatorPt θ))
      (Matrix.OrthogonalGroup.actSphere Q (equatorPt (θ + Real.pi / 2)))
      (by rw [Matrix.OrthogonalGroup.inner_actSphere, inner_e2_equatorPt])
      (by rw [Matrix.OrthogonalGroup.inner_actSphere, inner_e2_equatorPt])
      (by rw [Matrix.OrthogonalGroup.inner_actSphere, inner_equatorPt_add_pi_div_two])
    simp only [g, ContinuousMap.sub_apply, ContinuousMap.const_apply]
    linarith
  let φ : ℝ → ℝ := fun θ ↦ g (Matrix.OrthogonalGroup.actSphere Q (equatorPt θ))
  have hφ_cont : Continuous φ :=
    g.continuous.comp
      ((Matrix.OrthogonalGroup.continuous_actSphere_right Q).comp continuous_equatorPt)
  have hφ_per : Function.Periodic φ (2 * Real.pi) := fun θ ↦ by
    dsimp only [φ]; rw [equatorPt_periodic θ]
  have hint_shift :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), φ (θ + Real.pi / 2) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ := by
    have h := periodic_intervalIntegral_add_left hφ_per (Real.pi / 2)
    simpa [add_comm] using h
  have hint_zero :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (g (Matrix.OrthogonalGroup.actSphere Q e2) + φ θ + φ (θ + Real.pi / 2)) = 0 := by
    simp_rw [show ∀ θ, g (Matrix.OrthogonalGroup.actSphere Q e2) + φ θ + φ (θ + Real.pi / 2) = 0
      from hsum]
    simp
  have hint_add :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (g (Matrix.OrthogonalGroup.actSphere Q e2) + φ θ + φ (θ + Real.pi / 2)) =
      (2 * Real.pi) * g (Matrix.OrthogonalGroup.actSphere Q e2) +
        2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ := by
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ g (Matrix.OrthogonalGroup.actSphere Q e2))
        volume 0 (2 * Real.pi) := intervalIntegrable_const
    have hi2 : IntervalIntegrable φ volume 0 (2 * Real.pi) := hφ_cont.intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun θ ↦ φ (θ + Real.pi / 2)) volume 0 (2 * Real.pi) :=
      (hφ_cont.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, hint_shift]
    ring
  rw [hint_add] at hint_zero
  rw [equatorAverage_actSphere]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have : ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ =
      -(Real.pi * g (Matrix.OrthogonalGroup.actSphere Q e2)) := by linarith
  change (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ = _
  rw [this]
  field_simp

private theorem inner_toLp_eq_integral (f₁ f₂ : C(S2, ℝ)) :
    ⟪ContinuousMap.toLp 2 (TauCeti.Probability.uniformSphereMeasure E3) ℝ f₁,
      ContinuousMap.toLp 2 (TauCeti.Probability.uniformSphereMeasure E3) ℝ f₂⟫_ℝ =
    ∫ u, f₁ u * f₂ u ∂TauCeti.Probability.uniformSphereMeasure E3 := by
  rw [MeasureTheory.L2.inner_def]
  have h1 := ContinuousMap.coeFn_toLp (μ := TauCeti.Probability.uniformSphereMeasure E3)
    (p := 2) (𝕜 := ℝ) f₁
  have h2 := ContinuousMap.coeFn_toLp (μ := TauCeti.Probability.uniformSphereMeasure E3)
    (p := 2) (𝕜 := ℝ) f₂
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [h1, h2] with u hu1 hu2
  rw [hu1, hu2, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem mem_sphericalHarmonicSubmodule_two_of_equatorAverage_eq
    {g : C(S2, ℝ)} (hg : equatorAverage g = -(1 / 2 : ℝ) • g) :
    g ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 3) 2 := by
  let σ := TauCeti.Probability.uniformSphereMeasure E3
  have horth_ne : ∀ d : ℕ, d ≠ 2 →
      ∀ Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 3) d,
        ∫ u, g u * Y u ∂σ = 0 := by
    intro d hd Y hY
    have h1 : ∫ u, equatorAverage g u * Y u ∂σ = -(1 / 2 : ℝ) * ∫ u, g u * Y u ∂σ := by
      rw [hg, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      simp [mul_assoc]
    have h2 : ∫ u, g u * equatorAverage Y u ∂σ =
        equatorAverageEigenval d * ∫ u, g u * Y u ∂σ := by
      rw [equatorAverage_of_mem_sphericalHarmonicSubmodule hY, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      simp; ring
    have heq : -(1 / 2 : ℝ) * ∫ u, g u * Y u ∂σ =
        equatorAverageEigenval d * ∫ u, g u * Y u ∂σ := by
      rw [← h1, integral_equatorAverage_mul g Y, h2]
    have hne : equatorAverageEigenval d - -(1 / 2 : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (equatorAverageEigenval_ne_neg_half hd)
    have hmul : (equatorAverageEigenval d - -(1 / 2 : ℝ)) * ∫ u, g u * Y u ∂σ = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hne
  let gLp : Lp ℝ 2 σ := ContinuousMap.toLp 2 σ ℝ g
  let K2 := MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) 2
  let g2Lp : Lp ℝ 2 σ := K2.starProjection gLp
  have hg2Lp_mem : g2Lp ∈ K2 := K2.starProjection_apply_mem gLp
  obtain ⟨g2, hg2_mem, hg2_eq⟩ :=
    (MvPolynomial.mem_sphericalHarmonicLpSubmodule_iff (σ := Fin 3) (d := 2)).mp hg2Lp_mem
  have horth_all : gLp - g2Lp ∈
      (⨆ d : ℕ, MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) d)ᗮ := by
    have hmem_d : ∀ d : ℕ, ∀ y ∈ MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) d,
        ⟪y, gLp - g2Lp⟫_ℝ = 0 := by
      intro d y hy
      by_cases hd : d = 2
      · subst hd
        exact Submodule.inner_right_of_mem_orthogonal hy
          (K2.sub_starProjection_mem_orthogonal gLp)
      · obtain ⟨Y, hY_mem, rfl⟩ :=
          (MvPolynomial.mem_sphericalHarmonicLpSubmodule_iff (σ := Fin 3) (d := d)).mp hy
        rw [inner_sub_right]
        have h_g : ⟪ContinuousMap.toLp 2 σ ℝ Y, gLp⟫_ℝ = 0 := by
          rw [inner_toLp_eq_integral]
          simpa [mul_comm] using horth_ne d hd Y hY_mem
        have h_g2 : ⟪ContinuousMap.toLp 2 σ ℝ Y, g2Lp⟫_ℝ = 0 := by
          have hfam := MvPolynomial.orthogonalFamily_sphericalHarmonicLpSubmodule (σ := Fin 3)
          exact hfam hd ⟨ContinuousMap.toLp 2 σ ℝ Y, hy⟩ ⟨g2Lp, hg2Lp_mem⟩
        rw [h_g, h_g2, sub_self]
    have hle : (⨆ d : ℕ, MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) d) ≤
        (Submodule.span ℝ {gLp - g2Lp})ᗮ :=
      iSup_le fun d y hy ↦ (Submodule.mem_orthogonal _ _).mpr fun z hz ↦ by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
        rw [inner_smul_left, real_inner_comm, hmem_d d y hy, mul_zero]
    exact (Submodule.mem_orthogonal _ _).mpr fun y hy ↦ by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp (hle hy) _ (Submodule.subset_span rfl)
  rw [MvPolynomial.orthogonal_iSup_sphericalHarmonicLpSubmodule_eq_bot, Submodule.mem_bot,
    sub_eq_zero] at horth_all
  have htoLp_eq : ContinuousMap.toLp 2 σ ℝ g = ContinuousMap.toLp 2 σ ℝ g2 := by
    rw [hg2_eq]; exact horth_all
  have hae : (g : S2 → ℝ) =ᵐ[σ] (g2 : S2 → ℝ) := by
    have h1 := ContinuousMap.coeFn_toLp (μ := σ) (p := 2) (𝕜 := ℝ) g
    have h2 := ContinuousMap.coeFn_toLp (μ := σ) (p := 2) (𝕜 := ℝ) g2
    rw [htoLp_eq] at h1
    exact h1.symm.trans h2
  have : σ.IsOpenPosMeasure := ⟨fun U hU ⟨x, hx⟩ h0 ↦ by
    have hmem : x ∈ σ.support := by
      rw [TauCeti.Probability.support_uniformSphereMeasure]; exact Set.mem_univ x
    have hfreq := MeasureTheory.Measure.mem_support_iff.mp hmem
    have hev : ∀ᶠ u in (nhds x).smallSets, ¬ (0 < σ u) :=
      Filter.eventually_smallSets.mpr ⟨U, hU.mem_nhds hx, fun u hu hpos ↦
        (ne_of_gt (lt_of_lt_of_le hpos (MeasureTheory.measure_mono hu))) h0⟩
    exact hfreq hev⟩
  have hge : g = g2 := by
    ext u
    exact congrFun ((Continuous.ae_eq_iff_eq (μ := σ) g.continuous g2.continuous).mp hae) u
  rwa [hge]

private theorem eval_homogeneous_two_eq_quadratic {p : MvPolynomial (Fin 3) ℝ}
    (hp : p.IsHomogeneous 2) (x : Fin 3 → ℝ) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j ↦
      if i = j then p.coeff (Finsupp.single i 2)
      else (1 / 2 : ℝ) * p.coeff (Finsupp.single i 1 + Finsupp.single j 1)
    MvPolynomial.eval x p = ∑ i : Fin 3, ∑ j : Fin 3, x i * A i j * x j := by
  intro A
  let S6 : Finset (Fin 3 →₀ ℕ) :=
    {monom3 2 0 0, monom3 0 2 0, monom3 0 0 2, monom3 1 1 0, monom3 1 0 1, monom3 0 1 1}
  have hsub : p.support ⊆ S6 := by
    intro m hm
    have hsum : m 0 + m 1 + m 2 = 2 := by
      have := hp (MvPolynomial.mem_support_iff.mp hm)
      simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at this
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at this
      exact this
    have hcases : (m 0 = 2 ∧ m 1 = 0 ∧ m 2 = 0) ∨ (m 0 = 0 ∧ m 1 = 2 ∧ m 2 = 0) ∨
        (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 2) ∨ (m 0 = 1 ∧ m 1 = 1 ∧ m 2 = 0) ∨
        (m 0 = 1 ∧ m 1 = 0 ∧ m 2 = 1) ∨ (m 0 = 0 ∧ m 1 = 1 ∧ m 2 = 1) := by omega
    rw [eq_monom3 m]
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
      simp [S6, h0, h1, h2]
  rw [MvPolynomial.eval_eq', Finset.sum_subset hsub]
  · have hnodup :
        monom3 2 0 0 ≠ monom3 0 2 0 ∧ monom3 2 0 0 ≠ monom3 0 0 2 ∧
        monom3 2 0 0 ≠ monom3 1 1 0 ∧ monom3 2 0 0 ≠ monom3 1 0 1 ∧
        monom3 2 0 0 ≠ monom3 0 1 1 ∧ monom3 0 2 0 ≠ monom3 0 0 2 ∧
        monom3 0 2 0 ≠ monom3 1 1 0 ∧ monom3 0 2 0 ≠ monom3 1 0 1 ∧
        monom3 0 2 0 ≠ monom3 0 1 1 ∧ monom3 0 0 2 ≠ monom3 1 1 0 ∧
        monom3 0 0 2 ≠ monom3 1 0 1 ∧ monom3 0 0 2 ≠ monom3 0 1 1 ∧
        monom3 1 1 0 ≠ monom3 1 0 1 ∧ monom3 1 1 0 ≠ monom3 0 1 1 ∧
        monom3 1 0 1 ≠ monom3 0 1 1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        intro h <;>
        have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h <;>
        have h1 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h <;>
        have h2 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h <;>
        simp [monom3_apply_zero, monom3_apply_one] at h0 h1 h2
    simp only [S6, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      hnodup, or_self, not_false_eq_true, Finset.sum_singleton, Fin.prod_univ_three,
      monom3_apply_zero, monom3_apply_one, monom3_apply_two]
    simp only [Fin.sum_univ_three, A, ↓reduceIte,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    have hm200 : monom3 2 0 0 = Finsupp.single 0 2 := by
      ext i; fin_cases i <;> simp [monom3]
    have hm020 : monom3 0 2 0 = Finsupp.single 1 2 := by
      ext i; fin_cases i <;> simp [monom3]
    have hm002 : monom3 0 0 2 = Finsupp.single 2 2 := by
      ext i; fin_cases i <;> simp [monom3]
    have hm110 : monom3 1 1 0 = Finsupp.single 0 1 + Finsupp.single 1 1 := by
      ext i; fin_cases i <;> simp [monom3]
    have hm101 : monom3 1 0 1 = Finsupp.single 0 1 + Finsupp.single 2 1 := by
      ext i; fin_cases i <;> simp [monom3]
    have hm011 : monom3 0 1 1 = Finsupp.single 1 1 + Finsupp.single 2 1 := by
      ext i; fin_cases i <;> simp [monom3]
    rw [hm200, hm020, hm002, hm110, hm101, hm011,
      add_comm (Finsupp.single (1 : Fin 3) 1) (Finsupp.single (0 : Fin 3) 1),
      add_comm (Finsupp.single (2 : Fin 3) 1) (Finsupp.single (0 : Fin 3) 1),
      add_comm (Finsupp.single (2 : Fin 3) 1) (Finsupp.single (1 : Fin 3) 1)]
    ring
  · intro m _ hm
    rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]

/-- **Quadratic regularity of continuous frame functions on $\mathbb{S}^2$**: every continuous
real-valued frame function $f$ on $\mathbb{S}^2$ of weight $W$ is given by
$f(u) = \langle u, T u \rangle$ for a symmetric continuous linear operator $T$ on $\mathbb{R}^3$. -/
theorem exists_symmCLM_of_continuous_frameFunction
    {f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)} {W : ℝ}
    (hframe : ∀ u₁ u₂ u₃ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ⟪(u₁ : EuclideanSpace ℝ (Fin 3)), (u₂ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 →
      ⟪(u₁ : EuclideanSpace ℝ (Fin 3)), (u₃ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 →
      ⟪(u₂ : EuclideanSpace ℝ (Fin 3)), (u₃ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 →
      f u₁ + f u₂ + f u₃ = W) :
    ∃ T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      (T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).IsSymmetric ∧
      ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        f u = ⟪(u : EuclideanSpace ℝ (Fin 3)), T (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
  let g : C(S2, ℝ) := f - ContinuousMap.const _ (W / 3)
  have hg_eig : equatorAverage g = -(1 / 2 : ℝ) • g :=
    equatorAverage_eq_neg_half_smul_of_frameFunction hframe
  have hg_harm : g ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 3) 2 :=
    mem_sphericalHarmonicSubmodule_two_of_equatorAverage_eq hg_eig
  obtain ⟨p, hp, hpeq⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hg_harm
  obtain ⟨hhom, _⟩ := MvPolynomial.mem_harmonicSubmodule_iff.mp hp
  let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j ↦
    if i = j then p.coeff (Finsupp.single i 2)
    else (1 / 2 : ℝ) * p.coeff (Finsupp.single i 1 + Finsupp.single j 1)
  let B : Matrix (Fin 3) (Fin 3) ℝ := A + (W / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hB_apply : ∀ i j : Fin 3, B i j = A i j + (if i = j then W / 3 else 0) := fun i j ↦ by
    change (A + (W / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j = _
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
  have hB_symm : ∀ i j : Fin 3, B i j = B j i := by
    intro i j
    rw [hB_apply, hB_apply]
    dsimp only [A]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte, add_comm]
  let Tlin : E3 →ₗ[ℝ] E3 :=
    { toFun := fun x ↦ WithLp.toLp 2 (B *ᵥ x.ofLp)
      map_add' := fun x y ↦ by apply PiLp.ext; intro i; simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by apply PiLp.ext; intro i; simp [Matrix.mulVec_smul] }
  let T : E3 →L[ℝ] E3 := Tlin.toContinuousLinearMap
  refine ⟨T, ?_, ?_⟩
  · intro x y
    change ⟪Tlin x, y⟫_ℝ = ⟪x, Tlin y⟫_ℝ
    simp only [PiLp.inner_apply, Tlin, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hB_symm i j]; ring
  · intro u
    have hgu : g u = MvPolynomial.eval (u : E3).ofLp p := by
      rw [← hpeq, MvPolynomial.sphereEval_apply]
    have hquad := eval_homogeneous_two_eq_quadratic hhom (u : E3).ofLp
    have hnorm_sq : ∑ i : Fin 3, (u : E3).ofLp i ^ 2 = 1 := by
      have hu : ‖(u : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have hsq : ‖(u : E3)‖ ^ 2 = 1 := by rw [hu, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have hinner : ⟪(u : E3), T (u : E3)⟫_ℝ =
        (∑ i : Fin 3, ∑ j : Fin 3, (u : E3).ofLp i * A i j * (u : E3).ofLp j) +
          (W / 3) * (∑ i : Fin 3, (u : E3).ofLp i ^ 2) := by
      change ⟪(u : E3), Tlin (u : E3)⟫_ℝ = _
      simp only [PiLp.inner_apply, Tlin, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial, hB_apply]
      have hterm : ∀ i : Fin 3,
          (∑ j : Fin 3, (A i j + if i = j then W / 3 else 0) * (u : E3).ofLp j) *
            (u : E3).ofLp i =
            (∑ j : Fin 3, (u : E3).ofLp i * A i j * (u : E3).ofLp j) +
              (W / 3) * (u : E3).ofLp i ^ 2 := by
        intro i
        rw [Finset.sum_mul]
        have hsplit : ∀ j : Fin 3,
            (A i j + if i = j then W / 3 else 0) * (u : E3).ofLp j * (u : E3).ofLp i =
              (u : E3).ofLp i * A i j * (u : E3).ofLp j +
                if i = j then (W / 3) * (u : E3).ofLp i ^ 2 else 0 := by
          intro j; split_ifs with hij
          · subst hij; ring
          · ring
        simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hinner, hnorm_sq, mul_one, ← hquad, ← hgu]
    simp [g]

end PaperLib.VonNeumannAlgebra
