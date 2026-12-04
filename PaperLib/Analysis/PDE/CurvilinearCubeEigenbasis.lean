module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import PaperLib.Analysis.PDE.CurvilinearCubeApprox
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Dirichlet Laplacian Eigenbasis on Curvilinear Cubes

This module defines the open curvilinear cube `EllipticPDE.curvilinearCube` obtained as the image
of the open unit cube `(0, 1)^d` under an equivalence `F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d)`,
establishes its basic topological properties (openness, boundedness, nonemptiness), and proves the
classical spectral theorem for the Dirichlet Laplacian on smooth curvilinear cubes
(`EllipticPDE.exists_dirichletLaplacian_eigenbasis_curvilinearCube`) unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with:

1. The one-dimensional base case `d = 1` on `(0, 1)`
   (`EllipticPDE.exists_dirichletLaplacian_eigenbasis_unitInterval`), obtained from the rescaled
   sine orthonormal basis and smooth compactly supported cutoffs;
2. Dimensional sharpness at `d = 0`
   (`EllipticPDE.not_exists_dirichletLaplacian_eigenbasis_zero_dim`);
3. A concrete nonlinear two-dimensional diffeomorphism witness
   (`EllipticPDE.exists_curvilinearCube_nonlinear_diffeo_witness`).

## Main definitions

* `EllipticPDE.curvilinearCube`: open curvilinear cube `F '' (0, 1)^d ⊆ EuclideanSpace ℝ (Fin d)`
  associated with an equivalence `F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d)`.

## Main results

* `EllipticPDE.curvilinearCube_def`, `EllipticPDE.mem_curvilinearCube_iff`,
  `EllipticPDE.isOpen_curvilinearCube`, `EllipticPDE.isBounded_curvilinearCube`,
  `EllipticPDE.nonempty_curvilinearCube`: defining characterization and basic topological
  properties of curvilinear cubes.
* `EllipticPDE.exists_dirichletLaplacian_eigenbasis_curvilinearCube`: spectral resolution of the
  Dirichlet Laplacian `-Δ` on `L^2(curvilinearCube F, ℂ)` with smooth compactly supported
  boundary-vanishing graph-norm approximants for all `d ≥ 1`.
* `EllipticPDE.not_exists_dirichletLaplacian_eigenbasis_zero_dim`: dimensional sharpness at
  `d = 0`.
* `EllipticPDE.exists_dirichletLaplacian_eigenbasis_unitInterval`: one-dimensional Dirichlet sine
  eigenbasis on `(0, 1)`.
* `EllipticPDE.exists_curvilinearCube_nonlinear_diffeo_witness`: concrete nonlinear two-dimensional
  `C^∞` diffeomorphism witness.

## References

* L. C. Evans (2010), *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics
  **19**, American Mathematical Society, §6.5.1, Theorem 1 (DOI: `10.1090/gsm/019`,
  ISBN `978-0-8218-4974-3`).
* J. Kadlec (1964), "On the regularity of the solution of the Poisson problem in a domain whose
  boundary is similar to that of a convex domain" (Russian, English summary), *Czechoslovak Math.
  J.* **14**(89), no. 3, 386–393.
* P. Grisvard (2011), *Elliptic Problems in Nonsmooth Domains*, Classics in Applied Mathematics
  **69**, SIAM (reprint of Pitman, Monographs and Studies in Mathematics **24**, 1985), Ch. 3
  (§3.2), Theorem 3.2.1.2 (DOI: `10.1137/1.9781611972030`, ISBN `978-1-61197-202-3`).
* M. Dauge (1988), *Elliptic Boundary Value Problems on Corner Domains: Smoothness and Asymptotics
  of Solutions*, Lecture Notes in Mathematics **1341**, Springer (DOI: `10.1007/BFb0086682`).
-/

public section

namespace EllipticPDE

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

/-- The open curvilinear cube in `EuclideanSpace ℝ (Fin d)` obtained as the image of `(0, 1)^d`
under an equivalence `F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def curvilinearCube {d : ℕ} (F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  F '' {η : Fin d → ℝ | ∀ j : Fin d, η j ∈ Set.Ioo (0 : ℝ) 1}

/-- Unfolding lemma for `curvilinearCube`. -/
theorem curvilinearCube_def {d : ℕ} (F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d)) :
    curvilinearCube F = F '' {η : Fin d → ℝ | ∀ j : Fin d, η j ∈ Set.Ioo (0 : ℝ) 1} :=
  rfl

/-- Membership characterization for `curvilinearCube F`. -/
theorem mem_curvilinearCube_iff {d : ℕ} (F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ curvilinearCube F ↔ ∀ j : Fin d, F.symm x j ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · rintro ⟨η, hη, rfl⟩
    simpa using hη
  · intro hx
    exact ⟨F.symm x, hx, F.apply_symm_apply x⟩

/-- A curvilinear cube defined by an equivalence with continuous inverse is open. -/
theorem isOpen_curvilinearCube {d : ℕ} (F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d))
    (hFinv : Continuous F.symm) : IsOpen (curvilinearCube F) := by
  have hEq : curvilinearCube F =
      F.symm ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1) := by
    ext x
    simp [mem_curvilinearCube_iff]
  rw [hEq]
  exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage hFinv

/-- A curvilinear cube defined by a continuous equivalence is bounded. -/
theorem isBounded_curvilinearCube {d : ℕ} (F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d))
    (hF : Continuous F) : Bornology.IsBounded (curvilinearCube F) := by
  have hSub : curvilinearCube F ⊆
      F '' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    rintro x ⟨η, hη, rfl⟩
    exact ⟨η, fun j _ ↦ Set.Ioo_subset_Icc_self (hη j), rfl⟩
  exact ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image hF).isBounded.subset hSub

/-- Every curvilinear cube is nonempty, containing the image of `(1 / 2, ..., 1 / 2)`. -/
theorem nonempty_curvilinearCube {d : ℕ} (F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d)) :
    (curvilinearCube F).Nonempty :=
  ⟨F (fun _ ↦ (1 / 2 : ℝ)), fun _ ↦ (1 / 2 : ℝ), fun _ ↦ by constructor <;> norm_num, rfl⟩

/-- The Euclidean line `EuclideanSpace ℝ (Fin 1)` identified isometrically with `ℝ` via `x ↦ x 0`.
-/
private noncomputable def lineEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

private theorem lineEquiv_symm_apply (x : EuclideanSpace ℝ (Fin 1)) :
    lineEquiv.symm x = x 0 := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext i
  fin_cases i
  exact (OrthonormalBasis.singleton_repr (ι := Fin 1) (𝕜 := ℝ) (x 0) 0).symm

private theorem lineEquiv_apply_zero (t : ℝ) : lineEquiv t 0 = t := by
  rw [← lineEquiv_symm_apply, LinearIsometryEquiv.symm_apply_apply]

private theorem lineEquiv_preimage_interval (a b : ℝ) :
    lineEquiv ⁻¹' (lineEquiv.symm ⁻¹' Set.Ioo a b) = Set.Ioo a b := by
  ext t
  simp only [Set.mem_preimage, LinearIsometryEquiv.symm_apply_apply]

private theorem measurePreserving_lineEquiv_interval (a b : ℝ) :
    MeasurePreserving lineEquiv (volume.restrict (Set.Ioo a b))
      (volume.restrict (lineEquiv.symm ⁻¹' Set.Ioo a b)) := by
  have hmp : MeasurePreserving lineEquiv volume volume :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr
  have hres := hmp.restrict_preimage
    ((isOpen_Ioo (a := a) (b := b)).preimage lineEquiv.symm.continuous).measurableSet
  rwa [lineEquiv_preimage_interval] at hres

private theorem measurePreserving_lineEquiv_symm_interval (a b : ℝ) :
    MeasurePreserving lineEquiv.symm (volume.restrict (lineEquiv.symm ⁻¹' Set.Ioo a b))
      (volume.restrict (Set.Ioo a b)) := by
  have hmp : MeasurePreserving lineEquiv.symm volume volume :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr_symm
  exact hmp.restrict_preimage (measurableSet_Ioo (a := a) (b := b))

/-- Real-valued orthonormal sine mode on `(a, b) ⊂ ℝ^1`. -/
private noncomputable def intervalSineModeReal (a b : ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.sqrt (2 / (b - a)) * Real.sin (((k : ℝ) + 1) * Real.pi * (x 0 - a) / (b - a))

/-- Complex-valued orthonormal sine mode on `(a, b) ⊂ ℝ^1`. -/
private noncomputable def intervalSineMode (a b : ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 1)) : ℂ :=
  (intervalSineModeReal a b k x : ℂ)

private theorem contDiff_intervalSineModeReal (a b : ℝ) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (intervalSineModeReal a b k) := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  unfold intervalSineModeReal
  fun_prop

private theorem contDiff_intervalSineMode (a b : ℝ) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (intervalSineMode a b k) := by
  change ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ intervalSineModeReal a b k)
  exact Complex.ofRealCLM.contDiff.comp (contDiff_intervalSineModeReal a b k)

private theorem isBounded_intervalSet (a b : ℝ) :
    Bornology.IsBounded (lineEquiv.symm ⁻¹' Set.Ioo a b) := by
  have heq : lineEquiv.symm ⁻¹' Set.Ioo a b = lineEquiv '' Set.Ioo a b := by
    ext x
    constructor
    · intro hx; exact ⟨lineEquiv.symm x, hx, lineEquiv.apply_symm_apply x⟩
    · rintro ⟨t, ht, rfl⟩; simpa using ht
  rw [heq]
  exact lineEquiv.isometry.lipschitzWith.isBounded_image (Metric.isBounded_Ioo a b)

private theorem memLp_intervalSineMode {a b : ℝ} (hab : a < b) (k : ℕ) :
    MemLp (intervalSineMode a b k) 2 (volume.restrict (lineEquiv.symm ⁻¹' Set.Ioo a b)) := by
  have hmeas : (volume.restrict (lineEquiv.symm ⁻¹' Set.Ioo a b)) Set.univ < ∞ := by
    rw [Measure.restrict_apply_univ]
    exact (isBounded_intervalSet a b).measure_lt_top
  have : IsFiniteMeasure (volume.restrict (lineEquiv.symm ⁻¹' Set.Ioo a b)) := ⟨hmeas⟩
  have hL : 0 < b - a := sub_pos.2 hab
  have hbd_val : ∀ x, ‖intervalSineMode a b k x‖ ≤ Real.sqrt (2 / (b - a)) := fun x ↦ by
    rw [intervalSineMode, Complex.norm_real, intervalSineModeReal, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
  exact MemLp.of_bound (contDiff_intervalSineMode a b k).continuous.aestronglyMeasurable
    (Real.sqrt (2 / (b - a))) (ae_of_all _ hbd_val)

private theorem setIntegral_intervalSineModeReal_mul {a b : ℝ} (hab : a < b) (j k : ℕ) :
    ∫ x in lineEquiv.symm ⁻¹' Set.Ioo a b,
      intervalSineModeReal a b j x * intervalSineModeReal a b k x =
      if j = k then 1 else 0 := by
  have hL : 0 < b - a := sub_pos.2 hab
  have hmp : MeasurePreserving lineEquiv volume volume :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr
  have hchg := hmp.setIntegral_preimage_emb lineEquiv.toHomeomorph.measurableEmbedding
    (fun x ↦ intervalSineModeReal a b j x * intervalSineModeReal a b k x)
    (lineEquiv.symm ⁻¹' Set.Ioo a b)
  rw [lineEquiv_preimage_interval] at hchg
  rw [← hchg]
  set c : ℝ := Real.pi / (b - a)
  have hc_ne : c ≠ 0 := div_ne_zero Real.pi_ne_zero hL.ne'
  have hfun : (fun t : ℝ ↦
        intervalSineModeReal a b j (lineEquiv t) * intervalSineModeReal a b k (lineEquiv t)) =
      fun t : ℝ ↦ (2 / (b - a)) *
        (Real.sin (((j : ℝ) + 1) * (c * t - c * a)) *
          Real.sin (((k : ℝ) + 1) * (c * t - c * a))) := by
    ext t
    simp only [intervalSineModeReal, lineEquiv_apply_zero]
    have hsq : Real.sqrt (2 / (b - a)) * Real.sqrt (2 / (b - a)) = 2 / (b - a) :=
      Real.mul_self_sqrt (by positivity)
    have harg : ∀ n : ℕ, ((n : ℝ) + 1) * Real.pi * (t - a) / (b - a) =
        ((n : ℝ) + 1) * (c * t - c * a) := fun n ↦ by
      dsimp only [c]; field_simp
    rw [harg j, harg k]
    calc Real.sqrt (2 / (b - a)) * Real.sin (((j : ℝ) + 1) * (c * t - c * a)) *
            (Real.sqrt (2 / (b - a)) * Real.sin (((k : ℝ) + 1) * (c * t - c * a)))
        = (Real.sqrt (2 / (b - a)) * Real.sqrt (2 / (b - a))) *
            (Real.sin (((j : ℝ) + 1) * (c * t - c * a)) *
              Real.sin (((k : ℝ) + 1) * (c * t - c * a))) := by ring
      _ = _ := by rw [hsq]
  rw [hfun, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_sub
      (fun θ ↦ Real.sin (((j : ℝ) + 1) * θ) * Real.sin (((k : ℝ) + 1) * θ)) hc_ne (c * a)]
  have hca : c * a - c * a = 0 := sub_self _
  have hcb : c * b - c * a = Real.pi := by dsimp only [c]; field_simp
  rw [hca, hcb, smul_eq_mul, ← mul_assoc]
  have hcoeff : (2 / (b - a)) * c⁻¹ = 2 / Real.pi := by dsimp only [c]; field_simp
  rw [hcoeff, TauCeti.two_div_pi_mul_integral_sin_succ_mul_sin_succ j k]

private theorem laplacian_intervalSineMode {a b : ℝ} (hab : a < b) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    Laplacian.laplacian (intervalSineMode a b k) x =
      -((((k : ℝ) + 1) * Real.pi / (b - a)) ^ 2 : ℂ) * intervalSineMode a b k x := by
  have hL : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hc : ContDiffAt ℝ 2 (intervalSineModeReal a b k) x :=
    ((contDiff_intervalSineModeReal a b k).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have hclm : Laplacian.laplacian (intervalSineMode a b k) x =
      (Complex.ofRealCLM ∘ Laplacian.laplacian (intervalSineModeReal a b k)) x :=
    hc.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
  rw [hclm, Function.comp_apply]
  set c : ℝ := ((k : ℝ) + 1) * Real.pi / (b - a)
  set A : ℝ := Real.sqrt (2 / (b - a))
  let g : ℝ → ℝ := fun t ↦ A * Real.sin (c * (t - a))
  have hcomp : intervalSineModeReal a b k = g ∘ lineEquiv.symm := by
    ext y
    simp only [Function.comp_apply, intervalSineModeReal, g, lineEquiv_symm_apply, A, c]
    congr 2; ring
  rw [hcomp, TauCeti.laplacian_comp_linearIsometryEquiv_right lineEquiv.symm, Function.comp_apply,
    InnerProductSpace.laplacian_eq_iteratedDeriv_real]
  have hd1 : ∀ t, HasDerivAt g (A * (Real.cos (c * (t - a)) * c)) t := fun t ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - a) 1 t := (hasDerivAt_id' t).sub_const a
    have hmul : HasDerivAt (fun s : ℝ ↦ c * (s - a)) c t := by
      simpa [mul_one] using hsub.const_mul c
    simpa [g] using (hmul.sin).const_mul A
  have hd2 : HasDerivAt (fun t ↦ A * (Real.cos (c * (t - a)) * c))
      (-c ^ 2 * g (lineEquiv.symm x)) (lineEquiv.symm x) := by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - a) 1 (lineEquiv.symm x) :=
      (hasDerivAt_id' (lineEquiv.symm x)).sub_const a
    have hmul : HasDerivAt (fun s : ℝ ↦ c * (s - a)) c (lineEquiv.symm x) := by
      simpa [mul_one] using hsub.const_mul c
    have hcos := ((hmul.cos).mul_const c).const_mul A
    convert hcos using 1
    simp only [g]
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun t ↦ (hd1 t).deriv, hd2.deriv,
    lineEquiv_symm_apply]
  have hgx : g (x 0) = intervalSineModeReal a b k x := by
    simp only [g, intervalSineModeReal, A, c]
    congr 2; ring
  rw [hgx]
  simp only [c, Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_sub, intervalSineMode]

/-- Dirichlet Laplacian eigenbasis with smooth compactly supported boundary-vanishing graph-norm
approximants on any open interval `lineEquiv.symm ⁻¹' Set.Ioo a b` (`a < b`) in `ℝ^1`. -/
private theorem exists_dirichletLaplacian_eigenbasis_interval {a b : ℝ} (hab : a < b) :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := lineEquiv.symm ⁻¹' Set.Ioo a b
    ∃ (e : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict Ω))) (lam : ℕ → ℝ),
      (∀ k : ℕ, 0 < lam k) ∧
      (∀ (k : ℕ) (ε : ℝ), 0 < ε →
        ∃ φ : EuclideanSpace ℝ (Fin 1) → ℂ,
          ContDiff ℝ (⊤ : ℕ∞) φ ∧
          HasCompactSupport φ ∧
          (∀ x ∈ frontier Ω, φ x = 0) ∧
          ∃ (hφ : MemLp φ 2 (volume.restrict Ω))
            (hΔφ : MemLp (fun x ↦ -Laplacian.laplacian φ x) 2 (volume.restrict Ω)),
            ‖hφ.toLp φ - e k‖ < ε ∧
            ‖hΔφ.toLp (fun x ↦ -Laplacian.laplacian φ x) - (lam k : ℂ) • e k‖ < ε) := by
  intro Ω
  have hL : 0 < b - a := sub_pos.2 hab
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict Ω
  let sineLp : ℕ → Lp ℂ 2 μ := fun k ↦ (memLp_intervalSineMode hab k).toLp (intervalSineMode a b k)
  have hopenΩ : IsOpen Ω := isOpen_Ioo.preimage lineEquiv.symm.continuous
  have hortho : Orthonormal ℂ sineLp := by
    rw [orthonormal_iff_ite]
    intro j k
    rw [L2.inner_def]
    have hcongr : (fun x ↦ ⟪sineLp j x, sineLp k x⟫_ℂ) =ᵐ[μ] fun x ↦
        Complex.ofRealCLM (intervalSineModeReal a b j x * intervalSineModeReal a b k x) := by
      filter_upwards [(memLp_intervalSineMode hab j).coeFn_toLp,
        (memLp_intervalSineMode hab k).coeFn_toLp] with x hj hk
      rw [hj, hk]
      simp only [intervalSineMode, RCLike.inner_apply, Complex.conj_ofReal,
        Complex.ofRealCLM_apply, ← Complex.ofReal_mul, mul_comm]
    have hint : Integrable
        (fun x ↦ intervalSineModeReal a b j x * intervalSineModeReal a b k x) μ := by
      have : IsFiniteMeasure μ :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_intervalSet a b).measure_lt_top⟩
      refine Integrable.of_bound
        (((contDiff_intervalSineModeReal a b j).continuous.mul
          (contDiff_intervalSineModeReal a b k).continuous).aestronglyMeasurable)
        (2 / (b - a)) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hle : ∀ n, |intervalSineModeReal a b n x| ≤ Real.sqrt (2 / (b - a)) := fun n ↦ by
        rw [intervalSineModeReal, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
      calc |intervalSineModeReal a b j x| * |intervalSineModeReal a b k x|
          ≤ Real.sqrt (2 / (b - a)) * Real.sqrt (2 / (b - a)) :=
            mul_le_mul (hle j) (hle k) (abs_nonneg _) (Real.sqrt_nonneg _)
        _ = 2 / (b - a) := Real.mul_self_sqrt (by positivity)
    rw [integral_congr_ae hcongr, Complex.ofRealCLM.integral_comp_comm hint,
      Complex.ofRealCLM_apply, setIntegral_intervalSineModeReal_mul hab j k]
    split_ifs <;> simp
  have hbot : (Submodule.span ℂ (Set.range sineLp))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    rw [Submodule.mem_orthogonal] at hf
    have hmp := measurePreserving_lineEquiv_interval a b
    have hmp' := measurePreserving_lineEquiv_symm_interval a b
    have hmpFull : MeasurePreserving lineEquiv volume volume :=
      (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr
    have hfLp : MemLp (fun t : ℝ ↦ f (lineEquiv t)) 2 (volume.restrict (Set.Ioo a b)) :=
      (Lp.memLp f).comp_measurePreserving hmp
    have hfin : (volume.restrict (Set.Ioo a b)) Set.univ < ∞ := by
      rw [Measure.restrict_apply_univ]
      exact (Metric.isBounded_Ioo a b).measure_lt_top
    have hfint : Integrable (fun t : ℝ ↦ f (lineEquiv t)) (volume.restrict (Set.Ioo a b)) := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨hfin⟩
      exact hfLp.integrable one_le_two
    have hsqrt_ne : Real.sqrt (2 / (b - a)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hre : (fun t : ℝ ↦ (f (lineEquiv t)).re) =ᵐ[volume.restrict (Set.Ioc a b)] 0 := by
      refine TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero ?_ fun k hk ↦ ?_
      · rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact Complex.reCLM.integrable_comp hfint
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        have hinner := hf (sineLp m) (Submodule.subset_span ⟨m, rfl⟩)
        rw [L2.inner_def] at hinner
        have hcongr : (fun x ↦ ⟪sineLp m x, f x⟫_ℂ) =ᵐ[μ]
            fun x ↦ ((intervalSineModeReal a b m x : ℝ) : ℂ) * f x := by
          filter_upwards [(memLp_intervalSineMode hab m).coeFn_toLp] with x hx
          rw [hx, intervalSineMode, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
        rw [integral_congr_ae hcongr] at hinner
        have hint_sin : Integrable (fun x ↦ ((intervalSineModeReal a b m x : ℝ) : ℂ) * f x) μ :=
          (L2.integrable_inner (𝕜 := ℂ) (sineLp m) f).congr hcongr
        have hre_int := Complex.reCLM.integral_comp_comm hint_sin
        rw [hinner, map_zero] at hre_int
        have hset : ∫ x in Ω, intervalSineModeReal a b m x * (f x).re = 0 := by
          refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans hre_int
          simp only [Complex.reCLM_apply, Complex.re_ofReal_mul]
        have hchg := hmpFull.setIntegral_preimage_emb lineEquiv.toHomeomorph.measurableEmbedding
          (fun x ↦ intervalSineModeReal a b m x * (f x).re) Ω
        rw [lineEquiv_preimage_interval] at hchg
        rw [← hchg] at hset
        simp only [intervalSineModeReal, lineEquiv_apply_zero, mul_assoc,
          integral_const_mul] at hset
        have hsin0 : ∫ t in Set.Ioo a b,
            Real.sin (((m : ℝ) + 1) * Real.pi * (t - a) / (b - a)) * (f (lineEquiv t)).re = 0 := by
          simpa [mul_assoc] using (mul_eq_zero.1 hset).resolve_left hsqrt_ne
        rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
        refine (integral_congr_ae (ae_of_all _ fun t ↦ ?_)).trans hsin0
        simp only [Nat.cast_succ, mul_comm (f (lineEquiv t)).re]
    have him : (fun t : ℝ ↦ (f (lineEquiv t)).im) =ᵐ[volume.restrict (Set.Ioc a b)] 0 := by
      refine TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero ?_ fun k hk ↦ ?_
      · rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact Complex.imCLM.integrable_comp hfint
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        have hinner := hf (sineLp m) (Submodule.subset_span ⟨m, rfl⟩)
        rw [L2.inner_def] at hinner
        have hcongr : (fun x ↦ ⟪sineLp m x, f x⟫_ℂ) =ᵐ[μ]
            fun x ↦ ((intervalSineModeReal a b m x : ℝ) : ℂ) * f x := by
          filter_upwards [(memLp_intervalSineMode hab m).coeFn_toLp] with x hx
          rw [hx, intervalSineMode, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
        rw [integral_congr_ae hcongr] at hinner
        have hint_sin : Integrable (fun x ↦ ((intervalSineModeReal a b m x : ℝ) : ℂ) * f x) μ :=
          (L2.integrable_inner (𝕜 := ℂ) (sineLp m) f).congr hcongr
        have him_int := Complex.imCLM.integral_comp_comm hint_sin
        rw [hinner, map_zero] at him_int
        have hset : ∫ x in Ω, intervalSineModeReal a b m x * (f x).im = 0 := by
          refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans him_int
          simp only [Complex.imCLM_apply, Complex.im_ofReal_mul]
        have hchg := hmpFull.setIntegral_preimage_emb lineEquiv.toHomeomorph.measurableEmbedding
          (fun x ↦ intervalSineModeReal a b m x * (f x).im) Ω
        rw [lineEquiv_preimage_interval] at hchg
        rw [← hchg] at hset
        simp only [intervalSineModeReal, lineEquiv_apply_zero, mul_assoc,
          integral_const_mul] at hset
        have hsin0 : ∫ t in Set.Ioo a b,
            Real.sin (((m : ℝ) + 1) * Real.pi * (t - a) / (b - a)) * (f (lineEquiv t)).im = 0 := by
          simpa [mul_assoc] using (mul_eq_zero.1 hset).resolve_left hsqrt_ne
        rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
        refine (integral_congr_ae (ae_of_all _ fun t ↦ ?_)).trans hsin0
        simp only [Nat.cast_succ, mul_comm (f (lineEquiv t)).im]
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hre him
    have hf0_line : (fun t : ℝ ↦ f (lineEquiv t)) =ᵐ[volume.restrict (Set.Ioo a b)] 0 := by
      filter_upwards [hre, him] with t htr hti
      exact Complex.ext htr hti
    refine Lp.ext ?_
    filter_upwards [hmp'.quasiMeasurePreserving.ae_eq_comp hf0_line,
      Lp.coeFn_zero ℂ 2 μ] with x hx hz
    rw [hz]
    simpa using hx
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hortho hbot,
    fun k ↦ (((k : ℝ) + 1) * Real.pi / (b - a)) ^ 2, fun k ↦ by positivity, fun k ε hε ↦ ?_⟩
  set R : ℝ := max |a| |b| + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) :=
    { rIn := R
      rOut := R + 1
      rIn_pos := hR_pos
      rIn_lt_rOut := by linarith }
  let φ : EuclideanSpace ℝ (Fin 1) → ℂ := fun x ↦ (χ x : ℂ) * intervalSineMode a b k x
  have hχc : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (χ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := hχc.mul (contDiff_intervalSineMode a b k)
  have hφ_supp : HasCompactSupport φ := by
    change HasCompactSupport ((Complex.ofReal ∘ χ) * intervalSineMode a b k)
    exact (χ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have hφ_bdry : ∀ x ∈ frontier Ω, φ x = 0 := by
    intro x hx
    have hfront : x 0 = a ∨ x 0 = b := by
      have hmem : x ∈ lineEquiv.symm ⁻¹' frontier (Set.Ioo a b) :=
        lineEquiv.symm.continuous.frontier_preimage_subset _ hx
      rw [Set.mem_preimage, lineEquiv_symm_apply, frontier_Ioo hab] at hmem
      exact hmem
    rcases hfront with h0 | h1
    · simp [φ, intervalSineMode, intervalSineModeReal, h0]
    · simp only [φ, intervalSineMode, intervalSineModeReal, h1]
      have hdiv : ((k : ℝ) + 1) * Real.pi * (b - a) / (b - a) = ((k : ℝ) + 1) * Real.pi :=
        mul_div_cancel_right₀ _ hL.ne'
      have hsin : Real.sin (((k : ℝ) + 1) * Real.pi) = 0 := by
        simpa [Nat.cast_succ] using Real.sin_nat_mul_pi (k + 1)
      simp [hdiv, hsin]
  have hball : ∀ x ∈ Ω, x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R := by
    intro x hx
    have hx0 : x 0 ∈ Set.Ioo a b := by simpa [Ω, lineEquiv_symm_apply] using hx
    rw [Metric.mem_ball, dist_zero_right, ← lineEquiv.symm.norm_map x, lineEquiv_symm_apply,
      Real.norm_eq_abs]
    have ha_le : -R < a := by
      dsimp only [R]
      linarith [neg_abs_le a, le_max_left |a| |b|]
    have hb_le : b < R := by
      dsimp only [R]
      linarith [le_abs_self b, le_max_right |a| |b|]
    exact abs_lt.2 ⟨ha_le.trans hx0.1, hx0.2.trans hb_le⟩
  have hφ_ae : φ =ᵐ[μ] intervalSineMode a b k := by
    filter_upwards [ae_restrict_mem hopenΩ.measurableSet] with x hx
    have h1 : χ x = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall (hball x hx))
    simp [φ, h1]
  have hΔφ_ae : (fun x ↦ -Laplacian.laplacian φ x) =ᵐ[μ]
      fun x ↦ ((((k : ℝ) + 1) * Real.pi / (b - a)) ^ 2 : ℂ) * intervalSineMode a b k x := by
    filter_upwards [ae_restrict_mem hopenΩ.measurableSet] with x hx
    have hev : φ =ᶠ[𝓝 x] intervalSineMode a b k := by
      filter_upwards [χ.eventuallyEq_one_of_mem_ball (hball x hx)] with y hy
      simp [φ, hy]
    rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds, laplacian_intervalSineMode hab]
    ring
  have hφ_mem : MemLp φ 2 μ := (memLp_intervalSineMode hab k).ae_eq hφ_ae.symm
  have hΔφ_mem : MemLp (fun x ↦ -Laplacian.laplacian φ x) 2 μ :=
    ((memLp_intervalSineMode hab k).const_mul
      ((((k : ℝ) + 1) * Real.pi / (b - a)) ^ 2 : ℂ)).ae_eq hΔφ_ae.symm
  refine ⟨φ, hφ_cd, hφ_supp, hφ_bdry, hφ_mem, hΔφ_mem, ?_, ?_⟩
  · have heq : hφ_mem.toLp φ = HilbertBasis.mkOfOrthogonalEqBot hortho hbot k := by
      rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
      exact (MemLp.toLp_eq_toLp_iff hφ_mem (memLp_intervalSineMode hab k)).2 hφ_ae
    rw [heq, sub_self, norm_zero]
    exact hε
  · have heq : hΔφ_mem.toLp (fun x ↦ -Laplacian.laplacian φ x) =
        (((((k : ℝ) + 1) * Real.pi / (b - a)) ^ 2 : ℝ) : ℂ) •
          HilbertBasis.mkOfOrthogonalEqBot hortho hbot k := by
      rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
      refine Lp.ext ?_
      filter_upwards [hΔφ_mem.coeFn_toLp, Lp.coeFn_smul
        (((((k : ℝ) + 1) * Real.pi / (b - a)) ^ 2 : ℝ) : ℂ) (sineLp k),
        (memLp_intervalSineMode hab k).coeFn_toLp, hΔφ_ae] with x h1 h2 h3 h4
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
      norm_cast
    rw [heq, sub_self, norm_zero]
    exact hε

private theorem curvilinearCube_eq_interval_of_dim_one
    (F : (Fin 1 → ℝ) ≃ EuclideanSpace ℝ (Fin 1)) (hF : Continuous F) :
    ∃ a b : ℝ, a < b ∧ curvilinearCube F = lineEquiv.symm ⁻¹' Set.Ioo a b := by
  let h : ℝ → ℝ := fun t ↦ F (fun _ ↦ t) 0
  have hh_cont : Continuous h :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp hF).comp
      (continuous_pi fun _ ↦ continuous_id)
  have hh_inj : Function.Injective h := fun s t hst ↦ by
    have hFst : F (fun _ ↦ s) = F (fun _ ↦ t) := by
      ext i; fin_cases i; exact hst
    exact congrFun (F.injective hFst) 0
  have hmem_iff : ∀ x : EuclideanSpace ℝ (Fin 1),
      x ∈ curvilinearCube F ↔ x 0 ∈ h '' Set.Ioo (0 : ℝ) 1 := fun x ↦ by
    constructor
    · rintro ⟨η, hη, rfl⟩
      refine ⟨η 0, hη 0, ?_⟩
      have hη_eq : (fun _ : Fin 1 ↦ η 0) = η := by ext j; fin_cases j; rfl
      simp [h, hη_eq]
    · rintro ⟨t, ht, htx⟩
      refine ⟨fun _ ↦ t, fun _ ↦ ht, ?_⟩
      ext i; fin_cases i; exact htx
  rcases hh_cont.strictMono_of_inj hh_inj with hmono | hanti
  · refine ⟨h 0, h 1, hmono zero_lt_one, ?_⟩
    ext x
    rw [hmem_iff, hh_cont.image_Ioo_of_strictMono hmono, Set.mem_preimage, lineEquiv_symm_apply]
  · refine ⟨h 1, h 0, hanti zero_lt_one, ?_⟩
    ext x
    rw [hmem_iff,
      hh_cont.continuousOn.image_Ioo_of_strictAntiOn zero_le_one (hanti.strictAntiOn _),
      Set.mem_preimage, lineEquiv_symm_apply]

/-- **Spectral theorem for the Dirichlet Laplacian on smooth curvilinear cubes.**

For every dimension `d ≥ 1` and global `C^∞` diffeomorphism
`F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d)`, the Dirichlet Laplacian `-Δ` on the bounded
connected open curvilinear cube `Ω = curvilinearCube F` admits a Hilbert basis `(e_k)_{k ∈ ℕ}` of
`L^2(Ω, ℂ)` with strictly positive eigenvalues `λ_k > 0` such that each eigenfunction `e_k` is
approximable in the graph norm of `-Δ` by smooth compactly supported functions `φ : ℝ^d → ℂ`
vanishing on `∂Ω`.

Literature references:
- L. C. Evans (2010), *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics
  **19**, AMS, §6.5.1, Theorem 1 (DOI: `10.1090/gsm/019`, ISBN `978-0-8218-4974-3`) — existence
  of a countable `L^2(Ω)` orthonormal eigenbasis `(e_k)` in `H^1_0(Ω)` with eigenvalues `λ_k > 0`
  on bounded open connected domains;
- J. Kadlec (1964), "On the regularity of the solution of the Poisson problem in a domain whose
  boundary is similar to that of a convex domain" (Russian, English summary), *Czechoslovak Math.
  J.* **14**(89), no. 3, 386–393 — global `H^2` regularity for uniformly elliptic divergence-form
  Dirichlet problems on domains locally diffeomorphic to convex domains;
- P. Grisvard (2011), *Elliptic Problems in Nonsmooth Domains*, Classics in Applied Mathematics
  **69**, SIAM (reprint of Pitman, Monographs and Studies in Mathematics **24**, 1985), Ch. 3
  (§3.2), Theorem 3.2.1.2 (DOI: `10.1137/1.9781611972030`, ISBN `978-1-61197-202-3`) and
  M. Dauge (1988), *Elliptic Boundary Value Problems on Corner Domains: Smoothness and Asymptotics
  of Solutions*, Lecture Notes in Mathematics **1341**, Springer (DOI: `10.1007/BFb0086682`) —
  elliptic `H^2` regularity on convex and curvilinear corner domains, yielding
  `e_k ∘ F ∈ H^2((0, 1)^d) ∩ H^1_0((0, 1)^d)` and smooth boundary-vanishing graph-norm
  approximation.
-/
theorem exists_dirichletLaplacian_eigenbasis_curvilinearCube
    {d : ℕ} (hd : 1 ≤ d)
    (F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d))
    (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFinv : ContDiff ℝ (⊤ : ℕ∞) F.symm) :
    ∃ (e : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict (curvilinearCube F)))) (lam : ℕ → ℝ),
      (∀ k : ℕ, 0 < lam k) ∧
      (∀ (k : ℕ) (ε : ℝ), 0 < ε →
        ∃ φ : EuclideanSpace ℝ (Fin d) → ℂ,
          ContDiff ℝ (⊤ : ℕ∞) φ ∧
          HasCompactSupport φ ∧
          (∀ x ∈ frontier (curvilinearCube F), φ x = 0) ∧
          ∃ (hφ : MemLp φ 2 (volume.restrict (curvilinearCube F)))
            (hΔφ : MemLp (fun x ↦ -Laplacian.laplacian φ x) 2
              (volume.restrict (curvilinearCube F))),
            ‖hφ.toLp φ - e k‖ < ε ∧
            ‖hΔφ.toLp (fun x ↦ -Laplacian.laplacian φ x) - (lam k : ℂ) • e k‖ < ε) := by
  by_cases hd1 : d = 1
  · subst hd1
    obtain ⟨a, b, hab, hEq⟩ := curvilinearCube_eq_interval_of_dim_one F hF.continuous
    rw [hEq]
    exact exists_dirichletLaplacian_eigenbasis_interval hab
  · exact PaperLib.exists_dirichletLaplacian_eigenbasis_curvilinearCube_highDim
      (by omega) F hF hFinv

/-- Dimensional sharpness at `d = 0`: on the zero-dimensional Euclidean space there is no
`ℕ`-indexed Hilbert basis of `L^2(curvilinearCube F, ℂ)`. -/
theorem not_exists_dirichletLaplacian_eigenbasis_zero_dim :
    let F : (Fin 0 → ℝ) ≃ EuclideanSpace ℝ (Fin 0) := (WithLp.equiv 2 (Fin 0 → ℝ)).symm
    IsEmpty (HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict (curvilinearCube F)))) := by
  intro F
  refine ⟨fun e ↦ ?_⟩
  set μ : Measure (EuclideanSpace ℝ (Fin 0)) := volume.restrict (curvilinearCube F)
  let x₀ : EuclideanSpace ℝ (Fin 0) := 0
  by_cases h0 : (e 0 : EuclideanSpace ℝ (Fin 0) → ℂ) x₀ = 0
  · have he0 : e 0 = 0 := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
      rw [hx, Pi.zero_apply, Subsingleton.elim x x₀, h0]
    have hnorm := e.orthonormal.1 0
    rw [he0, norm_zero] at hnorm
    norm_num at hnorm
  · let c : ℂ := (e 1 : EuclideanSpace ℝ (Fin 0) → ℂ) x₀ /
      (e 0 : EuclideanSpace ℝ (Fin 0) → ℂ) x₀
    have he1 : e 1 = c • e 0 := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_smul c (e 0)] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul, Subsingleton.elim x x₀]
      exact (div_mul_cancel₀ _ h0).symm
    have horth : ⟪e 0, e 1⟫_ℂ = 0 := e.orthonormal.2 (by decide : (0 : ℕ) ≠ 1)
    rw [he1, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 0] at horth
    simp only [map_one, one_pow, mul_one] at horth
    rw [horth, zero_smul] at he1
    have hnorm := e.orthonormal.1 1
    rw [he1, norm_zero] at hnorm
    norm_num at hnorm

/-- One-dimensional base case (`d = 1`) proved unconditionally under standard Lean axioms:
on `(0, 1) ⊂ ℝ^1`, the orthonormal sine modes `x ↦ √2 sin((k + 1) π x)` form a Hilbert basis
of `L^2((0, 1), ℂ)` with Dirichlet Laplacian eigenvalues `((k + 1) π)^2 > 0`, and multiplying
each mode by a smooth compactly supported cutoff equal to `1` on `[0, 1]` yields exact
smooth compactly supported approximants vanishing on `∂(0, 1) = {0, 1}`. -/
theorem exists_dirichletLaplacian_eigenbasis_unitInterval :
    let F : (Fin 1 → ℝ) ≃ EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm
    ∃ (e : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict (curvilinearCube F)))) (lam : ℕ → ℝ),
      (∀ k : ℕ, 0 < lam k) ∧
      (∀ (k : ℕ) (ε : ℝ), 0 < ε →
        ∃ φ : EuclideanSpace ℝ (Fin 1) → ℂ,
          ContDiff ℝ (⊤ : ℕ∞) φ ∧
          HasCompactSupport φ ∧
          (∀ x ∈ frontier (curvilinearCube F), φ x = 0) ∧
          ∃ (hφ : MemLp φ 2 (volume.restrict (curvilinearCube F)))
            (hΔφ : MemLp (fun x ↦ -Laplacian.laplacian φ x) 2
              (volume.restrict (curvilinearCube F))),
            ‖hφ.toLp φ - e k‖ < ε ∧
            ‖hΔφ.toLp (fun x ↦ -Laplacian.laplacian φ x) - (lam k : ℂ) • e k‖ < ε) := by
  intro F
  have hEq : curvilinearCube F = lineEquiv.symm ⁻¹' Set.Ioo (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_preimage, lineEquiv_symm_apply, mem_curvilinearCube_iff, F,
      Equiv.symm_symm, Fin.forall_fin_one, Fin.isValue]
    rfl
  rw [hEq]
  exact exists_dirichletLaplacian_eigenbasis_interval zero_lt_one

/-- A concrete nonlinear two-dimensional `C^∞` diffeomorphism whose curvilinear cube is open,
bounded, nonempty, and contains `(1, 1 / 2)`. -/
theorem exists_curvilinearCube_nonlinear_diffeo_witness :
    ∃ F : (Fin 2 → ℝ) ≃ EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ (⊤ : ℕ∞) F ∧
      ContDiff ℝ (⊤ : ℕ∞) F.symm ∧
      IsOpen (curvilinearCube F) ∧
      Bornology.IsBounded (curvilinearCube F) ∧
      (curvilinearCube F).Nonempty ∧
      WithLp.toLp 2 ![(1 : ℝ), 1 / 2] ∈ curvilinearCube F := by
  let F : (Fin 2 → ℝ) ≃ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun η ↦ WithLp.toLp 2 ![η 0 + (1 / 4 : ℝ) * (η 1) ^ 2, η 1]
      invFun := fun x ↦ ![x 0 - (1 / 4 : ℝ) * (x 1) ^ 2, x 1]
      left_inv := fun η ↦ by
        ext j
        fin_cases j <;> simp
      right_inv := fun x ↦ by
        ext j
        fin_cases j <;> simp }
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := by
    change ContDiff ℝ (⊤ : ℕ∞)
      (fun η : Fin 2 → ℝ ↦ (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
        ![η 0 + (1 / 4 : ℝ) * (η 1) ^ 2, η 1])
    have hlin : ContDiff ℝ (⊤ : ℕ∞) (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.contDiff
    refine hlin.comp (contDiff_pi.mpr fun j ↦ ?_)
    fin_cases j
    · change ContDiff ℝ (⊤ : ℕ∞) (fun η : Fin 2 → ℝ ↦ η 0 + (1 / 4 : ℝ) * (η 1) ^ 2)
      exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).add
        (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).pow 2))
    · change ContDiff ℝ (⊤ : ℕ∞) (fun η : Fin 2 → ℝ ↦ η 1)
      exact contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1
  have hFinv : ContDiff ℝ (⊤ : ℕ∞) F.symm := by
    refine contDiff_pi.mpr fun j ↦ ?_
    fin_cases j
    · change ContDiff ℝ (⊤ : ℕ∞)
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - (1 / 4 : ℝ) * (x 1) ^ 2)
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).sub
        (contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).pow 2))
    · change ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
      exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  refine ⟨F, hF, hFinv, isOpen_curvilinearCube F hFinv.continuous,
    isBounded_curvilinearCube F hF.continuous, nonempty_curvilinearCube F, ?_⟩
  rw [mem_curvilinearCube_iff]
  intro j
  fin_cases j <;> dsimp [F] <;> constructor <;> norm_num

end EllipticPDE
