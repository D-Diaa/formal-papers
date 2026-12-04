module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts

/-!
# Smooth Strictly Convex Exhaustion of a Curvilinear Cube

This module constructs a smooth exhaustion $\Omega_m \nearrow \Omega = F((0, 1)^d)$ of a
smooth curvilinear cube by smooth bounded domains $\Omega_m = F(\{ \psi_m > 0 \})$ whose
normalized defining functions $\rho_m$ satisfy uniform boundary curvature upper bounds and
uniform star-shapedness with respect to the pushed-forward radial vector field
$X(x) = D F(F^{-1}(x)) (2 F^{-1}(x) - 1)$.

## Main results

* `PaperLib.exists_curvilinearCube_smooth_exhaustion_geometry`: existence of a smooth strictly
  convex exhaustion of a smooth curvilinear cube with uniform boundary curvature upper bounds and
  uniform star-shapedness.
-/

public section

noncomputable section

namespace PaperLib

open Bornology Filter Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff Gradient InnerProductSpace Manifold

section Exhaustion

variable {d : ℕ}

/-- Radius parameter `r_m = 1 - 1 / (2(m + 1)) ∈ [1/2, 1)` for the `m`-th smooth exhaustion of
`(0, 1)^d`. -/
private def exhaustRadius (m : ℕ) : ℝ :=
  1 - 1 / (2 * ((m : ℝ) + 1))

private lemma exhaustRadius_ge_half (m : ℕ) : (1 / 2 : ℝ) ≤ exhaustRadius m := by
  unfold exhaustRadius
  have h1 : (2 : ℝ) ≤ 2 * ((m : ℝ) + 1) := by
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have h2 : 1 / (2 * ((m : ℝ) + 1)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) h1
  linarith

private lemma exhaustRadius_pos (m : ℕ) : 0 < exhaustRadius m :=
  lt_of_lt_of_le (by norm_num) (exhaustRadius_ge_half m)

private lemma exhaustRadius_lt_one (m : ℕ) : exhaustRadius m < 1 := by
  unfold exhaustRadius
  have hpos : (0 : ℝ) < 1 / (2 * ((m : ℝ) + 1)) := by positivity
  linarith

/-- Smooth strictly concave defining function on `Fin d → ℝ` whose positivity set approximates
`(0, 1)^d` from within: `ψ_m(η) = r_m^(2m+2) - ∑_i (2 η_i - 1)^(2m+2)`. -/
private def cubeExhaustFun (m : ℕ) (η : Fin d → ℝ) : ℝ :=
  exhaustRadius m ^ (2 * (m + 1)) - ∑ i : Fin d, (2 * η i - 1) ^ (2 * (m + 1))

private lemma contDiff_cubeExhaustFun (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (cubeExhaustFun (d := d) m) := by
  unfold cubeExhaustFun
  refine contDiff_const.sub (ContDiff.sum fun i _ ↦ ?_)
  exact ((contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i)).sub contDiff_const).pow _

/-- First Fréchet derivative of `cubeExhaustFun m`. -/
private lemma hasFDerivAt_cubeExhaustFun (m : ℕ) (η : Fin d → ℝ) :
    HasFDerivAt (cubeExhaustFun (d := d) m)
      (-(∑ i : Fin d,
        ((2 * (m + 1) : ℕ) * (2 * η i - 1) ^ (2 * m + 1) * 2) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)) η := by
  unfold cubeExhaustFun
  have hterm : ∀ i : Fin d,
      HasFDerivAt (fun x : Fin d → ℝ ↦ (2 * x i - 1) ^ (2 * (m + 1)))
        (((2 * (m + 1) : ℕ) * (2 * η i - 1) ^ (2 * m + 1) * 2) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) η := fun i ↦ by
    have hlin : HasFDerivAt (fun x : Fin d → ℝ ↦ 2 * x i - 1)
        ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) η := by
      have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt
        (x := η)).const_mul (2 : ℝ)
      simpa using h1.sub_const (1 : ℝ)
    have hpow := hlin.pow (2 * (m + 1))
    have hexp : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hexp] at hpow
    convert hpow using 1
    ext v
    simp [mul_assoc, mul_comm, mul_left_comm]
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i
  convert (hasFDerivAt_const (exhaustRadius m ^ (2 * (m + 1))) η).sub hsum using 1
  · ext x; simp
  · simp

private lemma fderiv_cubeExhaustFun_apply (m : ℕ) (η v : Fin d → ℝ) :
    fderiv ℝ (cubeExhaustFun (d := d) m) η v =
      -∑ i : Fin d, (2 * (m + 1) : ℕ) * (2 * η i - 1) ^ (2 * m + 1) * (2 * v i) := by
  rw [(hasFDerivAt_cubeExhaustFun m η).fderiv]
  simp only [FunLike.coe_neg, FunLike.coe_sum,
    FunLike.coe_smul, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Second Fréchet derivative of `cubeExhaustFun m` along `(v, v)` is nonpositive everywhere. -/
private lemma fderiv_fderiv_cubeExhaustFun_nonpos (m : ℕ) (η v : Fin d → ℝ) :
    fderiv ℝ (fderiv ℝ (cubeExhaustFun (d := d) m)) η v v ≤ 0 := by
  have hev : (fun x : Fin d → ℝ ↦ fderiv ℝ (cubeExhaustFun (d := d) m) x v) =
      fun x ↦ -∑ i : Fin d, (2 * (m + 1) : ℕ) * (2 * x i - 1) ^ (2 * m + 1) * (2 * v i) :=
    funext fun x ↦ fderiv_cubeExhaustFun_apply m x v
  have hcd2 : DifferentiableAt ℝ (fderiv ℝ (cubeExhaustFun (d := d) m)) η := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (cubeExhaustFun (d := d) m)) :=
      (contDiff_cubeExhaustFun m).fderiv_right (by simp)
    exact h1.differentiable (by simp) η
  have hcomp : HasFDerivAt (fun x ↦ fderiv ℝ (cubeExhaustFun (d := d) m) x v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp
        (fderiv ℝ (fderiv ℝ (cubeExhaustFun (d := d) m)) η)) η :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp η hcd2.hasFDerivAt
  have hterm : ∀ i : Fin d,
      HasFDerivAt
        (fun x : Fin d → ℝ ↦ (2 * (m + 1) : ℕ) * (2 * x i - 1) ^ (2 * m + 1) * (2 * v i))
        (((2 * (m + 1) : ℕ) * ((2 * m + 1 : ℕ) * (2 * η i - 1) ^ (2 * m) * 2) * (2 * v i)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) η := fun i ↦ by
    have hlin : HasFDerivAt (fun x : Fin d → ℝ ↦ 2 * x i - 1)
        ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) η := by
      have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt
        (x := η)).const_mul (2 : ℝ)
      simpa using h1.sub_const (1 : ℝ)
    have hpow := hlin.pow (2 * m + 1)
    have hexp : 2 * m + 1 - 1 = 2 * m := by omega
    rw [hexp] at hpow
    have hmul := (hpow.const_mul ((2 * (m + 1) : ℕ) : ℝ)).mul_const (2 * v i)
    convert hmul using 1
    ext w
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have hsum : HasFDerivAt (fun x ↦ fderiv ℝ (cubeExhaustFun (d := d) m) x v)
      (-(∑ i : Fin d,
        ((2 * (m + 1) : ℕ) * ((2 * m + 1 : ℕ) * (2 * η i - 1) ^ (2 * m) * 2) * (2 * v i)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)) η := by
    rw [hev]
    have h1 := (HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i).neg
    convert h1 using 1
    ext x
    simp
  have heq := congrArg (fun L ↦ L v) (hcomp.unique hsum)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    FunLike.coe_neg, FunLike.coe_sum,
    FunLike.coe_smul, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul] at heq
  rw [heq, neg_nonpos]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hsq : 0 ≤ (2 * η i - 1) ^ (2 * m) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) m
  have hvsq : 0 ≤ v i * v i := mul_self_nonneg (v i)
  have hcast1 : (0 : ℝ) ≤ (2 * (m + 1) : ℕ) := Nat.cast_nonneg _
  have hcast2 : (0 : ℝ) ≤ (2 * m + 1 : ℕ) := Nat.cast_nonneg _
  have hval : (2 * (m + 1) : ℕ) * ((2 * m + 1 : ℕ) * (2 * η i - 1) ^ (2 * m) * 2) *
      (2 * v i) * v i =
      4 * (2 * (m + 1) : ℕ) * (2 * m + 1 : ℕ) * (2 * η i - 1) ^ (2 * m) * (v i * v i) := by
    ring
  rw [hval]
  positivity

/-- Euler radial identity: `D ψ_m(η)(η - 1/2) = -(2(m+1)) * ∑_i (2 η_i - 1)^(2(m+1))`. -/
private lemma fderiv_cubeExhaustFun_radial (m : ℕ) (η : Fin d → ℝ) :
    fderiv ℝ (cubeExhaustFun (d := d) m) η (η - fun _ ↦ (1 / 2 : ℝ)) =
      -((2 * (m + 1) : ℕ) : ℝ) * ∑ i : Fin d, (2 * η i - 1) ^ (2 * (m + 1)) := by
  rw [fderiv_cubeExhaustFun_apply, neg_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h2 : 2 * (η - fun _ : Fin d ↦ (1 / 2 : ℝ)) i = 2 * η i - 1 := by
    simp [Pi.sub_apply]
    ring
  rw [h2, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]
  ring

/-- On `{ψ_m ≥ 0}`, every coordinate satisfies `|2 η_i - 1| ≤ r_m` and hence `η_i ∈ (0, 1)`. -/
private lemma abs_two_mul_sub_one_le_of_cubeExhaustFun_nonneg {m : ℕ} {η : Fin d → ℝ}
    (hη : 0 ≤ cubeExhaustFun m η) (i : Fin d) :
    |2 * η i - 1| ≤ exhaustRadius m := by
  have hsum_le : ∑ j : Fin d, (2 * η j - 1) ^ (2 * (m + 1)) ≤
      exhaustRadius m ^ (2 * (m + 1)) := by
    unfold cubeExhaustFun at hη; linarith
  have hterm_le : (2 * η i - 1) ^ (2 * (m + 1)) ≤ exhaustRadius m ^ (2 * (m + 1)) :=
    (Finset.single_le_sum (fun j _ ↦ by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) (m + 1)) (Finset.mem_univ i)).trans hsum_le
  have habs_pow : |2 * η i - 1| ^ (2 * (m + 1)) ≤ exhaustRadius m ^ (2 * (m + 1)) := by
    rwa [pow_mul, sq_abs, ← pow_mul]
  by_contra hlt
  push Not at hlt
  have hgt : exhaustRadius m ^ (2 * (m + 1)) < |2 * η i - 1| ^ (2 * (m + 1)) :=
    pow_lt_pow_left₀ hlt (exhaustRadius_pos m).le (by omega)
  linarith

private lemma mem_Ioo_of_cubeExhaustFun_nonneg {m : ℕ} {η : Fin d → ℝ}
    (hη : 0 ≤ cubeExhaustFun m η) (i : Fin d) :
    η i ∈ Set.Ioo (0 : ℝ) 1 := by
  have hle := abs_two_mul_sub_one_le_of_cubeExhaustFun_nonneg hη i
  have hlt := hle.trans_lt (exhaustRadius_lt_one m)
  rw [abs_lt] at hlt
  constructor <;> linarith

/-- Bound on `‖fderiv ℝ (cubeExhaustFun m) η‖` when `0 ≤ cubeExhaustFun m η`. -/
private lemma norm_fderiv_cubeExhaustFun_le {m : ℕ} {η : Fin d → ℝ}
    (hη : 0 ≤ cubeExhaustFun m η) :
    ‖fderiv ℝ (cubeExhaustFun (d := d) m) η‖ ≤
      (d : ℝ) * (4 * ((m : ℝ) + 1)) * exhaustRadius m ^ (2 * m + 1) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by
    have := exhaustRadius_pos m; positivity) fun v ↦ ?_
  rw [fderiv_cubeExhaustFun_apply, Real.norm_eq_abs, abs_neg]
  calc |∑ i : Fin d, (2 * (m + 1) : ℕ) * (2 * η i - 1) ^ (2 * m + 1) * (2 * v i)|
      ≤ ∑ i : Fin d, |(2 * (m + 1) : ℕ) * (2 * η i - 1) ^ (2 * m + 1) * (2 * v i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, (4 * ((m : ℝ) + 1)) * exhaustRadius m ^ (2 * m + 1) * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _), abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have h1 : |2 * η i - 1| ^ (2 * m + 1) ≤ exhaustRadius m ^ (2 * m + 1) :=
          pow_le_pow_left₀ (abs_nonneg _)
            (abs_two_mul_sub_one_le_of_cubeExhaustFun_nonneg hη i) _
        have h2 : |v i| ≤ ‖v‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
        have hcast : ((2 * (m + 1) : ℕ) : ℝ) * 2 = 4 * ((m : ℝ) + 1) := by push_cast; ring
        calc ((2 * (m + 1) : ℕ) : ℝ) * |2 * η i - 1| ^ (2 * m + 1) * (2 * |v i|)
            = (((2 * (m + 1) : ℕ) : ℝ) * 2) * |2 * η i - 1| ^ (2 * m + 1) * |v i| := by ring
          _ ≤ (4 * ((m : ℝ) + 1)) * exhaustRadius m ^ (2 * m + 1) * ‖v‖ := by
              rw [hcast]
              have hr : 0 ≤ exhaustRadius m ^ (2 * m + 1) :=
                pow_nonneg (exhaustRadius_pos m).le _
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
                (abs_nonneg _) (by positivity)
    _ = (d : ℝ) * (4 * ((m : ℝ) + 1)) * exhaustRadius m ^ (2 * m + 1) * ‖v‖ := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_assoc]

/-- Curvilinear defining function `Φ_m(x) = ψ_m(F⁻¹(x))`. -/
private def curvExhaustPhi (F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d)) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  cubeExhaustFun m (F.symm x)

/-- Curvilinear exhaustion domain `Ω_m = {x | 0 < Φ_m(x)}`. -/
private def curvExhaustOpens (F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d))
    (hFinv : ContDiff ℝ (⊤ : ℕ∞) F.symm) (m : ℕ) :
    Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨{x | 0 < curvExhaustPhi F m x},
    isOpen_lt continuous_const ((contDiff_cubeExhaustFun m).continuous.comp hFinv.continuous)⟩

/-- Fixed smooth radial vector field `X(x) = DF(F⁻¹(x))(F⁻¹(x) - (1/2, ..., 1/2))` pushed forward
from `(0, 1)^d`. -/
private def curvRadialField (F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  fderiv ℝ F (F.symm x) (F.symm x - fun _ ↦ (1 / 2 : ℝ))

private lemma contDiff_curvExhaustPhi {F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d)}
    (hFinv : ContDiff ℝ (⊤ : ℕ∞) F.symm) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (curvExhaustPhi F m) :=
  (contDiff_cubeExhaustFun m).comp hFinv

private lemma contDiff_curvRadialField {F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFinv : ContDiff ℝ (⊤ : ℕ∞) F.symm) :
    ContDiff ℝ (⊤ : ℕ∞) (curvRadialField F) := by
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ fderiv ℝ F (F.symm x)) :=
    (hF.fderiv_right (by simp)).comp hFinv
  have hv : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ F.symm x - fun _ : Fin d ↦ (1 / 2 : ℝ)) :=
    hFinv.sub contDiff_const
  exact hfd.clm_apply hv

private lemma closure_curvExhaustOpens_subset {F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d)}
    (hFinv : ContDiff ℝ (⊤ : ℕ∞) F.symm) (m : ℕ) :
    closure (curvExhaustOpens F hFinv m : Set (EuclideanSpace ℝ (Fin d))) ⊆
      F '' {η : Fin d → ℝ | ∀ j : Fin d, η j ∈ Set.Ioo (0 : ℝ) 1} := by
  have hcl : closure (curvExhaustOpens F hFinv m : Set (EuclideanSpace ℝ (Fin d))) ⊆
      {x | 0 ≤ curvExhaustPhi F m x} :=
    closure_minimal (fun x hx ↦ le_of_lt (show 0 < curvExhaustPhi F m x from hx))
      (isClosed_le continuous_const (contDiff_curvExhaustPhi hFinv m).continuous)
  intro x hx
  have hnn : 0 ≤ cubeExhaustFun m (F.symm x) := hcl hx
  exact ⟨F.symm x, fun j ↦ mem_Ioo_of_cubeExhaustFun_nonneg hnn j, F.apply_symm_apply x⟩

private lemma curvExhaustPhi_eq_zero_on_frontier {F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d)}
    (hFinv : ContDiff ℝ (⊤ : ℕ∞) F.symm) (m : ℕ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (curvExhaustOpens F hFinv m : Set (EuclideanSpace ℝ (Fin d)))) :
    curvExhaustPhi F m x = 0 := by
  have hle : 0 ≤ curvExhaustPhi F m x :=
    closure_minimal (fun y hy ↦ le_of_lt (show 0 < curvExhaustPhi F m y from hy))
      (isClosed_le continuous_const (contDiff_curvExhaustPhi hFinv m).continuous) hx.1
  have hnot : ¬ 0 < curvExhaustPhi F m x := by
    have := hx.2
    rw [(curvExhaustOpens F hFinv m).isOpen.interior_eq] at this
    exact this
  linarith

/-- Chain rule for `fderiv ℝ (curvExhaustPhi F m) x (curvRadialField F x)`. -/
private lemma fderiv_curvExhaustPhi_radial {F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFinv : ContDiff ℝ (⊤ : ℕ∞) F.symm)
    (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (curvExhaustPhi F m) x (curvRadialField F x) =
      -((2 * (m + 1) : ℕ) : ℝ) * ∑ i : Fin d, (2 * F.symm x i - 1) ^ (2 * (m + 1)) := by
  have hψ : DifferentiableAt ℝ (cubeExhaustFun (d := d) m) (F.symm x) :=
    (contDiff_cubeExhaustFun m).differentiable (by simp) _
  have hFinv_d : DifferentiableAt ℝ F.symm x := hFinv.differentiable (by simp) x
  have hF_d : DifferentiableAt ℝ F (F.symm x) := hF.differentiable (by simp) (F.symm x)
  have hcomp : fderiv ℝ (curvExhaustPhi F m) x =
      (fderiv ℝ (cubeExhaustFun (d := d) m) (F.symm x)).comp (fderiv ℝ F.symm x) :=
    fderiv_comp x hψ hFinv_d
  have hinv_id : (fderiv ℝ F.symm x).comp (fderiv ℝ F (F.symm x)) =
      ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
    have h1 : fderiv ℝ (F.symm ∘ F) (F.symm x) =
        (fderiv ℝ F.symm (F (F.symm x))).comp (fderiv ℝ F (F.symm x)) :=
      fderiv_comp (F.symm x) (by simpa using hFinv_d) hF_d
    have h2 : F.symm ∘ F = id := funext fun η ↦ F.symm_apply_apply η
    rw [h2, fderiv_id, F.apply_symm_apply] at h1
    exact h1.symm
  rw [hcomp, ContinuousLinearMap.comp_apply]
  change fderiv ℝ (cubeExhaustFun (d := d) m) (F.symm x)
    (((fderiv ℝ F.symm x).comp (fderiv ℝ F (F.symm x)))
      (F.symm x - fun _ ↦ (1 / 2 : ℝ))) = _
  rw [hinv_id, ContinuousLinearMap.id_apply, fderiv_cubeExhaustFun_radial]

private lemma fderiv_curvExhaustPhi_radial_on_frontier
    {F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFinv : ContDiff ℝ (⊤ : ℕ∞) F.symm)
    (m : ℕ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (curvExhaustOpens F hFinv m : Set (EuclideanSpace ℝ (Fin d)))) :
    fderiv ℝ (curvExhaustPhi F m) x (curvRadialField F x) =
      -((2 * (m + 1) : ℕ) : ℝ) * exhaustRadius m ^ (2 * (m + 1)) := by
  rw [fderiv_curvExhaustPhi_radial hF hFinv m x]
  have h0 := curvExhaustPhi_eq_zero_on_frontier hFinv m hx
  unfold curvExhaustPhi cubeExhaustFun at h0
  have hsum : ∑ i : Fin d, (2 * F.symm x i - 1) ^ (2 * (m + 1)) =
      exhaustRadius m ^ (2 * (m + 1)) := by linarith
  rw [hsum]

private lemma gradient_curvExhaustPhi_ne_zero_on_frontier
    {F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFinv : ContDiff ℝ (⊤ : ℕ∞) F.symm)
    (m : ℕ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (curvExhaustOpens F hFinv m : Set (EuclideanSpace ℝ (Fin d)))) :
    gradient (curvExhaustPhi F m) x ≠ 0 := by
  intro h0
  have hrad := fderiv_curvExhaustPhi_radial_on_frontier hF hFinv m hx
  have hinner : ⟪gradient (curvExhaustPhi F m) x, curvRadialField F x⟫_ℝ =
      fderiv ℝ (curvExhaustPhi F m) x (curvRadialField F x) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [h0, inner_zero_left] at hinner
  have hpos : 0 < ((2 * (m + 1) : ℕ) : ℝ) * exhaustRadius m ^ (2 * (m + 1)) := by
    have := exhaustRadius_pos m; positivity
  linarith

/-- Each exhaustion domain `curvExhaustOpens F hFinv m` is a smooth bounded domain. -/
private lemma isSmoothBoundedDomain_curvExhaustOpens
    {F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFinv : ContDiff ℝ (⊤ : ℕ∞) F.symm) (m : ℕ) :
    IsSmoothBoundedDomain (curvExhaustOpens F hFinv m : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [isSmoothBoundedDomain_iff]
  refine ⟨(curvExhaustOpens F hFinv m).isOpen, ?_, fun x₀ hx₀ ↦ ?_⟩
  · have hsub : (curvExhaustOpens F hFinv m : Set (EuclideanSpace ℝ (Fin d))) ⊆
        F '' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
      intro x hx
      obtain ⟨η, hη, rfl⟩ := closure_curvExhaustOpens_subset hFinv m (subset_closure hx)
      exact ⟨η, fun j _ ↦ Set.Ioo_subset_Icc_self (hη j), rfl⟩
    exact ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image hF.continuous).isBounded.subset hsub
  · refine ⟨Set.univ, fun x ↦ -curvExhaustPhi F m x, isOpen_univ, mem_univ x₀,
      (contDiff_curvExhaustPhi hFinv m).neg, ?_, ?_, ?_⟩
    · simp [curvExhaustPhi_eq_zero_on_frontier hFinv m hx₀]
    · have hne := gradient_curvExhaustPhi_ne_zero_on_frontier hF hFinv m hx₀
      have hgn : gradient (fun x ↦ -curvExhaustPhi F m x) x₀ =
          -gradient (curvExhaustPhi F m) x₀ := by
        simp only [gradient]
        have : fderiv ℝ (fun x ↦ -curvExhaustPhi F m x) x₀ =
            -fderiv ℝ (curvExhaustPhi F m) x₀ :=
          ((contDiff_curvExhaustPhi hFinv m).differentiable (by simp) x₀).hasFDerivAt.neg.fderiv
        rw [this, map_neg]
      rw [hgn]
      exact neg_ne_zero.mpr hne
    · ext x
      simp [curvExhaustOpens]

/-- Exhaustion property: any compact subset of `curvilinearCube F` is contained in
`curvExhaustOpens F hFinv m` for all sufficiently large `m`. -/
private lemma exists_subset_curvExhaustOpens_of_isCompact
    {F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d)}
    (hFinv : ContDiff ℝ (⊤ : ℕ∞) F.symm)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hK_sub : K ⊆ F '' {η : Fin d → ℝ | ∀ j : Fin d, η j ∈ Set.Ioo (0 : ℝ) 1}) :
    ∃ M : ℕ, ∀ m ≥ M, K ⊆ (curvExhaustOpens F hFinv m : Set (EuclideanSpace ℝ (Fin d))) := by
  by_cases hKne : K.Nonempty
  · by_cases hd0 : d = 0
    · subst hd0
      refine ⟨0, fun m _ x _ ↦ ?_⟩
      change 0 < exhaustRadius m ^ (2 * (m + 1)) - ∑ i : Fin 0, _
      simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
      exact pow_pos (exhaustRadius_pos m) _
    · have huniv_ne : (Finset.univ : Finset (Fin d)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hd0⟩, Finset.mem_univ _⟩
      let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
        (Finset.univ : Finset (Fin d)).sup' huniv_ne (fun j ↦ |2 * F.symm x j - 1|)
      have hg_cont : Continuous g := by
        have hsup : ∀ (s : Finset (Fin d)) (hs : s.Nonempty),
            Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
              s.sup' hs (fun j ↦ |2 * F.symm x j - 1|)) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
          | cons a s ha ih =>
            intro _
            have ha_cont :
                Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ |2 * F.symm x a - 1|) := by
              have hproj : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ F.symm x a) :=
                (continuous_apply a).comp hFinv.continuous
              exact ((continuous_const.mul hproj).sub continuous_const).abs
            by_cases hs : s.Nonempty
            · have hcons : (fun x : EuclideanSpace ℝ (Fin d) ↦
                  (Finset.cons a s ha).sup' (Finset.cons_nonempty ha)
                    (fun j ↦ |2 * F.symm x j - 1|)) =
                  fun x ↦ max |2 * F.symm x a - 1| (s.sup' hs (fun j ↦ |2 * F.symm x j - 1|)) :=
                funext fun x ↦ Finset.sup'_cons hs _
              rw [hcons]
              exact ha_cont.max (ih hs)
            · rw [Finset.not_nonempty_iff_eq_empty] at hs
              subst hs
              simpa using ha_cont
        exact hsup Finset.univ huniv_ne
      obtain ⟨x₀, hx₀K, hx₀max⟩ := hK.exists_isMaxOn hKne hg_cont.continuousOn
      let θ : ℝ := g x₀
      have hθ_lt : θ < 1 := by
        obtain ⟨η, hη, hFx⟩ := hK_sub hx₀K
        have hsym : F.symm x₀ = η := by rw [← hFx, F.symm_apply_apply]
        change (Finset.univ : Finset (Fin d)).sup' huniv_ne
          (fun j ↦ |2 * F.symm x₀ j - 1|) < 1
        rw [Finset.sup'_lt_iff]
        intro j _
        rw [hsym, abs_lt]
        have hj := hη j
        constructor <;> linarith [hj.1, hj.2]
      have hθ_nn : 0 ≤ θ := by
        have := Finset.le_sup' (fun j : Fin d ↦ |2 * F.symm x₀ j - 1|)
          (Finset.mem_univ (⟨0, Nat.pos_of_ne_zero hd0⟩ : Fin d))
        exact (abs_nonneg _).trans this
      -- Compare `d * θ^(2(m+1))` against `r_m^(2(m+1))`: since `r_m → 1` and `θ < 1`,
      -- choose `r₀ ∈ (θ, 1)` so `r_m ≥ r₀` for large `m`, and `d * (θ / r₀)^(2(m+1)) < 1`.
      set r₀ : ℝ := (θ + 1) / 2
      have hr₀_gt : θ < r₀ := by dsimp only [r₀]; linarith
      have hr₀_pos : 0 < r₀ := lt_of_le_of_lt hθ_nn hr₀_gt
      have hr₀_lt : r₀ < 1 := by dsimp only [r₀]; linarith
      have hratio_lt : θ / r₀ < 1 := (div_lt_one hr₀_pos).mpr hr₀_gt
      have htend_r : Tendsto exhaustRadius atTop (𝓝 1) := by
        unfold exhaustRadius
        have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (2 * ((m : ℝ) + 1))) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop |>.const_mul_atTop
              (by norm_num))
        simpa using tendsto_const_nhds.sub h0
      have htend_pow : Tendsto (fun m : ℕ ↦ (d : ℝ) * (θ / r₀) ^ (2 * (m + 1))) atTop (𝓝 0) := by
        have hpow : Tendsto (fun k : ℕ ↦ (θ / r₀) ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hθ_nn hr₀_pos.le) hratio_lt
        have hsub : Tendsto (fun m : ℕ ↦ (θ / r₀) ^ (2 * (m + 1))) atTop (𝓝 0) :=
          hpow.comp (Filter.tendsto_atTop_mono (fun m ↦ by omega : ∀ m, m ≤ 2 * (m + 1))
            tendsto_id)
        simpa using hsub.const_mul (d : ℝ)
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (htend_r.eventually (Ioi_mem_nhds hr₀_lt))
      obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (htend_pow.eventually (Iio_mem_nhds zero_lt_one))
      refine ⟨max M₁ M₂, fun m hm x hxK ↦ ?_⟩
      have hr_gt : r₀ < exhaustRadius m := hM₁ m (le_trans (le_max_left _ _) hm)
      have hpow_lt : (d : ℝ) * (θ / r₀) ^ (2 * (m + 1)) < 1 :=
        hM₂ m (le_trans (le_max_right _ _) hm)
      change 0 < exhaustRadius m ^ (2 * (m + 1)) - ∑ i : Fin d, (2 * F.symm x i - 1) ^ (2 * (m + 1))
      have hsum_le : ∑ i : Fin d, (2 * F.symm x i - 1) ^ (2 * (m + 1)) ≤
          (d : ℝ) * θ ^ (2 * (m + 1)) := by
        calc ∑ i : Fin d, (2 * F.symm x i - 1) ^ (2 * (m + 1))
            = ∑ i : Fin d, |2 * F.symm x i - 1| ^ (2 * (m + 1)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [pow_mul, ← sq_abs, ← pow_mul]
          _ ≤ ∑ _i : Fin d, θ ^ (2 * (m + 1)) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hle : |2 * F.symm x i - 1| ≤ θ :=
                (Finset.le_sup' (fun j : Fin d ↦ |2 * F.symm x j - 1|) (Finset.mem_univ i)).trans
                  (hx₀max hxK)
              exact pow_le_pow_left₀ (abs_nonneg _) hle _
          _ = (d : ℝ) * θ ^ (2 * (m + 1)) := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have h1 : (d : ℝ) * θ ^ (2 * (m + 1)) < r₀ ^ (2 * (m + 1)) := by
        have hrp : 0 < r₀ ^ (2 * (m + 1)) := pow_pos hr₀_pos _
        have := mul_lt_mul_of_pos_right hpow_lt hrp
        rw [one_mul, div_pow, mul_div_assoc', div_mul_cancel₀ _ hrp.ne'] at this
        exact this
      have h2 : r₀ ^ (2 * (m + 1)) < exhaustRadius m ^ (2 * (m + 1)) :=
        pow_lt_pow_left₀ hr_gt hr₀_pos.le (by omega)
      linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨0, fun _ _ ↦ by simp [hKne]⟩

/-- Uniform curvature bound on `fderiv ℝ (fderiv ℝ Φ_m) x v v / ‖∇ Φ_m x‖` and uniform
star-shapedness lower bound for `X = curvRadialField F` on `frontier Ω_m`, together with a global
normalized smooth defining function `ρ_m` (`ρ_m > 0` on `Ω_m`, `ρ_m = 0` and `‖∇ ρ_m‖ = 1` on
`frontier Ω_m`). -/
private lemma exists_uniform_curvExhaust_geometry
    {F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d)} (hd : 1 ≤ d)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFinv : ContDiff ℝ (⊤ : ℕ∞) F.symm) :
    ∃ (c₀ C_curv : ℝ), 0 < c₀ ∧ 0 ≤ C_curv ∧
      ∀ m : ℕ, ∃ ρ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ρ ∧
        (∀ x, x ∈ (curvExhaustOpens F hFinv m : Set (EuclideanSpace ℝ (Fin d))) ↔ 0 < ρ x) ∧
        (∀ x ∈ frontier (curvExhaustOpens F hFinv m : Set (EuclideanSpace ℝ (Fin d))),
          ρ x = 0 ∧ ‖gradient ρ x‖ = 1 ∧
          c₀ ≤ -⟪curvRadialField F x, gradient ρ x⟫_ℝ ∧
          ∀ v : EuclideanSpace ℝ (Fin d),
            ⟪v, gradient ρ x⟫_ℝ = 0 →
            fderiv ℝ (fderiv ℝ ρ) x v v ≤ C_curv * ‖v‖ ^ 2) := by
  let K₀ : Set (EuclideanSpace ℝ (Fin d)) :=
    F '' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1)
  have hK₀_cpt : IsCompact K₀ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image hF.continuous
  have hK₀_ne : K₀.Nonempty :=
    ⟨F (fun _ ↦ 0), fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hfr_sub_K₀ : ∀ m : ℕ,
      frontier (curvExhaustOpens F hFinv m : Set (EuclideanSpace ℝ (Fin d))) ⊆ K₀ := by
    intro m x hx
    obtain ⟨η, hη, rfl⟩ := closure_curvExhaustOpens_subset hFinv m hx.1
    exact ⟨η, fun j _ ↦ Set.Ioo_subset_Icc_self (hη j), rfl⟩
  -- Uniform bounds on `‖D F⁻¹‖`, `‖D F (F⁻¹)‖`, `‖D² F⁻¹‖` over the compact set `K₀`.
  have hFinv_fd_cd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ F.symm) :=
    hFinv.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hF_fd_cd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ F) :=
    hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hFinv_fd2_cd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ F.symm)) :=
    hFinv_fd_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  obtain ⟨M₁, hM₁⟩ := hK₀_cpt.exists_bound_of_continuousOn hFinv_fd_cd.continuous.continuousOn
  obtain ⟨M_inv, hM_inv⟩ := hK₀_cpt.exists_bound_of_continuousOn
    (hF_fd_cd.continuous.comp hFinv.continuous).continuousOn
  obtain ⟨M₂, hM₂⟩ := hK₀_cpt.exists_bound_of_continuousOn hFinv_fd2_cd.continuous.continuousOn
  set A₁ : ℝ := max M₁ 1
  set A_inv : ℝ := max M_inv 1
  set A₂ : ℝ := max M₂ 0
  have hA₁_pos : 0 < A₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hAinv_pos : 0 < A_inv := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hA₂_nn : 0 ≤ A₂ := le_max_right _ _
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨1 / (4 * (d : ℝ) * A₁), A_inv * A₂, by positivity, by positivity, fun m ↦ ?_⟩
  -- Construct a smooth strictly positive normalizer `w` equal to `‖∇ Φ_m‖` near `frontier Ω_m`.
  let Ωm := curvExhaustOpens F hFinv m
  let Φ := curvExhaustPhi F m
  have hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) Φ := contDiff_curvExhaustPhi hFinv m
  have hgrad_cd : ContDiff ℝ (⊤ : ℕ∞) (gradient Φ) := by
    change ContDiff ℝ (⊤ : ℕ∞) ((InnerProductSpace.toDual ℝ _).symm ∘ fderiv ℝ Φ)
    exact (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff.comp
      (hΦ_cd.fderiv_right (by simp))
  have hfr_cpt : IsCompact (frontier (Ωm : Set (EuclideanSpace ℝ (Fin d)))) :=
    (isSmoothBoundedDomain_curvExhaustOpens hF hFinv m).isCompact_closure.of_isClosed_subset
      isClosed_frontier frontier_subset_closure
  -- Positive lower bound `δ > 0` for `‖∇ Φ‖` on `frontier Ω_m`.
  let U : Set (EuclideanSpace ℝ (Fin d)) := {x | gradient Φ x ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage hgrad_cd.continuous
  have hfr_sub_U : frontier (Ωm : Set (EuclideanSpace ℝ (Fin d))) ⊆ U := fun x hx ↦
    gradient_curvExhaustPhi_ne_zero_on_frontier hF hFinv m hx
  -- Smooth partition of unity on `{U, (frontier Ω_m)ᶜ}` to get `θ ∈ C^∞` equal to `1` near `∂Ω_m`
  -- and supported in `U`.
  let cov : Fin 2 → Set (EuclideanSpace ℝ (Fin d)) := ![U, (frontier (Ωm : Set _))ᶜ]
  have hcov_open : ∀ i : Fin 2, IsOpen (cov i) := by
    intro i; fin_cases i
    · exact hU_open
    · exact isClosed_frontier.isOpen_compl
  have hcov_univ : (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ⊆ ⋃ i : Fin 2, cov i := by
    intro x _
    by_cases hx : x ∈ frontier (Ωm : Set _)
    · exact mem_iUnion.mpr ⟨0, hfr_sub_U hx⟩
    · exact mem_iUnion.mpr ⟨1, hx⟩
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, EuclideanSpace ℝ (Fin d)) isClosed_univ cov hcov_open hcov_univ
  -- Define `w(x) = Real.sqrt (‖∇ Φ x‖^2 + (χ 1 x)^2)`.
  -- Since `χ 0 + χ 1 = 1` and `tsupport (χ 0) ⊆ U`,
  -- `w(x) > 0` everywhere, `w ∈ C^∞`, and `w(x) = ‖∇ Φ x‖` on a neighborhood of `frontier Ω_m`!
  let s : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖gradient Φ x‖ ^ 2 + (χ 1 x) ^ 2
  have hs_pos : ∀ x, 0 < s x := fun x ↦ by
    by_cases hx : x ∈ U
    · have h1 : 0 < ‖gradient Φ x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      linarith [sq_nonneg (χ 1 x)]
    · have h0 : χ 0 x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hχ 0 h))
      have hsum : χ 0 x + χ 1 x = 1 := by
        have := χ.sum_eq_one (mem_univ x)
        simpa [finsum_eq_sum_of_fintype, Fin.sum_univ_two] using this
      have h1 : χ 1 x = 1 := by linarith
      simp only [s, h1, one_pow]
      linarith [sq_nonneg ‖gradient Φ x‖]
  have hs_cd : ContDiff ℝ (⊤ : ℕ∞) s := by
    have hnormsq : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ‖gradient Φ x‖ ^ 2) := by
      have hinner : (fun x ↦ ‖gradient Φ x‖ ^ 2) = fun x ↦ ⟪gradient Φ x, gradient Φ x⟫_ℝ :=
        funext fun x ↦ (real_inner_self_eq_norm_sq _).symm
      rw [hinner]
      exact hgrad_cd.inner ℝ hgrad_cd
    exact hnormsq.add ((χ 1).contMDiff.contDiff.pow 2)
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.sqrt (s x)
  have hw_pos : ∀ x, 0 < w x := fun x ↦ Real.sqrt_pos.mpr (hs_pos x)
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) w := by
    refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
    exact (Real.contDiffAt_sqrt (hs_pos x).ne').comp x (hs_cd.contDiffAt)
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Φ x / w x
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ := hΦ_cd.div hw_cd (fun x ↦ (hw_pos x).ne')
  -- Near any `x ∈ frontier Ω_m`, `χ 1 = 0`, so `w = ‖∇ Φ‖` on a neighborhood of `x`.
  have hw_eq_on_fr : ∀ x ∈ frontier (Ωm : Set (EuclideanSpace ℝ (Fin d))),
      w x = ‖gradient Φ x‖ := fun x hx ↦ by
    have hχ1 : χ 1 x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ (hχ 1 h) hx)
    simp [w, s, hχ1, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨ρ, hρ_cd, fun x ↦ (div_pos_iff_of_pos_right (hw_pos x)).symm, fun x hx ↦ ?_⟩
  have hΦ0 : Φ x = 0 := curvExhaustPhi_eq_zero_on_frontier hFinv m hx
  have hw_eq : w x = ‖gradient Φ x‖ := hw_eq_on_fr x hx
  have hΦ_d : DifferentiableAt ℝ Φ x := hΦ_cd.differentiable (by simp) x
  have hw_d : DifferentiableAt ℝ w x := hw_cd.differentiable (by simp) x
  have hgrad_ne : gradient Φ x ≠ 0 := gradient_curvExhaustPhi_ne_zero_on_frontier hF hFinv m hx
  have hnorm_pos : 0 < ‖gradient Φ x‖ := norm_pos_iff.mpr hgrad_ne
  -- `fderiv ℝ ρ x = (w x)⁻¹ • fderiv ℝ Φ x` since `Φ x = 0`.
  have hfd_ρ : fderiv ℝ ρ x = (w x)⁻¹ • fderiv ℝ Φ x := by
    have hinv := (hasDerivAt_inv (hw_pos x).ne').comp_hasFDerivAt x hw_d.hasFDerivAt
    have h1 := hΦ_d.hasFDerivAt.mul hinv
    have hρ_mul : ρ = Φ * ((fun z : ℝ ↦ z⁻¹) ∘ w) := funext fun y ↦ div_eq_mul_inv _ _
    rw [← hρ_mul, hΦ0, zero_smul, zero_add] at h1
    exact h1.fderiv
  have hgrad_ρ : gradient ρ x = ‖gradient Φ x‖⁻¹ • gradient Φ x := by
    simp only [gradient, hfd_ρ, map_smul, hw_eq]
  have hρ0 : ρ x = 0 := by simp [ρ, hΦ0]
  have hgrad_norm : ‖gradient ρ x‖ = 1 := by
    rw [hgrad_ρ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  -- Star-shapedness lower bound: `-⟪X x, ∇ ρ x⟫ = -fderiv Φ x (X x) / ‖∇ Φ x‖ ≥ c₀`.
  have hstar : 1 / (4 * (d : ℝ) * A₁) ≤ -⟪curvRadialField F x, gradient ρ x⟫_ℝ := by
    have hinner : ⟪curvRadialField F x, gradient ρ x⟫_ℝ =
        ‖gradient Φ x‖⁻¹ * fderiv ℝ Φ x (curvRadialField F x) := by
      rw [real_inner_comm, hgrad_ρ, real_inner_smul_left, gradient,
        InnerProductSpace.toDual_symm_apply]
    rw [hinner, fderiv_curvExhaustPhi_radial_on_frontier hF hFinv m hx]
    have hnorm_le : ‖gradient Φ x‖ ≤
        (d : ℝ) * (4 * ((m : ℝ) + 1)) * exhaustRadius m ^ (2 * m + 1) * A₁ := by
      have hcomp : fderiv ℝ Φ x =
          (fderiv ℝ (cubeExhaustFun (d := d) m) (F.symm x)).comp (fderiv ℝ F.symm x) :=
        fderiv_comp x ((contDiff_cubeExhaustFun m).differentiable (by simp) _)
          (hFinv.differentiable (by simp) x)
      have hg_eq : ‖gradient Φ x‖ = ‖fderiv ℝ Φ x‖ := by
        rw [gradient, LinearIsometryEquiv.norm_map]
      rw [hg_eq, hcomp]
      have hnn : 0 ≤ cubeExhaustFun m (F.symm x) := by
        change 0 ≤ Φ x; linarith
      have h1 := norm_fderiv_cubeExhaustFun_le hnn
      have h2 : ‖fderiv ℝ F.symm x‖ ≤ A₁ := (hM₁ x (hfr_sub_K₀ m hx)).trans (le_max_left _ _)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul h1 h2 (norm_nonneg _) (by have := exhaustRadius_pos m; positivity))
    have hnum : -(‖gradient Φ x‖⁻¹ *
        (-((2 * (m + 1) : ℕ) : ℝ) * exhaustRadius m ^ (2 * (m + 1)))) =
        (2 * ((m : ℝ) + 1)) * exhaustRadius m ^ (2 * (m + 1)) / ‖gradient Φ x‖ := by
      push_cast; ring
    rw [hnum, div_le_div_iff₀ (by positivity) hnorm_pos]
    have hexp : exhaustRadius m ^ (2 * (m + 1)) =
        exhaustRadius m ^ (2 * m + 1) * exhaustRadius m := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]
    have hhalf := exhaustRadius_ge_half m
    have hrp : 0 ≤ exhaustRadius m ^ (2 * m + 1) := pow_nonneg (exhaustRadius_pos m).le _
    calc 1 * ‖gradient Φ x‖
        ≤ (d : ℝ) * (4 * ((m : ℝ) + 1)) * exhaustRadius m ^ (2 * m + 1) * A₁ := by
          simpa using hnorm_le
      _ = (4 * (d : ℝ) * A₁) * (2 * ((m : ℝ) + 1) * (exhaustRadius m ^ (2 * m + 1) * (1 / 2))) := by
          ring
      _ ≤ (4 * (d : ℝ) * A₁) * (2 * ((m : ℝ) + 1) * exhaustRadius m ^ (2 * (m + 1))) := by
          rw [hexp]
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhalf hrp) (by positivity))
            (by positivity)
      _ = 2 * ((m : ℝ) + 1) * exhaustRadius m ^ (2 * (m + 1)) * (4 * (d : ℝ) * A₁) := by ring
  -- Curvature upper bound: for `v ⊥ ∇ ρ x`,
  -- `D² ρ x v v = D² Φ x v v / ‖∇ Φ x‖ ≤ A_inv * A₂ * ‖v‖²`.
  refine ⟨hρ0, hgrad_norm, hstar, fun v hv ↦ ?_⟩
  have hΦv : fderiv ℝ Φ x v = 0 := by
    have h1 : ⟪v, gradient ρ x⟫_ℝ = ‖gradient Φ x‖⁻¹ * fderiv ℝ Φ x v := by
      rw [real_inner_comm, hgrad_ρ, real_inner_smul_left, gradient,
        InnerProductSpace.toDual_symm_apply]
    rw [h1] at hv
    exact (mul_eq_zero.mp hv).resolve_left (inv_ne_zero hnorm_pos.ne')
  -- Differentiate `y ↦ fderiv ℝ ρ y v` at `x` along `v`: since `Φ x = 0` and `D Φ x v = 0`,
  -- the product/quotient rule collapses to `D² ρ x v v = (w x)⁻¹ * D² Φ x v v`!
  have hD2_ρ : fderiv ℝ (fderiv ℝ ρ) x v v = (w x)⁻¹ * fderiv ℝ (fderiv ℝ Φ) x v v := by
    have hρ_eq : (fun y ↦ fderiv ℝ ρ y v) =
        fun y ↦ (fderiv ℝ Φ y v * w y - Φ y * fderiv ℝ w y v) * ((w y) ^ 2)⁻¹ := by
      ext y
      have hinv := (hasDerivAt_inv (hw_pos y).ne').comp_hasFDerivAt y
        (hw_cd.differentiable (by simp) y).hasFDerivAt
      have h1 := (hΦ_cd.differentiable (by simp) y).hasFDerivAt.mul hinv
      have hρ_mul : ρ = Φ * ((fun z : ℝ ↦ z⁻¹) ∘ w) := funext fun z ↦ div_eq_mul_inv _ _
      rw [← hρ_mul] at h1
      rw [h1.fderiv]
      simp only [add_apply, smul_apply,
        Function.comp_apply, smul_eq_mul]
      have hne : w y ≠ 0 := (hw_pos y).ne'
      field_simp
      ring
    have hL : HasFDerivAt (fun y ↦ fderiv ℝ ρ y v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ ρ) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
        ((hρ_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x).hasFDerivAt
    have hΦv_d : HasFDerivAt (fun y ↦ fderiv ℝ Φ y v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ Φ) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
        ((hΦ_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x).hasFDerivAt
    have hwv_d : HasFDerivAt (fun y ↦ fderiv ℝ w y v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ w) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
        ((hw_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x).hasFDerivAt
    have hnum_d := (hΦv_d.mul hw_d.hasFDerivAt).sub (hΦ_d.hasFDerivAt.mul hwv_d)
    have hden_d := (hasDerivAt_inv (pow_ne_zero 2 (hw_pos x).ne')).comp_hasFDerivAt x
      (hw_d.hasFDerivAt.pow 2)
    have hR := (hnum_d.mul hden_d).congr_of_eventuallyEq (f₁ := fun y ↦ fderiv ℝ ρ y v)
      (Eventually.of_forall fun y ↦ by dsimp only; rw [congrFun hρ_eq y]; simp)
    have heq := congrArg (fun L ↦ L v) (hL.unique hR)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      sub_apply, add_apply,
      smul_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply,
      smul_eq_mul, hΦ0, hΦv] at heq
    rw [heq]
    have hne : w x ≠ 0 := (hw_pos x).ne'
    field_simp
    ring
  rw [hD2_ρ, hw_eq]
  -- Chain rule for `D² Φ x v v`:
  -- `D² Φ x v v = D² ψ_m (F⁻¹ x) (D F⁻¹ x v) (D F⁻¹ x v) + D ψ_m (F⁻¹ x) (D² F⁻¹ x v v)`.
  have hD2_Φ : fderiv ℝ (fderiv ℝ Φ) x v v =
      fderiv ℝ (fderiv ℝ (cubeExhaustFun (d := d) m)) (F.symm x)
        (fderiv ℝ F.symm x v) (fderiv ℝ F.symm x v) +
      fderiv ℝ (cubeExhaustFun (d := d) m) (F.symm x)
        (fderiv ℝ (fderiv ℝ F.symm) x v v) := by
    have hev : (fun y ↦ fderiv ℝ Φ y v) =
        fun y ↦ fderiv ℝ (cubeExhaustFun (d := d) m) (F.symm y) (fderiv ℝ F.symm y v) := by
      ext y
      change fderiv ℝ (cubeExhaustFun (d := d) m ∘ F.symm) y v = _
      rw [fderiv_comp y ((contDiff_cubeExhaustFun m).differentiable (by simp) _)
        (hFinv.differentiable (by simp) y), ContinuousLinearMap.comp_apply]
    have hL : HasFDerivAt (fun y ↦ fderiv ℝ Φ y v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ Φ) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
        ((hΦ_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x).hasFDerivAt
    have h1 : HasFDerivAt (fun y ↦ fderiv ℝ (cubeExhaustFun (d := d) m) (F.symm y))
        ((fderiv ℝ (fderiv ℝ (cubeExhaustFun (d := d) m)) (F.symm x)).comp (fderiv ℝ F.symm x)) x :=
      (((contDiff_cubeExhaustFun m).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
        (F.symm x)).hasFDerivAt.comp x (hFinv.differentiable (by simp) x).hasFDerivAt
    have h2 : HasFDerivAt (fun y ↦ fderiv ℝ F.symm y v)
        ((ContinuousLinearMap.apply ℝ (Fin d → ℝ) v).comp (fderiv ℝ (fderiv ℝ F.symm) x)) x :=
      (ContinuousLinearMap.apply ℝ (Fin d → ℝ) v).hasFDerivAt.comp x
        ((hFinv.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x).hasFDerivAt
    have hR := h1.clm_apply h2
    rw [← hev] at hR
    have heq := congrArg (fun L ↦ L v) (hL.unique hR)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      add_apply, ContinuousLinearMap.flip_apply] at heq
    rw [heq, add_comm]
  rw [hD2_Φ]
  have hconc := fderiv_fderiv_cubeExhaustFun_nonpos m (F.symm x) (fderiv ℝ F.symm x v)
  -- Lower bound `‖∇ Φ x‖` by `A_inv⁻¹ * ‖D ψ_m (F⁻¹ x)‖`.
  have hψ_le : ‖fderiv ℝ (cubeExhaustFun (d := d) m) (F.symm x)‖ ≤
      A_inv * ‖gradient Φ x‖ := by
    have hcomp_id : (fderiv ℝ Φ x).comp (fderiv ℝ F (F.symm x)) =
        fderiv ℝ (cubeExhaustFun (d := d) m) (F.symm x) := by
      have h1 : fderiv ℝ (Φ ∘ F) (F.symm x) =
          (fderiv ℝ Φ (F (F.symm x))).comp (fderiv ℝ F (F.symm x)) :=
        fderiv_comp (F.symm x) (by simpa using hΦ_d) (hF.differentiable (by simp) _)
      have h2 : Φ ∘ F = cubeExhaustFun (d := d) m := funext fun η ↦ by
        simp [Φ, curvExhaustPhi]
      rw [h2, F.apply_symm_apply] at h1
      exact h1.symm
    rw [← hcomp_id]
    have hgn : ‖fderiv ℝ Φ x‖ = ‖gradient Φ x‖ := by
      rw [gradient, LinearIsometryEquiv.norm_map]
    have hFinv_bd : ‖fderiv ℝ F (F.symm x)‖ ≤ A_inv :=
      (hM_inv x (hfr_sub_K₀ m hx)).trans (le_max_left _ _)
    calc ‖(fderiv ℝ Φ x).comp (fderiv ℝ F (F.symm x))‖
        ≤ ‖fderiv ℝ Φ x‖ * ‖fderiv ℝ F (F.symm x)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖fderiv ℝ F (F.symm x)‖ * ‖gradient Φ x‖ := by rw [hgn, mul_comm]
      _ ≤ A_inv * ‖gradient Φ x‖ := mul_le_mul_of_nonneg_right hFinv_bd (norm_nonneg _)
  have hterm2 : fderiv ℝ (cubeExhaustFun (d := d) m) (F.symm x)
      (fderiv ℝ (fderiv ℝ F.symm) x v v) ≤
      A_inv * ‖gradient Φ x‖ * (A₂ * ‖v‖ ^ 2) := by
    have h1 := le_abs_self (fderiv ℝ (cubeExhaustFun (d := d) m) (F.symm x)
      (fderiv ℝ (fderiv ℝ F.symm) x v v))
    have h2 : |fderiv ℝ (cubeExhaustFun (d := d) m) (F.symm x)
        (fderiv ℝ (fderiv ℝ F.symm) x v v)| ≤
        ‖fderiv ℝ (cubeExhaustFun (d := d) m) (F.symm x)‖ *
          ‖fderiv ℝ (fderiv ℝ F.symm) x v v‖ :=
      (fderiv ℝ (cubeExhaustFun (d := d) m) (F.symm x)).le_opNorm _
    have h3 : ‖fderiv ℝ (fderiv ℝ F.symm) x v v‖ ≤ A₂ * ‖v‖ ^ 2 := by
      have hM : ‖fderiv ℝ (fderiv ℝ F.symm) x‖ ≤ A₂ :=
        (hM₂ x (hfr_sub_K₀ m hx)).trans (le_max_left _ _)
      calc ‖fderiv ℝ (fderiv ℝ F.symm) x v v‖
          ≤ ‖fderiv ℝ (fderiv ℝ F.symm) x v‖ * ‖v‖ :=
            (fderiv ℝ (fderiv ℝ F.symm) x v).le_opNorm v
        _ ≤ (‖fderiv ℝ (fderiv ℝ F.symm) x‖ * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ F.symm) x).le_opNorm v) (norm_nonneg v)
        _ = ‖fderiv ℝ (fderiv ℝ F.symm) x‖ * ‖v‖ ^ 2 := by ring
        _ ≤ A₂ * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hM (sq_nonneg _)
    exact h1.trans (h2.trans (mul_le_mul hψ_le h3 (norm_nonneg _) (by positivity)))
  calc ‖gradient Φ x‖⁻¹ *
        (fderiv ℝ (fderiv ℝ (cubeExhaustFun (d := d) m)) (F.symm x)
          (fderiv ℝ F.symm x v) (fderiv ℝ F.symm x v) +
        fderiv ℝ (cubeExhaustFun (d := d) m) (F.symm x)
          (fderiv ℝ (fderiv ℝ F.symm) x v v))
      ≤ ‖gradient Φ x‖⁻¹ * (A_inv * ‖gradient Φ x‖ * (A₂ * ‖v‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (norm_nonneg _))
    _ = A_inv * A₂ * ‖v‖ ^ 2 := by field_simp [hnorm_pos.ne']

end Exhaustion

/-- **Smooth exhaustion of a curvilinear cube with uniform boundary geometry**: for every
dimension `d ≥ 1` and global `C^∞` diffeomorphism `F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d)`,
there exist smooth bounded open domains `Ω_m ⊂⊂ F((0, 1)^d)` exhausting every compact subset of
`F((0, 1)^d)`, a smooth vector field `X ∈ C^∞(ℝ^d, ℝ^d)`, and uniform constants `c₀ > 0`,
`C_curv ≥ 0` such that each `Ω_m` admits a global normalized defining function `ρ_m ∈ C^∞(ℝ^d)`
satisfying `c₀ ≤ -⟪X x, ∇ ρ_m x⟫` and tangential curvature bound
`D² ρ_m x v v ≤ C_curv ‖v‖²` for all `x ∈ frontier Ω_m` and `v ⊥ ∇ ρ_m x`. -/
theorem exists_curvilinearCube_smooth_exhaustion_geometry
    {d : ℕ} (hd : 1 ≤ d)
    (F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d))
    (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFinv : ContDiff ℝ (⊤ : ℕ∞) F.symm) :
    ∃ (Ω : ℕ → Opens (EuclideanSpace ℝ (Fin d)))
      (X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (c₀ C_curv : ℝ),
      0 < c₀ ∧ 0 ≤ C_curv ∧ ContDiff ℝ (⊤ : ℕ∞) X ∧
      (∀ m, IsSmoothBoundedDomain (Ω m : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ m, closure (Ω m : Set (EuclideanSpace ℝ (Fin d))) ⊆
        F '' {η : Fin d → ℝ | ∀ j : Fin d, η j ∈ Set.Ioo (0 : ℝ) 1}) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
        K ⊆ F '' {η : Fin d → ℝ | ∀ j : Fin d, η j ∈ Set.Ioo (0 : ℝ) 1} →
        ∃ M : ℕ, ∀ m ≥ M, K ⊆ (Ω m : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ m, ∃ ρ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ρ ∧
        (∀ x, x ∈ (Ω m : Set (EuclideanSpace ℝ (Fin d))) ↔ 0 < ρ x) ∧
        (∀ x ∈ frontier (Ω m : Set (EuclideanSpace ℝ (Fin d))),
          ρ x = 0 ∧ ‖gradient ρ x‖ = 1 ∧
          c₀ ≤ -⟪X x, gradient ρ x⟫_ℝ ∧
          ∀ v : EuclideanSpace ℝ (Fin d), ⟪v, gradient ρ x⟫_ℝ = 0 →
            fderiv ℝ (fderiv ℝ ρ) x v v ≤ C_curv * ‖v‖ ^ 2)) := by
  obtain ⟨c₀, C_curv, hc₀, hC_curv, hgeom⟩ := exists_uniform_curvExhaust_geometry hd hF hFinv
  exact ⟨curvExhaustOpens F hFinv, curvRadialField F, c₀, C_curv, hc₀, hC_curv,
    contDiff_curvRadialField hF hFinv,
    fun m ↦ isSmoothBoundedDomain_curvExhaustOpens hF hFinv m,
    fun m ↦ closure_curvExhaustOpens_subset hFinv m,
    fun K hK hKsub ↦ exists_subset_curvExhaustOpens_of_isCompact hFinv hK hKsub,
    hgeom⟩

end PaperLib
