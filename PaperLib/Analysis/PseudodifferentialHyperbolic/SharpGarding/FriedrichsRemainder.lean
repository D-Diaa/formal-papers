module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.SharpGarding.FriedrichsFrequency

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv

/-!
# Friedrichs Symmetrization Remainder in `S⁰_{0,0}`

This module completes the proof that for any uniform first-order symbol `a ∈ S¹_{1,0}`, the
difference `friedrichsSymbol a - a` belongs to `S⁰_{0,0}` by proving that the first-order spatial
Taylor remainder (`Term1Remainder`) and the second-order spatial Taylor remainder
(`Term2Remainder`) both lie in `S⁰_{0,0}`, and combining them with `isUniformSymbol_t0_sub` from
`FriedrichsFrequency`.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset Metric Set Filter
open scoped ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap Topology

namespace TauCeti.Symbol

section Term1Remainder

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

private theorem one_add_norm_sq_pos'' (ζ : CoordinateSpace n) : (0 : ℝ) < 1 + ‖ζ‖ ^ 2 := by
  positivity

private def psi2 (n : ℕ) (y : CoordinateSpace n) : ℝ :=
  (friedrichsMollifier n y) ^ 2

private theorem contDiff_psi2 (n : ℕ) : ContDiff ℝ ∞ (psi2 n) :=
  (friedrichsMollifier n).smooth'.pow 2

private theorem psi2_eq_zero_of_le_norm (n : ℕ) {y : CoordinateSpace n} (hy : (1 / 8 : ℝ) ≤ ‖y‖) :
    psi2 n y = 0 := by
  simp [psi2, friedrichsMollifier_eq_zero_of_le_norm n hy]

private theorem coordinateDeriv_psi2_eq_zero_of_le_norm (n : ℕ) (k : Fin n)
    {y : CoordinateSpace n} (hy : (1 / 8 : ℝ) ≤ ‖y‖) :
    coordinateDeriv [k] (psi2 n) y = 0 := by
  have hgt : ∀ z : CoordinateSpace n, (1 / 8 : ℝ) < ‖z‖ → coordinateDeriv [k] (psi2 n) z = 0 := by
    intro z hz
    have hopen : IsOpen {w : CoordinateSpace n | (1 / 8 : ℝ) < ‖w‖} :=
      isOpen_lt continuous_const continuous_norm
    have hev : psi2 n =ᶠ[𝓝 z] 0 :=
      Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw ↦
        psi2_eq_zero_of_le_norm n (le_of_lt hw)
    rw [coordinateDeriv_cons, coordinateDeriv_nil, hev.fderiv_eq]
    simp
  have htend : Tendsto (fun m : ℕ ↦ (1 + (1 : ℝ) / ((m : ℝ) + 1)) • y) atTop (𝓝 y) := by
    have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using h1.smul (tendsto_const_nhds (x := y))
  have hcont : Continuous (coordinateDeriv [k] (psi2 n)) :=
    ((contDiff_psi2 n).coordinateDeriv [k]).continuous
  have hlim : Tendsto (fun m : ℕ ↦ coordinateDeriv [k] (psi2 n)
      ((1 + (1 : ℝ) / ((m : ℝ) + 1)) • y)) atTop (𝓝 (coordinateDeriv [k] (psi2 n) y)) :=
    (hcont.tendsto y).comp htend
  have hzero : (fun m : ℕ ↦ coordinateDeriv [k] (psi2 n)
      ((1 + (1 : ℝ) / ((m : ℝ) + 1)) • y)) = fun _ ↦ 0 := by
    ext m
    apply hgt
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith
  rw [hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

private def chi1 (n : ℕ) (k : Fin n) (y : CoordinateSpace n) : ℝ :=
  y k * coordinateDeriv [k] (psi2 n) y

private theorem contDiff_chi1 (n : ℕ) (k : Fin n) : ContDiff ℝ ∞ (chi1 n k) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.mul ((contDiff_psi2 n).coordinateDeriv [k])

private theorem chi1_eq_zero_of_le_norm (n : ℕ) (k : Fin n) {y : CoordinateSpace n}
    (hy : (1 / 8 : ℝ) ≤ ‖y‖) : chi1 n k y = 0 := by
  simp [chi1, coordinateDeriv_psi2_eq_zero_of_le_norm n k hy]

private theorem mollifier_mul_coordDeriv_eq_half_psi2 (n : ℕ) (j : Fin n)
    (y : CoordinateSpace n) :
    friedrichsMollifier n y * coordinateDeriv [j] (⇑(friedrichsMollifier n)) y =
      (1 / 2 : ℝ) * coordinateDeriv [j] (psi2 n) y := by
  have hdiff : DifferentiableAt ℝ (⇑(friedrichsMollifier n)) y :=
    ((friedrichsMollifier n).smooth'.differentiable (by simp)).differentiableAt
  have hpow : HasFDerivAt (psi2 n)
      ((2 * friedrichsMollifier n y) • fderiv ℝ (⇑(friedrichsMollifier n)) y) y := by
    change HasFDerivAt (fun z ↦ (friedrichsMollifier n z) ^ 2) _ y
    have h := hdiff.hasFDerivAt.pow 2
    convert h using 1
    ext v
    simp [nsmul_eq_mul, pow_one]
  rw [coordinateDeriv_cons, coordinateDeriv_nil, coordinateDeriv_cons, coordinateDeriv_nil,
    hpow.fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

private theorem fderiv_one_add_norm_sq_rpow_single (r : ℝ) (j : Fin n) (η : CoordinateSpace n) :
    fderiv ℝ (fun y : CoordinateSpace n ↦ (1 + ‖y‖ ^ 2) ^ r) η
        (EuclideanSpace.single j (1 : ℝ)) =
      2 * r * (η j / (1 + ‖η‖ ^ 2)) * (1 + ‖η‖ ^ 2) ^ r := by
  set e : CoordinateSpace n := EuclideanSpace.single j (1 : ℝ)
  have h1 : HasFDerivAt (fun y : CoordinateSpace n ↦ 1 + ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ η) η := by
    have hn : HasFDerivAt (fun y : CoordinateSpace n ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ η) η := by
      change HasFDerivAt (fun y : CoordinateSpace n ↦ ‖id y‖ ^ 2) _ η
      convert (hasFDerivAt_id η).norm_sq using 1
      ext v
      simp [nsmul_eq_mul]
    simpa using (hasFDerivAt_const (1 : ℝ) η).fun_add hn
  have hr : HasDerivAt (fun t : ℝ ↦ t ^ r) (r * (1 + ‖η‖ ^ 2) ^ (r - 1)) (1 + ‖η‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl (one_add_norm_sq_pos'' η).ne')
  have hcomp : HasFDerivAt (fun y : CoordinateSpace n ↦ (1 + ‖y‖ ^ 2) ^ r)
      ((r * (1 + ‖η‖ ^ 2) ^ (r - 1)) • ((2 : ℝ) • innerSL ℝ η)) η := by
    change HasFDerivAt ((fun t : ℝ ↦ t ^ r) ∘ fun y ↦ 1 + ‖y‖ ^ 2) _ η
    exact hr.comp_hasFDerivAt η h1
  rw [hcomp.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hinn : ⟪η, e⟫ = η j := by
    simp [e, EuclideanSpace.inner_single_right]
  rw [hinn, Real.rpow_sub (one_add_norm_sq_pos'' η), Real.rpow_one]
  ring

private theorem isUniformSymbol_coord_div_bracket (j : Fin n)
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol 1 1 0 a) :
    IsUniformSymbol 0 1 0 (fun p ↦ (p.2 j / (1 + ‖p.2‖ ^ 2)) • a p) := by
  have heq : (fun p : CoordinateSpace n × CoordinateSpace n ↦ (p.2 j / (1 + ‖p.2‖ ^ 2)) • a p) =
      fun p ↦ (p.2 j * (1 + ‖p.2‖ ^ 2) ^ (-1 : ℝ)) • a p := by
    ext1 p
    rw [Real.rpow_neg_one, div_eq_mul_inv]
  rw [heq]
  have hsm : ContDiff ℝ ∞ (fun ξ : CoordinateSpace n ↦ ξ j * (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.mul
      ((contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne
        fun ξ ↦ (one_add_norm_sq_pos'' ξ).ne')
  have hproj_bd : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ (_ : Unit) (ξ : CoordinateSpace n),
      ‖iteratedFDeriv ℝ i (fun y : CoordinateSpace n ↦ y j) ξ‖ ≤
        M * (1 + ‖ξ‖ ^ 2) ^ ((1 / 2 : ℝ) - (i : ℝ) / 2) := by
    intro i
    rcases i with _ | _ | k
    · refine ⟨1, zero_le_one, fun _ ξ ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, one_mul]
      have h1 : |ξ j| ≤ ‖ξ‖ := PiLp.norm_apply_le ξ j
      have h2 : ‖ξ‖ ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_sq (norm_nonneg ξ)).symm.le.trans
          (Real.sqrt_le_sqrt (by linarith : ‖ξ‖ ^ 2 ≤ 1 + ‖ξ‖ ^ 2))
      convert h1.trans h2 using 2
      norm_num
    · refine ⟨1, zero_le_one, fun _ ξ ↦ ?_⟩
      rw [← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero]
      have hf : fderiv ℝ (fun y : CoordinateSpace n ↦ y j) ξ = EuclideanSpace.proj (𝕜 := ℝ) j :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).fderiv
      rw [hf]
      have hnorm : ‖EuclideanSpace.proj (𝕜 := ℝ) j‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
          simpa using PiLp.norm_apply_le y j
      have hexp : (1 / 2 : ℝ) - ((1 : ℕ) : ℝ) / 2 = 0 := by norm_num
      rw [hexp, Real.rpow_zero, mul_one]
      exact hnorm
    · refine ⟨0, le_rfl, fun _ ξ ↦ ?_⟩
      rw [← norm_iteratedFDeriv_fderiv (n := k + 1)]
      have hf : fderiv ℝ (fun y : CoordinateSpace n ↦ y j) =
          fun _ ↦ EuclideanSpace.proj (𝕜 := ℝ) j :=
        funext fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).fderiv
      rw [hf, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
      simp
  have hinv_bd : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ (_ : Unit) (ξ : CoordinateSpace n),
      ‖iteratedFDeriv ℝ i (fun y : CoordinateSpace n ↦ (1 + ‖y‖ ^ 2) ^ (-1 : ℝ)) ξ‖ ≤
        M * (1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) - (i : ℝ) / 2) := fun i ↦ by
    obtain ⟨C, hC⟩ :=
      TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := CoordinateSpace n) (-1 : ℝ) i
    exact ⟨max C 0, le_max_right _ _, fun _ ξ ↦
      (hC ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  have hbd : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ i (fun y : CoordinateSpace n ↦ y j * (1 + ‖y‖ ^ 2) ^ (-1 : ℝ)) ξ‖ ≤
        M * (1 + ‖ξ‖ ^ 2) ^ (((-1 : ℝ) - (i : ℝ)) / 2) := fun i ↦ by
    obtain ⟨M, hM0, hM⟩ := exists_iteratedFDeriv_mul_bracket_bound (S := Unit)
      (g₁ := fun _ y ↦ y j) (g₂ := fun _ y ↦ (1 + ‖y‖ ^ 2) ^ (-1 : ℝ)) (m₁ := 1 / 2) (m₂ := -1)
      (fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)
      (fun _ ↦ (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne
        fun ξ ↦ (one_add_norm_sq_pos'' ξ).ne')
      hproj_bd hinv_bd i
    exact ⟨M, hM0, fun ξ ↦ by convert hM () ξ using 3; ring⟩
  simpa using isUniformSymbol_freq_smul (m := 1) (m₀ := -1) hsm hbd ha

private theorem integral_t1SliceTerm_eq
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha_sm : ContDiff ℝ ∞ a) (j : Fin n) (p : CoordinateSpace n × CoordinateSpace n) :
    ∫ η : CoordinateSpace n, t1SliceTerm a j η p =
      (1 / 2 : ℝ) • (
        (∫ η : CoordinateSpace n,
          ((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) *
            psi2 n ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2))) •
            ((((n : ℝ) / 2) * (η j / (1 + ‖η‖ ^ 2))) •
                coordinateDeriv [j] (fun y ↦ a (y, η)) p.1 -
              coordinateDeriv [j] (fun ξ ↦ coordinateDeriv [j] (fun y ↦ a (y, ξ)) p.1) η)) +
        ∑ k : Fin n, ∫ η : CoordinateSpace n,
          ((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) *
            chi1 n k ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2))) •
            (((1 / 2 : ℝ) * (η j / (1 + ‖η‖ ^ 2))) •
              coordinateDeriv [j] (fun y ↦ a (y, η)) p.1)) := by
  rcases p with ⟨x, ζ⟩
  set e : CoordinateSpace n := EuclideanSpace.single j (1 : ℝ)
  let θ : CoordinateSpace n → CoordinateSpace n := fun η ↦ (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - ζ)
  let A : CoordinateSpace n → V →L[ℂ] W := fun η ↦ coordinateDeriv [j] (fun y ↦ a (y, η)) x
  let w : CoordinateSpace n → ℝ := fun η ↦ (1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4)
  let ψθ : CoordinateSpace n → ℝ := fun η ↦ psi2 n (θ η)
  have hbr_sm (r : ℝ) : ContDiff ℝ ∞ (fun η : CoordinateSpace n ↦ (1 + ‖η‖ ^ 2) ^ r) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne
      fun η ↦ (one_add_norm_sq_pos'' η).ne'
  have hθ_sm : ContDiff ℝ ∞ θ := (hbr_sm (-1 / 4)).smul (contDiff_id.sub contDiff_const)
  have hψθ_sm : ContDiff ℝ ∞ ψθ := (contDiff_psi2 n).comp hθ_sm
  have hA_sm : ContDiff ℝ ∞ A :=
    (ha_sm.coordinateDeriv_fst [j]).comp (contDiff_const.prodMk contDiff_id)
  have hw_sm : ContDiff ℝ ∞ w := hbr_sm (-(n : ℝ) / 4)
  have hchain (η : CoordinateSpace n) :
      (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) * coordinateDeriv [j] (psi2 n) (θ η) =
        fderiv ℝ ψθ η e +
          ((1 / 2 : ℝ) * (η j / (1 + ‖η‖ ^ 2))) * ∑ k : Fin n, chi1 n k (θ η) := by
    have hθ_fd : fderiv ℝ θ η e =
        ((-1 / 2 : ℝ) * (η j / (1 + ‖η‖ ^ 2))) • θ η + (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • e := by
      have h1 : HasFDerivAt (fun y : CoordinateSpace n ↦ (1 + ‖y‖ ^ 2) ^ (-1 / 4 : ℝ))
          (fderiv ℝ (fun y : CoordinateSpace n ↦ (1 + ‖y‖ ^ 2) ^ (-1 / 4 : ℝ)) η) η :=
        ((hbr_sm (-1 / 4)).differentiable (by simp) η).hasFDerivAt
      have h2 : HasFDerivAt (fun y : CoordinateSpace n ↦ y - ζ)
          (ContinuousLinearMap.id ℝ (CoordinateSpace n)) η := by
        simpa using (hasFDerivAt_id η).fun_sub (hasFDerivAt_const ζ η)
      have hsm := h1.fun_smul h2
      rw [hsm.fderiv]
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        ContinuousLinearMap.id_apply]
      rw [add_comm, fderiv_one_add_norm_sq_rpow_single (-1 / 4 : ℝ) j η]
      congr 1
      simp only [θ, smul_smul]
      congr 1; ring
    have hcomp : fderiv ℝ ψθ η e = fderiv ℝ (psi2 n) (θ η) (fderiv ℝ θ η e) := by
      have hd1 : DifferentiableAt ℝ (psi2 n) (θ η) :=
        ((contDiff_psi2 n).differentiable (by simp)).differentiableAt
      have hd2 : DifferentiableAt ℝ θ η := (hθ_sm.differentiable (by simp)).differentiableAt
      rw [show ψθ = psi2 n ∘ θ from rfl, fderiv_comp η hd1 hd2, ContinuousLinearMap.comp_apply]
    have hrep : θ η = ∑ k : Fin n, (θ η k) • EuclideanSpace.single k (1 : ℝ) := by
      simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (θ η)).symm
    have hsum : fderiv ℝ (psi2 n) (θ η) (θ η) = ∑ k : Fin n, chi1 n k (θ η) := by
      conv_lhs => arg 2; rw [hrep]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul, chi1, coordinateDeriv_cons, coordinateDeriv_nil]
    rw [hcomp, hθ_fd, map_add, map_smul, hsum, map_smul, smul_eq_mul, smul_eq_mul,
      coordinateDeriv_cons, coordinateDeriv_nil]
    ring
  let H : CoordinateSpace n → V →L[ℂ] W := fun η ↦ (w η * ψθ η) • A η
  have hH_sm : ContDiff ℝ ∞ H := (hw_sm.mul hψθ_sm).smul hA_sm
  have hsupp_of (χ : CoordinateSpace n → ℝ) (hχ : ∀ y, (1 / 8 : ℝ) ≤ ‖y‖ → χ y = 0)
      (F : CoordinateSpace n → V →L[ℂ] W) :
      HasCompactSupport (fun η ↦ (w η * χ (θ η)) • F η) :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall ζ ((1 / 4 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ))) fun η hη ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      by_contra hlt
      have h0 := eq_zero_of_lt_quarter_bracket (fun _ hy ↦ hχ _ hy) (not_le.1 hlt)
      exact hη (by simp [θ, h0])
  have hH_supp : HasCompactSupport H :=
    hsupp_of (psi2 n) (fun _ hy ↦ psi2_eq_zero_of_le_norm n hy) A
  have hibp : ∫ η : CoordinateSpace n, fderiv ℝ H η e = 0 :=
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hH_sm.of_le (by simp)) hH_supp e
  have hH_fd (η : CoordinateSpace n) :
      fderiv ℝ H η e =
        (w η * fderiv ℝ ψθ η e) • A η -
          (w η * ψθ η) • ((((n : ℝ) / 2) * (η j / (1 + ‖η‖ ^ 2))) • A η -
            coordinateDeriv [j] A η) := by
    have hprod_fd : HasFDerivAt (fun y ↦ w y * ψθ y)
        (w η • fderiv ℝ ψθ η + ψθ η • fderiv ℝ w η) η :=
      ((hw_sm.differentiable (by simp) η).hasFDerivAt).fun_mul
        ((hψθ_sm.differentiable (by simp) η).hasFDerivAt)
    have hH_at : HasFDerivAt H
        ((w η * ψθ η) • fderiv ℝ A η +
          (w η • fderiv ℝ ψθ η + ψθ η • fderiv ℝ w η).smulRight (A η)) η :=
      hprod_fd.fun_smul ((hA_sm.differentiable (by simp) η).hasFDerivAt)
    rw [hH_at.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, add_smul,
      smul_sub, smul_smul]
    have hw_fd : fderiv ℝ w η e = (-(n : ℝ) / 2) * (η j / (1 + ‖η‖ ^ 2)) * w η := by
      have h := fderiv_one_add_norm_sq_rpow_single (-(n : ℝ) / 4) j η
      simpa only [w] using by linarith [h]
    rw [hw_fd, coordinateDeriv_cons, coordinateDeriv_nil]
    have hcoeff : ψθ η * (-(n : ℝ) / 2 * (η j / (1 + ‖η‖ ^ 2)) * w η) =
        -(w η * ψθ η * ((n : ℝ) / 2 * (η j / (1 + ‖η‖ ^ 2)))) := by ring
    rw [hcoeff, neg_smul]
    abel
  have hint_lhs : Integrable (fun η : CoordinateSpace n ↦
      (w η * fderiv ℝ ψθ η e) • A η) volume := by
    have hcont : Continuous fun η : CoordinateSpace n ↦ (w η * fderiv ℝ ψθ η e) • A η :=
      (hw_sm.continuous.mul
        ((hψθ_sm.continuous_fderiv (by simp)).clm_apply continuous_const)).smul hA_sm.continuous
    refine hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall ζ ((1 / 4 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ))) fun η hη ↦ ?_)
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra hlt
    have hopen : IsOpen {y : CoordinateSpace n |
        (1 / 4 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) < ‖y - ζ‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    have hev : ψθ =ᶠ[𝓝 η] 0 := Filter.eventually_of_mem (hopen.mem_nhds (not_le.1 hlt)) fun y hy ↦
      eq_zero_of_lt_quarter_bracket (fun _ h ↦ psi2_eq_zero_of_le_norm n h) hy
    exact hη (by simp [hev.fderiv_eq])
  have hint_rhs : Integrable (fun η : CoordinateSpace n ↦
      (w η * ψθ η) • ((((n : ℝ) / 2) * (η j / (1 + ‖η‖ ^ 2))) • A η -
        coordinateDeriv [j] A η)) volume := by
    have hcont : Continuous fun η : CoordinateSpace n ↦
        (w η * ψθ η) • ((((n : ℝ) / 2) * (η j / (1 + ‖η‖ ^ 2))) • A η -
          coordinateDeriv [j] A η) := by
      have hdiv : Continuous fun η : CoordinateSpace n ↦ η j / (1 + ‖η‖ ^ 2) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous).div
          (continuous_const.add (continuous_norm.pow 2)) fun η ↦ (one_add_norm_sq_pos'' η).ne'
      exact (hw_sm.continuous.mul hψθ_sm.continuous).smul
        (((continuous_const.mul hdiv).smul hA_sm.continuous).sub
          ((hA_sm.coordinateDeriv [j]).continuous))
    exact hcont.integrable_of_hasCompactSupport
      (hsupp_of (psi2 n) (fun _ hy ↦ psi2_eq_zero_of_le_norm n hy) _)
  have hibp_eq : ∫ η : CoordinateSpace n, (w η * fderiv ℝ ψθ η e) • A η =
      ∫ η : CoordinateSpace n,
        (w η * ψθ η) • ((((n : ℝ) / 2) * (η j / (1 + ‖η‖ ^ 2))) • A η -
          coordinateDeriv [j] A η) := by
    have hsub : (∫ η : CoordinateSpace n, (w η * fderiv ℝ ψθ η e) • A η) -
        (∫ η : CoordinateSpace n,
          (w η * ψθ η) • ((((n : ℝ) / 2) * (η j / (1 + ‖η‖ ^ 2))) • A η -
            coordinateDeriv [j] A η)) = 0 := by
      rw [← integral_sub hint_lhs hint_rhs]
      simpa only [← hH_fd] using hibp
    exact sub_eq_zero.1 hsub
  have hint_chi (k : Fin n) : Integrable (fun η : CoordinateSpace n ↦
      (w η * chi1 n k (θ η)) • (((1 / 2 : ℝ) * (η j / (1 + ‖η‖ ^ 2))) • A η)) volume := by
    have hdiv : Continuous fun η : CoordinateSpace n ↦ η j / (1 + ‖η‖ ^ 2) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous).div
        (continuous_const.add (continuous_norm.pow 2)) fun η ↦ (one_add_norm_sq_pos'' η).ne'
    have hcont : Continuous fun η : CoordinateSpace n ↦
        (w η * chi1 n k (θ η)) • (((1 / 2 : ℝ) * (η j / (1 + ‖η‖ ^ 2))) • A η) :=
      (hw_sm.continuous.mul ((contDiff_chi1 n k).continuous.comp hθ_sm.continuous)).smul
        ((continuous_const.mul hdiv).smul hA_sm.continuous)
    exact hcont.integrable_of_hasCompactSupport
      (hsupp_of (chi1 n k) (fun _ hy ↦ chi1_eq_zero_of_le_norm n k hy) _)
  have hpt : (fun η : CoordinateSpace n ↦ t1SliceTerm a j η (x, ζ)) =
      fun η ↦ (1 / 2 : ℝ) • ((w η * fderiv ℝ ψθ η e) • A η +
        ∑ k : Fin n, (w η * chi1 n k (θ η)) • (((1 / 2 : ℝ) * (η j / (1 + ‖η‖ ^ 2))) • A η)) := by
    ext1 η
    rw [t1SliceTerm_def, mollifier_mul_coordDeriv_eq_half_psi2]
    change (w η * (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) *
        ((1 / 2 : ℝ) * coordinateDeriv [j] (psi2 n) (θ η))) • A η = _
    have h1 : w η * (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) *
        ((1 / 2 : ℝ) * coordinateDeriv [j] (psi2 n) (θ η)) =
        (1 / 2 : ℝ) * (w η * ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) *
          coordinateDeriv [j] (psi2 n) (θ η))) := by ring
    rw [h1, hchain η, mul_add, mul_smul, add_smul]
    congr 1; congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]; congr 1; ring
  rw [hpt, integral_smul,
    integral_add hint_lhs (integrable_finsetSum Finset.univ fun k _ ↦ hint_chi k),
    hibp_eq, integral_finsetSum Finset.univ fun k _ ↦ hint_chi k]

/-- Each first-order spatial Taylor term `∫ η, t1SliceTerm a j η p` belongs to `S⁰_{0,0}`. -/
private theorem isUniformSymbol_t1_term [CompleteSpace W]
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol 1 1 0 a) (j : Fin n) :
    IsUniformSymbol 0 0 0 (fun p ↦ ∫ η : CoordinateSpace n, t1SliceTerm a j η p) := by
  obtain ⟨ha_sm, _⟩ := isUniformSymbol_iff.1 ha
  have heq : (fun p : CoordinateSpace n × CoordinateSpace n ↦
        ∫ η : CoordinateSpace n, t1SliceTerm a j η p) =
      fun p ↦ (1 / 2 : ℝ) • (
        (∫ η : CoordinateSpace n,
          ((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) *
            psi2 n ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2))) •
            ((((n : ℝ) / 2) * (η j / (1 + ‖η‖ ^ 2))) •
                coordinateDeriv [j] (fun y ↦ a (y, η)) p.1 -
              coordinateDeriv [j] (fun ξ ↦ coordinateDeriv [j] (fun y ↦ a (y, ξ)) p.1) η)) +
        ∑ k : Fin n, ∫ η : CoordinateSpace n,
          ((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) *
            chi1 n k ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2))) •
            (((1 / 2 : ℝ) * (η j / (1 + ‖η‖ ^ 2))) •
              coordinateDeriv [j] (fun y ↦ a (y, η)) p.1)) := by
    ext1 p; exact integral_t1SliceTerm_eq ha_sm j p
  rw [heq]
  have ha_xj : IsUniformSymbol 1 1 0 (fun p ↦ coordinateDeriv [j] (fun y ↦ a (y, p.2)) p.1) :=
    isUniformSymbol_coord_deriv_fst ha [j]
  have ha_xξ : IsUniformSymbol 0 1 0
      (fun p ↦ coordinateDeriv [j] (fun ξ ↦ coordinateDeriv [j] (fun y ↦ a (y, ξ)) p.1) p.2) := by
    simpa using isUniformSymbol_coord_deriv_snd ha_xj [j]
  have hdiv_xj : IsUniformSymbol 0 1 0
      (fun p ↦ (p.2 j / (1 + ‖p.2‖ ^ 2)) • coordinateDeriv [j] (fun y ↦ a (y, p.2)) p.1) :=
    isUniformSymbol_coord_div_bracket j ha_xj
  have hbA : IsUniformSymbol 0 1 0 (fun p ↦
      (((n : ℝ) / 2) * (p.2 j / (1 + ‖p.2‖ ^ 2))) • coordinateDeriv [j] (fun y ↦ a (y, p.2)) p.1 -
        coordinateDeriv [j] (fun ξ ↦ coordinateDeriv [j] (fun y ↦ a (y, ξ)) p.1) p.2) := by
    have h1 : IsUniformSymbol 0 1 0 (fun p ↦
        (((n : ℝ) / 2) * (p.2 j / (1 + ‖p.2‖ ^ 2))) •
          coordinateDeriv [j] (fun y ↦ a (y, p.2)) p.1) := by
      have hs : (fun p : CoordinateSpace n × CoordinateSpace n ↦
            (((n : ℝ) / 2) * (p.2 j / (1 + ‖p.2‖ ^ 2))) •
              coordinateDeriv [j] (fun y ↦ a (y, p.2)) p.1) =
          fun p ↦ (((n : ℝ) / 2 : ℝ) : ℂ) •
            ((p.2 j / (1 + ‖p.2‖ ^ 2)) • coordinateDeriv [j] (fun y ↦ a (y, p.2)) p.1) := by
        ext1 p; rw [Complex.coe_smul, smul_smul]
      rw [hs]; exact hdiv_xj.smul _
    exact h1.sub ha_xξ
  have hbB : IsUniformSymbol 0 1 0 (fun p ↦
      ((1 / 2 : ℝ) * (p.2 j / (1 + ‖p.2‖ ^ 2))) •
        coordinateDeriv [j] (fun y ↦ a (y, p.2)) p.1) := by
    have hs : (fun p : CoordinateSpace n × CoordinateSpace n ↦
          ((1 / 2 : ℝ) * (p.2 j / (1 + ‖p.2‖ ^ 2))) •
            coordinateDeriv [j] (fun y ↦ a (y, p.2)) p.1) =
        fun p ↦ ((1 / 2 : ℝ) : ℂ) •
          ((p.2 j / (1 + ‖p.2‖ ^ 2)) • coordinateDeriv [j] (fun y ↦ a (y, p.2)) p.1) := by
      ext1 p; rw [Complex.coe_smul, smul_smul]
    rw [hs]; exact hdiv_xj.smul _
  have hA : IsUniformSymbol 0 0 0 (fun p ↦ ∫ η : CoordinateSpace n,
      ((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) *
        psi2 n ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2))) •
        ((((n : ℝ) / 2) * (η j / (1 + ‖η‖ ^ 2))) • coordinateDeriv [j] (fun y ↦ a (y, η)) p.1 -
          coordinateDeriv [j] (fun ξ ↦ coordinateDeriv [j] (fun y ↦ a (y, ξ)) p.1) η)) :=
    isUniformSymbol_zero_zero_zero_friedrichsAvg (contDiff_psi2 n)
      (fun _ hy ↦ psi2_eq_zero_of_le_norm n hy) hbA
  have hB : IsUniformSymbol 0 0 0 (fun p ↦ ∑ k : Fin n, ∫ η : CoordinateSpace n,
      ((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) *
        chi1 n k ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2))) •
        (((1 / 2 : ℝ) * (η j / (1 + ‖η‖ ^ 2))) •
          coordinateDeriv [j] (fun y ↦ a (y, η)) p.1)) :=
    isUniformSymbol_finset_sum Finset.univ _ fun k _ ↦
      isUniformSymbol_zero_zero_zero_friedrichsAvg (contDiff_chi1 n k)
        (fun _ hy ↦ chi1_eq_zero_of_le_norm n k hy) hbB
  have hcomb := hA.add hB
  have hs : (fun p : CoordinateSpace n × CoordinateSpace n ↦ (1 / 2 : ℝ) • (
      (∫ η : CoordinateSpace n,
        ((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) *
          psi2 n ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2))) •
          ((((n : ℝ) / 2) * (η j / (1 + ‖η‖ ^ 2))) • coordinateDeriv [j] (fun y ↦ a (y, η)) p.1 -
            coordinateDeriv [j] (fun ξ ↦ coordinateDeriv [j] (fun y ↦ a (y, ξ)) p.1) η)) +
      ∑ k : Fin n, ∫ η : CoordinateSpace n,
        ((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) *
          chi1 n k ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2))) •
          (((1 / 2 : ℝ) * (η j / (1 + ‖η‖ ^ 2))) •
            coordinateDeriv [j] (fun y ↦ a (y, η)) p.1))) =
      fun p ↦ ((1 / 2 : ℝ) : ℂ) • (
        (∫ η : CoordinateSpace n,
          ((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) *
            psi2 n ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2))) •
            ((((n : ℝ) / 2) * (η j / (1 + ‖η‖ ^ 2))) •
                coordinateDeriv [j] (fun y ↦ a (y, η)) p.1 -
              coordinateDeriv [j] (fun ξ ↦ coordinateDeriv [j] (fun y ↦ a (y, ξ)) p.1) η)) +
        ∑ k : Fin n, ∫ η : CoordinateSpace n,
          ((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) *
            chi1 n k ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2))) •
            (((1 / 2 : ℝ) * (η j / (1 + ‖η‖ ^ 2))) •
              coordinateDeriv [j] (fun y ↦ a (y, η)) p.1)) := by
    ext1 p; rw [Complex.coe_smul]
  rw [hs]
  exact hcomb.smul _

end Term1Remainder

section Term2Remainder

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

private def phiT2 (n : ℕ) (q : CoordinateSpace n × ℝ) : ℝ :=
  q.2 ^ (-(n : ℝ) / 4) * friedrichsMollifier n (q.2 ^ (-1 / 4 : ℝ) • q.1)

private theorem contDiffOn_phiT2 (n : ℕ) :
    ContDiffOn ℝ ∞ (phiT2 n) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  have hp1 : ContDiffOn ℝ ∞ (fun q : CoordinateSpace n × ℝ ↦ q.2 ^ (-(n : ℝ) / 4))
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    contDiffOn_snd.rpow_const_of_ne fun q hq ↦ (Set.mem_Ioi.1 hq.2).ne'
  have hp2 : ContDiffOn ℝ ∞ (fun q : CoordinateSpace n × ℝ ↦ q.2 ^ (-1 / 4 : ℝ))
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    contDiffOn_snd.rpow_const_of_ne fun q hq ↦ (Set.mem_Ioi.1 hq.2).ne'
  exact hp1.mul ((friedrichsMollifier n).smooth'.comp_contDiffOn (hp2.smul contDiffOn_fst))

private def t2Phase (u w : CoordinateSpace n) (ζ : CoordinateSpace n) : ℝ :=
  2 * π * ⟪friedrichsRatio u 1 ζ ^ (-1 / 4 : ℝ) • u, w⟫

private def t2Weight (n : ℕ) (u w : CoordinateSpace n) (ζ : CoordinateSpace n) : ℂ :=
  ((phiT2 n (u, friedrichsRatio u 1 ζ) : ℝ) : ℂ) *
    Complex.exp ((t2Phase u w ζ : ℂ) * Complex.I)

private def t2Shift (u w : CoordinateSpace n) (t : ℝ) (ζ : CoordinateSpace n) :
    CoordinateSpace n :=
  (-(t * (friedrichsRatio u 1 ζ ^ (-1 / 4 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (-1 / 4 : ℝ)))) • w

private def t2Kernel (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (j k : Fin n) (q : (CoordinateSpace n × CoordinateSpace n) × ℝ)
    (p : CoordinateSpace n × CoordinateSpace n) : V →L[ℂ] W :=
  (((1 - q.2 : ℝ) : ℂ) * (((q.1.2 j * q.1.2 k : ℝ) : ℂ) * friedrichsKernel n q.1.2)) •
    (t2Weight n q.1.1 q.1.2 p.2 •
      a2Symbol a j k (p.1 + t2Shift q.1.1 q.1.2 q.2 p.2, friedrichsShift q.1.1 1 p.2))

private theorem contDiff_t2Kernel_joint
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha_sm : ContDiff ℝ ∞ a) (j k : Fin n) :
    ContDiff ℝ ∞ (fun q : ((CoordinateSpace n × CoordinateSpace n) × ℝ) ×
        (CoordinateSpace n × CoordinateSpace n) ↦ t2Kernel a j k q.1 q.2) := by
  let Q := ((CoordinateSpace n × CoordinateSpace n) × ℝ) × (CoordinateSpace n × CoordinateSpace n)
  have hu : ContDiff ℝ ∞ (fun q : Q ↦ q.1.1.1) :=
    contDiff_fst.comp (contDiff_fst.comp contDiff_fst)
  have hw : ContDiff ℝ ∞ (fun q : Q ↦ q.1.1.2) :=
    contDiff_snd.comp (contDiff_fst.comp contDiff_fst)
  have ht : ContDiff ℝ ∞ (fun q : Q ↦ q.1.2) := contDiff_snd.comp contDiff_fst
  have hx : ContDiff ℝ ∞ (fun q : Q ↦ q.2.1) := contDiff_fst.comp contDiff_snd
  have hζ : ContDiff ℝ ∞ (fun q : Q ↦ q.2.2) := contDiff_snd.comp contDiff_snd
  have hD : ContDiff ℝ ∞ (fun q : Q ↦ friedrichsRatio q.1.1.1 1 q.2.2) :=
    contDiff_friedrichsRatio_joint.comp ((hu.prodMk contDiff_const).prodMk hζ)
  have hsh : ContDiff ℝ ∞ (fun q : Q ↦ friedrichsShift q.1.1.1 1 q.2.2) :=
    contDiff_friedrichsShift_joint.comp ((hu.prodMk contDiff_const).prodMk hζ)
  have hDpow : ContDiff ℝ ∞ (fun q : Q ↦ friedrichsRatio q.1.1.1 1 q.2.2 ^ (-1 / 4 : ℝ)) :=
    hD.rpow_const_of_ne fun q ↦ (friedrichsRatio_pos q.1.1.1 1 q.2.2).ne'
  have hbr : ContDiff ℝ ∞ (fun q : Q ↦ (1 + ‖q.2.2‖ ^ 2) ^ (-1 / 4 : ℝ)) :=
    (contDiff_const.add ((contDiff_norm_sq ℝ).comp hζ)).rpow_const_of_ne
      fun q ↦ (one_add_norm_sq_pos'' q.2.2).ne'
  have hphi : ContDiff ℝ ∞ (fun q : Q ↦ phiT2 n (q.1.1.1, friedrichsRatio q.1.1.1 1 q.2.2)) :=
    (contDiffOn_phiT2 n).comp_contDiff (hu.prodMk hD)
      fun q ↦ ⟨trivial, Set.mem_Ioi.2 (friedrichsRatio_pos q.1.1.1 1 q.2.2)⟩
  have hph : ContDiff ℝ ∞ (fun q : Q ↦ t2Phase q.1.1.1 q.1.1.2 q.2.2) :=
    contDiff_const.mul ((hDpow.smul hu).inner ℝ hw)
  have hW : ContDiff ℝ ∞ (fun q : Q ↦ t2Weight n q.1.1.1 q.1.1.2 q.2.2) :=
    (Complex.ofRealCLM.contDiff.comp hphi).mul
      (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hph).mul contDiff_const))
  have hτ : ContDiff ℝ ∞ (fun q : Q ↦ t2Shift q.1.1.1 q.1.1.2 q.1.2 q.2.2) :=
    ((ht.mul (hDpow.mul hbr)).neg).smul hw
  have ha2_sm : ContDiff ℝ ∞ (a2Symbol a j k) := by
    have hbr2 : ContDiff ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦
        (1 + ‖p.2‖ ^ 2) ^ (-1 / 2 : ℝ)) :=
      (contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd)).rpow_const_of_ne
        fun p ↦ (one_add_norm_sq_pos'' p.2).ne'
    have heq : a2Symbol a j k = fun p ↦
        (1 + ‖p.2‖ ^ 2) ^ (-1 / 2 : ℝ) • coordinateDeriv [k, j] (fun y ↦ a (y, p.2)) p.1 := by
      ext1 p; exact a2Symbol_def a j k p
    rw [heq]
    exact hbr2.smul (ha_sm.coordinateDeriv_fst [k, j])
  have hc : ContDiff ℝ ∞ (fun q : Q ↦
      ((1 - q.1.2 : ℝ) : ℂ) * (((q.1.1.2 j * q.1.1.2 k : ℝ) : ℂ) * friedrichsKernel n q.1.1.2)) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub ht)).mul
      ((Complex.ofRealCLM.contDiff.comp
        (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hw).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hw))).mul
        ((friedrichsKernel n).smooth'.comp hw))
  exact hc.smul (hW.smul (ha2_sm.comp ((hx.add hτ).prodMk hsh)))

private theorem t2_eq_integral_t2Kernel
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol 1 1 0 a) (j k : Fin n) (p : CoordinateSpace n × CoordinateSpace n) :
    ∫ η : CoordinateSpace n, t2SliceTerm a j k η p =
      ∫ q, t2Kernel a j k q p ∂(((volume.restrict (Metric.closedBall (0 : CoordinateSpace n)
        (1 / 4))).prod volume).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
  rcases p with ⟨x, ζ⟩
  obtain ⟨ha_sm, _⟩ := isUniformSymbol_iff.1 ha
  have ha2 := a2Symbol_isUniformSymbol ha j k
  obtain ⟨_, ha2_bd⟩ := isUniformSymbol_iff.1 ha2
  obtain ⟨C2, hC20, hC2⟩ := ha2_bd [] []
  have hC2' : ∀ y η' : CoordinateSpace n, ‖a2Symbol a j k (y, η')‖ ≤ C2 := fun y η' ↦ by
    simpa [mixedDeriv_nil_nil] using hC2 y η'
  let B : Set (CoordinateSpace n) := Metric.closedBall (0 : CoordinateSpace n) (1 / 4)
  let I : Set ℝ := Set.Ioc (0 : ℝ) 1
  let μ₁ : Measure (CoordinateSpace n × CoordinateSpace n) := (volume.restrict B).prod volume
  let μ₂ : Measure ((CoordinateSpace n × CoordinateSpace n) × ℝ) := μ₁.prod (volume.restrict I)
  obtain ⟨Mφ, hMφ0, hMφ⟩ := exists_iteratedFDeriv_comp_friedrichsRatio_le (contDiffOn_phiT2 n) 0
  have hphi_le : ∀ u ∈ B, |phiT2 n (u, friedrichsRatio u 1 ζ)| ≤ Mφ := by
    intro u hu
    have hu' : ‖u‖ ≤ 1 / 4 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hu
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hMφ u 1 hu' (by norm_num) ζ
  have hint_ker2 : Integrable (fun w : CoordinateSpace n ↦
      ‖w‖ ^ 2 * ‖friedrichsKernel n w‖) volume := by
    simpa [norm_iteratedFDeriv_zero] using
      (friedrichsKernel n).integrable_pow_mul_norm_iteratedFDeriv (μ := volume) 2 0
  have hint_dom : Integrable (fun q : (CoordinateSpace n × CoordinateSpace n) × ℝ ↦
      (Mφ * C2) * (‖q.1.2‖ ^ 2 * ‖friedrichsKernel n q.1.2‖)) μ₂ := by
    have h1 : Integrable (fun uw : CoordinateSpace n × CoordinateSpace n ↦
        (1 : ℝ) * (‖uw.2‖ ^ 2 * ‖friedrichsKernel n uw.2‖)) μ₁ :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).mul_prod hint_ker2
    have h2 : Integrable (fun q : (CoordinateSpace n × CoordinateSpace n) × ℝ ↦
        ((1 : ℝ) * (‖q.1.2‖ ^ 2 * ‖friedrichsKernel n q.1.2‖)) * (1 : ℝ)) μ₂ :=
      h1.mul_prod (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    simpa [one_mul, mul_one] using h2.const_mul (Mφ * C2)
  have hprod2 : μ₂ = ((volume.prod volume).prod volume).restrict ((B ×ˢ Set.univ) ×ˢ I) := by
    rw [show μ₂ = ((volume.restrict B).prod (volume.restrict Set.univ)).prod (volume.restrict I) by
        simp [μ₂, μ₁],
      Measure.prod_restrict, Measure.prod_restrict]
  have hK_int : Integrable (fun q : (CoordinateSpace n × CoordinateSpace n) × ℝ ↦
      t2Kernel a j k q (x, ζ)) μ₂ := by
    have hcont : Continuous fun q : (CoordinateSpace n × CoordinateSpace n) × ℝ ↦
        t2Kernel a j k q (x, ζ) :=
      (contDiff_t2Kernel_joint ha_sm j k).continuous.comp (continuous_id.prodMk continuous_const)
    have hae : ∀ᵐ q ∂μ₂, q.1.1 ∈ B ∧ q.2 ∈ I := by
      rw [hprod2]
      exact (ae_restrict_mem ((measurableSet_closedBall.prod MeasurableSet.univ).prod
        measurableSet_Ioc)).mono fun q hq ↦ ⟨hq.1.1, hq.2⟩
    refine hint_dom.mono' hcont.aestronglyMeasurable (hae.mono fun q hq ↦ ?_)
    rcases q with ⟨⟨u, w⟩, t⟩
    rcases hq with ⟨hu, ht⟩
    rw [t2Kernel, norm_smul, norm_smul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have hW_norm : ‖t2Weight n u w ζ‖ ≤ Mφ := by
      rw [t2Weight, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I,
        mul_one]
      exact hphi_le u hu
    have h1t : |1 - t| ≤ 1 := by
      rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
    have hwj : |w j| ≤ ‖w‖ := PiLp.norm_apply_le w j
    have hwk : |w k| ≤ ‖w‖ := PiLp.norm_apply_le w k
    have ha2_le := hC2' (x + t2Shift u w t ζ) (friedrichsShift u 1 ζ)
    calc |1 - t| * (|w j| * |w k| * ‖friedrichsKernel n w‖) *
            (‖t2Weight n u w ζ‖ * ‖a2Symbol a j k (x + t2Shift u w t ζ, friedrichsShift u 1 ζ)‖)
        ≤ 1 * (‖w‖ * ‖w‖ * ‖friedrichsKernel n w‖) * (Mφ * C2) := by gcongr
      _ = Mφ * C2 * (‖w‖ ^ 2 * ‖friedrichsKernel n w‖) := by ring
  have hcov : ∫ η : CoordinateSpace n, t2SliceTerm a j k η (x, ζ) =
      ∫ u in B, phiT2 n (u, friedrichsRatio u 1 ζ) •
        ∫ w : CoordinateSpace n,
          (𝐞 ⟪friedrichsRatio u 1 ζ ^ (-1 / 4 : ℝ) • u, w⟫ •
            (((w j * w k : ℝ) : ℂ) * friedrichsKernel n w)) •
            ∫ t in I, (1 - t) • a2Symbol a j k
              (x + t2Shift u w t ζ, friedrichsShift u 1 ζ) := by
    have h := integral_friedrichsCov (χ := friedrichsMollifier n)
      (fun _ hθ ↦ friedrichsMollifier_eq_zero_of_le_norm n hθ)
      (fun η ↦ ∫ w : CoordinateSpace n,
        (𝐞 ⟪(1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - ζ), w⟫ •
          (((w j * w k : ℝ) : ℂ) * friedrichsKernel n w)) •
          ∫ t in I, (1 - t) • a2Symbol a j k
            (x - (t * (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ)) • w, η)) ζ
    have hlhs : (fun η : CoordinateSpace n ↦ t2SliceTerm a j k η (x, ζ)) =
        fun η ↦ ((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) *
          friedrichsMollifier n ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - ζ))) •
            ∫ w : CoordinateSpace n,
              (𝐞 ⟪(1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - ζ), w⟫ •
                (((w j * w k : ℝ) : ℂ) * friedrichsKernel n w)) •
                ∫ t in I, (1 - t) • a2Symbol a j k
                  (x - (t * (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ)) • w, η) := by
      ext1 η; exact t2SliceTerm_def a j k η (x, ζ)
    rw [hlhs, h]
    refine setIntegral_congr_fun measurableSet_closedBall fun u _ ↦ ?_
    have hbr_eq : (1 + ‖friedrichsShift u 1 ζ‖ ^ 2) ^ (-1 / 4 : ℝ) =
        friedrichsRatio u 1 ζ ^ (-1 / 4 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (-1 / 4 : ℝ) := by
      have hmul : 1 + ‖friedrichsShift u 1 ζ‖ ^ 2 = friedrichsRatio u 1 ζ * (1 + ‖ζ‖ ^ 2) := by
        rw [friedrichsRatio_def, div_mul_cancel₀ _ (one_add_norm_sq_pos'' ζ).ne']
      rw [hmul, Real.mul_rpow (friedrichsRatio_pos u 1 ζ).le (one_add_norm_sq_pos'' ζ).le]
    have hθ_eq : (1 + ‖friedrichsShift u 1 ζ‖ ^ 2) ^ (-1 / 4 : ℝ) •
        (friedrichsShift u 1 ζ - ζ) = friedrichsRatio u 1 ζ ^ (-1 / 4 : ℝ) • u := by
      rw [hbr_eq, friedrichsShift_def, one_mul, add_sub_cancel_left, smul_smul, mul_assoc,
        ← Real.rpow_add (one_add_norm_sq_pos'' ζ)]
      norm_num
    simp_rw [hθ_eq, hbr_eq]
    dsimp only [phiT2]
    congr 1
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    congr 1
    simp only [t2Shift, sub_eq_add_neg, neg_smul]
  have hpush : ∀ u : CoordinateSpace n,
      phiT2 n (u, friedrichsRatio u 1 ζ) •
        ∫ w : CoordinateSpace n,
          (𝐞 ⟪friedrichsRatio u 1 ζ ^ (-1 / 4 : ℝ) • u, w⟫ •
            (((w j * w k : ℝ) : ℂ) * friedrichsKernel n w)) •
            ∫ t in I, (1 - t) • a2Symbol a j k
              (x + t2Shift u w t ζ, friedrichsShift u 1 ζ) =
      ∫ w : CoordinateSpace n, ∫ t in I, t2Kernel a j k ((u, w), t) (x, ζ) := by
    intro u
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only
    rw [← integral_smul, ← integral_smul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [t2Kernel, t2Weight, t2Phase]
    rw [← Complex.coe_smul (phiT2 n (u, friedrichsRatio u 1 ζ)),
      ← Complex.coe_smul (1 - t), smul_smul, smul_smul, smul_smul, Circle.smul_def, smul_eq_mul,
      Real.fourierChar_apply]
    congr 1; ring
  rw [hcov, integral_congr_ae (.of_forall fun u ↦ hpush u),
    integral_prod (fun q ↦ t2Kernel a j k q (x, ζ)) hK_int,
    integral_prod (fun uw ↦ ∫ t in I, t2Kernel a j k (uw, t) (x, ζ)) hK_int.integral_prod_left]

private theorem exists_mixedDeriv_t2Kernel_bound
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol 1 1 0 a) (j k : Fin n) (α β : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u w : CoordinateSpace n) (t : ℝ), ‖u‖ ≤ 1 / 4 → t ∈ Set.Ioc (0 : ℝ) 1 →
      ∀ x ζ : CoordinateSpace n,
        ‖mixedDeriv α β (t2Kernel a j k ((u, w), t)) x ζ‖ ≤
          C * ((1 + ‖w‖) ^ β.length * (‖w‖ ^ 2 * ‖friedrichsKernel n w‖)) := by
  let S : Type := {q : (CoordinateSpace n × CoordinateSpace n) × ℝ //
    ‖q.1.1‖ ≤ 1 / 4 ∧ q.2 ∈ Set.Ioc (0 : ℝ) 1}
  let Wt : S → ℝ := fun q ↦ 1 + ‖q.1.1.2‖
  have hWt : ∀ q : S, 1 ≤ Wt q := fun q ↦ by simp [Wt, norm_nonneg]
  have hbr_sm (r : ℝ) : ContDiff ℝ ∞ (fun y : CoordinateSpace n ↦ (1 + ‖y‖ ^ 2) ^ r) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne
      fun y ↦ (one_add_norm_sq_pos'' y).ne'
  have hDpow_sm (u : CoordinateSpace n) :
      ContDiff ℝ ∞ (fun ζ : CoordinateSpace n ↦ friedrichsRatio u 1 ζ ^ (-1 / 4 : ℝ)) :=
    (contDiff_friedrichsRatio u 1).rpow_const_of_ne fun ζ ↦ (friedrichsRatio_pos u 1 ζ).ne'
  have hDpow_bd : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ (q : S) (ζ : CoordinateSpace n),
      ‖iteratedFDeriv ℝ i (fun y ↦ friedrichsRatio q.1.1.1 1 y ^ (-1 / 4 : ℝ)) ζ‖ ≤
        M * (1 + ‖ζ‖ ^ 2) ^ (0 - (i : ℝ) / 2) := fun i ↦ by
    have hΦ : ContDiffOn ℝ ∞ (fun p : CoordinateSpace n × ℝ ↦ p.2 ^ (-1 / 4 : ℝ))
        (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
      contDiffOn_snd.rpow_const_of_ne fun p hp ↦ (Set.mem_Ioi.1 hp.2).ne'
    obtain ⟨M, hM0, hM⟩ := exists_iteratedFDeriv_comp_friedrichsRatio_le hΦ i
    exact ⟨M, hM0, fun q ζ ↦ by convert hM q.1.1.1 1 q.2.1 (by norm_num) ζ using 3; ring⟩
  have hphase_sm (q : S) : ContDiff ℝ ∞ (t2Phase q.1.1.1 q.1.1.2) :=
    contDiff_const.mul (((hDpow_sm q.1.1.1).smul contDiff_const).inner ℝ contDiff_const)
  have hphase_bd : ∀ i : ℕ, 1 ≤ i → ∃ M : ℝ, 0 ≤ M ∧ ∀ (q : S) (ζ : CoordinateSpace n),
      ‖iteratedFDeriv ℝ i (t2Phase q.1.1.1 q.1.1.2) ζ‖ ≤ M * Wt q := fun i _ ↦ by
    obtain ⟨M, hM0, hM⟩ := hDpow_bd i
    refine ⟨2 * π * M, by positivity, fun q ζ ↦ ?_⟩
    have hfun : t2Phase q.1.1.1 q.1.1.2 =
        (2 * π * ⟪q.1.1.1, q.1.1.2⟫) • fun y ↦ friedrichsRatio q.1.1.1 1 y ^ (-1 / 4 : ℝ) := by
      ext y; simp [t2Phase, inner_smul_left]; ring
    rw [hfun, iteratedFDeriv_const_smul_apply ((hDpow_sm q.1.1.1).contDiffAt.of_le (by simp)),
      norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    have hinn : |⟪q.1.1.1, q.1.1.2⟫| ≤ Wt q := by
      calc |⟪q.1.1.1, q.1.1.2⟫| ≤ ‖q.1.1.1‖ * ‖q.1.1.2‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * ‖q.1.1.2‖ :=
          mul_le_mul_of_nonneg_right (q.2.1.trans (by norm_num)) (norm_nonneg _)
        _ ≤ 1 + ‖q.1.1.2‖ := by linarith
    have hrp : (1 + ‖ζ‖ ^ 2) ^ (0 - (i : ℝ) / 2) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ 1 + ‖ζ‖ ^ 2 := by nlinarith [sq_nonneg ‖ζ‖]
      simpa using Real.rpow_le_rpow_of_exponent_le h1
        (by linarith [Nat.cast_nonneg (α := ℝ) i] : 0 - (i : ℝ) / 2 ≤ 0)
    have hMi : ‖iteratedFDeriv ℝ i (fun y ↦ friedrichsRatio q.1.1.1 1 y ^ (-1 / 4 : ℝ)) ζ‖ ≤ M :=
      (hM q ζ).trans (mul_le_of_le_one_right hM0 hrp)
    calc 2 * π * |⟪q.1.1.1, q.1.1.2⟫| *
            ‖iteratedFDeriv ℝ i (fun y ↦ friedrichsRatio q.1.1.1 1 y ^ (-1 / 4 : ℝ)) ζ‖
        ≤ 2 * π * Wt q * M := by gcongr
      _ = 2 * π * M * Wt q := by ring
  have hexp_bd (i : ℕ) := exists_iteratedFDeriv_cexp_imag_bound hWt hphase_sm hphase_bd i
  choose Cexp hCexp0 hCexp using hexp_bd
  have hphi_sm (u : CoordinateSpace n) :
      ContDiff ℝ ∞ (fun ζ : CoordinateSpace n ↦ (phiT2 n (u, friedrichsRatio u 1 ζ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiffOn_phiT2 n).comp_contDiff
      (contDiff_const.prodMk (contDiff_friedrichsRatio u 1))
      fun ζ ↦ ⟨trivial, Set.mem_Ioi.2 (friedrichsRatio_pos u 1 ζ)⟩)
  have hphi_bd : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ (q : S) (ζ : CoordinateSpace n),
      ‖iteratedFDeriv ℝ i
        (fun y ↦ (phiT2 n (q.1.1.1, friedrichsRatio q.1.1.1 1 y) : ℂ)) ζ‖ ≤ M := by
    intro i
    obtain ⟨M, hM0, hM⟩ := exists_iteratedFDeriv_comp_friedrichsRatio_le (contDiffOn_phiT2 n) i
    refine ⟨M, hM0, fun q ζ ↦ ?_⟩
    have hsm : ContDiff ℝ ∞ (fun y ↦ phiT2 n (q.1.1.1, friedrichsRatio q.1.1.1 1 y)) :=
      (contDiffOn_phiT2 n).comp_contDiff
        (contDiff_const.prodMk (contDiff_friedrichsRatio q.1.1.1 1))
        fun y ↦ ⟨trivial, Set.mem_Ioi.2 (friedrichsRatio_pos q.1.1.1 1 y)⟩
    have hclm := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left (n := i) (x := ζ)
      hsm.contDiffAt (by simp)
    have hofR : ‖Complex.ofRealCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp
    have h1 : (1 : ℝ) ≤ 1 + ‖ζ‖ ^ 2 := by nlinarith [sq_nonneg ‖ζ‖]
    have hrp : (1 + ‖ζ‖ ^ 2) ^ (-(i : ℝ) / 2) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le h1
        (by linarith [Nat.cast_nonneg (α := ℝ) i] : -(i : ℝ) / 2 ≤ 0)
    exact (hclm.trans (mul_le_of_le_one_left (norm_nonneg _) hofR)).trans
      ((hM q.1.1.1 1 q.2.1 (by norm_num) ζ).trans (mul_le_of_le_one_right hM0 hrp))
  choose Mphi hMphi0 hMphi using hphi_bd
  have hW_bd : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : S) (ζ : CoordinateSpace n),
      ‖iteratedFDeriv ℝ i (t2Weight n q.1.1.1 q.1.1.2) ζ‖ ≤ C * Wt q ^ i := by
    intro i
    refine ⟨∑ m ∈ Finset.range (i + 1), (i.choose m : ℝ) * Mphi m * Cexp (i - m),
      Finset.sum_nonneg fun m _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hMphi0 m)) (hCexp0 _),
      fun q ζ ↦ ?_⟩
    have hexp_sm : ContDiff ℝ ∞
        (fun y ↦ Complex.exp ((t2Phase q.1.1.1 q.1.1.2 y : ℂ) * Complex.I)) :=
      Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp (hphase_sm q)).mul contDiff_const)
    refine (norm_iteratedFDeriv_mul_le (hphi_sm q.1.1.1) hexp_sm ζ (by simp)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hWpow : Wt q ^ (i - m) ≤ Wt q ^ i := pow_le_pow_right₀ (hWt q) (Nat.sub_le i m)
    have h1 := hMphi m q ζ
    have h2 := (hCexp (i - m) q ζ).trans (mul_le_mul_of_nonneg_left hWpow (hCexp0 _))
    have hMpm : 0 ≤ Mphi m := hMphi0 m
    have hCem : 0 ≤ Cexp (i - m) := hCexp0 (i - m)
    calc (i.choose m : ℝ) *
            ‖iteratedFDeriv ℝ m
              (fun y ↦ (phiT2 n (q.1.1.1, friedrichsRatio q.1.1.1 1 y) : ℂ)) ζ‖ *
            ‖iteratedFDeriv ℝ (i - m)
              (fun y ↦ Complex.exp ((t2Phase q.1.1.1 q.1.1.2 y : ℂ) * Complex.I)) ζ‖
        ≤ (i.choose m : ℝ) * Mphi m * (Cexp (i - m) * Wt q ^ i) := by gcongr
      _ = (i.choose m : ℝ) * Mphi m * Cexp (i - m) * Wt q ^ i := by ring
  choose CW hCW0 hCW using hW_bd
  have hτ_sm (q : S) : ContDiff ℝ ∞ (t2Shift q.1.1.1 q.1.1.2 q.1.2) :=
    ((contDiff_const.mul ((hDpow_sm q.1.1.1).mul (hbr_sm (-1 / 4)))).neg).smul contDiff_const
  have hτ_bd : ∀ i : ℕ, 1 ≤ i → ∃ M : ℝ, 0 ≤ M ∧ ∀ (q : S) (ζ : CoordinateSpace n),
      ‖iteratedFDeriv ℝ i (t2Shift q.1.1.1 q.1.1.2 q.1.2) ζ‖ ≤ M * Wt q := fun i _ ↦ by
    obtain ⟨M, hM0, hM⟩ := exists_iteratedFDeriv_mul_bracket_bound (S := S)
      (g₁ := fun q y ↦ friedrichsRatio q.1.1.1 1 y ^ (-1 / 4 : ℝ))
      (g₂ := fun _ y ↦ (1 + ‖y‖ ^ 2) ^ (-1 / 4 : ℝ)) (m₁ := 0) (m₂ := -1 / 4)
      (fun q ↦ hDpow_sm q.1.1.1) (fun _ ↦ hbr_sm (-1 / 4)) hDpow_bd
      (fun l ↦ by
        obtain ⟨C, hC⟩ :=
          TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := CoordinateSpace n)
            (-1 / 4 : ℝ) l
        exact ⟨max C 0, le_max_right _ _, fun _ ζ ↦
          (hC ζ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩)
      i
    refine ⟨M, hM0, fun q ζ ↦ ?_⟩
    let L : ℝ →L[ℝ] CoordinateSpace n :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight ((-q.1.2) • q.1.1.2)
    have hL_norm : ‖L‖ ≤ Wt q := ContinuousLinearMap.opNorm_le_bound _ (by linarith [hWt q])
      fun r ↦ by
        simp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, norm_smul,
          Real.norm_eq_abs, abs_neg]
        have ht1 : |q.1.2| ≤ 1 := abs_le.2 ⟨by linarith [q.2.2.1], q.2.2.2⟩
        have hwle : ‖q.1.1.2‖ ≤ Wt q := by simp [Wt]
        calc |r| * (|q.1.2| * ‖q.1.1.2‖) ≤ |r| * (1 * Wt q) := by gcongr
          _ = Wt q * |r| := by ring
    have hfun : t2Shift q.1.1.1 q.1.1.2 q.1.2 =
        L ∘ fun y ↦ friedrichsRatio q.1.1.1 1 y ^ (-1 / 4 : ℝ) * (1 + ‖y‖ ^ 2) ^ (-1 / 4 : ℝ) := by
      ext1 y
      simp only [t2Shift, L, Function.comp_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, smul_smul]
      congr 1; ring
    rw [hfun]
    have hg_sm : ContDiff ℝ ∞ (fun y : CoordinateSpace n ↦
        friedrichsRatio q.1.1.1 1 y ^ (-1 / 4 : ℝ) * (1 + ‖y‖ ^ 2) ^ (-1 / 4 : ℝ)) :=
      (hDpow_sm q.1.1.1).mul (hbr_sm (-1 / 4))
    have h1 : (1 : ℝ) ≤ 1 + ‖ζ‖ ^ 2 := by nlinarith [sq_nonneg ‖ζ‖]
    have hrp : (1 + ‖ζ‖ ^ 2) ^ ((0 + (-1 / 4 : ℝ)) - (i : ℝ) / 2) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le h1
        (by linarith [Nat.cast_nonneg (α := ℝ) i] : (0 + (-1 / 4 : ℝ)) - (i : ℝ) / 2 ≤ 0)
    have hMi : ‖iteratedFDeriv ℝ i (fun y ↦
        friedrichsRatio q.1.1.1 1 y ^ (-1 / 4 : ℝ) * (1 + ‖y‖ ^ 2) ^ (-1 / 4 : ℝ)) ζ‖ ≤ M :=
      (hM q ζ).trans (mul_le_of_le_one_right hM0 hrp)
    exact (L.norm_iteratedFDeriv_comp_left hg_sm.contDiffAt (by simp)).trans
      (by calc ‖L‖ * _ ≤ Wt q * M := by gcongr
            _ = M * Wt q := mul_comm _ _)
  have hη_bd : ∀ i : ℕ, 1 ≤ i → ∃ M : ℝ, 0 ≤ M ∧ ∀ (q : S) (ζ : CoordinateSpace n),
      ‖iteratedFDeriv ℝ i (friedrichsShift q.1.1.1 1) ζ‖ ≤ M := fun i hi ↦ by
    obtain ⟨M, hM0, hM⟩ := exists_iteratedFDeriv_friedrichsShift_le (n := n) i
    refine ⟨M, hM0, fun q ζ ↦ (hM q.1.1.1 1 q.2.1 (by norm_num) ζ).trans ?_⟩
    have h1 : (1 : ℝ) ≤ 1 + ‖ζ‖ ^ 2 := by nlinarith [sq_nonneg ‖ζ‖]
    have hrp : (1 + ‖ζ‖ ^ 2) ^ ((1 - (i : ℝ)) / 2) ≤ 1 := by
      have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
      simpa using Real.rpow_le_rpow_of_exponent_le h1 (by linarith : (1 - (i : ℝ)) / 2 ≤ 0)
    exact mul_le_of_le_one_right hM0 hrp
  have ha2 := a2Symbol_isUniformSymbol ha j k
  obtain ⟨ha2_sm, ha2_bd⟩ := isUniformSymbol_iff.1 ha2
  have ha2_S00 : ∀ α' β' : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : CoordinateSpace n,
      ‖mixedDeriv α' β' (a2Symbol a j k) x ξ‖ ≤ C := fun α' β' ↦ by
    obtain ⟨C, hC0, hC⟩ := ha2_bd α' β'
    refine ⟨C, hC0, fun x ξ ↦ (hC x ξ).trans ?_⟩
    have h1 : (1 : ℝ) ≤ 1 + ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg ‖ξ‖]
    have hrp : (1 + ‖ξ‖ ^ 2) ^ ((0 + 0 * (α'.length : ℝ) - 1 * (β'.length : ℝ)) / 2) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le h1
        (by linarith [Nat.cast_nonneg (α := ℝ) β'.length] :
          (0 + 0 * (α'.length : ℝ) - 1 * (β'.length : ℝ)) / 2 ≤ 0)
    exact mul_le_of_le_one_right hC0 hrp
  have hb_comp : ∀ γ : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : S) (x ζ : CoordinateSpace n),
      ‖mixedDeriv α γ (fun p ↦ a2Symbol a j k
        (p.1 + t2Shift q.1.1.1 q.1.1.2 q.1.2 p.2, friedrichsShift q.1.1.1 1 p.2)) x ζ‖ ≤
        C * Wt q ^ γ.length := fun γ ↦
    exists_mixedDeriv_comp_shift_S00 hWt hτ_sm (fun q ↦ contDiff_friedrichsShift q.1.1.1 1)
      hτ_bd hη_bd γ.length α γ rfl (a2Symbol a j k) ha2_sm ha2_S00
  choose Cb hCb0 hCb using hb_comp
  refine ⟨2 * ∑ i ∈ Finset.range (β.length + 1),
      (β.length.choose i : ℝ) * CW i * ∑ r : Fin (β.length - i) → Fin n, Cb (List.ofFn r),
    mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCW0 i))
        (Finset.sum_nonneg fun r _ ↦ hCb0 _)),
    fun u w t hu ht x ζ ↦ ?_⟩
  let q : S := ⟨((u, w), t), hu, ht⟩
  have hW_sm : ContDiff ℝ ∞ (t2Weight n u w) :=
    (hphi_sm u).mul (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (hphase_sm q)).mul contDiff_const))
  have hb_sm : ContDiff ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦
      a2Symbol a j k (p.1 + t2Shift u w t p.2, friedrichsShift u 1 p.2)) :=
    ha2_sm.comp ((contDiff_fst.add ((hτ_sm q).comp contDiff_snd)).prodMk
      ((contDiff_friedrichsShift u 1).comp contDiff_snd))
  have hKq : t2Kernel a j k ((u, w), t) =
      (((1 - t : ℝ) : ℂ) * (((w j * w k : ℝ) : ℂ) * friedrichsKernel n w)) •
        fun p ↦ t2Weight n u w p.2 •
          a2Symbol a j k (p.1 + t2Shift u w t p.2, friedrichsShift u 1 p.2) := rfl
  rw [hKq, mixedDeriv_const_smul, norm_smul, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  have h1t : |1 - t| ≤ 1 := by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
  have hwj : |w j| ≤ ‖w‖ := PiLp.norm_apply_le w j
  have hwk : |w k| ≤ ‖w‖ := PiLp.norm_apply_le w k
  have hc_le : |1 - t| * (|w j| * |w k| * ‖friedrichsKernel n w‖) ≤
      ‖w‖ ^ 2 * ‖friedrichsKernel n w‖ := by
    calc |1 - t| * (|w j| * |w k| * ‖friedrichsKernel n w‖)
        ≤ 1 * (‖w‖ * ‖w‖ * ‖friedrichsKernel n w‖) := by gcongr
      _ = ‖w‖ ^ 2 * ‖friedrichsKernel n w‖ := by ring
  have hmid : ‖mixedDeriv α β (fun p ↦ t2Weight n u w p.2 •
        a2Symbol a j k (p.1 + t2Shift u w t p.2, friedrichsShift u 1 p.2)) x ζ‖ ≤
      (2 * ∑ i ∈ Finset.range (β.length + 1),
        (β.length.choose i : ℝ) * CW i * ∑ r : Fin (β.length - i) → Fin n, Cb (List.ofFn r)) *
        (1 + ‖w‖) ^ β.length := by
    refine (norm_mixedDeriv_comp_snd_complex_smul_le hW_sm hb_sm α β x ζ).trans ?_
    rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) zero_le_two
    have hi_le : i ≤ β.length := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 : ‖iteratedFDeriv ℝ i (t2Weight n u w) ζ‖ ≤ CW i * (1 + ‖w‖) ^ i := hCW i q ζ
    have h2 : ∑ r : Fin (β.length - i) → Fin n,
          ‖mixedDeriv α (List.ofFn r) (fun p ↦ a2Symbol a j k
            (p.1 + t2Shift u w t p.2, friedrichsShift u 1 p.2)) x ζ‖ ≤
        (∑ r : Fin (β.length - i) → Fin n, Cb (List.ofFn r)) * (1 + ‖w‖) ^ (β.length - i) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun r _ ↦ by
        simpa [List.length_ofFn, Wt, q] using hCb (List.ofFn r) q x ζ
    have hpow : (1 + ‖w‖) ^ i * (1 + ‖w‖) ^ (β.length - i) = (1 + ‖w‖) ^ β.length := by
      rw [← pow_add, Nat.add_sub_of_le hi_le]
    have hCWi : 0 ≤ CW i := hCW0 i
    calc (β.length.choose i : ℝ) * ‖iteratedFDeriv ℝ i (t2Weight n u w) ζ‖ *
            ∑ r : Fin (β.length - i) → Fin n,
              ‖mixedDeriv α (List.ofFn r) (fun p ↦ a2Symbol a j k
                (p.1 + t2Shift u w t p.2, friedrichsShift u 1 p.2)) x ζ‖
        ≤ (β.length.choose i : ℝ) * (CW i * (1 + ‖w‖) ^ i) *
            ((∑ r : Fin (β.length - i) → Fin n, Cb (List.ofFn r)) *
              (1 + ‖w‖) ^ (β.length - i)) := by gcongr
      _ = (β.length.choose i : ℝ) * CW i *
            (∑ r : Fin (β.length - i) → Fin n, Cb (List.ofFn r)) *
            ((1 + ‖w‖) ^ i * (1 + ‖w‖) ^ (β.length - i)) := by ring
      _ = _ := by rw [hpow]
  calc |1 - t| * (|w j| * |w k| * ‖friedrichsKernel n w‖) *
          ‖mixedDeriv α β (fun p ↦ t2Weight n u w p.2 •
            a2Symbol a j k (p.1 + t2Shift u w t p.2, friedrichsShift u 1 p.2)) x ζ‖
      ≤ (‖w‖ ^ 2 * ‖friedrichsKernel n w‖) *
          ((2 * ∑ i ∈ Finset.range (β.length + 1),
            (β.length.choose i : ℝ) * CW i * ∑ r : Fin (β.length - i) → Fin n, Cb (List.ofFn r)) *
            (1 + ‖w‖) ^ β.length) := by gcongr
    _ = _ := by ring

/-- Each second-order spatial Taylor remainder `∫ η, t2SliceTerm a j k η p` lies in `S⁰_{0,0}`. -/
private theorem isUniformSymbol_t2_term [CompleteSpace W]
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol 1 1 0 a) (j k : Fin n) :
    IsUniformSymbol 0 0 0 (fun p ↦ ∫ η : CoordinateSpace n, t2SliceTerm a j k η p) := by
  obtain ⟨ha_sm, _⟩ := isUniformSymbol_iff.1 ha
  let B : Set (CoordinateSpace n) := Metric.closedBall (0 : CoordinateSpace n) (1 / 4)
  let I : Set ℝ := Set.Ioc (0 : ℝ) 1
  let μ₁ : Measure (CoordinateSpace n × CoordinateSpace n) := (volume.restrict B).prod volume
  let μ₂ : Measure ((CoordinateSpace n × CoordinateSpace n) × ℝ) := μ₁.prod (volume.restrict I)
  have hK_joint := contDiff_t2Kernel_joint ha_sm j k
  have heq : (fun p : CoordinateSpace n × CoordinateSpace n ↦
        ∫ η : CoordinateSpace n, t2SliceTerm a j k η p) =
      fun p ↦ ∫ q, t2Kernel a j k q p ∂μ₂ := by
    ext1 p; exact t2_eq_integral_t2Kernel ha j k p
  rw [heq]
  have hbd_all := fun α β ↦ exists_mixedDeriv_t2Kernel_bound ha j k α β
  choose Cmix hCmix0 hCmix using hbd_all
  have hint_dom (m : ℕ) : Integrable (fun q : (CoordinateSpace n × CoordinateSpace n) × ℝ ↦
      (1 + ‖q.1.2‖) ^ m * (‖q.1.2‖ ^ 2 * ‖friedrichsKernel n q.1.2‖)) μ₂ := by
    have hint_w : Integrable (fun w : CoordinateSpace n ↦
        (1 + ‖w‖) ^ m * (‖w‖ ^ 2 * ‖friedrichsKernel n w‖)) volume := by
      have hint_0 : Integrable (fun w : CoordinateSpace n ↦ ‖friedrichsKernel n w‖) volume :=
        (friedrichsKernel n).integrable.norm
      have hint_m : Integrable (fun w : CoordinateSpace n ↦
          ‖w‖ ^ (m + 2) * ‖friedrichsKernel n w‖) volume := by
        simpa [norm_iteratedFDeriv_zero] using
          (friedrichsKernel n).integrable_pow_mul_norm_iteratedFDeriv (μ := volume) (m + 2) 0
      have hint_up : Integrable (fun w : CoordinateSpace n ↦
          (2 : ℝ) ^ (m + 2) * (‖friedrichsKernel n w‖ +
            ‖w‖ ^ (m + 2) * ‖friedrichsKernel n w‖)) volume :=
        (hint_0.add hint_m).const_mul _
      have hcont : Continuous fun w : CoordinateSpace n ↦
          (1 + ‖w‖) ^ m * (‖w‖ ^ 2 * ‖friedrichsKernel n w‖) := by
        have hker : Continuous fun w : CoordinateSpace n ↦ friedrichsKernel n w :=
          (friedrichsKernel n).continuous
        fun_prop
      refine hint_up.mono' hcont.aestronglyMeasurable (.of_forall fun w ↦ ?_)
      have hnn : 0 ≤ (1 + ‖w‖) ^ m * (‖w‖ ^ 2 * ‖friedrichsKernel n w‖) := by positivity
      rw [Real.norm_of_nonneg hnn]
      have hpow : (1 + ‖w‖) ^ (m + 2) ≤ (2 : ℝ) ^ (m + 2) * (1 + ‖w‖ ^ (m + 2)) := by
        by_cases hw : ‖w‖ ≤ 1
        · calc (1 + ‖w‖) ^ (m + 2) ≤ (2 : ℝ) ^ (m + 2) :=
                pow_le_pow_left₀ (by positivity) (by linarith) _
            _ ≤ (2 : ℝ) ^ (m + 2) * (1 + ‖w‖ ^ (m + 2)) :=
                le_mul_of_one_le_right (by positivity)
                  (by linarith [pow_nonneg (norm_nonneg w) (m + 2)])
        · push Not at hw
          calc (1 + ‖w‖) ^ (m + 2) ≤ (2 * ‖w‖) ^ (m + 2) :=
                pow_le_pow_left₀ (by positivity) (by linarith) _
            _ = (2 : ℝ) ^ (m + 2) * ‖w‖ ^ (m + 2) := mul_pow _ _ _
            _ ≤ (2 : ℝ) ^ (m + 2) * (1 + ‖w‖ ^ (m + 2)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hsq : ‖w‖ ^ 2 ≤ (1 + ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) (by linarith) 2
      calc (1 + ‖w‖) ^ m * (‖w‖ ^ 2 * ‖friedrichsKernel n w‖)
          ≤ (1 + ‖w‖) ^ m * ((1 + ‖w‖) ^ 2 * ‖friedrichsKernel n w‖) := by gcongr
        _ = (1 + ‖w‖) ^ (m + 2) * ‖friedrichsKernel n w‖ := by rw [pow_add]; ring
        _ ≤ ((2 : ℝ) ^ (m + 2) * (1 + ‖w‖ ^ (m + 2))) * ‖friedrichsKernel n w‖ := by gcongr
        _ = (2 : ℝ) ^ (m + 2) * (‖friedrichsKernel n w‖ +
              ‖w‖ ^ (m + 2) * ‖friedrichsKernel n w‖) := by ring
    have h1 : Integrable (fun uw : CoordinateSpace n × CoordinateSpace n ↦
        (1 : ℝ) * ((1 + ‖uw.2‖) ^ m * (‖uw.2‖ ^ 2 * ‖friedrichsKernel n uw.2‖))) μ₁ :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).mul_prod hint_w
    have h2 : Integrable (fun q : (CoordinateSpace n × CoordinateSpace n) × ℝ ↦
        ((1 : ℝ) * ((1 + ‖q.1.2‖) ^ m * (‖q.1.2‖ ^ 2 * ‖friedrichsKernel n q.1.2‖))) *
          (1 : ℝ)) μ₂ :=
      h1.mul_prod (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    simpa [one_mul, mul_one] using h2
  have hprod2 : μ₂ = ((volume.prod volume).prod volume).restrict ((B ×ˢ Set.univ) ×ˢ I) := by
    rw [show μ₂ = ((volume.restrict B).prod (volume.restrict Set.univ)).prod (volume.restrict I) by
        simp [μ₂, μ₁],
      Measure.prod_restrict, Measure.prod_restrict]
  have hae : ∀ᵐ q ∂μ₂, q.1.1 ∈ B ∧ q.2 ∈ I := by
    rw [hprod2]
    exact (ae_restrict_mem ((measurableSet_closedBall.prod MeasurableSet.univ).prod
      measurableSet_Ioc)).mono fun q hq ↦ ⟨hq.1.1, hq.2⟩
  refine isUniformSymbol_zero_zero_zero_integral_list (μ := μ₂) (u := t2Kernel a j k)
    (bound := fun α β q ↦ Cmix α β * ((1 + ‖q.1.2‖) ^ β.length *
      (‖q.1.2‖ ^ 2 * ‖friedrichsKernel n q.1.2‖)))
    (.of_forall fun q ↦ by
      change ContDiff ℝ ∞ ((fun r : ((CoordinateSpace n × CoordinateSpace n) × ℝ) ×
        (CoordinateSpace n × CoordinateSpace n) ↦ t2Kernel a j k r.1 r.2) ∘ fun p ↦ (q, p))
      exact hK_joint.comp (contDiff_const.prodMk contDiff_id))
    (fun l p ↦ by
      have hcont := continuousOn_iteratedFDeriv_prod_right_of_isOpen isOpen_univ
        hK_joint.contDiffOn l p
      exact (continuousOn_univ.1 hcont).aestronglyMeasurable)
    (fun α β ↦ (hint_dom β.length).const_mul (Cmix α β))
    (fun α β q ↦ mul_nonneg (hCmix0 α β) (by positivity))
    (fun α β ↦ hae.mono fun q hq x ζ ↦ hCmix α β q.1.1 q.1.2 q.2
      (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hq.1) hq.2 x ζ)

/-- **Friedrichs symmetrization remainder theorem**: for any uniform first-order symbol
`a ∈ S¹_{1,0}(ℝⁿ; 𝓛(V, W))`, the difference `friedrichsSymbol a - a` belongs to `S⁰_{0,0}`. -/
theorem isUniformSymbol_friedrichsSymbol_sub [CompleteSpace W]
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol 1 1 0 a) :
    IsUniformSymbol 0 0 0 (fun p ↦ friedrichsSymbol a p - a p) := by
  have heq : (fun p : CoordinateSpace n × CoordinateSpace n ↦ friedrichsSymbol a p - a p) =
      fun p ↦ ((∫ η : CoordinateSpace n, t0Slice a η p) - a p) +
        (-(2 * π * Complex.I)⁻¹) • (∑ j : Fin n, ∫ η : CoordinateSpace n, t1SliceTerm a j η p) +
        ∑ j : Fin n, ∑ k : Fin n, ∫ η : CoordinateSpace n, t2SliceTerm a j k η p := by
    ext1 p; exact friedrichsSymbol_sub_eq_decomposition ha p
  rw [heq]
  have h0 : IsUniformSymbol 0 0 0 (fun p ↦ (∫ η : CoordinateSpace n, t0Slice a η p) - a p) :=
    isUniformSymbol_t0_sub ha
  have h1 : IsUniformSymbol 0 0 0 (fun p ↦ (-(2 * π * Complex.I)⁻¹) •
      ∑ j : Fin n, ∫ η : CoordinateSpace n, t1SliceTerm a j η p) :=
    (isUniformSymbol_finset_sum Finset.univ _ fun j _ ↦ isUniformSymbol_t1_term ha j).smul _
  have h2 : IsUniformSymbol 0 0 0 (fun p ↦
      ∑ j : Fin n, ∑ k : Fin n, ∫ η : CoordinateSpace n, t2SliceTerm a j k η p) :=
    isUniformSymbol_finset_sum Finset.univ _ fun j _ ↦
      isUniformSymbol_finset_sum Finset.univ _ fun k _ ↦ isUniformSymbol_t2_term ha j k
  exact (h0.add h1).add h2

end Term2Remainder

end TauCeti.Symbol
