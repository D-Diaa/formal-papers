/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.WeylSymmetry

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symplectic Alignment, Implicit Derivative Bounds, and Coordinate Splitting

This module provides general geometric and analytic tools in phase space `CoordinateSpace (n + n)`
under standard Lean axioms, organized into three sections:

* `SymplecticAlignment`: bounded symplectic affine alignment (`coordZeroVec`, `phaseSndZeroVec`,
  `exists_householder_map_e0`, `rankTwoShear`, `exists_symplectic_alignment`) sending the `0`-th
  frequency basis vector `(0, e₀)` to a positive multiple `λ • v` (`1 ≤ λ ≤ 2`) of any unit
  phase-space direction `v` via a linear symplectic map `L` with `‖L‖ ≤ 3` and `‖L⁻¹‖ ≤ 3`,
  together with an invertible unitary metaplectic intertwiner `(U, U_inv)` on Schwartz space.
* `InverseAndImplicit`: uniform `C^K` derivative bounds for reciprocals (`invDerivBound`,
  `norm_iteratedFDeriv_inv_on_le`) and smooth implicit solutions `h (θ y, y) = 0`
  (`exists_implicit_deriv_bound`), together with the 1D Hadamard quadratic factorization identity
  at a critical point (`hadamard_quad_eq`).
* `CoordinateSplitting`: continuous linear equivalence (`splitSndZero`) isolating the `0`-th
  frequency coordinate `ζ₀` from `(x₀, (x', ζ'))` with explicit operator-norm bounds
  (`norm_splitSndZero_le`, `norm_splitSndZero_symm_le`).

## References

* C. Fefferman and D. H. Phong, *On positivity of pseudo-differential operators*,
  Proc. Natl. Acad. Sci. USA **75** (1978), no. 10, 4673–4674, doi:10.1073/pnas.75.10.4673.
* N. Lerner, *Metrics on the Phase Space and Non-Selfadjoint Pseudo-Differential Operators*,
  Pseudo-Differential Operators, Vol. 3, Birkhäuser, Basel, 2010.
* M. Zworski, *Semiclassical Analysis*, Graduate Studies in Mathematics, Vol. 138,
  American Mathematical Society, Providence, RI, 2012.
-/

noncomputable section

open MeasureTheory Real Finset Metric Set Filter Topology
open scoped ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap FourierTransform

namespace PaperLib.Analysis.Pseudodifferential

open TauCeti TauCeti.Symbol

/-! ### Section 1: Bounded Symplectic Alignment -/

section SymplecticAlignment

/-- The `0`-th standard basis vector `e₀ ∈ CoordinateSpace (m + 1)`. -/
public def coordZeroVec (m : ℕ) : CoordinateSpace (m + 1) :=
  EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)

@[simp]
public theorem norm_coordZeroVec (m : ℕ) : ‖coordZeroVec m‖ = 1 := by
  simp [coordZeroVec]

@[simp]
public theorem inner_coordZeroVec_left (m : ℕ) (x : CoordinateSpace (m + 1)) :
    ⟪coordZeroVec m, x⟫ = x 0 := by
  simp [coordZeroVec]

@[simp]
public theorem inner_coordZeroVec_right (m : ℕ) (x : CoordinateSpace (m + 1)) :
    ⟪x, coordZeroVec m⟫ = x 0 := by
  rw [real_inner_comm, inner_coordZeroVec_left]

@[simp]
public theorem coordZeroVec_apply_zero (m : ℕ) : coordZeroVec m 0 = 1 := by
  simp [coordZeroVec]

/-- The `0`-th frequency basis vector `(0, e₀) ∈ CoordinateSpace ((m + 1) + (m + 1))`. -/
public def phaseSndZeroVec (m : ℕ) : CoordinateSpace ((m + 1) + (m + 1)) :=
  phaseJoin (m + 1) (0, coordZeroVec m)

@[simp]
public theorem phaseFst_phaseSndZeroVec (m : ℕ) : phaseFst (phaseSndZeroVec m) = 0 := by
  simp [phaseSndZeroVec, phaseFst_phaseJoin]

@[simp]
public theorem phaseSnd_phaseSndZeroVec (m : ℕ) :
    phaseSnd (phaseSndZeroVec m) = coordZeroVec m := by
  simp [phaseSndZeroVec, phaseSnd_phaseJoin]

@[simp]
public theorem norm_phaseSndZeroVec (m : ℕ) : ‖phaseSndZeroVec m‖ = 1 := by
  have hsq : ‖phaseSndZeroVec m‖ ^ 2 = 1 := by
    rw [phaseJoin_norm_sq, phaseFst_phaseSndZeroVec, phaseSnd_phaseSndZeroVec]
    simp
  nlinarith [norm_nonneg (phaseSndZeroVec m)]

/-- Householder reflection sending `e₀` to any unit vector `u ∈ CoordinateSpace (m + 1)`. -/
public theorem exists_householder_map_e0 {m : ℕ} (u : CoordinateSpace (m + 1)) (hu : ‖u‖ = 1) :
    ∃ O : CoordinateSpace (m + 1) ≃ₗᵢ[ℝ] CoordinateSpace (m + 1), O (coordZeroVec m) = u := by
  by_cases hEq : u = coordZeroVec m
  · exact ⟨LinearIsometryEquiv.refl ℝ _, hEq.symm⟩
  set e₀ := coordZeroVec m
  set d := e₀ - u
  have hd : d ≠ 0 := sub_ne_zero.2 (Ne.symm hEq)
  have hnd : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hd)
  set c : ℝ := 2 / ‖d‖ ^ 2
  have hc_mul : c * ‖d‖ ^ 2 = 2 := div_mul_cancel₀ 2 hnd.ne'
  have hH_norm : ∀ x : CoordinateSpace (m + 1), ‖x - (c * ⟪d, x⟫) • d‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖x - (c * ⟪d, x⟫) • d‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_comm d x]
      have hterm : (c * ⟪d, x⟫) ^ 2 * ‖d‖ ^ 2 = 2 * (c * ⟪d, x⟫ * ⟪d, x⟫) := by
        calc (c * ⟪d, x⟫) ^ 2 * ‖d‖ ^ 2 = (c * ‖d‖ ^ 2) * (c * ⟪d, x⟫ * ⟪d, x⟫) := by ring
          _ = 2 * (c * ⟪d, x⟫ * ⟪d, x⟫) := by rw [hc_mul]
      linarith
    nlinarith [norm_nonneg (x - (c * ⟪d, x⟫) • d), norm_nonneg x]
  have hH_inv : ∀ x : CoordinateSpace (m + 1),
      (x - (c * ⟪d, x⟫) • d) - (c * ⟪d, x - (c * ⟪d, x⟫) • d⟫) • d = x := fun x ↦ by
    have hin : ⟪d, x - (c * ⟪d, x⟫) • d⟫ = -⟪d, x⟫ := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      calc ⟪d, x⟫ - c * ⟪d, x⟫ * ‖d‖ ^ 2 = ⟪d, x⟫ - (c * ‖d‖ ^ 2) * ⟪d, x⟫ := by ring
        _ = -⟪d, x⟫ := by rw [hc_mul]; ring
    rw [hin]
    module
  let O : CoordinateSpace (m + 1) ≃ₗᵢ[ℝ] CoordinateSpace (m + 1) :=
    LinearIsometryEquiv.ofBounds
      { toFun := fun x ↦ x - (c * ⟪d, x⟫) • d
        invFun := fun x ↦ x - (c * ⟪d, x⟫) • d
        map_add' := fun x y ↦ by rw [inner_add_right, mul_add, add_smul]; module
        map_smul' := fun r x ↦ by
          rw [inner_smul_right, RingHom.id_apply]
          module
        left_inv := hH_inv
        right_inv := hH_inv }
      (fun x ↦ by simpa [one_mul] using (hH_norm x).le)
      (fun x ↦ by simpa [one_mul] using (hH_norm x).le)
  refine ⟨O, ?_⟩
  change e₀ - (c * ⟪d, e₀⟫) • d = u
  have hd_sq : ‖d‖ ^ 2 = 2 * ⟪d, e₀⟫ := by
    have h1 : ‖d‖ ^ 2 = ‖e₀‖ ^ 2 - 2 * ⟪e₀, u⟫ + ‖u‖ ^ 2 := norm_sub_sq_real e₀ u
    have h2 : ⟪d, e₀⟫ = ‖e₀‖ ^ 2 - ⟪u, e₀⟫ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
    rw [real_inner_comm e₀ u] at h2
    rw [norm_coordZeroVec] at h1 h2
    rw [hu] at h1
    linarith
  have hce : c * ⟪d, e₀⟫ = 1 := by
    have h2 : c * (2 * ⟪d, e₀⟫) = 2 := by rw [← hd_sq, hc_mul]
    linarith
  rw [hce, one_smul]
  dsimp only [d]
  module

/-- Symmetric rank-2 shear `S_w x = ⟪w, x⟫ e₀ + ⟪e₀, x⟫ (w - ⟪e₀, w⟫ e₀)` satisfying
`S_w e₀ = w` and `‖S_w x‖² ≤ 2 ‖x‖²` when `‖w‖ ≤ 1`. -/
public def rankTwoShear {m : ℕ} (w : CoordinateSpace (m + 1)) :
    CoordinateSpace (m + 1) →L[ℝ] CoordinateSpace (m + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦
        ⟪w, x⟫ • coordZeroVec m +
          ⟪coordZeroVec m, x⟫ • (w - ⟪coordZeroVec m, w⟫ • coordZeroVec m)
      map_add' := fun x y ↦ by
        simp only [inner_add_right, add_smul]
        module
      map_smul' := fun r x ↦ by
        simp only [inner_smul_right, RingHom.id_apply, smul_add, smul_smul] }

@[simp]
public theorem rankTwoShear_apply {m : ℕ} (w x : CoordinateSpace (m + 1)) :
    rankTwoShear w x =
      ⟪w, x⟫ • coordZeroVec m +
        ⟪coordZeroVec m, x⟫ • (w - ⟪coordZeroVec m, w⟫ • coordZeroVec m) := by
  rfl

/-- Symmetry of `rankTwoShear w` with respect to the Euclidean inner product. -/
public theorem rankTwoShear_symm {m : ℕ} (w x y : CoordinateSpace (m + 1)) :
    ⟪rankTwoShear w x, y⟫ = ⟪x, rankTwoShear w y⟫ := by
  simp only [rankTwoShear_apply, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, conj_trivial]
  rw [real_inner_comm x w, real_inner_comm x (coordZeroVec m)]
  ring

/-- `rankTwoShear w` maps the `0`-th standard basis vector `coordZeroVec m` to `w`. -/
public theorem rankTwoShear_coordZeroVec {m : ℕ} (w : CoordinateSpace (m + 1)) :
    rankTwoShear w (coordZeroVec m) = w := by
  rw [rankTwoShear_apply]
  have h1 : ⟪coordZeroVec m, coordZeroVec m⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_coordZeroVec]; norm_num
  rw [h1, one_smul, real_inner_comm w (coordZeroVec m)]
  module

/-- Squared operator-norm bound `‖rankTwoShear w x‖² ≤ 2 ‖x‖²` for `‖w‖ ≤ 1`. -/
public theorem norm_rankTwoShear_sq_le {m : ℕ} {w : CoordinateSpace (m + 1)} (hw : ‖w‖ ≤ 1)
    (x : CoordinateSpace (m + 1)) :
    ‖rankTwoShear w x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
  set e₀ := coordZeroVec m
  set wperp := w - ⟪e₀, w⟫ • e₀
  have he₀ : ‖e₀‖ = 1 := norm_coordZeroVec m
  have horth : ⟪e₀, wperp⟫ = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₀]
    ring
  have hwperp_sq : ‖wperp‖ ^ 2 ≤ 1 := by
    have hsq : ‖wperp‖ ^ 2 = ‖w‖ ^ 2 - ⟪e₀, w⟫ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he₀,
        real_inner_comm w e₀]
      ring
    nlinarith [sq_nonneg ⟪e₀, w⟫, norm_nonneg w]
  have hpyth : ‖rankTwoShear w x‖ ^ 2 = ⟪w, x⟫ ^ 2 + ⟪e₀, x⟫ ^ 2 * ‖wperp‖ ^ 2 := by
    rw [rankTwoShear_apply, norm_add_sq_real, inner_smul_left, inner_smul_right]
    change (‖⟪w, x⟫ • e₀‖ ^ 2 + 2 * (starRingEnd ℝ ⟪w, x⟫ * (⟪e₀, x⟫ * ⟪e₀, wperp⟫)) +
      ‖⟪e₀, x⟫ • wperp‖ ^ 2) = _
    rw [horth, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs, he₀]
    simp only [conj_trivial, mul_zero, add_zero, one_pow, mul_one]
  have hcs1 : ⟪w, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h := abs_real_inner_le_norm w x
    have h1 : |⟪w, x⟫| ≤ ‖x‖ := h.trans (by nlinarith [norm_nonneg x])
    nlinarith [sq_abs ⟪w, x⟫, abs_nonneg ⟪w, x⟫, norm_nonneg x]
  have hcs2 : ⟪e₀, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h := abs_real_inner_le_norm e₀ x
    rw [he₀, one_mul] at h
    nlinarith [sq_abs ⟪e₀, x⟫, abs_nonneg ⟪e₀, x⟫, norm_nonneg x]
  have h2 : ⟪e₀, x⟫ ^ 2 * ‖wperp‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg ⟪e₀, x⟫, sq_nonneg ‖wperp‖]
  linarith

/-- Norm bound `‖phaseChirp (rankTwoShear w) z‖ ≤ 3 ‖z‖` when `‖w‖ ≤ 1`. -/
public theorem norm_phaseChirp_rankTwoShear_le {m : ℕ} {w : CoordinateSpace (m + 1)}
    (hw : ‖w‖ ≤ 1) (z : CoordinateSpace ((m + 1) + (m + 1))) :
    ‖phaseChirp (rankTwoShear w) z‖ ≤ 3 * ‖z‖ := by
  have hsq : ‖phaseChirp (rankTwoShear w) z‖ ^ 2 ≤ (3 * ‖z‖) ^ 2 := by
    rw [phaseJoin_norm_sq, phaseFst_phaseChirp, phaseSnd_phaseChirp]
    have hadd : ‖phaseSnd z + rankTwoShear w (phaseFst z)‖ ^ 2 ≤
        2 * ‖phaseSnd z‖ ^ 2 + 2 * ‖rankTwoShear w (phaseFst z)‖ ^ 2 := by
      have h1 := norm_add_le (phaseSnd z) (rankTwoShear w (phaseFst z))
      nlinarith [norm_nonneg (phaseSnd z + rankTwoShear w (phaseFst z)),
        sq_nonneg (‖phaseSnd z‖ - ‖rankTwoShear w (phaseFst z)‖)]
    have hS := norm_rankTwoShear_sq_le hw (phaseFst z)
    have hz := phaseJoin_norm_sq z
    nlinarith [sq_nonneg ‖phaseFst z‖, sq_nonneg ‖phaseSnd z‖]
  nlinarith [norm_nonneg (phaseChirp (rankTwoShear w) z), norm_nonneg z]

/-- Inverse norm bound `‖(phaseChirp (rankTwoShear w)).symm z‖ ≤ 3 ‖z‖` when `‖w‖ ≤ 1`. -/
public theorem norm_phaseChirp_rankTwoShear_symm_le {m : ℕ} {w : CoordinateSpace (m + 1)}
    (hw : ‖w‖ ≤ 1) (z : CoordinateSpace ((m + 1) + (m + 1))) :
    ‖(phaseChirp (rankTwoShear w)).symm z‖ ≤ 3 * ‖z‖ := by
  have hsymm : (phaseChirp (rankTwoShear w)).symm z =
      phaseJoin (m + 1) (phaseFst z, phaseSnd z - rankTwoShear w (phaseFst z)) := by
    apply (phaseChirp (rankTwoShear w)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, ← phaseJoin_phaseFst_phaseSnd (phaseChirp _ _),
      ← phaseJoin_phaseFst_phaseSnd z]
    congr 1
    apply Prod.ext
    · simp [phaseFst_phaseChirp, phaseFst_phaseJoin]
    · simp [phaseSnd_phaseChirp, phaseFst_phaseJoin, phaseSnd_phaseJoin]
  have hsq : ‖(phaseChirp (rankTwoShear w)).symm z‖ ^ 2 ≤ (3 * ‖z‖) ^ 2 := by
    rw [hsymm, phaseJoin_norm_sq, phaseFst_phaseJoin, phaseSnd_phaseJoin]
    have hsub : ‖phaseSnd z - rankTwoShear w (phaseFst z)‖ ^ 2 ≤
        2 * ‖phaseSnd z‖ ^ 2 + 2 * ‖rankTwoShear w (phaseFst z)‖ ^ 2 := by
      have h1 := norm_sub_le (phaseSnd z) (rankTwoShear w (phaseFst z))
      nlinarith [norm_nonneg (phaseSnd z - rankTwoShear w (phaseFst z)),
        sq_nonneg (‖phaseSnd z‖ - ‖rankTwoShear w (phaseFst z)‖)]
    have hS := norm_rankTwoShear_sq_le hw (phaseFst z)
    have hz := phaseJoin_norm_sq z
    nlinarith [sq_nonneg ‖phaseFst z‖, sq_nonneg ‖phaseSnd z‖]
  nlinarith [norm_nonneg ((phaseChirp (rankTwoShear w)).symm z), norm_nonneg z]

private theorem schwartzChirp_neg_left_inv {n : ℕ}
    (S : CoordinateSpace n →L[ℝ] CoordinateSpace n) (u : 𝓢(CoordinateSpace n, ℂ)) :
    schwartzChirp (-S) (schwartzChirp S u) = u := by
  ext x
  simp only [schwartzChirp_apply, neg_apply, inner_neg_left, mul_neg]
  rw [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
  simp

private theorem schwartzChirp_neg_right_inv {n : ℕ}
    (S : CoordinateSpace n →L[ℝ] CoordinateSpace n) (u : 𝓢(CoordinateSpace n, ℂ)) :
    schwartzChirp S (schwartzChirp (-S) u) = u := by
  simpa using schwartzChirp_neg_left_inv (-S) u

private theorem schwartzOrth_symm_left_inv {n : ℕ}
    (O : CoordinateSpace n ≃ₗᵢ[ℝ] CoordinateSpace n) (u : 𝓢(CoordinateSpace n, ℂ)) :
    schwartzOrth O.symm (schwartzOrth O u) = u := by
  ext x; simp [schwartzOrth_apply]

private theorem schwartzOrth_symm_right_inv {n : ℕ}
    (O : CoordinateSpace n ≃ₗᵢ[ℝ] CoordinateSpace n) (u : 𝓢(CoordinateSpace n, ℂ)) :
    schwartzOrth O (schwartzOrth O.symm u) = u := by
  ext x; simp [schwartzOrth_apply]

private theorem schwartzTranslateMod_inv_right {n : ℕ} (w : CoordinateSpace (n + n))
    (u : 𝓢(CoordinateSpace n, ℂ)) :
    schwartzTranslateMod w
      ((𝐞 (-⟪phaseFst w, phaseSnd w⟫) : ℂ) • schwartzTranslateMod (-w) u) = u := by
  ext x
  simp only [schwartzTranslateMod_apply, smul_apply, smul_eq_mul,
    phaseFst_neg, phaseSnd_neg, sub_neg_eq_add, sub_add_cancel]
  have hphase : (𝐞 ⟪x, phaseSnd w⟫ : ℂ) *
      ((𝐞 (-⟪phaseFst w, phaseSnd w⟫) : ℂ) * (𝐞 ⟪x - phaseFst w, -phaseSnd w⟫ : ℂ)) = 1 := by
    rw [← mul_assoc, ← Circle.coe_mul, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    have h0 : ⟪x, phaseSnd w⟫ + -⟪phaseFst w, phaseSnd w⟫ +
        ⟪x - phaseFst w, -phaseSnd w⟫ = 0 := by
      rw [inner_neg_right, inner_sub_left]; ring
    rw [h0, AddChar.map_zero_eq_one, Circle.coe_one]
  calc (𝐞 ⟪x, phaseSnd w⟫ : ℂ) *
        ((𝐞 (-⟪phaseFst w, phaseSnd w⟫) : ℂ) *
          ((𝐞 ⟪x - phaseFst w, -phaseSnd w⟫ : ℂ) * u x))
      = ((𝐞 ⟪x, phaseSnd w⟫ : ℂ) *
          ((𝐞 (-⟪phaseFst w, phaseSnd w⟫) : ℂ) * (𝐞 ⟪x - phaseFst w, -phaseSnd w⟫ : ℂ))) *
        u x := by ring
    _ = u x := by rw [hphase, one_mul]

private theorem schwartzTranslateMod_inv_left {n : ℕ} (w : CoordinateSpace (n + n))
    (u : 𝓢(CoordinateSpace n, ℂ)) :
    (𝐞 (-⟪phaseFst w, phaseSnd w⟫) : ℂ) •
      schwartzTranslateMod (-w) (schwartzTranslateMod w u) = u := by
  ext x
  simp only [schwartzTranslateMod_apply, smul_apply, smul_eq_mul,
    phaseFst_neg, phaseSnd_neg, sub_neg_eq_add, add_sub_cancel_right]
  have hphase : (𝐞 (-⟪phaseFst w, phaseSnd w⟫) : ℂ) *
      ((𝐞 ⟪x, -phaseSnd w⟫ : ℂ) * (𝐞 ⟪x + phaseFst w, phaseSnd w⟫ : ℂ)) = 1 := by
    rw [← mul_assoc, ← Circle.coe_mul, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    have h0 : -⟪phaseFst w, phaseSnd w⟫ + ⟪x, -phaseSnd w⟫ +
        ⟪x + phaseFst w, phaseSnd w⟫ = 0 := by
      rw [inner_neg_right, inner_add_left]; ring
    rw [h0, AddChar.map_zero_eq_one, Circle.coe_one]
  calc (𝐞 (-⟪phaseFst w, phaseSnd w⟫) : ℂ) *
        ((𝐞 ⟪x, -phaseSnd w⟫ : ℂ) * ((𝐞 ⟪x + phaseFst w, phaseSnd w⟫ : ℂ) * u x))
      = ((𝐞 (-⟪phaseFst w, phaseSnd w⟫) : ℂ) *
          ((𝐞 ⟪x, -phaseSnd w⟫ : ℂ) * (𝐞 ⟪x + phaseFst w, phaseSnd w⟫ : ℂ))) * u x := by ring
    _ = u x := by rw [hphase, one_mul]

/-- Linear symplectic alignment when `‖phaseFst v‖ ≤ ‖phaseSnd v‖`. -/
private theorem exists_symplectic_alignment_caseA {m : ℕ}
    (v : CoordinateSpace ((m + 1) + (m + 1))) (hv : ‖v‖ = 1)
    (hpq : ‖phaseFst v‖ ≤ ‖phaseSnd v‖) :
    ∃ (L : CoordinateSpace ((m + 1) + (m + 1)) ≃L[ℝ] CoordinateSpace ((m + 1) + (m + 1)))
      (U U_inv : 𝓢(CoordinateSpace (m + 1), ℂ) → 𝓢(CoordinateSpace (m + 1), ℂ))
      (lam : ℝ),
      1 ≤ lam ∧ lam ≤ 2 ∧ L (phaseSndZeroVec m) = lam • v ∧
      (∀ z, ‖L z‖ ≤ 3 * ‖z‖) ∧ (∀ z, ‖L.symm z‖ ≤ 3 * ‖z‖) ∧
      (∀ u, U (U_inv u) = u) ∧ (∀ u, U_inv (U u) = u) ∧
      (∀ (f : CoordinateSpace ((m + 1) + (m + 1)) → ℂ) (u w : 𝓢(CoordinateSpace (m + 1), ℂ)),
        quadTau (1 / 2) f (U u) (U w) = quadTau (1 / 2) (fun z ↦ f (L z)) u w) := by
  set p := phaseFst v
  set q := phaseSnd v
  have hsq : ‖p‖ ^ 2 + ‖q‖ ^ 2 = 1 := by
    have h := phaseJoin_norm_sq v
    rw [hv, one_pow] at h
    exact h.symm
  have hq_sq_ge : (1 / 2 : ℝ) ≤ ‖q‖ ^ 2 := by
    have hp_le : ‖p‖ ^ 2 ≤ ‖q‖ ^ 2 := by nlinarith [norm_nonneg p, norm_nonneg q]
    linarith
  have hq_pos : 0 < ‖q‖ := by nlinarith [norm_nonneg q]
  have hq_le_one : ‖q‖ ≤ 1 := by nlinarith [norm_nonneg q, sq_nonneg ‖p‖]
  have hq_ge_half : (1 / 2 : ℝ) ≤ ‖q‖ := by nlinarith [norm_nonneg q]
  set lam : ℝ := ‖q‖⁻¹
  have hlam1 : 1 ≤ lam := one_le_inv₀ hq_pos |>.2 hq_le_one
  have hlam2 : lam ≤ 2 := by
    rw [inv_le_comm₀ hq_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hunit : ‖lam • q‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hq_pos.ne']
  obtain ⟨O, hO⟩ := exists_householder_map_e0 (lam • q) hunit
  set w : CoordinateSpace (m + 1) := -(lam • O.symm p)
  have hw_le : ‖w‖ ≤ 1 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), O.symm.norm_map,
      inv_mul_le_iff₀ hq_pos, mul_one]
    exact hpq
  set S := rankTwoShear w
  let J := (sympJ (m + 1)).toContinuousLinearEquiv
  let L : CoordinateSpace ((m + 1) + (m + 1)) ≃L[ℝ] CoordinateSpace ((m + 1) + (m + 1)) :=
    (J.symm.trans (phaseChirp S)).trans (J.trans (phaseOrth O).toContinuousLinearEquiv)
  let U : 𝓢(CoordinateSpace (m + 1), ℂ) → 𝓢(CoordinateSpace (m + 1), ℂ) :=
    fun u ↦ schwartzOrth O (𝓕⁻ (schwartzChirp S (𝓕 u)))
  let U_inv : 𝓢(CoordinateSpace (m + 1), ℂ) → 𝓢(CoordinateSpace (m + 1), ℂ) :=
    fun u ↦ 𝓕⁻ (schwartzChirp (-S) (𝓕 (schwartzOrth O.symm u)))
  refine ⟨L, U, U_inv, lam, hlam1, hlam2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hJsymm : (sympJ (m + 1)).symm (phaseSndZeroVec m) =
        phaseJoin (m + 1) (coordZeroVec m, 0) := by
      apply (sympJ (m + 1)).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      rw [← phaseJoin_phaseFst_phaseSnd (sympJ (m + 1) _),
        ← phaseJoin_phaseFst_phaseSnd (phaseSndZeroVec m)]
      congr 1; apply Prod.ext <;> simp [phaseFst_phaseJoin, phaseSnd_phaseJoin]
    have hL_eval : L (phaseSndZeroVec m) =
        phaseOrth O (sympJ (m + 1) (phaseChirp S ((sympJ (m + 1)).symm (phaseSndZeroVec m)))) := rfl
    rw [hL_eval, hJsymm]
    rw [← phaseJoin_phaseFst_phaseSnd (phaseOrth O _), ← phaseJoin_phaseFst_phaseSnd (lam • v)]
    congr 1
    apply Prod.ext
    · simp only [phaseFst_phaseOrth, phaseFst_sympJ, phaseSnd_phaseChirp, phaseFst_phaseJoin,
        phaseSnd_phaseJoin, zero_add, S, rankTwoShear_coordZeroVec, w, map_smul,
        LinearIsometryEquiv.apply_symm_apply, neg_neg, phaseFst_smul, p]
    · simp only [phaseSnd_phaseOrth, phaseSnd_sympJ, phaseFst_phaseChirp, phaseFst_phaseJoin,
        hO, phaseSnd_smul, q]
  · intro z
    have h1 : ‖L z‖ = ‖phaseChirp S ((sympJ (m + 1)).symm z)‖ := by
      change ‖phaseOrth O (sympJ (m + 1) (phaseChirp S ((sympJ (m + 1)).symm z)))‖ = _
      rw [(phaseOrth O).norm_map, (sympJ (m + 1)).norm_map]
    rw [h1]
    exact (norm_phaseChirp_rankTwoShear_le hw_le _).trans_eq (by rw [(sympJ (m + 1)).symm.norm_map])
  · intro z
    have h1 : ‖L.symm z‖ =
        ‖(phaseChirp S).symm ((sympJ (m + 1)).symm ((phaseOrth O).symm z))‖ := by
      change ‖sympJ (m + 1) ((phaseChirp S).symm ((sympJ (m + 1)).symm ((phaseOrth O).symm z)))‖ = _
      rw [(sympJ (m + 1)).norm_map]
    rw [h1]
    exact (norm_phaseChirp_rankTwoShear_symm_le hw_le _).trans_eq
      (by rw [(sympJ (m + 1)).symm.norm_map, (phaseOrth O).symm.norm_map])
  · intro u
    simp only [U, U_inv, FourierTransform.fourier_fourierInv_eq, schwartzChirp_neg_right_inv,
      FourierTransform.fourierInv_fourier_eq, schwartzOrth_symm_right_inv]
  · intro u
    simp only [U, U_inv, schwartzOrth_symm_left_inv, FourierTransform.fourier_fourierInv_eq,
      schwartzChirp_neg_left_inv, FourierTransform.fourierInv_fourier_eq]
  · intro f u₁ u₂
    simp only [U]
    rw [quadTau_schwartzOrth, quadHalf_fourierInv,
      quadHalf_schwartzChirp (rankTwoShear_symm w), quadHalf_fourier]
    rfl

/-- **Bounded symplectic alignment**: given any basepoint `z₀` and unit direction `v`, there is an
explicit symplectic affine map `z ↦ z₀ + L z` (`‖L‖ ≤ 3`, `‖L⁻¹‖ ≤ 3`, `L eζ₀ = λ • v` with
`1 ≤ λ ≤ 2`) and an invertible unitary metaplectic intertwiner `(U, U_inv)` on Schwartz space. -/
public theorem exists_symplectic_alignment {m : ℕ}
    (z₀ v : CoordinateSpace ((m + 1) + (m + 1))) (hv : ‖v‖ = 1) :
    ∃ (L : CoordinateSpace ((m + 1) + (m + 1)) ≃L[ℝ] CoordinateSpace ((m + 1) + (m + 1)))
      (U U_inv : 𝓢(CoordinateSpace (m + 1), ℂ) → 𝓢(CoordinateSpace (m + 1), ℂ))
      (lam : ℝ),
      1 ≤ lam ∧ lam ≤ 2 ∧ L (phaseSndZeroVec m) = lam • v ∧
      (∀ z, ‖L z‖ ≤ 3 * ‖z‖) ∧ (∀ z, ‖L.symm z‖ ≤ 3 * ‖z‖) ∧
      (∀ u, U (U_inv u) = u) ∧ (∀ u, U_inv (U u) = u) ∧
      (∀ (f : CoordinateSpace ((m + 1) + (m + 1)) → ℂ) (u w : 𝓢(CoordinateSpace (m + 1), ℂ)),
        quadTau (1 / 2) f (U u) (U w) = quadTau (1 / 2) (fun z ↦ f (z₀ + L z)) u w) ∧
      (∀ u : 𝓢(CoordinateSpace (m + 1), ℂ),
        ‖(U u).toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ =
          ‖u.toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖) := by
  have hlin :
      ∃ (L : CoordinateSpace ((m + 1) + (m + 1)) ≃L[ℝ] CoordinateSpace ((m + 1) + (m + 1)))
        (U₀ U₀_inv : 𝓢(CoordinateSpace (m + 1), ℂ) → 𝓢(CoordinateSpace (m + 1), ℂ))
        (lam : ℝ),
        1 ≤ lam ∧ lam ≤ 2 ∧ L (phaseSndZeroVec m) = lam • v ∧
        (∀ z, ‖L z‖ ≤ 3 * ‖z‖) ∧ (∀ z, ‖L.symm z‖ ≤ 3 * ‖z‖) ∧
        (∀ u, U₀ (U₀_inv u) = u) ∧ (∀ u, U₀_inv (U₀ u) = u) ∧
        (∀ (f : CoordinateSpace ((m + 1) + (m + 1)) → ℂ) (u w : 𝓢(CoordinateSpace (m + 1), ℂ)),
          quadTau (1 / 2) f (U₀ u) (U₀ w) = quadTau (1 / 2) (fun z ↦ f (L z)) u w) := by
    rcases le_or_gt ‖phaseFst v‖ ‖phaseSnd v‖ with hpq | hqp
    · exact exists_symplectic_alignment_caseA v hv hpq
    · set v' := sympJ (m + 1) v
      have hv' : ‖v'‖ = 1 := by rw [(sympJ (m + 1)).norm_map, hv]
      have hpq' : ‖phaseFst v'‖ ≤ ‖phaseSnd v'‖ := by
        simp only [v', phaseFst_sympJ, phaseSnd_sympJ, norm_neg]
        exact hqp.le
      obtain ⟨L₀, U₀, U₀_inv, lam, h1, h2, hL0, hLn, hLsn, hri, hli, hq⟩ :=
        exists_symplectic_alignment_caseA v' hv' hpq'
      let J := (sympJ (m + 1)).toContinuousLinearEquiv
      refine ⟨L₀.trans J.symm, fun u ↦ 𝓕 (U₀ u), fun u ↦ U₀_inv (𝓕⁻ u), lam, h1, h2, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · change (sympJ (m + 1)).symm (L₀ (phaseSndZeroVec m)) = lam • v
        rw [hL0, map_smul, LinearIsometryEquiv.symm_apply_apply]
      · intro z
        change ‖(sympJ (m + 1)).symm (L₀ z)‖ ≤ 3 * ‖z‖
        rw [(sympJ (m + 1)).symm.norm_map]; exact hLn z
      · intro z
        change ‖L₀.symm (sympJ (m + 1) z)‖ ≤ 3 * ‖z‖
        exact (hLsn _).trans_eq (by rw [(sympJ (m + 1)).norm_map])
      · intro u; simp only [hri, FourierTransform.fourier_fourierInv_eq]
      · intro u; simp only [FourierTransform.fourierInv_fourier_eq, hli]
      · intro f u w
        rw [quadHalf_fourier, hq]
        rfl
  obtain ⟨L, U₀, U₀_inv, lam, h1, h2, hLe, hLn, hLsn, hri, hli, hq⟩ := hlin
  let U : 𝓢(CoordinateSpace (m + 1), ℂ) → 𝓢(CoordinateSpace (m + 1), ℂ) :=
    fun u ↦ schwartzTranslateMod z₀ (U₀ u)
  let U_inv : 𝓢(CoordinateSpace (m + 1), ℂ) → 𝓢(CoordinateSpace (m + 1), ℂ) :=
    fun u ↦ U₀_inv ((𝐞 (-⟪phaseFst z₀, phaseSnd z₀⟫) : ℂ) • schwartzTranslateMod (-z₀) u)
  have hquad : ∀ (f : CoordinateSpace ((m + 1) + (m + 1)) → ℂ)
      (u w : 𝓢(CoordinateSpace (m + 1), ℂ)),
      quadTau (1 / 2) f (U u) (U w) = quadTau (1 / 2) (fun z ↦ f (z₀ + L z)) u w := fun f u w ↦ by
    simp only [U]
    rw [quadTau_schwartzTranslateMod, hq]
    congr 1; funext z; rw [add_comm]
  refine ⟨L, U, U_inv, lam, h1, h2, hLe, hLn, hLsn, ?_, ?_, hquad, ?_⟩
  · intro u
    simp only [U, U_inv, hri, schwartzTranslateMod_inv_right]
  · intro u
    simp only [U, U_inv, schwartzTranslateMod_inv_left, hli]
  · intro u
    have hq1 := hquad (fun _ ↦ 1) u u
    rw [quadTau_half_one_self, quadTau_half_one_self] at hq1
    have hsq : ‖(U u).toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ ^ 2 =
        ‖u.toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ ^ 2 := by
      exact_mod_cast hq1
    nlinarith [norm_nonneg ((U u).toLp 2 (volume : Measure (CoordinateSpace (m + 1)))),
      norm_nonneg (u.toLp 2 (volume : Measure (CoordinateSpace (m + 1))))]

end SymplecticAlignment

/-! ### Section 2: Inverse/Implicit Derivative Bounds and Hadamard Factorization -/

section InverseAndImplicit

/-- Recursive bound for `‖iteratedFDeriv ℝ k (fun x ↦ (f x)⁻¹) x‖` on an open set where
`c ≤ f` and `‖iteratedFDeriv ℝ j f x‖ ≤ B j`. -/
public def invDerivBound (c : ℝ) (B : ℕ → ℝ) : ℕ → ℝ
  | 0 => c⁻¹
  | k + 1 =>
    ∑ i : Fin (k + 1), (k.choose i.1 : ℝ) * invDerivBound c B i.1 *
      (∑ j : Fin (k - i.1 + 1), ((k - i.1).choose j.1 : ℝ) * invDerivBound c B j.1 *
        B (k - i.1 - j.1 + 1))
termination_by k => k
decreasing_by
  all_goals omega

/-- Nonnegativity of `invDerivBound c B k` whenever `0 < c` and `0 ≤ B`. -/
public theorem invDerivBound_nonneg {c : ℝ} (hc : 0 < c) {B : ℕ → ℝ} (hB : ∀ k, 0 ≤ B k) :
    ∀ k, 0 ≤ invDerivBound c B k
  | 0 => by rw [invDerivBound]; positivity
  | k + 1 => by
    rw [invDerivBound]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (invDerivBound_nonneg hc hB i.1)) (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (invDerivBound_nonneg hc hB j.1)) (hB _))
termination_by k => k
decreasing_by
  all_goals omega

/-- Pointwise `C^N` derivative bound for `y ↦ (f y)⁻¹` on an open set `s` where `c ≤ f` and
`‖iteratedFDeriv ℝ k f x‖ ≤ B k`. -/
public theorem norm_iteratedFDeriv_inv_on_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : IsOpen s) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f s)
    {c : ℝ} (hc : 0 < c) (hlo : ∀ x ∈ s, c ≤ f x)
    {B : ℕ → ℝ} (hB : ∀ k, 0 ≤ B k) (N : ℕ)
    (hbd : ∀ k ≤ N, ∀ x ∈ s, ‖iteratedFDeriv ℝ k f x‖ ≤ B k) :
    ∀ k ≤ N, ∀ x ∈ s, ‖iteratedFDeriv ℝ k (fun y ↦ (f y)⁻¹) x‖ ≤ invDerivBound c B k := by
  have hf_ne : ∀ x ∈ s, f x ≠ 0 := fun x hx ↦ (lt_of_lt_of_le hc (hlo x hx)).ne'
  have hinv_cd : ContDiffOn ℝ ∞ (fun y ↦ (f y)⁻¹) s := hf.inv hf_ne
  have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ f) s := by
    intro x hx
    have hcd_at : ContDiffAt ℝ ∞ f x := (hf x hx).contDiffAt (hs.mem_nhds hx)
    exact (hcd_at.fderiv_right (by simp)).contDiffWithinAt
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk x hx
    cases k with
    | zero =>
      rw [invDerivBound, norm_iteratedFDeriv_zero,
        Real.norm_of_nonneg (inv_nonneg.2 (by linarith [hlo x hx]))]
      exact inv_anti₀ hc (hlo x hx)
    | succ k =>
      have hfd_eq : fderiv ℝ (fun y ↦ (f y)⁻¹) =ᶠ[𝓝 x]
          fun y ↦ (-(f y)⁻¹) • ((f y)⁻¹ • fderiv ℝ f y) := by
        filter_upwards [hs.mem_nhds hx] with y hy
        have hdiff : DifferentiableAt ℝ f y :=
          ((hf y hy).contDiffAt (hs.mem_nhds hy)).differentiableAt (by simp)
        have h1 : HasFDerivAt (fun z ↦ (f z)⁻¹) (-(f y ^ 2)⁻¹ • fderiv ℝ f y) y :=
          (hasDerivAt_inv (hf_ne y hy)).comp_hasFDerivAt y hdiff.hasFDerivAt
        rw [h1.fderiv, smul_smul]
        congr 1; field_simp
      have heq_k : iteratedFDeriv ℝ k (fderiv ℝ (fun y ↦ (f y)⁻¹)) x =
          iteratedFDerivWithin ℝ k (fun y ↦ (-(f y)⁻¹) • ((f y)⁻¹ • fderiv ℝ f y)) s x := by
        rw [iteratedFDerivWithin_of_isOpen k hs hx]
        exact (hfd_eq.iteratedFDeriv ℝ k).eq_of_nhds
      rw [← norm_iteratedFDeriv_fderiv, heq_k]
      have hsmul1 := norm_iteratedFDerivWithin_smul_le (f := fun y ↦ -(f y)⁻¹)
        (g := fun y ↦ (f y)⁻¹ • fderiv ℝ f y) (N := ∞)
        hinv_cd.neg (hinv_cd.smul hfd_cd) hs.uniqueDiffOn hx (by simp) (n := k)
      refine hsmul1.trans ?_
      rw [invDerivBound, Finset.sum_range]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi_le : i.1 ≤ k := Nat.lt_succ_iff.1 i.2
      have h1 : ‖iteratedFDerivWithin ℝ i.1 (fun y ↦ -(f y)⁻¹) s x‖ ≤ invDerivBound c B i.1 := by
        rw [iteratedFDerivWithin_of_isOpen i.1 hs hx,
          show (fun y ↦ -(f y)⁻¹) = -(fun y ↦ (f y)⁻¹) from rfl, iteratedFDeriv_neg_apply,
          norm_neg]
        exact ih i.1 (by omega) (by omega) x hx
      have h2 : ‖iteratedFDerivWithin ℝ (k - i.1) (fun y ↦ (f y)⁻¹ • fderiv ℝ f y) s x‖ ≤
          ∑ j : Fin (k - i.1 + 1), ((k - i.1).choose j.1 : ℝ) * invDerivBound c B j.1 *
            B (k - i.1 - j.1 + 1) := by
        have hsmul2 := norm_iteratedFDerivWithin_smul_le (f := fun y ↦ (f y)⁻¹)
          (g := fderiv ℝ f) (N := ∞) hinv_cd hfd_cd hs.uniqueDiffOn hx (by simp) (n := k - i.1)
        refine hsmul2.trans ?_
        rw [Finset.sum_range]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj_le : j.1 ≤ k - i.1 := Nat.lt_succ_iff.1 j.2
        have h2a : ‖iteratedFDerivWithin ℝ j.1 (fun y ↦ (f y)⁻¹) s x‖ ≤
            invDerivBound c B j.1 := by
          rw [iteratedFDerivWithin_of_isOpen j.1 hs hx]
          exact ih j.1 (by omega) (by omega) x hx
        have h2b : ‖iteratedFDerivWithin ℝ (k - i.1 - j.1) (fderiv ℝ f) s x‖ ≤
            B (k - i.1 - j.1 + 1) := by
          rw [iteratedFDerivWithin_of_isOpen (k - i.1 - j.1) hs hx, norm_iteratedFDeriv_fderiv]
          exact hbd (k - i.1 - j.1 + 1) (by omega) x hx
        exact mul_le_mul (mul_le_mul_of_nonneg_left h2a (Nat.cast_nonneg _)) h2b
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (invDerivBound_nonneg hc hB j.1))
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (invDerivBound_nonneg hc hB i.1))

/-- Norm bound for the `n`-th iterated Fréchet derivative of a product map `y ↦ (f y, g y)`. -/
public theorem norm_iteratedFDeriv_prodMk_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : E → G} {n : ℕ} {x : E}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ‖iteratedFDeriv ℝ n (fun y ↦ (f y, g y)) x‖ ≤
      max ‖iteratedFDeriv ℝ n f x‖ ‖iteratedFDeriv ℝ n g x‖ := by
  rw [iteratedFDeriv_prodMk hf hg le_rfl]
  refine ContinuousMultilinearMap.opNorm_le_bound (le_max_of_le_left (norm_nonneg _)) fun m ↦ ?_
  rw [ContinuousMultilinearMap.prod_apply, Prod.norm_def]
  exact max_le
    ((iteratedFDeriv ℝ n f x).le_opNorm m |>.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)))
    ((iteratedFDeriv ℝ n g x).le_opNorm m |>.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)))

/-- The `k`-th iterated Fréchet derivative of the identity map has norm at most `1` for `k ≥ 1`. -/
public theorem norm_iteratedFDeriv_id_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (hk : 1 ≤ k) (x : E) :
    ‖iteratedFDeriv ℝ k (fun y : E ↦ y) x‖ ≤ 1 := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_one, fderiv_fun_id]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
    | succ k =>
      have h0 : iteratedFDeriv ℝ (k + 2) (fun y : E ↦ y) x = 0 := by
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
        have hf : (fderiv ℝ fun y : E ↦ y) = fun _ ↦ ContinuousLinearMap.id ℝ E := by
          funext y; exact fderiv_fun_id
        rw [hf, iteratedFDeriv_const_of_ne (by omega)]
        simp
      rw [h0, norm_zero]
      exact zero_le_one

/-- Uniform `C^K` derivative bounds for an implicit solution `h (θ y, y) = 0` on `ball 0 r_y`,
depending only on `(B, c_lo, r_s, r_y, K)`. -/
public theorem exists_implicit_deriv_bound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : ℕ → ℝ) (hB : ∀ k, 0 ≤ B k) {c_lo : ℝ} (hc : 0 < c_lo)
    {r_s r_y : ℝ} :
    ∀ K : ℕ, ∃ D : ℝ, 1 ≤ D ∧
      ∀ (h : ℝ × Y → ℝ) (θ : Y → ℝ),
        ContDiff ℝ ∞ h →
        ContDiffOn ℝ ∞ θ (ball 0 r_y) →
        (∀ y ∈ ball 0 r_y, |θ y| ≤ r_s) →
        (∀ y ∈ ball 0 r_y, h (θ y, y) = 0) →
        (∀ p ∈ closedBall (0 : ℝ) r_s ×ˢ closedBall (0 : Y) r_y,
          c_lo ≤ fderiv ℝ h p (1, 0)) →
        (∀ k, ∀ p ∈ closedBall (0 : ℝ) r_s ×ˢ closedBall (0 : Y) r_y,
          ‖iteratedFDeriv ℝ k h p‖ ≤ B k) →
        ∀ k ≤ K, ∀ y ∈ ball 0 r_y, ‖iteratedFDeriv ℝ k θ y‖ ≤ D := by
  intro K
  induction K with
  | zero =>
    refine ⟨max 1 r_s, le_max_left _ _, fun h θ _ _ hθ_bd _ _ _ k hk y hy ↦ ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact (hθ_bd y hy).trans (le_max_right _ _)
  | succ K ih =>
    obtain ⟨D₀, hD₀1, hIH⟩ := ih
    let M_K : ℝ := ∑ j ∈ Finset.range (K + 1), B (j + 1)
    have hMK_nn : 0 ≤ M_K := Finset.sum_nonneg fun j _ ↦ hB (j + 1)
    let B_comp : ℕ → ℝ := fun i ↦ (Nat.factorial i : ℝ) * M_K * D₀ ^ i
    have hBc_nn : ∀ i, 0 ≤ B_comp i := fun i ↦ by
      dsimp only [B_comp]; positivity
    let D_next : ℝ :=
      ∑ i ∈ Finset.range (K + 1), (K.choose i : ℝ) *
        invDerivBound c_lo B_comp i * B_comp (K - i)
    refine ⟨max D₀ D_next, hD₀1.trans (le_max_left _ _),
      fun h θ hh hθ hθ_bd hzero hhs_lo hh_bd k hk y hy ↦ ?_⟩
    rcases le_or_gt k K with hkK | hgt
    · exact (hIH h θ hh hθ hθ_bd hzero hhs_lo hh_bd k hkK y hy).trans (le_max_left _ _)
    · have hk_eq : k = K + 1 := by omega
      subst hk_eq
      -- Define `h_s (p) = ∂_s h (p)` and `h_y (p) = ∂_y h (p)`.
      let ev1 : (ℝ × Y →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Y))
      let inr : Y →L[ℝ] ℝ × Y := ContinuousLinearMap.inr ℝ ℝ Y
      let compInr : (ℝ × Y →L[ℝ] ℝ) →L[ℝ] (Y →L[ℝ] ℝ) :=
        ContinuousLinearMap.compL ℝ Y (ℝ × Y) ℝ |>.flip inr
      let hs_fn : ℝ × Y → ℝ := fun p ↦ ev1 (fderiv ℝ h p)
      let hy_fn : ℝ × Y → (Y →L[ℝ] ℝ) := fun p ↦ compInr (fderiv ℝ h p)
      have hev1_le : ‖ev1‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
        have h1 : ‖((1 : ℝ), (0 : Y))‖ = 1 := by simp [Prod.norm_def]
        simpa [ev1, h1] using L.le_opNorm ((1 : ℝ), (0 : Y))
      have hinr_le : ‖inr‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
        simp [inr, Prod.norm_def]
      have hcompInr_le : ‖compInr‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        have h1 := L.le_opNorm (inr v)
        have h2 : ‖inr v‖ ≤ ‖v‖ := by simp [inr, Prod.norm_def]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg L)) |>.trans_eq (by rw [one_mul])
      have hfd_h_cd : ContDiff ℝ ∞ (fderiv ℝ h) := hh.fderiv_right (by simp)
      have hhs_cd : ContDiff ℝ ∞ hs_fn := ev1.contDiff.comp hfd_h_cd
      have hhy_cd : ContDiff ℝ ∞ hy_fn := compInr.contDiff.comp hfd_h_cd
      have hhs_bd : ∀ j ≤ K, ∀ p ∈ closedBall (0 : ℝ) r_s ×ˢ closedBall (0 : Y) r_y,
          ‖iteratedFDeriv ℝ j hs_fn p‖ ≤ M_K := fun j hj p hp ↦ by
        have h1 : iteratedFDeriv ℝ j hs_fn p =
            ev1.compContinuousMultilinearMap (iteratedFDeriv ℝ j (fderiv ℝ h) p) :=
          ev1.iteratedFDeriv_comp_left hfd_h_cd.contDiffAt (by simp)
        rw [h1]
        have h2 := ev1.norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ j (fderiv ℝ h) p)
        rw [norm_iteratedFDeriv_fderiv] at h2
        calc ‖ev1.compContinuousMultilinearMap (iteratedFDeriv ℝ j (fderiv ℝ h) p)‖
            ≤ 1 * ‖iteratedFDeriv ℝ (j + 1) h p‖ :=
              h2.trans (mul_le_mul_of_nonneg_right hev1_le (norm_nonneg _))
          _ ≤ B (j + 1) := by simpa using hh_bd (j + 1) p hp
          _ ≤ M_K := Finset.single_le_sum (fun m _ ↦ hB (m + 1)) (Finset.mem_range.2 (by omega))
      have hhy_bd : ∀ j ≤ K, ∀ p ∈ closedBall (0 : ℝ) r_s ×ˢ closedBall (0 : Y) r_y,
          ‖iteratedFDeriv ℝ j hy_fn p‖ ≤ M_K := fun j hj p hp ↦ by
        have h1 : iteratedFDeriv ℝ j hy_fn p =
            compInr.compContinuousMultilinearMap (iteratedFDeriv ℝ j (fderiv ℝ h) p) :=
          compInr.iteratedFDeriv_comp_left hfd_h_cd.contDiffAt (by simp)
        rw [h1]
        have h2 := compInr.norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ j (fderiv ℝ h) p)
        rw [norm_iteratedFDeriv_fderiv] at h2
        calc ‖compInr.compContinuousMultilinearMap (iteratedFDeriv ℝ j (fderiv ℝ h) p)‖
            ≤ 1 * ‖iteratedFDeriv ℝ (j + 1) h p‖ :=
              h2.trans (mul_le_mul_of_nonneg_right hcompInr_le (norm_nonneg _))
          _ ≤ B (j + 1) := by simpa using hh_bd (j + 1) p hp
          _ ≤ M_K := Finset.single_le_sum (fun m _ ↦ hB (m + 1)) (Finset.mem_range.2 (by omega))
      -- Graph map `p_fn z = (θ z, z)` and its derivative bounds on `ball 0 r_y`.
      let p_fn : Y → ℝ × Y := fun z ↦ (θ z, z)
      have hp_cd : ContDiffOn ℝ ∞ p_fn (ball 0 r_y) := hθ.prodMk contDiff_id.contDiffOn
      have hp_mem : ∀ z ∈ ball 0 r_y,
          p_fn z ∈ closedBall (0 : ℝ) r_s ×ˢ closedBall (0 : Y) r_y := fun z hz ↦ by
        refine ⟨?_, ball_subset_closedBall hz⟩
        simpa [mem_closedBall, dist_zero_right] using hθ_bd z hz
      have hp_deriv_bd : ∀ i, 1 ≤ i → i ≤ K → ∀ z ∈ ball 0 r_y,
          ‖iteratedFDerivWithin ℝ i p_fn (ball 0 r_y) z‖ ≤ D₀ ^ i := fun i hi1 hiK z hz ↦ by
        rw [iteratedFDerivWithin_of_isOpen i isOpen_ball hz]
        have hθ_at : ContDiffAt ℝ i θ z :=
          ((hθ z hz).contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by simp)
        have h1 := norm_iteratedFDeriv_prodMk_le hθ_at contDiffAt_id
        have h2 : ‖iteratedFDeriv ℝ i θ z‖ ≤ D₀ :=
          hIH h θ hh hθ hθ_bd hzero hhs_lo hh_bd i hiK z hz
        have h3 : ‖iteratedFDeriv ℝ i (fun w : Y ↦ w) z‖ ≤ D₀ :=
          (norm_iteratedFDeriv_id_le hi1 z).trans hD₀1
        have hDpow : D₀ ≤ D₀ ^ i := by
          simpa using pow_le_pow_right₀ hD₀1 hi1
        exact h1.trans ((max_le h2 h3).trans hDpow)
      -- Composition bounds for `hs_fn ∘ p_fn` and `hy_fn ∘ p_fn` on `ball 0 r_y`.
      have hhs_comp_bd : ∀ i ≤ K, ∀ z ∈ ball 0 r_y,
          ‖iteratedFDeriv ℝ i (hs_fn ∘ p_fn) z‖ ≤ B_comp i := fun i hi z hz ↦ by
        rw [← iteratedFDerivWithin_of_isOpen i isOpen_ball hz]
        exact norm_iteratedFDerivWithin_comp_le (s := ball 0 r_y) (t := Set.univ) (N := ∞)
          hhs_cd.contDiffOn hp_cd (by simp) uniqueDiffOn_univ isOpen_ball.uniqueDiffOn
          (Set.mapsTo_univ _ _) hz
          (fun j hj ↦ by
            rw [iteratedFDerivWithin_univ]
            exact hhs_bd j (hj.trans hi) (p_fn z) (hp_mem z hz))
          (fun j hj1 hji ↦ hp_deriv_bd j hj1 (hji.trans hi) z hz)
      have hhy_comp_bd : ∀ i ≤ K, ∀ z ∈ ball 0 r_y,
          ‖iteratedFDeriv ℝ i (hy_fn ∘ p_fn) z‖ ≤ B_comp i := fun i hi z hz ↦ by
        rw [← iteratedFDerivWithin_of_isOpen i isOpen_ball hz]
        exact norm_iteratedFDerivWithin_comp_le (s := ball 0 r_y) (t := Set.univ) (N := ∞)
          hhy_cd.contDiffOn hp_cd (by simp) uniqueDiffOn_univ isOpen_ball.uniqueDiffOn
          (Set.mapsTo_univ _ _) hz
          (fun j hj ↦ by
            rw [iteratedFDerivWithin_univ]
            exact hhy_bd j (hj.trans hi) (p_fn z) (hp_mem z hz))
          (fun j hj1 hji ↦ hp_deriv_bd j hj1 (hji.trans hi) z hz)
      -- Inverse bound for `(hs_fn ∘ p_fn)⁻¹` on `ball 0 r_y`.
      have hhs_comp_cd : ContDiffOn ℝ ∞ (hs_fn ∘ p_fn) (ball 0 r_y) :=
        hhs_cd.comp_contDiffOn hp_cd
      have hhy_comp_cd : ContDiffOn ℝ ∞ (hy_fn ∘ p_fn) (ball 0 r_y) :=
        hhy_cd.comp_contDiffOn hp_cd
      have hinv_bd := norm_iteratedFDeriv_inv_on_le isOpen_ball hhs_comp_cd hc
        (fun z hz ↦ hhs_lo (p_fn z) (hp_mem z hz)) hBc_nn K hhs_comp_bd
      -- Formula `fderiv ℝ θ z = -(hs_fn (p_fn z))⁻¹ • hy_fn (p_fn z)` on `ball 0 r_y`.
      have hfd_θ : fderiv ℝ θ =ᶠ[𝓝 y]
          fun z ↦ (-(hs_fn (p_fn z))⁻¹) • hy_fn (p_fn z) := by
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz
        have hcomp_zero : (fun w ↦ h (p_fn w)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hzero
        have hdiff_θ : DifferentiableAt ℝ θ z :=
          ((hθ z hz).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
        have hdiff_p : HasFDerivAt p_fn ((fderiv ℝ θ z).prod (ContinuousLinearMap.id ℝ Y)) z :=
          hdiff_θ.hasFDerivAt.prodMk (hasFDerivAt_id z)
        have hdiff_h : HasFDerivAt h (fderiv ℝ h (p_fn z)) (p_fn z) :=
          (hh.differentiable (by simp) (p_fn z)).hasFDerivAt
        have hchain := (hdiff_h.comp z hdiff_p).congr_of_eventuallyEq hcomp_zero.symm
        have hfd0 : fderiv ℝ (fun _ : Y ↦ (0 : ℝ)) z = 0 := fderiv_const_apply (0 : ℝ)
        have hsum_zero :
            (fderiv ℝ h (p_fn z)).comp ((fderiv ℝ θ z).prod (ContinuousLinearMap.id ℝ Y)) = 0 := by
          have hfd_eq := hchain.fderiv
          rw [hfd0] at hfd_eq
          exact hfd_eq.symm
        have hhs_ne : hs_fn (p_fn z) ≠ 0 :=
          (lt_of_lt_of_le hc (hhs_lo (p_fn z) (hp_mem z hz))).ne'
        ext v
        have hv0 := congrArg (fun L : Y →L[ℝ] ℝ ↦ L v) hsum_zero
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, zero_apply] at hv0
        have hdecomp : (fderiv ℝ θ z v, v) = (fderiv ℝ θ z v) • ((1 : ℝ), (0 : Y)) + inr v := by
          ext <;> simp [inr]
        rw [hdecomp, map_add, map_smul, smul_eq_mul] at hv0
        have hlin : hs_fn (p_fn z) * fderiv ℝ θ z v + hy_fn (p_fn z) v = 0 := by
          simpa [hs_fn, hy_fn, ev1, compInr, mul_comm] using hv0
        simp only [smul_apply, smul_eq_mul]
        exact eq_of_sub_eq_zero (by
          have h1 : hs_fn (p_fn z) *
              (fderiv ℝ θ z v - -(hs_fn (p_fn z))⁻¹ * hy_fn (p_fn z) v) = 0 := by
            calc hs_fn (p_fn z) * (fderiv ℝ θ z v - -(hs_fn (p_fn z))⁻¹ * hy_fn (p_fn z) v)
                = hs_fn (p_fn z) * fderiv ℝ θ z v +
                    (hs_fn (p_fn z) * (hs_fn (p_fn z))⁻¹) * hy_fn (p_fn z) v := by ring
              _ = hs_fn (p_fn z) * fderiv ℝ θ z v + hy_fn (p_fn z) v := by
                    rw [mul_inv_cancel₀ hhs_ne, one_mul]
              _ = 0 := hlin
          exact (mul_eq_zero.1 h1).resolve_left hhs_ne)
      -- Bound `‖iteratedFDeriv ℝ (K + 1) θ y‖ = ‖iteratedFDeriv ℝ K (fderiv ℝ θ) y‖`.
      have heq_K : iteratedFDeriv ℝ K (fderiv ℝ θ) y =
          iteratedFDerivWithin ℝ K (fun z ↦ (-(hs_fn (p_fn z))⁻¹) • hy_fn (p_fn z))
            (ball 0 r_y) y := by
        rw [iteratedFDerivWithin_of_isOpen K isOpen_ball hy]
        exact (hfd_θ.iteratedFDeriv ℝ K).eq_of_nhds
      rw [← norm_iteratedFDeriv_fderiv, heq_K]
      have hinv_cd : ContDiffOn ℝ ∞ (fun z ↦ -(hs_fn (p_fn z))⁻¹) (ball 0 r_y) :=
        (hhs_comp_cd.inv fun z hz ↦ (lt_of_lt_of_le hc (hhs_lo (p_fn z) (hp_mem z hz))).ne').neg
      have hsmul := norm_iteratedFDerivWithin_smul_le hinv_cd hhy_comp_cd
        isOpen_ball.uniqueDiffOn hy (by simp) (n := K)
      refine (hsmul.trans (Finset.sum_le_sum fun i hi ↦ ?_)).trans (le_max_right _ _)
      have hi_le : i ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have ha : ‖iteratedFDerivWithin ℝ i (fun z ↦ -(hs_fn (p_fn z))⁻¹) (ball 0 r_y) y‖ ≤
          invDerivBound c_lo B_comp i := by
        rw [iteratedFDerivWithin_of_isOpen i isOpen_ball hy,
          show (fun z ↦ -(hs_fn (p_fn z))⁻¹) = -(fun z ↦ (hs_fn (p_fn z))⁻¹) from rfl,
          iteratedFDeriv_neg_apply, norm_neg]
        exact hinv_bd i hi_le y hy
      have hb : ‖iteratedFDerivWithin ℝ (K - i) (hy_fn ∘ p_fn) (ball 0 r_y) y‖ ≤
          B_comp (K - i) := by
        rw [iteratedFDerivWithin_of_isOpen (K - i) isOpen_ball hy]
        exact hhy_comp_bd (K - i) (by omega) y hy
      exact mul_le_mul (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)) hb
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (invDerivBound_nonneg hc hBc_nn i))

/-- Hadamard 1D quadratic factorization at a critical point: if `g' = h`, `h' = h_s` with `h_s`
continuous, and `h θ = 0`, then
`g s - g θ = (s - θ) ^ 2 * ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * h_s ((1 - t) * θ + t * s)`. -/
public theorem hadamard_quad_eq {g h h_s : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (h t) t) (hh : ∀ t, HasDerivAt h (h_s t) t)
    (hhs_cont : Continuous h_s) {θ : ℝ} (hθ : h θ = 0) (s : ℝ) :
    g s - g θ = (s - θ) ^ 2 *
      ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * h_s ((1 - t) * θ + t * s) := by
  set d := s - θ
  let γ : ℝ → ℝ := fun t ↦ (1 - t) * θ + t * s
  have hγ_deriv : ∀ t, HasDerivAt γ d t := fun t ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * θ + t * s)
        (((0 - 1) * θ) + (1 * s)) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const θ).add
        ((hasDerivAt_id t).mul_const s)
    convert h1 using 1; dsimp only [d]; ring
  let F : ℝ → ℝ := fun t ↦ g (γ t) + (1 - t) * d * h (γ t)
  have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((1 - t) * d ^ 2 * h_s (γ t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun t ↦ g (γ t)) (h (γ t) * d) t := (hg (γ t)).comp t (hγ_deriv t)
    have h2 : HasDerivAt (fun t ↦ (1 - t) * d) (-d) t := by
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
      convert hsub.mul_const d using 1; ring
    have h3 : HasDerivAt (fun t ↦ h (γ t)) (h_s (γ t) * d) t := (hh (γ t)).comp t (hγ_deriv t)
    have h4 := h1.add (h2.mul h3)
    convert h4 using 1; ring
  have hint_cont : Continuous (fun t : ℝ ↦ (1 - t) * d ^ 2 * h_s (γ t)) := by
    have hγ_c : Continuous γ := ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
    exact ((continuous_const.sub continuous_id).mul continuous_const).mul (hhs_cont.comp hγ_c)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hint_cont.intervalIntegrable 0 1)
  have hF1 : F 1 = g s := by simp [F, γ]
  have hF0 : F 0 = g θ := by simp [F, γ, hθ]
  rw [hF1, hF0, intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc] at hftc
  rw [← hftc, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  ring

end InverseAndImplicit

/-! ### Section 3: Coordinate Splitting -/

section CoordinateSplitting

private theorem phaseTail_eq {m : ℕ} (z : CoordinateSpace ((m + 1) + (m + 1))) :
    phaseTail z =
      phaseJoin m
        (((EuclideanSpace.consEquivL ℝ m).symm (phaseFst z)).2,
         ((EuclideanSpace.consEquivL ℝ m).symm (phaseSnd z)).2) := by
  have hfst : EuclideanSpace.consEquivL ℝ m
      (phaseFst z 0, ((EuclideanSpace.consEquivL ℝ m).symm (phaseFst z)).2) = phaseFst z := by
    have h0 : phaseFst z 0 = ((EuclideanSpace.consEquivL ℝ m).symm (phaseFst z)).1 := by
      simp [EuclideanSpace.consEquivL_symm_apply_fst]
    rw [h0, Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply]
  have hsnd : EuclideanSpace.consEquivL ℝ m
      (phaseSnd z 0, ((EuclideanSpace.consEquivL ℝ m).symm (phaseSnd z)).2) = phaseSnd z := by
    have h0 : phaseSnd z 0 = ((EuclideanSpace.consEquivL ℝ m).symm (phaseSnd z)).1 := by
      simp [EuclideanSpace.consEquivL_symm_apply_fst]
    rw [h0, Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply]
  have hz : z = phaseJoin (m + 1)
      (EuclideanSpace.consEquivL ℝ m
        (phaseFst z 0, ((EuclideanSpace.consEquivL ℝ m).symm (phaseFst z)).2),
       EuclideanSpace.consEquivL ℝ m
        (phaseSnd z 0, ((EuclideanSpace.consEquivL ℝ m).symm (phaseSnd z)).2)) := by
    rw [hfst, hsnd, phaseJoin_phaseFst_phaseSnd]
  conv_lhs => rw [hz]
  exact phaseTail_phaseJoin_cons _ _ _ _

/-- Linear equivalence isolating the `0`-th frequency coordinate `ζ₀` from `(x₀, x', ζ')`. -/
public def splitSndZero (m : ℕ) :
    CoordinateSpace ((m + 1) + (m + 1)) ≃L[ℝ] ℝ × (ℝ × CoordinateSpace (m + m)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ (phaseSnd z 0, (phaseFst z 0, phaseTail z))
      invFun := fun p ↦
        phaseJoin (m + 1)
          (EuclideanSpace.consEquivL ℝ m (p.2.1, phaseFst p.2.2),
           EuclideanSpace.consEquivL ℝ m (p.1, phaseSnd p.2.2))
      map_add' := fun z w ↦ by
        refine Prod.ext (by simp [phaseSnd_add]) (Prod.ext (by simp [phaseFst_add]) ?_)
        dsimp only [Prod.snd_add]
        rw [phaseTail_eq, phaseTail_eq, phaseTail_eq, phaseFst_add, phaseSnd_add, map_add, map_add,
          Prod.snd_add, Prod.snd_add, ← map_add (phaseJoin m)]
        rfl
      map_smul' := fun r z ↦ by
        refine Prod.ext (by simp [phaseSnd_smul]) (Prod.ext (by simp [phaseFst_smul]) ?_)
        dsimp only [Prod.smul_snd, RingHom.id_apply]
        rw [phaseTail_eq, phaseTail_eq, phaseFst_smul, phaseSnd_smul, map_smul, map_smul,
          Prod.smul_snd, Prod.smul_snd, ← map_smul (phaseJoin m)]
        rfl
      left_inv := fun z ↦ by
        have hfst : EuclideanSpace.consEquivL ℝ m
            (phaseFst z 0, ((EuclideanSpace.consEquivL ℝ m).symm (phaseFst z)).2) =
            phaseFst z := by
          have h0 : phaseFst z 0 = ((EuclideanSpace.consEquivL ℝ m).symm (phaseFst z)).1 := by
            simp [EuclideanSpace.consEquivL_symm_apply_fst]
          rw [h0, Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply]
        have hsnd : EuclideanSpace.consEquivL ℝ m
            (phaseSnd z 0, ((EuclideanSpace.consEquivL ℝ m).symm (phaseSnd z)).2) =
            phaseSnd z := by
          have h0 : phaseSnd z 0 = ((EuclideanSpace.consEquivL ℝ m).symm (phaseSnd z)).1 := by
            simp [EuclideanSpace.consEquivL_symm_apply_fst]
          rw [h0, Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply]
        dsimp only
        rw [phaseTail_eq, phaseFst_phaseJoin, phaseSnd_phaseJoin, hfst, hsnd,
          phaseJoin_phaseFst_phaseSnd]
      right_inv := fun p ↦ by
        rcases p with ⟨s, x₀, z'⟩
        dsimp only
        simp only [phaseSnd_phaseJoin, phaseFst_phaseJoin, EuclideanSpace.consEquivL_apply_zero,
          phaseTail_phaseJoin_cons, phaseJoin_phaseFst_phaseSnd] }

@[simp]
public theorem splitSndZero_apply (m : ℕ) (z : CoordinateSpace ((m + 1) + (m + 1))) :
    splitSndZero m z = (phaseSnd z 0, (phaseFst z 0, phaseTail z)) := by rfl

@[simp]
public theorem splitSndZero_symm_apply (m : ℕ) (s x₀ : ℝ) (z' : CoordinateSpace (m + m)) :
    (splitSndZero m).symm (s, (x₀, z')) =
      phaseJoin (m + 1)
        (EuclideanSpace.consEquivL ℝ m (x₀, phaseFst z'),
         EuclideanSpace.consEquivL ℝ m (s, phaseSnd z')) := by rfl

@[simp]
public theorem splitSndZero_symm_one_zero (m : ℕ) :
    (splitSndZero m).symm ((1 : ℝ), (0 : ℝ × CoordinateSpace (m + m))) = phaseSndZeroVec m := by
  change phaseJoin (m + 1)
      (EuclideanSpace.consEquivL ℝ m (0, phaseFst (0 : CoordinateSpace (m + m))),
       EuclideanSpace.consEquivL ℝ m (1, phaseSnd (0 : CoordinateSpace (m + m)))) =
    phaseJoin (m + 1) (0, coordZeroVec m)
  congr 1
  apply Prod.ext
  · ext i
    cases i using Fin.cases with
    | zero => simp [EuclideanSpace.consEquivL_apply_zero]
    | succ j => simp [EuclideanSpace.consEquivL_apply_succ]
  · ext i
    cases i using Fin.cases with
    | zero => simp [EuclideanSpace.consEquivL_apply_zero, coordZeroVec]
    | succ j => simp [EuclideanSpace.consEquivL_apply_succ, coordZeroVec]

/-- Operator-norm bound `‖splitSndZero m z‖ ≤ ‖z‖`. -/
public theorem norm_splitSndZero_le (m : ℕ) (z : CoordinateSpace ((m + 1) + (m + 1))) :
    ‖splitSndZero m z‖ ≤ ‖z‖ := by
  rw [splitSndZero_apply, Prod.norm_def, Prod.norm_def]
  have hs : ‖phaseSnd z 0‖ ≤ ‖z‖ :=
    (PiLp.norm_apply_le (phaseSnd z) 0).trans (norm_phaseSnd_le z)
  have hx : ‖phaseFst z 0‖ ≤ ‖z‖ :=
    (PiLp.norm_apply_le (phaseFst z) 0).trans (norm_phaseFst_le z)
  have ht : ‖phaseTail z‖ ≤ ‖z‖ := by
    have hsq : ‖phaseTail z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [phaseTail_eq, phaseJoin_norm_sq, phaseFst_phaseJoin, phaseSnd_phaseJoin]
      have hz := phaseJoin_norm_sq z
      have h1 : ‖((EuclideanSpace.consEquivL ℝ m).symm (phaseFst z)).2‖ ^ 2 ≤
          ‖phaseFst z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        simp only [EuclideanSpace.consEquivL_symm_apply_snd]
        linarith [sq_nonneg ‖phaseFst z 0‖]
      have h2 : ‖((EuclideanSpace.consEquivL ℝ m).symm (phaseSnd z)).2‖ ^ 2 ≤
          ‖phaseSnd z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        simp only [EuclideanSpace.consEquivL_symm_apply_snd]
        linarith [sq_nonneg ‖phaseSnd z 0‖]
      linarith
    nlinarith [norm_nonneg (phaseTail z), norm_nonneg z]
  exact max_le hs (max_le hx ht)

/-- Inverse operator-norm bound `‖(splitSndZero m).symm p‖ ≤ 2 * ‖p‖`. -/
public theorem norm_splitSndZero_symm_le (m : ℕ) (p : ℝ × (ℝ × CoordinateSpace (m + m))) :
    ‖(splitSndZero m).symm p‖ ≤ 2 * ‖p‖ := by
  rcases p with ⟨s, x₀, z'⟩
  have hsq : ‖(splitSndZero m).symm (s, (x₀, z'))‖ ^ 2 ≤ (2 * ‖(s, (x₀, z'))‖) ^ 2 := by
    rw [splitSndZero_symm_apply, phaseJoin_norm_sq, phaseFst_phaseJoin, phaseSnd_phaseJoin]
    have h1 : ‖EuclideanSpace.consEquivL ℝ m (x₀, phaseFst z')‖ ^ 2 =
        x₀ ^ 2 + ‖phaseFst z'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
      simp [EuclideanSpace.consEquivL_apply_zero, EuclideanSpace.consEquivL_apply_succ, sq_abs]
    have h2 : ‖EuclideanSpace.consEquivL ℝ m (s, phaseSnd z')‖ ^ 2 =
        s ^ 2 + ‖phaseSnd z'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
      simp [EuclideanSpace.consEquivL_apply_zero, EuclideanSpace.consEquivL_apply_succ, sq_abs]
    have hz' := phaseJoin_norm_sq z'
    have hs_le : |s| ≤ ‖(s, (x₀, z'))‖ := by
      simp [Real.norm_eq_abs]
    have hx_le : |x₀| ≤ ‖(s, (x₀, z'))‖ := by
      simp [Real.norm_eq_abs, Prod.norm_def]
    have hz_le : ‖z'‖ ≤ ‖(s, (x₀, z'))‖ := by
      simp [Prod.norm_def]
    have hs2 : s ^ 2 ≤ ‖(s, (x₀, z'))‖ ^ 2 := by
      nlinarith [sq_abs s, abs_nonneg s, norm_nonneg (s, (x₀, z'))]
    have hx2 : x₀ ^ 2 ≤ ‖(s, (x₀, z'))‖ ^ 2 := by
      nlinarith [sq_abs x₀, abs_nonneg x₀, norm_nonneg (s, (x₀, z'))]
    have hz2 : ‖z'‖ ^ 2 ≤ ‖(s, (x₀, z'))‖ ^ 2 := by
      nlinarith [norm_nonneg z', norm_nonneg (s, (x₀, z'))]
    nlinarith [sq_nonneg ‖(s, (x₀, z'))‖]
  nlinarith [norm_nonneg ((splitSndZero m).symm (s, (x₀, z'))), norm_nonneg (s, (x₀, z'))]

end CoordinateSplitting

end PaperLib.Analysis.Pseudodifferential

end
