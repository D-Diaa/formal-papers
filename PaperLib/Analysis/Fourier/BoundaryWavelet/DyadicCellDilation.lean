module

public import PaperLib.Analysis.Fourier.BoundaryWavelet.Basic
public import PaperLib.Analysis.Fourier.BoundaryWavelet.HermiteSpline
public import PaperLib.Analysis.Fourier.BoundaryWavelet.AffineRescale
public import PaperLib.Analysis.Fourier.BoundaryWavelet.OrthogonalSplineBlock
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Dyadic Cell Dilations and Interior Knot Prototypes for Boundary Wavelets

Given an `OrthogonalSplineSeed m` of refinement exponent `K ≥ 2`, this module constructs the
global `C^m` interior knot prototype `midKnotFun` / `midKnotSpline`, extracts a continuous
`C^m([0, 1])` orthonormal basis `bubbleBasis` of `S.bubbleSubmodule` from its Hermite knot jets,
and defines the `L^2`-normalized dyadic cell dilation `cellDilate` and interior knot dilation
`midKnotDilate` along with their exact pointwise, `L^∞` norm, `L^2` inner-product, smoothness,
and level-composition identities.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### Shared Dyadic Grid and Affine Shift Helpers -/

private theorem two_pow_mul_zpow_neg_local (N : ℕ) :
    (2 : ℝ) ^ N * (2 : ℝ) ^ (-(N : ℤ)) = 1 := by
  rw [← zpow_natCast (2 : ℝ) N, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]

/-- Every point of `[0, 1]` belongs to at least one closed level-`N` dyadic cell. -/
theorem exists_dyadic_cell_mem (N : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ j : Fin (2 ^ N), x ∈ Set.Icc ((j.1 : ℝ) * (2 : ℝ) ^ (-(N : ℤ)))
      (((j.1 : ℝ) + 1) * (2 : ℝ) ^ (-(N : ℤ))) := by
  let h : ℝ := (2 : ℝ) ^ (-(N : ℤ))
  have hh : 0 < h := by positivity
  have hmul : (2 : ℝ) ^ N * h = 1 := two_pow_mul_zpow_neg_local N
  let j0 : ℕ := min (Nat.floor ((2 : ℝ) ^ N * x)) (2 ^ N - 1)
  refine ⟨⟨j0, lt_of_le_of_lt (min_le_right _ _)
    (Nat.sub_lt (pow_pos (by norm_num) N) Nat.one_pos)⟩, ?_, ?_⟩
  · dsimp only
    have hle : (j0 : ℝ) ≤ (2 : ℝ) ^ N * x :=
      le_trans (Nat.cast_le.2 (min_le_left _ _)) (Nat.floor_le (mul_nonneg (by positivity) hx.1))
    have h1 := mul_le_mul_of_nonneg_right hle hh.le
    rw [mul_assoc, mul_comm x, ← mul_assoc, hmul, one_mul] at h1
    exact h1
  · dsimp only
    have hle : (2 : ℝ) ^ N * x ≤ (j0 : ℝ) + 1 := by
      by_cases hfl : Nat.floor ((2 : ℝ) ^ N * x) ≤ 2 ^ N - 1
      · rw [show j0 = Nat.floor ((2 : ℝ) ^ N * x) from min_eq_left hfl]
        exact le_of_lt (Nat.lt_floor_add_one _)
      · have hj0 : j0 = 2 ^ N - 1 := min_eq_right (le_of_not_ge hfl)
        have h1 : (j0 : ℝ) + 1 = (2 : ℝ) ^ N := by
          rw [hj0]
          exact_mod_cast Nat.sub_add_cancel (Nat.one_le_pow N 2 (by norm_num))
        rw [h1]; nlinarith [hx.2, show (0 : ℝ) < (2 : ℝ) ^ N by positivity]
    have h1 := mul_le_mul_of_nonneg_right hle hh.le
    rw [mul_assoc, mul_comm x, ← mul_assoc, hmul, one_mul] at h1
    exact h1

/-- An affine dyadic shift and rescaling of a level-`K` dyadic Hermite spline whose unsupported
boundary jets vanish agrees on `[0, 1]` with a level-`(K * (n + 1))` dyadic Hermite spline. -/
theorem affine_shift_dyadicHermite_Icc {m K n : ℕ} (scale : ℝ) (c : ℕ)
    (jets : Fin (2 ^ K + 1) → Fin (m + 1) → ℝ)
    (hL : c = 0 ∨ jets ⟨0, Nat.succ_pos _⟩ = 0)
    (hR : 2 ^ (K * (n + 1)) ≤ c + 2 ^ K ∨ jets ⟨2 ^ K, Nat.lt_succ_self _⟩ = 0) :
    ∃ jets' : Fin (2 ^ (K * (n + 1)) + 1) → Fin (m + 1) → ℝ,
      ∀ x ∈ Set.Icc (0 : ℝ) 1, dyadicHermiteSpline m (K * (n + 1)) jets' x =
        scale * dyadicHermiteSpline m K jets
          ((2 : ℝ) ^ (K * n) * x - (c : ℝ) * (2 : ℝ) ^ (-(K : ℤ))) := by
  let N1 : ℕ := K * (n + 1)
  have hstep : (2 : ℝ) ^ (K * n) * (2 : ℝ) ^ (-(N1 : ℤ)) = (2 : ℝ) ^ (-(K : ℤ)) := by
    rw [show N1 = K * n + K by dsimp only [N1]; ring, Nat.cast_add, neg_add, zpow_add₀ two_ne_zero,
      ← mul_assoc, two_pow_mul_zpow_neg_local, one_mul]
  have hN1_pow : (2 : ℝ) ^ N1 = (2 : ℝ) ^ (K * n) * (2 : ℝ) ^ K := by
    dsimp only [N1]; rw [mul_add, mul_one, pow_add]
  let jets' : Fin (2 ^ N1 + 1) → Fin (m + 1) → ℝ := fun j s ↦
    if hj : c ≤ j.1 ∧ j.1 ≤ c + 2 ^ K then
      scale * ((2 : ℝ) ^ (K * n)) ^ s.1 * jets ⟨j.1 - c, by omega⟩ s
    else 0
  refine ⟨jets', fun x hx ↦ ?_⟩
  rcases exists_dyadic_cell_mem N1 hx with ⟨j, hj_mem⟩
  have hj_mem' : x ∈ Set.Icc ((j.1 : ℝ) * (2 : ℝ) ^ (-(N1 : ℤ)))
      (((j.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(N1 : ℤ))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hj_mem
  have hsc1 : (j.1 : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) ≤ (2 : ℝ) ^ (K * n) * x := by
    have := mul_le_mul_of_nonneg_left hj_mem'.1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (K * n))
    rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (K * n)), mul_assoc, hstep] at this
    nlinarith
  have hsc2 : (2 : ℝ) ^ (K * n) * x ≤ ((j.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) := by
    have := mul_le_mul_of_nonneg_left hj_mem'.2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (K * n))
    have heq : (2 : ℝ) ^ (K * n) * (((j.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(N1 : ℤ))) =
        ((j.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) := by rw [← hstep]; ring
    linarith
  by_cases hjL : j.1 < c
  · have hjets0 : jets ⟨0, Nat.succ_pos _⟩ = 0 := hL.resolve_left (by omega)
    have h0L : jets' ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = 0 := by
      ext s; simp only [jets', Pi.zero_apply]; split_ifs with h <;> [omega; rfl]
    have h0R : jets' ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = 0 := by
      ext s; simp only [jets', Pi.zero_apply]; split_ifs with h
      · rw [show (⟨j.1 + 1 - c, by omega⟩ : Fin (2 ^ K + 1)) = ⟨0, Nat.succ_pos _⟩ from
          Fin.ext (by dsimp; omega), hjets0, Pi.zero_apply, mul_zero]
      · rfl
    have hle : ((j.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) ≤ (c : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hjL) (by positivity)
    rw [dyadicHermiteSpline_eq_zero_on_interval j.2 h0L h0R hj_mem',
      dyadicHermiteSpline_eq_zero_of_le_zero hjets0 (by linarith), mul_zero]
  · by_cases hjR : c + 2 ^ K ≤ j.1
    · have hjets1 : jets ⟨2 ^ K, Nat.lt_succ_self _⟩ = 0 :=
        hR.resolve_left (by have : j.1 < 2 ^ (K * (n + 1)) := j.2; omega)
      have h0L : jets' ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = 0 := by
        ext s; simp only [jets', Pi.zero_apply]; split_ifs with h
        · rw [show (⟨j.1 - c, by omega⟩ : Fin (2 ^ K + 1)) = ⟨2 ^ K, Nat.lt_succ_self _⟩ from
            Fin.ext (by dsimp; omega), hjets1, Pi.zero_apply, mul_zero]
        · rfl
      have h0R : jets' ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = 0 := by
        ext s; simp only [jets', Pi.zero_apply]; split_ifs with h <;> [omega; rfl]
      have hge : (c : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) + 1 ≤ (j.1 : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) := by
        calc (c : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) + 1
            = ((c + 2 ^ K : ℕ) : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) := by
                push_cast; rw [add_mul, two_pow_mul_zpow_neg_local K]
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hjR) (by positivity)
      rw [dyadicHermiteSpline_eq_zero_on_interval j.2 h0L h0R hj_mem',
        dyadicHermiteSpline_eq_zero_of_one_le hjets1 (by linarith), mul_zero]
    · let q : ℕ := j.1 - c
      have hq : q < 2 ^ K := by omega
      have hcq : (c : ℝ) + (q : ℝ) = (j.1 : ℝ) := by
        exact_mod_cast Nat.add_sub_of_le (not_lt.1 hjL)
      have hu : (2 : ℝ) ^ (K * n) * x - (c : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) ∈
          Set.Icc ((q : ℝ) * (2 : ℝ) ^ (-(K : ℤ)))
            (((q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(K : ℤ))) := by
        push_cast at hsc2 ⊢; rw [← hcq, add_mul] at hsc1; rw [← hcq] at hsc2
        exact ⟨by linarith, by linarith⟩
      rw [dyadicHermiteSpline_on_cell m N1 jets' j.2 hj_mem',
        dyadicHermiteSpline_on_cell m K jets hq hu]
      have hjet : ∀ (k0 : Fin (2 ^ N1 + 1)) (hk : c ≤ k0.1 ∧ k0.1 ≤ c + 2 ^ K),
          (fun s : Fin (m + 1) ↦ ((2 : ℝ) ^ (-(N1 : ℤ))) ^ s.1 * jets' k0 s) =
          scale • fun s : Fin (m + 1) ↦
            ((2 : ℝ) ^ (-(K : ℤ))) ^ s.1 * jets ⟨k0.1 - c, by omega⟩ s := fun k0 hk ↦ by
        ext s; simp only [jets', Pi.smul_apply, smul_eq_mul, hk, and_self, ↓reduceDIte]
        rw [← mul_assoc, mul_left_comm _ scale, ← mul_pow, mul_comm ((2 : ℝ) ^ (-(N1 : ℤ))), hstep,
          mul_assoc]
      rw [hjet ⟨j.1, Nat.lt_succ_of_lt j.2⟩ ⟨not_lt.1 hjL, by dsimp only; omega⟩,
        hjet ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ⟨by dsimp only; omega, by dsimp only; omega⟩,
        show (⟨j.1 + 1 - c, by omega⟩ : Fin (2 ^ K + 1)) = ⟨q + 1, by omega⟩ from
          Fin.ext (by dsimp [q]; omega),
        hermiteUnitPoly_smul, Polynomial.eval_smul, smul_eq_mul]
      congr 2
      have h2K := two_pow_mul_zpow_neg_local K
      rw [hN1_pow, ← hcq]; linear_combination (c : ℝ) * h2K

private theorem continuousMap_eq_of_toLp_eq {f g : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (h : f.toLp 2 unitIccComapMeasure ℝ = g.toLp 2 unitIccComapMeasure ℝ) : f = g := by
  have hae : (f : Set.Icc (0 : ℝ) 1 → ℝ) =ᵐ[unitIccComapMeasure] g := by
    filter_upwards [ContinuousMap.coeFn_toLp (μ := unitIccComapMeasure) (p := 2) (𝕜 := ℝ) f,
      ContinuousMap.coeFn_toLp (μ := unitIccComapMeasure) (p := 2) (𝕜 := ℝ) g] with x hfx hgx
    rw [← hfx, h, hgx]
  exact DFunLike.ext' ((f.continuous.ae_eq_iff_eq unitIccComapMeasure g.continuous).1 hae)

namespace OrthogonalSplineSeed

variable {m : ℕ} (S : OrthogonalSplineSeed m)

/-! ### 1. Interior Knot Prototype & Continuous Bubble Orthonormal Basis -/

/-- Global interior knot prototype gluing shifted right- and left-boundary splines at `1/2`. -/
def midKnotFun (r : Fin (m + 1)) (x : ℝ) : ℝ :=
  if x ≤ (1 / 2 : ℝ) then dyadicHermiteSpline m S.refinementExp (S.rightJets r) (x + 1 / 2)
  else dyadicHermiteSpline m S.refinementExp (S.leftJets r) (x - 1 / 2)

/-- Definitional unfolding of `midKnotFun`. -/
theorem midKnotFun_def (r : Fin (m + 1)) :
    S.midKnotFun r = fun x : ℝ ↦
      if x ≤ (1 / 2 : ℝ) then dyadicHermiteSpline m S.refinementExp (S.rightJets r) (x + 1 / 2)
      else dyadicHermiteSpline m S.refinementExp (S.leftJets r) (x - 1 / 2) := by rfl

/-- The interior knot prototype is globally `C^m` on `ℝ`. -/
theorem contDiff_midKnotFun (r : Fin (m + 1)) : ContDiff ℝ m (S.midKnotFun r) := by
  rw [midKnotFun_def]
  refine contDiff_piecewise_glue
    ((contDiff_dyadicHermiteSpline m S.refinementExp (S.rightJets r)).comp
      (contDiff_id.add contDiff_const))
    ((contDiff_dyadicHermiteSpline m S.refinementExp (S.leftJets r)).comp
      (contDiff_id.sub contDiff_const)) fun s hs ↦ ?_
  let s' : Fin (m + 1) := ⟨s, Nat.lt_succ_of_le hs⟩
  have h1 := congrFun (iteratedDeriv_comp_add_const (n := s)
    (f := dyadicHermiteSpline m S.refinementExp (S.rightJets r)) (s := (1 / 2 : ℝ))) (1 / 2)
  have h2 := congrFun (iteratedDeriv_comp_add_const (n := s)
    (f := dyadicHermiteSpline m S.refinementExp (S.leftJets r)) (s := -(1 / 2 : ℝ))) (1 / 2)
  rw [show (fun y : ℝ ↦ dyadicHermiteSpline m S.refinementExp (S.leftJets r) (y - 1 / 2)) =
      fun y : ℝ ↦ dyadicHermiteSpline m S.refinementExp (S.leftJets r) (y + -(1 / 2 : ℝ)) from
      funext fun y ↦ by rw [sub_eq_add_neg], h1, h2,
    show (1 / 2 : ℝ) + 1 / 2 =
      ((2 ^ S.refinementExp : ℕ) : ℝ) * (2 : ℝ) ^ (-(S.refinementExp : ℤ)) by
      push_cast; rw [two_pow_mul_zpow_neg_local]; norm_num,
    show (1 / 2 : ℝ) + -(1 / 2 : ℝ) = ((0 : ℕ) : ℝ) * (2 : ℝ) ^ (-(S.refinementExp : ℤ)) by
      norm_num]
  change iteratedDeriv s'.1 _ _ = iteratedDeriv s'.1 _ _
  rw [iteratedDeriv_dyadicHermiteSpline_knot m S.refinementExp (S.rightJets r)
      ⟨2 ^ S.refinementExp, Nat.lt_succ_self _⟩ s',
    iteratedDeriv_dyadicHermiteSpline_knot m S.refinementExp (S.leftJets r)
      ⟨0, Nat.succ_pos _⟩ s', S.rightJets_one, S.leftJets_zero]

/-- Global vanishing of `midKnotFun` on `(-∞, 0]`. -/
theorem midKnotFun_eq_zero_of_le_zero (r : Fin (m + 1)) {x : ℝ} (hx : x ≤ 0) :
    S.midKnotFun r x = 0 := by
  rw [midKnotFun_def]; dsimp only; split_ifs with h
  · exact S.rightSpline_eq_zero_of_le_half r (by linarith)
  · linarith

/-- Global vanishing of `midKnotFun` on `[1, ∞)`. -/
theorem midKnotFun_eq_zero_of_one_le (r : Fin (m + 1)) {x : ℝ} (hx : 1 ≤ x) :
    S.midKnotFun r x = 0 := by
  rw [midKnotFun_def]; dsimp only; split_ifs with h
  · linarith
  · exact S.leftSpline_eq_zero_of_half_le r (by linarith)

/-- Continuous interior knot prototype on `[0, 1]`. -/
def midKnotSpline (r : Fin (m + 1)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ S.midKnotFun r x, (S.contDiff_midKnotFun r).continuous.comp continuous_subtype_val⟩

/-- Pointwise evaluation of `midKnotSpline`. -/
@[simp]
theorem midKnotSpline_apply (r : Fin (m + 1)) (x : Set.Icc (0 : ℝ) 1) :
    S.midKnotSpline r x = S.midKnotFun r x := by rfl

/-- Endpoint vanishing of `midKnotSpline` at `x = 0`. -/
theorem midKnotSpline_zero (r : Fin (m + 1)) : S.midKnotSpline r ⟨0, by norm_num⟩ = 0 :=
  S.midKnotFun_eq_zero_of_le_zero r le_rfl

/-- Endpoint vanishing of `midKnotSpline` at `x = 1`. -/
theorem midKnotSpline_one (r : Fin (m + 1)) : S.midKnotSpline r ⟨1, by norm_num⟩ = 0 :=
  S.midKnotFun_eq_zero_of_one_le r le_rfl

/-- On `[1 / 2, ∞)`, `midKnotFun r` coincides with the shifted left-boundary spline. -/
theorem midKnotFun_eq_leftSpline_of_half_le (r : Fin (m + 1)) {x : ℝ}
    (hx : (1 / 2 : ℝ) ≤ x) :
    S.midKnotFun r x = dyadicHermiteSpline m S.refinementExp (S.leftJets r) (x - 1 / 2) := by
  rw [midKnotFun_def]; dsimp only; split_ifs with h
  · have hxeq : x = 1 / 2 := le_antisymm h hx; subst hxeq
    have hR := iteratedDeriv_dyadicHermiteSpline_knot m S.refinementExp (S.rightJets r)
      ⟨2 ^ S.refinementExp, Nat.lt_succ_self _⟩ ⟨0, Nat.succ_pos _⟩
    have hL := iteratedDeriv_dyadicHermiteSpline_knot m S.refinementExp (S.leftJets r)
      ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩
    simp only [iteratedDeriv_zero, S.rightJets_one, S.leftJets_zero] at hR hL
    rw [show (1 / 2 : ℝ) + 1 / 2 =
          ((2 ^ S.refinementExp : ℕ) : ℝ) * (2 : ℝ) ^ (-(S.refinementExp : ℤ)) by
          push_cast; rw [two_pow_mul_zpow_neg_local]; norm_num, hR,
        show (1 / 2 : ℝ) - 1 / 2 = ((0 : ℕ) : ℝ) * (2 : ℝ) ^ (-(S.refinementExp : ℤ)) by
          norm_num, hL]
  · rfl

/-- The interior knot prototype is a level-`S.refinementExp` dyadic Hermite spline with
vanishing endpoint jets. -/
theorem midKnotFun_exists_dyadicHermite (r : Fin (m + 1)) :
    ∃ jets : Fin (2 ^ S.refinementExp + 1) → Fin (m + 1) → ℝ,
      jets ⟨0, Nat.succ_pos _⟩ = 0 ∧ jets ⟨2 ^ S.refinementExp, Nat.lt_succ_self _⟩ = 0 ∧
      ∀ x : ℝ, dyadicHermiteSpline m S.refinementExp jets x = S.midKnotFun r x := by
  have h2K : 2 ≤ S.refinementExp := S.two_le_refinementExp
  let halfM : ℕ := 2 ^ (S.refinementExp - 1)
  have hhalfM_pos : 0 < halfM := pow_pos (by norm_num) _
  have hhalfM : 2 * halfM = 2 ^ S.refinementExp := by
    dsimp only [halfM]; rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have h2h : (2 : ℝ) ^ S.refinementExp * (1 / 2 : ℝ) = (halfM : ℝ) := by
    have : (2 : ℝ) * (halfM : ℝ) = (2 : ℝ) ^ S.refinementExp := by exact_mod_cast hhalfM
    linarith
  have hhalfM_step : (halfM : ℝ) * (2 : ℝ) ^ (-(S.refinementExp : ℤ)) = (1 / 2 : ℝ) := by
    rw [← h2h, mul_right_comm, two_pow_mul_zpow_neg_local, one_mul]
  let jets : Fin (2 ^ S.refinementExp + 1) → Fin (m + 1) → ℝ := fun j ↦
    if hj : j.1 ≤ halfM then S.rightJets r ⟨j.1 + halfM, by omega⟩
    else S.leftJets r ⟨j.1 - halfM, by omega⟩
  have h0 : jets ⟨0, Nat.succ_pos _⟩ = 0 := by
    simp only [jets, Nat.zero_le, ↓reduceDIte, zero_add]
    exact S.rightJets_half r ⟨halfM, by omega⟩ hhalfM_step.le
  have h1 : jets ⟨2 ^ S.refinementExp, Nat.lt_succ_self _⟩ = 0 := by
    simp only [jets, show ¬ 2 ^ S.refinementExp ≤ halfM by omega, ↓reduceDIte]
    refine S.leftJets_half r ⟨2 ^ S.refinementExp - halfM, by omega⟩ ?_
    dsimp only
    rw [show (2 ^ S.refinementExp - halfM : ℕ) = halfM by omega]
    exact hhalfM_step.ge
  refine ⟨jets, h0, h1, fun x ↦ ?_⟩
  by_cases hx0 : x ≤ 0
  · rw [dyadicHermiteSpline_eq_zero_of_le_zero h0 hx0, S.midKnotFun_eq_zero_of_le_zero r hx0]
  · by_cases hx1 : 1 ≤ x
    · rw [dyadicHermiteSpline_eq_zero_of_one_le h1 hx1, S.midKnotFun_eq_zero_of_one_le r hx1]
    · rcases exists_dyadic_cell_mem S.refinementExp ⟨(not_le.1 hx0).le, (not_le.1 hx1).le⟩ with
        ⟨j, hj_mem⟩
      have hj_mem' : x ∈ Set.Icc ((j.1 : ℝ) * (2 : ℝ) ^ (-(S.refinementExp : ℤ)))
          (((j.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(S.refinementExp : ℤ))) := by
        simpa only [Nat.cast_add, Nat.cast_one] using hj_mem
      rw [dyadicHermiteSpline_on_cell m S.refinementExp jets j.2 hj_mem']
      by_cases hj : j.1 < halfM
      · have hle : x ≤ 1 / 2 := hj_mem'.2.trans <|
          (mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.succ_le_of_lt hj) (by positivity)).trans hhalfM_step.le
        have hu : x + 1 / 2 ∈
            Set.Icc (((j.1 + halfM : ℕ) : ℝ) * (2 : ℝ) ^ (-(S.refinementExp : ℤ)))
              (((j.1 + halfM + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(S.refinementExp : ℤ))) := by
          push_cast; rw [add_mul, add_mul, add_mul, one_mul, hhalfM_step]
          exact ⟨by linarith [hj_mem.1], by linarith [hj_mem.2]⟩
        rw [midKnotFun_def]; simp only [hle, ↓reduceIte]
        rw [dyadicHermiteSpline_on_cell m S.refinementExp (S.rightJets r)
          (by omega : j.1 + halfM < 2 ^ S.refinementExp) hu]
        refine congrArg₂ (fun p y ↦ p.eval y) (congrArg₂ (hermiteUnitPoly m) ?_ ?_) ?_
        · ext s; simp only [jets, show j.1 ≤ halfM by omega, ↓reduceDIte]
        · ext s; simp only [jets, show j.1 + 1 ≤ halfM by omega, ↓reduceDIte]
          congr 2; exact Fin.ext (by dsimp; omega)
        · push_cast; rw [mul_add, h2h]; ring
      · have hge : 1 / 2 ≤ x := hhalfM_step.ge.trans <|
          (mul_le_mul_of_nonneg_right
            (by exact_mod_cast not_lt.1 hj) (by positivity)).trans hj_mem'.1
        have hqj : ((j.1 - halfM : ℕ) : ℝ) + (halfM : ℝ) = (j.1 : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (not_lt.1 hj)
        have hu : x - 1 / 2 ∈
            Set.Icc (((j.1 - halfM : ℕ) : ℝ) * (2 : ℝ) ^ (-(S.refinementExp : ℤ)))
              (((j.1 - halfM + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(S.refinementExp : ℤ))) := by
          rw [← hhalfM_step]
          have hL : ((j.1 - halfM : ℕ) : ℝ) * (2 : ℝ) ^ (-(S.refinementExp : ℤ)) +
              (halfM : ℝ) * (2 : ℝ) ^ (-(S.refinementExp : ℤ)) =
              (j.1 : ℝ) * (2 : ℝ) ^ (-(S.refinementExp : ℤ)) := by rw [← add_mul, hqj]
          push_cast; exact ⟨by linarith [hj_mem.1], by linarith [hj_mem.2]⟩
        rw [S.midKnotFun_eq_leftSpline_of_half_le r hge,
          dyadicHermiteSpline_on_cell m S.refinementExp (S.leftJets r)
            (by omega : j.1 - halfM < 2 ^ S.refinementExp) hu]
        refine congrArg₂ (fun p y ↦ p.eval y) (congrArg₂ (hermiteUnitPoly m) ?_ ?_) ?_
        · ext s; congr 1
          by_cases heq : j.1 = halfM
          · simp only [jets, heq, le_refl, ↓reduceDIte, Nat.sub_self]
            rw [show (⟨halfM + halfM, by omega⟩ : Fin (2 ^ S.refinementExp + 1)) =
              ⟨2 ^ S.refinementExp, Nat.lt_succ_self _⟩ from Fin.ext (by dsimp; omega),
              S.rightJets_one, S.leftJets_zero]
          · simp only [jets, show ¬ j.1 ≤ halfM by omega, ↓reduceDIte]
        · ext s; simp only [jets, show ¬ j.1 + 1 ≤ halfM by omega, ↓reduceDIte]
          congr 2; exact Fin.ext (by dsimp; omega)
        · rw [mul_sub, h2h, ← hqj]; ring

/-- The `L^2([0, 1])` realizations of the interior knot prototypes are linearly independent. -/
theorem linearIndependent_midKnotSpline_toLp :
    LinearIndependent ℝ (fun r : Fin (m + 1) ↦
      (S.midKnotSpline r).toLp 2 unitIccComapMeasure ℝ) := by
  rw [linearIndependent_iff']
  intro s g hsum r hr
  have hC : ∑ i ∈ s, g i • S.midKnotSpline i = 0 := continuousMap_eq_of_toLp_eq (by
    simpa only [map_sum, map_smul, map_zero] using hsum)
  have hleft_zero : ∑ i ∈ s, g i • S.leftSpline i = 0 := by
    ext u
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, ContinuousMap.zero_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hu : (u : ℝ) ≤ (1 / 2 : ℝ)
    · have h0 := congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦
        f ⟨(u : ℝ) + 1 / 2, ⟨by linarith [u.2.1], by linarith⟩⟩) hC
      simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, ContinuousMap.zero_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, midKnotSpline_apply] at h0
      convert h0 using 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [S.leftSpline_apply, S.midKnotFun_eq_leftSpline_of_half_le i (by linarith [u.2.1])]
      ring_nf
    · exact Finset.sum_eq_zero fun i _ ↦ by
        rw [S.leftSpline_apply_eq_zero_of_half_le i (not_le.1 hu).le, mul_zero]
  have hleft_lp : ∑ i ∈ s, g i • (S.leftSpline i).toLp 2 unitIccComapMeasure ℝ = 0 := by
    simpa only [map_sum, map_smul, map_zero] using
      congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ f.toLp 2 unitIccComapMeasure ℝ) hleft_zero
  exact (linearIndependent_iff'.1 S.linearIndependent_leftSpline_toLp) s g hleft_lp r hr

/-- Level-`S.refinementExp` Hermite knot jets of an orthonormal basis of `S.bubbleSubmodule`. -/
def bubbleBasisJets :
    Fin (Module.finrank ℝ S.bubbleSubmodule) → Fin (2 ^ S.refinementExp + 1) → Fin (m + 1) → ℝ :=
  fun i ↦
    have := S.finiteDimensional_bubbleSubmodule
    (S.mem_bubbleSubmodule_exists_jets (stdOrthonormalBasis ℝ S.bubbleSubmodule i).2).choose

private theorem bubbleBasisJets_spec (i : Fin (Module.finrank ℝ S.bubbleSubmodule)) :
    have := S.finiteDimensional_bubbleSubmodule
    S.bubbleBasisJets i ⟨0, Nat.succ_pos _⟩ = 0 ∧
    S.bubbleBasisJets i ⟨2 ^ S.refinementExp, Nat.lt_succ_self _⟩ = 0 ∧
    dyadicHermiteToLp m S.refinementExp (S.bubbleBasisJets i) =
      (stdOrthonormalBasis ℝ S.bubbleSubmodule i : Lp ℝ 2 unitIccComapMeasure) ∧
    (∀ r : Fin (m + 1), ⟪dyadicHermiteToLp m S.refinementExp (S.bubbleBasisJets i),
        (S.leftSpline r).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0) ∧
    (∀ r : Fin (m + 1), ⟪dyadicHermiteToLp m S.refinementExp (S.bubbleBasisJets i),
        (S.rightSpline r).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0) := by
  have := S.finiteDimensional_bubbleSubmodule
  exact (S.mem_bubbleSubmodule_exists_jets
    (stdOrthonormalBasis ℝ S.bubbleSubmodule i).2).choose_spec.1

/-- Left-endpoint jet vanishing of `bubbleBasisJets`. -/
theorem bubbleBasisJets_zero (i : Fin (Module.finrank ℝ S.bubbleSubmodule)) :
    S.bubbleBasisJets i ⟨0, Nat.succ_pos _⟩ = 0 := (S.bubbleBasisJets_spec i).1

/-- Right-endpoint jet vanishing of `bubbleBasisJets`. -/
@[simp]
theorem bubbleBasisJets_top (i : Fin (Module.finrank ℝ S.bubbleSubmodule)) :
    S.bubbleBasisJets i ⟨2 ^ S.refinementExp, Nat.lt_succ_self _⟩ = 0 :=
  (S.bubbleBasisJets_spec i).2.1

/-- Continuous `C^m([0, 1])` orthonormal basis of `S.bubbleSubmodule`. -/
def bubbleBasis (i : Fin (Module.finrank ℝ S.bubbleSubmodule)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  dyadicHermiteSplineC m S.refinementExp (S.bubbleBasisJets i)

/-- Definitional unfolding of `bubbleBasis`. -/
theorem bubbleBasis_def (i : Fin (Module.finrank ℝ S.bubbleSubmodule)) :
    S.bubbleBasis i = dyadicHermiteSplineC m S.refinementExp (S.bubbleBasisJets i) := by rfl

/-- Pointwise evaluation of `bubbleBasis`. -/
@[simp]
theorem bubbleBasis_apply (i : Fin (Module.finrank ℝ S.bubbleSubmodule)) (x : Set.Icc (0 : ℝ) 1) :
    S.bubbleBasis i x = dyadicHermiteSpline m S.refinementExp (S.bubbleBasisJets i) x := by
  rw [bubbleBasis_def, dyadicHermiteSplineC_apply]

/-- `L^2([0, 1])` realization of `bubbleBasis i`. -/
theorem bubbleBasis_toLp (i : Fin (Module.finrank ℝ S.bubbleSubmodule)) :
    (S.bubbleBasis i).toLp 2 unitIccComapMeasure ℝ =
      dyadicHermiteToLp m S.refinementExp (S.bubbleBasisJets i) := by
  rw [bubbleBasis_def, dyadicHermiteToLp_apply]

/-- Endpoint vanishing of `bubbleBasis` at `x = 0`. -/
theorem bubbleBasis_zero (i : Fin (Module.finrank ℝ S.bubbleSubmodule)) :
    S.bubbleBasis i ⟨0, by norm_num⟩ = 0 := by
  rw [bubbleBasis_apply]
  exact dyadicHermiteSpline_eq_zero_of_le_zero (S.bubbleBasisJets_zero i) le_rfl

/-- Endpoint vanishing of `bubbleBasis` at `x = 1`. -/
theorem bubbleBasis_one (i : Fin (Module.finrank ℝ S.bubbleSubmodule)) :
    S.bubbleBasis i ⟨1, by norm_num⟩ = 0 := by
  rw [bubbleBasis_apply]
  exact dyadicHermiteSpline_eq_zero_of_one_le (S.bubbleBasisJets_top i) le_rfl

/-- Every `bubbleBasis` element lies in `S.bubbleSubmodule`. -/
theorem bubbleBasis_mem_bubbleSubmodule (i : Fin (Module.finrank ℝ S.bubbleSubmodule)) :
    (S.bubbleBasis i).toLp 2 unitIccComapMeasure ℝ ∈ S.bubbleSubmodule := by
  have := S.finiteDimensional_bubbleSubmodule
  rw [S.bubbleBasis_toLp, (S.bubbleBasisJets_spec i).2.2.1]
  exact (stdOrthonormalBasis ℝ S.bubbleSubmodule i).2

/-- Every `bubbleBasis` element is `L^2`-orthogonal to every left-boundary spline. -/
theorem inner_bubbleBasis_leftSpline (i : Fin (Module.finrank ℝ S.bubbleSubmodule))
    (r : Fin (m + 1)) :
    ⟪(S.bubbleBasis i).toLp 2 unitIccComapMeasure ℝ,
      (S.leftSpline r).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 := by
  rw [S.bubbleBasis_toLp]
  exact (S.bubbleBasisJets_spec i).2.2.2.1 r

/-- Every `bubbleBasis` element is `L^2`-orthogonal to every right-boundary spline. -/
theorem inner_bubbleBasis_rightSpline (i : Fin (Module.finrank ℝ S.bubbleSubmodule))
    (r : Fin (m + 1)) :
    ⟪(S.bubbleBasis i).toLp 2 unitIccComapMeasure ℝ,
      (S.rightSpline r).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 := by
  rw [S.bubbleBasis_toLp]
  exact (S.bubbleBasisJets_spec i).2.2.2.2 r

/-- Orthonormality of `bubbleBasis` in `L^2([0, 1])`. -/
theorem orthonormal_bubbleBasis :
    Orthonormal ℝ (fun i : Fin (Module.finrank ℝ S.bubbleSubmodule) ↦
      (S.bubbleBasis i).toLp 2 unitIccComapMeasure ℝ) := by
  have := S.finiteDimensional_bubbleSubmodule
  have horth := (stdOrthonormalBasis ℝ S.bubbleSubmodule).orthonormal
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · dsimp only; rw [S.bubbleBasis_toLp, (S.bubbleBasisJets_spec i).2.2.1]; exact horth.1 i
  · dsimp only; rw [S.bubbleBasis_toLp, S.bubbleBasis_toLp, (S.bubbleBasisJets_spec i).2.2.1,
      (S.bubbleBasisJets_spec j).2.2.1]; exact horth.2 hij

/-- The linear span of `bubbleBasis` in `L^2([0, 1])` is `S.bubbleSubmodule`. -/
theorem span_bubbleBasis :
    Submodule.span ℝ (Set.range fun i : Fin (Module.finrank ℝ S.bubbleSubmodule) ↦
        (S.bubbleBasis i).toLp 2 unitIccComapMeasure ℝ) = S.bubbleSubmodule := by
  have := S.finiteDimensional_bubbleSubmodule
  refine Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact S.bubbleBasis_mem_bubbleSubmodule i)) ?_
  rw [finrank_span_eq_card S.orthonormal_bubbleBasis.linearIndependent, Fintype.card_fin]

/-! ### 2. Dyadic Cell & Interior Knot Dilation Helpers -/

/-- Dyadic step size `2 ^ (-(S.refinementExp * n))` at MRA level `n`. -/
def dyadicStep (n : ℕ) : ℝ := (2 : ℝ) ^ (-((S.refinementExp * n : ℕ) : ℤ))

/-- Definitional unfolding of `dyadicStep`. -/
theorem dyadicStep_def (n : ℕ) :
    S.dyadicStep n = (2 : ℝ) ^ (-((S.refinementExp * n : ℕ) : ℤ)) := by rfl

/-- Positivity of `dyadicStep n`. -/
theorem dyadicStep_pos (n : ℕ) : 0 < S.dyadicStep n := by rw [dyadicStep_def]; positivity

/-- Level-0 dyadic step equals `1`. -/
@[simp]
theorem dyadicStep_zero : S.dyadicStep 0 = 1 := by simp [dyadicStep_def]

/-- Recurrence for `dyadicStep (n + 1)`. -/
theorem dyadicStep_succ (n : ℕ) :
    S.dyadicStep (n + 1) = (2 : ℝ) ^ (-(S.refinementExp : ℤ)) * S.dyadicStep n := by
  simp only [dyadicStep_def]
  rw [show S.refinementExp * (n + 1) = S.refinementExp + S.refinementExp * n by ring,
    Nat.cast_add, neg_add, zpow_add₀ two_ne_zero]

/-- Product `(2 ^ (K * n)) * dyadicStep n = 1`. -/
theorem two_pow_mul_dyadicStep (n : ℕ) :
    (2 : ℝ) ^ (S.refinementExp * n) * S.dyadicStep n = 1 := by
  rw [dyadicStep_def]; exact two_pow_mul_zpow_neg_local (S.refinementExp * n)

private theorem cell_bounds (n : ℕ) (k : Fin (2 ^ (S.refinementExp * n))) :
    0 ≤ (k.1 : ℝ) * S.dyadicStep n ∧
    (k.1 : ℝ) * S.dyadicStep n < ((k.1 : ℝ) + 1) * S.dyadicStep n ∧
    ((k.1 : ℝ) + 1) * S.dyadicStep n ≤ 1 :=
  ⟨mul_nonneg (Nat.cast_nonneg _) (S.dyadicStep_pos n).le,
   mul_lt_mul_of_pos_right (by linarith) (S.dyadicStep_pos n),
   (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt k.2)
     (S.dyadicStep_pos n).le).trans (S.two_pow_mul_dyadicStep n).le⟩

private theorem mid_bounds (n k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 2 ^ (S.refinementExp * n)) :
    0 ≤ ((k : ℝ) - 1 / 2) * S.dyadicStep n ∧
    ((k : ℝ) - 1 / 2) * S.dyadicStep n < ((k : ℝ) + 1 / 2) * S.dyadicStep n ∧
    ((k : ℝ) + 1 / 2) * S.dyadicStep n ≤ 1 := by
  have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have h2 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ (S.refinementExp * n) := by
    exact_mod_cast Nat.succ_le_of_lt hk2
  exact ⟨mul_nonneg (by linarith) (S.dyadicStep_pos n).le,
    mul_lt_mul_of_pos_right (by linarith) (S.dyadicStep_pos n),
    (mul_le_mul_of_nonneg_right (by linarith) (S.dyadicStep_pos n).le).trans
      (S.two_pow_mul_dyadicStep n).le⟩

/-- `L^2`-normalized affine dilation of `f` onto `[k * h_n, (k + 1) * h_n]`. -/
def cellDilate (n : ℕ) (k : Fin (2 ^ (S.refinementExp * n))) (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    (h0 : k.1 = 0 ∨ f ⟨0, by norm_num⟩ = 0)
    (h1 : k.1 + 1 = 2 ^ (S.refinementExp * n) ∨ f ⟨1, by norm_num⟩ = 0) :
    C(Set.Icc (0 : ℝ) 1, ℝ) :=
  affineCellDilationC (S.cell_bounds n k).1 (S.cell_bounds n k).2.1 (S.cell_bounds n k).2.2 f
    (h0.elim (fun h ↦ Or.inl (by simp [h])) Or.inr)
    (h1.elim (fun h ↦ Or.inl (by
      rw [show (k.1 : ℝ) + 1 = (2 : ℝ) ^ (S.refinementExp * n) by exact_mod_cast h,
        S.two_pow_mul_dyadicStep])) Or.inr)

/-- `L^2`-normalized affine dilation of `f` onto `[(k - 1 / 2) * h_n, (k + 1 / 2) * h_n]`. -/
def midKnotDilate (n k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 2 ^ (S.refinementExp * n))
    (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    (h0 : f ⟨0, by norm_num⟩ = 0) (h1 : f ⟨1, by norm_num⟩ = 0) :
    C(Set.Icc (0 : ℝ) 1, ℝ) :=
  affineCellDilationC (S.mid_bounds n k hk1 hk2).1 (S.mid_bounds n k hk1 hk2).2.1
    (S.mid_bounds n k hk1 hk2).2.2 f (Or.inr h0) (Or.inr h1)

/-- Pointwise evaluation of `cellDilate` inside the target dyadic cell. -/
theorem cellDilate_apply_mem (n : ℕ) (k : Fin (2 ^ (S.refinementExp * n)))
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (h0 : k.1 = 0 ∨ f ⟨0, by norm_num⟩ = 0)
    (h1 : k.1 + 1 = 2 ^ (S.refinementExp * n) ∨ f ⟨1, by norm_num⟩ = 0) (x : Set.Icc (0 : ℝ) 1)
    (hx : (x : ℝ) ∈ Set.Icc ((k.1 : ℝ) * S.dyadicStep n) (((k.1 : ℝ) + 1) * S.dyadicStep n)) :
    S.cellDilate n k f h0 h1 x = ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2) *
      f ⟨((x : ℝ) - (k.1 : ℝ) * S.dyadicStep n) / S.dyadicStep n,
        ⟨div_nonneg (sub_nonneg.2 hx.1) (S.dyadicStep_pos n).le,
         (div_le_one (S.dyadicStep_pos n)).2 (by linarith [hx.2])⟩⟩ := by
  unfold cellDilate; rw [affineCellDilationC_apply_mem _ _ _ _ _ _ x hx]
  have hw : ((k.1 : ℝ) + 1) * S.dyadicStep n - (k.1 : ℝ) * S.dyadicStep n = S.dyadicStep n := by
    ring
  rw [show (((k.1 : ℝ) + 1) * S.dyadicStep n - (k.1 : ℝ) * S.dyadicStep n) ^ (-(1 / 2 : ℝ)) =
      ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2) by
    rw [hw, dyadicStep_def]; exact rpow_neg_half_two_zpow_neg_mul S.refinementExp n]
  congr 2; ext; dsimp only; rw [hw]

/-- Pointwise vanishing of `cellDilate` outside the target dyadic cell. -/
theorem cellDilate_apply_of_not_mem (n : ℕ) (k : Fin (2 ^ (S.refinementExp * n)))
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (h0 : k.1 = 0 ∨ f ⟨0, by norm_num⟩ = 0)
    (h1 : k.1 + 1 = 2 ^ (S.refinementExp * n) ∨ f ⟨1, by norm_num⟩ = 0) (x : Set.Icc (0 : ℝ) 1)
    (hx : (x : ℝ) ∉ Set.Icc ((k.1 : ℝ) * S.dyadicStep n) (((k.1 : ℝ) + 1) * S.dyadicStep n)) :
    S.cellDilate n k f h0 h1 x = 0 := affineCellDilationC_apply_of_not_mem _ _ _ _ _ _ x hx

/-- Pointwise evaluation of `midKnotDilate` inside the interior knot interval. -/
theorem midKnotDilate_apply_mem (n k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 2 ^ (S.refinementExp * n))
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (h0 : f ⟨0, by norm_num⟩ = 0) (h1 : f ⟨1, by norm_num⟩ = 0)
    (x : Set.Icc (0 : ℝ) 1) (hx : (x : ℝ) ∈
      Set.Icc (((k : ℝ) - 1 / 2) * S.dyadicStep n) (((k : ℝ) + 1 / 2) * S.dyadicStep n)) :
    S.midKnotDilate n k hk1 hk2 f h0 h1 x = ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2) *
      f ⟨((x : ℝ) - ((k : ℝ) - 1 / 2) * S.dyadicStep n) / S.dyadicStep n,
        ⟨div_nonneg (sub_nonneg.2 hx.1) (S.dyadicStep_pos n).le,
         (div_le_one (S.dyadicStep_pos n)).2 (by linarith [hx.2])⟩⟩ := by
  unfold midKnotDilate; rw [affineCellDilationC_apply_mem _ _ _ _ _ _ x hx]
  have hw : ((k : ℝ) + 1 / 2) * S.dyadicStep n - ((k : ℝ) - 1 / 2) * S.dyadicStep n =
      S.dyadicStep n := by ring
  rw [show (((k : ℝ) + 1 / 2) * S.dyadicStep n - ((k : ℝ) - 1 / 2) * S.dyadicStep n) ^
      (-(1 / 2 : ℝ)) = ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2) by
    rw [hw, dyadicStep_def]; exact rpow_neg_half_two_zpow_neg_mul S.refinementExp n]
  congr 2; ext; dsimp only; rw [hw]

/-- Pointwise vanishing of `midKnotDilate` outside the interior knot interval. -/
theorem midKnotDilate_apply_of_not_mem (n k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : k < 2 ^ (S.refinementExp * n)) (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    (h0 : f ⟨0, by norm_num⟩ = 0) (h1 : f ⟨1, by norm_num⟩ = 0) (x : Set.Icc (0 : ℝ) 1)
    (hx : (x : ℝ) ∉
      Set.Icc (((k : ℝ) - 1 / 2) * S.dyadicStep n) (((k : ℝ) + 1 / 2) * S.dyadicStep n)) :
    S.midKnotDilate n k hk1 hk2 f h0 h1 x = 0 :=
  affineCellDilationC_apply_of_not_mem _ _ _ _ _ _ x hx

/-- Exact `L^∞([0, 1])` norm scaling of `cellDilate`. -/
theorem norm_cellDilate (n : ℕ) (k : Fin (2 ^ (S.refinementExp * n)))
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (h0 : k.1 = 0 ∨ f ⟨0, by norm_num⟩ = 0)
    (h1 : k.1 + 1 = 2 ^ (S.refinementExp * n) ∨ f ⟨1, by norm_num⟩ = 0) :
    ‖S.cellDilate n k f h0 h1‖ = ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2) * ‖f‖ := by
  unfold cellDilate
  rw [norm_affineCellDilationC,
    show ((k.1 : ℝ) + 1) * S.dyadicStep n - (k.1 : ℝ) * S.dyadicStep n = S.dyadicStep n by ring,
    dyadicStep_def, rpow_neg_half_two_zpow_neg_mul]

/-- Exact `L^∞([0, 1])` norm scaling of `midKnotDilate`. -/
theorem norm_midKnotDilate (n k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 2 ^ (S.refinementExp * n))
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (h0 : f ⟨0, by norm_num⟩ = 0) (h1 : f ⟨1, by norm_num⟩ = 0) :
    ‖S.midKnotDilate n k hk1 hk2 f h0 h1‖ =
      ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2) * ‖f‖ := by
  unfold midKnotDilate
  rw [norm_affineCellDilationC,
    show ((k : ℝ) + 1 / 2) * S.dyadicStep n - ((k : ℝ) - 1 / 2) * S.dyadicStep n =
      S.dyadicStep n by ring, dyadicStep_def, rpow_neg_half_two_zpow_neg_mul]

/-- Exact `L^2([0, 1])` inner-product preservation for two dilations onto the same cell. -/
theorem inner_cellDilate_same (n : ℕ) (k : Fin (2 ^ (S.refinementExp * n)))
    (f g : C(Set.Icc (0 : ℝ) 1, ℝ))
    (hf0 : k.1 = 0 ∨ f ⟨0, by norm_num⟩ = 0)
    (hf1 : k.1 + 1 = 2 ^ (S.refinementExp * n) ∨ f ⟨1, by norm_num⟩ = 0)
    (hg0 : k.1 = 0 ∨ g ⟨0, by norm_num⟩ = 0)
    (hg1 : k.1 + 1 = 2 ^ (S.refinementExp * n) ∨ g ⟨1, by norm_num⟩ = 0) :
    ⟪(S.cellDilate n k f hf0 hf1).toLp 2 unitIccComapMeasure ℝ,
      (S.cellDilate n k g hg0 hg1).toLp 2 unitIccComapMeasure ℝ⟫_ℝ =
      ⟪f.toLp 2 unitIccComapMeasure ℝ, g.toLp 2 unitIccComapMeasure ℝ⟫_ℝ :=
  inner_affineCellDilationC_same _ _ _ f g _ _ _ _

/-- `L^2([0, 1])` orthogonality of cell dilations onto distinct level-`n` cells. -/
theorem inner_cellDilate_disjoint (n : ℕ) {k₁ k₂ : Fin (2 ^ (S.refinementExp * n))}
    (hne : k₁ ≠ k₂) (f g : C(Set.Icc (0 : ℝ) 1, ℝ))
    (hf0 : k₁.1 = 0 ∨ f ⟨0, by norm_num⟩ = 0)
    (hf1 : k₁.1 + 1 = 2 ^ (S.refinementExp * n) ∨ f ⟨1, by norm_num⟩ = 0)
    (hg0 : k₂.1 = 0 ∨ g ⟨0, by norm_num⟩ = 0)
    (hg1 : k₂.1 + 1 = 2 ^ (S.refinementExp * n) ∨ g ⟨1, by norm_num⟩ = 0) :
    ⟪(S.cellDilate n k₁ f hf0 hf1).toLp 2 unitIccComapMeasure ℝ,
      (S.cellDilate n k₂ g hg0 hg1).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 := by
  refine inner_affineCellDilationC_disjoint _ _ _ _ _ _ ?_ f g _ _ _ _
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact Or.inl (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_of_lt hlt) (S.dyadicStep_pos n).le)
  · exact Or.inr (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_of_lt hgt) (S.dyadicStep_pos n).le)

/-- Exact `L^2([0, 1])` inner-product preservation for two dilations onto the same knot interval. -/
theorem inner_midKnotDilate_same (n k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 2 ^ (S.refinementExp * n))
    (f g : C(Set.Icc (0 : ℝ) 1, ℝ)) (hf0 : f ⟨0, by norm_num⟩ = 0) (hf1 : f ⟨1, by norm_num⟩ = 0)
    (hg0 : g ⟨0, by norm_num⟩ = 0) (hg1 : g ⟨1, by norm_num⟩ = 0) :
    ⟪(S.midKnotDilate n k hk1 hk2 f hf0 hf1).toLp 2 unitIccComapMeasure ℝ,
      (S.midKnotDilate n k hk1 hk2 g hg0 hg1).toLp 2 unitIccComapMeasure ℝ⟫_ℝ =
      ⟪f.toLp 2 unitIccComapMeasure ℝ, g.toLp 2 unitIccComapMeasure ℝ⟫_ℝ :=
  inner_affineCellDilationC_same _ _ _ f g _ _ _ _

/-- `L^2([0, 1])` orthogonality of interior knot dilations at distinct interior knots. -/
theorem inner_midKnotDilate_disjoint (n : ℕ) {k₁ k₂ : ℕ}
    (hk₁1 : 1 ≤ k₁) (hk₁2 : k₁ < 2 ^ (S.refinementExp * n))
    (hk₂1 : 1 ≤ k₂) (hk₂2 : k₂ < 2 ^ (S.refinementExp * n)) (hne : k₁ ≠ k₂)
    (f g : C(Set.Icc (0 : ℝ) 1, ℝ)) (hf0 : f ⟨0, by norm_num⟩ = 0) (hf1 : f ⟨1, by norm_num⟩ = 0)
    (hg0 : g ⟨0, by norm_num⟩ = 0) (hg1 : g ⟨1, by norm_num⟩ = 0) :
    ⟪(S.midKnotDilate n k₁ hk₁1 hk₁2 f hf0 hf1).toLp 2 unitIccComapMeasure ℝ,
      (S.midKnotDilate n k₂ hk₂1 hk₂2 g hg0 hg1).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 := by
  refine inner_affineCellDilationC_disjoint _ _ _ _ _ _ ?_ f g _ _ _ _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    exact Or.inl (mul_le_mul_of_nonneg_right (by linarith) (S.dyadicStep_pos n).le)
  · have h : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    exact Or.inr (mul_le_mul_of_nonneg_right (by linarith) (S.dyadicStep_pos n).le)

/-- `C^m([0, 1])` smoothness preservation under `cellDilate`. -/
theorem contDiffOn_cellDilate (n : ℕ) (k : Fin (2 ^ (S.refinementExp * n)))
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (h0 : k.1 = 0 ∨ f ⟨0, by norm_num⟩ = 0)
    (h1 : k.1 + 1 = 2 ^ (S.refinementExp * n) ∨ f ⟨1, by norm_num⟩ = 0)
    {g : ℝ → ℝ} (hg_smooth : ContDiff ℝ m g) (hg_eq : ∀ x : Set.Icc (0 : ℝ) 1, g x = f x)
    (hg0 : k.1 = 0 ∨ ∀ x ≤ 0, g x = 0)
    (hg1 : k.1 + 1 = 2 ^ (S.refinementExp * n) ∨ ∀ x, 1 ≤ x → g x = 0) :
    ContDiffOn ℝ m (fun x : ℝ ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then
        S.cellDilate n k f h0 h1 ⟨x, hx⟩ else 0) (Set.Icc (0 : ℝ) 1) :=
  contDiffOn_affineCellDilationC _ _ _ f _ _ hg_smooth hg_eq
    (hg0.elim (fun h ↦ Or.inl (by simp [h])) Or.inr)
    (hg1.elim (fun h ↦ Or.inl (by
      rw [show (k.1 : ℝ) + 1 = (2 : ℝ) ^ (S.refinementExp * n) by exact_mod_cast h,
        S.two_pow_mul_dyadicStep])) Or.inr)

/-- `C^m([0, 1])` smoothness preservation under `midKnotDilate`. -/
theorem contDiffOn_midKnotDilate (n k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 2 ^ (S.refinementExp * n))
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (h0 : f ⟨0, by norm_num⟩ = 0) (h1 : f ⟨1, by norm_num⟩ = 0)
    {g : ℝ → ℝ} (hg_smooth : ContDiff ℝ m g) (hg_eq : ∀ x : Set.Icc (0 : ℝ) 1, g x = f x)
    (hg0 : ∀ x ≤ 0, g x = 0) (hg1 : ∀ x, 1 ≤ x → g x = 0) :
    ContDiffOn ℝ m (fun x : ℝ ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then
        S.midKnotDilate n k hk1 hk2 f h0 h1 ⟨x, hx⟩ else 0) (Set.Icc (0 : ℝ) 1) :=
  contDiffOn_affineCellDilationC _ _ _ f _ _ hg_smooth hg_eq (Or.inr hg0) (Or.inr hg1)

/-- At level `0`, `cellDilate` on the single cell `0` is the identity. -/
theorem cellDilate_zero (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    (h0 : (0 : ℕ) = 0 ∨ f ⟨0, by norm_num⟩ = 0)
    (h1 : 0 + 1 = 2 ^ (S.refinementExp * 0) ∨ f ⟨1, by norm_num⟩ = 0) :
    S.cellDilate 0 ⟨0, by simp⟩ f h0 h1 = f := by
  ext x; let k0 : Fin (2 ^ (S.refinementExp * 0)) := ⟨0, by simp⟩
  have hx : (x : ℝ) ∈ Set.Icc ((k0.1 : ℝ) * S.dyadicStep 0)
      (((k0.1 : ℝ) + 1) * S.dyadicStep 0) := by simp [k0, S.dyadicStep_zero]
  rw [S.cellDilate_apply_mem 0 k0 f h0 h1 x hx]; simp [k0, S.dyadicStep_zero]

/-- Composing a level-`1` cell dilation onto subcell `j` with a level-`n` cell dilation onto
cell `k` equals the level-`(n + 1)` cell dilation onto cell `k * 2 ^ K + j`. -/
theorem cellDilate_comp (n : ℕ) (k : Fin (2 ^ (S.refinementExp * n)))
    (j : Fin (2 ^ S.refinementExp)) (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    (hj0 : j.1 = 0 ∨ f ⟨0, by norm_num⟩ = 0)
    (hj1 : j.1 + 1 = 2 ^ S.refinementExp ∨ f ⟨1, by norm_num⟩ = 0)
    (hk0 : k.1 = 0 ∨ S.cellDilate 1 ⟨j.1, by simp [j.2]⟩ f hj0
      (by simpa [mul_one] using hj1) ⟨0, by norm_num⟩ = 0)
    (hk1 : k.1 + 1 = 2 ^ (S.refinementExp * n) ∨ S.cellDilate 1 ⟨j.1, by simp [j.2]⟩ f hj0
      (by simpa [mul_one] using hj1) ⟨1, by norm_num⟩ = 0)
    (hkj0 : k.1 * 2 ^ S.refinementExp + j.1 = 0 ∨ f ⟨0, by norm_num⟩ = 0)
    (hkj1 : k.1 * 2 ^ S.refinementExp + j.1 + 1 = 2 ^ (S.refinementExp * (n + 1)) ∨
      f ⟨1, by norm_num⟩ = 0) :
    S.cellDilate n k (S.cellDilate 1 ⟨j.1, by simp [j.2]⟩ f hj0
      (by simpa [mul_one] using hj1)) hk0 hk1 =
      S.cellDilate (n + 1) ⟨k.1 * 2 ^ S.refinementExp + j.1, by
        rw [mul_add, mul_one, pow_add]
        have := Nat.mul_le_mul_right (2 ^ S.refinementExp) (Nat.succ_le_of_lt k.2)
        linarith [j.2]⟩ f hkj0 hkj1 := by
  let j' : Fin (2 ^ (S.refinementExp * 1)) := ⟨j.1, by simp [j.2]⟩
  let g : C(Set.Icc (0 : ℝ) 1, ℝ) := S.cellDilate 1 j' f hj0 (by simpa [mul_one] using hj1)
  let kj : Fin (2 ^ (S.refinementExp * (n + 1))) := ⟨k.1 * 2 ^ S.refinementExp + j.1, by
    rw [mul_add, mul_one, pow_add]
    have := Nat.mul_le_mul_right (2 ^ S.refinementExp) (Nat.succ_le_of_lt k.2); linarith [j.2]⟩
  have hstep1 : S.dyadicStep 1 = (2 : ℝ) ^ (-(S.refinementExp : ℤ)) := by simp [dyadicStep_def]
  have hstep_mul : S.dyadicStep n * S.dyadicStep 1 = S.dyadicStep (n + 1) := by
    rw [S.dyadicStep_succ n, hstep1, mul_comm]
  have h2K_step1 : (2 : ℝ) ^ S.refinementExp * S.dyadicStep 1 = 1 := by
    rw [hstep1]; exact two_pow_mul_zpow_neg_local S.refinementExp
  have hkj_L : (kj.1 : ℝ) * S.dyadicStep (n + 1) =
      (k.1 : ℝ) * S.dyadicStep n + (j.1 : ℝ) * S.dyadicStep 1 * S.dyadicStep n := by
    rw [show (kj.1 : ℝ) = (k.1 : ℝ) * (2 : ℝ) ^ S.refinementExp + (j.1 : ℝ) by
        dsimp only [kj]; push_cast; rfl, ← hstep_mul]
    linear_combination (k.1 : ℝ) * S.dyadicStep n * h2K_step1
  have hkj_R : ((kj.1 : ℝ) + 1) * S.dyadicStep (n + 1) =
      (k.1 : ℝ) * S.dyadicStep n + ((j.1 : ℝ) + 1) * S.dyadicStep 1 * S.dyadicStep n := by
    rw [add_mul, one_mul, hkj_L, ← hstep_mul]; ring
  ext x
  by_cases hxk : (x : ℝ) ∈
      Set.Icc ((k.1 : ℝ) * S.dyadicStep n) (((k.1 : ℝ) + 1) * S.dyadicStep n)
  · rw [S.cellDilate_apply_mem n k g hk0 hk1 x hxk]
    let u : Set.Icc (0 : ℝ) 1 := ⟨((x : ℝ) - (k.1 : ℝ) * S.dyadicStep n) / S.dyadicStep n,
      ⟨div_nonneg (sub_nonneg.2 hxk.1) (S.dyadicStep_pos n).le,
       (div_le_one (S.dyadicStep_pos n)).2 (by linarith [hxk.2])⟩⟩
    have hu_iff : (u : ℝ) ∈ Set.Icc ((j.1 : ℝ) * S.dyadicStep 1)
        (((j.1 : ℝ) + 1) * S.dyadicStep 1) ↔
        (x : ℝ) ∈ Set.Icc ((kj.1 : ℝ) * S.dyadicStep (n + 1))
          (((kj.1 : ℝ) + 1) * S.dyadicStep (n + 1)) := by
      have hp := S.dyadicStep_pos n
      rw [Set.mem_Icc, Set.mem_Icc, hkj_L, hkj_R]
      dsimp only [u]; rw [le_div_iff₀ hp, div_le_iff₀ hp]
      constructor <;> intro ⟨hL, hR⟩ <;> exact ⟨by linarith, by linarith⟩
    by_cases hxj : (x : ℝ) ∈ Set.Icc ((kj.1 : ℝ) * S.dyadicStep (n + 1))
        (((kj.1 : ℝ) + 1) * S.dyadicStep (n + 1))
    · rw [S.cellDilate_apply_mem (n + 1) kj f hkj0 hkj1 x hxj]
      change ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2) * g u = _
      dsimp only [g]
      rw [S.cellDilate_apply_mem 1 j' f hj0 _ u (hu_iff.2 hxj), ← mul_assoc,
        show ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2) *
            ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ (((1 : ℕ) : ℝ) / 2) =
            ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2) by
          rw [← Real.rpow_add (by positivity)]; congr 1; push_cast; ring]
      congr 2; ext; dsimp only [u, j']; rw [hkj_L, ← hstep_mul]
      field_simp [(S.dyadicStep_pos n).ne', (S.dyadicStep_pos 1).ne']; ring
    · rw [S.cellDilate_apply_of_not_mem (n + 1) kj f hkj0 hkj1 x hxj]
      change ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ ((n : ℝ) / 2) * g u = 0
      dsimp only [g]
      rw [S.cellDilate_apply_of_not_mem 1 j' f hj0 _ u (mt hu_iff.1 hxj), mul_zero]
  · rw [S.cellDilate_apply_of_not_mem n k g hk0 hk1 x hxk]
    refine (S.cellDilate_apply_of_not_mem (n + 1) kj f hkj0 hkj1 x fun hxj ↦ hxk ?_).symm
    rw [hkj_L, hkj_R] at hxj
    have h0 : 0 ≤ (j.1 : ℝ) * S.dyadicStep 1 * S.dyadicStep n :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (S.dyadicStep_pos 1).le) (S.dyadicStep_pos n).le
    have h1 : ((j.1 : ℝ) + 1) * S.dyadicStep 1 ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt j.2)
        (S.dyadicStep_pos 1).le).trans h2K_step1.le
    have := mul_le_mul_of_nonneg_right h1 (S.dyadicStep_pos n).le
    exact ⟨by linarith [hxj.1], by linarith [hxj.2]⟩

end OrthogonalSplineSeed

end PaperLib.MeasureTheory

end
