/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.SimplexViscosity
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact

/-!
# Kraaij's Comparison Principle for Mean-Field Jump Hamiltonians

Self-contained pure-proof under standard Lean axioms of Kraaij's comparison principle (Kraaij
2016, Theorem 4) for
stationary mean-field jump Hamilton–Jacobi equations on `Convex.probSimplex S` with Hamiltonian
`K(η, p) = ∑ i, ∑ j ≠ i, η i * q i j η * (exp (p j - p i) - 1)`.

## Main declarations

* **Kraaij Hamiltonian & comparison**: `PDE.kraaijHamiltonian`, `PDE.kraaijHamiltonian_def`,
  `PDE.kraaijHamiltonian_add_const`, `PDE.kraaijHamiltonian_zero`, `PDE.kraaij_comparison`,
  `PDE.kraaij_unique`.
* **Witnesses**: `PDE.isSimplexViscositySol_const_kraaij_fin_two`,
  `PDE.not_isSimplexViscositySubsol_const_kraaij_fin_two`,
  `PDE.not_isSimplexViscositySupersol_const_kraaij_fin_two`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace PDE

/-! ### 1. Kraaij's mean-field jump Hamiltonian and comparison principle -/

section KraaijComparison

variable {S : Type*} [Fintype S]

/-- Kraaij's mean-field jump Hamiltonian on `Convex.probSimplex S`:
`K(η, p) = ∑ i, ∑ j ≠ i, η i * q i j η * (exp (p j - p i) - 1)`. -/
def kraaijHamiltonian [DecidableEq S] (q : S → S → EuclideanSpace ℝ S → ℝ)
    (η p : EuclideanSpace ℝ S) : ℝ :=
  ∑ i : S, ∑ j ∈ Finset.univ.erase i, η i * q i j η * (Real.exp (p j - p i) - 1)

/-- Definitional unfolding of `PDE.kraaijHamiltonian`. -/
theorem kraaijHamiltonian_def [DecidableEq S] (q : S → S → EuclideanSpace ℝ S → ℝ)
    (η p : EuclideanSpace ℝ S) :
    kraaijHamiltonian q η p =
      ∑ i : S, ∑ j ∈ Finset.univ.erase i, η i * q i j η * (Real.exp (p j - p i) - 1) := by
  rw [kraaijHamiltonian]

/-- Gauge invariance: shifting `p` by a constant vector leaves `PDE.kraaijHamiltonian` unchanged. -/
@[simp] theorem kraaijHamiltonian_add_const [DecidableEq S] (q : S → S → EuclideanSpace ℝ S → ℝ)
    (η p : EuclideanSpace ℝ S) (c : ℝ) :
    kraaijHamiltonian q η (p + WithLp.toLp 2 (fun _ : S ↦ c)) = kraaijHamiltonian q η p := by
  simp only [kraaijHamiltonian_def, PiLp.add_apply]
  congr 1; ext i; congr 1; ext j; ring_nf

/-- Evaluating `PDE.kraaijHamiltonian` at zero momentum yields `0`. -/
@[simp] theorem kraaijHamiltonian_zero [DecidableEq S] (q : S → S → EuclideanSpace ℝ S → ℝ)
    (η : EuclideanSpace ℝ S) : kraaijHamiltonian q η 0 = 0 := by
  simp [kraaijHamiltonian_def]

/-! #### Auxiliary doubling-of-variables and boundary inward-approximation lemmas -/

private lemma contDiff_norm_sq_sub' (c : EuclideanSpace ℝ S) :
    ContDiff ℝ 1 (fun η : EuclideanSpace ℝ S ↦ ‖η - c‖ ^ 2) :=
  (contDiff_id.sub contDiff_const).norm_sq ℝ

private lemma hasFDerivAt_norm_sq_sub' (x c : EuclideanSpace ℝ S) :
    HasFDerivAt (fun η : EuclideanSpace ℝ S ↦ ‖η - c‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - c)) x := by
  have h1 : HasFDerivAt (fun η : EuclideanSpace ℝ S ↦ η - c)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S)) x := (hasFDerivAt_id x).sub_const c
  have h2 := h1.norm_sq
  convert h2 using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, ContinuousLinearMap.comp_id,
    smul_eq_mul, real_inner_comm]
  ring

private lemma isSimplexTestFun_neg_half_norm_sq_sub_left (x : EuclideanSpace ℝ S) :
    IsSimplexTestFun (fun y : EuclideanSpace ℝ S ↦ -((2 : ℝ)⁻¹ * ‖x - y‖ ^ 2)) := by
  have heq : (fun y : EuclideanSpace ℝ S ↦ -((2 : ℝ)⁻¹ * ‖x - y‖ ^ 2)) =
      fun y ↦ (-(2 : ℝ)⁻¹) * ‖y - x‖ ^ 2 := by
    ext y; rw [norm_sub_rev]; ring
  rw [heq]
  exact isSimplexTestFun_of_contDiff (contDiff_const.mul (contDiff_norm_sq_sub' x))

private lemma ambientGrad_neg_half_norm_sq_sub_left (x y : EuclideanSpace ℝ S) :
    ambientGrad (fun z : EuclideanSpace ℝ S ↦ -((2 : ℝ)⁻¹ * ‖x - z‖ ^ 2)) y = x - y := by
  have heq : (fun z : EuclideanSpace ℝ S ↦ -((2 : ℝ)⁻¹ * ‖x - z‖ ^ 2)) =
      fun z ↦ (-(2 : ℝ)⁻¹) * ‖z - x‖ ^ 2 := by
    ext z; rw [norm_sub_rev]; ring
  rw [heq]
  apply ambientGrad_eq_of_hasFDerivAt
  have hd := (hasFDerivAt_norm_sq_sub' y x).const_mul (-(2 : ℝ)⁻¹)
  convert hd using 1
  ext v
  simp only [innerSL_apply_apply, smul_apply, smul_eq_mul, inner_sub_left]
  ring

/-- Sharp weighted-AM-GM bound for the Kraaij exponential edge term:
for `0 < θ < 1`, `0 ≤ b`, `0 ≤ r`, if `a ≤ (1 + r) * b`, then
`a * (exp t - 1) - θ * b * (exp (t / θ) - 1) ≤ b * ((1 - θ) * (1 + r) ^ (1 / (1 - θ)) + θ) - a`. -/
private lemma exp_sub_one_young_bound_ratio {θ a b r : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hab : a ≤ (1 + r) * b) (t : ℝ) :
    a * (Real.exp t - 1) - θ * b * (Real.exp (t / θ) - 1) ≤
      b * ((1 - θ) * (1 + r) ^ (1 / (1 - θ)) + θ) - a := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  have hr1 : 0 ≤ 1 + r := by linarith
  have hgm := Real.geom_mean_le_arith_mean2_weighted hθ0.le h1θ.le
    (Real.exp_pos (t / θ)).le (Real.rpow_nonneg hr1 (1 / (1 - θ))) (by ring)
  have hpow1 : Real.exp (t / θ) ^ θ = Real.exp t := by
    rw [← Real.exp_mul, div_mul_cancel₀ _ hθ0.ne']
  have hpow2 : ((1 + r) ^ (1 / (1 - θ))) ^ (1 - θ) = 1 + r := by
    rw [← Real.rpow_mul hr1, one_div_mul_cancel h1θ.ne', Real.rpow_one]
  rw [hpow1, hpow2] at hgm
  have hprod : a * Real.exp t ≤ b * (θ * Real.exp (t / θ) + (1 - θ) * (1 + r) ^ (1 / (1 - θ))) := by
    calc a * Real.exp t
        ≤ ((1 + r) * b) * Real.exp t := mul_le_mul_of_nonneg_right hab (Real.exp_pos t).le
      _ = b * (Real.exp t * (1 + r)) := by ring
      _ ≤ b * (θ * Real.exp (t / θ) + (1 - θ) * (1 + r) ^ (1 / (1 - θ))) :=
          mul_le_mul_of_nonneg_left hgm hb
  linarith

/-- Boundary inward-approximation lemma for a closed-simplex viscosity supersolution of Kraaij's
equation: for every `η₀ ∈ Convex.probSimplex S`, `v η₀` is approximated from below (up to `ε`) by
values at interior points `y ∈ Convex.probSimplexInt S` arbitrarily close to `η₀`. -/
private lemma kraaij_supersol_inward_approx [DecidableEq S] [Nonempty S]
    {ρ q_min q_max Mv Mh : ℝ} (hρ : 0 < ρ) (hq_min : 0 < q_min) (hq_max_pos : 0 < q_max)
    (hMv_nn : 0 ≤ Mv) (hMh_nn : 0 ≤ Mh)
    {q : S → S → EuclideanSpace ℝ S → ℝ} {h v : EuclideanSpace ℝ S → ℝ}
    (hq_lo : ∀ i j, i ≠ j → ∀ η ∈ Convex.probSimplex S, q_min ≤ q i j η)
    (hq_hi : ∀ i j, i ≠ j → ∀ η ∈ Convex.probSimplex S, q i j η ≤ q_max)
    (hMh : ∀ η ∈ Convex.probSimplex S, |h η| ≤ Mh)
    (hMv : ∀ η ∈ Convex.probSimplex S, |v η| ≤ Mv)
    (hv : IsSimplexViscositySupersol ρ (fun η p ↦ kraaijHamiltonian q η p + h η) v) :
    ∀ (m : ℕ) (η₀ : EuclideanSpace ℝ S),
      η₀ ∈ Convex.probSimplex S → (Finset.univ.filter fun k : S ↦ η₀ k = 0).card ≤ m →
      ∀ ε > 0, ∀ r > 0, ∃ y ∈ Convex.probSimplexInt S, ‖y - η₀‖ < r ∧ v y < v η₀ + ε := by
  have hv' := isSimplexViscositySupersol_iff.1 hv
  have hcomp : IsCompact (Convex.probSimplex S) := Convex.isCompact_probSimplex S
  intro m
  induction m with
  | zero =>
    intro η₀ hη₀ hcard ε hε r hr
    have hInt : η₀ ∈ Convex.probSimplexInt S := by
      refine Convex.mem_probSimplexInt_iff.2 ⟨hη₀, fun k ↦ ?_⟩
      have hne0 : η₀ k ≠ 0 := by
        intro hk0
        have hpos : 0 < (Finset.univ.filter fun j : S ↦ η₀ j = 0).card :=
          Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk0⟩⟩
        omega
      exact lt_of_le_of_ne ((Convex.mem_probSimplex_iff.1 hη₀).1 k) (Ne.symm hne0)
    exact ⟨η₀, hInt, by simpa using hr, by linarith⟩
  | succ m ih =>
    intro η₀ hη₀ hcard ε hε r hr
    set Z : Finset S := Finset.univ.filter (fun k : S ↦ η₀ k = 0)
    by_cases hle : Z.card ≤ m
    · exact ih η₀ hη₀ hle ε hε r hr
    · have hZne : Z.Nonempty := Finset.card_pos.1 (by omega)
      set P : Finset S := Finset.univ \ Z
      have hPne : P.Nonempty := by
        by_contra hPempty
        rw [Finset.not_nonempty_iff_eq_empty] at hPempty
        have hall : ∀ k : S, η₀ k = 0 := fun k ↦ by
          by_contra hk0
          have : k ∈ P := Finset.mem_sdiff.2 ⟨Finset.mem_univ k, by simp [Z, hk0]⟩
          simp [hPempty] at this
        have hsum := (Convex.mem_probSimplex_iff.1 hη₀).2
        simp [hall] at hsum
      obtain ⟨i_min, hi_min_P, hi_min_le⟩ := P.exists_min_image (fun k ↦ η₀ k) hPne
      set c₀ : ℝ := η₀ i_min
      have hc₀_pos : 0 < c₀ := by
        have hne0 : η₀ i_min ≠ 0 := fun h0 ↦
          (Finset.mem_sdiff.1 hi_min_P).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩)
        exact lt_of_le_of_ne ((Convex.mem_probSimplex_iff.1 hη₀).1 i_min) (Ne.symm hne0)
      by_contra hno
      push Not at hno
      have hv_strict_face : ∀ z ∈ Convex.probSimplex S, ‖z - η₀‖ < r / 2 →
          (Finset.univ.filter fun k : S ↦ z k = 0).card ≤ m → v η₀ + ε / 2 ≤ v z := by
        intro z hz hzr hzm
        obtain ⟨y, hyInt, hyz, hyv⟩ := ih z hz hzm (ε / 2) (by positivity) (r / 2) (by positivity)
        have hyη : ‖y - η₀‖ < r := by
          calc ‖y - η₀‖ = ‖(y - z) + (z - η₀)‖ := by abel_nf
            _ ≤ ‖y - z‖ + ‖z - η₀‖ := norm_add_le _ _
            _ < r / 2 + r / 2 := add_lt_add hyz hzr
            _ = r := by ring
        have hvy := hno y hyInt hyη
        linarith
      set B_rhs : ℝ := ρ * Mv + Mh + (Fintype.card S : ℝ) * (Fintype.card S : ℝ) * q_max + 1
      have hB_pos : 0 < B_rhs := by positivity
      set M : ℝ := max 1 (Real.log (B_rhs / (c₀ * q_min) + 2))
      have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
      have hexpM : B_rhs < c₀ * q_min * (Real.exp M - 1) := by
        have hpos_arg : 0 < B_rhs / (c₀ * q_min) + 2 := by positivity
        have hexp : B_rhs / (c₀ * q_min) + 2 ≤ Real.exp M := by
          calc B_rhs / (c₀ * q_min) + 2 = Real.exp (Real.log (B_rhs / (c₀ * q_min) + 2)) :=
                (Real.exp_log hpos_arg).symm
            _ ≤ Real.exp M := Real.exp_le_exp.2 (le_max_right _ _)
        have h1 : B_rhs / (c₀ * q_min) < Real.exp M - 1 := by linarith
        have h2 := (div_lt_iff₀ (mul_pos hc₀_pos hq_min)).1 h1
        linarith
      have hlsc_ev := hv'.2.1 η₀ hη₀ (v η₀ - ε / 8) (by linarith)
      obtain ⟨s_lsc, hs_lsc_pos, hs_lsc⟩ :=
        Metric.nhdsWithin_basis_ball.eventually_iff.1 hlsc_ev
      set s : ℝ := min (min (r / 4) (c₀ / 2))
        (min (s_lsc / 2) (ε / (8 * (Fintype.card S : ℝ) * M + 1)))
      have hs_pos : 0 < s :=
        lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
      have hs_r : s < r / 2 :=
        lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
      have hs_c₀ : s < c₀ :=
        lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
      have hs_lsc' : s < s_lsc :=
        lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
      have hs_M : M * (Fintype.card S : ℝ) * s ≤ ε / 8 := by
        have hs_le : s ≤ ε / (8 * (Fintype.card S : ℝ) * M + 1) :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        have hden : 0 < 8 * (Fintype.card S : ℝ) * M + 1 := by positivity
        have h1 := (le_div_iff₀ hden).1 hs_le
        nlinarith
      set A : ℝ := (ε / 4) / s ^ 2
      have hA_pos : 0 < A := by positivity
      let φ : EuclideanSpace ℝ S → ℝ :=
        fun z ↦ -A * ‖z - η₀‖ ^ 2 + M * ∑ j ∈ Z, z j
      have hφ_cd : ContDiff ℝ 1 φ := by
        have hproj : ∀ j : S, ContDiff ℝ 1 (fun z : EuclideanSpace ℝ S ↦ z j) :=
          fun j ↦ (EuclideanSpace.proj j : EuclideanSpace ℝ S →L[ℝ] ℝ).contDiff
        exact (contDiff_const.mul (contDiff_norm_sq_sub' η₀)).add
          (contDiff_const.mul (ContDiff.sum fun j _ ↦ hproj j))
      set K : Set (EuclideanSpace ℝ S) := Convex.probSimplex S ∩ Metric.closedBall η₀ s
      have hK_comp : IsCompact K := hcomp.inter_right (isCompact_closedBall η₀ s).isClosed
      have hK_ne : K.Nonempty := ⟨η₀, hη₀, Metric.mem_closedBall_self hs_pos.le⟩
      have hsub_lsc : LowerSemicontinuousOn (fun z ↦ v z - φ z) K := by
        simpa [sub_eq_add_neg] using
          (hv'.2.1.mono inter_subset_left).add
            hφ_cd.continuous.neg.continuousOn.lowerSemicontinuousOn
      obtain ⟨z_star, hz_star_K, hz_star_min⟩ := hsub_lsc.exists_isMinOn hK_ne hK_comp
      have hz_star_Δ : z_star ∈ Convex.probSimplex S := hz_star_K.1
      have hz_star_dist : ‖z_star - η₀‖ ≤ s := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz_star_K.2
      have hφ_η₀ : φ η₀ = 0 := by
        simp only [φ, sub_self, norm_zero, sq, mul_zero, zero_add]
        have hsum0 : ∑ j ∈ Z, η₀ j = 0 := Finset.sum_eq_zero fun j hj ↦ (Finset.mem_filter.1 hj).2
        rw [hsum0, mul_zero]
      have hmin_le : v z_star - φ z_star ≤ v η₀ := by
        have hmem := hz_star_min ⟨hη₀, Metric.mem_closedBall_self hs_pos.le⟩
        change v z_star - φ z_star ≤ v η₀ - φ η₀ at hmem
        linarith only [hmem, hφ_η₀]
      have hz_P_pos : ∀ i ∈ P, 0 < z_star i := by
        intro i hi
        have hcoord : |z_star i - η₀ i| ≤ ‖z_star - η₀‖ := by
          simpa [PiLp.sub_apply] using PiLp.norm_apply_le (z_star - η₀) i
        have hi_ge : c₀ ≤ η₀ i := hi_min_le i hi
        linarith [(abs_le.1 (hcoord.trans hz_star_dist)).1]
      have hZ_sub : (Finset.univ.filter fun k : S ↦ z_star k = 0) ⊆ Z := fun k hk ↦ by
        by_contra hkZ
        exact (hz_P_pos k (Finset.mem_sdiff.2 ⟨Finset.mem_univ k, hkZ⟩)).ne'
          (Finset.mem_filter.1 hk).2
      have hz_Z_zero : ∀ j ∈ Z, z_star j = 0 := by
        by_contra hnot; push Not at hnot
        obtain ⟨j₀, hj₀Z, hj₀ne⟩ := hnot
        have hssub : (Finset.univ.filter fun k : S ↦ z_star k = 0) ⊂ Z :=
          Finset.ssubset_iff_subset_ne.2 ⟨hZ_sub, fun heq ↦ by
            have hmem : j₀ ∈ Finset.univ.filter (fun k : S ↦ z_star k = 0) := by
              rw [heq]; exact hj₀Z
            exact hj₀ne (Finset.mem_filter.1 hmem).2⟩
        have hcard_lt : (Finset.univ.filter fun k : S ↦ z_star k = 0).card ≤ m := by
          have := Finset.card_lt_card hssub; omega
        have hv_ge := hv_strict_face z_star hz_star_Δ (lt_of_le_of_lt hz_star_dist hs_r) hcard_lt
        have hsumZ : ∑ j ∈ Z, z_star j ≤ (Fintype.card S : ℝ) * s := by
          calc ∑ j ∈ Z, z_star j
              ≤ ∑ _j ∈ Z, s := Finset.sum_le_sum fun j hj ↦ by
                have h0 : η₀ j = 0 := (Finset.mem_filter.1 hj).2
                have hc : |z_star j - η₀ j| ≤ ‖z_star - η₀‖ := by
                  simpa [PiLp.sub_apply] using PiLp.norm_apply_le (z_star - η₀) j
                rw [h0, sub_zero,
                  abs_of_nonneg ((Convex.mem_probSimplex_iff.1 hz_star_Δ).1 j)] at hc
                exact hc.trans hz_star_dist
            _ = (Z.card : ℝ) * s := by simp
            _ ≤ (Fintype.card S : ℝ) * s :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ Z)) hs_pos.le
        have hφ_le : φ z_star ≤ ε / 8 := by
          have hA_nn : 0 ≤ A * ‖z_star - η₀‖ ^ 2 := by positivity
          have hMsum := mul_le_mul_of_nonneg_left hsumZ hM_pos.le
          simp only [φ]; linarith
        linarith
      have hz_star_lt : ‖z_star - η₀‖ < s := by
        by_contra hge; push Not at hge
        have heq_s : ‖z_star - η₀‖ = s := le_antisymm hz_star_dist hge
        have hsumZ0 : ∑ j ∈ Z, z_star j = 0 := Finset.sum_eq_zero hz_Z_zero
        have hφ_eq : φ z_star = -(ε / 4) := by
          simp only [φ, heq_s, hsumZ0, mul_zero, add_zero, A]; field_simp [hs_pos.ne']
        have hv_lsc : v η₀ - ε / 8 < v z_star :=
          hs_lsc ⟨by
            simpa [Metric.mem_ball, dist_eq_norm] using lt_of_le_of_lt hz_star_dist hs_lsc',
            hz_star_Δ⟩
        linarith
      have hlocMin : IsLocalMinOn (fun z ↦ v z - φ z) (Convex.probSimplex S) z_star := by
        have hball_nhds : Metric.closedBall η₀ s ∈ 𝓝 z_star :=
          Metric.closedBall_mem_nhds_of_mem
            (by simpa [Metric.mem_ball, dist_eq_norm] using hz_star_lt)
        exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds hball_nhds)) fun z hz ↦ hz_star_min hz
      have hgrad : ambientGrad φ z_star =
          WithLp.toLp 2 (fun k : S ↦ -2 * A * (z_star k - η₀ k) + if k ∈ Z then M else 0) := by
        apply ambientGrad_eq_of_hasFDerivAt
        have h1 := (hasFDerivAt_norm_sq_sub' z_star η₀).const_mul (-A)
        have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ S ↦ M * ∑ j ∈ Z, z j)
            (M • ∑ j ∈ Z, (EuclideanSpace.proj j : EuclideanSpace ℝ S →L[ℝ] ℝ)) z_star :=
          (HasFDerivAt.fun_sum fun j _ ↦
            ((EuclideanSpace.proj j : EuclideanSpace ℝ S →L[ℝ] ℝ).hasFDerivAt)).const_mul M
        convert h1.fun_add h2 using 1
        ext w
        simp only [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          dotProduct, add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
          PiLp.sub_apply, smul_eq_mul]
        have hsum_ite : ∑ i : S, (if i ∈ Z then M else 0) * w i = M * ∑ j ∈ Z, w j := by
          calc ∑ i : S, (if i ∈ Z then M else 0) * w i
              = ∑ i : S, (if i ∈ Z then M * w i else 0) :=
                Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
            _ = ∑ i ∈ Finset.univ.filter (· ∈ Z), M * w i := (Finset.sum_filter _ _).symm
            _ = ∑ i ∈ Z, M * w i := by congr 1; ext x; simp
            _ = M * ∑ j ∈ Z, w j := (Finset.mul_sum _ _ _).symm
        calc ∑ i : S, w i * (-2 * A * (z_star i - η₀ i) + if i ∈ Z then M else 0)
            = -2 * A * ∑ i : S, w i * (z_star i - η₀ i) +
                ∑ i : S, (if i ∈ Z then M else 0) * w i := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = -A * (2 * ∑ i : S, w i * (z_star i - η₀ i)) + M * ∑ j ∈ Z, w j := by
              rw [hsum_ite]; ring
      have hsumP : ∑ i ∈ P, (z_star i - η₀ i) = 0 := by
        have hsplit : ∑ k : S, (z_star k - η₀ k) =
            (∑ i ∈ P, (z_star i - η₀ i)) + ∑ j ∈ Z, (z_star j - η₀ j) := by
          simpa [P] using (Finset.sum_sdiff (Finset.subset_univ Z)
            (f := fun k ↦ z_star k - η₀ k)).symm
        have htot : ∑ k : S, (z_star k - η₀ k) = 0 := by
          rw [Finset.sum_sub_distrib, (Convex.mem_probSimplex_iff.1 hz_star_Δ).2,
            (Convex.mem_probSimplex_iff.1 hη₀).2, sub_self]
        have hZ0 : ∑ j ∈ Z, (z_star j - η₀ j) = 0 := Finset.sum_eq_zero fun j hj ↦ by
          rw [hz_Z_zero j hj, (Finset.mem_filter.1 hj).2, sub_self]
        linarith
      obtain ⟨i₀, hi₀P, hi₀_ge⟩ : ∃ i₀ ∈ P, 0 ≤ z_star i₀ - η₀ i₀ := by
        by_contra hall; push Not at hall
        have hneg : ∑ i ∈ P, (z_star i - η₀ i) < 0 := Finset.sum_neg hall hPne
        linarith
      obtain ⟨j₀, hj₀Z⟩ := hZne
      have hij₀ : j₀ ≠ i₀ := fun heq ↦ (Finset.mem_sdiff.1 hi₀P).2 (heq ▸ hj₀Z)
      have hi₀_coord : c₀ ≤ z_star i₀ := (hi_min_le i₀ hi₀P).trans (by linarith)
      set p : EuclideanSpace ℝ S := ambientGrad φ z_star
      have hp_j₀ : p j₀ = M := by
        simp [p, hgrad, hz_Z_zero j₀ hj₀Z, (Finset.mem_filter.1 hj₀Z).2, hj₀Z]
      have hp_i₀ : p i₀ ≤ 0 := by
        have hi₀nZ : i₀ ∉ Z := (Finset.mem_sdiff.1 hi₀P).2
        simp only [p, hgrad, PiLp.toLp_apply, hi₀nZ, ↓reduceIte, add_zero]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) hA_pos.le) hi₀_ge
      have hK_ge : c₀ * q_min * (Real.exp M - 1) -
          (Fintype.card S : ℝ) * (Fintype.card S : ℝ) * q_max ≤ kraaijHamiltonian q z_star p := by
        rw [kraaijHamiltonian_def]
        have hterm_ge : ∀ i : S, ∀ j ∈ Finset.univ.erase i,
            -q_max ≤ z_star i * q i j z_star * (Real.exp (p j - p i) - 1) := by
          intro i j hj
          have hzi0 : 0 ≤ z_star i := (Convex.mem_probSimplex_iff.1 hz_star_Δ).1 i
          have hzi1 : z_star i ≤ 1 := Convex.coord_le_one_of_mem_probSimplex hz_star_Δ i
          have hq0 : 0 ≤ q i j z_star :=
            hq_min.le.trans (hq_lo i j (Finset.ne_of_mem_erase hj).symm _ hz_star_Δ)
          have hq1 : q i j z_star ≤ q_max := hq_hi i j (Finset.ne_of_mem_erase hj).symm _ hz_star_Δ
          have hexp1 : -1 ≤ Real.exp (p j - p i) - 1 := by linarith [Real.exp_pos (p j - p i)]
          have hprod : z_star i * q i j z_star ≤ q_max :=
            (mul_le_mul_of_nonneg_right hzi1 hq0).trans (by simpa using hq1)
          have hprod0 : 0 ≤ z_star i * q i j z_star := mul_nonneg hzi0 hq0
          calc -q_max = -(1 * q_max) := by ring
            _ ≤ -(z_star i * q i j z_star) := neg_le_neg (by linarith)
            _ = z_star i * q i j z_star * (-1) := by ring
            _ ≤ z_star i * q i j z_star * (Real.exp (p j - p i) - 1) :=
                mul_le_mul_of_nonneg_left hexp1 hprod0
        have hbig : c₀ * q_min * (Real.exp M - 1) ≤
            z_star i₀ * q i₀ j₀ z_star * (Real.exp (p j₀ - p i₀) - 1) := by
          have hq_ge : q_min ≤ q i₀ j₀ z_star := hq_lo i₀ j₀ hij₀.symm _ hz_star_Δ
          have hexp_ge : Real.exp M - 1 ≤ Real.exp (p j₀ - p i₀) - 1 :=
            sub_le_sub_right (Real.exp_le_exp.2 (by linarith)) 1
          have hexp_pos : 0 ≤ Real.exp M - 1 := by linarith [Real.one_le_exp hM_pos.le]
          calc c₀ * q_min * (Real.exp M - 1)
              ≤ (z_star i₀ * q i₀ j₀ z_star) * (Real.exp M - 1) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hi₀_coord hq_ge hq_min.le (by linarith)) hexp_pos
            _ ≤ z_star i₀ * q i₀ j₀ z_star * (Real.exp (p j₀ - p i₀) - 1) :=
                mul_le_mul_of_nonneg_left hexp_ge (mul_nonneg (by linarith) (hq_min.le.trans hq_ge))
        have hinner_ge : ∀ i : S,
            -(Fintype.card S : ℝ) * q_max ≤
              ∑ j ∈ Finset.univ.erase i, z_star i * q i j z_star * (Real.exp (p j - p i) - 1) := by
          intro i
          have hc : ((Finset.univ.erase i).card : ℝ) ≤ (Fintype.card S : ℝ) :=
            Nat.cast_le.2 (Finset.card_le_univ _)
          calc -(Fintype.card S : ℝ) * q_max
              ≤ -((Finset.univ.erase i).card : ℝ) * q_max := by
                rw [neg_mul, neg_mul, neg_le_neg_iff]
                exact mul_le_mul_of_nonneg_right hc hq_max_pos.le
            _ = ∑ _j ∈ Finset.univ.erase i, (-q_max) := by simp [neg_mul]
            _ ≤ _ := Finset.sum_le_sum fun j hj ↦ hterm_ge i j hj
        have hi₀_sum : c₀ * q_min * (Real.exp M - 1) - (Fintype.card S : ℝ) * q_max ≤
            ∑ j ∈ Finset.univ.erase i₀,
              z_star i₀ * q i₀ j z_star * (Real.exp (p j - p i₀) - 1) := by
          have hj₀_mem : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.2 ⟨hij₀, Finset.mem_univ j₀⟩
          rw [← Finset.add_sum_erase _ _ hj₀_mem]
          have hc : (((Finset.univ.erase i₀).erase j₀).card : ℝ) ≤ (Fintype.card S : ℝ) :=
            Nat.cast_le.2 (Finset.card_le_univ _)
          have hrest : -(Fintype.card S : ℝ) * q_max ≤
              ∑ j ∈ (Finset.univ.erase i₀).erase j₀,
                z_star i₀ * q i₀ j z_star * (Real.exp (p j - p i₀) - 1) := by
            calc -(Fintype.card S : ℝ) * q_max
                ≤ -(((Finset.univ.erase i₀).erase j₀).card : ℝ) * q_max := by
                  rw [neg_mul, neg_mul, neg_le_neg_iff]
                  exact mul_le_mul_of_nonneg_right hc hq_max_pos.le
              _ = ∑ _j ∈ (Finset.univ.erase i₀).erase j₀, (-q_max) := by simp [neg_mul]
              _ ≤ _ := Finset.sum_le_sum fun j hj ↦ hterm_ge i₀ j (Finset.mem_of_mem_erase hj)
          linarith only [hbig, hrest]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hrest_i : -((Fintype.card S : ℝ) - 1) * ((Fintype.card S : ℝ) * q_max) ≤
            ∑ i ∈ Finset.univ.erase i₀,
              ∑ j ∈ Finset.univ.erase i, z_star i * q i j z_star * (Real.exp (p j - p i) - 1) := by
          have hcard_er : ((Finset.univ.erase i₀).card : ℝ) = (Fintype.card S : ℝ) - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
              Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos), Nat.cast_one]
          calc -((Fintype.card S : ℝ) - 1) * ((Fintype.card S : ℝ) * q_max)
              = ∑ _i ∈ Finset.univ.erase i₀, (-(Fintype.card S : ℝ) * q_max) := by
                rw [Finset.sum_const, nsmul_eq_mul, hcard_er]; ring
            _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hinner_ge i
        have heq_rhs : (Fintype.card S : ℝ) * q_max +
            ((Fintype.card S : ℝ) - 1) * ((Fintype.card S : ℝ) * q_max) =
            (Fintype.card S : ℝ) * (Fintype.card S : ℝ) * q_max := by ring
        linarith only [hi₀_sum, hrest_i, heq_rhs]
      have hsup := hv'.2.2 (isSimplexTestFun_of_contDiff hφ_cd) hz_star_Δ hlocMin
      have hv_bd : v z_star ≤ Mv := (abs_le.1 (hMv z_star hz_star_Δ)).2
      have hh_bd : -Mh ≤ h z_star := (abs_le.1 (hMh z_star hz_star_Δ)).1
      have hρv : ρ * v z_star ≤ ρ * Mv := mul_le_mul_of_nonneg_left hv_bd hρ.le
      change 0 ≤ ρ * v z_star - (kraaijHamiltonian q z_star p + h z_star) at hsup
      linarith only [hsup, hρv, hh_bd, hK_ge, hexpM]

private lemma kraaij_doubling_hedge [DecidableEq S]
    {q : S → S → EuclideanSpace ℝ S → ℝ}
    {q_min q_max δ gap_α tol_q tol_r r_lim θ lam : ℝ}
    {x y p : EuclideanSpace ℝ S}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hlam_eq : lam = (1 - δ) * θ)
    (hq_min : 0 < q_min) (htol_r : 0 ≤ tol_r) (htol_q : 0 ≤ tol_q) (hr_lim : 0 < r_lim)
    (hxΔ : x ∈ Convex.probSimplex S) (hyΔ : y ∈ Convex.probSimplex S)
    (hgap : 0 ≤ gap_α) (hxy_norm : ‖x - y‖ ≤ 2 * δ + gap_α)
    (hy_ge : ∀ i : S, (1 - δ) * x i ≤ y i)
    (hq_lo : ∀ i j, i ≠ j → ∀ η ∈ Convex.probSimplex S, q_min ≤ q i j η)
    (hq_hi : ∀ i j, i ≠ j → ∀ η ∈ Convex.probSimplex S, q i j η ≤ q_max)
    (hq_dist : ∀ i j, i ≠ j → |q i j x - q i j y| ≤ tol_q)
    (htol_q_bd : tol_q ≤ q_min * min (r_lim / 8) (1 / 4))
    (hrpow_bd : (1 + r_lim / 2) ^ (1 / (1 - θ)) - 1 ≤ tol_r)
    (hδ_rlim : δ ≤ r_lim / 8) :
    ∀ i : S, ∀ j ∈ Finset.univ.erase i,
      x i * q i j x * (Real.exp (((1 - δ) • p) j - ((1 - δ) • p) i) - 1) -
        lam * (y i * q i j y * (Real.exp ((θ⁻¹ • p) j - (θ⁻¹ • p) i) - 1)) ≤
      q_max * tol_r + (2 * δ + gap_α) * q_max + tol_q := by
  intro i j hj
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  set a : ℝ := x i * q i j x
  set b : ℝ := y i * q i j y
  have hxi0 : 0 ≤ x i := (Convex.mem_probSimplex_iff.1 hxΔ).1 i
  have hyi0 : 0 ≤ y i := (Convex.mem_probSimplex_iff.1 hyΔ).1 i
  have hyi1 : y i ≤ 1 := Convex.coord_le_one_of_mem_probSimplex hyΔ i
  have hqx_ge : q_min ≤ q i j x := hq_lo i j hij x hxΔ
  have hqy_ge : q_min ≤ q i j y := hq_lo i j hij y hyΔ
  have hqy_le : q i j y ≤ q_max := hq_hi i j hij y hyΔ
  have hq_max_nn : 0 ≤ q_max := hq_min.le.trans (hqy_ge.trans hqy_le)
  have hb0 : 0 ≤ b := mul_nonneg hyi0 (hq_min.le.trans hqy_ge)
  have hb_le : b ≤ q_max :=
    (mul_le_mul_of_nonneg_right hyi1 (hq_min.le.trans hqy_ge)).trans (by simpa using hqy_le)
  have hq_ratio : q i j x ≤ (1 + min (r_lim / 8) (1 / 4)) * q i j y := by
    have h1 : q i j x - q i j y ≤ q_min * min (r_lim / 8) (1 / 4) :=
      (abs_le.1 (hq_dist i j hij)).2.trans htol_q_bd
    have h2 := mul_le_mul_of_nonneg_right hqy_ge (le_min (by positivity) (by positivity) :
      (0 : ℝ) ≤ min (r_lim / 8) (1 / 4))
    linarith only [h1, h2]
  have hxi_le : x i ≤ (1 + 2 * δ) * y i := by
    have h1 := hy_ge i
    have hfac : 1 ≤ (1 - δ) * (1 + 2 * δ) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 + 2 * δ)
    have h3 := mul_le_mul_of_nonneg_left hfac hxi0
    linarith only [h2, h3]
  set r_eff : ℝ := r_lim / 2
  have hr_eff_pos : 0 < r_eff := by positivity
  have hab : a ≤ (1 + r_eff) * b := by
    have hprod_fac : (1 + 2 * δ) * (1 + min (r_lim / 8) (1 / 4)) ≤ 1 + r_eff := by
      have hm1 : min (r_lim / 8) (1 / 4) ≤ r_lim / 8 := min_le_left _ _
      have h2d1 : 2 * δ * min (r_lim / 8) (1 / 4) ≤ 1 * (r_lim / 8) :=
        mul_le_mul (by linarith) hm1 (le_min (by positivity) (by positivity)) zero_le_one
      have hexp : (1 + 2 * δ) * (1 + min (r_lim / 8) (1 / 4)) =
          1 + 2 * δ + min (r_lim / 8) (1 / 4) + 2 * δ * min (r_lim / 8) (1 / 4) := by ring
      have hreff : r_eff = r_lim / 2 := rfl
      linarith only [hexp, hm1, h2d1, hδ_rlim, hreff]
    calc a = x i * q i j x := rfl
      _ ≤ ((1 + 2 * δ) * y i) * ((1 + min (r_lim / 8) (1 / 4)) * q i j y) :=
          mul_le_mul hxi_le hq_ratio (hq_min.le.trans hqx_ge) (by positivity)
      _ = ((1 + 2 * δ) * (1 + min (r_lim / 8) (1 / 4))) * b := by ring
      _ ≤ (1 + r_eff) * b := mul_le_mul_of_nonneg_right hprod_fac hb0
  set t : ℝ := ((1 - δ) • p) j - ((1 - δ) • p) i
  have ht_div : (θ⁻¹ • p) j - (θ⁻¹ • p) i = t / lam := by
    simp only [t, hlam_eq, PiLp.smul_apply, smul_eq_mul]
    field_simp [hθ0.ne', (show 1 - δ ≠ 0 by linarith)]
  rw [ht_div]
  have hyoung := exp_sub_one_young_bound_ratio hlam0 hlam1 hb0 hr_eff_pos.le hab t
  have h1θ_pos : 0 < 1 - θ := sub_pos.2 hθ1
  have h1lam_ge : 1 - θ ≤ 1 - lam := by rw [hlam_eq]; nlinarith
  have hexp_mon : (1 + r_eff) ^ (1 / (1 - lam)) ≤ (1 + r_eff) ^ (1 / (1 - θ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (one_div_le_one_div_of_le h1θ_pos h1lam_ge)
  have hterm1 : b * ((1 - lam) * (1 + r_eff) ^ (1 / (1 - lam)) + lam) - b ≤ q_max * tol_r := by
    have h1 : (1 - lam) * ((1 + r_eff) ^ (1 / (1 - lam)) - 1) ≤ tol_r := by
      have hnn : 0 ≤ (1 + r_eff) ^ (1 / (1 - lam)) - 1 := by
        have := Real.one_le_rpow (by linarith : (1 : ℝ) ≤ 1 + r_eff)
          (by positivity : 0 ≤ 1 / (1 - lam))
        linarith
      have hle1 : 1 - lam ≤ 1 := by linarith
      calc (1 - lam) * ((1 + r_eff) ^ (1 / (1 - lam)) - 1)
          ≤ 1 * ((1 + r_eff) ^ (1 / (1 - lam)) - 1) := mul_le_mul_of_nonneg_right hle1 hnn
        _ ≤ tol_r := by linarith only [hexp_mon, hrpow_bd]
    have hrew : b * ((1 - lam) * (1 + r_eff) ^ (1 / (1 - lam)) + lam) - b =
        b * ((1 - lam) * ((1 + r_eff) ^ (1 / (1 - lam)) - 1)) := by ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_left h1 hb0).trans (mul_le_mul_of_nonneg_right hb_le htol_r)
  have hba : b - a ≤ (2 * δ + gap_α) * q_max + tol_q := by
    have hxy_i : y i - x i ≤ 2 * δ + gap_α := by
      have hc : |x i - y i| ≤ ‖x - y‖ := by
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) i
      linarith [(abs_le.1 (hc.trans hxy_norm)).1]
    have hxi1 : x i ≤ 1 := Convex.coord_le_one_of_mem_probSimplex hxΔ i
    have h1 : (y i - x i) * q i j y ≤ (2 * δ + gap_α) * q_max := by
      by_cases hsign : 0 ≤ y i - x i
      · exact mul_le_mul hxy_i hqy_le (hq_min.le.trans hqy_ge) (by positivity)
      · push Not at hsign
        exact (mul_nonpos_of_nonpos_of_nonneg hsign.le (hq_min.le.trans hqy_ge)).trans
          (mul_nonneg (by linarith) hq_max_nn)
    have h2 : x i * (q i j y - q i j x) ≤ tol_q := by
      have hqdiff : q i j y - q i j x ≤ tol_q := by linarith [(abs_le.1 (hq_dist i j hij)).1]
      by_cases hsign : 0 ≤ q i j y - q i j x
      · exact (mul_le_mul_of_nonneg_right hxi1 hsign).trans (by linarith only [hqdiff])
      · push Not at hsign
        exact (mul_nonpos_of_nonneg_of_nonpos hxi0 hsign.le).trans htol_q
    have hsplit : b - a = (y i - x i) * q i j y + x i * (q i j y - q i j x) := by
      simp only [a, b]; ring
    linarith only [h1, h2, hsplit]
  linarith only [hyoung, hterm1, hba]

/-- Algebraic combination closing the doubling-of-variables estimate once the Hamiltonian
difference and interior approximation bounds are established. -/
private lemma kraaij_doubling_finish {ρ δ θ lam Mv Mh ε ux vy vy₀ vη₀ uη₀ hx hy : ℝ}
    (hρ : 0 < ρ) (hδ_pos : 0 < δ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hlam1 : lam < 1)
    (hlam_def : lam = (1 - δ) * θ) (hMv_nn : 0 ≤ Mv) (hMh_nn : 0 ≤ Mh) (hε : 0 < ε)
    (hvy : |vy| ≤ Mv) (hvη₀ : |vη₀| ≤ Mv) (hhy : |hy| ≤ Mh)
    (hθ_err : (1 - θ) * (ρ * Mv + Mh) ≤ ρ * ε / 8)
    (hδ_Mh : δ * (ρ * Mv + Mh) ≤ ρ * ε / 16)
    (hu_sub_v_ge : uη₀ - θ * vy₀ ≤ ux - θ * vy)
    (hy₀_v : vy₀ < vη₀ + ε / 8)
    (hh_diff : hx - hy ≤ ρ * ε / 8)
    (hcomb : ρ * (ux - lam * vy) ≤ (hx - lam * hy) + ρ * ε / 4) :
    uη₀ ≤ vη₀ + ε := by
  have h1θ_pos : 0 < 1 - θ := by linarith
  have h1 : ρ * (uη₀ - θ * vy₀) ≤ ρ * (ux - θ * vy) :=
    mul_le_mul_of_nonneg_left hu_sub_v_ge hρ.le
  have h2 : ρ * (ux - θ * vy) = ρ * (ux - lam * vy) - ρ * ((θ - lam) * vy) := by ring
  have h3 : hx - lam * hy = (hx - hy) + (1 - lam) * hy := by ring
  have h4 : (1 - lam) * hy ≤ (1 - θ) * Mh + δ * Mh := by
    have ha := (abs_le.1 hhy).2
    have hb := mul_le_mul_of_nonneg_left ha (sub_nonneg.2 hlam1.le)
    have h1lam : (1 - lam) * Mh = (1 - θ) * Mh + δ * θ * Mh := by rw [hlam_def]; ring
    have hδθ : δ * θ * Mh ≤ δ * Mh :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hδ_pos.le hθ1.le) hMh_nn
    linarith only [hb, h1lam, hδθ]
  have h5 : ρ * (uη₀ - vη₀) = ρ * (uη₀ - θ * vy₀) + ρ * θ * (vy₀ - vη₀) +
      ρ * (1 - θ) * (-vη₀) := by ring
  have h6 : ρ * θ * (vy₀ - vη₀) ≤ ρ * (ε / 8) := by
    have hdiff_nn : vy₀ - vη₀ ≤ ε / 8 := by linarith only [hy₀_v]
    have hmul := mul_le_mul_of_nonneg_left hdiff_nn (mul_pos hρ hθ0).le
    have hθ_bd : ρ * θ * (ε / 8) ≤ ρ * (ε / 8) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hρ.le hθ1.le) (by positivity)
    linarith only [hmul, hθ_bd]
  have h7 : -(ρ * ((θ - lam) * vy)) ≤ ρ * δ * Mv := by
    have h8 : -vy ≤ Mv := by linarith [(abs_le.1 hvy).1]
    have h9 : -(ρ * ((θ - lam) * vy)) = ρ * (δ * θ) * (-vy) := by rw [hlam_def]; ring
    have h10 : ρ * (δ * θ) * (-vy) ≤ ρ * (δ * θ) * Mv :=
      mul_le_mul_of_nonneg_left h8 (by positivity)
    have h11 : ρ * (δ * θ) * Mv ≤ ρ * δ * Mv := by
      have h12 : δ * θ ≤ δ := mul_le_of_le_one_right hδ_pos.le hθ1.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 hρ.le) hMv_nn
    linarith only [h9, h10, h11]
  have hvη₀_bd : ρ * (1 - θ) * (-vη₀) ≤ (1 - θ) * (ρ * Mv) := by
    have h8 : -vη₀ ≤ Mv := by linarith [(abs_le.1 hvη₀).1]
    have h9 := mul_le_mul_of_nonneg_left h8 (mul_pos hρ h1θ_pos).le
    linarith only [h9]
  have hθ_err' : (1 - θ) * (ρ * Mv) + (1 - θ) * Mh ≤ ρ * ε / 8 := by linarith only [hθ_err]
  have hδ_Mh' : ρ * δ * Mv + δ * Mh ≤ ρ * ε / 16 := by linarith only [hδ_Mh]
  have hfinal : ρ * (uη₀ - vη₀) ≤ ρ * ε := by
    linarith only [h1, h2, h3, h4, h5, h6, h7, hvη₀_bd, hcomb, hh_diff, hθ_err', hδ_Mh',
      mul_pos hρ hε]
  have hdiff_le : uη₀ - vη₀ ≤ ε := (mul_le_mul_iff_right₀ hρ).1 hfinal
  linarith only [hdiff_le]

/-- Sums the edgewise doubling bound `kraaij_doubling_hedge` across all ordered pairs `i ≠ j` to
control `K(x, (1 - δ)p) - lam * K(y, θ⁻¹ p) ≤ ρ * ε / 4`. -/
private lemma kraaij_doubling_ham_diff [DecidableEq S]
    {q : S → S → EuclideanSpace ℝ S → ℝ} {x y p : EuclideanSpace ℝ S}
    {ρ ε δ θ lam q_max tol_r tol_q gap_α : ℝ}
    (hρ : 0 < ρ) (hε : 0 < ε) (hδ_nn : 0 ≤ δ) (hq_max_nn : 0 ≤ q_max)
    (htol_r_nn : 0 ≤ tol_r) (htol_q_nn : 0 ≤ tol_q) (hgap_α_nn : 0 ≤ gap_α)
    (hp1 : ((Fintype.card S : ℝ) * (Fintype.card S : ℝ)) * q_max * tol_r ≤ ρ * ε / 16)
    (hp2 : ((Fintype.card S : ℝ) * (Fintype.card S : ℝ)) * (2 * δ * q_max) ≤ ρ * ε / 16)
    (hp3 : ((Fintype.card S : ℝ) * (Fintype.card S : ℝ)) * (gap_α * q_max) ≤ ρ * ε / 32)
    (hp4 : ((Fintype.card S : ℝ) * (Fintype.card S : ℝ)) * tol_q ≤ ρ * ε / 32)
    (hedge : ∀ i j, j ∈ Finset.univ.erase i →
      x i * q i j x * (Real.exp (((1 - δ) • p) j - ((1 - δ) • p) i) - 1) -
        lam * (y i * q i j y * (Real.exp ((θ⁻¹ • p) j - (θ⁻¹ • p) i) - 1)) ≤
        q_max * tol_r + (2 * δ + gap_α) * q_max + tol_q) :
    kraaijHamiltonian q x ((1 - δ) • p) - lam * kraaijHamiltonian q y (θ⁻¹ • p) ≤ ρ * ε / 4 := by
  set Cedge : ℝ := q_max * tol_r + (2 * δ + gap_α) * q_max + tol_q
  have hCedge_nn : 0 ≤ Cedge := by positivity
  rw [kraaijHamiltonian_def, kraaijHamiltonian_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hrow : ∀ i : S,
      ∑ j ∈ Finset.univ.erase i,
          x i * q i j x * (Real.exp (((1 - δ) • p) j - ((1 - δ) • p) i) - 1) -
        lam * ∑ j ∈ Finset.univ.erase i,
          y i * q i j y * (Real.exp ((θ⁻¹ • p) j - (θ⁻¹ • p) i) - 1) ≤
        (Fintype.card S : ℝ) * Cedge := fun i ↦ by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (Finset.sum_le_sum fun j hj ↦ hedge i j hj).trans <| by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _)) hCedge_nn
  have hsum : _ ≤ ((Fintype.card S : ℝ) * (Fintype.card S : ℝ)) * Cedge :=
    (Finset.sum_le_sum fun i _ ↦ hrow i).trans <| by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  have hN2_Cedge : ((Fintype.card S : ℝ) * (Fintype.card S : ℝ)) * Cedge ≤ ρ * ε / 4 := by
    have hexp : ((Fintype.card S : ℝ) * (Fintype.card S : ℝ)) * Cedge =
        ((Fintype.card S : ℝ) * (Fintype.card S : ℝ)) * q_max * tol_r +
        ((Fintype.card S : ℝ) * (Fintype.card S : ℝ)) * (2 * δ * q_max) +
        ((Fintype.card S : ℝ) * (Fintype.card S : ℝ)) * (gap_α * q_max) +
        ((Fintype.card S : ℝ) * (Fintype.card S : ℝ)) * tol_q := by
      simp only [Cedge]; ring
    linarith only [hexp, hp1, hp2, hp3, hp4, mul_pos hρ hε]
  exact hsum.trans hN2_Cedge

/-- Doubling-of-variables core lemma for `PDE.kraaij_comparison`: given `η₀ ∈ Δ` and `ε > 0`
together with fixed interior contraction parameters, proves `u η₀ ≤ v η₀ + ε`. -/
private lemma kraaij_doubling_step_eps [DecidableEq S] [Nonempty S]
    {ρ q_min q_max Mu Mv Mh : ℝ} (hρ : 0 < ρ) (hq_min : 0 < q_min) (hq_max_pos : 0 < q_max)
    (hMu_nn : 0 ≤ Mu) (hMv_nn : 0 ≤ Mv) (hMh_nn : 0 ≤ Mh)
    {q : S → S → EuclideanSpace ℝ S → ℝ} {h u v : EuclideanSpace ℝ S → ℝ}
    (hq_lo : ∀ i j, i ≠ j → ∀ η ∈ Convex.probSimplex S, q_min ≤ q i j η)
    (hq_hi : ∀ i j, i ≠ j → ∀ η ∈ Convex.probSimplex S, q i j η ≤ q_max)
    (hMu : ∀ η ∈ Convex.probSimplex S, |u η| ≤ Mu)
    (hMv : ∀ η ∈ Convex.probSimplex S, |v η| ≤ Mv)
    (hMh : ∀ η ∈ Convex.probSimplex S, |h η| ≤ Mh)
    (hh_uc : UniformContinuousOn h (Convex.probSimplex S))
    (hq_uc : ∀ i j, i ≠ j → UniformContinuousOn (q i j) (Convex.probSimplex S))
    (hu : IsSimplexViscositySubsol ρ (fun η p ↦ kraaijHamiltonian q η p + h η) u)
    (hv : IsSimplexViscositySupersol ρ (fun η p ↦ kraaijHamiltonian q η p + h η) v)
    (hv_inward : ∀ (m : ℕ) (η₀ : EuclideanSpace ℝ S),
      η₀ ∈ Convex.probSimplex S → (Finset.univ.filter fun k : S ↦ η₀ k = 0).card ≤ m →
      ∀ ε > 0, ∀ r > 0, ∃ y ∈ Convex.probSimplexInt S, ‖y - η₀‖ < r ∧ v y < v η₀ + ε)
    {η₀ : EuclideanSpace ℝ S} (hη₀ : η₀ ∈ Convex.probSimplex S) {ε : ℝ} (hε : 0 < ε) :
    u η₀ ≤ v η₀ + ε := by
  have hu' := isSimplexViscositySubsol_iff.1 hu
  have hv' := isSimplexViscositySupersol_iff.1 hv
  have hcomp : IsCompact (Convex.probSimplex S) := Convex.isCompact_probSimplex S
  have hcomp2 : IsCompact (Convex.probSimplex S ×ˢ Convex.probSimplex S) := hcomp.prod hcomp
  have hne : (Convex.probSimplex S).Nonempty :=
    ⟨Convex.simplexBarycenter S, Convex.simplexBarycenter_mem_probSimplex⟩
  have hne2 : (Convex.probSimplex S ×ˢ Convex.probSimplex S).Nonempty := hne.prod hne
  set gap_θ : ℝ := min (1 / 2) (ρ * ε / (8 * (ρ * Mv + Mh + 1)))
  have hgap_θ_pos : 0 < gap_θ := lt_min (by positivity) (by positivity)
  set θ : ℝ := 1 - gap_θ
  have hθ0 : 0 < θ := by linarith [min_le_left (1 / 2) (ρ * ε / (8 * (ρ * Mv + Mh + 1)))]
  have hθ1 : θ < 1 := by linarith
  have h1θ_pos : 0 < 1 - θ := by linarith
  have hθ_err : (1 - θ) * (ρ * Mv + Mh) ≤ ρ * ε / 8 := by
    have hg : 1 - θ = gap_θ := by ring
    rw [hg]
    have hle : gap_θ ≤ ρ * ε / (8 * (ρ * Mv + Mh + 1)) := min_le_right _ _
    have h1 := (le_div_iff₀ (by positivity : 0 < 8 * (ρ * Mv + Mh + 1))).1 hle
    nlinarith
  set N2 : ℝ := (Fintype.card S : ℝ) * (Fintype.card S : ℝ)
  have hN2_pos : 0 < N2 := by positivity
  set tol_r : ℝ := ρ * ε / (16 * N2 * q_max + 1)
  have htol_r_pos : 0 < tol_r := by positivity
  have hrpow_cont : ContinuousAt (fun r : ℝ ↦ (1 + r) ^ (1 / (1 - θ))) 0 :=
    (show ContinuousAt (fun r : ℝ ↦ 1 + r) 0 from continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (by norm_num))
  obtain ⟨r_lim, hr_lim_pos, hr_lim_bd⟩ := Metric.continuousAt_iff.1 hrpow_cont tol_r htol_r_pos
  set tol_q : ℝ := min (ρ * ε / (32 * N2)) (q_min * min (r_lim / 8) (1 / 4))
  have htol_q_pos : 0 < tol_q :=
    lt_min (by positivity) (mul_pos hq_min (lt_min (by positivity) (by positivity)))
  obtain ⟨ρ_h, hρ_h_pos, hρ_h⟩ :=
    Metric.uniformContinuousOn_iff.1 hh_uc (ρ * ε / 8) (by positivity)
  have hq_radii : ∀ p : S × S, ∃ ρ_p > 0, p.1 ≠ p.2 →
      ∀ x ∈ Convex.probSimplex S, ∀ y ∈ Convex.probSimplex S,
        dist x y < ρ_p → dist (q p.1 p.2 x) (q p.1 p.2 y) < tol_q := by
    intro ⟨i, j⟩
    by_cases hij : i = j
    · exact ⟨1, one_pos, fun h ↦ absurd hij h⟩
    · obtain ⟨ρ_p, hρ_p, hbd⟩ := Metric.uniformContinuousOn_iff.1 (hq_uc i j hij) tol_q htol_q_pos
      exact ⟨ρ_p, hρ_p, fun _ ↦ hbd⟩
  choose ρ_q hρ_q_pos hρ_q_bd using hq_radii
  obtain ⟨p_min, _, hp_min_le⟩ :=
    (Finset.univ : Finset (S × S)).exists_min_image ρ_q Finset.univ_nonempty
  set ρ_uc : ℝ := min ρ_h (ρ_q p_min)
  have hρ_uc_pos : 0 < ρ_uc := lt_min hρ_h_pos (hρ_q_pos p_min)
  set δ : ℝ := min (min (1 / 2) (r_lim / 8))
    (min (min (ρ_uc / 8) (ρ * ε / (16 * (ρ * Mv + Mh + 1))))
      (ρ * ε / (32 * N2 * q_max + 1)))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (by positivity) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
  have hδ_half : δ ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_rlim : δ ≤ r_lim / 8 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_uc : δ ≤ ρ_uc / 8 :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδ_Mh : δ * (ρ * Mv + Mh) ≤ ρ * ε / 16 := by
    have hle : δ ≤ ρ * ε / (16 * (ρ * Mv + Mh + 1)) :=
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    have h1 := (le_div_iff₀ (by positivity : 0 < 16 * (ρ * Mv + Mh + 1))).1 hle
    nlinarith
  have hδ_q : δ * (N2 * q_max) ≤ ρ * ε / 32 := by
    have hle : δ ≤ ρ * ε / (32 * N2 * q_max + 1) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have h1 := (le_div_iff₀ (by positivity : 0 < 32 * N2 * q_max + 1)).1 hle
    nlinarith
  set Z₀ : Finset S := Finset.univ.filter (fun k : S ↦ η₀ k = 0)
  set P₀ : Finset S := Finset.univ \ Z₀
  have hP₀_ne : P₀.Nonempty := by
    by_contra hPempty
    rw [Finset.not_nonempty_iff_eq_empty] at hPempty
    have hall : ∀ k : S, η₀ k = 0 := fun k ↦ by
      by_contra hne0
      have : k ∈ P₀ := Finset.mem_sdiff.2 ⟨Finset.mem_univ k, by simp [Z₀, hne0]⟩
      simp [hPempty] at this
    have hsum := (Convex.mem_probSimplex_iff.1 hη₀).2
    simp [hall] at hsum
  obtain ⟨i₀_min, hi₀_min_P, hi₀_min_le⟩ := P₀.exists_min_image (fun k ↦ η₀ k) hP₀_ne
  set c₀_η : ℝ := η₀ i₀_min
  have hc₀_η_pos : 0 < c₀_η := by
    have hne0 : η₀ i₀_min ≠ 0 := fun h0 ↦
      (Finset.mem_sdiff.1 hi₀_min_P).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩)
    exact lt_of_le_of_ne ((Convex.mem_probSimplex_iff.1 hη₀).1 i₀_min) (Ne.symm hne0)
  obtain ⟨y₀, hy₀_int, hy₀_dist, hy₀_v⟩ :=
    hv_inward (Fintype.card S) η₀ hη₀ (Finset.card_le_univ _)
      (ε / 8) (by positivity) (δ * c₀_η / 2) (by positivity)
  have hy₀_mem := Convex.mem_probSimplexInt_iff.1 hy₀_int
  have hy₀_Δ : y₀ ∈ Convex.probSimplex S := hy₀_mem.1
  set w : EuclideanSpace ℝ S := η₀ + δ⁻¹ • (y₀ - η₀)
  have hw_pos : ∀ k : S, 0 < w k := fun k ↦ by
    simp only [w, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    by_cases hk : η₀ k = 0
    · rw [hk, zero_add, sub_zero]
      exact mul_pos (inv_pos.2 hδ_pos) (hy₀_mem.2 k)
    · have hkP : k ∈ P₀ := Finset.mem_sdiff.2 ⟨Finset.mem_univ k, by simp [Z₀, hk]⟩
      have hk_ge : c₀_η ≤ η₀ k := hi₀_min_le k hkP
      have hcoord : |y₀ k - η₀ k| ≤ ‖y₀ - η₀‖ := by
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (y₀ - η₀) k
      have hbd : -(δ * c₀_η / 2) < y₀ k - η₀ k := (abs_lt.1 (lt_of_le_of_lt hcoord hy₀_dist)).1
      have hmul : -(c₀_η / 2) < δ⁻¹ * (y₀ k - η₀ k) := by
        have := mul_lt_mul_of_pos_left hbd (inv_pos.2 hδ_pos)
        have hsimp : δ⁻¹ * -(δ * c₀_η / 2) = -(c₀_η / 2) := by field_simp [hδ_pos.ne']
        linarith
      linarith
  have hw_Δ : w ∈ Convex.probSimplex S := by
    refine Convex.mem_probSimplex_iff.2 ⟨fun k ↦ (hw_pos k).le, ?_⟩
    simp only [w, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      (Convex.mem_probSimplex_iff.1 hη₀).2, (Convex.mem_probSimplex_iff.1 hy₀_Δ).2]
    ring
  have hcontract_η₀ : (1 - δ) • η₀ + δ • w = y₀ := by
    ext k
    simp only [w, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp [hδ_pos.ne']; ring
  obtain ⟨k_w, _, hk_w_le⟩ := Finset.univ.exists_min_image (fun k : S ↦ w k) Finset.univ_nonempty
  set w_min : ℝ := w k_w
  have hw_min_pos : 0 < w_min := hw_pos k_w
  set gap_α : ℝ := min (δ * w_min / 2) (min (ρ_uc / 2) (ρ * ε / (32 * N2 * q_max + 1)))
  have hgap_α_pos : 0 < gap_α :=
    lt_min (by positivity) (lt_min (by positivity) (by positivity))
  set α : ℝ := (4 * (Mu + Mv) + 2) / gap_α ^ 2
  have hα_pos : 0 < α := by positivity
  let cMap : EuclideanSpace ℝ S → EuclideanSpace ℝ S := fun x ↦ (1 - δ) • x + δ • w
  let Φ : EuclideanSpace ℝ S × EuclideanSpace ℝ S → ℝ :=
    fun z ↦ u z.1 - θ * v z.2 - (α / 2) * ‖cMap z.1 - z.2‖ ^ 2
  have hΦ_usc : UpperSemicontinuousOn Φ (Convex.probSimplex S ×ˢ Convex.probSimplex S) := by
    have h1 : UpperSemicontinuousOn (fun z : EuclideanSpace ℝ S × EuclideanSpace ℝ S ↦ u z.1)
        (Convex.probSimplex S ×ˢ Convex.probSimplex S) :=
      hu'.2.1.comp continuous_fst.continuousOn (fun _ hz ↦ hz.1)
    have h2 : UpperSemicontinuousOn
        (fun z : EuclideanSpace ℝ S × EuclideanSpace ℝ S ↦ -(θ * v z.2))
        (Convex.probSimplex S ×ˢ Convex.probSimplex S) := by
      have hv2 : LowerSemicontinuousOn (fun z : EuclideanSpace ℝ S × EuclideanSpace ℝ S ↦ v z.2)
          (Convex.probSimplex S ×ˢ Convex.probSimplex S) :=
        hv'.2.1.comp continuous_snd.continuousOn (fun _ hz ↦ hz.2)
      have hθv : LowerSemicontinuousOn
          (fun z : EuclideanSpace ℝ S × EuclideanSpace ℝ S ↦ θ * v z.2)
          (Convex.probSimplex S ×ˢ Convex.probSimplex S) := by
        intro z hz a ha
        have hgt : a / θ < v z.2 := (div_lt_iff₀ hθ0).2 (by dsimp at ha; linarith)
        have h' := hv2 z hz (a / θ) hgt
        filter_upwards [h'] with w' hw'
        have := mul_lt_mul_of_pos_left hw' hθ0
        rw [mul_div_cancel₀ _ hθ0.ne'] at this
        exact this
      exact hθv.neg
    have h3 : UpperSemicontinuousOn
        (fun z : EuclideanSpace ℝ S × EuclideanSpace ℝ S ↦ -((α / 2) * ‖cMap z.1 - z.2‖ ^ 2))
        (Convex.probSimplex S ×ˢ Convex.probSimplex S) := by
      have hc : Continuous (fun z : EuclideanSpace ℝ S × EuclideanSpace ℝ S ↦
          -((α / 2) * ‖cMap z.1 - z.2‖ ^ 2)) := by
        dsimp only [cMap]; fun_prop
      exact hc.continuousOn.upperSemicontinuousOn
    have hadd := (h1.add h2).add h3
    have hΦeq : Φ = fun z ↦ (u z.1 + -(θ * v z.2)) + -((α / 2) * ‖cMap z.1 - z.2‖ ^ 2) := by
      ext z; simp only [Φ]; ring
    rw [hΦeq]
    exact hadd
  obtain ⟨⟨x, y⟩, ⟨hxΔ, hyΔ⟩, hmaxΦ⟩ := hΦ_usc.exists_isMaxOn hne2 hcomp2
  have hΦ_ge : u η₀ - θ * v y₀ ≤ u x - θ * v y - (α / 2) * ‖cMap x - y‖ ^ 2 := by
    have h0 := hmaxΦ (⟨hη₀, hy₀_Δ⟩ : (η₀, y₀) ∈ Convex.probSimplex S ×ˢ Convex.probSimplex S)
    simpa [Φ, cMap, hcontract_η₀] using h0
  have hpen_nn : 0 ≤ (α / 2) * ‖cMap x - y‖ ^ 2 := by positivity
  have hu_sub_v_ge : u η₀ - θ * v y₀ ≤ u x - θ * v y := by linarith only [hΦ_ge, hpen_nn]
  have hcxy_lt : ‖cMap x - y‖ < gap_α := by
    have hsq : ‖cMap x - y‖ ^ 2 < gap_α ^ 2 := by
      have hdiff : u x - θ * v y - (u η₀ - θ * v y₀) ≤ 2 * (Mu + Mv) := by
        have hx1 := (abs_le.1 (hMu x hxΔ)).2
        have hx2 := (abs_le.1 (hMu η₀ hη₀)).1
        have hy1 := (abs_le.1 (hMv y hyΔ)).1
        have hy2 := (abs_le.1 (hMv y₀ hy₀_Δ)).2
        have hθv1 : -(θ * Mv) ≤ θ * v y := by
          have := mul_le_mul_of_nonneg_left hy1 hθ0.le; linarith
        have hθv2 : θ * v y₀ ≤ θ * Mv := mul_le_mul_of_nonneg_left hy2 hθ0.le
        have hθMv : θ * Mv ≤ Mv := mul_le_of_le_one_left hMv_nn hθ1.le
        linarith only [hx1, hx2, hθv1, hθv2, hθMv]
      have hpen_le : (α / 2) * ‖cMap x - y‖ ^ 2 ≤ 2 * (Mu + Mv) := by linarith only [hΦ_ge, hdiff]
      have hα_half : (2 * (Mu + Mv) + 1) / gap_α ^ 2 = α / 2 := by simp only [α]; ring
      rw [← hα_half] at hpen_le
      have hmul := mul_le_mul_of_nonneg_left hpen_le (sq_nonneg gap_α)
      have hcancel : gap_α ^ 2 * ((2 * (Mu + Mv) + 1) / gap_α ^ 2 * ‖cMap x - y‖ ^ 2) =
          (2 * (Mu + Mv) + 1) * ‖cMap x - y‖ ^ 2 := by field_simp [hgap_α_pos.ne']
      rw [hcancel] at hmul
      have hgap_sq_pos : 0 < gap_α ^ 2 := sq_pos_of_pos hgap_α_pos
      have hcoeff : 1 ≤ 2 * (Mu + Mv) + 1 := by linarith [hMu_nn, hMv_nn]
      nlinarith only [hmul, hgap_sq_pos, hcoeff, sq_nonneg ‖cMap x - y‖]
    nlinarith only [hsq, norm_nonneg (cMap x - y), hgap_α_pos]
  have hnorm_le_one : ∀ z ∈ Convex.probSimplex S, ‖z‖ ≤ 1 := fun z hz ↦ by
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ i : S, ‖z i‖ ^ 2 ≤ 1 := by
      calc ∑ i : S, ‖z i‖ ^ 2 = ∑ i : S, (z i) ^ 2 := by simp [Real.norm_eq_abs]
        _ ≤ ∑ i : S, z i := Finset.sum_le_sum fun i _ ↦ by
            have h0 := (Convex.mem_probSimplex_iff.1 hz).1 i
            have h1 := Convex.coord_le_one_of_mem_probSimplex hz i
            nlinarith
        _ = 1 := (Convex.mem_probSimplex_iff.1 hz).2
    calc Real.sqrt (∑ i : S, ‖z i‖ ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsq
      _ = 1 := Real.sqrt_one
  have hxy_norm : ‖x - y‖ ≤ 2 * δ + gap_α := by
    have hxc : ‖x - cMap x‖ ≤ 2 * δ := by
      have heq : x - cMap x = δ • (x - w) := by
        ext k; simp only [cMap, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [heq, norm_smul, Real.norm_of_nonneg hδ_pos.le]
      have hxw : ‖x - w‖ ≤ 2 :=
        (norm_sub_le x w).trans (by linarith [hnorm_le_one x hxΔ, hnorm_le_one w hw_Δ])
      nlinarith
    calc ‖x - y‖ = ‖(x - cMap x) + (cMap x - y)‖ := by abel_nf
      _ ≤ ‖x - cMap x‖ + ‖cMap x - y‖ := norm_add_le _ _
      _ ≤ 2 * δ + gap_α := by linarith only [hxc, hcxy_lt]
  have hxy_uc : dist x y < ρ_uc := by
    rw [dist_eq_norm]
    have h1 : gap_α ≤ ρ_uc / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith only [hxy_norm, hδ_uc, h1, hρ_uc_pos]
  set p : EuclideanSpace ℝ S := α • (cMap x - y)
  let φ_x : EuclideanSpace ℝ S → ℝ := fun z ↦ (α / 2) * ‖cMap z - y‖ ^ 2
  have hφ_x_tf : IsSimplexTestFun φ_x := by
    have haff : (fun z : EuclideanSpace ℝ S ↦ cMap z - y) =
        fun z ↦ ((1 - δ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S)) z + (δ • w - y) := by
      ext z k
      simp only [cMap, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
    have hc : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ S ↦ cMap z - y) := by
      rw [haff]
      exact (((1 - δ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S)).contDiff).add contDiff_const
    exact isSimplexTestFun_of_contDiff (contDiff_const.mul (hc.norm_sq ℝ))
  have hφ_x_grad : ambientGrad φ_x x = (1 - δ) • p := by
    apply ambientGrad_eq_of_hasFDerivAt
    have hc : HasFDerivAt (fun z : EuclideanSpace ℝ S ↦ cMap z - y)
        ((1 - δ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S)) x := by
      have haff : (fun z : EuclideanSpace ℝ S ↦ cMap z - y) =
          fun z ↦ ((1 - δ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S)) z + (δ • w - y) := by
        ext z k
        simp only [cMap, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul]
        ring
      rw [haff]
      exact (((1 - δ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S)).hasFDerivAt).add_const _
    have hsq := hc.norm_sq.const_mul (α / 2)
    convert hsq using 1
    ext v
    simp only [p, innerSL_apply_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, smul_eq_mul, real_inner_comm]
    ring
  have hmax_x : IsLocalMaxOn (fun z ↦ u z - φ_x z) (Convex.probSimplex S) x :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun z hz ↦ by
      have h1 := hmaxΦ (⟨hz, hyΔ⟩ : (z, y) ∈ Convex.probSimplex S ×ˢ Convex.probSimplex S)
      change u z - θ * v y - (α / 2) * ‖cMap z - y‖ ^ 2 ≤
          u x - θ * v y - (α / 2) * ‖cMap x - y‖ ^ 2 at h1
      change u z - (α / 2) * ‖cMap z - y‖ ^ 2 ≤ u x - (α / 2) * ‖cMap x - y‖ ^ 2
      linarith only [h1]
  have hsub_x : ρ * u x - (kraaijHamiltonian q x ((1 - δ) • p) + h x) ≤ 0 := by
    have := hu'.2.2 hφ_x_tf hxΔ hmax_x; rwa [hφ_x_grad] at this
  let φ_y : EuclideanSpace ℝ S → ℝ := fun z ↦ (α / θ) * -((2 : ℝ)⁻¹ * ‖cMap x - z‖ ^ 2)
  have hφ_y_tf : IsSimplexTestFun φ_y :=
    (isSimplexTestFun_neg_half_norm_sq_sub_left (cMap x)).const_mul (α / θ)
  have hφ_y_grad : ambientGrad φ_y y = θ⁻¹ • p := by
    rw [ambientGrad_const_mul (isSimplexTestFun_neg_half_norm_sq_sub_left (cMap x)) (α / θ) hyΔ,
      ambientGrad_neg_half_norm_sq_sub_left]
    simp only [p, smul_smul, div_eq_inv_mul]
  have hmin_y : IsLocalMinOn (fun z ↦ v z - φ_y z) (Convex.probSimplex S) y := by
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun z hz ↦ ?_
    have h1 := hmaxΦ (⟨hxΔ, hz⟩ : (x, z) ∈ Convex.probSimplex S ×ˢ Convex.probSimplex S)
    change u x - θ * v z - (α / 2) * ‖cMap x - z‖ ^ 2 ≤
        u x - θ * v y - (α / 2) * ‖cMap x - y‖ ^ 2 at h1
    have hφy : θ * φ_y y = -((α / 2) * ‖cMap x - y‖ ^ 2) := by
      simp only [φ_y]; field_simp [hθ0.ne']
    have hφz : θ * φ_y z = -((α / 2) * ‖cMap x - z‖ ^ 2) := by
      simp only [φ_y]; field_simp [hθ0.ne']
    have h2 : θ * (v y - φ_y y) ≤ θ * (v z - φ_y z) := by
      rw [mul_sub, mul_sub, hφy, hφz]
      linarith only [h1]
    exact le_of_mul_le_mul_left h2 hθ0
  have hsup_y : 0 ≤ ρ * v y - (kraaijHamiltonian q y (θ⁻¹ • p) + h y) := by
    have := hv'.2.2 hφ_y_tf hyΔ hmin_y; rwa [hφ_y_grad] at this
  set lam : ℝ := (1 - δ) * θ
  have hlam0 : 0 < lam := mul_pos (by linarith) hθ0
  have hlam1 : lam < 1 := by
    have h1 : (1 - δ) * θ ≤ 1 * θ := mul_le_mul_of_nonneg_right (by linarith) hθ0.le
    linarith only [h1, hθ1]
  have hy_ge_x : ∀ i : S, (1 - δ) * x i ≤ y i := fun i ↦ by
    have hcoord : |cMap x i - y i| ≤ ‖cMap x - y‖ := by
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le (cMap x - y) i
    have hlt : |cMap x i - y i| < δ * w_min / 2 :=
      lt_of_le_of_lt hcoord (lt_of_lt_of_le hcxy_lt (min_le_left _ _))
    have hwi : w_min ≤ w i := hk_w_le i (Finset.mem_univ i)
    simp only [cMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hlt
    have hδw : δ * w_min ≤ δ * w i := mul_le_mul_of_nonneg_left hwi hδ_pos.le
    have hδw_pos : 0 < δ * w_min := mul_pos hδ_pos hw_min_pos
    linarith only [(abs_lt.1 hlt).2, hδw, hδw_pos]
  have hq_dist' : ∀ i j, i ≠ j → |q i j x - q i j y| ≤ tol_q := fun i j hij ↦ by
    have hlt_p : dist x y < ρ_q (i, j) :=
      lt_of_lt_of_le hxy_uc ((min_le_right _ _).trans (hp_min_le (i, j) (Finset.mem_univ _)))
    simpa [Real.dist_eq] using (hρ_q_bd (i, j) hij x hxΔ y hyΔ hlt_p).le
  have hrpow_bd' : (1 + r_lim / 2) ^ (1 / (1 - θ)) - 1 ≤ tol_r := by
    have h := hr_lim_bd (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < r_lim / 2)]; linarith)
    simp only [add_zero, Real.one_rpow, Real.dist_eq] at h
    exact (abs_lt.1 h).2.le
  have hedge := kraaij_doubling_hedge hδ_pos.le hδ_half hθ0 hθ1 hlam0 hlam1 rfl hq_min
    htol_r_pos.le htol_q_pos.le hr_lim_pos hxΔ hyΔ hgap_α_pos.le hxy_norm hy_ge_x hq_lo hq_hi
    hq_dist' (min_le_right _ _) hrpow_bd' hδ_rlim (p := p)
  have hK_diff : kraaijHamiltonian q x ((1 - δ) • p) - lam * kraaijHamiltonian q y (θ⁻¹ • p) ≤
      ρ * ε / 4 := by
    have hp1 : N2 * q_max * tol_r ≤ ρ * ε / 16 := by
      have h1 : tol_r * (16 * N2 * q_max + 1) = ρ * ε :=
        div_mul_cancel₀ _ (by positivity : (16 * N2 * q_max + 1) ≠ 0)
      nlinarith only [h1, htol_r_pos]
    have hp2 : N2 * (2 * δ * q_max) ≤ ρ * ε / 16 := by linarith only [hδ_q]
    have hp3 : N2 * (gap_α * q_max) ≤ ρ * ε / 32 := by
      have hle : gap_α ≤ ρ * ε / (32 * N2 * q_max + 1) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have h1 := (le_div_iff₀ (by positivity : 0 < 32 * N2 * q_max + 1)).1 hle
      nlinarith only [h1, hgap_α_pos]
    have hp4 : N2 * tol_q ≤ ρ * ε / 32 := by
      have h1 := (le_div_iff₀ (by positivity : 0 < 32 * N2)).1 (min_le_left _ _ : tol_q ≤ _)
      linarith only [h1]
    exact kraaij_doubling_ham_diff hρ hε hδ_pos.le hq_max_pos.le htol_r_pos.le htol_q_pos.le
      hgap_α_pos.le hp1 hp2 hp3 hp4 hedge
  have hh_diff : h x - h y ≤ ρ * ε / 8 := by
    have hlt := hρ_h x hxΔ y hyΔ (lt_of_lt_of_le hxy_uc (min_le_left _ _))
    rw [Real.dist_eq] at hlt
    exact (abs_lt.1 hlt).2.le
  have hcomb : ρ * (u x - lam * v y) ≤ (h x - lam * h y) + ρ * ε / 4 := by
    have hsup_mul : 0 ≤ lam * (ρ * v y - (kraaijHamiltonian q y (θ⁻¹ • p) + h y)) :=
      mul_nonneg hlam0.le hsup_y
    linarith only [hsub_x, hsup_mul, hK_diff]
  exact kraaij_doubling_finish hρ hδ_pos hθ0 hθ1 hlam1 rfl hMv_nn hMh_nn hε
    (hMv y hyΔ) (hMv η₀ hη₀) (hMh y hyΔ) hθ_err hδ_Mh hu_sub_v_ge hy₀_v hh_diff hcomb

/-- **Kraaij's comparison principle (Kraaij 2016, Theorem 4)** for stationary mean-field jump
Hamilton–Jacobi equations `ρ u - K(η, Du) - h(η) = 0` on the closed probability simplex
`Convex.probSimplex S`.

If `q i j` is continuous and uniformly bounded below and above by positive constants `q_min ≤ q_max`
on `Convex.probSimplex S`, `h` is continuous on `Convex.probSimplex S`, `ρ > 0`, `u` is a
closed-simplex viscosity subsolution, and `v` is a closed-simplex viscosity supersolution, then
`u η ≤ v η` for all `η ∈ Convex.probSimplex S`. -/
theorem kraaij_comparison [DecidableEq S] [Nonempty S] {ρ q_min q_max : ℝ} (hρ : 0 < ρ)
    (hq_min : 0 < q_min)
    {q : S → S → EuclideanSpace ℝ S → ℝ} {h : EuclideanSpace ℝ S → ℝ}
    (hq_cont : ∀ i j, i ≠ j → ContinuousOn (q i j) (Convex.probSimplex S))
    (hq_lo : ∀ i j, i ≠ j → ∀ η ∈ Convex.probSimplex S, q_min ≤ q i j η)
    (hq_hi : ∀ i j, i ≠ j → ∀ η ∈ Convex.probSimplex S, q i j η ≤ q_max)
    (hh_cont : ContinuousOn h (Convex.probSimplex S))
    {u v : EuclideanSpace ℝ S → ℝ}
    (hu : IsSimplexViscositySubsol ρ (fun η p ↦ kraaijHamiltonian q η p + h η) u)
    (hv : IsSimplexViscositySupersol ρ (fun η p ↦ kraaijHamiltonian q η p + h η) v) :
    ∀ η ∈ Convex.probSimplex S, u η ≤ v η := by
  have hu' := isSimplexViscositySubsol_iff.1 hu
  have hv' := isSimplexViscositySupersol_iff.1 hv
  have hcomp : IsCompact (Convex.probSimplex S) := Convex.isCompact_probSimplex S
  have hne : (Convex.probSimplex S).Nonempty :=
    ⟨Convex.simplexBarycenter S, Convex.simplexBarycenter_mem_probSimplex⟩
  obtain ⟨Mu, hMu⟩ := hu'.1
  obtain ⟨Mv, hMv⟩ := hv'.1
  have hMu_nn : 0 ≤ Mu := le_trans (abs_nonneg _) (hMu _ hne.some_mem)
  have hMv_nn : 0 ≤ Mv := le_trans (abs_nonneg _) (hMv _ hne.some_mem)
  by_cases hsub : Subsingleton S
  · intro η hη
    have hK0 : ∀ x p, kraaijHamiltonian q x p = 0 := fun x p ↦ by
      rw [kraaijHamiltonian_def]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      exact absurd (Subsingleton.elim j i) (Finset.ne_of_mem_erase hj)
    have huniq : ∀ x ∈ Convex.probSimplex S, x = η := fun x hx ↦ by
      ext i
      have : Unique S := uniqueOfSubsingleton i
      have h1 : x default = 1 := by
        simpa [Fintype.sum_unique] using (Convex.mem_probSimplex_iff.1 hx).2
      have h2 : η default = 1 := by
        simpa [Fintype.sum_unique] using (Convex.mem_probSimplex_iff.1 hη).2
      rw [Subsingleton.elim i default, h1, h2]
    have hsub_u : ρ * u η - h η ≤ 0 := by
      have hmax : IsLocalMaxOn (fun x ↦ u x - (0 : ℝ)) (Convex.probSimplex S) η :=
        Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ by rw [huniq x hx]
      simpa [hK0] using hu'.2.2 (isSimplexTestFun_of_contDiff contDiff_const) hη hmax
    have hsup_v : 0 ≤ ρ * v η - h η := by
      have hmin : IsLocalMinOn (fun x ↦ v x - (0 : ℝ)) (Convex.probSimplex S) η :=
        Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ by rw [huniq x hx]
      simpa [hK0] using hv'.2.2 (isSimplexTestFun_of_contDiff contDiff_const) hη hmin
    exact (mul_le_mul_iff_right₀ hρ).1 (by linarith only [hsub_u, hsup_v])
  have hq_max_pos : 0 < q_max := by
    rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨i, j, hij⟩ := exists_pair_ne S
    exact hq_min.trans_le ((hq_lo i j hij _ hne.some_mem).trans (hq_hi i j hij _ hne.some_mem))
  obtain ⟨Mh, hMh_nn, hMh⟩ : ∃ Mh : ℝ, 0 ≤ Mh ∧ ∀ η ∈ Convex.probSimplex S, |h η| ≤ Mh := by
    obtain ⟨M, hM⟩ := (hcomp.image_of_continuousOn hh_cont).isBounded.subset_closedBall 0
    refine ⟨max M 0, le_max_right _ _, fun η hη ↦ ?_⟩
    have := hM ⟨η, hη, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    exact this.trans (le_max_left _ _)
  have hv_inward := kraaij_supersol_inward_approx hρ hq_min hq_max_pos hMv_nn hMh_nn
    hq_lo hq_hi hMh hMv hv
  have hh_uc : UniformContinuousOn h (Convex.probSimplex S) :=
    hcomp.uniformContinuousOn_of_continuous hh_cont
  have hq_uc : ∀ i j, i ≠ j → UniformContinuousOn (q i j) (Convex.probSimplex S) :=
    fun i j hij ↦ hcomp.uniformContinuousOn_of_continuous (hq_cont i j hij)
  intro η₀ hη₀
  apply le_of_forall_pos_le_add
  intro ε hε
  exact kraaij_doubling_step_eps hρ hq_min hq_max_pos hMu_nn hMv_nn hMh_nn
    hq_lo hq_hi hMu hMv hMh hh_uc hq_uc hu hv hv_inward hη₀ hε

/-- Uniqueness of closed-simplex viscosity solutions to Kraaij's stationary mean-field jump
Hamilton–Jacobi equation on `Convex.probSimplex S`. -/
theorem kraaij_unique [DecidableEq S] [Nonempty S] {ρ q_min q_max : ℝ} (hρ : 0 < ρ)
    (hq_min : 0 < q_min)
    {q : S → S → EuclideanSpace ℝ S → ℝ} {h : EuclideanSpace ℝ S → ℝ}
    (hq_cont : ∀ i j, i ≠ j → ContinuousOn (q i j) (Convex.probSimplex S))
    (hq_lo : ∀ i j, i ≠ j → ∀ η ∈ Convex.probSimplex S, q_min ≤ q i j η)
    (hq_hi : ∀ i j, i ≠ j → ∀ η ∈ Convex.probSimplex S, q i j η ≤ q_max)
    (hh_cont : ContinuousOn h (Convex.probSimplex S))
    {u v : EuclideanSpace ℝ S → ℝ}
    (hu : IsSimplexViscositySol ρ (fun η p ↦ kraaijHamiltonian q η p + h η) u)
    (hv : IsSimplexViscositySol ρ (fun η p ↦ kraaijHamiltonian q η p + h η) v) :
    ∀ η ∈ Convex.probSimplex S, u η = v η := by
  have hu' := isSimplexViscositySol_iff.1 hu
  have hv' := isSimplexViscositySol_iff.1 hv
  exact fun η hη ↦ le_antisymm
    (kraaij_comparison hρ hq_min hq_cont hq_lo hq_hi hh_cont hu'.1 hv'.2 η hη)
    (kraaij_comparison hρ hq_min hq_cont hq_lo hq_hi hh_cont hv'.1 hu'.2 η hη)

end KraaijComparison

/-! ### 2. Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

private lemma inner_simplex_edge_dir (p : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    ⟪p, WithLp.toLp 2 (fun k : Fin 2 ↦ (if k = j then (1 : ℝ) else 0) - if k = i then 1 else 0)⟫_ℝ =
      p j - p i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma simplex_edge_step_mem {η₀ : EuclideanSpace ℝ (Fin 2)}
    (hη₀ : η₀ ∈ Convex.probSimplex (Fin 2)) {i j : Fin 2} (hij : j ≠ i) {t : ℝ}
    (ht0 : 0 < t) (hti : t < η₀ i) :
    η₀ + t • WithLp.toLp 2
      (fun k : Fin 2 ↦ (if k = j then (1 : ℝ) else 0) - if k = i then 1 else 0) ∈
      Convex.probSimplex (Fin 2) := by
  rw [Convex.mem_probSimplex_iff]
  refine ⟨fun k ↦ ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hkj : k = j
    · subst hkj
      simp only [hij, ↓reduceIte, sub_zero, mul_one]
      linarith [(Convex.mem_probSimplex_iff.1 hη₀).1 k]
    · by_cases hki : k = i
      · subst hki
        have hne : k ≠ j := fun h ↦ hij h.symm
        simp only [hne, ↓reduceIte, zero_sub, mul_neg, mul_one]
        linarith
      · simp [hkj, hki, (Convex.mem_probSimplex_iff.1 hη₀).1 k]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self, mul_zero, add_zero,
      (Convex.mem_probSimplex_iff.1 hη₀).2]

/-- Positive witness on `Fin 2`: for constant unit rates `q ≡ 1`, `ρ = 1`, and constant source
`h ≡ c`, the constant function `u ≡ c` is a closed-simplex viscosity solution of
`u - K(η, Du) - c = 0`. -/
theorem isSimplexViscositySol_const_kraaij_fin_two (c : ℝ) :
    IsSimplexViscositySol 1
      (fun η p ↦ kraaijHamiltonian (S := Fin 2) (fun _ _ _ ↦ 1) η p + c) (fun _ ↦ c) := by
  rw [isSimplexViscositySol_iff, isSimplexViscositySubsol_iff, isSimplexViscositySupersol_iff]
  constructor
  · refine ⟨⟨|c|, fun _ _ ↦ le_rfl⟩, continuousOn_const.upperSemicontinuousOn, ?_⟩
    intro φ η₀ hφ hη₀ hmax
    have hK_nn : 0 ≤ kraaijHamiltonian (S := Fin 2) (fun _ _ _ ↦ 1) η₀ (ambientGrad φ η₀) := by
      rw [kraaijHamiltonian_def]
      refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ ?_
      have hij : j ≠ i := Finset.ne_of_mem_erase hj
      have hηi : 0 ≤ η₀ i := (Convex.mem_probSimplex_iff.1 hη₀).1 i
      by_cases hpos : η₀ i = 0
      · simp [hpos]
      · have hηi_pos : 0 < η₀ i := lt_of_le_of_ne hηi (Ne.symm hpos)
        let v : EuclideanSpace ℝ (Fin 2) :=
          WithLp.toLp 2 (fun k : Fin 2 ↦ (if k = j then (1 : ℝ) else 0) - if k = i then 1 else 0)
        have hdir : 0 ≤ ⟪ambientGrad φ η₀, v⟫_ℝ := by
          rw [inner_ambientGrad]
          have hd : HasDerivAt (fun t : ℝ ↦ φ (η₀ + t • v)) (fderiv ℝ φ η₀ v) 0 := by
            have h1 : HasDerivAt (fun t : ℝ ↦ η₀ + t • v) v 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add η₀
            have hφ0 : HasFDerivAt φ (fderiv ℝ φ η₀) (η₀ + (0 : ℝ) • v) := by
              simpa [zero_smul, add_zero] using hφ.hasFDerivAt hη₀
            exact hφ0.comp_hasDerivAt 0 h1
          have hge : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ η₀ ≤ φ (η₀ + t • v) := by
            obtain ⟨r, hr, hmax_r⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.1 hmax
            have hr' : 0 < min (η₀ i) (r / (‖v‖ + 1)) := lt_min hηi_pos (by positivity)
            refine Filter.mem_of_superset (Ioo_mem_nhdsGT hr') fun t ht ↦ ?_
            have hmem := simplex_edge_step_mem hη₀ hij ht.1 (lt_of_lt_of_le ht.2 (min_le_left _ _))
            have hdist : dist (η₀ + t • v) η₀ < r := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
              have h1 := (lt_div_iff₀ (by positivity : 0 < ‖v‖ + 1)).1
                (lt_of_lt_of_le ht.2 (min_le_right _ _))
              nlinarith [norm_nonneg v]
            have hle : c - φ (η₀ + t • v) ≤ c - φ η₀ := hmax_r ⟨hdist, hmem⟩
            exact (sub_le_sub_iff_left c).1 hle
          have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (η₀ + t • v) - φ η₀)) (𝓝[>] 0)
              (𝓝 (fderiv ℝ φ η₀ v)) := by
            have h := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi 0)
              (by simp : (0 : ℝ) ∉ Set.Ioi 0)).1 hd.hasDerivWithinAt
            have heq : slope (fun t : ℝ ↦ φ (η₀ + t • v)) 0 =
                fun t : ℝ ↦ t⁻¹ * (φ (η₀ + t • v) - φ η₀) := by
              ext t; simp [slope_def_field, div_eq_inv_mul]
            rwa [heq] at h
          exact ge_of_tendsto hslope ((hge.and self_mem_nhdsWithin).mono fun t ⟨ht1, ht2⟩ ↦
            mul_nonneg (inv_pos.2 ht2).le (sub_nonneg.2 ht1))
        rw [inner_simplex_edge_dir] at hdir
        have hexp : 0 ≤ Real.exp (ambientGrad φ η₀ j - ambientGrad φ η₀ i) - 1 := by
          linarith [Real.one_le_exp hdir]
        nlinarith
    linarith
  · refine ⟨⟨|c|, fun _ _ ↦ le_rfl⟩, continuousOn_const.lowerSemicontinuousOn, ?_⟩
    intro φ η₀ hφ hη₀ hmin
    have hK_np : kraaijHamiltonian (S := Fin 2) (fun _ _ _ ↦ 1) η₀ (ambientGrad φ η₀) ≤ 0 := by
      rw [kraaijHamiltonian_def]
      refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j hj ↦ ?_
      have hij : j ≠ i := Finset.ne_of_mem_erase hj
      have hηi : 0 ≤ η₀ i := (Convex.mem_probSimplex_iff.1 hη₀).1 i
      by_cases hpos : η₀ i = 0
      · simp [hpos]
      · have hηi_pos : 0 < η₀ i := lt_of_le_of_ne hηi (Ne.symm hpos)
        let v : EuclideanSpace ℝ (Fin 2) :=
          WithLp.toLp 2 (fun k : Fin 2 ↦ (if k = j then (1 : ℝ) else 0) - if k = i then 1 else 0)
        have hdir : ⟪ambientGrad φ η₀, v⟫_ℝ ≤ 0 := by
          rw [inner_ambientGrad]
          have hd : HasDerivAt (fun t : ℝ ↦ φ (η₀ + t • v)) (fderiv ℝ φ η₀ v) 0 := by
            have h1 : HasDerivAt (fun t : ℝ ↦ η₀ + t • v) v 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add η₀
            have hφ0 : HasFDerivAt φ (fderiv ℝ φ η₀) (η₀ + (0 : ℝ) • v) := by
              simpa [zero_smul, add_zero] using hφ.hasFDerivAt hη₀
            exact hφ0.comp_hasDerivAt 0 h1
          have hle_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ (η₀ + t • v) ≤ φ η₀ := by
            obtain ⟨r, hr, hmin_r⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.1 hmin
            have hr' : 0 < min (η₀ i) (r / (‖v‖ + 1)) := lt_min hηi_pos (by positivity)
            refine Filter.mem_of_superset (Ioo_mem_nhdsGT hr') fun t ht ↦ ?_
            have hmem := simplex_edge_step_mem hη₀ hij ht.1 (lt_of_lt_of_le ht.2 (min_le_left _ _))
            have hdist : dist (η₀ + t • v) η₀ < r := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
              have h1 := (lt_div_iff₀ (by positivity : 0 < ‖v‖ + 1)).1
                (lt_of_lt_of_le ht.2 (min_le_right _ _))
              nlinarith [norm_nonneg v]
            have hge : c - φ η₀ ≤ c - φ (η₀ + t • v) := hmin_r ⟨hdist, hmem⟩
            exact (sub_le_sub_iff_left c).1 hge
          have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (η₀ + t • v) - φ η₀)) (𝓝[>] 0)
              (𝓝 (fderiv ℝ φ η₀ v)) := by
            have h := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi 0)
              (by simp : (0 : ℝ) ∉ Set.Ioi 0)).1 hd.hasDerivWithinAt
            have heq : slope (fun t : ℝ ↦ φ (η₀ + t • v)) 0 =
                fun t : ℝ ↦ t⁻¹ * (φ (η₀ + t • v) - φ η₀) := by
              ext t; simp [slope_def_field, div_eq_inv_mul]
            rwa [heq] at h
          exact le_of_tendsto hslope ((hle_ev.and self_mem_nhdsWithin).mono fun t ⟨ht1, ht2⟩ ↦
            mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 ht2).le (sub_nonpos.2 ht1))
        rw [inner_simplex_edge_dir] at hdir
        have hexp : Real.exp (ambientGrad φ η₀ j - ambientGrad φ η₀ i) - 1 ≤ 0 := by
          linarith [Real.exp_le_one_iff.2 hdir]
        nlinarith
    linarith

/-- Negative subsolution witness on `Fin 2`: a strictly larger constant `c + 1` is not a
closed-simplex viscosity subsolution of `u - K(η, Du) - c = 0`. -/
theorem not_isSimplexViscositySubsol_const_kraaij_fin_two (c : ℝ) :
    ¬ IsSimplexViscositySubsol 1
      (fun η p ↦ kraaijHamiltonian (S := Fin 2) (fun _ _ _ ↦ 1) η p + c) (fun _ ↦ c + 1) := by
  intro hsub
  have hsol := isSimplexViscositySol_iff.1 (isSimplexViscositySol_const_kraaij_fin_two c)
  have hle := kraaij_comparison (S := Fin 2) one_pos one_pos
    (fun _ _ _ ↦ continuousOn_const) (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ _ _ _ ↦ le_rfl)
    continuousOn_const hsub hsol.2
    (Convex.simplexBarycenter (Fin 2)) Convex.simplexBarycenter_mem_probSimplex
  linarith

/-- Negative supersolution witness on `Fin 2`: a strictly smaller constant `c - 1` is not a
closed-simplex viscosity supersolution of `u - K(η, Du) - c = 0`. -/
theorem not_isSimplexViscositySupersol_const_kraaij_fin_two (c : ℝ) :
    ¬ IsSimplexViscositySupersol 1
      (fun η p ↦ kraaijHamiltonian (S := Fin 2) (fun _ _ _ ↦ 1) η p + c) (fun _ ↦ c - 1) := by
  intro hsup
  have hsol := isSimplexViscositySol_iff.1 (isSimplexViscositySol_const_kraaij_fin_two c)
  have hle := kraaij_comparison (S := Fin 2) one_pos one_pos
    (fun _ _ _ ↦ continuousOn_const) (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ _ _ _ ↦ le_rfl)
    continuousOn_const hsol.1 hsup
    (Convex.simplexBarycenter (Fin 2)) Convex.simplexBarycenter_mem_probSimplex
  linarith

end Witnesses

end PDE
