/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.PDE.Caccioppoli.Basic
public import TauCeti.Analysis.PDE.Caccioppoli.Divergence
public import TauCeti.Analysis.PDE.Caccioppoli.Logarithmic
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Caccioppoli Hole-Filling, Morrey Decay, Logarithmic BMO, and Liouville Theorems

This module bridges the divergence-form and logarithmic Caccioppoli estimates of
`TauCeti.Analysis.PDE.Caccioppoli.{Basic,Divergence,Logarithmic}` with quantitative Morrey
energy decay, bounded mean oscillation (BMO), and Liouville rigidity under standard Lean axioms.

## Main Definitions

* `Analysis.EllipticGreenInterop.holeFillingFactor`: the Widman contraction ratio
  `K / (K + 1) ∈ (0, 1)` arising from adding `K` times the inner energy to both sides of an
  annular Caccioppoli inequality.
* `Analysis.EllipticGreenInterop.holeFillingExponent`: the associated Morrey/Hölder decay
  exponent `α(K) = log((K + 1) / K) / (2 log 2) > 0` satisfying `K / (K + 1) = 2 ^ (-2 α(K))`.

## Main Theorems

* `Analysis.EllipticGreenInterop.holeFilling_powerDecay_le`: abstract continuous-radius
  power-law decay from Widman's dyadic hole-filling recurrence.
* `Analysis.EllipticGreenInterop.caccioppoli_annular_widmanHoleFilling`: annular Poincaré and
  Caccioppoli hole-filling inequality for uniformly elliptic divergence-form weak solutions in
  every dimension `n ≥ 2`.
* `Analysis.EllipticGreenInterop.caccioppoli_interior_widmanPowerDecay` and
  `Analysis.EllipticGreenInterop.caccioppoli_interior_morreyDecay_2d`: quantitative interior
  power-law Dirichlet-energy decay (Morrey decay in dimension `2`) for homogeneous weak solutions.
* `Analysis.EllipticGreenInterop.logarithmicCaccioppoli_bmo_oscillation_le` and
  `Analysis.EllipticGreenInterop.logarithmicCaccioppoli_memBMO_entire`: Moser's `L¹`-BMO
  oscillation bound and global `MemBMO` membership for `log u` of positive supersolutions.
* `Analysis.EllipticGreenInterop.caccioppoli_liouville_bounded_entire` and
  `Analysis.EllipticGreenInterop.caccioppoli_liouville_global_w1p`: Liouville constancy theorems
  for bounded entire local `H¹` solutions in `ℝ²` and finite-energy `H¹(ℝⁿ)` solutions.
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter Metric Module TopologicalSpace
open scoped Topology ENNReal InnerProductSpace

namespace Analysis.EllipticGreenInterop

/-! ### 1. Widman hole-filling algebra and geometric iteration -/

section WidmanAlgebra

/-- The Widman hole-filling contraction ratio `K / (K + 1)` associated with a nonnegative
annular Caccioppoli constant `K`. -/
def holeFillingFactor (K : ℝ) : ℝ := K / (K + 1)

lemma holeFillingFactor_def (K : ℝ) : holeFillingFactor K = K / (K + 1) := by rw [holeFillingFactor]

@[simp, grind =]
lemma holeFillingFactor_zero : holeFillingFactor 0 = 0 := by simp [holeFillingFactor_def]

lemma holeFillingFactor_nonneg {K : ℝ} (hK : 0 ≤ K) : 0 ≤ holeFillingFactor K := by
  rw [holeFillingFactor_def]; positivity

lemma holeFillingFactor_pos {K : ℝ} (hK : 0 < K) : 0 < holeFillingFactor K := by
  rw [holeFillingFactor_def]; positivity

lemma holeFillingFactor_lt_one {K : ℝ} (hK : 0 ≤ K) : holeFillingFactor K < 1 := by
  rw [holeFillingFactor_def, div_lt_one (by linarith)]; linarith

lemma holeFillingFactor_strictMonoOn : StrictMonoOn holeFillingFactor (Ici (0 : ℝ)) := by
  intro a ha b hb hab
  rw [mem_Ici] at ha hb
  rw [holeFillingFactor_def, holeFillingFactor_def,
    div_lt_div_iff₀ (by linarith : 0 < a + 1) (by linarith : 0 < b + 1)]
  nlinarith

lemma holeFillingFactor_le_iff {K θ : ℝ} (hK : 0 ≤ K) :
    holeFillingFactor K ≤ θ ↔ K ≤ θ * (K + 1) := by
  rw [holeFillingFactor_def, div_le_iff₀ (by linarith : 0 < K + 1)]

/-- The Widman Morrey decay exponent `α(K) = log((K + 1) / K) / (2 log 2)`, chosen so that
`holeFillingFactor K = 2 ^ (-(2 * holeFillingExponent K))`. -/
def holeFillingExponent (K : ℝ) : ℝ := Real.log ((K + 1) / K) / (2 * Real.log 2)

lemma holeFillingExponent_def (K : ℝ) :
    holeFillingExponent K = Real.log ((K + 1) / K) / (2 * Real.log 2) := by
  rw [holeFillingExponent]

lemma holeFillingExponent_pos {K : ℝ} (hK : 0 < K) : 0 < holeFillingExponent K := by
  rw [holeFillingExponent_def]
  have hlog1 : 0 < Real.log ((K + 1) / K) := Real.log_pos (by rw [one_lt_div hK]; linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

lemma holeFillingFactor_eq_two_rpow_neg {K : ℝ} (hK : 0 < K) :
    holeFillingFactor K = (2 : ℝ) ^ (-(2 * holeFillingExponent K)) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [holeFillingFactor_def, holeFillingExponent_def,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hexp : Real.log 2 * -(2 * (Real.log ((K + 1) / K) / (2 * Real.log 2))) =
      -Real.log ((K + 1) / K) := by field_simp
  rw [hexp, Real.exp_neg, Real.exp_log (by positivity), inv_div]

lemma two_rpow_two_mul_holeFillingExponent {K : ℝ} (hK : 0 < K) :
    (2 : ℝ) ^ (2 * holeFillingExponent K) = (K + 1) / K := by
  have h := holeFillingFactor_eq_two_rpow_neg hK
  rw [holeFillingFactor_def, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h
  simpa [inv_inv, inv_div] using (congrArg Inv.inv h).symm

/-- **Algebraic Widman hole-filling step.** Adding `K * a` to both sides of
`a ≤ K * (b - a) + c` contracts `a` by `holeFillingFactor K = K / (K + 1)`. -/
theorem holeFilling_contraction_of_annular_le {K a b c : ℝ} (hK : 0 ≤ K)
    (h : a ≤ K * (b - a) + c) :
    a ≤ holeFillingFactor K * b + c / (K + 1) := by
  have hK1 : 0 < K + 1 := by linarith
  rw [holeFillingFactor_def]
  calc a = ((K + 1) * a) / (K + 1) := by field_simp
    _ ≤ (K * b + c) / (K + 1) := div_le_div_of_nonneg_right (by linarith) hK1.le
    _ = K / (K + 1) * b + c / (K + 1) := by ring

/-- Dyadic iteration of a homogeneous Widman contraction `Φ(ρ) ≤ θ Φ(2 ρ)`. -/
theorem holeFilling_dyadic_pow_le {Φ : ℝ → ℝ} {θ R : ℝ} (hθ : 0 ≤ θ) (hR : 0 < R)
    (hstep : ∀ ρ : ℝ, 0 < ρ → 2 * ρ ≤ R → Φ ρ ≤ θ * Φ (2 * ρ)) :
    ∀ k : ℕ, Φ (R / (2 : ℝ) ^ k) ≤ θ ^ k * Φ R := by
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < R / (2 : ℝ) ^ (k + 1) := by positivity
    have h2eq : 2 * (R / (2 : ℝ) ^ (k + 1)) = R / (2 : ℝ) ^ k := by rw [pow_succ']; field_simp
    have h2le : 2 * (R / (2 : ℝ) ^ (k + 1)) ≤ R := by
      rw [h2eq]; exact div_le_self hR.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    calc Φ (R / (2 : ℝ) ^ (k + 1)) ≤ θ * Φ (2 * (R / (2 : ℝ) ^ (k + 1))) := hstep _ hpos h2le
      _ = θ * Φ (R / (2 : ℝ) ^ k) := by rw [h2eq]
      _ ≤ θ * (θ ^ k * Φ R) := mul_le_mul_of_nonneg_left ih hθ
      _ = θ ^ (k + 1) * Φ R := by rw [pow_succ']; ring

/-- **Continuous-radius Widman power-law decay.** If `Φ : ℝ → ℝ` is monotone on `(0, R]`,
nonnegative at `R`, and satisfies the Widman hole-filling inequality
`Φ(ρ) ≤ K * (Φ(2 ρ) - Φ(ρ))` for all `0 < ρ` with `2 ρ ≤ R`, then for every `0 < r ≤ R`,
`Φ(r) ≤ ((K + 1) / K) * (r / R) ^ (2 * holeFillingExponent K) * Φ(R)`. -/
theorem holeFilling_powerDecay_le {Φ : ℝ → ℝ} {K R : ℝ} (hK : 0 < K) (hR : 0 < R)
    (hmono : ∀ ⦃r₁ r₂ : ℝ⦄, 0 < r₁ → r₁ ≤ r₂ → r₂ ≤ R → Φ r₁ ≤ Φ r₂)
    (hΦR : 0 ≤ Φ R)
    (hstep : ∀ ρ : ℝ, 0 < ρ → 2 * ρ ≤ R → Φ ρ ≤ K * (Φ (2 * ρ) - Φ ρ))
    {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    Φ r ≤ ((K + 1) / K) * (r / R) ^ (2 * holeFillingExponent K) * Φ R := by
  set θ := holeFillingFactor K
  set α := holeFillingExponent K
  have hθpos : 0 < θ := holeFillingFactor_pos hK
  have hαpos : 0 < α := holeFillingExponent_pos hK
  have hdyad := holeFilling_dyadic_pow_le hθpos.le hR (fun ρ hρ h2ρ => by
    simpa [θ] using holeFilling_contraction_of_annular_le hK.le (c := 0)
      (by simpa using hstep ρ hρ h2ρ))
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht_nonneg : 0 ≤ Real.log (R / r) / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((one_le_div hr).2 hrR)) hlog2pos.le
  set k : ℕ := Nat.floor (Real.log (R / r) / Real.log 2)
  have h2k_le : (2 : ℝ) ^ k ≤ R / r := by
    have h1 : (k : ℝ) * Real.log 2 ≤ Real.log (R / r) :=
      (le_div_iff₀ hlog2pos).1 (Nat.floor_le ht_nonneg)
    rw [← Real.rpow_natCast (2 : ℝ) k, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc Real.exp (Real.log 2 * k) = Real.exp ((k : ℝ) * Real.log 2) := by ring_nf
      _ ≤ Real.exp (Real.log (R / r)) := Real.exp_le_exp.2 h1
      _ = R / r := Real.exp_log (by positivity)
  have hlt_2k1 : R / r < (2 : ℝ) ^ (k + 1) := by
    have h1 : Real.log (R / r) < ((k : ℝ) + 1) * Real.log 2 :=
      (div_lt_iff₀ hlog2pos).1 (Nat.lt_floor_add_one _)
    rw [← Real.rpow_natCast (2 : ℝ) (k + 1), Nat.cast_add, Nat.cast_one,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc R / r = Real.exp (Real.log (R / r)) := (Real.exp_log (by positivity)).symm
      _ < Real.exp (((k : ℝ) + 1) * Real.log 2) := Real.exp_lt_exp.2 h1
      _ = Real.exp (Real.log 2 * ((k : ℝ) + 1)) := by ring_nf
  have hr_le : r ≤ R / (2 : ℝ) ^ k := by
    rw [le_div_iff₀ (by positivity)]; linarith [(le_div_iff₀ hr).1 h2k_le]
  have hR2k_le : R / (2 : ℝ) ^ k ≤ R :=
    div_le_self hR.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hθk_eq : θ ^ k = ((K + 1) / K) * θ ^ (k + 1) := by
    rw [pow_succ', show θ = K / (K + 1) from holeFillingFactor_def K]; field_simp
  have hθk1_le : θ ^ (k + 1) ≤ (r / R) ^ (2 * α) := by
    have hθ_rpow : θ ^ (k + 1) = ((2 : ℝ) ^ (k + 1)) ^ (-(2 * α)) := by
      rw [show θ = (2 : ℝ) ^ (-(2 * α)) from holeFillingFactor_eq_two_rpow_neg hK,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring_nf
    rw [hθ_rpow, Real.rpow_neg (by positivity), show (r / R) ^ (2 * α) = ((R / r) ^ (2 * α))⁻¹ by
      rw [← Real.inv_rpow (by positivity), inv_div]]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) hlt_2k1.le (by positivity))
  calc Φ r ≤ Φ (R / (2 : ℝ) ^ k) := hmono hr hr_le hR2k_le
    _ ≤ θ ^ k * Φ R := hdyad k
    _ = ((K + 1) / K) * θ ^ (k + 1) * Φ R := by rw [hθk_eq]
    _ ≤ ((K + 1) / K) * (r / R) ^ (2 * α) * Φ R :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθk1_le (by positivity)) hΦR

end WidmanAlgebra

/-! ### 2. Annular Poincaré inequality and Widman hole-filling for elliptic PDEs -/

section AnnularPoincareAndHoleFilling

variable {ι : Type*} [Fintype ι]

/-- In dimension `n ≥ 2`, the compact shell `closedBall 0 (7/4) \ ball 0 (5/4)` is covered by
finitely many open balls of radius `1/4` contained in `ball 0 2 \ closedBall 0 1`, whose
overlap graph is connected. -/
private theorem exists_connected_annulus_ball_cover (hdim : 2 ≤ Fintype.card ι) :
    ∃ (m : ℕ) (c : Fin (m + 1) → EuclideanSpace ℝ ι) (δ : ℝ),
      0 < δ ∧
      (∀ i, ball (c i) (1 / 4 : ℝ) ⊆ ball 0 2 \ closedBall 0 1) ∧
      (closedBall (0 : EuclideanSpace ℝ ι) (7 / 4 : ℝ) \ ball 0 (5 / 4 : ℝ) ⊆
        ⋃ i, ball (c i) (1 / 4 : ℝ)) ∧
      (∀ i j, Relation.ReflTransGen
        (fun a b : Fin (m + 1) =>
          ∃ p : EuclideanSpace ℝ ι,
            ball p δ ⊆ ball (c a) (1 / 4 : ℝ) ∩ ball (c b) (1 / 4 : ℝ)) i j) := by
  let E := EuclideanSpace ℝ ι
  let K : Set E := closedBall (0 : E) (7 / 4 : ℝ) \ ball (0 : E) (5 / 4 : ℝ)
  let A : Set E := ball (0 : E) 2 \ closedBall (0 : E) 1
  -- `K` is compact and connected via `(v, t) ↦ t • v` from `S × [5/4, 7/4]`.
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : E) (7 / 4)).diff isOpen_ball
  have hrank : 1 < Module.rank ℝ E := by
    have hfr : Module.finrank ℝ E = Fintype.card ι := finrank_euclideanSpace
    rw [← Module.finrank_eq_rank, hfr]
    exact_mod_cast (show 1 < Fintype.card ι by omega)
  have hS_conn : IsConnected (sphere (0 : E) 1) := isConnected_sphere hrank 0 zero_le_one
  have hI_conn : IsConnected (Icc (5 / 4 : ℝ) (7 / 4 : ℝ)) := isConnected_Icc (by norm_num)
  have hK_eq_img : K = (fun p : E × ℝ => p.2 • p.1) ''
      (sphere (0 : E) 1 ×ˢ Icc (5 / 4) (7 / 4)) := by
    ext x
    constructor
    · intro ⟨hx1, hx2⟩
      rw [mem_closedBall_zero_iff] at hx1
      rw [mem_ball_zero_iff, not_lt] at hx2
      have hxpos : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx2
      refine ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨?_, hx2, hx1⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hxpos,
          inv_mul_cancel₀ hxpos.ne']
      · dsimp only; rw [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
    · rintro ⟨⟨v, t⟩, ⟨hv, ht1, ht2⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hv
      have htpos : 0 ≤ t := le_trans (by norm_num) ht1
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg htpos, hv, mul_one]
        exact ht2
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg htpos, hv, mul_one]
        exact not_lt.2 ht1
  have hK_conn : IsConnected K := by
    rw [hK_eq_img]; exact (hS_conn.prod hI_conn).image _ (by fun_prop)
  have hsubA : ∀ x ∈ K, ball x (1 / 4 : ℝ) ⊆ A := by
    intro x ⟨hx1, hx2⟩ y hy
    rw [mem_closedBall_zero_iff] at hx1
    rw [mem_ball_zero_iff, not_lt] at hx2
    rw [mem_ball, dist_eq_norm] at hy
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      calc ‖y‖ = ‖(y - x) + x‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ < 1 / 4 + 7 / 4 := add_lt_add_of_lt_of_le hy hx1
        _ = 2 := by norm_num
    · rw [mem_closedBall_zero_iff, not_le]
      have h1 : ‖x‖ ≤ ‖y - x‖ + ‖y‖ := by
        have := norm_add_le (x - y) y; rw [sub_add_cancel, norm_sub_rev] at this; exact this
      linarith
  obtain ⟨t, htK, htfin, hcover⟩ := hK_compact.elim_finite_subcover_image
    (fun (x : E) (_ : x ∈ K) => isOpen_ball (x := x) (ε := 1 / 4))
    (fun x hx => mem_biUnion hx (mem_ball_self (by norm_num)))
  let tfin : Finset E := htfin.toFinset
  have htne : tfin.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hK_conn.nonempty
    obtain ⟨y, hy, _⟩ := mem_iUnion₂.1 (hcover hx₀)
    exact ⟨y, htfin.mem_toFinset.2 hy⟩
  let N := tfin.card
  have hNpos : 0 < N := Finset.card_pos.2 htne
  let m := N - 1
  have hmN : m + 1 = N := Nat.sub_add_cancel hNpos
  let e : Fin (m + 1) ≃ {x // x ∈ tfin} := (Fin.castOrderIso hmN).toEquiv.trans (tfin.equivFin.symm)
  let c : Fin (m + 1) → E := fun i => (e i).1
  have hcK : ∀ i, c i ∈ K := fun i => htK (htfin.mem_toFinset.1 (e i).2)
  have hcA : ∀ i, ball (c i) (1 / 4 : ℝ) ⊆ A := fun i => hsubA (c i) (hcK i)
  have hcCover : K ⊆ ⋃ i, ball (c i) (1 / 4 : ℝ) := by
    intro x hx
    obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.1 (hcover hx)
    refine mem_iUnion.2 ⟨e.symm ⟨y, htfin.mem_toFinset.2 hyt⟩, ?_⟩
    simpa [c] using hxy
  let ov : Fin (m + 1) → Fin (m + 1) → Prop :=
    fun i j => (ball (c i) (1 / 4 : ℝ) ∩ ball (c j) (1 / 4 : ℝ)).Nonempty
  have hov_ball : ∀ i j, ov i j → ∃ p : E, ∃ δij : ℝ,
      0 < δij ∧ ball p δij ⊆ ball (c i) (1 / 4 : ℝ) ∩ ball (c j) (1 / 4 : ℝ) := by
    intro i j ⟨p, hp⟩
    obtain ⟨δij, hδij, hsub⟩ := Metric.isOpen_iff.1 (isOpen_ball.inter isOpen_ball) p hp
    exact ⟨p, δij, hδij, hsub⟩
  classical
  let δpair : Fin (m + 1) × Fin (m + 1) → ℝ := fun q =>
    if h : ov q.1 q.2 then (hov_ball q.1 q.2 h).choose_spec.choose else 1
  have hδpair_pos : ∀ q, 0 < δpair q := by
    intro q
    by_cases h : ov q.1 q.2
    · simp only [δpair, h, ↓reduceDIte]
      exact (hov_ball q.1 q.2 h).choose_spec.choose_spec.1
    · simp [δpair, h]
  let S_fin : Finset (Fin (m + 1) × Fin (m + 1)) := Finset.univ
  have hS_ne : S_fin.Nonempty := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  let δ : ℝ := S_fin.inf' hS_ne δpair
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hS_ne).2 fun q _ => hδpair_pos q
  have hδ_le : ∀ i j, ov i j →
      ∃ p : E, ball p δ ⊆ ball (c i) (1 / 4 : ℝ) ∩ ball (c j) (1 / 4 : ℝ) := by
    intro i j h
    refine ⟨(hov_ball i j h).choose, (ball_subset_ball ?_).trans
      (hov_ball i j h).choose_spec.choose_spec.2⟩
    have hle : δ ≤ δpair (i, j) := Finset.inf'_le δpair (Finset.mem_univ (i, j))
    simpa [δpair, h] using hle
  have hov_conn : ∀ i j : Fin (m + 1), Relation.ReflTransGen ov i j := by
    intro i j
    let C : Set (Fin (m + 1)) := {k | Relation.ReflTransGen ov i k}
    let U₁ : Set E := ⋃ k ∈ C, ball (c k) (1 / 4 : ℝ)
    let U₂ : Set E := ⋃ k ∈ Cᶜ, ball (c k) (1 / 4 : ℝ)
    have hU₁ : IsOpen U₁ := isOpen_biUnion fun _ _ => isOpen_ball
    have hU₂ : IsOpen U₂ := isOpen_biUnion fun _ _ => isOpen_ball
    have hKsub : K ⊆ U₁ ∪ U₂ := by
      intro x hx
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hcCover hx)
      by_cases hkC : k ∈ C
      · exact Or.inl (mem_biUnion hkC hk)
      · exact Or.inr (mem_biUnion hkC hk)
    have hdisj : Disjoint U₁ U₂ := by
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨k₁, hk₁C, hxk₁⟩ := mem_iUnion₂.1 hx₁
      obtain ⟨k₂, hk₂C, hxk₂⟩ := mem_iUnion₂.1 hx₂
      exact hk₂C (Relation.ReflTransGen.tail hk₁C ⟨x, hxk₁, hxk₂⟩)
    have hKU₁ : (K ∩ U₁).Nonempty :=
      ⟨c i, hcK i, mem_biUnion Relation.ReflTransGen.refl (mem_ball_self (by norm_num))⟩
    by_contra hjC
    have hKU₂ : (K ∩ U₂).Nonempty :=
      ⟨c j, hcK j, mem_biUnion hjC (mem_ball_self (by norm_num))⟩
    obtain ⟨x, -, hx₁, hx₂⟩ := hK_conn.isPreconnected U₁ U₂ hU₁ hU₂ hKsub hKU₁ hKU₂
    exact Set.disjoint_left.1 hdisj hx₁ hx₂
  refine ⟨m, c, δ, hδ_pos, hcA, hcCover, fun i j => ?_⟩
  induction hov_conn i j with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b d _ hbd ih => exact Relation.ReflTransGen.tail ih (hδ_le b d hbd)

/-- **Scale-invariant annular Poincaré inequality in dimension `n ≥ 2`.** There exists a constant
`C > 0` depending only on the dimension `ι` such that for every additive Haar measure `μ`, every
domain `Ω`, every `u ∈ H¹(Ω)`, and every ball `B(x₀, 2 ρ) ⊆ Ω` with `ρ > 0`, there is a constant
`c₀ : ℝ` satisfying

`∫_{closedBall x₀ (7/4 * ρ) \ ball x₀ (5/4 * ρ)} (u - c₀)² ≤ C ρ² ∫_{B(x₀, 2 ρ) \ B(x₀, ρ)} ‖∇u‖²`.
-/
theorem exists_annular_poincare_const (hdim : 2 ≤ Fintype.card ι) :
    ∃ C : ℝ, 0 < C ∧ ∀ {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
      {Omega : Opens (EuclideanSpace ℝ ι)} (u : TauCeti.W1p mu Omega 2)
      {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ},
      0 < ρ → ball x₀ (2 * ρ) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∃ c₀ : ℝ,
        ∫ x in closedBall x₀ (7 / 4 * ρ) \ ball x₀ (5 / 4 * ρ),
            (TauCeti.W1p.value u x - c₀) ^ 2 ∂mu ≤
          C * ρ ^ 2 *
            ∫ x in ball x₀ (2 * ρ) \ ball x₀ ρ, ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂mu := by
  obtain ⟨m, c, δ, hδ, hcA, hcCover, hconn⟩ := exists_connected_annulus_ball_cover (ι := ι) hdim
  set n := Fintype.card ι
  set C₀ : ℝ := (2 ^ (n + 1) / 4) ^ 2
  set Cstep : ℝ := 4 * (1 / (4 * δ)) ^ n * C₀
  set Ctot : ℝ := (m + 1 : ℝ) * (2 * C₀ + 2 * ((m + 1 : ℝ) ^ 2) * Cstep)
  have hC₀pos : 0 < C₀ := by positivity
  have hCstep_pos : 0 < Cstep := by positivity
  refine ⟨Ctot, by positivity, ?_⟩
  intro mu _ Omega u x₀ ρ hρ hball
  let A : Set (EuclideanSpace ℝ ι) := ball x₀ (2 * ρ) \ ball x₀ ρ
  let K : Set (EuclideanSpace ℝ ι) := closedBall x₀ (7 / 4 * ρ) \ ball x₀ (5 / 4 * ρ)
  let B : Fin (m + 1) → Set (EuclideanSpace ℝ ι) := fun i => ball (x₀ + ρ • c i) (ρ / 4)
  let avg : Fin (m + 1) → ℝ := fun i => ⨍ y in B i, TauCeti.W1p.value u y ∂mu
  have hBA : ∀ i, B i ⊆ A := by
    intro i y hy
    rw [mem_ball, dist_eq_norm] at hy
    set z : EuclideanSpace ℝ ι := ρ⁻¹ • (y - x₀)
    have hz : z ∈ ball (c i) (1 / 4 : ℝ) := by
      rw [mem_ball, dist_eq_norm]
      have hsub : z - c i = ρ⁻¹ • (y - (x₀ + ρ • c i)) := by
        simp only [z, smul_sub, sub_add_eq_sub_sub, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ]
      rw [inv_mul_lt_iff₀ hρ]
      linarith
    have hzA := hcA i hz
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm]
      have hz2 : ‖z‖ < 2 := mem_ball_zero_iff.1 hzA.1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, inv_mul_lt_iff₀ hρ] at hz2
      linarith
    · rw [mem_ball, dist_eq_norm, not_lt]
      have hz1 : 1 < ‖z‖ := not_le.1 (mt mem_closedBall_zero_iff.2 hzA.2)
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, lt_inv_mul_iff₀ hρ] at hz1
      linarith
  have hBΩ : ∀ i, B i ⊆ (Omega : Set (EuclideanSpace ℝ ι)) := fun i =>
    (hBA i).trans (sdiff_subset.trans hball)
  have hAΩ : A ⊆ (Omega : Set (EuclideanSpace ℝ ι)) := sdiff_subset.trans hball
  have hKcover : K ⊆ ⋃ i, B i := by
    intro y ⟨hy1, hy2⟩
    rw [mem_closedBall, dist_eq_norm] at hy1
    rw [mem_ball, dist_eq_norm, not_lt] at hy2
    set z : EuclideanSpace ℝ ι := ρ⁻¹ • (y - x₀)
    have hzK : z ∈ closedBall (0 : EuclideanSpace ℝ ι) (7 / 4 : ℝ) \ ball 0 (5 / 4 : ℝ) := by
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ]
        rw [inv_mul_le_iff₀ hρ]
        linarith
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, not_lt]
        rw [le_inv_mul_iff₀ hρ]
        linarith
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcCover hzK)
    refine mem_iUnion.2 ⟨i, ?_⟩
    rw [mem_ball, dist_eq_norm] at hi ⊢
    have hsub : y - (x₀ + ρ • c i) = ρ • (z - c i) := by
      simp only [z, smul_sub, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
      abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    nlinarith
  -- Energy on `A`:
  set E_A : ℝ := ∫ x in A, ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂mu
  have hEA_nonneg : 0 ≤ E_A := integral_nonneg fun _ => sq_nonneg _
  have hgrad_int : IntegrableOn (fun x => ‖TauCeti.W1p.gradient u x‖ ^ 2) A mu :=
    IntegrableOn.mono_set (Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq hAΩ
  -- Poincaré inequality on each ball `B i`:
  have hPball : ∀ i, ∫ x in B i, (TauCeti.W1p.value u x - avg i) ^ 2 ∂mu ≤ C₀ * ρ ^ 2 * E_A := by
    intro i
    have h1 := TauCeti.W1p.setIntegral_value_sub_setAverage_sq_le_of_ball_subset (hBΩ i) u
    have h2 : ∫ x in B i, ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂mu ≤ E_A :=
      setIntegral_mono_set hgrad_int (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall (hBA i))
    have hfr : Module.finrank ℝ (EuclideanSpace ℝ ι) = n := finrank_euclideanSpace
    rw [hfr] at h1
    have hcoeff : (2 ^ (n + 1) * (ρ / 4)) ^ 2 = C₀ * ρ ^ 2 := by simp only [C₀]; ring
    rw [hcoeff] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  -- Measure of each `B i` is positive and scales as `(ρ / 4)^n * mu.real (ball 0 1)`.
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ ι) = n := finrank_euclideanSpace
  have hmuB : ∀ i, mu.real (B i) = (ρ / 4) ^ n * mu.real (ball 0 1) := fun i => by
    have := mu.addHaar_real_ball_of_pos (x₀ + ρ • c i) (by positivity : 0 < ρ / 4)
    rwa [hfr] at this
  have hvol1_pos : 0 < mu.real (ball (0 : EuclideanSpace ℝ ι) 1) :=
    ENNReal.toReal_pos (measure_ball_pos mu 0 one_pos).ne' measure_ball_lt_top.ne
  -- Step bound between adjacent balls in the overlap graph:
  let Adj : Fin (m + 1) → Fin (m + 1) → Prop :=
    fun a b => ∃ p : EuclideanSpace ℝ ι,
      ball p δ ⊆ ball (c a) (1 / 4 : ℝ) ∩ ball (c b) (1 / 4 : ℝ)
  have hstep_adj : ∀ a b, Adj a b →
      mu.real (B a) * (avg a - avg b) ^ 2 ≤ Cstep * ρ ^ 2 * E_A := by
    rintro a b ⟨p, hp⟩
    let Q : Set (EuclideanSpace ℝ ι) := ball (x₀ + ρ • p) (ρ * δ)
    have hQsub : Q ⊆ B a ∩ B b := by
      intro y hy
      rw [mem_ball, dist_eq_norm] at hy
      set z : EuclideanSpace ℝ ι := ρ⁻¹ • (y - x₀)
      have hzp : z ∈ ball p δ := by
        rw [mem_ball, dist_eq_norm]
        have hsub : z - p = ρ⁻¹ • (y - (x₀ + ρ • p)) := by
          simp only [z, smul_sub, sub_add_eq_sub_sub, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, inv_mul_lt_iff₀ hρ]
        linarith
      obtain ⟨hza, hzb⟩ := hp hzp
      constructor
      · rw [mem_ball, dist_eq_norm] at hza ⊢
        have hsub : y - (x₀ + ρ • c a) = ρ • (z - c a) := by
          simp only [z, smul_sub, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]; nlinarith
      · rw [mem_ball, dist_eq_norm] at hzb ⊢
        have hsub : y - (x₀ + ρ • c b) = ρ • (z - c b) := by
          simp only [z, smul_sub, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]; nlinarith
    have hmuQ : mu.real Q = (ρ * δ) ^ n * mu.real (ball 0 1) := by
      have := mu.addHaar_real_ball_of_pos (x₀ + ρ • p) (by positivity : 0 < ρ * δ)
      rwa [hfr] at this
    have hmuQ_pos : 0 < mu.real Q := by rw [hmuQ]; positivity
    have hint_a : IntegrableOn (fun x => (TauCeti.W1p.value u x - avg a) ^ 2) (B a) mu := by
      have : IsFiniteMeasure (mu.restrict (B a)) :=
        isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
      have h1 : MemLp (fun x => TauCeti.W1p.value u x) 2 (mu.restrict (B a)) :=
        (Lp.memLp (TauCeti.W1p.value u)).mono_measure (Measure.restrict_mono (hBΩ a) le_rfl)
      exact (h1.sub (memLp_const (avg a))).integrable_sq
    have hint_b : IntegrableOn (fun x => (TauCeti.W1p.value u x - avg b) ^ 2) (B b) mu := by
      have : IsFiniteMeasure (mu.restrict (B b)) :=
        isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
      have h1 : MemLp (fun x => TauCeti.W1p.value u x) 2 (mu.restrict (B b)) :=
        (Lp.memLp (TauCeti.W1p.value u)).mono_measure (Measure.restrict_mono (hBΩ b) le_rfl)
      exact (h1.sub (memLp_const (avg b))).integrable_sq
    have hQint : mu.real Q * (avg a - avg b) ^ 2 ≤
        2 * ∫ x in B a, (TauCeti.W1p.value u x - avg a) ^ 2 ∂mu +
        2 * ∫ x in B b, (TauCeti.W1p.value u x - avg b) ^ 2 ∂mu := by
      have hconst : ∫ _ in Q, (avg a - avg b) ^ 2 ∂mu = mu.real Q * (avg a - avg b) ^ 2 := by
        rw [setIntegral_const, smul_eq_mul]
      rw [← hconst]
      have hle_Q : ∫ x in Q, (avg a - avg b) ^ 2 ∂mu ≤
          ∫ x in Q, (2 * (TauCeti.W1p.value u x - avg a) ^ 2 +
            2 * (TauCeti.W1p.value u x - avg b) ^ 2) ∂mu := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
          (((hint_a.mono_set (hQsub.trans inter_subset_left)).const_mul 2).add
            ((hint_b.mono_set (hQsub.trans inter_subset_right)).const_mul 2))
          measurableSet_ball fun x _ => ?_
        nlinarith [sq_nonneg ((TauCeti.W1p.value u x - avg a) + (TauCeti.W1p.value u x - avg b))]
      rw [integral_add ((hint_a.mono_set (hQsub.trans inter_subset_left)).const_mul 2)
        ((hint_b.mono_set (hQsub.trans inter_subset_right)).const_mul 2),
        integral_const_mul, integral_const_mul] at hle_Q
      have hmono_a : ∫ x in Q, (TauCeti.W1p.value u x - avg a) ^ 2 ∂mu ≤
          ∫ x in B a, (TauCeti.W1p.value u x - avg a) ^ 2 ∂mu :=
        setIntegral_mono_set hint_a (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall (hQsub.trans inter_subset_left))
      have hmono_b : ∫ x in Q, (TauCeti.W1p.value u x - avg b) ^ 2 ∂mu ≤
          ∫ x in B b, (TauCeti.W1p.value u x - avg b) ^ 2 ∂mu :=
        setIntegral_mono_set hint_b (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall (hQsub.trans inter_subset_right))
      linarith
    have hQbound : mu.real Q * (avg a - avg b) ^ 2 ≤ 4 * C₀ * ρ ^ 2 * E_A := by
      linarith [hPball a, hPball b]
    have hratio : mu.real (B a) / mu.real Q = (1 / (4 * δ)) ^ n := by
      rw [hmuB a, hmuQ]
      have hρn : ρ ^ n ≠ 0 := pow_ne_zero n hρ.ne'
      have hδn : δ ^ n ≠ 0 := pow_ne_zero n hδ.ne'
      have h4n : (4 : ℝ) ^ n ≠ 0 := by positivity
      rw [div_pow, mul_pow, one_div, inv_pow, mul_pow]
      field_simp
    calc mu.real (B a) * (avg a - avg b) ^ 2
        = (mu.real (B a) / mu.real Q) * (mu.real Q * (avg a - avg b) ^ 2) := by
            field_simp [hmuQ_pos.ne']
      _ ≤ (1 / (4 * δ)) ^ n * (4 * C₀ * ρ ^ 2 * E_A) := by
            rw [hratio]; exact mul_le_mul_of_nonneg_left hQbound (by positivity)
      _ = Cstep * ρ ^ 2 * E_A := by simp only [Cstep]; ring
  -- Convert single-step bound into `|avg a - avg b| ≤ √(Cstep * ρ² * E_A / mu.real (B 0))`:
  let i₀ : Fin (m + 1) := ⟨0, by omega⟩
  have hmuB_eq : ∀ i, mu.real (B i) = mu.real (B i₀) := fun i => by rw [hmuB i, hmuB i₀]
  have hmuB0_pos : 0 < mu.real (B i₀) := by rw [hmuB i₀]; positivity
  set s : ℝ := Real.sqrt (Cstep * ρ ^ 2 * E_A / mu.real (B i₀))
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : mu.real (B i₀) * s ^ 2 = Cstep * ρ ^ 2 * E_A := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hmuB0_pos.ne']
  have hadj_abs : ∀ a b, Adj a b → |avg a - avg b| ≤ s := by
    intro a b hab
    have hsq := hstep_adj a b hab
    rw [hmuB_eq a] at hsq
    have hdiv : (avg a - avg b) ^ 2 ≤ Cstep * ρ ^ 2 * E_A / mu.real (B i₀) :=
      (le_div_iff₀ hmuB0_pos).2 (by linarith)
    calc |avg a - avg b| = Real.sqrt ((avg a - avg b) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ s := Real.sqrt_le_sqrt hdiv
  have hwalk : ∀ j : Fin (m + 1), |avg j - avg i₀| ≤ (m + 1 : ℝ) * s := by
    classical
    let step : Finset (Fin (m + 1)) → Finset (Fin (m + 1)) := fun T =>
      T ∪ Finset.univ.filter (fun b => ∃ a ∈ T, Adj a b)
    let S : ℕ → Finset (Fin (m + 1)) := fun k => Nat.rec {i₀} (fun _ T => step T) k
    have hS_sub : ∀ k, S k ⊆ S (k + 1) := fun _ => Finset.subset_union_left
    have hS_mono : Monotone S := monotone_nat_of_le_succ hS_sub
    have hS_bound : ∀ k, ∀ j ∈ S k, |avg j - avg i₀| ≤ (k : ℝ) * s := by
      intro k
      induction k with
      | zero =>
        intro j hj
        have hji : j = i₀ := Finset.mem_singleton.1 hj
        subst hji; simp
      | succ k ih =>
        intro j hj
        rcases Finset.mem_union.1 hj with hjk | hjf
        · calc |avg j - avg i₀| ≤ (k : ℝ) * s := ih j hjk
            _ ≤ ((k + 1 : ℕ) : ℝ) * s := by push_cast; linarith [hs_nonneg]
        · obtain ⟨-, a, ha, hab⟩ := Finset.mem_filter.1 hjf
          have hstep1 : |avg j - avg a| ≤ s := by
            rw [abs_sub_comm]; exact hadj_abs a j hab
          calc |avg j - avg i₀|
              = |(avg j - avg a) + (avg a - avg i₀)| := by ring_nf
            _ ≤ |avg j - avg a| + |avg a - avg i₀| := abs_add_le _ _
            _ ≤ s + (k : ℝ) * s := add_le_add hstep1 (ih a ha)
            _ = ((k + 1 : ℕ) : ℝ) * s := by push_cast; ring
    have hS_univ : ∀ j : Fin (m + 1), j ∈ S (m + 1) := by
      have hex_fix : ∃ k ≤ m + 1, S (k + 1) = S k := by
        by_contra! hno
        have hcard : ∀ k ≤ m + 2, k + 1 ≤ (S k).card := by
          intro k
          induction k with
          | zero => intro _; simp [S]
          | succ k ih =>
            intro hk
            have hlt : S k ⊂ S (k + 1) :=
              Finset.ssubset_iff_subset_ne.2 ⟨hS_sub k, (hno k (by omega)).symm⟩
            have hlt_card : (S k).card < (S (k + 1)).card := Finset.card_lt_card hlt
            have := ih (by omega)
            omega
        have h1 := hcard (m + 1) (by omega)
        have h2 : (S (m + 1)).card ≤ m + 1 := by simpa using Finset.card_le_univ (S (m + 1))
        omega
      obtain ⟨k, hk_le, hk_fix⟩ := hex_fix
      have hclosed : ∀ a ∈ S k, ∀ b, Adj a b → b ∈ S k := by
        intro a ha b hab
        rw [← hk_fix]
        exact Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨Finset.mem_univ b, ⟨a, ha, hab⟩⟩)
      have hall_k : ∀ j : Fin (m + 1), j ∈ S k := by
        intro j
        have hi₀_k : i₀ ∈ S k := hS_mono (Nat.zero_le k) (Finset.mem_singleton_self i₀)
        induction hconn i₀ j with
        | refl => exact hi₀_k
        | @tail b d _ hbd ih => exact hclosed b ih d hbd
      exact fun j => hS_mono hk_le (hall_k j)
    intro j
    simpa [Nat.cast_add, Nat.cast_one] using hS_bound (m + 1) j (hS_univ j)
  refine ⟨avg i₀, ?_⟩
  have hKint : IntegrableOn (fun x => (TauCeti.W1p.value u x - avg i₀) ^ 2)
      (⋃ i, B i) mu := by
    have hunion : (⋃ i, B i) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) := iUnion_subset hBΩ
    have hfin : mu (⋃ i, B i) < ⊤ :=
      (measure_iUnion_le B).trans_lt (by
        rw [tsum_fintype]
        exact ENNReal.sum_lt_top.2 fun i _ => measure_ball_lt_top)
    have : IsFiniteMeasure (mu.restrict (⋃ i, B i)) := isFiniteMeasure_restrict.2 hfin.ne
    have h1 : MemLp (fun x => TauCeti.W1p.value u x) 2 (mu.restrict (⋃ i, B i)) :=
      (Lp.memLp (TauCeti.W1p.value u)).mono_measure (Measure.restrict_mono hunion le_rfl)
    exact (h1.sub (memLp_const (avg i₀))).integrable_sq
  have hBall_bound : ∀ i, ∫ x in B i, (TauCeti.W1p.value u x - avg i₀) ^ 2 ∂mu ≤
      (2 * C₀ + 2 * ((m + 1 : ℝ) ^ 2) * Cstep) * ρ ^ 2 * E_A := by
    intro i
    have hint_i : IntegrableOn (fun x => (TauCeti.W1p.value u x - avg i) ^ 2) (B i) mu := by
      have : IsFiniteMeasure (mu.restrict (B i)) :=
        isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
      have h1 : MemLp (fun x => TauCeti.W1p.value u x) 2 (mu.restrict (B i)) :=
        (Lp.memLp (TauCeti.W1p.value u)).mono_measure (Measure.restrict_mono (hBΩ i) le_rfl)
      exact (h1.sub (memLp_const (avg i))).integrable_sq
    have hsplit : ∫ x in B i, (TauCeti.W1p.value u x - avg i₀) ^ 2 ∂mu ≤
        2 * ∫ x in B i, (TauCeti.W1p.value u x - avg i) ^ 2 ∂mu +
        2 * (mu.real (B i) * (avg i - avg i₀) ^ 2) := by
      have hpt : ∫ x in B i, (TauCeti.W1p.value u x - avg i₀) ^ 2 ∂mu ≤
          ∫ x in B i, (2 * (TauCeti.W1p.value u x - avg i) ^ 2 +
            2 * (avg i - avg i₀) ^ 2) ∂mu := by
        refine setIntegral_mono_on (hKint.mono_set (subset_iUnion B i))
          ((hint_i.const_mul 2).add (integrableOn_const (hs := measure_ball_lt_top.ne)))
          measurableSet_ball fun x _ => ?_
        nlinarith [sq_nonneg ((TauCeti.W1p.value u x - avg i) - (avg i - avg i₀))]
      rw [integral_add (hint_i.const_mul 2) (integrableOn_const (hs := measure_ball_lt_top.ne)),
        integral_const_mul, setIntegral_const, smul_eq_mul] at hpt
      linarith
    have hwalk_sq : mu.real (B i) * (avg i - avg i₀) ^ 2 ≤
        ((m + 1 : ℝ) ^ 2) * Cstep * ρ ^ 2 * E_A := by
      have h1 : (avg i - avg i₀) ^ 2 ≤ ((m + 1 : ℝ) * s) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hwalk i) 2
      calc mu.real (B i) * (avg i - avg i₀) ^ 2
          = mu.real (B i₀) * (avg i - avg i₀) ^ 2 := by rw [hmuB_eq i]
        _ ≤ mu.real (B i₀) * ((m + 1 : ℝ) * s) ^ 2 := mul_le_mul_of_nonneg_left h1 hmuB0_pos.le
        _ = ((m + 1 : ℝ) ^ 2) * (mu.real (B i₀) * s ^ 2) := by ring
        _ = ((m + 1 : ℝ) ^ 2) * Cstep * ρ ^ 2 * E_A := by rw [hs_sq]; ring
    linarith [hPball i]
  have hsum_le : ∫ x in ⋃ i, B i, (TauCeti.W1p.value u x - avg i₀) ^ 2 ∂mu ≤
      ∑ i : Fin (m + 1), ∫ x in B i, (TauCeti.W1p.value u x - avg i₀) ^ 2 ∂mu := by
    have hfin_sub : ∀ t : Finset (Fin (m + 1)),
        ∫ x in ⋃ i ∈ t, B i, (TauCeti.W1p.value u x - avg i₀) ^ 2 ∂mu ≤
          ∑ i ∈ t, ∫ x in B i, (TauCeti.W1p.value u x - avg i₀) ^ 2 ∂mu := by
      intro t; classical
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih =>
        rw [Finset.sum_insert hat]
        let U : Set (EuclideanSpace ℝ ι) := B a
        let V : Set (EuclideanSpace ℝ ι) := ⋃ i ∈ t, B i
        have hUV_eq : (⋃ i ∈ insert a t, B i) = U ∪ (V \ U) := by ext x; simp [U, V]
        have hVmeas : MeasurableSet V := t.measurableSet_biUnion fun i _ => measurableSet_ball
        have hUsub : U ⊆ ⋃ i, B i := subset_iUnion B a
        have hVsub : V ⊆ ⋃ i, B i := iUnion₂_subset fun i _ => subset_iUnion B i
        rw [hUV_eq, setIntegral_union disjoint_sdiff_self_right (hVmeas.diff measurableSet_ball)
          (hKint.mono_set hUsub) (hKint.mono_set (sdiff_subset.trans hVsub))]
        have hdiff_le : ∫ x in V \ U, (TauCeti.W1p.value u x - avg i₀) ^ 2 ∂mu ≤
            ∫ x in V, (TauCeti.W1p.value u x - avg i₀) ^ 2 ∂mu :=
          setIntegral_mono_set (hKint.mono_set hVsub)
            (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall sdiff_subset)
        linarith
    have hUeq : (⋃ i : Fin (m + 1), B i) = ⋃ i ∈ (Finset.univ : Finset (Fin (m + 1))), B i := by
      simp
    rw [hUeq]; exact hfin_sub Finset.univ
  calc ∫ x in K, (TauCeti.W1p.value u x - avg i₀) ^ 2 ∂mu
      ≤ ∫ x in ⋃ i, B i, (TauCeti.W1p.value u x - avg i₀) ^ 2 ∂mu :=
        setIntegral_mono_set hKint (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall hKcover)
    _ ≤ ∑ i : Fin (m + 1), ∫ x in B i, (TauCeti.W1p.value u x - avg i₀) ^ 2 ∂mu := hsum_le
    _ ≤ ∑ _i : Fin (m + 1), (2 * C₀ + 2 * ((m + 1 : ℝ) ^ 2) * Cstep) * ρ ^ 2 * E_A :=
        Finset.sum_le_sum fun i _ => hBall_bound i
    _ = Ctot * ρ ^ 2 * E_A := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Ctot]
        push_cast; ring

variable [DecidableEq ι]

/-- **Annular Caccioppoli and Widman hole-filling inequality for divergence-form elliptic
solutions (dimension `n ≥ 2`).** There exists a dimensional constant `C > 0` such that for every
additive Haar measure `μ`, every uniformly elliptic measurable coefficient field `a` with
constants `0 < λ ≤ Λ`, every `F ∈ L²(Ω; ℝⁿ)`, and every weak solution `u ∈ H¹(Ω)` of
`-div(a ∇u) = -div F` in `Ω`, on every concentric ball `B(x₀, 2 ρ) ⊆ Ω` (`ρ > 0`), writing
`K = C * ((2 Λ / λ)² + 1)`,

`∫_{B(x₀, ρ)} ‖∇u‖² ≤ holeFillingFactor K * ∫_{B(x₀, 2 ρ)} ‖∇u‖² +`
`  (12 / ((K + 1) λ²)) ∫_{B(x₀, 2 ρ)} ‖F‖²`. -/
theorem caccioppoli_annular_widmanHoleFilling (hdim : 2 ≤ Fintype.card ι) :
    ∃ C : ℝ, 0 < C ∧ ∀ {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
      {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {lam Lam : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u : TauCeti.W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ},
      TauCeti.PDE.UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp F 2 (mu.restrict Omega) →
      (∀ v : TauCeti.W1p0 mu Omega 2,
        TauCeti.PDE.energyFormH1 a 0 0 u (v : TauCeti.W1p mu Omega 2) =
          -∫ x in Omega, ⟪F x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu) →
      0 < ρ → ball x₀ (2 * ρ) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      let K := C * ((2 * Lam / lam) ^ 2 + 1)
      ∫ x in ball x₀ ρ, ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂mu ≤
        holeFillingFactor K * ∫ x in ball x₀ (2 * ρ), ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂mu +
          12 / ((K + 1) * lam ^ 2) * ∫ x in ball x₀ (2 * ρ), ‖F x‖ ^ 2 ∂mu := by
  obtain ⟨C_ann, hCann_pos, hPann⟩ := exists_annular_poincare_const (ι := ι) hdim
  obtain ⟨c_cut, hc_nonneg, hcut⟩ :=
    TauCeti.exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ ι)
  set G₀ : ℝ := 2 * (c_cut + 1)
  have hG₀_pos : 0 < G₀ := by positivity
  set C : ℝ := 2 * G₀ ^ 2 * C_ann
  refine ⟨C, by positivity, ?_⟩
  intro mu _ Omega a lam Lam F u x₀ ρ h ha hF hu hρ hball K
  have hlam : 0 < lam := h.pos
  -- Restrict to `B = ball x₀ (2 * ρ)` so constants belong to `H¹(B)`.
  set B : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ (2 * ρ), isOpen_ball⟩
  have hB : B ≤ Omega := hball
  have : IsFiniteMeasure (mu.restrict (B : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨c₀, hpoinc⟩ := hPann u hρ hball
  set w : TauCeti.W1p mu B 2 := TauCeti.W1p.restrictL hB u + TauCeti.W1p.const (-c₀)
  have hw : ∀ v : TauCeti.W1p0 mu B 2,
      TauCeti.PDE.energyFormH1 a 0 0 w (v : TauCeti.W1p mu B 2) =
        -∫ x in B, ⟪F x, TauCeti.W1p.gradient (v : TauCeti.W1p mu B 2) x⟫_ℝ ∂mu := fun v => by
    rw [TauCeti.PDE.energyFormH1_add_const_left]
    exact TauCeti.PDE.energyFormH1_restrictL_eq_neg_setIntegral_inner hB hu v
  -- Cutoff `ψ = 1` on `closedBall x₀ (5/4 * ρ)`, supported in `closedBall x₀ (7/4 * ρ) ⊆ B`.
  obtain ⟨ψ, hψ, hrange, hone, hts, hgrad, -⟩ :=
    hcut x₀ (by positivity : (0 : ℝ) ≤ 5 / 4 * ρ) (by linarith : 5 / 4 * ρ < 7 / 4 * ρ)
  have hsubB : closedBall x₀ (7 / 4 * ρ) ⊆ (B : Set (EuclideanSpace ℝ ι)) :=
    closedBall_subset_ball (by linarith)
  have htsB : tsupport ψ ⊆ (B : Set (EuclideanSpace ℝ ι)) := hts.trans hsubB
  have hcpt : HasCompactSupport ψ :=
    (isCompact_closedBall x₀ (7 / 4 * ρ)).of_isClosed_subset (isClosed_tsupport ψ) hts
  have hψ1 : ∀ x, ψ x ^ 2 ≤ 1 := fun x => by
    obtain ⟨h0, h1⟩ := hrange (mem_range_self x)
    exact pow_le_one₀ h0 h1
  have hG : ∀ x, ‖_root_.gradient ψ x‖ ≤ G₀ / ρ := fun x => (hgrad x).trans (by
    have hdiff : 7 / 4 * ρ - 5 / 4 * ρ = ρ / 2 := by ring
    rw [hdiff, div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hρ.le)
  have hcacc := (h.mono_set hball).setIntegral_sq_mul_norm_gradient_sq_le_divergence
    (ha.mono_measure (Measure.restrict_mono hball le_rfl))
    (hF.mono_measure (Measure.restrict_mono hball le_rfl)) hw hψ hcpt htsB
  have hgrad_w : ∀ᵐ x ∂mu.restrict (B : Set (EuclideanSpace ℝ ι)),
      TauCeti.W1p.gradient w x = TauCeti.W1p.gradient u x := by
    rw [TauCeti.W1p.gradient_add_const]
    exact TauCeti.W1p.gradient_restrictL_ae hB u
  have hval_w : ∀ᵐ x ∂mu.restrict (B : Set (EuclideanSpace ℝ ι)),
      TauCeti.W1p.value w x = TauCeti.W1p.value u x - c₀ := by
    filter_upwards [TauCeti.W1p.value_add_const_ae (TauCeti.W1p.restrictL hB u) (-c₀),
      TauCeti.W1p.value_restrictL_ae hB u] with x h1 h2
    rw [h1, h2, sub_eq_add_neg]
  have hleft : ∫ x in ball x₀ ρ, ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂mu ≤
      ∫ x in B, ψ x ^ 2 * ‖TauCeti.W1p.gradient w x‖ ^ 2 ∂mu := by
    have hsub_r : ball x₀ ρ ⊆ (B : Set (EuclideanSpace ℝ ι)) := ball_subset_ball (by linarith)
    have heq1 : ∫ x in ball x₀ ρ, ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂mu =
        ∫ x in ball x₀ ρ, ‖TauCeti.W1p.gradient w x‖ ^ 2 ∂mu := by
      refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub_r ?_)
      filter_upwards [hgrad_w] with x hx
      rw [hx]
    rw [heq1]
    have hψg_int : IntegrableOn (fun x => ψ x ^ 2 * ‖TauCeti.W1p.gradient w x‖ ^ 2)
        (B : Set (EuclideanSpace ℝ ι)) mu :=
      (Lp.memLp (TauCeti.W1p.gradient w)).norm.integrable_sq.bdd_mul
        (hψ.continuous.pow 2).aestronglyMeasurable (c := 1)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hψ1 x)
    calc ∫ x in ball x₀ ρ, ‖TauCeti.W1p.gradient w x‖ ^ 2 ∂mu
        = ∫ x in ball x₀ ρ, ψ x ^ 2 * ‖TauCeti.W1p.gradient w x‖ ^ 2 ∂mu :=
          setIntegral_congr_fun measurableSet_ball fun x hx => by
            have h1 := hone (ball_subset_closedBall
              (ball_subset_ball (by linarith : ρ ≤ 5 / 4 * ρ) hx))
            rw [h1, Pi.one_apply, one_pow, one_mul]
      _ ≤ ∫ x in B, ψ x ^ 2 * ‖TauCeti.W1p.gradient w x‖ ^ 2 ∂mu :=
          setIntegral_mono_set hψg_int (Eventually.of_forall fun _ => by positivity)
            (Eventually.of_forall hsub_r)
  let Shell : Set (EuclideanSpace ℝ ι) := closedBall x₀ (7 / 4 * ρ) \ ball x₀ (5 / 4 * ρ)
  have hShell_meas : MeasurableSet Shell :=
    isClosed_closedBall.measurableSet.diff measurableSet_ball
  have hShell_sub : Shell ⊆ (B : Set (EuclideanSpace ℝ ι)) := sdiff_subset.trans hsubB
  have hgrad_zero_off : ∀ x ∈ (B : Set (EuclideanSpace ℝ ι)) \ Shell, _root_.gradient ψ x = 0 := by
    intro x ⟨_, hxnot⟩
    by_cases hx1 : x ∈ closedBall x₀ (7 / 4 * ρ)
    · have hx5 : x ∈ ball x₀ (5 / 4 * ρ) :=
        Classical.byContradiction fun hnb => hxnot ⟨hx1, hnb⟩
      have hev : ψ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
        Filter.eventuallyEq_iff_exists_mem.2
          ⟨ball x₀ (5 / 4 * ρ), isOpen_ball.mem_nhds hx5, fun y hy =>
            hone (ball_subset_closedBall hy)⟩
      have hfd : fderiv ℝ ψ x = 0 := by
        rw [hev.fderiv_eq]
        exact fderiv_const_apply (1 : ℝ)
      simp [_root_.gradient, hfd]
    · have hfd : fderiv ℝ ψ x = 0 := Function.notMem_support.1 fun hsupp =>
        hx1 (hts (support_fderiv_subset ℝ hsupp))
      simp [_root_.gradient, hfd]
  have hgrad_term : ∫ x in B, ‖_root_.gradient ψ x‖ ^ 2 * TauCeti.W1p.value w x ^ 2 ∂mu ≤
      (G₀ / ρ) ^ 2 * ∫ x in Shell, (TauCeti.W1p.value u x - c₀) ^ 2 ∂mu := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero B.isOpen.measurableSet hShell_sub
      (fun x hx => by rw [hgrad_zero_off x hx]; simp)]
    have hw2_int : IntegrableOn (fun x => TauCeti.W1p.value w x ^ 2) Shell mu :=
      IntegrableOn.mono_set (Lp.memLp (TauCeti.W1p.value w)).integrable_sq hShell_sub
    have hgradψ_int :
        IntegrableOn (fun x => ‖_root_.gradient ψ x‖ ^ 2 * TauCeti.W1p.value w x ^ 2) Shell mu := by
      refine hw2_int.bdd_mul
        ((ContDiff.continuous_gradient hψ (by simp)).norm.pow 2).aestronglyMeasurable
        (c := (G₀ / ρ) ^ 2) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hG x) 2
    have hstep1 : ∫ x in Shell, ‖_root_.gradient ψ x‖ ^ 2 * TauCeti.W1p.value w x ^ 2 ∂mu ≤
        ∫ x in Shell, (G₀ / ρ) ^ 2 * TauCeti.W1p.value w x ^ 2 ∂mu := by
      refine setIntegral_mono_on hgradψ_int (hw2_int.const_mul _) hShell_meas fun x _ => ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hG x) 2) (sq_nonneg _)
    rw [integral_const_mul] at hstep1
    have hcongr : ∫ x in Shell, TauCeti.W1p.value w x ^ 2 ∂mu =
        ∫ x in Shell, (TauCeti.W1p.value u x - c₀) ^ 2 ∂mu := by
      refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hShell_sub ?_)
      filter_upwards [hval_w] with x hx
      rw [hx]
    rwa [hcongr] at hstep1
  have hF_term : ∫ x in B, ψ x ^ 2 * ‖F x‖ ^ 2 ∂mu ≤ ∫ x in ball x₀ (2 * ρ), ‖F x‖ ^ 2 ∂mu := by
    have hF2 : IntegrableOn (fun x => ‖F x‖ ^ 2) (ball x₀ (2 * ρ)) mu :=
      (hF.mono_measure (Measure.restrict_mono hball le_rfl)).norm.integrable_sq
    refine setIntegral_mono_on
      (hF2.bdd_mul (hψ.continuous.pow 2).aestronglyMeasurable (c := 1)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hψ1 x))
      hF2 measurableSet_ball fun x _ => mul_le_of_le_one_left (sq_nonneg _) (hψ1 x)
  have hgradB_int : IntegrableOn (fun x => ‖TauCeti.W1p.gradient u x‖ ^ 2) (ball x₀ (2 * ρ)) mu :=
    IntegrableOn.mono_set (Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq hball
  have hann_split : ∫ x in ball x₀ (2 * ρ) \ ball x₀ ρ, ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂mu =
      (∫ x in ball x₀ (2 * ρ), ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂mu) -
        (∫ x in ball x₀ ρ, ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂mu) := by
    have hsub_r : ball x₀ ρ ⊆ ball x₀ (2 * ρ) := ball_subset_ball (by linarith)
    have hunion : ball x₀ (2 * ρ) \ ball x₀ ρ ∪ ball x₀ ρ = ball x₀ (2 * ρ) :=
      sdiff_union_of_subset hsub_r
    have hadd := setIntegral_union disjoint_sdiff_left measurableSet_ball
      (hgradB_int.mono_set sdiff_subset) (hgradB_int.mono_set hsub_r)
    rw [hunion] at hadd
    linarith
  -- Combine Caccioppoli + annular Poincaré + Widman hole-filling algebra:
  have hann_cacc : ∫ x in ball x₀ ρ, ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂mu ≤
      K * ((∫ x in ball x₀ (2 * ρ), ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂mu) -
            (∫ x in ball x₀ ρ, ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂mu)) +
        12 / lam ^ 2 * ∫ x in ball x₀ (2 * ρ), ‖F x‖ ^ 2 ∂mu := by
    have hcomb1 : ∫ x in ball x₀ ρ, ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂mu ≤
        2 * ((2 * Lam / lam) ^ 2 + 1) *
            ((G₀ / ρ) ^ 2 * ∫ x in Shell, (TauCeti.W1p.value u x - c₀) ^ 2 ∂mu) +
          12 / lam ^ 2 * ∫ x in ball x₀ (2 * ρ), ‖F x‖ ^ 2 ∂mu := by
      refine (hleft.trans hcacc).trans ?_
      exact add_le_add
        (mul_le_mul_of_nonneg_left hgrad_term (by positivity))
        (mul_le_mul_of_nonneg_left hF_term (by positivity))
    have hcomb2 : 2 * ((2 * Lam / lam) ^ 2 + 1) *
          ((G₀ / ρ) ^ 2 * ∫ x in Shell, (TauCeti.W1p.value u x - c₀) ^ 2 ∂mu) ≤
        K * ∫ x in ball x₀ (2 * ρ) \ ball x₀ ρ, ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂mu := by
      calc 2 * ((2 * Lam / lam) ^ 2 + 1) *
            ((G₀ / ρ) ^ 2 * ∫ x in Shell, (TauCeti.W1p.value u x - c₀) ^ 2 ∂mu)
          ≤ 2 * ((2 * Lam / lam) ^ 2 + 1) *
              ((G₀ / ρ) ^ 2 * (C_ann * ρ ^ 2 *
                ∫ x in ball x₀ (2 * ρ) \ ball x₀ ρ, ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂mu)) := by
            gcongr
        _ = K * ∫ x in ball x₀ (2 * ρ) \ ball x₀ ρ, ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂mu := by
            simp only [K, C]
            field_simp [hρ.ne']
    rw [hann_split] at hcomb2
    linarith
  have hfinal := holeFilling_contraction_of_annular_le (by positivity : 0 ≤ K) hann_cacc
  have hcoeff : (12 / lam ^ 2 * ∫ x in ball x₀ (2 * ρ), ‖F x‖ ^ 2 ∂mu) / (K + 1) =
      12 / ((K + 1) * lam ^ 2) * ∫ x in ball x₀ (2 * ρ), ‖F x‖ ^ 2 ∂mu := by
    field_simp
  rwa [hcoeff] at hfinal

/-- **Interior Widman power-law Dirichlet-energy decay (all dimensions `n ≥ 2`).** For every
homogeneous weak solution `u ∈ H¹(Ω)` of `-div(a ∇u) = 0` with uniformly elliptic measurable
coefficients `a` (`0 < λ ≤ Λ`), there exists a dimensional constant `C > 0` such that on every
ball `B(x₀, R) ⊆ Ω` and every `0 < r ≤ R`, writing `K = C * ((2 Λ / λ)² + 1)`,

`∫_{B(x₀, r)} ‖∇u‖² ≤ ((K + 1) / K) * (r / R) ^ (2 * holeFillingExponent K) * ∫_{B(x₀, R)} ‖∇u‖²`.
-/
theorem caccioppoli_interior_widmanPowerDecay (hdim : 2 ≤ Fintype.card ι) :
    ∃ C : ℝ, 0 < C ∧ ∀ {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
      {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {lam Lam : ℝ} {u : TauCeti.W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {r R : ℝ},
      TauCeti.PDE.UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ v : TauCeti.W1p0 mu Omega 2,
        TauCeti.PDE.energyFormH1 a 0 0 u (v : TauCeti.W1p mu Omega 2) = 0) →
      0 < r → r ≤ R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      let K := C * ((2 * Lam / lam) ^ 2 + 1)
      ∫ x in ball x₀ r, ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂mu ≤
        ((K + 1) / K) * (r / R) ^ (2 * holeFillingExponent K) *
          ∫ x in ball x₀ R, ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂mu := by
  obtain ⟨C, hCpos, hWF⟩ := caccioppoli_annular_widmanHoleFilling (ι := ι) hdim
  refine ⟨C, hCpos, ?_⟩
  intro mu _ Omega a lam Lam u x₀ r R h ha hu hr hrR hball K
  have hKpos : 0 < K := by positivity
  have hRpos : 0 < R := lt_of_lt_of_le hr hrR
  let Φ : ℝ → ℝ := fun ρ => ∫ x in ball x₀ ρ, ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂mu
  have hgrad_int : IntegrableOn (fun x => ‖TauCeti.W1p.gradient u x‖ ^ 2) (ball x₀ R) mu :=
    IntegrableOn.mono_set (Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq hball
  have hmono : ∀ ⦃r₁ r₂ : ℝ⦄, 0 < r₁ → r₁ ≤ r₂ → r₂ ≤ R → Φ r₁ ≤ Φ r₂ := fun r₁ r₂ _ h12 h2R =>
    setIntegral_mono_set (hgrad_int.mono_set (ball_subset_ball h2R))
      (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall (ball_subset_ball h12))
  have hΦR : 0 ≤ Φ R := integral_nonneg fun _ => sq_nonneg _
  have hstep : ∀ ρ : ℝ, 0 < ρ → 2 * ρ ≤ R → Φ ρ ≤ K * (Φ (2 * ρ) - Φ ρ) := by
    intro ρ hρ h2ρ
    have hsub : ball x₀ (2 * ρ) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) :=
      (ball_subset_ball h2ρ).trans hball
    have hw := hWF h ha (F := 0) (MemLp.zero) (fun v => by simpa using hu v) hρ hsub
    simp only [Pi.zero_apply, norm_zero, zero_pow (by norm_num : 2 ≠ 0), integral_zero,
      mul_zero, add_zero] at hw
    have hK1 : 0 < K + 1 := by linarith
    have hmul : (K + 1) * Φ ρ ≤ K * Φ (2 * ρ) := by
      have h1 := (le_div_iff₀ hK1).1 (by
        simpa [Φ, holeFillingFactor_def, div_mul_eq_mul_div] using hw)
      linarith
    linarith
  exact holeFilling_powerDecay_le hKpos hRpos hmono hΦR hstep hr hrR

/-- **Two-dimensional Morrey Dirichlet-energy decay via Widman hole-filling.** For any
ellipticity parameters `lam, Lam : ℝ`, there exist `C₀ > 0` and `α > 0` (depending only on
`Lam / lam`) such that every homogeneous weak solution `u ∈ H¹(Ω)` of `-div(a ∇u) = 0` on
`Ω ⊆ ℝ²` with uniformly elliptic measurable coefficients `a` (`lam, Lam`) satisfies on all
concentric balls `B(x₀, r) ⊆ B(x₀, R) ⊆ Ω` (`0 < r ≤ R`):

`∫_{B(x₀, r)} ‖∇u‖² ≤ C₀ * (r / R) ^ (2 α) * ∫_{B(x₀, R)} ‖∇u‖²`. -/
theorem caccioppoli_interior_morreyDecay_2d (lam Lam : ℝ) :
    ∃ (C₀ α : ℝ), 0 < C₀ ∧ 0 < α ∧
      ∀ {mu : Measure (EuclideanSpace ℝ (Fin 2))} [mu.IsAddHaarMeasure]
        {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
        {a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
        {u : TauCeti.W1p mu Omega 2} {x₀ : EuclideanSpace ℝ (Fin 2)} {r R : ℝ},
        TauCeti.PDE.UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin 2))) a lam Lam →
        AEStronglyMeasurable a (mu.restrict Omega) →
        (∀ v : TauCeti.W1p0 mu Omega 2,
          TauCeti.PDE.energyFormH1 a 0 0 u (v : TauCeti.W1p mu Omega 2) = 0) →
        0 < r → r ≤ R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ (Fin 2))) →
        ∫ x in ball x₀ r, ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂mu ≤
          C₀ * (r / R) ^ (2 * α) *
            ∫ x in ball x₀ R, ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂mu := by
  obtain ⟨C, hCpos, hdecay⟩ := caccioppoli_interior_widmanPowerDecay (ι := Fin 2) (by simp)
  set K : ℝ := C * ((2 * Lam / lam) ^ 2 + 1)
  have hKpos : 0 < K := by positivity
  refine ⟨(K + 1) / K, holeFillingExponent K, by positivity, holeFillingExponent_pos hKpos, ?_⟩
  intro mu _ Omega a u x₀ r R h ha hu hr hrR hball
  exact hdecay h ha hu hr hrR hball

end AnnularPoincareAndHoleFilling

/-! ### 3. Moser's logarithmic Caccioppoli-to-BMO oscillation estimate -/

section LogarithmicBMO

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Moser's logarithmic Caccioppoli-to-BMO oscillation bound.** There exists a dimensional
constant `C > 0` such that for every additive Haar measure `μ`, every uniformly elliptic
measurable coefficient field `a` (`0 < λ ≤ Λ`), and every weak supersolution `u ∈ H¹(Ω)` of
`-div(a ∇u) ≥ 0` with `u ≥ m > 0` almost everywhere on `B(x₀, 2 R) ⊆ Ω`, the mean oscillation of
`log u` on `B(x₀, R)` satisfies

`⨍_{B(x₀, R)} |log u - (log u)_{B(x₀, R)}| ≤ C * (Λ / λ)`

and equivalently in `ℝ≥0∞`,

`⨍⁻_{B(x₀, R)} ‖log u - (log u)_{B(x₀, R)}‖ₑ ≤ ENNReal.ofReal (C * (Λ / λ))`. -/
theorem logarithmicCaccioppoli_bmo_oscillation_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
      {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {lam Lam : ℝ} {u : TauCeti.W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {R m : ℝ},
      TauCeti.PDE.UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ v : TauCeti.W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) →
          0 ≤ TauCeti.PDE.energyFormH1 a 0 0 u (v : TauCeti.W1p mu Omega 2)) →
      0 < R → ball x₀ (2 * R) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → 0 < m →
      (∀ᵐ x ∂mu.restrict (ball x₀ (2 * R)), m ≤ TauCeti.W1p.value u x) →
      (⨍ x in ball x₀ R,
          |Real.log (TauCeti.W1p.value u x) -
            ⨍ y in ball x₀ R, Real.log (TauCeti.W1p.value u y) ∂mu| ∂mu ≤
        C * (Lam / lam)) ∧
      (⨍⁻ x in ball x₀ R,
          ‖Real.log (TauCeti.W1p.value u x) -
            ⨍ y in ball x₀ R, Real.log (TauCeti.W1p.value u y) ∂mu‖ₑ ∂mu ≤
        ENNReal.ofReal (C * (Lam / lam))) := by
  obtain ⟨C₂, hC₂pos, hL2⟩ :=
    TauCeti.PDE.exists_setIntegral_ball_log_sub_setAverage_sq_le (ι := ι)
  refine ⟨Real.sqrt C₂, Real.sqrt_pos.2 hC₂pos, ?_⟩
  intro mu _ Omega a lam Lam u x₀ R m h ha hu hR hball hm hum
  have hlam : 0 < lam := h.pos
  have hLam : 0 ≤ Lam := h.upper_nonneg
  have hsq := hL2 h ha hu hR hball hm hum
  let B : Set (EuclideanSpace ℝ ι) := ball x₀ R
  let g : EuclideanSpace ℝ ι → ℝ := fun x =>
    Real.log (TauCeti.W1p.value u x) - ⨍ y in B, Real.log (TauCeti.W1p.value u y) ∂mu
  have hmuB_pos : 0 < mu.real B :=
    ENNReal.toReal_pos (measure_ball_pos mu x₀ hR).ne' measure_ball_lt_top.ne
  have hmuB_top : mu B ≠ ⊤ := measure_ball_lt_top.ne
  have : IsFiniteMeasure (mu.restrict B) := isFiniteMeasure_restrict.2 hmuB_top
  have hballR : B ⊆ (Omega : Set (EuclideanSpace ℝ ι)) :=
    (ball_subset_ball (by linarith)).trans hball
  have humR : ∀ᵐ x ∂mu.restrict B, m ≤ TauCeti.W1p.value u x :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) hum
  have hlog_memLp : MemLp (fun x => Real.log (TauCeti.W1p.value u x)) 2 (mu.restrict B) := by
    let U : Opens (EuclideanSpace ℝ ι) := ⟨B, isOpen_ball⟩
    have hU : U ≤ Omega := hballR
    obtain ⟨w, hwv, -⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_log
      (Omega := U) (p := 2) (by norm_num) hm (u := TauCeti.W1p.restrictL hU u) (by
        filter_upwards [TauCeti.W1p.value_restrictL_ae hU u, humR] with x hx hmx; rwa [hx])
    have heq : (fun x => Real.log (TauCeti.W1p.value u x)) =ᵐ[mu.restrict B]
        ⇑(TauCeti.W1p.value w) := by
      filter_upwards [hwv, TauCeti.W1p.value_restrictL_ae hU u] with x h1 h2; rw [h1, h2]
    exact (Lp.memLp (TauCeti.W1p.value w)).ae_eq heq.symm
  have hg_memLp : MemLp g 2 (mu.restrict B) := hlog_memLp.sub (memLp_const _)
  have hg_abs_int : IntegrableOn (fun x => |g x|) B mu :=
    (hg_memLp.integrable one_le_two).abs
  have hg_sq_int : IntegrableOn (fun x => g x ^ 2) B mu := hg_memLp.integrable_sq
  set M₁ : ℝ := ⨍ x in B, |g x| ∂mu
  have hM₁_eq : M₁ = (mu.real B)⁻¹ * ∫ x in B, |g x| ∂mu := by
    simp only [M₁, setAverage_eq, smul_eq_mul]
  have hM₁_nonneg : 0 ≤ M₁ := by
    rw [hM₁_eq]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun _ => abs_nonneg _)
  have hcs : M₁ ^ 2 ≤ ⨍ x in B, g x ^ 2 ∂mu := by
    have hvar : 0 ≤ ∫ x in B, (|g x| - M₁) ^ 2 ∂mu := integral_nonneg fun _ => sq_nonneg _
    have hexp : ∫ x in B, (|g x| - M₁) ^ 2 ∂mu =
        (∫ x in B, g x ^ 2 ∂mu) - 2 * M₁ * (∫ x in B, |g x| ∂mu) + mu.real B * M₁ ^ 2 := by
      have hsub_eq : ∀ x, (|g x| - M₁) ^ 2 = g x ^ 2 - 2 * M₁ * |g x| + M₁ ^ 2 := fun x => by
        rw [sub_sq, sq_abs]; ring
      have hsub_int : IntegrableOn (fun x => g x ^ 2 - 2 * M₁ * |g x|) B mu :=
        hg_sq_int.sub (hg_abs_int.const_mul (2 * M₁))
      simp_rw [hsub_eq]
      rw [integral_add hsub_int (integrableOn_const (hs := hmuB_top)),
        integral_sub hg_sq_int (hg_abs_int.const_mul (2 * M₁)),
        integral_const_mul, setIntegral_const, smul_eq_mul]
    have hM₁_int : ∫ x in B, |g x| ∂mu = mu.real B * M₁ := by
      rw [hM₁_eq]; field_simp [hmuB_pos.ne']
    rw [hexp, hM₁_int] at hvar
    have hdiv : M₁ ^ 2 ≤ (mu.real B)⁻¹ * ∫ x in B, g x ^ 2 ∂mu := by
      rw [inv_mul_eq_div, le_div_iff₀ hmuB_pos]; nlinarith
    rwa [setAverage_eq, smul_eq_mul]
  have hL2_avg : ⨍ x in B, g x ^ 2 ∂mu ≤ C₂ * (Lam / lam) ^ 2 := by
    rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hmuB_pos]
    calc ∫ x in B, g x ^ 2 ∂mu ≤ C₂ * (Lam / lam) ^ 2 * mu.real B := hsq
      _ = mu.real B * (C₂ * (Lam / lam) ^ 2) := by ring
  have hreal_bound : M₁ ≤ Real.sqrt C₂ * (Lam / lam) := by
    calc M₁ = Real.sqrt (M₁ ^ 2) := (Real.sqrt_sq hM₁_nonneg).symm
      _ ≤ Real.sqrt (C₂ * (Lam / lam) ^ 2) := Real.sqrt_le_sqrt (hcs.trans hL2_avg)
      _ = Real.sqrt C₂ * (Lam / lam) := by
          rw [Real.sqrt_mul hC₂pos.le, Real.sqrt_sq (by positivity)]
  refine ⟨hreal_bound, ?_⟩
  have hlavg_eq : ⨍⁻ x in B, ‖g x‖ₑ ∂mu = ENNReal.ofReal M₁ := by
    rw [setLAverage_eq, hM₁_eq, ENNReal.ofReal_mul (by positivity)]
    have hlint : ∫⁻ x in B, ‖g x‖ₑ ∂mu = ENNReal.ofReal (∫ x in B, |g x| ∂mu) := by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hg_memLp.integrable one_le_two)]
      simp_rw [Real.norm_eq_abs]
    rw [hlint, ENNReal.ofReal_inv_of_pos hmuB_pos, Measure.real,
      ENNReal.ofReal_toReal hmuB_top, div_eq_mul_inv, mul_comm]
  rw [hlavg_eq]
  exact ENNReal.ofReal_le_ofReal hreal_bound

/-- **Global BMO membership of `log u` for an entire positive local `H¹` weak supersolution.**
If `u : ℝⁿ → ℝ` satisfies `u ≥ m > 0` almost everywhere on `ℝⁿ` and on every ball `B(0, R)`
(`R > 0`) agrees almost everywhere with a local weak supersolution `uR ∈ H¹(B(0, R))` of
`-div(a ∇uR) ≥ 0`, then `x ↦ Real.log (u x)` lies in `TauCeti.MemBMO` with `bmoSeminorm` bounded
by `ENNReal.ofReal (C * (Λ / λ))`. -/
theorem logarithmicCaccioppoli_memBMO_entire :
    ∃ C : ℝ, 0 < C ∧ ∀ {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
      {u : EuclideanSpace ℝ ι → ℝ} {m : ℝ},
      TauCeti.PDE.UniformlyEllipticOn (Set.univ : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a mu →
      0 < m →
      (∀ᵐ x ∂mu, m ≤ u x) →
      (∀ R : ℝ, 0 < R →
        ∃ uR : TauCeti.W1p mu (⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) 2,
          (∀ᵐ x ∂mu.restrict (ball 0 R), TauCeti.W1p.value uR x = u x) ∧
          ∀ v : TauCeti.W1p0 mu (⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) 2,
            (∀ᵐ x ∂mu.restrict (ball 0 R),
              0 ≤ TauCeti.W1p.value (v : TauCeti.W1p mu ⟨ball 0 R, isOpen_ball⟩ 2) x) →
            0 ≤ TauCeti.PDE.energyFormH1 a 0 0 uR (v : TauCeti.W1p mu _ 2)) →
      TauCeti.bmoSeminorm (fun x => Real.log (u x)) mu ≤
        ENNReal.ofReal (C * (Lam / lam)) ∧
      TauCeti.MemBMO (fun x => Real.log (u x)) mu := by
  obtain ⟨C, hCpos, hbmo⟩ := logarithmicCaccioppoli_bmo_oscillation_le (ι := ι)
  refine ⟨C, hCpos, ?_⟩
  intro mu _ a lam Lam u m h ha hm hum hloc
  have hsem : TauCeti.bmoSeminorm (fun x => Real.log (u x)) mu ≤
      ENNReal.ofReal (C * (Lam / lam)) := by
    refine TauCeti.bmoSeminorm_le fun x₀ R => ?_
    rcases le_or_gt R 0 with hR | hR
    · rw [Metric.ball_eq_empty.2 hR, setLAverage_eq]; simp
    · let S : ℝ := ‖x₀‖ + 2 * R + 1
      let ΩS : Opens (EuclideanSpace ℝ ι) := ⟨ball 0 S, isOpen_ball⟩
      have h2R_sub : ball x₀ (2 * R) ⊆ (ΩS : Set (EuclideanSpace ℝ ι)) := fun y hy => by
        change y ∈ ball 0 S; rw [mem_ball] at hy ⊢
        calc dist y 0 ≤ dist y x₀ + dist x₀ 0 := dist_triangle y x₀ 0
          _ < 2 * R + ‖x₀‖ := by rw [dist_zero_right]; linarith
          _ < S := by simp [S]; linarith
      have hR_sub : ball x₀ R ⊆ (ΩS : Set (EuclideanSpace ℝ ι)) :=
        (ball_subset_ball (by linarith)).trans h2R_sub
      obtain ⟨uS, huS_ae, huS_super⟩ := hloc S (by positivity)
      have hbound := (hbmo (Omega := ΩS) (h.mono_set (subset_univ _))
        (ha.mono_measure Measure.restrict_le_self) huS_super hR h2R_sub hm (by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset h2R_sub huS_ae,
            ae_restrict_of_ae hum] with y h1 h2; rwa [h1])).2
      have hlog_ae : (fun y => Real.log (TauCeti.W1p.value uS y)) =ᵐ[mu.restrict (ball x₀ R)]
          (fun y => Real.log (u y)) :=
        (ae_restrict_of_ae_restrict_of_subset hR_sub huS_ae).mono fun y hy => by dsimp only; rw [hy]
      have hlavg_eq :
          ⨍⁻ y in ball x₀ R, ‖Real.log (u y) - ⨍ z in ball x₀ R, Real.log (u z) ∂mu‖ₑ ∂mu =
          ⨍⁻ y in ball x₀ R, ‖Real.log (TauCeti.W1p.value uS y) -
            ⨍ z in ball x₀ R, Real.log (TauCeti.W1p.value uS z) ∂mu‖ₑ ∂mu := by
        rw [setLAverage_eq, setLAverage_eq, setAverage_eq, setAverage_eq,
          integral_congr_ae hlog_ae]
        congr 1; exact lintegral_congr_ae (hlog_ae.mono fun y hy => by dsimp only at hy ⊢; rw [hy])
      rw [hlavg_eq]; exact hbound
  refine ⟨hsem, TauCeti.memBMO_iff.2 ⟨?_, hsem.trans_lt ENNReal.ofReal_lt_top⟩⟩
  intro x
  let S : ℝ := ‖x‖ + 2
  let ΩS : Opens (EuclideanSpace ℝ ι) := ⟨ball 0 S, isOpen_ball⟩
  let U : Opens (EuclideanSpace ℝ ι) := ⟨ball x 1, isOpen_ball⟩
  have hU_sub : U ≤ ΩS := fun y hy => by
    change y ∈ ball x 1 at hy; change y ∈ ball 0 S; rw [mem_ball] at hy ⊢
    calc dist y 0 ≤ dist y x + dist x 0 := dist_triangle y x 0
      _ < 1 + ‖x‖ := by rw [dist_zero_right]; linarith
      _ < S := by simp [S]; linarith
  obtain ⟨uS, huS_ae, -⟩ := hloc S (by positivity)
  have : IsFiniteMeasure (mu.restrict (ball x 1)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨w, hwv, -⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_log (p := 2) (by norm_num) hm
    (u := TauCeti.W1p.restrictL hU_sub uS) (by
      filter_upwards [TauCeti.W1p.value_restrictL_ae hU_sub uS,
        ae_restrict_of_ae_restrict_of_subset hU_sub huS_ae,
        ae_restrict_of_ae hum] with y h1 h2 h3; rwa [h1, h2])
  have heq : (fun y => Real.log (u y)) =ᵐ[mu.restrict (ball x 1)] ⇑(TauCeti.W1p.value w) := by
    filter_upwards [hwv, TauCeti.W1p.value_restrictL_ae hU_sub uS,
      ae_restrict_of_ae_restrict_of_subset hU_sub huS_ae] with y h1 h2 h3; rw [h1, h2, h3]
  exact ⟨ball x 1, isOpen_ball.mem_nhds (mem_ball_self one_pos),
    ((Lp.memLp (TauCeti.W1p.value w)).ae_eq heq.symm).integrable one_le_two⟩

end LogarithmicBMO

/-! ### 4. Caccioppoli Liouville constancy theorems -/

section Liouville

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Caccioppoli Liouville theorem for finite-energy entire solutions (all dimensions).** Every
entire `u ∈ H¹(ℝⁿ)` solving `-div(a ∇u) = 0` on `Ω = ⊤` for a uniformly elliptic measurable
coefficient field `a` is almost everywhere constant (and has vanishing weak gradient). -/
theorem caccioppoli_liouville_global_w1p
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    {u : TauCeti.W1p mu ⊤ 2}
    (h : TauCeti.PDE.UniformlyEllipticOn (Set.univ : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a mu)
    (hu : ∀ v : TauCeti.W1p0 mu ⊤ 2,
      TauCeti.PDE.energyFormH1 a 0 0 u (v : TauCeti.W1p mu ⊤ 2) = 0) :
    TauCeti.W1p.gradient u = 0 ∧ ∃ c : ℝ, ∀ᵐ x ∂mu, TauCeti.W1p.value u x = c := by
  obtain ⟨C, hCpos, hcacc⟩ :=
    TauCeti.PDE.exists_setIntegral_ball_norm_gradient_sq_le_divergence (ι := ι)
  have hval_int : Integrable (fun x => TauCeti.W1p.value u x ^ 2) mu := by
    simpa using (Lp.memLp (TauCeti.W1p.value u)).integrable_sq
  have hgrad_int : Integrable (fun x => ‖TauCeti.W1p.gradient u x‖ ^ 2) mu := by
    simpa using (Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq
  set E_val : ℝ := ∫ x, TauCeti.W1p.value u x ^ 2 ∂mu
  have hball_zero' : ∀ r : ℝ, 0 < r →
      ∫ x in ball (0 : EuclideanSpace ℝ ι) r, ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂mu = 0 := by
    intro r _
    refine le_antisymm ?_ (integral_nonneg fun _ => sq_nonneg _)
    have htend : Tendsto (fun R : ℝ =>
        2 * ((2 * Lam / lam) ^ 2 + 1) * (C / (R - r)) ^ 2 * E_val) atTop (𝓝 0) := by
      have h2 : Tendsto (fun R : ℝ => C / (R - r)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (-r) tendsto_id)
      simpa using ((h2.pow 2).const_mul (2 * ((2 * Lam / lam) ^ 2 + 1))).mul_const E_val
    refine ge_of_tendsto htend ?_
    filter_upwards [eventually_gt_atTop r] with R hR
    have h1 := hcacc (mu := mu) (Omega := ⊤) (a := a) (F := 0) (u := u) (x₀ := 0)
      (by simpa using h) (by simpa using ha) MemLp.zero
      (fun v => by simpa using hu v) hR (subset_univ _)
    simp only [Pi.zero_apply, norm_zero, zero_pow (by norm_num : 2 ≠ 0), integral_zero,
      mul_zero, add_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hval_int (.of_forall fun _ => sq_nonneg _)) (by positivity))
  have hgrad_ae : ∀ᵐ x ∂mu, TauCeti.W1p.gradient u x = 0 := by
    have hcount : ∀ᵐ x ∂mu, ∀ k : ℕ,
        x ∈ ball (0 : EuclideanSpace ℝ ι) (k + 1) → TauCeti.W1p.gradient u x = 0 := by
      rw [ae_all_iff]; intro k
      have h0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
        hgrad_int.integrableOn).1 (hball_zero' (k + 1) (by positivity))
      exact (ae_restrict_iff' measurableSet_ball).1
        (h0.mono fun x hx => norm_eq_zero.1 (sq_eq_zero_iff.1 hx))
    filter_upwards [hcount] with x hx
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact hx k (by rw [mem_ball_zero_iff]; linarith)
  have hgrad0 : TauCeti.W1p.gradient u = 0 := by
    apply Lp.ext
    filter_upwards [show ∀ᵐ x ∂mu.restrict ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set _),
        TauCeti.W1p.gradient u x = 0 by simpa using hgrad_ae,
      Lp.coeFn_zero (EuclideanSpace ℝ ι) 2
        (mu.restrict ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set _))] with x hx h0
    rw [hx, h0]; rfl
  obtain ⟨c, hc⟩ := TauCeti.W1p.exists_value_ae_eq_const_of_gradient_eq_zero
    (Omega := ⊤) isPreconnected_univ hgrad0
  exact ⟨hgrad0, c, by simpa using hc⟩

/-- **Caccioppoli's capacity-zero Liouville constancy theorem for bounded entire weak solutions
in `ℝ²`.** Let `a` be uniformly elliptic and measurable on `ℝ²` (`0 < λ ≤ Λ`), and let
`u : ℝ² → ℝ` be an essentially bounded function (`|u| ≤ M` a.e.) that is a local `H¹` weak
solution of `-div(a ∇u) = 0` on every ball `B(0, R)`. Combining Caccioppoli's energy bound
(which yields uniformly bounded Dirichlet energy on `B(0, R)` in dimension `2`) with Widman's
power-law Morrey decay sends the energy on every fixed ball `B(0, r)` to `0` as `R → ∞`,
forcing `u` to be almost everywhere constant on `ℝ²`. -/
theorem caccioppoli_liouville_bounded_entire
    {mu : Measure (EuclideanSpace ℝ (Fin 2))} [mu.IsAddHaarMeasure]
    {a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ} {lam Lam M : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : TauCeti.PDE.UniformlyEllipticOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) a lam Lam)
    (ha : AEStronglyMeasurable a mu)
    (hM : ∀ᵐ x ∂mu, |u x| ≤ M)
    (hloc : ∀ R : ℝ, 0 < R →
      ∃ uR : TauCeti.W1p mu (⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 2))) 2,
        (∀ᵐ x ∂mu.restrict (ball 0 R), TauCeti.W1p.value uR x = u x) ∧
        ∀ v : TauCeti.W1p0 mu (⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 2))) 2,
          TauCeti.PDE.energyFormH1 a 0 0 uR (v : TauCeti.W1p mu _ 2) = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂mu, u x = c := by
  have hlam : 0 < lam := h.pos
  obtain ⟨C_cacc, hCcacc_pos, hcacc⟩ :=
    TauCeti.PDE.exists_setIntegral_ball_norm_gradient_sq_le_divergence (ι := Fin 2)
  obtain ⟨C₀, α, hC₀pos, hαpos, hmorrey⟩ := caccioppoli_interior_morreyDecay_2d lam Lam
  have hM_nonneg : 0 ≤ M := by
    have hpos : mu Set.univ ≠ 0 := fun h0 =>
      (measure_ball_pos mu (0 : EuclideanSpace ℝ (Fin 2)) one_pos).ne'
        (le_antisymm (h0 ▸ measure_mono (subset_univ _)) bot_le)
    have hex : ∃ x, |u x| ≤ M := by
      by_contra hall
      push Not at hall
      have : ∀ᵐ x ∂mu, False := hM.mono fun x hx => not_lt.2 hx (hall x)
      exact hpos (ae_iff.1 this ▸ by simp)
    obtain ⟨x, hx⟩ := hex
    exact (abs_nonneg _).trans hx
  -- For every radius `r > 0`, `u` agrees a.e. on `B(0, r)` with its average `⨍_{B(0, r)} u`.
  have hball_const : ∀ r : ℝ, 0 < r →
      ∀ᵐ x ∂mu.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) r),
        u x = ⨍ y in ball (0 : EuclideanSpace ℝ (Fin 2)) r, u y ∂mu := by
    intro r hr
    set mr : ℝ := ⨍ y in ball (0 : EuclideanSpace ℝ (Fin 2)) r, u y ∂mu
    -- Show `∫_{B(0, r)} (u - mr)² = 0` by sending `R → ∞`.
    have hvar_zero : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) r, (u x - mr) ^ 2 ∂mu = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ => sq_nonneg _)
      set K_unif : ℝ := (2 ^ (2 + 1) * r) ^ 2 * C₀ *
        (2 * ((2 * Lam / lam) ^ 2 + 1) * C_cacc ^ 2 * (4 * mu.real (ball 0 1) * M ^ 2))
      have htend : Tendsto (fun R : ℝ => K_unif * (r / R) ^ (2 * α)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun R : ℝ => r / R) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have h2 : Tendsto (fun R : ℝ => (r / R) ^ (2 * α)) atTop (𝓝 0) := by
          have h0 : ((0 : ℝ) ^ (2 * α)) = 0 := Real.zero_rpow (by positivity)
          rw [← h0]
          exact (Real.continuous_rpow_const
            (by positivity : 0 ≤ 2 * α)).continuousAt.tendsto.comp h1
        simpa using h2.const_mul K_unif
      refine ge_of_tendsto htend ?_
      filter_upwards [eventually_gt_atTop r] with R hR
      have hRpos : 0 < R := lt_trans hr hR
      let B2R : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 (2 * R), isOpen_ball⟩
      obtain ⟨u2R, hu2R_ae, hu2R_sol⟩ := hloc (2 * R) (by positivity)
      have hsub_r : ball (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ (B2R : Set _) :=
        ball_subset_ball (by linarith)
      have hsub_R : ball (0 : EuclideanSpace ℝ (Fin 2)) R ⊆ (B2R : Set _) :=
        ball_subset_ball (by linarith)
      have hP := TauCeti.W1p.setIntegral_value_sub_setAverage_sq_le_of_ball_subset hsub_r u2R
      have hfr2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
      rw [hfr2] at hP
      have hu_ae_r : ∀ᵐ x ∂mu.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) r),
          TauCeti.W1p.value u2R x = u x :=
        ae_restrict_of_ae_restrict_of_subset hsub_r hu2R_ae
      have hmr_eq :
          ⨍ y in ball (0 : EuclideanSpace ℝ (Fin 2)) r, TauCeti.W1p.value u2R y ∂mu = mr :=
        average_congr hu_ae_r
      have hvar_eq : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) r, (u x - mr) ^ 2 ∂mu =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) r,
            (TauCeti.W1p.value u2R x -
              ⨍ y in ball (0 : EuclideanSpace ℝ (Fin 2)) r,
                TauCeti.W1p.value u2R y ∂mu) ^ 2 ∂mu := by
        rw [hmr_eq]
        refine integral_congr_ae ?_
        filter_upwards [hu_ae_r] with x hx; rw [hx]
      have hdec := hmorrey (h.mono_set (subset_univ _))
        (ha.mono_measure Measure.restrict_le_self) hu2R_sol hr hR.le hsub_R
      have hc := hcacc (mu := mu) (Omega := B2R) (a := a) (F := 0) (u := u2R) (x₀ := 0)
        (r := R) (R := 2 * R) (h.mono_set (subset_univ _))
        (ha.mono_measure Measure.restrict_le_self) MemLp.zero
        (fun v => by simpa using hu2R_sol v) (by linarith) subset_rfl
      simp only [Pi.zero_apply, norm_zero, zero_pow (by norm_num : 2 ≠ 0), integral_zero,
        mul_zero, add_zero] at hc
      have h2RR : 2 * R - R = R := by ring
      rw [h2RR] at hc
      have hL2_u2R : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R),
          TauCeti.W1p.value u2R x ^ 2 ∂mu ≤
          4 * R ^ 2 * mu.real (ball 0 1) * M ^ 2 := by
        have hvol2R : mu.real (ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R)) =
            4 * R ^ 2 * mu.real (ball 0 1) := by
          have hv := mu.addHaar_real_ball_of_pos (0 : EuclideanSpace ℝ (Fin 2))
            (by positivity : 0 < 2 * R)
          rw [hfr2] at hv
          linarith [hv, (by ring : (2 * R) ^ 2 = 4 * R ^ 2)]
        have hpt : ∀ᵐ x ∂mu.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R)),
            TauCeti.W1p.value u2R x ^ 2 ≤ M ^ 2 := by
          filter_upwards [hu2R_ae, ae_restrict_of_ae hM] with x hx1 hx2
          rw [hx1, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx2 2
        calc ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R),
              TauCeti.W1p.value u2R x ^ 2 ∂mu
            ≤ ∫ _ in ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R), M ^ 2 ∂mu :=
              integral_mono_ae (Lp.memLp (TauCeti.W1p.value u2R)).integrable_sq
                (integrableOn_const (hs := measure_ball_lt_top.ne)) hpt
          _ = mu.real (ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R)) * M ^ 2 := by
              rw [setIntegral_const, smul_eq_mul]
          _ = 4 * R ^ 2 * mu.real (ball 0 1) * M ^ 2 := by rw [hvol2R]
      have hER : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) R,
          ‖TauCeti.W1p.gradient u2R x‖ ^ 2 ∂mu ≤
          2 * ((2 * Lam / lam) ^ 2 + 1) * C_cacc ^ 2 * (4 * mu.real (ball 0 1) * M ^ 2) := by
        calc ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) R,
              ‖TauCeti.W1p.gradient u2R x‖ ^ 2 ∂mu
            ≤ 2 * ((2 * Lam / lam) ^ 2 + 1) * (C_cacc / R) ^ 2 *
                (4 * R ^ 2 * mu.real (ball 0 1) * M ^ 2) :=
              hc.trans (mul_le_mul_of_nonneg_left hL2_u2R (by positivity))
          _ = 2 * ((2 * Lam / lam) ^ 2 + 1) * C_cacc ^ 2 * (4 * mu.real (ball 0 1) * M ^ 2) := by
              field_simp [hRpos.ne']
      calc ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) r, (u x - mr) ^ 2 ∂mu
          = ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) r,
              (TauCeti.W1p.value u2R x -
                ⨍ y in ball (0 : EuclideanSpace ℝ (Fin 2)) r,
                  TauCeti.W1p.value u2R y ∂mu) ^ 2 ∂mu := hvar_eq
        _ ≤ (2 ^ (2 + 1) * r) ^ 2 *
              ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) r,
                ‖TauCeti.W1p.gradient u2R x‖ ^ 2 ∂mu := hP
        _ ≤ (2 ^ (2 + 1) * r) ^ 2 *
              (C₀ * (r / R) ^ (2 * α) *
                ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) R,
                  ‖TauCeti.W1p.gradient u2R x‖ ^ 2 ∂mu) :=
            mul_le_mul_of_nonneg_left hdec (by positivity)
        _ ≤ (2 ^ (2 + 1) * r) ^ 2 *
              (C₀ * (r / R) ^ (2 * α) *
                (2 * ((2 * Lam / lam) ^ 2 + 1) * C_cacc ^ 2 *
                  (4 * mu.real (ball 0 1) * M ^ 2))) := by
            gcongr
        _ = K_unif * (r / R) ^ (2 * α) := by simp only [K_unif]; ring
    -- Conclude `(u x - mr)² = 0` a.e. on `B(0, r)`.
    obtain ⟨ur, hur_ae, -⟩ := hloc r hr
    have hu_sq_int : IntegrableOn (fun x => (u x - mr) ^ 2) (ball 0 r) mu := by
      have : IsFiniteMeasure (mu.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) r)) :=
        isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
      have h1 : MemLp u 2 (mu.restrict (ball 0 r)) :=
        (Lp.memLp (TauCeti.W1p.value ur)).ae_eq hur_ae
      exact (h1.sub (memLp_const mr)).integrable_sq
    have h0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hu_sq_int).1 hvar_zero
    filter_upwards [h0] with x hx
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 hx)
  -- Stitch all balls `B(0, k + 1)` together to a single global constant `c = ⨍_{B(0, 1)} u`.
  set c : ℝ := ⨍ y in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, u y ∂mu
  refine ⟨c, ?_⟩
  have hball_eq_c : ∀ k : ℕ,
      ∀ᵐ x ∂mu.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) (k + 1)), u x = c := by
    intro k
    have hk := hball_const (k + 1) (by positivity)
    have h1 := hball_const 1 one_pos
    have hsub : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ ball 0 (k + 1) :=
      ball_subset_ball (by linarith)
    have hboth : ∀ᵐ x ∂mu.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
        ⨍ y in ball (0 : EuclideanSpace ℝ (Fin 2)) (k + 1), u y ∂mu = c := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hk, h1] with x hxk hx1
      exact hxk.symm.trans hx1
    have hmc : ⨍ y in ball (0 : EuclideanSpace ℝ (Fin 2)) (k + 1), u y ∂mu = c := by
      by_contra hne
      have hpos : mu (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ 0 :=
        (measure_ball_pos mu 0 one_pos).ne'
      have hfalse : ∀ᵐ _ ∂mu.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1), False :=
        hboth.mono fun _ h => hne h
      exact hpos (by simpa [ae_iff] using hfalse)
    rwa [hmc] at hk
  have hcount : ∀ᵐ x ∂mu, ∀ k : ℕ,
      x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (k + 1) → u x = c := by
    rw [ae_all_iff]
    intro k
    exact (ae_restrict_iff' measurableSet_ball).1 (hball_eq_c k)
  filter_upwards [hcount] with x hx
  obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
  exact hx k (by rw [mem_ball_zero_iff]; linarith)

end Liouville

/-! ### 5. Non-vacuity witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for `holeFillingFactor` and `holeFillingExponent` at `K = 1`. -/
theorem witness_holeFilling_K_one :
    holeFillingFactor 1 = 1 / 2 ∧ holeFillingExponent 1 = 1 / 2 ∧
    0 < holeFillingFactor 1 ∧ holeFillingFactor 1 < 1 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  refine ⟨by rw [holeFillingFactor_def]; norm_num, ?_, holeFillingFactor_pos one_pos,
    holeFillingFactor_lt_one zero_le_one⟩
  rw [holeFillingExponent_def, show ((1 : ℝ) + 1) / 1 = 2 by norm_num]; field_simp

/-- Concrete non-vacuity witness for `caccioppoli_liouville_bounded_entire`: the nonzero constant
function `u ≡ 5` on `ℝ²` satisfies all hypotheses with identity coefficients `a ≡ I` and `M = 5`,
demonstrating that the theorem's hypotheses are jointly satisfiable by nontrivial functions. -/
theorem witness_caccioppoli_liouville_bounded_entire :
    let a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ => 5
    TauCeti.PDE.UniformlyEllipticOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) a 1 1 ∧
    AEStronglyMeasurable a (volume : Measure (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), |u x| ≤ (5 : ℝ)) ∧
    (∀ R : ℝ, 0 < R →
      ∃ uR : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin 2)))
          (⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 2))) 2,
        (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (ball 0 R),
          TauCeti.W1p.value uR x = u x) ∧
        ∀ v : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 2)))
            (⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 2))) 2,
          TauCeti.PDE.energyFormH1 a 0 0 uR (v : TauCeti.W1p volume _ 2) = 0) := by
  refine ⟨TauCeti.PDE.uniformlyEllipticOn_const_one_one Set.univ,
    aestronglyMeasurable_const, Eventually.of_forall fun _ => by norm_num, fun R _ => ?_⟩
  let B : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 R, isOpen_ball⟩
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (B : Set _)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  refine ⟨(0 : TauCeti.W1p volume B 2) + TauCeti.W1p.const (5 : ℝ), ?_, fun v => ?_⟩
  · filter_upwards [TauCeti.W1p.value_add_const_ae (0 : TauCeti.W1p volume B 2) (5 : ℝ),
      Lp.coeFn_zero ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (B : Set _))]
      with x h1 h0
    have hval0 : TauCeti.W1p.value (0 : TauCeti.W1p volume B 2) = 0 := by simp
    rw [h1, hval0, h0]; simp
  · rw [TauCeti.PDE.energyFormH1_add_const_left, TauCeti.PDE.energyFormH1_zero_left]

/-- Concrete positive-dimension non-vacuity witness for `logarithmicCaccioppoli_memBMO_entire`
on `ℝ²`: `u ≡ 5 ≥ 1 > 0` with `a ≡ I` satisfies all hypotheses jointly. -/
theorem witness_logarithmicCaccioppoli_memBMO_entire :
    let a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ => 5
    TauCeti.PDE.UniformlyEllipticOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) a 1 1 ∧
    AEStronglyMeasurable a (volume : Measure (EuclideanSpace ℝ (Fin 2))) ∧
    (0 : ℝ) < 1 ∧ (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), (1 : ℝ) ≤ u x) ∧
    (∀ R : ℝ, 0 < R →
      ∃ uR : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin 2)))
          (⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 2))) 2,
        (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (ball 0 R),
          TauCeti.W1p.value uR x = u x) ∧
        ∀ v : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 2)))
            (⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 2))) 2,
          (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (ball 0 R),
            0 ≤ TauCeti.W1p.value (v : TauCeti.W1p volume
              (⟨ball (0 : EuclideanSpace ℝ (Fin 2)) R, isOpen_ball⟩ : Opens _) 2) x) →
          0 ≤ TauCeti.PDE.energyFormH1 a 0 0 uR (v : TauCeti.W1p volume _ 2)) := by
  obtain ⟨hUE, ha, -, hloc⟩ := witness_caccioppoli_liouville_bounded_entire
  refine ⟨hUE, ha, one_pos, Eventually.of_forall fun _ => by norm_num, fun R hR => ?_⟩
  obtain ⟨uR, hae, hsol⟩ := hloc R hR
  exact ⟨uR, hae, fun v _ => (hsol v).ge⟩

end Witnesses

end Analysis.EllipticGreenInterop
