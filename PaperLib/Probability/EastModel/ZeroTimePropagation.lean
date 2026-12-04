module

public import PaperLib.Probability.EastModel.BoundaryContraction

import Mathlib.MeasureTheory.Integral.Prod

/-!
# One-Dimensional Coordinate-Segment Zero-Occupation Propagation for the East Model

Proves the Chleboun–Faggionato–Martinelli (2015, Lemma 4.9) one-dimensional coordinate-segment
zero-occupation propagation bound for the East model on $\mathbb{Z}^d$, with universal constants
`eastZeroPropDelta p ∈ (0, 1)` and `eastZeroPropRate p > 0` depending solely on the density
parameter `p ∈ (0, 1)` (independent of dimension `d`, target site `y`, coordinate `i`, initial
configuration `η`, and time horizon `t`).

## Main declarations

* `ProbabilityTheory.eastZeroPropDelta`: universal propagation fraction `(1 - p) / 4 ∈ (0, 1)`.
* `ProbabilityTheory.eastZeroPropRate`: universal exponential decay rate
  `(1 - p)^2 * eastInfiniteGap p / 16 > 0`.
* `ProbabilityTheory.eastZeroPropTheta`: Feynman–Kac exponential tilt weight
  `(1 - p) * eastInfiniteGap p / 4 ≥ 0`.
* `ProbabilityTheory.rayleigh_eastBoundaryGenerator_add_vacInd`: Rayleigh quotient spectral lower
  bound for `-L + θ V` on `L^2(μ_p^Λ)`.
* `ProbabilityTheory.ae_eastCoordSegment_zeroOcc_le`: exterior-conditioned fiberwise a.e.
  coordinate-segment zero-occupation propagation bound (covering both `y i < 0` and `y i = 0`).
* `ProbabilityTheory.eastGraphicalMeasure_real_eastCoordPrefix_zeroOcc_le`: integrated
  threshold-level zero-occupation propagation bound under `eastGraphicalMeasure (Fin d → ℤ) p`.
-/

public section
noncomputable section

namespace ProbabilityTheory

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

/-! ### Universal propagation constants -/

section Constants

/-- Universal zero-occupation propagation fraction `δ(p) = (1 - p) / 4`. -/
@[expose] def eastZeroPropDelta (p : unitInterval) : ℝ := (1 - (p : ℝ)) / 4

theorem eastZeroPropDelta_def (p : unitInterval) :
    eastZeroPropDelta p = (1 - (p : ℝ)) / 4 := rfl

theorem eastZeroPropDelta_nonneg (p : unitInterval) : 0 ≤ eastZeroPropDelta p := by
  rw [eastZeroPropDelta_def]
  have hp : (p : ℝ) ≤ 1 := p.2.2
  linarith

theorem eastZeroPropDelta_pos {p : unitInterval} (hp1 : (p : ℝ) < 1) :
    0 < eastZeroPropDelta p := by
  rw [eastZeroPropDelta_def]
  linarith

theorem eastZeroPropDelta_lt_one (p : unitInterval) : eastZeroPropDelta p < 1 := by
  rw [eastZeroPropDelta_def]
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  linarith

@[simp] theorem eastZeroPropDelta_one : eastZeroPropDelta 1 = 0 := by
  simp [eastZeroPropDelta_def]

/-- Universal zero-occupation propagation decay rate `c(p) = (1 - p)^2 * eastInfiniteGap p / 16`. -/
@[expose] def eastZeroPropRate (p : unitInterval) : ℝ :=
  (1 - (p : ℝ)) ^ 2 * eastInfiniteGap p / 16

theorem eastZeroPropRate_def (p : unitInterval) :
    eastZeroPropRate p = (1 - (p : ℝ)) ^ 2 * eastInfiniteGap p / 16 := rfl

theorem eastZeroPropRate_nonneg (p : unitInterval) : 0 ≤ eastZeroPropRate p := by
  rw [eastZeroPropRate_def]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (eastInfiniteGap_nonneg p)) (by norm_num)

theorem eastZeroPropRate_pos {p : unitInterval} (hp1 : (p : ℝ) < 1) :
    0 < eastZeroPropRate p := by
  rw [eastZeroPropRate_def]
  exact div_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hp1)) (eastInfiniteGap_pos p hp1))
    (by norm_num)

@[simp] theorem eastZeroPropRate_one : eastZeroPropRate 1 = 0 := by
  simp [eastZeroPropRate_def]

end Constants

/-! ### Feynman–Kac Rayleigh quotient lower bound and multi-interval decay -/

section RayleighBound

variable {d : ℕ}

/-- Feynman–Kac exponential tilt weight `θ(p) = (1 - p) * eastInfiniteGap p / 4` used in the
coordinate-segment zero-occupation propagation bound. -/
@[expose] def eastZeroPropTheta (p : unitInterval) : ℝ := (1 - (p : ℝ)) * eastInfiniteGap p / 4

theorem eastZeroPropTheta_def (p : unitInterval) :
    eastZeroPropTheta p = (1 - (p : ℝ)) * eastInfiniteGap p / 4 := rfl

theorem eastZeroPropTheta_nonneg (p : unitInterval) : 0 ≤ eastZeroPropTheta p :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr p.2.2) (eastInfiniteGap_nonneg p)) (by norm_num)

@[simp] theorem eastZeroPropTheta_one : eastZeroPropTheta 1 = 0 := by
  simp [eastZeroPropTheta_def]

private theorem integral_vacInd_eval_bernoulliHom {V : Type*}
    (p : unitInterval) (target : V) :
    ∫ σ, vacInd (σ target) ∂bernoulliHomMeasure V p = 1 - (p : ℝ) := by
  have hmp : MeasurePreserving (fun σ : V → Bool ↦ σ target)
      (bernoulliHomMeasure V p) (bernoulliMeasure true false p) := by
    refine ⟨measurable_pi_apply target, ?_⟩
    rw [bernoulliHomMeasure_def]
    exact map_eval_bernoulliProdMeasure (fun _ ↦ p) target
  calc ∫ σ, vacInd (σ target) ∂bernoulliHomMeasure V p
      = ∫ b, vacInd b ∂(bernoulliHomMeasure V p).map (fun σ : V → Bool ↦ σ target) :=
        (integral_map hmp.measurable.aemeasurable
          (measurable_of_countable vacInd).aestronglyMeasurable).symm
    _ = ∫ b, vacInd b ∂bernoulliMeasure true false p := by rw [hmp.map_eq]
    _ = 1 - (p : ℝ) := by rw [integral_bernoulliMeasure]; simp [vacInd_true, vacInd_false]

/-- Rayleigh quotient spectral lower bound on $L^2(\mu_p^\Lambda)$ for the tilted boundary East
Hamiltonian `-L + θ V` with `θ = (1 - p) * eastInfiniteGap p / 4` and
`V σ = vacInd (σ target)`: whenever `ext₀ x₀ = false`, the bottom eigenvalue is at least
`2 * eastZeroPropRate p`, and it is always nonnegative. -/
theorem rayleigh_eastBoundaryGenerator_add_vacInd {Λ : Finset (Fin d → ℤ)}
    (par : ↥Λ → Option ↥Λ) (hpar_wf : WellFounded fun a b : ↥Λ ↦ par b = some a)
    {x₀ : Fin d → ℤ} (hx₀ : x₀ ∉ Λ)
    (hpar_some : ∀ (x u : ↥Λ), par x = some u → u.1 ∈ eastPredecessors x.1)
    (hpar_none : ∀ (x : ↥Λ), par x = none → x₀ ∈ eastPredecessors x.1)
    (ext₀ : (Fin d → ℤ) → Bool) (p : unitInterval) (target : ↥Λ) (v : (↥Λ → Bool) → ℝ) :
    (2 * eastZeroPropRate p * vacInd (ext₀ x₀)) * ∫ σ, v σ ^ 2 ∂bernoulliHomMeasure ↥Λ p ≤
      ∫ σ, v σ * (-eastBoundaryGenerator Λ ext₀ p v σ +
        (eastZeroPropTheta p * vacInd (σ target)) * v σ) ∂bernoulliHomMeasure ↥Λ p := by
  set μ := bernoulliHomMeasure ↥Λ p
  set q : ℝ := 1 - (p : ℝ)
  set lam : ℝ := eastInfiniteGap p
  set θ : ℝ := eastZeroPropTheta p
  have hq0 : 0 ≤ q := sub_nonneg.mpr p.2.2
  have hq1 : q ≤ 1 := by linarith [p.2.1]
  have hlam0 : 0 ≤ lam := eastInfiniteGap_nonneg p
  have hθ0 : 0 ≤ θ := eastZeroPropTheta_nonneg p
  cases hx₀_spin : ext₀ x₀ with
  | true =>
    simp only [vacInd_true, mul_zero, zero_mul]
    have hdir := integral_mul_neg_eastBoundaryGenerator_nonneg Λ ext₀ p v
    have hpot : 0 ≤ ∫ σ, v σ * ((θ * vacInd (σ target)) * v σ) ∂μ :=
      integral_nonneg fun σ ↦ by
        have hv : 0 ≤ θ * vacInd (σ target) := mul_nonneg hθ0 (vacInd_nonneg _)
        change 0 ≤ v σ * ((θ * vacInd (σ target)) * v σ)
        nlinarith [sq_nonneg (v σ)]
    have hsplit : ∫ σ, v σ * (-eastBoundaryGenerator Λ ext₀ p v σ +
          (θ * vacInd (σ target)) * v σ) ∂μ =
        (∫ σ, v σ * (-eastBoundaryGenerator Λ ext₀ p v σ) ∂μ) +
        ∫ σ, v σ * ((θ * vacInd (σ target)) * v σ) ∂μ := by
      simp_rw [mul_add]
      exact integral_add Integrable.of_finite Integrable.of_finite
    linarith
  | false =>
    rw [vacInd_false, mul_one]
    set m : ℝ := ∫ σ, v σ ∂μ
    let h₀ : (↥Λ → Bool) → ℝ := fun σ ↦ v σ - m
    have hv_sq : ∫ σ, v σ ^ 2 ∂μ = m ^ 2 + ∫ σ, h₀ σ ^ 2 ∂μ := by
      have hvar := boolProdVar_eq_integral_sq_sub_sq p v
      rw [boolProdVar_def] at hvar
      change ∫ σ, h₀ σ ^ 2 ∂μ = (∫ σ, v σ ^ 2 ∂μ) - m ^ 2 at hvar
      linarith
    have hdir : lam * ∫ σ, h₀ σ ^ 2 ∂μ ≤
        ∫ σ, v σ * (-eastBoundaryGenerator Λ ext₀ p v σ) ∂μ := by
      have h := vacInd_mul_eastInfiniteGap_mul_boolProdVar_le_neg_eastBoundaryGenerator
        Λ par hpar_wf x₀ hx₀ hpar_some hpar_none ext₀ p v
      rw [hx₀_spin, vacInd_false, one_mul, boolProdVar_def] at h
      exact h
    have hvac_sq (σ : ↥Λ → Bool) : vacInd (σ target) ^ 2 = vacInd (σ target) := by
      cases σ target <;> simp [vacInd_true, vacInd_false]
    have hvac_int : ∫ σ, vacInd (σ target) ∂μ = q := integral_vacInd_eval_bernoulliHom p target
    have hcs_quad : 0 ≤ (q / 2) * m ^ 2 + 2 * m * (∫ σ, vacInd (σ target) * h₀ σ ∂μ) +
        2 * ∫ σ, h₀ σ ^ 2 ∂μ := by
      have hnn : 0 ≤ ∫ σ, (m * vacInd (σ target) + 2 * h₀ σ) ^ 2 ∂μ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : (fun σ ↦ (m * vacInd (σ target) + 2 * h₀ σ) ^ 2) =
          fun σ ↦ m ^ 2 * vacInd (σ target) + 4 * m * (vacInd (σ target) * h₀ σ) +
            4 * h₀ σ ^ 2 := by
        funext σ; have hs := hvac_sq σ; nlinarith
      rw [hexp, integral_add (Integrable.of_finite) (Integrable.of_finite),
        integral_add (Integrable.of_finite) (Integrable.of_finite),
        integral_const_mul, integral_const_mul, integral_const_mul, hvac_int] at hnn
      linarith
    have hpot : (q / 2) * m ^ 2 - 2 * ∫ σ, h₀ σ ^ 2 ∂μ ≤
        ∫ σ, vacInd (σ target) * v σ ^ 2 ∂μ := by
      have hexp : (fun σ ↦ vacInd (σ target) * v σ ^ 2) =
          fun σ ↦ m ^ 2 * vacInd (σ target) + 2 * m * (vacInd (σ target) * h₀ σ) +
            vacInd (σ target) * h₀ σ ^ 2 := by
        funext σ; simp only [h₀]; ring
      rw [hexp, integral_add (Integrable.of_finite) (Integrable.of_finite),
        integral_add (Integrable.of_finite) (Integrable.of_finite),
        integral_const_mul, integral_const_mul, hvac_int]
      have hterm_nn : 0 ≤ ∫ σ, vacInd (σ target) * h₀ σ ^ 2 ∂μ :=
        integral_nonneg fun σ ↦ mul_nonneg (vacInd_nonneg _) (sq_nonneg _)
      linarith
    have hsplit : ∫ σ, v σ * (-eastBoundaryGenerator Λ ext₀ p v σ +
          (θ * vacInd (σ target)) * v σ) ∂μ =
        (∫ σ, v σ * (-eastBoundaryGenerator Λ ext₀ p v σ) ∂μ) +
        θ * ∫ σ, vacInd (σ target) * v σ ^ 2 ∂μ := by
      have h1 : (fun σ ↦ v σ * (-eastBoundaryGenerator Λ ext₀ p v σ +
            (θ * vacInd (σ target)) * v σ)) =
          fun σ ↦ v σ * (-eastBoundaryGenerator Λ ext₀ p v σ) +
            θ * (vacInd (σ target) * v σ ^ 2) := by
        funext σ; ring
      rw [h1, integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul]
    have hpot_mul : θ * ((q / 2) * m ^ 2 - 2 * ∫ σ, h₀ σ ^ 2 ∂μ) ≤
        θ * ∫ σ, vacInd (σ target) * v σ ^ 2 ∂μ :=
      mul_le_mul_of_nonneg_left hpot hθ0
    have hcoeff1 : 2 * eastZeroPropRate p ≤ lam - 2 * θ := by
      rw [eastZeroPropRate_def]
      dsimp only [θ, eastZeroPropTheta, lam, q]
      have hq_sq : (1 - (p : ℝ)) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hcoeff2 : 2 * eastZeroPropRate p = θ * (q / 2) := by
      rw [eastZeroPropRate_def]
      dsimp only [θ, eastZeroPropTheta, lam, q]
      ring
    have hh₀_sq_nn : 0 ≤ ∫ σ, h₀ σ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    rw [hsplit, hv_sq]
    nlinarith [sq_nonneg m]

/-- Multi-interval Feynman–Kac $L^2(\mu_p^\Lambda)$ and $L^1(\mu_p^\Lambda)$ decay on the constant
observable `1` for `V σ = eastZeroPropTheta p * vacInd (σ target)`. -/
private theorem integral_foldr_eastBoundaryFKSemigroup_one_le {Λ : Finset (Fin d → ℤ)}
    (par : ↥Λ → Option ↥Λ) (hpar_wf : WellFounded fun a b : ↥Λ ↦ par b = some a)
    {x₀ : Fin d → ℤ} (hx₀ : x₀ ∉ Λ)
    (hpar_some : ∀ (x u : ↥Λ), par x = some u → u.1 ∈ eastPredecessors x.1)
    (hpar_none : ∀ (x : ↥Λ), par x = none → x₀ ∈ eastPredecessors x.1)
    (p : unitInterval) (target : ↥Λ) (pieces : List (ℝ × ((Fin d → ℤ) → Bool)))
    (hnn : ∀ q ∈ pieces, 0 ≤ q.1) :
    let V : (↥Λ → Bool) → ℝ := fun σ ↦ eastZeroPropTheta p * vacInd (σ target)
    ∫ σ, pieces.foldr (fun q u ↦ eastBoundaryFKSemigroup Λ q.2 p V q.1 u) (fun _ ↦ 1) σ
        ∂bernoulliHomMeasure ↥Λ p ≤
      Real.exp (-2 * eastZeroPropRate p * (pieces.map fun q ↦ q.1 * vacInd (q.2 x₀)).sum) := by
  intro V
  set μ := bernoulliHomMeasure ↥Λ p
  have hl2 : ∀ L : List (ℝ × ((Fin d → ℤ) → Bool)), (∀ q ∈ L, 0 ≤ q.1) →
      ∫ σ, (L.foldr (fun q u ↦ eastBoundaryFKSemigroup Λ q.2 p V q.1 u) (fun _ ↦ 1) σ) ^ 2 ∂μ ≤
        Real.exp (-4 * eastZeroPropRate p * (L.map fun q ↦ q.1 * vacInd (q.2 x₀)).sum) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons head rest ih =>
      intro hL
      rcases head with ⟨Δ, ext₀⟩
      have hΔ : 0 ≤ Δ := hL (Δ, ext₀) List.mem_cons_self
      have hrest_nn : ∀ q ∈ rest, 0 ≤ q.1 := fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
      set u := rest.foldr (fun q v ↦ eastBoundaryFKSemigroup Λ q.2 p V q.1 v) (fun _ ↦ 1)
      have hstep := integral_sq_eastBoundaryFKSemigroup_le Λ ext₀ p V
        (γ := 2 * eastZeroPropRate p * vacInd (ext₀ x₀))
        (fun v ↦ rayleigh_eastBoundaryGenerator_add_vacInd par hpar_wf hx₀ hpar_some hpar_none
          ext₀ p target v) hΔ u
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      calc ∫ σ, (eastBoundaryFKSemigroup Λ ext₀ p V Δ u σ) ^ 2 ∂μ
          ≤ Real.exp (-2 * (2 * eastZeroPropRate p * vacInd (ext₀ x₀)) * Δ) *
              ∫ σ, u σ ^ 2 ∂μ := hstep
        _ ≤ Real.exp (-2 * (2 * eastZeroPropRate p * vacInd (ext₀ x₀)) * Δ) *
              Real.exp (-4 * eastZeroPropRate p *
                (rest.map fun q ↦ q.1 * vacInd (q.2 x₀)).sum) :=
            mul_le_mul_of_nonneg_left (ih hrest_nn) (Real.exp_nonneg _)
        _ = Real.exp (-4 * eastZeroPropRate p *
              (Δ * vacInd (ext₀ x₀) + (rest.map fun q ↦ q.1 * vacInd (q.2 x₀)).sum)) := by
            rw [← Real.exp_add]; congr 1; ring
  set U := pieces.foldr (fun q u ↦ eastBoundaryFKSemigroup Λ q.2 p V q.1 u) (fun _ ↦ 1)
  have hsq : (∫ σ, U σ ∂μ) ^ 2 ≤ ∫ σ, U σ ^ 2 ∂μ := by
    have hv := boolProdVar_nonneg p U
    rw [boolProdVar_eq_integral_sq_sub_sq] at hv
    linarith
  have hle : (∫ σ, U σ ∂μ) ^ 2 ≤
      Real.exp (-4 * eastZeroPropRate p * (pieces.map fun q ↦ q.1 * vacInd (q.2 x₀)).sum) :=
    hsq.trans (hl2 pieces hnn)
  calc ∫ σ, U σ ∂μ
      ≤ |∫ σ, U σ ∂μ| := le_abs_self _
    _ = Real.sqrt ((∫ σ, U σ ∂μ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (Real.exp (-4 * eastZeroPropRate p *
          (pieces.map fun q ↦ q.1 * vacInd (q.2 x₀)).sum)) := Real.sqrt_le_sqrt hle
    _ = Real.exp (-2 * eastZeroPropRate p * (pieces.map fun q ↦ q.1 * vacInd (q.2 x₀)).sum) := by
        rw [show -4 * eastZeroPropRate p * (pieces.map fun q ↦ q.1 * vacInd (q.2 x₀)).sum =
            (-2 * eastZeroPropRate p * (pieces.map fun q ↦ q.1 * vacInd (q.2 x₀)).sum) +
            (-2 * eastZeroPropRate p * (pieces.map fun q ↦ q.1 * vacInd (q.2 x₀)).sum) by ring,
          Real.exp_add, Real.sqrt_mul_self (Real.exp_nonneg _)]

end RayleighBound

/-! ### Coordinate-segment zero-occupation propagation theorems -/

section PropagationTheorems

variable {d : ℕ}

private theorem disjoint_eastPastCone_eastCoordPrefix_segment (y : Fin d → ℤ) (i : Fin d) :
    Disjoint (eastPastCone (eastCoordPrefix y i))
      (eastCoordSegment y i : Set (Fin d → ℤ)) := by
  by_cases hy : y i < 0
  · rw [Set.disjoint_left]
    intro z hz hseg
    have hmem_seg := mem_eastCoordSegment_iff.mp (Finset.mem_coe.mp hseg)
    have hle : z i ≤ eastCoordPrefix y i i := hz i
    have hpref : eastCoordPrefix y i i = y i := by
      simp [eastCoordPrefix_apply]
    omega
  · rw [eastCoordSegment_eq_empty_of_nonneg (not_lt.mp hy)]
    simp

/-- **Coordinate-segment zero-occupation propagation bound (fiberwise a.e. form)**: for any
`y : Fin d → ℤ`, `i : Fin d` with `y i ≤ 0`, `p ∈ (0, 1)`, `t ≥ 0`, and initial configuration `η`,
writing `S := eastCoordSegment y i`, for `(eastGraphicalMeasure ↥(Sᶜ) p)`-a.e. exterior sample
`ω_out` and every `ω_in₀ : EastSample ↥S`, the conditional probability that `eastZeroOccupation` at
`eastCoordPrefix y (i + 1)` is at most
`eastZeroPropDelta p * eastZeroOccupation ... (eastCoordPrefix y i)` is bounded by
`min(p, 1 - p)⁻¹ ^ (y i).natAbs` times
`exp(-eastZeroPropRate p * eastZeroOccupation ... (eastCoordPrefix y i))`.
-/
theorem ae_eastCoordSegment_zeroOcc_le (y : Fin d → ℤ) (i : Fin d) (hy : y i ≤ 0)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {t : ℝ} (ht : 0 ≤ t) (η : (Fin d → ℤ) → Bool) :
    let S : Set (Fin d → ℤ) := (eastCoordSegment y i : Set (Fin d → ℤ))
    ∀ᵐ ω_out ∂eastGraphicalMeasure ↥(Sᶜ) p, ∀ ω_in₀ : EastSample ↥S,
      (eastGraphicalMeasure ↥S p).real
          {ω_in | eastZeroOccupation η ((eastSampleSplit S).symm (ω_in, ω_out)) t
              (eastCoordPrefix y ((i : ℕ) + 1)) ≤
            eastZeroPropDelta p *
              eastZeroOccupation η ((eastSampleSplit S).symm (ω_in₀, ω_out)) t
                (eastCoordPrefix y i)} ≤
        (min (p : ℝ) (1 - (p : ℝ)))⁻¹ ^ (y i).natAbs *
          Real.exp (-eastZeroPropRate p *
            eastZeroOccupation η ((eastSampleSplit S).symm (ω_in₀, ω_out)) t
              (eastCoordPrefix y i)) := by
  intro S
  let Λ : Finset (Fin d → ℤ) := eastCoordSegment y i
  let x₀ : Fin d → ℤ := eastCoordPrefix y i
  let x₁ : Fin d → ℤ := eastCoordPrefix y ((i : ℕ) + 1)
  by_cases hy0 : y i = 0
  · have hpref_eq : x₁ = x₀ := by
      ext j
      simp only [x₁, x₀, eastCoordPrefix_succ_apply]
      by_cases hji : (j : ℕ) = (i : ℕ)
      · have hj : j = i := Fin.ext hji
        subst hj; simp [eastCoordPrefix_apply, hy0]
      · simp [hji]
    have hS_empty : S = ∅ := by
      simp [S, eastCoordSegment_eq_empty_of_nonneg (le_of_eq hy0.symm)]
    refine ae_of_all _ fun ω_out ω_in₀ ↦ ?_
    have hsub (ω_in : EastSample ↥S) : ω_in = ω_in₀ := by
      apply Prod.ext <;> funext ⟨z, hz⟩
      · exfalso; rw [hS_empty] at hz; exact hz
      · exfalso; rw [hS_empty] at hz; exact hz
    rw [hy0, Int.natAbs_zero, pow_zero, one_mul]
    set τ₀ := eastZeroOccupation η ((eastSampleSplit S).symm (ω_in₀, ω_out)) t x₀
    have hτ₀_nn : 0 ≤ τ₀ := eastZeroOccupation_nonneg _ _ _ _
    by_cases hτ : τ₀ = 0
    · simp only [hτ, mul_zero, Real.exp_zero]
      exact measureReal_le_one
    · have hτ_pos : 0 < τ₀ := lt_of_le_of_ne hτ₀_nn (Ne.symm hτ)
      have hset_empty :
          {ω_in : EastSample ↥S | eastZeroOccupation η ((eastSampleSplit S).symm (ω_in, ω_out)) t
              x₁ ≤ eastZeroPropDelta p * τ₀} = ∅ := by
        ext ω_in
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
          hsub ω_in, hpref_eq]
        have hlt := eastZeroPropDelta_lt_one p
        nlinarith
      rw [hset_empty, measureReal_empty]
      exact Real.exp_nonneg _
  · have hy_neg : y i < 0 := lt_of_le_of_ne hy hy0
    have hx₁_mem : x₁ ∈ Λ := eastCoordPrefix_succ_mem_eastCoordSegment hy_neg
    let target : ↥Λ := ⟨x₁, hx₁_mem⟩
    let V : (↥Λ → Bool) → ℝ := fun σ ↦ eastZeroPropTheta p * vacInd (σ target)
    let σ₀ : ↥Λ → Bool := fun x ↦ η x.1
    have hpatch : eastPatchConfig Λ σ₀ η = η := by
      funext x
      by_cases hx : x ∈ Λ
      · rw [eastPatchConfig_of_mem Λ σ₀ η hx]
      · rw [eastPatchConfig_of_notMem Λ σ₀ η hx]
    have hcard : Λ.card = (y i).natAbs := card_eastCoordSegment hy
    have hmin_pos : 0 < min (p : ℝ) (1 - (p : ℝ)) := lt_min hp0 (sub_pos.mpr hp1)
    have hpow_pos : 0 < (min (p : ℝ) (1 - (p : ℝ))) ^ (y i).natAbs := pow_pos hmin_pos _
    have hsing : (min (p : ℝ) (1 - (p : ℝ))) ^ (y i).natAbs ≤
        (bernoulliHomMeasure ↥Λ p).real {σ₀} := by
      rw [← hcard]
      simpa only [Fintype.card_coe] using
        min_pow_le_bernoulliHomMeasure_real_singleton (V := ↥Λ) p σ₀
    have hae := ae_exists_eastPiecewiseExt_of_ordConnected Λ
      (ordConnected_eastCoordSegment y i) (eastCoordSegmentParent y i)
      (eastCoordSegmentParent_wf y i) x₀ (eastCoordPrefix_notMem_eastCoordSegment y i)
      (fun x hx ↦ mem_eastPredecessors_iff.mpr ⟨i,
        ((eastCoordSegmentParent_none_iff y i x).mp hx).symm⟩) p ht η
    refine hae.mono fun ω_out ⟨pieces, hnn, hsum, hocc_eq, hrep_ae⟩ ω_in₀ ↦ ?_
    set τ₀ := eastZeroOccupation η ((eastSampleSplit S).symm (ω_in₀, ω_out)) t x₀
    have hτ₀_eq : τ₀ = (pieces.map fun q ↦ q.1 * vacInd (q.2 x₀)).sum := hocc_eq ω_in₀
    have hfk_eq : ∫ ω_in, Real.exp (-eastZeroPropTheta p *
          eastZeroOccupation η ((eastSampleSplit S).symm (ω_in, ω_out)) t x₁)
          ∂eastGraphicalMeasure ↥S p =
        pieces.foldr (fun q u ↦ eastBoundaryFKSemigroup Λ q.2 p V q.1 u) (fun _ ↦ 1) σ₀ := by
      have hcongr : ∫ ω_in, Real.exp (-eastZeroPropTheta p *
            eastZeroOccupation η ((eastSampleSplit S).symm (ω_in, ω_out)) t x₁)
            ∂eastGraphicalMeasure ↥S p =
          eastInteriorFK Λ (eastPiecewiseExt pieces) p V t (fun _ ↦ 1) σ₀ := by
        rw [eastInteriorFK_def]
        refine integral_congr_ae (hrep_ae.mono fun ω_in hrep ↦ ?_)
        dsimp only
        rw [mul_one, eastZeroOccupation_def]
        congr 1
        have hI : ∫ s in Set.Ioc 0 t, V (eastInteriorReplay Λ (eastPiecewiseExt pieces) σ₀ ω_in s) =
            eastZeroPropTheta p *
              ∫ s in Set.Ioc 0 t, vacInd (eastGraphicalSpin η
                ((eastSampleSplit S).symm (ω_in, ω_out)) s x₁) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          dsimp only [V]
          rw [← hpatch, ← hrep σ₀ s hs.1.le hs.2 target]
        rw [hI, neg_mul]
      rw [hcongr, ← hsum, eastInteriorFK_piecewise_eq_foldr Λ p V pieces hnn (fun _ ↦ 1)]
    have hfk_nonneg (σ : ↥Λ → Bool) :
        0 ≤ pieces.foldr (fun q u ↦ eastBoundaryFKSemigroup Λ q.2 p V q.1 u) (fun _ ↦ 1) σ := by
      rw [← eastInteriorFK_piecewise_eq_foldr Λ p V pieces hnn (fun _ ↦ 1), eastInteriorFK_def]
      exact integral_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _) zero_le_one
    have hfk_le : ∫ ω_in, Real.exp (-eastZeroPropTheta p *
          eastZeroOccupation η ((eastSampleSplit S).symm (ω_in, ω_out)) t x₁)
          ∂eastGraphicalMeasure ↥S p ≤
        (min (p : ℝ) (1 - (p : ℝ)))⁻¹ ^ (y i).natAbs * Real.exp (-2 * eastZeroPropRate p * τ₀) := by
      have hsum_le : (min (p : ℝ) (1 - (p : ℝ))) ^ (y i).natAbs *
          pieces.foldr (fun q u ↦ eastBoundaryFKSemigroup Λ q.2 p V q.1 u) (fun _ ↦ 1) σ₀ ≤
          Real.exp (-2 * eastZeroPropRate p * τ₀) := by
        calc (min (p : ℝ) (1 - (p : ℝ))) ^ (y i).natAbs *
              pieces.foldr (fun q u ↦ eastBoundaryFKSemigroup Λ q.2 p V q.1 u) (fun _ ↦ 1) σ₀
            ≤ (bernoulliHomMeasure ↥Λ p).real {σ₀} *
                pieces.foldr (fun q u ↦ eastBoundaryFKSemigroup Λ q.2 p V q.1 u) (fun _ ↦ 1) σ₀ :=
              mul_le_mul_of_nonneg_right hsing (hfk_nonneg σ₀)
          _ ≤ ∑ σ : ↥Λ → Bool, (bernoulliHomMeasure ↥Λ p).real {σ} *
                pieces.foldr (fun q u ↦ eastBoundaryFKSemigroup Λ q.2 p V q.1 u) (fun _ ↦ 1) σ :=
              Finset.single_le_sum (fun σ _ ↦ mul_nonneg measureReal_nonneg (hfk_nonneg σ))
                (Finset.mem_univ σ₀)
          _ = ∫ σ, pieces.foldr (fun q u ↦ eastBoundaryFKSemigroup Λ q.2 p V q.1 u) (fun _ ↦ 1) σ
                ∂bernoulliHomMeasure ↥Λ p :=
              (integral_eq_sum_bernoulliHomMeasure_real p _).symm
          _ ≤ Real.exp (-2 * eastZeroPropRate p * τ₀) := by
              rw [hτ₀_eq]
              exact integral_foldr_eastBoundaryFKSemigroup_one_le (eastCoordSegmentParent y i)
                (eastCoordSegmentParent_wf y i) (eastCoordPrefix_notMem_eastCoordSegment y i)
                (fun x u hu ↦ eastCoordSegmentParent_some_mem_eastPredecessors y i hu)
                (fun x hx ↦ mem_eastPredecessors_iff.mpr ⟨i,
                  ((eastCoordSegmentParent_none_iff y i x).mp hx).symm⟩)
                p target pieces hnn
      rw [hfk_eq, inv_pow]
      calc pieces.foldr (fun q u ↦ eastBoundaryFKSemigroup Λ q.2 p V q.1 u) (fun _ ↦ 1) σ₀
          = ((min (p : ℝ) (1 - (p : ℝ))) ^ (y i).natAbs)⁻¹ *
              ((min (p : ℝ) (1 - (p : ℝ))) ^ (y i).natAbs *
                pieces.foldr (fun q u ↦ eastBoundaryFKSemigroup Λ q.2 p V q.1 u)
                  (fun _ ↦ 1) σ₀) := by
            rw [← mul_assoc, inv_mul_cancel₀ hpow_pos.ne', one_mul]
        _ ≤ ((min (p : ℝ) (1 - (p : ℝ))) ^ (y i).natAbs)⁻¹ *
              Real.exp (-2 * eastZeroPropRate p * τ₀) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hpow_pos.le)
    let A : Set (EastSample ↥S) :=
      {ω_in | eastZeroOccupation η ((eastSampleSplit S).symm (ω_in, ω_out)) t x₁ ≤
        eastZeroPropDelta p * τ₀}
    have hA_meas : MeasurableSet A :=
      measurableSet_le
        ((measurable_eastZeroOccupation η t x₁).comp
          ((eastSampleSplit S).symm.measurable.comp (measurable_id.prodMk measurable_const)))
        measurable_const
    have hf_meas : Measurable (fun ω_in : EastSample ↥S ↦ Real.exp (-eastZeroPropTheta p *
        eastZeroOccupation η ((eastSampleSplit S).symm (ω_in, ω_out)) t x₁)) :=
      Real.continuous_exp.measurable.comp <| measurable_const.mul <|
        (measurable_eastZeroOccupation η t x₁).comp <|
          (eastSampleSplit S).symm.measurable.comp (measurable_id.prodMk measurable_const)
    have hf_int : Integrable (fun ω_in : EastSample ↥S ↦ Real.exp (-eastZeroPropTheta p *
        eastZeroOccupation η ((eastSampleSplit S).symm (ω_in, ω_out)) t x₁))
        (eastGraphicalMeasure ↥S p) := by
      refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω_in ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_one_iff.mpr ?_
      have hθ := eastZeroPropTheta_nonneg p
      have hocc := eastZeroOccupation_nonneg η ((eastSampleSplit S).symm (ω_in, ω_out)) t x₁
      nlinarith
    have hmarkov : Real.exp (-eastZeroPropTheta p * (eastZeroPropDelta p * τ₀)) *
          (eastGraphicalMeasure ↥S p).real A ≤
        ∫ ω_in, Real.exp (-eastZeroPropTheta p *
          eastZeroOccupation η ((eastSampleSplit S).symm (ω_in, ω_out)) t x₁)
          ∂eastGraphicalMeasure ↥S p := by
      calc Real.exp (-eastZeroPropTheta p * (eastZeroPropDelta p * τ₀)) *
            (eastGraphicalMeasure ↥S p).real A
          = ∫ _ω_in in A, Real.exp (-eastZeroPropTheta p * (eastZeroPropDelta p * τ₀))
              ∂eastGraphicalMeasure ↥S p := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω_in in A, Real.exp (-eastZeroPropTheta p *
              eastZeroOccupation η ((eastSampleSplit S).symm (ω_in, ω_out)) t x₁)
              ∂eastGraphicalMeasure ↥S p := by
            refine setIntegral_mono_on (integrableOn_const (by simp)) hf_int.integrableOn hA_meas
              fun ω_in hω ↦ Real.exp_le_exp.mpr ?_
            have hθ := eastZeroPropTheta_nonneg p
            have hle : eastZeroOccupation η ((eastSampleSplit S).symm (ω_in, ω_out)) t x₁ ≤
                eastZeroPropDelta p * τ₀ := hω
            nlinarith
        _ ≤ ∫ ω_in, Real.exp (-eastZeroPropTheta p *
              eastZeroOccupation η ((eastSampleSplit S).symm (ω_in, ω_out)) t x₁)
              ∂eastGraphicalMeasure ↥S p :=
            setIntegral_le_integral hf_int (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
    have hcomb := hmarkov.trans hfk_le
    have hexp_pos : 0 < Real.exp (eastZeroPropTheta p * (eastZeroPropDelta p * τ₀)) :=
      Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hcomb hexp_pos.le
    have hlhs : Real.exp (eastZeroPropTheta p * (eastZeroPropDelta p * τ₀)) *
        (Real.exp (-eastZeroPropTheta p * (eastZeroPropDelta p * τ₀)) *
          (eastGraphicalMeasure ↥S p).real A) =
        (eastGraphicalMeasure ↥S p).real A := by
      rw [← mul_assoc, ← Real.exp_add]
      have : eastZeroPropTheta p * (eastZeroPropDelta p * τ₀) +
          -eastZeroPropTheta p * (eastZeroPropDelta p * τ₀) = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    have hrhs : Real.exp (eastZeroPropTheta p * (eastZeroPropDelta p * τ₀)) *
        ((min (p : ℝ) (1 - (p : ℝ)))⁻¹ ^ (y i).natAbs * Real.exp (-2 * eastZeroPropRate p * τ₀)) =
        (min (p : ℝ) (1 - (p : ℝ)))⁻¹ ^ (y i).natAbs * Real.exp (-eastZeroPropRate p * τ₀) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      rw [eastZeroPropTheta, eastZeroPropDelta_def, eastZeroPropRate_def]
      ring
    rwa [hlhs, hrhs] at hmul

/-- **Integrated coordinate-segment zero-occupation propagation bound**: for any threshold `τ`,
`y : Fin d → ℤ`, `i : Fin d` with `y i ≤ 0`, `p ∈ (0, 1)`, `t ≥ 0`, and initial configuration `η`,
`P(T_t(y^{[i]}) ≥ τ ∧ T_t(y^{[i + 1]}) ≤ δ(p) τ) ≤ min(p, 1 - p)⁻¹ ^ |y_i| * exp(-c(p) τ)`. -/
theorem eastGraphicalMeasure_real_eastCoordPrefix_zeroOcc_le (y : Fin d → ℤ) (i : Fin d)
    (hy : y i ≤ 0) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {t : ℝ} (ht : 0 ≤ t) (η : (Fin d → ℤ) → Bool) (threshold : ℝ) :
    (eastGraphicalMeasure (Fin d → ℤ) p).real
        {ω | threshold ≤ eastZeroOccupation η ω t (eastCoordPrefix y i) ∧
          eastZeroOccupation η ω t (eastCoordPrefix y ((i : ℕ) + 1)) ≤
            eastZeroPropDelta p * threshold} ≤
      (min (p : ℝ) (1 - (p : ℝ)))⁻¹ ^ (y i).natAbs *
        Real.exp (-eastZeroPropRate p * threshold) := by
  let Λ : Finset (Fin d → ℤ) := eastCoordSegment y i
  let S : Set (Fin d → ℤ) := (Λ : Set (Fin d → ℤ))
  let x₀ : Fin d → ℤ := eastCoordPrefix y i
  let x₁ : Fin d → ℤ := eastCoordPrefix y ((i : ℕ) + 1)
  let dummyIn : EastSample ↥S := (fun _ _ ↦ 1, fun _ _ ↦ false)
  have hdisj : Disjoint (eastPastCone x₀) S := disjoint_eastPastCone_eastCoordPrefix_segment y i
  have hocc_indep (ω_in : EastSample ↥S) (ω_out : EastSample ↥(Sᶜ)) :
      eastZeroOccupation η ((eastSampleSplit S).symm (ω_in, ω_out)) t x₀ =
        eastZeroOccupation η ((eastSampleSplit S).symm (dummyIn, ω_out)) t x₀ := by
    have hout (z : Fin d → ℤ) (hz : z ∈ eastPastCone x₀) : z ∉ S := Set.disjoint_left.mp hdisj hz
    exact eastZeroOccupation_congr_pastCone_le (fun _ _ ↦ rfl)
      (fun z hz n ↦ by
        simp only [eastClockTime_def, eastSampleSplit_symm_fst_of_notMem S _ (hout z hz)])
      (fun z hz n _ ↦ by
        simp only [eastClockTime_def, eastSampleSplit_symm_fst_of_notMem S _ (hout z hz)])
      (fun z hz n _ ↦ by
        simp only [eastProposedSpin_def, eastSampleSplit_symm_snd_of_notMem S _ (hout z hz)])
  let E : Set (EastSample (Fin d → ℤ)) :=
    {ω | threshold ≤ eastZeroOccupation η ω t x₀ ∧
      eastZeroOccupation η ω t x₁ ≤ eastZeroPropDelta p * threshold}
  have hE_meas : MeasurableSet E :=
    (measurableSet_le measurable_const (measurable_eastZeroOccupation η t x₀)).inter
      (measurableSet_le (measurable_eastZeroOccupation η t x₁) measurable_const)
  let E_out : Set (EastSample ↥(Sᶜ)) :=
    {ω_out | threshold ≤ eastZeroOccupation η ((eastSampleSplit S).symm (dummyIn, ω_out)) t x₀}
  have hE_out_meas : MeasurableSet E_out :=
    measurableSet_le measurable_const
      ((measurable_eastZeroOccupation η t x₀).comp
        ((eastSampleSplit S).symm.measurable.comp (measurable_const.prodMk measurable_id)))
  let A (ω_out : EastSample ↥(Sᶜ)) : Set (EastSample ↥S) :=
    {ω_in | eastZeroOccupation η ((eastSampleSplit S).symm (ω_in, ω_out)) t x₁ ≤
      eastZeroPropDelta p * threshold}
  have hA_meas (ω_out : EastSample ↥(Sᶜ)) : MeasurableSet (A ω_out) :=
    measurableSet_le
      ((measurable_eastZeroOccupation η t x₁).comp
        ((eastSampleSplit S).symm.measurable.comp (measurable_id.prodMk measurable_const)))
      measurable_const
  let F : EastSample ↥S × EastSample ↥(Sᶜ) → ℝ :=
    ((eastSampleSplit S).symm ⁻¹' E).indicator (1 : EastSample ↥S × EastSample ↥(Sᶜ) → ℝ)
  have hF_meas : Measurable F :=
    measurable_const.indicator ((eastSampleSplit S).symm.measurable hE_meas)
  have hF_int : Integrable F ((eastGraphicalMeasure ↥S p).prod (eastGraphicalMeasure ↥(Sᶜ) p)) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 (ae_of_all _ fun q ↦ ?_)
    dsimp only [F]
    by_cases hq : q ∈ (eastSampleSplit S).symm ⁻¹' E <;> simp [hq]
  have hmp := measurePreserving_eastSampleSplit S p
  have hprob_eq : (eastGraphicalMeasure (Fin d → ℤ) p).real E =
      ∫ ω_out in E_out, (eastGraphicalMeasure ↥S p).real (A ω_out)
        ∂eastGraphicalMeasure ↥(Sᶜ) p := by
    rw [← integral_indicator_one hE_meas]
    have hpull : ∫ ω, E.indicator (1 : EastSample (Fin d → ℤ) → ℝ) ω
          ∂eastGraphicalMeasure (Fin d → ℤ) p =
        ∫ q, F q ∂((eastGraphicalMeasure ↥S p).prod (eastGraphicalMeasure ↥(Sᶜ) p)) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hF_meas.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only [F]
      have hmem : (eastSampleSplit S ω ∈ (eastSampleSplit S).symm ⁻¹' E) ↔ ω ∈ E := by
        rw [Set.mem_preimage, (eastSampleSplit S).symm_apply_apply ω]
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hmem.mpr hω)]; rfl
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (mt hmem.mp hω)]
    rw [hpull, MeasureTheory.integral_prod_symm _ hF_int, ← integral_indicator hE_out_meas]
    refine integral_congr_ae (ae_of_all _ fun ω_out ↦ ?_)
    by_cases hout : ω_out ∈ E_out
    · simp only [hout, Set.indicator_of_mem, ← integral_indicator_one (hA_meas ω_out)]
      refine integral_congr_ae (ae_of_all _ fun ω_in ↦ ?_)
      have hmem_iff : (ω_in, ω_out) ∈ (eastSampleSplit S).symm ⁻¹' E ↔ ω_in ∈ A ω_out := by
        simp only [Set.mem_preimage, E, A, Set.mem_ofPred_eq, hocc_indep ω_in ω_out]
        exact and_iff_right hout
      by_cases ha : ω_in ∈ A ω_out
      · simp [F, hmem_iff.mpr ha, ha]
      · simp [F, mt hmem_iff.mp ha, ha]
    · rw [Set.indicator_of_notMem hout]
      have hzero : ∀ ω_in : EastSample ↥S, F (ω_in, ω_out) = 0 := fun ω_in ↦ by
        have hnot : (ω_in, ω_out) ∉ (eastSampleSplit S).symm ⁻¹' E := by
          simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, hocc_indep ω_in ω_out]
          exact fun h ↦ hout h.1
        simp [F, hnot]
      simp [hzero]
  rw [hprob_eq]
  have hmin_pos : 0 < min (p : ℝ) (1 - (p : ℝ)) := lt_min hp0 (sub_pos.mpr hp1)
  set C : ℝ := (min (p : ℝ) (1 - (p : ℝ)))⁻¹ ^ (y i).natAbs *
    Real.exp (-eastZeroPropRate p * threshold)
  have hC_nn : 0 ≤ C :=
    mul_nonneg (pow_nonneg (inv_nonneg.mpr hmin_pos.le) _) (Real.exp_nonneg _)
  have hae := ae_eastCoordSegment_zeroOcc_le y i hy hp0 hp1 ht η
  have hbound_ae : ∀ᵐ ω_out ∂((eastGraphicalMeasure ↥(Sᶜ) p).restrict E_out),
      ‖(eastGraphicalMeasure ↥S p).real (A ω_out)‖ ≤ C := by
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hE_out_meas] with ω_out hb hmem
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    have hge : threshold ≤ eastZeroOccupation η ((eastSampleSplit S).symm (dummyIn, ω_out)) t x₀ :=
      hmem
    have hsub : A ω_out ⊆
        {ω_in | eastZeroOccupation η ((eastSampleSplit S).symm (ω_in, ω_out)) t x₁ ≤
          eastZeroPropDelta p *
            eastZeroOccupation η ((eastSampleSplit S).symm (dummyIn, ω_out)) t x₀} := by
      intro ω_in hω
      have h1 : eastZeroOccupation η ((eastSampleSplit S).symm (ω_in, ω_out)) t x₁ ≤
          eastZeroPropDelta p * threshold := hω
      exact h1.trans (mul_le_mul_of_nonneg_left hge (eastZeroPropDelta_nonneg p))
    have hmono : (eastGraphicalMeasure ↥S p).real (A ω_out) ≤
        (eastGraphicalMeasure ↥S p).real
          {ω_in | eastZeroOccupation η ((eastSampleSplit S).symm (ω_in, ω_out)) t x₁ ≤
            eastZeroPropDelta p *
              eastZeroOccupation η ((eastSampleSplit S).symm (dummyIn, ω_out)) t x₀} :=
      measureReal_mono hsub
    have hexp : Real.exp (-eastZeroPropRate p *
          eastZeroOccupation η ((eastSampleSplit S).symm (dummyIn, ω_out)) t x₀) ≤
        Real.exp (-eastZeroPropRate p * threshold) := by
      refine Real.exp_le_exp.mpr ?_
      have hr := eastZeroPropRate_nonneg p
      nlinarith
    exact (hmono.trans (hb dummyIn)).trans
      (mul_le_mul_of_nonneg_left hexp (pow_nonneg (inv_nonneg.mpr hmin_pos.le) _))
  have hnorm := norm_integral_le_of_norm_le_const hbound_ae
  rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg hE_out_meas fun _ _ ↦
    measureReal_nonneg)] at hnorm
  have hprob_le : ((eastGraphicalMeasure ↥(Sᶜ) p).restrict E_out).real Set.univ ≤ 1 := by
    rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def]
    exact measureReal_le_one
  calc ∫ ω_out in E_out, (eastGraphicalMeasure ↥S p).real (A ω_out)
        ∂eastGraphicalMeasure ↥(Sᶜ) p
      ≤ C * ((eastGraphicalMeasure ↥(Sᶜ) p).restrict E_out).real Set.univ := hnorm
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hprob_le hC_nn
    _ = C := mul_one C

end PropagationTheorems

/-! ### Non-vacuity witness -/

section NonVacuity

/-- Concrete `[Nontrivial]` non-vacuity witness for `eastZeroPropDelta`, `eastZeroPropRate`, and
`eastGraphicalMeasure_real_eastCoordPrefix_zeroOcc_le` on the 1D coordinate segment
`eastCoordSegment (fun _ ↦ -1) 0 = {0}` at `p = 1 / 2`. -/
theorem exists_nontrivial_eastZeroTimePropagation :
    ∃ (y : Fin 1 → ℤ) (i : Fin 1) (p : unitInterval),
      Nontrivial (↥(eastCoordSegment y i) → Bool) ∧
      y i ≤ 0 ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧
      0 < eastZeroPropDelta p ∧ eastZeroPropDelta p < 1 ∧
      0 < eastZeroPropRate p ∧
      (eastGraphicalMeasure (Fin 1 → ℤ) p).real
          {ω | (1 : ℝ) ≤ eastZeroOccupation (fun _ ↦ false) ω 2 (eastCoordPrefix y i) ∧
            eastZeroOccupation (fun _ ↦ false) ω 2 (eastCoordPrefix y ((i : ℕ) + 1)) ≤
              eastZeroPropDelta p * 1} ≤
        (min (p : ℝ) (1 - (p : ℝ)))⁻¹ ^ (y i).natAbs *
          Real.exp (-eastZeroPropRate p * 1) := by
  let y : Fin 1 → ℤ := fun _ ↦ -1
  let i : Fin 1 := 0
  let p : unitInterval := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  have hy : y i ≤ 0 := by norm_num [y]
  have hy_neg : y i < 0 := by norm_num [y]
  have hp0 : 0 < (p : ℝ) := by norm_num [p]
  have hp1 : (p : ℝ) < 1 := by norm_num [p]
  refine ⟨y, i, p, ?_, hy, hp0, hp1, eastZeroPropDelta_pos hp1, eastZeroPropDelta_lt_one p,
    eastZeroPropRate_pos hp1,
    eastGraphicalMeasure_real_eastCoordPrefix_zeroOcc_le y i hy hp0 hp1 (by norm_num)
      (fun _ ↦ false) 1⟩
  have hmem := eastCoordPrefix_succ_mem_eastCoordSegment hy_neg
  exact ⟨⟨fun _ ↦ false, fun _ ↦ true, fun h ↦
    Bool.false_ne_true (congrFun h ⟨eastCoordPrefix y ((i : ℕ) + 1), hmem⟩)⟩⟩

end NonVacuity

end ProbabilityTheory
