module

public import PaperLib.Probability.HypoellipticDiffusion.LocalSubelliptic
public import Mathlib.Analysis.Normed.Operator.Extend
public import TauCeti.Analysis.Sobolev.BesselPotential.Duality
public import TauCeti.Analysis.Sobolev.BesselPotential.Embedding

import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Sobolev Operator Extensions, Duality Pairing, Regularized Multipliers, and Embedding

This module develops the functional-analytic Sobolev infrastructure required to lift the
pure-Schwartz Kohn subelliptic estimates of `LocalSubelliptic` to distributional solutions of
`L^* μ = 0` and extract local $C^\infty$ densities:

1. **Bounded operator extension** (`ProbabilityTheory.extendSobolev`): extends any continuous
   linear operator `T : 𝓢(E_n, ℂ) →L[ℂ] 𝓢(E_n, ℂ)` satisfying a Sobolev bound
   `‖T u‖_{H^t} ≤ C ‖u‖_{H^s}` to a continuous linear operator `H^s →L[ℂ] H^t`, together with
   functoriality and bilinear transposition laws.
2. **Sobolev duality pairing** (`ProbabilityTheory.sobolevPairing`,
   `ProbabilityTheory.exists_sobolev_of_bound`): pairs `H^s` with `H^{-s}` via the complex
   multiplication density pairing, identifies `sobolevPairing s u φ = u.toDistr φ`, and constructs
   elements of `H^s` from bounded linear functionals on `𝓢` with `H^{-s}` control.
3. **Regularized Bessel multipliers** (`ProbabilityTheory.regBesselOp`): uniform-in-`δ ∈ (0, 1]`
   Sobolev, commutator, double-commutator, and disjoint-support bounds, fixed-`δ` smoothing of
   order `s - N`, bilinear symmetry, and strong convergence as `δ = 1 / (m + 1) → 0+`.
4. **Measure base case and $H^\infty \subseteq C^\infty$ embedding**
   (`ProbabilityTheory.exists_sobolev_of_measure`,
   `ProbabilityTheory.exists_contDiff_of_forall_sobolev`): embeds every finite measure into
   `H^{-(n/2 + 1)}` and extracts a smooth local density from membership in all `H^s`.
-/

@[expose] public section

noncomputable section

open scoped Real ContDiff SchwartzMap FourierTransform BesselPotentialSpace ENNReal LineDeriv
open MeasureTheory Filter Topology Real Set

namespace ProbabilityTheory

variable {n : ℕ}

/-! ### Bounded extension of Schwartz operators to Bessel-potential spaces -/

/-- Continuous linear extension of a Schwartz operator `T` from `H^s` to `H^t`, constructed via
`LinearMap.extendOfNorm` along the dense inclusion of Schwartz space into `H^s`. -/
def extendSobolev
    (T : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (s t : ℝ) :
    H^{s}(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] H^{t}(EuclideanSpace ℝ (Fin n), ℂ) :=
  ((SchwartzMap.toBesselPotentialSpaceCLM t 2).comp T).toLinearMap.extendOfNorm
    (SchwartzMap.toBesselPotentialSpaceCLM s 2).toLinearMap

@[simp]
lemma extendSobolev_apply_schwartz
    {T : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    {s t : ℝ}
    (hbd : ∃ C : ℝ, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 (T u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖)
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    extendSobolev T s t (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM t 2 (T u) :=
  LinearMap.extendOfNorm_eq
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) s ENNReal.ofNat_ne_top) hbd u

lemma norm_extendSobolev_apply_le
    {T : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    {s t C : ℝ}
    (hbd : ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 (T u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖)
    (v : H^{s}(EuclideanSpace ℝ (Fin n), ℂ)) :
    ‖extendSobolev T s t v‖ ≤ C * ‖v‖ :=
  LinearMap.norm_extendOfNorm_apply_le
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) s ENNReal.ofNat_ne_top) C hbd v

lemma extendSobolev_id_same (s : ℝ) :
    extendSobolev (n := n) (ContinuousLinearMap.id ℂ _) s s =
      ContinuousLinearMap.id ℂ _ := by
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
  rw [extendSobolev_apply_schwartz ⟨1, fun v ↦ by simp⟩, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply]

lemma extendSobolev_comp
    {T₁ T₂ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    {s r t : ℝ}
    (h₁ : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 (T₁ u)‖ ≤
        C₁ * ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 u‖)
    (h₂ : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (T₂ u)‖ ≤
        C₂ * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖) :
    extendSobolev (T₁ ∘L T₂) s t =
      extendSobolev T₁ r t ∘L extendSobolev T₂ s r := by
  obtain ⟨C₁, hC₁, hb₁⟩ := h₁
  obtain ⟨C₂, _, hb₂⟩ := h₂
  have hcomp : ∃ C : ℝ, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 ((T₁ ∘L T₂) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ :=
    ⟨C₁ * C₂, fun u ↦ (hb₁ (T₂ u)).trans <| by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb₂ u) hC₁⟩
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
  simp only [extendSobolev_apply_schwartz hcomp, ContinuousLinearMap.comp_apply,
    extendSobolev_apply_schwartz ⟨C₂, hb₂⟩, extendSobolev_apply_schwartz ⟨C₁, hb₁⟩]

lemma extendSobolev_add
    {T₁ T₂ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    {s t : ℝ}
    (h₁ : ∃ C₁ : ℝ, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 (T₁ u)‖ ≤
        C₁ * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖)
    (h₂ : ∃ C₂ : ℝ, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 (T₂ u)‖ ≤
        C₂ * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖) :
    extendSobolev (T₁ + T₂) s t = extendSobolev T₁ s t + extendSobolev T₂ s t := by
  obtain ⟨C₁, hb₁⟩ := h₁
  obtain ⟨C₂, hb₂⟩ := h₂
  have hsum : ∃ C : ℝ, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 ((T₁ + T₂) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ :=
    ⟨C₁ + C₂, fun u ↦ by
      rw [add_apply, map_add, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hb₁ u) (hb₂ u))⟩
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
  simp only [extendSobolev_apply_schwartz hsum, add_apply,
    extendSobolev_apply_schwartz ⟨C₁, hb₁⟩, extendSobolev_apply_schwartz ⟨C₂, hb₂⟩, map_add]

lemma extendSobolev_sub
    {T₁ T₂ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    {s t : ℝ}
    (h₁ : ∃ C₁ : ℝ, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 (T₁ u)‖ ≤
        C₁ * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖)
    (h₂ : ∃ C₂ : ℝ, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 (T₂ u)‖ ≤
        C₂ * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖) :
    extendSobolev (T₁ - T₂) s t = extendSobolev T₁ s t - extendSobolev T₂ s t := by
  obtain ⟨C₁, hb₁⟩ := h₁
  obtain ⟨C₂, hb₂⟩ := h₂
  have hsub : ∃ C : ℝ, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 ((T₁ - T₂) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ :=
    ⟨C₁ + C₂, fun u ↦ by
      rw [sub_apply, map_sub, add_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hb₁ u) (hb₂ u))⟩
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
  simp only [extendSobolev_apply_schwartz hsub, sub_apply,
    extendSobolev_apply_schwartz ⟨C₁, hb₁⟩, extendSobolev_apply_schwartz ⟨C₂, hb₂⟩, map_sub]

lemma extendSobolev_neg
    {T : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    {s t : ℝ}
    (h : ∃ C : ℝ, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 (T u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖) :
    extendSobolev (-T) s t = -extendSobolev T s t := by
  obtain ⟨C, hb⟩ := h
  have hneg : ∃ C' : ℝ, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 ((-T) u)‖ ≤
        C' * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ :=
    ⟨C, fun u ↦ by rw [neg_apply, map_neg, norm_neg]; exact hb u⟩
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
  simp only [extendSobolev_apply_schwartz hneg, neg_apply,
    extendSobolev_apply_schwartz ⟨C, hb⟩, map_neg]

/-! ### Complex bilinear Sobolev duality pairing -/

/-- The complex-bilinear density pairing `⟨u, w⟩ = ∫ (J^s u) * (J^{-s} w)` between `H^s` and
`H^{-s}`. -/
def sobolevPairing (s : ℝ) :
    H^{s}(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ]
      H^{-s}(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).besselPotentialPairing s 2 2

@[simp]
lemma sobolevPairing_schwartz (s : ℝ)
    (φ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    sobolevPairing s
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ)
        (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 ψ) =
      ∫ x, φ x * ψ x :=
  ContinuousLinearMap.besselPotentialPairing_toBesselPotentialSpaceCLM
    (ContinuousLinearMap.mul ℂ ℂ) s φ ψ

lemma sobolevPairing_toDistr {s : ℝ}
    (u : H^{s}(EuclideanSpace ℝ (Fin n), ℂ)) (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    sobolevPairing s u (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 ψ) = u.toDistr ψ := by
  rw [BesselPotentialSpace.toDistr_apply_eq_besselPotentialPairing (q := 2) u ψ,
    sobolevPairing, ContinuousLinearMap.besselPotentialPairing_apply,
    ContinuousLinearMap.besselPotentialPairing_apply]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [mul_comm]

lemma norm_sobolevPairing_le (s : ℝ)
    (u : H^{s}(EuclideanSpace ℝ (Fin n), ℂ)) (w : H^{-s}(EuclideanSpace ℝ (Fin n), ℂ)) :
    ‖sobolevPairing s u w‖ ≤ ‖u‖ * ‖w‖ := by
  have hmul : ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    simp
  have h := ContinuousLinearMap.norm_besselPotentialPairing_le
    (ContinuousLinearMap.mul ℂ ℂ) s u w
  calc ‖sobolevPairing s u w‖
      ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖u‖ * ‖w‖ := h
    _ ≤ 1 * ‖u‖ * ‖w‖ := by gcongr
    _ = ‖u‖ * ‖w‖ := by ring

lemma sobolevPairing_ext {s : ℝ} {u₁ u₂ : H^{s}(EuclideanSpace ℝ (Fin n), ℂ)}
    (h : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      sobolevPairing s u₁ (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 ψ) =
        sobolevPairing s u₂ (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 ψ)) :
    u₁ = u₂ :=
  BesselPotentialSpace.ext <| DFunLike.ext _ _ fun ψ ↦ by
    rw [← sobolevPairing_toDistr, ← sobolevPairing_toDistr, h ψ]

lemma toDistr_eq_of_sobolevPairing_eq {s₁ s₂ : ℝ}
    {u₁ : H^{s₁}(EuclideanSpace ℝ (Fin n), ℂ)} {u₂ : H^{s₂}(EuclideanSpace ℝ (Fin n), ℂ)}
    (h : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      sobolevPairing s₁ u₁ (SchwartzMap.toBesselPotentialSpaceCLM (-s₁) 2 ψ) =
        sobolevPairing s₂ u₂ (SchwartzMap.toBesselPotentialSpaceCLM (-s₂) 2 ψ)) :
    u₁.toDistr = u₂.toDistr :=
  DFunLike.ext _ _ fun ψ ↦ by
    rw [← sobolevPairing_toDistr, ← sobolevPairing_toDistr, h ψ]

/-- **Sobolev duality representation.** Every linear functional `L : 𝓢 → ℂ` satisfying
`‖L φ‖ ≤ C ‖φ‖_{H^{-s}}` is represented by a unique element `u ∈ H^s` with `‖u‖_{H^s} ≤ C`. -/
theorem exists_sobolev_of_bound (s : ℝ)
    (L : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖L φ‖ ≤ C * ‖SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ‖) :
    ∃ u : H^{s}(EuclideanSpace ℝ (Fin n), ℂ), ‖u‖ ≤ C ∧
      ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        sobolevPairing s u (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ) = L φ := by
  have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM
    (E := EuclideanSpace ℝ (Fin n)) (F := ℂ) (p := 2) (-s) ENNReal.ofNat_ne_top
  let Λ : StrongDual ℂ H^{-s}(EuclideanSpace ℝ (Fin n), ℂ) :=
    L.extendOfNorm (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2).toLinearMap
  have hΛ_apply : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      Λ (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ) = L φ := fun φ ↦
    LinearMap.extendOfNorm_eq hdense ⟨C, hL⟩ φ
  have hΛ_norm : ‖Λ‖ ≤ C :=
    LinearMap.opNorm_extendOfNorm_le hdense hC hL
  let w : H^{-(-s)}(EuclideanSpace ℝ (Fin n), StrongDual ℂ ℂ) :=
    (BesselPotentialSpace.dualEquiv (-s)).symm Λ
  let ev₁ : StrongDual ℂ ℂ →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)
  have hev₁_norm : ‖ev₁‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    simpa [ev₁] using f.le_opNorm (1 : ℂ)
  let u : H^{s}(EuclideanSpace ℝ (Fin n), ℂ) :=
    BesselPotentialSpace.ofLp s (ev₁.compLp w.toLp)
  refine ⟨u, ?_, fun φ ↦ ?_⟩
  · calc ‖u‖ = ‖u.toLp‖ := (BesselPotentialSpace.norm_toLp_eq u).symm
      _ = ‖ev₁.compLp w.toLp‖ := by rw [BesselPotentialSpace.toLp_ofLp]
      _ ≤ ‖ev₁‖ * ‖w.toLp‖ := ev₁.norm_compLp_le w.toLp
      _ ≤ 1 * ‖w.toLp‖ := by gcongr
      _ = ‖w‖ := by rw [one_mul, BesselPotentialSpace.norm_toLp_eq]
      _ = ‖Λ‖ := (BesselPotentialSpace.dualEquiv (-s)).symm.norm_map Λ
      _ ≤ C := hΛ_norm
  · rw [sobolevPairing, ContinuousLinearMap.besselPotentialPairing_apply]
    have hdual : BesselPotentialSpace.dualEquiv (-s) w
        (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ) = L φ := by
      rw [LinearIsometryEquiv.apply_symm_apply, hΛ_apply]
    rw [← hdual, BesselPotentialSpace.dualEquiv_apply_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [ev₁.coeFn_compLp w.toLp] with x hx
    simp only [u, BesselPotentialSpace.toLp_ofLp, ContinuousLinearMap.mul_apply', hx, ev₁,
      ContinuousLinearMap.apply_apply]
    have hlin : w.toLp x ((SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ).toLp x) =
        ((SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ).toLp x) * w.toLp x 1 := by
      have h1 : (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ).toLp x =
          ((SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ).toLp x) • (1 : ℂ) := by simp
      conv_lhs => rw [h1, map_smul]
      simp
    rw [hlin, mul_comm]

/-- Transposition of an extended Sobolev operator against a Schwartz test function. -/
theorem sobolevPairing_extendSobolev_schwartz
    {T T_adj : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    {s t : ℝ}
    (hT : ∃ C : ℝ, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 (T u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖)
    (hadj : ∀ φ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ∫ x, T φ x * ψ x = ∫ x, φ x * T_adj ψ x)
    (u : H^{s}(EuclideanSpace ℝ (Fin n), ℂ)) (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    sobolevPairing t (extendSobolev T s t u)
        (SchwartzMap.toBesselPotentialSpaceCLM (-t) 2 ψ) =
      sobolevPairing s u (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 (T_adj ψ)) := by
  let L₁ : H^{s}(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] ℂ :=
    ((sobolevPairing t).flip (SchwartzMap.toBesselPotentialSpaceCLM (-t) 2 ψ)).comp
      (extendSobolev T s t)
  let L₂ : H^{s}(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] ℂ :=
    (sobolevPairing s).flip (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 (T_adj ψ))
  have hEq : L₁ = L₂ := BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun φ ↦ by
    simp only [L₁, L₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      extendSobolev_apply_schwartz hT, sobolevPairing_schwartz]
    exact hadj φ ψ
  exact congrArg (fun F : H^{s}(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] ℂ ↦ F u) hEq

/-! ### Bilinear transpose identities on Schwartz space -/

lemma integral_mul_smulLeftCLM (h φ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∫ x, SchwartzMap.smulLeftCLM ℂ (h : _ → ℂ) φ x * ψ x =
      ∫ x, φ x * SchwartzMap.smulLeftCLM ℂ (h : _ → ℂ) ψ x := by
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply h.hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply h.hasTemperateGrowth]
  simp [smul_eq_mul]
  ring

lemma SchwartzVecField.integral_mul_actCLM (X : SchwartzVecField n)
    (φ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∫ x, X.actCLM φ x * ψ x = ∫ x, φ x * X.adjCLM ψ x := by
  have h := X.integral_inner_actCLM (complexConj φ) ψ
  have h1 : ∀ x, inner ℂ (X.actCLM (complexConj φ) x) (ψ x) = X.actCLM φ x * ψ x := fun x ↦ by
    rw [complexConj_actCLM X φ, RCLike.inner_apply, complexConj_apply]
    simp [mul_comm]
  have h2 : ∀ x, inner ℂ (complexConj φ x) (X.adjCLM ψ x) = φ x * X.adjCLM ψ x := fun x ↦ by
    rw [RCLike.inner_apply, complexConj_apply]
    simp [mul_comm]
  simpa only [h1, h2] using h

lemma SchwartzVecField.integral_mul_adjCLM (X : SchwartzVecField n)
    (φ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∫ x, X.adjCLM φ x * ψ x = ∫ x, φ x * X.actCLM ψ x := by
  have h := X.integral_mul_actCLM ψ φ
  simpa [mul_comm] using h.symm

/-! ### Regularized Bessel multipliers: uniform bounds, commutators, and convergence -/

/-- Regularized Bessel multiplier `Q_{s, N, δ} = (regBesselWeight s N δ)(D)` on Schwartz space. -/
def regBesselOp (s : ℝ) (N : ℕ) (δ : ℝ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (regBesselWeight s N δ)

@[simp]
lemma regBesselOp_eq (s : ℝ) (N : ℕ) (δ : ℝ) :
    regBesselOp (n := n) s N δ =
      SchwartzMap.fourierMultiplierCLM ℂ (regBesselWeight s N δ) := rfl

lemma norm_regBesselOp_le (s : ℝ) (N : ℕ) (δ t : ℝ)
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 (regBesselOp s N δ u)‖ ≤
      ‖SchwartzMap.toBesselPotentialSpaceCLM (t + s) 2 u‖ := by
  have h := norm_toBesselPotentialSpaceCLM_fourierMultiplierCLM_le
    (hasTemperateGrowth_regBesselWeight s N δ) (r := s) (t := t + s) (M := 1) zero_le_one
    (fun ξ ↦ by simpa using norm_regBesselWeight_le s N δ ξ) u
  have hts : t + s - s = t := by ring
  rw [hts, one_mul] at h
  exact h

lemma exists_norm_regBesselOp_le_order_sub (s : ℝ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 (regBesselOp s N δ u)‖ ≤
        M * ‖SchwartzMap.toBesselPotentialSpaceCLM (t + s - N) 2 u‖ := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_regBesselWeight_le_order_sub
    (E := EuclideanSpace ℝ (Fin n)) s N hδ
  refine ⟨M, hM0, fun u ↦ ?_⟩
  have h := norm_toBesselPotentialSpaceCLM_fourierMultiplierCLM_le
    (hasTemperateGrowth_regBesselWeight s N δ) (r := s - N) (t := t + s - N) hM0 hM u
  have hts : t + s - (N : ℝ) - (s - (N : ℝ)) = t := by ring
  rw [hts] at h
  exact h

lemma integral_mul_regBesselOp (s : ℝ) (N : ℕ) (δ : ℝ)
    (u v : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∫ x, regBesselOp s N δ u x * v x = ∫ x, u x * regBesselOp s N δ v x := by
  have h := SchwartzMap.integral_bilin_fourierMultiplierCLM_eq
    (hasTemperateGrowth_regBesselWeight (E := EuclideanSpace ℝ (Fin n)) s N δ)
    u v (ContinuousLinearMap.mul ℂ ℂ)
  have heven : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ regBesselWeight s N δ (-ξ)) =
      regBesselWeight s N δ := funext fun ξ ↦ regBesselWeight_neg s N δ ξ
  rw [heven] at h
  exact h

lemma integral_inner_regBesselOp (s : ℝ) (N : ℕ) (δ : ℝ)
    (u v : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∫ x, inner ℂ (regBesselOp s N δ u x) (v x) =
      ∫ x, inner ℂ (u x) (regBesselOp s N δ v x) := by
  let m : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦ (regBesselWeight s N δ ξ).re
  have hm : m.HasTemperateGrowth :=
    Complex.reCLM.hasTemperateGrowth.comp (hasTemperateGrowth_regBesselWeight s N δ)
  have hmc : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (m ξ : ℂ)) = regBesselWeight s N δ := by
    ext ξ; dsimp only [m]; rw [regBesselWeight_apply, Complex.ofReal_re]
  have h := integral_inner_fourierMultiplierCLM_real_even hm u v
  rw [hmc] at h
  exact h

/-- Uniform-in-`δ ∈ (0, 1]` bound for iterated commutators with `regBesselOp s N δ`. -/
theorem exists_norm_iterComm_regBesselOp_le
    (fs : List 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (s : ℝ) (N : ℕ) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (t - (s - (fs.length : ℕ))) 2
          (iterComm fs (regBesselOp s N δ) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iterComm_fourierMultiplierCLM_le fs s t
  obtain ⟨M, hM0, hM⟩ := exists_norm_iteratedFDeriv_regBesselWeight_le
    (E := EuclideanSpace ℝ (Fin n)) s N fs.length
  exact ⟨C * M, mul_nonneg hC0 hM0, fun δ hδ u ↦
    hC (hasTemperateGrowth_regBesselWeight s N δ) hM0 (hM δ hδ) u⟩

/-- Uniform-in-`δ ∈ (0, 1]` first-commutator bound for `[X, regBesselOp s N δ]`. -/
theorem exists_norm_comm_actCLM_regBesselOp_le (X : SchwartzVecField n) (s : ℝ) (N : ℕ) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (t - s) 2
          ((X.actCLM ∘L regBesselOp s N δ - regBesselOp s N δ ∘L X.actCLM) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  obtain ⟨C, hC0, hC⟩ := X.exists_norm_comm_actCLM_fourierMultiplierCLM_le s t
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_norm_iteratedFDeriv_regBesselWeight_le
    (E := EuclideanSpace ℝ (Fin n)) s N 1
  exact ⟨C * M₁, mul_nonneg hC0 hM₁0, fun δ hδ u ↦
    hC (hasTemperateGrowth_regBesselWeight s N δ) hM₁0 (by simpa using hM₁ δ hδ) u⟩

/-- Uniform-in-`δ ∈ (0, 1]` first-commutator bound for `[X^*, regBesselOp s N δ]`. -/
theorem exists_norm_comm_adjCLM_regBesselOp_le (X : SchwartzVecField n) (s : ℝ) (N : ℕ) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (t - s) 2
          ((X.adjCLM ∘L regBesselOp s N δ - regBesselOp s N δ ∘L X.adjCLM) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  obtain ⟨C, hC0, hC⟩ := X.exists_norm_comm_adjCLM_fourierMultiplierCLM_le s t
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_norm_iteratedFDeriv_regBesselWeight_le
    (E := EuclideanSpace ℝ (Fin n)) s N 1
  exact ⟨C * M₁, mul_nonneg hC0 hM₁0, fun δ hδ u ↦
    hC (hasTemperateGrowth_regBesselWeight s N δ) hM₁0 (by simpa using hM₁ δ hδ) u⟩

/-- Uniform-in-`δ ∈ (0, 1]` double-commutator bound for `[[X^*, regBesselOp s N δ], Y]`. -/
theorem exists_norm_doubleComm_adjCLM_actCLM_regBesselOp_le (X Y : SchwartzVecField n)
    (s : ℝ) (N : ℕ) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (t - s) 2
          (((X.adjCLM ∘L regBesselOp s N δ - regBesselOp s N δ ∘L X.adjCLM) ∘L Y.actCLM -
            Y.actCLM ∘L (X.adjCLM ∘L regBesselOp s N δ - regBesselOp s N δ ∘L X.adjCLM)) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  obtain ⟨C, hC0, hC⟩ := X.exists_norm_doubleComm_adjCLM_actCLM_le Y s t
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_norm_iteratedFDeriv_regBesselWeight_le
    (E := EuclideanSpace ℝ (Fin n)) s N 1
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_norm_iteratedFDeriv_regBesselWeight_le
    (E := EuclideanSpace ℝ (Fin n)) s N 2
  exact ⟨C * (M₁ + M₂), mul_nonneg hC0 (add_nonneg hM₁0 hM₂0), fun δ hδ u ↦
    hC (hasTemperateGrowth_regBesselWeight s N δ) hM₁0 hM₂0
      (by simpa using hM₁ δ hδ) (by simpa using hM₂ δ hδ) u⟩

/-- Uniform-in-`δ ∈ (0, 1]` double-commutator bound for `[[X, regBesselOp s N δ], Y^*]`. -/
theorem exists_norm_doubleComm_actCLM_adjCLM_regBesselOp_le (X Y : SchwartzVecField n)
    (s : ℝ) (N : ℕ) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (t - s) 2
          (((X.actCLM ∘L regBesselOp s N δ - regBesselOp s N δ ∘L X.actCLM) ∘L Y.adjCLM -
            Y.adjCLM ∘L (X.actCLM ∘L regBesselOp s N δ - regBesselOp s N δ ∘L X.actCLM)) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := X.exists_norm_doubleComm_actCLM_actCLM_le Y s t
  obtain ⟨C₂, hC₂0, hC₂⟩ := X.exists_norm_doubleComm_actCLM_smulLeftCLM_le
    (realToComplex Y.div) s t
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_norm_iteratedFDeriv_regBesselWeight_le
    (E := EuclideanSpace ℝ (Fin n)) s N 1
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_norm_iteratedFDeriv_regBesselWeight_le
    (E := EuclideanSpace ℝ (Fin n)) s N 2
  refine ⟨(C₁ + C₂) * (M₁ + M₂),
    mul_nonneg (add_nonneg hC₁0 hC₂0) (add_nonneg hM₁0 hM₂0), fun δ hδ u ↦ ?_⟩
  have hYadj : Y.adjCLM = -Y.actCLM - SchwartzMap.smulLeftCLM ℂ (realToComplex Y.div : _ → ℂ) := by
    ext v x; simp [SchwartzVecField.adjCLM_apply]
  set K := X.actCLM ∘L regBesselOp s N δ - regBesselOp s N δ ∘L X.actCLM
  have hsplit : (K ∘L Y.adjCLM - Y.adjCLM ∘L K) u =
      -((K ∘L Y.actCLM - Y.actCLM ∘L K) u) -
      ((K ∘L SchwartzMap.smulLeftCLM ℂ (realToComplex Y.div : _ → ℂ) -
        SchwartzMap.smulLeftCLM ℂ (realToComplex Y.div : _ → ℂ) ∘L K) u) := by
    rw [hYadj]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, neg_apply, map_sub, map_neg]
    abel
  rw [hsplit, map_sub, map_neg, add_mul, add_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  exact add_le_add
    (hC₁ (hasTemperateGrowth_regBesselWeight s N δ) hM₁0 hM₂0
      (by simpa using hM₁ δ hδ) (by simpa using hM₂ δ hδ) u)
    (hC₂ (hasTemperateGrowth_regBesselWeight s N δ) hM₁0 hM₂0
      (by simpa using hM₁ δ hδ) (by simpa using hM₂ δ hδ) u)

/-- Uniform-in-`δ ∈ (0, 1]` two-step disjoint-support smoothing bound: if `χ * ψ₀ = χ`,
`χ * ψ₁ = χ`, and `ψ₀ * ψ₁ = ψ₀`, then `M_χ ∘ regBesselOp s N δ ∘ (1 - M_{ψ₁})` has order
`s - 2` uniformly in `δ ∈ (0, 1]`. -/
theorem exists_norm_disjoint_regBesselOp_le
    {χ ψ₀ ψ₁ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hχ₀ : ∀ x, χ x * ψ₀ x = χ x) (hχ₁ : ∀ x, χ x * ψ₁ x = χ x)
    (h₀₁ : ∀ x, ψ₀ x * ψ₁ x = ψ₀ x) (s : ℝ) (N : ℕ) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (t - (s - 2)) 2
          (SchwartzMap.smulLeftCLM ℂ (χ : _ → ℂ)
            (regBesselOp s N δ (u - SchwartzMap.smulLeftCLM ℂ (ψ₁ : _ → ℂ) u)))‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (t - (s - 2)) χ
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_iterComm_regBesselOp_le [ψ₁, ψ₀] s N t
  refine ⟨Cχ * C₁, mul_nonneg hCχ0 hC₁0, fun δ hδ u ↦ ?_⟩
  have hchain : List.IsChain (fun a b : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ↦ ∀ x, b x * a x = b x)
      [ψ₁, ψ₀] := by
    simp [h₀₁]
  have hid := smulLeftCLM_comp_one_sub_eq_iterComm χ [ψ₀] ψ₁ (regBesselOp s N δ)
    hχ₁ (fun f hf ↦ by simp only [List.mem_singleton] at hf; subst hf; exact hχ₀) hchain
  have happ : SchwartzMap.smulLeftCLM ℂ (χ : _ → ℂ)
      (regBesselOp s N δ (u - SchwartzMap.smulLeftCLM ℂ (ψ₁ : _ → ℂ) u)) =
      SchwartzMap.smulLeftCLM ℂ (χ : _ → ℂ) (iterComm [ψ₁, ψ₀] (regBesselOp s N δ) u) := by
    have h0 := congrArg (fun L : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ]
      𝓢(EuclideanSpace ℝ (Fin n), ℂ) ↦ L u) hid
    simpa [ContinuousLinearMap.comp_apply] using h0
  rw [happ]
  calc ‖SchwartzMap.toBesselPotentialSpaceCLM (t - (s - 2)) 2
          (SchwartzMap.smulLeftCLM ℂ (χ : _ → ℂ) (iterComm [ψ₁, ψ₀] (regBesselOp s N δ) u))‖
      ≤ Cχ * ‖SchwartzMap.toBesselPotentialSpaceCLM (t - (s - 2)) 2
          (iterComm [ψ₁, ψ₀] (regBesselOp s N δ) u)‖ := hCχ _
    _ ≤ Cχ * (C₁ * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖) := by
        refine mul_le_mul_of_nonneg_left ?_ hCχ0
        simpa using hC₁ δ hδ u
    _ = Cχ * C₁ * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by ring

/-- Strong convergence `regBesselOp s N (1 / (m + 1)) (besselOp (-s) φ) → φ` in `H^t` as
`m → ∞`. -/
theorem tendsto_regBesselOp_besselOp_neg (s t : ℝ) (N : ℕ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Tendsto
      (fun m : ℕ ↦ SchwartzMap.toBesselPotentialSpaceCLM t 2
        (regBesselOp s N (1 / ((m : ℝ) + 1)) (besselOp (-s) φ)))
      atTop (𝓝 (SchwartzMap.toBesselPotentialSpaceCLM t 2 φ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let δ : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hδ_tend : Tendsto δ atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun m ξ ↦
    ((1 + ‖ξ‖ ^ 2) ^ (t / 2) *
      |(1 + ‖δ m • ξ‖ ^ 2) ^ (-(N : ℝ) / 2) - 1| * ‖𝓕 φ ξ‖) ^ 2
  let bound : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦
    ((1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖𝓕 φ ξ‖) ^ 2
  have hbound_int : Integrable bound volume := by
    have hmem := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier t φ 2
    have hsq := hmem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    refine hsq.congr (.of_forall fun ξ ↦ ?_)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, bound, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (t / 2))]
  have hg_meas : ∀ m, AEStronglyMeasurable (g m) volume := fun m ↦ by
    have h1 : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖ ^ 2) ^ (t / 2) :=
      (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦
        Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2))
    have hsmul : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦ δ m • ξ :=
      continuous_const_smul (δ m)
    have h2 : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
        |(1 + ‖δ m • ξ‖ ^ 2) ^ (-(N : ℝ) / 2) - 1| :=
      (((continuous_const.add (hsmul.norm.pow 2)).rpow_const fun ξ ↦
        Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖δ m • ξ‖ ^ 2))).sub
        continuous_const).abs
    exact ((h1.mul h2).mul (𝓕 φ).continuous.norm).pow 2 |>.aestronglyMeasurable
  have hg_bound : ∀ m, ∀ᵐ ξ ∂volume, ‖g m ξ‖ ≤ bound ξ := fun m ↦ .of_forall fun ξ ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hpos : (0 : ℝ) ≤ (1 + ‖δ m • ξ‖ ^ 2) ^ (-(N : ℝ) / 2) := by positivity
    have hle1 : (1 + ‖δ m • ξ‖ ^ 2) ^ (-(N : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖δ m • ξ‖])
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg N)) zero_le_two)
    have habs : |(1 + ‖δ m • ξ‖ ^ 2) ^ (-(N : ℝ) / 2) - 1| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hfac : (1 + ‖ξ‖ ^ 2) ^ (t / 2) *
        |(1 + ‖δ m • ξ‖ ^ 2) ^ (-(N : ℝ) / 2) - 1| * ‖𝓕 φ ξ‖ ≤
        (1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖𝓕 φ ξ‖ := by
      calc (1 + ‖ξ‖ ^ 2) ^ (t / 2) *
              |(1 + ‖δ m • ξ‖ ^ 2) ^ (-(N : ℝ) / 2) - 1| * ‖𝓕 φ ξ‖
          ≤ (1 + ‖ξ‖ ^ 2) ^ (t / 2) * 1 * ‖𝓕 φ ξ‖ := by gcongr
        _ = (1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖𝓕 φ ξ‖ := by ring
    exact sq_le_sq' (by linarith [show (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (t / 2) *
      |(1 + ‖δ m • ξ‖ ^ 2) ^ (-(N : ℝ) / 2) - 1| * ‖𝓕 φ ξ‖ by positivity,
      show (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖𝓕 φ ξ‖ by positivity]) hfac
  have hg_lim : ∀ᵐ ξ ∂volume, Tendsto (fun m ↦ g m ξ) atTop (𝓝 0) := .of_forall fun ξ ↦ by
    have hsmul : Continuous fun d : ℝ ↦ d • ξ :=
      (continuous_id : Continuous (fun d : ℝ ↦ d)).smul continuous_const
    have hcont : Continuous fun d : ℝ ↦
        ((1 + ‖ξ‖ ^ 2) ^ (t / 2) *
          |(1 + ‖d • ξ‖ ^ 2) ^ (-(N : ℝ) / 2) - 1| * ‖𝓕 φ ξ‖) ^ 2 := by
      refine (Continuous.mul (Continuous.mul continuous_const ?_) continuous_const).pow 2
      exact (((continuous_const.add (hsmul.norm.pow 2)).rpow_const
        fun d ↦ Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖d • ξ‖ ^ 2))).sub
        continuous_const).abs
    simpa [g, Function.comp_def] using (hcont.tendsto 0).comp hδ_tend
  have hint_tend : Tendsto (fun m ↦ ∫ ξ, g m ξ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence bound hg_meas hbound_int hg_bound hg_lim
  have hsqrt : Tendsto (fun m ↦ √(∫ ξ, g m ξ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hint_tend
  refine hsqrt.congr fun m ↦ ?_
  rw [← map_sub, SchwartzMap.norm_toBesselPotentialSpaceCLM]
  set ψ := regBesselOp s N (δ m) (besselOp (-s) φ) - φ
  have hfourier : ∀ ξ, ‖(((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ) • 𝓕 ψ ξ‖ ^ 2 = g m ξ := fun ξ ↦ by
    have hFψ : 𝓕 ψ ξ =
        ((((1 + ‖δ m • ξ‖ ^ 2) ^ (-(N : ℝ) / 2) - 1 : ℝ) : ℂ)) * 𝓕 φ ξ := by
      have hsub : 𝓕 ψ ξ = 𝓕 (regBesselOp s N (δ m) (besselOp (-s) φ)) ξ - 𝓕 φ ξ := by
        exact congrArg (fun f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ↦ f ξ)
          (map_sub (SchwartzMap.fourierTransformCLM ℂ) _ _)
      rw [hsub, regBesselOp_eq, besselOp_eq,
        fourier_fourierMultiplierCLM_apply (hasTemperateGrowth_regBesselWeight s N (δ m)),
        fourier_fourierMultiplierCLM_apply (hasTemperateGrowth_besselWeight (-s))]
      simp only [regBesselWeight_apply, besselWeight_apply, Complex.ofReal_sub, Complex.ofReal_one]
      have hcancel : (1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖ξ‖ ^ 2) ^ (-s / 2) = 1 := by
        rw [← Real.rpow_add (by positivity)]
        have h0 : s / 2 + -s / 2 = 0 := by ring
        rw [h0, Real.rpow_zero]
      have hprod : (((1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖δ m • ξ‖ ^ 2) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) *
          (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) =
          (((1 + ‖δ m • ξ‖ ^ 2) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        calc (1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖δ m • ξ‖ ^ 2) ^ (-(N : ℝ) / 2) *
                (1 + ‖ξ‖ ^ 2) ^ (-s / 2)
            = ((1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖ξ‖ ^ 2) ^ (-s / 2)) *
                (1 + ‖δ m • ξ‖ ^ 2) ^ (-(N : ℝ) / 2) := by ring
          _ = (1 + ‖δ m • ξ‖ ^ 2) ^ (-(N : ℝ) / 2) := by rw [hcancel, one_mul]
      calc (((1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖δ m • ξ‖ ^ 2) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) *
              ((((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * 𝓕 φ ξ) - 𝓕 φ ξ
          = ((((1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖δ m • ξ‖ ^ 2) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) *
              (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) * 𝓕 φ ξ - 𝓕 φ ξ := by ring
        _ = (((1 + ‖δ m • ξ‖ ^ 2) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * 𝓕 φ ξ - 𝓕 φ ξ := by rw [hprod]
        _ = ((((1 + ‖δ m • ξ‖ ^ 2) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) - 1) * 𝓕 φ ξ := by ring
    rw [hFψ, norm_smul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (t / 2)), Real.norm_eq_abs]
    dsimp only [g]
    ring
  have hmem := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier t ψ 2
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hmem.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hint_g : Integrable (g m) volume :=
    hbound_int.mono' (hg_meas m) (hg_bound m)
  have hlint : ∫⁻ ξ, ‖(((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ) • 𝓕 ψ ξ‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (∫ ξ, g m ξ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_g (.of_forall fun ξ ↦ sq_nonneg _)]
    refine lintegral_congr fun ξ ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      Real.rpow_two, hfourier ξ]
  have hint_nn : 0 ≤ ∫ ξ, g m ξ := integral_nonneg fun ξ ↦ sq_nonneg _
  rw [hlint, Real.sqrt_eq_rpow, ← one_div,
    ENNReal.ofReal_rpow_of_nonneg hint_nn (by positivity),
    ENNReal.toReal_ofReal (by positivity)]

lemma tendsto_regBesselOp_zero (t : ℝ) (N : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Tendsto
      (fun m : ℕ ↦ SchwartzMap.toBesselPotentialSpaceCLM t 2
        (regBesselOp 0 N (1 / ((m : ℝ) + 1)) φ))
      atTop (𝓝 (SchwartzMap.toBesselPotentialSpaceCLM t 2 φ)) := by
  have hbw0 : besselWeight (E := EuclideanSpace ℝ (Fin n)) (0 : ℝ) = fun _ ↦ (1 : ℂ) := by
    ext ξ; rw [besselWeight_apply]; norm_num
  have hb0 : besselOp (-(0 : ℝ)) φ = φ := by
    rw [neg_zero, besselOp_eq, hbw0, SchwartzMap.fourierMultiplierCLM_const]
    simp
  have h := tendsto_regBesselOp_besselOp_neg (0 : ℝ) t N φ
  simpa only [hb0] using h

/-- Strong convergence on all of `H^t` for the extended order-`0` mollifier
`extendSobolev (regBesselOp 0 N (1 / (m + 1))) t t`. -/
theorem tendsto_extendSobolev_mollifier (t : ℝ) (N : ℕ)
    (w : H^{t}(EuclideanSpace ℝ (Fin n), ℂ)) :
    Tendsto
      (fun m : ℕ ↦ extendSobolev (regBesselOp 0 N (1 / ((m : ℝ) + 1))) t t w)
      atTop (𝓝 w) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM
    (E := EuclideanSpace ℝ (Fin n)) (F := ℂ) (p := 2) t ENNReal.ofNat_ne_top
  obtain ⟨φ, hφ⟩ := Metric.mem_closure_range_iff.mp (hdense w) (ε / 3) (by positivity)
  have hφ_lim := Metric.tendsto_atTop.mp (tendsto_regBesselOp_zero t N φ) (ε / 3) (by positivity)
  obtain ⟨M, hM⟩ := hφ_lim
  refine ⟨M, fun m hm ↦ ?_⟩
  let R := extendSobolev (regBesselOp (n := n) 0 N (1 / ((m : ℝ) + 1))) t t
  have hR_bd : ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM t 2
        (regBesselOp 0 N (1 / ((m : ℝ) + 1)) u)‖ ≤
      1 * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := fun u ↦ by
    have h := norm_regBesselOp_le 0 N (1 / ((m : ℝ) + 1)) t u
    rw [add_zero] at h
    simpa only [one_mul] using h
  have hR_le : ∀ v : H^{t}(EuclideanSpace ℝ (Fin n), ℂ), ‖R v‖ ≤ ‖v‖ := fun v ↦ by
    simpa only [one_mul] using norm_extendSobolev_apply_le hR_bd v
  have hR_φ : R (SchwartzMap.toBesselPotentialSpaceCLM t 2 φ) =
      SchwartzMap.toBesselPotentialSpaceCLM t 2 (regBesselOp 0 N (1 / ((m : ℝ) + 1)) φ) :=
    extendSobolev_apply_schwartz ⟨1, hR_bd⟩ φ
  rw [dist_eq_norm] at hφ ⊢
  have h1 : ‖R w - w‖ ≤ ‖R (w - SchwartzMap.toBesselPotentialSpaceCLM t 2 φ)‖ +
      ‖R (SchwartzMap.toBesselPotentialSpaceCLM t 2 φ) -
        SchwartzMap.toBesselPotentialSpaceCLM t 2 φ‖ +
      ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 φ - w‖ := by
    have heq : R w - w = R (w - SchwartzMap.toBesselPotentialSpaceCLM t 2 φ) +
        (R (SchwartzMap.toBesselPotentialSpaceCLM t 2 φ) -
          SchwartzMap.toBesselPotentialSpaceCLM t 2 φ) +
        (SchwartzMap.toBesselPotentialSpaceCLM t 2 φ - w) := by
      rw [map_sub]; abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h2 : ‖R (w - SchwartzMap.toBesselPotentialSpaceCLM t 2 φ)‖ ≤
      ‖w - SchwartzMap.toBesselPotentialSpaceCLM t 2 φ‖ := hR_le _
  have h3 : ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 φ - w‖ =
      ‖w - SchwartzMap.toBesselPotentialSpaceCLM t 2 φ‖ := norm_sub_rev _ _
  have h4 := hM m hm
  rw [dist_eq_norm, ← hR_φ] at h4
  linarith

/-! ### Measure base case and local $H^\infty \subseteq C^\infty$ Sobolev embedding -/

/-- Every finite Borel measure on `EuclideanSpace ℝ (Fin n)` represents an element of
`H^{-(n / 2 + 1)}`. -/
theorem exists_sobolev_of_measure (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure μ] :
    ∃ u : H^{-((n : ℝ) / 2 + 1)}(EuclideanSpace ℝ (Fin n), ℂ),
      ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        sobolevPairing (-((n : ℝ) / 2 + 1)) u
            (SchwartzMap.toBesselPotentialSpaceCLM (-(-((n : ℝ) / 2 + 1))) 2 φ) =
          ∫ x, φ x ∂μ := by
  let s : ℝ := -((n : ℝ) / 2 + 1)
  have hs : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < 2 * (-s) := by
    rw [finrank_euclideanSpace_fin]
    dsimp [s]
    linarith
  obtain ⟨C, hC0, hC⟩ :=
    TemperedDistribution.exists_forall_ae_norm_le_mul_norm_toBesselPotentialSpace
      (E := EuclideanSpace ℝ (Fin n)) (F := ℂ) hs
  have hint : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), Integrable (φ : _ → ℂ) μ := fun φ ↦
    Integrable.of_bound φ.continuous.aestronglyMeasurable (SchwartzMap.seminorm ℝ 0 0 φ)
      (.of_forall (SchwartzMap.norm_le_seminorm ℝ φ))
  let L : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ ∫ x, φ x ∂μ
      map_add' := fun φ ψ ↦ integral_add (hint φ) (hint ψ)
      map_smul' := fun c φ ↦ by simpa using integral_smul c (φ : _ → ℂ) }
  have hL : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖L φ‖ ≤ (μ.real Set.univ * C) *
        ‖SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ‖ := fun φ ↦ by
    let uφ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := φ.toLp 2 volume
    have huφ_mem :
        TemperedDistribution.MemSobolev (-s) 2 (uφ : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
      rw [Lp.toTemperedDistribution_toLp_eq,
        ← SchwartzMap.toDistr_toBesselPotentialSpaceCLM (s := -s) (p := 2)]
      exact (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ).memSobolev_toDistr
    have huφ_eq : huφ_mem.toBesselPotentialSpace =
        SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ := by
      refine BesselPotentialSpace.ext ?_
      rw [huφ_mem.toBesselPotentialSpace_toDistr, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        Lp.toTemperedDistribution_toLp_eq]
    have hae : ∀ᵐ x ∂volume, ‖φ x‖ ≤ C * ‖SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ‖ := by
      filter_upwards [hC huφ_mem, φ.coeFn_toLp 2 volume] with x hx hcoe
      rwa [hcoe, huφ_eq] at hx
    have hpt : ∀ x, ‖φ x‖ ≤ C * ‖SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ‖ := fun x ↦ by
      by_contra hlt
      push Not at hlt
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) |
          C * ‖SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ‖ < ‖φ y‖} :=
        isOpen_lt continuous_const φ.continuous.norm
      have hpos : 0 < volume {y : EuclideanSpace ℝ (Fin n) |
          C * ‖SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ‖ < ‖φ y‖} :=
        hopen.measure_pos volume ⟨x, hlt⟩
      have hzero : volume {y : EuclideanSpace ℝ (Fin n) |
          C * ‖SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ‖ < ‖φ y‖} = 0 := by
        rw [ae_iff] at hae
        simpa [not_le] using hae
      exact hpos.ne' hzero
    calc ‖L φ‖ = ‖∫ x, φ x ∂μ‖ := rfl
      _ ≤ ∫ x, ‖φ x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _x, C * ‖SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ‖ ∂μ :=
          integral_mono (hint φ).norm (integrable_const _) hpt
      _ = μ.real Set.univ * (C * ‖SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ‖) := by
          rw [integral_const, smul_eq_mul]
      _ = (μ.real Set.univ * C) * ‖SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ‖ := by ring
  obtain ⟨u, _, hu⟩ := exists_sobolev_of_bound s L (mul_nonneg measureReal_nonneg hC0) hL
  exact ⟨u, hu⟩

/-- **Local $H^\infty \subseteq C^\infty$ density extraction.** If a finite measure `μ` cut off by
a real Schwartz function `χ` (with `χ ≡ 1` on `Metric.ball x₀ r`) belongs to `H^s` for every
`s : ℝ`, then `μ` coincides on `Metric.ball x₀ r` with a globally smooth function `ρ₀`. -/
theorem exists_contDiff_of_forall_sobolev (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure μ] (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (χ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ))
    (hχ_one : ∀ x ∈ Metric.ball x₀ r, χ x = 1)
    (hsob : ∀ s : ℝ, ∃ u : H^{s}(EuclideanSpace ℝ (Fin n), ℂ),
      ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        sobolevPairing s u (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ) =
          ∫ x, realToComplex χ x * φ x ∂μ) :
    ∃ ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ρ₀ ∧
      ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Metric.ball x₀ r →
          ∫ x, φ x ∂μ = ∫ x, φ x * ρ₀ x := by
  obtain ⟨u₀, hu₀⟩ := hsob 0
  have hu₀_distr : u₀.toDistr = (u₀.toLp : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
    rw [← u₀.bessel_toDistr_eq_toLp, TemperedDistribution.besselPotential_zero,
      ContinuousLinearMap.id_apply]
  have hreg : ∀ k : ℕ, ∃ g : EuclideanSpace ℝ (Fin n) → ℂ,
      ContDiff ℝ k g ∧ u₀.toLp =ᵐ[volume] g := fun k ↦ by
    let sk : ℝ := (n : ℝ) / 2 + (k : ℝ) + 1
    obtain ⟨uk, huk⟩ := hsob sk
    have hdistr : uk.toDistr = (u₀.toLp : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
      rw [← hu₀_distr]
      exact toDistr_eq_of_sobolevPairing_eq fun ψ ↦ by rw [huk ψ, hu₀ ψ]
    have hmem : TemperedDistribution.MemSobolev sk 2
        (u₀.toLp : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
      rw [← hdistr]
      exact uk.memSobolev_toDistr
    have hsk : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) + 2 * (k : ℝ) < 2 * sk := by
      rw [finrank_euclideanSpace_fin]
      dsimp [sk]
      linarith
    exact hmem.exists_contDiff_ae_eq hsk
  choose g hg_smooth hg_ae using hreg
  have hg_eq : ∀ k : ℕ, g k = g 0 := fun k ↦
    ((hg_smooth k).continuous.ae_eq_iff_eq volume (hg_smooth 0).continuous).mp
      ((hg_ae k).symm.trans (hg_ae 0))
  have hg0_smooth : ContDiff ℝ ∞ (g 0) :=
    contDiff_infty.mpr fun k ↦ hg_eq k ▸ hg_smooth k
  let ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (g 0 x).re
  have hρ₀_smooth : ContDiff ℝ ∞ ρ₀ := Complex.reCLM.contDiff.comp hg0_smooth
  refine ⟨ρ₀, hρ₀_smooth, fun φ hφ_smooth hφ_supp hφ_sub ↦ ?_⟩
  let φ_s : 𝓢(EuclideanSpace ℝ (Fin n), ℝ) := hφ_supp.toSchwartzMap hφ_smooth
  let ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := realToComplex φ_s
  have hχψ : ∀ x, realToComplex χ x * ψ x = (φ x : ℂ) := fun x ↦ by
    by_cases hx : x ∈ tsupport φ
    · have h1 : χ x = 1 := hχ_one x (hφ_sub hx)
      simp [ψ, φ_s, realToComplex_apply, h1]
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [ψ, φ_s, realToComplex_apply, h0]
  have hpair := hu₀ ψ
  simp_rw [hχψ] at hpair
  have hpair_eq : sobolevPairing 0 u₀ (SchwartzMap.toBesselPotentialSpaceCLM (-0) 2 ψ) =
      ∫ x, g 0 x * (φ x : ℂ) := by
    rw [sobolevPairing, ContinuousLinearMap.besselPotentialPairing_apply]
    refine integral_congr_ae ?_
    have hψ_lp : (SchwartzMap.toBesselPotentialSpaceCLM (-0 : ℝ) 2 ψ).toLp =ᵐ[volume]
        (ψ : _ → ℂ) := by
      rw [neg_zero, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
      exact ψ.coeFn_toLp 2 volume
    filter_upwards [hg_ae 0, hψ_lp] with x hx1 hx2
    simp only [ContinuousLinearMap.mul_apply', hx1, hx2, ψ, φ_s, realToComplex_apply,
      HasCompactSupport.toSchwartzMap_toFun]
  have hcmplx : ∫ x, (φ x : ℂ) ∂μ = ∫ x, g 0 x * (φ x : ℂ) := by
    rw [← hpair, hpair_eq]
  have hφ_int_μ : Integrable φ μ :=
    Integrable.of_bound hφ_smooth.continuous.aestronglyMeasurable
      (SchwartzMap.seminorm ℝ 0 0 φ_s)
      (.of_forall fun x ↦ SchwartzMap.norm_le_seminorm ℝ φ_s x)
  have hprod_int : Integrable (fun x ↦ g 0 x * (φ x : ℂ)) volume :=
    (hg0_smooth.continuous.mul
      (Complex.continuous_ofReal.comp hφ_smooth.continuous)).integrable_of_hasCompactSupport
      ((hφ_supp.comp_left Complex.ofReal_zero).mul_left)
  have hre := congrArg Complex.re hcmplx
  have hre_lhs : (∫ x, (φ x : ℂ) ∂μ).re = ∫ x, φ x ∂μ := by
    have h1 := Complex.ofRealCLM.integral_comp_comm hφ_int_μ
    change (∫ x, (φ x : ℂ) ∂μ).re = _
    rw [← show (Complex.ofRealCLM (∫ x, φ x ∂μ)) = ∫ x, (φ x : ℂ) ∂μ from h1.symm]
    rfl
  have hre_rhs : (∫ x, g 0 x * (φ x : ℂ)).re = ∫ x, φ x * ρ₀ x := by
    have h1 := Complex.reCLM.integral_comp_comm hprod_int
    change Complex.reCLM (∫ x, g 0 x * (φ x : ℂ)) = _
    rw [← h1]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [ρ₀, mul_comm]
  rw [← hre_lhs, hre, hre_rhs]

/-! ### Support locality, order-2 bound, and cutoff-regularized commutators -/

private lemma tsupport_lineDerivOp_subset (v : EuclideanSpace ℝ (Fin n))
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    tsupport ((∂_{v} u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : _ → ℂ) ⊆
      tsupport (u : _ → ℂ) := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
  by_contra hnot
  have hev : (u : _ → ℂ) =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hzero : (∂_{v} u) x = 0 := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hev.fderiv_eq]
    simp
  exact hx hzero

lemma tsupport_smulLeftCLM_subset_left (h u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    tsupport ((SchwartzMap.smulLeftCLM ℂ (h : _ → ℂ) u :
        𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : _ → ℂ) ⊆ tsupport (h : _ → ℂ) := by
  refine closure_mono fun x hx h0 ↦ hx ?_
  rw [SchwartzMap.smulLeftCLM_apply_apply h.hasTemperateGrowth, h0, zero_smul]

lemma hasCompactSupport_smulLeftCLM_left {h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hh : HasCompactSupport (h : _ → ℂ)) (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    HasCompactSupport ((SchwartzMap.smulLeftCLM ℂ (h : _ → ℂ) u :
      𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : _ → ℂ) :=
  hh.of_isClosed_subset (isClosed_tsupport _) (tsupport_smulLeftCLM_subset_left h u)

lemma hasCompactSupport_realToComplex {f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    (hf : HasCompactSupport (f : _ → ℝ)) :
    HasCompactSupport (realToComplex f : _ → ℂ) :=
  hf.comp_left Complex.ofReal_zero

lemma tsupport_realToComplex_subset (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    tsupport (realToComplex f : _ → ℂ) ⊆ tsupport (f : _ → ℝ) :=
  closure_mono fun x hx h0 ↦ hx (by simp [realToComplex_apply, h0])

lemma tsupport_actCLM_subset (X : SchwartzVecField n)
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    tsupport ((X.actCLM u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : _ → ℂ) ⊆
      tsupport (u : _ → ℂ) := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
  by_contra hnot
  have hzero : X.actCLM u x = 0 := by
    rw [SchwartzVecField.actCLM_apply, sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj0 : (∂_{EuclideanSpace.single j (1 : ℝ)} u) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hnot (tsupport_lineDerivOp_subset _ u hmem)
    rw [SchwartzMap.smulLeftCLM_apply_apply (realToComplex (X.comp j)).hasTemperateGrowth,
      hj0, smul_zero]
  exact hx hzero

lemma tsupport_stratonovichAdjCLM_subset {κ : Type*} [Fintype κ]
    (X : κ → SchwartzVecField n) (X₀_raw : SchwartzVecField n)
    (w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    tsupport ((stratonovichAdjCLM X X₀_raw w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : _ → ℂ) ⊆
      tsupport (w : _ → ℂ) := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
  by_contra hnot
  have h0 : X₀_raw.actCLM w x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hnot (tsupport_actCLM_subset X₀_raw w hmem)
  have hk : ∀ k : κ, (X k).actCLM ((X k).actCLM w) x = 0 := fun k ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦
      hnot (tsupport_actCLM_subset (X k) w (tsupport_actCLM_subset (X k) _ hmem))
  have hzero : stratonovichAdjCLM X X₀_raw w x = 0 := by
    rw [stratonovichAdjCLM_apply, sub_apply, neg_apply, smul_apply, sum_apply, h0, smul_zero,
      neg_zero, Finset.sum_eq_zero fun k _ ↦ hk k, sub_zero]
  exact hx hzero

lemma hasCompactSupport_stratonovichAdjCLM {κ : Type*} [Fintype κ]
    (X : κ → SchwartzVecField n) (X₀_raw : SchwartzVecField n)
    {w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hw : HasCompactSupport (w : _ → ℂ)) :
    HasCompactSupport ((stratonovichAdjCLM X X₀_raw w :
      𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : _ → ℂ) :=
  hw.of_isClosed_subset (isClosed_tsupport _) (tsupport_stratonovichAdjCLM_subset X X₀_raw w)

lemma smulLeftCLM_eq_self_of_tsupport_subset
    {η : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hη : ∀ x ∈ U, η x = 1) {w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hw : tsupport (w : _ → ℂ) ⊆ U) :
    SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ) w = w := by
  ext x
  rw [SchwartzMap.smulLeftCLM_apply_apply (realToComplex η).hasTemperateGrowth,
    realToComplex_apply, smul_eq_mul]
  by_cases hx : x ∈ tsupport (w : _ → ℂ)
  · rw [hη x (hw hx), Complex.ofReal_one, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- The second-order sum-of-squares operator `sumOfSquaresOp X X₀ c` maps `H^t` boundedly into
`H^{t - 2}`. -/
theorem exists_norm_sumOfSquaresOp_le {κ : Type*} [Fintype κ]
    (X : κ → SchwartzVecField n) (X₀ : SchwartzVecField n)
    (c : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (t - 2) 2 (sumOfSquaresOp X X₀ c u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  have hk_bd : ∀ k : κ, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (t - 2) 2
          (((X k).adjCLM ∘L (X k).actCLM) u)‖ ≤
        Ck * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := fun k ↦ by
    obtain ⟨C₁, hC₁0, hC₁⟩ := (X k).exists_norm_adjCLM_le (t - 1)
    obtain ⟨C₂, hC₂0, hC₂⟩ := (X k).exists_norm_actCLM_le t
    refine ⟨C₁ * C₂, mul_nonneg hC₁0 hC₂0, fun u ↦ ?_⟩
    have ht2 : t - 1 - 1 = t - 2 := by ring
    rw [ContinuousLinearMap.comp_apply, ← ht2]
    exact (hC₁ ((X k).actCLM u)).trans <| by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC₂ u) hC₁0
  choose Ck hCk0 hCk using hk_bd
  obtain ⟨C₀, hC₀0, hC₀⟩ := X₀.exists_norm_actCLM_le t
  obtain ⟨Cc, hCc0, hCc⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (t - 2) (realToComplex c)
  refine ⟨(∑ k : κ, Ck k) + C₀ + Cc,
    add_nonneg (add_nonneg (Finset.sum_nonneg fun k _ ↦ hCk0 k) hC₀0) hCc0, fun u ↦ ?_⟩
  rw [sumOfSquaresOp_apply, map_add, map_add, map_sum, add_mul, add_mul, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hCk k u)
    · exact (norm_toBesselPotentialSpaceCLM_mono (by linarith) _).trans (hC₀ u)
  · exact (hCc u).trans (mul_le_mul_of_nonneg_left
      (norm_toBesselPotentialSpaceCLM_mono (by linarith) u) hCc0)

/-- Uniform-in-`δ ∈ (0, 1]` first-commutator bound for `[Y, M_η ∘ regBesselOp s N δ]`. -/
theorem exists_norm_comm_actCLM_cutoff_regBesselOp_le
    (Y : SchwartzVecField n) (η : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (s : ℝ) (N : ℕ) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (t - s) 2
          ((Y.actCLM ∘L (SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ) ∘L
              regBesselOp s N δ) -
            (SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ) ∘L
              regBesselOp s N δ) ∘L Y.actCLM) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (t - s) (realToComplex (Y.actReal η))
  obtain ⟨Cη, hCη0, hCη⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (t - s) (realToComplex η)
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_comm_actCLM_regBesselOp_le Y s N t
  refine ⟨C₁ + Cη * C₂, add_nonneg hC₁0 (mul_nonneg hCη0 hC₂0), fun δ hδ u ↦ ?_⟩
  set Mη := SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ)
  set Q := regBesselOp (n := n) s N δ
  have hsplit : (Y.actCLM ∘L (Mη ∘L Q) - (Mη ∘L Q) ∘L Y.actCLM) u =
      SchwartzMap.smulLeftCLM ℂ (realToComplex (Y.actReal η) : _ → ℂ) (Q u) +
        Mη ((Y.actCLM ∘L Q - Q ∘L Y.actCLM) u) := by
    have hcomm := congrArg (fun L : 𝓢(_, ℂ) →L[ℂ] 𝓢(_, ℂ) ↦ L (Q u)) (Y.comm_actCLM_smulLeftCLM η)
    simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub] at hcomm ⊢
    rw [← hcomm]
    abel
  rw [hsplit, map_add, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hQ := norm_regBesselOp_le s N δ (t - s) u
    rw [sub_add_cancel] at hQ
    exact (hC₁ (Q u)).trans (mul_le_mul_of_nonneg_left hQ hC₁0)
  · exact (hCη _).trans <| by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC₂ δ hδ u) hCη0

/-- Uniform-in-`δ ∈ (0, 1]` first-commutator bound for `[Y^*, M_η ∘ regBesselOp s N δ]`. -/
theorem exists_norm_comm_adjCLM_cutoff_regBesselOp_le
    (Y : SchwartzVecField n) (η : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (s : ℝ) (N : ℕ) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (t - s) 2
          ((Y.adjCLM ∘L (SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ) ∘L
              regBesselOp s N δ) -
            (SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ) ∘L
              regBesselOp s N δ) ∘L Y.adjCLM) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (t - s) (realToComplex (Y.actReal η))
  obtain ⟨Cη, hCη0, hCη⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (t - s) (realToComplex η)
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_comm_adjCLM_regBesselOp_le Y s N t
  refine ⟨C₁ + Cη * C₂, add_nonneg hC₁0 (mul_nonneg hCη0 hC₂0), fun δ hδ u ↦ ?_⟩
  set Mη := SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ)
  set Q := regBesselOp (n := n) s N δ
  have hsplit : (Y.adjCLM ∘L (Mη ∘L Q) - (Mη ∘L Q) ∘L Y.adjCLM) u =
      -SchwartzMap.smulLeftCLM ℂ (realToComplex (Y.actReal η) : _ → ℂ) (Q u) +
        Mη ((Y.adjCLM ∘L Q - Q ∘L Y.adjCLM) u) := by
    have hcomm := congrArg (fun L : 𝓢(_, ℂ) →L[ℂ] 𝓢(_, ℂ) ↦ L (Q u)) (Y.comm_adjCLM_smulLeftCLM η)
    simp only [sub_apply, neg_apply, ContinuousLinearMap.comp_apply, map_sub] at hcomm ⊢
    rw [← hcomm]
    abel
  rw [hsplit, map_add, map_neg, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg]
    have hQ := norm_regBesselOp_le s N δ (t - s) u
    rw [sub_add_cancel] at hQ
    exact (hC₁ (Q u)).trans (mul_le_mul_of_nonneg_left hQ hC₁0)
  · exact (hCη _).trans <| by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC₂ δ hδ u) hCη0

/-- Uniform-in-`δ ∈ (0, 1]` commutator bound for `[M_h, M_η ∘ regBesselOp s N δ]`. -/
theorem exists_norm_comm_smulLeftCLM_cutoff_regBesselOp_le
    (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (η : 𝓢(EuclideanSpace ℝ (Fin n), ℝ))
    (s : ℝ) (N : ℕ) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (t - s) 2
          ((SchwartzMap.smulLeftCLM ℂ (h : _ → ℂ) ∘L
              (SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ) ∘L regBesselOp s N δ) -
            (SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ) ∘L regBesselOp s N δ) ∘L
              SchwartzMap.smulLeftCLM ℂ (h : _ → ℂ)) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  obtain ⟨Cη, hCη0, hCη⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (t - s) (realToComplex η)
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_iterComm_regBesselOp_le [h] s N t
  refine ⟨Cη * C₁, mul_nonneg hCη0 hC₁0, fun δ hδ u ↦ ?_⟩
  set Mh := SchwartzMap.smulLeftCLM ℂ (h : _ → ℂ)
  set Mη := SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ)
  set Q := regBesselOp (n := n) s N δ
  have hcomm_M : Mh ∘L Mη = Mη ∘L Mh := by
    ext v x
    simp only [Mh, Mη, ContinuousLinearMap.comp_apply,
      SchwartzMap.smulLeftCLM_apply_apply h.hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (realToComplex η).hasTemperateGrowth, smul_eq_mul]
    ring
  have hsplit : (Mh ∘L (Mη ∘L Q) - (Mη ∘L Q) ∘L Mh) u = -Mη (iterComm [h] Q u) := by
    have h1 := congrArg (fun L : 𝓢(_, ℂ) →L[ℂ] 𝓢(_, ℂ) ↦ L (Q u)) hcomm_M
    simp only [sub_apply, ContinuousLinearMap.comp_apply, iterComm_cons, iterComm_nil,
      map_sub] at h1 ⊢
    rw [h1]
    abel
  rw [hsplit, map_neg, norm_neg]
  refine (hCη _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hCη0
  have hmono := norm_toBesselPotentialSpaceCLM_mono (by linarith : t - s ≤ t - (s - 1))
    (iterComm [h] Q u)
  have hb := hC₁ δ hδ u
  have hlen : (([h] : List _).length : ℝ) = 1 := by simp
  rw [hlen] at hb
  exact hmono.trans hb

/-- Uniform-in-`δ ∈ (0, 1]` double-commutator bound for `[[Y^*, M_η ∘ regBesselOp s N δ], Y]`. -/
theorem exists_norm_doubleComm_adjCLM_actCLM_cutoff_regBesselOp_le
    (Y : SchwartzVecField n) (η : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (s : ℝ) (N : ℕ) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (t - s) 2
          ((((Y.adjCLM ∘L (SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ) ∘L
                regBesselOp s N δ) -
              (SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ) ∘L
                regBesselOp s N δ) ∘L Y.adjCLM) ∘L Y.actCLM -
            Y.actCLM ∘L (Y.adjCLM ∘L (SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ) ∘L
                regBesselOp s N δ) -
              (SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ) ∘L
                regBesselOp s N δ) ∘L Y.adjCLM)) u))‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  set f := Y.actReal η
  obtain ⟨Cf, hCf0, hCf⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (t - s) (realToComplex f)
  obtain ⟨Cff, hCff0, hCff⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (t - s) (realToComplex (Y.actReal f))
  obtain ⟨Cη, hCη0, hCη⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (t - s) (realToComplex η)
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_comm_actCLM_regBesselOp_le Y s N t
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_comm_adjCLM_regBesselOp_le Y s N t
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_norm_doubleComm_adjCLM_actCLM_regBesselOp_le Y Y s N t
  refine ⟨Cf * C₁ + Cff + Cη * C₃ + Cf * C₂, by positivity, fun δ hδ u ↦ ?_⟩
  set Mη := SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ)
  set Mf := SchwartzMap.smulLeftCLM ℂ (realToComplex f : _ → ℂ)
  set Mff := SchwartzMap.smulLeftCLM ℂ (realToComplex (Y.actReal f) : _ → ℂ)
  set Q := regBesselOp (n := n) s N δ
  set A := Mη ∘L Q
  set K := Y.adjCLM ∘L Q - Q ∘L Y.adjCLM
  have hKA : Y.adjCLM ∘L A - A ∘L Y.adjCLM = -Mf ∘L Q + Mη ∘L K := by
    ext v x
    have hc := congrArg (fun L : 𝓢(_, ℂ) →L[ℂ] 𝓢(_, ℂ) ↦ L (Q v) x) (Y.comm_adjCLM_smulLeftCLM η)
    simp only [A, K, Mη, Mf, f, sub_apply, add_apply, neg_apply, ContinuousLinearMap.comp_apply,
      map_sub] at hc ⊢
    linear_combination hc
  have hsplit : ((Y.adjCLM ∘L A - A ∘L Y.adjCLM) ∘L Y.actCLM -
        Y.actCLM ∘L (Y.adjCLM ∘L A - A ∘L Y.adjCLM)) u =
      Mf ((Y.actCLM ∘L Q - Q ∘L Y.actCLM) u) + Mff (Q u) +
        Mη ((K ∘L Y.actCLM - Y.actCLM ∘L K) u) - Mf (K u) := by
    rw [hKA]
    have hc1 := congrArg (fun L : 𝓢(_, ℂ) →L[ℂ] 𝓢(_, ℂ) ↦ L (Q u)) (Y.comm_actCLM_smulLeftCLM f)
    have hc2 := congrArg (fun L : 𝓢(_, ℂ) →L[ℂ] 𝓢(_, ℂ) ↦ L (K u)) (Y.comm_actCLM_smulLeftCLM η)
    simp only [sub_apply, add_apply, neg_apply, ContinuousLinearMap.comp_apply,
      map_add, map_sub, map_neg] at hc1 hc2 ⊢
    rw [← hc1, ← hc2]
    abel
  rw [hsplit, map_sub, map_add, map_add]
  have hb1 : ‖SchwartzMap.toBesselPotentialSpaceCLM (t - s) 2
      (Mf ((Y.actCLM ∘L Q - Q ∘L Y.actCLM) u))‖ ≤
      Cf * C₁ * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ :=
    (hCf _).trans <| by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC₁ δ hδ u) hCf0
  have hb2 : ‖SchwartzMap.toBesselPotentialSpaceCLM (t - s) 2 (Mff (Q u))‖ ≤
      Cff * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
    have hQ := norm_regBesselOp_le s N δ (t - s) u
    rw [sub_add_cancel] at hQ
    exact (hCff _).trans (mul_le_mul_of_nonneg_left hQ hCff0)
  have hb3 : ‖SchwartzMap.toBesselPotentialSpaceCLM (t - s) 2
      (Mη ((K ∘L Y.actCLM - Y.actCLM ∘L K) u))‖ ≤
      Cη * C₃ * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ :=
    (hCη _).trans <| by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC₃ δ hδ u) hCη0
  have hb4 : ‖SchwartzMap.toBesselPotentialSpaceCLM (t - s) 2 (Mf (K u))‖ ≤
      Cf * C₂ * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ :=
    (hCf _).trans <| by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC₂ δ hδ u) hCf0
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans ?_
  linarith

/-- Uniform-in-`δ ∈ (0, 1]` double-commutator bound for `[[Y, M_η ∘ regBesselOp s N δ], Y^*]`. -/
theorem exists_norm_doubleComm_actCLM_adjCLM_cutoff_regBesselOp_le
    (Y : SchwartzVecField n) (η : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (s : ℝ) (N : ℕ) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (t - s) 2
          ((((Y.actCLM ∘L (SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ) ∘L
                regBesselOp s N δ) -
              (SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ) ∘L
                regBesselOp s N δ) ∘L Y.actCLM) ∘L Y.adjCLM -
            Y.adjCLM ∘L (Y.actCLM ∘L (SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ) ∘L
                regBesselOp s N δ) -
              (SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ) ∘L
                regBesselOp s N δ) ∘L Y.actCLM)) u))‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  set f := Y.actReal η
  obtain ⟨Cf, hCf0, hCf⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (t - s) (realToComplex f)
  obtain ⟨Cff, hCff0, hCff⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (t - s) (realToComplex (Y.actReal f))
  obtain ⟨Cη, hCη0, hCη⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (t - s) (realToComplex η)
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_comm_actCLM_regBesselOp_le Y s N t
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_comm_adjCLM_regBesselOp_le Y s N t
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_norm_doubleComm_actCLM_adjCLM_regBesselOp_le Y Y s N t
  refine ⟨Cf * C₂ + Cff + Cη * C₃ + Cf * C₁, by positivity, fun δ hδ u ↦ ?_⟩
  set Mη := SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ)
  set Mf := SchwartzMap.smulLeftCLM ℂ (realToComplex f : _ → ℂ)
  set Mff := SchwartzMap.smulLeftCLM ℂ (realToComplex (Y.actReal f) : _ → ℂ)
  set Q := regBesselOp (n := n) s N δ
  set A := Mη ∘L Q
  set L := Y.actCLM ∘L Q - Q ∘L Y.actCLM
  have hLA : Y.actCLM ∘L A - A ∘L Y.actCLM = Mf ∘L Q + Mη ∘L L := by
    ext v x
    have hc := congrArg (fun T : 𝓢(_, ℂ) →L[ℂ] 𝓢(_, ℂ) ↦ T (Q v) x) (Y.comm_actCLM_smulLeftCLM η)
    simp only [A, L, Mη, Mf, f, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
      map_sub] at hc ⊢
    linear_combination hc
  have hsplit : ((Y.actCLM ∘L A - A ∘L Y.actCLM) ∘L Y.adjCLM -
        Y.adjCLM ∘L (Y.actCLM ∘L A - A ∘L Y.actCLM)) u =
      -Mf ((Y.adjCLM ∘L Q - Q ∘L Y.adjCLM) u) + Mff (Q u) +
        Mη ((L ∘L Y.adjCLM - Y.adjCLM ∘L L) u) + Mf (L u) := by
    rw [hLA]
    have hc1 := congrArg (fun T : 𝓢(_, ℂ) →L[ℂ] 𝓢(_, ℂ) ↦ T (Q u)) (Y.comm_adjCLM_smulLeftCLM f)
    have hc2 := congrArg (fun T : 𝓢(_, ℂ) →L[ℂ] 𝓢(_, ℂ) ↦ T (L u)) (Y.comm_adjCLM_smulLeftCLM η)
    simp only [sub_apply, add_apply, neg_apply, ContinuousLinearMap.comp_apply,
      map_add, map_sub] at hc1 hc2 ⊢
    have h1' : Mff (Q u) = -(Y.adjCLM (Mf (Q u)) - Mf (Y.adjCLM (Q u))) := by
      rw [hc1]; abel
    have h2' : Mf (L u) = -(Y.adjCLM (Mη (L u)) - Mη (Y.adjCLM (L u))) := by
      rw [hc2]; abel
    rw [h1', h2']
    abel
  rw [hsplit, map_add, map_add, map_add, map_neg]
  have hb1 : ‖-SchwartzMap.toBesselPotentialSpaceCLM (t - s) 2
      (Mf ((Y.adjCLM ∘L Q - Q ∘L Y.adjCLM) u))‖ ≤
      Cf * C₂ * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
    rw [norm_neg]
    exact (hCf _).trans <| by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC₂ δ hδ u) hCf0
  have hb2 : ‖SchwartzMap.toBesselPotentialSpaceCLM (t - s) 2 (Mff (Q u))‖ ≤
      Cff * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
    have hQ := norm_regBesselOp_le s N δ (t - s) u
    rw [sub_add_cancel] at hQ
    exact (hCff _).trans (mul_le_mul_of_nonneg_left hQ hCff0)
  have hb3 : ‖SchwartzMap.toBesselPotentialSpaceCLM (t - s) 2
      (Mη ((L ∘L Y.adjCLM - Y.adjCLM ∘L L) u))‖ ≤
      Cη * C₃ * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ :=
    (hCη _).trans <| by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC₃ δ hδ u) hCη0
  have hb4 : ‖SchwartzMap.toBesselPotentialSpaceCLM (t - s) 2 (Mf (L u))‖ ≤
      Cf * C₁ * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ :=
    (hCf _).trans <| by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC₁ δ hδ u) hCf0
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans ?_
  linarith

end ProbabilityTheory
