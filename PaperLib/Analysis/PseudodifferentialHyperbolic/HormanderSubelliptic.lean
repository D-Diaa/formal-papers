module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.HormanderEnergy

import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

/-!
# Kohn's (1973) Subelliptic Estimates for Hörmander Sum-of-Squares Operators

Building on `HormanderEnergy`, this module completes Kohn's Sobolev commutator induction for
a smooth compactly supported sum-of-squares operator `P = X₀ + ∑ j, X_j² + c`:

1. **Drift bracket step** (`kohn_drift_ineq_I`, `kohn_bracket_drift`):
   if `‖Z v‖_{ε - 1} ≤ C (‖P v‖_0 + ‖v‖_0)` with `0 < ε ≤ 1/2`, then
   `‖[X₀, Z] v‖_{ε/4 - 1} ≤ C' (‖P v‖_0 + ‖v‖_0)`.
2. **Iterated Lie-bracket induction** (`InVFBracketSet`, `kohn_iterated_bracket`):
   every depth-`r` iterated bracket `W` of `X₀` and `X_j` satisfies
   `‖W v‖_{(1/2)^(2r+1) - 1} ≤ C (‖P v‖_0 + ‖v‖_0)`.
3. **Local subelliptic estimates** (`subelliptic_estimate_schwartz`, `subelliptic_estimate_H2`):
   if `n` depth-`r` brackets span `ℝⁿ` on `supp ψ`, then
   `‖ψ v‖_ε ≤ C (‖P v‖_0 + ‖v‖_0)` for `ε = (1/2)^(2r+1)` on `𝓢(ℝⁿ, ℂ)` and `H²(ℝⁿ, ℂ)`.
-/

public section

noncomputable section

open MeasureTheory Filter Real FourierTransform TemperedDistribution Set
open scoped ENNReal SchwartzMap BesselPotentialSpace RealInnerProductSpace LineDeriv ContDiff

namespace Hormander

variable {n : ℕ} {κ : Type*} [Fintype κ]

/-! ### Section 1: Helper Estimates for Kohn's Inequality I -/

private lemma kohn_drift_ineq_I_X0 (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) (Z : SmoothCompactVF n) {ε α : ℝ} (hε0 : 0 < ε) (_hε1 : ε ≤ 1 / 2)
    (hα : 0 < α)
    (hZ : ∃ C_Z : ℝ, 0 ≤ C_Z ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm (ε - 1) (Z.vfOpSchwartz v) ≤
          C_Z * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v)) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ v : 𝓢(Rn n, ℂ),
        ‖hInner (commOp X₀.vfOpSchwartz
            ((besselOpSchwartz (ε / 2 - 1)).comp Z.vfOpSchwartz) v)
            (besselOpSchwartz (ε / 2 - 1) (Z.vfOpSchwartz v))‖ ≤
          α * hNorm (ε / 4 - 1) ((X₀.lieBracket Z).vfOpSchwartz v) ^ 2 +
            K * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v) ^ 2 := by
  let s : ℝ := ε / 2 - 1
  obtain ⟨CZ, hCZ0, hCZ⟩ := hZ
  obtain ⟨CX0b, hCX0b0, hCX0b⟩ := exists_hNorm_commOp_vf_bessel X₀ s s
  refine ⟨CX0b * CZ ^ 2 + CZ ^ 2 / (4 * α), by positivity, fun v ↦ ?_⟩
  let M : ℝ := hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v
  have hM0 : 0 ≤ M := add_nonneg (hNorm_nonneg 0 _) (hNorm_nonneg 0 _)
  have hs_le : s ≤ ε - 1 := by dsimp only [s]; linarith
  have hZs : hNorm s (Z.vfOpSchwartz v) ≤ CZ * M := (hNorm_mono hs_le _).trans (hCZ v)
  have hTv : hNorm 0 (besselOpSchwartz s (Z.vfOpSchwartz v)) ≤ CZ * M := by
    rw [hNorm_besselOpSchwartz_eq, zero_add]; exact hZs
  rw [commOp_comp_right, commOp_vfOpSchwartz, hInner_add_left]
  have h3a :
      ‖hInner (commOp X₀.vfOpSchwartz (besselOpSchwartz s) (Z.vfOpSchwartz v))
          (besselOpSchwartz s (Z.vfOpSchwartz v))‖ ≤ CX0b * CZ ^ 2 * M ^ 2 := by
    have hc := hCX0b (Z.vfOpSchwartz v)
    rw [sub_self] at hc
    calc _ ≤ _ := norm_hInner_le _ _
      _ ≤ (CX0b * (CZ * M)) * (CZ * M) :=
          mul_le_mul (hc.trans (mul_le_mul_of_nonneg_left hZs hCX0b0)) hTv
            (hNorm_nonneg 0 _) (mul_nonneg hCX0b0 (mul_nonneg hCZ0 hM0))
      _ = CX0b * CZ ^ 2 * M ^ 2 := by ring
  have h3b :
      ‖hInner (besselOpSchwartz s ((X₀.lieBracket Z).vfOpSchwartz v))
          (besselOpSchwartz s (Z.vfOpSchwartz v))‖ ≤
        α * hNorm (ε / 4 - 1) ((X₀.lieBracket Z).vfOpSchwartz v) ^ 2 +
          CZ ^ 2 / (4 * α) * M ^ 2 := by
    rw [hInner_besselOpSchwartz_left, besselOpSchwartz_comp]
    have hss : s + s = ε - 2 := by dsimp only [s]; ring
    rw [hss]
    have hdu := norm_hInner_le_hNorm (ε / 4 - 1)
      ((X₀.lieBracket Z).vfOpSchwartz v) (besselOpSchwartz (ε - 2) (Z.vfOpSchwartz v))
    have hneg : -(ε / 4 - 1) = 1 - ε / 4 := by ring
    rw [hneg, hNorm_besselOpSchwartz_eq] at hdu
    have h34 : 1 - ε / 4 + (ε - 2) ≤ ε - 1 := by linarith
    have hZ34 : hNorm (1 - ε / 4 + (ε - 2)) (Z.vfOpSchwartz v) ≤ CZ * M :=
      (hNorm_mono h34 _).trans (hCZ v)
    have hprod : ‖hInner ((X₀.lieBracket Z).vfOpSchwartz v)
          (besselOpSchwartz (ε - 2) (Z.vfOpSchwartz v))‖ ≤
        hNorm (ε / 4 - 1) ((X₀.lieBracket Z).vfOpSchwartz v) * (CZ * M) :=
      hdu.trans (mul_le_mul_of_nonneg_left hZ34 (hNorm_nonneg _ _))
    have hyoung := mul_le_young (a := hNorm (ε / 4 - 1) ((X₀.lieBracket Z).vfOpSchwartz v))
      (b := CZ * M) hα
    have heq : (CZ * M) ^ 2 / (4 * α) = CZ ^ 2 / (4 * α) * M ^ 2 := by ring
    rw [heq] at hyoung
    exact hprod.trans hyoung
  exact (norm_add_le _ _).trans (by linarith)

private lemma kohn_drift_ineq_I_Xj (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) (Z : SmoothCompactVF n) (j : κ) {ε θ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hθ : 0 < θ)
    (hZ : ∃ C_Z : ℝ, 0 ≤ C_Z ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm (ε - 1) (Z.vfOpSchwartz v) ≤
          C_Z * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v)) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ v : 𝓢(Rn n, ℂ),
        let T := (besselOpSchwartz (ε / 2 - 1)).comp Z.vfOpSchwartz
        ‖hInner ((2 : ℂ) • (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz T v) -
            commOp (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz T) v) (T v)‖ ≤
          θ * hNorm 0 ((X j).vfOpSchwartz (T v)) ^ 2 +
            K * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v) ^ 2 := by
  let s : ℝ := ε / 2 - 1
  let T : 𝓢(Rn n, ℂ) →L[ℂ] 𝓢(Rn n, ℂ) := (besselOpSchwartz s).comp Z.vfOpSchwartz
  obtain ⟨CZ, hCZ0, hCZ⟩ := hZ
  obtain ⟨Cbr, hCbr0, hCbr⟩ := kohn_bracket_vf X₀ X c j Z hε0 hε1 ⟨CZ, hCZ0, hCZ⟩
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_hNorm_commOp_vf_bessel (X j) s s
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_hNorm_doubleCommOp_vf_bessel (X j) (X j) s s
  obtain ⟨C₂br, hC₂br0, hC₂br⟩ :=
    ((X j).lieBracket ((X j).lieBracket Z)).exists_hNorm_vfOpSchwartz_le 0
  obtain ⟨D, hD0, hD⟩ := exists_hNorm_smulLeftCLM_le 0 (X j).div
  let A : ℝ := B₁ * CZ + Cbr
  have hA0 : 0 ≤ A := add_nonneg (mul_nonneg hB₁0 hCZ0) hCbr0
  let K : ℝ := A ^ 2 / θ + 2 * A * D * CZ + B₂ * CZ ^ 2 + 2 * B₁ * Cbr * CZ + C₂br * CZ
  refine ⟨K, by positivity, fun v ↦ ?_⟩
  let M : ℝ := hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v
  have hM0 : 0 ≤ M := add_nonneg (hNorm_nonneg 0 _) (hNorm_nonneg 0 _)
  have hs_le : s ≤ ε - 1 := by dsimp only [s]; linarith
  have hZs : hNorm s (Z.vfOpSchwartz v) ≤ CZ * M := (hNorm_mono hs_le _).trans (hCZ v)
  have hTv : hNorm 0 (T v) ≤ CZ * M := by
    change hNorm 0 (besselOpSchwartz s (Z.vfOpSchwartz v)) ≤ CZ * M
    rw [hNorm_besselOpSchwartz_eq, zero_add]; exact hZs
  change ‖hInner ((2 : ℂ) • (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz T v) -
      commOp (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz T) v) (T v)‖ ≤
    θ * hNorm 0 ((X j).vfOpSchwartz (T v)) ^ 2 + K * M ^ 2
  rw [hInner_sub_left]
  have hc1 : hNorm 0 (commOp (X j).vfOpSchwartz T v) ≤ A * M := by
    rw [commOp_comp_right, commOp_vfOpSchwartz]
    have ha := hB₁ (Z.vfOpSchwartz v)
    rw [sub_self] at ha
    have hb : hNorm 0 (besselOpSchwartz s (((X j).lieBracket Z).vfOpSchwartz v)) ≤ Cbr * M := by
      rw [hNorm_besselOpSchwartz_eq, zero_add]; exact hCbr v
    calc _ ≤ hNorm 0 (commOp (X j).vfOpSchwartz (besselOpSchwartz s) (Z.vfOpSchwartz v)) +
            hNorm 0 (besselOpSchwartz s (((X j).lieBracket Z).vfOpSchwartz v)) :=
          hNorm_add_le _ _ _
      _ ≤ B₁ * (CZ * M) + Cbr * M :=
          add_le_add (ha.trans (mul_le_mul_of_nonneg_left hZs hB₁0)) hb
      _ = A * M := by dsimp only [A]; ring
  have h4a :
      ‖hInner ((2 : ℂ) • (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz T v)) (T v)‖ ≤
        θ * hNorm 0 ((X j).vfOpSchwartz (T v)) ^ 2 + (A ^ 2 / θ + 2 * A * D * CZ) * M ^ 2 := by
    rw [hInner_two_smul_left, (X j).hInner_vfOpSchwartz_left, norm_mul, Complex.norm_ofNat]
    have hadj : hNorm 0 ((X j).vfAdjointSchwartz (T v)) ≤
        hNorm 0 ((X j).vfOpSchwartz (T v)) + D * CZ * M := by
      rw [(X j).vfAdjointSchwartz_apply]
      calc _ ≤ hNorm 0 (-(X j).vfOpSchwartz (T v)) +
              hNorm 0 (SchwartzMap.smulLeftCLM ℂ ((X j).div : Rn n → ℂ) (T v)) :=
            hNorm_sub_le _ _ _
        _ ≤ hNorm 0 ((X j).vfOpSchwartz (T v)) + D * (CZ * M) := by
            rw [hNorm_neg]
            exact add_le_add le_rfl ((hD (T v)).trans (mul_le_mul_of_nonneg_left hTv hD0))
        _ = hNorm 0 ((X j).vfOpSchwartz (T v)) + D * CZ * M := by ring
    have hprod : 2 * ‖hInner (commOp (X j).vfOpSchwartz T v)
          ((X j).vfAdjointSchwartz (T v))‖ ≤
        2 * (A * M) * (hNorm 0 ((X j).vfOpSchwartz (T v)) + D * CZ * M) := by
      have h := (norm_hInner_le _ _).trans
        (mul_le_mul hc1 hadj (hNorm_nonneg 0 _) (mul_nonneg hA0 hM0))
      linarith
    have hyoung := two_mul_le_young (a := A * M) (b := hNorm 0 ((X j).vfOpSchwartz (T v))) hθ
    have hdiv_eq : (A * M) ^ 2 / θ = A ^ 2 / θ * M ^ 2 := by ring
    rw [hdiv_eq] at hyoung
    linarith
  have h4b : ‖hInner (commOp (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz T) v) (T v)‖ ≤
      (B₂ * CZ ^ 2 + 2 * B₁ * Cbr * CZ + C₂br * CZ) * M ^ 2 := by
    rw [doubleCommOp_comp_right, commOp_vfOpSchwartz, commOp_vfOpSchwartz,
      hInner_add_left, hInner_add_left]
    have hp1 : ‖hInner (commOp (X j).vfOpSchwartz
          (commOp (X j).vfOpSchwartz (besselOpSchwartz s)) (Z.vfOpSchwartz v)) (T v)‖ ≤
        B₂ * CZ ^ 2 * M ^ 2 := by
      have h := hB₂ (Z.vfOpSchwartz v)
      rw [sub_self] at h
      calc _ ≤ _ := norm_hInner_le _ _
        _ ≤ (B₂ * (CZ * M)) * (CZ * M) :=
            mul_le_mul (h.trans (mul_le_mul_of_nonneg_left hZs hB₂0)) hTv
              (hNorm_nonneg 0 _) (mul_nonneg hB₂0 (mul_nonneg hCZ0 hM0))
        _ = B₂ * CZ ^ 2 * M ^ 2 := by ring
    have hp2 : ‖hInner ((2 : ℂ) • commOp (X j).vfOpSchwartz (besselOpSchwartz s)
          (((X j).lieBracket Z).vfOpSchwartz v)) (T v)‖ ≤
        2 * B₁ * Cbr * CZ * M ^ 2 := by
      have h := hB₁ (((X j).lieBracket Z).vfOpSchwartz v)
      rw [sub_self] at h
      have hsm : hNorm 0 ((2 : ℂ) • commOp (X j).vfOpSchwartz (besselOpSchwartz s)
            (((X j).lieBracket Z).vfOpSchwartz v)) ≤ 2 * B₁ * Cbr * M := by
        rw [hNorm_smul, Complex.norm_ofNat]
        calc _ ≤ 2 * (B₁ * (Cbr * M)) :=
              mul_le_mul_of_nonneg_left
                (h.trans (mul_le_mul_of_nonneg_left (hCbr v) hB₁0)) zero_le_two
          _ = 2 * B₁ * Cbr * M := by ring
      calc _ ≤ _ := norm_hInner_le _ _
        _ ≤ (2 * B₁ * Cbr * M) * (CZ * M) :=
            mul_le_mul hsm hTv (hNorm_nonneg 0 _) (by positivity)
        _ = 2 * B₁ * Cbr * CZ * M ^ 2 := by ring
    have hp3 : ‖hInner (besselOpSchwartz s
          (((X j).lieBracket ((X j).lieBracket Z)).vfOpSchwartz v)) (T v)‖ ≤
        C₂br * CZ * M ^ 2 := by
      change ‖hInner (besselOpSchwartz s
          (((X j).lieBracket ((X j).lieBracket Z)).vfOpSchwartz v))
          (besselOpSchwartz s (Z.vfOpSchwartz v))‖ ≤ _
      rw [hInner_besselOpSchwartz_left, besselOpSchwartz_comp]
      have hss : s + s = ε - 2 := by dsimp only [s]; ring
      rw [hss]
      have hdu := norm_hInner_le_hNorm (-1)
        (((X j).lieBracket ((X j).lieBracket Z)).vfOpSchwartz v)
        (besselOpSchwartz (ε - 2) (Z.vfOpSchwartz v))
      rw [neg_neg, hNorm_besselOpSchwartz_eq] at hdu
      have h12 : 1 + (ε - 2) = ε - 1 := by ring
      rw [h12] at hdu
      have hc2 := hC₂br v
      rw [zero_sub] at hc2
      have hc2M : hNorm (-1) (((X j).lieBracket ((X j).lieBracket Z)).vfOpSchwartz v) ≤
          C₂br * M :=
        hc2.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hNorm_nonneg 0 _)) hC₂br0)
      calc _ ≤ hNorm (-1) (((X j).lieBracket ((X j).lieBracket Z)).vfOpSchwartz v) *
              hNorm (ε - 1) (Z.vfOpSchwartz v) := hdu
        _ ≤ (C₂br * M) * (CZ * M) :=
            mul_le_mul hc2M (hCZ v) (hNorm_nonneg _ _) (mul_nonneg hC₂br0 hM0)
        _ = C₂br * CZ * M ^ 2 := by ring
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (by linarith only [hp1, hp2, hp3])
  exact (norm_sub_le _ _).trans (by dsimp only [K]; linarith)

/-- **Kohn's Inequality I**: controls `∑ j (‖X_j Z v‖_{ε/2 - 1}² + ‖Z X_j v‖_{ε/2 - 1}²)` by
`η ‖[X₀, Z] v‖_{ε/4 - 1}² + C_η (‖P v‖_0 + ‖v‖_0)²` for any `η > 0`. -/
private lemma kohn_drift_ineq_I (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) (Z : SmoothCompactVF n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hZ : ∃ C_Z : ℝ, 0 ≤ C_Z ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm (ε - 1) (Z.vfOpSchwartz v) ≤
          C_Z * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v)) :
    ∀ η : ℝ, 0 < η →
      ∃ C_η : ℝ, 0 ≤ C_η ∧
        ∀ v : 𝓢(Rn n, ℂ),
          ∑ j : κ,
              (hNorm (ε / 2 - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) ^ 2 +
                hNorm (ε / 2 - 1) (Z.vfOpSchwartz ((X j).vfOpSchwartz v)) ^ 2) ≤
            η * hNorm (ε / 4 - 1) ((X₀.lieBracket Z).vfOpSchwartz v) ^ 2 +
              C_η * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v) ^ 2 := by
  intro η hη
  let s : ℝ := ε / 2 - 1
  let T : 𝓢(Rn n, ℂ) →L[ℂ] 𝓢(Rn n, ℂ) := (besselOpSchwartz s).comp Z.vfOpSchwartz
  obtain ⟨C₀, hC₀0, hC₀⟩ := basic_energy_schwartz X₀ X c
  obtain ⟨CZ, hCZ0, hCZ⟩ := hZ
  obtain ⟨CZadj, hCZadj0, hCZadj⟩ := Z.exists_hNorm_vfAdjointSchwartz_le 1
  obtain ⟨Cc, hCc0, hCc⟩ := exists_hNorm_comm_smul_besselVF c Z 0 s
  let θ : ℝ := 1 / (2 * max C₀ 1)
  have hθpos : 0 < θ := by positivity
  have hC0θ : C₀ * θ ≤ 1 / 2 := by
    dsimp only [θ]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) zero_lt_two]
    nlinarith [le_max_left C₀ 1]
  let α : ℝ := η / (12 * max C₀ 1)
  have hαpos : 0 < α := by positivity
  have h2C0α : 6 * (2 * C₀ * α) ≤ η := by
    dsimp only [α]
    have hmax : (0 : ℝ) < max C₀ 1 := by positivity
    rw [show 6 * (2 * C₀ * (η / (12 * max C₀ 1))) = η * (C₀ / max C₀ 1) by ring]
    have hdiv : C₀ / max C₀ 1 ≤ 1 := (div_le_one hmax).mpr (le_max_left _ _)
    nlinarith
  obtain ⟨KX0, hKX00, hKX0⟩ := kohn_drift_ineq_I_X0 X₀ X c Z hε0 hε1 hαpos ⟨CZ, hCZ0, hCZ⟩
  have hXj_each : ∀ j : κ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ v : 𝓢(Rn n, ℂ),
        ‖hInner ((2 : ℂ) • (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz T v) -
            commOp (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz T) v) (T v)‖ ≤
          θ * hNorm 0 ((X j).vfOpSchwartz (T v)) ^ 2 +
            K * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v) ^ 2 :=
    fun j ↦ kohn_drift_ineq_I_Xj X₀ X c Z j hε0 hε1 hθpos ⟨CZ, hCZ0, hCZ⟩
  have hbr_each : ∀ j : κ, ∃ Cbr : ℝ, 0 ≤ Cbr ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm s (((X j).lieBracket Z).vfOpSchwartz v) ≤
          Cbr * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v) :=
    fun j ↦ kohn_bracket_vf X₀ X c j Z hε0 hε1 ⟨CZ, hCZ0, hCZ⟩
  have hXjb_each : ∀ j : κ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ u : 𝓢(Rn n, ℂ),
        hNorm (s - s) (commOp (X j).vfOpSchwartz (besselOpSchwartz s) u) ≤ B * hNorm s u :=
    fun j ↦ exists_hNorm_commOp_vf_bessel (X j) s s
  choose KXj hKXj0 hKXj using hXj_each
  choose Cbr hCbr0 hCbr using hbr_each
  choose B₁ hB₁0 hB₁ using hXjb_each
  let K_en : ℝ := CZadj * CZ + Cc * CZ + KX0 + CZ ^ 2 + ∑ j : κ, KXj j
  have hKen0 : 0 ≤ K_en :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hCZadj0 hCZ0)
      (mul_nonneg hCc0 hCZ0)) hKX00) (sq_nonneg _))
      (Finset.sum_nonneg fun j _ ↦ hKXj0 j)
  let C_out : ℝ :=
    6 * (2 * C₀ * K_en) + ∑ j : κ, (6 * (B₁ j * CZ) ^ 2 + 2 * Cbr j ^ 2)
  have hCout0 : 0 ≤ C_out :=
    add_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ by positivity)
  refine ⟨C_out, hCout0, fun v ↦ ?_⟩
  let P := sumOfSquaresSchwartz X₀ X c
  let M : ℝ := hNorm 0 (P v) + hNorm 0 v
  have hM0 : 0 ≤ M := add_nonneg (hNorm_nonneg 0 _) (hNorm_nonneg 0 _)
  have hs_le : s ≤ ε - 1 := by dsimp only [s]; linarith
  have hZs : hNorm s (Z.vfOpSchwartz v) ≤ CZ * M := (hNorm_mono hs_le _).trans (hCZ v)
  have hTv : hNorm 0 (T v) ≤ CZ * M := by
    change hNorm 0 (besselOpSchwartz s (Z.vfOpSchwartz v)) ≤ CZ * M
    rw [hNorm_besselOpSchwartz_eq, zero_add]; exact hZs
  have hB_TP : ‖hInner (T (P v)) (T v)‖ ≤ CZadj * CZ * M ^ 2 := by
    have heq : hInner (T (P v)) (T v) =
        hInner (P v) (Z.vfAdjointSchwartz (besselOpSchwartz (ε - 2) (Z.vfOpSchwartz v))) := by
      change hInner (besselOpSchwartz s (Z.vfOpSchwartz (P v)))
          (besselOpSchwartz s (Z.vfOpSchwartz v)) = _
      rw [hInner_besselOpSchwartz_left, besselOpSchwartz_comp, Z.hInner_vfOpSchwartz_left]
      have hss : s + s = ε - 2 := by dsimp only [s]; ring
      rw [hss]
    rw [heq]
    have hZad : hNorm 0 (Z.vfAdjointSchwartz (besselOpSchwartz (ε - 2) (Z.vfOpSchwartz v))) ≤
        CZadj * CZ * M := by
      have h1 := hCZadj (besselOpSchwartz (ε - 2) (Z.vfOpSchwartz v))
      rw [sub_self, hNorm_besselOpSchwartz_eq] at h1
      have h12 : 1 + (ε - 2) = ε - 1 := by ring
      rw [h12] at h1
      calc _ ≤ CZadj * hNorm (ε - 1) (Z.vfOpSchwartz v) := h1
        _ ≤ CZadj * (CZ * M) := mul_le_mul_of_nonneg_left (hCZ v) hCZadj0
        _ = CZadj * CZ * M := by ring
    calc _ ≤ hNorm 0 (P v) *
            hNorm 0 (Z.vfAdjointSchwartz (besselOpSchwartz (ε - 2) (Z.vfOpSchwartz v))) :=
          norm_hInner_le _ _
      _ ≤ M * (CZadj * CZ * M) :=
          mul_le_mul (le_add_of_nonneg_right (hNorm_nonneg 0 v)) hZad (hNorm_nonneg 0 _) hM0
      _ = CZadj * CZ * M ^ 2 := by ring
  have hB_c : ‖hInner (commOp (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ)) T v) (T v)‖ ≤
      Cc * CZ * M ^ 2 := by
    have h1 : hNorm 0 (commOp (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ)) T v) ≤ Cc * M := by
      have hc := hCc v
      have hle : 0 + s ≤ 0 := by dsimp only [s]; linarith
      exact (hc.trans (mul_le_mul_of_nonneg_left (hNorm_mono hle v) hCc0)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hNorm_nonneg 0 _)) hCc0)
    calc _ ≤ _ := norm_hInner_le _ _
      _ ≤ (Cc * M) * (CZ * M) := mul_le_mul h1 hTv (hNorm_nonneg 0 _) (mul_nonneg hCc0 hM0)
      _ = Cc * CZ * M ^ 2 := by ring
  have hinner_P : ‖hInner (P (T v)) (T v)‖ + hNorm 0 (T v) ^ 2 ≤
      θ * ∑ j : κ, hNorm 0 ((X j).vfOpSchwartz (T v)) ^ 2 +
        α * hNorm (ε / 4 - 1) ((X₀.lieBracket Z).vfOpSchwartz v) ^ 2 + K_en * M ^ 2 := by
    rw [show P (T v) = _ from sumOfSquaresSchwartz_comm_expand X₀ X c T v,
      hInner_add_left, hInner_add_left, hInner_add_left, hInner_sum_left]
    have htri :
        ‖hInner (T (P v)) (T v) + hInner (commOp X₀.vfOpSchwartz T v) (T v) +
            (∑ j : κ, hInner ((2 : ℂ) • (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz T v) -
                commOp (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz T) v) (T v)) +
            hInner (commOp (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ)) T v) (T v)‖ ≤
          ‖hInner (T (P v)) (T v)‖ + ‖hInner (commOp X₀.vfOpSchwartz T v) (T v)‖ +
            (∑ j : κ, ‖hInner ((2 : ℂ) • (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz T v) -
                commOp (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz T) v) (T v)‖) +
            ‖hInner (commOp (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ)) T v) (T v)‖ := by
      have t1 := norm_add_le
        (hInner (T (P v)) (T v) + hInner (commOp X₀.vfOpSchwartz T v) (T v) +
          ∑ j : κ, hInner ((2 : ℂ) • (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz T v) -
            commOp (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz T) v) (T v))
        (hInner (commOp (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ)) T v) (T v))
      have t2 := norm_add_le
        (hInner (T (P v)) (T v) + hInner (commOp X₀.vfOpSchwartz T v) (T v))
        (∑ j : κ, hInner ((2 : ℂ) • (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz T v) -
          commOp (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz T) v) (T v))
      have t3 := norm_add_le (hInner (T (P v)) (T v)) (hInner (commOp X₀.vfOpSchwartz T v) (T v))
      have t4 := norm_sum_le Finset.univ fun j : κ ↦
        hInner ((2 : ℂ) • (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz T v) -
          commOp (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz T) v) (T v)
      linarith
    have hsum_j :
        ∑ j : κ, ‖hInner ((2 : ℂ) • (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz T v) -
            commOp (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz T) v) (T v)‖ ≤
          θ * ∑ j : κ, hNorm 0 ((X j).vfOpSchwartz (T v)) ^ 2 +
            (∑ j : κ, KXj j) * M ^ 2 := by
      calc _ ≤ ∑ j : κ, (θ * hNorm 0 ((X j).vfOpSchwartz (T v)) ^ 2 + KXj j * M ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ hKXj j v
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hTv_sq : hNorm 0 (T v) ^ 2 ≤ CZ ^ 2 * M ^ 2 := by
      nlinarith only [hNorm_nonneg 0 (T v), hTv, mul_nonneg hCZ0 hM0]
    have hB_X0 := hKX0 v
    change ‖hInner (commOp X₀.vfOpSchwartz T v) (T v)‖ ≤
        α * hNorm (ε / 4 - 1) ((X₀.lieBracket Z).vfOpSchwartz v) ^ 2 + KX0 * M ^ 2 at hB_X0
    dsimp only [K_en]
    linarith only [htri, hB_TP, hB_X0, hsum_j, hB_c, hTv_sq]
  have henergy := (hC₀ (T v)).trans (mul_le_mul_of_nonneg_left hinner_P hC₀0)
  have hXT_sum :
      ∑ j : κ, hNorm 0 ((X j).vfOpSchwartz (T v)) ^ 2 ≤
        2 * C₀ * α * hNorm (ε / 4 - 1) ((X₀.lieBracket Z).vfOpSchwartz v) ^ 2 +
          2 * C₀ * K_en * M ^ 2 := by
    have hS0 : 0 ≤ ∑ j : κ, hNorm 0 ((X j).vfOpSchwartz (T v)) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    nlinarith only [henergy, hC0θ, hS0]
  have hterm_j (j : κ) :
      hNorm s ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) ^ 2 +
          hNorm s (Z.vfOpSchwartz ((X j).vfOpSchwartz v)) ^ 2 ≤
        6 * hNorm 0 ((X j).vfOpSchwartz (T v)) ^ 2 +
          (6 * (B₁ j * CZ) ^ 2 + 2 * Cbr j ^ 2) * M ^ 2 := by
    have hXZ : hNorm s ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) ≤
        hNorm 0 ((X j).vfOpSchwartz (T v)) + B₁ j * CZ * M := by
      have h0 : hNorm s ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) =
          hNorm 0 (besselOpSchwartz s ((X j).vfOpSchwartz (Z.vfOpSchwartz v))) := by
        rw [hNorm_besselOpSchwartz_eq, zero_add]
      rw [h0]
      have hsp : besselOpSchwartz s ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) =
          (X j).vfOpSchwartz (T v) -
            commOp (X j).vfOpSchwartz (besselOpSchwartz s) (Z.vfOpSchwartz v) := by
        simp only [T, commOp_apply, ContinuousLinearMap.comp_apply]; abel
      rw [hsp]
      have hb := hB₁ j (Z.vfOpSchwartz v)
      rw [sub_self] at hb
      calc _ ≤ hNorm 0 ((X j).vfOpSchwartz (T v)) +
              hNorm 0 (commOp (X j).vfOpSchwartz (besselOpSchwartz s) (Z.vfOpSchwartz v)) :=
            hNorm_sub_le _ _ _
        _ ≤ hNorm 0 ((X j).vfOpSchwartz (T v)) + B₁ j * (CZ * M) :=
            add_le_add le_rfl (hb.trans (mul_le_mul_of_nonneg_left hZs (hB₁0 j)))
        _ = hNorm 0 ((X j).vfOpSchwartz (T v)) + B₁ j * CZ * M := by ring
    have hZX : hNorm s (Z.vfOpSchwartz ((X j).vfOpSchwartz v)) ≤
        hNorm s ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) + Cbr j * M := by
      have hsp : Z.vfOpSchwartz ((X j).vfOpSchwartz v) =
          (X j).vfOpSchwartz (Z.vfOpSchwartz v) - ((X j).lieBracket Z).vfOpSchwartz v := by
        rw [(X j).vfOpSchwartz_lieBracket Z v]; abel
      rw [hsp]
      exact (hNorm_sub_le _ _ _).trans (add_le_add le_rfl (hCbr j v))
    have h1sq : hNorm s ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) ^ 2 ≤
        2 * hNorm 0 ((X j).vfOpSchwartz (T v)) ^ 2 + 2 * (B₁ j * CZ * M) ^ 2 := by
      nlinarith only [hXZ, hNorm_nonneg s ((X j).vfOpSchwartz (Z.vfOpSchwartz v)),
        sq_nonneg (hNorm 0 ((X j).vfOpSchwartz (T v)) - B₁ j * CZ * M)]
    have h2sq : hNorm s (Z.vfOpSchwartz ((X j).vfOpSchwartz v)) ^ 2 ≤
        2 * hNorm s ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) ^ 2 + 2 * (Cbr j * M) ^ 2 := by
      nlinarith only [hZX, hNorm_nonneg s (Z.vfOpSchwartz ((X j).vfOpSchwartz v)),
        sq_nonneg (hNorm s ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) - Cbr j * M)]
    have hring : 6 * (B₁ j * CZ * M) ^ 2 + 2 * (Cbr j * M) ^ 2 =
        (6 * (B₁ j * CZ) ^ 2 + 2 * Cbr j ^ 2) * M ^ 2 := by ring
    linarith only [h1sq, h2sq, hring]
  calc ∑ j : κ,
        (hNorm s ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) ^ 2 +
          hNorm s (Z.vfOpSchwartz ((X j).vfOpSchwartz v)) ^ 2)
      ≤ ∑ j : κ, (6 * hNorm 0 ((X j).vfOpSchwartz (T v)) ^ 2 +
          (6 * (B₁ j * CZ) ^ 2 + 2 * Cbr j ^ 2) * M ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ hterm_j j
    _ = 6 * (∑ j : κ, hNorm 0 ((X j).vfOpSchwartz (T v)) ^ 2) +
          (∑ j : κ, (6 * (B₁ j * CZ) ^ 2 + 2 * Cbr j ^ 2)) * M ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ 6 * (2 * C₀ * α * hNorm (ε / 4 - 1) ((X₀.lieBracket Z).vfOpSchwartz v) ^ 2 +
          2 * C₀ * K_en * M ^ 2) +
          (∑ j : κ, (6 * (B₁ j * CZ) ^ 2 + 2 * Cbr j ^ 2)) * M ^ 2 := by linarith only [hXT_sum]
    _ ≤ η * hNorm (ε / 4 - 1) ((X₀.lieBracket Z).vfOpSchwartz v) ^ 2 + C_out * M ^ 2 := by
        dsimp only [C_out]
        nlinarith only [h2C0α, sq_nonneg (hNorm (ε / 4 - 1) ((X₀.lieBracket Z).vfOpSchwartz v))]

/-! ### Section 2: Helper Estimates for the Drift Bracket Step -/

/-- General `L²` bound on `V^* (Λ^{r - 2} W v)` whenever `r ≤ 1` and `‖V v‖_{r - 1} ≤ C_V M`. -/
private lemma exists_hNorm_vfAdjoint_besselVF_le (X₀ : SmoothCompactVF n)
    (X : κ → SmoothCompactVF n) (c : 𝓢(Rn n, ℂ)) (V W : SmoothCompactVF n) {r : ℝ} (hr : r ≤ 1)
    (hV : ∃ C_V : ℝ, 0 ≤ C_V ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm (r - 1) (V.vfOpSchwartz v) ≤
          C_V * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v)) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm 0 (V.vfAdjointSchwartz (besselOpSchwartz (r - 2) (W.vfOpSchwartz v))) ≤
          K * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v) := by
  let Aop : 𝓢(Rn n, ℂ) →L[ℂ] 𝓢(Rn n, ℂ) := (besselOpSchwartz (r - 2)).comp W.vfOpSchwartz
  obtain ⟨CV, hCV0, hCV⟩ := hV
  obtain ⟨CW, hCW0, hCW⟩ := W.exists_hNorm_vfOpSchwartz_le (r - 1)
  obtain ⟨Ccm, hCcm0, hCcm⟩ := exists_hNorm_comm_vf_besselVF V W 0 (r - 2)
  obtain ⟨Cdv, hCdv0, hCdv⟩ := exists_hNorm_smulLeftCLM_le 0 V.div
  refine ⟨CW * CV + Ccm + Cdv * CW, by positivity, fun v ↦ ?_⟩
  let M : ℝ := hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v
  have hA0 : hNorm 0 (Aop v) ≤ CW * M := by
    change hNorm 0 (besselOpSchwartz (r - 2) (W.vfOpSchwartz v)) ≤ CW * M
    rw [hNorm_besselOpSchwartz_eq, zero_add]
    have h := hCW v
    have heq : r - 1 - 1 = r - 2 := by ring
    rw [heq] at h
    exact (h.trans (mul_le_mul_of_nonneg_left (hNorm_mono (by linarith) v) hCW0)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hNorm_nonneg 0 _)) hCW0)
  rw [V.vfAdjointSchwartz_apply]
  have hVA : V.vfOpSchwartz (Aop v) =
      besselOpSchwartz (r - 2) (W.vfOpSchwartz (V.vfOpSchwartz v)) +
        commOp V.vfOpSchwartz Aop v := by
    simp only [Aop, commOp_apply, ContinuousLinearMap.comp_apply]; abel
  have h1 : hNorm 0 (besselOpSchwartz (r - 2) (W.vfOpSchwartz (V.vfOpSchwartz v))) ≤
      CW * CV * M := by
    rw [hNorm_besselOpSchwartz_eq, zero_add]
    have h := hCW (V.vfOpSchwartz v)
    have heq : r - 1 - 1 = r - 2 := by ring
    rw [heq] at h
    calc _ ≤ CW * hNorm (r - 1) (V.vfOpSchwartz v) := h
      _ ≤ CW * (CV * M) := mul_le_mul_of_nonneg_left (hCV v) hCW0
      _ = CW * CV * M := by ring
  have h2 : hNorm 0 (commOp V.vfOpSchwartz Aop v) ≤ Ccm * M := by
    have hc := hCcm v
    have hle : 0 + (r - 2) + 1 ≤ 0 := by linarith
    exact (hc.trans (mul_le_mul_of_nonneg_left (hNorm_mono hle v) hCcm0)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hNorm_nonneg 0 _)) hCcm0)
  have h3 : hNorm 0 (SchwartzMap.smulLeftCLM ℂ (V.div : Rn n → ℂ) (Aop v)) ≤ Cdv * CW * M := by
    calc _ ≤ Cdv * hNorm 0 (Aop v) := hCdv (Aop v)
      _ ≤ Cdv * (CW * M) := mul_le_mul_of_nonneg_left hA0 hCdv0
      _ = Cdv * CW * M := by ring
  calc _ ≤ hNorm 0 (-V.vfOpSchwartz (Aop v)) +
          hNorm 0 (SchwartzMap.smulLeftCLM ℂ (V.div : Rn n → ℂ) (Aop v)) := hNorm_sub_le _ _ _
    _ ≤ (hNorm 0 (besselOpSchwartz (r - 2) (W.vfOpSchwartz (V.vfOpSchwartz v))) +
          hNorm 0 (commOp V.vfOpSchwartz Aop v)) +
          hNorm 0 (SchwartzMap.smulLeftCLM ℂ (V.div : Rn n → ℂ) (Aop v)) := by
        rw [hNorm_neg, hVA]; exact add_le_add (hNorm_add_le _ _ _) le_rfl
    _ ≤ (CW * CV + Ccm + Cdv * CW) * M := by linarith

/-- Part B of the drift bracket step: bounds `‖⟨Z (X₀ v), Λ^{ε/2 - 2} [X₀, Z] v⟩‖`. -/
private lemma kohn_bracket_drift_partB (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) (Z : SmoothCompactVF n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hZ : ∃ C_Z : ℝ, 0 ≤ C_Z ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm (ε - 1) (Z.vfOpSchwartz v) ≤
          C_Z * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v)) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ v : 𝓢(Rn n, ℂ),
        ‖hInner (Z.vfOpSchwartz (X₀.vfOpSchwartz v))
            (besselOpSchwartz (ε / 2 - 2) ((X₀.lieBracket Z).vfOpSchwartz v))‖ ≤
          (∑ j : κ, hNorm (ε / 2 - 1) (Z.vfOpSchwartz ((X j).vfOpSchwartz v)) ^ 2) +
            K * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v) ^ 2 := by
  let W := X₀.lieBracket Z
  let r : ℝ := ε / 2
  have hr1 : r ≤ 1 := by dsimp only [r]; linarith
  obtain ⟨CZ, hCZ0, hCZ⟩ := hZ
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_hNorm_vf_le X₀ X c
  obtain ⟨CF, hCF0, hCF⟩ := kohn_fundamental_shifted X₀ X c W r
  obtain ⟨Cc0, hCc00, hCc0⟩ := exists_hNorm_smulLeftCLM_le 0 c
  obtain ⟨KZ, hKZ0, hKZ⟩ := exists_hNorm_vfAdjoint_besselVF_le X₀ X c Z W hr1
    ⟨CZ, hCZ0, fun v ↦ (hNorm_mono (by dsimp only [r]; linarith) _).trans (hCZ v)⟩
  have hVadj_each : ∀ j : κ, ∃ KV : ℝ, 0 ≤ KV ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm 0 (((X j).lieBracket Z).vfAdjointSchwartz
            (besselOpSchwartz (r - 2) (W.vfOpSchwartz v))) ≤
          KV * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v) :=
    fun j ↦ exists_hNorm_vfAdjoint_besselVF_le X₀ X c ((X j).lieBracket Z) W hr1
      (kohn_bracket_vf X₀ X c j Z hε0 hε1 ⟨CZ, hCZ0, hCZ⟩)
  choose KV hKV0 hKV using hVadj_each
  let K : ℝ := (1 + Cc0) * KZ + ∑ j : κ, (CF ^ 2 / 4 + C₁ * KV j)
  refine ⟨K, add_nonneg (mul_nonneg (by positivity) hKZ0)
    (Finset.sum_nonneg fun j _ ↦ add_nonneg (by positivity) (mul_nonneg hC₁0 (hKV0 j))),
    fun v ↦ ?_⟩
  let P := sumOfSquaresSchwartz X₀ X c
  let M : ℝ := hNorm 0 (P v) + hNorm 0 v
  let A : 𝓢(Rn n, ℂ) := besselOpSchwartz (r - 2) (W.vfOpSchwartz v)
  have hM0 : 0 ≤ M := add_nonneg (hNorm_nonneg 0 _) (hNorm_nonneg 0 _)
  have hZX0 : Z.vfOpSchwartz (X₀.vfOpSchwartz v) =
      Z.vfOpSchwartz (P v) - Z.vfOpSchwartz (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ) v) -
        ∑ j : κ, ((X j).vfOpSchwartz (Z.vfOpSchwartz ((X j).vfOpSchwartz v)) -
          ((X j).lieBracket Z).vfOpSchwartz ((X j).vfOpSchwartz v)) := by
    have hX0_eq : X₀.vfOpSchwartz v =
        P v - SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ) v -
          ∑ j : κ, (X j).vfOpSchwartz ((X j).vfOpSchwartz v) := by
      rw [sumOfSquaresSchwartz_apply]; abel
    rw [hX0_eq, map_sub, map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(X j).vfOpSchwartz_lieBracket Z ((X j).vfOpSchwartz v)]; abel
  rw [hZX0, hInner_sub_left, hInner_sub_left, hInner_sum_left]
  have htri : ‖hInner (Z.vfOpSchwartz (P v)) A -
        hInner (Z.vfOpSchwartz (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ) v)) A -
        ∑ j : κ, hInner ((X j).vfOpSchwartz (Z.vfOpSchwartz ((X j).vfOpSchwartz v)) -
          ((X j).lieBracket Z).vfOpSchwartz ((X j).vfOpSchwartz v)) A‖ ≤
      ‖hInner (Z.vfOpSchwartz (P v)) A‖ +
        ‖hInner (Z.vfOpSchwartz (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ) v)) A‖ +
        ∑ j : κ, ‖hInner ((X j).vfOpSchwartz (Z.vfOpSchwartz ((X j).vfOpSchwartz v)) -
          ((X j).lieBracket Z).vfOpSchwartz ((X j).vfOpSchwartz v)) A‖ := by
    have t1 := norm_sub_le
      (hInner (Z.vfOpSchwartz (P v)) A -
        hInner (Z.vfOpSchwartz (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ) v)) A)
      (∑ j : κ, hInner ((X j).vfOpSchwartz (Z.vfOpSchwartz ((X j).vfOpSchwartz v)) -
        ((X j).lieBracket Z).vfOpSchwartz ((X j).vfOpSchwartz v)) A)
    have t2 := norm_sub_le (hInner (Z.vfOpSchwartz (P v)) A)
      (hInner (Z.vfOpSchwartz (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ) v)) A)
    have t3 := norm_sum_le Finset.univ fun j : κ ↦
      hInner ((X j).vfOpSchwartz (Z.vfOpSchwartz ((X j).vfOpSchwartz v)) -
        ((X j).lieBracket Z).vfOpSchwartz ((X j).vfOpSchwartz v)) A
    linarith
  have hB1 : ‖hInner (Z.vfOpSchwartz (P v)) A‖ ≤ KZ * M ^ 2 := by
    rw [Z.hInner_vfOpSchwartz_left]
    calc _ ≤ hNorm 0 (P v) * hNorm 0 (Z.vfAdjointSchwartz A) := norm_hInner_le _ _
      _ ≤ M * (KZ * M) :=
          mul_le_mul (le_add_of_nonneg_right (hNorm_nonneg 0 v)) (hKZ v) (hNorm_nonneg 0 _) hM0
      _ = KZ * M ^ 2 := by ring
  have hB2 : ‖hInner (Z.vfOpSchwartz (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ) v)) A‖ ≤
      Cc0 * KZ * M ^ 2 := by
    rw [Z.hInner_vfOpSchwartz_left]
    have hcM : hNorm 0 (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ) v) ≤ Cc0 * M :=
      (hCc0 v).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hNorm_nonneg 0 _)) hCc00)
    calc _ ≤ _ := norm_hInner_le _ _
      _ ≤ (Cc0 * M) * (KZ * M) :=
          mul_le_mul hcM (hKZ v) (hNorm_nonneg 0 _) (mul_nonneg hCc00 hM0)
      _ = Cc0 * KZ * M ^ 2 := by ring
  have hB3 (j : κ) :
      ‖hInner ((X j).vfOpSchwartz (Z.vfOpSchwartz ((X j).vfOpSchwartz v)) -
          ((X j).lieBracket Z).vfOpSchwartz ((X j).vfOpSchwartz v)) A‖ ≤
        hNorm (r - 1) (Z.vfOpSchwartz ((X j).vfOpSchwartz v)) ^ 2 +
          (CF ^ 2 / 4 + C₁ * KV j) * M ^ 2 := by
    rw [hInner_sub_left]
    have hp1 : ‖hInner ((X j).vfOpSchwartz (Z.vfOpSchwartz ((X j).vfOpSchwartz v))) A‖ ≤
        hNorm (r - 1) (Z.vfOpSchwartz ((X j).vfOpSchwartz v)) ^ 2 + CF ^ 2 / 4 * M ^ 2 := by
      rw [(X j).hInner_vfOpSchwartz_left]
      have hdu := norm_hInner_le_hNorm (r - 1)
        (Z.vfOpSchwartz ((X j).vfOpSchwartz v)) ((X j).vfAdjointSchwartz A)
      have hneg : -(r - 1) = 1 - r := by ring
      rw [hneg] at hdu
      have h1 := hdu.trans (mul_le_mul_of_nonneg_left (hCF j v).2 (hNorm_nonneg _ _))
      have hy := mul_le_young (a := hNorm (r - 1) (Z.vfOpSchwartz ((X j).vfOpSchwartz v)))
        (b := CF * M) zero_lt_one
      have heq : 1 * hNorm (r - 1) (Z.vfOpSchwartz ((X j).vfOpSchwartz v)) ^ 2 +
          (CF * M) ^ 2 / (4 * 1) =
          hNorm (r - 1) (Z.vfOpSchwartz ((X j).vfOpSchwartz v)) ^ 2 + CF ^ 2 / 4 * M ^ 2 := by
        ring
      rw [heq] at hy
      exact h1.trans hy
    have hp2 : ‖hInner (((X j).lieBracket Z).vfOpSchwartz ((X j).vfOpSchwartz v)) A‖ ≤
        C₁ * KV j * M ^ 2 := by
      rw [((X j).lieBracket Z).hInner_vfOpSchwartz_left]
      calc _ ≤ hNorm 0 ((X j).vfOpSchwartz v) *
              hNorm 0 (((X j).lieBracket Z).vfAdjointSchwartz A) := norm_hInner_le _ _
        _ ≤ (C₁ * M) * (KV j * M) :=
            mul_le_mul (hC₁ j v) (hKV j v) (hNorm_nonneg 0 _) (mul_nonneg hC₁0 hM0)
        _ = C₁ * KV j * M ^ 2 := by ring
    exact (norm_sub_le _ _).trans (by linarith)
  have hsum3 :
      ∑ j : κ, ‖hInner ((X j).vfOpSchwartz (Z.vfOpSchwartz ((X j).vfOpSchwartz v)) -
          ((X j).lieBracket Z).vfOpSchwartz ((X j).vfOpSchwartz v)) A‖ ≤
        (∑ j : κ, hNorm (r - 1) (Z.vfOpSchwartz ((X j).vfOpSchwartz v)) ^ 2) +
          (∑ j : κ, (CF ^ 2 / 4 + C₁ * KV j)) * M ^ 2 := by
    calc _ ≤ ∑ j : κ, (hNorm (r - 1) (Z.vfOpSchwartz ((X j).vfOpSchwartz v)) ^ 2 +
              (CF ^ 2 / 4 + C₁ * KV j) * M ^ 2) := Finset.sum_le_sum fun j _ ↦ hB3 j
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  dsimp only [K]
  linarith

/-- Sub-bound for Part A: bounds `‖⟨Z v, P (Λ^{ε/2 - 2} [X₀, Z] v)⟩‖`. -/
private lemma kohn_bracket_drift_partA_PA (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) (Z : SmoothCompactVF n) {ε : ℝ} (_hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hZ : ∃ C_Z : ℝ, 0 ≤ C_Z ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm (ε - 1) (Z.vfOpSchwartz v) ≤
          C_Z * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v)) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ v : 𝓢(Rn n, ℂ),
        ‖hInner (Z.vfOpSchwartz v)
            (sumOfSquaresSchwartz X₀ X c
              (besselOpSchwartz (ε / 2 - 2) ((X₀.lieBracket Z).vfOpSchwartz v)))‖ ≤
          (∑ j : κ, hNorm (ε / 2 - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) ^ 2) +
            K * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v) ^ 2 := by
  let W := X₀.lieBracket Z
  let r : ℝ := ε / 2
  let Aop : 𝓢(Rn n, ℂ) →L[ℂ] 𝓢(Rn n, ℂ) := (besselOpSchwartz (r - 2)).comp W.vfOpSchwartz
  obtain ⟨CZ, hCZ0, hCZ⟩ := hZ
  obtain ⟨CWadj, hCWadj0, hCWadj⟩ := W.exists_hNorm_vfAdjointSchwartz_le 1
  obtain ⟨CcmX0, hCcmX00, hCcmX0⟩ := exists_hNorm_comm_vf_besselVF X₀ W (1 - ε) (r - 2)
  obtain ⟨Ccmc, hCcmc0, hCcmc⟩ := exists_hNorm_comm_smul_besselVF c W (1 - ε) (r - 2)
  have hdivX_each : ∀ j : κ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ u : 𝓢(Rn n, ℂ),
        hNorm (r - 1) (SchwartzMap.smulLeftCLM ℂ ((X j).div : Rn n → ℂ) u) ≤
          D * hNorm (r - 1) u := fun j ↦ exists_hNorm_smulLeftCLM_le (r - 1) (X j).div
  have hcmX_each : ∀ j : κ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm (1 - r) (commOp (X j).vfOpSchwartz Aop v) ≤
          B * hNorm (1 - r + (r - 2) + 1) v :=
    fun j ↦ exists_hNorm_comm_vf_besselVF (X j) W (1 - r) (r - 2)
  have h2cmX_each : ∀ j : κ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm (1 - ε) (commOp (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz Aop) v) ≤
          B * hNorm (1 - ε + (r - 2) + 1) v :=
    fun j ↦ exists_hNorm_doubleComm_vf_besselVF (X j) W (1 - ε) (r - 2)
  choose D_X hDX0 hDX using hdivX_each
  choose B_X hBX0 hBX using hcmX_each
  choose B_2X hB2X0 hB2X using h2cmX_each
  let K : ℝ := CWadj * CZ + CZ * (CcmX0 + Ccmc) +
    ∑ j : κ, (B_X j ^ 2 + 2 * D_X j * CZ * B_X j + CZ * B_2X j)
  refine ⟨K, add_nonneg (add_nonneg (mul_nonneg hCWadj0 hCZ0)
    (mul_nonneg hCZ0 (add_nonneg hCcmX00 hCcmc0)))
    (Finset.sum_nonneg fun j _ ↦ add_nonneg (add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (hDX0 j)) hCZ0) (hBX0 j)))
      (mul_nonneg hCZ0 (hB2X0 j))), fun v ↦ ?_⟩
  let P := sumOfSquaresSchwartz X₀ X c
  let M : ℝ := hNorm 0 (P v) + hNorm 0 v
  have hM0 : 0 ≤ M := add_nonneg (hNorm_nonneg 0 _) (hNorm_nonneg 0 _)
  have hZr : hNorm (r - 1) (Z.vfOpSchwartz v) ≤ CZ * M :=
    (hNorm_mono (by dsimp only [r]; linarith) _).trans (hCZ v)
  change ‖hInner (Z.vfOpSchwartz v) (P (Aop v))‖ ≤ _
  rw [show P (Aop v) = _ from sumOfSquaresSchwartz_comm_expand X₀ X c Aop v,
    hInner_add_right, hInner_add_right, hInner_add_right, hInner_sum_right]
  have htri :
      ‖hInner (Z.vfOpSchwartz v) (Aop (P v)) +
          hInner (Z.vfOpSchwartz v) (commOp X₀.vfOpSchwartz Aop v) +
          (∑ j : κ, hInner (Z.vfOpSchwartz v)
            ((2 : ℂ) • (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz Aop v) -
              commOp (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz Aop) v)) +
          hInner (Z.vfOpSchwartz v)
            (commOp (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ)) Aop v)‖ ≤
        ‖hInner (Z.vfOpSchwartz v) (Aop (P v))‖ +
          ‖hInner (Z.vfOpSchwartz v) (commOp X₀.vfOpSchwartz Aop v)‖ +
          (∑ j : κ, ‖hInner (Z.vfOpSchwartz v)
            ((2 : ℂ) • (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz Aop v) -
              commOp (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz Aop) v)‖) +
          ‖hInner (Z.vfOpSchwartz v)
            (commOp (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ)) Aop v)‖ := by
    have t1 := norm_add_le
      (hInner (Z.vfOpSchwartz v) (Aop (P v)) +
        hInner (Z.vfOpSchwartz v) (commOp X₀.vfOpSchwartz Aop v) +
        ∑ j : κ, hInner (Z.vfOpSchwartz v)
          ((2 : ℂ) • (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz Aop v) -
            commOp (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz Aop) v))
      (hInner (Z.vfOpSchwartz v) (commOp (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ)) Aop v))
    have t2 := norm_add_le
      (hInner (Z.vfOpSchwartz v) (Aop (P v)) +
        hInner (Z.vfOpSchwartz v) (commOp X₀.vfOpSchwartz Aop v))
      (∑ j : κ, hInner (Z.vfOpSchwartz v)
        ((2 : ℂ) • (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz Aop v) -
          commOp (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz Aop) v))
    have t3 := norm_add_le (hInner (Z.vfOpSchwartz v) (Aop (P v)))
      (hInner (Z.vfOpSchwartz v) (commOp X₀.vfOpSchwartz Aop v))
    have t4 := norm_sum_le Finset.univ fun j : κ ↦
      hInner (Z.vfOpSchwartz v)
        ((2 : ℂ) • (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz Aop v) -
          commOp (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz Aop) v)
    linarith
  have hP1 : ‖hInner (Z.vfOpSchwartz v) (Aop (P v))‖ ≤ CWadj * CZ * M ^ 2 := by
    have heq : hInner (Z.vfOpSchwartz v) (Aop (P v)) =
        hInner (W.vfAdjointSchwartz (besselOpSchwartz (r - 2) (Z.vfOpSchwartz v))) (P v) := by
      change hInner (Z.vfOpSchwartz v) (besselOpSchwartz (r - 2) (W.vfOpSchwartz (P v))) = _
      rw [← hInner_besselOpSchwartz_left, W.hInner_vfOpSchwartz_right]
    rw [heq]
    have h1 := hCWadj (besselOpSchwartz (r - 2) (Z.vfOpSchwartz v))
    rw [sub_self, hNorm_besselOpSchwartz_eq] at h1
    have h12 : 1 + (r - 2) = r - 1 := by ring
    rw [h12] at h1
    calc _ ≤ hNorm 0 (W.vfAdjointSchwartz (besselOpSchwartz (r - 2) (Z.vfOpSchwartz v))) *
            hNorm 0 (P v) := norm_hInner_le _ _
      _ ≤ (CWadj * (CZ * M)) * M :=
          mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left hZr hCWadj0))
            (le_add_of_nonneg_right (hNorm_nonneg 0 v)) (hNorm_nonneg 0 _)
            (mul_nonneg hCWadj0 (mul_nonneg hCZ0 hM0))
      _ = CWadj * CZ * M ^ 2 := by ring
  have hP2 : ‖hInner (Z.vfOpSchwartz v) (commOp X₀.vfOpSchwartz Aop v)‖ ≤
      CZ * CcmX0 * M ^ 2 := by
    have hdu := norm_hInner_le_hNorm (ε - 1) (Z.vfOpSchwartz v) (commOp X₀.vfOpSchwartz Aop v)
    have hneg : -(ε - 1) = 1 - ε := by ring
    rw [hneg] at hdu
    have hcM : hNorm (1 - ε) (commOp X₀.vfOpSchwartz Aop v) ≤ CcmX0 * M :=
      ((hCcmX0 v).trans (mul_le_mul_of_nonneg_left
        (hNorm_mono (by dsimp only [r]; linarith) v) hCcmX00)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hNorm_nonneg 0 _)) hCcmX00)
    calc _ ≤ (CZ * M) * (CcmX0 * M) :=
          hdu.trans (mul_le_mul (hCZ v) hcM (hNorm_nonneg _ _) (mul_nonneg hCZ0 hM0))
      _ = CZ * CcmX0 * M ^ 2 := by ring
  have hP3 : ‖hInner (Z.vfOpSchwartz v)
        (commOp (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ)) Aop v)‖ ≤ CZ * Ccmc * M ^ 2 := by
    have hdu := norm_hInner_le_hNorm (ε - 1) (Z.vfOpSchwartz v)
      (commOp (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ)) Aop v)
    have hneg : -(ε - 1) = 1 - ε := by ring
    rw [hneg] at hdu
    have hcM : hNorm (1 - ε)
        (commOp (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ)) Aop v) ≤ Ccmc * M :=
      ((hCcmc v).trans (mul_le_mul_of_nonneg_left
        (hNorm_mono (by dsimp only [r]; linarith) v) hCcmc0)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hNorm_nonneg 0 _)) hCcmc0)
    calc _ ≤ (CZ * M) * (Ccmc * M) :=
          hdu.trans (mul_le_mul (hCZ v) hcM (hNorm_nonneg _ _) (mul_nonneg hCZ0 hM0))
      _ = CZ * Ccmc * M ^ 2 := by ring
  have hP4 (j : κ) :
      ‖hInner (Z.vfOpSchwartz v)
          ((2 : ℂ) • (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz Aop v) -
            commOp (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz Aop) v)‖ ≤
        hNorm (r - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) ^ 2 +
          (B_X j ^ 2 + 2 * D_X j * CZ * B_X j + CZ * B_2X j) * M ^ 2 := by
    rw [hInner_sub_right]
    have h4a : ‖hInner (Z.vfOpSchwartz v)
          ((2 : ℂ) • (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz Aop v))‖ ≤
        hNorm (r - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) ^ 2 +
          (B_X j ^ 2 + 2 * D_X j * CZ * B_X j) * M ^ 2 := by
      rw [hInner_two_smul_right, (X j).hInner_vfOpSchwartz_right, norm_mul, Complex.norm_ofNat]
      have hXadjZ : hNorm (r - 1) ((X j).vfAdjointSchwartz (Z.vfOpSchwartz v)) ≤
          hNorm (r - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) + D_X j * CZ * M := by
        rw [(X j).vfAdjointSchwartz_apply]
        calc _ ≤ hNorm (r - 1) (-(X j).vfOpSchwartz (Z.vfOpSchwartz v)) +
                hNorm (r - 1)
                  (SchwartzMap.smulLeftCLM ℂ ((X j).div : Rn n → ℂ) (Z.vfOpSchwartz v)) :=
              hNorm_sub_le _ _ _
          _ ≤ hNorm (r - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) + D_X j * (CZ * M) := by
              rw [hNorm_neg]
              exact add_le_add le_rfl
                ((hDX j _).trans (mul_le_mul_of_nonneg_left hZr (hDX0 j)))
          _ = hNorm (r - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) + D_X j * CZ * M := by ring
      have hdu := norm_hInner_le_hNorm (r - 1)
        ((X j).vfAdjointSchwartz (Z.vfOpSchwartz v)) (commOp (X j).vfOpSchwartz Aop v)
      have hneg : -(r - 1) = 1 - r := by ring
      rw [hneg] at hdu
      have hc := hBX j v
      have h0 : 1 - r + (r - 2) + 1 = 0 := by ring
      rw [h0] at hc
      have hcM : hNorm (1 - r) (commOp (X j).vfOpSchwartz Aop v) ≤ B_X j * M :=
        hc.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hNorm_nonneg 0 _)) (hBX0 j))
      have hprod : 2 * ‖hInner ((X j).vfAdjointSchwartz (Z.vfOpSchwartz v))
            (commOp (X j).vfOpSchwartz Aop v)‖ ≤
          2 * (B_X j * M) *
            (hNorm (r - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) + D_X j * CZ * M) := by
        have h := hdu.trans (mul_le_mul hXadjZ hcM (hNorm_nonneg _ _)
          (add_nonneg (hNorm_nonneg _ _) (mul_nonneg (mul_nonneg (hDX0 j) hCZ0) hM0)))
        linarith
      have hy := two_mul_le_young (a := B_X j * M)
        (b := hNorm (r - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v))) zero_lt_one
      have heq : 1 * hNorm (r - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) ^ 2 +
          (B_X j * M) ^ 2 / 1 =
          hNorm (r - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) ^ 2 + B_X j ^ 2 * M ^ 2 := by
        ring
      rw [heq] at hy
      linarith
    have h4b : ‖hInner (Z.vfOpSchwartz v)
          (commOp (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz Aop) v)‖ ≤
        CZ * B_2X j * M ^ 2 := by
      have hdu := norm_hInner_le_hNorm (ε - 1) (Z.vfOpSchwartz v)
        (commOp (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz Aop) v)
      have hneg : -(ε - 1) = 1 - ε := by ring
      rw [hneg] at hdu
      have hcM : hNorm (1 - ε)
          (commOp (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz Aop) v) ≤ B_2X j * M :=
        ((hB2X j v).trans (mul_le_mul_of_nonneg_left
          (hNorm_mono (by dsimp only [r]; linarith) v) (hB2X0 j))).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hNorm_nonneg 0 _)) (hB2X0 j))
      calc _ ≤ (CZ * M) * (B_2X j * M) :=
            hdu.trans (mul_le_mul (hCZ v) hcM (hNorm_nonneg _ _) (mul_nonneg hCZ0 hM0))
        _ = CZ * B_2X j * M ^ 2 := by ring
    exact (norm_sub_le _ _).trans (by linarith)
  have hsum4 :
      ∑ j : κ, ‖hInner (Z.vfOpSchwartz v)
          ((2 : ℂ) • (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz Aop v) -
            commOp (X j).vfOpSchwartz (commOp (X j).vfOpSchwartz Aop) v)‖ ≤
        (∑ j : κ, hNorm (r - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) ^ 2) +
          (∑ j : κ, (B_X j ^ 2 + 2 * D_X j * CZ * B_X j + CZ * B_2X j)) * M ^ 2 := by
    calc _ ≤ ∑ j : κ, (hNorm (r - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) ^ 2 +
              (B_X j ^ 2 + 2 * D_X j * CZ * B_X j + CZ * B_2X j) * M ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hP4 j
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  dsimp only [K]
  linarith

/-- Part A of the drift bracket step: bounds `‖⟨Z v, X₀^* (Λ^{ε/2 - 2} [X₀, Z] v)⟩‖`. -/
private lemma kohn_bracket_drift_partA (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) (Z : SmoothCompactVF n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hZ : ∃ C_Z : ℝ, 0 ≤ C_Z ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm (ε - 1) (Z.vfOpSchwartz v) ≤
          C_Z * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v)) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ v : 𝓢(Rn n, ℂ),
        ‖hInner (Z.vfOpSchwartz v)
            (X₀.vfAdjointSchwartz
              (besselOpSchwartz (ε / 2 - 2) ((X₀.lieBracket Z).vfOpSchwartz v)))‖ ≤
          2 * (∑ j : κ, hNorm (ε / 2 - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) ^ 2) +
            K * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v) ^ 2 := by
  let W := X₀.lieBracket Z
  let r : ℝ := ε / 2
  obtain ⟨CZ, hCZ0, hCZ⟩ := hZ
  obtain ⟨CF, hCF0, hCF⟩ := kohn_fundamental_shifted X₀ X c W r
  obtain ⟨Ccd0, hCcd00, hCcd0⟩ := exists_hNorm_smulLeftCLM_le (1 - ε) (c - X₀.div)
  obtain ⟨CW_neg, hCW_neg0, hCW_neg⟩ := W.exists_hNorm_vfOpSchwartz_le (1 - ε + (r - 2) + 1)
  obtain ⟨K_PA, hKPA0, hKPA⟩ := kohn_bracket_drift_partA_PA X₀ X c Z hε0 hε1 ⟨CZ, hCZ0, hCZ⟩
  have hdivX_each : ∀ j : κ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ u : 𝓢(Rn n, ℂ),
        hNorm (r - 1) (SchwartzMap.smulLeftCLM ℂ ((X j).div : Rn n → ℂ) u) ≤
          D * hNorm (r - 1) u := fun j ↦ exists_hNorm_smulLeftCLM_le (r - 1) (X j).div
  choose D_X hDX0 hDX using hdivX_each
  let K : ℝ := K_PA + CZ * (Ccd0 * CW_neg) + ∑ j : κ, (CF ^ 2 / 4 + D_X j * CZ * CF)
  refine ⟨K, add_nonneg (add_nonneg hKPA0 (mul_nonneg hCZ0 (mul_nonneg hCcd00 hCW_neg0)))
    (Finset.sum_nonneg fun j _ ↦ add_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (hDX0 j) hCZ0) hCF0)), fun v ↦ ?_⟩
  let P := sumOfSquaresSchwartz X₀ X c
  let M : ℝ := hNorm 0 (P v) + hNorm 0 v
  let A : 𝓢(Rn n, ℂ) := besselOpSchwartz (r - 2) (W.vfOpSchwartz v)
  have hM0 : 0 ≤ M := add_nonneg (hNorm_nonneg 0 _) (hNorm_nonneg 0 _)
  have hZr : hNorm (r - 1) (Z.vfOpSchwartz v) ≤ CZ * M :=
    (hNorm_mono (by dsimp only [r]; linarith) _).trans (hCZ v)
  have hX0adj_eq : X₀.vfAdjointSchwartz A =
      -P A + (∑ j : κ, (X j).vfOpSchwartz ((X j).vfOpSchwartz A)) +
        SchwartzMap.smulLeftCLM ℂ ((c - X₀.div : 𝓢(Rn n, ℂ)) : Rn n → ℂ) A := by
    have hsub_sm : SchwartzMap.smulLeftCLM ℂ ((c - X₀.div : 𝓢(Rn n, ℂ)) : Rn n → ℂ) A =
        SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ) A -
          SchwartzMap.smulLeftCLM ℂ (X₀.div : Rn n → ℂ) A := by
      ext x
      rw [sub_apply, SchwartzMap.smulLeftCLM_apply_apply (c - X₀.div).hasTemperateGrowth,
        SchwartzMap.smulLeftCLM_apply_apply c.hasTemperateGrowth,
        SchwartzMap.smulLeftCLM_apply_apply X₀.div.hasTemperateGrowth, sub_apply]
      simp only [smul_eq_mul]; ring
    rw [hsub_sm, X₀.vfAdjointSchwartz_apply, sumOfSquaresSchwartz_apply]; abel
  rw [hX0adj_eq, hInner_add_right, hInner_add_right, hInner_neg_right, hInner_sum_right]
  have hA_cd :
      ‖hInner (Z.vfOpSchwartz v)
          (SchwartzMap.smulLeftCLM ℂ ((c - X₀.div : 𝓢(Rn n, ℂ)) : Rn n → ℂ) A)‖ ≤
        CZ * (Ccd0 * CW_neg) * M ^ 2 := by
    have hdu := norm_hInner_le_hNorm (ε - 1) (Z.vfOpSchwartz v)
      (SchwartzMap.smulLeftCLM ℂ ((c - X₀.div : 𝓢(Rn n, ℂ)) : Rn n → ℂ) A)
    have hneg : -(ε - 1) = 1 - ε := by ring
    rw [hneg] at hdu
    have hA_neg : hNorm (1 - ε) A ≤ CW_neg * M := by
      change hNorm (1 - ε) (besselOpSchwartz (r - 2) (W.vfOpSchwartz v)) ≤ CW_neg * M
      rw [hNorm_besselOpSchwartz_eq]
      have h := hCW_neg v
      rw [add_sub_cancel_right] at h
      exact (h.trans (mul_le_mul_of_nonneg_left
        (hNorm_mono (by dsimp only [r]; linarith) v) hCW_neg0)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hNorm_nonneg 0 _)) hCW_neg0)
    calc _ ≤ hNorm (ε - 1) (Z.vfOpSchwartz v) * (Ccd0 * hNorm (1 - ε) A) :=
          hdu.trans (mul_le_mul_of_nonneg_left (hCcd0 A) (hNorm_nonneg _ _))
      _ ≤ (CZ * M) * (Ccd0 * (CW_neg * M)) :=
          mul_le_mul (hCZ v) (mul_le_mul_of_nonneg_left hA_neg hCcd00)
            (mul_nonneg hCcd00 (hNorm_nonneg _ _)) (mul_nonneg hCZ0 hM0)
      _ = CZ * (Ccd0 * CW_neg) * M ^ 2 := by ring
  have hA_Xj2 (j : κ) :
      ‖hInner (Z.vfOpSchwartz v) ((X j).vfOpSchwartz ((X j).vfOpSchwartz A))‖ ≤
        hNorm (r - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) ^ 2 +
          (CF ^ 2 / 4 + D_X j * CZ * CF) * M ^ 2 := by
    rw [(X j).hInner_vfOpSchwartz_right]
    have hXadjZ : hNorm (r - 1) ((X j).vfAdjointSchwartz (Z.vfOpSchwartz v)) ≤
        hNorm (r - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) + D_X j * CZ * M := by
      rw [(X j).vfAdjointSchwartz_apply]
      calc _ ≤ hNorm (r - 1) (-(X j).vfOpSchwartz (Z.vfOpSchwartz v)) +
              hNorm (r - 1)
                (SchwartzMap.smulLeftCLM ℂ ((X j).div : Rn n → ℂ) (Z.vfOpSchwartz v)) :=
            hNorm_sub_le _ _ _
        _ ≤ hNorm (r - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) + D_X j * (CZ * M) := by
            rw [hNorm_neg]
            exact add_le_add le_rfl ((hDX j _).trans (mul_le_mul_of_nonneg_left hZr (hDX0 j)))
        _ = hNorm (r - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) + D_X j * CZ * M := by ring
    have hdu := norm_hInner_le_hNorm (r - 1)
      ((X j).vfAdjointSchwartz (Z.vfOpSchwartz v)) ((X j).vfOpSchwartz A)
    have hneg : -(r - 1) = 1 - r := by ring
    rw [hneg] at hdu
    have hprod : ‖hInner ((X j).vfAdjointSchwartz (Z.vfOpSchwartz v)) ((X j).vfOpSchwartz A)‖ ≤
        (hNorm (r - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) + D_X j * CZ * M) * (CF * M) :=
      hdu.trans (mul_le_mul hXadjZ (hCF j v).1 (hNorm_nonneg _ _)
        (add_nonneg (hNorm_nonneg _ _) (mul_nonneg (mul_nonneg (hDX0 j) hCZ0) hM0)))
    have hy := mul_le_young (a := hNorm (r - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)))
      (b := CF * M) zero_lt_one
    have heq : 1 * hNorm (r - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) ^ 2 +
        (CF * M) ^ 2 / (4 * 1) =
        hNorm (r - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) ^ 2 + CF ^ 2 / 4 * M ^ 2 := by ring
    rw [heq] at hy
    have hring : (hNorm (r - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) + D_X j * CZ * M) *
          (CF * M) =
        hNorm (r - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) * (CF * M) +
          D_X j * CZ * CF * M ^ 2 := by ring
    linarith only [hprod, hy, hring]
  have htriA :
      ‖-hInner (Z.vfOpSchwartz v) (P A) +
          (∑ j : κ, hInner (Z.vfOpSchwartz v) ((X j).vfOpSchwartz ((X j).vfOpSchwartz A))) +
          hInner (Z.vfOpSchwartz v)
            (SchwartzMap.smulLeftCLM ℂ ((c - X₀.div : 𝓢(Rn n, ℂ)) : Rn n → ℂ) A)‖ ≤
        ‖hInner (Z.vfOpSchwartz v) (P A)‖ +
          (∑ j : κ, ‖hInner (Z.vfOpSchwartz v) ((X j).vfOpSchwartz ((X j).vfOpSchwartz A))‖) +
          ‖hInner (Z.vfOpSchwartz v)
            (SchwartzMap.smulLeftCLM ℂ ((c - X₀.div : 𝓢(Rn n, ℂ)) : Rn n → ℂ) A)‖ := by
    have t1 := norm_add_le
      (-hInner (Z.vfOpSchwartz v) (P A) +
        ∑ j : κ, hInner (Z.vfOpSchwartz v) ((X j).vfOpSchwartz ((X j).vfOpSchwartz A)))
      (hInner (Z.vfOpSchwartz v)
        (SchwartzMap.smulLeftCLM ℂ ((c - X₀.div : 𝓢(Rn n, ℂ)) : Rn n → ℂ) A))
    have t2 := norm_add_le (-hInner (Z.vfOpSchwartz v) (P A))
      (∑ j : κ, hInner (Z.vfOpSchwartz v) ((X j).vfOpSchwartz ((X j).vfOpSchwartz A)))
    rw [norm_neg] at t2
    have t3 := norm_sum_le Finset.univ fun j : κ ↦
      hInner (Z.vfOpSchwartz v) ((X j).vfOpSchwartz ((X j).vfOpSchwartz A))
    linarith only [t1, t2, t3]
  have hsum_Xj2 :
      ∑ j : κ, ‖hInner (Z.vfOpSchwartz v) ((X j).vfOpSchwartz ((X j).vfOpSchwartz A))‖ ≤
        (∑ j : κ, hNorm (r - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) ^ 2) +
          (∑ j : κ, (CF ^ 2 / 4 + D_X j * CZ * CF)) * M ^ 2 := by
    calc _ ≤ ∑ j : κ, (hNorm (r - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) ^ 2 +
              (CF ^ 2 / 4 + D_X j * CZ * CF) * M ^ 2) := Finset.sum_le_sum fun j _ ↦ hA_Xj2 j
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have hPA := hKPA v
  change ‖hInner (Z.vfOpSchwartz v) (P A)‖ ≤
      (∑ j : κ, hNorm (r - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) ^ 2) + K_PA * M ^ 2 at hPA
  dsimp only [K]
  linarith only [htriA, hPA, hsum_Xj2, hA_cd]

/-- **Inductive bracket step with the drift `X₀`**: if `‖Z v‖_{ε - 1} ≤ C_Z (‖P v‖_0 + ‖v‖_0)`
with `0 < ε ≤ 1/2`, then `‖[X₀, Z] v‖_{ε/4 - 1} ≤ C (‖P v‖_0 + ‖v‖_0)`. -/
theorem kohn_bracket_drift (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) (Z : SmoothCompactVF n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hZ : ∃ C_Z : ℝ, 0 ≤ C_Z ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm (ε - 1) (Z.vfOpSchwartz v) ≤
          C_Z * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm (ε / 4 - 1) ((X₀.lieBracket Z).vfOpSchwartz v) ≤
          C * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v) := by
  let W := X₀.lieBracket Z
  obtain ⟨KA, hKA0, hKA⟩ := kohn_bracket_drift_partA X₀ X c Z hε0 hε1 hZ
  obtain ⟨KB, hKB0, hKB⟩ := kohn_bracket_drift_partB X₀ X c Z hε0 hε1 hZ
  obtain ⟨CI, hCI0, hI⟩ := kohn_drift_ineq_I X₀ X c Z hε0 hε1 hZ (1 / 6) (by norm_num)
  let K : ℝ := 2 * (3 * CI + KA + KB)
  have hK0 : 0 ≤ K := by positivity
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _, fun v ↦ ?_⟩
  let M : ℝ := hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v
  let A : 𝓢(Rn n, ℂ) := besselOpSchwartz (ε / 2 - 2) (W.vfOpSchwartz v)
  have hM0 : 0 ≤ M := add_nonneg (hNorm_nonneg 0 _) (hNorm_nonneg 0 _)
  have hsq_eq : hNorm (ε / 4 - 1) (W.vfOpSchwartz v) ^ 2 = ‖hInner (W.vfOpSchwartz v) A‖ := by
    rw [hNorm_sq_from_hInner]
    have h2 : 2 * (ε / 4 - 1) = ε / 2 - 2 := by ring
    rw [h2]
  have hsplit : hInner (W.vfOpSchwartz v) A =
      hInner (Z.vfOpSchwartz v) (X₀.vfAdjointSchwartz A) -
        hInner (Z.vfOpSchwartz (X₀.vfOpSchwartz v)) A := by
    rw [show W.vfOpSchwartz v = X₀.vfOpSchwartz (Z.vfOpSchwartz v) -
        Z.vfOpSchwartz (X₀.vfOpSchwartz v) from X₀.vfOpSchwartz_lieBracket Z v,
      hInner_sub_left, X₀.hInner_vfOpSchwartz_left]
  have hsum_le_I :
      2 * (∑ j : κ, hNorm (ε / 2 - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) ^ 2) +
          (∑ j : κ, hNorm (ε / 2 - 1) (Z.vfOpSchwartz ((X j).vfOpSchwartz v)) ^ 2) ≤
        3 * ((1 / 6 : ℝ) * hNorm (ε / 4 - 1) (W.vfOpSchwartz v) ^ 2 + CI * M ^ 2) := by
    have h1 :
        2 * (∑ j : κ, hNorm (ε / 2 - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) ^ 2) +
            (∑ j : κ, hNorm (ε / 2 - 1) (Z.vfOpSchwartz ((X j).vfOpSchwartz v)) ^ 2) ≤
          3 * ∑ j : κ, (hNorm (ε / 2 - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) ^ 2 +
            hNorm (ε / 2 - 1) (Z.vfOpSchwartz ((X j).vfOpSchwartz v)) ^ 2) := by
      rw [Finset.sum_add_distrib]
      have ha : 0 ≤ ∑ j : κ, hNorm (ε / 2 - 1) ((X j).vfOpSchwartz (Z.vfOpSchwartz v)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hb : 0 ≤ ∑ j : κ, hNorm (ε / 2 - 1) (Z.vfOpSchwartz ((X j).vfOpSchwartz v)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    exact h1.trans (by linarith [hI v])
  have hsq_le : hNorm (ε / 4 - 1) (W.vfOpSchwartz v) ^ 2 ≤ K * M ^ 2 := by
    have hmain : hNorm (ε / 4 - 1) (W.vfOpSchwartz v) ^ 2 ≤
        ‖hInner (Z.vfOpSchwartz v) (X₀.vfAdjointSchwartz A)‖ +
          ‖hInner (Z.vfOpSchwartz (X₀.vfOpSchwartz v)) A‖ := by
      rw [hsq_eq, hsplit]; exact norm_sub_le _ _
    have hA := hKA v
    have hB := hKB v
    dsimp only [K]
    linarith
  exact le_sqrt_mul_of_sq_le (hNorm_nonneg _ _) hK0 hM0 hsq_le

/-! ### Section 3: Iterated Brackets and Local Subelliptic Estimates -/

/-- Membership in the depth-`r` iterated Lie-bracket family of smooth compactly supported
vector fields generated by `X₀` and `X`. -/
def InVFBracketSet (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n) :
    ℕ → SmoothCompactVF n → Prop
  | 0, W => W = X₀ ∨ ∃ j : κ, W = X j
  | r + 1, W =>
      InVFBracketSet X₀ X r W ∨
        ∃ Z : SmoothCompactVF n, InVFBracketSet X₀ X r Z ∧
          (W = X₀.lieBracket Z ∨ ∃ j : κ, W = (X j).lieBracket Z)

omit [Fintype κ] in
theorem inVFBracketSet_zero (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (W : SmoothCompactVF n) :
    InVFBracketSet X₀ X 0 W ↔ W = X₀ ∨ ∃ j : κ, W = X j := by rfl

omit [Fintype κ] in
theorem inVFBracketSet_succ (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (r : ℕ) (W : SmoothCompactVF n) :
    InVFBracketSet X₀ X (r + 1) W ↔
      InVFBracketSet X₀ X r W ∨
        ∃ Z : SmoothCompactVF n, InVFBracketSet X₀ X r Z ∧
          (W = X₀.lieBracket Z ∨ ∃ j : κ, W = (X j).lieBracket Z) := by rfl

/-- **Kohn's iterated Lie-bracket estimate**: every depth-`r` iterated bracket `W` of `X₀` and
`X_j` satisfies `‖W v‖_{(1/2)^(2r+1) - 1} ≤ C (‖P v‖_0 + ‖v‖_0)`. -/
theorem kohn_iterated_bracket (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) :
    ∀ (r : ℕ) (W : SmoothCompactVF n), InVFBracketSet X₀ X r W →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ v : 𝓢(Rn n, ℂ),
          hNorm ((1 / 2 : ℝ) ^ (2 * r + 1) - 1) (W.vfOpSchwartz v) ≤
            C * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v)
  | 0, W, hW => by
      have hexp : (1 / 2 : ℝ) ^ (2 * 0 + 1) - 1 = -1 / 2 := by norm_num
      rw [hexp]
      rcases hW with hX0 | ⟨j, hXj⟩
      · rw [hX0]; exact kohn_drift_base X₀ X c
      · rw [hXj]
        obtain ⟨C, hC0, hC⟩ := exists_hNorm_vf_le X₀ X c
        exact ⟨C, hC0, fun v ↦ (hNorm_mono (by norm_num) _).trans (hC j v)⟩
  | r + 1, W, hW => by
      have hε0 : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * r + 1) := by positivity
      have hε1 : (1 / 2 : ℝ) ^ (2 * r + 1) ≤ 1 / 2 := by
        have h1 : (1 / 2 : ℝ) ^ (2 * r + 1) = (1 / 2 : ℝ) ^ (2 * r) * (1 / 2) := by
          rw [pow_succ]
        have h2 : (1 / 2 : ℝ) ^ (2 * r) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      have hexp_eq : (1 / 2 : ℝ) ^ (2 * (r + 1) + 1) = (1 / 2 : ℝ) ^ (2 * r + 1) / 4 := by
        rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, pow_add]
        norm_num
        ring
      rw [hexp_eq]
      rcases hW with hprev | ⟨Z, hZ, hbr | ⟨j, hbr⟩⟩
      · obtain ⟨C, hC0, hC⟩ := kohn_iterated_bracket X₀ X c r W hprev
        exact ⟨C, hC0, fun v ↦ (hNorm_mono (by linarith) _).trans (hC v)⟩
      · rw [hbr]
        exact kohn_bracket_drift X₀ X c Z hε0 hε1 (kohn_iterated_bracket X₀ X c r Z hZ)
      · rw [hbr]
        obtain ⟨C, hC0, hC⟩ :=
          kohn_bracket_vf X₀ X c j Z hε0 hε1 (kohn_iterated_bracket X₀ X c r Z hZ)
        exact ⟨C, hC0, fun v ↦ (hNorm_mono (by linarith) _).trans (hC v)⟩

/-- **Subelliptic estimate on `𝓢(ℝⁿ, ℂ)`**: if `n` depth-`r` brackets `W m` span `ℝⁿ` on the
support of `ψ` via Schwartz coefficients `a k m` (`ψ(x) δ_{ik} = ∑_m a_{k,m}(x) (W_m(x))_i`),
then `‖ψ v‖_ε ≤ C (‖P v‖_0 + ‖v‖_0)` for `ε = (1/2)^(2r+1)`. -/
theorem subelliptic_estimate_schwartz (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) (r : ℕ) (W : Fin n → SmoothCompactVF n)
    (hW : ∀ m : Fin n, InVFBracketSet X₀ X r (W m))
    (ψ : 𝓢(Rn n, ℂ)) (a : Fin n → Fin n → 𝓢(Rn n, ℂ))
    (hspan : ∀ (k i : Fin n) (x : Rn n),
      (if i = k then ψ x else 0) = ∑ m : Fin n, a k m x * ((W m).toFun x i : ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm ((1 / 2 : ℝ) ^ (2 * r + 1)) (SchwartzMap.smulLeftCLM ℂ (ψ : Rn n → ℂ) v) ≤
          C * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v) := by
  let ε : ℝ := (1 / 2 : ℝ) ^ (2 * r + 1)
  have hε1 : ε ≤ 1 / 2 := by
    have h1 : (1 / 2 : ℝ) ^ (2 * r + 1) = (1 / 2 : ℝ) ^ (2 * r) * (1 / 2) := by rw [pow_succ]
    have h2 : (1 / 2 : ℝ) ^ (2 * r) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [ε]; nlinarith
  obtain ⟨Cψ, hCψ0, hCψ⟩ := exists_hNorm_smulLeftCLM_le (ε - 1) ψ
  have hdψ_each : ∀ k : Fin n, ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm (ε - 1) (SchwartzMap.smulLeftCLM ℂ
            ((∂_{eVec n k} ψ : 𝓢(Rn n, ℂ)) : Rn n → ℂ) v) ≤ C * hNorm (ε - 1) v :=
    fun k ↦ exists_hNorm_smulLeftCLM_le (ε - 1) (∂_{eVec n k} ψ)
  have ha_each : ∀ (k m : Fin n), ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : 𝓢(Rn n, ℂ),
        hNorm (ε - 1) (SchwartzMap.smulLeftCLM ℂ (a k m : Rn n → ℂ) u) ≤
          C * hNorm (ε - 1) u :=
    fun k m ↦ exists_hNorm_smulLeftCLM_le (ε - 1) (a k m)
  have hW_each : ∀ m : Fin n, ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm (ε - 1) ((W m).vfOpSchwartz v) ≤
          C * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v) :=
    fun m ↦ kohn_iterated_bracket X₀ X c r (W m) (hW m)
  choose Cdψ hCdψ0 hCdψ using hdψ_each
  choose Ca hCa0 hCa using ha_each
  choose CW hCW0 hCW using hW_each
  let C : ℝ := Cψ + ∑ k : Fin n, (Cdψ k + ∑ m : Fin n, Ca k m * CW m)
  have hC0 : 0 ≤ C := add_nonneg hCψ0 (Finset.sum_nonneg fun k _ ↦
    add_nonneg (hCdψ0 k) (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hCa0 k m) (hCW0 m)))
  refine ⟨C, hC0, fun v ↦ ?_⟩
  let P := sumOfSquaresSchwartz X₀ X c
  let M : ℝ := hNorm 0 (P v) + hNorm 0 v
  have hderiv_eq (k : Fin n) :
      ∂_{eVec n k} (SchwartzMap.smulLeftCLM ℂ (ψ : Rn n → ℂ) v) =
        SchwartzMap.smulLeftCLM ℂ ((∂_{eVec n k} ψ : 𝓢(Rn n, ℂ)) : Rn n → ℂ) v +
          ∑ m : Fin n,
            SchwartzMap.smulLeftCLM ℂ (a k m : Rn n → ℂ) ((W m).vfOpSchwartz v) := by
    rw [SchwartzMap.lineDerivOp_smulLeftCLM ψ.hasTemperateGrowth]
    have hfd : (fun x ↦ fderiv ℝ (ψ : Rn n → ℂ) x (eVec n k)) =
        ((∂_{eVec n k} ψ : 𝓢(Rn n, ℂ)) : Rn n → ℂ) :=
      funext fun x ↦ (SchwartzMap.lineDerivOp_apply_eq_fderiv (eVec n k) ψ x).symm
    rw [hfd]
    congr 1
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth, sum_apply, smul_eq_mul]
    have hsum_eval :
        (∑ m : Fin n,
            (SchwartzMap.smulLeftCLM ℂ (a k m : Rn n → ℂ) ((W m).vfOpSchwartz v)) x) =
          ∑ i : Fin n,
            (∑ m : Fin n, a k m x * ((W m).toFun x i : ℂ)) * (∂_{eVec n i} v) x := by
      have h1 : ∀ m : Fin n,
          (SchwartzMap.smulLeftCLM ℂ (a k m : Rn n → ℂ) ((W m).vfOpSchwartz v)) x =
            ∑ i : Fin n, a k m x * ((W m).toFun x i : ℂ) * (∂_{eVec n i} v) x := fun m ↦ by
        rw [SchwartzMap.smulLeftCLM_apply_apply (a k m).hasTemperateGrowth,
          (W m).vfOpSchwartz_apply_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_mul]
    rw [hsum_eval]
    simp_rw [← hspan k]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hbase := hNorm_add_one_le_hNorm_add_sum_lineDerivOp (ε - 1)
    (SchwartzMap.smulLeftCLM ℂ (ψ : Rn n → ℂ) v)
  rw [sub_add_cancel] at hbase
  have h0_le : hNorm (ε - 1) (SchwartzMap.smulLeftCLM ℂ (ψ : Rn n → ℂ) v) ≤ Cψ * M := by
    calc _ ≤ Cψ * hNorm (ε - 1) v := hCψ v
      _ ≤ Cψ * hNorm 0 v := mul_le_mul_of_nonneg_left (hNorm_mono (by linarith) v) hCψ0
      _ ≤ Cψ * M := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hNorm_nonneg 0 _)) hCψ0
  have hk_le (k : Fin n) :
      hNorm (ε - 1) (∂_{eVec n k} (SchwartzMap.smulLeftCLM ℂ (ψ : Rn n → ℂ) v)) ≤
        (Cdψ k + ∑ m : Fin n, Ca k m * CW m) * M := by
    rw [hderiv_eq k]
    have hp1 : hNorm (ε - 1) (SchwartzMap.smulLeftCLM ℂ
          ((∂_{eVec n k} ψ : 𝓢(Rn n, ℂ)) : Rn n → ℂ) v) ≤ Cdψ k * M := by
      calc _ ≤ Cdψ k * hNorm (ε - 1) v := hCdψ k v
        _ ≤ Cdψ k * hNorm 0 v :=
            mul_le_mul_of_nonneg_left (hNorm_mono (by linarith) v) (hCdψ0 k)
        _ ≤ Cdψ k * M :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hNorm_nonneg 0 _)) (hCdψ0 k)
    have hp2 : hNorm (ε - 1) (∑ m : Fin n,
          SchwartzMap.smulLeftCLM ℂ (a k m : Rn n → ℂ) ((W m).vfOpSchwartz v)) ≤
        (∑ m : Fin n, Ca k m * CW m) * M := by
      calc _ ≤ ∑ m : Fin n,
              hNorm (ε - 1)
                (SchwartzMap.smulLeftCLM ℂ (a k m : Rn n → ℂ) ((W m).vfOpSchwartz v)) :=
            hNorm_sum_le _ _ _
        _ ≤ ∑ m : Fin n, (Ca k m * CW m) * M := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            calc _ ≤ Ca k m * hNorm (ε - 1) ((W m).vfOpSchwartz v) := hCa k m _
              _ ≤ Ca k m * (CW m * M) := mul_le_mul_of_nonneg_left (hCW m v) (hCa0 k m)
              _ = (Ca k m * CW m) * M := by ring
        _ = (∑ m : Fin n, Ca k m * CW m) * M := by rw [Finset.sum_mul]
    calc _ ≤ _ := hNorm_add_le _ _ _
      _ ≤ Cdψ k * M + (∑ m : Fin n, Ca k m * CW m) * M := add_le_add hp1 hp2
      _ = (Cdψ k + ∑ m : Fin n, Ca k m * CW m) * M := by ring
  calc _ ≤ hNorm (ε - 1) (SchwartzMap.smulLeftCLM ℂ (ψ : Rn n → ℂ) v) +
          ∑ k : Fin n, hNorm (ε - 1)
            (∂_{eVec n k} (SchwartzMap.smulLeftCLM ℂ (ψ : Rn n → ℂ) v)) := hbase
    _ ≤ Cψ * M + ∑ k : Fin n, (Cdψ k + ∑ m : Fin n, Ca k m * CW m) * M :=
        add_le_add h0_le (Finset.sum_le_sum fun k _ ↦ hk_le k)
    _ = C * M := by dsimp only [C]; rw [← Finset.sum_mul]; ring

/-- **Subelliptic estimate on `H²(ℝⁿ, ℂ)`** by density of Schwartz space in `H²`. -/
theorem subelliptic_estimate_H2 (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) (r : ℕ) (W : Fin n → SmoothCompactVF n)
    (hW : ∀ m : Fin n, InVFBracketSet X₀ X r (W m))
    (ψ : 𝓢(Rn n, ℂ)) (a : Fin n → Fin n → 𝓢(Rn n, ℂ))
    (hspan : ∀ (k i : Fin n) (x : Rn n),
      (if i = k then ψ x else 0) = ∑ m : Fin n, a k m x * ((W m).toFun x i : ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : H^{2}(Rn n, ℂ),
        ‖BesselPotentialSpace.smulLeftCLM ((1 / 2 : ℝ) ^ (2 * r + 1)) ψ
            (BesselPotentialSpace.inclusion
              (by
                have h1 : (1 / 2 : ℝ) ^ (2 * r + 1) ≤ 1 :=
                  pow_le_one₀ (by norm_num) (by norm_num)
                linarith : (1 / 2 : ℝ) ^ (2 * r + 1) ≤ 2) v)‖ ≤
          C * (‖sumOfSquaresH2 X₀ X c v‖ +
            ‖BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2) v‖) := by
  let ε : ℝ := (1 / 2 : ℝ) ^ (2 * r + 1)
  have hε2 : ε ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ^ (2 * r + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [ε]; linarith
  obtain ⟨C, hC0, hC⟩ := subelliptic_estimate_schwartz X₀ X c r W hW ψ a hspan
  refine ⟨C, hC0, fun v ↦ ?_⟩
  let incε : H^{2}(Rn n, ℂ) →L[ℂ] H^{ε}(Rn n, ℂ) := BesselPotentialSpace.inclusion hε2
  let inc0 : H^{2}(Rn n, ℂ) →L[ℂ] H^{0}(Rn n, ℂ) :=
    BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2)
  have hcontL : Continuous fun w : H^{2}(Rn n, ℂ) ↦
      ‖BesselPotentialSpace.smulLeftCLM ε ψ (incε w)‖ :=
    ((BesselPotentialSpace.smulLeftCLM ε ψ).comp incε).continuous.norm
  have hcontR : Continuous fun w : H^{2}(Rn n, ℂ) ↦
      C * (‖sumOfSquaresH2 X₀ X c w‖ + ‖inc0 w‖) :=
    continuous_const.mul
      (((sumOfSquaresH2 X₀ X c).continuous.norm).add inc0.continuous.norm)
  refine (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := Rn n) (F := ℂ) (p := 2) 2
      ENNReal.ofNat_ne_top).induction_on v (isClosed_le hcontL hcontR) fun u ↦ ?_
  have hL : ‖BesselPotentialSpace.smulLeftCLM ε ψ
        (incε (SchwartzMap.toBesselPotentialSpaceCLM 2 2 u))‖ =
      hNorm ε (SchwartzMap.smulLeftCLM ℂ (ψ : Rn n → ℂ) u) := by
    have heq : BesselPotentialSpace.smulLeftCLM ε ψ
          (incε (SchwartzMap.toBesselPotentialSpaceCLM 2 2 u)) =
        SchwartzMap.toBesselPotentialSpaceCLM ε 2
          (SchwartzMap.smulLeftCLM ℂ (ψ : Rn n → ℂ) u) := by
      refine BesselPotentialSpace.ext ?_
      rw [BesselPotentialSpace.toDistr_smulLeftCLM, BesselPotentialSpace.toDistr_inclusion,
        SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
    rw [heq, hNorm_def]
  have hR : ‖sumOfSquaresH2 X₀ X c (SchwartzMap.toBesselPotentialSpaceCLM 2 2 u)‖ +
        ‖inc0 (SchwartzMap.toBesselPotentialSpaceCLM 2 2 u)‖ =
      hNorm 0 (sumOfSquaresSchwartz X₀ X c u) + hNorm 0 u := by
    simp only [inc0, sumOfSquaresH2_toBesselPotentialSpaceCLM,
      BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM, hNorm_def]
  rw [hL, hR]
  exact hC u

end Hormander
