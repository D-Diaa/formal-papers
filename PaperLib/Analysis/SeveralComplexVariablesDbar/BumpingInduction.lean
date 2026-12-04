/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BumpingSteps
public import PaperLib.Analysis.SeveralComplexVariablesDbar.AnalyticLojasiewicz
public import PaperLib.Analysis.SeveralComplexVariablesDbar.RegularLocus

/-!
# Diederich–Fornæss Outward Bumping Induction Steps

This module combines the core perturbation estimate `core_bump_perturbation`
(`BumpingSteps.lean`), the real-analytic Łojasiewicz inequalities (`AnalyticLojasiewicz.lean`),
and the vanishing-ideal Noetherian API (`RegularLocus.lean`) to establish:

1. Real-analyticity of `cdiff ... (tangLift φ · v')`, `quadFormF`, `psiRank1`, and `detQuadFormF`.
2. `bumping_step_dim0`: strict enlargement of `vanishingIdealOn (leviScalar φ) univ` in `ℂ²`.
3. `bumping_step_dim1_rank1`: strict enlargement of `vanishingIdealOn (leviDet φ) univ` in `ℂ³`
   at Rank-1 regular points (using `herm2x2_adj_identity`, zero square roots).
4. `bumping_step_dim1_rank0`: strict enlargement of `vanishingIdealOn (leviDet φ) univ` in `ℂ³`
   at Rank-0 regular points (using `herm2x2_loewner_mono` + minimum-eigenvalue bound).
-/

public section

noncomputable section

open scoped ComplexConjugate Topology
open Filter Metric Set ContinuousLinearMap

namespace Complex

section BumpingInductionSec

/-! ### Coordinate Sums-of-Squares and Analyticity of Tangential Derivatives -/

/-- Individual real coordinates of `q = (y, z') ∈ ℝ × ℂ^{m+1}` whose squares sum to `radSq q`. -/
def coordFnAux (m : ℕ) (i : Unit ⊕ (Fin (m + 1) ⊕ Fin (m + 1)))
    (q : ℝ × EuclideanSpace ℂ (Fin (m + 1))) : ℝ :=
  match i with
  | Sum.inl () => q.1
  | Sum.inr (Sum.inl j) => (q.2.ofLp j).re
  | Sum.inr (Sum.inr j) => (q.2.ofLp j).im

theorem sum_sq_coordFnAux (m : ℕ) (q : ℝ × EuclideanSpace ℂ (Fin (m + 1))) :
    (∑ i : Unit ⊕ (Fin (m + 1) ⊕ Fin (m + 1)), (coordFnAux m i q) ^ 2) = radSq q := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type, radSq_eq_sum_sq,
    Finset.sum_add_distrib]
  rfl

theorem analyticOnNhd_coordFnAux (m : ℕ) (i : Unit ⊕ (Fin (m + 1) ⊕ Fin (m + 1))) :
    AnalyticOnNhd ℝ (coordFnAux m i) univ := by
  intro q _
  rcases i with ⟨⟩ | (j | j)
  · exact (ContinuousLinearMap.fst ℝ ℝ _).analyticAt q
  · have hpj : AnalyticAt ℝ (fun x : ℝ × EuclideanSpace ℂ (Fin (m + 1)) ↦ x.2.ofLp j) q :=
      (((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ _)).analyticAt q
    exact (Complex.reCLM.analyticAt _).comp hpj
  · have hpj : AnalyticAt ℝ (fun x : ℝ × EuclideanSpace ℂ (Fin (m + 1)) ↦ x.2.ofLp j) q :=
      (((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ _)).analyticAt q
    exact (Complex.imCLM.analyticAt _).comp hpj

theorem coordFnAux_zero (m : ℕ) (i : Unit ⊕ (Fin (m + 1) ⊕ Fin (m + 1))) :
    coordFnAux m i 0 = 0 := by
  rcases i with ⟨⟩ | (j | j) <;> simp [coordFnAux]

/-- Real-analyticity of `q ↦ cdiff (f ∘ imTail) (lift q) (tangLift φ q v')` on `ball 0 (ρ / 2)`. -/
theorem analyticOnNhd_cdiff_tangLift {m : ℕ} {ρ : ℝ}
    {φ f : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    (hf : AnalyticOnNhd ℝ f (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    (v' : EuclideanSpace ℂ (Fin (m + 1))) :
    AnalyticOnNhd ℝ
      (fun q ↦ cdiff (fun z ↦ f (imTailCLM m z)) (liftZeroCLM m q) (tangLift φ q v'))
      (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (ρ / 2)) := by
  intro q hq
  have hw : liftZeroCLM m q ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ :=
    liftZeroCLM_mem_ball hq
  have hgr_an : AnalyticAt ℝ (graphDefFn φ) (liftZeroCLM m q) :=
    analyticOnNhd_graphDefFn hφ _ hw
  have hft_an : AnalyticAt ℝ (fun z ↦ f (imTailCLM m z)) (liftZeroCLM m q) :=
    (hf _ (imTail_mem_ball hw)).comp (f := imTailCLM m) ((imTailCLM m).analyticAt _)
  have hcd_f : ∀ u : EuclideanSpace ℂ (Fin (m + 2)),
      AnalyticAt ℝ (fun p ↦ cdiff (fun z ↦ f (imTailCLM m z)) (liftZeroCLM m p) u) q := fun u ↦
    (analyticAt_cdiff_apply hft_an u).comp ((liftZeroCLM m).analyticAt q)
  have hcd_r : ∀ u : EuclideanSpace ℂ (Fin (m + 2)),
      AnalyticAt ℝ (fun p ↦ cdiff (graphDefFn φ) (liftZeroCLM m p) u) q := fun u ↦
    (analyticAt_cdiff_apply hgr_an u).comp ((liftZeroCLM m).analyticAt q)
  have hne : normalCoeff φ q ≠ 0 := by
    intro h0
    have := one_le_norm_normalCoeff hφ hq
    rw [h0, norm_zero] at this
    linarith
  have hinv : AnalyticAt ℝ (fun p ↦ (normalCoeff φ p)⁻¹) q :=
    (hcd_r (EuclideanSpace.single 0 1)).inv hne
  have heq : (fun p ↦ cdiff (fun z ↦ f (imTailCLM m z)) (liftZeroCLM m p) (tangLift φ p v')) =
      fun p ↦ cdiff (fun z ↦ f (imTailCLM m z)) (liftZeroCLM m p) (tailEmb m v') -
        ((normalCoeff φ p)⁻¹ *
          cdiff (graphDefFn φ) (liftZeroCLM m p) (tailEmb m v')) *
          cdiff (fun z ↦ f (imTailCLM m z)) (liftZeroCLM m p) (EuclideanSpace.single 0 1) := by
    funext p
    rw [tangLift_apply, map_sub, map_smul, smul_eq_mul]
  rw [heq]
  exact (hcd_f (tailEmb m v')).sub
    ((hinv.mul (hcd_r (tailEmb m v'))).mul (hcd_f (EuclideanSpace.single 0 1)))

/-- Real-analyticity of `q ↦ quadFormF φ F q v' w'` on `ball 0 (ρ / 2)`. -/
theorem analyticOnNhd_quadFormF {m s : ℕ} {ρ : ℝ}
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    {F : Fin s → (ℝ × EuclideanSpace ℂ (Fin (m + 1))) → ℝ}
    (hF : ∀ ℓ, AnalyticOnNhd ℝ (F ℓ) (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    (v' w' : EuclideanSpace ℂ (Fin (m + 1))) :
    AnalyticOnNhd ℝ (fun q ↦ quadFormF φ F q v' w')
      (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (ρ / 2)) := by
  intro q hq
  refine Finset.analyticAt_fun_sum Finset.univ fun ℓ _ ↦ ?_
  have hv := analyticOnNhd_cdiff_tangLift hφ (hF ℓ) v' q hq
  have hw := analyticOnNhd_cdiff_tangLift hφ (hF ℓ) w' q hq
  exact ((Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp hv).mul hw

/-- Real-analyticity of `q ↦ cdiff (f ∘ imTail) (lift q) (tangLift φ q (leviNull₁ φ q))`
on `ball 0 (ρ / 2)`. -/
private lemma analyticOnNhd_cdiff_leviNull₁ {ρ : ℝ}
    {φ f : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ))
    (hf : AnalyticOnNhd ℝ f (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ)) :
    AnalyticOnNhd ℝ
      (fun q ↦ cdiff (fun z ↦ f (imTailCLM 1 z)) (liftZeroCLM 1 q) (tangLift φ q (leviNull₁ φ q)))
      (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2)) := by
  have heq : (fun q ↦ cdiff (fun z ↦ f (imTailCLM 1 z)) (liftZeroCLM 1 q)
        (tangLift φ q (leviNull₁ φ q))) =
      fun q ↦ (-redLevi φ q e11 e21) *
          cdiff (fun z ↦ f (imTailCLM 1 z)) (liftZeroCLM 1 q) (tangLift φ q e11) +
        ((redLevi φ q e11 e11).re : ℂ) *
          cdiff (fun z ↦ f (imTailCLM 1 z)) (liftZeroCLM 1 q) (tangLift φ q e21) := by
    funext q
    rw [leviNull₁_eq, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
  rw [heq]
  intro q hq
  have h01 := (analyticOnNhd_redLevi hφ e11 e21 q hq).neg
  have h00 := (Complex.ofRealCLM.analyticAt _).comp
    ((Complex.reCLM.analyticAt _).comp (analyticOnNhd_redLevi hφ e11 e11 q hq))
  exact (h01.mul (analyticOnNhd_cdiff_tangLift hφ hf e11 q hq)).add
    (h00.mul (analyticOnNhd_cdiff_tangLift hφ hf e21 q hq))

/-- Real-analyticity of `q ↦ cdiff (f ∘ imTail) (lift q) (tangLift φ q (leviNull₂ φ q))`
on `ball 0 (ρ / 2)`. -/
private lemma analyticOnNhd_cdiff_leviNull₂ {ρ : ℝ}
    {φ f : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ))
    (hf : AnalyticOnNhd ℝ f (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ)) :
    AnalyticOnNhd ℝ
      (fun q ↦ cdiff (fun z ↦ f (imTailCLM 1 z)) (liftZeroCLM 1 q) (tangLift φ q (leviNull₂ φ q)))
      (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2)) := by
  have heq : (fun q ↦ cdiff (fun z ↦ f (imTailCLM 1 z)) (liftZeroCLM 1 q)
        (tangLift φ q (leviNull₂ φ q))) =
      fun q ↦ ((redLevi φ q e21 e21).re : ℂ) *
          cdiff (fun z ↦ f (imTailCLM 1 z)) (liftZeroCLM 1 q) (tangLift φ q e11) +
        (-conj (redLevi φ q e11 e21)) *
          cdiff (fun z ↦ f (imTailCLM 1 z)) (liftZeroCLM 1 q) (tangLift φ q e21) := by
    funext q
    rw [leviNull₂_eq, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
  rw [heq]
  intro q hq
  have h11 := (Complex.ofRealCLM.analyticAt _).comp
    ((Complex.reCLM.analyticAt _).comp (analyticOnNhd_redLevi hφ e21 e21 q hq))
  have h01 := ((Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp
    (analyticOnNhd_redLevi hφ e11 e21 q hq)).neg
  exact (h11.mul (analyticOnNhd_cdiff_tangLift hφ hf e11 q hq)).add
    (h01.mul (analyticOnNhd_cdiff_tangLift hφ hf e21 q hq))

/-- Real-analyticity of `psiRank1 φ F` on `ball 0 (ρ / 2)`. -/
theorem analyticOnNhd_psiRank1 {s : ℕ} {ρ : ℝ}
    {φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ))
    {F : Fin s → (ℝ × EuclideanSpace ℂ (Fin 2)) → ℝ}
    (hF : ∀ ℓ, AnalyticOnNhd ℝ (F ℓ) (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ)) :
    AnalyticOnNhd ℝ (psiRank1 φ F) (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2)) := by
  have heq : psiRank1 φ F = fun q ↦
      (∑ ℓ : Fin s,
        ((cdiff (fun z ↦ F ℓ (imTailCLM 1 z)) (liftZeroCLM 1 q)
            (tangLift φ q (leviNull₁ φ q))).re ^ 2 +
          (cdiff (fun z ↦ F ℓ (imTailCLM 1 z)) (liftZeroCLM 1 q)
            (tangLift φ q (leviNull₁ φ q))).im ^ 2)) +
      (∑ ℓ : Fin s,
        ((cdiff (fun z ↦ F ℓ (imTailCLM 1 z)) (liftZeroCLM 1 q)
            (tangLift φ q (leviNull₂ φ q))).re ^ 2 +
          (cdiff (fun z ↦ F ℓ (imTailCLM 1 z)) (liftZeroCLM 1 q)
            (tangLift φ q (leviNull₂ φ q))).im ^ 2)) := by
    funext q
    rw [psiRank1_eq, re_quadFormF_self, re_quadFormF_self]
    congr 1 <;> refine Finset.sum_congr rfl fun ℓ _ ↦ ?_ <;>
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] <;> ring
  rw [heq]
  intro q hq
  refine (Finset.analyticAt_fun_sum Finset.univ fun ℓ _ ↦ ?_).add
    (Finset.analyticAt_fun_sum Finset.univ fun ℓ _ ↦ ?_)
  · have h1 := analyticOnNhd_cdiff_leviNull₁ hφ (hF ℓ) q hq
    exact (((Complex.reCLM.analyticAt _).comp h1).pow 2).add
      (((Complex.imCLM.analyticAt _).comp h1).pow 2)
  · have h2 := analyticOnNhd_cdiff_leviNull₂ hφ (hF ℓ) q hq
    exact (((Complex.reCLM.analyticAt _).comp h2).pow 2).add
      (((Complex.imCLM.analyticAt _).comp h2).pow 2)

/-- Real-analyticity of `detQuadFormF φ F` on `ball 0 (ρ / 2)`. -/
theorem analyticOnNhd_detQuadFormF {s : ℕ} {ρ : ℝ}
    {φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ))
    {F : Fin s → (ℝ × EuclideanSpace ℂ (Fin 2)) → ℝ}
    (hF : ∀ ℓ, AnalyticOnNhd ℝ (F ℓ) (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ)) :
    AnalyticOnNhd ℝ (detQuadFormF φ F) (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2)) := by
  intro q hq
  have h00 := (Complex.reCLM.analyticAt _).comp (analyticOnNhd_quadFormF hφ hF e11 e11 q hq)
  have h11 := (Complex.reCLM.analyticAt _).comp (analyticOnNhd_quadFormF hφ hF e21 e21 q hq)
  have h01r := (Complex.reCLM.analyticAt _).comp (analyticOnNhd_quadFormF hφ hF e11 e21 q hq)
  have h01i := (Complex.imCLM.analyticAt _).comp (analyticOnNhd_quadFormF hφ hF e11 e21 q hq)
  have heq : detQuadFormF φ F = fun p ↦ (quadFormF φ F p e11 e11).re *
      (quadFormF φ F p e21 e21).re -
      ((quadFormF φ F p e11 e21).re * (quadFormF φ F p e11 e21).re +
        (quadFormF φ F p e11 e21).im * (quadFormF φ F p e11 e21).im) := by
    funext p; rw [detQuadFormF_eq, Complex.normSq_apply]
  rw [heq]
  exact (h00.mul h11).sub ((h01r.mul h01r).add (h01i.mul h01i))

/-! ### Elementary `2 × 2` Hermitian Eigenvalue and Ideal-Enlargement Lemmas -/

/-- Minimum-eigenvalue lower bound for a PSD `2 × 2` Hermitian matrix with bounded trace. -/
theorem herm2x2_min_eig_lower {h00 h11 : ℝ} {h01 : ℂ}
    (htr : 0 ≤ h00 + h11) (hdet : 0 ≤ h00 * h11 - Complex.normSq h01)
    {T_max : ℝ} (hT : h00 + h11 ≤ T_max) (hT0 : 0 ≤ T_max) (v0 v1 : ℂ) :
    ((h00 * h11 - Complex.normSq h01) / (T_max + 1)) *
        (Complex.normSq v0 + Complex.normSq v1) ≤
      h00 * Complex.normSq v0 + 2 * (conj v0 * v1 * h01).re + h11 * Complex.normSq v1 := by
  set D : ℝ := h00 * h11 - Complex.normSq h01
  set T : ℝ := h00 + h11
  set μ : ℝ := D / (T_max + 1)
  have hT1 : 0 < T_max + 1 := by linarith
  have h4D : 4 * D ≤ T ^ 2 := by
    have : 0 ≤ (h00 - h11) ^ 2 + 4 * Complex.normSq h01 := by
      have := Complex.normSq_nonneg h01; positivity
    dsimp only [D, T]; nlinarith
  have htr_sub : 0 ≤ (h00 - μ) + (h11 - μ) := by
    have h2μ : 2 * μ ≤ T := by
      rw [show 2 * μ = (2 * D) / (T_max + 1) by dsimp only [μ]; ring]
      rw [div_le_iff₀ hT1]
      nlinarith
    dsimp only [T] at h2μ; linarith
  have hdet_sub : 0 ≤ (h00 - μ) * (h11 - μ) - Complex.normSq h01 := by
    have hμT : μ * T ≤ D := by
      rw [show μ * T = (D * T) / (T_max + 1) by dsimp only [μ]; ring]
      rw [div_le_iff₀ hT1]
      nlinarith
    have hsq : 0 ≤ μ ^ 2 := sq_nonneg μ
    have : (h00 - μ) * (h11 - μ) - Complex.normSq h01 = D - μ * T + μ ^ 2 := by
      dsimp only [D, T]; ring
    linarith
  have hpsd := (herm2x2_psd_iff (h00 - μ) (h11 - μ) h01).mpr ⟨htr_sub, hdet_sub⟩ v0 v1
  linarith

/-- Maximum-eigenvalue upper bound for a PSD `2 × 2` Hermitian matrix: `Q(v, v) ≤ tr(Q) * ‖v‖^2`. -/
private lemma herm2x2_max_eig_upper {q00 q11 : ℝ} {q01 : ℂ}
    (htr : 0 ≤ q00 + q11) (hdet : 0 ≤ q00 * q11 - Complex.normSq q01) (v0 v1 : ℂ) :
    q00 * Complex.normSq v0 + 2 * (conj v0 * v1 * q01).re + q11 * Complex.normSq v1 ≤
      (q00 + q11) * (Complex.normSq v0 + Complex.normSq v1) := by
  have hpsd := (herm2x2_psd_iff q11 q00 (-q01)).mpr
    ⟨by linarith, by rw [Complex.normSq_neg]; linarith⟩ v0 v1
  have hneg : (conj v0 * v1 * (-q01)).re = -(conj v0 * v1 * q01).re := by
    rw [mul_neg, Complex.neg_re]
  rw [hneg] at hpsd
  linarith

/-- Pure `2 × 2` matrix core for the Rank-1 inner zone: `H + α Q - β I` is strictly positive
definite whenever `S_val > 0`, `psi ≥ (19 / 20) * S_val`, and `β` is sufficiently small. -/
private lemma herm2x2_rank1_inner_psd {h00 h11 q00 q11 T_max Q_max α β S_val : ℝ} {h01 q01 : ℂ}
    (hH_tr : 0 ≤ h00 + h11) (hH_det : 0 ≤ h00 * h11 - Complex.normSq h01)
    (hH_le : h00 + h11 ≤ T_max) (_hT0 : 0 ≤ T_max)
    (hQ_tr : 0 ≤ q00 + q11) (hQ_det : 0 ≤ q00 * q11 - Complex.normSq q01)
    (hQ_le : q00 + q11 ≤ Q_max) (hQ0 : 0 ≤ Q_max)
    (hS : 0 < S_val) (hα : 0 < α) (hβ : 0 ≤ β)
    (hψ_lo : (19 / 20) * S_val ≤
      (q00 * Complex.normSq (-h01) + 2 * (conj (-h01) * (h00 : ℂ) * q01).re +
        q11 * Complex.normSq (h00 : ℂ)) +
      (q00 * Complex.normSq (h11 : ℂ) + 2 * (conj (h11 : ℂ) * (-conj h01) * q01).re +
        q11 * Complex.normSq (-conj h01)))
    (hβ_tr : 4 * β ^ 2 * (Q_max + 1) ≤ (1 / 4) * ((19 / 20) * S_val))
    (hβ_det : β * T_max * (T_max + α * Q_max) ≤ (1 / 2) * α * ((19 / 20) * S_val)) :
    0 < (h00 + α * q00 - β) + (h11 + α * q11 - β) ∧
      0 < (h00 + α * q00 - β) * (h11 + α * q11 - β) -
        Complex.normSq (h01 + (α : ℂ) * q01) := by
  set T : ℝ := h00 + h11
  set D : ℝ := h00 * h11 - Complex.normSq h01
  set T_Q : ℝ := q00 + q11
  set ψ : ℝ :=
    (q00 * Complex.normSq (-h01) + 2 * (conj (-h01) * (h00 : ℂ) * q01).re +
      q11 * Complex.normSq (h00 : ℂ)) +
    (q00 * Complex.normSq (h11 : ℂ) + 2 * (conj (h11 : ℂ) * (-conj h01) * q01).re +
      q11 * Complex.normSq (-conj h01))
  have hψ_hi : ψ ≤ (Q_max + 1) * T ^ 2 := by
    have h1 := herm2x2_max_eig_upper hQ_tr hQ_det (-h01) (h00 : ℂ)
    have h2 := herm2x2_max_eig_upper hQ_tr hQ_det (h11 : ℂ) (-conj h01)
    have hns : (Complex.normSq (-h01) + Complex.normSq (h00 : ℂ)) +
        (Complex.normSq (h11 : ℂ) + Complex.normSq (-conj h01)) ≤ T ^ 2 := by
      rw [Complex.normSq_neg, Complex.normSq_neg, Complex.normSq_conj, Complex.normSq_ofReal,
        Complex.normSq_ofReal]
      dsimp only [T]; nlinarith
    have hsum : ψ ≤ T_Q * T ^ 2 := by
      have : ψ ≤ T_Q * ((Complex.normSq (-h01) + Complex.normSq (h00 : ℂ)) +
          (Complex.normSq (h11 : ℂ) + Complex.normSq (-conj h01))) := by
        dsimp only [ψ, T_Q]; linarith
      exact this.trans (mul_le_mul_of_nonneg_left hns hQ_tr)
    exact hsum.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg T))
  have hT_pos : 0 < T := by
    by_contra hle
    have hT0' : T = 0 := le_antisymm (not_lt.mp hle) hH_tr
    rw [hT0', zero_pow two_ne_zero, mul_zero] at hψ_hi
    linarith
  have h2β_le : 2 * β ≤ (1 / 2) * T := by
    have hsq : (2 * β) ^ 2 ≤ ((1 / 2) * T) ^ 2 := by
      have h1 : (Q_max + 1) * (2 * β) ^ 2 ≤ (Q_max + 1) * ((1 / 2) * T) ^ 2 := by nlinarith
      exact le_of_mul_le_mul_left h1 (by linarith)
    exact le_of_sq_le_sq hsq (by linarith)
  have htr_pos : 0 < (h00 + α * q00 - β) + (h11 + α * q11 - β) := by
    have : 0 ≤ α * T_Q := mul_nonneg hα.le hQ_tr
    dsimp only [T, T_Q] at *; linarith
  refine ⟨htr_pos, ?_⟩
  have hT_det : 0 < T * ((h00 + α * q00 - β) * (h11 + α * q11 - β) -
      Complex.normSq (h01 + (α : ℂ) * q01)) := by
    have hexp : (h00 + α * q00 - β) * (h11 + α * q11 - β) -
          Complex.normSq (h01 + (α : ℂ) * q01) =
        ((h00 + α * q00) * (h11 + α * q11) - Complex.normSq (h01 + (α : ℂ) * q01)) -
          β * (T + α * T_Q) + β ^ 2 := by dsimp only [T, T_Q]; ring
    rw [hexp, herm2x2_det_add_smul]
    have hadj := herm2x2_adj_identity h00 h11 q00 q11 h01 q01
    have hmul : T * (D + α * (h11 * q00 + h00 * q11 - 2 * (h01 * conj q01).re) +
          α ^ 2 * (q00 * q11 - Complex.normSq q01) - β * (T + α * T_Q) + β ^ 2) =
        T * D + α * (ψ + D * T_Q) + T * α ^ 2 * (q00 * q11 - Complex.normSq q01) -
          β * T * (T + α * T_Q) + T * β ^ 2 := by
      have : T * (h11 * q00 + h00 * q11 - 2 * (h01 * conj q01).re) = ψ + D * T_Q := by
        dsimp only [T, D, T_Q, ψ]; linarith
      calc T * (D + α * (h11 * q00 + h00 * q11 - 2 * (h01 * conj q01).re) +
              α ^ 2 * (q00 * q11 - Complex.normSq q01) - β * (T + α * T_Q) + β ^ 2)
          = T * D + α * (T * (h11 * q00 + h00 * q11 - 2 * (h01 * conj q01).re)) +
              T * α ^ 2 * (q00 * q11 - Complex.normSq q01) - β * T * (T + α * T_Q) + T * β ^ 2 := by
            ring
        _ = T * D + α * (ψ + D * T_Q) + T * α ^ 2 * (q00 * q11 - Complex.normSq q01) -
              β * T * (T + α * T_Q) + T * β ^ 2 := by rw [this]
    rw [hmul]
    have hnn1 : 0 ≤ T * D := mul_nonneg hT_pos.le hH_det
    have hnn2 : 0 ≤ α * (D * T_Q) := mul_nonneg hα.le (mul_nonneg hH_det hQ_tr)
    have hnn3 : 0 ≤ T * α ^ 2 * (q00 * q11 - Complex.normSq q01) :=
      mul_nonneg (mul_nonneg hT_pos.le (sq_nonneg α)) hQ_det
    have hnn4 : 0 ≤ T * β ^ 2 := mul_nonneg hT_pos.le (sq_nonneg β)
    have hβ_bnd : β * T * (T + α * T_Q) ≤ β * T_max * (T_max + α * Q_max) := by
      have h1 : β * T ≤ β * T_max := mul_le_mul_of_nonneg_left hH_le hβ
      have h2 : T + α * T_Q ≤ T_max + α * Q_max :=
        add_le_add hH_le (mul_le_mul_of_nonneg_left hQ_le hα.le)
      exact mul_le_mul h1 h2 (by nlinarith) (by nlinarith)
    have hαψ : α * ((19 / 20) * S_val) ≤ α * ψ := mul_le_mul_of_nonneg_left hψ_lo hα.le
    have hpos : 0 < (1 / 2) * α * ((19 / 20) * S_val) := by positivity
    linarith
  exact pos_of_mul_pos_right hT_det hT_pos.le

/-- Strict enlargement of `vanishingIdealOn` from a containment of zero sets and a witness `w`. -/
private lemma vanishingIdealOn_strict_mono_of_witness {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g w : E → ℝ} (hw : AnalyticAt ℝ w 0)
    (hsub : ∀ᶠ x in 𝓝 (0 : E), g x = 0 → f x = 0)
    (hw_g : ∀ᶠ x in 𝓝 (0 : E), g x = 0 → w x = 0)
    (hw_not_f : ∀ r > 0, ∃ x ∈ ball (0 : E) r, f x = 0 ∧ w x ≠ 0) :
    vanishingIdealOn f univ < vanishingIdealOn g univ := by
  have hle : vanishingIdealOn f univ ≤ vanishingIdealOn g univ := by
    intro φ hφ
    obtain ⟨a, ha, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ
    rw [mem_vanishingIdealOn_iff ha] at hφ ⊢
    filter_upwards [hsub, hφ] with x hx1 hx2 hgx _
    exact hx2 (hx1 hgx) trivial
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hmem_g : TauCeti.analyticGerms.ofAnalyticAt w hw ∈ vanishingIdealOn g univ := by
    rw [mem_vanishingIdealOn_iff hw]
    exact hw_g.mono fun x hx hgx _ ↦ hx hgx
  have hmem_f : TauCeti.analyticGerms.ofAnalyticAt w hw ∈ vanishingIdealOn f univ :=
    heq ▸ hmem_g
  rw [mem_vanishingIdealOn_iff hw] at hmem_f
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hmem_f
  obtain ⟨x, hx, hfx, hwx⟩ := hw_not_f r hr
  exact hwx (hball x hx hfx trivial)

/-- Specialization of `vanishingIdealOn_strict_mono_of_witness` to the witness `q ↦ radSq q * W q`
when `S = G + radSq * W` vanishes on `{g = 0}` near `0`. -/
private lemma vanishingIdealOn_strict_mono_of_radSq_mul {m : ℕ} {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁)
    {f g G W : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hW_an : AnalyticAt ℝ W 0) (hG_nn : ∀ q, 0 ≤ G q) (hW_nn : ∀ q, 0 ≤ W q)
    (hkey : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (ρ₁ / 2),
      g q = 0 → f q = 0 ∧ G q + radSq q * W q = 0)
    (hW_wit : ∀ r > 0, ∃ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) r,
      f q = 0 ∧ q ≠ 0 ∧ 0 < W q) :
    vanishingIdealOn f univ < vanishingIdealOn g univ := by
  have hw_an : AnalyticAt ℝ (fun q ↦ radSq q * W q) 0 :=
    (analyticOnNhd_radSq m 0 (mem_univ _)).mul hW_an
  refine vanishingIdealOn_strict_mono_of_witness hw_an
    (Filter.eventually_of_mem (ball_mem_nhds 0 (half_pos hρ₁)) fun q hq h0 ↦ (hkey q hq h0).1)
    (Filter.eventually_of_mem (ball_mem_nhds 0 (half_pos hρ₁)) fun q hq h0 ↦ ?_) ?_
  · have hS0 := (hkey q hq h0).2
    have hrW0 : 0 ≤ radSq q * W q := mul_nonneg (by rw [radSq_eq]; positivity) (hW_nn q)
    linarith [hG_nn q]
  · intro r hr
    obtain ⟨q, hq, hf0, hq0, hWq⟩ := hW_wit r hr
    refine ⟨q, hq, hf0, ne_of_gt (mul_pos ?_ hWq)⟩
    have hns := (norm_sq_le_radSq_and_le q).1
    have hnp : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    nlinarith

/-- Continuous real-analytic function bounded on a closed ball inside its domain. -/
theorem exists_nonneg_bound_on_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {f : E → ℝ} {r ρ : ℝ} (_hr : 0 < r) (hrρ : r < ρ)
    (hf : AnalyticOnNhd ℝ f (ball (0 : E) ρ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ ball (0 : E) r, f x ≤ C := by
  have hcont : ContinuousOn f (closedBall (0 : E) r) := fun x hx ↦
    (hf x (closedBall_subset_ball hrρ hx)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, fun x hx ↦ ?_⟩
  exact (le_abs_self (f x)).trans ((hC x (ball_subset_closedBall hx)).trans (le_max_left _ _))

private lemma norm_e10_eq : ‖e10‖ = 1 := by
  change ‖(EuclideanSpace.single 0 (1 : ℂ) : EuclideanSpace ℂ (Fin 1))‖ = 1
  simp

private lemma lincomb_e11_e21_zero (v0 v1 : ℂ) : (v0 • e11 + v1 • e21).ofLp 0 = v0 := by
  let v' : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![v0, v1]
  have hv : v' = v0 • e11 + v1 • e21 := by
    simpa [v'] using eq_coord_e11_add_e21 v'
  rw [← hv]; rfl

private lemma lincomb_e11_e21_one (v0 v1 : ℂ) : (v0 • e11 + v1 • e21).ofLp 1 = v1 := by
  let v' : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![v0, v1]
  have hv : v' = v0 • e11 + v1 • e21 := by
    simpa [v'] using eq_coord_e11_add_e21 v'
  rw [← hv]; rfl

private lemma exists_ball_small_of_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ c : ℝ} {S : E → ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (hS : AnalyticOnNhd ℝ S (ball (0 : E) ρ)) (hS0 : S 0 = 0) :
    ∃ r > 0, ∀ q ∈ ball (0 : E) r, S q < c := by
  have h0 : S 0 < c := by rw [hS0]; exact hc
  exact Metric.eventually_nhds_iff_ball.mp ((hS 0 (mem_ball_self hρ)).continuousAt.eventually
    (Iio_mem_nhds h0))

private lemma lojasiewicz_core_bump {m s t : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {φ inv : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    {F : Fin s → (ℝ × EuclideanSpace ℂ (Fin (m + 1))) → ℝ}
    {H : Fin t → (ℝ × EuclideanSpace ℂ (Fin (m + 1))) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    (hF : ∀ ℓ, AnalyticOnNhd ℝ (F ℓ) (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    (hH : ∀ i, AnalyticOnNhd ℝ (H i) (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    (hinv_an : AnalyticOnNhd ℝ inv (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    (hinv_nn : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ, 0 ≤ inv q)
    (hF_van : ∀ ℓ, ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ,
      inv q = 0 → F ℓ q = 0)
    (hG_an : AnalyticOnNhd ℝ (fun q ↦ ∑ ℓ : Fin s, (F ℓ q) ^ 2)
      (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    (hG_le_S : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ,
      (∑ ℓ : Fin s, (F ℓ q) ^ 2) ≤ ∑ i : Fin t, (H i q) ^ 2)
    (hS0 : (∑ i : Fin t, (H i 0) ^ 2) = 0) (L : ℕ) :
    ∃ (C_L : ℝ) (N : ℕ) (r_loj r₀ C_out C_in : ℝ),
      let M : ℕ := max 3 (max (L + 1) (2 * N))
      0 < C_L ∧ 1 ≤ N ∧ 0 < r_loj ∧
      (∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) r_loj,
        (∑ ℓ : Fin s, (F ℓ q) ^ 2) ^ N ≤ C_L * inv q) ∧
      3 ≤ M ∧ 2 * L + 1 ≤ 4 * M ∧ 4 * N ≤ 2 * M ∧
      0 < r₀ ∧ r₀ < ρ / 2 ∧ 0 < C_out ∧ 0 < C_in ∧
      (∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) r₀,
        (∑ i : Fin t, (H i q) ^ 2) ≤ 1) ∧
      AnalyticOnNhd ℝ
        (bumpFun M (fun q ↦ ∑ i, (H i q) ^ 2) (fun q ↦ ∑ ℓ, (F ℓ q) ^ 2)) (ball 0 ρ) ∧
      (bumpFun M (fun q ↦ ∑ i, (H i q) ^ 2) (fun q ↦ ∑ ℓ, (F ℓ q) ^ 2))
        =O[𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1)))] (fun q ↦ ‖q‖ ^ (4 * M)) ∧
      (∀ ε ∈ Icc (0 : ℝ) 1, ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) r₀,
        ∀ v' : EuclideanSpace ℂ (Fin (m + 1)),
          (redLevi φ q v' v').re -
            C_out * ε * (∑ i : Fin t, (H i q) ^ 2) ^ (2 * M) * ‖v'‖ ^ 2 ≤
          (redLevi (fun x ↦ φ x - ε *
            bumpFun M (fun y ↦ ∑ i, (H i y) ^ 2) (fun y ↦ ∑ ℓ, (F ℓ y) ^ 2) x) q v' v').re) ∧
      (∀ ε ∈ Icc (0 : ℝ) 1, ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) r₀,
        (∑ ℓ : Fin s, (F ℓ q) ^ 2) ≤ (1 / 20) * (∑ i : Fin t, (H i q) ^ 2) ^ 4 →
        ∀ v' : EuclideanSpace ℂ (Fin (m + 1)),
          (redLevi φ q v' v').re +
            (1 / 4) * ε * (∑ i : Fin t, (H i q) ^ 2) ^ (2 * M + 4) * (quadFormF φ F q v' v').re -
            C_in * ε * (∑ i : Fin t, (H i q) ^ 2) ^ (2 * M + 6) * ‖v'‖ ^ 2 ≤
          (redLevi (fun x ↦ φ x - ε *
            bumpFun M (fun y ↦ ∑ i, (H i y) ^ 2) (fun y ↦ ∑ ℓ, (F ℓ y) ^ 2) x) q v' v').re) := by
  obtain ⟨C_L, N, hCL, hN, hLoj⟩ := exists_lojasiewicz_comparison
    (hinv_an 0 (mem_ball_self hρ)) (hG_an 0 (mem_ball_self hρ))
    (Filter.eventually_of_mem (ball_mem_nhds 0 hρ) hinv_nn)
    (.of_forall fun q ↦ Finset.sum_nonneg fun ℓ _ ↦ sq_nonneg (F ℓ q))
    (Filter.eventually_of_mem (ball_mem_nhds 0 hρ) fun q hq h0 ↦
      Finset.sum_eq_zero fun ℓ _ ↦ by rw [hF_van ℓ q hq h0, zero_pow two_ne_zero])
  obtain ⟨r_loj, hr_loj, hLoj_ball⟩ := Metric.eventually_nhds_iff_ball.mp hLoj
  let M : ℕ := max 3 (max (L + 1) (2 * N))
  have hM3 : 3 ≤ M := le_max_left _ _
  have hM_L : 2 * L + 1 ≤ 4 * M := by
    have : L + 1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hM_N : 4 * N ≤ 2 * M := by
    have : 2 * N ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    omega
  obtain ⟨r₀, C_out, C_in, hrest⟩ := core_bump_perturbation hρ hφ hF hH hG_le_S hS0 hM3
  exact ⟨C_L, N, r_loj, r₀, C_out, C_in, hCL, hN, hr_loj, hLoj_ball, hM3, hM_L, hM_N, hrest⟩

theorem isBigO_pow_le {E : Type*} [NormedAddCommGroup E]
    {a b : ℕ} (hab : a ≤ b) :
    (fun q : E ↦ ‖q‖ ^ b) =O[𝓝 (0 : E)] (fun q : E ↦ ‖q‖ ^ a) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [ball_mem_nhds (0 : E) zero_lt_one] with q hq
  rw [mem_ball_zero_iff] at hq
  simp only [one_mul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg q) _)]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hab

private lemma min4_radius_spec {r₀ r_loj r_s R : ℝ}
    (hr₀ : 0 < r₀) (hr₀_le : r₀ ≤ R) (hr_loj : 0 < r_loj) (hr_s : 0 < r_s) :
    let ρ₁ := min (min r₀ r_loj) (min r_s (1 / 2))
    0 < ρ₁ ∧ ρ₁ ≤ r₀ ∧ ρ₁ ≤ r_loj ∧ ρ₁ ≤ r_s ∧ ρ₁ ≤ 1 / 2 ∧ ρ₁ ≤ R := by
  intro ρ₁
  have h1 : ρ₁ ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  exact ⟨by dsimp only [ρ₁]; positivity, h1, (min_le_left _ _).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
    h1.trans hr₀_le⟩

private lemma bump_perturbed_graph_props {m t L M : ℕ} {ρ ρ₁ ε : ℝ}
    {φ S G : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    {H : Fin t → (ℝ × EuclideanSpace ℂ (Fin (m + 1))) → ℝ}
    (hρ₁_le : ρ₁ ≤ ρ / 2) (hε_pos : 0 < ε) (hM_L : 2 * L + 1 ≤ 4 * M)
    (hφ_half : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (ρ / 2)))
    (hH_sum : ∀ q, (∑ i : Fin t, (H i q) ^ 2) = S q)
    (hB_an : AnalyticOnNhd ℝ (bumpFun M (fun q ↦ ∑ i, (H i q) ^ 2) G)
      (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (ρ / 2)))
    (hB_O : (bumpFun M (fun q ↦ ∑ i, (H i q) ^ 2) G) =O[𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1)))]
      (fun q ↦ ‖q‖ ^ (4 * M))) :
    let B := bumpFun M (fun q ↦ ∑ i, (H i q) ^ 2) G
    let φ₁ := fun q ↦ φ q - ε * B q
    (∀ q, B q = bumpFun M S G q) ∧ (∀ q, 0 ≤ S q) ∧ (∀ q, 0 ≤ B q) ∧
      AnalyticOnNhd ℝ φ₁ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ₁) ∧
      (∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ₁, φ₁ q ≤ φ q) ∧
      Asymptotics.IsBigO (𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))))
        (fun q ↦ φ q - φ₁ q) (fun q ↦ ‖q‖ ^ (2 * L + 1)) := by
  intro B φ₁
  have hB_eq : ∀ q, B q = bumpFun M S G q := fun q ↦ by
    dsimp only [B]; simp only [bumpFun_expand, hH_sum q]
  have hS_nn : ∀ q, 0 ≤ S q := fun q ↦ by
    rw [← hH_sum q]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB_nn : ∀ q, 0 ≤ B q := fun q ↦ by rw [hB_eq q]; exact bumpFun_nonneg M S G (hS_nn q)
  refine ⟨hB_eq, hS_nn, hB_nn, ?_, ?_, ?_⟩
  · exact fun q hq ↦ (hφ_half q (ball_subset_ball hρ₁_le hq)).sub
      (analyticAt_const.mul (hB_an q (ball_subset_ball hρ₁_le hq)))
  · exact fun q _ ↦ by dsimp only [φ₁]; linarith [mul_nonneg hε_pos.le (hB_nn q)]
  · have hsub : (fun q ↦ φ q - φ₁ q) = fun q ↦ ε * B q :=
      funext fun q ↦ by dsimp only [φ₁]; ring
    rw [hsub]
    exact (hB_O.const_mul_left ε).trans (isBigO_pow_le hM_L)

private lemma sum_sq_at_zero_of_radSq_mul {m s t : ℕ} {ρ : ℝ} (hρ_half : 0 < ρ / 2)
    {Z : (ℝ × EuclideanSpace ℂ (Fin (m + 1))) → ℝ}
    {F : Fin s → (ℝ × EuclideanSpace ℂ (Fin (m + 1))) → ℝ}
    {P : (ℝ × EuclideanSpace ℂ (Fin (m + 1))) → ℝ}
    {H : Fin t → (ℝ × EuclideanSpace ℂ (Fin (m + 1))) → ℝ}
    (hF_van : ∀ ℓ, ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (ρ / 2),
      Z q = 0 → F ℓ q = 0)
    (hZ0 : Z 0 = 0)
    (hH_sum : ∀ q, (∑ i : Fin t, (H i q) ^ 2) = (∑ ℓ : Fin s, (F ℓ q) ^ 2) + radSq q * P q) :
    (∑ i : Fin t, (H i 0) ^ 2) = 0 := by
  rw [hH_sum 0]
  have hG0 : (∑ ℓ : Fin s, (F ℓ 0) ^ 2) = 0 :=
    Finset.sum_eq_zero fun ℓ _ ↦ by
      rw [hF_van ℓ 0 (mem_ball_self hρ_half) hZ0, zero_pow two_ne_zero]
  simp [hG0]

private lemma bumpFun_eq_zero_of_S_zero {m M : ℕ} (hM : 1 ≤ M)
    {S G : (ℝ × EuclideanSpace ℂ (Fin (m + 1))) → ℝ} {q : ℝ × EuclideanSpace ℂ (Fin (m + 1))}
    (hS0 : S q = 0) : bumpFun M S G q = 0 := by
  rw [bumpFun_expand, hS0, zero_pow (by omega), zero_pow (by omega), zero_pow (by omega)]
  ring

private lemma norm_sq_lincomb_e11_e21 (v0 v1 : ℂ) :
    ‖v0 • e11 + v1 • e21‖ ^ 2 = Complex.normSq v0 + Complex.normSq v1 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, lincomb_e11_e21_zero, lincomb_e11_e21_one]

theorem redLevi_psd_2x2 {ρ : ℝ} {φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ))
    {q : ℝ × EuclideanSpace ℂ (Fin 2)} (hq : q ∈ ball 0 (ρ / 2))
    (hlevi : ∀ v' : EuclideanSpace ℂ (Fin 2), 0 ≤ (redLevi φ q v' v').re) :
    0 ≤ (redLevi φ q e11 e11).re + (redLevi φ q e21 e21).re ∧
      0 ≤ (redLevi φ q e11 e11).re * (redLevi φ q e21 e21).re -
        Complex.normSq (redLevi φ q e11 e21) := by
  refine (herm2x2_psd_iff _ _ _).mp fun v0 v1 ↦ ?_
  have hv := hlevi (v0 • e11 + v1 • e21)
  rw [re_redLevi_dim1_eq hφ hq, lincomb_e11_e21_zero, lincomb_e11_e21_one] at hv
  exact hv

private lemma quadFormF_psd_2x2 {s : ℕ} (φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ)
    (F : Fin s → (ℝ × EuclideanSpace ℂ (Fin 2)) → ℝ) (q : ℝ × EuclideanSpace ℂ (Fin 2)) :
    0 ≤ (quadFormF φ F q e11 e11).re + (quadFormF φ F q e21 e21).re ∧
      0 ≤ (quadFormF φ F q e11 e11).re * (quadFormF φ F q e21 e21).re -
        Complex.normSq (quadFormF φ F q e11 e21) := by
  refine (herm2x2_psd_iff _ _ _).mp fun v0 v1 ↦ ?_
  have hv := re_quadFormF_self_nonneg φ F q (v0 • e11 + v1 • e21)
  rw [re_quadFormF_dim1_eq, lincomb_e11_e21_zero, lincomb_e11_e21_one] at hv
  exact hv

private lemma analyticOnNhd_sum_sq_half {m s : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    {F : Fin s → (ℝ × EuclideanSpace ℂ (Fin (m + 1))) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    (hF : ∀ ℓ, AnalyticOnNhd ℝ (F ℓ) (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ)) :
    0 < ρ / 2 ∧
      AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (ρ / 2)) ∧
      (∀ ℓ, AnalyticOnNhd ℝ (F ℓ) (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (ρ / 2))) ∧
      AnalyticOnNhd ℝ (fun q ↦ ∑ ℓ : Fin s, (F ℓ q) ^ 2)
        (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (ρ / 2)) := by
  have hsub : ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (ρ / 2) ⊆ ball 0 ρ :=
    ball_subset_ball (by linarith)
  refine ⟨half_pos hρ, hφ.mono hsub, fun ℓ ↦ (hF ℓ).mono hsub, fun q hq ↦ ?_⟩
  exact Finset.analyticAt_fun_sum Finset.univ fun ℓ _ ↦ ((hF ℓ).mono hsub q hq).pow 2

/-! ### Bumping Step 1: Dimension `m = 0` (`ℂ²`) -/

/-- **Outward bumping step in `ℂ²` (`m = 0`)**: given finitely many real-analytic functions `F_ℓ`
vanishing on `{leviScalar φ = 0}` near `0` whose quadratic form `(quadFormF φ F · e10 e10).re`
does not vanish identically on `{leviScalar φ = 0} \ {0}` near `0`, produces an outward bumped
pseudoconvex graph `φ₁ ≤ φ` agreeing with `φ` on `{leviScalar φ₁ = 0}` to order `2L + 1` with
strictly larger vanishing ideal `vanishingIdealOn (leviScalar φ) univ < vanishingIdealOn
(leviScalar φ₁) univ`. -/
theorem bumping_step_dim0 {s L : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {φ : ℝ × EuclideanSpace ℂ (Fin 1) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) ρ))
    (hφ_levi : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) (ρ / 2), 0 ≤ leviScalar φ q)
    {F : Fin s → (ℝ × EuclideanSpace ℂ (Fin 1)) → ℝ}
    (hF : ∀ ℓ, AnalyticOnNhd ℝ (F ℓ) (ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) ρ))
    (hF_van : ∀ ℓ, ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) (ρ / 2),
      leviScalar φ q = 0 → F ℓ q = 0)
    (hZ0 : leviScalar φ 0 = 0)
    (hQ_not_mem : ∀ r > 0, ∃ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) r,
      leviScalar φ q = 0 ∧ q ≠ 0 ∧ 0 < (quadFormF φ F q e10 e10).re) :
    ∃ (ρ₁ : ℝ) (φ₁ : ℝ × EuclideanSpace ℂ (Fin 1) → ℝ),
      0 < ρ₁ ∧ ρ₁ ≤ ρ / 2 ∧
      AnalyticOnNhd ℝ φ₁ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) ρ₁) ∧
      (∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) ρ₁, φ₁ q ≤ φ q) ∧
      Asymptotics.IsBigO (𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 1)))
        (fun q ↦ φ q - φ₁ q) (fun q ↦ ‖q‖ ^ (2 * L + 1)) ∧
      (∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) (ρ₁ / 2), 0 ≤ leviScalar φ₁ q) ∧
      (∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) (ρ₁ / 2),
        leviScalar φ₁ q = 0 → leviScalar φ q = 0 ∧ φ₁ q = φ q) ∧
      vanishingIdealOn (leviScalar φ) univ < vanishingIdealOn (leviScalar φ₁) univ := by
  let G : ℝ × EuclideanSpace ℂ (Fin 1) → ℝ := fun q ↦ ∑ ℓ : Fin s, (F ℓ q) ^ 2
  let Q : ℝ × EuclideanSpace ℂ (Fin 1) → ℝ := fun q ↦ (quadFormF φ F q e10 e10).re
  let S : ℝ × EuclideanSpace ℂ (Fin 1) → ℝ := fun q ↦ G q + radSq q * Q q
  obtain ⟨hρ_half, hφ_half, hF_half, hG_an⟩ := analyticOnNhd_sum_sq_half hρ hφ hF
  have hQ_an : AnalyticOnNhd ℝ Q (ball 0 (ρ / 2)) := fun q hq ↦
    (Complex.reCLM.analyticAt _).comp (analyticOnNhd_quadFormF hφ hF e10 e10 q hq)
  have hS_an : AnalyticOnNhd ℝ S (ball 0 (ρ / 2)) := fun q hq ↦
    (hG_an q hq).add ((analyticOnNhd_radSq 0 q (mem_univ _)).mul (hQ_an q hq))
  -- Write `S` as a finite sum of squares `∑ i : Fin t, (H i q)^2`
  let ι := Fin s ⊕ ((Unit ⊕ (Fin 1 ⊕ Fin 1)) × Fin s × Bool)
  let H_raw : ι → (ℝ × EuclideanSpace ℂ (Fin 1)) → ℝ := fun idx q ↦
    match idx with
    | Sum.inl ℓ => F ℓ q
    | Sum.inr (c, ℓ, false) =>
        coordFnAux 0 c q * (cdiff (fun z ↦ F ℓ (imTailCLM 0 z))
          (liftZeroCLM 0 q) (tangLift φ q e10)).re
    | Sum.inr (c, ℓ, true) =>
        coordFnAux 0 c q * (cdiff (fun z ↦ F ℓ (imTailCLM 0 z))
          (liftZeroCLM 0 q) (tangLift φ q e10)).im
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let H : Fin (Fintype.card ι) → (ℝ × EuclideanSpace ℂ (Fin 1)) → ℝ := fun i ↦ H_raw (eι i)
  have hH_sum : ∀ q, (∑ i : Fin (Fintype.card ι), (H i q) ^ 2) = S q := fun q ↦ by
    change (∑ i, (H_raw (eι i) q) ^ 2) = G q + radSq q * Q q
    rw [Equiv.sum_comp eι (fun x ↦ (H_raw x q) ^ 2), Fintype.sum_sum_type]
    congr 1
    rw [Fintype.sum_prod_type]
    have hinner_sum : ∀ c : Unit ⊕ (Fin 1 ⊕ Fin 1),
        (∑ p : Fin s × Bool, (H_raw (Sum.inr (c, p)) q) ^ 2) =
          (coordFnAux 0 c q) ^ 2 * Q q := fun c ↦ by
      rw [Fintype.sum_prod_type]
      have hbool : ∀ ℓ : Fin s,
          (∑ b : Bool, (H_raw (Sum.inr (c, ℓ, b)) q) ^ 2) =
            (coordFnAux 0 c q) ^ 2 *
              ‖cdiff (fun z ↦ F ℓ (imTailCLM 0 z)) (liftZeroCLM 0 q) (tangLift φ q e10)‖ ^ 2 :=
        fun ℓ ↦ by
          rw [Fintype.sum_bool, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          dsimp only [H_raw]; ring
      simp_rw [hbool, ← Finset.mul_sum]
      congr 1
      exact (re_quadFormF_self φ F q e10).symm
    simp_rw [hinner_sum, ← Finset.sum_mul, sum_sq_coordFnAux]
  have hH_an : ∀ i, AnalyticOnNhd ℝ (H i) (ball 0 (ρ / 2)) := fun i q hq ↦ by
    dsimp only [H]
    rcases eι i with ℓ | ⟨c, ℓ, b⟩
    · exact hF_half ℓ q hq
    · cases b
      · exact (analyticOnNhd_coordFnAux 0 c q (mem_univ _)).mul
          ((Complex.reCLM.analyticAt _).comp (analyticOnNhd_cdiff_tangLift hφ (hF ℓ) e10 q hq))
      · exact (analyticOnNhd_coordFnAux 0 c q (mem_univ _)).mul
          ((Complex.imCLM.analyticAt _).comp (analyticOnNhd_cdiff_tangLift hφ (hF ℓ) e10 q hq))
  have hG_le_S : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) (ρ / 2),
      (∑ ℓ : Fin s, (F ℓ q) ^ 2) ≤ ∑ i : Fin (Fintype.card ι), (H i q) ^ 2 := fun q _ ↦ by
    rw [hH_sum q]
    have hrad : 0 ≤ radSq q := by rw [radSq_eq]; positivity
    have hQ0 : 0 ≤ Q q := re_quadFormF_self_nonneg φ F q e10
    dsimp only [S, G]; linarith [mul_nonneg hrad hQ0]
  have hS0 : (∑ i : Fin (Fintype.card ι), (H i 0) ^ 2) = 0 :=
    sum_sq_at_zero_of_radSq_mul hρ_half hF_van hZ0 hH_sum
  obtain ⟨C_L, N, r_loj, r₀, C_out, C_in, hCL, hN, hr_loj, hLoj_ball,
    hM3, hM_L, hM_N, hr₀, hr₀_q, hCout, hCin, hS_le1, hB_an, hB_O, hOuter, hInner⟩ :=
    lojasiewicz_core_bump hρ_half hφ_half hF_half hH_an (analyticOnNhd_leviScalar hφ)
      hφ_levi hF_van hG_an hG_le_S hS0 L
  let M : ℕ := max 3 (max (L + 1) (2 * N))
  obtain ⟨r_s, hr_s, hr_s_S⟩ := exists_ball_small_of_zero (c := 1 / (10 * C_in)) hρ_half
    (by positivity) hS_an (by rw [← hH_sum 0, hS0])
  let ρ₁ : ℝ := min (min r₀ r_loj) (min r_s (1 / 2))
  obtain ⟨hρ₁, hρ₁_r0, hρ₁_loj, hρ₁_rs, hρ₁_half1, hρ₁_le⟩ :=
    min4_radius_spec hr₀ (show r₀ ≤ ρ / 2 by linarith) hr_loj hr_s
  -- Pick `ε ∈ (0, 1]` small enough for the outer zone
  let ε : ℝ := min 1 (1 / (2 * C_out * (20 : ℝ) ^ N * C_L + 1))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_mem : ε ∈ Icc (0 : ℝ) 1 := ⟨hε_pos.le, hε_le1⟩
  have hε_outer : C_out * ε * (20 : ℝ) ^ N * C_L ≤ 1 / 2 := by
    have hε_le : ε ≤ 1 / (2 * C_out * (20 : ℝ) ^ N * C_L + 1) := min_le_right _ _
    have hden : 0 < 2 * C_out * (20 : ℝ) ^ N * C_L + 1 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hε_le (show 0 ≤ C_out * (20 : ℝ) ^ N * C_L by positivity)
    rw [show C_out * ε * (20 : ℝ) ^ N * C_L = (C_out * (20 : ℝ) ^ N * C_L) * ε by ring]
    refine h1.trans ?_
    rw [mul_one_div, div_le_iff₀ hden]; linarith
  let B : ℝ × EuclideanSpace ℂ (Fin 1) → ℝ := bumpFun M (fun q ↦ ∑ i, (H i q) ^ 2) G
  let φ₁ : ℝ × EuclideanSpace ℂ (Fin 1) → ℝ := fun q ↦ φ q - ε * B q
  obtain ⟨hB_eq, hS_nn, hB_nn, hφ₁_an, hφ₁_le, hφ₁_O⟩ :=
    bump_perturbed_graph_props hρ₁_le hε_pos hM_L hφ_half hH_sum hB_an hB_O
  -- Pointwise lower bound on `leviScalar φ₁` in both zones
  have hkey : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) (ρ₁ / 2),
      0 ≤ leviScalar φ₁ q ∧ (leviScalar φ₁ q = 0 → leviScalar φ q = 0 ∧ S q = 0) := by
    intro q hq
    have hq_ρ1 : q ∈ ball 0 ρ₁ := ball_subset_ball (by linarith) hq
    have hq_r0 : q ∈ ball 0 r₀ := ball_subset_ball hρ₁_r0 hq_ρ1
    have hq_half : q ∈ ball 0 (ρ / 2) := ball_subset_ball hρ₁_le hq_ρ1
    have hSnn : 0 ≤ S q := hS_nn q
    have hS1 : S q ≤ 1 := by simpa only [hH_sum q] using hS_le1 q hq_r0
    have hrad1 : radSq q ≤ 1 := by
      have hnorm : ‖q‖ < 1 / 2 := (mem_ball_zero_iff.mp hq_ρ1).trans_le hρ₁_half1
      have := (norm_sq_le_radSq_and_le q).2
      nlinarith [norm_nonneg q]
    have he10_norm : ‖e10‖ = 1 := norm_e10_eq
    by_cases hin : G q ≤ (1 / 20) * S q ^ 4
    · have hstep := hInner ε hε_mem q hq_r0 (by simpa only [hH_sum q] using hin) e10
      simp only [hH_sum q, he10_norm, one_pow, mul_one] at hstep
      have hG_le : G q ≤ (1 / 20) * S q := by
        have h4 : S q ^ 4 ≤ S q := by
          simpa [pow_one] using pow_le_pow_of_le_one hSnn hS1 (show 1 ≤ 4 by omega)
        linarith
      have hQ_ge : (19 / 20) * S q ≤ Q q := by
        have h1 : (19 / 20) * S q ≤ radSq q * Q q := by dsimp only [S] at *; linarith
        have h2 : radSq q * Q q ≤ 1 * Q q :=
          mul_le_mul_of_nonneg_right hrad1 (re_quadFormF_self_nonneg φ F q e10)
        linarith
      have hS_lt : S q < 1 / (10 * C_in) := hr_s_S q (ball_subset_ball hρ₁_rs hq_ρ1)
      have hCin_le : C_in * S q ≤ 1 / 10 := by
        have h1 := mul_le_mul_of_nonneg_left hS_lt.le hCin.le
        refine h1.trans ?_
        rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
      have hgain : (1 / 10) * ε * S q ^ (2 * M + 5) ≤
          (1 / 4) * ε * S q ^ (2 * M + 4) * Q q - C_in * ε * S q ^ (2 * M + 6) := by
        have h1 : (19 / 80) * ε * S q ^ (2 * M + 5) ≤ (1 / 4) * ε * S q ^ (2 * M + 4) * Q q := by
          have hm := mul_le_mul_of_nonneg_left hQ_ge
            (show 0 ≤ (1 / 4) * ε * S q ^ (2 * M + 4) by positivity)
          have hpow : S q ^ (2 * M + 4) * S q = S q ^ (2 * M + 5) := (pow_succ _ _).symm
          have heq : (1 / 4) * ε * S q ^ (2 * M + 4) * ((19 / 20) * S q) =
              (19 / 80) * ε * S q ^ (2 * M + 5) := by rw [← hpow]; ring
          linarith
        have h2 : C_in * ε * S q ^ (2 * M + 6) ≤ (1 / 10) * ε * S q ^ (2 * M + 5) := by
          have hm := mul_le_mul_of_nonneg_left hCin_le
            (show 0 ≤ ε * S q ^ (2 * M + 5) by positivity)
          have hpow : S q ^ (2 * M + 5) * S q = S q ^ (2 * M + 6) := (pow_succ _ _).symm
          have heq1 : ε * S q ^ (2 * M + 5) * (C_in * S q) =
              C_in * ε * S q ^ (2 * M + 6) := by rw [← hpow]; ring
          have heq2 : ε * S q ^ (2 * M + 5) * (1 / 10) =
              (1 / 10) * ε * S q ^ (2 * M + 5) := by ring
          linarith
        have hpos_t : 0 ≤ ε * S q ^ (2 * M + 5) := by positivity
        linarith
      have hlam_lo : leviScalar φ q + (1 / 10) * ε * S q ^ (2 * M + 5) ≤ leviScalar φ₁ q := by
        simp only [leviScalar_eq] at *; linarith
      have hnn_term : 0 ≤ (1 / 10) * ε * S q ^ (2 * M + 5) := by positivity
      refine ⟨by linarith [hφ_levi q hq_half], fun h0 ↦ ?_⟩
      have hlam0 : leviScalar φ q = 0 := by linarith [hφ_levi q hq_half]
      have hpow0 : S q ^ (2 * M + 5) = 0 := by
        have : (1 / 10) * ε * S q ^ (2 * M + 5) ≤ 0 := by linarith
        have : S q ^ (2 * M + 5) ≤ 0 := nonpos_of_mul_nonpos_right this (by positivity)
        exact le_antisymm this (pow_nonneg hSnn _)
      exact ⟨hlam0, eq_zero_of_pow_eq_zero hpow0⟩
    · push Not at hin
      have hstep := hOuter ε hε_mem q hq_r0 e10
      simp only [hH_sum q, he10_norm, one_pow, mul_one] at hstep
      have hS_pow : S q ^ (2 * M) ≤ (20 : ℝ) ^ N * C_L * leviScalar φ q := by
        have h1 : S q ^ (2 * M) ≤ S q ^ (4 * N) := pow_le_pow_of_le_one hSnn hS1 hM_N
        have h2 : S q ^ (4 * N) ≤ (20 : ℝ) ^ N * G q ^ N := by
          have h4 : S q ^ 4 ≤ 20 * G q := by linarith
          calc S q ^ (4 * N) = (S q ^ 4) ^ N := by rw [pow_mul]
            _ ≤ (20 * G q) ^ N := pow_le_pow_left₀ (pow_nonneg hSnn 4) h4 N
            _ = (20 : ℝ) ^ N * G q ^ N := mul_pow _ _ _
        have h3 := hLoj_ball q (ball_subset_ball hρ₁_loj hq_ρ1)
        exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq
          (by ring)))
      have herr : C_out * ε * S q ^ (2 * M) ≤ (1 / 2) * leviScalar φ q := by
        calc C_out * ε * S q ^ (2 * M)
            ≤ C_out * ε * ((20 : ℝ) ^ N * C_L * leviScalar φ q) :=
              mul_le_mul_of_nonneg_left hS_pow (by positivity)
          _ = (C_out * ε * (20 : ℝ) ^ N * C_L) * leviScalar φ q := by ring
          _ ≤ (1 / 2) * leviScalar φ q :=
              mul_le_mul_of_nonneg_right hε_outer (hφ_levi q hq_half)
      have hhalf_le : (1 / 2) * leviScalar φ q ≤ leviScalar φ₁ q := by
        simp only [leviScalar_eq] at *; linarith
      have hlam_pos : 0 < leviScalar φ q := by
        by_contra hle
        have h0 : leviScalar φ q = 0 := le_antisymm (not_lt.mp hle) (hφ_levi q hq_half)
        have hG0 : G q = 0 := Finset.sum_eq_zero fun ℓ _ ↦ by
          rw [hF_van ℓ q hq_half h0, zero_pow two_ne_zero]
        have : 0 ≤ (1 / 20) * S q ^ 4 := by positivity
        linarith
      exact ⟨by linarith, fun h0 ↦ by linarith⟩
  refine ⟨ρ₁, φ₁, hρ₁, hρ₁_le, hφ₁_an, hφ₁_le, hφ₁_O, fun q hq ↦ (hkey q hq).1, ?_, ?_⟩
  · intro q hq h0
    obtain ⟨hlam0, hS0'⟩ := (hkey q hq).2 h0
    have hB0 : B q = 0 := by
      dsimp only [B, M, G]; rw [hB_eq q]; exact bumpFun_eq_zero_of_S_zero (by omega) hS0'
    exact ⟨hlam0, by dsimp only [φ₁]; rw [hB0, mul_zero, sub_zero]⟩
  · exact vanishingIdealOn_strict_mono_of_radSq_mul hρ₁ (hQ_an 0 (mem_ball_self hρ_half))
      (fun q ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (fun q ↦ re_quadFormF_self_nonneg φ F q e10) (fun q hq h0 ↦ (hkey q hq).2 h0) hQ_not_mem

/-! ### Shared `m = 1` Outer-Zone Lemma and Bumping Steps 2 & 3 (`ℂ³`) -/

/-- Shared outer-zone conclusion in `ℂ³`: if `H_φ ≥ 0` with `tr(H_φ) ≤ T_max`, `H_{φ₁} ≥ H_φ -
C_out * ε * S^{2M} I`, `G^N ≤ C_L * leviDet φ`, and `(1/20) * S^4 < G`, then `H_{φ₁} ≥ 0` and
`0 < leviDet φ₁`. -/
private lemma dim1_outer_zone_psd_pos {ρ r₀ : ℝ} {φ φ₁ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ}
    (hφ_an : AnalyticOnNhd ℝ φ (ball 0 ρ)) (hφ₁_an : AnalyticOnNhd ℝ φ₁ (ball 0 r₀))
    {q : ℝ × EuclideanSpace ℂ (Fin 2)} (hq_half : q ∈ ball 0 (ρ / 2))
    (hq_r0 : q ∈ ball 0 (r₀ / 2))
    (hφ_levi : ∀ v' : EuclideanSpace ℂ (Fin 2), 0 ≤ (redLevi φ q v' v').re)
    {T_max C_out C_L ε S_val G_val : ℝ} {M N : ℕ}
    (hT0 : 0 ≤ T_max) (hT_le : leviTrace φ q ≤ T_max) (hCout : 0 < C_out) (hCL : 0 < C_L)
    (hε0 : 0 ≤ ε) (hS0 : 0 ≤ S_val) (hS1 : S_val ≤ 1) (hMN : 4 * N ≤ 2 * M)
    (hLoj : G_val ^ N ≤ C_L * leviDet φ q) (hout : (1 / 20) * S_val ^ 4 < G_val)
    (hε_outer : C_out * ε * (20 : ℝ) ^ N * C_L ≤ 1 / (2 * (T_max + 1)))
    (hlow : ∀ v' : EuclideanSpace ℂ (Fin 2),
      (redLevi φ q v' v').re - C_out * ε * S_val ^ (2 * M) * ‖v'‖ ^ 2 ≤
        (redLevi φ₁ q v' v').re) :
    (∀ v' : EuclideanSpace ℂ (Fin 2), 0 ≤ (redLevi φ₁ q v' v').re) ∧ 0 < leviDet φ₁ q := by
  obtain ⟨hH_tr, hH_det⟩ := redLevi_psd_2x2 hφ_an hq_half hφ_levi
  have hD_pos : 0 < leviDet φ q := by
    have hG_pos : 0 < G_val := lt_of_le_of_lt (by positivity) hout
    have hGN : 0 < G_val ^ N := pow_pos hG_pos N
    exact pos_of_mul_pos_right (hGN.trans_le hLoj) hCL.le
  have hS_pow : S_val ^ (2 * M) ≤ (20 : ℝ) ^ N * C_L * leviDet φ q := by
    have h1 : S_val ^ (2 * M) ≤ S_val ^ (4 * N) := pow_le_pow_of_le_one hS0 hS1 hMN
    have h2 : S_val ^ (4 * N) ≤ (20 : ℝ) ^ N * G_val ^ N := by
      calc S_val ^ (4 * N) = (S_val ^ 4) ^ N := by rw [pow_mul]
        _ ≤ (20 * G_val) ^ N := pow_le_pow_left₀ (pow_nonneg hS0 4) (by linarith) N
        _ = (20 : ℝ) ^ N * G_val ^ N := mul_pow _ _ _
    exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left hLoj (by positivity)).trans_eq (by ring)))
  set μ : ℝ := leviDet φ q / (T_max + 1)
  have hμ_pos : 0 < μ := div_pos hD_pos (by linarith)
  have herr : C_out * ε * S_val ^ (2 * M) ≤ (1 / 2) * μ := by
    calc C_out * ε * S_val ^ (2 * M)
        ≤ C_out * ε * ((20 : ℝ) ^ N * C_L * leviDet φ q) :=
          mul_le_mul_of_nonneg_left hS_pow (by positivity)
      _ = (C_out * ε * (20 : ℝ) ^ N * C_L) * leviDet φ q := by ring
      _ ≤ (1 / (2 * (T_max + 1))) * leviDet φ q := mul_le_mul_of_nonneg_right hε_outer hD_pos.le
      _ = (1 / 2) * μ := by dsimp only [μ]; field_simp
  have hlow_mu : ∀ v' : EuclideanSpace ℂ (Fin 2),
      ((1 / 2) * μ) * ‖v'‖ ^ 2 ≤ (redLevi φ₁ q v' v').re := fun v' ↦ by
    have hnorm_sq : ‖v'‖ ^ 2 = Complex.normSq (v'.ofLp 0) + Complex.normSq (v'.ofLp 1) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq]
    have hmin := herm2x2_min_eig_lower hH_tr hH_det (by simpa [leviTrace_eq] using hT_le) hT0
      (v'.ofLp 0) (v'.ofLp 1)
    rw [← re_redLevi_dim1_eq hφ_an hq_half v', ← hnorm_sq] at hmin
    have hmin' : μ * ‖v'‖ ^ 2 ≤ (redLevi φ q v' v').re := by
      simpa [μ, leviDet_eq] using hmin
    have hsub := hlow v'
    have herr_v : C_out * ε * S_val ^ (2 * M) * ‖v'‖ ^ 2 ≤ ((1 / 2) * μ) * ‖v'‖ ^ 2 :=
      mul_le_mul_of_nonneg_right herr (sq_nonneg _)
    linarith
  refine ⟨fun v' ↦ (mul_nonneg (by positivity) (sq_nonneg _)).trans (hlow_mu v'), ?_⟩
  have hmono := herm2x2_loewner_mono
    (m00 := (1 / 2) * μ) (m11 := (1 / 2) * μ) (m01 := 0)
    (h00 := (redLevi φ₁ q e11 e11).re) (h11 := (redLevi φ₁ q e21 e21).re)
    (h01 := redLevi φ₁ q e11 e21)
    (by linarith) (by rw [map_zero, sub_zero]; positivity) fun v0 v1 ↦ by
      have hv := hlow_mu (v0 • e11 + v1 • e21)
      rw [re_redLevi_dim1_eq hφ₁_an hq_r0, norm_sq_lincomb_e11_e21,
        lincomb_e11_e21_zero, lincomb_e11_e21_one] at hv
      simp only [mul_zero, Complex.zero_re]
      linarith
  have hdet_pos : 0 < ((1 / 2) * μ) * ((1 / 2) * μ) - Complex.normSq (0 : ℂ) := by
    rw [map_zero, sub_zero]; positivity
  rw [leviDet_eq]; linarith [hmono.2]

private lemma dim1_rank1_inner_bounds {M : ℕ} {S_val T_max Q_max C_in ε : ℝ}
    (hT0 : 0 ≤ T_max) (hQ0 : 0 ≤ Q_max) (hCin : 0 < C_in) (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    (hS_nn : 0 ≤ S_val) (hS1 : S_val ≤ 1)
    (hS_tr_le : S_val ≤ 1 / (64 * C_in ^ 2 * (Q_max + 1) + 1))
    (hS_det_le : S_val ≤ 1 / (16 * C_in * (T_max + 1) * (T_max + Q_max + 1) + 1)) :
    let α := (1 / 4) * ε * S_val ^ (2 * M + 4)
    let β := C_in * ε * S_val ^ (2 * M + 6)
    4 * β ^ 2 * (Q_max + 1) ≤ (1 / 4) * ((19 / 20) * S_val) ∧
      β * T_max * (T_max + α * Q_max) ≤ (1 / 2) * α * ((19 / 20) * S_val) := by
  intro α β
  have hβ_nn : 0 ≤ β := by dsimp only [β]; positivity
  refine ⟨?_, ?_⟩
  · have hpow : S_val ^ (4 * M + 12) ≤ S_val ^ 2 :=
      pow_le_pow_of_le_one hS_nn hS1 (by omega)
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    have h1 : 4 * β ^ 2 * (Q_max + 1) ≤ 4 * C_in ^ 2 * (Q_max + 1) * S_val ^ 2 := by
      calc 4 * β ^ 2 * (Q_max + 1)
          = 4 * C_in ^ 2 * (Q_max + 1) * ε ^ 2 * S_val ^ (4 * M + 12) := by
              dsimp only [β]; ring
        _ ≤ 4 * C_in ^ 2 * (Q_max + 1) * 1 * S_val ^ 2 := by gcongr
        _ = 4 * C_in ^ 2 * (Q_max + 1) * S_val ^ 2 := by ring
    have h2 : 4 * C_in ^ 2 * (Q_max + 1) * S_val ≤ 1 / 16 := by
      have hden : 0 < 64 * C_in ^ 2 * (Q_max + 1) + 1 := by positivity
      have := mul_le_mul_of_nonneg_left hS_tr_le
        (show 0 ≤ 4 * C_in ^ 2 * (Q_max + 1) by positivity)
      refine this.trans ?_
      rw [mul_one_div, div_le_iff₀ hden]; linarith
    calc 4 * β ^ 2 * (Q_max + 1) ≤ (4 * C_in ^ 2 * (Q_max + 1) * S_val) * S_val := by
          linarith [show 4 * C_in ^ 2 * (Q_max + 1) * S_val ^ 2 =
            (4 * C_in ^ 2 * (Q_max + 1) * S_val) * S_val by ring]
      _ ≤ (1 / 16) * S_val := mul_le_mul_of_nonneg_right h2 hS_nn
      _ ≤ (1 / 4) * ((19 / 20) * S_val) := by linarith
  · have hα_le1 : α ≤ 1 := by
      have hS_p : S_val ^ (2 * M + 4) ≤ 1 := pow_le_one₀ hS_nn hS1
      dsimp only [α]; nlinarith
    have hT_bnd : T_max * (T_max + α * Q_max) ≤ (T_max + 1) * (T_max + Q_max + 1) := by
      have h1 : T_max + α * Q_max ≤ T_max + Q_max + 1 := by nlinarith
      exact mul_le_mul (by linarith) h1 (by dsimp only [α]; positivity) (by positivity)
    have hC_le : C_in * (T_max + 1) * (T_max + Q_max + 1) * S_val ≤ 1 / 16 := by
      have hden : 0 < 16 * C_in * (T_max + 1) * (T_max + Q_max + 1) + 1 := by positivity
      have := mul_le_mul_of_nonneg_left hS_det_le
        (show 0 ≤ C_in * (T_max + 1) * (T_max + Q_max + 1) by positivity)
      refine this.trans ?_
      rw [mul_one_div, div_le_iff₀ hden]; linarith
    have hS_pow : S_val ^ (2 * M + 6) = S_val ^ (2 * M + 4) * S_val * S_val := by ring
    calc β * T_max * (T_max + α * Q_max)
        = β * (T_max * (T_max + α * Q_max)) := by ring
      _ ≤ β * ((T_max + 1) * (T_max + Q_max + 1)) := mul_le_mul_of_nonneg_left hT_bnd hβ_nn
      _ = (C_in * (T_max + 1) * (T_max + Q_max + 1) * S_val) *
            (ε * S_val ^ (2 * M + 4) * S_val) := by dsimp only [β]; rw [hS_pow]; ring
      _ ≤ (1 / 16) * (ε * S_val ^ (2 * M + 4) * S_val) :=
          mul_le_mul_of_nonneg_right hC_le (by positivity)
      _ ≤ (1 / 2) * α * ((19 / 20) * S_val) := by
          have : 0 ≤ ε * S_val ^ (2 * M + 4) * S_val := by positivity
          dsimp only [α]; linarith

/-- **Outward bumping step in `ℂ³` (`m = 1`), Rank-1 case**: given finitely many real-analytic
`F_ℓ` vanishing on `{leviDet φ = 0}` near `0` whose Rank-1 invariant `psiRank1 φ F` does not vanish
identically on `{leviDet φ = 0} \ {0}` near `0`, produces an outward bumped pseudoconvex graph
`φ₁ ≤ φ` agreeing with `φ` on `{leviDet φ₁ = 0}` to order `2L + 1` with strictly larger vanishing
ideal `vanishingIdealOn (leviDet φ) univ < vanishingIdealOn (leviDet φ₁) univ`. -/
theorem bumping_step_dim1_rank1 {s L : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ))
    (hφ_levi : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2),
      ∀ v' : EuclideanSpace ℂ (Fin 2), 0 ≤ (redLevi φ q v' v').re)
    {F : Fin s → (ℝ × EuclideanSpace ℂ (Fin 2)) → ℝ}
    (hF : ∀ ℓ, AnalyticOnNhd ℝ (F ℓ) (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ))
    (hF_van : ∀ ℓ, ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2),
      leviDet φ q = 0 → F ℓ q = 0)
    (hZ0 : leviDet φ 0 = 0)
    (hPsi_not_mem : ∀ r > 0, ∃ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) r,
      leviDet φ q = 0 ∧ q ≠ 0 ∧ 0 < psiRank1 φ F q) :
    ∃ (ρ₁ : ℝ) (φ₁ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ),
      0 < ρ₁ ∧ ρ₁ ≤ ρ / 2 ∧
      AnalyticOnNhd ℝ φ₁ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ₁) ∧
      (∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ₁, φ₁ q ≤ φ q) ∧
      Asymptotics.IsBigO (𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 2)))
        (fun q ↦ φ q - φ₁ q) (fun q ↦ ‖q‖ ^ (2 * L + 1)) ∧
      (∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ₁ / 2),
        ∀ v' : EuclideanSpace ℂ (Fin 2), 0 ≤ (redLevi φ₁ q v' v').re) ∧
      (∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ₁ / 2),
        leviDet φ₁ q = 0 → leviDet φ q = 0 ∧ φ₁ q = φ q) ∧
      vanishingIdealOn (leviDet φ) univ < vanishingIdealOn (leviDet φ₁) univ := by
  let G : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ := fun q ↦ ∑ ℓ : Fin s, (F ℓ q) ^ 2
  let Ψ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ := psiRank1 φ F
  let S : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ := fun q ↦ G q + radSq q * Ψ q
  obtain ⟨hρ_half, hφ_half, hF_half, hG_an⟩ := analyticOnNhd_sum_sq_half hρ hφ hF
  have hΨ_an : AnalyticOnNhd ℝ Ψ (ball 0 (ρ / 2)) := analyticOnNhd_psiRank1 hφ hF
  have hS_an : AnalyticOnNhd ℝ S (ball 0 (ρ / 2)) := fun q hq ↦
    (hG_an q hq).add ((analyticOnNhd_radSq 1 q (mem_univ _)).mul (hΨ_an q hq))
  -- Represent `S` as a finite sum of squares
  let ι := Fin s ⊕ ((Unit ⊕ (Fin 2 ⊕ Fin 2)) × Fin s × Bool × Bool)
  let H_raw : ι → (ℝ × EuclideanSpace ℂ (Fin 2)) → ℝ := fun idx q ↦
    match idx with
    | Sum.inl ℓ => F ℓ q
    | Sum.inr (c, ℓ, false, false) =>
        coordFnAux 1 c q * (cdiff (fun z ↦ F ℓ (imTailCLM 1 z))
          (liftZeroCLM 1 q) (tangLift φ q (leviNull₁ φ q))).re
    | Sum.inr (c, ℓ, false, true) =>
        coordFnAux 1 c q * (cdiff (fun z ↦ F ℓ (imTailCLM 1 z))
          (liftZeroCLM 1 q) (tangLift φ q (leviNull₁ φ q))).im
    | Sum.inr (c, ℓ, true, false) =>
        coordFnAux 1 c q * (cdiff (fun z ↦ F ℓ (imTailCLM 1 z))
          (liftZeroCLM 1 q) (tangLift φ q (leviNull₂ φ q))).re
    | Sum.inr (c, ℓ, true, true) =>
        coordFnAux 1 c q * (cdiff (fun z ↦ F ℓ (imTailCLM 1 z))
          (liftZeroCLM 1 q) (tangLift φ q (leviNull₂ φ q))).im
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let H : Fin (Fintype.card ι) → (ℝ × EuclideanSpace ℂ (Fin 2)) → ℝ := fun i ↦ H_raw (eι i)
  have hH_sum : ∀ q, (∑ i : Fin (Fintype.card ι), (H i q) ^ 2) = S q := fun q ↦ by
    change (∑ i, (H_raw (eι i) q) ^ 2) = G q + radSq q * Ψ q
    rw [Equiv.sum_comp eι (fun x ↦ (H_raw x q) ^ 2), Fintype.sum_sum_type]
    congr 1
    rw [Fintype.sum_prod_type]
    have hinner_sum : ∀ c : Unit ⊕ (Fin 2 ⊕ Fin 2),
        (∑ p : Fin s × Bool × Bool, (H_raw (Sum.inr (c, p)) q) ^ 2) =
          (coordFnAux 1 c q) ^ 2 * Ψ q := fun c ↦ by
      rw [Fintype.sum_prod_type]
      have hpair : ∀ ℓ : Fin s,
          (∑ b : Bool × Bool, (H_raw (Sum.inr (c, ℓ, b)) q) ^ 2) =
            (coordFnAux 1 c q) ^ 2 *
              (‖cdiff (fun z ↦ F ℓ (imTailCLM 1 z)) (liftZeroCLM 1 q)
                  (tangLift φ q (leviNull₁ φ q))‖ ^ 2 +
               ‖cdiff (fun z ↦ F ℓ (imTailCLM 1 z)) (liftZeroCLM 1 q)
                  (tangLift φ q (leviNull₂ φ q))‖ ^ 2) := fun ℓ ↦ by
        rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
          ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]
        dsimp only [H_raw]; ring
      simp_rw [hpair, ← Finset.mul_sum, Finset.sum_add_distrib]
      congr 1
      dsimp only [Ψ]; rw [psiRank1_eq, re_quadFormF_self, re_quadFormF_self]
    simp_rw [hinner_sum, ← Finset.sum_mul, sum_sq_coordFnAux]
  have hH_an : ∀ i, AnalyticOnNhd ℝ (H i) (ball 0 (ρ / 2)) := fun i q hq ↦ by
    dsimp only [H]
    rcases eι i with ℓ | ⟨c, ℓ, b1, b2⟩
    · exact hF_half ℓ q hq
    · cases b1 <;> cases b2
      · exact (analyticOnNhd_coordFnAux 1 c q (mem_univ _)).mul
          ((Complex.reCLM.analyticAt _).comp (analyticOnNhd_cdiff_leviNull₁ hφ (hF ℓ) q hq))
      · exact (analyticOnNhd_coordFnAux 1 c q (mem_univ _)).mul
          ((Complex.imCLM.analyticAt _).comp (analyticOnNhd_cdiff_leviNull₁ hφ (hF ℓ) q hq))
      · exact (analyticOnNhd_coordFnAux 1 c q (mem_univ _)).mul
          ((Complex.reCLM.analyticAt _).comp (analyticOnNhd_cdiff_leviNull₂ hφ (hF ℓ) q hq))
      · exact (analyticOnNhd_coordFnAux 1 c q (mem_univ _)).mul
          ((Complex.imCLM.analyticAt _).comp (analyticOnNhd_cdiff_leviNull₂ hφ (hF ℓ) q hq))
  have hΨ_nn : ∀ q, 0 ≤ Ψ q := fun q ↦
    add_nonneg (re_quadFormF_self_nonneg φ F q _) (re_quadFormF_self_nonneg φ F q _)
  have hG_le_S : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2),
      (∑ ℓ : Fin s, (F ℓ q) ^ 2) ≤ ∑ i : Fin (Fintype.card ι), (H i q) ^ 2 := fun q _ ↦ by
    rw [hH_sum q]
    have hrad : 0 ≤ radSq q := by rw [radSq_eq]; positivity
    dsimp only [S, G]; linarith [mul_nonneg hrad (hΨ_nn q)]
  have hS0 : (∑ i : Fin (Fintype.card ι), (H i 0) ^ 2) = 0 :=
    sum_sq_at_zero_of_radSq_mul hρ_half hF_van hZ0 hH_sum
  -- Nonnegativity of `leviDet φ` and Łojasiewicz comparison `G^N ≤ C_L * leviDet φ`
  have hdet_nn : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2), 0 ≤ leviDet φ q :=
    fun q hq ↦ (redLevi_psd_2x2 hφ hq (hφ_levi q hq)).2
  obtain ⟨C_L, N, r_loj, r₀, C_out, C_in, hCL, hN, hr_loj, hLoj_ball,
    hM3, hM_L, hM_N, hr₀, hr₀_q, hCout, hCin, hS_le1, hB_an, hB_O, hOuter, hInner⟩ :=
    lojasiewicz_core_bump hρ_half hφ_half hF_half hH_an (analyticOnNhd_leviDet hφ)
      hdet_nn hF_van hG_an hG_le_S hS0 L
  let M : ℕ := max 3 (max (L + 1) (2 * N))
  -- Upper bounds `T_max` for `leviTrace φ` and `Q_max` for `tr(Q_F)` on `ball 0 r₀`
  obtain ⟨T_max, hT0, hT_le⟩ := exists_nonneg_bound_on_ball hr₀ (by linarith)
    (analyticOnNhd_leviTrace hφ)
  have htrQ_an : AnalyticOnNhd ℝ
      (fun q ↦ (quadFormF φ F q e11 e11).re + (quadFormF φ F q e21 e21).re) (ball 0 (ρ / 2)) :=
    fun q hq ↦ ((Complex.reCLM.analyticAt _).comp (analyticOnNhd_quadFormF hφ hF e11 e11 q hq)).add
      ((Complex.reCLM.analyticAt _).comp (analyticOnNhd_quadFormF hφ hF e21 e21 q hq))
  obtain ⟨Q_max, hQ0, hQ_le⟩ := exists_nonneg_bound_on_ball hr₀ (by linarith) htrQ_an
  -- Choose small `S`-threshold for the Rank-1 inner zone
  set c_in_thr : ℝ := min (1 / (64 * C_in ^ 2 * (Q_max + 1) + 1))
    (1 / (16 * C_in * (T_max + 1) * (T_max + Q_max + 1) + 1))
  have hcthr_pos : 0 < c_in_thr := lt_min (by positivity) (by positivity)
  obtain ⟨r_s, hr_s, hr_s_S⟩ := exists_ball_small_of_zero hρ_half hcthr_pos hS_an
    (by rw [← hH_sum 0, hS0])
  let ρ₁ : ℝ := min (min r₀ r_loj) (min r_s (1 / 2))
  obtain ⟨hρ₁, hρ₁_r0, hρ₁_loj, hρ₁_rs, hρ₁_half1, hρ₁_le⟩ :=
    min4_radius_spec hr₀ (show r₀ ≤ ρ / 2 by linarith) hr_loj hr_s
  let ε : ℝ := min 1 (1 / (2 * (T_max + 1) * C_out * (20 : ℝ) ^ N * C_L + 1))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_mem : ε ∈ Icc (0 : ℝ) 1 := ⟨hε_pos.le, hε_le1⟩
  have hε_outer : C_out * ε * (20 : ℝ) ^ N * C_L ≤ 1 / (2 * (T_max + 1)) := by
    have hε_le : ε ≤ 1 / (2 * (T_max + 1) * C_out * (20 : ℝ) ^ N * C_L + 1) := min_le_right _ _
    have hden : 0 < 2 * (T_max + 1) * C_out * (20 : ℝ) ^ N * C_L + 1 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hε_le (show 0 ≤ C_out * (20 : ℝ) ^ N * C_L by positivity)
    rw [show C_out * ε * (20 : ℝ) ^ N * C_L = (C_out * (20 : ℝ) ^ N * C_L) * ε by ring]
    refine h1.trans ?_
    rw [mul_one_div, div_le_div_iff₀ hden (by positivity)]; nlinarith
  let B : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ := bumpFun M (fun q ↦ ∑ i, (H i q) ^ 2) G
  let φ₁ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ := fun q ↦ φ q - ε * B q
  obtain ⟨hB_eq, hS_nn, hB_nn, hφ₁_an, hφ₁_le, hφ₁_O⟩ :=
    bump_perturbed_graph_props hρ₁_le hε_pos hM_L hφ_half hH_sum hB_an hB_O
  -- Pointwise analysis in outer and inner zones
  have hkey : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ₁ / 2),
      (∀ v' : EuclideanSpace ℂ (Fin 2), 0 ≤ (redLevi φ₁ q v' v').re) ∧
        (leviDet φ₁ q = 0 → leviDet φ q = 0 ∧ S q = 0) := by
    intro q hq
    have hq_ρ1 : q ∈ ball 0 ρ₁ := ball_subset_ball (by linarith) hq
    have hq_r0 : q ∈ ball 0 r₀ := ball_subset_ball hρ₁_r0 hq_ρ1
    have hq_half : q ∈ ball 0 (ρ / 2) := ball_subset_ball hρ₁_le hq_ρ1
    have hS1 : S q ≤ 1 := by simpa only [hH_sum q] using hS_le1 q hq_r0
    by_cases hin : G q ≤ (1 / 20) * S q ^ 4
    · have hstep : ∀ v' : EuclideanSpace ℂ (Fin 2),
          (redLevi φ q v' v').re + (1 / 4) * ε * S q ^ (2 * M + 4) * (quadFormF φ F q v' v').re -
            C_in * ε * S q ^ (2 * M + 6) * ‖v'‖ ^ 2 ≤ (redLevi φ₁ q v' v').re := fun v' ↦ by
        have h := hInner ε hε_mem q hq_r0 (by simpa only [hH_sum q] using hin) v'
        simpa only [hH_sum q] using h
      by_cases hSq0 : S q = 0
      · have hge : ∀ v' : EuclideanSpace ℂ (Fin 2),
            (redLevi φ q v' v').re ≤ (redLevi φ₁ q v' v').re := fun v' ↦ by
          have h := hstep v'
          rw [hSq0, zero_pow (by omega : 2 * M + 4 ≠ 0), zero_pow (by omega : 2 * M + 6 ≠ 0)] at h
          linarith
        refine ⟨fun v' ↦ (hφ_levi q hq_half v').trans (hge v'), fun h0 ↦ ?_⟩
        obtain ⟨hH_tr, hH_det⟩ := redLevi_psd_2x2 hφ hq_half (hφ_levi q hq_half)
        have hmono := herm2x2_loewner_mono hH_tr hH_det (h00 := (redLevi φ₁ q e11 e11).re)
          (h11 := (redLevi φ₁ q e21 e21).re) (h01 := redLevi φ₁ q e11 e21) fun v0 v1 ↦ by
            have hv := hge (v0 • e11 + v1 • e21)
            rw [re_redLevi_dim1_eq hφ hq_half, re_redLevi_dim1_eq hφ₁_an hq,
              lincomb_e11_e21_zero, lincomb_e11_e21_one] at hv
            exact hv
        rw [leviDet_eq] at h0 ⊢
        exact ⟨le_antisymm (hmono.2.trans_eq h0) hH_det, hSq0⟩
      · have hSq_pos : 0 < S q := lt_of_le_of_ne (hS_nn q) (Ne.symm hSq0)
        set α : ℝ := (1 / 4) * ε * S q ^ (2 * M + 4)
        set β : ℝ := C_in * ε * S q ^ (2 * M + 6)
        have hα_pos : 0 < α := by dsimp only [α]; positivity
        have hβ_nn : 0 ≤ β := by dsimp only [β]; positivity
        have hrad1 : radSq q ≤ 1 := by
          have hnorm : ‖q‖ < 1 / 2 := (mem_ball_zero_iff.mp hq_ρ1).trans_le hρ₁_half1
          have := (norm_sq_le_radSq_and_le q).2
          nlinarith [norm_nonneg q]
        have hΨ_lo : (19 / 20) * S q ≤ Ψ q := by
          have h4 : S q ^ 4 ≤ S q := by
            simpa [pow_one] using pow_le_pow_of_le_one (hS_nn q) hS1 (show 1 ≤ 4 by omega)
          have h1 : (19 / 20) * S q ≤ radSq q * Ψ q := by dsimp only [S] at *; linarith
          have h2 : radSq q * Ψ q ≤ 1 * Ψ q := mul_le_mul_of_nonneg_right hrad1 (hΨ_nn q)
          linarith
        obtain ⟨hH_tr, hH_det⟩ := redLevi_psd_2x2 hφ hq_half (hφ_levi q hq_half)
        obtain ⟨hQ_tr, hQ_det⟩ := quadFormF_psd_2x2 φ F q
        have hΨ_expand : Ψ q =
            ((quadFormF φ F q e11 e11).re * Complex.normSq (-redLevi φ q e11 e21) +
              2 * (conj (-redLevi φ q e11 e21) * ((redLevi φ q e11 e11).re : ℂ) *
                quadFormF φ F q e11 e21).re +
              (quadFormF φ F q e21 e21).re * Complex.normSq ((redLevi φ q e11 e11).re : ℂ)) +
            ((quadFormF φ F q e11 e11).re * Complex.normSq ((redLevi φ q e21 e21).re : ℂ) +
              2 * (conj ((redLevi φ q e21 e21).re : ℂ) * (-conj (redLevi φ q e11 e21)) *
                quadFormF φ F q e11 e21).re +
              (quadFormF φ F q e21 e21).re *
                Complex.normSq (-conj (redLevi φ q e11 e21))) := by
          dsimp only [Ψ]
          rw [psiRank1_eq, re_quadFormF_dim1_eq φ F q (leviNull₁ φ q),
            re_quadFormF_dim1_eq φ F q (leviNull₂ φ q), leviNull₁_eq, leviNull₂_eq,
            lincomb_e11_e21_zero, lincomb_e11_e21_one, lincomb_e11_e21_zero, lincomb_e11_e21_one]
        have hS_lt : S q < c_in_thr := hr_s_S q (ball_subset_ball hρ₁_rs hq_ρ1)
        obtain ⟨hβ_tr, hβ_det⟩ := dim1_rank1_inner_bounds (M := M) hT0 hQ0 hCin hε_pos hε_le1
          (hS_nn q) hS1 (hS_lt.le.trans (min_le_left _ _)) (hS_lt.le.trans (min_le_right _ _))
        obtain ⟨hM_tr, hM_det⟩ := herm2x2_rank1_inner_psd hH_tr hH_det
          (by simpa [leviTrace_eq] using hT_le q hq_r0) hT0 hQ_tr hQ_det (hQ_le q hq_r0) hQ0
          hSq_pos hα_pos hβ_nn (hΨ_expand ▸ hΨ_lo) hβ_tr hβ_det
        have hM_le_H1 : ∀ v0 v1 : ℂ,
            ((redLevi φ q e11 e11).re + α * (quadFormF φ F q e11 e11).re - β) *
                Complex.normSq v0 +
              2 * (conj v0 * v1 * (redLevi φ q e11 e21 + (α : ℂ) *
                quadFormF φ F q e11 e21)).re +
              ((redLevi φ q e21 e21).re + α * (quadFormF φ F q e21 e21).re - β) *
                Complex.normSq v1 ≤
            (redLevi φ₁ q e11 e11).re * Complex.normSq v0 +
              2 * (conj v0 * v1 * redLevi φ₁ q e11 e21).re +
              (redLevi φ₁ q e21 e21).re * Complex.normSq v1 := fun v0 v1 ↦ by
          have hv := hstep (v0 • e11 + v1 • e21)
          rw [re_redLevi_dim1_eq hφ hq_half, re_quadFormF_dim1_eq, re_redLevi_dim1_eq hφ₁_an hq,
            norm_sq_lincomb_e11_e21, lincomb_e11_e21_zero, lincomb_e11_e21_one] at hv
          have hre_split : (conj v0 * v1 * (redLevi φ q e11 e21 +
              (α : ℂ) * quadFormF φ F q e11 e21)).re =
              (conj v0 * v1 * redLevi φ q e11 e21).re +
                α * (conj v0 * v1 * quadFormF φ F q e11 e21).re := by
            simp only [mul_add, Complex.add_re, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im]; ring
          rw [hre_split]; linarith
        have hmono := herm2x2_loewner_mono hM_tr.le hM_det.le hM_le_H1
        have hH1_psd := (herm2x2_psd_iff _ _ _).mpr
          ⟨hM_tr.le.trans hmono.1, hM_det.le.trans hmono.2⟩
        refine ⟨fun v' ↦ ?_, fun h0 ↦ ?_⟩
        · rw [re_redLevi_dim1_eq hφ₁_an hq]; exact hH1_psd (v'.ofLp 0) (v'.ofLp 1)
        · rw [leviDet_eq] at h0; linarith [hmono.2]
    · push Not at hin
      obtain ⟨hpsd, hpos⟩ := dim1_outer_zone_psd_pos hφ hφ₁_an hq_half hq (hφ_levi q hq_half)
        hT0 (hT_le q hq_r0) hCout hCL hε_pos.le (hS_nn q) hS1 hM_N
        (hLoj_ball q (ball_subset_ball hρ₁_loj hq_ρ1)) hin hε_outer fun v' ↦ by
          simpa only [hH_sum q] using hOuter ε hε_mem q hq_r0 v'
      exact ⟨hpsd, fun h0 ↦ absurd h0 (ne_of_gt hpos)⟩
  refine ⟨ρ₁, φ₁, hρ₁, hρ₁_le, hφ₁_an, hφ₁_le, hφ₁_O, fun q hq ↦ (hkey q hq).1, ?_, ?_⟩
  · intro q hq h0
    obtain ⟨hdet0, hS0'⟩ := (hkey q hq).2 h0
    have hB0 : B q = 0 := by
      dsimp only [B, M, G]; rw [hB_eq q]; exact bumpFun_eq_zero_of_S_zero (by omega) hS0'
    exact ⟨hdet0, by dsimp only [φ₁]; rw [hB0, mul_zero, sub_zero]⟩
  · exact vanishingIdealOn_strict_mono_of_radSq_mul hρ₁ (hΨ_an 0 (mem_ball_self hρ_half))
      (fun q ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hΨ_nn
      (fun q hq h0 ↦ (hkey q hq).2 h0) hPsi_not_mem

/-- **Outward bumping step in `ℂ³` (`m = 1`), Rank-0 case**: given finitely many real-analytic
`F_ℓ` vanishing on `{leviDet φ = 0}` near `0` whose determinant invariant `detQuadFormF φ F`
does not vanish identically on `{leviDet φ = 0} \ {0}` near `0`, produces an outward bumped
pseudoconvex graph `φ₁ ≤ φ` agreeing with `φ` on `{leviDet φ₁ = 0}` to order `2L + 1` with
strictly larger vanishing ideal `vanishingIdealOn (leviDet φ) univ < vanishingIdealOn
(leviDet φ₁) univ`. -/
theorem bumping_step_dim1_rank0 {s L : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ))
    (hφ_levi : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2),
      ∀ v' : EuclideanSpace ℂ (Fin 2), 0 ≤ (redLevi φ q v' v').re)
    {F : Fin s → (ℝ × EuclideanSpace ℂ (Fin 2)) → ℝ}
    (hF : ∀ ℓ, AnalyticOnNhd ℝ (F ℓ) (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ))
    (hF_van : ∀ ℓ, ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2),
      leviDet φ q = 0 → F ℓ q = 0)
    (hZ0 : leviDet φ 0 = 0)
    (hDet_not_mem : ∀ r > 0, ∃ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) r,
      leviDet φ q = 0 ∧ q ≠ 0 ∧ 0 < detQuadFormF φ F q) :
    ∃ (ρ₁ : ℝ) (φ₁ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ),
      0 < ρ₁ ∧ ρ₁ ≤ ρ / 2 ∧
      AnalyticOnNhd ℝ φ₁ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ₁) ∧
      (∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ₁, φ₁ q ≤ φ q) ∧
      Asymptotics.IsBigO (𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 2)))
        (fun q ↦ φ q - φ₁ q) (fun q ↦ ‖q‖ ^ (2 * L + 1)) ∧
      (∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ₁ / 2),
        ∀ v' : EuclideanSpace ℂ (Fin 2), 0 ≤ (redLevi φ₁ q v' v').re) ∧
      (∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ₁ / 2),
        leviDet φ₁ q = 0 → leviDet φ q = 0 ∧ φ₁ q = φ q) ∧
      vanishingIdealOn (leviDet φ) univ < vanishingIdealOn (leviDet φ₁) univ := by
  let G : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ := fun q ↦ ∑ ℓ : Fin s, (F ℓ q) ^ 2
  let D : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ := fun q ↦ 2 * detQuadFormF φ F q
  let S : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ := fun q ↦ G q + radSq q * D q
  obtain ⟨hρ_half, hφ_half, hF_half, hG_an⟩ := analyticOnNhd_sum_sq_half hρ hφ hF
  have hD_an : AnalyticOnNhd ℝ D (ball 0 (ρ / 2)) := fun q hq ↦
    analyticAt_const.mul (analyticOnNhd_detQuadFormF hφ hF q hq)
  have hS_an : AnalyticOnNhd ℝ S (ball 0 (ρ / 2)) := fun q hq ↦
    (hG_an q hq).add ((analyticOnNhd_radSq 1 q (mem_univ _)).mul (hD_an q hq))
  -- Represent `S` as a finite sum of squares using `detQuadFormF_eq_sum_sq`
  let minor : Fin s × Fin s → (ℝ × EuclideanSpace ℂ (Fin 2)) → ℂ := fun p q ↦
    cdiff (fun z ↦ F p.1 (imTailCLM 1 z)) (liftZeroCLM 1 q) (tangLift φ q e11) *
      cdiff (fun z ↦ F p.2 (imTailCLM 1 z)) (liftZeroCLM 1 q) (tangLift φ q e21) -
    cdiff (fun z ↦ F p.2 (imTailCLM 1 z)) (liftZeroCLM 1 q) (tangLift φ q e11) *
      cdiff (fun z ↦ F p.1 (imTailCLM 1 z)) (liftZeroCLM 1 q) (tangLift φ q e21)
  have hminor_an : ∀ p : Fin s × Fin s, AnalyticOnNhd ℝ (minor p) (ball 0 (ρ / 2)) := fun p q hq ↦
    ((analyticOnNhd_cdiff_tangLift hφ (hF p.1) e11 q hq).mul
      (analyticOnNhd_cdiff_tangLift hφ (hF p.2) e21 q hq)).sub
    ((analyticOnNhd_cdiff_tangLift hφ (hF p.2) e11 q hq).mul
      (analyticOnNhd_cdiff_tangLift hφ (hF p.1) e21 q hq))
  let ι := Fin s ⊕ ((Unit ⊕ (Fin 2 ⊕ Fin 2)) × (Fin s × Fin s) × Bool)
  let H_raw : ι → (ℝ × EuclideanSpace ℂ (Fin 2)) → ℝ := fun idx q ↦
    match idx with
    | Sum.inl ℓ => F ℓ q
    | Sum.inr (c, p, false) => coordFnAux 1 c q * (minor p q).re
    | Sum.inr (c, p, true) => coordFnAux 1 c q * (minor p q).im
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let H : Fin (Fintype.card ι) → (ℝ × EuclideanSpace ℂ (Fin 2)) → ℝ := fun i ↦ H_raw (eι i)
  have hH_sum : ∀ q, (∑ i : Fin (Fintype.card ι), (H i q) ^ 2) = S q := fun q ↦ by
    change (∑ i, (H_raw (eι i) q) ^ 2) = G q + radSq q * D q
    rw [Equiv.sum_comp eι (fun x ↦ (H_raw x q) ^ 2), Fintype.sum_sum_type]
    congr 1
    rw [Fintype.sum_prod_type]
    have hinner_sum : ∀ c : Unit ⊕ (Fin 2 ⊕ Fin 2),
        (∑ p : (Fin s × Fin s) × Bool, (H_raw (Sum.inr (c, p)) q) ^ 2) =
          (coordFnAux 1 c q) ^ 2 * D q := fun c ↦ by
      rw [Fintype.sum_prod_type]
      have hpair : ∀ p : Fin s × Fin s,
          (∑ b : Bool, (H_raw (Sum.inr (c, p, b)) q) ^ 2) =
            (coordFnAux 1 c q) ^ 2 * Complex.normSq (minor p q) := fun p ↦ by
        rw [Fintype.sum_bool, Complex.normSq_apply]
        dsimp only [H_raw]; ring
      simp_rw [hpair, ← Finset.mul_sum]
      congr 1
      dsimp only [D]; rw [detQuadFormF_eq_sum_sq]; ring
    simp_rw [hinner_sum, ← Finset.sum_mul, sum_sq_coordFnAux]
  have hH_an : ∀ i, AnalyticOnNhd ℝ (H i) (ball 0 (ρ / 2)) := fun i q hq ↦ by
    dsimp only [H]
    rcases eι i with ℓ | ⟨c, p, b⟩
    · exact hF_half ℓ q hq
    · cases b
      · exact (analyticOnNhd_coordFnAux 1 c q (mem_univ _)).mul
          ((Complex.reCLM.analyticAt _).comp (hminor_an p q hq))
      · exact (analyticOnNhd_coordFnAux 1 c q (mem_univ _)).mul
          ((Complex.imCLM.analyticAt _).comp (hminor_an p q hq))
  have hD_nn : ∀ q, 0 ≤ D q := fun q ↦ by
    dsimp only [D]; rw [detQuadFormF_eq_sum_sq]
    have : 0 ≤ ∑ p : Fin s × Fin s, Complex.normSq (minor p q) :=
      Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
    dsimp only [minor] at this; linarith
  have hG_le_S : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2),
      (∑ ℓ : Fin s, (F ℓ q) ^ 2) ≤ ∑ i : Fin (Fintype.card ι), (H i q) ^ 2 := fun q _ ↦ by
    rw [hH_sum q]
    have hrad : 0 ≤ radSq q := by rw [radSq_eq]; positivity
    dsimp only [S, G]; linarith [mul_nonneg hrad (hD_nn q)]
  have hS0 : (∑ i : Fin (Fintype.card ι), (H i 0) ^ 2) = 0 :=
    sum_sq_at_zero_of_radSq_mul hρ_half hF_van hZ0 hH_sum
  have hdet_nn : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2), 0 ≤ leviDet φ q :=
    fun q hq ↦ (redLevi_psd_2x2 hφ hq (hφ_levi q hq)).2
  obtain ⟨C_L, N, r_loj, r₀, C_out, C_in, hCL, hN, hr_loj, hLoj_ball,
    hM3, hM_L, hM_N, hr₀, hr₀_q, hCout, hCin, hS_le1, hB_an, hB_O, hOuter, hInner⟩ :=
    lojasiewicz_core_bump hρ_half hφ_half hF_half hH_an (analyticOnNhd_leviDet hφ)
      hdet_nn hF_van hG_an hG_le_S hS0 L
  let M : ℕ := max 3 (max (L + 1) (2 * N))
  obtain ⟨T_max, hT0, hT_le⟩ := exists_nonneg_bound_on_ball hr₀ (by linarith)
    (analyticOnNhd_leviTrace hφ)
  have htrQ_an : AnalyticOnNhd ℝ
      (fun q ↦ (quadFormF φ F q e11 e11).re + (quadFormF φ F q e21 e21).re) (ball 0 (ρ / 2)) :=
    fun q hq ↦ ((Complex.reCLM.analyticAt _).comp (analyticOnNhd_quadFormF hφ hF e11 e11 q hq)).add
      ((Complex.reCLM.analyticAt _).comp (analyticOnNhd_quadFormF hφ hF e21 e21 q hq))
  obtain ⟨Q_max, hQ0, hQ_le⟩ := exists_nonneg_bound_on_ball hr₀ (by linarith) htrQ_an
  set c_thr : ℝ := 19 / (320 * (Q_max + 1) * C_in + 1)
  have hcthr_pos : 0 < c_thr := by dsimp only [c_thr]; positivity
  obtain ⟨r_s, hr_s, hr_s_S⟩ := exists_ball_small_of_zero hρ_half hcthr_pos hS_an
    (by rw [← hH_sum 0, hS0])
  let ρ₁ : ℝ := min (min r₀ r_loj) (min r_s (1 / 2))
  obtain ⟨hρ₁, hρ₁_r0, hρ₁_loj, hρ₁_rs, hρ₁_half1, hρ₁_le⟩ :=
    min4_radius_spec hr₀ (show r₀ ≤ ρ / 2 by linarith) hr_loj hr_s
  let ε : ℝ := min 1 (1 / (2 * (T_max + 1) * C_out * (20 : ℝ) ^ N * C_L + 1))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_mem : ε ∈ Icc (0 : ℝ) 1 := ⟨hε_pos.le, hε_le1⟩
  have hε_outer : C_out * ε * (20 : ℝ) ^ N * C_L ≤ 1 / (2 * (T_max + 1)) := by
    have hε_le : ε ≤ 1 / (2 * (T_max + 1) * C_out * (20 : ℝ) ^ N * C_L + 1) := min_le_right _ _
    have hden : 0 < 2 * (T_max + 1) * C_out * (20 : ℝ) ^ N * C_L + 1 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hε_le (show 0 ≤ C_out * (20 : ℝ) ^ N * C_L by positivity)
    rw [show C_out * ε * (20 : ℝ) ^ N * C_L = (C_out * (20 : ℝ) ^ N * C_L) * ε by ring]
    refine h1.trans ?_
    rw [mul_one_div, div_le_div_iff₀ hden (by positivity)]; nlinarith
  let B : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ := bumpFun M (fun q ↦ ∑ i, (H i q) ^ 2) G
  let φ₁ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ := fun q ↦ φ q - ε * B q
  obtain ⟨hB_eq, hS_nn, hB_nn, hφ₁_an, hφ₁_le, hφ₁_O⟩ :=
    bump_perturbed_graph_props hρ₁_le hε_pos hM_L hφ_half hH_sum hB_an hB_O
  have hkey : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ₁ / 2),
      (∀ v' : EuclideanSpace ℂ (Fin 2), 0 ≤ (redLevi φ₁ q v' v').re) ∧
        (leviDet φ₁ q = 0 → leviDet φ q = 0 ∧ S q = 0) := by
    intro q hq
    have hq_ρ1 : q ∈ ball 0 ρ₁ := ball_subset_ball (by linarith) hq
    have hq_r0 : q ∈ ball 0 r₀ := ball_subset_ball hρ₁_r0 hq_ρ1
    have hq_half : q ∈ ball 0 (ρ / 2) := ball_subset_ball hρ₁_le hq_ρ1
    have hSnn : 0 ≤ S q := hS_nn q
    have hS1 : S q ≤ 1 := by simpa only [hH_sum q] using hS_le1 q hq_r0
    by_cases hin : G q ≤ (1 / 20) * S q ^ 4
    · have hrad1 : radSq q ≤ 1 := by
        have hnorm : ‖q‖ < 1 / 2 := (mem_ball_zero_iff.mp hq_ρ1).trans_le hρ₁_half1
        have := (norm_sq_le_radSq_and_le q).2
        nlinarith [norm_nonneg q]
      have hdetQ_lo : (19 / 40) * S q ≤ detQuadFormF φ F q := by
        have h4 : S q ^ 4 ≤ S q := by
          simpa [pow_one] using pow_le_pow_of_le_one hSnn hS1 (show 1 ≤ 4 by omega)
        have h1 : (19 / 20) * S q ≤ radSq q * D q := by dsimp only [S] at *; linarith
        have h2 : radSq q * D q ≤ 1 * D q := mul_le_mul_of_nonneg_right hrad1 (hD_nn q)
        dsimp only [D] at h2; linarith
      obtain ⟨hQ_tr, hQ_det⟩ := quadFormF_psd_2x2 φ F q
      set c₀ : ℝ := 19 / (320 * (Q_max + 1))
      have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
      have hS_lt : S q < c_thr := hr_s_S q (ball_subset_ball hρ₁_rs hq_ρ1)
      have hCin_le : C_in * S q ≤ c₀ := by
        have hden : 0 < 320 * (Q_max + 1) * C_in + 1 := by positivity
        have h1 := mul_le_mul_of_nonneg_left hS_lt.le hCin.le
        refine h1.trans ?_
        dsimp only [c_thr, c₀]
        rw [mul_div_assoc', div_le_div_iff₀ hden (by positivity)]; nlinarith
      have hlow_q : ∀ v' : EuclideanSpace ℂ (Fin 2),
          (redLevi φ q v' v').re + c₀ * ε * S q ^ (2 * M + 5) * ‖v'‖ ^ 2 ≤
            (redLevi φ₁ q v' v').re := fun v' ↦ by
        have hstep := hInner ε hε_mem q hq_r0 (by simpa only [hH_sum q] using hin) v'
        simp only [hH_sum q] at hstep
        have hnorm_sq : ‖v'‖ ^ 2 = Complex.normSq (v'.ofLp 0) + Complex.normSq (v'.ofLp 1) := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.normSq_eq_norm_sq,
            Complex.normSq_eq_norm_sq]
        have hQ_min := herm2x2_min_eig_lower hQ_tr hQ_det (hQ_le q hq_r0) hQ0
          (v'.ofLp 0) (v'.ofLp 1)
        rw [← re_quadFormF_dim1_eq, ← hnorm_sq] at hQ_min
        have hQ_lo : (19 / (40 * (Q_max + 1))) * S q * ‖v'‖ ^ 2 ≤ (quadFormF φ F q v' v').re := by
          have h1 : (19 / (40 * (Q_max + 1))) * S q ≤
              detQuadFormF φ F q / (Q_max + 1) := by
            rw [le_div_iff₀ (by linarith)]
            linarith [show (19 / (40 * (Q_max + 1))) * S q * (Q_max + 1) = (19 / 40) * S q by
              field_simp]
          exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans
            (by simpa [detQuadFormF_eq] using hQ_min)
        have hαQ : (2 * c₀) * ε * S q ^ (2 * M + 5) * ‖v'‖ ^ 2 ≤
            (1 / 4) * ε * S q ^ (2 * M + 4) * (quadFormF φ F q v' v').re := by
          have h1 := mul_le_mul_of_nonneg_left hQ_lo
            (show 0 ≤ (1 / 4) * ε * S q ^ (2 * M + 4) by positivity)
          have hpow : S q ^ (2 * M + 4) * S q = S q ^ (2 * M + 5) := (pow_succ _ _).symm
          have hcoef : (1 / 4) * ε * S q ^ (2 * M + 4) *
              ((19 / (40 * (Q_max + 1))) * S q * ‖v'‖ ^ 2) =
              (2 * c₀) * ε * S q ^ (2 * M + 5) * ‖v'‖ ^ 2 := by
            dsimp only [c₀]; rw [← hpow]; field_simp; ring
          linarith
        have hβ_le : C_in * ε * S q ^ (2 * M + 6) * ‖v'‖ ^ 2 ≤
            c₀ * ε * S q ^ (2 * M + 5) * ‖v'‖ ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hCin_le
            (show 0 ≤ ε * S q ^ (2 * M + 5) * ‖v'‖ ^ 2 by positivity)
          have hpow : S q ^ (2 * M + 5) * S q = S q ^ (2 * M + 6) := (pow_succ _ _).symm
          have heq1 : ε * S q ^ (2 * M + 5) * ‖v'‖ ^ 2 * (C_in * S q) =
              C_in * ε * S q ^ (2 * M + 6) * ‖v'‖ ^ 2 := by rw [← hpow]; ring
          have heq2 : ε * S q ^ (2 * M + 5) * ‖v'‖ ^ 2 * c₀ =
              c₀ * ε * S q ^ (2 * M + 5) * ‖v'‖ ^ 2 := by ring
          linarith
        linarith
      refine ⟨fun v' ↦ ?_, fun h0 ↦ ?_⟩
      · have hnn : 0 ≤ c₀ * ε * S q ^ (2 * M + 5) * ‖v'‖ ^ 2 := by positivity
        linarith [hφ_levi q hq_half v', hlow_q v']
      · have hS0' : S q = 0 := by
          by_contra hne
          have hSp : 0 < S q := lt_of_le_of_ne hSnn (Ne.symm hne)
          set μ : ℝ := c₀ * ε * S q ^ (2 * M + 5)
          have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
          have hmono := herm2x2_loewner_mono (m00 := μ) (m11 := μ) (m01 := 0)
            (h00 := (redLevi φ₁ q e11 e11).re) (h11 := (redLevi φ₁ q e21 e21).re)
            (h01 := redLevi φ₁ q e11 e21)
            (by linarith) (by rw [map_zero, sub_zero]; positivity) fun v0 v1 ↦ by
              have hv := hlow_q (v0 • e11 + v1 • e21)
              have hφv := hφ_levi q hq_half (v0 • e11 + v1 • e21)
              rw [re_redLevi_dim1_eq hφ₁_an hq, norm_sq_lincomb_e11_e21,
                lincomb_e11_e21_zero, lincomb_e11_e21_one] at hv
              simp only [mul_zero, Complex.zero_re]
              linarith
          have hpos : 0 < μ * μ - Complex.normSq (0 : ℂ) := by
            rw [map_zero, sub_zero]; positivity
          rw [leviDet_eq] at h0; linarith [hmono.2]
        obtain ⟨hH_tr, hH_det⟩ := redLevi_psd_2x2 hφ hq_half (hφ_levi q hq_half)
        have hmono := herm2x2_loewner_mono hH_tr hH_det (h00 := (redLevi φ₁ q e11 e11).re)
          (h11 := (redLevi φ₁ q e21 e21).re) (h01 := redLevi φ₁ q e11 e21) fun v0 v1 ↦ by
            have hv := hlow_q (v0 • e11 + v1 • e21)
            rw [hS0', zero_pow (by omega : 2 * M + 5 ≠ 0)] at hv
            rw [re_redLevi_dim1_eq hφ hq_half, re_redLevi_dim1_eq hφ₁_an hq,
              lincomb_e11_e21_zero, lincomb_e11_e21_one] at hv
            linarith
        rw [leviDet_eq] at h0 ⊢
        exact ⟨le_antisymm (hmono.2.trans_eq h0) hH_det, hS0'⟩
    · push Not at hin
      obtain ⟨hpsd, hpos⟩ := dim1_outer_zone_psd_pos hφ hφ₁_an hq_half hq (hφ_levi q hq_half)
        hT0 (hT_le q hq_r0) hCout hCL hε_pos.le hSnn hS1 hM_N
        (hLoj_ball q (ball_subset_ball hρ₁_loj hq_ρ1)) hin hε_outer fun v' ↦ by
          simpa only [hH_sum q] using hOuter ε hε_mem q hq_r0 v'
      exact ⟨hpsd, fun h0 ↦ absurd h0 (ne_of_gt hpos)⟩
  refine ⟨ρ₁, φ₁, hρ₁, hρ₁_le, hφ₁_an, hφ₁_le, hφ₁_O, fun q hq ↦ (hkey q hq).1, ?_, ?_⟩
  · intro q hq h0
    obtain ⟨hdet0, hS0'⟩ := (hkey q hq).2 h0
    have hB0 : B q = 0 := by
      dsimp only [B, M, G]; rw [hB_eq q]; exact bumpFun_eq_zero_of_S_zero (by omega) hS0'
    exact ⟨hdet0, by dsimp only [φ₁]; rw [hB0, mul_zero, sub_zero]⟩
  · exact vanishingIdealOn_strict_mono_of_radSq_mul hρ₁ (hD_an 0 (mem_ball_self hρ_half))
      (fun q ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hD_nn
      (fun q hq h0 ↦ (hkey q hq).2 h0) fun r hr ↦ by
        obtain ⟨q, hq, hdet0, hq0, hDq⟩ := hDet_not_mem r hr
        exact ⟨q, hq, hdet0, hq0, by dsimp only [D]; linarith⟩

end BumpingInductionSec

end Complex
