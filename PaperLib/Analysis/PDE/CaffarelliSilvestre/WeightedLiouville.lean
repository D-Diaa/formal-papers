module

public import PaperLib.Analysis.PDE.CaffarelliSilvestre.Growth
public import PaperLib.Analysis.PDE.CaffarelliSilvestre.Operator

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import PaperLib.Analysis.PDE.CaffarelliSilvestre.DistributionalPoly
import PaperLib.Analysis.PDE.CaffarelliSilvestre.HorizontalFourier
import PaperLib.Analysis.PDE.CaffarelliSilvestre.Polynomial
import PaperLib.Analysis.PDE.CaffarelliSilvestre.ThinObstacle
import PaperLib.Analysis.PDE.CaffarelliSilvestre.WeightedIterInt

/-!
# Weighted Liouville Theorem for Entire Vertically Even `L_a`-Harmonic Functions

This file proves the weighted Liouville theorem for entire vertically even `L_a`-harmonic
functions of at most polynomial growth on `ℝ^{N+1}` (`-1 < a < 1`, arbitrary `N : ℕ`)
under standard Lean axioms, combining:
1. the frequency-space Bessel-series identity from `HorizontalFourier`,
2. reciprocal Bessel-series decay estimates from `WeightedIterInt` to show that the horizontal
   trace `w (·, 0)` has Fourier support contained in `{0}`,
3. high/low-frequency bump decomposition to annihilate all distributional horizontal derivatives
   of order `m + 1`,
4. the distributional polynomial characterization from `DistributionalPoly`, and
5. Cauchy–Kovalevskaya polynomial extension from `Polynomial` and uniqueness from the
   frequency-space identity.

## Main results
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.exists_poly_of_isDistributionalLaHarmonic_of_growth`:
  every continuous, vertically even, globally Neumann-tested distributionally `L_a`-harmonic
  function `w : ℝ^{N+1} → ℝ` of at most polynomial growth (`-1 < a < 1`) is the evaluation of a
  multivariate polynomial `p : MvPolynomial (Fin (N + 1)) ℝ`.

## References
- L. Caffarelli, S. Salsa, L. Silvestre, *Regularity estimates for the solution and the free
  boundary of the obstacle problem for the fractional Laplacian*, Invent. Math. **171** (2008),
  no. 2, 425–461, Lemma 2.7, DOI: `10.1007/s00222-007-0086-6`.
- E. B. Fabes, C. E. Kenig, R. P. Serapioni, *The local regularity of solutions of degenerate
  elliptic equations*, Comm. Partial Differential Equations **7** (1982), no. 1, 77–116, §2,
  DOI: `10.1080/03605308208820218`.
-/

open MeasureTheory Filter Topology Set Metric Complex PaperLib.Analysis.PDE
open scoped _root_.ContDiff FourierTransform LineDeriv SchwartzMap

namespace PaperLib.Analysis.PDE.CaffarelliSilvestre

public section

variable {N : ℕ}

section WeightedLiouvilleProof

private lemma horizPair_fourierInv_zero_of_zero_notMem_tsupport {m : ℕ} {a : ℝ}
    (ha_gt : -1 < a) (ha_lt : a < 1) {w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hw_cont : Continuous w) (hw_even : IsVerticallyEven w)
    (hw_grow : HasGrowthOfOrder m w) (hw_harm : IsNeumannDistributionalLaHarmonic a Set.univ w)
    {η : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)} (hη : HasCompactSupport (η : _ → ℂ))
    (h0 : (0 : EuclideanSpace ℝ (Fin N)) ∉ tsupport (η : _ → ℂ)) :
    horizPair w (𝓕⁻ η) 0 = 0 := by
  have hopen : IsOpen (tsupport (η : _ → ℂ))ᶜ := (isClosed_tsupport _).isOpen_compl
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  have hr_le : ∀ ξ ∈ tsupport (η : _ → ℂ), r ≤ ‖ξ‖ := by
    intro ξ hξ
    by_contra hlt
    push Not at hlt
    have hmem : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r := by
      simpa [Metric.mem_ball, dist_zero_right] using hlt
    exact hr_ball hmem hξ
  obtain ⟨S, C, hC, hbd⟩ := horizPair_fourierInv_seminorm_bound hw_cont hw_grow
  let q_max : ℕ := S.sup Prod.snd
  let K : ℕ := m + q_max + 1
  have hinv_bd : ∀ j : Fin (q_max + 1), ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, 0 ≤ u →
      |iteratedDerivWithin j.1 (fun x : ℝ ↦ (besselSeries a x)⁻¹) (Ici 0) u| ≤
        B * (besselSeries a u)⁻¹ := fun j ↦ exists_iteratedDeriv_inv_besselSeries_le ha_gt j.1
  choose Binv _ hBinv using hinv_bd
  let B₀ : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (q_max + 1) ↦ Binv j)
  have hB₀_bd : ∀ j ≤ q_max, ∀ u : ℝ, 0 ≤ u →
      |iteratedDerivWithin j (fun x : ℝ ↦ (besselSeries a x)⁻¹) (Ici 0) u| ≤
        B₀ * (besselSeries a u)⁻¹ := fun j hj u hu ↦
    (hBinv ⟨j, Nat.lt_succ_of_le hj⟩ u hu).trans
      (mul_le_mul_of_nonneg_right
        ((Finset.le_sup' (fun i : Fin (q_max + 1) ↦ Binv i) (Finset.mem_univ _)).trans
          (le_max_right _ _))
        (inv_nonneg.mpr (by linarith [one_le_besselSeries ha_gt hu])))
  have hD_ex : ∃ D : ℝ, 1 ≤ D ∧ ∀ j, 1 ≤ j → j ≤ q_max → ∀ ξ ∈ tsupport (η : _ → ℂ),
      ‖iteratedFDeriv ℝ j (@freqSq N) ξ‖ ≤ D ^ j := by
    have hbd' : ∀ j : Fin (q_max + 1), ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ ∈ tsupport (η : _ → ℂ),
        ‖iteratedFDeriv ℝ j.1 (@freqSq N) ξ‖ ≤ M := fun j ↦ by
      obtain ⟨M, hM⟩ := hη.isCompact.exists_bound_of_continuousOn
        ((contDiff_freqSq (N := N)).continuous_iteratedFDeriv (m := j.1) (by simp)).continuousOn
      exact ⟨max M 0, le_max_right _ _, fun ξ hξ ↦ (hM ξ hξ).trans (le_max_left _ _)⟩
    choose M _ hM using hbd'
    let D : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (q_max + 1) ↦ M j)
    refine ⟨D, le_max_left _ _, fun j hj1 hjq ξ hξ ↦ ?_⟩
    have h1 : ‖iteratedFDeriv ℝ j (@freqSq N) ξ‖ ≤ D :=
      (hM ⟨j, Nat.lt_succ_of_le hjq⟩ ξ hξ).trans
        ((Finset.le_sup' (fun i : Fin (q_max + 1) ↦ M i) (Finset.mem_univ _)).trans
          (le_max_right _ _))
    exact h1.trans (le_self_pow₀ (le_max_left _ _) (by omega))
  obtain ⟨D, hD_ge, hD⟩ := hD_ex
  let cr : ℝ := (2 * Real.pi * r) ^ 2
  have hcr_pos : 0 < cr := by positivity
  let cK : ℝ := besselSeriesCoeff a K * cr ^ K
  have hcK_pos : 0 < cK := mul_pos (besselSeriesCoeff_pos ha_gt K) (pow_pos hcr_pos K)
  let Bη : ℝ := ∑ p ∈ S, ∑ i ∈ Finset.range (p.2 + 1),
    (p.2.choose i : ℝ) * SchwartzMap.seminorm ℂ p.1 (p.2 - i) η
  have hBη_nn : 0 ≤ Bη := Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
  let C_final : ℝ := 2 * C * ((q_max.factorial : ℝ) * (B₀ / cK) * D ^ q_max * Bη)
  have hB₀_nn : 0 ≤ B₀ := by
    linarith [le_max_left (1 : ℝ)
      (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (q_max + 1) ↦ Binv j)]
  have hbound_T : ∀ T : ℝ, 1 ≤ T → ‖horizPair w (𝓕⁻ η) 0‖ ≤ C_final * T⁻¹ := by
    intro T hT
    have hT_pos : 0 < T := by linarith
    let gT : EuclideanSpace ℝ (Fin N) → ℝ := fun ξ ↦ (besselSeries a (T ^ 2 * freqSq ξ))⁻¹
    have hgT_cd : ContDiff ℝ ∞ gT :=
      ((contDiff_besselSeries ha_gt).comp (contDiff_const.mul contDiff_freqSq)).inv fun ξ ↦
        (lt_of_lt_of_le zero_lt_one
          (one_le_besselSeries ha_gt (mul_nonneg (sq_nonneg T) (freqSq_nonneg ξ)))).ne'
    let ηT := mulCompact gT hgT_cd η hη
    have hηT_c : HasCompactSupport (ηT : _ → ℂ) := hasCompactSupport_mulCompact gT hgT_cd η hη
    have hcancel : mulCompact (fun ξ ↦ besselSeries a (T ^ 2 * freqSq ξ))
        ((contDiff_besselSeries ha_gt).comp (contDiff_const.mul contDiff_freqSq)) ηT hηT_c = η := by
      ext ξ
      simp only [mulCompact_apply, ηT, gT, smul_smul]
      have hne : besselSeries a (T ^ 2 * freqSq ξ) ≠ 0 :=
        (lt_of_lt_of_le zero_lt_one
          (one_le_besselSeries ha_gt (mul_nonneg (sq_nonneg T) (freqSq_nonneg ξ)))).ne'
      rw [mul_inv_cancel₀ hne, one_smul]
    have heq : horizPair w (𝓕⁻ η) 0 = horizPair w (𝓕⁻ ηT) T := by
      have h := horizPair_fourierInv_eq_besselSeries ha_gt ha_lt hw_cont hw_even hw_grow hw_harm
        ηT hηT_c T
      rw [hcancel] at h
      exact h.symm
    rw [heq]
    have hgT_bd : ∀ i ≤ q_max, ∀ ξ ∈ tsupport (η : _ → ℂ),
        ‖iteratedFDeriv ℝ i gT ξ‖ ≤
          (q_max.factorial : ℝ) * (B₀ / cK) * D ^ q_max * T ^ (2 * q_max) * (T ^ (2 * K))⁻¹ := by
      intro i hi ξ hξ
      have hinv_cd : ContDiffOn ℝ ∞ (fun x : ℝ ↦ (besselSeries a x)⁻¹) (Ici 0) :=
        (contDiff_besselSeries ha_gt).contDiffOn.inv fun x hx ↦
          (lt_of_lt_of_le zero_lt_one (one_le_besselSeries ha_gt hx)).ne'
      have hcomp : gT = (fun x : ℝ ↦ (besselSeries a x)⁻¹) ∘
          (fun x : EuclideanSpace ℝ (Fin N) ↦ T ^ 2 * freqSq x) := rfl
      rw [hcomp]
      have hcr_le : cr * T ^ 2 ≤ T ^ 2 * freqSq ξ := by
        have h1 : r ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hr_pos.le (hr_le ξ hξ) 2
        have h2 : cr ≤ freqSq ξ := by
          change (2 * Real.pi * r) ^ 2 ≤ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
        nlinarith [sq_nonneg T]
      have hψ_ge : cK * T ^ (2 * K) ≤ besselSeries a (T ^ 2 * freqSq ξ) := by
        have hterm := term_le_besselSeries ha_gt (mul_nonneg (sq_nonneg T) (freqSq_nonneg ξ)) K
        have hpow : (cr * T ^ 2) ^ K ≤ (T ^ 2 * freqSq ξ) ^ K :=
          pow_le_pow_left₀ (by positivity) hcr_le K
        calc cK * T ^ (2 * K)
            = besselSeriesCoeff a K * (cr * T ^ 2) ^ K := by
              dsimp [cK]; rw [mul_pow, ← pow_mul]; ring
          _ ≤ besselSeriesCoeff a K * (T ^ 2 * freqSq ξ) ^ K :=
              mul_le_mul_of_nonneg_left hpow (besselSeriesCoeff_pos ha_gt K).le
          _ ≤ besselSeries a (T ^ 2 * freqSq ξ) := hterm
      have hinv_le : (besselSeries a (T ^ 2 * freqSq ξ))⁻¹ ≤ (cK * T ^ (2 * K))⁻¹ :=
        inv_anti₀ (mul_pos hcK_pos (pow_pos hT_pos _)) hψ_ge
      have h1 := norm_iteratedFDeriv_comp_le'
        (t := Ici (0 : ℝ))
        (fun _ ⟨x, hx⟩ ↦ hx ▸ mul_nonneg (sq_nonneg T) (freqSq_nonneg x))
        (uniqueDiffOn_Ici 0) hinv_cd (contDiff_const.mul (contDiff_freqSq (N := N)))
        (n := i) (mod_cast le_top) ξ
        (C := B₀ / cK * (T ^ (2 * K))⁻¹) (D := D * T ^ 2)
        (fun j hj ↦ by
          rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Real.norm_eq_abs]
          have h2 := hB₀_bd j (hj.trans hi) (T ^ 2 * freqSq ξ)
            (mul_nonneg (sq_nonneg T) (freqSq_nonneg ξ))
          refine h2.trans ?_
          calc B₀ * (besselSeries a (T ^ 2 * freqSq ξ))⁻¹
              ≤ B₀ * (cK * T ^ (2 * K))⁻¹ := mul_le_mul_of_nonneg_left hinv_le hB₀_nn
            _ = B₀ / cK * (T ^ (2 * K))⁻¹ := by rw [mul_inv, div_eq_mul_inv]; ring)
        (fun j hj1 hji ↦ by
          have hsm : (fun x : EuclideanSpace ℝ (Fin N) ↦ T ^ 2 * freqSq x) =
              T ^ 2 • (@freqSq N) := funext fun _ ↦ rfl
          rw [hsm, iteratedFDeriv_const_smul_apply
            ((contDiff_freqSq (N := N)).contDiffAt.of_le (by simp)), norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (sq_nonneg T), mul_pow]
          have hT2 : T ^ 2 ≤ (T ^ 2) ^ j := le_self_pow₀ (by nlinarith) (by omega)
          have hfj := hD j hj1 (hji.trans hi) ξ hξ
          calc T ^ 2 * ‖iteratedFDeriv ℝ j (@freqSq N) ξ‖
              ≤ T ^ 2 * D ^ j := mul_le_mul_of_nonneg_left hfj (sq_nonneg T)
            _ ≤ (T ^ 2) ^ j * D ^ j := mul_le_mul_of_nonneg_right hT2 (pow_nonneg (by linarith) j)
            _ = D ^ j * (T ^ 2) ^ j := mul_comm _ _)
      refine h1.trans ?_
      have hif : (i.factorial : ℝ) ≤ (q_max.factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le hi)
      have hDi : (D * T ^ 2) ^ i ≤ (D * T ^ 2) ^ q_max :=
        pow_le_pow_right₀ (by nlinarith) hi
      have hfac1 : (i.factorial : ℝ) * (B₀ / cK * (T ^ (2 * K))⁻¹) ≤
          (q_max.factorial : ℝ) * (B₀ / cK * (T ^ (2 * K))⁻¹) :=
        mul_le_mul_of_nonneg_right hif (by positivity)
      have hstep := mul_le_mul hfac1 hDi (pow_nonneg (by positivity) i) (by positivity)
      refine hstep.trans_eq ?_
      rw [mul_pow, ← pow_mul]; ring
    have hsup_le : S.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin N)) ℂ) ηT ≤
        ((q_max.factorial : ℝ) * (B₀ / cK) * D ^ q_max * T ^ (2 * q_max) *
          (T ^ (2 * K))⁻¹) * Bη := by
      refine Seminorm.finset_sup_apply_le (by positivity) fun p hp ↦ ?_
      change SchwartzMap.seminorm ℂ p.1 p.2 ηT ≤ _
      have h1 := seminorm_mulCompact_le hgT_cd hη p.1 p.2 (by positivity) fun i hi ξ hξ ↦
        hgT_bd i (hi.trans (Finset.le_sup (f := Prod.snd) hp)) ξ hξ
      have h2 : ∑ i ∈ Finset.range (p.2 + 1),
          (p.2.choose i : ℝ) * SchwartzMap.seminorm ℂ p.1 (p.2 - i) η ≤ Bη :=
        Finset.single_le_sum (f := fun r : ℕ × ℕ ↦ ∑ i ∈ Finset.range (r.2 + 1),
          (r.2.choose i : ℝ) * SchwartzMap.seminorm ℂ r.1 (r.2 - i) η)
          (fun r _ ↦ Finset.sum_nonneg fun i _ ↦
            mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)) hp
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    refine (hbd T ηT).trans ?_
    rw [abs_of_pos hT_pos]
    have h1T : 1 + T ^ m ≤ 2 * T ^ m := by
      have : (1 : ℝ) ≤ T ^ m := one_le_pow₀ hT
      linarith
    have hfac_pow : T ^ m * (T ^ (2 * q_max) * (T ^ (2 * K))⁻¹) ≤ T⁻¹ := by
      have hK_eq : 2 * K = m + 2 * q_max + 1 + (m + 1) := by dsimp [K]; omega
      have hTge : (1 : ℝ) ≤ T ^ (m + 1) := one_le_pow₀ hT
      have hTpow_pos : 0 < T ^ (2 * K) := pow_pos hT_pos _
      rw [show T ^ m * (T ^ (2 * q_max) * (T ^ (2 * K))⁻¹) =
          (T ^ m * T ^ (2 * q_max)) / T ^ (2 * K) by ring]
      rw [div_le_iff₀ hTpow_pos, inv_mul_eq_div, le_div_iff₀ hT_pos]
      rw [hK_eq]
      calc T ^ m * T ^ (2 * q_max) * T
          = T ^ (m + 2 * q_max + 1) * 1 := by rw [← pow_add, ← pow_succ, mul_one]
        _ ≤ T ^ (m + 2 * q_max + 1) * T ^ (m + 1) :=
            mul_le_mul_of_nonneg_left hTge (pow_nonneg hT_pos.le _)
        _ = T ^ (m + 2 * q_max + 1 + (m + 1)) := by rw [← pow_add]
    calc C * (1 + T ^ m) * S.sup (schwartzSeminormFamily ℂ _ ℂ) ηT
        ≤ C * (2 * T ^ m) *
            (((q_max.factorial : ℝ) * (B₀ / cK) * D ^ q_max * T ^ (2 * q_max) *
              (T ^ (2 * K))⁻¹) * Bη) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1T hC) hsup_le (apply_nonneg _ _) (by positivity)
      _ = C_final * (T ^ m * (T ^ (2 * q_max) * (T ^ (2 * K))⁻¹)) := by dsimp [C_final]; ring
      _ ≤ C_final * T⁻¹ := mul_le_mul_of_nonneg_left hfac_pow (by positivity)
  have hnorm_zero : ‖horizPair w (𝓕⁻ η) 0‖ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    let T : ℝ := max 1 (2 * max C_final 1 / ‖horizPair w (𝓕⁻ η) 0‖)
    have hT1 : 1 ≤ T := le_max_left _ _
    have hT2 : 2 * max C_final 1 / ‖horizPair w (𝓕⁻ η) 0‖ ≤ T := le_max_right _ _
    have hT_pos : 0 < T := by linarith
    have h1 := hbound_T T hT1
    have h2 : C_final ≤ max C_final 1 := le_max_left _ _
    have h4 : C_final * T⁻¹ ≤ max C_final 1 * T⁻¹ :=
      mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hT_pos.le)
    have h5 : max C_final 1 * T⁻¹ ≤ ‖horizPair w (𝓕⁻ η) 0‖ / 2 := by
      rw [mul_inv_le_iff₀ hT_pos, div_mul_eq_mul_div, le_div_iff₀ zero_lt_two]
      rw [div_le_iff₀ hpos] at hT2
      linarith
    linarith
  exact norm_le_zero_iff.mp hnorm_zero

private noncomputable def iteratedLineDerivSchwartz :
    List (Fin N) → 𝓢(EuclideanSpace ℝ (Fin N), ℂ) → 𝓢(EuclideanSpace ℝ (Fin N), ℂ)
  | [], f => f
  | i :: l, f => iteratedLineDerivSchwartz l (∂_{EuclideanSpace.single i (1 : ℝ)} f)

private def coordProd (l : List (Fin N)) (ξ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (l.map (fun i ↦ ξ i)).prod

private lemma coordProd_nil (ξ : EuclideanSpace ℝ (Fin N)) : coordProd [] ξ = 1 := rfl

private lemma coordProd_cons (i : Fin N) (l : List (Fin N)) (ξ : EuclideanSpace ℝ (Fin N)) :
    coordProd (i :: l) ξ = ξ i * coordProd l ξ := rfl

private lemma coordProd_smul (l : List (Fin N)) (c : ℝ) (ξ : EuclideanSpace ℝ (Fin N)) :
    coordProd l (c • ξ) = c ^ l.length * coordProd l ξ := by
  induction l with
  | nil => simp [coordProd]
  | cons i l ih =>
    simp only [coordProd_cons, List.length_cons, pow_succ', PiLp.smul_apply, smul_eq_mul, ih]
    ring

private lemma contDiff_coordProd (l : List (Fin N)) : ContDiff ℝ ∞ (coordProd l) := by
  induction l with
  | nil => exact contDiff_const
  | cons i l ih =>
    have hpi : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin N) ↦ ξ i) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff
    exact hpi.mul ih

private lemma hasTemperateGrowth_coordProd (l : List (Fin N)) :
    (coordProd l).HasTemperateGrowth := by
  induction l with
  | nil => exact Function.HasTemperateGrowth.const 1
  | cons i l ih =>
    have hpi : (fun ξ : EuclideanSpace ℝ (Fin N) ↦ ξ i).HasTemperateGrowth :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasTemperateGrowth
    exact hpi.mul ih

private lemma fourier_iteratedLineDerivSchwartz (l : List (Fin N))
    (f : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) :
    𝓕 (iteratedLineDerivSchwartz l f) =
      ((2 * Real.pi * Complex.I) ^ l.length) •
        SchwartzMap.smulLeftCLM ℂ (coordProd l) (𝓕 f) := by
  induction l generalizing f with
  | nil =>
    simp only [iteratedLineDerivSchwartz, List.length_nil, pow_zero, one_smul]
    ext ξ
    simp [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coordProd []), coordProd_nil]
  | cons i l ih =>
    simp only [iteratedLineDerivSchwartz, List.length_cons]
    rw [ih, SchwartzMap.fourier_lineDerivOp_eq]
    ext ξ
    have hinner : (inner ℝ · (EuclideanSpace.single i (1 : ℝ))).HasTemperateGrowth := by fun_prop
    simp only [smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coordProd l),
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coordProd (i :: l)),
      SchwartzMap.smulLeftCLM_apply_apply hinner, coordProd_cons, Complex.real_smul, smul_eq_mul]
    have hproj : inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) = ξ i := by
      rw [EuclideanSpace.inner_single_right]; simp
    rw [hproj, pow_succ]
    push_cast; ring

private lemma contDiff_partialDeriv_inf' {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (i : Fin N) : ContDiff ℝ ∞ (partialDeriv i φ) := by
  have hfn : partialDeriv i φ =
      fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) (fderiv ℝ φ x) := by
    ext x; simp [partialDeriv_apply]
  rw [hfn]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp
    (hφ.fderiv_right (m := ∞) (by simp))

private lemma iteratedLineDerivSchwartz_ofReal {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_c : HasCompactSupport φ) (l : List (Fin N))
    (x' : EuclideanSpace ℝ (Fin N)) :
    iteratedLineDerivSchwartz l
      ((hφ_c.comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hφ_cd)) x' =
      (iteratedPartialDeriv l φ x' : ℂ) := by
  induction l generalizing φ with
  | nil => rfl
  | cons i l ih =>
    have hcs_d : HasCompactSupport (partialDeriv i φ) :=
      HasCompactSupport.of_support_subset_isCompact hφ_c.isCompact fun y hy ↦ by
        by_contra hnot
        have hev : φ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        exact hy (by rw [partialDeriv_apply, hev.fderiv_eq]; simp)
    have hstep : ∂_{EuclideanSpace.single i (1 : ℝ)}
        ((hφ_c.comp_left Complex.ofReal_zero).toSchwartzMap
          (Complex.ofRealCLM.contDiff.comp hφ_cd)) =
        ((hcs_d.comp_left Complex.ofReal_zero).toSchwartzMap
          (Complex.ofRealCLM.contDiff.comp (contDiff_partialDeriv_inf' hφ_cd i))) := by
      ext y
      rw [SchwartzMap.lineDerivOp_apply]
      have hdiff : DifferentiableAt ℝ (fun z ↦ (φ z : ℂ)) y :=
        (Complex.ofRealCLM.contDiff.comp hφ_cd).differentiable (by simp) y
      have hfd : HasFDerivAt (fun z ↦ (φ z : ℂ))
          (Complex.ofRealCLM.comp (fderiv ℝ φ y)) y :=
        Complex.ofRealCLM.hasFDerivAt.comp y
          ((hφ_cd.differentiable (by simp) y).hasFDerivAt)
      change lineDeriv ℝ (fun z ↦ (φ z : ℂ)) y (EuclideanSpace.single i (1 : ℝ)) =
        ((partialDeriv i φ y : ℝ) : ℂ)
      rw [hdiff.lineDeriv_eq_fderiv, hfd.fderiv, ContinuousLinearMap.comp_apply,
        partialDeriv_apply]
      rfl
    change iteratedLineDerivSchwartz l
        (∂_{EuclideanSpace.single i (1 : ℝ)}
          ((hφ_c.comp_left Complex.ofReal_zero).toSchwartzMap
            (Complex.ofRealCLM.contDiff.comp hφ_cd))) x' =
      (iteratedPartialDeriv l (partialDeriv i φ) x' : ℂ)
    rw [hstep]
    exact ih (contDiff_partialDeriv_inf' hφ_cd i) hcs_d

private lemma fourierInv_comp_inv_smul {G : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)}
    {ε : ℝ} (hε : 0 < ε) (x' : EuclideanSpace ℝ (Fin N)) :
    ∫ ξ : EuclideanSpace ℝ (Fin N),
      Real.fourierChar (inner ℝ ξ x') • G (ε⁻¹ • ξ) =
      ((ε ^ N : ℝ) : ℂ) * (𝓕⁻ G) (ε • x') := by
  have h1 : ∀ ξ : EuclideanSpace ℝ (Fin N),
      Real.fourierChar (inner ℝ ξ x') • G (ε⁻¹ • ξ) =
      Real.fourierChar (inner ℝ (ε⁻¹ • ξ) (ε • x')) • G (ε⁻¹ • ξ) := fun ξ ↦ by
    rw [inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    congr 2; field_simp [hε.ne']
  simp_rw [h1]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume
    (fun u ↦ Real.fourierChar (inner ℝ u (ε • x')) • G u) hε.le]
  rw [finrank_euclideanSpace_fin, Complex.real_smul]
  congr 1
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]

private lemma integral_thinEmbed_iteratedPartialDeriv_eq_zero {m : ℕ} {a : ℝ}
    (ha_gt : -1 < a) (ha_lt : a < 1) {w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hw_cont : Continuous w) (hw_even : IsVerticallyEven w)
    (hw_grow : HasGrowthOfOrder m w) (hw_harm : IsNeumannDistributionalLaHarmonic a Set.univ w)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_c : HasCompactSupport φ)
    {l : List (Fin N)} (hl : l.length = m + 1) :
    ∫ x', w (thinEmbed x') * iteratedPartialDeriv l φ x' = 0 := by
  let Φ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) :=
    (hφ_c.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ_cd)
  let Ψ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) := iteratedLineDerivSchwartz l Φ
  have hpair_eq :
      horizPair w Ψ 0 =
        Complex.ofReal (∫ x', w (thinEmbed x') * iteratedPartialDeriv l φ x') := by
    have hint : Integrable (fun x' ↦ w (thinEmbed x') * iteratedPartialDeriv l φ x') volume := by
      have hcont : Continuous (fun x' ↦ w (thinEmbed x') * iteratedPartialDeriv l φ x') :=
        (hw_cont.comp continuous_thinEmbed).mul
          (by
            have hcd : ∀ k (ψ : EuclideanSpace ℝ (Fin N) → ℝ), ContDiff ℝ ∞ ψ →
                ContDiff ℝ ∞ (iteratedPartialDeriv k ψ) := fun k ↦ by
              induction k with
              | nil => intro ψ hψ; exact hψ
              | cons i k ih => intro ψ hψ; exact ih _ (contDiff_partialDeriv_inf' hψ i)
            exact (hcd l φ hφ_cd).continuous)
      have hcs : HasCompactSupport (fun x' ↦ w (thinEmbed x') * iteratedPartialDeriv l φ x') := by
        have hcs' : ∀ k (ψ : EuclideanSpace ℝ (Fin N) → ℝ), HasCompactSupport ψ →
            HasCompactSupport (iteratedPartialDeriv k ψ) := fun k ↦ by
          induction k with
          | nil => intro ψ hψ; exact hψ
          | cons i k ih =>
            intro ψ hψ
            refine ih _ (HasCompactSupport.of_support_subset_isCompact hψ.isCompact fun y hy ↦ ?_)
            by_contra hnot
            exact hy (by
              rw [partialDeriv_apply, (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq]
              simp)
        exact (hcs' l φ hφ_c).mul_left
      exact hcont.integrable_of_hasCompactSupport hcs
    change (∫ x', (w (splitVec x' 0) : ℂ) * Ψ x') =
      Complex.ofRealCLM (∫ x', w (thinEmbed x') * iteratedPartialDeriv l φ x')
    rw [← Complex.ofRealCLM.integral_comp_comm hint]
    refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
    dsimp only
    rw [← thinEmbed_def, iteratedLineDerivSchwartz_ofReal hφ_cd hφ_c l x']
    simp [Complex.ofRealCLM_apply]
  suffices hΨ0 : horizPair w Ψ 0 = 0 by
    rw [hpair_eq] at hΨ0
    exact Complex.ofReal_eq_zero.mp hΨ0
  let finvCLM : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin N), ℂ) :=
    FourierTransform.fourierInvCLM ℂ 𝓢(EuclideanSpace ℝ (Fin N), ℂ)
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := ⟨1, 2, one_pos, one_lt_two⟩
  let bHi : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun ε ξ ↦ b (ε • ξ)
  let bLo : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun ε ξ ↦ b (ε⁻¹ • ξ)
  have hbHi_temp : ∀ ε : ℝ, ε ≠ 0 → (bHi ε).HasTemperateGrowth := fun ε hε ↦
    (b.hasCompactSupport.comp_smul hε).hasTemperateGrowth (b.contDiff.comp (contDiff_const_smul ε))
  have hbLo_temp : ∀ ε : ℝ, ε ≠ 0 → (bLo ε).HasTemperateGrowth := fun ε hε ↦
    (b.hasCompactSupport.comp_smul (inv_ne_zero hε)).hasTemperateGrowth
      (b.contDiff.comp (contDiff_const_smul ε⁻¹))
  have hhi_lo : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ ξ : EuclideanSpace ℝ (Fin N),
      bHi ε ξ * bLo ε ξ = bLo ε ξ := by
    intro ε hε hε2 ξ
    by_cases hle : ‖ξ‖ ≤ 2 * ε
    · have h1 : bHi ε ξ = 1 := by
        refine b.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        nlinarith
      rw [h1, one_mul]
    · push Not at hle
      have h0 : bLo ε ξ = 0 := by
        refine b.zero_of_le_dist ?_
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
        rw [inv_mul_eq_div, le_div_iff₀ hε]
        linarith
      rw [h0, mul_zero]
  have hdecomp : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      horizPair w Ψ 0 =
        horizPair w (𝓕⁻ (𝓕 Ψ - SchwartzMap.smulLeftCLM ℂ (bHi ε) (𝓕 Ψ))) 0 +
        horizPair w (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (bLo ε) (𝓕 Ψ))) 0 := by
    intro ε hε hε2
    let midFun : EuclideanSpace ℝ (Fin N) → ℝ := fun ξ ↦ bHi ε ξ * (1 - bLo ε ξ)
    have hmid_temp : midFun.HasTemperateGrowth :=
      (hbHi_temp ε hε.ne').mul ((Function.HasTemperateGrowth.const 1).sub (hbLo_temp ε hε.ne'))
    let ηMid : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) := SchwartzMap.smulLeftCLM ℂ midFun (𝓕 Ψ)
    have hsum_eq : 𝓕 Ψ = (𝓕 Ψ - SchwartzMap.smulLeftCLM ℂ (bHi ε) (𝓕 Ψ)) +
        ηMid + SchwartzMap.smulLeftCLM ℂ (bLo ε) (𝓕 Ψ) := by
      ext ξ
      simp only [add_apply, sub_apply, ηMid, midFun,
        SchwartzMap.smulLeftCLM_apply_apply (hbHi_temp ε hε.ne'),
        SchwartzMap.smulLeftCLM_apply_apply (hbLo_temp ε hε.ne'),
        SchwartzMap.smulLeftCLM_apply_apply hmid_temp, Complex.real_smul]
      have hhl : (bHi ε ξ : ℂ) * (bLo ε ξ : ℂ) = (bLo ε ξ : ℂ) := by
        exact_mod_cast hhi_lo ε hε hε2 ξ
      push_cast
      linear_combination hhl * (𝓕 Ψ ξ)
    have hMid_c : HasCompactSupport (ηMid : _ → ℂ) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (b.hasCompactSupport.comp_smul hε.ne').isCompact fun ξ hξ ↦ ?_
      refine subset_tsupport _ ?_
      intro h0
      have hb0 : bHi ε ξ = 0 := h0
      apply hξ
      simp [ηMid, midFun, SchwartzMap.smulLeftCLM_apply_apply hmid_temp, hb0]
    have hMid_0 : (0 : EuclideanSpace ℝ (Fin N)) ∉ tsupport (ηMid : _ → ℂ) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin N)) hε] with ξ hξ
      have hlo1 : bLo ε ξ = 1 := by
        refine b.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hε), inv_mul_eq_div, div_le_one hε]
        exact (by simpa [Metric.mem_ball, dist_zero_right] using hξ : ‖ξ‖ < ε).le
      simp [ηMid, midFun, SchwartzMap.smulLeftCLM_apply_apply hmid_temp, hlo1]
    have hMid_zero : horizPair w (𝓕⁻ ηMid) 0 = 0 :=
      horizPair_fourierInv_zero_of_zero_notMem_tsupport ha_gt ha_lt hw_cont hw_even hw_grow hw_harm
        hMid_c hMid_0
    have hinv : Ψ = 𝓕⁻ (𝓕 Ψ) := (FourierTransform.fourierInv_fourier_eq Ψ).symm
    conv_lhs => rw [hinv, hsum_eq]
    rw [show 𝓕⁻ ((𝓕 Ψ - SchwartzMap.smulLeftCLM ℂ (bHi ε) (𝓕 Ψ)) + ηMid +
          SchwartzMap.smulLeftCLM ℂ (bLo ε) (𝓕 Ψ)) =
        𝓕⁻ (𝓕 Ψ - SchwartzMap.smulLeftCLM ℂ (bHi ε) (𝓕 Ψ)) + 𝓕⁻ ηMid +
          𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (bLo ε) (𝓕 Ψ)) from by
      change finvCLM _ = _
      rw [map_add finvCLM, map_add finvCLM]; rfl]
    rw [horizPair_add hw_cont hw_grow, horizPair_add hw_cont hw_grow, hMid_zero, add_zero]
  -- High-frequency part tends to 0 as ε → 0⁺
  have hHi_tend : Tendsto (fun ε : ℝ ↦
      horizPair w (𝓕⁻ (𝓕 Ψ - SchwartzMap.smulLeftCLM ℂ (bHi ε) (𝓕 Ψ))) 0)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let L : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) →L[ℂ] ℂ :=
      (horizPairCLM hw_cont hw_grow 0).comp finvCLM
    have h1 : Tendsto (fun ε : ℝ ↦ SchwartzMap.smulLeftCLM ℂ (bHi ε) (𝓕 Ψ))
        (𝓝 0) (𝓝 (𝓕 Ψ)) :=
      SchwartzMap.tendsto_smulLeftCLM_comp_smul b.contDiff b.hasCompactSupport b.eventuallyEq_one
        (𝓕 Ψ)
    have h2 : Tendsto (fun ε : ℝ ↦ 𝓕 Ψ - SchwartzMap.smulLeftCLM ℂ (bHi ε) (𝓕 Ψ))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := 𝓕 Ψ)).sub
        (h1.mono_left nhdsWithin_le_nhds)
    have hL := (L.continuous.tendsto 0).comp h2
    rw [map_zero] at hL
    exact hL.congr fun ε ↦ by
      change (horizPairCLM hw_cont hw_grow 0) (𝓕⁻ (𝓕 Ψ - SchwartzMap.smulLeftCLM ℂ (bHi ε) (𝓕 Ψ)))
        = _
      exact horizPairCLM_apply hw_cont hw_grow 0 _
  -- Low-frequency part tends to 0 as ε → 0⁺ by scaling
  have hLo_tend : Tendsto (fun ε : ℝ ↦
      horizPair w (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (bLo ε) (𝓕 Ψ))) 0)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    obtain ⟨Cw, hCw, hw_bd⟩ := hw_grow
    let d := (volume : Measure (EuclideanSpace ℝ (Fin N))).integrablePower
    let Kvol : ℝ := (2 : ℝ) ^ d *
      ∫ y : EuclideanSpace ℝ (Fin N), (1 + ‖y‖) ^ (-(d : ℝ))
    have hKvol_nn : 0 ≤ Kvol :=
      mul_nonneg (by positivity) (integral_nonneg fun y ↦ Real.rpow_nonneg (by positivity) _)
    obtain ⟨S0, C0, hC0, hb0⟩ := continuous_seminorm_fourierInv (N := N) 0 0
    obtain ⟨Sd, Cd, hCd, hbd'⟩ := continuous_seminorm_fourierInv (N := N) d 0
    obtain ⟨Smd, Cmd, hCmd, hbmd⟩ := continuous_seminorm_fourierInv (N := N) (m + d) 0
    let S := S0 ∪ Sd ∪ Smd
    let h0 : EuclideanSpace ℝ (Fin N) → ℝ := fun u ↦ b u * coordProd l u
    have hh0_cd : ContDiff ℝ ∞ h0 := b.contDiff.mul (contDiff_coordProd l)
    have hh0_c : HasCompactSupport h0 := b.hasCompactSupport.mul_right
    have hG_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        let G : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) :=
          ((2 * Real.pi * Complex.I) ^ (m + 1)) •
            (hh0_c.smul_right.toSchwartzMap
              (hh0_cd.smul (((𝓕 Φ).smooth ⊤).comp (contDiff_const_smul ε))))
        S.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin N)) ℂ) G ≤ M := by
      let q_max : ℕ := S.sup Prod.snd
      let k_max : ℕ := S.sup Prod.fst
      have hh0_bd : ∀ j : Fin (q_max + 1), ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ tsupport h0,
          ‖iteratedFDeriv ℝ j.1 h0 u‖ ≤ M := fun j ↦ by
        obtain ⟨M, hM⟩ := hh0_c.isCompact.exists_bound_of_continuousOn
          (hh0_cd.continuous_iteratedFDeriv (m := j.1) (by simp)).continuousOn
        exact ⟨max M 0, le_max_right _ _, fun u hu ↦ (hM u hu).trans (le_max_left _ _)⟩
      choose Mh _ hMh using hh0_bd
      let Mh₀ : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty Mh)
      let MΦ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : Fin (q_max + 1) ↦
        SchwartzMap.seminorm ℂ 0 j.1 (𝓕 Φ)
      have hMΦ_nn : 0 ≤ MΦ := (apply_nonneg (SchwartzMap.seminorm ℂ 0 0) (𝓕 Φ)).trans
        (Finset.le_sup' (fun j : Fin (q_max + 1) ↦ SchwartzMap.seminorm ℂ 0 j.1 (𝓕 Φ))
          (Finset.mem_univ ⟨0, Nat.zero_lt_succ _⟩))
      obtain ⟨R0, hR0⟩ := hh0_c.isCompact.isBounded.subset_closedBall 0
      let R : ℝ := max 1 R0
      have hR_le : ∀ u ∈ tsupport h0, ‖u‖ ≤ R := fun u hu ↦ by
        have h := Metric.mem_closedBall.mp (hR0 hu)
        rw [dist_zero_right] at h
        exact h.trans (le_max_right _ _)
      let M_tot : ℝ := (2 * Real.pi) ^ (m + 1) * R ^ k_max * (2 : ℝ) ^ q_max * Mh₀ * MΦ
      refine ⟨M_tot, by positivity, fun ε hε hε1 ↦ ?_⟩
      dsimp only
      refine Seminorm.finset_sup_apply_le (by positivity) fun p hp ↦ ?_
      change SchwartzMap.seminorm ℂ p.1 p.2 _ ≤ M_tot
      rw [map_smul_eq_mul, norm_pow, norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat]
      have hM_eq : M_tot = (2 * Real.pi) ^ (m + 1) * (R ^ k_max * (2 : ℝ) ^ q_max * Mh₀ * MΦ) := by
        dsimp [M_tot]; ring
      rw [hM_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine SchwartzMap.seminorm_le_bound ℂ p.1 p.2 _ (by positivity) fun u ↦ ?_
      by_cases hu : u ∈ tsupport h0
      · have hcomp_cd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin N) ↦ (𝓕 Φ) (ε • y)) :=
          ((𝓕 Φ).smooth ⊤).comp (contDiff_const_smul ε)
        have hsm := norm_iteratedFDeriv_smul_le hh0_cd hcomp_cd u (n := p.2) (mod_cast le_top)
        have hp1 : p.1 ≤ k_max := Finset.le_sup (f := Prod.fst) hp
        have hp2 : p.2 ≤ q_max := Finset.le_sup (f := Prod.snd) hp
        have huR : ‖u‖ ^ p.1 ≤ R ^ k_max :=
          (pow_le_pow_left₀ (norm_nonneg u) (hR_le u hu) p.1).trans
            (pow_le_pow_right₀ (le_max_left 1 R0) hp1)
        have hsum_le : ∑ i ∈ Finset.range (p.2 + 1),
            (p.2.choose i : ℝ) * ‖iteratedFDeriv ℝ i h0 u‖ *
              ‖iteratedFDeriv ℝ (p.2 - i) (fun y ↦ (𝓕 Φ) (ε • y)) u‖ ≤
            (2 : ℝ) ^ q_max * Mh₀ * MΦ := by
          have hterm : ∀ i ∈ Finset.range (p.2 + 1),
              (p.2.choose i : ℝ) * ‖iteratedFDeriv ℝ i h0 u‖ *
                ‖iteratedFDeriv ℝ (p.2 - i) (fun y ↦ (𝓕 Φ) (ε • y)) u‖ ≤
              (p.2.choose i : ℝ) * Mh₀ * MΦ := by
            intro i hi
            have hi_le : i ≤ p.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have h1 : ‖iteratedFDeriv ℝ i h0 u‖ ≤ Mh₀ :=
              (hMh ⟨i, Nat.lt_succ_of_le (hi_le.trans hp2)⟩ u hu).trans
                ((Finset.le_sup' Mh (Finset.mem_univ _)).trans (le_max_right _ _))
            have h2 : ‖iteratedFDeriv ℝ (p.2 - i) (fun y ↦ (𝓕 Φ) (ε • y)) u‖ ≤ MΦ := by
              let Lε : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
                ε • ContinuousLinearMap.id ℝ _
              let FΦ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) := 𝓕 Φ
              have hfun : (fun y : EuclideanSpace ℝ (Fin N) ↦ (𝓕 Φ) (ε • y)) =
                  (FΦ : _ → ℂ) ∘ Lε := rfl
              rw [hfun, Lε.iteratedFDeriv_comp_right (FΦ.smooth ⊤) u (by simp)]
              have hop := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
                (iteratedFDeriv ℝ (p.2 - i) FΦ (Lε u)) (fun _ ↦ Lε)
              have hLnorm : ‖Lε‖ ≤ 1 := by
                dsimp [Lε]
                refine (norm_smul_le ε _).trans ?_
                rw [Real.norm_eq_abs, abs_of_pos hε]
                have hid : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))‖ ≤ 1 :=
                  ContinuousLinearMap.norm_id_le
                nlinarith
              have hprod_le : (∏ _ : Fin (p.2 - i), ‖Lε‖) ≤ 1 := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                exact pow_le_one₀ (norm_nonneg Lε) hLnorm
              have hsem : ‖iteratedFDeriv ℝ (p.2 - i) FΦ (Lε u)‖ ≤
                  SchwartzMap.seminorm ℂ 0 (p.2 - i) FΦ := by
                simpa using SchwartzMap.le_seminorm ℂ 0 (p.2 - i) FΦ (Lε u)
              have hsemM : SchwartzMap.seminorm ℂ 0 (p.2 - i) FΦ ≤ MΦ :=
                Finset.le_sup' (fun j : Fin (q_max + 1) ↦ SchwartzMap.seminorm ℂ 0 j.1 (𝓕 Φ))
                  (Finset.mem_univ ⟨p.2 - i, Nat.lt_succ_of_le ((Nat.sub_le _ _).trans hp2)⟩)
              calc ‖(iteratedFDeriv ℝ (p.2 - i) FΦ (Lε u)).compContinuousLinearMap
                      (fun _ ↦ Lε)‖
                  ≤ ‖iteratedFDeriv ℝ (p.2 - i) FΦ (Lε u)‖ * ∏ _ : Fin (p.2 - i), ‖Lε‖ := hop
                _ ≤ ‖iteratedFDeriv ℝ (p.2 - i) FΦ (Lε u)‖ * 1 :=
                    mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
                _ ≤ MΦ := by linarith
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
              (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by positivity))
          refine (Finset.sum_le_sum hterm).trans ?_
          have hbin : (∑ i ∈ Finset.range (p.2 + 1), (p.2.choose i : ℝ) * Mh₀ * MΦ) =
              (2 : ℝ) ^ p.2 * Mh₀ * MΦ := by
            have h1 : (∑ i ∈ Finset.range (p.2 + 1), (p.2.choose i : ℝ)) = (2 : ℝ) ^ p.2 := by
              exact_mod_cast Nat.sum_range_choose p.2
            calc ∑ i ∈ Finset.range (p.2 + 1), (p.2.choose i : ℝ) * Mh₀ * MΦ
                = (∑ i ∈ Finset.range (p.2 + 1), (p.2.choose i : ℝ)) * (Mh₀ * MΦ) := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
              _ = (2 : ℝ) ^ p.2 * Mh₀ * MΦ := by rw [h1]; ring
          rw [hbin]
          have h2le : (2 : ℝ) ^ p.2 ≤ (2 : ℝ) ^ q_max := pow_le_pow_right₀ (by norm_num) hp2
          nlinarith [mul_nonneg (by positivity : 0 ≤ Mh₀) hMΦ_nn]
        calc ‖u‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 (fun y ↦ h0 y • (𝓕 Φ) (ε • y)) u‖
            ≤ R ^ k_max * ((2 : ℝ) ^ q_max * Mh₀ * MΦ) :=
              mul_le_mul huR (hsm.trans hsum_le) (norm_nonneg _) (by positivity)
          _ = R ^ k_max * (2 : ℝ) ^ q_max * Mh₀ * MΦ := by ring
      · have hev : (fun y ↦ h0 y • (𝓕 Φ) (ε • y)) =ᶠ[𝓝 u] 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hu] with y hy
          simp [hy]
        have h0' : iteratedFDeriv ℝ p.2 (fun y ↦ h0 y • (𝓕 Φ) (ε • y)) u = 0 := by
          rw [(hev.iteratedFDeriv ℝ p.2).eq_of_nhds]; simp
        change ‖u‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 (fun y ↦ h0 y • (𝓕 Φ) (ε • y)) u‖ ≤ _
        rw [h0', norm_zero, mul_zero]
        positivity
    obtain ⟨MG, hMG_nn, hMG⟩ := hG_bd
    let C_lo : ℝ := Cw * 2 * Kvol * (C0 + Cd + Cmd) * MG
    have hLo_bound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ‖horizPair w (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (bLo ε) (𝓕 Ψ))) 0‖ ≤ C_lo * ε := by
      intro ε hε hε1
      let G : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) :=
        ((2 * Real.pi * Complex.I) ^ (m + 1)) •
          (hh0_c.smul_right.toSchwartzMap
            (hh0_cd.smul (((𝓕 Φ).smooth ⊤).comp (contDiff_const_smul ε))))
      have hscale : ∀ x' : EuclideanSpace ℝ (Fin N),
          (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (bLo ε) (𝓕 Ψ))) x' =
            ((ε ^ (N + m + 1) : ℝ) : ℂ) * (𝓕⁻ G) (ε • x') := by
        intro x'
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
        have hfn : ∀ ξ : EuclideanSpace ℝ (Fin N),
            (SchwartzMap.smulLeftCLM ℂ (bLo ε) (𝓕 Ψ)) ξ =
              ((ε ^ (m + 1) : ℝ) : ℂ) * G (ε⁻¹ • ξ) := by
          intro ξ
          rw [SchwartzMap.smulLeftCLM_apply_apply (hbLo_temp ε hε.ne'),
            fourier_iteratedLineDerivSchwartz, hl, smul_apply,
            SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coordProd l)]
          have hcp : coordProd l ξ = ε ^ (m + 1) * coordProd l (ε⁻¹ • ξ) := by
            have h1 := coordProd_smul l ε (ε⁻¹ • ξ)
            rw [hl, smul_inv_smul₀ hε.ne'] at h1
            exact h1
          have hsm : ε • (ε⁻¹ • ξ) = ξ := smul_inv_smul₀ hε.ne' ξ
          have hGval : G (ε⁻¹ • ξ) = (2 * Real.pi * Complex.I) ^ (m + 1) *
              (((b (ε⁻¹ • ξ) * coordProd l (ε⁻¹ • ξ) : ℝ) : ℂ) * (𝓕 Φ) ξ) := by
            change ((2 * Real.pi * Complex.I) ^ (m + 1)) *
                ((b (ε⁻¹ • ξ) * coordProd l (ε⁻¹ • ξ)) • (𝓕 Φ) (ε • (ε⁻¹ • ξ))) = _
            rw [hsm, Complex.real_smul]
          rw [hGval, hcp]
          simp only [bLo, Complex.real_smul, smul_eq_mul]
          push_cast; ring
        simp_rw [hfn]
        have hpull : (fun ξ : EuclideanSpace ℝ (Fin N) ↦
            Real.fourierChar (inner ℝ ξ x') • (((ε ^ (m + 1) : ℝ) : ℂ) * G (ε⁻¹ • ξ))) =
            fun ξ ↦ ((ε ^ (m + 1) : ℝ) : ℂ) *
              (Real.fourierChar (inner ℝ ξ x') • G (ε⁻¹ • ξ)) := by
          ext ξ; simp only [Circle.smul_def, smul_eq_mul]; ring
        rw [hpull, integral_const_mul, fourierInv_comp_inv_smul hε x']
        rw [show N + m + 1 = (m + 1) + N by omega, pow_add]
        push_cast; ring
      have h1 : ‖horizPair w (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (bLo ε) (𝓕 Ψ))) 0‖ ≤
          ∫ x', ‖(w (splitVec x' 0) : ℂ) *
            (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (bLo ε) (𝓕 Ψ))) x'‖ :=
        norm_integral_le_integral_norm _
      have hdom_int : Integrable (fun x' : EuclideanSpace ℝ (Fin N) ↦
          (ε ^ (N + 1) * Cw) * ((1 + ‖ε • x'‖ ^ m) * ‖(𝓕⁻ G) (ε • x')‖)) volume := by
        have hbase : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
            (1 + ‖y‖ ^ m) * ‖(𝓕⁻ G) y‖) volume := by
          have hfn : (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖y‖ ^ m) * ‖(𝓕⁻ G) y‖) =
              fun y ↦ ‖(𝓕⁻ G) y‖ + ‖y‖ ^ m * ‖(𝓕⁻ G) y‖ := by ext y; ring
          rw [hfn]
          exact (𝓕⁻ G).integrable.norm.add ((𝓕⁻ G).integrable_pow_mul volume m)
        exact (hbase.comp_smul hε.ne').const_mul _
      have h2 : (∫ x', ‖(w (splitVec x' 0) : ℂ) *
            (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (bLo ε) (𝓕 Ψ))) x'‖) ≤
          ∫ x', (ε ^ (N + 1) * Cw) * ((1 + ‖ε • x'‖ ^ m) * ‖(𝓕⁻ G) (ε • x')‖) := by
        refine integral_mono
          (integrable_w_mul_schwartz hw_cont ⟨Cw, hCw, hw_bd⟩ _ 0).norm hdom_int fun x' ↦ ?_
        rw [hscale x', ← thinEmbed_def, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hε _)]
        have hw0 : |w (thinEmbed x')| ≤ Cw * (1 + ‖x'‖ ^ m) := by
          simpa [norm_thinEmbed] using hw_bd (thinEmbed x')
        have hpow_le : ε ^ m * (1 + ‖x'‖ ^ m) ≤ 1 + ‖ε • x'‖ ^ m := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε, mul_pow]
          have hεm : ε ^ m ≤ 1 := pow_le_one₀ hε.le hε1
          linarith
        have hε_split : ε ^ (N + m + 1) = ε ^ (N + 1) * ε ^ m := by
          rw [show N + m + 1 = (N + 1) + m by omega, pow_add]
        rw [hε_split]
        have hnn1 : 0 ≤ ε ^ (N + 1) * Cw := by positivity
        have hnn2 : 0 ≤ ‖(𝓕⁻ G) (ε • x')‖ := norm_nonneg _
        calc |w (thinEmbed x')| * (ε ^ (N + 1) * ε ^ m * ‖(𝓕⁻ G) (ε • x')‖)
            ≤ (Cw * (1 + ‖x'‖ ^ m)) * (ε ^ (N + 1) * ε ^ m * ‖(𝓕⁻ G) (ε • x')‖) :=
              mul_le_mul_of_nonneg_right hw0 (by positivity)
          _ = (ε ^ (N + 1) * Cw) * (ε ^ m * (1 + ‖x'‖ ^ m)) * ‖(𝓕⁻ G) (ε • x')‖ := by ring
          _ ≤ (ε ^ (N + 1) * Cw) * (1 + ‖ε • x'‖ ^ m) * ‖(𝓕⁻ G) (ε • x')‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hnn1) hnn2
          _ = (ε ^ (N + 1) * Cw) * ((1 + ‖ε • x'‖ ^ m) * ‖(𝓕⁻ G) (ε • x')‖) := by ring
      have h3 : (∫ x', (ε ^ (N + 1) * Cw) * ((1 + ‖ε • x'‖ ^ m) * ‖(𝓕⁻ G) (ε • x')‖)) =
          ε * Cw * ∫ y, (1 + ‖y‖ ^ m) * ‖(𝓕⁻ G) y‖ := by
        have hchg := Measure.integral_comp_smul_of_nonneg volume
          (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖y‖ ^ m) * ‖(𝓕⁻ G) y‖) ε (hR := hε.le)
        rw [integral_const_mul, hchg, finrank_euclideanSpace_fin, smul_eq_mul]
        have hne : ε ^ N ≠ 0 := pow_ne_zero N hε.ne'
        rw [pow_succ]
        field_simp [hne]
      have h4 : (∫ y, (1 + ‖y‖ ^ m) * ‖(𝓕⁻ G) y‖) ≤ 2 * Kvol * (C0 + Cd + Cmd) * MG := by
        let F : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) := 𝓕⁻ G
        have hsplit : (∫ y : EuclideanSpace ℝ (Fin N), (1 + ‖y‖ ^ m) * ‖F y‖) =
            (∫ y, ‖y‖ ^ 0 * ‖iteratedFDeriv ℝ 0 F y‖) +
            (∫ y, ‖y‖ ^ m * ‖iteratedFDeriv ℝ 0 F y‖) := by
          rw [← integral_add (F.integrable_pow_mul_iteratedFDeriv volume 0 0)
            (F.integrable_pow_mul_iteratedFDeriv volume m 0)]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero]; ring
        change (∫ y : EuclideanSpace ℝ (Fin N), (1 + ‖y‖ ^ m) * ‖F y‖) ≤ _
        rw [hsplit]
        have hI0 := F.integral_pow_mul_iteratedFDeriv_le ℂ volume 0 0
        have hIm := F.integral_pow_mul_iteratedFDeriv_le ℂ volume m 0
        simp only [zero_add] at hI0
        have hle0 : S0.sup (schwartzSeminormFamily ℂ _ ℂ) G ≤
            S.sup (schwartzSeminormFamily ℂ _ ℂ) G :=
          Seminorm.le_def.mp (Finset.sup_mono (by intro x hx; simp [S, hx])) G
        have hled : Sd.sup (schwartzSeminormFamily ℂ _ ℂ) G ≤
            S.sup (schwartzSeminormFamily ℂ _ ℂ) G :=
          Seminorm.le_def.mp (Finset.sup_mono (by intro x hx; simp [S, hx])) G
        have hlemd : Smd.sup (schwartzSeminormFamily ℂ _ ℂ) G ≤
            S.sup (schwartzSeminormFamily ℂ _ ℂ) G :=
          Seminorm.le_def.mp (Finset.sup_mono (by intro x hx; simp [S, hx])) G
        have hS_le : S.sup (schwartzSeminormFamily ℂ _ ℂ) G ≤ MG := hMG ε hε hε1
        have hsem_sum : SchwartzMap.seminorm ℂ 0 0 (𝓕⁻ G) + SchwartzMap.seminorm ℂ d 0 (𝓕⁻ G) +
            (SchwartzMap.seminorm ℂ 0 0 (𝓕⁻ G) + SchwartzMap.seminorm ℂ (m + d) 0 (𝓕⁻ G)) ≤
            2 * ((C0 + Cd + Cmd) * MG) := by
          have ha0 := (hb0 G).trans (mul_le_mul_of_nonneg_left (hle0.trans hS_le) hC0)
          have had := (hbd' G).trans (mul_le_mul_of_nonneg_left (hled.trans hS_le) hCd)
          have hamd := (hbmd G).trans (mul_le_mul_of_nonneg_left (hlemd.trans hS_le) hCmd)
          linarith [mul_nonneg hCd hMG_nn, mul_nonneg hCmd hMG_nn]
        have hadd := add_le_add hI0 hIm
        refine hadd.trans ?_
        have heq_fac : Kvol * (SchwartzMap.seminorm ℂ 0 0 (𝓕⁻ G) +
            SchwartzMap.seminorm ℂ d 0 (𝓕⁻ G)) +
            Kvol * (SchwartzMap.seminorm ℂ 0 0 (𝓕⁻ G) +
            SchwartzMap.seminorm ℂ (m + d) 0 (𝓕⁻ G)) =
            Kvol * (SchwartzMap.seminorm ℂ 0 0 (𝓕⁻ G) + SchwartzMap.seminorm ℂ d 0 (𝓕⁻ G) +
              (SchwartzMap.seminorm ℂ 0 0 (𝓕⁻ G) + SchwartzMap.seminorm ℂ (m + d) 0 (𝓕⁻ G))) := by
          ring
        rw [heq_fac]
        calc Kvol * (SchwartzMap.seminorm ℂ 0 0 (𝓕⁻ G) + SchwartzMap.seminorm ℂ d 0 (𝓕⁻ G) +
              (SchwartzMap.seminorm ℂ 0 0 (𝓕⁻ G) + SchwartzMap.seminorm ℂ (m + d) 0 (𝓕⁻ G)))
            ≤ Kvol * (2 * ((C0 + Cd + Cmd) * MG)) := mul_le_mul_of_nonneg_left hsem_sum hKvol_nn
          _ = 2 * Kvol * (C0 + Cd + Cmd) * MG := by ring
      refine (h1.trans h2).trans ?_
      rw [h3]
      calc ε * Cw * ∫ y, (1 + ‖y‖ ^ m) * ‖(𝓕⁻ G) y‖
          ≤ ε * Cw * (2 * Kvol * (C0 + Cd + Cmd) * MG) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = C_lo * ε := by dsimp [C_lo]; ring
    have hlim : Tendsto (fun ε : ℝ ↦ C_lo * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using
        ((tendsto_id : Tendsto (fun ε : ℝ ↦ ε) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds).const_mul
          C_lo
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact hLo_bound ε hε.1 hε.2.le
  have hsum_tend : Tendsto (fun ε : ℝ ↦
      horizPair w (𝓕⁻ (𝓕 Ψ - SchwartzMap.smulLeftCLM ℂ (bHi ε) (𝓕 Ψ))) 0 +
      horizPair w (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (bLo ε) (𝓕 Ψ))) 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 + 0)) := hHi_tend.add hLo_tend
  have hev_eq : (fun _ : ℝ ↦ horizPair w Ψ 0) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ horizPair w (𝓕⁻ (𝓕 Ψ - SchwartzMap.smulLeftCLM ℂ (bHi ε) (𝓕 Ψ))) 0 +
        horizPair w (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (bLo ε) (𝓕 Ψ))) 0 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    exact hdecomp ε hε.1 hε.2.le
  have hconst_tend : Tendsto (fun _ : ℝ ↦ horizPair w Ψ 0) (𝓝[>] (0 : ℝ)) (𝓝 (0 + 0)) :=
    hsum_tend.congr' hev_eq.symm
  simpa using tendsto_nhds_unique tendsto_const_nhds hconst_tend

private lemma eq_zero_of_isDistributionalLaHarmonic_of_thinEmbed_eq_zero {m : ℕ} {a : ℝ}
    (ha_gt : -1 < a) (ha_lt : a < 1) {w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hw_cont : Continuous w) (hw_even : IsVerticallyEven w)
    (hw_grow : HasGrowthOfOrder m w) (hw_harm : IsNeumannDistributionalLaHarmonic a Set.univ w)
    (hw0 : ∀ x' : EuclideanSpace ℝ (Fin N), w (thinEmbed x') = 0) :
    ∀ x : EuclideanSpace ℝ (Fin (N + 1)), w x = 0 := by
  have hpair0 : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ), horizPair w ψ 0 = 0 := fun ψ ↦ by
    change (∫ x', (w (splitVec x' 0) : ℂ) * ψ x') = 0
    simp only [← thinEmbed_def, hw0, Complex.ofReal_zero, zero_mul, integral_zero]
  have hpair_compact : ∀ t : ℝ, ∀ η : 𝓢(EuclideanSpace ℝ (Fin N), ℂ),
      HasCompactSupport (η : _ → ℂ) → horizPair w (𝓕⁻ η) t = 0 := fun t η hη ↦ by
    rw [horizPair_fourierInv_eq_besselSeries ha_gt ha_lt hw_cont hw_even hw_grow hw_harm η hη t]
    exact hpair0 _
  have hpair_all : ∀ t : ℝ, ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ), horizPair w ψ t = 0 := by
    intro t ψ
    let finvCLM : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin N), ℂ) :=
      FourierTransform.fourierInvCLM ℂ 𝓢(EuclideanSpace ℝ (Fin N), ℂ)
    let L : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) →L[ℂ] ℂ :=
      (horizPairCLM hw_cont hw_grow t).comp finvCLM
    have hL0 : ∀ η : 𝓢(EuclideanSpace ℝ (Fin N), ℂ), L η = 0 := fun η ↦
      congrFun (L.continuous.ext_on SchwartzMap.dense_hasCompactSupport continuous_const
        fun f hf ↦ by
          change horizPairCLM hw_cont hw_grow t (𝓕⁻ f) = 0
          rw [horizPairCLM_apply]
          exact hpair_compact t f hf) η
    have h := hL0 (𝓕 ψ)
    simpa [L, finvCLM, horizPairCLM_apply, FourierTransform.fourierInv_fourier_eq] using h
  have hslice_zero : ∀ t : ℝ, ∀ x' : EuclideanSpace ℝ (Fin N), w (splitVec x' t) = 0 := by
    intro t
    have hcont_t : Continuous (fun x' : EuclideanSpace ℝ (Fin N) ↦ w (splitVec x' t)) :=
      hw_cont.comp (continuous_splitVec.comp (continuous_id.prodMk continuous_const))
    have hae : (fun x' : EuclideanSpace ℝ (Fin N) ↦ w (splitVec x' t)) =ᵐ[volume] 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hcont_t.locallyIntegrable (μ := volume)) fun φ hφ_cd hφ_c ↦ ?_
      let Φ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) :=
        (hφ_c.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ_cd)
      have hre := (horizPair_re_im hw_cont hw_grow Φ t).1
      rw [hpair_all t Φ, Complex.zero_re] at hre
      have hfn : (fun x' ↦ φ x' • w (splitVec x' t)) =
          fun x' ↦ w (splitVec x' t) * (Φ x').re := by
        ext x'
        change φ x' * w (splitVec x' t) = w (splitVec x' t) * ((φ x' : ℂ)).re
        rw [Complex.ofReal_re, mul_comm]
      rw [hfn]
      exact hre.symm
    exact fun x' ↦ congrFun ((hcont_t.ae_eq_iff_eq volume continuous_const).mp hae) x'
  intro x
  rw [← splitVec_horizontalProj_verticalCoord x]
  exact hslice_zero (verticalCoord x) (horizontalProj x)

/-- **Weighted Liouville theorem for vertically even entire `L_a`-harmonic functions**
(Caffarelli–Salsa–Silvestre 2008, *Invent. Math.* **171**, no. 2, 425–461, Lemma 2.7,
DOI: `10.1007/s00222-007-0086-6`; Fabes–Kenig–Serapioni 1982, *Comm. Partial Differential
Equations* **7**, no. 1, 77–116, §2, DOI: `10.1080/03605308208820218`): for `-1 < a < 1` and
arbitrary `N : ℕ`, every continuous vertically even function `w : ℝ^{N+1} → ℝ` of at most
polynomial growth that is globally Neumann-tested distributionally `L_a`-harmonic on `ℝ^{N+1}` is
the evaluation of a multivariate polynomial `p ∈ ℝ[x_1, …, x_{N+1}]`. -/
theorem exists_poly_of_isDistributionalLaHarmonic_of_growth {N : ℕ} {a : ℝ}
    (ha_gt : -1 < a) (ha_lt : a < 1) {w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hw_cont : Continuous w) (hw_even : IsVerticallyEven w)
    (hw_growth : HasAtMostPolynomialGrowth w)
    (hw_harm : IsNeumannDistributionalLaHarmonic a Set.univ w) :
    ∃ p : MvPolynomial (Fin (N + 1)) ℝ, w = evalEuclidean p := by
  obtain ⟨m, hw_grow⟩ := hw_growth
  obtain ⟨q, _, hq_eq⟩ := exists_poly_of_integral_iteratedPartialDeriv_eq_zero (m := m)
    (hw_cont.comp continuous_thinEmbed) fun φ hφ_cd hφ_c l hl ↦
      integral_thinEmbed_iteratedPartialDeriv_eq_zero ha_gt ha_lt hw_cont hw_even hw_grow hw_harm
        hφ_cd hφ_c hl
  let p : MvPolynomial (Fin (N + 1)) ℝ := laHarmonicExt a q
  have hp_even_poly : IsVerticallyEvenPoly p := isVerticallyEvenPoly_laHarmonicExt a q
  have hp_even : IsVerticallyEven (evalEuclidean p) :=
    (isVerticallyEven_evalEuclidean_iff p).mpr hp_even_poly
  have hp_harm : IsNeumannDistributionalLaHarmonic a Set.univ (evalEuclidean p) :=
    (isDistributionalLaHarmonic_evalEuclidean_iff ha_gt hp_even_poly).mpr
      (laPolyOp_laHarmonicExt ha_gt q)
  have hp_thin : ∀ x' : EuclideanSpace ℝ (Fin N), evalEuclidean p (thinEmbed x') =
      evalEuclidean q x' := fun x' ↦ by
    rw [← evalEuclidean_restrictHorizontalPoly_eq_thinEmbed p x',
      restrictHorizontalPoly_laHarmonicExt a q]
  let w' : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun x ↦ w x - evalEuclidean p x
  have hw'_cont : Continuous w' := hw_cont.sub (continuous_evalEuclidean p)
  have hw'_even : IsVerticallyEven w' := fun x ↦ by
    dsimp [w']; rw [hw_even x, hp_even x]
  have hw'_harm : IsNeumannDistributionalLaHarmonic a Set.univ w' := hw_harm.sub hp_harm
  have hw'_grow : HasAtMostPolynomialGrowth w' :=
    hw_grow.hasAtMostPolynomialGrowth.sub (hasAtMostPolynomialGrowth_evalEuclidean p)
  obtain ⟨m', hm'⟩ := hw'_grow
  have hw'_zero : ∀ x, w' x = 0 :=
    eq_zero_of_isDistributionalLaHarmonic_of_thinEmbed_eq_zero ha_gt ha_lt hw'_cont hw'_even
      hm' hw'_harm fun x' ↦ by
        have hwx := hq_eq x'
        dsimp only [Function.comp_apply] at hwx
        dsimp [w']; rw [hwx, hp_thin x', sub_self]
  exact ⟨p, funext fun x ↦ sub_eq_zero.mp (hw'_zero x)⟩

end WeightedLiouvilleProof

end

end PaperLib.Analysis.PDE.CaffarelliSilvestre
