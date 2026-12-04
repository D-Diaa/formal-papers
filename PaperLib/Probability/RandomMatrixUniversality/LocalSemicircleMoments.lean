module

public import PaperLib.Probability.RandomMatrixUniversality.EntryResidualBounds
import PaperLib.Probability.RandomMatrixUniversality.EntryResidualGood

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Entrywise High-Moment Local Semicircle Bounds

Under standard Lean axioms, entrywise `2p`-th moment estimate for the self-consistent resolvent
residual
`R_{ab} = (z + m_N) G_{ab} + δ_{ab}` of an interpolated complex Hermitian Wigner--GUE matrix
`M(θ) = cos θ • A + sin θ • G`, via the master Stein--Cumulant expansion of order `L = 4 p + 4`
with pointwise Young absorption (`pow_sub_mul_pow_le`, zero `rpow` / Hölder boilerplate).
-/

public section
noncomputable section

open Complex Finset Filter MeasureTheory Set Topology TauCeti.Probability
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator Nat NNReal

/-- Real normed algebra structure on complex square matrices via the `L^2` operator norm. -/
local instance instNormedAlgebraRealMatrixComplexLSM (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

namespace ProbabilityTheory

section EntryMomTheorem

private lemma entryMom_absorb {p : ℕ} {c₂ U Ψ BAD P_bad : ℝ} {μ : ℕ → ℝ}
    (hc₂ : 0 ≤ c₂) (hμ : ∀ r, 0 ≤ μ r) (hBAD : 0 ≤ BAD) (hP : 0 ≤ P_bad)
    (hcomb :
      let L : ℕ := 4 * p + 4
      let W : ℝ := entryMomWeight p c₂ μ
      let δ : ℝ := (2 * W)⁻¹
      let H : ℝ := δ * U + (δ⁻¹ * Ψ) ^ (2 * p)
      let C_rem : ℝ := (2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 2 ^ (2 * p) * 8 ^ (2 * p) *
        4 ^ (6 * p + 4)
      let K_bad_rem : ℝ := (2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 2 ^ (4 * p) * BAD
      U ≤ W * H + 3 * C_rem * cumulantRemConst L μ * Ψ ^ (2 * p) +
        (3 * K_bad_rem * cumulantRemConst L μ +
         (2 + c₂) * (2 ^ (2 * p) + (2 * p : ℝ) * 2 ^ (4 * p + 1)) * BAD +
         3 * 2 ^ (4 * p) *
           (∑ ℓ ∈ Finset.Ico 2 L, momentCumulantBound μ (ℓ + 1) * (8 * p : ℝ) ^ ℓ) * BAD) *
          P_bad) :
    U ≤ entryMomConst p c₂ μ * Ψ ^ (2 * p) + entryMomConst p c₂ μ * BAD * P_bad := by
  dsimp only at hcomb
  set L : ℕ := 4 * p + 4
  set W : ℝ := entryMomWeight p c₂ μ
  set C_rem : ℝ := (2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 2 ^ (2 * p) * 8 ^ (2 * p) *
    4 ^ (6 * p + 4)
  set K_bad_rem : ℝ := (2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 2 ^ (4 * p) * BAD
  set S_cum : ℝ := ∑ ℓ ∈ Finset.Ico 2 L, momentCumulantBound μ (ℓ + 1) * (8 * p : ℝ) ^ ℓ
  have hW1 : 1 ≤ W := one_le_entryMomWeight p hc₂ hμ
  have hWne : W ≠ 0 := by linarith
  have hWH : W * ((2 * W)⁻¹ * U + ((2 * W)⁻¹⁻¹ * Ψ) ^ (2 * p)) =
      (1 / 2) * U + W * (2 * W) ^ (2 * p) * Ψ ^ (2 * p) := by
    rw [inv_inv, mul_pow, mul_add]
    field_simp [hWne]
  have hKbr_le : K_bad_rem ≤ C_rem * BAD := by
    have hpow : (2 : ℝ) ^ (4 * p) ≤ 2 ^ (2 * p) * 8 ^ (2 * p) * 4 ^ (6 * p + 4) := by
      have h1 : (2 : ℝ) ^ (4 * p) = 2 ^ (2 * p) * 2 ^ (2 * p) := by
        rw [← pow_add]; congr 1; omega
      have h2 : (2 : ℝ) ^ (2 * p) ≤ 8 ^ (2 * p) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have h3 : (1 : ℝ) ≤ 4 ^ (6 * p + 4) := one_le_pow₀ (by norm_num)
      calc (2 : ℝ) ^ (4 * p) = 2 ^ (2 * p) * 2 ^ (2 * p) * 1 := by rw [h1, mul_one]
        _ ≤ 2 ^ (2 * p) * 8 ^ (2 * p) * 4 ^ (6 * p + 4) := by gcongr
    calc K_bad_rem
        = ((2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L) * 2 ^ (4 * p) * BAD := by
            dsimp only [K_bad_rem]
      _ ≤ ((2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L) *
            (2 ^ (2 * p) * 8 ^ (2 * p) * 4 ^ (6 * p + 4)) * BAD := by gcongr
      _ = C_rem * BAD := by dsimp only [C_rem]; ring
  have hC_half : entryMomConst p c₂ μ / 2 =
      W * (2 * W) ^ (2 * p) + 3 * C_rem * cumulantRemConst L μ +
      2 ^ (4 * p + 2) * (1 + (2 * p : ℝ)) * (1 + c₂) + 3 * 2 ^ (4 * p) * S_cum := by
    rw [entryMomConst_def]; dsimp only [W, L, C_rem, S_cum]; ring
  have hcr_nn : 0 ≤ cumulantRemConst L μ := cumulantRemConst_nonneg L hμ
  have h2p_le : (2 + c₂) * (2 ^ (2 * p) + (2 * p : ℝ) * 2 ^ (4 * p + 1)) ≤
      2 ^ (4 * p + 2) * (1 + (2 * p : ℝ)) * (1 + c₂) := by
    have h2a : (2 : ℝ) ^ (2 * p) ≤ 2 ^ (4 * p + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2c : 2 + c₂ ≤ 2 * (1 + c₂) := by linarith
    have h4p2 : (2 : ℝ) ^ (4 * p + 2) = 2 * 2 ^ (4 * p + 1) := by rw [pow_succ']
    calc (2 + c₂) * (2 ^ (2 * p) + (2 * p : ℝ) * 2 ^ (4 * p + 1))
        ≤ (2 * (1 + c₂)) * (2 ^ (4 * p + 1) + (2 * p : ℝ) * 2 ^ (4 * p + 1)) := by gcongr
      _ = (2 * 2 ^ (4 * p + 1)) * (1 + (2 * p : ℝ)) * (1 + c₂) := by ring
      _ = 2 ^ (4 * p + 2) * (1 + (2 * p : ℝ)) * (1 + c₂) := by rw [← h4p2]
  have h3K : 3 * K_bad_rem * cumulantRemConst L μ ≤ 3 * C_rem * cumulantRemConst L μ * BAD := by
    calc 3 * K_bad_rem * cumulantRemConst L μ
        ≤ 3 * (C_rem * BAD) * cumulantRemConst L μ := by gcongr
      _ = 3 * C_rem * cumulantRemConst L μ * BAD := by ring
  have hbad_coeff :
      3 * K_bad_rem * cumulantRemConst L μ +
        (2 + c₂) * (2 ^ (2 * p) + (2 * p : ℝ) * 2 ^ (4 * p + 1)) * BAD +
        3 * 2 ^ (4 * p) * S_cum * BAD ≤ (entryMomConst p c₂ μ / 2) * BAD := by
    rw [hC_half]
    have hW_nn : 0 ≤ W * (2 * W) ^ (2 * p) * BAD := by positivity
    nlinarith [h3K, h2p_le, hBAD, hW_nn]
  have hS_nn : 0 ≤ S_cum := Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg
    (momentCumulantBound_nonneg (L := ℓ + 1) (fun r _ ↦ hμ r) le_rfl) (by positivity)
  have hgood_coeff : W * (2 * W) ^ (2 * p) + 3 * C_rem * cumulantRemConst L μ ≤
      entryMomConst p c₂ μ / 2 := by
    rw [hC_half]
    linarith [show 0 ≤ 2 ^ (4 * p + 2) * (1 + (2 * p : ℝ)) * (1 + c₂) by positivity,
      show 0 ≤ 3 * 2 ^ (4 * p) * S_cum by positivity]
  have hΨp_nn : 0 ≤ Ψ ^ (2 * p) := (even_two_mul p).pow_nonneg Ψ
  have hfinal : U ≤ (1 / 2) * U + (entryMomConst p c₂ μ / 2) * Ψ ^ (2 * p) +
      (entryMomConst p c₂ μ / 2) * BAD * P_bad :=
    calc U ≤ W * ((2 * W)⁻¹ * U + ((2 * W)⁻¹⁻¹ * Ψ) ^ (2 * p)) +
            3 * C_rem * cumulantRemConst L μ * Ψ ^ (2 * p) +
            (3 * K_bad_rem * cumulantRemConst L μ +
              (2 + c₂) * (2 ^ (2 * p) + (2 * p : ℝ) * 2 ^ (4 * p + 1)) * BAD +
              3 * 2 ^ (4 * p) * S_cum * BAD) * P_bad := hcomb
      _ = (1 / 2) * U + (W * (2 * W) ^ (2 * p) + 3 * C_rem * cumulantRemConst L μ) * Ψ ^ (2 * p) +
            (3 * K_bad_rem * cumulantRemConst L μ +
              (2 + c₂) * (2 ^ (2 * p) + (2 * p : ℝ) * 2 ^ (4 * p + 1)) * BAD +
              3 * 2 ^ (4 * p) * S_cum * BAD) * P_bad := by rw [hWH]; ring
      _ ≤ (1 / 2) * U + (entryMomConst p c₂ μ / 2) * Ψ ^ (2 * p) +
            (entryMomConst p c₂ μ / 2) * BAD * P_bad := by gcongr
  linarith

private lemma entryMom_piece5_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → Matrix (Fin N) (Fin N) ℂ} {M : Ω → Matrix (Fin N) (Fin N) ℂ}
    {θ : ℝ} {μ : ℕ → ℝ} (hμ_nn : ∀ r, 0 ≤ μ r)
    (hA_re_mom : ∀ r (i j : Fin N), ∫ ω, |Real.sqrt N * (A ω i j).re| ^ r ∂P ≤ μ r)
    (hA_im_mom : ∀ r (i j : Fin N), ∫ ω, |Real.sqrt N * (A ω i j).im| ^ r ∂P ≤ μ r)
    (hM_herm : ∀ ω, (M ω).IsHermitian) (hM_meas : Measurable M)
    (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im)
    {M0 I0 Cz δ : ℝ} (hM0 : 1 ≤ M0) (hI0 : 0 ≤ I0) (hCz1 : 1 ≤ Cz) (hM0_sq : M0 ≤ Real.sqrt N)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {E_good : Set Ω} (hE_meas : MeasurableSet E_good)
    (hE_G : ∀ ω ∈ E_good, ∀ u v, ‖(M ω - z • 1)⁻¹ u v‖ ≤ M0)
    (hE_I : ∀ ω ∈ E_good, ∀ u, ((M ω - z • 1)⁻¹ u u).im ≤ I0)
    (hE_Cz : ∀ ω ∈ E_good, ‖z + normTrace (M ω) z‖ ≤ Cz)
    {p : ℕ} (hp : 1 ≤ p) (a b : Fin N)
    (hR_int : Integrable (fun ω ↦ ‖entryResidual (M ω) z a b‖ ^ (2 * p)) P) :
    let L : ℕ := 4 * p + 4
    let Ψ : ℝ := entryMomScale N z.im M0 I0 Cz
    let H : ℝ := δ * (∫ ω, ‖entryResidual (M ω) z a b‖ ^ (2 * p) ∂P) + (δ⁻¹ * Ψ) ^ (2 * p)
    let BAD : ℝ := (‖z‖ + max 1 z.im⁻¹) ^ (2 * p) * (max 1 z.im⁻¹) ^ (6 * p + 4)
    ‖∑ k ∈ Finset.univ.erase a,
        ∑ ℓ ∈ Finset.Ico 2 L,
          ((((Real.cos θ) ^ (ℓ + 1) *
              momentCumulant (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P) (ℓ + 1) /
                (ℓ.factorial : ℝ) : ℝ) : ℂ) *
              ∫ ω, iteratedDeriv ℓ
                (fun t : ℝ ↦ resMulQ z a b k p (M ω + t • Matrix.symmElementary a k)) 0 ∂P +
            Complex.I * (((Real.cos θ) ^ (ℓ + 1) *
              momentCumulant (fun r ↦ ∫ ω, (A ω a k).im ^ r ∂P) (ℓ + 1) /
                (ℓ.factorial : ℝ) : ℝ) : ℂ) *
              ∫ ω, iteratedDeriv ℓ
                (fun t : ℝ ↦ resMulQ z a b k p
                  (M ω + t • Matrix.skewHermitianElementary a k)) 0 ∂P)‖ ≤
      2 * (∑ ℓ ∈ Finset.Ico 2 L, momentCumulantBound μ (ℓ + 1) * (8 * p : ℝ) ^ ℓ) * H +
      2 * 2 ^ (4 * p) *
        (∑ ℓ ∈ Finset.Ico 2 L, momentCumulantBound μ (ℓ + 1) * (8 * p : ℝ) ^ ℓ) *
        BAD * P.real E_goodᶜ := by
  dsimp only
  set L : ℕ := 4 * p + 4
  set Ψ : ℝ := entryMomScale N z.im M0 I0 Cz
  set U : ℝ := ∫ ω, ‖entryResidual (M ω) z a b‖ ^ (2 * p) ∂P
  set H : ℝ := δ * U + (δ⁻¹ * Ψ) ^ (2 * p)
  set BAD : ℝ := (‖z‖ + max 1 z.im⁻¹) ^ (2 * p) * (max 1 z.im⁻¹) ^ (6 * p + 4)
  have hΨ_nn : 0 ≤ Ψ := entryMomScale_nonneg N (by linarith) (by linarith)
  have hBAD_nn : 0 ≤ BAD := by positivity
  have hH_int : Integrable (fun ω ↦ δ * ‖entryResidual (M ω) z a b‖ ^ (2 * p) +
      (δ⁻¹ * Ψ) ^ (2 * p)) P := (hR_int.const_mul δ).add (integrable_const _)
  have hH_val : ∫ ω, (δ * ‖entryResidual (M ω) z a b‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) ∂P = H := by
    rw [integral_add (hR_int.const_mul δ) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hH_nn (ω : Ω) : 0 ≤ δ * ‖entryResidual (M ω) z a b‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p) := by
    positivity
  let term (ℓ : ℕ) (k : Fin N) : ℂ :=
    (((Real.cos θ) ^ (ℓ + 1) *
        momentCumulant (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P) (ℓ + 1) / (ℓ.factorial : ℝ) : ℝ) : ℂ) *
        ∫ ω, iteratedDeriv ℓ
          (fun t : ℝ ↦ resMulQ z a b k p (M ω + t • Matrix.symmElementary a k)) 0 ∂P +
      Complex.I * (((Real.cos θ) ^ (ℓ + 1) *
        momentCumulant (fun r ↦ ∫ ω, (A ω a k).im ^ r ∂P) (ℓ + 1) / (ℓ.factorial : ℝ) : ℝ) : ℂ) *
        ∫ ω, iteratedDeriv ℓ
          (fun t : ℝ ↦ resMulQ z a b k p
            (M ω + t • Matrix.skewHermitianElementary a k)) 0 ∂P
  have hswap : ∑ k ∈ Finset.univ.erase a, ∑ ℓ ∈ Finset.Ico 2 L, term ℓ k =
      ∑ ℓ ∈ Finset.Ico 2 L, ∑ k ∈ Finset.univ.erase a, term ℓ k := Finset.sum_comm
  change ‖∑ k ∈ Finset.univ.erase a, ∑ ℓ ∈ Finset.Ico 2 L, term ℓ k‖ ≤ _
  rw [hswap]
  have hℓ_dir (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Ico 2 L) (B : Fin N → Matrix (Fin N) (Fin N) ℂ)
      (hB : ∀ k, k ≠ a →
        B k = Matrix.symmElementary a k ∨ B k = Matrix.skewHermitianElementary a k) :
      ∑ k ∈ Finset.univ.erase a,
          ‖∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ resMulQ z a b k p (M ω + t • B k)) 0 ∂P‖ *
            (Real.sqrt N)⁻¹ ^ (ℓ + 1) ≤
        (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * H +
        (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * 2 ^ (4 * p) * BAD * P.real E_goodᶜ := by
    have hℓ2 : 2 ≤ ℓ := (Finset.mem_Ico.mp hℓ).1
    have hℓL : ℓ ≤ L := (Finset.mem_Ico.mp hℓ).2.le
    have hint_k (k : Fin N) (hk : k ∈ Finset.univ.erase a) :
        Integrable (fun ω ↦
          ‖iteratedDeriv ℓ (fun t : ℝ ↦ resMulQ z a b k p (M ω + t • B k)) 0‖) P := by
      have hk' := Finset.ne_of_mem_erase hk
      have hBh := elem_isHermitian (hB k hk')
      obtain ⟨K, hK⟩ := exists_bound_iteratedDeriv_resMulQ hN hz a b k hp (B k) hBh ℓ
      have hcont := continuous_iteratedDeriv_resMulQ_zero hBh hz.ne' a b k hp ℓ
      have heq : (fun ω ↦ iteratedDeriv ℓ (fun t : ℝ ↦ resMulQ z a b k p (M ω + t • B k)) 0) =
          (fun Y ↦ iteratedDeriv ℓ
            (fun t : ℝ ↦ resMulQ z a b k p (hermPart Y + t • B k)) 0) ∘ M :=
        funext fun ω ↦ by simp [hermPart_eq_self (hM_herm ω)]
      refine (integrable_const K).mono' (continuous_norm.measurable.comp
        (heq ▸ hcont.measurable.comp hM_meas)).aestronglyMeasurable (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          simpa [hermPart_eq_self (hM_herm ω)] using hK (M ω) 0)
    have h1 : ∑ k ∈ Finset.univ.erase a,
          ‖∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ resMulQ z a b k p (M ω + t • B k)) 0 ∂P‖ *
            (Real.sqrt N)⁻¹ ^ (ℓ + 1) ≤
        ∫ ω, (∑ k ∈ Finset.univ.erase a,
          ‖iteratedDeriv ℓ (fun t : ℝ ↦ resMulQ z a b k p (M ω + t • B k)) 0‖) *
            (Real.sqrt N)⁻¹ ^ (ℓ + 1) ∂P := by
      rw [integral_mul_const, integral_finsetSum _ hint_k, Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (by positivity)
    refine h1.trans ?_
    have hpt (ω : Ω) : (∑ k ∈ Finset.univ.erase a,
          ‖iteratedDeriv ℓ (fun t : ℝ ↦ resMulQ z a b k p (M ω + t • B k)) 0‖) *
            (Real.sqrt N)⁻¹ ^ (ℓ + 1) ≤
        (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ *
          (δ * ‖entryResidual (M ω) z a b‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) +
        E_goodᶜ.indicator (fun _ ↦
          (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * 2 ^ (4 * p) * BAD) ω := by
      by_cases hω : ω ∈ E_good
      · rw [Set.indicator_of_notMem (by simpa using hω), add_zero]
        exact offDiag_sum_iteratedDeriv_good_le (hM_herm ω) hN hz hNη hM0 hI0 hCz1 hM0_sq
          hδ0 hδ1 (hE_G ω hω) (hE_I ω hω) (hE_Cz ω hω) a b hp hℓ2 B hB
      · rw [Set.indicator_of_mem hω]
        have hNpow : (N : ℝ) * (Real.sqrt N)⁻¹ ^ (ℓ + 1) ≤ 1 :=
          mul_inv_sqrt_pow_le_one hN (by omega)
        have hsum_gl : ∑ k ∈ Finset.univ.erase a,
            ‖iteratedDeriv ℓ (fun t : ℝ ↦ resMulQ z a b k p (M ω + t • B k)) 0‖ ≤
            (N : ℝ) * ((2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * 2 ^ (4 * p) * BAD) := by
          have hcard : ((Finset.univ.erase a).card : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
          refine (Finset.sum_le_sum (g := fun _ ↦
            (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * 2 ^ (4 * p) * BAD)
            fun k hk ↦ ?_).trans ?_
          · have hglob := norm_iteratedDeriv_resMulQ_global_le hN hz hNη (b := b)
              (hB k (Finset.ne_of_mem_erase hk)) hp hℓL (M ω) 0
            rw [hermPart_eq_self (hM_herm ω)] at hglob
            exact hglob
          · rw [Finset.sum_const, nsmul_eq_mul]; gcongr
        have hnn : 0 ≤ (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ *
            (δ * ‖entryResidual (M ω) z a b‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) :=
          mul_nonneg (by positivity) (hH_nn ω)
        have hle1 : (∑ k ∈ Finset.univ.erase a, _) * (Real.sqrt N)⁻¹ ^ (ℓ + 1) ≤
            (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * 2 ^ (4 * p) * BAD :=
          calc (∑ k ∈ Finset.univ.erase a, _) * (Real.sqrt N)⁻¹ ^ (ℓ + 1)
              ≤ ((N : ℝ) * ((2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * 2 ^ (4 * p) * BAD)) *
                  (Real.sqrt N)⁻¹ ^ (ℓ + 1) := by gcongr
            _ = ((N : ℝ) * (Real.sqrt N)⁻¹ ^ (ℓ + 1)) *
                  ((2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * 2 ^ (4 * p) * BAD) := by ring
            _ ≤ 1 * ((2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * 2 ^ (4 * p) * BAD) := by
                gcongr
            _ = _ := one_mul _
        linarith
    have hmono := integral_mono ((integrable_finsetSum _ hint_k).mul_const _)
      ((hH_int.const_mul _).add ((integrable_const _).indicator hE_meas.compl)) hpt
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add (hH_int.const_mul _) ((integrable_const _).indicator hE_meas.compl),
      integral_const_mul, hH_val, integral_indicator_const _ hE_meas.compl, smul_eq_mul,
      mul_comm (P.real E_goodᶜ)] at hmono
    exact hmono
  refine (norm_sum_le _ _).trans ?_
  have hℓ_bd (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Ico 2 L) :
      ‖∑ k ∈ Finset.univ.erase a, term ℓ k‖ ≤
        2 * (momentCumulantBound μ (ℓ + 1) * (8 * p : ℝ) ^ ℓ) * H +
        2 * 2 ^ (4 * p) * (momentCumulantBound μ (ℓ + 1) * (8 * p : ℝ) ^ ℓ) *
          BAD * P.real E_goodᶜ := by
    have hK_nn : 0 ≤ momentCumulantBound μ (ℓ + 1) :=
      momentCumulantBound_nonneg (L := ℓ + 1) (fun r _ ↦ hμ_nn r) le_rfl
    have hfac_pos : (0 : ℝ) < (ℓ.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos ℓ)
    have hc_bd (X : Ω → ℝ) (hm : ∀ r, ∫ ω, |Real.sqrt N * X ω| ^ r ∂P ≤ μ r) :
        |Real.cos θ ^ (ℓ + 1) * momentCumulant (fun r ↦ ∫ ω, X ω ^ r ∂P) (ℓ + 1) /
            (ℓ.factorial : ℝ)| ≤
          momentCumulantBound μ (ℓ + 1) / (ℓ.factorial : ℝ) * (Real.sqrt N)⁻¹ ^ (ℓ + 1) := by
      rw [abs_div, abs_mul, abs_pow, abs_of_pos hfac_pos]
      calc |Real.cos θ| ^ (ℓ + 1) * |momentCumulant _ (ℓ + 1)| / (ℓ.factorial : ℝ)
          ≤ 1 * (momentCumulantBound μ (ℓ + 1) * (Real.sqrt N)⁻¹ ^ (ℓ + 1)) /
              (ℓ.factorial : ℝ) := by
            gcongr
            · exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
            · exact abs_momentCumulant_coord_le hN hμ_nn hm (ℓ + 1)
        _ = momentCumulantBound μ (ℓ + 1) / (ℓ.factorial : ℝ) * (Real.sqrt N)⁻¹ ^ (ℓ + 1) := by
            ring
    have hsum_bd : ‖∑ k ∈ Finset.univ.erase a, term ℓ k‖ ≤
        (momentCumulantBound μ (ℓ + 1) / (ℓ.factorial : ℝ)) *
          ((∑ k ∈ Finset.univ.erase a,
              ‖∫ ω, iteratedDeriv ℓ
                (fun t : ℝ ↦ resMulQ z a b k p (M ω + t • Matrix.symmElementary a k)) 0 ∂P‖ *
                (Real.sqrt N)⁻¹ ^ (ℓ + 1)) +
           (∑ k ∈ Finset.univ.erase a,
              ‖∫ ω, iteratedDeriv ℓ
                (fun t : ℝ ↦ resMulQ z a b k p
                  (M ω + t • Matrix.skewHermitianElementary a k)) 0 ∂P‖ *
                (Real.sqrt N)⁻¹ ^ (ℓ + 1))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      dsimp only [term]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 := hc_bd (fun ω ↦ (A ω a k).re) (fun r ↦ hA_re_mom r a k)
      have h2 := hc_bd (fun ω ↦ (A ω a k).im) (fun r ↦ hA_im_mom r a k)
      calc |Real.cos θ ^ (ℓ + 1) * _ / _| * ‖∫ ω, _ ∂P‖ +
            |Real.cos θ ^ (ℓ + 1) * _ / _| * ‖∫ ω, _ ∂P‖
          ≤ (momentCumulantBound μ (ℓ + 1) / (ℓ.factorial : ℝ) * (Real.sqrt N)⁻¹ ^ (ℓ + 1)) *
              ‖∫ ω, _ ∂P‖ +
            (momentCumulantBound μ (ℓ + 1) / (ℓ.factorial : ℝ) * (Real.sqrt N)⁻¹ ^ (ℓ + 1)) *
              ‖∫ ω, _ ∂P‖ := add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
                (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
        _ = _ := by ring
    have hS := hℓ_dir ℓ hℓ (fun k ↦ Matrix.symmElementary a k) (fun _ _ ↦ Or.inl rfl)
    have hSk := hℓ_dir ℓ hℓ (fun k ↦ Matrix.skewHermitianElementary a k) (fun _ _ ↦ Or.inr rfl)
    have h8p : (2 * p : ℝ) ^ ℓ * 4 ^ ℓ = (8 * p : ℝ) ^ ℓ := by rw [← mul_pow]; ring_nf
    calc ‖∑ k ∈ Finset.univ.erase a, term ℓ k‖
        ≤ (momentCumulantBound μ (ℓ + 1) / (ℓ.factorial : ℝ)) *
            (2 * ((2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * H +
              (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * 2 ^ (4 * p) * BAD *
                P.real E_goodᶜ)) :=
          hsum_bd.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = 2 * (momentCumulantBound μ (ℓ + 1) * ((2 * p : ℝ) ^ ℓ * 4 ^ ℓ)) * H +
          2 * 2 ^ (4 * p) * (momentCumulantBound μ (ℓ + 1) * ((2 * p : ℝ) ^ ℓ * 4 ^ ℓ)) *
            BAD * P.real E_goodᶜ := by field_simp [hfac_pos.ne']
      _ = _ := by rw [h8p]
  exact (Finset.sum_le_sum hℓ_bd).trans_eq (by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.sum_mul, ← Finset.mul_sum])

private lemma entryMom_piece6_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → Matrix (Fin N) (Fin N) ℂ} {M : Ω → Matrix (Fin N) (Fin N) ℂ}
    {θ : ℝ} {μ : ℕ → ℝ} (hμ_nn : ∀ r, 0 ≤ μ r)
    (hA_re_mom : ∀ r (i j : Fin N), ∫ ω, |Real.sqrt N * (A ω i j).re| ^ r ∂P ≤ μ r)
    (hM_herm : ∀ ω, (M ω).IsHermitian)
    (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im)
    {M0 I0 Cz δ : ℝ} (hM0 : 1 ≤ M0) (hI0 : 0 ≤ I0) (hCz1 : 1 ≤ Cz) (hM0_sq : M0 ≤ Real.sqrt N)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {E_good : Set Ω} (hE_meas : MeasurableSet E_good)
    (hE_G : ∀ ω ∈ E_good, ∀ u v, ‖(M ω - z • 1)⁻¹ u v‖ ≤ M0)
    (hE_Cz : ∀ ω ∈ E_good, ‖z + normTrace (M ω) z‖ ≤ Cz)
    {p : ℕ} (hp : 1 ≤ p) (a b : Fin N)
    (hR_int : Integrable (fun ω ↦ ‖entryResidual (M ω) z a b‖ ^ (2 * p)) P) :
    let L : ℕ := 4 * p + 4
    let Ψ : ℝ := entryMomScale N z.im M0 I0 Cz
    let H : ℝ := δ * (∫ ω, ‖entryResidual (M ω) z a b‖ ^ (2 * p) ∂P) + (δ⁻¹ * Ψ) ^ (2 * p)
    let BAD : ℝ := (‖z‖ + max 1 z.im⁻¹) ^ (2 * p) * (max 1 z.im⁻¹) ^ (6 * p + 4)
    ‖∑ ℓ ∈ Finset.Ico 2 L,
        (((Real.cos θ ^ (ℓ + 1) *
            momentCumulant (fun r ↦ ∫ ω, (A ω a a).re ^ r ∂P) (ℓ + 1) /
              (ℓ.factorial : ℝ) : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv ℓ
            (fun t : ℝ ↦ resMulQ z a b a p (M ω + t • Matrix.symmElementary a a)) 0 ∂P)‖ ≤
      (∑ ℓ ∈ Finset.Ico 2 L, momentCumulantBound μ (ℓ + 1) * (8 * p : ℝ) ^ ℓ) * H +
      2 ^ (4 * p) * (∑ ℓ ∈ Finset.Ico 2 L, momentCumulantBound μ (ℓ + 1) * (8 * p : ℝ) ^ ℓ) *
        BAD * P.real E_goodᶜ := by
  dsimp only
  set L : ℕ := 4 * p + 4
  set Ψ : ℝ := entryMomScale N z.im M0 I0 Cz
  set U : ℝ := ∫ ω, ‖entryResidual (M ω) z a b‖ ^ (2 * p) ∂P
  set H : ℝ := δ * U + (δ⁻¹ * Ψ) ^ (2 * p)
  set BAD : ℝ := (‖z‖ + max 1 z.im⁻¹) ^ (2 * p) * (max 1 z.im⁻¹) ^ (6 * p + 4)
  have hΨ_nn : 0 ≤ Ψ := entryMomScale_nonneg N (by linarith) (by linarith)
  have hBAD_nn : 0 ≤ BAD := by positivity
  have hsNpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hH_int : Integrable (fun ω ↦ δ * ‖entryResidual (M ω) z a b‖ ^ (2 * p) +
      (δ⁻¹ * Ψ) ^ (2 * p)) P := (hR_int.const_mul δ).add (integrable_const _)
  have hH_val : ∫ ω, (δ * ‖entryResidual (M ω) z a b‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) ∂P = H := by
    rw [integral_add (hR_int.const_mul δ) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hH_nn (ω : Ω) : 0 ≤ δ * ‖entryResidual (M ω) z a b‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p) := by
    positivity
  refine (norm_sum_le _ _).trans ?_
  have hℓ_bd (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Ico 2 L) :
      ‖(((Real.cos θ ^ (ℓ + 1) *
          momentCumulant (fun r ↦ ∫ ω, (A ω a a).re ^ r ∂P) (ℓ + 1) /
            (ℓ.factorial : ℝ) : ℝ) : ℂ) *
        ∫ ω, iteratedDeriv ℓ
          (fun t : ℝ ↦ resMulQ z a b a p (M ω + t • Matrix.symmElementary a a)) 0 ∂P)‖ ≤
        momentCumulantBound μ (ℓ + 1) * (8 * p : ℝ) ^ ℓ * H +
        2 ^ (4 * p) * (momentCumulantBound μ (ℓ + 1) * (8 * p : ℝ) ^ ℓ) *
          BAD * P.real E_goodᶜ := by
    have hℓL : ℓ ≤ L := (Finset.mem_Ico.mp hℓ).2.le
    have hK_nn : 0 ≤ momentCumulantBound μ (ℓ + 1) :=
      momentCumulantBound_nonneg (L := ℓ + 1) (fun r _ ↦ hμ_nn r) le_rfl
    have hfac_pos : (0 : ℝ) < (ℓ.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos ℓ)
    have hpow1 : (Real.sqrt N)⁻¹ ^ (ℓ + 1) ≤ 1 :=
      pow_le_one₀ (inv_nonneg.mpr hsNpos.le)
        (inv_le_one_of_one_le₀ (by rw [Real.one_le_sqrt]; exact_mod_cast hN))
    have hint : ‖∫ ω, iteratedDeriv ℓ
          (fun t : ℝ ↦ resMulQ z a b a p (M ω + t • Matrix.symmElementary a a)) 0 ∂P‖ *
          (Real.sqrt N)⁻¹ ^ (ℓ + 1) ≤
        (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * H +
        (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * 2 ^ (4 * p) * BAD * P.real E_goodᶜ := by
      rw [← mul_comm ((Real.sqrt N)⁻¹ ^ (ℓ + 1)), ← abs_of_nonneg (by positivity :
        0 ≤ (Real.sqrt N)⁻¹ ^ (ℓ + 1)), ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul,
        ← integral_const_mul]
      refine (norm_integral_le_split hE_meas (K_bad := (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) *
        4 ^ ℓ * 2 ^ (4 * p) * BAD) (by positivity)
        (hH_int.const_mul ((2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ))
        (fun ω ↦ mul_nonneg (by positivity) (hH_nn ω)) ?_ ?_).trans_eq ?_
      · intro ω hω
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          mul_comm]
        exact diag_iteratedDeriv_good_le (hM_herm ω) hN hz hNη hM0 hI0 hCz1 hM0_sq hδ0 hδ1
          (hE_G ω hω) (hE_Cz ω hω) a b hp ℓ
      · intro ω
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hglob := norm_iteratedDeriv_resMulQ_global_le hN hz hNη (a := a) (b := b) (k := a)
          (B := Matrix.symmElementary a a) (Or.inl rfl) hp hℓL (M ω) 0
        rw [hermPart_eq_self (hM_herm ω)] at hglob
        exact (mul_le_of_le_one_left (norm_nonneg _) hpow1).trans hglob
      · rw [integral_const_mul, hH_val]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
      abs_of_pos hfac_pos]
    have h8p : (2 * p : ℝ) ^ ℓ * 4 ^ ℓ = (8 * p : ℝ) ^ ℓ := by rw [← mul_pow]; ring_nf
    calc |Real.cos θ| ^ (ℓ + 1) * |momentCumulant _ (ℓ + 1)| / (ℓ.factorial : ℝ) * ‖∫ ω, _ ∂P‖
        ≤ (1 * (momentCumulantBound μ (ℓ + 1) * (Real.sqrt N)⁻¹ ^ (ℓ + 1)) / (ℓ.factorial : ℝ)) *
            ‖∫ ω, _ ∂P‖ := by
          gcongr
          · exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
          · exact abs_momentCumulant_coord_le hN hμ_nn (fun r ↦ hA_re_mom r a a) (ℓ + 1)
      _ = (momentCumulantBound μ (ℓ + 1) / (ℓ.factorial : ℝ)) *
            (‖∫ ω, _ ∂P‖ * (Real.sqrt N)⁻¹ ^ (ℓ + 1)) := by ring
      _ ≤ (momentCumulantBound μ (ℓ + 1) / (ℓ.factorial : ℝ)) *
            ((2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * H +
             (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * 2 ^ (4 * p) * BAD *
               P.real E_goodᶜ) := mul_le_mul_of_nonneg_left hint (by positivity)
      _ = momentCumulantBound μ (ℓ + 1) * ((2 * p : ℝ) ^ ℓ * 4 ^ ℓ) * H +
          2 ^ (4 * p) * (momentCumulantBound μ (ℓ + 1) * ((2 * p : ℝ) ^ ℓ * 4 ^ ℓ)) *
            BAD * P.real E_goodᶜ := by field_simp [hfac_pos.ne']
      _ = _ := by rw [h8p]
  exact (Finset.sum_le_sum hℓ_bd).trans_eq (by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.mul_sum])

/-- **Entrywise `2p`-th moment bound for the self-consistent resolvent residual**:
for any interpolated complex Hermitian Wigner--GUE matrix `M(θ) = cos θ • A + sin θ • G`,
`1 ≤ N`, `0 < z.im`, `1 ≤ N * z.im`, `1 ≤ M0 ≤ √N`, `16 * R * M0 ≤ 1`, `‖z‖ + M0 ≤ Cz`,
and any good event `E_good` where `‖G_{uv}‖ ≤ M0` and `Im G_{uu} ≤ I0`,
`E[‖R_{ab}(z)‖^{2p}] ≤ C_{p, c₂, μ} * (Ψ_ent^{2p} +`
`(‖z‖ + max 1 η⁻¹)^{2p} (max 1 η⁻¹)^{6p+4} P(E_goodᶜ))`. -/
theorem integral_norm_entryResidual_pow_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    (hdata : IsInterpolatedWigner P A G θ c₂ R μ)
    (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im)
    {M0 I0 Cz : ℝ} (hM0 : 1 ≤ M0) (hI0 : 0 ≤ I0) (hCz_ge : ‖z‖ + M0 ≤ Cz)
    (hM0_sq : M0 ≤ Real.sqrt N) (hR_small : 16 * R * M0 ≤ 1)
    {E_good : Set Ω} (hE_meas : MeasurableSet E_good)
    (hE_G : ∀ ω ∈ E_good, ∀ u v, ‖((Real.cos θ • A ω + Real.sin θ • G ω) - z • 1)⁻¹ u v‖ ≤ M0)
    (hE_I : ∀ ω ∈ E_good, ∀ u, (((Real.cos θ • A ω + Real.sin θ • G ω) - z • 1)⁻¹ u u).im ≤ I0)
    (p : ℕ) (hp : 1 ≤ p) (a b : Fin N) :
    let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
    ∫ ω, ‖entryResidual (M ω) z a b‖ ^ (2 * p) ∂P ≤
      entryMomConst p c₂ μ * (entryMomScale N z.im M0 I0 Cz) ^ (2 * p) +
      entryMomConst p c₂ μ *
        (‖z‖ + max 1 z.im⁻¹) ^ (2 * p) * (max 1 z.im⁻¹) ^ (6 * p + 4) * P.real E_goodᶜ := by
  intro M
  set L : ℕ := 4 * p + 4
  have hL2 : 2 ≤ L := by omega
  set Ψ := entryMomScale N z.im M0 I0 Cz
  set W := entryMomWeight p c₂ μ
  have hW1 : 1 ≤ W := one_le_entryMomWeight p hdata.hc₂_nonneg hdata.hμ_nonneg
  set δ : ℝ := (2 * W)⁻¹
  have hδ0 : 0 < δ := inv_pos.mpr (by linarith)
  have hδ1 : δ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr (by linarith))
  have hCz1 : 1 ≤ Cz := by linarith [norm_nonneg z]
  have hΨ_nn : 0 ≤ Ψ := entryMomScale_nonneg N (by linarith) (by linarith)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsNpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hMsq : M0 * (Real.sqrt N)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]; exact (div_le_one hsNpos).mpr hM0_sq
  have hM_herm (ω : Ω) : (M ω).IsHermitian :=
    ((hdata.hA_herm ω).smul (by simp [IsSelfAdjoint])).add
      ((hdata.hG_herm ω).smul (by simp [IsSelfAdjoint]))
  have hA_m : Measurable A :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ hdata.hA_meas i j
  have hG_m : Measurable G :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ hdata.hG_meas i j
  have hM_meas : Measurable M :=
    (hA_m.const_smul (Real.cos θ)).add (hG_m.const_smul (Real.sin θ))
  set M_gl : ℝ := max 1 z.im⁻¹
  set Cz_gl : ℝ := ‖z‖ + M_gl
  have hMgl1 : 1 ≤ M_gl := le_max_left _ _
  have hCzgl1 : 1 ≤ Cz_gl := by linarith [norm_nonneg z]
  have hG_gl (Y : Matrix (Fin N) (Fin N) ℂ) (u v : Fin N) :
      ‖(hermPart Y - z • 1)⁻¹ u v‖ ≤ M_gl :=
    (norm_resolvent_apply_le_inv_im (isHermitian_hermPart Y) hz u v).trans (le_max_right _ _)
  have hCz_gl (Y : Matrix (Fin N) (Fin N) ℂ) : ‖z + normTrace (hermPart Y) z‖ ≤ Cz_gl :=
    (norm_add_le _ _).trans (by
      linarith [(norm_normTrace_le_inv_im (isHermitian_hermPart Y) hz).trans
        (le_max_right (1 : ℝ) z.im⁻¹)])
  have hE_Cz (ω : Ω) (hω : ω ∈ E_good) : ‖z + normTrace (M ω) z‖ ≤ Cz :=
    (norm_add_le _ _).trans (by
      linarith [norm_normTrace_le_of_entry_bound (by linarith) (hE_G ω hω), hCz_ge])
  set BAD : ℝ := Cz_gl ^ (2 * p) * M_gl ^ (6 * p + 4)
  have hBAD_nn : 0 ≤ BAD := by positivity
  have hR_gl (Y : Matrix (Fin N) (Fin N) ℂ) :
      ‖entryResidual (hermPart Y) z a b‖ ≤ 2 * Cz_gl * M_gl := by
    rw [entryResidual_def]
    have h1 : ‖(1 : Matrix (Fin N) (Fin N) ℂ) a b‖ ≤ 1 := by
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    have h2 : ‖(z + normTrace (hermPart Y) z) * (hermPart Y - z • 1)⁻¹ a b‖ ≤ Cz_gl * M_gl := by
      rw [norm_mul]; exact mul_le_mul (hCz_gl Y) (hG_gl Y a b) (norm_nonneg _) (by linarith)
    have h3 : (1 : ℝ) ≤ Cz_gl * M_gl := by nlinarith
    exact (norm_add_le _ _).trans (by linarith)
  have hR_meas : Measurable (fun ω ↦ ‖entryResidual (M ω) z a b‖ ^ (2 * p)) := by
    have hcont : Continuous (fun Y : Matrix (Fin N) (Fin N) ℂ ↦
        ‖entryResidual (hermPart Y) z a b‖ ^ (2 * p)) :=
      (continuous_norm.comp (by
        simpa only [iteratedDeriv_zero, zero_smul, add_zero] using
          continuous_iteratedDeriv_entryResidual_zero (N := N)
            (Matrix.isHermitian_symmElementary a a) hz.ne' 0 a b)).pow (2 * p)
    have heq : (fun ω ↦ ‖entryResidual (M ω) z a b‖ ^ (2 * p)) =
        (fun Y ↦ ‖entryResidual (hermPart Y) z a b‖ ^ (2 * p)) ∘ M :=
      funext fun ω ↦ by simp [hermPart_eq_self (hM_herm ω)]
    rw [heq]; exact hcont.measurable.comp hM_meas
  have hR_int : Integrable (fun ω ↦ ‖entryResidual (M ω) z a b‖ ^ (2 * p)) P :=
    (integrable_const ((2 * Cz_gl * M_gl) ^ (2 * p))).mono' hR_meas.aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (by simpa [hermPart_eq_self (hM_herm ω)] using hR_gl (M ω)) _)
  set U : ℝ := ∫ ω, ‖entryResidual (M ω) z a b‖ ^ (2 * p) ∂P
  set H : ℝ := δ * U + (δ⁻¹ * Ψ) ^ (2 * p)
  have hH_int : Integrable (fun ω ↦ δ * ‖entryResidual (M ω) z a b‖ ^ (2 * p) +
      (δ⁻¹ * Ψ) ^ (2 * p)) P :=
    (hR_int.const_mul δ).add (integrable_const _)
  have hH_val : ∫ ω, (δ * ‖entryResidual (M ω) z a b‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) ∂P = H := by
    rw [integral_add (hR_int.const_mul δ) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hH_nn (ω : Ω) : 0 ≤ δ * ‖entryResidual (M ω) z a b‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p) := by
    positivity
  -- Remainder good-event constant and pointwise bound
  set C_rem : ℝ := (2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 2 ^ (2 * p) * 8 ^ (2 * p) *
      4 ^ (6 * p + 4)
  set K_good_rem : ℝ := C_rem * (Cz + M0) ^ (2 * p - 1) * M0 ^ (6 * p + 4)
  set K_bad_rem : ℝ := (2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 2 ^ (4 * p) * BAD
  have hKgr_nn : 0 ≤ K_good_rem := by positivity
  have hKbr_nn : 0 ≤ K_bad_rem := by positivity
  have hrem_pt (k : Fin N) (B : Matrix (Fin N) (Fin N) ℂ)
      (hB : B = Matrix.symmElementary a k ∨ B = Matrix.skewHermitianElementary a k)
      (Y : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) (ht : |t| ≤ R) :
      ‖iteratedDeriv L (fun s : ℝ ↦ resMulQ z a b k p (hermPart Y + (Real.cos θ * s) • B)) t‖ ≤
        K_good_rem + (goodHermSet N z (2 * M0))ᶜ.indicator (fun _ ↦ K_bad_rem) Y := by
    have hBh := elem_isHermitian hB
    have hchain : ‖iteratedDeriv L
          (fun s : ℝ ↦ resMulQ z a b k p (hermPart Y + (Real.cos θ * s) • B)) t‖ ≤
        ‖iteratedDeriv L (fun s : ℝ ↦ resMulQ z a b k p (hermPart Y + s • B))
          (Real.cos θ * t)‖ := by
      have h := iteratedDeriv_comp_real_mul L
        (fun s : ℝ ↦ resMulQ z a b k p (hermPart Y + s • B)) (Real.cos θ) t
      rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ))
    refine hchain.trans ?_
    by_cases hY : Y ∈ goodHermSet N z (2 * M0)
    · rw [Set.indicator_of_notMem (by simpa using hY), add_zero]
      have hsmall2 : 4 * |Real.cos θ * t| * (2 * M0) ≤ 1 / 2 := by
        rw [abs_mul]
        have hct : |Real.cos θ| * |t| ≤ R :=
          (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)).trans ht
        nlinarith
      have hmem4 := goodHermSet_add_smul_of_mem hz.ne' hB (by linarith) hsmall2 hY
      have hYt : (hermPart Y + (Real.cos θ * t) • B).IsHermitian :=
        (isHermitian_hermPart Y).add (hBh.smul (by simp [IsSelfAdjoint]))
      have hG4 : ∀ u v, ‖(hermPart Y + (Real.cos θ * t) • B - z • 1)⁻¹ u v‖ ≤ 4 * M0 := by
        simpa [mem_goodHermSet_of_isHermitian hYt, show 2 * (2 * M0) = 4 * M0 by ring] using hmem4
      have hCz4 : ‖z + normTrace (hermPart Y + (Real.cos θ * t) • B) z‖ ≤ 4 * (Cz + M0) :=
        (norm_add_le _ _).trans (by
          linarith [norm_normTrace_le_of_entry_bound (by linarith) hG4, hCz_ge])
      have hbd := norm_iteratedDeriv_resMulQ_le (isHermitian_hermPart Y) hBh hz hNη
        (by linarith : 1 ≤ 4 * M0) (by linarith : 1 ≤ 4 * (Cz + M0))
        (fun _ _ hu hv ↦ elem_supp hB hu hv) (elem_norm_apply_le_one hB a k)
        (elem_norm_apply_le_one hB k a) (Real.cos θ * t) hG4 hCz4 a b k hp L
      have h8 : 4 * (Cz + M0) + 4 * M0 ≤ 8 * (Cz + M0) := by linarith
      have h8p : (4 * (Cz + M0) + 4 * M0) ^ (2 * p - 1) ≤ 8 ^ (2 * p) * (Cz + M0) ^ (2 * p - 1) :=
        calc (4 * (Cz + M0) + 4 * M0) ^ (2 * p - 1)
            ≤ (8 * (Cz + M0)) ^ (2 * p - 1) := pow_le_pow_left₀ (by positivity) h8 _
          _ = 8 ^ (2 * p - 1) * (Cz + M0) ^ (2 * p - 1) := mul_pow _ _ _
          _ ≤ 8 ^ (2 * p) * (Cz + M0) ^ (2 * p - 1) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
                (by positivity)
      have hL2p : L + 2 * p = 6 * p + 4 := by omega
      have h4M : (4 * M0) ^ (6 * p + 4) = 4 ^ (6 * p + 4) * M0 ^ (6 * p + 4) := mul_pow 4 M0 _
      rw [hL2p, h4M] at hbd
      calc ‖iteratedDeriv L _ (Real.cos θ * t)‖
          ≤ (2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 2 ^ (2 * p) *
              (8 ^ (2 * p) * (Cz + M0) ^ (2 * p - 1)) * (4 ^ (6 * p + 4) * M0 ^ (6 * p + 4)) :=
            hbd.trans (by gcongr)
        _ = K_good_rem := by dsimp only [K_good_rem, C_rem]; ring
    · rw [Set.indicator_of_mem hY]
      exact (norm_iteratedDeriv_resMulQ_global_le hN hz hNη hB hp le_rfl Y
        (Real.cos θ * t)).trans (by linarith)
  have hrem_good_scale :
      K_good_rem * ((N : ℝ) * (Real.sqrt N)⁻¹ ^ (L + 1)) ≤ C_rem * Ψ ^ (2 * p) := by
    rw [mul_inv_sqrt_pow_eq hN (show L + 1 = 2 + (4 * p + 3) by omega)]
    have hΨ_m : (Cz + M0) * M0 ^ 2 * (M0 * (Real.sqrt N)⁻¹) ≤ Ψ := by
      dsimp only [Ψ]; rw [entryMomScale_def, div_eq_mul_inv M0]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (by positivity)
    have h1 : (2 * p + 3) + (4 * p + 1) = 6 * p + 4 := by omega
    have h2 : (2 * p + 3) + (2 * p) = 4 * p + 3 := by omega
    have hM_up : M0 ^ (4 * p + 1) ≤ M0 ^ (3 * (2 * p)) := pow_le_pow_right₀ hM0 (by omega)
    have hCz_up : (Cz + M0) ^ (2 * p - 1) ≤ (Cz + M0) ^ (2 * p) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    calc K_good_rem * (Real.sqrt N)⁻¹ ^ (4 * p + 3)
        = C_rem * ((Cz + M0) ^ (2 * p - 1) *
            ((M0 * (Real.sqrt N)⁻¹) ^ (2 * p + 3) * M0 ^ (4 * p + 1) *
              (Real.sqrt N)⁻¹ ^ (2 * p))) := by
          dsimp only [K_good_rem]; rw [← h1, ← h2, pow_add, pow_add, mul_pow]; ring
      _ ≤ C_rem * ((Cz + M0) ^ (2 * p) * (1 * M0 ^ (3 * (2 * p)) *
            (Real.sqrt N)⁻¹ ^ (2 * p))) := by
          gcongr; exact pow_le_one₀ (by positivity) hMsq
      _ = C_rem * ((Cz + M0) * M0 ^ 2 * (M0 * (Real.sqrt N)⁻¹)) ^ (2 * p) := by
          rw [one_mul, mul_pow, mul_pow, mul_pow, ← pow_mul]; ring
      _ ≤ C_rem * Ψ ^ (2 * p) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hΨ_m _) (by positivity)
  have hbad_set_le : P.real {ω | M ω ∉ goodHermSet N z M0} ≤ P.real E_goodᶜ :=
    measureReal_mono fun ω hω hgood ↦ hω ((mem_goodHermSet_of_isHermitian (hM_herm ω)).mpr
      (hE_G ω hgood))
  have hres_cont (k : Fin N) :
      Continuous (fun Y : Matrix (Fin N) (Fin N) ℂ ↦ resMulQ z a b k p (hermPart Y)) := by
    simpa only [iteratedDeriv_zero, zero_smul, add_zero] using
      continuous_iteratedDeriv_resMulQ_zero (Matrix.isHermitian_symmElementary a a) hz.ne' a b k
        hp 0
  have hres_bdd (k : Fin N) : ∃ K, ∀ Y, ‖resMulQ z a b k p (hermPart Y)‖ ≤ K := by
    refine ⟨M_gl * (2 * Cz_gl * M_gl) ^ (2 * p - 1), fun Y ↦ ?_⟩
    rw [resMulQ_def, norm_mul, norm_resPowQ, hermPart_eq_self (isHermitian_hermPart Y)]
    exact mul_le_mul (hG_gl Y k b) (pow_le_pow_left₀ (norm_nonneg _) (hR_gl Y) _)
      (by positivity) (by positivity)
  -- Core expansion: `U ≤ ‖∫ R_{ab} * Q‖` and integrability of summands
  have hU_le : U ≤ ‖∫ ω, entryResidual (M ω) z a b * resPowQ z a b p (M ω) ∂P‖ := by
    have heq : (fun ω ↦ entryResidual (M ω) z a b * resPowQ z a b p (M ω)) =
        fun ω ↦ Complex.ofRealCLM (‖entryResidual (M ω) z a b‖ ^ (2 * p)) := funext fun ω ↦ by
      simpa only [hermPart_eq_self (hM_herm ω), Complex.ofRealCLM_apply] using
        entryResidual_mul_resPowQ hp (M ω)
    rw [heq, ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hR_int,
      Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self U
  have hM_entry_int (k : Fin N) : Integrable (fun ω ↦ M ω a k * resMulQ z a b k p (M ω)) P := by
    obtain ⟨Kf, hKf⟩ := hres_bdd k
    have hfk_meas : Measurable (fun ω ↦ resMulQ z a b k p (M ω)) := by
      have heq : (fun ω ↦ resMulQ z a b k p (M ω)) =
          (fun Y ↦ resMulQ z a b k p (hermPart Y)) ∘ M :=
        funext fun ω ↦ by simp [hermPart_eq_self (hM_herm ω)]
      rw [heq]; exact (hres_cont k).measurable.comp hM_meas
    have hA_meas : Measurable (fun ω ↦ A ω a k) := hdata.hA_meas a k
    have hG_meas : Measurable (fun ω ↦ G ω a k) := hdata.hG_meas a k
    have hG_abs_of_law (X : Ω → ℝ) (v : ℝ≥0) (hXm : Measurable X)
        (hXlaw : P.map X = gaussianReal 0 v) : Integrable (fun ω ↦ |X ω|) P := by
      have h1g : Integrable (fun x : ℝ ↦ |x|) (P.map X) := by
        rw [hXlaw]
        have hmem : MemLp id 1 (gaussianReal 0 v) :=
          memLp_id_gaussianReal' (μ := 0) (v := v) 1 (by simp)
        simpa only [id_eq, Real.norm_eq_abs] using (memLp_one_iff_integrable.mp hmem).norm
      rwa [integrable_map_measure continuous_abs.aestronglyMeasurable hXm.aemeasurable] at h1g
    have hG_re_abs : Integrable (fun ω ↦ |(G ω a k).re|) P := by
      by_cases hak : a = k
      · subst hak
        exact hG_abs_of_law _ _ (Complex.continuous_re.measurable.comp hG_meas)
          (hdata.hG_re_law_diag a)
      · exact hG_abs_of_law _ _ (Complex.continuous_re.measurable.comp hG_meas)
          (hdata.hG_re_law_off a k hak)
    have hG_im_abs : Integrable (fun ω ↦ |(G ω a k).im|) P := by
      by_cases hak : a = k
      · subst hak
        have hz_im (ω : Ω) : (G ω a a).im = 0 := by
          have h := congrFun (congrFun (hdata.hG_herm ω).eq a) a
          simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_eq_iff_im] at h
          exact h
        simp [hz_im]
      · exact hG_abs_of_law _ _ (Complex.continuous_im.measurable.comp hG_meas)
          (hdata.hG_im_law_off a k hak)
    have hM_norm_int : Integrable (fun ω ↦ 2 * R + |(G ω a k).re| + |(G ω a k).im|) P :=
      ((integrable_const (2 * R)).add hG_re_abs).add hG_im_abs
    have hKf_nn : 0 ≤ Kf := (norm_nonneg _).trans (hKf 0)
    refine (hM_norm_int.const_mul Kf).mono'
      (((hA_meas.const_smul (Real.cos θ)).add (hG_meas.const_smul (Real.sin θ))).mul
        hfk_meas).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    have hfk_bd : ‖resMulQ z a b k p (M ω)‖ ≤ Kf := by
      simpa only [hermPart_eq_self (hM_herm ω)] using hKf (M ω)
    have hM_bd : ‖M ω a k‖ ≤ 2 * R + |(G ω a k).re| + |(G ω a k).im| := by
      have hA_bd : ‖A ω a k‖ ≤ 2 * R := by
        calc ‖A ω a k‖ ≤ |(A ω a k).re| + |(A ω a k).im| := Complex.norm_le_abs_re_add_abs_im _
          _ ≤ R + R := add_le_add (hdata.hA_re_bound ω a k) (hdata.hA_im_bound ω a k)
          _ = 2 * R := by ring
      have hG_bd : ‖G ω a k‖ ≤ |(G ω a k).re| + |(G ω a k).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      have h1 : ‖Real.cos θ • A ω a k‖ ≤ ‖A ω a k‖ := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.abs_cos_le_one θ)
      have h2 : ‖Real.sin θ • G ω a k‖ ≤ ‖G ω a k‖ := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.abs_sin_le_one θ)
      calc ‖M ω a k‖ = ‖Real.cos θ • A ω a k + Real.sin θ • G ω a k‖ := rfl
        _ ≤ ‖Real.cos θ • A ω a k‖ + ‖Real.sin θ • G ω a k‖ := norm_add_le _ _
        _ ≤ 2 * R + |(G ω a k).re| + |(G ω a k).im| := by linarith
    rw [norm_mul]
    calc ‖M ω a k‖ * ‖resMulQ z a b k p (M ω)‖
        ≤ (2 * R + |(G ω a k).re| + |(G ω a k).im|) * Kf :=
          mul_le_mul hM_bd hfk_bd (norm_nonneg _) (by have := hdata.hR_nonneg; positivity)
      _ = Kf * (2 * R + |(G ω a k).re| + |(G ω a k).im|) := mul_comm _ _
  have hm_res_int : Integrable (fun ω ↦ normTrace (M ω) z * resMulQ z a b a p (M ω)) P := by
    obtain ⟨Kf, hKf⟩ := hres_bdd a
    have hmeas_m : Measurable (fun ω ↦ normTrace (M ω) z) := by
      have hcont := continuous_iteratedDeriv_normTrace_zero (N := N)
        (Matrix.isHermitian_symmElementary a a) hz.ne' 0
      have heq : (fun ω ↦ normTrace (M ω) z) = (fun Y ↦ normTrace (hermPart Y) z) ∘ M :=
        funext fun ω ↦ by simp [hermPart_eq_self (hM_herm ω)]
      rw [heq]
      exact (by simpa only [iteratedDeriv_zero, zero_smul, add_zero] using hcont :
        Continuous (fun Y ↦ normTrace (hermPart Y) z)).measurable.comp hM_meas
    have hmeas_f : Measurable (fun ω ↦ resMulQ z a b a p (M ω)) := by
      have heq : (fun ω ↦ resMulQ z a b a p (M ω)) =
          (fun Y ↦ resMulQ z a b a p (hermPart Y)) ∘ M :=
        funext fun ω ↦ by simp [hermPart_eq_self (hM_herm ω)]
      rw [heq]; exact (hres_cont a).measurable.comp hM_meas
    refine (integrable_const (M_gl * Kf)).mono' (hmeas_m.mul hmeas_f).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul ((norm_normTrace_le_inv_im (hM_herm ω) hz).trans (le_max_right _ _))
      (by simpa only [hermPart_eq_self (hM_herm ω)] using hKf (M ω)) (norm_nonneg _) (by linarith)
  have hsplit_int :
      ∫ ω, entryResidual (M ω) z a b * resPowQ z a b p (M ω) ∂P =
        (∑ k ∈ Finset.univ.erase a, ∫ ω, M ω a k * resMulQ z a b k p (M ω) ∂P) +
        (∫ ω, M ω a a * resMulQ z a b a p (M ω) ∂P) +
        (∫ ω, normTrace (M ω) z * resMulQ z a b a p (M ω) ∂P) := by
    have hpt (ω : Ω) : entryResidual (M ω) z a b * resPowQ z a b p (M ω) =
        ((∑ k ∈ Finset.univ.erase a, M ω a k * resMulQ z a b k p (M ω)) +
          M ω a a * resMulQ z a b a p (M ω)) +
          normTrace (M ω) z * resMulQ z a b a p (M ω) := by
      rw [entryResidual_eq_sum (hM_herm ω) hz.ne' a b, add_mul, Finset.sum_mul,
        ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ a)]
      simp only [resMulQ_def, hermPart_eq_self (hM_herm ω), mul_assoc]
    simp_rw [hpt]
    have hsum_int : Integrable (fun ω ↦
        ∑ k ∈ Finset.univ.erase a, M ω a k * resMulQ z a b k p (M ω)) P :=
      integrable_finsetSum _ fun k _ ↦ hM_entry_int k
    have hsum_add_int : Integrable (fun ω ↦
        (∑ k ∈ Finset.univ.erase a, M ω a k * resMulQ z a b k p (M ω)) +
          M ω a a * resMulQ z a b a p (M ω)) P := hsum_int.add (hM_entry_int a)
    rw [integral_add hsum_add_int hm_res_int, integral_add hsum_int (hM_entry_int a),
      integral_finsetSum _ fun k _ ↦ hM_entry_int k]
  -- Define the 6 expansion blocks
  let M_rem : Matrix (Fin N) (Fin N) ℂ → ℝ :=
    fun Y ↦ K_good_rem + (goodHermSet N z (2 * M0))ᶜ.indicator (fun _ ↦ K_bad_rem) Y
  have hMrem_meas : Measurable M_rem :=
    measurable_const.add (measurable_const.indicator (measurableSet_goodHermSet hz.ne' _).compl)
  have hMrem_bdd : ∃ K, ∀ Y, |M_rem Y| ≤ K := by
    refine ⟨K_good_rem + K_bad_rem, fun Y ↦ ?_⟩
    dsimp only [M_rem]
    by_cases hY : Y ∈ (goodHermSet N z (2 * M0))ᶜ
    · rw [Set.indicator_of_mem hY, abs_of_nonneg (add_nonneg hKgr_nn hKbr_nn)]
    · rw [Set.indicator_of_notMem hY, add_zero, abs_of_nonneg hKgr_nn]; linarith
  let E_off (k : Fin N) : ℂ := ∫ ω, M ω a k * resMulQ z a b k p (M ω) ∂P
  let G1_off (k : Fin N) : ℂ :=
    ((2 * (N : ℝ))⁻¹ : ℂ) * ∫ ω,
      (deriv (fun t : ℝ ↦ resMulQ z a b k p (M ω + t • Matrix.symmElementary a k)) 0 +
        Complex.I * deriv (fun t : ℝ ↦ resMulQ z a b k p
          (M ω + t • Matrix.skewHermitianElementary a k)) 0) ∂P
  let C_off (k : Fin N) : ℂ :=
    ∑ ℓ ∈ Finset.Ico 2 L,
      ((((Real.cos θ) ^ (ℓ + 1) *
          momentCumulant (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P) (ℓ + 1) / (ℓ.factorial : ℝ) : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv ℓ
            (fun t : ℝ ↦ resMulQ z a b k p (M ω + t • Matrix.symmElementary a k)) 0 ∂P +
        Complex.I * (((Real.cos θ) ^ (ℓ + 1) *
          momentCumulant (fun r ↦ ∫ ω, (A ω a k).im ^ r ∂P) (ℓ + 1) / (ℓ.factorial : ℝ) : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv ℓ
            (fun t : ℝ ↦ resMulQ z a b k p (M ω + t • Matrix.skewHermitianElementary a k)) 0 ∂P)
  let va : ℝ := Real.cos θ ^ 2 * (∫ ω, (A ω a a).re ^ 2 ∂P) + Real.sin θ ^ 2 * (N : ℝ)⁻¹
  let E_diag : ℂ := ∫ ω, M ω a a * resMulQ z a b a p (M ω) ∂P
  let G1_diag : ℂ :=
    (va : ℂ) * ∫ ω, deriv (fun t : ℝ ↦ resMulQ z a b a p
      (M ω + t • Matrix.symmElementary a a)) 0 ∂P
  let C_diag : ℂ :=
    ∑ ℓ ∈ Finset.Ico 2 L,
      (((Real.cos θ ^ (ℓ + 1) *
          momentCumulant (fun r ↦ ∫ ω, (A ω a a).re ^ r ∂P) (ℓ + 1) / (ℓ.factorial : ℝ) : ℝ) : ℂ) *
        ∫ ω, iteratedDeriv ℓ
          (fun t : ℝ ↦ resMulQ z a b a p (M ω + t • Matrix.symmElementary a a)) 0 ∂P)
  let T_m : ℂ := ∫ ω, normTrace (M ω) z * resMulQ z a b a p (M ω) ∂P
  have h6 : (∑ k ∈ Finset.univ.erase a, E_off k) + E_diag + T_m =
      (∑ k ∈ Finset.univ.erase a, (E_off k - G1_off k - C_off k)) +
      (E_diag - G1_diag - C_diag) +
      ((∑ k ∈ Finset.univ.erase a, G1_off k) + T_m) +
      G1_diag + (∑ k ∈ Finset.univ.erase a, C_off k) + C_diag := by
    simp only [Finset.sum_sub_distrib]; ring
  -- Piece 1 & 2: Stein--Cumulant remainders (off-diagonal + diagonal)
  have hsmall_R : 4 * R * M0 ≤ 1 / 2 := by nlinarith
  have hrem_int_bd (k : Fin N) (B : Matrix (Fin N) (Fin N) ℂ)
      (hB : B = Matrix.symmElementary a k ∨ B = Matrix.skewHermitianElementary a k)
      (X : Ω → ℝ) (hXm : Measurable X) (hXb : ∀ ω, |X ω| ≤ R) :
      ∫ ω, M_rem (M ω - (Real.cos θ * X ω) • B) ∂P ≤ K_good_rem + K_bad_rem * P.real E_goodᶜ := by
    have hXcb (ω : Ω) : |Real.cos θ * X ω| ≤ R := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)).trans (hXb ω)
    have hind := (integral_goodHerm_indicator_le (P := P) (M := M) (X := X) hB hz.ne'
      (by linarith) hKgr_nn hKbr_nn hM_herm hM_meas hXm hXcb hsmall_R).2.2
    exact hind.trans (by linarith [mul_le_mul_of_nonneg_left hbad_set_le hKbr_nn])
  have hrem_N_le : (N : ℝ) * (Real.sqrt N)⁻¹ ^ (L + 1) ≤ 1 :=
    mul_inv_sqrt_pow_le_one hN (by omega)
  have hPiece1 : ‖∑ k ∈ Finset.univ.erase a, (E_off k - G1_off k - C_off k)‖ ≤
      2 * C_rem * cumulantRemConst L μ * Ψ ^ (2 * p) +
      2 * K_bad_rem * cumulantRemConst L μ * P.real E_goodᶜ := by
    refine (norm_sum_le _ _).trans ?_
    have hk_bd (k : Fin N) (hk : k ∈ Finset.univ.erase a) :
        ‖E_off k - G1_off k - C_off k‖ ≤
          2 * (K_good_rem + K_bad_rem * P.real E_goodᶜ) *
            (cumulantRemConst L μ * (Real.sqrt N)⁻¹ ^ (L + 1)) := by
      have hak : a ≠ k := (Finset.ne_of_mem_erase hk).symm
      have hsc := norm_integral_mul_offDiag_sub_expansion_le hdata hak hL2
        (fun B hBh Y ↦ contDiff_resMulQ hBh hz.ne' a b k hp Y L)
        (hres_cont k) (hres_bdd k)
        (fun B hBh ℓ _ ↦ continuous_iteratedDeriv_resMulQ_zero hBh hz.ne' a b k hp ℓ)
        (fun B hBh ℓ _ ↦ exists_bound_iteratedDeriv_resMulQ hN hz a b k hp B hBh ℓ)
        hMrem_meas hMrem_meas hMrem_bdd hMrem_bdd
        (fun Y t ht ↦ hrem_pt k _ (Or.inl rfl) Y t ht)
        (fun Y t ht ↦ hrem_pt k _ (Or.inr rfl) Y t ht)
      have hI1 := hrem_int_bd k _ (Or.inl rfl) (fun ω ↦ (A ω a k).re)
        (Complex.continuous_re.measurable.comp (hdata.hA_meas a k))
        (fun ω ↦ hdata.hA_re_bound ω a k)
      have hI2 := hrem_int_bd k _ (Or.inr rfl) (fun ω ↦ (A ω a k).im)
        (Complex.continuous_im.measurable.comp (hdata.hA_meas a k))
        (fun ω ↦ hdata.hA_im_bound ω a k)
      have hC1 := cumulantRemainderCoeff_coord_le hN hdata.hμ_nonneg
        (fun r ↦ hdata.hA_re_mom r a k) L
      have hC2 := cumulantRemainderCoeff_coord_le hN hdata.hμ_nonneg
        (fun r ↦ hdata.hA_im_mom r a k) L
      have hnn1 : 0 ≤ cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P)
          (fun r ↦ ∫ ω, |(A ω a k).re| ^ r ∂P) :=
        cumulantRemainderCoeff_nonneg L _ fun r ↦
          integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) r
      have hnn2 : 0 ≤ cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a k).im ^ r ∂P)
          (fun r ↦ ∫ ω, |(A ω a k).im| ^ r ∂P) :=
        cumulantRemainderCoeff_nonneg L _ fun r ↦
          integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) r
      have hKgKb : 0 ≤ K_good_rem + K_bad_rem * P.real E_goodᶜ := by positivity
      calc ‖E_off k - G1_off k - C_off k‖
          ≤ (∫ ω, M_rem (M ω - (Real.cos θ * (A ω a k).re) • Matrix.symmElementary a k) ∂P) *
              cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P)
                (fun r ↦ ∫ ω, |(A ω a k).re| ^ r ∂P) +
            (∫ ω, M_rem (M ω - (Real.cos θ * (A ω a k).im) •
              Matrix.skewHermitianElementary a k) ∂P) *
              cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a k).im ^ r ∂P)
                (fun r ↦ ∫ ω, |(A ω a k).im| ^ r ∂P) := hsc
        _ ≤ (K_good_rem + K_bad_rem * P.real E_goodᶜ) *
              (cumulantRemConst L μ * (Real.sqrt N)⁻¹ ^ (L + 1)) +
            (K_good_rem + K_bad_rem * P.real E_goodᶜ) *
              (cumulantRemConst L μ * (Real.sqrt N)⁻¹ ^ (L + 1)) :=
            add_le_add (mul_le_mul hI1 hC1 hnn1 hKgKb) (mul_le_mul hI2 hC2 hnn2 hKgKb)
        _ = 2 * (K_good_rem + K_bad_rem * P.real E_goodᶜ) *
              (cumulantRemConst L μ * (Real.sqrt N)⁻¹ ^ (L + 1)) := by ring
    have hcard : ((Finset.univ.erase a).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
    have hcr_nn := cumulantRemConst_nonneg L hdata.hμ_nonneg
    calc ∑ k ∈ Finset.univ.erase a, ‖E_off k - G1_off k - C_off k‖
        ≤ ((Finset.univ.erase a).card : ℝ) * (2 * (K_good_rem + K_bad_rem * P.real E_goodᶜ) *
            (cumulantRemConst L μ * (Real.sqrt N)⁻¹ ^ (L + 1))) :=
          (Finset.sum_le_sum hk_bd).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (N : ℝ) * (2 * (K_good_rem + K_bad_rem * P.real E_goodᶜ) *
            (cumulantRemConst L μ * (Real.sqrt N)⁻¹ ^ (L + 1))) := by gcongr
      _ = 2 * cumulantRemConst L μ * (K_good_rem * ((N : ℝ) * (Real.sqrt N)⁻¹ ^ (L + 1))) +
          2 * K_bad_rem * cumulantRemConst L μ * P.real E_goodᶜ *
            ((N : ℝ) * (Real.sqrt N)⁻¹ ^ (L + 1)) := by ring
      _ ≤ 2 * cumulantRemConst L μ * (C_rem * Ψ ^ (2 * p)) +
          2 * K_bad_rem * cumulantRemConst L μ * P.real E_goodᶜ * 1 := by gcongr
      _ = 2 * C_rem * cumulantRemConst L μ * Ψ ^ (2 * p) +
          2 * K_bad_rem * cumulantRemConst L μ * P.real E_goodᶜ := by ring
  have hPiece2 : ‖E_diag - G1_diag - C_diag‖ ≤
      C_rem * cumulantRemConst L μ * Ψ ^ (2 * p) +
      K_bad_rem * cumulantRemConst L μ * P.real E_goodᶜ := by
    have hsc := norm_integral_mul_diag_sub_expansion_le hdata a hL2
      (fun Y ↦ contDiff_resMulQ (Matrix.isHermitian_symmElementary a a) hz.ne' a b a hp Y L)
      (hres_cont a) (hres_bdd a)
      (fun ℓ _ ↦ continuous_iteratedDeriv_resMulQ_zero
        (Matrix.isHermitian_symmElementary a a) hz.ne' a b a hp ℓ)
      (fun ℓ _ ↦ exists_bound_iteratedDeriv_resMulQ hN hz a b a hp _
        (Matrix.isHermitian_symmElementary a a) ℓ)
      hMrem_meas hMrem_bdd (fun Y t ht ↦ hrem_pt a _ (Or.inl rfl) Y t ht)
    have hI1 := hrem_int_bd a _ (Or.inl rfl) (fun ω ↦ (A ω a a).re)
      (Complex.continuous_re.measurable.comp (hdata.hA_meas a a)) (fun ω ↦ hdata.hA_re_bound ω a a)
    have hC1 := cumulantRemainderCoeff_coord_le hN hdata.hμ_nonneg
      (fun r ↦ hdata.hA_re_mom r a a) L
    have hnn1 : 0 ≤ cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a a).re ^ r ∂P)
        (fun r ↦ ∫ ω, |(A ω a a).re| ^ r ∂P) :=
      cumulantRemainderCoeff_nonneg L _ fun r ↦ integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) r
    have hcr_nn := cumulantRemConst_nonneg L hdata.hμ_nonneg
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hpow_le : (Real.sqrt N)⁻¹ ^ (L + 1) ≤ (N : ℝ) * (Real.sqrt N)⁻¹ ^ (L + 1) :=
      le_mul_of_one_le_left (by positivity) h1N
    calc ‖E_diag - G1_diag - C_diag‖
        ≤ (K_good_rem + K_bad_rem * P.real E_goodᶜ) *
            (cumulantRemConst L μ * (Real.sqrt N)⁻¹ ^ (L + 1)) :=
          hsc.trans (mul_le_mul hI1 hC1 hnn1 (by positivity))
      _ ≤ (K_good_rem + K_bad_rem * P.real E_goodᶜ) *
            (cumulantRemConst L μ * ((N : ℝ) * (Real.sqrt N)⁻¹ ^ (L + 1))) := by gcongr
      _ = cumulantRemConst L μ * (K_good_rem * ((N : ℝ) * (Real.sqrt N)⁻¹ ^ (L + 1))) +
          K_bad_rem * cumulantRemConst L μ * P.real E_goodᶜ *
            ((N : ℝ) * (Real.sqrt N)⁻¹ ^ (L + 1)) := by ring
      _ ≤ cumulantRemConst L μ * (C_rem * Ψ ^ (2 * p)) +
          K_bad_rem * cumulantRemConst L μ * P.real E_goodᶜ * 1 := by gcongr
      _ = C_rem * cumulantRemConst L μ * Ψ ^ (2 * p) +
          K_bad_rem * cumulantRemConst L μ * P.real E_goodᶜ := by ring
  -- Piece 3: `ℓ = 1` off-diagonal cancellation + Ward Q-derivative
  have hPiece3 : ‖(∑ k ∈ Finset.univ.erase a, G1_off k) + T_m‖ ≤
      (1 + 4 * (2 * p : ℝ)) * H +
      (2 ^ (2 * p) + (2 * p : ℝ) * 2 ^ (4 * p + 1)) * BAD * P.real E_goodᶜ := by
    have hG1_int (k : Fin N) : Integrable (fun ω ↦
        ((2 * (N : ℝ))⁻¹ : ℂ) *
          (deriv (fun t : ℝ ↦ resMulQ z a b k p (M ω + t • Matrix.symmElementary a k)) 0 +
            Complex.I * deriv (fun t : ℝ ↦ resMulQ z a b k p
              (M ω + t • Matrix.skewHermitianElementary a k)) 0)) P := by
      have h1m : Measurable (fun ω ↦
          deriv (fun t : ℝ ↦ resMulQ z a b k p (M ω + t • Matrix.symmElementary a k)) 0) := by
        have hcont := continuous_iteratedDeriv_resMulQ_zero
          (Matrix.isHermitian_symmElementary a k) hz.ne' a b k hp 1
        have heq : (fun ω ↦
            deriv (fun t : ℝ ↦ resMulQ z a b k p (M ω + t • Matrix.symmElementary a k)) 0) =
            (fun Y ↦ iteratedDeriv 1 (fun t : ℝ ↦
              resMulQ z a b k p (hermPart Y + t • Matrix.symmElementary a k)) 0) ∘ M :=
          funext fun ω ↦ by simp [iteratedDeriv_one, hermPart_eq_self (hM_herm ω)]
        rw [heq]; exact hcont.measurable.comp hM_meas
      have h2m : Measurable (fun ω ↦
          deriv (fun t : ℝ ↦ resMulQ z a b k p
            (M ω + t • Matrix.skewHermitianElementary a k)) 0) := by
        have hcont := continuous_iteratedDeriv_resMulQ_zero
          (Matrix.isHermitian_skewHermitianElementary a k) hz.ne' a b k hp 1
        have heq : (fun ω ↦
            deriv (fun t : ℝ ↦ resMulQ z a b k p
              (M ω + t • Matrix.skewHermitianElementary a k)) 0) =
            (fun Y ↦ iteratedDeriv 1 (fun t : ℝ ↦
              resMulQ z a b k p (hermPart Y + t • Matrix.skewHermitianElementary a k)) 0) ∘ M :=
          funext fun ω ↦ by simp [iteratedDeriv_one, hermPart_eq_self (hM_herm ω)]
        rw [heq]; exact hcont.measurable.comp hM_meas
      obtain ⟨K1, hK1⟩ := exists_bound_iteratedDeriv_resMulQ hN hz a b k hp _
        (Matrix.isHermitian_symmElementary a k) 1
      obtain ⟨K2, hK2⟩ := exists_bound_iteratedDeriv_resMulQ hN hz a b k hp _
        (Matrix.isHermitian_skewHermitianElementary a k) 1
      refine (integrable_const ((2 * (N : ℝ))⁻¹ * (K1 + K2))).mono'
        (measurable_const.mul (h1m.add (measurable_const.mul h2m))).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      rw [norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_natCast]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
      rw [norm_mul, Complex.norm_I, one_mul]
      exact add_le_add
        (by simpa [iteratedDeriv_one, hermPart_eq_self (hM_herm ω)] using hK1 (M ω) 0)
        (by simpa [iteratedDeriv_one, hermPart_eq_self (hM_herm ω)] using hK2 (M ω) 0)
    have hcomb_eq : (∑ k ∈ Finset.univ.erase a, G1_off k) + T_m =
        ∫ ω, ((∑ k ∈ Finset.univ.erase a, ((2 * (N : ℝ))⁻¹ : ℂ) *
          (deriv (fun t : ℝ ↦ resMulQ z a b k p (M ω + t • Matrix.symmElementary a k)) 0 +
            Complex.I * deriv (fun t : ℝ ↦ resMulQ z a b k p
              (M ω + t • Matrix.skewHermitianElementary a k)) 0)) +
          normTrace (M ω) z * resMulQ z a b a p (M ω)) ∂P := by
      have hpull (k : Fin N) : G1_off k = ∫ ω, ((2 * (N : ℝ))⁻¹ : ℂ) *
          (deriv (fun t : ℝ ↦ resMulQ z a b k p (M ω + t • Matrix.symmElementary a k)) 0 +
            Complex.I * deriv (fun t : ℝ ↦ resMulQ z a b k p
              (M ω + t • Matrix.skewHermitianElementary a k)) 0) ∂P :=
        (integral_const_mul _ _).symm
      simp_rw [hpull]
      rw [← integral_finsetSum _ fun k _ ↦ hG1_int k,
        ← integral_add (integrable_finsetSum _ fun k _ ↦ hG1_int k) hm_res_int]
    rw [hcomb_eq]
    simp_rw [fun ω ↦ entry_offDiag_cancel_eq (hM_herm ω) hN hz.ne' a b p]
    refine (norm_integral_le_split hE_meas (by positivity)
      (hH_int.const_mul (1 + 4 * (2 * p : ℝ)))
      (fun ω ↦ mul_nonneg (by positivity) (hH_nn ω))
      (fun ω hω ↦ entry_offDiag_cancel_good_le (hM_herm ω) hN hz hNη hM0 hI0 hCz1 hM0_sq
        hδ0 hδ1 (hE_G ω hω) (hE_I ω hω) (hE_Cz ω hω) a b hp)
      (fun ω ↦ entry_offDiag_cancel_bad_le (hM_herm ω) hN hz hNη a b hp)).trans_eq ?_
    rw [integral_const_mul, hH_val]
  -- Piece 4: `ℓ = 1` diagonal term `G1_diag`
  have hPiece4 : ‖G1_diag‖ ≤
      (c₂ + 1) * (1 + 4 * (2 * p : ℝ)) * H +
      (c₂ + 1) * (2 ^ (2 * p) + (2 * p : ℝ) * 2 ^ (4 * p + 1)) * BAD * P.real E_goodᶜ := by
    have hva_nn : 0 ≤ va := add_nonneg
      (mul_nonneg (sq_nonneg _) (integral_nonneg fun ω ↦ sq_nonneg _)) (by positivity)
    have hva_le : va ≤ (c₂ + 1) / (N : ℝ) := by
      have hc1 : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
      have hs1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
      have h1 : Real.cos θ ^ 2 * ∫ ω, (A ω a a).re ^ 2 ∂P ≤ c₂ / (N : ℝ) :=
        calc Real.cos θ ^ 2 * ∫ ω, (A ω a a).re ^ 2 ∂P
            ≤ 1 * (c₂ / (N : ℝ)) := mul_le_mul hc1 (hdata.hA_re_var_diag a)
              (integral_nonneg fun ω ↦ sq_nonneg _) zero_le_one
          _ = c₂ / (N : ℝ) := one_mul _
      have h2 : Real.sin θ ^ 2 * (N : ℝ)⁻¹ ≤ (N : ℝ)⁻¹ :=
        mul_le_of_le_one_left (inv_nonneg.mpr hNpos.le) hs1
      dsimp only [va]; rw [add_div, one_div]; linarith
    dsimp only [G1_diag]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hva_nn]
    have hint_bd : ‖∫ ω, deriv (fun t : ℝ ↦
          resMulQ z a b a p (M ω + t • Matrix.symmElementary a a)) 0 ∂P‖ ≤
        (N : ℝ) * ((1 + 4 * (2 * p : ℝ)) * H +
          (2 ^ (2 * p) + (2 * p : ℝ) * 2 ^ (4 * p + 1)) * BAD * P.real E_goodᶜ) := by
      refine (norm_integral_le_split hE_meas (by positivity)
        (hH_int.const_mul ((N : ℝ) * (1 + 4 * (2 * p : ℝ))))
        (fun ω ↦ mul_nonneg (by positivity) (hH_nn ω))
        (fun ω hω ↦ entry_diag_deriv_good_le (hM_herm ω) hN hz hNη hM0 hI0 hCz1 hM0_sq
          hδ0 hδ1 (hE_G ω hω) (hE_Cz ω hω) a b hp)
        (fun ω ↦ entry_diag_deriv_bad_le (hM_herm ω) hN hz hNη a b hp)).trans_eq ?_
      rw [integral_const_mul, hH_val]; ring
    calc va * ‖∫ ω, deriv (fun t : ℝ ↦
            resMulQ z a b a p (M ω + t • Matrix.symmElementary a a)) 0 ∂P‖
        ≤ ((c₂ + 1) / (N : ℝ)) * ((N : ℝ) * ((1 + 4 * (2 * p : ℝ)) * H +
            (2 ^ (2 * p) + (2 * p : ℝ) * 2 ^ (4 * p + 1)) * BAD * P.real E_goodᶜ)) :=
          mul_le_mul hva_le hint_bd (norm_nonneg _) (div_nonneg (by linarith [hdata.hc₂_nonneg])
            hNpos.le)
      _ = (c₂ + 1) * (1 + 4 * (2 * p : ℝ)) * H +
          (c₂ + 1) * (2 ^ (2 * p) + (2 * p : ℝ) * 2 ^ (4 * p + 1)) * BAD * P.real E_goodᶜ := by
          field_simp [hNpos.ne']
  -- Piece 5: `2 ≤ ℓ < L` off-diagonal cumulant sum
  have hPiece5 : ‖∑ k ∈ Finset.univ.erase a, C_off k‖ ≤
      2 * (∑ ℓ ∈ Finset.Ico 2 L, momentCumulantBound μ (ℓ + 1) * (8 * p : ℝ) ^ ℓ) * H +
      2 * 2 ^ (4 * p) *
        (∑ ℓ ∈ Finset.Ico 2 L, momentCumulantBound μ (ℓ + 1) * (8 * p : ℝ) ^ ℓ) *
        BAD * P.real E_goodᶜ :=
    entryMom_piece5_le hdata.hμ_nonneg hdata.hA_re_mom hdata.hA_im_mom hM_herm hM_meas
      hN hz hNη hM0 hI0 hCz1 hM0_sq hδ0 hδ1 hE_meas hE_G hE_I hE_Cz hp a b hR_int
  -- Piece 6: `2 ≤ ℓ < L` diagonal cumulant sum
  have hPiece6 : ‖C_diag‖ ≤
      (∑ ℓ ∈ Finset.Ico 2 L, momentCumulantBound μ (ℓ + 1) * (8 * p : ℝ) ^ ℓ) * H +
      2 ^ (4 * p) * (∑ ℓ ∈ Finset.Ico 2 L, momentCumulantBound μ (ℓ + 1) * (8 * p : ℝ) ^ ℓ) *
        BAD * P.real E_goodᶜ :=
    entryMom_piece6_le hdata.hμ_nonneg hdata.hA_re_mom hM_herm hN hz hNη hM0 hI0 hCz1 hM0_sq
      hδ0 hδ1 hE_meas hE_G hE_Cz hp a b hR_int
  -- Combine all 6 pieces and absorb `(1 / 2) * U`!
  have hU_comb : U ≤ W * H + 3 * C_rem * cumulantRemConst L μ * Ψ ^ (2 * p) +
      (3 * K_bad_rem * cumulantRemConst L μ +
       (2 + c₂) * (2 ^ (2 * p) + (2 * p : ℝ) * 2 ^ (4 * p + 1)) * BAD +
       3 * 2 ^ (4 * p) *
         (∑ ℓ ∈ Finset.Ico 2 L, momentCumulantBound μ (ℓ + 1) * (8 * p : ℝ) ^ ℓ) * BAD) *
        P.real E_goodᶜ := by
    have htri : U ≤ ‖∑ k ∈ Finset.univ.erase a, (E_off k - G1_off k - C_off k)‖ +
        ‖E_diag - G1_diag - C_diag‖ + ‖(∑ k ∈ Finset.univ.erase a, G1_off k) + T_m‖ +
        ‖G1_diag‖ + ‖∑ k ∈ Finset.univ.erase a, C_off k‖ + ‖C_diag‖ := by
      refine hU_le.trans ?_
      rw [hsplit_int]
      change ‖(∑ k ∈ Finset.univ.erase a, E_off k) + E_diag + T_m‖ ≤ _
      rw [h6]
      have := norm_add_le ((∑ k ∈ Finset.univ.erase a, (E_off k - G1_off k - C_off k)) +
        (E_diag - G1_diag - C_diag) + ((∑ k ∈ Finset.univ.erase a, G1_off k) + T_m) + G1_diag +
        (∑ k ∈ Finset.univ.erase a, C_off k)) C_diag
      have := norm_add_le ((∑ k ∈ Finset.univ.erase a, (E_off k - G1_off k - C_off k)) +
        (E_diag - G1_diag - C_diag) + ((∑ k ∈ Finset.univ.erase a, G1_off k) + T_m) + G1_diag)
        (∑ k ∈ Finset.univ.erase a, C_off k)
      have := norm_add_le ((∑ k ∈ Finset.univ.erase a, (E_off k - G1_off k - C_off k)) +
        (E_diag - G1_diag - C_diag) + ((∑ k ∈ Finset.univ.erase a, G1_off k) + T_m)) G1_diag
      have := norm_add_le ((∑ k ∈ Finset.univ.erase a, (E_off k - G1_off k - C_off k)) +
        (E_diag - G1_diag - C_diag)) ((∑ k ∈ Finset.univ.erase a, G1_off k) + T_m)
      have := norm_add_le (∑ k ∈ Finset.univ.erase a, (E_off k - G1_off k - C_off k))
        (E_diag - G1_diag - C_diag)
      linarith
    have hW_eq : W = (1 + 4 * (2 * p : ℝ)) + (c₂ + 1) * (1 + 4 * (2 * p : ℝ)) +
        3 * ∑ ℓ ∈ Finset.Ico 2 L, momentCumulantBound μ (ℓ + 1) * (8 * p : ℝ) ^ ℓ := by
      dsimp only [W, L]; rw [entryMomWeight_def]
    have hWH_exp : W * H = ((1 + 4 * (2 * p : ℝ)) + (c₂ + 1) * (1 + 4 * (2 * p : ℝ)) +
        3 * ∑ ℓ ∈ Finset.Ico 2 L, momentCumulantBound μ (ℓ + 1) * (8 * p : ℝ) ^ ℓ) * H := by
      rw [hW_eq]
    linarith [htri, hPiece1, hPiece2, hPiece3, hPiece4, hPiece5, hPiece6, hWH_exp]
  have hres := entryMom_absorb hdata.hc₂_nonneg hdata.hμ_nonneg hBAD_nn measureReal_nonneg hU_comb
  simpa only [BAD, mul_assoc] using hres

end EntryMomTheorem

end ProbabilityTheory
