/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.BoundaryCancel

/-!
# JLO Transgression Recursion, Telescoping Pairing, and Local Index Identity

Completes the Connes--Moscovici local index identity for any self-adjoint matrix projection
`e : Matrix (Fin r) (Fin r) A` over a unital even regular spectral triple `E` with discrete
dimension spectrum:

1. **Higher-degree transgression recursion (`shiftBracket_zero_eq_transgression`)**:
   for `q ≥ 1`, `shiftBracket 0 t (evenJloTuple q) 0 = (2⁻¹) * oddJloInt (q - 1) t +`
   `(2 q + 1) t * oddJloInt q t`.
2. **Telescoping truncated JLO pairing (`rawTruncatedJloPairing_eq_index_add_rem`)**:
   for every `M : ℕ` and `t > 0`, `rawTruncatedJloPairing E_r b_r lam_r M e t` equals
   `((projChiralDirac E_r P).index : ℂ)` plus `c_M (2 M + 1) t^(M + 1) oddJloInt M t`.
3. **Local index theorem (`isFredholm_and_index_projChiralDirac_eq_chernConnesPairing`)**:
   choosing `M` large enough that `2 M ≥ p` and `M + 1 - q₀ ≥ 1`, the remainder is `O(t)` on
   `(0, 1]` and hence has Mellin residue `0`, forcing `index = chernConnesPairing φ e`.
-/

public section
noncomputable section

open Complex Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace PaperLib
open PaperLib.Analysis.KasparovAssembly.ConnesMoscovici
open scoped ENNReal NNReal InnerProductSpace ComplexStarModule ComplexOrder Matrix lp

namespace TauCeti
namespace ConnesMoscovici

section TransgressionRecursion

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma intervalIntegrable_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  have hfun : (∑ i ∈ s, f i) = fun x ↦ ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_apply x s f
  rw [← hfun]
  exact IntervalIntegrable.sum s h

private lemma intervalIntegrable_mul_shiftBracket_zero {κ : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H)
    (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) {w : ℝ → ℂ} (hw : ContinuousOn w (Set.Icc 0 1)) :
    IntervalIntegrable (fun s ↦ w s * shiftBracket hD hcomp hV s t X 0) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  set f : ℕ → ℝ → ℂ := fun n s ↦
    w s * shiftBracket hD hcomp hV s t X (fun _ ↦ 1 / ((n : ℝ) + 1))
  have hmeas_n : ∀ n, AEStronglyMeasurable (f n) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := fun n ↦
    ((hw.mul ((continuousOn_shiftBracket hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV ht.le X
      (fun _ ↦ by positivity)).mono
        (Set.Icc_subset_Icc (by norm_num) (by norm_num)))).mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hseq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun n ↦ Set.mem_Ioi.mpr (by positivity))
  have hmeas : AEStronglyMeasurable
      (fun s ↦ w s * shiftBracket hD hcomp hV s t X 0) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas_n <|
      (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ by
        have hs2 : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hlim := tendsto_shiftBracket_linear_nhdsGT_zero hD hcomp b₀ lam₀ heig₀ hfin hs₀
          hsumm hV hs2 ht X (c := fun _ ↦ 1) (fun _ ↦ zero_le_one)
        have hlim' : Tendsto (fun n : ℕ ↦
            shiftBracket hD hcomp hV s t X (fun _ ↦ 1 / ((n : ℝ) + 1))) atTop
            (𝓝 (shiftBracket hD hcomp hV s t X 0)) := by
          simpa only [Function.comp_def, one_mul] using hlim.comp hseq
        exact tendsto_const_nhds.mul hlim')
  obtain ⟨Cw, hCw⟩ := (isCompact_Icc.image_of_continuousOn hw.norm).bddAbove
  set q₀ : ℝ := s₀ / 2 + 1
  set B : ℝ := 2 * ((hfin.toFinset.card : ℝ) +
    (∑' k : κ, if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)) *
      ((2 + 2 * ‖(2 : ℝ) • V‖ ^ 2) * 2) ^ (s₀ / 2))
  set C_sb : ℝ := (1 / (m.factorial : ℝ)) * ((∏ i, ‖X i‖) *
    ((1 + (Nat.ceil q₀).factorial) * B * Real.exp (t + ∑ i, (0 : Fin (m + 1) → ℝ) i) *
      (t / ((m + 1 : ℕ) : ℝ)) ^ (-q₀)))
  refine (integrableOn_const (C := max Cw 0 * C_sb) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ ?_)
  have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hs
  have hs2 : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsb : ‖shiftBracket hD hcomp hV s t X 0‖ ≤ C_sb := by
    simpa only [C_sb, B, q₀] using
      norm_shiftBracket_le hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs2 ht X (δ := 0)
        (fun _ ↦ le_rfl)
  rw [norm_mul]
  exact mul_le_mul ((hCw ⟨s, hs_icc, rfl⟩).trans (le_max_left _ _)) hsb
    (norm_nonneg _) (le_max_right _ _)

/-- **Higher-degree JLO transgression recursion**: for `q ≥ 1` and `t > 0`,
`shiftBracket 0 t (evenJloTuple q) 0 = (2⁻¹) * oddJloInt (q - 1) t + (2 q + 1) t * oddJloInt q t`.
-/
theorem shiftBracket_zero_eq_transgression {κ : Type*} (E : EvenSpectralTriple A H)
    {P : H →L[ℂ] H} (hP_sa : IsSelfAdjoint P) (hP_idemp : P * P = P)
    (hγP : Commute E.grading P) (hP : E.dirac.IsOperatorLipschitz P)
    (hcomp : E.dirac.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H) (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ E.dirac.domain, E.dirac ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {t : ℝ} (ht : 0 < t) {q : ℕ} (hq : 1 ≤ q) :
    shiftBracket E.isSelfAdjoint_dirac hcomp
        (isSelfAdjoint_decouplingPerturb E hP_sa hP_idemp hP) 0 t (evenJloTuple E hP q) 0 =
      (2⁻¹ : ℂ) * oddJloInt E hP_sa hP_idemp hP hcomp (q - 1) t +
        ((2 * q + 1 : ℕ) : ℂ) * (t : ℂ) * oddJloInt E hP_sa hP_idemp hP hcomp q t := by
  set V := decouplingPerturb E P hP
  set K := E.dirac.commutatorCLM E.dense_domain hP
  set R : H →L[ℂ] H := P - (2⁻¹ : ℂ) • 1
  set hV := isSelfAdjoint_decouplingPerturb E hP_sa hP_idemp hP
  set m : ℕ := 2 * q
  set X : Fin (m + 1) → (H →L[ℂ] H) := evenJloTuple E hP q
  set w : ℝ → ℂ := fun s ↦ ((1 - s : ℝ) : ℂ) ^ m
  set w₁ : ℝ → ℂ := fun s ↦ ((1 - s : ℝ) : ℂ) ^ (m - 1)
  set w' : ℝ → ℂ := fun s ↦ -(m : ℂ) * w₁ s
  have hm_pos : 1 ≤ m := by dsimp [m]; omega
  have hw_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt w (w' s) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ ((1 - u : ℝ) : ℂ)) (-1 : ℂ) s := by
      simpa using ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).ofReal_comp
    have h2 := h1.pow m
    convert h2 using 1
    dsimp only [w', w₁]; ring
  have hw₁_cont : ContinuousOn w₁ (Set.Icc 0 1) :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).pow (m - 1)).continuousOn
  have hw_cont : ContinuousOn w (Set.Icc 0 1) :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).pow m).continuousOn
  have hw'_cont : ContinuousOn w' (Set.Icc 0 1) := continuousOn_const.mul hw₁_cont
  have hftc := shiftBracket_two_eps_ftc_split E.isSelfAdjoint_dirac hcomp b₀ lam₀ heig₀ hfin hs₀
    hsumm hV ht X hw_deriv hw'_cont
  -- Limit of endpoint difference `w 1 * B(1) - w 0 * B(0) → -B(0)`.
  have hlim_end : Tendsto (fun ε : ℝ ↦
      w 1 * shiftBracket E.isSelfAdjoint_dirac hcomp hV 1 t X (fun _ ↦ 2 * ε) -
        w 0 * shiftBracket E.isSelfAdjoint_dirac hcomp hV 0 t X (fun _ ↦ 2 * ε))
      (𝓝[>] 0) (𝓝 (-shiftBracket E.isSelfAdjoint_dirac hcomp hV 0 t X 0)) := by
    have hw1 : w 1 = 0 := by simp [w, zero_pow (by omega : m ≠ 0)]
    have hw0 : w 0 = 1 := by simp [w]
    simp only [hw1, hw0, zero_mul, one_mul, zero_sub]
    exact (tendsto_shiftBracket_linear_nhdsGT_zero E.isSelfAdjoint_dirac hcomp b₀ lam₀ heig₀ hfin
      hs₀ hsumm hV (by norm_num) ht X (c := fun _ ↦ 2) (fun _ ↦ by norm_num)).neg
  -- Limit of `∫ w' * shiftBracket s t X (2ε)`.
  have hlim_w' : Tendsto (fun ε : ℝ ↦
      ∫ s in (0 : ℝ)..1, w' s *
        shiftBracket E.isSelfAdjoint_dirac hcomp hV s t X (fun _ ↦ 2 * ε))
      (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..1, w' s *
        shiftBracket E.isSelfAdjoint_dirac hcomp hV s t X 0)) :=
    tendsto_intervalIntegral_shiftBracket_linear E.isSelfAdjoint_dirac hcomp b₀ lam₀ heig₀ hfin
      hs₀ hsumm hV ht X (c := fun _ ↦ 2) (fun _ ↦ by norm_num) hw'_cont
  -- Rewrite the `∑ j, ∫ w * (a_j j.castSucc + a_j j.succ)` term using `fin_alt_sum_pair_eq`.
  let U : Fin (m + 1) → Fin (m + 2) → (H →L[ℂ] H) :=
    fun j ↦ Fin.insertNth (α := fun _ ↦ H →L[ℂ] H) j.succ V X
  let Y : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → (H →L[ℂ] H) :=
    fun j k ↦ Fin.removeNth (α := fun _ ↦ H →L[ℂ] H) k.succ (U j)
  let I_grad : ℝ → ℂ := fun ε ↦
    (t : ℂ) * ∑ j : Fin (m + 1), ((-1 : ℂ) ^ j.val) *
      ∫ s in (0 : ℝ)..1, (-(((1 - s : ℝ) : ℂ) ^ (m + 1))) *
        shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
          (Function.update (U j) 0 (E.grading * K)) (splitShift m j ε)
  let I_R : ℝ → ℂ := fun ε ↦
    ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j, ((-1 : ℂ) ^ (j.val + k.val)) *
      ∫ s in (0 : ℝ)..1, w₁ s *
        shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
          (Function.update (Y j k) k
            (Y j k k * heatS E.isSelfAdjoint_dirac hcomp hV s (splitCoeff m j k.castSucc * ε) * R))
          (fun i ↦ Fin.removeNth (α := fun _ ↦ ℝ) k.castSucc (splitCoeff m j) i * ε)
  let I_L : ℝ → ℂ := fun ε ↦
    ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j, ((-1 : ℂ) ^ (j.val + k.val)) *
      ∫ s in (0 : ℝ)..1, w₁ s *
        shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
          (Function.update (Y j k) (finRotate (m + 1) k)
            (R * heatS E.isSelfAdjoint_dirac hcomp hV s (splitCoeff m j k.succ * ε) *
              Y j k (finRotate (m + 1) k)))
          (fun i ↦ Fin.removeNth (α := fun _ ↦ ℝ) k.succ (splitCoeff m j) i * ε)
  have hmain_eq : ∀ ε : ℝ, 0 < ε →
      (t : ℂ) * ∑ j : Fin (m + 1), ∫ s in (0 : ℝ)..1, w s *
          (shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t (U j) (splitShift m j ε)
              j.castSucc +
            shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t (U j) (splitShift m j ε)
              j.succ) =
        I_grad ε - (I_R ε - I_L ε) := by
    intro ε hε
    have hδ_pos : ∀ j i, 0 < splitShift m j ε i := fun j i ↦ splitShift_pos m j hε i
    have hdb_int : ∀ (j : Fin (m + 1)) (r : Fin (m + 2)),
        IntervalIntegrable (fun s ↦ w s *
          shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t (U j) (splitShift m j ε) r)
          volume 0 1 := fun j r ↦
      (hw_cont.mul ((continuousOn_shiftDiracBracket E.isSelfAdjoint_dirac hcomp b₀ lam₀ heig₀ hfin
        hs₀ hsumm hV ht.le (U j) (hδ_pos j) r).mono
          (Set.Icc_subset_Icc (by norm_num) (by norm_num)))).intervalIntegrable_of_Icc zero_le_one
    have hj_eq : ∀ j : Fin (m + 1),
        (t : ℂ) * ∫ s in (0 : ℝ)..1, w s *
            (shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t (U j) (splitShift m j ε)
                j.castSucc +
              shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t (U j) (splitShift m j ε)
                j.succ) =
          (t : ℂ) * (((-1 : ℂ) ^ j.val) *
            ∫ s in (0 : ℝ)..1, (-(((1 - s : ℝ) : ℂ) ^ (m + 1))) *
              shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
                (Function.update (U j) 0 (E.grading * K)) (splitShift m j ε)) -
          ∑ k ∈ Finset.univ.erase j, ((-1 : ℂ) ^ (j.val + k.val)) *
            ((∫ s in (0 : ℝ)..1, w₁ s *
                shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
                  (Function.update (Y j k) k
                    (Y j k k * heatS E.isSelfAdjoint_dirac hcomp hV s
                      (splitCoeff m j k.castSucc * ε) * R))
                  (fun i ↦ Fin.removeNth (α := fun _ ↦ ℝ) k.castSucc (splitCoeff m j) i * ε)) -
             (∫ s in (0 : ℝ)..1, w₁ s *
                shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
                  (Function.update (Y j k) (finRotate (m + 1) k)
                    (R * heatS E.isSelfAdjoint_dirac hcomp hV s
                      (splitCoeff m j k.succ * ε) * Y j k (finRotate (m + 1) k)))
                  (fun i ↦ Fin.removeNth (α := fun _ ↦ ℝ) k.succ (splitCoeff m j) i * ε))) := by
      intro j
      have hpoint : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          w s * (shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t (U j) (splitShift m j ε)
              j.castSucc +
            shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t (U j) (splitShift m j ε)
              j.succ) =
            ((-1 : ℂ) ^ j.val) * (w s * (shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t
                (U j) (splitShift m j ε) (Fin.last (m + 1)) +
              shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t (U j) (splitShift m j ε) 0)) -
            ∑ k ∈ Finset.univ.erase j, ((-1 : ℂ) ^ (j.val + k.val)) *
              (w s * (shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t (U j)
                  (splitShift m j ε) k.castSucc +
                shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t (U j)
                  (splitShift m j ε) k.succ)) := fun s _ ↦ by
        rw [fin_alt_sum_pair_eq (fun r ↦
          shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t (U j) (splitShift m j ε) r) j,
          mul_sub, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hpair_int : ∀ r₁ r₂ : Fin (m + 2),
          IntervalIntegrable (fun s ↦ w s *
            (shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t (U j) (splitShift m j ε) r₁ +
             shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t (U j) (splitShift m j ε) r₂))
            volume 0 1 := fun r₁ r₂ ↦ by
        have := (hdb_int j r₁).add (hdb_int j r₂)
        exact this.congr fun s _ ↦ by simp [mul_add]
      have hsum_int : IntervalIntegrable (fun s ↦ ∑ k ∈ Finset.univ.erase j,
          ((-1 : ℂ) ^ (j.val + k.val)) *
            (w s * (shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t (U j)
                (splitShift m j ε) k.castSucc +
              shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t (U j)
                (splitShift m j ε) k.succ))) volume 0 1 :=
        intervalIntegrable_finsetSum (Finset.univ.erase j) _
          fun k _ ↦ (hpair_int k.castSucc k.succ).const_mul ((-1 : ℂ) ^ (j.val + k.val))
      rw [intervalIntegral.integral_congr
          (fun s hs ↦ hpoint s (by rwa [Set.uIcc_of_le zero_le_one] at hs)),
        intervalIntegral.integral_sub
          ((hpair_int (Fin.last (m + 1)) 0).const_mul _) hsum_int,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum fun k _ ↦ (hpair_int k.castSucc k.succ).const_mul _,
        mul_sub, Finset.mul_sum]
      congr 1
      · congr 2
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        have hU0 : U j 0 = E.grading * R := by
          have hs0 : j.succ.succAbove (0 : Fin (m + 1)) = 0 :=
            Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)
          dsimp only [U]
          rw [← hs0, Fin.insertNth_apply_succAbove]
          exact evenJloTuple_zero E hP q
        have hanti : ∀ y : (perturbDirac E.dirac V s).domain,
            ∃ hUy : U j 0 y ∈ (perturbDirac E.dirac V s).domain,
              perturbDirac E.dirac V s ⟨U j 0 y, hUy⟩ + U j 0 (perturbDirac E.dirac V s y) =
                (-(((1 - s : ℝ) : ℂ) • (E.grading * K))) y := fun y ↦ by
          rw [hU0]
          simpa only [mul_smul_comm] using
            perturbDirac_anticomm_grading_mul E hγP hP s (perturbDirac_comm_R E hP_idemp hP s) y
        rw [shiftDiracBracket_grading_zero E.isSelfAdjoint_dirac hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm
          hV ht.le (U j) hanti (hδ_pos j),
          show -(((1 - s : ℝ) : ℂ) • (E.grading * K)) = (-((1 - s : ℝ) : ℂ)) • (E.grading * K) by
            rw [neg_smul],
          shiftBracket_update_smul]
        dsimp only [w]
        rw [pow_succ]; ring
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
        rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (t : ℂ), mul_assoc,
          ← intervalIntegral.integral_const_mul]
        congr 1
        have hR_int : IntervalIntegrable (fun s ↦ w₁ s *
            shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
              (Function.update (Y j k) k
                (Y j k k * heatS E.isSelfAdjoint_dirac hcomp hV s
                  (splitCoeff m j k.castSucc * ε) * R))
              (fun i ↦ Fin.removeNth (α := fun _ ↦ ℝ) k.castSucc (splitCoeff m j) i * ε))
            volume 0 1 :=
          (hw₁_cont.mul (continuousOn_shiftBracket_mul_right E.isSelfAdjoint_dirac hcomp b₀ lam₀
            heig₀ hfin hs₀ hsumm hV ht (Y j k) k R
            (fun i ↦ mul_pos (splitCoeff_pos m j _) hε)
            (mul_pos (splitCoeff_pos m j _) hε))).intervalIntegrable_of_Icc zero_le_one
        have hL_int : IntervalIntegrable (fun s ↦ w₁ s *
            shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
              (Function.update (Y j k) (finRotate (m + 1) k)
                (R * heatS E.isSelfAdjoint_dirac hcomp hV s
                  (splitCoeff m j k.succ * ε) * Y j k (finRotate (m + 1) k)))
              (fun i ↦ Fin.removeNth (α := fun _ ↦ ℝ) k.succ (splitCoeff m j) i * ε))
            volume 0 1 :=
          (hw₁_cont.mul (continuousOn_shiftBracket_mul_left E.isSelfAdjoint_dirac hcomp b₀ lam₀
            heig₀ hfin hs₀ hsumm hV ht (Y j k) (finRotate (m + 1) k) R
            (fun i ↦ mul_pos (splitCoeff_pos m j _) hε)
            (mul_pos (splitCoeff_pos m j _) hε))).intervalIntegrable_of_Icc zero_le_one
        rw [← intervalIntegral.integral_sub hR_int hL_int]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        have hw_split : w s = w₁ s * ((1 - s : ℝ) : ℂ) := by
          dsimp only [w, w₁]
          rw [← pow_succ, Nat.sub_add_cancel hm_pos]
        have hins := insertNth_K_removeNth_eq E hP q hjk
        have hins_smul : Fin.insertNth (α := fun _ ↦ H →L[ℂ] H) k.succ
              (((1 - s : ℝ) : ℂ) • K) (Y j k) =
            Function.update (U j) k.succ (((1 - s : ℝ) : ℂ) • K) := by
          funext i
          by_cases hi : i = k.succ
          · subst hi; simp
          · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
            rw [Fin.insertNth_apply_succAbove, Function.update_of_ne hi]
            rfl
        have hUk : Function.update (U j) k.succ K = U j := by
          dsimp only [U]
          rw [← hins]; funext i; by_cases hi : i = k.succ
          · subst hi; simp [K]
          · simp [hi]
        have hsm1 : ((1 - s : ℝ) : ℂ) *
              shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t (U j) (splitShift m j ε)
                k.castSucc =
            shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t
              (Fin.insertNth (α := fun _ ↦ H →L[ℂ] H) k.succ (((1 - s : ℝ) : ℂ) • K) (Y j k))
              (splitShift m j ε) k.castSucc := by
          rw [hins_smul, shiftDiracBracket_update_smul, hUk]
        have hsm2 : ((1 - s : ℝ) : ℂ) *
              shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t (U j) (splitShift m j ε)
                k.succ =
            shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t
              (Fin.insertNth (α := fun _ ↦ H →L[ℂ] H) k.succ (((1 - s : ℝ) : ℂ) • K) (Y j k))
              (splitShift m j ε) k.succ := by
          rw [hins_smul, shiftDiracBracket_update_smul, hUk]
        have hftc_k := shiftDiracBracket_ftc E.isSelfAdjoint_dirac hcomp b₀ lam₀ heig₀ hfin hs₀
          hsumm hV ht (Y j k) k (perturbDirac_comm_R E hP_idemp hP s) (hδ_pos j)
        have hd_rm1 : Fin.removeNth (α := fun _ ↦ ℝ) k.castSucc (splitShift m j ε) =
            fun i ↦ Fin.removeNth (α := fun _ ↦ ℝ) k.castSucc (splitCoeff m j) i * ε := by
          funext i; simp [Fin.removeNth, splitShift_apply]
        have hd_rm2 : Fin.removeNth (α := fun _ ↦ ℝ) k.succ (splitShift m j ε) =
            fun i ↦ Fin.removeNth (α := fun _ ↦ ℝ) k.succ (splitCoeff m j) i * ε := by
          funext i; simp [Fin.removeNth, splitShift_apply]
        rw [hd_rm1, hd_rm2, splitShift_apply, splitShift_apply] at hftc_k
        calc (t : ℂ) * (w s *
              (shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t (U j) (splitShift m j ε)
                  k.castSucc +
                shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t (U j) (splitShift m j ε)
                  k.succ))
            = w₁ s * ((t : ℂ) *
                (((1 - s : ℝ) : ℂ) *
                    shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t (U j) (splitShift m j ε)
                      k.castSucc +
                  ((1 - s : ℝ) : ℂ) *
                    shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t (U j) (splitShift m j ε)
                      k.succ)) := by rw [hw_split]; ring
          _ = w₁ s * ((t : ℂ) *
                (shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t
                    (Fin.insertNth (α := fun _ ↦ H →L[ℂ] H) k.succ (((1 - s : ℝ) : ℂ) • K)
                      (Y j k)) (splitShift m j ε) k.castSucc +
                  shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t
                    (Fin.insertNth (α := fun _ ↦ H →L[ℂ] H) k.succ (((1 - s : ℝ) : ℂ) • K)
                      (Y j k)) (splitShift m j ε) k.succ)) := by rw [hsm1, hsm2]
          _ = _ := by rw [hftc_k, mul_sub]
    rw [Finset.mul_sum]
    simp_rw [hj_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.mul_sum]
    dsimp only [I_grad, I_R, I_L]
    congr 1
    · rw [Finset.mul_sum]
    · simp_rw [mul_sub, Finset.sum_sub_distrib]
  -- Limits of `I_grad`, `I_R`, `I_L` as `ε → 0⁺`.
  have hlim_grad : Tendsto I_grad (𝓝[>] 0)
      (𝓝 (((2 * q + 1 : ℕ) : ℂ) * (t : ℂ) * oddJloInt E hP_sa hP_idemp hP hcomp q t)) := by
    have hw_odd : ContinuousOn (fun s : ℝ ↦ -(((1 - s : ℝ) : ℂ) ^ (m + 1))) (Set.Icc 0 1) :=
      (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).pow
        (m + 1)).neg).continuousOn
    have hlim_j : ∀ j : Fin (m + 1), Tendsto (fun ε : ℝ ↦
        ((-1 : ℂ) ^ j.val) * ∫ s in (0 : ℝ)..1, (-(((1 - s : ℝ) : ℂ) ^ (m + 1))) *
          shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
            (Function.update (U j) 0 (E.grading * K)) (splitShift m j ε))
        (𝓝[>] 0) (𝓝 (oddJloInt E hP_sa hP_idemp hP hcomp q t)) := by
      intro j
      have h1 := (tendsto_intervalIntegral_shiftBracket_linear E.isSelfAdjoint_dirac hcomp b₀ lam₀
        heig₀ hfin hs₀ hsumm hV ht (Function.update (U j) 0 (E.grading * K))
        (c := splitCoeff m j) (splitCoeff_pos m j) hw_odd).const_mul ((-1 : ℂ) ^ j.val)
      have hval : ((-1 : ℂ) ^ j.val) * ∫ s in (0 : ℝ)..1, (-(((1 - s : ℝ) : ℂ) ^ (m + 1))) *
            shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
              (Function.update (U j) 0 (E.grading * K)) 0 =
          oddJloInt E hP_sa hP_idemp hP hcomp q t := by
        rw [← intervalIntegral.integral_const_mul, oddJloInt_def]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hs
        have hs2 : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rw [shiftBracket_grading_K_V_eq_odd E hP_sa hP_idemp hγP hP hcomp b₀ lam₀ heig₀ hfin hs₀
          hsumm hs2 ht q j]
        have hsign : ((-1 : ℂ) ^ j.val) * ((-1 : ℂ) ^ (j.val + 1)) = -1 := by
          rw [pow_succ, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
        dsimp only [m]
        linear_combination ((((1 - s : ℝ) : ℂ) ^ (2 * q + 1)) *
          shiftBracket E.isSelfAdjoint_dirac hcomp hV s t (oddJloTuple E hP q) 0) * (-hsign)
      have hsplit : ∀ ε, splitShift m j ε = fun i ↦ splitCoeff m j i * ε :=
        fun ε ↦ funext (splitShift_apply m j ε)
      simpa only [hsplit, hval] using h1
    have hsum := (tendsto_finsetSum Finset.univ fun j _ ↦ hlim_j j).const_mul (t : ℂ)
    have hsum_val : (t : ℂ) * ∑ _j : Fin (m + 1), oddJloInt E hP_sa hP_idemp hP hcomp q t =
        ((2 * q + 1 : ℕ) : ℂ) * (t : ℂ) * oddJloInt E hP_sa hP_idemp hP hcomp q t := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, m]; ring
    simpa only [I_grad, hsum_val] using hsum
  have hsubIcc : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (-2) 2 :=
    Set.Icc_subset_Icc (by norm_num) (by norm_num)
  have hlim_R : Tendsto I_R (𝓝[>] 0)
      (𝓝 (-(4⁻¹ : ℂ) * oddJloInt E hP_sa hP_idemp hP hcomp (q - 1) t +
        (q : ℂ) * ∫ s in (0 : ℝ)..1, w₁ s *
          shiftBracket E.isSelfAdjoint_dirac hcomp hV s t X 0)) := by
    have h1 : Tendsto I_R (𝓝[>] 0) (𝓝 (∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j,
        ((-1 : ℂ) ^ (j.val + k.val)) * ∫ s in (0 : ℝ)..1, w₁ s *
          shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
            (Function.update (Y j k) k (Y j k k * R)) 0)) :=
      tendsto_finsetSum Finset.univ fun j _ ↦ tendsto_finsetSum (Finset.univ.erase j) fun k _ ↦
        (tendsto_intervalIntegral_shiftBracket_mul_right E.isSelfAdjoint_dirac hcomp b₀ lam₀ heig₀
          hfin hs₀ hsumm hV ht (Y j k) k R
          (fun i ↦ splitCoeff_pos m j _) (splitCoeff_pos m j _) hw₁_cont).const_mul _
    have hval : ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j,
          ((-1 : ℂ) ^ (j.val + k.val)) * ∫ s in (0 : ℝ)..1, w₁ s *
            shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
              (Function.update (Y j k) k (Y j k k * R)) 0 =
        -(4⁻¹ : ℂ) * oddJloInt E hP_sa hP_idemp hP hcomp (q - 1) t +
          (q : ℂ) * ∫ s in (0 : ℝ)..1, w₁ s *
            shiftBracket E.isSelfAdjoint_dirac hcomp hV s t X 0 := by
      have hint_jk : ∀ j k, IntervalIntegrable (fun s ↦ ((-1 : ℂ) ^ (j.val + k.val)) *
          (w₁ s * shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
            (Function.update (Y j k) k (Y j k k * R)) 0)) volume 0 1 := fun j k ↦
        (intervalIntegrable_mul_shiftBracket_zero E.isSelfAdjoint_dirac hcomp b₀ lam₀ heig₀ hfin
          hs₀ hsumm hV ht _ hw₁_cont).const_mul _
      have hint_odd : IntervalIntegrable (fun s ↦ -(4⁻¹ : ℂ) * (w₁ s *
          shiftBracket E.isSelfAdjoint_dirac hcomp hV s t (oddJloTuple E hP (q - 1)) 0))
          volume 0 1 :=
        (intervalIntegrable_mul_shiftBracket_zero E.isSelfAdjoint_dirac hcomp b₀ lam₀ heig₀ hfin
          hs₀ hsumm hV ht _ hw₁_cont).const_mul _
      have hint_ev : IntervalIntegrable (fun s ↦ (q : ℂ) * (w₁ s *
          shiftBracket E.isSelfAdjoint_dirac hcomp hV s t X 0)) volume 0 1 :=
        (intervalIntegrable_mul_shiftBracket_zero E.isSelfAdjoint_dirac hcomp b₀ lam₀ heig₀ hfin
          hs₀ hsumm hV ht _ hw₁_cont).const_mul _
      have hw₁_fn : ∀ s, ((1 - s : ℝ) : ℂ) ^ (2 * (q - 1) + 1) = w₁ s := fun s ↦ by
        dsimp only [w₁, m]; congr 1; omega
      have hinner : ∀ j : Fin (m + 1),
          (∑ k ∈ Finset.univ.erase j, ((-1 : ℂ) ^ (j.val + k.val)) * ∫ s in (0 : ℝ)..1,
            w₁ s * shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
              (Function.update (Y j k) k (Y j k k * R)) 0) =
          ∫ s in (0 : ℝ)..1, ∑ k ∈ Finset.univ.erase j, ((-1 : ℂ) ^ (j.val + k.val)) *
            (w₁ s * shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
              (Function.update (Y j k) k (Y j k k * R)) 0) := fun j ↦ by
        simp_rw [← intervalIntegral.integral_const_mul]
        exact (intervalIntegral.integral_finsetSum fun k _ ↦ hint_jk j k).symm
      rw [show (∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j,
            ((-1 : ℂ) ^ (j.val + k.val)) * ∫ s in (0 : ℝ)..1,
              w₁ s * shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
                (Function.update (Y j k) k (Y j k k * R)) 0) =
          ∫ s in (0 : ℝ)..1, ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j,
            ((-1 : ℂ) ^ (j.val + k.val)) *
              (w₁ s * shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
                (Function.update (Y j k) k (Y j k k * R)) 0) by
        simp_rw [hinner]
        exact (intervalIntegral.integral_finsetSum fun j _ ↦
          intervalIntegrable_finsetSum (Finset.univ.erase j) _ fun k _ ↦ hint_jk j k).symm]
      rw [oddJloInt_def]
      simp_rw [hw₁_fn]
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hint_odd hint_ev]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hs2 : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hsum_eq := sum_right_boundary_eq E hP_sa hP_idemp hγP hP hcomp b₀ lam₀ heig₀ hfin hs₀
        hsumm hs2 ht hq
      have hfact : ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j,
            ((-1 : ℂ) ^ (j.val + k.val)) *
              (w₁ s * shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
                (Function.update (Y j k) k (Y j k k * R)) 0) =
          w₁ s * ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j,
            ((-1 : ℂ) ^ (j.val + k.val)) *
              shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
                (Function.update (Y j k) k (Y j k k * R)) 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hfact, hsum_eq]; ring
    rwa [hval] at h1
  have hlim_L : Tendsto I_L (𝓝[>] 0)
      (𝓝 ((4⁻¹ : ℂ) * oddJloInt E hP_sa hP_idemp hP hcomp (q - 1) t -
        (q : ℂ) * ∫ s in (0 : ℝ)..1, w₁ s *
          shiftBracket E.isSelfAdjoint_dirac hcomp hV s t X 0)) := by
    have h1 : Tendsto I_L (𝓝[>] 0) (𝓝 (∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j,
        ((-1 : ℂ) ^ (j.val + k.val)) * ∫ s in (0 : ℝ)..1, w₁ s *
          shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
            (Function.update (Y j k) (finRotate (m + 1) k)
              (R * Y j k (finRotate (m + 1) k))) 0)) :=
      tendsto_finsetSum Finset.univ fun j _ ↦ tendsto_finsetSum (Finset.univ.erase j) fun k _ ↦
        (tendsto_intervalIntegral_shiftBracket_mul_left E.isSelfAdjoint_dirac hcomp b₀ lam₀ heig₀
          hfin hs₀ hsumm hV ht (Y j k) (finRotate (m + 1) k) R
          (fun i ↦ splitCoeff_pos m j _) (splitCoeff_pos m j _) hw₁_cont).const_mul _
    have hval : ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j,
          ((-1 : ℂ) ^ (j.val + k.val)) * ∫ s in (0 : ℝ)..1, w₁ s *
            shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
              (Function.update (Y j k) (finRotate (m + 1) k)
                (R * Y j k (finRotate (m + 1) k))) 0 =
        (4⁻¹ : ℂ) * oddJloInt E hP_sa hP_idemp hP hcomp (q - 1) t -
          (q : ℂ) * ∫ s in (0 : ℝ)..1, w₁ s *
            shiftBracket E.isSelfAdjoint_dirac hcomp hV s t X 0 := by
      have hint_jk : ∀ j k, IntervalIntegrable (fun s ↦ ((-1 : ℂ) ^ (j.val + k.val)) *
          (w₁ s * shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
            (Function.update (Y j k) (finRotate (m + 1) k)
              (R * Y j k (finRotate (m + 1) k))) 0)) volume 0 1 := fun j k ↦
        (intervalIntegrable_mul_shiftBracket_zero E.isSelfAdjoint_dirac hcomp b₀ lam₀ heig₀ hfin
          hs₀ hsumm hV ht _ hw₁_cont).const_mul _
      have hint_odd : IntervalIntegrable (fun s ↦ (4⁻¹ : ℂ) * (w₁ s *
          shiftBracket E.isSelfAdjoint_dirac hcomp hV s t (oddJloTuple E hP (q - 1)) 0))
          volume 0 1 :=
        (intervalIntegrable_mul_shiftBracket_zero E.isSelfAdjoint_dirac hcomp b₀ lam₀ heig₀ hfin
          hs₀ hsumm hV ht _ hw₁_cont).const_mul _
      have hint_ev : IntervalIntegrable (fun s ↦ (q : ℂ) * (w₁ s *
          shiftBracket E.isSelfAdjoint_dirac hcomp hV s t X 0)) volume 0 1 :=
        (intervalIntegrable_mul_shiftBracket_zero E.isSelfAdjoint_dirac hcomp b₀ lam₀ heig₀ hfin
          hs₀ hsumm hV ht _ hw₁_cont).const_mul _
      have hw₁_fn : ∀ s, ((1 - s : ℝ) : ℂ) ^ (2 * (q - 1) + 1) = w₁ s := fun s ↦ by
        dsimp only [w₁, m]; congr 1; omega
      have hinner : ∀ j : Fin (m + 1),
          (∑ k ∈ Finset.univ.erase j, ((-1 : ℂ) ^ (j.val + k.val)) * ∫ s in (0 : ℝ)..1,
            w₁ s * shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
              (Function.update (Y j k) (finRotate (m + 1) k)
                (R * Y j k (finRotate (m + 1) k))) 0) =
          ∫ s in (0 : ℝ)..1, ∑ k ∈ Finset.univ.erase j, ((-1 : ℂ) ^ (j.val + k.val)) *
            (w₁ s * shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
              (Function.update (Y j k) (finRotate (m + 1) k)
                (R * Y j k (finRotate (m + 1) k))) 0) := fun j ↦ by
        simp_rw [← intervalIntegral.integral_const_mul]
        exact (intervalIntegral.integral_finsetSum fun k _ ↦ hint_jk j k).symm
      rw [show (∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j,
            ((-1 : ℂ) ^ (j.val + k.val)) * ∫ s in (0 : ℝ)..1,
              w₁ s * shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
                (Function.update (Y j k) (finRotate (m + 1) k)
                  (R * Y j k (finRotate (m + 1) k))) 0) =
          ∫ s in (0 : ℝ)..1, ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j,
            ((-1 : ℂ) ^ (j.val + k.val)) *
              (w₁ s * shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
                (Function.update (Y j k) (finRotate (m + 1) k)
                  (R * Y j k (finRotate (m + 1) k))) 0) by
        simp_rw [hinner]
        exact (intervalIntegral.integral_finsetSum fun j _ ↦
          intervalIntegrable_finsetSum (Finset.univ.erase j) _ fun k _ ↦ hint_jk j k).symm]
      rw [oddJloInt_def]
      simp_rw [hw₁_fn]
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub hint_odd hint_ev]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hs2 : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hsum_eq := sum_left_boundary_eq E hP_sa hP_idemp hγP hP hcomp b₀ lam₀ heig₀ hfin hs₀
        hsumm hs2 ht hq
      have hfact : ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j,
            ((-1 : ℂ) ^ (j.val + k.val)) *
              (w₁ s * shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
                (Function.update (Y j k) (finRotate (m + 1) k)
                  (R * Y j k (finRotate (m + 1) k))) 0) =
          w₁ s * ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j,
            ((-1 : ℂ) ^ (j.val + k.val)) *
              shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
                (Function.update (Y j k) (finRotate (m + 1) k)
                  (R * Y j k (finRotate (m + 1) k))) 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hfact, hsum_eq]; ring
    rwa [hval] at h1
  have hlim_main : Tendsto (fun ε : ℝ ↦
      (t : ℂ) * ∑ j : Fin (m + 1), ∫ s in (0 : ℝ)..1, w s *
        (shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t (U j) (splitShift m j ε) j.castSucc +
          shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t (U j) (splitShift m j ε) j.succ))
      (𝓝[>] 0)
      (𝓝 (((2 * q + 1 : ℕ) : ℂ) * (t : ℂ) * oddJloInt E hP_sa hP_idemp hP hcomp q t -
        ((-(4⁻¹ : ℂ) * oddJloInt E hP_sa hP_idemp hP hcomp (q - 1) t +
            (q : ℂ) * ∫ s in (0 : ℝ)..1, w₁ s *
              shiftBracket E.isSelfAdjoint_dirac hcomp hV s t X 0) -
          ((4⁻¹ : ℂ) * oddJloInt E hP_sa hP_idemp hP hcomp (q - 1) t -
            (q : ℂ) * ∫ s in (0 : ℝ)..1, w₁ s *
              shiftBracket E.isSelfAdjoint_dirac hcomp hV s t X 0)))) :=
    (hlim_grad.sub (hlim_R.sub hlim_L)).congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hmain_eq ε hε).symm)
  have hlim_tot := hlim_end.sub (hlim_w'.sub hlim_main)
  have heq := tendsto_nhds_unique hlim_tot hftc
  have hw'_int : (∫ s in (0 : ℝ)..1, w' s *
        shiftBracket E.isSelfAdjoint_dirac hcomp hV s t X 0) =
      -(2 * q : ℂ) * ∫ s in (0 : ℝ)..1, w₁ s *
        shiftBracket E.isSelfAdjoint_dirac hcomp hV s t X 0 := by
    have h1 : (fun s : ℝ ↦ w' s * shiftBracket E.isSelfAdjoint_dirac hcomp hV s t X 0) =
        fun s : ℝ ↦ -(2 * q : ℂ) * (w₁ s *
          shiftBracket E.isSelfAdjoint_dirac hcomp hV s t X 0) := by
      funext s; dsimp only [w', m]; push_cast; ring
    rw [h1, intervalIntegral.integral_const_mul]
  rw [hw'_int] at heq
  linear_combination -heq

end TransgressionRecursion

section LocalIndexTheorem

variable {A H : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma evenMatrixAmplify_rep_one (E : EvenSpectralTriple A H) (h1 : E.rep 1 = 1) (r : ℕ) :
    (evenMatrixAmplify E r).rep 1 = 1 := by
  ext x i
  simp only [evenMatrixAmplify_toSpectralTriple, matrixAmplifySpectral_rep,
    matrixSpectralRep_apply, one_apply_eq_self]
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply_eq, h1]
  · intro j _ hji; simp [Matrix.one_apply_ne' hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma rawJloCochain_evenMatrixAmplify_eq_mul_rawJloBracket {κ : Type*}
    (E : EvenSpectralTriple A H) (hreg : PaperLib.SpectralTriple.IsRegular E.toSpectralTriple)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ E.dirac.domain, E.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    (r : ℕ) {t : ℝ} (ht : 0 < t) (q : ℕ) (X : Fin (2 * q + 1) → Matrix (Fin r) (Fin r) A) :
    rawJloCochain (evenMatrixAmplify E r) (matrixHilbertBasis b r) (matrixEigenval lam r) t q X =
      (t : ℂ) ^ q * rawJloBracket (matrixHilbertBasis b r) (matrixEigenval lam r)
        (Fin.cons (α := fun _ ↦ _ →L[ℂ] _)
          ((evenMatrixAmplify E r).grading * (evenMatrixAmplify E r).rep (X 0))
          (fun i : Fin (2 * q) ↦ (evenMatrixAmplify E r).toSpectralTriple.commutator (X i.succ)))
        t := by
  let F : Fin (2 * q + 1) → Fin r → Fin r → H →L[ℂ] H :=
    Fin.cons (fun i j ↦ E.grading * E.rep (X 0 i j))
      (fun l i j ↦ E.toSpectralTriple.commutator (X l.succ i j))
  have hcons : Fin.cons (α := fun _ ↦ _ →L[ℂ] _)
        ((evenMatrixAmplify E r).grading * (evenMatrixAmplify E r).rep (X 0))
        (fun i : Fin (2 * q) ↦ (evenMatrixAmplify E r).toSpectralTriple.commutator (X i.succ)) =
      fun l ↦ matrixBlockOp (F l) := by
    funext l
    cases l using Fin.cases with
    | zero =>
        simp only [Fin.cons_zero, F, evenMatrixAmplify_grading, evenMatrixAmplify_toSpectralTriple,
          matrixAmplifySpectral_rep]
        have hblk : matrixSpectralRep E.toSpectralTriple r (X 0) =
            matrixBlockOp (fun i j ↦ E.rep (X 0 i j)) := by
          ext x i; simp
        rw [hblk]
        exact diag_mul_matrixBlockOp E.grading (fun i j ↦ E.rep (X 0 i j))
    | succ l' =>
        simp only [Fin.cons_succ, F, evenMatrixAmplify_toSpectralTriple]
        exact matrixAmplifySpectral_commutator E.toSpectralTriple r (X l'.succ)
  rw [rawJloCochain_evenMatrixAmplify E b lam hfin hs hsumm r ht q X, hcons,
    rawJloBracket_matrixBlockOp b lam hfin hs hsumm r F ht, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [rawJloCochain_eq_jloCochain E hreg b lam heig hfin hs hsumm ht q, jloCochain_def]
  have hsm : ∀ i : Fin (2 * q + 1),
      IsSmoothFor (PaperLib.SpectralTriple.absDirac E.toSpectralTriple)
        (Fin.cons (α := fun _ ↦ H →L[ℂ] H) (E.grading * E.rep (X 0 (idx 0) (idx 1)))
          (fun j : Fin (2 * q) ↦ E.toSpectralTriple.commutator
            (X j.succ (idx j.succ) (idx (j.succ + 1)))) i) := fun i ↦ by
    cases i using Fin.cases with
    | zero =>
        exact isSmoothFor_mul (isSmoothFor_grading E b lam heig)
          ((PaperLib.SpectralTriple.isRegular_iff E.toSpectralTriple).mp hreg _).1
    | succ j =>
        exact ((PaperLib.SpectralTriple.isRegular_iff E.toSpectralTriple).mp hreg _).2
  simp only [zero_add]
  rw [← rawJloBracket_eq_jloBracket E.toSpectralTriple b lam heig hfin hs hsumm hsm ht]
  congr 2; funext l
  cases l using Fin.cases with
  | zero => simp [F]
  | succ l' => simp [F]

private lemma shiftBracket_zero_eq_rawJloBracket_basis {κ : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H)
    (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H))
    {t : ℝ} (ht : 0 < t) :
    shiftBracket hD hcomp hV 0 t X 0 = rawJloBracket b₀ lam₀ X t := by
  rw [shiftBracket_zero_eq_rawJloBracket, rawJloBracket_def, rawJloBracket_def]
  refine simplexIntegral_congr zero_le_one fun σ hσ ↦ ?_
  have hu : ∀ i, 0 ≤ t * σ i := fun i ↦ mul_nonneg ht.le ((mem_simplexSet.mp hσ).1 i)
  have hht : ∀ {u : ℝ}, 0 ≤ u →
      heatOp (perturbBasis hD hcomp hV 0) (perturbEig hD hcomp hV 0) u = heatOp b₀ lam₀ u :=
    fun hu' ↦ heatOp_eq_of_same_dirac hD _ _
      (by simpa [perturbDirac_zero] using perturbEig_spec hD hcomp hV 0) b₀ lam₀ heig₀ hu'
  have hchain : ∀ {n : ℕ} (Y : Fin (n + 1) → (H →L[ℂ] H)) (v : Fin (n + 1) → ℝ),
      (∀ i, 0 ≤ v i) →
      rawHeatChain (perturbBasis hD hcomp hV 0) (perturbEig hD hcomp hV 0) Y v =
        rawHeatChain b₀ lam₀ Y v := by
    intro n
    induction n with
    | zero => intro Y v hv; simp [rawHeatChain_zero, hht (hv 0)]
    | succ n ih =>
        intro Y v hv
        rw [rawHeatChain_succ, rawHeatChain_succ, ih _ _ (fun i ↦ hv i.castSucc),
          hht (hv (Fin.last (n + 1)))]
  rw [hchain X _ hu]

private lemma jloCoeff_step (k : ℕ) :
    ((-1 : ℂ) ^ (k + 1) * (((2 * (k + 1)).factorial : ℂ) / ((k + 1).factorial : ℂ))) * (2⁻¹ : ℂ) =
      -(((-1 : ℂ) ^ k * (((2 * k).factorial : ℂ) / (k.factorial : ℂ))) *
        ((2 * k + 1 : ℕ) : ℂ)) := by
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hkf : ((k.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnum : ((2 * (k + 1)).factorial : ℂ) =
      ((2 * (k + 1) : ℕ) : ℂ) * ((2 * k + 1 : ℕ) : ℂ) * ((2 * k).factorial : ℂ) := by
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hden : ((k + 1).factorial : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hnum, hden, pow_succ]
  push_cast
  field_simp [hk1, hkf]

/-- **Telescoping identity for `rawTruncatedJloPairing`**: for every `M : ℕ` and `t > 0`,
`rawTruncatedJloPairing E_r b_r lam_r M e t` equals the compressed Dirac index plus the
degree-`M` transgression remainder. -/
theorem rawTruncatedJloPairing_eq_index_add_rem {κ : Type*} (E : EvenSpectralTriple A H)
    (h1 : E.rep 1 = 1) (hreg : PaperLib.SpectralTriple.IsRegular E.toSpectralTriple)
    (hcomp : E.dirac.HasCompactResolvent)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ E.dirac.domain, E.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s₀)))
    (r : ℕ) (e : Matrix (Fin r) (Fin r) A) (he : IsStarProjection e)
    (M : ℕ) {t : ℝ} (ht : 0 < t) :
    let E_r := evenMatrixAmplify E r
    let P := matrixSpectralRep E.toSpectralTriple r e
    let hP_sa : IsSelfAdjoint P := by
      change star (matrixSpectralRep E.toSpectralTriple r e) = _
      rw [← map_star, he.isSelfAdjoint.star_eq]
    let hP_idemp : P * P = P := by
      change matrixSpectralRep E.toSpectralTriple r e *
          matrixSpectralRep E.toSpectralTriple r e = _
      rw [← map_mul, he.isIdempotentElem.eq]
    let hγP : Commute E_r.grading P := by
      simpa only [E_r, P, evenMatrixAmplify_toSpectralTriple, matrixAmplifySpectral_rep] using
        E_r.commute_grading_rep e
    let hP : E_r.dirac.IsOperatorLipschitz P := by
      simpa only [E_r, P, evenMatrixAmplify_toSpectralTriple, matrixAmplifySpectral_rep] using
        E_r.isOperatorLipschitz_rep e
    let hcomp_r : E_r.dirac.HasCompactResolvent := by
      simpa only [E_r, evenMatrixAmplify_toSpectralTriple, matrixAmplifySpectral_dirac] using
        hasCompactResolvent_matrixDirac E.isSelfAdjoint_dirac hcomp r
    rawTruncatedJloPairing E_r (matrixHilbertBasis b r) (matrixEigenval lam r) M e t =
      ((projChiralDirac E_r P hP_idemp hγP).index : ℂ) +
        ((-1 : ℂ) ^ M * (((2 * M).factorial : ℂ) / (M.factorial : ℂ))) *
          ((2 * M + 1 : ℕ) : ℂ) * (t : ℂ) ^ (M + 1) *
          oddJloInt E_r hP_sa hP_idemp hP hcomp_r M t := by
  intro E_r P hP_sa hP_idemp hγP hP hcomp_r
  set b_r := matrixHilbertBasis b r
  set lam_r := matrixEigenval lam r
  have hdirac_r : E_r.dirac = matrixDirac E.dirac r := by
    simp only [E_r, evenMatrixAmplify_toSpectralTriple, matrixAmplifySpectral_dirac]
  have heig_r : ∀ p, ∃ hp : b_r p ∈ E_r.dirac.domain,
      E_r.dirac ⟨b_r p, hp⟩ = (lam_r p : ℂ) • b_r p :=
    hdirac_r.symm ▸ matrixHilbertBasis_eigenvector b lam heig r
  have hfin_r := matrixEigenval_finite_zero hfin r
  have hsumm_r := matrixEigenval_summable hsumm r
  have h1_r : E_r.rep 1 = 1 := evenMatrixAmplify_rep_one E h1 r
  have hrep_e : E_r.rep e = P := by
    simp only [E_r, P, evenMatrixAmplify_toSpectralTriple, matrixAmplifySpectral_rep]
  have hcomm_e : E_r.toSpectralTriple.commutator e =
      E_r.dirac.commutatorCLM E_r.dense_domain hP := by
    rw [SpectralTriple.commutator_def]
    exact LinearPMap.commutatorCLM_congr E_r.dense_domain _ hP hrep_e
  induction M with
  | zero =>
      rw [rawTruncatedJloPairing_def]
      simp only [Finset.Icc_eq_empty_of_lt (Nat.zero_lt_one),
        Finset.sum_empty, add_zero, pow_zero, Nat.mul_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, one_mul, zero_add, pow_one]
      rw [rawJloCochain_evenMatrixAmplify_eq_mul_rawJloBracket E hreg b lam heig hfin hs₀ hsumm
        r ht 0 (fun _ ↦ e), pow_zero, one_mul]
      have harg : Fin.cons (α := fun _ ↦ _ →L[ℂ] _) (E_r.grading * E_r.rep e)
          (fun i : Fin 0 ↦ E_r.toSpectralTriple.commutator e) =
          fun _ : Fin 1 ↦ E_r.grading * P := by
        funext i; fin_cases i; simp only [hrep_e]; rfl
      rw [harg]
      exact rawJloBracket_zero_eq_index_add E_r hP_sa hP_idemp hγP hP hcomp_r b_r lam_r heig_r
        hfin_r hs₀ hsumm_r ht
  | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [rawTruncatedJloPairing_def, hIcc, Finset.sum_insert hnotmem,
        show rawJloCochain E_r b_r lam_r t 0 (fun _ ↦ e) +
            (((-1 : ℂ) ^ (k + 1) * (((2 * (k + 1)).factorial : ℂ) / ((k + 1).factorial : ℂ))) *
              rawJloCochain E_r b_r lam_r t (k + 1) (Fin.cons (e - (2⁻¹ : ℂ) • 1) fun _ ↦ e) +
            ∑ q ∈ Finset.Icc 1 k,
              ((-1 : ℂ) ^ q * (((2 * q).factorial : ℂ) / (q.factorial : ℂ))) *
                rawJloCochain E_r b_r lam_r t q (Fin.cons (e - (2⁻¹ : ℂ) • 1) fun _ ↦ e)) =
          rawTruncatedJloPairing E_r b_r lam_r k e t +
            ((-1 : ℂ) ^ (k + 1) * (((2 * (k + 1)).factorial : ℂ) / ((k + 1).factorial : ℂ))) *
              rawJloCochain E_r b_r lam_r t (k + 1) (Fin.cons (e - (2⁻¹ : ℂ) • 1) fun _ ↦ e) by
        rw [rawTruncatedJloPairing_def]; ring]
      rw [ih, rawJloCochain_evenMatrixAmplify_eq_mul_rawJloBracket E hreg b lam heig hfin hs₀
        hsumm r ht (k + 1) (Fin.cons (e - (2⁻¹ : ℂ) • 1) fun _ ↦ e)]
      have harg : Fin.cons (α := fun _ ↦ _ →L[ℂ] _)
            (E_r.grading * E_r.rep ((Fin.cons (α := fun _ ↦ Matrix (Fin r) (Fin r) A)
              (e - (2⁻¹ : ℂ) • 1) (fun _ : Fin (2 * (k + 1)) ↦ e)) 0))
            (fun i : Fin (2 * (k + 1)) ↦
              E_r.toSpectralTriple.commutator
                ((Fin.cons (α := fun _ ↦ Matrix (Fin r) (Fin r) A)
                  (e - (2⁻¹ : ℂ) • 1) (fun _ : Fin (2 * (k + 1)) ↦ e)) i.succ)) =
          evenJloTuple E_r hP (k + 1) := by
        funext i
        cases i using Fin.cases with
        | zero =>
            simp only [Fin.cons_zero, evenJloTuple_zero, map_sub, map_smul, h1_r, hrep_e]
        | succ i' =>
            simp only [Fin.cons_succ, evenJloTuple_succ, hcomm_e]
      have htr := shiftBracket_zero_eq_transgression E_r hP_sa hP_idemp hγP hP hcomp_r b_r lam_r
        heig_r hfin_r hs₀ hsumm_r ht (q := k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at htr
      rw [harg, ← shiftBracket_zero_eq_rawJloBracket_basis E_r.isSelfAdjoint_dirac hcomp_r b_r
        lam_r heig_r (isSelfAdjoint_decouplingPerturb E_r hP_sa hP_idemp hP) _ ht, htr]
      have hstep := jloCoeff_step k
      have hpow : (t : ℂ) ^ (k + 2) = (t : ℂ) ^ (k + 1) * (t : ℂ) := pow_succ (t : ℂ) (k + 1)
      linear_combination (t : ℂ) ^ (k + 1) * oddJloInt E_r hP_sa hP_idemp hP hcomp_r k t * hstep +
        ((-1 : ℂ) ^ (k + 1) * (((2 * (k + 1)).factorial : ℂ) / ((k + 1).factorial : ℂ))) *
          ((2 * (k + 1) + 1 : ℕ) : ℂ) * oddJloInt E_r hP_sa hP_idemp hP hcomp_r (k + 1) t * (-hpow)

private lemma norm_oddJloInt_le {κ : Type*} (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP_sa : IsSelfAdjoint P) (hP_idemp : P * P = P) (hP : E.dirac.IsOperatorLipschitz P)
    (hcomp : E.dirac.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H) (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ E.dirac.domain, E.dirac ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀))) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖oddJloInt E hP_sa hP_idemp hP hcomp M t‖ ≤ C * t ^ (-(s₀ / 2 + 1)) := by
  set hV := isSelfAdjoint_decouplingPerturb E hP_sa hP_idemp hP
  set q₀ : ℝ := s₀ / 2 + 1
  set B : ℝ := 2 * ((hfin.toFinset.card : ℝ) +
    (∑' k : κ, if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)) *
      ((2 + 2 * ‖(2 : ℝ) • decouplingPerturb E P hP‖ ^ 2) * 2) ^ (s₀ / 2))
  have hB_nn : 0 ≤ B := mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (tsum_nonneg fun k ↦ by split_ifs <;> positivity) (by positivity)))
  set m : ℕ := 2 * M + 1
  set C : ℝ := 1 / (m.factorial : ℝ) * ((∏ i : Fin (m + 1), ‖oddJloTuple E hP M i‖) *
    ((1 + ((Nat.ceil q₀).factorial : ℝ)) * B * Real.exp 1 * (((m + 1 : ℕ) : ℝ) ^ q₀)))
  have hC_nn : 0 ≤ C := mul_nonneg (by positivity) (mul_nonneg
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity))
  refine ⟨C, hC_nn, fun t ht ↦ ?_⟩
  rw [oddJloInt_def]
  have hbd_s : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖((1 - s : ℝ) : ℂ) ^ (2 * M + 1) *
        shiftBracket E.isSelfAdjoint_dirac hcomp hV s t (oddJloTuple E hP M) 0‖ ≤
      C * t ^ (-q₀) := fun s hs ↦ by
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs2 : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hw_le : ‖((1 - s : ℝ) : ℂ) ^ (2 * M + 1)‖ ≤ 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.2])]
      exact pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1])
    have hsb := norm_shiftBracket_le E.isSelfAdjoint_dirac hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm
      hV hs2 ht.1 (oddJloTuple E hP M) (δ := 0) (fun _ ↦ le_rfl)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hdiv : (t / ((m + 1 : ℕ) : ℝ)) ^ (-q₀) = ((m + 1 : ℕ) : ℝ) ^ q₀ * t ^ (-q₀) := by
      rw [Real.div_rpow ht.1.le hm1_pos.le, Real.rpow_neg hm1_pos.le, div_inv_eq_mul, mul_comm]
    have hexp : Real.exp (t + ∑ _ : Fin (m + 1), (0 : ℝ)) ≤ Real.exp 1 := by
      simpa using Real.exp_le_exp.mpr ht.2
    have hsb' : ‖shiftBracket E.isSelfAdjoint_dirac hcomp hV s t (oddJloTuple E hP M) 0‖ ≤
        C * t ^ (-q₀) := by
      refine hsb.trans ?_
      dsimp only [C, q₀, B, m]
      rw [hdiv]
      have hnonneg1 : 0 ≤ 1 / ((2 * M + 1).factorial : ℝ) *
          (∏ i : Fin (2 * M + 1 + 1), ‖oddJloTuple E hP M i‖) :=
        mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      have hnonneg2 : 0 ≤ (1 + ((Nat.ceil (s₀ / 2 + 1)).factorial : ℝ)) * B *
          (((2 * M + 1 + 1 : ℕ) : ℝ) ^ (s₀ / 2 + 1) * t ^ (-(s₀ / 2 + 1))) :=
        mul_nonneg (mul_nonneg (by positivity) hB_nn)
          (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg ht.1.le _))
      calc 1 / ((2 * M + 1).factorial : ℝ) * ((∏ i : Fin (2 * M + 1 + 1), ‖oddJloTuple E hP M i‖) *
            ((1 + ((Nat.ceil (s₀ / 2 + 1)).factorial : ℝ)) * B *
              Real.exp (t + ∑ _ : Fin (2 * M + 1 + 1), (0 : ℝ)) *
              (((2 * M + 1 + 1 : ℕ) : ℝ) ^ (s₀ / 2 + 1) * t ^ (-(s₀ / 2 + 1)))))
          = (1 / ((2 * M + 1).factorial : ℝ) *
              (∏ i : Fin (2 * M + 1 + 1), ‖oddJloTuple E hP M i‖)) *
            (((1 + ((Nat.ceil (s₀ / 2 + 1)).factorial : ℝ)) * B *
              (((2 * M + 1 + 1 : ℕ) : ℝ) ^ (s₀ / 2 + 1) * t ^ (-(s₀ / 2 + 1)))) *
              Real.exp (t + ∑ _ : Fin (2 * M + 1 + 1), (0 : ℝ))) := by ring
        _ ≤ (1 / ((2 * M + 1).factorial : ℝ) *
              (∏ i : Fin (2 * M + 1 + 1), ‖oddJloTuple E hP M i‖)) *
            (((1 + ((Nat.ceil (s₀ / 2 + 1)).factorial : ℝ)) * B *
              (((2 * M + 1 + 1 : ℕ) : ℝ) ^ (s₀ / 2 + 1) * t ^ (-(s₀ / 2 + 1)))) *
              Real.exp 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hnonneg2) hnonneg1
        _ = _ := by ring
    rw [norm_mul]
    calc ‖((1 - s : ℝ) : ℂ) ^ (2 * M + 1)‖ *
          ‖shiftBracket E.isSelfAdjoint_dirac hcomp hV s t (oddJloTuple E hP M) 0‖
        ≤ 1 * (C * t ^ (-q₀)) := mul_le_mul hw_le hsb' (norm_nonneg _) zero_le_one
      _ = C * t ^ (-q₀) := one_mul _
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbd_s

private lemma hasMellinBound_rawTruncatedJloPairing {κ : Type*} (E : EvenSpectralTriple A H)
    (hreg : PaperLib.SpectralTriple.IsRegular E.toSpectralTriple)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ E.dirac.domain, E.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s₀)))
    (r M : ℕ) (e : Matrix (Fin r) (Fin r) A) :
    HasMellinBound
      (rawTruncatedJloPairing (evenMatrixAmplify E r) (matrixHilbertBasis b r)
        (matrixEigenval lam r) M e) := by
  have hterm : ∀ (q : ℕ) (X : Fin (2 * q + 1) → Matrix (Fin r) (Fin r) A),
      HasMellinBound (fun t ↦ rawJloCochain (evenMatrixAmplify E r) (matrixHilbertBasis b r)
        (matrixEigenval lam r) t q X) := fun q X ↦ by
    have hbd : HasMellinBound (fun t ↦ ∑ idx : Fin (2 * q + 1) → Fin r,
        jloCochain E b lam t q (fun l ↦ X l (idx l) (idx (l + 1)))) :=
      hasMellinBound_finsetSum Finset.univ fun idx _ ↦
        hasMellinBound_jloCochain E hreg b lam heig hfin hs₀ hsumm q _
    refine hasMellinBound_congr (fun t ht ↦ ?_) hbd
    rw [rawJloCochain_evenMatrixAmplify E b lam hfin hs₀ hsumm r ht.1 q X]
    exact Finset.sum_congr rfl fun idx _ ↦
      (rawJloCochain_eq_jloCochain E hreg b lam heig hfin hs₀ hsumm ht.1 q _).symm
  refine hasMellinBound_congr (fun t _ ↦ (rawTruncatedJloPairing_def _ _ _ _ _ _).symm) ?_
  exact hasMellinBound_add (hterm 0 _)
    (hasMellinBound_finsetSum (Finset.Icc 1 M) fun q _ ↦
      hasMellinBound_const_mul _ (hterm q _))

/-- **Connes--Moscovici Local Index Theorem (on `projChiralDirac (evenMatrixAmplify E r)`)**:
for any unital even regular spectral triple `E` with discrete dimension spectrum of spectral
dimension `≤ p`, Connes--Moscovici cocycle `φ`, matrix size `r : ℕ`, and self-adjoint projection
`e : Matrix (Fin r) (Fin r) A`:

1. `projChiralDirac (evenMatrixAmplify E r) P` has finite-dimensional kernel and cokernel;
2. Its Fredholm index satisfies
   `((projChiralDirac (evenMatrixAmplify E r) P).index : ℂ) = chernConnesPairing φ e`. -/
theorem isFredholm_and_index_projChiralDirac_eq_chernConnesPairing
    (E : EvenSpectralTriple A H) {p : ℝ} {spec : Set ℂ}
    (h1 : E.rep 1 = 1)
    (hdisc : PaperLib.EvenSpectralTriple.HasDiscreteDimensionSpectrum E p spec)
    {φ : normalizedPeriodicCochains ℂ A ℂ 0} (hφ : IsConnesMoscoviciCocycle E p φ)
    (r : ℕ) (e : Matrix (Fin r) (Fin r) A) (he : IsStarProjection e) :
    let E_r := evenMatrixAmplify E r
    let P := matrixSpectralRep E.toSpectralTriple r e
    let hP_idemp : P * P = P := by
      change matrixSpectralRep E.toSpectralTriple r e *
          matrixSpectralRep E.toSpectralTriple r e = _
      rw [← map_mul, he.isIdempotentElem.eq]
    let hγP : Commute E_r.grading P := by
      simpa only [E_r, P, evenMatrixAmplify_toSpectralTriple, matrixAmplifySpectral_rep] using
        E_r.commute_grading_rep e
    FiniteDimensional ℂ (LinearMap.ker (projChiralDirac E_r P hP_idemp hγP)) ∧
    FiniteDimensional ℂ
      (projMinusSpace E_r P ⧸ LinearMap.range (projChiralDirac E_r P hP_idemp hγP)) ∧
    ((projChiralDirac E_r P hP_idemp hγP).index : ℂ) = chernConnesPairing φ e := by
  intro E_r P hP_idemp hγP
  have hP_sa : IsSelfAdjoint P := by
    change star (matrixSpectralRep E.toSpectralTriple r e) = _
    rw [← map_star, he.isSelfAdjoint.star_eq]
  have hP : E_r.dirac.IsOperatorLipschitz P := by
    simpa only [E_r, P, evenMatrixAmplify_toSpectralTriple, matrixAmplifySpectral_rep] using
      E_r.isOperatorLipschitz_rep e
  let S := E.toSpectralTriple
  have hdisc_to :
      PaperLib.SpectralTriple.HasDiscreteDimensionSpectrum S p spec {E.grading} :=
    (PaperLib.EvenSpectralTriple.hasDiscreteDimensionSpectrum_iff E p spec).mp hdisc
  have hdiscS :=
    (PaperLib.SpectralTriple.hasDiscreteDimensionSpectrum_iff S p spec {E.grading}).mp hdisc_to
  have hdim := (PaperLib.SpectralTriple.hasSpectralDimensionLe_iff S p).mp hdiscS.2.1
  have hreg : PaperLib.SpectralTriple.IsRegular E.toSpectralTriple := hdiscS.1
  have hp0 : 0 ≤ p := hdim.1
  have hc : S.IsCompact := hdim.2.1
  obtain ⟨κ, b, lam, heig⟩ :=
    E.isSelfAdjoint_dirac.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hc
  have hfin : {k : κ | lam k = 0}.Finite :=
    (finite_abs_eigenvalues_le S hc b lam heig 0).subset fun k hk ↦ by
      have h0 : lam k = 0 := hk; simp [h0]
  set s₀ : ℝ := p + 1
  have hs₀ : 0 ≤ s₀ := by dsimp [s₀]; linarith
  have hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s₀)) :=
    summable_eigenvalue_rpow_neg S hdisc_to b lam heig (by dsimp [s₀]; linarith)
  set b_r := matrixHilbertBasis b r
  set lam_r := matrixEigenval lam r
  have hdirac_r : E_r.dirac = matrixDirac E.dirac r := by
    simp only [E_r, evenMatrixAmplify_toSpectralTriple, matrixAmplifySpectral_dirac]
  have heig_r : ∀ p, ∃ hp : b_r p ∈ E_r.dirac.domain,
      E_r.dirac ⟨b_r p, hp⟩ = (lam_r p : ℂ) • b_r p :=
    hdirac_r.symm ▸ matrixHilbertBasis_eigenvector b lam heig r
  have hfin_r := matrixEigenval_finite_zero hfin r
  have hsumm_r := matrixEigenval_summable hsumm r
  have hcomp_r : E_r.dirac.HasCompactResolvent := by
    simpa only [E_r, evenMatrixAmplify_toSpectralTriple, matrixAmplifySpectral_dirac] using
      hasCompactResolvent_matrixDirac E.isSelfAdjoint_dirac hc r
  -- 1. Fredholmness from `fredholm_and_mckeanSinger_decoupled`.
  set hV := isSelfAdjoint_decouplingPerturb E_r hP_sa hP_idemp hP
  obtain ⟨hfin1, hsumm1⟩ := perturbEig_summable E_r.isSelfAdjoint_dirac hcomp_r b_r lam_r
    heig_r hfin_r hs₀ hsumm_r hV 1
  have heig1 : ∀ k, ∃ hk : perturbBasis E_r.isSelfAdjoint_dirac hcomp_r hV 1 k ∈
        (decoupledTriple E_r P hP_sa hP_idemp hγP hP).dirac.domain,
      (decoupledTriple E_r P hP_sa hP_idemp hγP hP).dirac ⟨_, hk⟩ =
        (perturbEig E_r.isSelfAdjoint_dirac hcomp_r hV 1 k : ℂ) •
          perturbBasis E_r.isSelfAdjoint_dirac hcomp_r hV 1 k := by
    intro k
    obtain ⟨hk, heq⟩ := perturbEig_spec E_r.isSelfAdjoint_dirac hcomp_r hV 1 k
    have hkD : perturbBasis E_r.isSelfAdjoint_dirac hcomp_r hV 1 k ∈ E_r.dirac.domain := hk
    have happ := perturbDirac_apply E_r.dirac (decouplingPerturb E_r P hP) 1 ⟨_, hkD⟩
    rw [one_smul] at happ
    refine ⟨hkD, ?_⟩
    change decouplingPerturb E_r P hP (perturbBasis E_r.isSelfAdjoint_dirac hcomp_r hV 1 k) +
        E_r.dirac ⟨_, hkD⟩ = _
    exact happ.symm.trans heq
  have hfred := fredholm_and_mckeanSinger_decoupled E_r hP_sa hP_idemp hγP hP _ _ heig1 hfin1
    (by linarith : 0 ≤ s₀ + 2) hsumm1
  refine ⟨hfred.1, hfred.2.1, ?_⟩
  -- 2. Index identity via Mellin residue comparison at truncation level `M`.
  set q₀ : ℝ := s₀ / 2 + 1
  set M : ℕ := max (Nat.ceil (p / 2)) (Nat.ceil q₀)
  have hMp : p ≤ (2 * M : ℝ) := by
    have h1 : p / 2 ≤ (Nat.ceil (p / 2) : ℝ) := Nat.le_ceil (p / 2)
    have h2 : (Nat.ceil (p / 2) : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left _ _
    linarith
  have hMq : q₀ ≤ (M : ℝ) :=
    (Nat.le_ceil q₀).trans (by exact_mod_cast le_max_right _ _)
  set cM : ℂ := ((-1 : ℂ) ^ M * (((2 * M).factorial : ℂ) / (M.factorial : ℂ))) *
    ((2 * M + 1 : ℕ) : ℂ)
  let rem : ℝ → ℂ := fun t ↦
    cM * (t : ℂ) ^ (M + 1) * oddJloInt E_r hP_sa hP_idemp hP hcomp_r M t
  have hpair_eq : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      rawTruncatedJloPairing E_r b_r lam_r M e t =
        ((projChiralDirac E_r P hP_idemp hγP).index : ℂ) + rem t := fun t ht ↦ by
    simpa only [rem, cM] using
      rawTruncatedJloPairing_eq_index_add_rem E h1 hreg hc b lam heig hfin hs₀ hsumm r e he M ht.1
  have hmb_pair := hasMellinBound_rawTruncatedJloPairing E hreg b lam heig hfin hs₀ hsumm r M e
  have hmb_rem : HasMellinBound rem := by
    refine hasMellinBound_congr
      (g₁ := fun t ↦ rawTruncatedJloPairing E_r b_r lam_r M e t -
        ((projChiralDirac E_r P hP_idemp hγP).index : ℂ))
      (fun t ht ↦ by rw [hpair_eq t ht]; ring)
      (hasMellinBound_sub hmb_pair
        (hasMellinBound_const ((projChiralDirac E_r P hP_idemp hγP).index : ℂ)))
  have hrem_cont : ContinuousOn rem (Set.Ioc (0 : ℝ) 1) := (hasMellinBound_iff rem).mp hmb_rem |>.1
  obtain ⟨C₀, hC₀_nn, hodd_bd⟩ := norm_oddJloInt_le E_r hP_sa hP_idemp hP hcomp_r b_r lam_r heig_r
    hfin_r hs₀ hsumm_r M
  have hrem_bd : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖rem t‖ ≤ (‖cM‖ * C₀) * t ^ (1 : ℝ) := fun t ht ↦ by
    dsimp only [rem]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    have hpow_r : t ^ (M + 1) = t ^ ((M + 1 : ℕ) : ℝ) := (Real.rpow_natCast t (M + 1)).symm
    have hcomb : t ^ ((M + 1 : ℕ) : ℝ) * t ^ (-q₀) = t ^ (((M + 1 : ℕ) : ℝ) - q₀) := by
      rw [← Real.rpow_add ht.1, sub_eq_add_neg]
    have hexp_ge : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) - q₀ := by push_cast; linarith
    have hle1 : t ^ (((M + 1 : ℕ) : ℝ) - q₀) ≤ t ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 hexp_ge
    calc ‖cM‖ * t ^ (M + 1) * ‖oddJloInt E_r hP_sa hP_idemp hP hcomp_r M t‖
        ≤ ‖cM‖ * t ^ (M + 1) * (C₀ * t ^ (-q₀)) :=
          mul_le_mul_of_nonneg_left (hodd_bd t ht)
            (mul_nonneg (norm_nonneg _) (pow_nonneg ht.1.le _))
      _ = (‖cM‖ * C₀) * (t ^ ((M + 1 : ℕ) : ℝ) * t ^ (-q₀)) := by rw [hpow_r]; ring
      _ = (‖cM‖ * C₀) * t ^ (((M + 1 : ℕ) : ℝ) - q₀) := by rw [hcomb]
      _ ≤ (‖cM‖ * C₀) * t ^ (1 : ℝ) :=
          mul_le_mul_of_nonneg_left hle1 (mul_nonneg (norm_nonneg _) hC₀_nn)
  have hres_rem : HasMellinResidue rem 0 :=
    hasMellinResidue_of_bound zero_lt_one hrem_cont hrem_bd
  have hres_idx : HasMellinResidue (rawTruncatedJloPairing E_r b_r lam_r M e)
      ((projChiralDirac E_r P hP_idemp hγP).index : ℂ) := by
    have h1 := hasMellinResidue_add (hasMellinBound_const _) hmb_rem
      (hasMellinResidue_const ((projChiralDirac E_r P hP_idemp hγP).index : ℂ)) hres_rem
    rw [add_zero] at h1
    exact hasMellinResidue_congr (fun t ht ↦ (hpair_eq t ht).symm) h1
  have hres_cc := hasMellinResidue_rawTruncatedJloPairing E hdisc b lam heig hfin hs₀ hsumm hφ
    hMp r e
  exact hres_idx.unique hres_cc

end LocalIndexTheorem

end ConnesMoscovici
end TauCeti
end
