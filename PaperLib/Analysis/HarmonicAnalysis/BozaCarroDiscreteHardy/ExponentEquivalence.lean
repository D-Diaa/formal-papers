/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.AtomicHardy

import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.CubeProjections
import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.DyadicMaximal
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Nat.Pairing
import TauCeti.Analysis.MeanInequalities

/-!
# Exponent `q`-Independence for Discrete Atomic Hardy Spaces `H^{p, q, s}_{at}(ℤ^n)`

Exponent independence `(p, q, s) → (p, ∞, s)` for discrete atomic Hardy spaces on `ℤ^n`
(`Fin n → ℤ`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Multiscale dyadic stopping-time Calderón–Zygmund decomposition**: using
   `discreteCubePolyProj` and `dyadicStopCubes`, decomposes any `(p, q, s)`-atom (`p < q < ∞`)
   into good and bad layers across geometric level thresholds `t_k = 2^k |Q|^{-1/p}` bounded in
   `H^{p, ∞, s}_{at}(ℤ^n)`.
2. **Uniform `(p, ∞, s)` energy bound and set equality**:
   `PaperLib.BozaCarroDiscreteHardy.discreteAtomicHardyEPow_le_mul_of_atoms`,
   `PaperLib.BozaCarroDiscreteHardy.exists_discreteAtomicHardyEPow_top_le_of_atom`,
   `PaperLib.BozaCarroDiscreteHardy.discreteAtomicHardyEPow_top_le_mul`, and
   `PaperLib.BozaCarroDiscreteHardy.memDiscreteAtomicHardy_top_iff_of_lt` (`1 ≤ n`, `0 < p ≤ 1`, `1
   ≤ q ≤ ∞`,
   `p < q`).

## Main results

* `PaperLib.BozaCarroDiscreteHardy.discreteAtomicHardyEPow_le_mul_of_atoms`,
  `PaperLib.BozaCarroDiscreteHardy.exists_discreteAtomicHardyEPow_top_le_of_atom`,
  `PaperLib.BozaCarroDiscreteHardy.discreteAtomicHardyEPow_top_le_mul`,
  `PaperLib.BozaCarroDiscreteHardy.memDiscreteAtomicHardy_top_iff_of_lt`.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A **132**
  (2002), 25–43.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.BozaCarroDiscreteHardy

section ExponentQIndependence

private lemma discreteAtomicHardyEPow_le_of_finset_atoms {n : ℕ} {p : ℝ} (hp₀ : 0 < p)
    {q : ℝ≥0∞} {s : ℕ} {ι : Type*} (I : Finset ι)
    (lam : ι → ℂ) (Q : ι → Finset (Fin n → ℤ)) (a : ι → (Fin n → ℤ) → ℂ)
    (ha : ∀ i ∈ I, IsDiscretePQAtom p q s (Q i) (a i))
    (f : (Fin n → ℤ) → ℂ) (hf : ∀ j : Fin n → ℤ, f j = ∑ i ∈ I, lam i * a i j) :
    discreteAtomicHardyEPow n p q s f ≤ ∑ i ∈ I, ‖lam i‖ₑ ^ p := by
  classical
  let e := I.equivFin
  let lam' : ℕ → ℂ := fun k ↦ if hk : k < I.card then lam (e.symm ⟨k, hk⟩).1 else 0
  let Q' : ℕ → Finset (Fin n → ℤ) := fun k ↦
    if hk : k < I.card then Q (e.symm ⟨k, hk⟩).1 else discreteCube 0 1
  let a' : ℕ → (Fin n → ℤ) → ℂ := fun k ↦
    if hk : k < I.card then a (e.symm ⟨k, hk⟩).1 else 0
  have hdec : IsDiscreteAtomicDecomp p q s f lam' Q' a' :=
    { atom := fun k ↦ by
        dsimp only [Q', a']; split_ifs with hk
        · exact ha _ (e.symm ⟨k, hk⟩).2
        · exact isDiscretePQAtom_zero p q s (isDiscreteCube_discreteCube 0 le_rfl)
      summable_rpow := summable_of_ne_finset_zero (s := Finset.range I.card) fun k hk ↦ by
        simp [lam', Finset.mem_range.not.mp hk, Real.zero_rpow hp₀.ne']
      hasSum := fun j ↦ by
        have hfin : ∑ k ∈ Finset.range I.card, lam' k * a' k j = f j := by
          rw [hf j, ← Fin.sum_univ_eq_sum_range]
          have heq : (fun x : Fin I.card ↦ lam' x.1 * a' x.1 j) =
              fun x ↦ lam (e.symm x).1 * a (e.symm x).1 j := funext fun x ↦ by simp [lam', a', x.2]
          rw [Finset.sum_congr rfl fun x _ ↦ congrFun heq x,
            e.symm.sum_comp (fun x : ↥I ↦ lam x.1 * a x.1 j), Finset.univ_eq_attach]
          exact Finset.sum_attach I (fun i ↦ lam i * a i j)
        rw [← hfin]
        exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
          simp [lam', a', Finset.mem_range.not.mp hk] }
  refine (discreteAtomicHardyEPow_le_of_decomp hdec).trans_eq ?_
  rw [tsum_eq_sum (s := Finset.range I.card) fun k hk ↦ by
      simp [lam', Finset.mem_range.not.mp hk, ENNReal.zero_rpow_of_pos hp₀],
    ← Fin.sum_univ_eq_sum_range]
  have heq : (fun x : Fin I.card ↦ ‖lam' x.1‖ₑ ^ p) =
      fun x ↦ ‖lam (e.symm x).1‖ₑ ^ p := funext fun x ↦ by simp [lam', x.2]
  rw [Finset.sum_congr rfl fun x _ ↦ congrFun heq x,
    e.symm.sum_comp (fun x : ↥I ↦ ‖lam x.1‖ₑ ^ p), Finset.univ_eq_attach]
  exact Finset.sum_attach I (fun i ↦ ‖lam i‖ₑ ^ p)

/-- Lifting a uniform `H^{p, q₂, s₂}` bound on individual `(p, q₁, s₁)`-atoms to the full
quasinorm comparison on `H^{p, q₁, s₁}_{at}(ℤ^n)`. -/
theorem discreteAtomicHardyEPow_le_mul_of_atoms {n : ℕ} {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) {q₁ q₂ : ℝ≥0∞} (hq₂ : 1 ≤ q₂) {s₁ s₂ : ℕ} {C : ℝ} (hC : 0 < C)
    (hbound : ∀ (Q : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ),
      IsDiscretePQAtom p q₁ s₁ Q a → discreteAtomicHardyEPow n p q₂ s₂ a ≤ ENNReal.ofReal C)
    (f : (Fin n → ℤ) → ℂ) :
    discreteAtomicHardyEPow n p q₂ s₂ f ≤
      ENNReal.ofReal C * discreteAtomicHardyEPow n p q₁ s₁ f := by
  by_cases hf : MemDiscreteAtomicHardy n p q₁ s₁ f
  · have h_one : ∀ (lam : ℕ → ℂ) (Q : ℕ → Finset (Fin n → ℤ)) (a : ℕ → (Fin n → ℤ) → ℂ),
        IsDiscreteAtomicDecomp p q₁ s₁ f lam Q a →
        discreteAtomicHardyEPow n p q₂ s₂ f ≤ ENNReal.ofReal C * ∑' k : ℕ, ‖lam k‖ₑ ^ p := by
      intro lam Q a hdec
      have hdelta : ∀ δ : ℝ, 0 < δ →
          discreteAtomicHardyEPow n p q₂ s₂ f ≤
            ENNReal.ofReal (C * (1 + δ)) * ∑' k : ℕ, ‖lam k‖ₑ ^ p := by
        intro δ hδ
        have hex : ∀ k : ℕ,
            ∃ (μ : ℕ → ℂ) (R : ℕ → Finset (Fin n → ℤ)) (b : ℕ → (Fin n → ℤ) → ℂ),
              IsDiscreteAtomicDecomp p q₂ s₂ (a k) μ R b ∧
              ∑' r : ℕ, ‖μ r‖ₑ ^ p < ENNReal.ofReal (C * (1 + δ)) := fun k ↦ by
          have hlt : discreteAtomicHardyEPow n p q₂ s₂ (a k) < ENNReal.ofReal (C * (1 + δ)) :=
            (hbound (Q k) (a k) (hdec.atom k)).trans_lt
              ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by nlinarith))
          obtain ⟨μ, hμ⟩ := iInf_lt_iff.mp hlt
          obtain ⟨R, hR⟩ := iInf_lt_iff.mp hμ
          obtain ⟨b, hb⟩ := iInf_lt_iff.mp hR
          obtain ⟨hdec_k, hval⟩ := iInf_lt_iff.mp hb
          exact ⟨μ, R, b, hdec_k, hval⟩
        choose μ R b hμ_dec hμ_lt using hex
        let e := Nat.pairEquiv.symm
        let lam' : ℕ → ℂ := fun t ↦ lam (e t).1 * μ (e t).1 (e t).2
        let Q' : ℕ → Finset (Fin n → ℤ) := fun t ↦ R (e t).1 (e t).2
        let a' : ℕ → (Fin n → ℤ) → ℂ := fun t ↦ b (e t).1 (e t).2
        have he_apply : ∀ x : ℕ × ℕ, e (Function.uncurry Nat.pair x) = x :=
          Nat.pairEquiv.symm_apply_apply
        have hrow_rpow : ∀ k : ℕ, ∑' r : ℕ, ‖μ k r‖ ^ p ≤ C * (1 + δ) := fun k ↦ by
          have hts : (∑' r : ℕ, ‖μ k r‖ₑ ^ p) = ENNReal.ofReal (∑' r : ℕ, ‖μ k r‖ ^ p) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              (hμ_dec k).summable_rpow]
            exact tsum_congr fun r ↦ by
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le]
          exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (hts ▸ hμ_lt k)).le
        have hprod_rpow : Summable fun x : ℕ × ℕ ↦ ‖lam x.1 * μ x.1 x.2‖ ^ p := by
          rw [summable_prod_of_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
          refine ⟨fun k ↦ ?_, ?_⟩
          · simp_rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
            exact (hμ_dec k).summable_rpow.mul_left _
          · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦
              Real.rpow_nonneg (norm_nonneg _) _) (fun k ↦ ?_)
              (hdec.summable_rpow.mul_right (C * (1 + δ)))
            simp_rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), tsum_mul_left]
            exact mul_le_mul_of_nonneg_left (hrow_rpow k) (Real.rpow_nonneg (norm_nonneg _) _)
        have hrow_l1 : ∀ k : ℕ, ∑' r : ℕ, ‖μ k r‖ ≤ (C * (1 + δ)) ^ (1 / p) := fun k ↦ by
          have hts_l1 : (∑' r : ℕ, ‖μ k r‖ₑ) = ENNReal.ofReal (∑' r : ℕ, ‖μ k r‖) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
              ((hμ_dec k).summable_lam hp₀ hp₁)]
            exact tsum_congr fun r ↦ (ofReal_norm _).symm
          have hlq := ENNReal.Lq_le_Lp_tsum (fun r ↦ ‖μ k r‖ₑ) hp₀ hp₁
          simp only [ENNReal.rpow_one, one_div_one] at hlq
          have hbd : ∑' r : ℕ, ‖μ k r‖ₑ ≤ ENNReal.ofReal ((C * (1 + δ)) ^ (1 / p)) :=
            hlq.trans ((ENNReal.rpow_le_rpow (hμ_lt k).le (one_div_nonneg.mpr hp₀.le)).trans_eq
              (ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp₀.le)))
          exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hts_l1 ▸ hbd)
        have hprod_l1 : Summable fun x : ℕ × ℕ ↦ ‖lam x.1 * μ x.1 x.2‖ := by
          rw [summable_prod_of_nonneg fun _ ↦ norm_nonneg _]
          refine ⟨fun k ↦ ?_, ?_⟩
          · simp_rw [norm_mul]; exact ((hμ_dec k).summable_lam hp₀ hp₁).mul_left _
          · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
              (fun k ↦ ?_) ((hdec.summable_lam hp₀ hp₁).mul_right ((C * (1 + δ)) ^ (1 / p)))
            simp_rw [norm_mul, tsum_mul_left]
            exact mul_le_mul_of_nonneg_left (hrow_l1 k) (norm_nonneg _)
        have hdec' : IsDiscreteAtomicDecomp p q₂ s₂ f lam' Q' a' :=
          { atom := fun t ↦ (hμ_dec (e t).1).atom (e t).2
            summable_rpow := by
              have hcomp_rpow : ((fun k : ℕ ↦ ‖lam' k‖ ^ p) ∘ Nat.pairEquiv) =
                  fun x : ℕ × ℕ ↦ ‖lam x.1 * μ x.1 x.2‖ ^ p := by
                ext x; dsimp only [Function.comp_def, lam']
                rw [Nat.pairEquiv.symm_apply_apply x]
              exact (Nat.pairEquiv.summable_iff).mp (hcomp_rpow ▸ hprod_rpow)
            hasSum := fun j ↦ by
              have hprod_j : Summable fun x : ℕ × ℕ ↦ lam x.1 * μ x.1 x.2 * b x.1 x.2 j := by
                refine Summable.of_norm_bounded hprod_l1 fun x ↦ ?_
                have hb1 : ‖b x.1 x.2 j‖ ≤ 1 := by
                  by_cases hj : j ∈ R x.1 x.2
                  · exact (Finset.single_le_sum (f := fun i ↦ ‖b x.1 x.2 i‖)
                      (fun _ _ ↦ norm_nonneg _) hj).trans
                      (((hμ_dec x.1).atom x.2).sum_norm_le_one hp₀ hp₁ hq₂)
                  · simp [((hμ_dec x.1).atom x.2).eq_zero_of_notMem j hj]
                rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hb1
              have hts_eq : ∑' x : ℕ × ℕ, lam x.1 * μ x.1 x.2 * b x.1 x.2 j = f j := by
                rw [hprod_j.tsum_prod]
                have hinner : ∀ k, (∑' r, lam k * μ k r * b k r j) = lam k * a k j := fun k ↦ by
                  simp_rw [mul_assoc, tsum_mul_left, ((hμ_dec k).hasSum j).tsum_eq]
                simp_rw [hinner]; exact (hdec.hasSum j).tsum_eq
              have hcomp_j : ((fun k : ℕ ↦ lam' k * a' k j) ∘ Nat.pairEquiv) =
                  fun x : ℕ × ℕ ↦ lam x.1 * μ x.1 x.2 * b x.1 x.2 j := by
                ext x; dsimp only [Function.comp_def, lam', a']
                rw [Nat.pairEquiv.symm_apply_apply x]
              exact (Nat.pairEquiv.hasSum_iff).mp (hcomp_j ▸ (hts_eq ▸ hprod_j.hasSum)) }
        refine (discreteAtomicHardyEPow_le_of_decomp hdec').trans ?_
        calc
          ∑' t : ℕ, ‖lam' t‖ₑ ^ p
            = ∑' x : ℕ × ℕ, ‖lam x.1‖ₑ ^ p * ‖μ x.1 x.2‖ₑ ^ p := by
              rw [← Nat.pairEquiv.tsum_eq (fun t ↦ ‖lam' t‖ₑ ^ p)]
              refine tsum_congr fun x ↦ ?_
              dsimp only [lam']; rw [show e (Nat.pairEquiv x) = x from he_apply x, eNorm_mul,
                ENNReal.mul_rpow_of_nonneg _ _ hp₀.le]
          _ = ∑' k : ℕ, ‖lam k‖ₑ ^ p * ∑' r : ℕ, ‖μ k r‖ₑ ^ p := by
              rw [tsum_prod']
              exact tsum_congr fun k ↦ by dsimp only; exact ENNReal.tsum_mul_left
          _ ≤ ∑' k : ℕ, ‖lam k‖ₑ ^ p * ENNReal.ofReal (C * (1 + δ)) :=
              tsum_le_tsum fun k ↦ mul_le_mul_of_nonneg_left (hμ_lt k).le bot_le
          _ = ENNReal.ofReal (C * (1 + δ)) * ∑' k : ℕ, ‖lam k‖ₑ ^ p := by
              rw [ENNReal.tsum_mul_right, mul_comm]
      by_cases htop : (∑' k : ℕ, ‖lam k‖ₑ ^ p) = ⊤
      · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']; exact le_top
      · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        let S := ∑' k : ℕ, ‖lam k‖ₑ ^ p
        let δ : ℝ := (ε : ℝ) / (C * (S.toReal + 1))
        have hδ : 0 < δ := div_pos hε (by positivity)
        have hmul : ENNReal.ofReal (C * (1 + δ)) * S ≤ ENNReal.ofReal C * S + ε := by
          have hadd : ENNReal.ofReal (C * (1 + δ)) = ENNReal.ofReal C + ENNReal.ofReal (C * δ) := by
            rw [mul_add, mul_one, ENNReal.ofReal_add hC.le (by positivity)]
          rw [hadd, add_mul]
          refine add_le_add le_rfl ?_
          have hS_le : S ≤ ENNReal.ofReal (S.toReal + 1) := by
            calc
              S = ENNReal.ofReal S.toReal := (ENNReal.ofReal_toReal htop).symm
              _ ≤ ENNReal.ofReal (S.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)
          calc
            ENNReal.ofReal (C * δ) * S ≤ ENNReal.ofReal (C * δ) * ENNReal.ofReal (S.toReal + 1) :=
              mul_le_mul_of_nonneg_left hS_le bot_le
            _ = ENNReal.ofReal ((C * δ) * (S.toReal + 1)) :=
              (ENNReal.ofReal_mul (by positivity)).symm
            _ = (ε : ℝ≥0∞) := by
                have hS1 : (S.toReal + 1) ≠ 0 := by positivity
                rw [show (C * δ) * (S.toReal + 1) =
                  (ε : ℝ) by dsimp only [δ]; field_simp [hC.ne', hS1],
                  ENNReal.ofReal_coe_nnreal]
        exact (hdelta δ hδ).trans hmul
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let η : ℝ≥0∞ := (ε : ℝ≥0∞) / ENNReal.ofReal (C + 1)
    have hη_pos : 0 < η := ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' ENNReal.ofReal_ne_top
    obtain ⟨lam, Q, a, hdec, hlt⟩ := exists_decomp_lt_add hf hη_pos
    calc
      discreteAtomicHardyEPow n p q₂ s₂ f
        ≤ ENNReal.ofReal C * ∑' k : ℕ, ‖lam k‖ₑ ^ p := h_one lam Q a hdec
      _ ≤ ENNReal.ofReal C * (discreteAtomicHardyEPow n p q₁ s₁ f + η) :=
          mul_le_mul_of_nonneg_left hlt.le bot_le
      _ = ENNReal.ofReal C * discreteAtomicHardyEPow n p q₁ s₁ f + ENNReal.ofReal C * η :=
        mul_add _ _ _
      _ ≤ ENNReal.ofReal C * discreteAtomicHardyEPow n p q₁ s₁ f + (ε : ℝ≥0∞) := by
          refine add_le_add le_rfl ?_
          have hCle : ENNReal.ofReal C ≤ ENNReal.ofReal (C + 1) :=
            ENNReal.ofReal_le_ofReal (by linarith)
          have hne0 : ENNReal.ofReal (C + 1) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
          calc
            ENNReal.ofReal C * ((ε : ℝ≥0∞) / ENNReal.ofReal (C + 1))
              ≤ ENNReal.ofReal (C + 1) * ((ε : ℝ≥0∞) / ENNReal.ofReal (C + 1)) :=
                mul_le_mul_of_nonneg_right hCle bot_le
            _ = (ε : ℝ≥0∞) := ENNReal.mul_div_cancel hne0 ENNReal.ofReal_ne_top
  · have htop : discreteAtomicHardyEPow n p q₁ s₁ f = ⊤ := eq_top_iff.mpr (not_lt.mp hf)
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact le_top

private lemma dyadicCubeAvg_ge_scale_le_of_dyadicSupport {n : ℕ} (hn : 1 ≤ n) {M : ℕ}
    {f : (Fin n → ℤ) → ℂ} (hsupp : ∀ j, j ∉ discreteDyadicCube M 0 → f j = 0)
    {t₀ : ℝ} (ht₀ : dyadicCubeAvg f M 0 ≤ t₀) (ht₀_nn : 0 ≤ t₀) :
    ∀ r ≥ M, ∀ m : Fin n → ℤ, dyadicCubeAvg f r m ≤ t₀ := by
  intro r hr m
  by_cases hdisj : Disjoint (discreteDyadicCube r m) (discreteDyadicCube M 0)
  · have hsum0 : ∑ i ∈ discreteDyadicCube r m, ‖f i‖ = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hsupp i (Finset.disjoint_left.mp hdisj hi)]
    simpa [dyadicCubeAvg_def, hsum0] using ht₀_nn
  · rcases discreteDyadicCube_nested_or_disjoint r M m 0 with hsub | hsub | hdj
    · have hrM : r = M := by
        rcases eq_or_lt_of_le hr with rfl | hgt
        · rfl
        · exfalso
          have hlt :
              (discreteDyadicCube (n := n) M 0).card < (discreteDyadicCube r m).card := by
            simp only [card_discreteDyadicCube]
            exact Nat.pow_lt_pow_left (Nat.pow_lt_pow_right (by norm_num) hgt) (by omega)
          have hle := Finset.card_le_card hsub; omega
      subst hrM
      obtain ⟨i, hi⟩ := (isDiscreteCube_discreteDyadicCube r m).nonempty
      have hm0 : m = 0 := (mem_discreteDyadicCube_iff_index_eq.mp hi).symm.trans
        (mem_discreteDyadicCube_iff_index_eq.mp (hsub hi))
      subst hm0; exact ht₀
    · have hsum_eq : ∑ i ∈ discreteDyadicCube r m, ‖f i‖ = ∑ i ∈ discreteDyadicCube M 0, ‖f i‖ :=
        (Finset.sum_subset hsub fun i _ hi ↦ by simp [hsupp i hi]).symm
      have hcard_le :
          ((discreteDyadicCube (n := n) M 0).card : ℝ) ≤ ((discreteDyadicCube r m).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      have hcard_pos : (0 : ℝ) < (discreteDyadicCube (n := n) M 0).card :=
        Nat.cast_pos.mpr (isDiscreteCube_discreteDyadicCube M 0).card_pos
      calc
        dyadicCubeAvg f r m =
          (∑ i ∈ discreteDyadicCube M 0, ‖f i‖) / ((discreteDyadicCube r m).card : ℝ) := by
            simp [dyadicCubeAvg_def, hsum_eq]
        _ ≤ dyadicCubeAvg f M 0 :=
          div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            hcard_pos hcard_le
        _ ≤ t₀ := ht₀
    · exact absurd hdj hdisj

private lemma dyadicStopCubes_sub_dyadicCube {n : ℕ} (hn : 1 ≤ n) {M : ℕ} {f : (Fin n → ℤ) → ℂ}
    (hsupp : ∀ j, j ∉ discreteDyadicCube M 0 → f j = 0) {t₀ t : ℝ} (ht₀ : dyadicCubeAvg f M 0 ≤ t₀)
    (ht₀_pos : 0 < t₀) (ht : t₀ ≤ t) :
    (∀ p ∈ dyadicStopCubes f (discreteDyadicCube M 0) M t,
      discreteDyadicCube p.1 p.2 ⊆ discreteDyadicCube M 0 ∧
      dyadicCubeAvg f p.1 p.2 ≤ (2 : ℝ) ^ n * t) ∧
    (dyadicStopOmega f (discreteDyadicCube M 0) M t ⊆ discreteDyadicCube M 0) := by
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht
  have hR_eq : ∀ r ≥ M, ∀ k : Fin n → ℤ, dyadicCubeAvg f r k ≤ t := fun r hr k ↦
    (dyadicCubeAvg_ge_scale_le_of_dyadicSupport hn hsupp ht₀ ht₀_pos.le r hr k).trans ht
  obtain ⟨_, hscale, _, hcube, hmem_cubes⟩ := dyadicStop_props hn hsupp ht_pos hR_eq
  have hsub : ∀ p ∈ dyadicStopCubes f (discreteDyadicCube M 0) M t,
      discreteDyadicCube p.1 p.2 ⊆ discreteDyadicCube M 0 := fun p hp ↦ by
    have hndisj : ¬ Disjoint (discreteDyadicCube p.1 p.2) (discreteDyadicCube M 0) := fun hdj ↦ by
      have hsum0 : ∑ i ∈ discreteDyadicCube p.1 p.2, ‖f i‖ = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hsupp i (Finset.disjoint_left.mp hdj hi)]
      have havg0 : dyadicCubeAvg f p.1 p.2 = 0 := by simp [dyadicCubeAvg_def, hsum0]
      linarith [(hcube p hp).2]
    rcases discreteDyadicCube_nested_or_disjoint p.1 M p.2 0 with h1 | h2 | hdj
    · exact h1
    · exfalso
      have hlt : (discreteDyadicCube p.1 p.2).card < (discreteDyadicCube (n := n) M 0).card := by
        simp only [card_discreteDyadicCube]
        exact Nat.pow_lt_pow_left (Nat.pow_lt_pow_right (by norm_num) (hcube p hp).1) (by omega)
      have hle := Finset.card_le_card h2; omega
    · exact absurd hdj hndisj
  have havg : ∀ p ∈ dyadicStopCubes f (discreteDyadicCube M 0) M t,
      dyadicCubeAvg f p.1 p.2 ≤ (2 : ℝ) ^ n * t := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
    let r := dyadicStopScale f M t j
    let k := discreteDyadicCubeIndex r j
    have hpar_sub : discreteDyadicCube r k ⊆ discreteDyadicCube (r + 1) (fun i ↦ k i / 2) :=
      discreteDyadicCube_subset_parent r k
    have hpar_avg : dyadicCubeAvg f (r + 1) (fun i ↦ k i / 2) ≤ t := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt (hscale j hj).1) with heq | hlt
      · exact hR_eq (r + 1) heq.ge _
      · by_contra hgt; push Not at hgt
        have hidx : discreteDyadicCubeIndex (r + 1) j = fun i ↦ k i / 2 :=
          mem_discreteDyadicCube_iff_index_eq.mp (hpar_sub (mem_discreteDyadicCube_self r j))
        have hle := (hscale j hj).2.2 (r + 1) hlt (hidx.symm ▸ hgt)
        omega
    have hsum_le : ∑ i ∈ discreteDyadicCube r k, ‖f i‖ ≤
        ∑ i ∈ discreteDyadicCube (r + 1) (fun i ↦ k i / 2), ‖f i‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hpar_sub fun _ _ _ ↦ norm_nonneg _
    have hcard_pos : (0 : ℝ) < (discreteDyadicCube r k).card :=
      Nat.cast_pos.mpr (isDiscreteCube_discreteDyadicCube r k).card_pos
    have hcard_par : ((discreteDyadicCube (r + 1) (fun i ↦ k i / 2)).card : ℝ) =
        (2 : ℝ) ^ n * ((discreteDyadicCube r k).card : ℝ) := by
      simp only [card_discreteDyadicCube, pow_succ', mul_pow]; push_cast; ring
    have hp_pos : (0 : ℝ) < (discreteDyadicCube (r + 1) (fun i ↦ k i / 2)).card :=
      Nat.cast_pos.mpr (isDiscreteCube_discreteDyadicCube _ _).card_pos
    change (∑ i ∈ discreteDyadicCube r k, ‖f i‖) / ((discreteDyadicCube r k).card : ℝ) ≤
      (2 : ℝ) ^ n * t
    rw [div_le_iff₀ hcard_pos]
    calc
      ∑ i ∈ discreteDyadicCube r k, ‖f i‖
        ≤ ∑ i ∈ discreteDyadicCube (r + 1) (fun i ↦ k i / 2), ‖f i‖ := hsum_le
      _ ≤ t * ((discreteDyadicCube (r + 1) (fun i ↦ k i / 2)).card : ℝ) :=
          (div_le_iff₀ hp_pos).mp hpar_avg
      _ = (2 : ℝ) ^ n * t * ((discreteDyadicCube r k).card : ℝ) := by rw [hcard_par]; ring
  refine ⟨fun p hp ↦ ⟨hsub p hp, havg p hp⟩, fun j hj ↦ ?_⟩
  obtain ⟨p, hp, hjp⟩ := (hmem_cubes j).mp hj
  exact hsub p hp hjp

private lemma discreteAtomicHardyEPow_finset_sum_le {n : ℕ} {p : ℝ} (hp₀ : 0 < p)
    {q : ℝ≥0∞} {s : ℕ} {ι : Type*} (I : Finset ι) (g : ι → (Fin n → ℤ) → ℂ) :
    discreteAtomicHardyEPow n p q s (fun j ↦ ∑ i ∈ I, g i j) ≤
      ∑ i ∈ I, discreteAtomicHardyEPow n p q s (g i) := by
  classical
  induction I using Finset.induction_on with
  | empty => change discreteAtomicHardyEPow n p q s 0 ≤ 0; rw [discreteAtomicHardyEPow_zero hp₀]
  | @insert i I hi ih =>
    have hfun : (fun j : Fin n → ℤ ↦ ∑ x ∈ insert i I, g x j) =
        g i + fun j ↦ ∑ x ∈ I, g x j := by ext j; simp [Finset.sum_insert hi]
    rw [hfun, Finset.sum_insert hi]
    exact (discreteAtomicHardyEPow_add_le p q s _ _).trans (add_le_add le_rfl ih)

private lemma isDiscretePQAtom_of_bound {n : ℕ} {p : ℝ} {s : ℕ}
    {Q : Finset (Fin n → ℤ)} (hQ : IsDiscreteCube Q) {g : (Fin n → ℤ) → ℂ}
    (hsupp : ∀ j, j ∉ Q → g j = 0)
    (hmom : ∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s → ∑ j ∈ Q, multiPow j β * g j = 0)
    {B : ℝ} (hB : 0 < B) (hnorm : ∀ j, ‖g j‖ ≤ B) :
    IsDiscretePQAtom p ∞ s Q ((((B * (Q.card : ℝ) ^ p⁻¹)⁻¹ : ℝ) : ℂ) • g) := by
  have hQ_pos : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr hQ.card_pos
  let c : ℝ := (B * (Q.card : ℝ) ^ p⁻¹)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (mul_pos hB (Real.rpow_pos_of_pos hQ_pos _))
  refine isDiscretePQAtom_top_iff.mpr
    ⟨hQ, fun j hj ↦ by simp [hsupp j hj], fun j ↦ ?_, fun β hβ ↦ ?_⟩
  · change ‖(c : ℂ) * g j‖ ≤ (Q.card : ℝ) ^ (-p⁻¹)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
    calc
      c * ‖g j‖ ≤ c * B := mul_le_mul_of_nonneg_left (hnorm j) hc_pos.le
      _ = ((Q.card : ℝ) ^ p⁻¹)⁻¹ := by dsimp only [c]; field_simp [hB.ne']
      _ = (Q.card : ℝ) ^ (-p⁻¹) := (Real.rpow_neg hQ_pos.le _).symm
  · change ∑ j ∈ Q, multiPow j β * ((c : ℂ) * g j) = 0
    simp_rw [mul_left_comm _ (c : ℂ), ← Finset.mul_sum, hmom β hβ, mul_zero]

private lemma discreteAtomicHardyEPow_top_le_of_bound {n : ℕ} {p : ℝ} (hp₀ : 0 < p) {s : ℕ}
    {Q : Finset (Fin n → ℤ)} (hQ : IsDiscreteCube Q) {g : (Fin n → ℤ) → ℂ}
    (hsupp : ∀ j, j ∉ Q → g j = 0)
    (hmom : ∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s → ∑ j ∈ Q, multiPow j β * g j = 0)
    {B : ℝ} (hB : 0 ≤ B) (hnorm : ∀ j, ‖g j‖ ≤ B) :
    discreteAtomicHardyEPow n p ∞ s g ≤ ENNReal.ofReal (B ^ p * (Q.card : ℝ)) := by
  have hQ_pos : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr hQ.card_pos
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · have hg0 : g = 0 := by ext j; exact norm_le_zero_iff.mp (hnorm j)
    rw [hg0, discreteAtomicHardyEPow_zero hp₀]; exact bot_le
  · let lam : ℝ := B * (Q.card : ℝ) ^ p⁻¹
    have hlam_pos : 0 < lam := mul_pos hBpos (Real.rpow_pos_of_pos hQ_pos _)
    have ha := isDiscretePQAtom_of_bound (p := p) hQ hsupp hmom hBpos hnorm
    have hg_eq : (lam : ℂ) • ((((B * (Q.card : ℝ) ^ p⁻¹)⁻¹ : ℝ) : ℂ) • g) = g := by
      ext j
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        ← Complex.ofReal_mul]
      dsimp only [lam]
      rw [mul_inv_cancel₀ hlam_pos.ne', Complex.ofReal_one, one_mul]
    have hle := hg_eq ▸ discreteAtomicHardyEPow_single_atom hp₀ ha (lam : ℂ)
    refine hle.trans_eq ?_
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos,
      ENNReal.ofReal_rpow_of_nonneg hlam_pos.le hp₀.le]
    congr 1; dsimp only [lam]
    rw [Real.mul_rpow hBpos.le (Real.rpow_nonneg hQ_pos.le _), ← Real.rpow_mul hQ_pos.le,
      inv_mul_cancel₀ hp₀.ne', Real.rpow_one]

private lemma dyadicStopCubes_nested {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ℤ) → ℂ}
    {S : Finset (Fin n → ℤ)} (hf : ∀ j, j ∉ S → f j = 0) {R : ℕ} {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (hR : ∀ r ≥ R, ∀ k : Fin n → ℤ, dyadicCubeAvg f r k ≤ t₁)
    {p₁ p₂ : ℕ × (Fin n → ℤ)} (hp₁ : p₁ ∈ dyadicStopCubes f S R t₁)
    (hp₂ : p₂ ∈ dyadicStopCubes f S R t₂)
    (hndisj : ¬ Disjoint (discreteDyadicCube p₂.1 p₂.2) (discreteDyadicCube p₁.1 p₁.2)) :
    discreteDyadicCube p₂.1 p₂.2 ⊆ discreteDyadicCube p₁.1 p₁.2 := by
  have hR₂ : ∀ r ≥ R, ∀ k : Fin n → ℤ, dyadicCubeAvg f r k ≤ t₂ :=
    fun r hr k ↦ (hR r hr k).trans ht₁₂
  obtain ⟨_, hscale₁, _, _, _⟩ := dyadicStop_props hn hf ht₁ hR
  obtain ⟨_, _, _, hcube₂, _⟩ := dyadicStop_props hn hf (lt_of_lt_of_le ht₁ ht₁₂) hR₂
  rcases discreteDyadicCube_nested_or_disjoint p₂.1 p₁.1 p₂.2 p₁.2 with hsub | hsub | hdj
  · exact hsub
  · by_cases heq : p₁ = p₂
    · subst heq; exact subset_rfl
    · exfalso
      have hlt : p₁.1 < p₂.1 := dyadicCube_sub_lt_scale hn hsub heq
      rcases Finset.mem_image.mp hp₁ with ⟨j₁, hj₁, rfl⟩
      have hidx : discreteDyadicCubeIndex p₂.1 j₁ = p₂.2 :=
        mem_discreteDyadicCube_iff_index_eq.mp (hsub (mem_discreteDyadicCube_self _ _))
      have hle := (hscale₁ j₁ hj₁).2.2 p₂.1 (hcube₂ p₂ hp₂).1
        (hidx.symm ▸ ht₁₂.trans_lt (hcube₂ p₂ hp₂).2)
      omega
  · exact absurd hdj hndisj

private lemma dyadicStopCubes_sum_eq_filter {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ℤ) → ℂ}
    {S : Finset (Fin n → ℤ)} (hf : ∀ j, j ∉ S → f j = 0) {R : ℕ} {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (hR : ∀ r ≥ R, ∀ k : Fin n → ℤ, dyadicCubeAvg f r k ≤ t₁)
    (F : ℕ × (Fin n → ℤ) → ℂ) :
    ∑ v ∈ dyadicStopCubes f S R t₂, F v =
      ∑ u ∈ dyadicStopCubes f S R t₁,
        ∑ v ∈ (dyadicStopCubes f S R t₂).filter
          (fun v ↦ discreteDyadicCube v.1 v.2 ⊆ discreteDyadicCube u.1 u.2), F v := by
  have hR₂ : ∀ r ≥ R, ∀ k : Fin n → ℤ, dyadicCubeAvg f r k ≤ t₂ :=
    fun r hr k ↦ (hR r hr k).trans ht₁₂
  obtain ⟨_, _, hdisj₁, _, hmem_cubes₁⟩ := dyadicStop_props hn hf ht₁ hR
  obtain ⟨_, _, _, _, hmem_cubes₂⟩ := dyadicStop_props hn hf (lt_of_lt_of_le ht₁ ht₁₂) hR₂
  let sub : ℕ × (Fin n → ℤ) → Finset (ℕ × (Fin n → ℤ)) := fun u ↦
    (dyadicStopCubes f S R t₂).filter fun v ↦
      discreteDyadicCube v.1 v.2 ⊆ discreteDyadicCube u.1 u.2
  have hdisj_sub : (dyadicStopCubes f S R t₁ : Set (ℕ × (Fin n → ℤ))).PairwiseDisjoint sub :=
    fun u₁ hu₁ u₂ hu₂ hne ↦ Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
      obtain ⟨j, hj⟩ := (isDiscreteCube_discreteDyadicCube v.1 v.2).nonempty
      exact Finset.disjoint_left.mp (hdisj₁ hu₁ hu₂ hne)
        ((Finset.mem_filter.mp hv₁).2 hj) ((Finset.mem_filter.mp hv₂).2 hj)
  have hcov : (dyadicStopCubes f S R t₁).biUnion sub = dyadicStopCubes f S R t₂ := by
    ext v; simp only [Finset.mem_biUnion, sub, Finset.mem_filter]
    refine ⟨by rintro ⟨_, _, hv, _⟩; exact hv, fun hv ↦ ?_⟩
    obtain ⟨j, hjv⟩ := (isDiscreteCube_discreteDyadicCube v.1 v.2).nonempty
    obtain ⟨u, hu, hju⟩ := (hmem_cubes₁ j).mp
      (dyadicStopOmega_mono f S R ht₁₂ ((hmem_cubes₂ j).mpr ⟨v, hv, hjv⟩))
    exact ⟨u, hu, hv, dyadicStopCubes_nested hn hf ht₁ ht₁₂ hR hu hv
      (Finset.not_disjoint_iff.mpr ⟨j, hjv, hju⟩)⟩
  calc
    ∑ v ∈ dyadicStopCubes f S R t₂, F v =
      ∑ v ∈ (dyadicStopCubes f S R t₁).biUnion sub, F v := by rw [hcov]
    _ = ∑ u ∈ dyadicStopCubes f S R t₁, ∑ v ∈ sub u, F v := Finset.sum_biUnion hdisj_sub

private noncomputable def dyadicCorner {n : ℕ} (r : ℕ) (k : Fin n → ℤ) : Fin n → ℤ :=
  fun i ↦ k i * (2 ^ r : ℤ)

private noncomputable def dyadicProj {n : ℕ} (s r : ℕ) (k : Fin n → ℤ) (f : (Fin n → ℤ) → ℂ) :
    (Fin n → ℤ) → ℂ :=
  discreteCubePolyProj (dyadicCorner r k) (2 ^ r) s f

private lemma sum_multiPow_mul_ite_sub_dyadicProj_eq_zero {n s r : ℕ} {k : Fin n → ℤ}
    {D : Finset (Fin n → ℤ)} (hsub : discreteDyadicCube r k ⊆ D) (f : (Fin n → ℤ) → ℂ)
    {β : Fin n → ℕ} (hβ : ∑ l : Fin n, β l ≤ s) :
    ∑ j ∈ D, multiPow j β *
      (if j ∈ discreteDyadicCube r k then f j - dyadicProj s r k f j else 0) = 0 := by
  have hmul : ∀ j : Fin n → ℤ,
      multiPow j β * (if j ∈ discreteDyadicCube r k then f j - dyadicProj s r k f j else 0) =
        if j ∈ discreteDyadicCube r k then
          multiPow j β * (f j - dyadicProj s r k f j) else 0 := fun j ↦ by
    split_ifs <;> simp
  simp_rw [hmul]
  rw [← Finset.sum_subset hsub fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hj h)]
  rw [Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h hj)]
  exact sum_mul_sub_discreteCubePolyProj_eq_zero _ _ s f (multiPow_mem_polySubmodule hβ)

private lemma sum_ite_mem_dyadic_eq_of_mem {n : ℕ} {U : Finset (ℕ × (Fin n → ℤ))}
    (hdisj : (U : Set (ℕ × (Fin n → ℤ))).PairwiseDisjoint fun p ↦ discreteDyadicCube p.1 p.2)
    {u₀ : ℕ × (Fin n → ℤ)} (hu₀ : u₀ ∈ U) {j : Fin n → ℤ}
    (hj : j ∈ discreteDyadicCube u₀.1 u₀.2) (g : ℕ × (Fin n → ℤ) → ℂ) :
    (∑ u ∈ U, if j ∈ discreteDyadicCube u.1 u.2 then g u else 0) = g u₀ := by
  rw [Finset.sum_eq_single u₀]
  · exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hj)
  · intro u hu hne
    exact ite_eq_right_iff.mpr fun h ↦
      False.elim (Finset.disjoint_left.mp (hdisj hu₀ hu hne.symm) hj h)
  · intro hnot; exact False.elim (hnot hu₀)

private noncomputable def czBad {n : ℕ} (s M : ℕ) (f : (Fin n → ℤ) → ℂ) (t : ℝ)
    (j : Fin n → ℤ) : ℂ :=
  ∑ u ∈ dyadicStopCubes f (discreteDyadicCube M 0) M t,
    if j ∈ discreteDyadicCube u.1 u.2 then f j - dyadicProj s u.1 u.2 f j else 0

private noncomputable def czGood {n : ℕ} (s M : ℕ) (f : (Fin n → ℤ) → ℂ) (t : ℝ)
    (j : Fin n → ℤ) : ℂ :=
  (if j ∈ discreteDyadicCube M 0 then f j else 0) - czBad s M f t j

private noncomputable def czLayer {n : ℕ} (s M : ℕ) (f : (Fin n → ℤ) → ℂ) (t₂ : ℝ)
    (u : ℕ × (Fin n → ℤ)) (j : Fin n → ℤ) : ℂ :=
  (if j ∈ discreteDyadicCube u.1 u.2 then f j - dyadicProj s u.1 u.2 f j else 0) -
    ∑ v ∈ (dyadicStopCubes f (discreteDyadicCube M 0) M t₂).filter
        (fun v ↦ discreteDyadicCube v.1 v.2 ⊆ discreteDyadicCube u.1 u.2),
      if j ∈ discreteDyadicCube v.1 v.2 then f j - dyadicProj s v.1 v.2 f j else 0

private lemma czBad_sub_eq_sum_czLayer {n : ℕ} (hn : 1 ≤ n) (s M : ℕ)
    {f : (Fin n → ℤ) → ℂ} (hsupp : ∀ j, j ∉ discreteDyadicCube M 0 → f j = 0)
    {t₀ t₁ t₂ : ℝ} (ht₀ : dyadicCubeAvg f M 0 ≤ t₀) (ht₀_pos : 0 < t₀) (ht₀₁ : t₀ ≤ t₁)
    (ht₁₂ : t₁ ≤ t₂) (j : Fin n → ℤ) :
    czBad s M f t₁ j - czBad s M f t₂ j =
      ∑ u ∈ dyadicStopCubes f (discreteDyadicCube M 0) M t₁, czLayer s M f t₂ u j := by
  have hR₁ : ∀ r ≥ M, ∀ k : Fin n → ℤ, dyadicCubeAvg f r k ≤ t₁ := fun r hr k ↦
    (dyadicCubeAvg_ge_scale_le_of_dyadicSupport hn hsupp ht₀ ht₀_pos.le r hr k).trans ht₀₁
  simp only [czLayer, Finset.sum_sub_distrib]; congr 1
  exact dyadicStopCubes_sum_eq_filter hn hsupp (lt_of_lt_of_le ht₀_pos ht₀₁) ht₁₂ hR₁
    (fun v ↦ if j ∈ discreteDyadicCube v.1 v.2 then f j - dyadicProj s v.1 v.2 f j else 0)

private lemma discreteAtomicHardyEPow_top_le_of_atom_zero {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq₁ : 1 ≤ q) (hq_top : q ≠ ∞)
    (hpq : ENNReal.ofReal p < q) (s : ℕ) {Cproj : ℝ} (hCproj : 0 < Cproj)
    (hproj_bd : ∀ (a : Fin n → ℤ) (L : ℕ), 1 ≤ L → ∀ (f : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ),
      j ∈ discreteCube a L → ‖discreteCubePolyProj a L s f j‖ ≤
        Cproj * (∑ i ∈ discreteCube a L, ‖f i‖) / ((discreteCube a L).card : ℝ))
    {L : ℕ} (hL : 1 ≤ L) {f : (Fin n → ℤ) → ℂ}
    (hf : IsDiscretePQAtom p q s (discreteCube (0 : Fin n → ℤ) L) f) :
    discreteAtomicHardyEPow n p ∞ s f ≤
      ENNReal.ofReal ((1 + Cproj * (2 : ℝ) ^ n) ^ p * (2 : ℝ) ^ n +
        (2 + 3 * Cproj * (2 : ℝ) ^ n) ^ p * (1 - (2 : ℝ) ^ (p - q.toReal))⁻¹) := by
  let Q := discreteCube (0 : Fin n → ℤ) L
  have hQ_cube : IsDiscreteCube Q := isDiscreteCube_discreteCube 0 hL
  have hQ_pos : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr hQ_cube.card_pos
  obtain ⟨M, hQ_sub, hD₀_card⟩ := exists_discreteDyadicCube_superset_zero (n := n) hL
  let D₀ := discreteDyadicCube (n := n) M 0
  have hD₀_cube : IsDiscreteCube D₀ := isDiscreteCube_discreteDyadicCube M 0
  have hsupp_D₀ : ∀ j, j ∉ D₀ → f j = 0 := fun j hj ↦ hf.eq_zero_of_notMem j fun h ↦ hj (hQ_sub h)
  let t₀ : ℝ := (Q.card : ℝ) ^ (-p⁻¹)
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hQ_pos _
  have hQ_le_D₀ : (Q.card : ℝ) ≤ (D₀.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hQ_sub)
  have hsum_l1 : ∑ i ∈ Q, ‖f i‖ ≤ (Q.card : ℝ) ^ (1 - 1 / p) := by
    have hts := hf.tsum_norm_rpow_le zero_lt_one (by simpa using hq₁)
    rw [tsum_eq_sum (s := Q) fun j hj ↦ by simp [hf.eq_zero_of_notMem j hj]] at hts
    simpa only [Real.rpow_one] using hts
  have ht₀_avg : dyadicCubeAvg f M 0 ≤ t₀ := by
    have hsum_eq : ∑ i ∈ D₀, ‖f i‖ = ∑ i ∈ Q, ‖f i‖ :=
      (Finset.sum_subset hQ_sub fun j _ hj ↦ by simp [hf.eq_zero_of_notMem j hj]).symm
    change (∑ i ∈ D₀, ‖f i‖) / (D₀.card : ℝ) ≤ t₀
    rw [hsum_eq]
    calc
      (∑ i ∈ Q, ‖f i‖) / (D₀.card : ℝ) ≤ (Q.card : ℝ) ^ (1 - 1 / p) / (Q.card : ℝ) :=
        div_le_div₀ (Real.rpow_nonneg hQ_pos.le _) hsum_l1 hQ_pos hQ_le_D₀
      _ = (Q.card : ℝ) ^ (1 - 1 / p - 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one (Q.card : ℝ), ← Real.rpow_add hQ_pos]; rfl
      _ = t₀ := by dsimp only [t₀]; rw [one_div]; congr 1; ring
  let t : ℕ → ℝ := fun k ↦ t₀ * (2 : ℝ) ^ k
  have ht_ge : ∀ k : ℕ, t₀ ≤ t k := fun k ↦
    le_mul_of_one_le_right ht₀_pos.le (one_le_pow₀ (by norm_num))
  have ht_pos : ∀ k : ℕ, 0 < t k := fun k ↦ lt_of_lt_of_le ht₀_pos (ht_ge k)
  have ht_succ : ∀ k : ℕ, t (k + 1) = 2 * t k := fun k ↦ by dsimp only [t]; rw [pow_succ]; ring
  have hproj_unif : ∀ {tk : ℝ} (htk : t₀ ≤ tk) {u : ℕ × (Fin n → ℤ)},
      u ∈ dyadicStopCubes f D₀ M tk → ∀ j ∈ discreteDyadicCube u.1 u.2,
        ‖dyadicProj s u.1 u.2 f j‖ ≤ Cproj * (2 : ℝ) ^ n * tk := fun {tk} htk {u} hu j hj ↦ by
    have havg_u := (dyadicStopCubes_sub_dyadicCube hn hsupp_D₀ ht₀_avg ht₀_pos htk).1 u hu |>.2
    have hpb := hproj_bd (dyadicCorner u.1 u.2) (2 ^ u.1) Nat.one_le_two_pow f j hj
    rw [show discreteCube (dyadicCorner u.1 u.2) (2 ^ u.1) = discreteDyadicCube u.1 u.2 from rfl]
      at hpb
    calc
      ‖dyadicProj s u.1 u.2 f j‖ ≤ Cproj * dyadicCubeAvg f u.1 u.2 := by
        simpa [dyadicProj, dyadicCubeAvg_def, mul_div_assoc] using hpb
      _ ≤ Cproj * ((2 : ℝ) ^ n * tk) := mul_le_mul_of_nonneg_left havg_u hCproj.le
      _ = Cproj * (2 : ℝ) ^ n * tk := by ring
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt t₀⁻¹ (by norm_num : (1 : ℝ) < 2)
  have hK_gt : 1 < t K := by
    have h1 : t₀⁻¹ * t₀ < (2 : ℝ) ^ K * t₀ := mul_lt_mul_of_pos_right hK ht₀_pos
    rwa [inv_mul_cancel₀ ht₀_pos.ne', mul_comm] at h1
  have hbad_K : czBad s M f (t K) = 0 := by
    have hR_K_all : ∀ r : ℕ, ∀ k : Fin n → ℤ, dyadicCubeAvg f r k ≤ t K := fun r k ↦ by
      have hsum_le : ∑ i ∈ discreteDyadicCube r k, ‖f i‖ ≤ 1 := by
        calc
          ∑ i ∈ discreteDyadicCube r k, ‖f i‖ = ∑ i ∈ discreteDyadicCube r k ∩ Q, ‖f i‖ := by
            symm; refine Finset.sum_subset Finset.inter_subset_left fun i _ hi ↦ ?_
            simp [hf.eq_zero_of_notMem i fun h ↦ hi (Finset.mem_inter.mpr ⟨‹_›, h⟩)]
          _ ≤ ∑ i ∈ Q, ‖f i‖ := Finset.sum_le_sum_of_subset_of_nonneg
            Finset.inter_subset_right fun _ _ _ ↦ norm_nonneg _
          _ ≤ 1 := hf.sum_norm_le_one hp₀ hp₁ hq₁
      have hcard1 : (1 : ℝ) ≤ ((discreteDyadicCube (n := n) r k).card : ℝ) := by
        exact_mod_cast (isDiscreteCube_discreteDyadicCube r k).card_pos
      exact (div_le_one_of_le₀ (hsum_le.trans hcard1) (by positivity)).trans hK_gt.le
    have hO_empty : dyadicStopOmega f D₀ M (t K) = ∅ := by
      ext j; simp only [Finset.notMem_empty, iff_false]; intro hj
      have hj_lt :=
        ((dyadicStop_props hn hsupp_D₀ (ht_pos K) (fun r _ k ↦ hR_K_all r k)).1 j).mp hj
      rw [discreteDyadicMaximalENorm_def, lt_iSup_iff] at hj_lt
      obtain ⟨r, hr⟩ := hj_lt
      exact (hR_K_all r _).not_gt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (ht_pos K).le).mp hr)
    ext j; rw [czBad, dyadicStopCubes_def, hO_empty]; simp
  have hf_decomp : ∀ j : Fin n → ℤ, f j = czGood s M f t₀ j +
      ∑ k ∈ Finset.range K, ∑ u ∈ dyadicStopCubes f D₀ M (t k), czLayer s M f (t (k + 1)) u j :=
        fun j ↦ by
    have htele : ∑ k ∈ Finset.range K, (czBad s M f (t k) j - czBad s M f (t (k + 1)) j) =
        czBad s M f t₀ j - czBad s M f (t K) j := by
      simpa [t] using Finset.sum_range_sub' (fun k ↦ czBad s M f (t k) j) K
    have hcongr : ∀ k ∈ Finset.range K,
        (∑ u ∈ dyadicStopCubes f D₀ M (t k), czLayer s M f (t (k + 1)) u j) =
          czBad s M f (t k) j - czBad s M f (t (k + 1)) j := fun k _ ↦
      (czBad_sub_eq_sum_czLayer hn s M hsupp_D₀ ht₀_avg ht₀_pos (ht_ge k)
        (by rw [ht_succ]; linarith [ht_pos k]) j).symm
    rw [Finset.sum_congr rfl hcongr, htele, hbad_K]
    by_cases hj : j ∈ D₀
    · dsimp only [czGood]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hj), Pi.zero_apply,
      sub_zero]; ring
    · have hbad0 : czBad s M f t₀ j = 0 := Finset.sum_eq_zero fun u hu ↦
        ite_eq_right_iff.mpr fun h ↦
          False.elim (hj ((dyadicStopCubes_sub_dyadicCube hn hsupp_D₀ ht₀_avg ht₀_pos le_rfl).1 u hu
            |>.1 h))
      dsimp only [czGood]
      rw [hsupp_D₀ j hj, ite_eq_right_iff.mpr fun h ↦ False.elim (hj h), hbad0, Pi.zero_apply]; ring
  have hgood_bound : discreteAtomicHardyEPow n p ∞ s (czGood s M f t₀) ≤
      ENNReal.ofReal ((1 + Cproj * (2 : ℝ) ^ n) ^ p * (2 : ℝ) ^ n) := by
    have hR₀ := dyadicCubeAvg_ge_scale_le_of_dyadicSupport hn hsupp_D₀ ht₀_avg ht₀_pos.le
    obtain ⟨hmem_iff₀, _, hdisj₀, _, hmem_cubes₀⟩ := dyadicStop_props hn hsupp_D₀ ht₀_pos hR₀
    have hsub₀ := (dyadicStopCubes_sub_dyadicCube hn hsupp_D₀ ht₀_avg ht₀_pos le_rfl).1
    have hsupp_g : ∀ j, j ∉ D₀ → czGood s M f t₀ j = 0 := fun j hj ↦ by
      have hbad0 : czBad s M f t₀ j = 0 := Finset.sum_eq_zero fun u hu ↦
        ite_eq_right_iff.mpr fun h ↦ False.elim (hj ((hsub₀ u hu).1 h))
      change (if j ∈ D₀ then f j else 0) - czBad s M f t₀ j = 0
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hj h), hbad0, sub_zero]
    have hmom_g : ∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s →
        ∑ j ∈ D₀, multiPow j β * czGood s M f t₀ j = 0 := fun β hβ ↦ by
      have hf_mom : ∑ j ∈ D₀, multiPow j β * f j = 0 := by
        rw [← Finset.sum_subset hQ_sub fun j _ hj ↦ by simp [hf.eq_zero_of_notMem j hj]]
        exact hf.moment_eq_zero β hβ
      have hbad_mom : ∑ j ∈ D₀, multiPow j β * czBad s M f t₀ j = 0 := by
        simp_rw [czBad, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun u hu ↦
          sum_multiPow_mul_ite_sub_dyadicProj_eq_zero (hsub₀ u hu).1 f hβ
      have hif : (∑ j ∈ D₀, multiPow j β * if j ∈ D₀ then f j else 0) =
          ∑ j ∈ D₀, multiPow j β * f j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hj)]
      simp only [czGood, mul_sub, Finset.sum_sub_distrib]
      change (∑ j ∈ D₀, multiPow j β * if j ∈ D₀ then f j else 0) -
        ∑ j ∈ D₀, multiPow j β * czBad s M f t₀ j = 0
      rw [hif, hf_mom, hbad_mom, sub_zero]
    have hnorm_g : ∀ j, ‖czGood s M f t₀ j‖ ≤ (1 + Cproj * (2 : ℝ) ^ n) * t₀ := fun j ↦ by
      by_cases hjD : j ∈ D₀
      · by_cases hjO : j ∈ dyadicStopOmega f D₀ M t₀
        · obtain ⟨u₀, hu₀, hju₀⟩ := (hmem_cubes₀ j).mp hjO
          have hbad_eq := sum_ite_mem_dyadic_eq_of_mem hdisj₀ hu₀ hju₀
            (fun u ↦ f j - dyadicProj s u.1 u.2 f j)
          have hgood_eq : czGood s M f t₀ j = dyadicProj s u₀.1 u₀.2 f j := by
            change (if j ∈ D₀ then f j else 0) - czBad s M f t₀ j = _
            rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hjD), czBad, hbad_eq]; ring
          rw [hgood_eq]; refine (hproj_unif le_rfl hu₀ j hju₀).trans ?_; nlinarith [ht₀_pos.le]
        · have hbad_eq : czBad s M f t₀ j = 0 := Finset.sum_eq_zero fun u hu ↦
            ite_eq_right_iff.mpr fun hju ↦ False.elim (hjO ((hmem_cubes₀ j).mpr ⟨u, hu, hju⟩))
          have hfj_le : ‖f j‖ ≤ t₀ := by
            have h1 := (enorm_le_discreteDyadicMaximalENorm f j).trans
              (not_lt.mp (mt (hmem_iff₀ j).mpr hjO))
            rw [← ofReal_norm] at h1; exact (ENNReal.ofReal_le_ofReal_iff ht₀_pos.le).mp h1
          have hgood_eq : czGood s M f t₀ j = f j := by
            change (if j ∈ D₀ then f j else 0) - czBad s M f t₀ j = f j
            rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hjD), hbad_eq, sub_zero]
          have hnn : 0 ≤ Cproj * (2 : ℝ) ^ n * t₀ :=
            mul_nonneg (mul_nonneg hCproj.le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)) ht₀_pos.le
          rw [hgood_eq]; linarith
      · rw [hsupp_g j hjD, norm_zero]; positivity
    refine (discreteAtomicHardyEPow_top_le_of_bound hp₀ hD₀_cube hsupp_g hmom_g
      (by positivity) hnorm_g).trans (ENNReal.ofReal_le_ofReal ?_)
    have hD₀_real : (D₀.card : ℝ) ≤ (2 : ℝ) ^ n * (Q.card : ℝ) := by exact_mod_cast hD₀_card
    calc
      ((1 + Cproj * (2 : ℝ) ^ n) * t₀) ^ p * (D₀.card : ℝ)
        = (1 + Cproj * (2 : ℝ) ^ n) ^ p * (Q.card : ℝ) ^ (-p⁻¹ * p) * (D₀.card : ℝ) := by
          rw [Real.mul_rpow (by positivity) ht₀_pos.le]; dsimp only [t₀]
          rw [← Real.rpow_mul hQ_pos.le]
      _ ≤ (1 + Cproj * (2 : ℝ) ^ n) ^ p * (Q.card : ℝ)⁻¹ * ((2 : ℝ) ^ n * (Q.card : ℝ)) := by
          rw [neg_mul, inv_mul_cancel₀ hp₀.ne', Real.rpow_neg_one]
          exact mul_le_mul_of_nonneg_left hD₀_real (by positivity)
      _ = (1 + Cproj * (2 : ℝ) ^ n) ^ p * (2 : ℝ) ^ n := by
          rw [mul_assoc, mul_left_comm (Q.card : ℝ)⁻¹, inv_mul_cancel₀ hQ_pos.ne', mul_one]
  let M₀ : ℝ := 2 + 3 * Cproj * (2 : ℝ) ^ n
  have hlayer_bound : ∀ (k : ℕ) (u : ℕ × (Fin n → ℤ)),
      u ∈ dyadicStopCubes f D₀ M (t k) →
      discreteAtomicHardyEPow n p ∞ s (czLayer s M f (t (k + 1)) u) ≤
        ENNReal.ofReal ((M₀ * t k) ^ p * ((discreteDyadicCube u.1 u.2).card : ℝ)) := by
    intro k u hu
    have hRk : ∀ r ≥ M, ∀ m : Fin n → ℤ, dyadicCubeAvg f r m ≤ t k := fun r hr m ↦
      (dyadicCubeAvg_ge_scale_le_of_dyadicSupport hn hsupp_D₀ ht₀_avg ht₀_pos.le r hr m).trans
        (ht_ge k)
    have hRk1 : ∀ r ≥ M, ∀ m : Fin n → ℤ, dyadicCubeAvg f r m ≤ t (k + 1) := fun r hr m ↦
      (dyadicCubeAvg_ge_scale_le_of_dyadicSupport hn hsupp_D₀ ht₀_avg ht₀_pos.le r hr m).trans
        (ht_ge (k + 1))
    obtain ⟨hmem_iff_k1, _, hdisj_k1, _, hmem_cubes_k1⟩ :=
      dyadicStop_props hn hsupp_D₀ (ht_pos (k + 1)) hRk1
    let sub_u := (dyadicStopCubes f D₀ M (t (k + 1))).filter
      fun v ↦ discreteDyadicCube v.1 v.2 ⊆ discreteDyadicCube u.1 u.2
    have hdisj_sub_u : (sub_u : Set (ℕ × (Fin n → ℤ))).PairwiseDisjoint
        fun v ↦ discreteDyadicCube v.1 v.2 := fun v₁ hv₁ v₂ hv₂ hne ↦
      hdisj_k1 (Finset.mem_filter.mp hv₁).1 (Finset.mem_filter.mp hv₂).1 hne
    have hsupp_l : ∀ j, j ∉ discreteDyadicCube u.1 u.2 →
        czLayer s M f (t (k + 1)) u j = 0 := fun j hj ↦ by
      simp only [czLayer, ite_eq_right_iff.mpr fun h ↦ False.elim (hj h), zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun v hv ↦
        ite_eq_right_iff.mpr fun h ↦ False.elim (hj ((Finset.mem_filter.mp hv).2 h))
    have hmom_l : ∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s →
        ∑ j ∈ discreteDyadicCube u.1 u.2,
          multiPow j β * czLayer s M f (t (k + 1)) u j = 0 := fun β hβ ↦ by
      simp only [czLayer, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      have h1 := sum_multiPow_mul_ite_sub_dyadicProj_eq_zero subset_rfl f (r := u.1) (k := u.2) hβ
      have h2 : (∑ j ∈ discreteDyadicCube u.1 u.2, ∑ v ∈ sub_u,
          multiPow j β * if j ∈ discreteDyadicCube v.1 v.2 then
            f j - dyadicProj s v.1 v.2 f j else 0) = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun v hv ↦
          sum_multiPow_mul_ite_sub_dyadicProj_eq_zero (Finset.mem_filter.mp hv).2 f hβ
      rw [h1, h2, sub_zero]
    have hnorm_l : ∀ j, ‖czLayer s M f (t (k + 1)) u j‖ ≤ M₀ * t k := fun j ↦ by
      by_cases hju : j ∈ discreteDyadicCube u.1 u.2
      · have hCnn : 0 ≤ Cproj * (2 : ℝ) ^ n * t k :=
          mul_nonneg (mul_nonneg hCproj.le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n))
            (ht_pos k).le
        have hM₀_eq : M₀ * t k = 2 * t k + 3 * (Cproj * (2 : ℝ) ^ n * t k) := by
          dsimp only [M₀]; ring
        by_cases hjO : j ∈ dyadicStopOmega f D₀ M (t (k + 1))
        · obtain ⟨v₀, hv₀, hjv₀⟩ := (hmem_cubes_k1 j).mp hjO
          have hv₀_sub := dyadicStopCubes_nested hn hsupp_D₀ (ht_pos k)
            (by rw [ht_succ]; linarith [ht_pos k]) hRk hu hv₀
            (Finset.not_disjoint_iff.mpr ⟨j, hjv₀, hju⟩)
          have hsum_eq := sum_ite_mem_dyadic_eq_of_mem hdisj_sub_u
            (Finset.mem_filter.mpr ⟨hv₀, hv₀_sub⟩) hjv₀ (fun v ↦ f j - dyadicProj s v.1 v.2 f j)
          have hlay_eq : czLayer s M f (t (k + 1)) u j =
              dyadicProj s v₀.1 v₀.2 f j - dyadicProj s u.1 u.2 f j := by
            simp only [czLayer, hju, ↓reduceIte]; rw [hsum_eq]; ring
          have hb1 := hproj_unif (ht_ge (k + 1)) hv₀ j hjv₀
          rw [ht_succ] at hb1
          have hb2 := hproj_unif (ht_ge k) hu j hju
          rw [hlay_eq, hM₀_eq]
          linarith [norm_sub_le (dyadicProj s v₀.1 v₀.2 f j) (dyadicProj s u.1 u.2 f j),
            (ht_pos k).le]
        · have hsum0 : (∑ v ∈ sub_u, if j ∈ discreteDyadicCube v.1 v.2 then
              f j - dyadicProj s v.1 v.2 f j else 0) = 0 := Finset.sum_eq_zero fun v hv ↦
            ite_eq_right_iff.mpr fun hjv ↦
              False.elim (hjO ((hmem_cubes_k1 j).mpr ⟨v, (Finset.mem_filter.mp hv).1, hjv⟩))
          have hfj_le : ‖f j‖ ≤ 2 * t k := by
            have h1 := (enorm_le_discreteDyadicMaximalENorm f j).trans
              (not_lt.mp (mt (hmem_iff_k1 j).mpr hjO))
            rw [← ofReal_norm] at h1
            exact ((ENNReal.ofReal_le_ofReal_iff (ht_pos (k + 1)).le).mp h1).trans_eq (ht_succ k)
          have hb2 := hproj_unif (ht_ge k) hu j hju
          have hlay_eq : czLayer s M f (t (k + 1)) u j = f j - dyadicProj s u.1 u.2 f j := by
            simp only [czLayer, hju, ↓reduceIte]; rw [hsum0, sub_zero]
          rw [hlay_eq, hM₀_eq]
          linarith [norm_sub_le (f j) (dyadicProj s u.1 u.2 f j), (ht_pos k).le]
      · rw [hsupp_l j hju, norm_zero]; exact mul_nonneg (by positivity) (ht_pos k).le
    exact discreteAtomicHardyEPow_top_le_of_bound hp₀ (isDiscreteCube_discreteDyadicCube u.1 u.2)
      hsupp_l hmom_l (mul_nonneg (by positivity) (ht_pos k).le) hnorm_l
  have hsum_layers :
      ∑ k ∈ Finset.range K, ∑ u ∈ dyadicStopCubes f D₀ M (t k),
          (M₀ * t k) ^ p * ((discreteDyadicCube u.1 u.2).card : ℝ) ≤
        M₀ ^ p * (1 - (2 : ℝ) ^ (p - q.toReal))⁻¹ := by
    have hq_lt : p < q.toReal :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hp₀.le).mp
        (by simpa [ENNReal.ofReal_toReal hq_top] using hpq)
    have hq_pos : 0 < q.toReal := hp₀.trans hq_lt
    have hq1_real : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq₁
    have hatom_q : ∑ j ∈ Q, ‖f j‖ ^ q.toReal ≤ (Q.card : ℝ) ^ (1 - q.toReal / p) := by
      have hts := hf.tsum_norm_rpow_le hq_pos (by simp [ENNReal.ofReal_toReal hq_top])
      rwa [tsum_eq_sum (s := Q) fun j hj ↦ by
        simp [hf.eq_zero_of_notMem j hj, Real.zero_rpow hq_pos.ne']] at hts
    have hterm_k : ∀ k ∈ Finset.range K,
        ∑ u ∈ dyadicStopCubes f D₀ M (t k),
            (M₀ * t k) ^ p * ((discreteDyadicCube u.1 u.2).card : ℝ) ≤
          M₀ ^ p * ((2 : ℝ) ^ (p - q.toReal)) ^ k := fun k _ ↦ by
      have hRk : ∀ r ≥ M, ∀ m : Fin n → ℤ, dyadicCubeAvg f r m ≤ t k := fun r hr m ↦
        (dyadicCubeAvg_ge_scale_le_of_dyadicSupport hn hsupp_D₀ ht₀_avg ht₀_pos.le r hr m).trans
          (ht_ge k)
      obtain ⟨hmem_iff_k, _, hdisj_k, _, hmem_cubes_k⟩ :=
        dyadicStop_props hn hsupp_D₀ (ht_pos k) hRk
      have hcard_eq : ∑ u ∈ dyadicStopCubes f D₀ M (t k),
          ((discreteDyadicCube u.1 u.2).card : ℝ) =
          ((dyadicStopOmega f D₀ M (t k)).card : ℝ) := by
        have hbi : (dyadicStopCubes f D₀ M (t k)).biUnion (fun u ↦ discreteDyadicCube u.1 u.2) =
            dyadicStopOmega f D₀ M (t k) := by
          ext j; simp only [Finset.mem_biUnion]; exact (hmem_cubes_k j).symm
        rw [← hbi, Finset.card_biUnion hdisj_k, Nat.cast_sum]
      have hweak := measure_count_discreteDyadicMaximalENorm_gt_le
        (fun j hj ↦ hf.eq_zero_of_notMem j hj) hq1_real (ht_pos k)
      have hO_set : (dyadicStopOmega f D₀ M (t k) : Set (Fin n → ℤ)) =
          {j : Fin n → ℤ | ENNReal.ofReal (t k) < discreteDyadicMaximalENorm f j} := by
        ext j; simp only [Finset.mem_coe, Set.mem_ofPred_eq]; exact hmem_iff_k j
      have hcnt : Measure.count (dyadicStopOmega f D₀ M (t k) : Set (Fin n → ℤ)) =
          ((dyadicStopOmega f D₀ M (t k)).card : ℝ≥0∞) := by
        rw [Measure.count_apply_finset']; exact MeasurableSet.of_discrete
      have hcard_le : ((dyadicStopOmega f D₀ M (t k)).card : ℝ) ≤
          ((t k) ^ q.toReal)⁻¹ * ∑ j ∈ Q, ‖f j‖ ^ q.toReal := by
        rw [← hO_set, hcnt, ← ENNReal.ofReal_natCast] at hweak
        exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
          (inv_nonneg.mpr (Real.rpow_nonneg (ht_pos k).le _))
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))).mp hweak
      have h2k : ((2 : ℝ) ^ k) ^ (p - q.toReal) = ((2 : ℝ) ^ (p - q.toReal)) ^ k := by
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      have hpow_le : (t k) ^ p * ((dyadicStopOmega f D₀ M (t k)).card : ℝ) ≤
          ((2 : ℝ) ^ (p - q.toReal)) ^ k := by
        calc
          (t k) ^ p * ((dyadicStopOmega f D₀ M (t k)).card : ℝ)
            ≤ (t k) ^ p * (((t k) ^ q.toReal)⁻¹ * (Q.card : ℝ) ^ (1 - q.toReal / p)) :=
              mul_le_mul_of_nonneg_left
                (hcard_le.trans (mul_le_mul_of_nonneg_left hatom_q (by positivity)))
                (Real.rpow_nonneg (ht_pos k).le _)
          _ = (t k) ^ (p - q.toReal) * (Q.card : ℝ) ^ (1 - q.toReal / p) := by
              rw [← mul_assoc, ← Real.rpow_neg (ht_pos k).le, ← Real.rpow_add (ht_pos k)]; rfl
          _ = ((Q.card : ℝ) ^ (-p⁻¹ * (p - q.toReal)) * ((2 : ℝ) ^ (p - q.toReal)) ^ k) *
                (Q.card : ℝ) ^ (1 - q.toReal / p) := by
              dsimp only [t, t₀]
              rw [Real.mul_rpow ht₀_pos.le (pow_nonneg (by norm_num) _),
                ← Real.rpow_mul hQ_pos.le, h2k]
          _ = ((2 : ℝ) ^ (p - q.toReal)) ^ k := by
              rw [mul_right_comm, ← Real.rpow_add hQ_pos]
              have hexp : -p⁻¹ * (p - q.toReal) + (1 - q.toReal / p) = 0 := by
                field_simp [hp₀.ne']; ring
              rw [hexp, Real.rpow_zero, one_mul]
      rw [← Finset.mul_sum, hcard_eq, Real.mul_rpow (by positivity) (ht_pos k).le, mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have hgeom_lt : (2 : ℝ) ^ (p - q.toReal) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hq_lt)
    calc
      ∑ k ∈ Finset.range K, ∑ u ∈ dyadicStopCubes f D₀ M (t k),
          (M₀ * t k) ^ p * ((discreteDyadicCube u.1 u.2).card : ℝ)
        ≤ M₀ ^ p * ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (p - q.toReal)) ^ k :=
          (Finset.sum_le_sum hterm_k).trans_eq (by rw [Finset.mul_sum])
      _ ≤ M₀ ^ p * (1 - (2 : ℝ) ^ (p - q.toReal))⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq hgeom_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
          have hnum : 1 - ((2 : ℝ) ^ (p - q.toReal)) ^ K ≤ 1 := by
            linarith [pow_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (p - q.toReal)) K]
          exact (div_le_div_of_nonneg_right hnum (sub_pos.mpr hgeom_lt).le).trans_eq (one_div _)
  have hsum_en :
      (∑ k ∈ Finset.range K, ∑ u ∈ dyadicStopCubes f D₀ M (t k),
          ENNReal.ofReal ((M₀ * t k) ^ p * ((discreteDyadicCube u.1 u.2).card : ℝ))) =
        ENNReal.ofReal (∑ k ∈ Finset.range K, ∑ u ∈ dyadicStopCubes f D₀ M (t k),
          (M₀ * t k) ^ p * ((discreteDyadicCube u.1 u.2).card : ℝ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity]
    exact Finset.sum_congr rfl fun k _ ↦
      (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
  calc
    discreteAtomicHardyEPow n p ∞ s f
      = discreteAtomicHardyEPow n p ∞ s (czGood s M f t₀ +
          fun j ↦ ∑ k ∈ Finset.range K, ∑ u ∈ dyadicStopCubes f D₀ M (t k),
            czLayer s M f (t (k + 1)) u j) := by congr 1; ext j; exact hf_decomp j
    _ ≤ discreteAtomicHardyEPow n p ∞ s (czGood s M f t₀) +
          ∑ k ∈ Finset.range K, ∑ u ∈ dyadicStopCubes f D₀ M (t k),
            discreteAtomicHardyEPow n p ∞ s (czLayer s M f (t (k + 1)) u) :=
        (discreteAtomicHardyEPow_add_le p ∞ s _ _).trans (add_le_add le_rfl
          ((discreteAtomicHardyEPow_finset_sum_le hp₀ _ _).trans
            (Finset.sum_le_sum fun k _ ↦ discreteAtomicHardyEPow_finset_sum_le hp₀ _ _)))
    _ ≤ ENNReal.ofReal ((1 + Cproj * (2 : ℝ) ^ n) ^ p * (2 : ℝ) ^ n) +
          ∑ k ∈ Finset.range K, ∑ u ∈ dyadicStopCubes f D₀ M (t k),
            ENNReal.ofReal ((M₀ * t k) ^ p * ((discreteDyadicCube u.1 u.2).card : ℝ)) :=
        add_le_add hgood_bound
          (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun u hu ↦ hlayer_bound _ u hu)
    _ = ENNReal.ofReal ((1 + Cproj * (2 : ℝ) ^ n) ^ p * (2 : ℝ) ^ n +
          ∑ k ∈ Finset.range K, ∑ u ∈ dyadicStopCubes f D₀ M (t k),
            (M₀ * t k) ^ p * ((discreteDyadicCube u.1 u.2).card : ℝ)) := by
        rw [hsum_en, ← ENNReal.ofReal_add (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    _ ≤ ENNReal.ofReal ((1 + Cproj * (2 : ℝ) ^ n) ^ p * (2 : ℝ) ^ n +
          M₀ ^ p * (1 - (2 : ℝ) ^ (p - q.toReal))⁻¹) :=
        ENNReal.ofReal_le_ofReal (add_le_add le_rfl hsum_layers)

/-- Uniform `(p, ∞, s)` energy bound for every `(p, q, s)`-atom when `1 ≤ n`, `0 < p ≤ 1`,
`1 ≤ q ≤ ∞`, and `p < q`. -/
theorem exists_discreteAtomicHardyEPow_top_le_of_atom {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq₁ : 1 ≤ q) (hpq : ENNReal.ofReal p < q) (s : ℕ) :
    ∃ C > (0 : ℝ), ∀ (Q : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ),
      IsDiscretePQAtom p q s Q a → discreteAtomicHardyEPow n p ∞ s a ≤ ENNReal.ofReal C := by
  by_cases hq_top : q = ∞
  · subst hq_top; refine ⟨1, zero_lt_one, fun Q a ha ↦ ?_⟩
    simpa [ENNReal.one_rpow] using discreteAtomicHardyEPow_single_atom hp₀ ha 1
  · obtain ⟨Cproj, hCproj, hproj_bd⟩ := exists_discreteCubePolyProj_norm_le n s
    let C : ℝ := (1 + Cproj * (2 : ℝ) ^ n) ^ p * (2 : ℝ) ^ n +
      (2 + 3 * Cproj * (2 : ℝ) ^ n) ^ p * (1 - (2 : ℝ) ^ (p - q.toReal))⁻¹
    have hq_lt : p < q.toReal :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hp₀.le).mp
        (by simpa [ENNReal.ofReal_toReal hq_top] using hpq)
    have h1_sub : 0 < 1 - (2 : ℝ) ^ (p - q.toReal) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hq_lt))
    refine ⟨C, by positivity, fun Q a ha ↦ ?_⟩
    obtain ⟨a₀, L, hL, rfl⟩ := ha.isDiscreteCube
    let a' : (Fin n → ℤ) → ℂ := fun j ↦ a (j + a₀)
    have ha'_eq : a' = fun j ↦ a (j - (-a₀)) := funext fun j ↦ by simp [a', sub_neg_eq_add]
    have himg : (discreteCube a₀ L).image (· + (-a₀)) = discreteCube (0 : Fin n → ℤ) L := by
      ext j; simp only [Finset.mem_image, mem_discreteCube, Pi.zero_apply, zero_add]
      constructor
      · rintro ⟨x, hx, rfl⟩ l; have hl := hx l; simp only [Pi.add_apply, Pi.neg_apply]; omega
      · intro hj; refine ⟨j + a₀, fun l ↦ ?_, by ext l; simp⟩
        have hl := hj l; simp only [Pi.add_apply]; omega
    have ha'_atom : IsDiscretePQAtom p q s (discreteCube (0 : Fin n → ℤ) L) a' := by
      rw [ha'_eq, ← himg]; exact ha.translate (-a₀)
    rw [← discreteAtomicHardyEPow_translate p ∞ s a (-a₀), ← ha'_eq]
    exact discreteAtomicHardyEPow_top_le_of_atom_zero hn hp₀ hp₁ hq₁ hq_top hpq s hCproj
      hproj_bd hL ha'_atom

/-- Quasinorm comparison `H^{p, q, s}_{at}(ℤ^n) ↪ H^{p, ∞, s}_{at}(ℤ^n)` for `p < q`. -/
theorem discreteAtomicHardyEPow_top_le_mul {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq₁ : 1 ≤ q) (hpq : ENNReal.ofReal p < q) (s : ℕ) :
    ∃ C > (0 : ℝ), ∀ f : (Fin n → ℤ) → ℂ,
      discreteAtomicHardyEPow n p ∞ s f ≤ ENNReal.ofReal C * discreteAtomicHardyEPow n p q s f := by
  obtain ⟨C, hC, hbound⟩ := exists_discreteAtomicHardyEPow_top_le_of_atom hn hp₀ hp₁ hq₁ hpq s
  exact ⟨C, hC, discreteAtomicHardyEPow_le_mul_of_atoms hp₀ hp₁ le_top hC hbound⟩

/-- Set-level independence of `q` for `1 ≤ n`, `0 < p ≤ 1`, `1 ≤ q ≤ ∞`, and `p < q`:
`H^{p, ∞, s}_{at}(ℤ^n) = H^{p, q, s}_{at}(ℤ^n)`. -/
theorem memDiscreteAtomicHardy_top_iff_of_lt {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq₁ : 1 ≤ q) (hpq : ENNReal.ofReal p < q) (s : ℕ)
    (f : (Fin n → ℤ) → ℂ) :
    MemDiscreteAtomicHardy n p ∞ s f ↔ MemDiscreteAtomicHardy n p q s f := by
  refine ⟨fun hf ↦ hf.mono hq₁ le_top le_rfl, fun hf ↦ ?_⟩
  obtain ⟨C, _, hmul⟩ := discreteAtomicHardyEPow_top_le_mul hn hp₀ hp₁ hq₁ hpq s
  exact (hmul f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

/-- Joint non-vacuity witness for exponent `q`-independence at `n = 1`, `p = 1 / 2`, `q = 2`,
`s = 0`: there exists a nonzero `f ∈ H^{1/2, 2, 0}_{at}(ℤ^1) = H^{1/2, ∞, 0}_{at}(ℤ^1)` with
strictly positive finite `p`-energies. -/
private theorem exists_nonzero_memDiscreteAtomicHardy_q_indep :
    ∃ f : (Fin 1 → ℤ) → ℂ, f ≠ 0 ∧
      MemDiscreteAtomicHardy 1 (1 / 2) 2 0 f ∧
      MemDiscreteAtomicHardy 1 (1 / 2) ∞ 0 f ∧
      0 < discreteAtomicHardyEPow 1 (1 / 2) 2 0 f ∧
      discreteAtomicHardyEPow 1 (1 / 2) 2 0 f < ⊤ ∧
      0 < discreteAtomicHardyEPow 1 (1 / 2) ∞ 0 f ∧
      discreteAtomicHardyEPow 1 (1 / 2) ∞ 0 f < ⊤ := by
  have hp₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hp₁ : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hq : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hpq : ENNReal.ofReal (1 / 2 : ℝ) < 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)]
    norm_num
  obtain ⟨f, hne, hf2⟩ := exists_nonzero_memDiscreteAtomicHardy (n := 1) zero_lt_one hp₀ hp₁ hq 0
  have hftop := (memDiscreteAtomicHardy_top_iff_of_lt le_rfl hp₀ hp₁ hq hpq 0 f).mpr hf2
  exact ⟨f, hne, hf2, hftop,
    pos_iff_ne_zero.mpr (mt (discreteAtomicHardyEPow_eq_zero_iff hp₀ hp₁ hq 0).mp hne),
    hf2,
    pos_iff_ne_zero.mpr (mt (discreteAtomicHardyEPow_eq_zero_iff hp₀ hp₁ le_top 0).mp hne),
    hftop⟩

end ExponentQIndependence

end PaperLib.BozaCarroDiscreteHardy
