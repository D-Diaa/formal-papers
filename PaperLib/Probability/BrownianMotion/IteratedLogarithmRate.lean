module

public import PaperLib.Probability.BrownianMotion.IteratedLogarithmBlock
public import PaperLib.Probability.BrownianMotion.IteratedLogarithmTail
public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.Probability.BrownianMotion.Basic

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.Probability.Moments.Covariance

/-!
# Khoshnevisan–Levin–Shi Convergence Rate and Super-Envelope Oscillations in Brownian LIL

This module completes the Khoshnevisan–Levin–Shi convergence rate in Khintchine's law of the
iterated logarithm (Khoshnevisan–Levin–Shi 2005, Theorem 1.2) for real-valued Brownian motion
`W_t` on `(Ω, P)` under standard Lean axioms, building on the tail envelopes and upper rate
established in `PaperLib.Probability.BrownianMotion.IteratedLogarithmTail` and the block
Paley–Zygmund lower bound in `PaperLib.Probability.BrownianMotion.IteratedLogarithmBlock`:

1. Epoch Borel–Cantelli lower bound
   (`ProbabilityTheory.IsBrownianReal.ae_eventually_le_lilTailSup_rate`): for every `δ > 0`,
   almost surely `(log (log t) / log (log (log t))) * (lilTailSup W t ω - 1) ≥ 3 / 4 - δ`
   eventually as `t → ∞`.
2. Main convergence rates (`ProbabilityTheory.IsBrownianReal.ae_tendsto_lilTailSup_rate` and
   `ProbabilityTheory.IsBrownianReal.ae_tendsto_lilTailInf_rate`): almost surely,
   `(log (log t) / log (log (log t))) * (lilTailSup W t ω - 1) → 3 / 4` and
   `(log (log t) / log (log (log t))) * (lilTailInf W t ω + 1) → -3 / 4` as `t → ∞`.
3. Super-envelope oscillation corollaries
   (`ProbabilityTheory.IsBrownianReal.ae_frequently_gt_lilScale_add`,
   `ProbabilityTheory.IsBrownianReal.ae_frequently_lt_neg_lilScale_sub`,
   `ProbabilityTheory.IsBrownianReal.ae_tendsto_atTop_frequently_sub_lilScale`) and the canonical
   glued Wiener-space witness `ProbabilityTheory.exists_gluedWiener_lilTailSup_rate_witness`.

## Main declarations

* `ProbabilityTheory.IsBrownianReal.ae_eventually_le_lilTailSup_rate`: Khoshnevisan–Levin–Shi
  lower convergence-rate bound via independent doubly-exponential epochs.
* `ProbabilityTheory.IsBrownianReal.ae_tendsto_lilTailSup_rate`,
  `ProbabilityTheory.IsBrownianReal.ae_tendsto_lilTailInf_rate`: exact convergence-rate
  theorems for `lilTailSup` and `lilTailInf`.
* `ProbabilityTheory.IsBrownianReal.ae_frequently_gt_lilScale_add`,
  `ProbabilityTheory.IsBrownianReal.ae_frequently_lt_neg_lilScale_sub`,
  `ProbabilityTheory.IsBrownianReal.ae_tendsto_atTop_frequently_sub_lilScale`: super-envelope
  oscillation corollaries beyond `lilScale`.
* `ProbabilityTheory.exists_gluedWiener_lilTailSup_rate_witness`: canonical Wiener-space witness.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Independent Epoch Borel–Cantelli Lower Rate Bound -/

section LowerRateBound

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private lemma nat_pow_succ_sub_ge (α n : ℕ) (hα : 1 ≤ α) :
    (α : ℝ) * (n : ℝ) ^ (α - 1) ≤ (n + 1 : ℝ) ^ α - (n : ℝ) ^ α := by
  induction α with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hih := ih (Nat.one_le_iff_ne_zero.mpr hk)
      have hmul : ((n : ℝ) + 1) * ((n : ℝ) ^ k + (k : ℝ) * (n : ℝ) ^ (k - 1)) ≤
          (n + 1 : ℝ) ^ (k + 1) :=
        (pow_succ' ((n : ℝ) + 1) k).symm ▸ mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hk_sub : (n : ℝ) * (n : ℝ) ^ (k - 1) = (n : ℝ) ^ k := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk; simp [pow_succ']
      have hleft : (n : ℝ) ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k ≤
          ((n : ℝ) + 1) * ((n : ℝ) ^ k + (k : ℝ) * (n : ℝ) ^ (k - 1)) := by
        push_cast
        nlinarith [(pow_succ (n : ℝ) k).symm, hk_sub,
          show 0 ≤ (k : ℝ) * (n : ℝ) ^ (k - 1) by positivity]
      simp only [Nat.add_sub_cancel]; linarith

private lemma ae_eventually_exists_epoch_hit (hW : IsBrownianReal W P)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4) :
    let α : ℕ := ⌈3 / δ⌉₊ + 1
    let R : ℕ → ℕ := fun n ↦ ⌊(α : ℝ) * (n : ℝ) ^ (α - 1) / 2⌋₊
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ∃ r : ℕ, 1 ≤ r ∧ r < R n ∧
        let v : ℝ := (n : ℝ) ^ α + 2 * (r : ℝ)
        ∃ i : Fin (lilBlockCount v), lilBlockThreshold δ v < lilBlockIncr W v i ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let α : ℕ := ⌈3 / δ⌉₊ + 1
  have hα_ge13 : 13 ≤ α := by
    have h1 : (12 : ℝ) ≤ (⌈3 / δ⌉₊ : ℝ) :=
      (by rw [le_div_iff₀ hδ_pos]; linarith : (12 : ℝ) ≤ 3 / δ).trans (Nat.le_ceil _)
    have h2 : 12 ≤ ⌈3 / δ⌉₊ := by exact_mod_cast h1
    omega
  have hα_exp_gt : 2 < (2 * δ / 3) * (α : ℝ) := by
    have h1 : 3 / δ < (α : ℝ) := by dsimp [α]; push_cast; linarith [Nat.le_ceil (3 / δ)]
    calc (2 : ℝ) = (2 * δ / 3) * (3 / δ) := by field_simp [hδ_pos.ne']
      _ < (2 * δ / 3) * (α : ℝ) := mul_lt_mul_of_pos_left h1 (by positivity)
  let R : ℕ → ℕ := fun n ↦ ⌊(α : ℝ) * (n : ℝ) ^ (α - 1) / 2⌋₊
  obtain ⟨V₀, hV₀_ge, c₀, hc₀_pos, hblock⟩ := hW.measureReal_lilBlock_ge hδ_pos hδ_le
  let N₁ : ℕ := max 2 ⌈V₀⌉₊
  let C_ep : ℝ := (α : ℝ) / 4 * c₀ * (2 : ℝ) ^ ((α : ℝ) * (-1 + 2 * δ / 3))
  have hC_ep_pos : 0 < C_ep := by positivity
  let blockV : ℕ → ℕ → ℝ := fun n r ↦ (n : ℝ) ^ α + 2 * ((r + 1 : ℕ) : ℝ)
  let badEpoch : ℕ → Set Ω := fun n ↦ if h : N₁ ≤ n then
    (⋃ r : Fin (R n - 1), ⋃ i : Fin (lilBlockCount (blockV n r)),
      {ω | lilBlockThreshold δ (blockV n r) < lilBlockIncr W (blockV n r) i ω})ᶜ else ∅
  have hbad_bound : ∀ n ≥ N₁, P.real (badEpoch n) ≤ Real.exp (-C_ep * (n : ℝ)) := by
    intro n hn
    simp only [badEpoch, hn, ↓reduceDIte]
    have hn2 : 2 ≤ n := (le_max_left 2 ⌈V₀⌉₊).trans hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
    have hV₀_le_nα : V₀ ≤ (n : ℝ) ^ α :=
      ((Nat.le_ceil V₀).trans (by exact_mod_cast (le_max_right 2 ⌈V₀⌉₊).trans hn)).trans
        (le_self_pow₀ hn1 (by omega))
    have hα_r : (13 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα_ge13
    have hn_pow : (1 : ℝ) ≤ (n : ℝ) ^ (α - 1) := one_le_pow₀ hn1
    have hR_ge4 : 4 ≤ R n := Nat.le_floor (by nlinarith)
    let R' : ℕ := R n - 1
    have hR'_lb : (α : ℝ) * (n : ℝ) ^ (α - 1) / 4 ≤ (R' : ℝ) := by
      have h1 : (α : ℝ) * (n : ℝ) ^ (α - 1) / 2 < (R n : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (R' : ℝ) = (R n : ℝ) - 1 := by
        dsimp [R']; rw [Nat.cast_sub (by omega), Nat.cast_one]
      nlinarith
    have hv_range : ∀ r : Fin R', V₀ ≤ blockV n r ∧ blockV n r ≤ 2 ^ α * (n : ℝ) ^ α := fun r ↦ by
      have hr1_lt : (r : ℕ) + 1 < R n := by dsimp [R'] at r; omega
      have hr_2le : 2 * ((r.1 + 1 : ℕ) : ℝ) ≤ (α : ℝ) * (n : ℝ) ^ (α - 1) := by
        have h1 : ((r.1 + 1 : ℕ) : ℝ) ≤ (R n : ℝ) := by exact_mod_cast hr1_lt.le
        linarith [Nat.floor_le (by positivity : 0 ≤ (α : ℝ) * (n : ℝ) ^ (α - 1) / 2)]
      have hpow_ge := nat_pow_succ_sub_ge α n (by omega)
      refine ⟨hV₀_le_nα.trans (by dsimp [blockV]; linarith), ?_⟩
      calc blockV n r ≤ (n : ℝ) ^ α + (α : ℝ) * (n : ℝ) ^ (α - 1) := by dsimp [blockV]; linarith
        _ ≤ (n + 1 : ℝ) ^ α := by linarith
        _ ≤ (2 * (n : ℝ)) ^ α := pow_le_pow_left₀ (by positivity) (by linarith) α
        _ = 2 ^ α * (n : ℝ) ^ α := mul_pow 2 (n : ℝ) α
    let Z : (r : Fin R') → Fin (lilBlockCount (blockV n r)) → Ω → ℝ :=
      fun r i ω ↦ lilBlockIncr W (blockV n r) i ω
    have hZ_ae : ∀ r i, AEMeasurable (Z r i) P := fun r i ↦
      ((hW.toIsPreBrownianReal.aemeasurable _).sub
        (hW.toIsPreBrownianReal.aemeasurable _)).div_const _
    let Z' : (r : Fin R') → Fin (lilBlockCount (blockV n r)) → Ω → ℝ :=
      fun r i ↦ (hZ_ae r i).mk (Z r i)
    have hZ'_meas : ∀ r i, Measurable (Z' r i) := fun r i ↦ (hZ_ae r i).measurable_mk
    have hZ'_ae : ∀ r i, Z r i =ᵐ[P] Z' r i := fun r i ↦ (hZ_ae r i).ae_eq_mk
    have hZ_gp : IsGaussianProcess
        (fun (p : (r : Fin R') × Fin (lilBlockCount (blockV n r))) ω ↦ Z p.1 p.2 ω) P := by
      classical
      refine hW.toIsPreBrownianReal.isGaussianProcess.of_isGaussianProcess fun p ↦ ?_
      let b := lilBlockStart (blockV n p.1); let t := lilBlockGrid (blockV n p.1) p.2
      let c : ℝ := (√((t : ℝ) - (b : ℝ)))⁻¹
      refine ⟨{b, t},
        { toFun := fun x ↦ c * (x ⟨t, by simp⟩ - x ⟨b, by simp⟩)
          map_add' := fun _ _ ↦ by simp; ring
          map_smul' := fun _ _ ↦ by simp; ring },
        fun ω ↦ by simp [Z, lilBlockIncr_apply, b, t, c, div_eq_inv_mul]⟩
    have hZ'_gp := hZ_gp.congr fun p ↦ hZ'_ae p.1 p.2
    have hcov0 : ∀ r₁ r₂ : Fin R', r₁ ≠ r₂ →
        ∀ (i₁ : Fin (lilBlockCount (blockV n r₁))) (i₂ : Fin (lilBlockCount (blockV n r₂))),
          cov[Z' r₁ i₁, Z' r₂ i₂; P] = 0 := by
      intro r₁ r₂ hr i₁ i₂
      rw [← TauCeti.covariance_congr_ae (hZ'_ae r₁ i₁) (hZ'_ae r₂ i₂)]
      suffices hmain : ∀ a b : Fin R', (a : ℕ) < (b : ℕ) →
          ∀ (ia : Fin (lilBlockCount (blockV n a))) (ib : Fin (lilBlockCount (blockV n b))),
            cov[Z a ia, Z b ib; P] = 0 by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hr) with hab | hba
        · exact hmain r₁ r₂ hab i₁ i₂
        · rw [covariance_comm]; exact hmain r₂ r₁ hba i₂ i₁
      intro a b hab ia ib
      have hva_pos : 0 < blockV n a := by dsimp [blockV]; positivity
      have hvb_pos : 0 < blockV n b := by dsimp [blockV]; positivity
      have hba_ord : lilBlockGrid (blockV n a) ia ≤ lilBlockStart (blockV n b) := by
        have hcur_le : lilBlockEnd (blockV n a) ≤ lilBlockStart (blockV n b) := by
          rw [← NNReal.coe_le_coe, lilBlockEnd_apply, lilBlockStart_apply]
          refine Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ?_)
          have hab_r : ((a : ℕ) : ℝ) + 1 ≤ ((b : ℕ) : ℝ) := by exact_mod_cast hab
          dsimp [blockV]; push_cast; linarith
        exact (lilBlockGrid_lt_lilBlockEnd hva_pos ia.2).le.trans hcur_le
      have h1 := (lilBlockStart_lt_lilBlockGrid hva_pos ia).le
      have h2 := (lilBlockStart_lt_lilBlockGrid hvb_pos ib).le
      have hX_indep : (W (lilBlockGrid (blockV n a) ia) - W (lilBlockStart (blockV n a))) ⟂ᵢ[P]
          (W (lilBlockGrid (blockV n b) ib) - W (lilBlockStart (blockV n b))) := by
        let τ : ℕ → ℝ≥0
          | 0 => lilBlockStart (blockV n a) | 1 => lilBlockGrid (blockV n a) ia
          | 2 => lilBlockStart (blockV n b) | _ => lilBlockGrid (blockV n b) ib
        have hτ_mono : Monotone τ := monotone_nat_of_le_succ fun k ↦ by
          rcases k with _ | _ | _ | k <;> [exact h1; exact hba_ord; exact h2; exact le_rfl]
        exact (hW.toIsPreBrownianReal.hasIndepIncrements.nat hτ_mono).indepFun (by omega : 0 ≠ 2)
      have hZa_memLp : MemLp (Z a ia) 2 P := by
        have hlaw := (hW.measureReal_normIncr_gt_eq_gaussianQ
          (lilBlockStart_lt_lilBlockGrid hva_pos ia) 0).1
        have hmem : MemLp id (2 : ℝ≥0) (P.map (Z a ia)) :=
          hlaw.map_eq ▸ (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
        exact (memLp_map_measure_iff hmem.aestronglyMeasurable hlaw.aemeasurable).mp hmem
      have hZb_memLp : MemLp (Z b ib) 2 P := by
        have hlaw := (hW.measureReal_normIncr_gt_eq_gaussianQ
          (lilBlockStart_lt_lilBlockGrid hvb_pos ib) 0).1
        have hmem : MemLp id (2 : ℝ≥0) (P.map (Z b ib)) :=
          hlaw.map_eq ▸ (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
        exact (memLp_map_measure_iff hmem.aestronglyMeasurable hlaw.aemeasurable).mp hmem
      exact (hX_indep.comp (continuous_id.div_const _).measurable
        (continuous_id.div_const _).measurable).covariance_eq_zero hZa_memLp hZb_memLp
    have hindep_Z' : iIndepFun (fun r ω i ↦ Z' r i ω) P :=
      hZ'_gp.iIndepFun_of_covariance_eq_zero (fun r i ↦ (hZ'_meas r i).aemeasurable) hcov0
    let G : Fin R' → Set Ω := fun r ↦
      ⋃ i : Fin (lilBlockCount (blockV n r)), {ω | lilBlockThreshold δ (blockV n r) < Z r i ω}
    let G' : Fin R' → Set Ω := fun r ↦ (fun ω i ↦ Z' r i ω) ⁻¹'
      ⋃ i : Fin (lilBlockCount (blockV n r)),
        (fun y : Fin (lilBlockCount (blockV n r)) → ℝ ↦ y i) ⁻¹'
          Ioi (lilBlockThreshold δ (blockV n r))
    have hG'_meas : ∀ r : Fin R', MeasurableSet (G' r) := fun r ↦
      (MeasurableSet.iUnion fun i ↦
        (measurable_pi_apply i) measurableSet_Ioi).preimage (Measurable.of_eval (hZ'_meas r))
    have hG'_ae : ∀ r : Fin R', G r =ᵐ[P] G' r := fun r ↦ by
      rw [show G' r = ⋃ i : Fin (lilBlockCount (blockV n r)),
          {ω | lilBlockThreshold δ (blockV n r) < Z' r i ω} by ext ω; simp [G']]
      exact EventuallyEqSet.countable_iUnion fun i ↦
        (hZ'_ae r i).mono fun ω hω ↦ by simp [hω]
    have hG'_indep : iIndepSet G' P := (iIndepSet_iff_meas_biInter hG'_meas).mpr fun s ↦
      hindep_Z'.measure_inter_preimage_eq_mul s fun r _ ↦
        MeasurableSet.iUnion fun i ↦ (measurable_pi_apply i) measurableSet_Ioi
    have hG_lb : ∀ r : Fin R', c₀ * (blockV n r) ^ (-1 + 2 * δ / 3) ≤ P.real (G' r) := fun r ↦ by
      rw [← measureReal_congr (hG'_ae r)]; exact hblock (blockV n r) (hv_range r).1
    have hsum_G'_lb : C_ep * (n : ℝ) ≤ ∑ r : Fin R', P.real (G' r) := by
      have hexp_neg : -1 + 2 * δ / 3 < 0 := by linarith
      have hterm : ∀ r : Fin R',
          c₀ * (2 ^ α * (n : ℝ) ^ α) ^ (-1 + 2 * δ / 3) ≤ P.real (G' r) := fun r ↦
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by dsimp [blockV]; positivity)
          (hv_range r).2 hexp_neg.le) hc₀_pos.le).trans (hG_lb r)
      have hrpow_eq : (2 ^ α * (n : ℝ) ^ α) ^ (-1 + 2 * δ / 3) =
          (2 : ℝ) ^ ((α : ℝ) * (-1 + 2 * δ / 3)) * (n : ℝ) ^ ((α : ℝ) * (-1 + 2 * δ / 3)) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ) α,
          ← Real.rpow_natCast (n : ℝ) α, ← Real.rpow_mul (by positivity), ← Real.rpow_mul hn_pos.le]
      have hn_exp_ge : (n : ℝ) ^ (1 : ℝ) ≤
          (n : ℝ) ^ ((α : ℝ) - 1 + (α : ℝ) * (-1 + 2 * δ / 3)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [show
          (α : ℝ) - 1 + (α : ℝ) * (-1 + 2 * δ / 3) = (2 * δ / 3) * (α : ℝ) - 1 by ring])
      calc C_ep * (n : ℝ)
          = (α : ℝ) / 4 * c₀ * (2 : ℝ) ^ ((α : ℝ) * (-1 + 2 * δ / 3)) * (n : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ ≤ (α : ℝ) / 4 * c₀ * (2 : ℝ) ^ ((α : ℝ) * (-1 + 2 * δ / 3)) *
              (n : ℝ) ^ ((α : ℝ) - 1 + (α : ℝ) * (-1 + 2 * δ / 3)) :=
            mul_le_mul_of_nonneg_left hn_exp_ge (by positivity)
        _ = ((α : ℝ) * (n : ℝ) ^ (α - 1) / 4) *
              (c₀ * (2 ^ α * (n : ℝ) ^ α) ^ (-1 + 2 * δ / 3)) := by
            rw [hrpow_eq, Real.rpow_add hn_pos, ← Real.rpow_natCast (n : ℝ) (α - 1),
              show ((α - 1 : ℕ) : ℝ) = (α : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one]]
            ring
        _ ≤ (R' : ℝ) * (c₀ * (2 ^ α * (n : ℝ) ^ α) ^ (-1 + 2 * δ / 3)) :=
            mul_le_mul_of_nonneg_right hR'_lb (by positivity)
        _ = ∑ _r : Fin R', c₀ * (2 ^ α * (n : ℝ) ^ α) ^ (-1 + 2 * δ / 3) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r : Fin R', P.real (G' r) := Finset.sum_le_sum fun r _ ↦ hterm r
    have hU_meas := MeasurableSet.iUnion hG'_meas
    have hU_ae : (⋃ r : Fin R', G r) =ᵐ[P] ⋃ r : Fin R', G' r :=
      EventuallyEqSet.countable_iUnion hG'_ae
    have hU_compl_ae : (⋃ r : Fin R', G r)ᶜ =ᵐ[P] (⋃ r : Fin R', G' r)ᶜ :=
      hU_ae.mono fun _ hω ↦ not_congr hω
    have hcompl_eq : P.real ((⋃ r : Fin R', G r)ᶜ) = 1 - P.real (⋃ r : Fin R', G' r) := by
      rw [measureReal_congr hU_compl_ae, probReal_compl_eq_one_sub hU_meas]
    have hindep_union := hG'_indep.one_sub_exp_neg_sum_le_measureReal_iUnion hG'_meas
    rw [hcompl_eq]
    have h1sub : 1 - P.real (⋃ r : Fin R', G' r) ≤ Real.exp (-∑ r : Fin R', P.real (G' r)) := by
      linarith
    exact h1sub.trans (Real.exp_le_exp.mpr (by linarith))
  have hsum : Summable (fun n : ℕ ↦ P.real (badEpoch n)) := by
    have hgeom : Summable (fun k : ℕ ↦ (Real.exp (-C_ep)) ^ (k + N₁)) :=
      (summable_nat_add_iff N₁).mpr
        (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)))
    exact (summable_nat_add_iff N₁).mp (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ (hbad_bound (k + N₁) (Nat.le_add_left N₁ k)).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)) hgeom)
  filter_upwards [ae_eventually_notMem
    ((tsum_measure_ne_top_iff_summable_measureReal badEpoch).mpr hsum)] with ω hω
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hω
  refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hmem := hN₂ n ((le_max_right _ _).trans hn)
  simp only [badEpoch, (le_max_left _ _).trans hn, ↓reduceDIte, mem_compl_iff, not_not,
    mem_iUnion, mem_ofPred_eq] at hmem
  rcases hmem with ⟨r', i, hi⟩
  exact ⟨r'.1 + 1, by omega, Nat.add_lt_of_lt_sub r'.isLt, i, hi⟩

private lemma kls_sample_hit_to_ratio {δ v w_t w_b : ℝ} {i : ℕ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4) (hv : max 256 (Real.exp (36 / δ)) ≤ v)
    (hi : i < lilBlockCount v)
    (hZ : lilBlockThreshold δ v <
      (w_t - w_b) / √((lilBlockGrid v i : ℝ) - (lilBlockStart v : ℝ)))
    (hb : |w_b| ≤ 2 * lilScale (lilBlockStart v : ℝ)) :
    1 + (3 / 4 - δ / 2) *
        (Real.log (Real.log (Real.log (lilBlockGrid v i : ℝ))) /
          Real.log (Real.log (lilBlockGrid v i : ℝ))) ≤
      w_t / lilScale (lilBlockGrid v i : ℝ) := by
  have hv256 : 256 ≤ v := (le_max_left _ _).trans hv
  have hv_exp : Real.exp (36 / δ) ≤ v := (le_max_right _ _).trans hv
  have hv_pos : 0 < v := by linarith
  let t : ℝ := (lilBlockGrid v i : ℝ); let b : ℝ := (lilBlockStart v : ℝ)
  have hb_eq : b = Real.exp (Real.exp (v - 1)) := lilBlockStart_apply v
  have ht_eq : t = Real.exp (Real.exp v + 16 * ((i + 1 : ℕ) : ℝ) / v) := lilBlockGrid_apply v i
  have hbt : b < t := NNReal.coe_lt_coe.mpr (lilBlockStart_lt_lilBlockGrid hv_pos i)
  have ht_ge_a : Real.exp (Real.exp v) ≤ t :=
    ht_eq ▸ Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
  have ht_pos : 0 < t := Real.exp_pos _; have hb_pos : 0 < b := Real.exp_pos _
  have hsub_pos : 0 < t - b := sub_pos.mpr hbt
  have h16_le : 16 * ((i + 1 : ℕ) : ℝ) / v ≤ Real.exp v := by
    have hi1 : ((i + 1 : ℕ) : ℝ) ≤ (lilBlockCount v : ℝ) := by exact_mod_cast hi
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hi1.trans (Nat.floor_le (by positivity))) (by norm_num)) hv_pos.le).trans_eq
      (by field_simp [hv_pos.ne'])
  have hlogt_eq : Real.log t = Real.exp v + 16 * ((i + 1 : ℕ) : ℝ) / v := by
    rw [ht_eq, Real.log_exp]
  have hlogt_ge : Real.exp v ≤ Real.log t :=
    hlogt_eq ▸ le_add_of_nonneg_right (by positivity)
  have hlogt_le : Real.log t ≤ 2 * Real.exp v := by rw [hlogt_eq]; linarith
  have hllt_ge : v ≤ Real.log (Real.log t) := by
    rw [← Real.log_exp v]; exact Real.log_le_log (Real.exp_pos v) hlogt_ge
  have hllt_le : Real.log (Real.log t) ≤ v + 1 := by
    have h2e : 2 * Real.exp v ≤ Real.exp (v + 1) := by
      rw [Real.exp_add, mul_comm (Real.exp v)]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_gt_d9]) (Real.exp_pos v).le
    rw [← Real.log_exp (v + 1)]
    exact Real.log_le_log ((Real.exp_pos v).trans_le hlogt_ge) (hlogt_le.trans h2e)
  have hllt_pos : 0 < Real.log (Real.log t) := by linarith
  have hb_exp : Real.exp 1 < b := hb_eq ▸ Real.exp_lt_exp.mpr
    (by linarith [Real.add_one_le_exp (v - 1)])
  have ht_exp : Real.exp 1 < t := hb_exp.trans hbt
  have hlil_pos : 0 < lilScale t := lilScale_pos ht_exp
  have hlogb_eq : Real.log (Real.log b) = v - 1 := by rw [hb_eq, Real.log_exp, Real.log_exp]
  have hev1_ge : v ^ 2 ≤ Real.exp (v - 1) := by
    have hexp3 := Real.pow_div_factorial_le_exp (v - 1) (by linarith) 3
    rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num] at hexp3
    exact (by nlinarith : v ^ 2 ≤ (v - 1) ^ 3 / 6).trans hexp3
  have hbt_tiny : b / t ≤ (16 * v ^ 2)⁻¹ := by
    have hdiff_exp : Real.exp (v - 1) - Real.exp v ≤ -v ^ 2 := by
      have he1 : Real.exp v = Real.exp 1 * Real.exp (v - 1) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith [hev1_ge, Real.exp_pos (v - 1), Real.exp_one_gt_d9]
    have hbt_div : b / t ≤ Real.exp (-v ^ 2) :=
      (div_le_div_of_nonneg_left hb_pos.le (Real.exp_pos _) ht_ge_a).trans
        (by rw [hb_eq, ← Real.exp_sub]; exact Real.exp_le_exp.mpr hdiff_exp)
    refine hbt_div.trans ?_
    rw [Real.exp_neg]; refine inv_anti₀ (by positivity) ?_
    have h2 := Real.pow_div_factorial_le_exp (v ^ 2) (by positivity) 2
    rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at h2
    nlinarith [show (32 : ℝ) ≤ v ^ 2 by nlinarith]
  have hinv_nn : 0 ≤ v⁻¹ := inv_nonneg.mpr hv_pos.le
  have hinv_le1 : v⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hv256])
  have hsqrt_tb : 1 - v⁻¹ ≤ √((t - b) / t) := by
    have hbt_inv : b / t ≤ v⁻¹ := hbt_tiny.trans (inv_anti₀ hv_pos (by nlinarith only [hv256]))
    have hsq : (1 - v⁻¹) ^ 2 ≤ (t - b) / t := by
      have h1 : (t - b) / t = 1 - b / t := by field_simp [ht_pos.ne']
      rw [h1]; nlinarith only [hinv_nn, hinv_le1, hbt_inv]
    exact (Real.sqrt_sq (sub_nonneg.mpr hinv_le1)).symm ▸ Real.sqrt_le_sqrt hsq
  have hsqrt_v : 1 - v⁻¹ ≤ √(v / Real.log (Real.log t)) := by
    have h1 : 1 - v⁻¹ ≤ v / (v + 1) := by
      rw [le_div_iff₀ (by linarith only [hv_pos])]
      have : (1 - v⁻¹) * (v + 1) = v - v⁻¹ := by field_simp [hv_pos.ne']; ring
      linarith only [this, hinv_nn]
    have hsq : (1 - v⁻¹) ^ 2 ≤ v / Real.log (Real.log t) :=
      (by nlinarith only [hinv_nn, hinv_le1] : (1 - v⁻¹) ^ 2 ≤ 1 - v⁻¹).trans
        (h1.trans (div_le_div_of_nonneg_left hv_pos.le hllt_pos hllt_le))
    exact (Real.sqrt_sq (sub_nonneg.mpr hinv_le1)).symm ▸ Real.sqrt_le_sqrt hsq
  have hb_part : 2 * lilScale b / lilScale t ≤ 1 / v := by
    have h1 : 2 * b * Real.log (Real.log b) / (2 * t * Real.log (Real.log t)) ≤ b / t := by
      rw [div_le_div_iff₀ (by positivity) ht_pos]
      have := mul_le_mul_of_nonneg_left (by linarith only [hlogb_eq, hllt_ge] :
        Real.log (Real.log b) ≤ Real.log (Real.log t)) (by positivity : 0 ≤ 2 * b * t)
      linarith only [this]
    have hsq_bt : √(2 * b * Real.log (Real.log b) / (2 * t * Real.log (Real.log t))) ≤ (4 * v)⁻¹ :=
      ((Real.sqrt_le_sqrt h1).trans (Real.sqrt_le_sqrt hbt_tiny)).trans_eq (by
        rw [show (16 * v ^ 2 : ℝ)⁻¹ = ((4 * v)⁻¹) ^ 2 by field_simp [hv_pos.ne']; ring,
          Real.sqrt_sq (by positivity)])
    calc 2 * lilScale b / lilScale t
        = 2 * √(2 * b * Real.log (Real.log b) / (2 * t * Real.log (Real.log t))) := by
          have hb_ll : 0 ≤ Real.log (Real.log b) := by rw [hlogb_eq]; linarith only [hv256]
          rw [lilScale_apply, lilScale_apply, mul_div_assoc, ← Real.sqrt_div (by positivity)]
      _ ≤ 2 * (4 * v)⁻¹ := mul_le_mul_of_nonneg_left hsq_bt zero_le_two
      _ = (2 * v)⁻¹ := by field_simp [hv_pos.ne']; norm_num
      _ ≤ 1 / v := by rw [one_div]; exact inv_anti₀ hv_pos (by linarith only [hv_pos])
  have hwt_gt : √(t - b) * lilBlockThreshold δ v - 2 * lilScale b < w_t := by
    linarith only [(lt_div_iff₀ (Real.sqrt_pos.mpr hsub_pos)).mp hZ, neg_le_of_abs_le hb]
  have hprod_factor : 1 + lilBlockCoeff δ * Real.log v / v - 4 / v ≤
      √((t - b) / t) * √(v / Real.log (Real.log t)) * (1 + lilBlockCoeff δ * Real.log v / v) := by
    have hc2_pos : 0 < lilBlockCoeff δ := by rw [lilBlockCoeff_apply]; linarith only [hδ_le]
    have hc2_le1 : lilBlockCoeff δ ≤ 1 := by rw [lilBlockCoeff_apply]; linarith only [hδ_pos]
    have hlogv_le : Real.log v ≤ v := by linarith only [Real.log_le_sub_one_of_pos hv_pos]
    have hlogv_nn : 0 ≤ Real.log v := Real.log_nonneg (by linarith only [hv256])
    have h12 : 1 - 2 / v ≤ √((t - b) / t) * √(v / Real.log (Real.log t)) := by
      have hsq : 1 - 2 / v ≤ (1 - v⁻¹) * (1 - v⁻¹) := by
        linarith only [show (1 - v⁻¹) * (1 - v⁻¹) = 1 - 2 / v + (v⁻¹) ^ 2 by ring, sq_nonneg (v⁻¹)]
      exact hsq.trans (mul_le_mul hsqrt_tb hsqrt_v (sub_nonneg.mpr hinv_le1) (Real.sqrt_nonneg _))
    have hcl : lilBlockCoeff δ * Real.log v / v ≤ 1 := by
      rw [mul_div_assoc]; exact (mul_le_mul hc2_le1 ((div_le_one hv_pos).mpr hlogv_le)
        (div_nonneg hlogv_nn hv_pos.le) zero_le_one).trans_eq (one_mul 1)
    have hmul3 := mul_le_mul_of_nonneg_right h12
      (add_nonneg zero_le_one (div_nonneg (mul_nonneg hc2_pos.le hlogv_nn) hv_pos.le))
    have herr : (2 / v) * (1 + lilBlockCoeff δ * Real.log v / v) ≤ 4 / v := by
      have h1cl : 1 + lilBlockCoeff δ * Real.log v / v ≤ 2 := by linarith only [hcl]
      exact (mul_le_mul_of_nonneg_left h1cl (by positivity)).trans_eq (by
        field_simp [hv_pos.ne']; norm_num)
    have hident : (1 - 2 / v) * (1 + lilBlockCoeff δ * Real.log v / v) =
        1 + lilBlockCoeff δ * Real.log v / v -
          (2 / v) * (1 + lilBlockCoeff δ * Real.log v / v) := by
      ring
    linarith only [hmul3, herr, hident]
  have hmain_term : √(t - b) * lilBlockThreshold δ v / lilScale t =
      √((t - b) / t) * √(v / Real.log (Real.log t)) * (1 + lilBlockCoeff δ * Real.log v / v) := by
    rw [lilBlockThreshold_apply, lilScale_apply]
    have hrad : √(t - b) * √(2 * v) / √(2 * t * Real.log (Real.log t)) =
        √((t - b) / t) * √(v / Real.log (Real.log t)) := by
      rw [← Real.sqrt_mul hsub_pos.le, ← Real.sqrt_div (by positivity),
        ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [ht_pos.ne', hllt_pos.ne']
    calc √(t - b) * (√(2 * v) * (1 + lilBlockCoeff δ * Real.log v / v)) /
            √(2 * t * Real.log (Real.log t))
        = (√(t - b) * √(2 * v) / √(2 * t * Real.log (Real.log t))) *
            (1 + lilBlockCoeff δ * Real.log v / v) := by ring
      _ = √((t - b) / t) * √(v / Real.log (Real.log t)) *
            (1 + lilBlockCoeff δ * Real.log v / v) := by rw [hrad]
  have hw_div_lb : 1 + lilBlockCoeff δ * Real.log v / v - 5 / v ≤ w_t / lilScale t := by
    have hdiv_wt := div_lt_div_of_pos_right hwt_gt hlil_pos
    rw [sub_div, hmain_term] at hdiv_wt
    have h45 : 4 / v + 1 / v = 5 / v := by ring
    linarith only [hprod_factor, hdiv_wt, hb_part, h45]
  have hlogv_ge : 36 / δ ≤ Real.log v := by
    rw [← Real.log_exp (36 / δ)]; exact Real.log_le_log (Real.exp_pos _) hv_exp
  have hGap :
      (3 / 4 - δ / 2) * (Real.log (Real.log (Real.log t)) / Real.log (Real.log t)) ≤
        lilBlockCoeff δ * Real.log v / v - 5 / v := by
    have hlllt_le : Real.log (Real.log (Real.log t)) ≤ Real.log v + 1 / v := by
      have hquot : Real.log (Real.log t) / v ≤ 1 + 1 / v :=
        (div_le_div_of_nonneg_right hllt_le hv_pos.le).trans_eq (by field_simp [hv_pos.ne'])
      have hlog_q : Real.log (Real.log (Real.log t)) - Real.log v ≤ 1 / v := by
        rw [← Real.log_div hllt_pos.ne' hv_pos.ne']
        exact (Real.log_le_sub_one_of_pos (div_pos hllt_pos hv_pos)).trans
          (by linarith only [hquot])
      linarith only [hlog_q]
    have hdiv_llt : Real.log (Real.log (Real.log t)) / Real.log (Real.log t) ≤
        Real.log v / v + 1 / v ^ 2 :=
      ((div_le_div_of_nonneg_left (Real.log_nonneg (by linarith only [hv256, hllt_ge]))
        hv_pos hllt_ge).trans (div_le_div_of_nonneg_right hlllt_le hv_pos.le)).trans_eq
        (by field_simp [hv_pos.ne'])
    have hm1 := mul_le_mul_of_nonneg_left hdiv_llt (by linarith only [hδ_le] : 0 ≤ 3 / 4 - δ / 2)
    have hrem : (3 / 4 - δ / 2) * (1 / v ^ 2) + 5 / v ≤ (δ / 6) * (Real.log v / v) := by
      have h6_eq : (6 : ℝ) = (δ / 6) * (36 / δ) := by field_simp [hδ_pos.ne']; norm_num
      have h6_le : 6 ≤ (δ / 6) * Real.log v := by
        have := mul_le_mul_of_nonneg_left hlogv_ge (by positivity : 0 ≤ δ / 6)
        linarith only [this, h6_eq]
      have h1v : (3 / 4 - δ / 2) * (1 / v) ≤ 1 := by
        rw [mul_one_div, div_le_one hv_pos]; linarith only [hδ_pos, hv256]
      have hlhs_le : (3 / 4 - δ / 2) * (1 / v ^ 2) + 5 / v ≤ 6 / v := by
        rw [show (3 / 4 - δ / 2) * (1 / v ^ 2) + 5 / v =
          ((3 / 4 - δ / 2) * (1 / v) + 5) / v by field_simp [hv_pos.ne']]
        exact div_le_div_of_nonneg_right (by linarith only [h1v]) hv_pos.le
      exact hlhs_le.trans ((div_le_div_of_nonneg_right h6_le hv_pos.le).trans_eq (by ring))
    have hc_ident : lilBlockCoeff δ * Real.log v / v - (3 / 4 - δ / 2) * (Real.log v / v) =
        (δ / 6) * (Real.log v / v) := by rw [lilBlockCoeff_apply]; ring
    linarith only [hm1, hrem, hc_ident]
  linarith only [hw_div_lb, hGap]

/-- Khoshnevisan–Levin–Shi lower convergence-rate bound: for every `δ > 0`, almost surely
`3 / 4 - δ ≤ (log (log t) / log (log (log t))) * (lilTailSup W t ω - 1)` eventually as
`t → ∞`. -/
theorem IsBrownianReal.ae_eventually_le_lilTailSup_rate (hW : IsBrownianReal W P)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ t : ℝ in atTop,
      3 / 4 - δ ≤
        (Real.log (Real.log t) / Real.log (Real.log (Real.log t))) * (lilTailSup W t ω - 1) := by
  let δ₀ : ℝ := min δ (1 / 4)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ (by norm_num)
  have hδ₀_le : δ₀ ≤ 1 / 4 := min_le_right _ _
  have hδ₀_le_δ : δ₀ ≤ δ := min_le_left _ _
  let α : ℕ := ⌈3 / δ₀⌉₊ + 1
  have hα_pos : 1 ≤ α := by omega
  let R : ℕ → ℕ := fun n ↦ ⌊(α : ℝ) * (n : ℝ) ^ (α - 1) / 2⌋₊
  have hratio_lim :
      Tendsto (fun m : ℕ ↦ (3 / 4 - δ₀ / 2) * (((m : ℝ) / ((m : ℝ) + 3)) ^ α *
        (Real.log ((m : ℝ) + 3) / Real.log (m : ℝ)))) atTop (𝓝 (3 / 4 - δ₀ / 2)) := by
    have hq1 : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m : ℝ) + 3)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun m : ℕ ↦ (1 + 3 / (m : ℝ))⁻¹) atTop (𝓝 (1 + 0)⁻¹) :=
        (tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).inv₀ (by norm_num)
      rw [add_zero, inv_one] at h0
      exact h0.congr' ((eventually_ge_atTop 1).mono fun m hm ↦ by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        field_simp [hm_pos.ne'])
    have hq1_inv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 3) / (m : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun m : ℕ ↦ 1 + 3 / (m : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at h0
      exact h0.congr' ((eventually_ge_atTop 1).mono fun m hm ↦ by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        field_simp [hm_pos.ne'])
    have hq2 : Tendsto (fun m : ℕ ↦ Real.log ((m : ℝ) + 3) / Real.log (m : ℝ)) atTop (𝓝 1) := by
      have hlog_q : Tendsto (fun m : ℕ ↦ Real.log (((m : ℝ) + 3) / (m : ℝ))) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.log_one] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp hq1_inv
      have h1 := tendsto_const_nhds (x := (1 : ℝ)).add
        (hlog_q.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
      rw [add_zero] at h1
      exact h1.congr' ((eventually_ge_atTop 2).mono fun m hm ↦ by
        have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
        change 1 + Real.log (((m : ℝ) + 3) / (m : ℝ)) / Real.log (m : ℝ) =
          Real.log ((m : ℝ) + 3) / Real.log (m : ℝ)
        rw [Real.log_div (by positivity) hm_pos.ne']; field_simp [hlog_pos.ne']; ring)
    simpa using (tendsto_const_nhds (x := 3 / 4 - δ₀ / 2)).mul ((hq1.pow α).mul hq2)
  obtain ⟨N_lim, hN_lim⟩ :=
    (hratio_lim.eventually (lt_mem_nhds
      (by linarith : 3 / 4 - δ₀ < 3 / 4 - δ₀ / 2))).exists_forall_of_atTop
  filter_upwards [ae_eventually_exists_epoch_hit hW hδ₀_pos hδ₀_le,
    hW.ae_eventually_lt_mul_lilScale zero_lt_one,
    hW.ae_eventually_gt_neg_mul_lilScale zero_lt_one,
    hW.ae_bddAbove_lilTailSet] with ω hepoch hup hlow hbdd
  rw [eventually_atTop] at hepoch hup hlow ⊢
  obtain ⟨N_ep, hN_ep⟩ := hepoch; obtain ⟨T_up, hT_up⟩ := hup; obtain ⟨T_low, hT_low⟩ := hlow
  let V_req : ℝ := max 256 (Real.exp (36 / δ₀)); let T_b : ℝ := max (T_up : ℝ) (T_low : ℝ)
  let N₀ : ℕ := max (max N_ep N_lim) (max 4 (max ⌈V_req⌉₊ ⌈Real.log (Real.log (T_b + 3)) + 1⌉₊))
  refine ⟨Real.exp (Real.exp (((N₀ : ℝ) + 1) ^ α)), fun t ht ↦ ?_⟩
  have hN₀_ge4 : 4 ≤ N₀ := (le_max_left 4 _).trans (le_max_right _ _)
  have ht_pos : 0 < t := (Real.exp_pos _).trans_le ht
  have hlogt_ge : Real.exp (((N₀ : ℝ) + 1) ^ α) ≤ Real.log t := by
    rw [← Real.log_exp (Real.exp (((N₀ : ℝ) + 1) ^ α))]; exact Real.log_le_log (Real.exp_pos _) ht
  have hlogt_pos : 0 < Real.log t := (Real.exp_pos _).trans_le hlogt_ge
  have hllt_ge : ((N₀ : ℝ) + 1) ^ α ≤ Real.log (Real.log t) := by
    rw [← Real.log_exp (((N₀ : ℝ) + 1) ^ α)]; exact Real.log_le_log (Real.exp_pos _) hlogt_ge
  have hllt_pos : 0 < Real.log (Real.log t) :=
    (by positivity : (0 : ℝ) < ((N₀ : ℝ) + 1) ^ α).trans_le hllt_ge
  have hα_r_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα_pos
  let x_t : ℝ := (Real.log (Real.log t)) ^ (1 / (α : ℝ))
  have hx_t_ge : (N₀ : ℝ) + 1 ≤ x_t := by
    dsimp [x_t]
    have h1 : (N₀ : ℝ) + 1 = (((N₀ : ℝ) + 1) ^ α) ^ (1 / (α : ℝ)) := by
      rw [← Real.rpow_natCast ((N₀ : ℝ) + 1) α, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hα_r_pos.ne', Real.rpow_one]
    exact h1 ▸ Real.rpow_le_rpow (by positivity) hllt_ge (by positivity)
  have hxt_pow : x_t ^ α = Real.log (Real.log t) := by
    dsimp [x_t]; rw [← Real.rpow_natCast _ α, ← Real.rpow_mul hllt_pos.le,
      one_div_mul_cancel hα_r_pos.ne', Real.rpow_one]
  let m : ℕ := ⌊x_t⌋₊; let n : ℕ := m + 1
  have hm_ge : N₀ + 1 ≤ m := Nat.le_floor (by simpa [Nat.cast_add, Nat.cast_one] using hx_t_ge)
  have hn_ge_N₀ : N₀ ≤ n := by omega
  have hxt_lt_n : x_t < (n : ℝ) := by
    dsimp [n]; simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one x_t
  have hllt_ge_m : (m : ℝ) ^ α ≤ Real.log (Real.log t) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg m) (Nat.floor_le (by linarith)) α).trans_eq hxt_pow
  have hllt_lt_n : Real.log (Real.log t) < (n : ℝ) ^ α :=
    hxt_pow ▸ pow_lt_pow_left₀ hxt_lt_n (by linarith) (by omega)
  obtain ⟨r, hr1, hrR, i, hi_hit⟩ :=
    hN_ep n (((le_max_left _ _).trans (le_max_left _ _)).trans hn_ge_N₀)
  let v : ℝ := (n : ℝ) ^ α + 2 * (r : ℝ)
  have hn_r1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hv_ge_nα : (n : ℝ) ^ α ≤ v := by dsimp [v]; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hv_req : V_req ≤ v :=
    ((Nat.le_ceil _).trans (by exact_mod_cast (((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))).trans hn_ge_N₀ : ⌈V_req⌉₊ ≤ n))).trans
      ((le_self_pow₀ hn_r1 (by omega)).trans hv_ge_nα)
  let s : ℝ≥0 := lilBlockGrid v i
  have hs_ge_t : t ≤ (s : ℝ) := by
    have ht_lt_en : t < Real.exp (Real.exp ((n : ℝ) ^ α)) := by
      rw [← Real.exp_log ht_pos, ← Real.exp_log hlogt_pos]
      exact Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr hllt_lt_n)
    have hen_le_s : Real.exp (Real.exp ((n : ℝ) ^ α)) ≤ (s : ℝ) := by
      rw [lilBlockGrid_apply]
      exact Real.exp_le_exp.mpr ((Real.exp_le_exp.mpr hv_ge_nα).trans
        (le_add_of_nonneg_right (by positivity)))
    exact ht_lt_en.le.trans hen_le_s
  have hb_ge_Tb : T_b ≤ (lilBlockStart v : ℝ) := by
    have h1 : Real.log (Real.log (T_b + 3)) + 1 ≤ (n : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))).trans hn_ge_N₀ :
        ⌈Real.log (Real.log (T_b + 3)) + 1⌉₊ ≤ n))
    have hv1_ge : Real.log (Real.log (T_b + 3)) ≤ v - 1 := by
      linarith [le_self_pow₀ hn_r1 (by omega : α ≠ 0)]
    have hTb_nn : 0 ≤ T_b := le_trans (NNReal.coe_nonneg _) (le_max_left _ _)
    have h2 : T_b + 3 ≤ Real.exp (Real.exp (v - 1)) := by
      rw [← Real.exp_log (by linarith : 0 < T_b + 3),
        ← Real.exp_log (Real.log_pos (by linarith) : 0 < Real.log (T_b + 3))]
      exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hv1_ge)
    rw [lilBlockStart_apply]; linarith
  have hb_abs : |W (lilBlockStart v) ω| ≤ 2 * lilScale (lilBlockStart v : ℝ) := by
    have h1 := hT_up (lilBlockStart v) (NNReal.coe_le_coe.mp ((le_max_left _ _).trans hb_ge_Tb))
    have h2 := hT_low (lilBlockStart v) (NNReal.coe_le_coe.mp ((le_max_right _ _).trans hb_ge_Tb))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hs_ratio := kls_sample_hit_to_ratio hδ₀_pos hδ₀_le hv_req i.2 hi_hit hb_abs
  have ht_exp1 : Real.exp 1 < t := (Real.exp_lt_exp.mpr (by
    have : (1 : ℝ) ≤ ((N₀ : ℝ) + 1) ^ α := one_le_pow₀ (by linarith)
    linarith [Real.exp_one_gt_d9, Real.exp_le_exp.mpr this])).trans_le ht
  have hsup_ge := le_lilTailSup (hbdd t ht_exp1) hs_ge_t
  have hs_lls_le_m3 : Real.log (Real.log (s : ℝ)) ≤ ((m : ℝ) + 3) ^ α := by
    have hs_lt_cur : (s : ℝ) < Real.exp (Real.exp (v + 1)) :=
      (NNReal.coe_lt_coe.mpr (lilBlockGrid_lt_lilBlockEnd
        (by linarith [(le_max_left 256 _).trans hv_req]) i.2)).trans_eq (lilBlockEnd_apply _)
    have hlogs_lt : Real.log (s : ℝ) < Real.exp (v + 1) := by
      rw [← Real.log_exp (Real.exp (v + 1))]
      exact Real.log_lt_log (ht_pos.trans_le hs_ge_t) hs_lt_cur
    have hlls_lt : Real.log (Real.log (s : ℝ)) < v + 1 := by
      rw [← Real.log_exp (v + 1)]
      exact Real.log_lt_log (hlogt_pos.trans_le (Real.log_le_log ht_pos hs_ge_t)) hlogs_lt
    have hv_le_n1 : v ≤ ((n : ℝ) + 1) ^ α := by
      have hr_le : 2 * (r : ℝ) ≤ (α : ℝ) * (n : ℝ) ^ (α - 1) := by
        have h1 : (r : ℝ) ≤ (R n : ℝ) := Nat.cast_le.mpr hrR.le
        linarith [Nat.floor_le (by positivity : 0 ≤ (α : ℝ) * (n : ℝ) ^ (α - 1) / 2)]
      linarith [nat_pow_succ_sub_ge α n hα_pos]
    have hstep := nat_pow_succ_sub_ge α (n + 1) hα_pos
    have h1_le_step : (1 : ℝ) ≤ (α : ℝ) * (n + 1 : ℝ) ^ (α - 1) :=
      (by exact_mod_cast hα_pos : (1 : ℝ) ≤ (α : ℝ)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith : (1 : ℝ) ≤ n + 1)))
    have hv1_le : v + 1 ≤ ((n + 1 : ℕ) + 1 : ℝ) ^ α := by push_cast at hstep ⊢; linarith
    exact hlls_lt.le.trans ((by dsimp [n]; push_cast; ring :
      ((n + 1 : ℕ) + 1 : ℝ) = (m : ℝ) + 3) ▸ hv1_le)
  have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 4 ≤ m)
  have hm_exp : Real.exp 1 < (m : ℝ) ^ α :=
    (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 4).trans_le
      (hm_ge4.trans (le_self_pow₀ (by linarith) (by omega)))
  have hllt_exp : Real.exp 1 ≤ Real.log (Real.log t) := hm_exp.le.trans hllt_ge_m
  have hlls_ge_llt := Real.log_le_log hlogt_pos (Real.log_le_log ht_pos hs_ge_t)
  have hanti_s := antitoneOn_log_div_Ici_exp (mem_Ici.mpr (hllt_exp.trans hlls_ge_llt))
    (mem_Ici.mpr ((hllt_exp.trans hlls_ge_llt).trans hs_lls_le_m3)) hs_lls_le_m3
  have hanti_t := antitoneOn_log_div_Ici_exp (mem_Ici.mpr hm_exp.le)
    (mem_Ici.mpr hllt_exp) hllt_ge_m
  have hlllt_pos : 0 < Real.log (Real.log (Real.log t)) :=
    Real.log_pos ((by linarith [Real.add_one_le_exp (1 : ℝ)] :
      (1 : ℝ) < Real.exp 1).trans_le hllt_exp)
  have hlog_mα_pos : 0 < Real.log ((m : ℝ) ^ α) :=
    Real.log_pos ((by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) < Real.exp 1).trans hm_exp)
  have ht_inv_ge : (m : ℝ) ^ α / Real.log ((m : ℝ) ^ α) ≤
      Real.log (Real.log t) / Real.log (Real.log (Real.log t)) :=
    (div_le_div_iff₀ hlog_mα_pos hlllt_pos).mpr
      (by linarith [(div_le_div_iff₀ hllt_pos (pow_pos (by linarith) α)).mp hanti_t])
  have hlog_m3_pos : 0 < Real.log (((m : ℝ) + 3) ^ α) :=
    Real.log_pos (one_lt_pow₀ (by linarith) (by omega))
  have hscale_lb :
      ((m : ℝ) / ((m : ℝ) + 3)) ^ α * (Real.log ((m : ℝ) + 3) / Real.log (m : ℝ)) ≤
        (Real.log (Real.log t) / Real.log (Real.log (Real.log t))) *
          (Real.log (Real.log (Real.log (s : ℝ))) / Real.log (Real.log (s : ℝ))) := by
    have hprod := mul_le_mul ht_inv_ge hanti_s (div_nonneg hlog_m3_pos.le (by positivity))
      (div_nonneg hllt_pos.le hlllt_pos.le)
    refine le_trans ?_ hprod
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    dsimp only
    rw [Real.log_pow, Real.log_pow, div_pow]
    field_simp [hα_r_pos.ne', hlogm_pos.ne', (pow_pos (by linarith : 0 < (m : ℝ) + 3) α).ne']
    exact le_rfl
  have hm_Nlim : N_lim ≤ m := by
    have : N_lim ≤ N₀ := (le_max_right _ _).trans (le_max_left _ _)
    omega
  have hlim_m := (hN_lim m hm_Nlim).le
  have hsup_sub :
      (3 / 4 - δ₀ / 2) * (Real.log (Real.log (Real.log (s : ℝ))) / Real.log (Real.log (s : ℝ))) ≤
        lilTailSup W t ω - 1 := by linarith [hs_ratio, hsup_ge]
  have hmul_sup := mul_le_mul_of_nonneg_left hsup_sub (div_nonneg hllt_pos.le hlllt_pos.le)
  have hscale_mul := mul_le_mul_of_nonneg_left hscale_lb (by linarith : 0 ≤ 3 / 4 - δ₀ / 2)
  have hassoc :
      (Real.log (Real.log t) / Real.log (Real.log (Real.log t))) *
        ((3 / 4 - δ₀ / 2) *
          (Real.log (Real.log (Real.log (s : ℝ))) / Real.log (Real.log (s : ℝ)))) =
      (3 / 4 - δ₀ / 2) *
        ((Real.log (Real.log t) / Real.log (Real.log (Real.log t))) *
          (Real.log (Real.log (Real.log (s : ℝ))) / Real.log (Real.log (s : ℝ)))) := by ring
  linarith

end LowerRateBound

/-! ### 2. Main Convergence-Rate Theorems, Oscillation Corollaries, and Wiener Witness -/

section MainTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- **Khoshnevisan–Levin–Shi convergence rate for Brownian motion's LIL (tail supremum)**:
for a standard real-valued Brownian motion `W`, almost surely
`(log (log t) / log (log (log t))) * (lilTailSup W t ω - 1) → 3 / 4` as `t → ∞`. -/
theorem IsBrownianReal.ae_tendsto_lilTailSup_rate (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun t : ℝ ↦
          (Real.log (Real.log t) / Real.log (Real.log (Real.log t))) * (lilTailSup W t ω - 1))
        atTop (𝓝 (3 / 4 : ℝ)) := by
  have hall : ∀ q : ℕ, ∀ᵐ ω ∂P,
      (∀ᶠ t : ℝ in atTop,
        (Real.log (Real.log t) / Real.log (Real.log (Real.log t))) * (lilTailSup W t ω - 1) ≤
          3 / 4 + 1 / ((q : ℝ) + 1)) ∧
      (∀ᶠ t : ℝ in atTop,
        3 / 4 - 1 / ((q : ℝ) + 1) ≤
          (Real.log (Real.log t) / Real.log (Real.log (Real.log t))) * (lilTailSup W t ω - 1)) :=
    fun q ↦ (hW.ae_eventually_lilTailSup_rate_le (by positivity : 0 < 1 / ((q : ℝ) + 1))).and
      (hW.ae_eventually_le_lilTailSup_rate (by positivity : 0 < 1 / ((q : ℝ) + 1)))
  filter_upwards [ae_all_iff.mpr hall] with ω hω
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨q, hq⟩ := exists_nat_gt (2 / ε)
  have hq_lt : 1 / ((q : ℝ) + 1) < ε / 2 := by
    rw [div_lt_div_iff₀ (by positivity : 0 < (q : ℝ) + 1) zero_lt_two]
    linarith [(div_lt_iff₀ hε).mp hq]
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hω q).1
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hω q).2
  refine ⟨max T₁ T₂, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hT₂ t ((le_max_right _ _).trans ht)],
    by linarith [hT₁ t ((le_max_left _ _).trans ht)]⟩

/-- **Khoshnevisan–Levin–Shi convergence rate for Brownian motion's LIL (tail infimum)**:
for a standard real-valued Brownian motion `W`, almost surely
`(log (log t) / log (log (log t))) * (lilTailInf W t ω + 1) → -3 / 4` as `t → ∞`. -/
theorem IsBrownianReal.ae_tendsto_lilTailInf_rate (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun t : ℝ ↦
          (Real.log (Real.log t) / Real.log (Real.log (Real.log t))) * (lilTailInf W t ω + 1))
        atTop (𝓝 (-3 / 4 : ℝ)) := by
  filter_upwards [hW.neg.ae_tendsto_lilTailSup_rate] with ω hω
  refine (show -(3 / 4 : ℝ) = -3 / 4 by ring ▸ hω.neg).congr fun t ↦ ?_
  rw [lilTailInf_eq_neg_lilTailSup_neg]; ring

/-- **Super-envelope upper oscillation corollary**: for every `c < 3 / 4`, almost surely
`W_t > lilScale t * (1 + c * log (log (log t)) / log (log t))` infinitely often as `t → ∞`. -/
theorem IsBrownianReal.ae_frequently_gt_lilScale_add (hW : IsBrownianReal W P)
    {c : ℝ} (hc : c < 3 / 4) :
    ∀ᵐ ω ∂P, ∃ᶠ t : ℝ≥0 in atTop,
      lilScale (t : ℝ) *
        (1 + c * Real.log (Real.log (Real.log (t : ℝ))) / Real.log (Real.log (t : ℝ))) < W t ω := by
  let c0 : ℝ := max c 0; let c' : ℝ := (c0 + 3 / 4) / 2
  have hc0_lt : c0 < 3 / 4 := max_lt hc (by norm_num)
  have hc'_lt : c' < 3 / 4 := by dsimp only [c']; linarith [hc0_lt]
  filter_upwards [hW.ae_tendsto_lilTailSup_rate] with ω hω
  by_contra hnot
  rw [Filter.not_frequently, eventually_atTop] at hnot; obtain ⟨T₀, hT₀⟩ := hnot
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hω.eventually (lt_mem_nhds hc'_lt))
  let t : ℝ := max (max (T₀ : ℝ) T₁) (Real.exp (Real.exp (Real.exp 1)) + 1)
  have ht_exp3 : Real.exp (Real.exp (Real.exp 1)) < t :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hlogt_exp2 : Real.exp (Real.exp 1) < Real.log t := by
    rw [← Real.log_exp (Real.exp (Real.exp 1))]; exact Real.log_lt_log (Real.exp_pos _) ht_exp3
  have hlogt_pos : 0 < Real.log t := (Real.exp_pos _).trans hlogt_exp2
  have hllt_exp : Real.exp 1 < Real.log (Real.log t) := by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hlogt_exp2
  have hllt_pos : 0 < Real.log (Real.log t) := (Real.exp_pos 1).trans hllt_exp
  have hlllt_pos : 0 < Real.log (Real.log (Real.log t)) :=
    zero_lt_one.trans (by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hllt_exp)
  have hsup_le : lilTailSup W t ω ≤
      1 + c0 * (Real.log (Real.log (Real.log t)) / Real.log (Real.log t)) := by
    rw [lilTailSup_apply]; refine csSup_le ((nonempty_lilTailIndex t).image _) ?_
    rintro _ ⟨s, hts, rfl⟩
    have hs_ge_T0 : T₀ ≤ s := NNReal.coe_le_coe.mp
      (((le_max_left _ _).trans (le_max_left _ _)).trans hts)
    have hWs := not_lt.mp (hT₀ s hs_ge_T0)
    have hs_exp3 : Real.exp (Real.exp (Real.exp 1)) < (s : ℝ) := ht_exp3.trans_le hts
    have hs_exp1 : Real.exp 1 < (s : ℝ) := by
      have h1 : (1 : ℝ) < Real.exp (Real.exp 1) := by
        have : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact this.trans (Real.exp_lt_exp.mpr this)
      exact (Real.exp_lt_exp.mpr h1).trans hs_exp3
    have hlogs_exp2 : Real.exp (Real.exp 1) < Real.log (s : ℝ) := by
      rw [← Real.log_exp (Real.exp (Real.exp 1))]; exact Real.log_lt_log (Real.exp_pos _) hs_exp3
    have hlls_exp : Real.exp 1 < Real.log (Real.log (s : ℝ)) := by
      rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hlogs_exp2
    have hllls_pos : 0 < Real.log (Real.log (Real.log (s : ℝ))) :=
      zero_lt_one.trans (by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hlls_exp)
    have hdiv_le : W s ω / lilScale (s : ℝ) ≤
        1 + c * Real.log (Real.log (Real.log (s : ℝ))) / Real.log (Real.log (s : ℝ)) := by
      rw [div_le_iff₀ (lilScale_pos hs_exp1)]; linarith
    have hratio := antitoneOn_log_div_Ici_exp (mem_Ici.mpr hllt_exp.le) (mem_Ici.mpr hlls_exp.le)
      (Real.log_le_log hlogt_pos (Real.log_le_log ((Real.exp_pos _).trans ht_exp3) hts))
    calc W s ω / lilScale (s : ℝ)
        ≤ 1 + c * (Real.log (Real.log (Real.log (s : ℝ))) / Real.log (Real.log (s : ℝ))) := by
          simpa [mul_div_assoc] using hdiv_le
      _ ≤ 1 + c0 * (Real.log (Real.log (Real.log (s : ℝ))) / Real.log (Real.log (s : ℝ))) := by
          linarith [mul_le_mul_of_nonneg_right (le_max_left c 0)
            (div_nonneg hllls_pos.le ((Real.exp_pos 1).trans hlls_exp).le)]
      _ ≤ 1 + c0 * (Real.log (Real.log (Real.log t)) / Real.log (Real.log t)) := by
          linarith [mul_le_mul_of_nonneg_left hratio (le_max_right c 0)]
  have hrate_gt := hT₁ t ((le_max_right _ _).trans (le_max_left _ _))
  have hrate_le :
      (Real.log (Real.log t) / Real.log (Real.log (Real.log t))) * (lilTailSup W t ω - 1) ≤ c0 :=
    (mul_le_mul_of_nonneg_left (show lilTailSup W t ω - 1 ≤
      c0 * (Real.log (Real.log (Real.log t)) / Real.log (Real.log t)) by linarith)
      (div_nonneg hllt_pos.le hlllt_pos.le)).trans_eq (by field_simp [hllt_pos.ne', hlllt_pos.ne'])
  have hc0_lt_c' : c0 < c' := by change c0 < (c0 + 3 / 4) / 2; linarith
  exact (hrate_le.trans_lt (hc0_lt_c'.trans hrate_gt)).false

/-- **Super-envelope lower oscillation corollary**: for every `c < 3 / 4`, almost surely
`W_t < -lilScale t * (1 + c * log (log (log t)) / log (log t))` infinitely often as `t → ∞`. -/
theorem IsBrownianReal.ae_frequently_lt_neg_lilScale_sub (hW : IsBrownianReal W P)
    {c : ℝ} (hc : c < 3 / 4) :
    ∀ᵐ ω ∂P, ∃ᶠ t : ℝ≥0 in atTop,
      W t ω <
        -lilScale (t : ℝ) *
          (1 + c * Real.log (Real.log (Real.log (t : ℝ))) / Real.log (Real.log (t : ℝ))) := by
  filter_upwards [hW.neg.ae_frequently_gt_lilScale_add hc] with ω hω
  exact hω.mono fun t ht ↦ by change _ < -W t ω at ht; linarith

/-- **Unbounded excess beyond the iterated-logarithm envelope**: almost surely, simultaneously
for every real threshold `M`, both `W_t - lilScale t > M` and `W_t + lilScale t < -M` occur
infinitely often as `t → ∞`. -/
theorem IsBrownianReal.ae_tendsto_atTop_frequently_sub_lilScale (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, ∀ M : ℝ,
      (∃ᶠ t : ℝ≥0 in atTop, M < W t ω - lilScale (t : ℝ)) ∧
        (∃ᶠ t : ℝ≥0 in atTop, W t ω + lilScale (t : ℝ) < -M) := by
  have hexc_atTop : Tendsto
      (fun t : ℝ≥0 ↦
        lilScale (t : ℝ) *
          ((1 / 2 : ℝ) * Real.log (Real.log (Real.log (t : ℝ))) / Real.log (Real.log (t : ℝ))))
      atTop atTop := by
    rw [tendsto_atTop]; intro B
    let B0 : ℝ := max B 1
    let T_req : ℝ := max (Real.exp (Real.exp (Real.exp 1)) + 1) (16 * B0 ^ 4)
    refine (eventually_ge_atTop (⟨T_req, by positivity⟩ : ℝ≥0)).mono fun t ht ↦ ?_
    have ht_ge : T_req ≤ (t : ℝ) := NNReal.coe_le_coe.mpr ht
    have ht_exp3 : Real.exp (Real.exp (Real.exp 1)) < (t : ℝ) :=
      lt_of_lt_of_le (lt_add_one _) ((le_max_left _ _).trans ht_ge)
    have ht_pos : 0 < (t : ℝ) := (Real.exp_pos _).trans ht_exp3
    have hlogt_exp2 : Real.exp (Real.exp 1) < Real.log (t : ℝ) := by
      rw [← Real.log_exp (Real.exp (Real.exp 1))]; exact Real.log_lt_log (Real.exp_pos _) ht_exp3
    have hlogt_pos : 0 < Real.log (t : ℝ) := (Real.exp_pos _).trans hlogt_exp2
    have hllt_exp : Real.exp 1 < Real.log (Real.log (t : ℝ)) := by
      rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hlogt_exp2
    have hllt_pos : 0 < Real.log (Real.log (t : ℝ)) := (Real.exp_pos 1).trans hllt_exp
    have hlllt_gt1 : 1 < Real.log (Real.log (Real.log (t : ℝ))) := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hllt_exp
    have hllt_le_sqrt : Real.log (Real.log (t : ℝ)) ≤ 2 * √(t : ℝ) := by
      have h2 : Real.log (t : ℝ) = 2 * Real.log √(t : ℝ) := by rw [Real.log_sqrt ht_pos.le]; ring
      linarith [Real.log_le_sub_one_of_pos hlogt_pos,
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht_pos)]
    have hsqrt_ge : 4 * B0 ^ 2 ≤ √(t : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * B0 ^ 2)]
      exact Real.sqrt_le_sqrt (by calc (4 * B0 ^ 2) ^ 2 = 16 * B0 ^ 4 := by ring
        _ ≤ (t : ℝ) := (le_max_right _ _).trans ht_ge)
    have hrad_ge : B0 ^ 2 ≤ (t : ℝ) / (2 * Real.log (Real.log (t : ℝ))) := by
      rw [le_div_iff₀ (by positivity)]
      have hprod := mul_le_mul_of_nonneg_left hllt_le_sqrt (by positivity : 0 ≤ 2 * B0 ^ 2)
      have hsq : √(t : ℝ) * √(t : ℝ) = (t : ℝ) := Real.mul_self_sqrt ht_pos.le
      have hmul_sq := mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg (t : ℝ))
      nlinarith
    have hB_le : B0 ≤ √((t : ℝ) / (2 * Real.log (Real.log (t : ℝ)))) :=
      (Real.sqrt_sq (by positivity : 0 ≤ B0)).symm ▸ Real.sqrt_le_sqrt hrad_ge
    have hrewrite :
        lilScale (t : ℝ) *
            ((1 / 2 : ℝ) * Real.log (Real.log (Real.log (t : ℝ))) / Real.log (Real.log (t : ℝ))) =
          √((t : ℝ) / (2 * Real.log (Real.log (t : ℝ)))) *
            Real.log (Real.log (Real.log (t : ℝ))) := by
      rw [lilScale_apply]
      have hsq_eq :
          √(2 * (t : ℝ) * Real.log (Real.log (t : ℝ))) *
              ((1 / 2 : ℝ) / Real.log (Real.log (t : ℝ))) =
            √((t : ℝ) / (2 * Real.log (Real.log (t : ℝ)))) := by
        have hpos_den : 0 < (1 / 2 : ℝ) / Real.log (Real.log (t : ℝ)) := by positivity
        conv_lhs => arg 2; rw [← Real.sqrt_sq hpos_den.le]
        rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hllt_pos.ne']
      rw [mul_div_assoc, ← hsq_eq]; ring
    exact hrewrite ▸ (le_max_left B 1).trans
      (hB_le.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) hlllt_gt1.le))
  filter_upwards [hW.ae_frequently_gt_lilScale_add (c := 1 / 2) (by norm_num),
    hW.ae_frequently_lt_neg_lilScale_sub (c := 1 / 2) (by norm_num)] with ω hgt hlt M
  have hevM := hexc_atTop.eventually_ge_atTop (M + 1)
  refine ⟨(hgt.and_eventually hevM).mono fun t ⟨ht1, ht2⟩ ↦ by linarith,
    (hlt.and_eventually hevM).mono fun t ⟨ht1, ht2⟩ ↦ by linarith⟩

/-- **Concrete Wiener-space witness for the Khoshnevisan–Levin–Shi convergence rate**:
the canonical glued Brownian motion `gluedWienerProcess` on
`(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` satisfies both exact convergence-rate limits and
unbounded super-envelope oscillation under standard Lean axioms. -/
theorem exists_gluedWiener_lilTailSup_rate_witness :
    IsBrownianReal gluedWienerProcess stdWienerInfinitePi ∧
      (∀ᵐ ω ∂stdWienerInfinitePi,
        Tendsto
          (fun t : ℝ ↦
            (Real.log (Real.log t) / Real.log (Real.log (Real.log t))) *
              (lilTailSup gluedWienerProcess t ω - 1))
          atTop (𝓝 (3 / 4 : ℝ))) ∧
      (∀ᵐ ω ∂stdWienerInfinitePi,
        Tendsto
          (fun t : ℝ ↦
            (Real.log (Real.log t) / Real.log (Real.log (Real.log t))) *
              (lilTailInf gluedWienerProcess t ω + 1))
          atTop (𝓝 (-3 / 4 : ℝ))) ∧
      (∀ᵐ ω ∂stdWienerInfinitePi, ∀ M : ℝ,
        (∃ᶠ t : ℝ≥0 in atTop, M < gluedWienerProcess t ω - lilScale (t : ℝ)) ∧
          (∃ᶠ t : ℝ≥0 in atTop, gluedWienerProcess t ω + lilScale (t : ℝ) < -M)) :=
  ⟨isBrownianReal_gluedWienerProcess,
    isBrownianReal_gluedWienerProcess.ae_tendsto_lilTailSup_rate,
    isBrownianReal_gluedWienerProcess.ae_tendsto_lilTailInf_rate,
    isBrownianReal_gluedWienerProcess.ae_tendsto_atTop_frequently_sub_lilScale⟩

end MainTheorems

end ProbabilityTheory

end
