/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.CountableStrongMarkov
public import PaperLib.Probability.MarkovProcess.TransitionDuality

/-!
# First-Passage Resolvent Factorization, Transience, and Skip-Free Multiplicativity

For a countable-state continuous-time Markov chain governed by a sub-conservative $Q$-matrix $Q$,
this module establishes the fundamental first-passage and transience results linking the jump-chain
path law `ProbabilityTheory.QMatrix.ctmcLaw` to the resolvent `ProbabilityTheory.QMatrix.resolvent`:

1. **First-passage resolvent factorization** (`resolventENN_eq_hit_mul_self`,
   `resolvent_eq_hit_mul_self`): for any states $x, y \in S$,
   $G^\infty(x, y) = \mathbb{P}_x(T_y < \infty)\,G^\infty(y, y)$, with $G^\infty(y, y) > 0$.
2. **Transience and escape from finite sets** (`IsTransientState`,
   `ctmcLaw_eventually_not_mem_finset_of_isTransientState`,
   `exists_pos_excessiveMeasure_of_isTransientState`): if $G^\infty(y, y) < \infty$ for all
   $y \in F$ ($F$ finite), then $\mathbb{P}_x$-almost every trajectory is eventually outside
   `some '' F` (hence either explodes/is killed at finite $\zeta$ or escapes every finite set as
   $t \to \infty$ when $\zeta = \infty$), and when all states are transient there exists a strictly
   positive finite $Q$-excessive reference weight $\pi : S \to \mathbb{R}$.
3. **Skip-free downward and upward chains on integer intervals** (`IsSkipFreeDownward`,
   `IsSkipFreeUpward`, `ctmcLaw_firstHitTime_eq_mul_of_skipFreeDownward`,
   `ctmcLaw_firstHitTime_eq_mul_of_skipFreeUpward`, `resolventENN_pos_of_skipFreeDownward`,
   `resolventENN_pos_of_skipFreeUpward`): sample paths have jumps of size $\ge -1$ (resp. $\le 1$)
   $\mathbb{P}_x$-almost surely, yielding intermediate-point multiplicativity
   $\mathbb{P}_b(T_y < \infty) = \mathbb{P}_b(T_z < \infty)\,\mathbb{P}_z(T_y < \infty)$ for
   $y \le z \le b$ and strict positivity $G^\infty(x, y) > 0$ for $y \le x$ (resp. $x \le y$).

## Main declarations

* `ProbabilityTheory.QMatrix.resolventENN_diag_pos`,
  `ProbabilityTheory.QMatrix.resolventENN_eq_hit_mul_self`,
  `ProbabilityTheory.QMatrix.resolvent_eq_hit_mul_self`.
* `ProbabilityTheory.QMatrix.IsTransientState`,
  `ProbabilityTheory.QMatrix.isTransientState_def`,
  `ProbabilityTheory.QMatrix.ctmcLaw_eventually_not_mem_finset_of_isTransientState`,
  `ProbabilityTheory.QMatrix.exists_pos_excessiveMeasure_of_isTransientState`.
* `ProbabilityTheory.QMatrix.IsSkipFreeDownward`,
  `ProbabilityTheory.QMatrix.isSkipFreeDownward_def`,
  `ProbabilityTheory.QMatrix.IsSkipFreeUpward`,
  `ProbabilityTheory.QMatrix.isSkipFreeUpward_def`,
  `ProbabilityTheory.QMatrix.ctmcLaw_firstHitTime_eq_mul_of_skipFreeDownward`,
  `ProbabilityTheory.QMatrix.ctmcLaw_firstHitTime_eq_mul_of_skipFreeUpward`,
  `ProbabilityTheory.QMatrix.resolventENN_pos_of_skipFreeDownward`,
  `ProbabilityTheory.QMatrix.resolventENN_pos_of_skipFreeUpward`.
-/

public section

open MeasureTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.QMatrix

/-! ### First-passage resolvent factorization -/

section FirstPassage

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
variable (Q : QMatrix S)

omit [Countable S] in
private lemma measurableSet_eval_some_local (t : ℝ≥0) (y : S) :
    MeasurableSet {ω : CTMCPath S | ω t = some y} := by
  have hsing : MeasurableSet ({some y} : Set (Option S)) := by
    simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
      (measurableSet_singleton y)
  exact hsing.preimage (CTMCPath.measurable_eval t)

omit [Countable S] in
private lemma measurable_path_eval_prod (y : S) :
    MeasurableSet {p : CTMCPath S × ℝ | p.1 p.2.toNNReal = some y} := by
  -- Reduce to rational right-approximations using right-local constancy of `CTMCPath S`!
  let approx (n : ℕ) (p : CTMCPath S × ℝ) : Option S :=
    p.1 (((Nat.floor (p.2.toNNReal * (2 : ℝ≥0) ^ n) + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n)
  have hfl_m : ∀ n : ℕ, Measurable (fun p : CTMCPath S × ℝ ↦
      Nat.floor (p.2.toNNReal * (2 : ℝ≥0) ^ n)) := by
    intro n U _
    have hpre : (fun p : CTMCPath S × ℝ ↦ Nat.floor (p.2.toNNReal * (2 : ℝ≥0) ^ n)) ⁻¹' U =
        ⋃ k ∈ U, ({p | (k : ℝ≥0) ≤ p.2.toNNReal * (2 : ℝ≥0) ^ n} ∩
          {p | p.2.toNNReal * (2 : ℝ≥0) ^ n < ((k : ℝ≥0) + 1)}) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun hm ↦ ⟨_, hm, Nat.floor_le zero_le, Nat.lt_floor_add_one _⟩,
        fun ⟨k, hk, h1, h2⟩ ↦ (Nat.floor_eq_iff zero_le).mpr ⟨h1, h2⟩ ▸ hk⟩
    rw [hpre]
    have hprod_m : Measurable (fun p : CTMCPath S × ℝ ↦ p.2.toNNReal * (2 : ℝ≥0) ^ n) :=
      (measurable_real_toNNReal.comp measurable_snd).mul measurable_const
    refine MeasurableSet.biUnion (Set.to_countable U) fun k _ ↦ ?_
    exact (measurableSet_le measurable_const hprod_m).inter
      (measurableSet_lt hprod_m measurable_const)
  have happrox_s : ∀ n : ℕ, MeasurableSet {p : CTMCPath S × ℝ | approx n p = some y} := by
    intro n
    have hsplit : {p : CTMCPath S × ℝ | approx n p = some y} =
        ⋃ k : ℕ, ({p | Nat.floor (p.2.toNNReal * (2 : ℝ≥0) ^ n) = k} ∩
          {p | p.1 (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) = some y}) := by
      ext p
      simp only [approx, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ hk ▸ h⟩
    rw [hsplit]
    exact MeasurableSet.iUnion fun k ↦
      ((measurableSet_singleton k).preimage (hfl_m n)).inter
        ((measurableSet_eval_some_local _ y).preimage measurable_fst)
  have hev : ∀ p : CTMCPath S × ℝ, ∀ᶠ n in atTop, approx n p = p.1 p.2.toNNReal := by
    intro p
    set t := p.2.toNNReal
    obtain ⟨δ, hδ, hconst⟩ := p.1.right_const t
    obtain ⟨N, hN⟩ := exists_nat_gt ((δ : ℝ)⁻¹)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hpow_pos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := pow_pos two_pos n
    have hge : t ≤ ((Nat.floor (t * (2 : ℝ≥0) ^ n) + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n := by
      rw [le_div_iff₀ hpow_pos, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one _).le
    have hlt : ((Nat.floor (t * (2 : ℝ≥0) ^ n) + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n < t + δ := by
      have hstep : ((Nat.floor (t * (2 : ℝ≥0) ^ n) + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n ≤
          t + 1 / (2 : ℝ≥0) ^ n := by
        rw [Nat.cast_add, Nat.cast_one, add_div]
        refine add_le_add_left ?_ _
        rw [div_le_iff₀ hpow_pos]
        exact Nat.floor_le zero_le
      have hinv : (1 : ℝ≥0) / (2 : ℝ≥0) ^ n < δ := by
        rw [div_lt_iff₀ hpow_pos, ← NNReal.coe_lt_coe]
        push_cast
        have h2n : (N : ℝ) < (2 : ℝ) ^ n :=
          lt_of_le_of_lt (Nat.cast_le.mpr hn) (by exact_mod_cast Nat.lt_two_pow_self)
        have hδ_pos : (0 : ℝ) < (δ : ℝ) := hδ
        have hmul := mul_lt_mul_of_pos_left (hN.trans h2n) hδ_pos
        rwa [mul_inv_cancel₀ hδ_pos.ne'] at hmul
      exact lt_of_le_of_lt hstep (add_lt_add_right hinv t)
    exact hconst _ hge hlt
  have hpre_eq : {p : CTMCPath S × ℝ | p.1 p.2.toNNReal = some y} =
      ⋃ N : ℕ, ⋂ n ≥ N, {p | approx n p = some y} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev p)
    constructor
    · intro hp
      exact ⟨N₀, fun n hn ↦ (hN₀ n hn).trans hp⟩
    · rintro ⟨N, hN⟩
      have hmax := hN (max N N₀) (le_max_left _ _)
      exact (hN₀ (max N N₀) (le_max_right _ _)).symm.trans hmax
  rw [hpre_eq]
  exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
    MeasurableSet.iInter fun _ ↦ happrox_s n

/-- Path-space occupation-time representation of the extended resolvent:
`Q.resolventENN x y = ∫⁻ ω, volume {t ∈ (0, ∞) | ω t.toNNReal = some y} ∂(Q.ctmcLaw (some x))`. -/
lemma resolventENN_eq_lintegral_occupation (x y : S) :
    Q.resolventENN x y =
      ∫⁻ ω, (volume.restrict (Set.Ioi (0 : ℝ))) {t : ℝ | ω t.toNNReal = some y}
        ∂(Q.ctmcLaw (some x)) := by
  let E : Set (CTMCPath S × ℝ) := {p | p.1 p.2.toNNReal = some y}
  have hE : MeasurableSet E := measurable_path_eval_prod y
  let ν : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ → CTMCPath S → ℝ≥0∞ := fun t ω ↦ Set.indicator E (fun _ ↦ (1 : ℝ≥0∞)) (ω, t)
  have hF_m : Measurable (Function.uncurry F) :=
    (measurable_const.indicator hE).comp measurable_swap
  have h1 : Q.resolventENN x y = ∫⁻ t, ∫⁻ ω, F t ω ∂(Q.ctmcLaw (some x)) ∂ν := by
    rw [resolventENN_def]
    refine lintegral_congr fun t ↦ ?_
    have hsec : (fun ω : CTMCPath S ↦ F t ω) =
        Set.indicator {ω : CTMCPath S | ω t.toNNReal = some y} 1 := by
      ext ω
      by_cases h : ω t.toNNReal = some y <;> simp [F, E, h]
    rw [hsec, lintegral_indicator_one (measurableSet_eval_some_local t.toNNReal y),
      transProbENN_def]
  rw [h1, lintegral_lintegral_swap hF_m.aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  have hsec2 : (fun t : ℝ ↦ F t ω) =
      Set.indicator {t : ℝ | ω t.toNNReal = some y} 1 := by
    ext t
    by_cases h : ω t.toNNReal = some y <;> simp [F, E, h]
  have hm_t : MeasurableSet {t : ℝ | ω t.toNNReal = some y} :=
    hE.preimage (measurable_const.prodMk measurable_id)
  rw [hsec2, lintegral_indicator_one hm_t]

/-- Every diagonal resolvent entry `Q.resolventENN y y` is strictly positive. -/
lemma resolventENN_diag_pos (y : S) : 0 < Q.resolventENN y y := by
  have hge : ∫⁻ t in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (Real.exp (-Q.totalRate y * 1)) ≤ Q.resolventENN y y := by
    calc ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-Q.totalRate y * 1))
        ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 1, Q.transProbENN t.toNNReal y y := by
          refine setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun t ht ↦ ?_)
          refine le_trans ?_ (Q.transProbENN_diag_ge_exp t.toNNReal y)
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          rw [Real.coe_toNNReal _ ht.1.le]
          have hnn := Q.totalRate_nonneg y
          nlinarith [ht.2]
      _ ≤ Q.resolventENN y y := by
          rw [resolventENN_def]
          exact lintegral_mono_set (fun t ht ↦ ht.1)
  refine lt_of_lt_of_le ?_ hge
  rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

/-- When `Q.resolventENN y y ≠ ⊤`, the real diagonal resolvent `Q.resolvent y y` is strictly
positive. -/
lemma resolvent_diag_pos {y : S} (hfin : Q.resolventENN y y ≠ ⊤) : 0 < Q.resolvent y y := by
  rw [resolvent_def]
  exact ENNReal.toReal_pos (Q.resolventENN_diag_pos y).ne' hfin

/-- **First-passage resolvent factorization** in `ℝ≥0∞`: for all `x, y : S`,
`Q.resolventENN x y = Q.ctmcLaw (some x) {ω | ω.firstHitTime {y} ≠ ⊤} * Q.resolventENN y y`. -/
theorem resolventENN_eq_hit_mul_self (x y : S) :
    Q.resolventENN x y =
      Q.ctmcLaw (some x) {ω : CTMCPath S | ω.firstHitTime {y} ≠ ⊤} * Q.resolventENN y y := by
  let ν : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hocc_split : ∀ ω : CTMCPath S,
      ν {t : ℝ | ω t.toNNReal = some y} =
        if ω.firstHitTime {y} ≠ ⊤ then
          ν {s : ℝ | (ω.shift ((ω.firstHitTime {y}).untopD 0)) s.toNNReal = some y}
        else 0 := by
    intro ω
    by_cases hfin : ω.firstHitTime {y} ≠ ⊤
    · rw [ite_eq_left hfin]
      obtain ⟨r, hr_eq⟩ := WithTop.ne_top_iff_exists.mp hfin
      have huntop : (ω.firstHitTime {y}).untopD 0 = r := by
        rw [← hr_eq, WithTop.untopD_coe]
      rw [huntop]
      have hbefore : {t : ℝ | 0 < t ∧ t < (r : ℝ) ∧ ω t.toNNReal = some y} = ∅ := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro ht0 htr hval
        have hle := CTMCPath.firstHitTime_le_of_mem (Set.mem_singleton y) hval
        rw [← hr_eq, WithTop.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ ht0.le] at hle
        linarith
      have hae_eq : ({t : ℝ | ω t.toNNReal = some y} ∩ Set.Ioi (0 : ℝ)) =ᵐ[volume]
          ((fun s : ℝ ↦ (r : ℝ) + s) ''
            ({s : ℝ | (ω.shift r) s.toNNReal = some y} ∩ Set.Ioi (0 : ℝ))) := by
        have hsub1 : ((fun s : ℝ ↦ (r : ℝ) + s) ''
            ({s : ℝ | (ω.shift r) s.toNNReal = some y} ∩ Set.Ioi (0 : ℝ))) ⊆
            {t : ℝ | ω t.toNNReal = some y} ∩ Set.Ioi (0 : ℝ) := by
          rintro t ⟨s, ⟨hs_val, hs0⟩, rfl⟩
          have hr0 : (0 : ℝ) ≤ (r : ℝ) := r.coe_nonneg
          have hpos : 0 < (r : ℝ) + s := add_pos_of_nonneg_of_pos hr0 hs0
          have hnn : ((r : ℝ) + s).toNNReal = s.toNNReal + r := by
            ext
            rw [Real.coe_toNNReal _ hpos.le, NNReal.coe_add, Real.coe_toNNReal _ hs0.le]
            ring
          refine ⟨?_, hpos⟩
          change ω ((r : ℝ) + s).toNNReal = some y
          rw [hnn]
          simpa [CTMCPath.shift_apply] using hs_val
        have hsub2 : ({t : ℝ | ω t.toNNReal = some y} ∩ Set.Ioi (0 : ℝ)) \
            ((fun s : ℝ ↦ (r : ℝ) + s) ''
              ({s : ℝ | (ω.shift r) s.toNNReal = some y} ∩ Set.Ioi (0 : ℝ))) ⊆ {(r : ℝ)} := by
          intro t ⟨⟨ht_val, ht0⟩, hnot⟩
          simp only [Set.mem_singleton_iff]
          rcases lt_trichotomy t (r : ℝ) with hlt | heq | hgt
          · exfalso
            have hmem : t ∈ {u : ℝ | 0 < u ∧ u < (r : ℝ) ∧ ω u.toNNReal = some y} :=
              ⟨ht0, hlt, ht_val⟩
            rw [hbefore] at hmem
            exact hmem
          · exact heq
          · exfalso
            refine hnot ⟨t - (r : ℝ), ⟨?_, sub_pos.mpr hgt⟩, by ring⟩
            have hs0 : 0 ≤ t - (r : ℝ) := sub_nonneg.mpr hgt.le
            have hnn : (t - (r : ℝ)).toNNReal + r = t.toNNReal := by
              ext
              rw [NNReal.coe_add, Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ ht0.le]
              ring
            simpa [CTMCPath.shift_apply, hnn] using ht_val
        rw [ae_eq_set]
        exact ⟨measure_mono_null hsub2 (by simp),
          by rw [Set.sdiff_eq_empty.mpr hsub1, measure_empty]⟩
      have hm1 : MeasurableSet {t : ℝ | ω t.toNNReal = some y} :=
        (measurable_path_eval_prod y).preimage (measurable_const.prodMk measurable_id)
      have hm2 : MeasurableSet {s : ℝ | (ω.shift r) s.toNNReal = some y} :=
        (measurable_path_eval_prod y).preimage (measurable_const.prodMk measurable_id)
      rw [Measure.restrict_apply hm1, Measure.restrict_apply hm2, measure_congr hae_eq]
      have hmp : MeasurePreserving (fun s : ℝ ↦ (r : ℝ) + s) volume volume :=
        measurePreserving_add_left volume (r : ℝ)
      have hemb := (Homeomorph.addLeft (r : ℝ)).measurableEmbedding
      have hpre_im : (fun s : ℝ ↦ (r : ℝ) + s) ⁻¹'
          ((fun s : ℝ ↦ (r : ℝ) + s) ''
            ({s : ℝ | (ω.shift r) s.toNNReal = some y} ∩ Set.Ioi (0 : ℝ))) =
          {s : ℝ | (ω.shift r) s.toNNReal = some y} ∩ Set.Ioi (0 : ℝ) :=
        Set.preimage_image_eq _ (Homeomorph.addLeft (r : ℝ)).injective
      rw [← hmp.measure_preimage_emb hemb, hpre_im]
    · rw [ite_eq_right hfin]
      push Not at hfin
      have hemp : {t : ℝ | ω t.toNNReal = some y} ∩ Set.Ioi (0 : ℝ) = ∅ := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hval _
        have hle := CTMCPath.firstHitTime_le_of_mem (Set.mem_singleton y) hval
        rw [hfin] at hle
        exact absurd hle (not_le.mpr (WithTop.coe_lt_top _))
      have hm1 : MeasurableSet {t : ℝ | ω t.toNNReal = some y} :=
        (measurable_path_eval_prod y).preimage (measurable_const.prodMk measurable_id)
      rw [Measure.restrict_apply hm1, hemp, measure_empty]
  -- Now integrate `hocc_split` against `Q.ctmcLaw (some x)` and apply Fubini + Strong Markov!
  have hT := CTMCPath.isStoppingTime_firstHitTime (S := S) (measurableSet_singleton y)
  have hfin_m : MeasurableSet {ω : CTMCPath S | ω.firstHitTime {y} ≠ ⊤} :=
    ((measurableSet_singleton (⊤ : WithTop ℝ≥0)).preimage hT.measurable').compl
  rw [Q.resolventENN_eq_lintegral_occupation x y, Q.resolventENN_eq_lintegral_occupation y y]
  have hcongr1 :
      (∫⁻ ω, ν {t : ℝ | ω t.toNNReal = some y} ∂(Q.ctmcLaw (some x))) =
      ∫⁻ ω in {ω : CTMCPath S | ω.firstHitTime {y} ≠ ⊤},
        ν {s : ℝ | (ω.shift ((ω.firstHitTime {y}).untopD 0)) s.toNNReal = some y}
        ∂(Q.ctmcLaw (some x)) := by
    rw [← lintegral_indicator hfin_m]
    refine lintegral_congr fun ω ↦ ?_
    rw [hocc_split ω]
    by_cases h : ω.firstHitTime {y} ≠ ⊤
    · rw [ite_eq_left h, Set.indicator_of_mem h]
    · rw [ite_eq_right h, Set.indicator_of_notMem h]
  rw [hcongr1]
  -- Swap `∫⁻ ω in {T_y ≠ ⊤}` and `∫⁻ s ∂ν` via Tonelli:
  have hshift_m : Measurable (fun ω : CTMCPath S ↦ ω.shift ((ω.firstHitTime {y}).untopD 0)) := by
    -- Measurability of shifted path via `measurable_path_eval_prod` on rational grid:
    rw [CTMCPath.measurable_iff_eval]
    intro s U _
    have hpre : (fun ω : CTMCPath S ↦ ω.shift ((ω.firstHitTime {y}).untopD 0) s) ⁻¹' U =
        ⋃ v ∈ U, {ω : CTMCPath S | ω (s + (ω.firstHitTime {y}).untopD 0) = v} := by
      ext ω; simp [CTMCPath.shift_apply]
    rw [hpre]
    refine MeasurableSet.biUnion (Set.to_countable U) fun v _ ↦ ?_
    have hShiftT : IsStoppingTime (CTMCPath.ctmcFiltration (S := S))
        (fun ω : CTMCPath S ↦ (s : WithTop ℝ≥0) + ω.firstHitTime {y}) := by
      intro r
      rcases lt_or_ge r s with hlt | hge
      · have hemp : {ω : CTMCPath S |
            (s : WithTop ℝ≥0) + ω.firstHitTime {y} ≤ (r : WithTop ℝ≥0)} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          cases ω.firstHitTime {y} with
          | top => rw [WithTop.add_top]; exact WithTop.coe_lt_top r
          | coe u =>
              rw [← WithTop.coe_add, WithTop.coe_lt_coe]
              exact lt_of_lt_of_le hlt le_self_add
        rw [hemp]
        exact @MeasurableSet.empty _ (CTMCPath.ctmcFiltration r)
      · have heq : {ω : CTMCPath S |
            (s : WithTop ℝ≥0) + ω.firstHitTime {y} ≤ (r : WithTop ℝ≥0)} =
            {ω : CTMCPath S | ω.firstHitTime {y} ≤ ((r - s : ℝ≥0) : WithTop ℝ≥0)} := by
          ext ω
          simp only [Set.mem_ofPred_eq]
          cases ω.firstHitTime {y} with
          | top =>
              rw [WithTop.add_top]
              simp only [top_le_iff, WithTop.coe_ne_top]
          | coe u =>
              rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe,
                le_tsub_iff_left hge]
        rw [heq]
        exact CTMCPath.ctmcFiltration.mono tsub_le_self _ (hT (r - s))
    have hEv := measurable_eval_at_stoppingTime hShiftT
    have hsing_v : MeasurableSet ({v} : Set (Option S)) := by
      cases v with
      | none => exact Option.measurableSet_none
      | some z =>
          simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
            (measurableSet_singleton z)
    have hsplit_s : {ω' : CTMCPath S | ω' (s + (ω'.firstHitTime {y}).untopD 0) = v} =
        ({ω' | ω'.firstHitTime {y} ≠ ⊤} ∩
          {ω' | (if (s : WithTop ℝ≥0) + ω'.firstHitTime {y} ≠ ⊤ then
            ω' (((s : WithTop ℝ≥0) + ω'.firstHitTime {y}).untopD 0) else none) = v}) ∪
        ({ω' | ω'.firstHitTime {y} = ⊤} ∩ {ω' | ω' s = v}) := by
      ext ω'
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
      cases hTw : ω'.firstHitTime {y} with
      | top => simp
      | coe u =>
          simp only [ne_eq, WithTop.coe_ne_top, not_false_eq_true, ← WithTop.coe_add,
            WithTop.untopD_coe, ↓reduceIte, true_and, false_and, or_false]
    rw [hsplit_s]
    have htop_m : MeasurableSet {ω' : CTMCPath S | ω'.firstHitTime {y} = ⊤} :=
      (measurableSet_singleton (⊤ : WithTop ℝ≥0)).preimage hT.measurable'
    exact (hfin_m.inter (hsing_v.preimage hEv)).union
      (htop_m.inter (hsing_v.preimage (CTMCPath.measurable_eval s)))
  let E : Set (CTMCPath S × ℝ) := {p | p.1 p.2.toNNReal = some y}
  have hE : MeasurableSet E := measurable_path_eval_prod y
  let Esh : Set (CTMCPath S × ℝ) :=
    {p | (p.1.shift ((p.1.firstHitTime {y}).untopD 0)) p.2.toNNReal = some y}
  have hE_sh : MeasurableSet Esh := hE.preimage (hshift_m.prodMap measurable_id)
  let Fsh : CTMCPath S → ℝ → ℝ≥0∞ := fun ω s ↦ Set.indicator Esh (fun _ ↦ (1 : ℝ≥0∞)) (ω, s)
  have hFsh_m : Measurable (Function.uncurry Fsh) := measurable_const.indicator hE_sh
  have hlhs_swap :
      (∫⁻ ω in {ω : CTMCPath S | ω.firstHitTime {y} ≠ ⊤},
        ν {s : ℝ | (ω.shift ((ω.firstHitTime {y}).untopD 0)) s.toNNReal = some y}
        ∂(Q.ctmcLaw (some x))) =
      ∫⁻ s, ((Q.ctmcLaw (some x)).restrict {ω | ω.firstHitTime {y} ≠ ⊤})
        {ω | (ω.shift ((ω.firstHitTime {y}).untopD 0)) s.toNNReal = some y} ∂ν := by
    have h1 : ∀ ω : CTMCPath S,
        ν {s : ℝ | (ω.shift ((ω.firstHitTime {y}).untopD 0)) s.toNNReal = some y} =
          ∫⁻ s, Fsh ω s ∂ν := by
      intro ω
      have hs : (fun s : ℝ ↦ Fsh ω s) =
          Set.indicator {s : ℝ |
            (ω.shift ((ω.firstHitTime {y}).untopD 0)) s.toNNReal = some y} 1 := by
        ext s
        by_cases h : ω (s.toNNReal + (ω.firstHitTime {y}).untopD 0) = some y <;>
          simp [Fsh, Esh, h]
      have hm_s : MeasurableSet
          {s : ℝ | (ω.shift ((ω.firstHitTime {y}).untopD 0)) s.toNNReal = some y} :=
        hE.preimage (measurable_const.prodMk measurable_id)
      rw [hs, lintegral_indicator_one hm_s]
    simp_rw [h1]
    rw [lintegral_lintegral_swap hFsh_m.aemeasurable]
    refine lintegral_congr fun s ↦ ?_
    have hs2 : (fun ω : CTMCPath S ↦ Fsh ω s) =
        Set.indicator {ω : CTMCPath S |
          (ω.shift ((ω.firstHitTime {y}).untopD 0)) s.toNNReal = some y} 1 := by
      ext ω
      by_cases h : ω (s.toNNReal + (ω.firstHitTime {y}).untopD 0) = some y <;>
        simp [Fsh, Esh, h]
    have hm_w : MeasurableSet {ω : CTMCPath S |
        (ω.shift ((ω.firstHitTime {y}).untopD 0)) s.toNNReal = some y} :=
      (measurableSet_eval_some_local s.toNNReal y).preimage hshift_m
    rw [hs2, lintegral_indicator_one hm_w]
  have hrhs_swap :
      (∫⁻ ω, ν {t : ℝ | ω t.toNNReal = some y} ∂(Q.ctmcLaw (some y))) =
      ∫⁻ s, Q.transProbENN s.toNNReal y y ∂ν := by
    rw [← Q.resolventENN_eq_lintegral_occupation y y, resolventENN_def]
  rw [hlhs_swap, hrhs_swap, ← lintegral_const_mul _ (Q.measurable_transProbENN_real y y)]
  refine lintegral_congr fun s ↦ ?_
  have hm_B : MeasurableSet {ω : CTMCPath S | ω s.toNNReal = some y} :=
    measurableSet_eval_some_local s.toNNReal y
  have hm_w : MeasurableSet {ω : CTMCPath S |
      (ω.shift ((ω.firstHitTime {y}).untopD 0)) s.toNNReal = some y} :=
    hm_B.preimage hshift_m
  rw [Measure.restrict_apply hm_w]
  have hinter : {ω : CTMCPath S |
      (ω.shift ((ω.firstHitTime {y}).untopD 0)) s.toNNReal = some y} ∩
      {ω : CTMCPath S | ω.firstHitTime {y} ≠ ⊤} =
      Set.univ ∩ {ω : CTMCPath S | ω.firstHitTime {y} ≠ ⊤} ∩
        {ω : CTMCPath S | ω.shift ((ω.firstHitTime {y}).untopD 0) ∈
          {ω' : CTMCPath S | ω' s.toNNReal = some y}} := by
    ext ω; simp [and_comm]
  rw [hinter,
    Q.ctmcLaw_strongMarkov_firstHitTime_singleton (some x) y MeasurableSet.univ hm_B,
    Set.univ_inter, ← transProbENN_def]

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Note that `ω.firstHitTime A < ω.lifetime` is equivalent to `ω.firstHitTime A ≠ ⊤`. -/
lemma firstHitTime_lt_lifetime_iff_ne_top {ω : CTMCPath S} {A : Set S} :
    ω.firstHitTime A < ω.lifetime ↔ ω.firstHitTime A ≠ ⊤ := by
  constructor
  · intro hlt htop
    rw [htop] at hlt
    exact absurd hlt (not_lt.mpr le_top)
  · intro hne
    exact CTMCPath.firstHitTime_lt_lifetime_of_lt_top (lt_top_iff_ne_top.mpr hne)

/-- Real-valued **first-passage resolvent factorization**:
`Q.resolvent x y = (Q.ctmcLaw (some x) {ω | ω.firstHitTime {y} < ω.lifetime}).toReal *
  Q.resolvent y y`. -/
theorem resolvent_eq_hit_mul_self (x y : S) :
    Q.resolvent x y =
      (Q.ctmcLaw (some x) {ω : CTMCPath S | ω.firstHitTime {y} < ω.lifetime}).toReal *
        Q.resolvent y y := by
  have hev : {ω : CTMCPath S | ω.firstHitTime {y} < ω.lifetime} =
      {ω : CTMCPath S | ω.firstHitTime {y} ≠ ⊤} := by
    ext ω; exact firstHitTime_lt_lifetime_iff_ne_top
  rw [hev, resolvent_def, resolvent_def, Q.resolventENN_eq_hit_mul_self x y,
    ENNReal.toReal_mul]

end FirstPassage

/-! ### Transient states, escape from finite sets, and positive excessive measures -/

section Transience

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
variable (Q : QMatrix S)

/-- A state `x : S` is **transient** for `Q` if its diagonal occupation time
`Q.resolventENN x x` is finite (`≠ ⊤`). -/
def IsTransientState (x : S) : Prop :=
  Q.resolventENN x x ≠ ⊤

/-- Definitional unfolding of `ProbabilityTheory.QMatrix.IsTransientState`. -/
lemma isTransientState_def (x : S) :
    Q.IsTransientState x ↔ Q.resolventENN x x ≠ ⊤ :=
  Iff.rfl

@[simp, grind =]
lemma isTransientState_iff (x : S) :
    Q.IsTransientState x ↔ Q.resolventENN x x ≠ ⊤ :=
  Iff.rfl

/-- If `y` is a transient state, then `Q.resolventENN x y ≠ ⊤` for every starting state `x`. -/
lemma IsTransientState.resolventENN_ne_top {y : S} (hy : Q.IsTransientState y) (x : S) :
    Q.resolventENN x y ≠ ⊤ := by
  rw [Q.resolventENN_eq_hit_mul_self x y]
  exact ENNReal.mul_ne_top (measure_ne_top _ _) hy

/-- Under `Q.ctmcLaw w`, almost every path that visits a transient state `y` eventually never
visits `y` again: if `Q.IsTransientState y`, then for `Q.ctmcLaw (some x)`-almost every `ω`,
there exists `R : ℝ≥0` such that `ω t ≠ some y` for all `t ≥ R`. -/
theorem ctmcLaw_eventually_ne_of_isTransientState (x : S) {y : S}
    (hy : Q.IsTransientState y) :
    ∀ᵐ ω ∂(Q.ctmcLaw (some x)), ∃ R : ℝ≥0, ∀ t ≥ R, ω t ≠ some y := by
  -- Define `E_N := {ω | ∃ t ≥ N, ω t = some y} = {ω | (ω.shift N).firstHitTime {y} ≠ ⊤}`.
  let E_N (N : ℕ) : Set (CTMCPath S) :=
    {ω : CTMCPath S | (ω.shift (N : ℝ≥0)).firstHitTime {y} ≠ ⊤}
  have hT := CTMCPath.isStoppingTime_firstHitTime (S := S) (measurableSet_singleton y)
  have hfin_m : MeasurableSet {ω : CTMCPath S | ω.firstHitTime {y} ≠ ⊤} :=
    ((measurableSet_singleton (⊤ : WithTop ℝ≥0)).preimage hT.measurable').compl
  have hEN_m : ∀ N : ℕ, MeasurableSet (E_N N) := fun N ↦
    hfin_m.preimage (CTMCPath.measurable_shift (N : ℝ≥0))
  -- For every `N`, `E_N N * G(y, y)` is bounded by the tail integral `∫_N^∞ P_t(x, y) dt`:
  have htail_eq : ∀ N : ℕ,
      Q.ctmcLaw (some x) (E_N N) * Q.resolventENN y y =
        ∫⁻ t in Set.Ioi (N : ℝ), Q.transProbENN t.toNNReal x y := by
    intro N
    -- By the Markov property at deterministic time `N`:
    have hm_markov := Q.ctmcLaw_inter_preimage_shift (some x) (N : ℝ≥0)
      (@MeasurableSet.univ _ (CTMCPath.ctmcFiltration (N : ℝ≥0))) hfin_m
    rw [Set.univ_inter] at hm_markov
    have hlhs : Q.ctmcLaw (some x) (E_N N) * Q.resolventENN y y =
        ∫⁻ ω, Q.ctmcLaw (ω (N : ℝ≥0)) {ω' | ω'.firstHitTime {y} ≠ ⊤} * Q.resolventENN y y
          ∂(Q.ctmcLaw (some x)) := by
      have hm_f : Measurable (fun ω : CTMCPath S ↦
          Q.ctmcLaw (ω (N : ℝ≥0)) {ω' | ω'.firstHitTime {y} ≠ ⊤}) := by
        have hm_opt : Measurable (fun v : Option S ↦
            Q.ctmcLaw v {ω' | ω'.firstHitTime {y} ≠ ⊤}) :=
          Option.measurable_iff.mpr (measurable_of_countable _)
        exact hm_opt.comp (CTMCPath.measurable_eval (N : ℝ≥0))
      change Q.ctmcLaw (some x) (CTMCPath.shift (N : ℝ≥0) ⁻¹'
        {ω : CTMCPath S | ω.firstHitTime {y} ≠ ⊤}) * Q.resolventENN y y = _
      rw [hm_markov, setLIntegral_univ, ← lintegral_mul_const _ hm_f]
    -- Decompose over `ω N = some z` (for `ω N = none`, `{T_y ≠ ⊤}` has measure `0`):
    have hnone0 : Q.ctmcLaw (none : Option S) {ω' : CTMCPath S | ω'.firstHitTime {y} ≠ ⊤} = 0 := by
      rw [Q.ctmcLaw_none, Measure.dirac_apply' _ hfin_m]
      have htop : (CTMCPath.constNone S).firstHitTime {y} = ⊤ := by
        rw [CTMCPath.firstHitTime_def, iInf_eq_top]
        intro t; rw [iInf_eq_top]; rintro ⟨z, _, hz⟩
        simp [CTMCPath.constNone_apply] at hz
      simp [htop]
    have hsum_z :
        (∫⁻ ω, Q.ctmcLaw (ω (N : ℝ≥0)) {ω' | ω'.firstHitTime {y} ≠ ⊤} * Q.resolventENN y y
          ∂(Q.ctmcLaw (some x))) =
        ∑' z : S, Q.transProbENN (N : ℝ≥0) x z * Q.resolventENN z y := by
      classical
      have hfn_eq : (fun ω : CTMCPath S ↦
          Q.ctmcLaw (ω (N : ℝ≥0)) {ω' | ω'.firstHitTime {y} ≠ ⊤} * Q.resolventENN y y) =
          fun ω ↦ ∑' z : S, Set.indicator {ω' | ω' (N : ℝ≥0) = some z}
            (fun _ ↦ Q.resolventENN z y) ω := by
        ext ω
        cases hval : ω (N : ℝ≥0) with
        | none =>
            have h0 : ∀ z : S, Set.indicator {ω' : CTMCPath S | ω' (N : ℝ≥0) = some z}
                (fun _ ↦ Q.resolventENN z y) ω = 0 := fun z ↦
              Set.indicator_of_notMem (by simp [hval]) _
            simp [hnone0, h0]
        | some z₀ =>
            have hite : ∀ z : S, Set.indicator {ω' : CTMCPath S | ω' (N : ℝ≥0) = some z}
                (fun _ ↦ Q.resolventENN z y) ω =
                if z = z₀ then Q.resolventENN z₀ y else 0 := fun z ↦ by
              by_cases hz : z = z₀
              · subst hz
                have hm : ω ∈ {ω' : CTMCPath S | ω' (N : ℝ≥0) = some z} := hval
                rw [Set.indicator_of_mem hm, ite_eq_left rfl]
              · have hm : ω ∉ {ω' : CTMCPath S | ω' (N : ℝ≥0) = some z} := by
                  simp [hval, Ne.symm hz]
                rw [Set.indicator_of_notMem hm, ite_eq_right hz]
            simp_rw [hite, tsum_ite_eq, Q.resolventENN_eq_hit_mul_self z₀ y]
      rw [hfn_eq, lintegral_tsum fun z ↦
        (measurable_const.indicator (measurableSet_eval_some_local (N : ℝ≥0) z)).aemeasurable]
      refine tsum_congr fun z ↦ ?_
      rw [lintegral_indicator (measurableSet_eval_some_local (N : ℝ≥0) z), setLIntegral_const,
        transProbENN_def, mul_comm]
    rw [hlhs, hsum_z]
    -- Now compute `∑' z, P_N(x, z) * ∫_0^∞ P_u(z, y) du = ∫_N^∞ P_t(x, y) dt`:
    simp_rw [Q.resolventENN_def]
    have hm_z : ∀ z : S,
        Measurable (fun u : ℝ ↦ Q.transProbENN (N : ℝ≥0) x z * Q.transProbENN u.toNNReal z y) :=
      fun z ↦ measurable_const.mul (Q.measurable_transProbENN_real z y)
    have hmul_in : ∀ z : S,
        Q.transProbENN (N : ℝ≥0) x z * (∫⁻ u in Set.Ioi (0 : ℝ), Q.transProbENN u.toNNReal z y) =
          ∫⁻ u in Set.Ioi (0 : ℝ), Q.transProbENN (N : ℝ≥0) x z * Q.transProbENN u.toNNReal z y :=
      fun z ↦ (lintegral_const_mul _ (Q.measurable_transProbENN_real z y)).symm
    simp_rw [hmul_in]
    rw [← lintegral_tsum fun z ↦ (hm_z z).aemeasurable]
    have hck :
        (∫⁻ u in Set.Ioi (0 : ℝ),
          ∑' z : S, Q.transProbENN (N : ℝ≥0) x z * Q.transProbENN u.toNNReal z y) =
        ∫⁻ u in Set.Ioi (0 : ℝ), Q.transProbENN (((N : ℝ) + u).toNNReal) x y := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      rw [← Q.transProbENN_add (N : ℝ≥0) u.toNNReal x y]
      have hnn : (N : ℝ≥0) + u.toNNReal = ((N : ℝ) + u).toNNReal := by
        ext
        rw [NNReal.coe_add, Real.coe_toNNReal _ hu.le,
          Real.coe_toNNReal _ (add_nonneg (Nat.cast_nonneg N) hu.le)]
        rfl
      rw [hnn]
    rw [hck]
    have hpre : (fun u : ℝ ↦ (N : ℝ) + u) ⁻¹' Set.Ioi (N : ℝ) = Set.Ioi (0 : ℝ) := by
      ext u; simp
    have hmp : MeasurePreserving (fun u : ℝ ↦ (N : ℝ) + u) volume volume :=
      measurePreserving_add_left volume (N : ℝ)
    have he := hmp.setLIntegral_comp_preimage_emb (Homeomorph.addLeft (N : ℝ)).measurableEmbedding
      (fun t : ℝ ↦ Q.transProbENN t.toNNReal x y) (Set.Ioi (N : ℝ))
    rwa [hpre] at he
  -- As `N → ∞`, `∫_N^∞ P_t(x, y) dt → 0` by dominated convergence since `G(x, y) < ∞`!
  have hGxy_fin : Q.resolventENN x y ≠ ⊤ := hy.resolventENN_ne_top Q x
  have htend0 : Tendsto (fun N : ℕ ↦ ∫⁻ t in Set.Ioi (N : ℝ), Q.transProbENN t.toNNReal x y)
      atTop (𝓝 0) := by
    let ν : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
    have hGxy_int : (∫⁻ u, Q.transProbENN u.toNNReal x y ∂ν) ≠ ⊤ := by
      simpa only [resolventENN_def] using hGxy_fin
    have hrew : ∀ N : ℕ,
        (∫⁻ t in Set.Ioi (N : ℝ), Q.transProbENN t.toNNReal x y) =
          ∫⁻ t, Set.indicator (Set.Ioi (N : ℝ)) (fun u ↦ Q.transProbENN u.toNNReal x y) t ∂ν := by
      intro N
      rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
      have hinter : Set.Ioi (N : ℝ) ∩ Set.Ioi (0 : ℝ) = Set.Ioi (N : ℝ) :=
        Set.inter_eq_left.mpr fun u hu ↦ lt_of_le_of_lt (Nat.cast_nonneg N) hu
      rw [hinter]
    simp_rw [hrew]
    have hzero_lim : (∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂ν) = 0 := lintegral_zero
    rw [← hzero_lim]
    refine tendsto_lintegral_of_dominated_convergence
      (fun u ↦ Q.transProbENN u.toNNReal x y)
      (fun N ↦ (Q.measurable_transProbENN_real x y).indicator measurableSet_Ioi)
      (fun N ↦ .of_forall fun u ↦ Set.indicator_le_self _ _ _)
      hGxy_int ?_
    refine .of_forall fun u ↦ tendsto_const_nhds.congr' ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt u
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    have hnot : u ∉ Set.Ioi (N : ℝ) := not_lt.mpr (hN₀.le.trans (Nat.cast_le.mpr hN))
    exact (Set.indicator_of_notMem hnot _).symm
  -- Since `G(y, y) ∈ (0, ∞)`, dividing gives `Q.ctmcLaw (some x) (E_N N) → 0`:
  have hGyy_pos : Q.resolventENN y y ≠ 0 := (Q.resolventENN_diag_pos y).ne'
  have hGyy_fin : Q.resolventENN y y ≠ ⊤ := hy
  have htend_prob : Tendsto (fun N : ℕ ↦ Q.ctmcLaw (some x) (E_N N)) atTop (𝓝 0) := by
    have hdiv : ∀ N : ℕ, Q.ctmcLaw (some x) (E_N N) =
        (∫⁻ t in Set.Ioi (N : ℝ), Q.transProbENN t.toNNReal x y) / Q.resolventENN y y := by
      intro N
      rw [← htail_eq N, ENNReal.mul_div_cancel_right hGyy_pos hGyy_fin]
    simp_rw [hdiv]
    simpa [ENNReal.zero_div] using ENNReal.Tendsto.div_const htend0 (Or.inr hGyy_pos)
  -- `E_N` is antitone, so `Q.ctmcLaw (some x) (⋂ N, E_N N) = 0`!
  have hanti : Antitone E_N := by
    intro M N hMN ω hωN htopM
    apply hωN
    rw [CTMCPath.firstHitTime_def, iInf_eq_top] at htopM ⊢
    intro s; rw [iInf_eq_top]; rintro ⟨z, hz, hs⟩
    have hshift_eq : ω.shift (N : ℝ≥0) s = ω.shift (M : ℝ≥0) (s + ((N - M : ℕ) : ℝ≥0)) := by
      simp only [CTMCPath.shift_apply]
      congr 1
      have hnat : M + (N - M) = N := Nat.add_sub_of_le hMN
      calc s + (N : ℝ≥0) = s + (((M + (N - M) : ℕ) : ℝ≥0)) := by rw [hnat]
        _ = (s + ((N - M : ℕ) : ℝ≥0)) + (M : ℝ≥0) := by push_cast; ring
    rw [hshift_eq] at hs
    have hm := htopM (s + ((N - M : ℕ) : ℝ≥0))
    rw [iInf_eq_top] at hm
    exact False.elim (WithTop.coe_ne_top (hm ⟨z, hz, hs⟩))
  have hinter_zero : Q.ctmcLaw (some x) (⋂ N : ℕ, E_N N) = 0 := by
    have ht := tendsto_measure_iInter_atTop (μ := Q.ctmcLaw (some x))
      (fun N ↦ (hEN_m N).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    exact tendsto_nhds_unique ht htend_prob
  have hae : ∀ᵐ ω ∂(Q.ctmcLaw (some x)), ω ∉ ⋂ N : ℕ, E_N N := by
    rw [ae_iff]
    have hcompl : {ω : CTMCPath S | ¬ ω ∉ ⋂ N : ℕ, E_N N} = ⋂ N : ℕ, E_N N := by
      ext ω; simp
    rw [hcompl, hinter_zero]
  filter_upwards [hae] with ω hω
  rw [Set.mem_iInter, not_forall] at hω
  obtain ⟨N, hN⟩ := hω
  refine ⟨(N : ℝ≥0), fun t ht hval ↦ hN ?_⟩
  have hsub : ω.shift (N : ℝ≥0) (t - (N : ℝ≥0)) = some y := by
    simpa [CTMCPath.shift_apply, tsub_add_cancel_of_le ht] using hval
  have hle := CTMCPath.firstHitTime_le_of_mem (Set.mem_singleton y) hsub
  exact ne_top_of_le_ne_top WithTop.coe_ne_top hle

/-- If every state in a finite set `F : Finset S` is transient, then `Q.ctmcLaw (some x)`-almost
every sample path is eventually outside `some '' F`. -/
theorem ctmcLaw_eventually_not_mem_finset_of_isTransientState (x : S) (F : Finset S)
    (hF : ∀ y ∈ F, Q.IsTransientState y) :
    ∀ᵐ ω ∂(Q.ctmcLaw (some x)), ∃ R : ℝ≥0, ∀ t ≥ R, ∀ y ∈ F, ω t ≠ some y := by
  classical
  have hall : ∀ y ∈ F, ∀ᵐ ω ∂(Q.ctmcLaw (some x)), ∃ R : ℝ≥0, ∀ t ≥ R, ω t ≠ some y :=
    fun y hy ↦ Q.ctmcLaw_eventually_ne_of_isTransientState x (hF y hy)
  have hae := (Filter.eventually_all_finset F).mpr hall
  filter_upwards [hae] with ω hω
  choose R_of hR_of using hω
  refine ⟨F.attach.sup (fun y ↦ R_of y.1 y.2), fun t ht y hy ↦ ?_⟩
  have hle : R_of y hy ≤ F.attach.sup (fun z ↦ R_of z.1 z.2) :=
    Finset.le_sup (f := fun z : {z // z ∈ F} ↦ R_of z.1 z.2) (Finset.mem_attach F ⟨y, hy⟩)
  exact hR_of y hy t (hle.trans ht)

/-- When every state in `S` is transient (`∀ x, Q.IsTransientState x`), there exists a strictly
positive real weight `π : S → ℝ` (`0 < π y` for all `y : S`) such that
`y ↦ ENNReal.ofReal (π y)` is a `Q`-excessive measure. -/
theorem exists_pos_excessiveMeasure_of_isTransientState
    (htrans : ∀ x : S, Q.IsTransientState x) :
    ∃ π : S → ℝ, (∀ y : S, 0 < π y) ∧ Q.IsExcessiveMeasure (fun y ↦ ENNReal.ofReal (π y)) := by
  obtain ⟨f, hf_inj⟩ := exists_injective_nat S
  classical
  let domBound (x : S) : ℝ≥0∞ :=
    max 1 (∑ z ∈ (Finset.range (f x + 1)).preimage f hf_inj.injOn, Q.resolventENN x z)
  have hdom_ne_top : ∀ x : S, domBound x ≠ ⊤ := by
    intro x
    dsimp only [domBound]
    refine (max_lt ENNReal.one_lt_top ?_).ne
    exact ENNReal.sum_lt_top.mpr fun z _ ↦ ((htrans z).resolventENN_ne_top Q x).lt_top
  have hdom_ge_one : ∀ x : S, 1 ≤ domBound x := fun x ↦ le_max_left _ _
  have hdom_ne_zero : ∀ x : S, domBound x ≠ 0 :=
    fun x ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one (hdom_ge_one x))
  let c (x : S) : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ (f x + 1))⁻¹ / domBound x
  have hc_pos : ∀ x : S, 0 < c x := by
    intro x
    refine ENNReal.div_pos ?_ (hdom_ne_top x)
    exact (ENNReal.inv_pos.mpr (ENNReal.pow_ne_top (a := (2 : ℝ≥0∞)) (by norm_num))).ne'
  let μ (y : S) : ℝ≥0∞ := ∑' x : S, c x * Q.resolventENN x y
  have hμ_pos : ∀ y : S, 0 < μ y := by
    intro y
    refine lt_of_lt_of_le (ENNReal.mul_pos (hc_pos y).ne' (Q.resolventENN_diag_pos y).ne') ?_
    exact le_tsum (fun x ↦ c x * Q.resolventENN x y) y
  have hμ_lt_top : ∀ y : S, μ y < ⊤ := by
    intro y
    let F_low : Finset S := (Finset.range (f y)).preimage f hf_inj.injOn
    have hsplit : μ y = (∑ x ∈ F_low, c x * Q.resolventENN x y) +
        ∑' x : S, if x ∈ F_low then 0 else c x * Q.resolventENN x y := by
      have hfin_sum : (∑' x : S, if x ∈ F_low then c x * Q.resolventENN x y else 0) =
          ∑ x ∈ F_low, c x * Q.resolventENN x y := by
        calc (∑' x : S, if x ∈ F_low then c x * Q.resolventENN x y else 0)
            = ∑ x ∈ F_low, if x ∈ F_low then c x * Q.resolventENN x y else 0 :=
              tsum_eq_sum fun x hx ↦ ite_eq_right hx
          _ = ∑ x ∈ F_low, c x * Q.resolventENN x y :=
              Finset.sum_congr rfl fun x hx ↦ ite_eq_left hx
      calc μ y
          = ∑' x : S, ((if x ∈ F_low then c x * Q.resolventENN x y else 0) +
              (if x ∈ F_low then 0 else c x * Q.resolventENN x y)) := by
            refine tsum_congr fun x ↦ ?_
            by_cases hx : x ∈ F_low <;> simp [hx]
        _ = (∑' x : S, if x ∈ F_low then c x * Q.resolventENN x y else 0) +
            (∑' x : S, if x ∈ F_low then 0 else c x * Q.resolventENN x y) := tsum_add
        _ = (∑ x ∈ F_low, c x * Q.resolventENN x y) +
            ∑' x : S, if x ∈ F_low then 0 else c x * Q.resolventENN x y := by rw [hfin_sum]
    rw [hsplit]
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun x _ ↦ ?_, ?_⟩
    · refine ENNReal.mul_lt_top ?_ ((htrans y).resolventENN_ne_top Q x).lt_top
      exact lt_of_le_of_lt (ENNReal.div_le_of_le_mul (by
        calc ((2 : ℝ≥0∞) ^ (f x + 1))⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (one_le_pow₀ (by norm_num))
          _ ≤ 1 * domBound x := by simpa using hdom_ge_one x)) ENNReal.one_lt_top
    · have hterm_le : ∀ x : S,
          (if x ∈ F_low then 0 else c x * Q.resolventENN x y) ≤
            ((2 : ℝ≥0∞) ^ (f x + 1))⁻¹ := by
        intro x
        by_cases hx : x ∈ F_low
        · simp [hx]
        · rw [ite_eq_right hx]
          have hfy : f y < f x + 1 := by
            have hnot : ¬ f x < f y := by
              simpa [F_low, Finset.mem_preimage, Finset.mem_range] using hx
            omega
          have hy_mem : y ∈ (Finset.range (f x + 1)).preimage f hf_inj.injOn := by
            simp [Finset.mem_preimage, Finset.mem_range, hfy]
          have hG_le : Q.resolventENN x y ≤ domBound x :=
            (Finset.single_le_sum (fun _ _ ↦ zero_le) hy_mem).trans (le_max_right _ _)
          dsimp only [c]
          calc (((2 : ℝ≥0∞) ^ (f x + 1))⁻¹ / domBound x) * Q.resolventENN x y
              ≤ (((2 : ℝ≥0∞) ^ (f x + 1))⁻¹ / domBound x) * domBound x :=
                mul_le_mul_right hG_le _
            _ = ((2 : ℝ≥0∞) ^ (f x + 1))⁻¹ :=
                ENNReal.div_mul_cancel (hdom_ne_zero x) (hdom_ne_top x)
      refine lt_of_le_of_lt (tsum_le_tsum hterm_le) ?_
      have hinj_sum : (∑' x : S, ((2 : ℝ≥0∞) ^ (f x + 1))⁻¹) ≤
          ∑' n : ℕ, ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ :=
        tsum_comp_le_tsum_of_injective hf_inj (fun n ↦ ((2 : ℝ≥0∞) ^ (n + 1))⁻¹)
      refine lt_of_le_of_lt hinj_sum ?_
      have hgeom : (∑' n : ℕ, ((2 : ℝ≥0∞) ^ (n + 1))⁻¹) =
          (2 : ℝ≥0∞)⁻¹ * ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ n := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        rw [pow_succ', ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          ENNReal.inv_pow]
      rw [hgeom, ENNReal.tsum_geometric]
      have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
        have h2 : (1 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ :=
          (ENNReal.inv_two_add_inv_two).symm
        rw [h2, ENNReal.add_sub_cancel_right (by norm_num)]
      rw [hsub, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      exact ENNReal.one_lt_top
  have hμ_exc : Q.IsExcessiveMeasure μ := by
    intro t y
    have hfun : (fun z : S ↦ μ z * Q.transProbENN t z y) =
        fun z ↦ ∑' x : S, (c x * Q.resolventENN x z) * Q.transProbENN t z y := by
      funext z
      exact ENNReal.tsum_mul_right.symm
    rw [hfun, tsum_comm]
    refine tsum_le_tsum fun x ↦ ?_
    have hmul : (fun z : S ↦ (c x * Q.resolventENN x z) * Q.transProbENN t z y) =
        fun z ↦ c x * (Q.resolventENN x z * Q.transProbENN t z y) := by
      funext z; ring
    rw [hmul, ENNReal.tsum_mul_left]
    exact mul_le_mul_right (Q.isExcessiveMeasure_resolvent_row x t y) (c x)
  refine ⟨fun y ↦ (μ y).toReal, fun y ↦ ENNReal.toReal_pos (hμ_pos y).ne' (hμ_lt_top y).ne, ?_⟩
  have hofReal : (fun y : S ↦ ENNReal.ofReal ((μ y).toReal)) = μ := by
    funext y
    exact ENNReal.ofReal_toReal (hμ_lt_top y).ne
  rwa [hofReal]

end Transience

/-! ### Skip-free downward and upward chains on integer-embedded state spaces -/

section SkipFree

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
variable (Q : QMatrix S)

/-- A `Q`-matrix on a state space `S` equipped with an injective integer coordinate `ι : S → ℤ`
whose range `Set.range ι` is order-convex (`OrdConnected`) is **skip-free downward** if:
1. Downward jumps of size `≥ 2` have rate `0`: `ι y ≤ ι x - 2 → Q x y = 0`.
2. Nearest-neighbor downward steps have positive rate whenever `ι x - 1 ∈ Set.range ι`:
   `ι y = ι x - 1 → 0 < Q x y`. -/
def IsSkipFreeDownward (ι : S → ℤ) : Prop :=
  Function.Injective ι ∧ (Set.range ι).OrdConnected ∧
    (∀ x y : S, ι y ≤ ι x - 2 → Q x y = 0) ∧
    (∀ x y : S, ι y = ι x - 1 → 0 < Q x y)

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Definitional unfolding of `ProbabilityTheory.QMatrix.IsSkipFreeDownward`. -/
lemma isSkipFreeDownward_def (ι : S → ℤ) :
    Q.IsSkipFreeDownward ι ↔
      Function.Injective ι ∧ (Set.range ι).OrdConnected ∧
        (∀ x y : S, ι y ≤ ι x - 2 → Q x y = 0) ∧
        (∀ x y : S, ι y = ι x - 1 → 0 < Q x y) :=
  Iff.rfl

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
@[simp, grind =]
lemma isSkipFreeDownward_iff (ι : S → ℤ) :
    Q.IsSkipFreeDownward ι ↔
      Function.Injective ι ∧ (Set.range ι).OrdConnected ∧
        (∀ x y : S, ι y ≤ ι x - 2 → Q x y = 0) ∧
        (∀ x y : S, ι y = ι x - 1 → 0 < Q x y) :=
  Iff.rfl

/-- A `Q`-matrix on `(S, ι)` is **skip-free upward** if `Q` is skip-free downward with respect to
`-ι`: upward jumps of size `≥ 2` have rate `0`, and nearest-neighbor upward steps have positive
rate. -/
def IsSkipFreeUpward (ι : S → ℤ) : Prop :=
  Q.IsSkipFreeDownward (fun x ↦ -ι x)

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Definitional unfolding of `ProbabilityTheory.QMatrix.IsSkipFreeUpward`. -/
lemma isSkipFreeUpward_def (ι : S → ℤ) :
    Q.IsSkipFreeUpward ι ↔ Q.IsSkipFreeDownward (fun x ↦ -ι x) :=
  Iff.rfl

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
@[simp, grind =]
lemma isSkipFreeUpward_iff (ι : S → ℤ) :
    Q.IsSkipFreeUpward ι ↔
      Function.Injective (fun x : S ↦ -ι x) ∧ (Set.range (fun x : S ↦ -ι x)).OrdConnected ∧
        (∀ x y : S, -ι y ≤ -ι x - 2 → Q x y = 0) ∧
        (∀ x y : S, -ι y = -ι x - 1 → 0 < Q x y) := by
  simp [IsSkipFreeUpward]

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Time-reversal duality swaps skip-free downward and skip-free upward chains. -/
lemma dual_isSkipFreeUpward_of_isSkipFreeDownward {ι : S → ℤ}
    (hsf : Q.IsSkipFreeDownward ι) {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    (hsum : ∀ y, Summable (fun x ↦ π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x))
    (hsub : ∀ y, (∑' x, π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x) ≤ -(π y * Q y y)) :
    (Q.dual π hπ hsum hsub).IsSkipFreeUpward ι := by
  rcases hsf with ⟨hinj, hord, hzero, hpos⟩
  refine ⟨fun x y hxy ↦ hinj (neg_inj.mp hxy), ?_, ?_, ?_⟩
  · refine ⟨fun a ⟨x, hx⟩ b ⟨y, hy⟩ z hz ↦ ?_⟩
    have hz1 : -ι x ≤ z := by simpa [← hx] using hz.1
    have hz2 : z ≤ -ι y := by simpa [← hy] using hz.2
    have hz' : -z ∈ Set.Icc (ι y) (ι x) := ⟨by omega, by omega⟩
    obtain ⟨w, hw⟩ := hord.out (Set.mem_range_self y) (Set.mem_range_self x) hz'
    exact ⟨w, by dsimp; omega⟩
  · intro x y hle
    dsimp at hle
    rw [Q.dual_apply]
    have hxy : ι x ≤ ι y - 2 := by omega
    rw [hzero y x hxy, mul_zero, zero_div]
  · intro x y heq
    dsimp at heq
    rw [Q.dual_apply]
    have hxy : ι x = ι y - 1 := by omega
    exact div_pos (mul_pos (hπ y) (hpos y x hxy)) (hπ x)

/-- Under a skip-free downward `Q`-matrix, the embedded jump chain `Q.jumpSeqLaw (some b)` almost
surely makes downward steps of size at most `1`: for all `n` and `u, v : S`, if `(h n).2 = some u`
and `(h (n + 1)).2 = some v`, then `ι u - 1 ≤ ι v`. -/
private lemma jumpSeqLaw_ae_step_downward_le_one {ι : S → ℤ}
    (hzero : ∀ x y : S, ι y ≤ ι x - 2 → Q x y = 0) (b : S) :
    ∀ᵐ h ∂(Q.jumpSeqLaw (some b)), ∀ (n : ℕ) (u v : S),
      (h n).2 = some u → (h (n + 1)).2 = some v → ι u - 1 ≤ ι v := by
  rw [ae_all_iff]; intro n
  rw [ae_all_iff]; intro u
  rw [ae_all_iff]; intro v
  by_cases huv : ι u - 1 ≤ ι v
  · exact .of_forall fun _ _ _ ↦ huv
  · have hle2 : ι v ≤ ι u - 2 := by omega
    have hne_uv : u ≠ v := fun heq ↦ by subst heq; omega
    have hq0 : Q u v = 0 := hzero u v hle2
    have hsing : ∀ w : S, MeasurableSet ({some w} : Set (Option S)) := fun w ↦ by
      simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
        (measurableSet_singleton w)
    have hm_pair : Measurable (fun h : ℕ → ℝ≥0∞ × Option S ↦ (h n, h (n + 1))) :=
      (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
    have hA : MeasurableSet ((Set.univ : Set ℝ≥0∞) ×ˢ ({some u} : Set (Option S))) :=
      MeasurableSet.univ.prod (hsing u)
    have hC : MeasurableSet ((Set.univ : Set ℝ≥0∞) ×ˢ ({some v} : Set (Option S))) :=
      MeasurableSet.univ.prod (hsing v)
    have hprob0 : Q.jumpSeqLaw (some b)
        {h | (h n).2 = some u ∧ (h (n + 1)).2 = some v} = 0 := by
      have hpre : {h : ℕ → ℝ≥0∞ × Option S | (h n).2 = some u ∧ (h (n + 1)).2 = some v} =
          (fun h ↦ (h n, h (n + 1))) ⁻¹'
            (((Set.univ : Set ℝ≥0∞) ×ˢ {some u}) ×ˢ ((Set.univ : Set ℝ≥0∞) ×ˢ {some v})) := by
        ext h; simp
      rw [hpre, ← Measure.map_apply hm_pair (hA.prod hC),
        jumpSeqLaw_def, markovChainLaw_map_pair_succ (Measure.dirac (0, some b)) Q.jumpHoldKernel n,
        Measure.compProd_apply_prod hA hC]
      refine setLIntegral_eq_zero hA fun p hp ↦ ?_
      have hp2 : p.2 = some u := by simpa using hp.2
      rw [Q.jumpHoldKernel_apply, hp2, Measure.prod_prod, measure_univ, one_mul]
      classical
      rw [Q.jumpStateMeasure_singleton_some u v]
      by_cases hrate0 : Q.totalRate u = 0
      · rw [ite_eq_left hrate0, ite_eq_right hne_uv]; rfl
      · rw [ite_eq_right hrate0]
        simp [Set.indicator_of_mem (Set.mem_compl_singleton_iff.mpr hne_uv.symm), hq0]
    rw [ae_iff]
    have hset : {h : ℕ → ℝ≥0∞ × Option S |
        ¬ ((h n).2 = some u → (h (n + 1)).2 = some v → ι u - 1 ≤ ι v)} =
        {h | (h n).2 = some u ∧ (h (n + 1)).2 = some v} := by
      ext h; simp [huv]
    rw [hset, hprob0]

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Sample-path intermediate-value theorem for skip-free downward trajectories: if `h 0 = (0, b)`,
every holding time is positive, and every step decreases `ι` by at most `1`, then whenever
`jumpSeqToPath h` visits `y` with `ι y ≤ ι z ≤ ι b`, it visits `z` at some earlier-or-equal time
(`firstHitTime {z} ≤ firstHitTime {y}`). -/
private lemma firstHitTime_le_of_skipFreeDownward_seq {ι : S → ℤ}
    (hinj : Function.Injective ι)
    {b z y : S} (hbz : ι z ≤ ι b) (hzy : ι y ≤ ι z)
    {h : ℕ → ℝ≥0∞ × Option S} (h0 : h 0 = (0, some b))
    (hpos : ∀ j : ℕ, 0 < (h (j + 1)).1)
    (hstep : ∀ (n : ℕ) (u v : S), (h n).2 = some u → (h (n + 1)).2 = some v → ι u - 1 ≤ ι v) :
    (jumpSeqToPath h).firstHitTime {z} ≤ (jumpSeqToPath h).firstHitTime {y} := by
  conv_rhs => rw [CTMCPath.firstHitTime_def]
  refine le_iInf₂ fun t ⟨y', hy', hty⟩ ↦ ?_
  rw [Set.mem_singleton_iff] at hy'
  rw [hy'] at hty
  obtain ⟨n, hJn_le, _, hnone, hhn⟩ := jumpSeqToPath_eq_some_iff.mp hty
  have hsome_le : ∀ k ≤ n, ∃ u : S, (h k).2 = some u := by
    intro k hk
    cases hval : (h k).2 with
    | none => exact absurd hval (hnone k hk)
    | some u => exact ⟨u, rfl⟩
  have hex_m : ∃ m ≤ n, (h m).2 = some z := by
    suffices ∀ k ≤ n, ∀ u_k : S, (h k).2 = some u_k → ι u_k ≤ ι z →
        ∃ m ≤ k, (h m).2 = some z from this n le_rfl y hhn hzy
    intro k
    induction k with
    | zero =>
        intro _ u₀ hu₀ hle
        have hub : u₀ = b := by rw [h0] at hu₀; exact Option.some.inj hu₀.symm
        subst hub
        have heq : z = u₀ := hinj (le_antisymm hbz hle)
        subst heq
        exact ⟨0, le_rfl, hu₀⟩
    | succ k ih =>
        intro hkn u_succ hu_succ hle
        obtain ⟨u_k, hu_k⟩ := hsome_le k (Nat.le_of_succ_le hkn)
        rcases le_or_gt (ι u_k) (ι z) with hle_k | hgt_k
        · obtain ⟨m, hmk, hm⟩ := ih (Nat.le_of_succ_le hkn) u_k hu_k hle_k
          exact ⟨m, hmk.trans (Nat.le_succ k), hm⟩
        · have hstep_k := hstep k u_k u_succ hu_k hu_succ
          have heq_ι : ι u_succ = ι z := by omega
          have heq : u_succ = z := hinj heq_ι
          subst heq
          exact ⟨k + 1, le_rfl, hu_succ⟩
  obtain ⟨m, hmn, hm_z⟩ := hex_m
  by_cases hmn_eq : m = n
  · subst hmn_eq
    have hyz : y = z := Option.some.inj (hhn.symm.trans hm_z)
    rw [hyz] at hty
    exact CTMCPath.firstHitTime_le_of_mem (Set.mem_singleton z) hty
  · have hm_lt_n : m + 1 ≤ n := by omega
    have hJm1_le_t : jumpSeqJumpTime h (m + 1) ≤ (t : ℝ≥0∞) :=
      (jumpSeqJumpTime_mono h hm_lt_n).trans hJn_le
    have hJm_le_t : jumpSeqJumpTime h m ≤ (t : ℝ≥0∞) :=
      (jumpSeqJumpTime_mono h (Nat.le_succ m)).trans hJm1_le_t
    have hJm_ne_top : jumpSeqJumpTime h m ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top hJm_le_t
    set s : ℝ≥0 := (jumpSeqJumpTime h m).toNNReal
    have hs_coe : (s : ℝ≥0∞) = jumpSeqJumpTime h m := ENNReal.coe_toNNReal hJm_ne_top
    have hs_le_t : s ≤ t := ENNReal.coe_le_coe.mp (hs_coe.symm ▸ hJm_le_t)
    have hs_lt_Jm1 : (s : ℝ≥0∞) < jumpSeqJumpTime h (m + 1) := by
      rw [hs_coe, jumpSeqJumpTime_succ]
      exact ENNReal.lt_add_right hJm_ne_top (hpos m).ne'
    have hval_s : jumpSeqToPath h s = some z :=
      jumpSeqToPath_eq_of_lt (le_of_eq hs_coe.symm) hs_lt_Jm1
        (fun k hk ↦ hnone k (hk.trans hmn)) |>.trans hm_z
    exact (CTMCPath.firstHitTime_le_of_mem (Set.mem_singleton z) hval_s).trans
      (WithTop.coe_le_coe.mpr hs_le_t)

/-- Under a skip-free downward `Q`-matrix, starting at `b`, almost surely `firstHitTime {z} ≤
firstHitTime {y}` whenever `ι y ≤ ι z ≤ ι b`. -/
lemma ctmcLaw_ae_firstHitTime_le_of_skipFreeDownward {ι : S → ℤ}
    (hsf : Q.IsSkipFreeDownward ι) {b z y : S} (hbz : ι z ≤ ι b) (hzy : ι y ≤ ι z) :
    ∀ᵐ ω ∂(Q.ctmcLaw (some b)), ω.firstHitTime {z} ≤ ω.firstHitTime {y} := by
  have hTz := CTMCPath.isStoppingTime_firstHitTime (S := S) (measurableSet_singleton z)
  have hTy := CTMCPath.isStoppingTime_firstHitTime (S := S) (measurableSet_singleton y)
  have hm_le : MeasurableSet {ω : CTMCPath S | ω.firstHitTime {z} ≤ ω.firstHitTime {y}} :=
    measurableSet_le hTz.measurable' hTy.measurable'
  rw [ctmcLaw_def, ae_map_iff (measurable_jumpSeqToPath (S := S)).aemeasurable hm_le]
  filter_upwards [Q.ctmcLaw_jumpSeq_ae_eval_zero (some b),
    Q.ctmcLaw_jumpSeq_ae_hold_pos (some b),
    Q.jumpSeqLaw_ae_step_downward_le_one hsf.2.2.1 b] with h h0 hpos hstep
  exact firstHitTime_le_of_skipFreeDownward_seq hsf.1 hbz hzy h0 hpos hstep

/-- **Multiplicativity of downward first-passage probabilities** for a skip-free downward CTMC:
if `ι y ≤ ι z ≤ ι b`, then
`Q.ctmcLaw (some b) {ω | ω.firstHitTime {y} ≠ ⊤} =
  Q.ctmcLaw (some b) {ω | ω.firstHitTime {z} ≠ ⊤} *
  Q.ctmcLaw (some z) {ω | ω.firstHitTime {y} ≠ ⊤}`. -/
theorem ctmcLaw_firstHitTime_eq_mul_of_skipFreeDownward {ι : S → ℤ}
    (hsf : Q.IsSkipFreeDownward ι) {b z y : S} (hbz : ι z ≤ ι b) (hzy : ι y ≤ ι z) :
    Q.ctmcLaw (some b) {ω : CTMCPath S | ω.firstHitTime {y} ≠ ⊤} =
      Q.ctmcLaw (some b) {ω : CTMCPath S | ω.firstHitTime {z} ≠ ⊤} *
        Q.ctmcLaw (some z) {ω : CTMCPath S | ω.firstHitTime {y} ≠ ⊤} := by
  have hTy := CTMCPath.isStoppingTime_firstHitTime (S := S) (measurableSet_singleton y)
  have hm_By : MeasurableSet {ω : CTMCPath S | ω.firstHitTime {y} ≠ ⊤} :=
    ((measurableSet_singleton (⊤ : WithTop ℝ≥0)).preimage hTy.measurable').compl
  have hsm := Q.ctmcLaw_strongMarkov_firstHitTime_singleton (some b) z MeasurableSet.univ hm_By
  rw [Set.univ_inter] at hsm
  rw [← hsm]
  refine measure_congr ?_
  filter_upwards [Q.ctmcLaw_ae_firstHitTime_le_of_skipFreeDownward hsf hbz hzy] with ω hle
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · intro hTy_ne
    have hTz_ne : ω.firstHitTime {z} ≠ ⊤ :=
      ne_top_of_le_ne_top hTy_ne hle
    refine ⟨hTz_ne, ?_⟩
    obtain ⟨r_z, hr_z⟩ := WithTop.ne_top_iff_exists.mp hTz_ne
    obtain ⟨r_y, hr_y⟩ := WithTop.ne_top_iff_exists.mp hTy_ne
    have hrz_le_ry : r_z ≤ r_y := WithTop.coe_le_coe.mp (hr_z ▸ hr_y ▸ hle)
    obtain ⟨y', hy', heval_y⟩ := CTMCPath.eval_firstHitTime_mem (lt_top_iff_ne_top.mpr hTy_ne)
    rw [Set.mem_singleton_iff] at hy'
    have huntop_z : (ω.firstHitTime {z}).untopD 0 = r_z := by rw [← hr_z, WithTop.untopD_coe]
    have huntop_y : (ω.firstHitTime {y}).untopD 0 = r_y := by rw [← hr_y, WithTop.untopD_coe]
    rw [huntop_y, hy'] at heval_y
    rw [huntop_z]
    have hsh : (ω.shift r_z) (r_y - r_z) = some y := by
      simpa [CTMCPath.shift_apply, tsub_add_cancel_of_le hrz_le_ry] using heval_y
    exact ne_top_of_le_ne_top WithTop.coe_ne_top
      (CTMCPath.firstHitTime_le_of_mem (Set.mem_singleton y) hsh)
  · rintro ⟨hTz_ne, hsh_ne⟩
    obtain ⟨r_z, hr_z⟩ := WithTop.ne_top_iff_exists.mp hTz_ne
    have huntop_z : (ω.firstHitTime {z}).untopD 0 = r_z := by rw [← hr_z, WithTop.untopD_coe]
    rw [huntop_z] at hsh_ne
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hsh_ne
    obtain ⟨y', hy', heval_s⟩ :=
      CTMCPath.eval_firstHitTime_mem (lt_top_iff_ne_top.mpr hsh_ne)
    rw [Set.mem_singleton_iff] at hy'
    have huntop_s : ((ω.shift r_z).firstHitTime {y}).untopD 0 = s := by
      rw [← hs, WithTop.untopD_coe]
    rw [huntop_s, CTMCPath.shift_apply, hy'] at heval_s
    exact ne_top_of_le_ne_top WithTop.coe_ne_top
      (CTMCPath.firstHitTime_le_of_mem (Set.mem_singleton y) heval_s)

/-- **Multiplicativity of upward first-passage probabilities** for a skip-free upward CTMC:
if `ι b ≤ ι z ≤ ι y`, then
`Q.ctmcLaw (some b) {ω | ω.firstHitTime {y} ≠ ⊤} =
  Q.ctmcLaw (some b) {ω | ω.firstHitTime {z} ≠ ⊤} *
  Q.ctmcLaw (some z) {ω | ω.firstHitTime {y} ≠ ⊤}`. -/
theorem ctmcLaw_firstHitTime_eq_mul_of_skipFreeUpward {ι : S → ℤ}
    (hsf : Q.IsSkipFreeUpward ι) {b z y : S} (hbz : ι b ≤ ι z) (hzy : ι z ≤ ι y) :
    Q.ctmcLaw (some b) {ω : CTMCPath S | ω.firstHitTime {y} ≠ ⊤} =
      Q.ctmcLaw (some b) {ω : CTMCPath S | ω.firstHitTime {z} ≠ ⊤} *
        Q.ctmcLaw (some z) {ω : CTMCPath S | ω.firstHitTime {y} ≠ ⊤} :=
  Q.ctmcLaw_firstHitTime_eq_mul_of_skipFreeDownward hsf (neg_le_neg hbz) (neg_le_neg hzy)

/-- Nearest-neighbor one-step hitting probability is strictly positive when `Q x y > 0`
(`x ≠ y`). -/
private lemma ctmcLaw_firstHitTime_pos_of_rate_pos {x y : S} (hxy : x ≠ y) (hq : 0 < Q x y) :
    0 < Q.ctmcLaw (some x) {ω : CTMCPath S | ω.firstHitTime {y} ≠ ⊤} := by
  have hstep_le : Q.transProbStep 1 1 x y ≤
      Q.ctmcLaw (some x) {ω : CTMCPath S | ω.firstHitTime {y} ≠ ⊤} := by
    refine (Q.transProbStep_le_transProbENN 1 1 x y).trans ?_
    rw [transProbENN_def]
    refine measure_mono fun ω hω ↦ ?_
    exact ne_top_of_le_ne_top WithTop.coe_ne_top
      (CTMCPath.firstHitTime_le_of_mem (Set.mem_singleton y) hω)
  refine lt_of_lt_of_le ?_ hstep_le
  classical
  rw [Q.transProbStep_succ, ite_eq_right hxy, zero_add]
  have hge_int : ∫⁻ u in Set.Ioo (0 : ℝ) (1 : ℝ≥0),
      ENNReal.ofReal (Real.exp (-Q.totalRate x * 1)) *
        (ENNReal.ofReal (Q x y) *
          ENNReal.ofReal (Real.exp (-Q.totalRate y * 1))) ≤
      ∫⁻ u in Set.Ioo (0 : ℝ) (1 : ℝ≥0),
        ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
          ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
            (ENNReal.ofReal (Q x z) * Q.transProbStep 0 (1 - u.toNNReal) z y) := by
    refine setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun u hu ↦ ?_)
    have hexp_x : ENNReal.ofReal (Real.exp (-Q.totalRate x * 1)) ≤
        ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) := by
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hnn := Q.totalRate_nonneg x
      have hu1 : u < 1 := hu.2
      nlinarith
    refine mul_le_mul' hexp_x ?_
    refine le_trans ?_ (le_tsum (fun z ↦ @ite _ (z = x) (Classical.propDecidable _) 0
      (ENNReal.ofReal (Q x z) * Q.transProbStep 0 (1 - u.toNNReal) z y)) y)
    rw [ite_eq_right hxy.symm, Q.transProbStep_zero_self]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _
    have hnn_y := Q.totalRate_nonneg y
    have hsub_le : (((1 : ℝ≥0) - u.toNNReal : ℝ≥0) : ℝ) ≤ 1 := by
      exact_mod_cast tsub_le_self
    nlinarith
  refine lt_of_lt_of_le ?_ hge_int
  rw [setLIntegral_const, Real.volume_Ioo, NNReal.coe_one, sub_zero, ENNReal.ofReal_one, mul_one]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hq).ne'
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne').ne'

/-- Under a skip-free downward `Q`-matrix, `P_x(T_y ≠ ⊤) > 0` for all `x, y : S` with
`ι y ≤ ι x`. -/
lemma ctmcLaw_firstHitTime_pos_of_skipFreeDownward {ι : S → ℤ}
    (hsf : Q.IsSkipFreeDownward ι) {x y : S} (hyx : ι y ≤ ι x) :
    0 < Q.ctmcLaw (some x) {ω : CTMCPath S | ω.firstHitTime {y} ≠ ⊤} := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ι x - ι y = (k : ℤ) :=
    Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hyx)
  induction k generalizing x with
  | zero =>
      have heq : x = y := hsf.1 (by omega)
      subst heq
      have h0_sub : {ω : CTMCPath S | ω 0 = some x} ⊆
          {ω : CTMCPath S | ω.firstHitTime {x} ≠ ⊤} := fun ω h0 ↦
        ne_top_of_le_ne_top WithTop.coe_ne_top
          (CTMCPath.firstHitTime_le_of_mem (Set.mem_singleton x) h0)
      refine lt_of_lt_of_le ?_ (measure_mono h0_sub)
      rw [Q.ctmcLaw_eval_zero_eq_one]
      exact zero_lt_one
  | succ k ih =>
      have hmem_range : ι x - 1 ∈ Set.range ι :=
        hsf.2.1.out (Set.mem_range_self y) (Set.mem_range_self x) ⟨by omega, by omega⟩
      obtain ⟨z, hz⟩ := hmem_range
      have hxz : ι z ≤ ι x := by omega
      have hzy : ι y ≤ ι z := by omega
      rw [Q.ctmcLaw_firstHitTime_eq_mul_of_skipFreeDownward hsf hxz hzy]
      have hne_xz : x ≠ z := fun h ↦ by subst h; omega
      have hq_xz : 0 < Q x z := hsf.2.2.2 x z hz
      exact ENNReal.mul_pos (Q.ctmcLaw_firstHitTime_pos_of_rate_pos hne_xz hq_xz).ne'
        (ih hzy (by omega)).ne'

/-- Under a skip-free downward `Q`-matrix, `0 < Q.resolventENN x y` whenever `ι y ≤ ι x`. -/
theorem resolventENN_pos_of_skipFreeDownward {ι : S → ℤ}
    (hsf : Q.IsSkipFreeDownward ι) {x y : S} (hyx : ι y ≤ ι x) :
    0 < Q.resolventENN x y := by
  rw [Q.resolventENN_eq_hit_mul_self x y]
  exact ENNReal.mul_pos (Q.ctmcLaw_firstHitTime_pos_of_skipFreeDownward hsf hyx).ne'
    (Q.resolventENN_diag_pos y).ne'

/-- Under a skip-free upward `Q`-matrix, `0 < Q.resolventENN x y` whenever `ι x ≤ ι y`. -/
theorem resolventENN_pos_of_skipFreeUpward {ι : S → ℤ}
    (hsf : Q.IsSkipFreeUpward ι) {x y : S} (hxy : ι x ≤ ι y) :
    0 < Q.resolventENN x y :=
  Q.resolventENN_pos_of_skipFreeDownward hsf (neg_le_neg hxy)

end SkipFree

end ProbabilityTheory.QMatrix
