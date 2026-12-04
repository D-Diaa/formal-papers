/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.CountableMarkovProperty

/-!
# Strong Markov Property for Countable-State CTMCs

This module upgrades the deterministic-time Markov property from
`PaperLib.Probability.MarkovProcess.CountableMarkovProperty` to arbitrary
`ProbabilityTheory.CTMCPath.ctmcFiltration`-stopping times via dyadic right-approximation and
right-local constancy of sample paths.

## Main declarations

* `ProbabilityTheory.QMatrix.measurable_eval_at_stoppingTime`: measurability of `ω ↦ ω (T ω)` at
  any `CTMCPath.ctmcFiltration`-stopping time `T`.
* `ProbabilityTheory.QMatrix.ctmcLaw_strongMarkov_inter_preimage_shift`: strong Markov property
  for any `CTMCPath.ctmcFiltration`-stopping time `T` and any `A ∈ hT.measurableSpace`.
* `ProbabilityTheory.QMatrix.ctmcLaw_strongMarkov_firstHitTime_singleton`: specialization to the
  first hitting time `firstHitTime {y}` of a single state `y : S`.
-/

public section

open MeasureTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.QMatrix

section StrongMarkov

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
variable (Q : QMatrix S)

private lemma measurable_option_fn {β : Type*} [MeasurableSpace β] (f : Option S → β) :
    Measurable f := by
  intro U _
  have heq : f ⁻¹' U = ⋃ y ∈ f ⁻¹' U, {y} := by ext y; simp
  rw [heq]
  refine MeasurableSet.biUnion (Set.to_countable _) fun y _ ↦ ?_
  cases y with
  | none => exact Option.measurableSet_none
  | some x =>
      simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
        (measurableSet_singleton x)

private lemma measurableSet_option_all (U : Set (Option S)) : MeasurableSet U := by
  have heq : U = ⋃ y ∈ U, {y} := by ext y; simp
  rw [heq]
  refine MeasurableSet.biUnion (Set.to_countable U) fun y _ ↦ ?_
  cases y with
  | none => exact Option.measurableSet_none
  | some x =>
      simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
        (measurableSet_singleton x)

omit [Countable S] [MeasurableSingletonClass S] in
private lemma measurable_untopD_comp {T : CTMCPath S → WithTop ℝ≥0} (hT_m : Measurable T) :
    Measurable (fun ω : CTMCPath S ↦ (T ω).untopD 0) := by
  have hT_nn : Measurable (fun x : WithTop ℝ≥0 ↦ x.untopD 0) := by
    refine measurable_of_Iic fun r ↦ ?_
    have heq : (fun x : WithTop ℝ≥0 ↦ x.untopD 0) ⁻¹' Set.Iic r =
        Set.Iic (r : WithTop ℝ≥0) ∪ {⊤} := by
      ext x
      cases x with
      | top => simp
      | coe t =>
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff,
            WithTop.untopD_coe, WithTop.coe_le_coe, WithTop.coe_ne_top, or_false]
    rw [heq]
    exact measurableSet_Iic.union (measurableSet_singleton ⊤)
  exact hT_nn.comp hT_m

/-- Stopping-time evaluation `ω ↦ ω ((T ω).untopD 0)` (set to `none` when `T ω = ⊤`) is measurable
on `CTMCPath S` for any `CTMCPath.ctmcFiltration`-stopping time `T`. -/
lemma measurable_eval_at_stoppingTime
    {T : CTMCPath S → WithTop ℝ≥0} (hT : IsStoppingTime (CTMCPath.ctmcFiltration (S := S)) T) :
    Measurable (fun ω : CTMCPath S ↦ if T ω ≠ ⊤ then ω ((T ω).untopD 0) else none) := by
  let approx (n : ℕ) (ω : CTMCPath S) : Option S :=
    if T ω ≠ ⊤ then
      ω (((Nat.floor ((T ω).untopD 0 * (2 : ℝ≥0) ^ n) + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n)
    else none
  have happrox_m : ∀ n : ℕ, Measurable (approx n) := by
    intro n U _
    have hsplit : approx n ⁻¹' U =
        ({ω | T ω = ⊤} ∩ {ω | (none : Option S) ∈ U}) ∪
          ⋃ k : ℕ, ({ω | T ω ≠ ⊤ ∧ Nat.floor ((T ω).untopD 0 * (2 : ℝ≥0) ^ n) = k} ∩
            {ω | ω (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) ∈ U}) := by
      ext ω
      simp only [Set.mem_preimage, approx, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iUnion]
      by_cases htop : T ω = ⊤
      · simp [htop]
      · simp only [htop, ne_eq, not_false_eq_true, ↓reduceIte, false_and, false_or, true_and]
        exact ⟨fun hU ↦ ⟨_, rfl, hU⟩, fun ⟨k, hk, hU⟩ ↦ hk ▸ hU⟩
    rw [hsplit]
    have hT_m : Measurable T := hT.measurable'
    have htop_m : MeasurableSet {ω : CTMCPath S | T ω = ⊤} :=
      (measurableSet_singleton (⊤ : WithTop ℝ≥0)).preimage hT_m
    refine (htop_m.inter (MeasurableSet.const _)).union (MeasurableSet.iUnion fun k ↦ ?_)
    have hlow : MeasurableSet {ω : CTMCPath S |
        ((((k : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : WithTop ℝ≥0) ≤ T ω} :=
      measurableSet_le measurable_const hT_m
    have hhigh : MeasurableSet {ω : CTMCPath S |
        T ω < ((((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : WithTop ℝ≥0)} :=
      measurableSet_lt hT_m measurable_const
    have hband : {ω : CTMCPath S | T ω ≠ ⊤ ∧ Nat.floor ((T ω).untopD 0 * (2 : ℝ≥0) ^ n) = k} =
        {ω : CTMCPath S | ((((k : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : WithTop ℝ≥0) ≤ T ω} ∩
          {ω : CTMCPath S | T ω < ((((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      have hpow_pos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := pow_pos two_pos n
      cases hTw : T ω with
      | top =>
          simp only [ne_eq, not_true_eq_false, false_and, false_iff, not_and]
          exact fun _ ↦ not_lt.mpr le_top
      | coe t =>
          simp only [ne_eq, WithTop.coe_ne_top, not_false_eq_true, WithTop.untopD_coe, true_and,
            WithTop.coe_le_coe, WithTop.coe_lt_coe, div_le_iff₀ hpow_pos, lt_div_iff₀ hpow_pos,
            Nat.floor_eq_iff zero_le, Nat.cast_add, Nat.cast_one]
    rw [hband]
    exact (hlow.inter hhigh).inter
      ((measurableSet_option_all U).preimage (CTMCPath.measurable_eval _))
  have hev : ∀ ω : CTMCPath S, ∀ᶠ n in atTop,
      approx n ω = (if T ω ≠ ⊤ then ω ((T ω).untopD 0) else none) := by
    intro ω
    by_cases htop : T ω = ⊤
    · exact Filter.Eventually.of_forall fun n ↦ by simp [approx, htop]
    · set t := (T ω).untopD 0
      obtain ⟨δ, hδ, hconst⟩ := ω.right_const t
      obtain ⟨N, hN⟩ := exists_nat_gt ((δ : ℝ)⁻¹)
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      simp only [approx, htop, ne_eq, not_false_eq_true, ↓reduceIte]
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
  intro U _
  have hpre_eq : (fun ω : CTMCPath S ↦ if T ω ≠ ⊤ then ω ((T ω).untopD 0) else none) ⁻¹' U =
      ⋃ N : ℕ, ⋂ n ≥ N, approx n ⁻¹' U := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_iInter]
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev ω)
    constructor
    · intro hU
      exact ⟨N₀, fun n hn ↦ by rwa [hN₀ n hn]⟩
    · rintro ⟨N, hN⟩
      have hmax := hN (max N N₀) (le_max_left _ _)
      rwa [hN₀ (max N N₀) (le_max_right _ _)] at hmax
  rw [hpre_eq]
  exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
    MeasurableSet.iInter fun _ ↦ (measurableSet_option_all U).preimage (happrox_m n)

/-- **Strong Markov property** for countable-state CTMCs with respect to `CTMCPath.ctmcFiltration`:
for every `CTMCPath.ctmcFiltration`-stopping time `T : CTMCPath S → WithTop ℝ≥0`, every
`A ∈ hT.measurableSpace`, and every measurable path event `B : Set (CTMCPath S)`,
`Q.ctmcLaw w (A ∩ {ω | T ω ≠ ⊤} ∩ {ω | ω.shift ((T ω).untopD 0) ∈ B}) =
  ∫⁻ ω in A ∩ {ω | T ω ≠ ⊤}, Q.ctmcLaw (ω ((T ω).untopD 0)) B ∂(Q.ctmcLaw w)`. -/
theorem ctmcLaw_strongMarkov_inter_preimage_shift (w : Option S)
    {T : CTMCPath S → WithTop ℝ≥0} (hT : IsStoppingTime (CTMCPath.ctmcFiltration (S := S)) T)
    {A B : Set (CTMCPath S)} (hA : MeasurableSet[hT.measurableSpace] A) (hB : MeasurableSet B) :
    Q.ctmcLaw w (A ∩ {ω : CTMCPath S | T ω ≠ ⊤} ∩
        {ω : CTMCPath S | ω.shift ((T ω).untopD 0) ∈ B}) =
      ∫⁻ ω in A ∩ {ω : CTMCPath S | T ω ≠ ⊤},
        Q.ctmcLaw (ω ((T ω).untopD 0)) B ∂(Q.ctmcLaw w) := by
  have hA_full : MeasurableSet A := hT.measurableSpace_le A hA
  have hT_m : Measurable T := hT.measurable'
  have hfin_m : MeasurableSet {ω : CTMCPath S | T ω ≠ ⊤} :=
    ((measurableSet_singleton (⊤ : WithTop ℝ≥0)).preimage hT_m).compl
  let PiB : Set (Set (CTMCPath S)) :=
    {E | ∃ (I : Finset ℝ≥0) (f : ℝ≥0 → Option S), E = ⋂ t ∈ I, {ω : CTMCPath S | ω t = f t}}
  have hPiB_pi : IsPiSystem PiB := by
    rintro E₁ ⟨I₁, f₁, rfl⟩ E₂ ⟨I₂, f₂, rfl⟩ hne
    obtain ⟨ω₀, hω₀⟩ := hne
    have hagree : ∀ t ∈ I₁ ∩ I₂, f₁ t = f₂ t := by
      intro t ht
      have h1 : ω₀ t = f₁ t := by
        simpa using (Set.mem_iInter₂.mp hω₀.1) t (Finset.mem_inter.mp ht).1
      have h2 : ω₀ t = f₂ t := by
        simpa using (Set.mem_iInter₂.mp hω₀.2) t (Finset.mem_inter.mp ht).2
      exact h1.symm.trans h2
    classical
    refine ⟨I₁ ∪ I₂, fun t ↦ if t ∈ I₁ then f₁ t else f₂ t, ?_⟩
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩ t (ht1 | ht2)
      · simp [ht1, h1 t ht1]
      · by_cases ht1 : t ∈ I₁
        · simp [ht1, h1 t ht1]
        · simp [ht1, h2 t ht2]
    · intro hall
      refine ⟨fun t ht1 ↦ ?_, fun t ht2 ↦ ?_⟩
      · simpa [ht1] using hall t (Or.inl ht1)
      · by_cases ht1 : t ∈ I₁
        · rw [← hagree t (Finset.mem_inter.mpr ⟨ht1, ht2⟩)]
          simpa [ht1] using hall t (Or.inl ht1)
        · simpa [ht1] using hall t (Or.inr ht2)
  have hB_gen : (inferInstance : MeasurableSpace (CTMCPath S)) =
      MeasurableSpace.generateFrom PiB := by
    refine le_antisymm ?_ ?_
    · change (⨆ t : ℝ≥0, MeasurableSpace.comap (fun ω : CTMCPath S ↦ ω t) inferInstance) ≤ _
      refine iSup_le fun t ↦ ?_
      rw [MeasurableSpace.comap_le_iff_le_map]
      intro U _
      change MeasurableSet[MeasurableSpace.generateFrom PiB] ((fun ω : CTMCPath S ↦ ω t) ⁻¹' U)
      have heq : (fun ω : CTMCPath S ↦ ω t) ⁻¹' U = ⋃ y ∈ U, {ω : CTMCPath S | ω t = y} := by
        ext ω; simp
      rw [heq]
      refine @MeasurableSet.biUnion (CTMCPath S) (Option S) (MeasurableSpace.generateFrom PiB)
        (fun y ↦ {ω : CTMCPath S | ω t = y}) (fun y ↦ y ∈ U) (Set.to_countable U)
        fun y _ ↦ MeasurableSpace.measurableSet_generateFrom ?_
      exact ⟨{t}, fun _ ↦ y, by ext ω; simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro E ⟨I, f, rfl⟩
      refine MeasurableSet.biInter (Set.to_countable _) fun t _ ↦ ?_
      exact (measurableSet_option_all {f t}).preimage (CTMCPath.measurable_eval t)
  let dTime (n k : ℕ) : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n
  let cell (n k : ℕ) : Set (CTMCPath S) :=
    {ω : CTMCPath S | ((((k : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : WithTop ℝ≥0) ≤ T ω ∧
      T ω < (dTime n k : WithTop ℝ≥0)}
  have hlt_filt : ∀ (r : ℝ≥0), 0 < r →
      MeasurableSet[CTMCPath.ctmcFiltration r] {ω : CTMCPath S | T ω < (r : WithTop ℝ≥0)} := by
    intro r hr
    have heq : {ω : CTMCPath S | T ω < (r : WithTop ℝ≥0)} =
        ⋃ m : ℕ, {ω : CTMCPath S |
          T ω ≤ ((r - (1 : ℝ≥0) / ((m : ℝ≥0) + 1) : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      cases hTw : T ω with
      | top =>
          simp only [not_lt.mpr le_top, false_iff, not_exists, top_le_iff]
          exact fun _ ↦ WithTop.coe_ne_top
      | coe t =>
          simp only [WithTop.coe_lt_coe, WithTop.coe_le_coe]
          constructor
          · intro hlt
            obtain ⟨m, hm⟩ := exists_nat_one_div_lt (tsub_pos_of_lt hlt)
            refine ⟨m, ?_⟩
            have hle : (1 : ℝ≥0) / ((m : ℝ≥0) + 1) ≤ r - t := by
              have : (1 : ℝ≥0) / ((m : ℝ≥0) + 1) < r - t := by simpa using hm
              exact this.le
            exact le_tsub_of_add_le_right (by
              calc t + (1 : ℝ≥0) / ((m : ℝ≥0) + 1)
                  ≤ t + (r - t) := add_le_add_right hle t
                _ = r := add_tsub_cancel_of_le hlt.le)
          · rintro ⟨m, hm⟩
            have hpos : (0 : ℝ≥0) < (1 : ℝ≥0) / ((m : ℝ≥0) + 1) := by positivity
            exact lt_of_le_of_lt hm (tsub_lt_self hr hpos)
    rw [heq]
    refine @MeasurableSet.iUnion (CTMCPath S) ℕ (CTMCPath.ctmcFiltration r) _ _ fun m ↦ ?_
    exact CTMCPath.ctmcFiltration.mono tsub_le_self _ (hT _)
  have hcell_filt : ∀ n k, MeasurableSet[CTMCPath.ctmcFiltration (dTime n k)] (A ∩ cell n k) := by
    intro n k
    have hdpos : (0 : ℝ≥0) < dTime n k := div_pos (by positivity) (pow_pos two_pos n)
    have hle_le : MeasurableSet[CTMCPath.ctmcFiltration (dTime n k)]
        (A ∩ {ω : CTMCPath S | T ω ≤ (dTime n k : WithTop ℝ≥0)}) :=
      hA.2 (dTime n k)
    have hlt_le : MeasurableSet[CTMCPath.ctmcFiltration (dTime n k)]
        {ω : CTMCPath S | T ω < (dTime n k : WithTop ℝ≥0)} := hlt_filt (dTime n k) hdpos
    have hge_le : MeasurableSet[CTMCPath.ctmcFiltration (dTime n k)]
        {ω : CTMCPath S | ((((k : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : WithTop ℝ≥0) ≤ T ω} := by
      have heq : {ω : CTMCPath S | ((((k : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : WithTop ℝ≥0) ≤ T ω} =
          ({ω : CTMCPath S |
            T ω < ((((k : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : WithTop ℝ≥0)})ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
        exact not_lt.symm
      rw [heq]
      refine @MeasurableSet.compl _ _ (CTMCPath.ctmcFiltration (dTime n k)) ?_
      rcases k with _ | k'
      · have hemp : {ω : CTMCPath S | T ω < ((0 : ℝ≥0) : WithTop ℝ≥0)} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          cases T ω with
          | top => exact le_top
          | coe t => exact WithTop.coe_le_coe.mpr zero_le
        have h0 : (((0 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) = 0 := by simp
        rw [h0, hemp]
        exact @MeasurableSet.empty _ (CTMCPath.ctmcFiltration (dTime n 0))
      · have hprev : ((((k' + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0)) = dTime n k' := rfl
        have hmono : dTime n k' ≤ dTime n (k' + 1) := by
          refine div_le_div_of_nonneg_right ?_ zero_le
          exact_mod_cast Nat.le_succ (k' + 1)
        have hdpos' : (0 : ℝ≥0) < dTime n k' := div_pos (by positivity) (pow_pos two_pos n)
        rw [hprev]
        exact CTMCPath.ctmcFiltration.mono hmono _ (hlt_filt (dTime n k') hdpos')
    have heq : A ∩ cell n k =
        (A ∩ {ω | T ω ≤ (dTime n k : WithTop ℝ≥0)}) ∩
          ({ω | ((((k : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : WithTop ℝ≥0) ≤ T ω} ∩
            {ω | T ω < (dTime n k : WithTop ℝ≥0)}) := by
      ext ω
      simp only [cell, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3.le⟩, h2, h3⟩, fun ⟨⟨h1, _⟩, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
    rw [heq]
    exact @MeasurableSet.inter _ (CTMCPath.ctmcFiltration (dTime n k)) _ _ hle_le
      (@MeasurableSet.inter _ (CTMCPath.ctmcFiltration (dTime n k)) _ _ hge_le hlt_le)
  have hcell_disj : ∀ n, Pairwise (Function.onFun Disjoint fun k ↦ A ∩ cell n k) := by
    intro n k₁ k₂ hne
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : dTime n k₁ ≤ ((k₂ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n := by
        refine div_le_div_of_nonneg_right ?_ zero_le
        exact_mod_cast hlt
      exact absurd (h1.2.2.trans_le (WithTop.coe_le_coe.mpr hle)) (not_lt.mpr h2.2.1)
    · have hle : dTime n k₂ ≤ ((k₁ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n := by
        refine div_le_div_of_nonneg_right ?_ zero_le
        exact_mod_cast hgt
      exact absurd (h2.2.2.trans_le (WithTop.coe_le_coe.mpr hle)) (not_lt.mpr h1.2.1)
  have hcell_union : ∀ n, (⋃ k : ℕ, A ∩ cell n k) = A ∩ {ω : CTMCPath S | T ω ≠ ⊤} := by
    intro n
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, cell, Set.mem_ofPred_eq]
    have hpow_pos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := pow_pos two_pos n
    cases hTw : T ω with
    | top =>
        simp only [ne_eq, not_true_eq_false, and_false, iff_false, not_exists, not_and]
        exact fun _ _ _ ↦ not_lt.mpr le_top
    | coe t =>
        simp only [ne_eq, WithTop.coe_ne_top, not_false_eq_true, and_true, WithTop.coe_le_coe,
          WithTop.coe_lt_coe, dTime, div_le_iff₀ hpow_pos, lt_div_iff₀ hpow_pos]
        constructor
        · rintro ⟨_, hA', _, _⟩; exact hA'
        · intro hA'
          refine ⟨Nat.floor (t * (2 : ℝ≥0) ^ n), hA', Nat.floor_le zero_le, ?_⟩
          rw [Nat.cast_add, Nat.cast_one]
          exact Nat.lt_floor_add_one (t * (2 : ℝ≥0) ^ n)
  let dTimeOf (n : ℕ) (ω : CTMCPath S) : ℝ≥0 :=
    ((Nat.floor ((T ω).untopD 0 * (2 : ℝ≥0) ^ n) + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n
  have hdTimeOf_eq : ∀ n k ω, ω ∈ cell n k → dTimeOf n ω = dTime n k := by
    intro n k ω hω
    have hpow_pos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := pow_pos two_pos n
    cases hTw : T ω with
    | top =>
        dsimp only [cell] at hω
        rw [Set.mem_ofPred_eq, hTw] at hω
        exact absurd hω.2 (not_lt.mpr le_top)
    | coe t =>
        dsimp only [cell] at hω
        rw [Set.mem_ofPred_eq, hTw, WithTop.coe_le_coe, WithTop.coe_lt_coe,
          div_le_iff₀ hpow_pos, lt_div_iff₀ hpow_pos, Nat.cast_add, Nat.cast_one] at hω
        have hfl : Nat.floor (t * (2 : ℝ≥0) ^ n) = k :=
          (Nat.floor_eq_iff zero_le).mpr ⟨hω.1, hω.2⟩
        dsimp only [dTimeOf, dTime]
        rw [hTw, WithTop.untopD_coe, hfl]
  have hdyadic_markov : ∀ (n : ℕ) {E : Set (CTMCPath S)} (hE : MeasurableSet E),
      Q.ctmcLaw w ((A ∩ {ω | T ω ≠ ⊤}) ∩ {ω | ω.shift (dTimeOf n ω) ∈ E}) =
        ∫⁻ ω in A ∩ {ω | T ω ≠ ⊤}, Q.ctmcLaw (ω (dTimeOf n ω)) E ∂(Q.ctmcLaw w) := by
    intro n E hE
    have hcell_m : ∀ k, MeasurableSet (A ∩ cell n k) := fun k ↦
      CTMCPath.ctmcFiltration.le (dTime n k) _ (hcell_filt n k)
    have hlhs_eq : (A ∩ {ω | T ω ≠ ⊤}) ∩ {ω | ω.shift (dTimeOf n ω) ∈ E} =
        ⋃ k : ℕ, ((A ∩ cell n k) ∩ CTMCPath.shift (dTime n k) ⁻¹' E) := by
      rw [← hcell_union n, Set.iUnion_inter]
      refine Set.iUnion_congr fun k ↦ ?_
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, hdTimeOf_eq n k ω h1.2 ▸ h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, (hdTimeOf_eq n k ω h1.2).symm ▸ h2⟩
    rw [hlhs_eq, measure_iUnion
        (fun i j hij ↦ (hcell_disj n hij).mono Set.inter_subset_left Set.inter_subset_left)
        (fun k ↦ (hcell_m k).inter (hE.preimage (CTMCPath.measurable_shift _))),
      ← hcell_union n, lintegral_iUnion hcell_m (hcell_disj n)]
    refine tsum_congr fun k ↦ ?_
    rw [Q.ctmcLaw_inter_preimage_shift w (dTime n k) (hcell_filt n k) hE]
    refine setLIntegral_congr_fun (hcell_m k) fun ω hω ↦ ?_
    rw [hdTimeOf_eq n k ω hω.2]
  have hshiftT_m : Measurable (fun ω : CTMCPath S ↦ ω.shift ((T ω).untopD 0)) := by
    rw [CTMCPath.measurable_iff_eval]
    intro t U _
    have hpre : (fun ω : CTMCPath S ↦ ω.shift ((T ω).untopD 0) t) ⁻¹' U =
        ⋃ y ∈ U, {ω : CTMCPath S | ω (t + (T ω).untopD 0) = y} := by
      ext ω; simp [CTMCPath.shift_apply]
    rw [hpre]
    refine MeasurableSet.biUnion (Set.to_countable U) fun y _ ↦ ?_
    have hShiftT : IsStoppingTime (CTMCPath.ctmcFiltration (S := S))
        (fun ω : CTMCPath S ↦ (t : WithTop ℝ≥0) + T ω) := by
      intro r
      rcases lt_or_ge r t with hlt | hge
      · have hemp : {ω : CTMCPath S | (t : WithTop ℝ≥0) + T ω ≤ (r : WithTop ℝ≥0)} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          cases T ω with
          | top => rw [WithTop.add_top]; exact WithTop.coe_lt_top r
          | coe u =>
              rw [← WithTop.coe_add, WithTop.coe_lt_coe]
              exact lt_of_lt_of_le hlt le_self_add
        rw [hemp]
        exact @MeasurableSet.empty _ (CTMCPath.ctmcFiltration r)
      · have heq : {ω : CTMCPath S | (t : WithTop ℝ≥0) + T ω ≤ (r : WithTop ℝ≥0)} =
            {ω : CTMCPath S | T ω ≤ ((r - t : ℝ≥0) : WithTop ℝ≥0)} := by
          ext ω
          simp only [Set.mem_ofPred_eq]
          cases T ω with
          | top =>
              rw [WithTop.add_top]
              simp only [top_le_iff, WithTop.coe_ne_top]
          | coe u =>
              rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe,
                le_tsub_iff_left hge]
        rw [heq]
        exact CTMCPath.ctmcFiltration.mono tsub_le_self _ (hT (r - t))
    have hEv := measurable_eval_at_stoppingTime hShiftT
    have hsplit_t : {ω' : CTMCPath S | ω' (t + (T ω').untopD 0) = y} =
        ({ω' | T ω' ≠ ⊤} ∩
          {ω' | (if (t : WithTop ℝ≥0) + T ω' ≠ ⊤ then ω' (((t : WithTop ℝ≥0) + T ω').untopD 0)
            else none) = y}) ∪
        ({ω' | T ω' = ⊤} ∩ {ω' | ω' t = y}) := by
      ext ω'
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
      cases hTw : T ω' with
      | top => simp
      | coe u =>
          simp only [ne_eq, WithTop.coe_ne_top, not_false_eq_true, ← WithTop.coe_add,
            WithTop.untopD_coe, ↓reduceIte, true_and, false_and, or_false]
    rw [hsplit_t]
    have htop_m : MeasurableSet {ω' : CTMCPath S | T ω' = ⊤} :=
      (measurableSet_singleton (⊤ : WithTop ℝ≥0)).preimage hT_m
    exact (hfin_m.inter ((measurableSet_option_all {y}).preimage hEv)).union
      (htop_m.inter ((measurableSet_option_all {y}).preimage (CTMCPath.measurable_eval t)))
  have hgenB : ∀ E ∈ PiB,
      Q.ctmcLaw w (A ∩ {ω : CTMCPath S | T ω ≠ ⊤} ∩
          {ω : CTMCPath S | ω.shift ((T ω).untopD 0) ∈ E}) =
        ∫⁻ ω in A ∩ {ω : CTMCPath S | T ω ≠ ⊤},
          Q.ctmcLaw (ω ((T ω).untopD 0)) E ∂(Q.ctmcLaw w) := by
    rintro E ⟨I, f, rfl⟩
    have hE_m : MeasurableSet (⋂ t ∈ I, {ω : CTMCPath S | ω t = f t}) :=
      MeasurableSet.biInter (Set.to_countable _) fun t _ ↦
        (measurableSet_option_all {f t}).preimage (CTMCPath.measurable_eval t)
    have hev_both : ∀ ω, T ω ≠ ⊤ → ∀ᶠ n in atTop,
        ω (dTimeOf n ω) = ω ((T ω).untopD 0) ∧
          (ω.shift (dTimeOf n ω) ∈ (⋂ t ∈ I, {ω' : CTMCPath S | ω' t = f t}) ↔
            ω.shift ((T ω).untopD 0) ∈ (⋂ t ∈ I, {ω' : CTMCPath S | ω' t = f t})) := by
      intro ω _
      set t₀ := (T ω).untopD 0
      have hconst_pt : ∀ s : ℝ≥0, ∀ᶠ n in atTop, ω (s + dTimeOf n ω) = ω (s + t₀) := by
        intro s
        obtain ⟨δ, hδ, hconst⟩ := ω.right_const (s + t₀)
        obtain ⟨N, hN⟩ := exists_nat_gt ((δ : ℝ)⁻¹)
        refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
        have hpow_pos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := pow_pos two_pos n
        have hge : t₀ ≤ dTimeOf n ω := by
          dsimp only [dTimeOf]
          rw [le_div_iff₀ hpow_pos, Nat.cast_add, Nat.cast_one]
          exact (Nat.lt_floor_add_one _).le
        have hlt : dTimeOf n ω < t₀ + δ := by
          have hstep : dTimeOf n ω ≤ t₀ + 1 / (2 : ℝ≥0) ^ n := by
            dsimp only [dTimeOf]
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
          exact lt_of_le_of_lt hstep (add_lt_add_right hinv t₀)
        refine hconst (s + dTimeOf n ω) (add_le_add_right hge s) ?_
        calc s + dTimeOf n ω < s + (t₀ + δ) := add_lt_add_right hlt s
          _ = (s + t₀) + δ := (add_assoc s t₀ δ).symm
      have h0 : ∀ᶠ n in atTop, ω (dTimeOf n ω) = ω t₀ := by simpa using hconst_pt 0
      have hI_ev : ∀ᶠ n in atTop, ∀ t ∈ I, ω (t + dTimeOf n ω) = ω (t + t₀) :=
        (Filter.eventually_all_finset I).mpr fun t _ ↦ hconst_pt t
      filter_upwards [h0, hI_ev] with n hn0 hnI
      refine ⟨hn0, ?_⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, CTMCPath.shift_apply]
      exact ⟨fun h t ht ↦ (hnI t ht).symm.trans (h t ht),
        fun h t ht ↦ (hnI t ht).trans (h t ht)⟩
    let μA : Measure (CTMCPath S) := (Q.ctmcLaw w).restrict (A ∩ {ω | T ω ≠ ⊤})
    have hfl_m : ∀ n, Measurable (fun ω' : CTMCPath S ↦
        Nat.floor ((T ω').untopD 0 * (2 : ℝ≥0) ^ n)) := by
      intro n U _
      have hpre : (fun ω' : CTMCPath S ↦ Nat.floor ((T ω').untopD 0 * (2 : ℝ≥0) ^ n)) ⁻¹' U =
          ⋃ k ∈ U, ({ω' | (k : ℝ≥0) ≤ (T ω').untopD 0 * (2 : ℝ≥0) ^ n} ∩
            {ω' | (T ω').untopD 0 * (2 : ℝ≥0) ^ n < ((k : ℝ≥0) + 1)}) := by
        ext ω'
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro hmem
          refine ⟨Nat.floor ((T ω').untopD 0 * (2 : ℝ≥0) ^ n), hmem,
            Nat.floor_le zero_le, Nat.lt_floor_add_one _⟩
        · rintro ⟨k, hk, h1, h2⟩
          rwa [(Nat.floor_eq_iff zero_le).mpr ⟨h1, h2⟩]
      rw [hpre]
      have hprod_m : Measurable (fun ω' : CTMCPath S ↦ (T ω').untopD 0 * (2 : ℝ≥0) ^ n) :=
        (measurable_untopD_comp hT_m).mul measurable_const
      refine MeasurableSet.biUnion (Set.to_countable U) fun k _ ↦ ?_
      exact (measurableSet_le measurable_const hprod_m).inter
        (measurableSet_lt hprod_m measurable_const)
    have hset_n : ∀ n, MeasurableSet {ω' : CTMCPath S | ω'.shift (dTimeOf n ω') ∈
        (⋂ t ∈ I, {ω'' : CTMCPath S | ω'' t = f t})} := by
      intro n
      have hsplit : {ω' : CTMCPath S | ω'.shift (dTimeOf n ω') ∈
          (⋂ t ∈ I, {ω'' : CTMCPath S | ω'' t = f t})} =
          ⋃ k : ℕ, ({ω' | Nat.floor ((T ω').untopD 0 * (2 : ℝ≥0) ^ n) = k} ∩
            CTMCPath.shift (dTime n k) ⁻¹'
              (⋂ t ∈ I, {ω'' : CTMCPath S | ω'' t = f t})) := by
        ext ω'
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ by simpa [dTimeOf, dTime, hk] using h⟩
      rw [hsplit]
      exact MeasurableSet.iUnion fun k ↦
        ((measurableSet_singleton k).preimage (hfl_m n)).inter
          (hE_m.preimage (CTMCPath.measurable_shift _))
    let lhsFn (n : ℕ) (ω : CTMCPath S) : ℝ≥0∞ :=
      Set.indicator {ω' : CTMCPath S | ω'.shift (dTimeOf n ω') ∈
        (⋂ t ∈ I, {ω'' : CTMCPath S | ω'' t = f t})} 1 ω
    let lhsLim (ω : CTMCPath S) : ℝ≥0∞ :=
      Set.indicator {ω' : CTMCPath S | ω'.shift ((T ω').untopD 0) ∈
        (⋂ t ∈ I, {ω'' : CTMCPath S | ω'' t = f t})} 1 ω
    let rhsFn (n : ℕ) (ω : CTMCPath S) : ℝ≥0∞ :=
      Q.ctmcLaw (ω (dTimeOf n ω)) (⋂ t ∈ I, {ω'' : CTMCPath S | ω'' t = f t})
    let rhsLim (ω : CTMCPath S) : ℝ≥0∞ :=
      Q.ctmcLaw (ω ((T ω).untopD 0)) (⋂ t ∈ I, {ω'' : CTMCPath S | ω'' t = f t})
    have hrhs_m : ∀ n, Measurable (rhsFn n) := by
      intro n
      have heval_n : Measurable (fun ω' : CTMCPath S ↦ ω' (dTimeOf n ω')) := by
        intro U _
        have hsplit : (fun ω' : CTMCPath S ↦ ω' (dTimeOf n ω')) ⁻¹' U =
            ⋃ k : ℕ, ({ω' | Nat.floor ((T ω').untopD 0 * (2 : ℝ≥0) ^ n) = k} ∩
              {ω' | ω' (dTime n k) ∈ U}) := by
          ext ω'
          simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
          exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ by simpa [dTimeOf, dTime, hk] using h⟩
        rw [hsplit]
        exact MeasurableSet.iUnion fun k ↦
          ((measurableSet_singleton k).preimage (hfl_m n)).inter
            ((measurableSet_option_all U).preimage (CTMCPath.measurable_eval _))
      exact (measurable_option_fn (fun v ↦
        Q.ctmcLaw v (⋂ t ∈ I, {ω'' : CTMCPath S | ω'' t = f t}))).comp heval_n
    have hlhs_tendsto : Tendsto (fun n ↦ ∫⁻ ω, lhsFn n ω ∂μA) atTop (𝓝 (∫⁻ ω, lhsLim ω ∂μA)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1)
        (fun n ↦ measurable_const.indicator (hset_n n))
        (fun n ↦ Filter.Eventually.of_forall fun ω ↦ Set.indicator_le_self _ _ _)
        (by simp [measure_ne_top]) ?_
      refine ae_restrict_of_forall_mem (hA_full.inter hfin_m) fun ω hω ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_both ω hω.2] with n hn
      dsimp only [lhsFn, lhsLim]
      by_cases hmem : ω.shift ((T ω).untopD 0) ∈ (⋂ t ∈ I, {ω'' : CTMCPath S | ω'' t = f t})
      · have h1 : ω ∈ {ω' : CTMCPath S |
            ω'.shift ((T ω').untopD 0) ∈ (⋂ t ∈ I, {ω'' : CTMCPath S | ω'' t = f t})} := hmem
        have h2 : ω ∈ {ω' : CTMCPath S |
            ω'.shift (dTimeOf n ω') ∈ (⋂ t ∈ I, {ω'' : CTMCPath S | ω'' t = f t})} :=
          hn.2.mpr hmem
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : ω ∉ {ω' : CTMCPath S |
            ω'.shift ((T ω').untopD 0) ∈ (⋂ t ∈ I, {ω'' : CTMCPath S | ω'' t = f t})} := hmem
        have h2 : ω ∉ {ω' : CTMCPath S |
            ω'.shift (dTimeOf n ω') ∈ (⋂ t ∈ I, {ω'' : CTMCPath S | ω'' t = f t})} :=
          mt hn.2.mp hmem
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    have hrhs_tendsto : Tendsto (fun n ↦ ∫⁻ ω, rhsFn n ω ∂μA) atTop (𝓝 (∫⁻ ω, rhsLim ω ∂μA)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦ hrhs_m n)
        (fun n ↦ Filter.Eventually.of_forall fun ω ↦ prob_le_one)
        (by simp [measure_ne_top]) ?_
      refine ae_restrict_of_forall_mem (hA_full.inter hfin_m) fun ω hω ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_both ω hω.2] with n hn
      dsimp only [rhsFn, rhsLim]
      rw [hn.1]
    have hseq_eq : ∀ n, (∫⁻ ω, lhsFn n ω ∂μA) = ∫⁻ ω, rhsFn n ω ∂μA := by
      intro n
      dsimp only [lhsFn, rhsFn, μA]
      rw [lintegral_indicator_one (hset_n n), Measure.restrict_apply (hset_n n), Set.inter_comm]
      exact hdyadic_markov n hE_m
    have hlim_eq : (∫⁻ ω, lhsLim ω ∂μA) = ∫⁻ ω, rhsLim ω ∂μA :=
      tendsto_nhds_unique (hlhs_tendsto.congr hseq_eq) hrhs_tendsto
    have hlim_set_m : MeasurableSet {ω' : CTMCPath S | ω'.shift ((T ω').untopD 0) ∈
        (⋂ t ∈ I, {ω'' : CTMCPath S | ω'' t = f t})} := hE_m.preimage hshiftT_m
    dsimp only [lhsLim, rhsLim, μA] at hlim_eq
    rw [lintegral_indicator_one hlim_set_m, Measure.restrict_apply hlim_set_m, Set.inter_comm]
      at hlim_eq
    exact hlim_eq
  refine MeasurableSpace.induction_on_inter hB_gen hPiB_pi (by simp) (fun E hE ↦ hgenB E hE)
    ?_ ?_ B hB
  · intro E hEm ih
    have hfin_lhs :
        Q.ctmcLaw w (A ∩ {ω | T ω ≠ ⊤} ∩ {ω | ω.shift ((T ω).untopD 0) ∈ E}) ≠ ⊤ :=
      measure_ne_top _ _
    have htot :
        Q.ctmcLaw w (A ∩ {ω | T ω ≠ ⊤} ∩ {ω | ω.shift ((T ω).untopD 0) ∈ Set.univ}) =
        ∫⁻ ω in A ∩ {ω | T ω ≠ ⊤},
          Q.ctmcLaw (ω ((T ω).untopD 0)) Set.univ ∂(Q.ctmcLaw w) := by
      refine hgenB Set.univ ⟨∅, fun _ ↦ none, by ext ω; simp⟩
    have hadd_lhs :
        Q.ctmcLaw w (A ∩ {ω | T ω ≠ ⊤} ∩ {ω | ω.shift ((T ω).untopD 0) ∈ E}) +
          Q.ctmcLaw w (A ∩ {ω | T ω ≠ ⊤} ∩ {ω | ω.shift ((T ω).untopD 0) ∈ Eᶜ}) =
        Q.ctmcLaw w (A ∩ {ω | T ω ≠ ⊤} ∩ {ω | ω.shift ((T ω).untopD 0) ∈ Set.univ}) := by
      have hdisjE : Disjoint (A ∩ {ω | T ω ≠ ⊤} ∩ {ω | ω.shift ((T ω).untopD 0) ∈ E})
          (A ∩ {ω | T ω ≠ ⊤} ∩ {ω | ω.shift ((T ω).untopD 0) ∈ Eᶜ}) :=
        Set.disjoint_left.mpr fun ω h1 h2 ↦ h2.2 h1.2
      rw [← measure_union hdisjE ((hA_full.inter hfin_m).inter (hEm.compl.preimage hshiftT_m)),
        ← Set.inter_union_distrib_left]
      congr 1; ext ω; simp [em]
    have hadd_rhs :
        (∫⁻ ω in A ∩ {ω | T ω ≠ ⊤}, Q.ctmcLaw (ω ((T ω).untopD 0)) E ∂(Q.ctmcLaw w)) +
          (∫⁻ ω in A ∩ {ω | T ω ≠ ⊤}, Q.ctmcLaw (ω ((T ω).untopD 0)) Eᶜ ∂(Q.ctmcLaw w)) =
        ∫⁻ ω in A ∩ {ω | T ω ≠ ⊤}, Q.ctmcLaw (ω ((T ω).untopD 0)) Set.univ ∂(Q.ctmcLaw w) := by
      have hm_eval : Measurable (fun ω : CTMCPath S ↦
          if T ω ≠ ⊤ then ω ((T ω).untopD 0) else none) := measurable_eval_at_stoppingTime hT
      have hm_E : Measurable (fun ω : CTMCPath S ↦
          Q.ctmcLaw (if T ω ≠ ⊤ then ω ((T ω).untopD 0) else none) E) :=
        (measurable_option_fn (fun v ↦ Q.ctmcLaw v E)).comp hm_eval
      have hc1 :
          (∫⁻ ω in A ∩ {ω | T ω ≠ ⊤}, Q.ctmcLaw (ω ((T ω).untopD 0)) E ∂(Q.ctmcLaw w)) =
          ∫⁻ ω in A ∩ {ω | T ω ≠ ⊤},
            Q.ctmcLaw (if T ω ≠ ⊤ then ω ((T ω).untopD 0) else none) E ∂(Q.ctmcLaw w) :=
        setLIntegral_congr_fun (hA_full.inter hfin_m) fun ω hω ↦ by
          have hne : T ω ≠ ⊤ := hω.2
          rw [ite_eq_left hne]
      have hc2 :
          (∫⁻ ω in A ∩ {ω | T ω ≠ ⊤}, Q.ctmcLaw (ω ((T ω).untopD 0)) Eᶜ ∂(Q.ctmcLaw w)) =
          ∫⁻ ω in A ∩ {ω | T ω ≠ ⊤},
            Q.ctmcLaw (if T ω ≠ ⊤ then ω ((T ω).untopD 0) else none) Eᶜ ∂(Q.ctmcLaw w) :=
        setLIntegral_congr_fun (hA_full.inter hfin_m) fun ω hω ↦ by
          have hne : T ω ≠ ⊤ := hω.2
          rw [ite_eq_left hne]
      rw [hc1, hc2, ← lintegral_add_left hm_E]
      refine setLIntegral_congr_fun (hA_full.inter hfin_m) fun ω hω ↦ ?_
      have hne : T ω ≠ ⊤ := hω.2
      rw [ite_eq_left hne, ← measure_union disjoint_compl_right hEm.compl, Set.union_compl_self]
    rw [← ih, ← htot, ← hadd_lhs] at hadd_rhs
    exact (ENNReal.add_right_inj hfin_lhs).mp hadd_rhs.symm
  · intro f hdisj hfm ih
    have hlhs_u : A ∩ {ω | T ω ≠ ⊤} ∩ {ω | ω.shift ((T ω).untopD 0) ∈ ⋃ n, f n} =
        ⋃ n, (A ∩ {ω | T ω ≠ ⊤} ∩ {ω | ω.shift ((T ω).untopD 0) ∈ f n}) := by
      ext ω; simp
    have hdisj_u : Pairwise (Function.onFun Disjoint fun n ↦
        A ∩ {ω | T ω ≠ ⊤} ∩ {ω | ω.shift ((T ω).untopD 0) ∈ f n}) := fun i j hij ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ Set.disjoint_left.mp (hdisj hij) h1.2 h2.2
    have hm_u : ∀ n, MeasurableSet (A ∩ {ω | T ω ≠ ⊤} ∩ {ω | ω.shift ((T ω).untopD 0) ∈ f n}) :=
      fun n ↦ (hA_full.inter hfin_m).inter ((hfm n).preimage hshiftT_m)
    rw [hlhs_u, measure_iUnion hdisj_u hm_u]
    have hm_eval : Measurable (fun ω : CTMCPath S ↦
        if T ω ≠ ⊤ then ω ((T ω).untopD 0) else none) := measurable_eval_at_stoppingTime hT
    have hcongr_rhs :
        (∫⁻ ω in A ∩ {ω | T ω ≠ ⊤}, Q.ctmcLaw (ω ((T ω).untopD 0)) (⋃ n, f n) ∂(Q.ctmcLaw w)) =
        ∫⁻ ω in A ∩ {ω | T ω ≠ ⊤},
          ∑' n, Q.ctmcLaw (if T ω ≠ ⊤ then ω ((T ω).untopD 0) else none) (f n) ∂(Q.ctmcLaw w) := by
      refine setLIntegral_congr_fun (hA_full.inter hfin_m) fun ω hω ↦ ?_
      have hne : T ω ≠ ⊤ := hω.2
      rw [ite_eq_left hne]
      exact measure_iUnion hdisj hfm
    have hm_fn : ∀ n, AEMeasurable (fun ω : CTMCPath S ↦
        Q.ctmcLaw (if T ω ≠ ⊤ then ω ((T ω).untopD 0) else none) (f n))
        ((Q.ctmcLaw w).restrict (A ∩ {ω | T ω ≠ ⊤})) := fun n ↦
      ((measurable_option_fn (fun v ↦ Q.ctmcLaw v (f n))).comp hm_eval).aemeasurable
    rw [hcongr_rhs, lintegral_tsum hm_fn]
    refine tsum_congr fun n ↦ ?_
    rw [ih n]
    exact setLIntegral_congr_fun (hA_full.inter hfin_m) fun ω hω ↦ by
      have hne : T ω ≠ ⊤ := hω.2
      rw [ite_eq_left hne]

/-- Strong Markov property specialized to the first hitting time `CTMCPath.firstHitTime · {y}`
of a single state `y : S`: for every `A` measurable in the hitting-time σ-algebra and every
measurable `B : Set (CTMCPath S)`,
`Q.ctmcLaw w (A ∩ {T_y ≠ ⊤} ∩ {θ_{T_y} ω ∈ B}) =
  Q.ctmcLaw w (A ∩ {T_y ≠ ⊤}) * Q.ctmcLaw (some y) B`. -/
theorem ctmcLaw_strongMarkov_firstHitTime_singleton (w : Option S) (y : S)
    {A B : Set (CTMCPath S)}
    (hA : MeasurableSet[(CTMCPath.isStoppingTime_firstHitTime
      (measurableSet_singleton y)).measurableSpace] A)
    (hB : MeasurableSet B) :
    Q.ctmcLaw w (A ∩ {ω : CTMCPath S | ω.firstHitTime {y} ≠ ⊤} ∩
        {ω : CTMCPath S | ω.shift ((ω.firstHitTime {y}).untopD 0) ∈ B}) =
      Q.ctmcLaw w (A ∩ {ω : CTMCPath S | ω.firstHitTime {y} ≠ ⊤}) *
        Q.ctmcLaw (some y) B := by
  have hT := CTMCPath.isStoppingTime_firstHitTime (S := S) (measurableSet_singleton y)
  rw [Q.ctmcLaw_strongMarkov_inter_preimage_shift w hT hA hB]
  have hA_full : MeasurableSet A := hT.measurableSpace_le A hA
  have hfin_m : MeasurableSet {ω : CTMCPath S | ω.firstHitTime {y} ≠ ⊤} :=
    ((measurableSet_singleton (⊤ : WithTop ℝ≥0)).preimage hT.measurable').compl
  have hconst : ∀ ω ∈ A ∩ {ω : CTMCPath S | ω.firstHitTime {y} ≠ ⊤},
      Q.ctmcLaw (ω ((ω.firstHitTime {y}).untopD 0)) B = Q.ctmcLaw (some y) B := by
    intro ω hω
    obtain ⟨z, hz, heval⟩ := CTMCPath.eval_firstHitTime_mem (lt_top_iff_ne_top.mpr hω.2)
    rw [Set.mem_singleton_iff] at hz
    subst hz
    rw [heval]
  rw [setLIntegral_congr_fun (hA_full.inter hfin_m) hconst, setLIntegral_const, mul_comm]

end StrongMarkov

end ProbabilityTheory.QMatrix
