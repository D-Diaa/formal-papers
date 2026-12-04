module

public import PaperLib.Probability.ContactProcessPhaseTransition.BlockRenormalization

/-!
# Finite-Cluster Exponential Decay and Path-Graph Exponential Extinction Time

This module derives Parts (2) and (3) of the Kuczek–Liggett supercritical one-dimensional contact
process theorem from the tilted macro-block renormalization in `BlockRenormalization`:

1. **Finite-cluster exponential decay (`exists_finite_cluster_exp_decay_proof`)**: combining
   right/left linear-speed barriers (`PlanarBarrier`) with right/left oriented macro-block chains
   forces any cluster surviving to time `t` to intersect an infinite open chain and survive
   globally, except on an event of probability `≤ exp (-c_fin * t)`.
2. **Exponential finite-segment extinction time (`exists_pathGraph_exp_extinction_proof`)**:
   chaining `2 ^ (H - 2)` alternating rightward and reflected leftward macro-block bridges inside
   `[0, n]` yields survival probability `≥ 1 / 2` up to exponential time, which integrates to an
   exponential lower bound on `contactExpectedExtinctionTime (pathGraph (n + 1)) rate`.

## Main declarations
- `ProbabilityTheory.exists_finite_cluster_exp_decay_proof`
- `ProbabilityTheory.exists_pathGraph_exp_extinction_proof`
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Filter SimpleGraph
open scoped Topology ENNReal NNReal

/-! ### Involutive spatial symmetries -/

section InvolutiveSymmetry

private def comapInvolMeasurableEquiv (f : ℤ → ℤ) (hf : Function.Involutive f) :
    ContactGraphicalSample ℤ ≃ᵐ ContactGraphicalSample ℤ where
  toFun := comapGraphicalSample f
  invFun := comapGraphicalSample f
  left_inv ω := by
    funext i
    cases i with
    | inl x => change ω (.inl (f (f x))) = ω (.inl x); rw [hf x]
    | inr p => change ω (.inr (f (f p.1), f (f p.2))) = ω (.inr p); rw [hf p.1, hf p.2]
  right_inv ω := by
    funext i
    cases i with
    | inl x => change ω (.inl (f (f x))) = ω (.inl x); rw [hf x]
    | inr p => change ω (.inr (f (f p.1), f (f p.2))) = ω (.inr p); rw [hf p.1, hf p.2]
  measurable_toFun := measurable_comapGraphicalSample f
  measurable_invFun := measurable_comapGraphicalSample f

private lemma measureReal_preimage_comap_invol {f : ℤ → ℤ} (hf : Function.Involutive f)
    (S : Set (ContactGraphicalSample ℤ)) :
    (contactGraphicalMeasure ℤ).real (comapGraphicalSample f ⁻¹' S) =
      (contactGraphicalMeasure ℤ).real S := by
  let e := comapInvolMeasurableEquiv f hf
  have hmp : MeasurePreserving e (contactGraphicalMeasure ℤ) (contactGraphicalMeasure ℤ) :=
    measurePreserving_comapGraphicalSample hf.injective
  have h := hmp.measure_preimage_emb e.measurableEmbedding S
  simp only [Measure.real_def]
  exact congrArg ENNReal.toReal h

private lemma comap_sub_eq_neg_comp_add (R : ℤ) (ω : ContactGraphicalSample ℤ) :
    comapGraphicalSample (fun x : ℤ ↦ R - x) ω =
      comapGraphicalSample Neg.neg (comapGraphicalSample (· + R) ω) := by
  funext i
  cases i with
  | inl x =>
    change ω (.inl (R - x)) = ω (.inl (-x + R))
    rw [sub_eq_neg_add]
  | inr p =>
    change ω (.inr (R - p.1, R - p.2)) = ω (.inr (-p.1 + R, -p.2 + R))
    rw [sub_eq_neg_add, sub_eq_neg_add]

private lemma hasOpenPathIn_comap_sub_iff (R : ℤ) (rate : ℝ) (lo hi : ℤ)
    (s : ℝ) (u : ℤ) (t : ℝ) (v : ℤ) (ω : ContactGraphicalSample ℤ) :
    HasOpenPathIn (canonicalHarrisEnv rate (comapGraphicalSample (fun x : ℤ ↦ R - x) ω))
        rate lo hi s u t v ↔
      HasOpenPathIn (canonicalHarrisEnv rate ω) rate (R - hi) (R - lo) s (R - u) t (R - v) := by
  rw [comap_sub_eq_neg_comp_add, hasOpenPathIn_comap_neg_iff, hasOpenPathIn_comap_add_iff]
  simp only [← sub_eq_neg_add]

private lemma orientedSeq_add_eq {seq : ℕ → ℕ × ℕ} {N : ℕ}
    (h0 : (seq 0).1 + (seq 0).2 = N)
    (hstep : ∀ m, OrientedQuadStep (seq m) (seq (m + 1))) :
    ∀ m, (seq m).1 + (seq m).2 = N + m := by
  intro m
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    have := (hstep m).add_eq
    omega

end InvolutiveSymmetry

/-! ### Part (2): Finite-cluster exponential decay -/

section FiniteClusterDecay

private lemma mem_globalSurvival_of_right_chain {rate : ℝ} {T d K C N Q : ℕ}
    (hT : 1 ≤ T) (hd : 1 ≤ d) (hN : 1 ≤ N) (hQ : N * (C * T + 7) ≤ Q)
    {ω : ContactGraphicalSample ℤ} {zN zQ : ℤ}
    (hp0N : (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate
      0 0 ((2 * N * T : ℕ) : ℝ) zN)
    (hpNQ : (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate
      ((2 * N * T : ℕ) : ℝ) zN ((2 * Q * T : ℕ) : ℝ) zQ)
    (hzN : -((C * (2 * N * T) : ℕ) : ℤ) ≤ zN)
    (hzQ : zQ ≤ 0)
    (hchain : ∃ (z₀ : ℕ × ℕ) (seq : ℕ → ℕ × ℕ),
      z₀.1 + z₀.2 = N ∧ seq 0 = z₀ ∧
      (∀ m, OrientedQuadStep (seq m) (seq (m + 1))) ∧
      ∀ m, blockGoodAt rate T d K
        ((-((C * (2 * N * T) : ℕ) : ℤ) - 3 * (N : ℤ) * (d : ℤ) - 2 * (d : ℤ)) +
          macroX d (seq m))
        (0 + macroT T (seq m)) ω) :
    ω ∈ globalSurvivalEvent intLineGraph rate {0} := by
  obtain ⟨z₀, seq, hz₀, hseq0, hstep, hgood⟩ := hchain
  let x₀ : ℤ := -((C * (2 * N * T) : ℕ) : ℤ) - 3 * (N : ℤ) * (d : ℤ) - 2 * (d : ℤ)
  obtain ⟨u, a, hu, ha0, ha_ge, hpaths⟩ :=
    hasOpenPathIn_chain_of_macro_seq (x₀ := x₀) (t₀ := 0) hseq0 hstep hgood
  have hadd : ∀ m, (seq m).1 + (seq m).2 = N + m :=
    orientedSeq_add_eq (hseq0.symm ▸ hz₀) hstep
  have hQN_ge : 1 ≤ Q - N := by
    have : N * 7 ≤ Q := (Nat.mul_le_mul_left N (Nat.le_add_left 7 (C * T))).trans hQ
    omega
  have ht0 : 0 + macroT T (seq 0) = 2 * N * T := by
    rw [zero_add, macroT_def, hseq0, hz₀]; ring
  have htQN : 0 + macroT T (seq (Q - N)) = 2 * Q * T := by
    rw [zero_add, macroT_def, hadd (Q - N)]
    have hle : N ≤ Q := by
      have : N * 7 ≤ Q := (Nat.mul_le_mul_left N (Nat.le_add_left 7 (C * T))).trans hQ
      omega
    rw [Nat.add_sub_of_le hle]; ring
  have ha0_le : a 0 ≤ zN := by
    rw [ha0]
    have hX0 : macroX d z₀ ≤ 3 * (N : ℤ) * (d : ℤ) := by
      rw [macroX_def]
      have h1 : 3 * z₀.1 + 2 * z₀.2 ≤ 3 * N := by omega
      have h2 : ((3 * z₀.1 + 2 * z₀.2 : ℕ) : ℤ) ≤ 3 * (N : ℤ) := by exact_mod_cast h1
      nlinarith
    have hu2 : u ≤ x₀ + macroX d z₀ + 2 * (d : ℤ) := hu.2
    dsimp only [x₀] at hu2
    omega
  have haQN_ge : 0 ≤ a (Q - N) := by
    have h1 := (ha_ge (Q - N) hQN_ge).1
    have hXQN : 2 * (Q : ℤ) * (d : ℤ) ≤ macroX d (seq (Q - N)) := by
      rw [macroX_def]
      have hle : N ≤ Q := by
        have : N * 7 ≤ Q := (Nat.mul_le_mul_left N (Nat.le_add_left 7 (C * T))).trans hQ
        omega
      have hs := hadd (Q - N)
      have h2 : 2 * Q ≤ 3 * (seq (Q - N)).1 + 2 * (seq (Q - N)).2 := by omega
      have h3 : 2 * (Q : ℤ) ≤ ((3 * (seq (Q - N)).1 + 2 * (seq (Q - N)).2 : ℕ) : ℤ) := by
        exact_mod_cast h2
      nlinarith
    have hCT : ((C * (2 * N * T) : ℕ) : ℤ) ≤
        2 * (C : ℤ) * (N : ℤ) * (T : ℤ) * (d : ℤ) := by
      have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
      have hnn : (0 : ℤ) ≤ 2 * (C : ℤ) * (N : ℤ) * (T : ℤ) := by positivity
      have heq : ((C * (2 * N * T) : ℕ) : ℤ) = 2 * (C : ℤ) * (N : ℤ) * (T : ℤ) := by
        push_cast; ring
      rw [heq]; nlinarith
    have hQ_int : (N : ℤ) * ((C : ℤ) * (T : ℤ) + 7) ≤ (Q : ℤ) := by exact_mod_cast hQ
    have hN_int : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
    have hd_int : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
    dsimp only [x₀] at h1
    nlinarith
  have hp_chain_0QN : (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate
      ((2 * N * T : ℕ) : ℝ) (a 0) ((2 * Q * T : ℕ) : ℝ) (a (Q - N)) := by
    have h := (hpaths 0 (Q - N) (Nat.zero_le _)).to_intLineGraph
    rwa [ht0, htQN] at h
  have hp_cross : (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate
      ((2 * N * T : ℕ) : ℝ) zN ((2 * Q * T : ℕ) : ℝ) (a (Q - N)) :=
    (hasOpenPath_cross_left_right hp_chain_0QN hpNQ ha0_le (hzQ.trans haQN_ge)).2
  have hp0QN : (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate
      0 0 ((2 * Q * T : ℕ) : ℝ) (a (Q - N)) :=
    hp0N.trans hp_cross
  rw [mem_globalSurvivalEvent_iff]
  intro τ hτ
  let m : ℕ := max (Q - N) (Nat.ceil τ)
  have hm_ge : Q - N ≤ m := le_max_left _ _
  have hm_τ : τ ≤ ((0 + macroT T (seq m) : ℕ) : ℝ) := by
    have h1 : τ ≤ (Nat.ceil τ : ℝ) := Nat.le_ceil τ
    have h2 : Nat.ceil τ ≤ m := le_max_right _ _
    have h3 : m ≤ 0 + macroT T (seq m) := by
      rw [zero_add, macroT_def, hadd m]
      have : m ≤ N + m := Nat.le_add_left m N
      nlinarith
    have h4 : (Nat.ceil τ : ℝ) ≤ ((0 + macroT T (seq m) : ℕ) : ℝ) := by
      exact_mod_cast h2.trans h3
    exact h1.trans h4
  have hp_tail : (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate
      ((2 * Q * T : ℕ) : ℝ) (a (Q - N)) ((0 + macroT T (seq m) : ℕ) : ℝ) (a m) := by
    have h := (hpaths (Q - N) m hm_ge).to_intLineGraph
    rwa [htQN] at h
  have hp_full : (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate
      0 0 ((0 + macroT T (seq m) : ℕ) : ℝ) (a m) :=
    hp0QN.trans hp_tail
  obtain ⟨w, hpw, _⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid hτ hm_τ).mp hp_full
  exact ⟨w, 0, Set.mem_singleton 0, hpw⟩

/-- Part (2) of the Kuczek–Liggett supercritical 1D theorem: finite clusters started from `{0}`
have exponentially decaying survival times. -/
theorem exists_finite_cluster_exp_decay_proof {rate : ℝ}
    (hrate : contactCritRate intLineGraph 0 < ENNReal.ofReal rate) :
    ∃ c_fin > 0, ∀ t > 0,
      (contactGraphicalMeasure ℤ).real
        {ω | ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t).Nonempty ∧
          ω ∉ globalSurvivalEvent intLineGraph rate {0}} ≤
        Real.exp (-c_fin * t) := by
  let P := contactGraphicalMeasure ℤ
  have hlt_top := contactCritRate_intLineGraph_lt_top 0
  have hhalf := half_le_contactCritRate_intLineGraph 0
  have hrate_pos : 0 < rate := by
    have h1 : (contactCritRate intLineGraph 0).toReal < rate :=
      (ENNReal.lt_ofReal_iff_toReal_lt hlt_top.ne).mp hrate
    have h2 : (1 : ℝ) / 2 ≤ (contactCritRate intLineGraph 0).toReal := by
      simpa using ENNReal.toReal_mono hlt_top.ne hhalf
    linarith
  have hpos_glob : 0 < P.real (globalSurvivalEvent intLineGraph rate {0}) := by
    change 0 < (contactGraphicalMeasure ℤ).real (globalSurvivalEvent intLineGraph rate {0})
    rw [contactGraphicalMeasure_real_globalSurvivalEvent_singleton_eq]
    exact contactThetaVert_pos_of_contactCritRate_lt intLineGraph hrate_pos.le hrate
  obtain ⟨T, d, K, hT, hd, _, hrenorm⟩ := exists_tilted_macro_renormalization hrate
  obtain ⟨C, hC, hbarR⟩ := exists_linear_speed_right_bound hrate_pos
  let L : ℕ := C * T + 7
  have hL_ge : 8 ≤ L := by dsimp [L]; nlinarith
  let t₀ : ℝ := ((16 * L * T : ℕ) : ℝ)
  have ht₀_pos : 0 < t₀ := by
    dsimp [t₀]; exact_mod_cast (by nlinarith : 0 < 16 * L * T)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt2 : Real.log 2 < 2 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [Real.add_one_le_exp (2 : ℝ)])
  let c_large : ℝ := Real.log 2 / t₀
  have hc_large_pos : 0 < c_large := div_pos hlog2_pos ht₀_pos
  have hlarge : ∀ t : ℝ, t₀ ≤ t →
      P.real {ω | ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t).Nonempty ∧
        ω ∉ globalSurvivalEvent intLineGraph rate {0}} ≤ Real.exp (-c_large * t) := by
    intro t ht
    have h2T_pos : (0 : ℝ) < 2 * (T : ℝ) := by
      have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      linarith
    let Q : ℕ := Nat.floor (t / (2 * (T : ℝ)))
    have hQ_ge : 8 * L ≤ Q := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ h2T_pos]
      have ht₀_eq : t₀ = (8 * (L : ℝ)) * (2 * (T : ℝ)) := by dsimp [t₀]; push_cast; ring
      push_cast; linarith
    let N : ℕ := Q / L
    have hN_ge : 8 ≤ N := by
      dsimp [N]
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hNL_le : N * L ≤ Q := Nat.div_mul_le_self Q L
    have hQ_lt : Q < (N + 1) * L := by
      have h1 := Nat.div_add_mod Q L
      have h2 := Nat.mod_lt Q (by omega : 0 < L)
      dsimp [N] at h1 ⊢
      nlinarith
    let t_N : ℕ := 2 * N * T
    let t_Q : ℕ := 2 * Q * T
    have htN_le_tQ : (t_N : ℝ) ≤ (t_Q : ℝ) := by
      exact_mod_cast (by
        have : N ≤ Q := by nlinarith
        dsimp [t_N, t_Q]; nlinarith : t_N ≤ t_Q)
    have htQ_le_t : (t_Q : ℝ) ≤ t := by
      have h1 : (Q : ℝ) ≤ t / (2 * (T : ℝ)) :=
        Nat.floor_le (div_nonneg (ht₀_pos.le.trans ht) h2T_pos.le)
      have h2 := (le_div_iff₀ h2T_pos).mp h1
      have heq : (t_Q : ℝ) = (Q : ℝ) * (2 * (T : ℝ)) := by dsimp [t_Q]; push_cast; ring
      linarith
    have ht_lt : t < ((2 * (Q + 1) * T : ℕ) : ℝ) := by
      have h1 : t / (2 * (T : ℝ)) < (Q : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 := (div_lt_iff₀ h2T_pos).mp h1
      have heq : ((2 * (Q + 1) * T : ℕ) : ℝ) = ((Q : ℝ) + 1) * (2 * (T : ℝ)) := by
        push_cast; ring
      linarith
    let x₀ : ℤ := -((C * t_N : ℕ) : ℤ) - 3 * (N : ℤ) * (d : ℤ) - 2 * (d : ℤ)
    let B_barR : Set (ContactGraphicalSample ℤ) :=
      {ω | ∃ s ∈ Set.Icc (0 : ℝ) (t_N : ℝ), ∃ u ≤ (0 : ℤ),
        ∃ v ≥ ((C * t_N : ℕ) : ℤ),
        (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate 0 u s v}
    let B_barL : Set (ContactGraphicalSample ℤ) := comapGraphicalSample Neg.neg ⁻¹' B_barR
    let B_goodR : Set (ContactGraphicalSample ℤ) :=
      {ω | ¬ ∃ (z₀ : ℕ × ℕ) (seq : ℕ → ℕ × ℕ),
        z₀.1 + z₀.2 = N ∧ seq 0 = z₀ ∧
        (∀ m, OrientedQuadStep (seq m) (seq (m + 1))) ∧
        ∀ m, blockGoodAt rate T d K (x₀ + macroX d (seq m)) (0 + macroT T (seq m)) ω}
    let B_goodL : Set (ContactGraphicalSample ℤ) := comapGraphicalSample Neg.neg ⁻¹' B_goodR
    let FinEv : Set (ContactGraphicalSample ℤ) :=
      {ω | ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t).Nonempty ∧
        ω ∉ globalSurvivalEvent intLineGraph rate {0}}
    have hsub : FinEv ⊆ (B_barR ∪ B_barL) ∪ (B_goodR ∪ B_goodL) := by
      intro ω ⟨⟨y, x, hx, hp0t⟩, hnotglob⟩
      have hx0 : x = 0 := Set.mem_singleton_iff.mp hx
      subst hx0
      by_contra hnone
      simp only [Set.mem_union, not_or] at hnone
      obtain ⟨⟨hnbR, hnbL⟩, ⟨hngR, hngL⟩⟩ := hnone
      obtain ⟨zQ, hp0Q, _⟩ :=
        (HarrisEnv.hasOpenPath_iff_exists_mid (Nat.cast_nonneg t_Q) htQ_le_t).mp hp0t
      obtain ⟨zN, hp0N, hpNQ⟩ :=
        (HarrisEnv.hasOpenPath_iff_exists_mid (Nat.cast_nonneg t_N) htN_le_tQ).mp hp0Q
      have hchainR : ∃ (z₀ : ℕ × ℕ) (seq : ℕ → ℕ × ℕ),
          z₀.1 + z₀.2 = N ∧ seq 0 = z₀ ∧
          (∀ m, OrientedQuadStep (seq m) (seq (m + 1))) ∧
          ∀ m, blockGoodAt rate T d K (x₀ + macroX d (seq m)) (0 + macroT T (seq m)) ω := by
        by_contra hc; exact hngR hc
      have hchainL : ∃ (z₀ : ℕ × ℕ) (seq : ℕ → ℕ × ℕ),
          z₀.1 + z₀.2 = N ∧ seq 0 = z₀ ∧
          (∀ m, OrientedQuadStep (seq m) (seq (m + 1))) ∧
          ∀ m, blockGoodAt rate T d K (x₀ + macroX d (seq m)) (0 + macroT T (seq m))
            (comapGraphicalSample Neg.neg ω) := by
        by_contra hc; exact hngL hc
      have hzN_hi : zN ≤ ((C * t_N : ℕ) : ℤ) := by
        by_contra hgt
        exact hnbR ⟨(t_N : ℝ), ⟨Nat.cast_nonneg t_N, le_rfl⟩,
          0, le_rfl, zN, by omega, hp0N⟩
      have hzN_lo : -((C * t_N : ℕ) : ℤ) ≤ zN := by
        by_contra hlt
        have hp0N_neg : (canonicalHarrisEnv rate (comapGraphicalSample Neg.neg ω)).HasOpenPath
            intLineGraph rate 0 0 (t_N : ℝ) (-zN) := by
          rw [hasOpenPath_comap_neg_iff, neg_zero, neg_neg]
          exact hp0N
        exact hnbL ⟨(t_N : ℝ), ⟨Nat.cast_nonneg t_N, le_rfl⟩,
          0, le_rfl, -zN, by omega, hp0N_neg⟩
      rcases le_total zQ 0 with hzQ_le | hzQ_ge
      · exact hnotglob (mem_globalSurvival_of_right_chain hT hd (by omega) hNL_le
          hp0N hpNQ hzN_lo hzQ_le hchainR)
      · have hp0N' : (canonicalHarrisEnv rate (comapGraphicalSample Neg.neg ω)).HasOpenPath
            intLineGraph rate 0 0 (t_N : ℝ) (-zN) := by
          rw [hasOpenPath_comap_neg_iff, neg_zero, neg_neg]; exact hp0N
        have hpNQ' : (canonicalHarrisEnv rate (comapGraphicalSample Neg.neg ω)).HasOpenPath
            intLineGraph rate (t_N : ℝ) (-zN) (t_Q : ℝ) (-zQ) := by
          rw [hasOpenPath_comap_neg_iff, neg_neg, neg_neg]; exact hpNQ
        have hzN_neg : -((C * (2 * N * T) : ℕ) : ℤ) ≤ -zN := by
          dsimp only [t_N] at hzN_hi; omega
        have hglob' := mem_globalSurvival_of_right_chain hT hd (by omega) hNL_le
          hp0N' hpNQ' hzN_neg (by omega) hchainL
        refine hnotglob ?_
        rw [mem_globalSurvivalEvent_iff] at hglob' ⊢
        intro τ hτ
        obtain ⟨v, u, hu, hp⟩ := hglob' τ hτ
        rw [Set.mem_singleton_iff] at hu
        subst hu
        rw [hasOpenPath_comap_neg_iff, neg_zero] at hp
        exact ⟨-v, 0, Set.mem_singleton 0, hp⟩
    have hhalf_pow : Real.exp (-(t_N : ℝ)) ≤ (1 / 2 : ℝ) ^ N := by
      have hrhs : (1 / 2 : ℝ) ^ N = Real.exp (-(N : ℝ) * Real.log 2) := by
        rw [one_div, inv_pow, neg_mul, Real.exp_neg, mul_comm, Real.exp_mul,
          Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      rw [hrhs]
      refine Real.exp_le_exp.mpr ?_
      have htN_eq : (t_N : ℝ) = 2 * (N : ℝ) * (T : ℝ) := by dsimp [t_N]; push_cast; ring
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      rw [htN_eq]
      nlinarith
    have hP_barR : P.real B_barR ≤ (1 / 2 : ℝ) ^ N := ((hbarR t_N).2).trans hhalf_pow
    have hP_barL : P.real B_barL ≤ (1 / 2 : ℝ) ^ N := by
      change (contactGraphicalMeasure ℤ).real (comapGraphicalSample Neg.neg ⁻¹' B_barR) ≤ _
      rw [measureReal_preimage_comap_invol neg_involutive]
      exact hP_barR
    have hP_goodR : P.real B_goodR ≤ (1 / 2 : ℝ) ^ N := hrenorm N (by omega) x₀ 0
    have hP_goodL : P.real B_goodL ≤ (1 / 2 : ℝ) ^ N := by
      change (contactGraphicalMeasure ℤ).real (comapGraphicalSample Neg.neg ⁻¹' B_goodR) ≤ _
      rw [measureReal_preimage_comap_invol neg_involutive]
      exact hP_goodR
    have hsum4 : P.real FinEv ≤ 4 * (1 / 2 : ℝ) ^ N := by
      have h1 := measureReal_mono hsub (measure_ne_top P _)
      have h2 := measureReal_union_le (μ := P) (B_barR ∪ B_barL) (B_goodR ∪ B_goodL)
      have h3 := measureReal_union_le (μ := P) B_barR B_barL
      have h4 := measureReal_union_le (μ := P) B_goodR B_goodL
      linarith
    refine hsum4.trans ?_
    have h4_eq : 4 * (1 / 2 : ℝ) ^ N = Real.exp ((2 - (N : ℝ)) * Real.log 2) := by
      rw [sub_mul, Real.exp_sub, mul_comm (2 : ℝ), Real.exp_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm (N : ℝ), Real.exp_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_two, Real.rpow_natCast]
      rw [one_div, inv_pow, div_eq_mul_inv]
      norm_num
    rw [h4_eq]
    refine Real.exp_le_exp.mpr ?_
    have hQ1_le : 2 * (Q + 1) * T ≤ 4 * N * L * T := by
      have h1 : Q + 1 ≤ 2 * N * L := by nlinarith
      nlinarith
    have ht_le_N : t ≤ (N : ℝ) * (t₀ / 2) := by
      have h1 : ((2 * (Q + 1) * T : ℕ) : ℝ) ≤ ((4 * N * L * T : ℕ) : ℝ) := by
        exact_mod_cast hQ1_le
      have h2 : ((4 * N * L * T : ℕ) : ℝ) = (N : ℝ) * (t₀ / 4) := by
        dsimp [t₀]; push_cast; ring
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
    have hct : c_large * t ≤ ((N : ℝ) / 2) * Real.log 2 := by
      have h1 : c_large * t ≤ c_large * ((N : ℝ) * (t₀ / 2)) :=
        mul_le_mul_of_nonneg_left ht_le_N hc_large_pos.le
      have h2 : c_large * ((N : ℝ) * (t₀ / 2)) = ((N : ℝ) / 2) * Real.log 2 := by
        dsimp [c_large]; field_simp [ht₀_pos.ne']
      linarith
    have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
    nlinarith
  let q : ℝ := P.real (globalSurvivalEvent intLineGraph rate {0})ᶜ
  have hq_lt1 : q < 1 := by
    have hcompl := probReal_compl_eq_one_sub (μ := P)
      (measurableSet_globalSurvivalEvent intLineGraph rate {0})
    dsimp [q]; rw [hcompl]; linarith
  let c_fin : ℝ := if 0 < q then min c_large (-Real.log q / t₀) else c_large
  have hc_fin_pos : 0 < c_fin := by
    dsimp [c_fin]
    split_ifs with hq
    · refine lt_min hc_large_pos (div_pos ?_ ht₀_pos)
      exact neg_pos.mpr (Real.log_neg hq hq_lt1)
    · exact hc_large_pos
  refine ⟨c_fin, hc_fin_pos, fun t ht ↦ ?_⟩
  by_cases htl : t₀ ≤ t
  · refine (hlarge t htl).trans (Real.exp_le_exp.mpr ?_)
    have hcle : c_fin ≤ c_large := by
      dsimp [c_fin]; split_ifs with hq
      · exact min_le_left _ _
      · exact le_rfl
    nlinarith
  · let FinEv : Set (ContactGraphicalSample ℤ) :=
      {ω | ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t).Nonempty ∧
        ω ∉ globalSurvivalEvent intLineGraph rate {0}}
    have hsub_q : FinEv ⊆ (globalSurvivalEvent intLineGraph rate {0})ᶜ := fun _ hω ↦ hω.2
    have hle_q : P.real FinEv ≤ q := measureReal_mono hsub_q (measure_ne_top P _)
    refine hle_q.trans ?_
    by_cases hq : 0 < q
    · have hcle : c_fin ≤ -Real.log q / t₀ := by
        dsimp [c_fin]; rw [ite_eq_left hq]; exact min_le_right _ _
      have hlog_le : Real.log q ≤ -c_fin * t := by
        have h1 : c_fin * t ≤ (-Real.log q / t₀) * t₀ := by
          have h2 : c_fin * t ≤ c_fin * t₀ :=
            mul_le_mul_of_nonneg_left (le_of_not_ge htl) hc_fin_pos.le
          have h3 : c_fin * t₀ ≤ (-Real.log q / t₀) * t₀ :=
            mul_le_mul_of_nonneg_right hcle ht₀_pos.le
          exact h2.trans h3
        have h4 : (-Real.log q / t₀) * t₀ = -Real.log q := div_mul_cancel₀ _ ht₀_pos.ne'
        linarith
      calc q = Real.exp (Real.log q) := (Real.exp_log hq).symm
        _ ≤ Real.exp (-c_fin * t) := Real.exp_le_exp.mpr hlog_le
    · linarith [Real.exp_pos (-c_fin * t)]

end FiniteClusterDecay

/-! ### Part (3): Exponential expected extinction time on finite path graphs -/

section PathGraphExtinction

private lemma integrableOn_pathGraph_surv_Ioi (n : ℕ) {rate : ℝ} (hrate : 0 < rate) :
    IntegrableOn (fun t : ℝ ↦ (contactGraphicalMeasure (Fin (n + 1))).real
      {ω | ((canonicalHarrisEnv rate ω).infectedSet
        (pathGraph (n + 1)) rate Set.univ t).Nonempty})
      (Set.Ioi (0 : ℝ)) volume := by
  let V := Fin (n + 1)
  let G := pathGraph (n + 1)
  let P := contactGraphicalMeasure V
  let Surv : ℝ → Set (ContactGraphicalSample V) := fun t ↦
    {ω | ((canonicalHarrisEnv rate ω).infectedSet G rate Set.univ t).Nonempty}
  let f : ℝ → ℝ := fun t ↦ P.real (Surv t)
  have hf_eq_semi : ∀ t ∈ Set.Ioi (0 : ℝ),
      f t = contactSemigroup G rate t contactSurvObs Finset.univ := fun t ht ↦ by
    have h := contactGraphicalMeasure_real_nonempty_infectedSet_eq_contactSemigroup G rate
      Finset.univ (le_of_lt ht)
    simpa only [Finset.coe_univ] using h
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hcont :
        Continuous (fun t : ℝ ↦ contactSemigroup G rate t contactSurvObs Finset.univ) :=
      continuous_jumpSemigroup_eval (contactJumpRate G rate) contactSurvObs Finset.univ
    refine hcont.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hf_eq_semi t ht).symm
  let E : ContactStreamIndex V → Set (ℕ → ℝ) := fun i ↦
    match i with
    | .inl _ => {w : ℕ → ℝ | max (w 0) 0 ≤ 1}
    | .inr _ => {w : ℕ → ℝ | rate < max (w 0) 0}
  have hE_meas : ∀ i : ContactStreamIndex V, MeasurableSet (E i) := by
    intro i
    cases i with
    | inl _ =>
      exact measurableSet_le ((measurable_pi_apply 0).max measurable_const) measurable_const
    | inr _ =>
      exact measurableSet_lt measurable_const ((measurable_pi_apply 0).max measurable_const)
  let U_idx : Finset (ContactStreamIndex V) := Finset.univ
  let W : Set (ContactGraphicalSample V) := (U_idx : Set (ContactStreamIndex V)).pi E
  have hW_meas : MeasurableSet W :=
    MeasurableSet.pi U_idx.countable_toSet fun i _ ↦ hE_meas i
  have hW_disj : ∀ ω ∈ W, ω ∉ Surv 1 := by
    intro ω hω ⟨v, u, _, hp⟩
    have hrec_u : recoveryArrival u 0 ω ∈ Set.Icc (0 : ℝ) 1 := by
      have h1 : max (ω (.inl u) 0) 0 ≤ 1 := hω (.inl u) (by simp [U_idx])
      have heq : recoveryArrival u 0 ω = max (ω (.inl u) 0) 0 := by
        simp [recoveryArrival_def, streamArrival_def, streamPartialSum_succ, streamPartialSum_zero]
      rw [heq]
      exact ⟨le_max_right _ _, h1⟩
    cases hp with
    | residence _ hfree =>
      exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hfree
        (recoveryArrival v 0 ω) hrec_u ⟨0, rfl⟩
    | @arrowStep _ m _ _ w _ _ hmb _ harrow _ =>
      rw [hasActiveArrow_canonicalHarrisEnv_iff] at harrow
      obtain ⟨_, _, k, hk⟩ := harrow
      have hgt : rate < max (ω (.inr (u, w)) 0) 0 := hω (.inr (u, w)) (by simp [U_idx])
      have hsum_ge : max (ω (.inr (u, w)) 0) 0 ≤
          streamPartialSum (k + 1) (ω (.inr (u, w))) := by
        simpa [streamPartialSum_succ, streamPartialSum_zero] using
          monotone_streamPartialSum (ω (.inr (u, w))) (Nat.succ_le_succ (Nat.zero_le k))
      have hm_gt : 1 < m := by
        rw [← hk, streamArrival_def, ite_eq_left hrate]
        exact (one_lt_div hrate).mpr (hgt.trans_le hsum_ge)
      linarith
  have hE_real : ∀ i : ContactStreamIndex V,
      0 < poissonStreamMeasure.real (E i) ∧ poissonStreamMeasure.real (E i) < 1 := by
    intro i
    cases i with
    | inl _ =>
      have hcompl : {w : ℕ → ℝ | max (w 0) 0 ≤ 1} =
          ({w : ℕ → ℝ | 1 * 1 < max (w 0) 0})ᶜ := by
        ext w; simp [not_lt]
      have hmeas_gt : MeasurableSet {w : ℕ → ℝ | 1 * 1 < max (w 0) 0} :=
        measurableSet_lt measurable_const ((measurable_pi_apply 0).max measurable_const)
      change 0 < poissonStreamMeasure.real {w : ℕ → ℝ | max (w 0) 0 ≤ 1} ∧
        poissonStreamMeasure.real {w : ℕ → ℝ | max (w 0) 0 ≤ 1} < 1
      rw [hcompl, probReal_compl_eq_one_sub hmeas_gt,
        poissonStreamMeasure_real_noMark one_pos zero_le_one]
      have h1 : Real.exp (-1 * 1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have h2 : 0 < Real.exp (-1 * 1) := Real.exp_pos _
      exact ⟨by linarith, by linarith⟩
    | inr _ =>
      have heq : {w : ℕ → ℝ | rate < max (w 0) 0} =
          {w : ℕ → ℝ | rate * 1 < max (w 0) 0} := by
        simp [mul_one]
      change 0 < poissonStreamMeasure.real {w : ℕ → ℝ | rate < max (w 0) 0} ∧
        poissonStreamMeasure.real {w : ℕ → ℝ | rate < max (w 0) 0} < 1
      rw [heq, poissonStreamMeasure_real_noMark hrate zero_le_one]
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  let q : ℝ := P.real W
  have hq_eq : q = ∏ i : ContactStreamIndex V, poissonStreamMeasure.real (E i) := by
    dsimp [q, P, W, U_idx]
    rw [Measure.real_def, contactGraphicalMeasure_def,
      Measure.infinitePi_pi _ fun i _ ↦ hE_meas i, ENNReal.toReal_prod]
    rfl
  have hq_pos : 0 < q := by
    rw [hq_eq]
    exact Finset.prod_pos fun i _ ↦ (hE_real i).1
  have hq_lt1 : q < 1 := by
    rw [hq_eq]
    have hne : (Finset.univ : Finset (ContactStreamIndex V)).Nonempty :=
      ⟨Sum.inl ⟨0, Nat.succ_pos n⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, hi₀⟩ := hne
    have hprod_le : ∀ s : Finset (ContactStreamIndex V),
        ∏ i ∈ s, poissonStreamMeasure.real (E i) ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have hp0 : 0 ≤ ∏ i ∈ s, poissonStreamMeasure.real (E i) :=
          Finset.prod_nonneg fun i _ ↦ (hE_real i).1.le
        nlinarith [(hE_real a).1, (hE_real a).2]
    calc ∏ i : ContactStreamIndex V, poissonStreamMeasure.real (E i)
        = poissonStreamMeasure.real (E i₀) *
            ∏ i ∈ Finset.univ.erase i₀, poissonStreamMeasure.real (E i) :=
          (Finset.mul_prod_erase Finset.univ _ hi₀).symm
      _ ≤ poissonStreamMeasure.real (E i₀) * 1 :=
          mul_le_mul_of_nonneg_left (hprod_le _) (hE_real i₀).1.le
      _ < 1 := by rw [mul_one]; exact (hE_real i₀).2
  have hstep : ∀ k : ℕ, f (k + 1 : ℕ) ≤ (1 - q) * f (k : ℕ) := by
    intro k
    have hsub_ae : Surv (k + 1 : ℕ) ≤ᵐ[P]
        (truncateSample rate (k : ℝ≥0) ⁻¹' Surv (k : ℕ)) ∩
        (timeShiftSample rate (k : ℝ≥0) ⁻¹' Wᶜ) := by
      filter_upwards [ae_mem_goodGraphicalSet (V := V),
        ae_noMarkAt_canonicalHarrisEnv (V := V) rate (Nat.cast_nonneg k)] with ω hgood hno
      intro ⟨v, u, _, hp⟩
      have hk_le : ((k : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      obtain ⟨w, hp1, hp2⟩ :=
        (HarrisEnv.hasOpenPath_iff_exists_mid (Nat.cast_nonneg k) hk_le).mp hp
      refine ⟨?_, ?_⟩
      · change ((canonicalHarrisEnv rate (truncateSample rate (k : ℝ≥0) ω)).infectedSet
          G rate Set.univ (k : ℕ)).Nonempty
        exact ⟨w, u, trivial, (hasOpenPath_truncateSample_iff hrate hgood le_rfl).mpr hp1⟩
      · intro hW
        have hno' : (∀ x : V, ((k : ℝ≥0) : ℝ) ∉
              (canonicalHarrisEnv rate ω).recoveries x) ∧
            (∀ x y : V, (((k : ℝ≥0) : ℝ), 0) ∉
              (canonicalHarrisEnv rate ω).arrows x y) := by
          simpa using hno
        have hp2' : (canonicalHarrisEnv rate (timeShiftSample rate (k : ℝ≥0) ω)).HasOpenPath
            G rate 0 w 1 v := by
          rw [hasOpenPath_timeShiftSample_iff hrate hgood hno' le_rfl]
          simpa [Nat.cast_add, Nat.cast_one, add_zero] using hp2
        exact hW_disj _ hW ⟨v, w, trivial, hp2'⟩
    have hm_surv : MeasurableSet (Surv (k : ℕ)) :=
      measurableSet_nonempty_infectedSet G rate Set.univ measurable_const
    have hind := (indepFun_truncateSample_timeShiftSample (V := V) rate
      (k : ℝ≥0)).measure_inter_preimage_eq_mul _ _ hm_surv hW_meas.compl
    have htrunc_eq :
        P (truncateSample rate (k : ℝ≥0) ⁻¹' Surv (k : ℕ)) = P (Surv (k : ℕ)) := by
      refine measure_congr ?_
      filter_upwards [ae_mem_goodGraphicalSet (V := V)] with ω hgood
      simp only [Set.mem_preimage, Surv, Set.mem_ofPred_eq, Set.Nonempty,
        HarrisEnv.mem_infectedSet]
      exact exists_congr fun v ↦ exists_congr fun u ↦ and_congr_right fun _ ↦
        hasOpenPath_truncateSample_iff hrate hgood le_rfl
    have hshift_eq : P (timeShiftSample rate (k : ℝ≥0) ⁻¹' Wᶜ) = P Wᶜ :=
      (measurePreserving_timeShiftSample rate (k : ℝ≥0)).measure_preimage
        hW_meas.compl.nullMeasurableSet
    have hle_enn : P (Surv (k + 1 : ℕ)) ≤ P (Surv (k : ℕ)) * P Wᶜ := by
      calc P (Surv (k + 1 : ℕ))
          ≤ P ((truncateSample rate (k : ℝ≥0) ⁻¹' Surv (k : ℕ)) ∩
              (timeShiftSample rate (k : ℝ≥0) ⁻¹' Wᶜ)) := measure_mono_ae hsub_ae
        _ = P (truncateSample rate (k : ℝ≥0) ⁻¹' Surv (k : ℕ)) *
              P (timeShiftSample rate (k : ℝ≥0) ⁻¹' Wᶜ) := hind
        _ = P (Surv (k : ℕ)) * P Wᶜ := by rw [htrunc_eq, hshift_eq]
    have hle_real := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _)) hle_enn
    rw [ENNReal.toReal_mul] at hle_real
    have hcompl : P.real Wᶜ = 1 - q := probReal_compl_eq_one_sub hW_meas
    change P.real (Surv (k + 1 : ℕ)) ≤ (1 - q) * P.real (Surv (k : ℕ))
    rw [Measure.real_def, Measure.real_def]
    rw [Measure.real_def] at hcompl
    rw [hcompl, mul_comm] at hle_real
    exact hle_real
  have hpow : ∀ k : ℕ, f (k : ℕ) ≤ (1 - q) ^ k := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero]
      exact (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq
        (by simp [Measure.real_def])
    | succ k ih =>
      calc f (k + 1 : ℕ) ≤ (1 - q) * f (k : ℕ) := hstep k
        _ ≤ (1 - q) * (1 - q) ^ k := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - q) ^ (k + 1) := by rw [pow_succ']
  let α : ℝ := -Real.log (1 - q)
  have hα_pos : 0 < α := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hdom_int : IntegrableOn (fun t : ℝ ↦ Real.exp α * Real.exp (-α * t))
      (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα_pos) 0).const_mul (Real.exp α)
  refine hdom_int.mono' hf_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  let k : ℕ := Nat.floor t
  have hk_le : (k : ℝ) ≤ t := Nat.floor_le (le_of_lt ht)
  have ht_lt : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
  have hmono_t : f t ≤ f (k : ℕ) := by
    refine measureReal_mono ?_ (measure_ne_top P _)
    intro ω ⟨v, u, _, hp⟩
    obtain ⟨w, hp1, _⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid (Nat.cast_nonneg k) hk_le).mp hp
    exact ⟨w, u, trivial, hp1⟩
  refine hmono_t.trans ((hpow k).trans ?_)
  have h1q_pow : (1 - q) ^ k = Real.exp (-α * (k : ℝ)) := by
    dsimp [α]
    rw [neg_neg, Real.exp_mul, Real.exp_log (by linarith : 0 < 1 - q), Real.rpow_natCast]
  rw [h1q_pow, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith

private lemma three_halves_le_contactExpectedExtinctionTime_pathGraph {n : ℕ} (hn : 1 ≤ n)
    {rate : ℝ} (hrate : 0 < rate) :
    (3 / 2 : ℝ) ≤ contactExpectedExtinctionTime (pathGraph (n + 1)) rate := by
  let V := Fin (n + 1)
  let G := pathGraph (n + 1)
  let P := contactGraphicalMeasure V
  let v₀ : V := ⟨0, Nat.succ_pos n⟩
  let v₁ : V := ⟨1, by omega⟩
  have hv_ne : (Sum.inl v₀ : ContactStreamIndex V) ≠ Sum.inl v₁ := by
    intro h; injection h with h'; exact absurd (congrArg Fin.val h') (by norm_num)
  have hf_int := integrableOn_pathGraph_surv_Ioi n hrate
  let g : ℝ → ℝ := fun t ↦ 2 * Real.exp (-1 * t) - Real.exp (-2 * t)
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume :=
    ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul 2).sub
      (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0)
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), g t ≤ P.real
      {ω | ((canonicalHarrisEnv rate ω).infectedSet G rate Set.univ t).Nonempty} := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    let U : Set (ℕ → ℝ) := {w : ℕ → ℝ | 1 * t < max (w 0) 0}
    have hU_meas : MeasurableSet U :=
      measurableSet_lt measurable_const ((measurable_pi_apply 0).max measurable_const)
    let A₀ : Set (ContactGraphicalSample V) := (fun ω ↦ ω (Sum.inl v₀)) ⁻¹' U
    let A₁ : Set (ContactGraphicalSample V) := (fun ω ↦ ω (Sum.inl v₁)) ⁻¹' U
    have hA₀_meas : MeasurableSet A₀ := measurable_pi_apply (Sum.inl v₀) hU_meas
    have hA₁_meas : MeasurableSet A₁ := measurable_pi_apply (Sum.inl v₁) hU_meas
    have hsub : A₀ ∪ A₁ ⊆
        {ω | ((canonicalHarrisEnv rate ω).infectedSet G rate Set.univ t).Nonempty} := by
      have hfree_of : ∀ (v : V) (ω : ContactGraphicalSample V),
          ω (Sum.inl v) ∈ U →
          ((canonicalHarrisEnv rate ω).infectedSet G rate Set.univ t).Nonempty := by
        intro v ω hω
        refine ⟨v, v, trivial, .residence ht0 ?_⟩
        rw [HarrisEnv.isRecoveryFree_iff]
        rintro τ ⟨_, hτt⟩ ⟨k, rfl⟩
        have hsum_ge : max (ω (Sum.inl v) 0) 0 ≤
            streamPartialSum (k + 1) (ω (Sum.inl v)) := by
          simpa [streamPartialSum_succ, streamPartialSum_zero] using
            monotone_streamPartialSum (ω (Sum.inl v)) (Nat.succ_le_succ (Nat.zero_le k))
        have hgt : t < recoveryArrival v k ω := by
          have h1 : t < max (ω (Sum.inl v) 0) 0 := by simpa [U, one_mul] using hω
          simp only [recoveryArrival_def, streamArrival_def, ite_eq_left one_pos, div_one]
          exact h1.trans_le hsum_ge
        linarith
      rintro ω (h0 | h1)
      · exact hfree_of v₀ ω h0
      · exact hfree_of v₁ ω h1
    have hPA₀ : P.real A₀ = Real.exp (-1 * t) := by
      rw [Measure.real_def, show P A₀ = Measure.map (fun ω ↦ ω (Sum.inl v₀)) P U from
        (Measure.map_apply (measurable_pi_apply (Sum.inl v₀)) hU_meas).symm]
      dsimp only [P]
      rw [contactGraphicalMeasure_def, Measure.infinitePi_map_eval]
      exact poissonStreamMeasure_real_noMark one_pos ht0
    have hPA₁ : P.real A₁ = Real.exp (-1 * t) := by
      rw [Measure.real_def, show P A₁ = Measure.map (fun ω ↦ ω (Sum.inl v₁)) P U from
        (Measure.map_apply (measurable_pi_apply (Sum.inl v₁)) hU_meas).symm]
      dsimp only [P]
      rw [contactGraphicalMeasure_def, Measure.infinitePi_map_eval]
      exact poissonStreamMeasure_real_noMark one_pos ht0
    have hPinter : P.real (A₀ ∩ A₁) = Real.exp (-2 * t) := by
      have heq : A₀ ∩ A₁ =
          (fun ω : ContactGraphicalSample V ↦ (ω (Sum.inl v₀), ω (Sum.inl v₁))) ⁻¹'
            (U ×ˢ U) := rfl
      rw [Measure.real_def, heq,
        ← Measure.map_apply
          ((measurable_pi_apply (Sum.inl v₀)).prodMk (measurable_pi_apply (Sum.inl v₁)))
          (hU_meas.prod hU_meas)]
      dsimp only [P]
      rw [contactGraphicalMeasure_def, Measure.infinitePi_map_eval_prod hv_ne,
        Measure.prod_prod, ENNReal.toReal_mul]
      have hU_val : poissonStreamMeasure.real U = Real.exp (-1 * t) :=
        poissonStreamMeasure_real_noMark one_pos ht0
      rw [← Measure.real_def, hU_val, ← Real.exp_add]
      congr 1; ring
    have hunion : P.real (A₀ ∪ A₁) = P.real A₀ + P.real A₁ - P.real (A₀ ∩ A₁) := by
      have h := measureReal_union_add_inter (μ := P) (s := A₀) hA₁_meas
      linarith
    calc g t = 2 * Real.exp (-1 * t) - Real.exp (-2 * t) := rfl
      _ = P.real (A₀ ∪ A₁) := by rw [hunion, hPA₀, hPA₁, hPinter]; ring
      _ ≤ P.real {ω | ((canonicalHarrisEnv rate ω).infectedSet G rate Set.univ t).Nonempty} :=
          measureReal_mono hsub (measure_ne_top P _)
  have hint_g : ∫ t in Set.Ioi (0 : ℝ), g t = 3 / 2 := by
    have h1 := integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) (0 : ℝ)
    have h2 := integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) (0 : ℝ)
    rw [integral_sub ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul 2)
        (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0),
      integral_const_mul, h1, h2]
    norm_num
  rw [contactExpectedExtinctionTime_eq_integral_graphical]
  calc (3 / 2 : ℝ) = ∫ t in Set.Ioi (0 : ℝ), g t := hint_g.symm
    _ ≤ ∫ t in Set.Ioi (0 : ℝ), P.real
          {ω | ((canonicalHarrisEnv rate ω).infectedSet G rate Set.univ t).Nonempty} :=
        setIntegral_mono_on hg_int hf_int measurableSet_Ioi hpt

/-- Deterministic alternating bridge chaining inside `[0, R]`: given `M` alternating rightward and
reflected leftward macro-block chains of level `H ≥ 15`, there is a `[0, R]`-confined open path
from time `2 * H * T` to time `2 * H * T + M * (4 * H * T)`. -/
private lemma exists_confined_path_of_bridges {rate : ℝ} {T d K H M : ℕ}
    (hd : 1 ≤ d) (hH : 15 ≤ H) (hM : 1 ≤ M)
    {ω : ContactGraphicalSample ℤ}
    (hbridges : ∀ m < M,
      ∃ (z₀ : ℕ × ℕ) (seq : ℕ → ℕ × ℕ),
        z₀.1 + z₀.2 = H ∧ seq 0 = z₀ ∧
        (∀ k, OrientedQuadStep (seq k) (seq (k + 1))) ∧
        ∀ k, blockGoodAt rate T d K
          ((K : ℤ) + macroX d (seq k)) (m * (4 * H * T) + macroT T (seq k))
          (if m % 2 = 0 then ω
           else comapGraphicalSample (fun x : ℤ ↦ ((15 * H * d + 2 * K : ℕ) : ℤ) - x) ω)) :
    ∃ u v : ℤ,
      HasOpenPathIn (canonicalHarrisEnv rate ω) rate 0 ((15 * H * d + 2 * K : ℕ) : ℤ)
        ((2 * H * T : ℕ) : ℝ) u ((2 * H * T + M * (4 * H * T) : ℕ) : ℝ) v := by
  let R : ℕ := 15 * H * d + 2 * K
  let Δ : ℕ := 4 * H * T
  have hsingle : ∀ m < M,
      ∃ (p₀ p₁ p₂ : ℤ),
        (m % 2 = 0 →
          p₀ ≤ (K : ℤ) + 3 * (H : ℤ) * (d : ℤ) + 2 * (d : ℤ) ∧
          (K : ℤ) + 6 * (H : ℤ) * (d : ℤ) - 7 * (d : ℤ) ≤ p₁ ∧
          p₁ ≤ (K : ℤ) + 9 * (H : ℤ) * (d : ℤ) - 2 * (d : ℤ) ∧
          (K : ℤ) + 10 * (H : ℤ) * (d : ℤ) - 7 * (d : ℤ) ≤ p₂) ∧
        (m % 2 ≠ 0 →
          (K : ℤ) + 12 * (H : ℤ) * (d : ℤ) - 2 * (d : ℤ) ≤ p₀ ∧
          (K : ℤ) + 6 * (H : ℤ) * (d : ℤ) + 2 * (d : ℤ) ≤ p₁ ∧
          p₁ ≤ (K : ℤ) + 9 * (H : ℤ) * (d : ℤ) + 7 * (d : ℤ) ∧
          p₂ ≤ (K : ℤ) + 5 * (H : ℤ) * (d : ℤ) + 7 * (d : ℤ)) ∧
        HasOpenPathIn (canonicalHarrisEnv rate ω) rate 0 (R : ℤ)
          ((2 * H * T + m * Δ : ℕ) : ℝ) p₀
          ((2 * H * T + (m + 1) * Δ : ℕ) : ℝ) p₁ ∧
        HasOpenPathIn (canonicalHarrisEnv rate ω) rate 0 (R : ℤ)
          ((2 * H * T + (m + 1) * Δ : ℕ) : ℝ) p₁
          ((2 * H * T + (m + 2) * Δ : ℕ) : ℝ) p₂ := by
    intro m hm
    obtain ⟨z₀, seq, hz₀, hseq0, hstep, hgood⟩ := hbridges m hm
    let ω' := if m % 2 = 0 then ω else comapGraphicalSample (fun x : ℤ ↦ (R : ℤ) - x) ω
    obtain ⟨u, a, hu, ha0, ha_ge, hpaths⟩ :=
      hasOpenPathIn_chain_of_macro_seq (x₀ := (K : ℤ)) (t₀ := m * Δ) (ω := ω')
        hseq0 hstep hgood
    have hadd := orientedSeq_add_eq (hseq0.symm ▸ hz₀) hstep
    have hbox_lo : (0 : ℤ) ≤ (K : ℤ) + macroX d z₀ - (K : ℤ) := by
      rw [add_sub_cancel_left, macroX_def]; positivity
    have hbox_hi2 : (K : ℤ) + macroX d (seq (2 * H)) + (K : ℤ) ≤ (R : ℤ) := by
      rw [macroX_def]
      have h1 : 3 * (seq (2 * H)).1 + 2 * (seq (2 * H)).2 ≤ 15 * H := by
        have := hadd (2 * H); omega
      have h2 : ((3 * (seq (2 * H)).1 + 2 * (seq (2 * H)).2 : ℕ) : ℤ) ≤ 15 * (H : ℤ) := by
        exact_mod_cast h1
      have hR : (R : ℤ) = 15 * (H : ℤ) * (d : ℤ) + 2 * (K : ℤ) := by
        dsimp [R]
      nlinarith
    have hbox_hi4 : (K : ℤ) + macroX d (seq (4 * H)) + (K : ℤ) ≤ (R : ℤ) := by
      rw [macroX_def]
      have h1 : 3 * (seq (4 * H)).1 + 2 * (seq (4 * H)).2 ≤ 15 * H := by
        have := hadd (4 * H); omega
      have h2 : ((3 * (seq (4 * H)).1 + 2 * (seq (4 * H)).2 : ℕ) : ℤ) ≤ 15 * (H : ℤ) := by
        exact_mod_cast h1
      have hR : (R : ℤ) = 15 * (H : ℤ) * (d : ℤ) + 2 * (K : ℤ) := by
        dsimp [R]
      nlinarith
    have ht0 : m * Δ + macroT T (seq 0) = 2 * H * T + m * Δ := by
      rw [macroT_def, hseq0, hz₀]; ring
    have ht2 : m * Δ + macroT T (seq (2 * H)) = 2 * H * T + (m + 1) * Δ := by
      rw [macroT_def, hadd (2 * H)]; dsimp [Δ]; ring
    have ht4 : m * Δ + macroT T (seq (4 * H)) = 2 * H * T + (m + 2) * Δ := by
      rw [macroT_def, hadd (4 * H)]; dsimp [Δ]; ring
    have hp1' : HasOpenPathIn (canonicalHarrisEnv rate ω') rate 0 (R : ℤ)
        ((2 * H * T + m * Δ : ℕ) : ℝ) (a 0)
        ((2 * H * T + (m + 1) * Δ : ℕ) : ℝ) (a (2 * H)) := by
      have h := (hpaths 0 (2 * H) (Nat.zero_le _)).mono_box hbox_lo hbox_hi2
      rwa [ht0, ht2] at h
    have hp2' : HasOpenPathIn (canonicalHarrisEnv rate ω') rate 0 (R : ℤ)
        ((2 * H * T + (m + 1) * Δ : ℕ) : ℝ) (a (2 * H))
        ((2 * H * T + (m + 2) * Δ : ℕ) : ℝ) (a (4 * H)) := by
      have h := (hpaths (2 * H) (4 * H) (by omega)).mono_box hbox_lo hbox_hi4
      rwa [ht2, ht4] at h
    have ha0_ub : a 0 ≤ (K : ℤ) + 3 * (H : ℤ) * (d : ℤ) + 2 * (d : ℤ) := by
      rw [ha0]
      have hX0 : macroX d z₀ ≤ 3 * (H : ℤ) * (d : ℤ) := by
        rw [macroX_def]
        have h1 : ((3 * z₀.1 + 2 * z₀.2 : ℕ) : ℤ) ≤ 3 * (H : ℤ) := by
          exact_mod_cast (by omega : 3 * z₀.1 + 2 * z₀.2 ≤ 3 * H)
        nlinarith
      linarith [hu.2]
    have ha2_bounds : (K : ℤ) + 6 * (H : ℤ) * (d : ℤ) - 7 * (d : ℤ) ≤ a (2 * H) ∧
        a (2 * H) ≤ (K : ℤ) + 9 * (H : ℤ) * (d : ℤ) - 2 * (d : ℤ) := by
      have hmem := ha_ge (2 * H) (by omega)
      have hlo : 6 * (H : ℤ) * (d : ℤ) ≤ macroX d (seq (2 * H)) := by
        rw [macroX_def]
        have := hadd (2 * H)
        have h1 : 6 * (H : ℤ) ≤ ((3 * (seq (2 * H)).1 + 2 * (seq (2 * H)).2 : ℕ) : ℤ) := by
          exact_mod_cast (by omega : 6 * H ≤ 3 * (seq (2 * H)).1 + 2 * (seq (2 * H)).2)
        nlinarith
      have hhi : macroX d (seq (2 * H)) ≤ 9 * (H : ℤ) * (d : ℤ) := by
        rw [macroX_def]
        have := hadd (2 * H)
        have h1 : ((3 * (seq (2 * H)).1 + 2 * (seq (2 * H)).2 : ℕ) : ℤ) ≤ 9 * (H : ℤ) := by
          exact_mod_cast (by omega : 3 * (seq (2 * H)).1 + 2 * (seq (2 * H)).2 ≤ 9 * H)
        nlinarith
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have ha4_lb : (K : ℤ) + 10 * (H : ℤ) * (d : ℤ) - 7 * (d : ℤ) ≤ a (4 * H) := by
      have hmem := ha_ge (4 * H) (by omega)
      have hlo : 10 * (H : ℤ) * (d : ℤ) ≤ macroX d (seq (4 * H)) := by
        rw [macroX_def]
        have := hadd (4 * H)
        have h1 : 10 * (H : ℤ) ≤ ((3 * (seq (4 * H)).1 + 2 * (seq (4 * H)).2 : ℕ) : ℤ) := by
          exact_mod_cast (by omega : 10 * H ≤ 3 * (seq (4 * H)).1 + 2 * (seq (4 * H)).2)
        nlinarith
      linarith [hmem.1]
    by_cases hev : m % 2 = 0
    · have hω' : ω' = ω := ite_eq_left hev
      rw [hω'] at hp1' hp2'
      exact ⟨a 0, a (2 * H), a (4 * H),
        fun _ ↦ ⟨ha0_ub, ha2_bounds.1, ha2_bounds.2, ha4_lb⟩,
        fun hne ↦ absurd hev hne, hp1', hp2'⟩
    · have hω' : ω' = comapGraphicalSample (fun x : ℤ ↦ (R : ℤ) - x) ω := ite_eq_right hev
      rw [hω', hasOpenPathIn_comap_sub_iff, sub_self, sub_zero] at hp1' hp2'
      have hR_eq : (R : ℤ) = 15 * (H : ℤ) * (d : ℤ) + 2 * (K : ℤ) := by
        dsimp [R]
      exact ⟨(R : ℤ) - a 0, (R : ℤ) - a (2 * H), (R : ℤ) - a (4 * H),
        fun h0 ↦ absurd h0 hev,
        fun _ ↦ ⟨by linarith, by linarith [ha2_bounds.2],
          by linarith [ha2_bounds.1], by linarith⟩,
        hp1', hp2'⟩
  have h14d : 14 * (d : ℤ) ≤ (H : ℤ) * (d : ℤ) := by
    have hH15 : (15 : ℤ) ≤ (H : ℤ) := by exact_mod_cast hH
    have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
    nlinarith
  have hchain : ∀ m < M,
      ∃ (u p₁ p₂ : ℤ),
        (m % 2 = 0 →
          (K : ℤ) + 6 * (H : ℤ) * (d : ℤ) - 7 * (d : ℤ) ≤ p₁ ∧
          p₁ ≤ (K : ℤ) + 9 * (H : ℤ) * (d : ℤ) - 2 * (d : ℤ) ∧
          (K : ℤ) + 10 * (H : ℤ) * (d : ℤ) - 7 * (d : ℤ) ≤ p₂) ∧
        (m % 2 ≠ 0 →
          (K : ℤ) + 6 * (H : ℤ) * (d : ℤ) + 2 * (d : ℤ) ≤ p₁ ∧
          p₁ ≤ (K : ℤ) + 9 * (H : ℤ) * (d : ℤ) + 7 * (d : ℤ) ∧
          p₂ ≤ (K : ℤ) + 5 * (H : ℤ) * (d : ℤ) + 7 * (d : ℤ)) ∧
        HasOpenPathIn (canonicalHarrisEnv rate ω) rate 0 (R : ℤ)
          ((2 * H * T : ℕ) : ℝ) u ((2 * H * T + (m + 1) * Δ : ℕ) : ℝ) p₁ ∧
        HasOpenPathIn (canonicalHarrisEnv rate ω) rate 0 (R : ℤ)
          ((2 * H * T + (m + 1) * Δ : ℕ) : ℝ) p₁
          ((2 * H * T + (m + 2) * Δ : ℕ) : ℝ) p₂ := by
    intro m hm
    induction m with
    | zero =>
      obtain ⟨p₀, p₁, p₂, hev, hodd, hp1, hp2⟩ := hsingle 0 hm
      refine ⟨p₀, p₁, p₂, fun h ↦ ⟨(hev h).2.1, (hev h).2.2.1, (hev h).2.2.2⟩,
        fun h ↦ ⟨(hodd h).2.1, (hodd h).2.2.1, (hodd h).2.2.2⟩, ?_, hp2⟩
      simpa using hp1
    | succ m ih =>
      obtain ⟨u, p₁, p₂, hev_m, hodd_m, hp_pre, hp_m2⟩ := ih (Nat.lt_of_succ_lt hm)
      obtain ⟨q₀, q₁, q₂, hev_n, hodd_n, hp_n1, hp_n2⟩ := hsingle (m + 1) hm
      have hcross : HasOpenPathIn (canonicalHarrisEnv rate ω) rate 0 (R : ℤ)
          ((2 * H * T + (m + 1) * Δ : ℕ) : ℝ) p₁
          ((2 * H * T + (m + 2) * Δ : ℕ) : ℝ) q₁ := by
        by_cases hm0 : m % 2 = 0
        · have hn1 : (m + 1) % 2 ≠ 0 := by omega
          have ⟨_, hp1_ub, hp2_lb⟩ := hev_m hm0
          have ⟨hq0_lb, _, hq1_ub, _⟩ := hodd_n hn1
          have hHd0 : (0 : ℤ) ≤ (H : ℤ) * (d : ℤ) := by positivity
          exact (hp_m2.cross hp_n1 (by linarith) (by linarith)).1
        · have hn0 : (m + 1) % 2 = 0 := by omega
          have ⟨hp1_lb, _, hp2_ub⟩ := hodd_m hm0
          have ⟨hq0_ub, hq1_lb, _, _⟩ := hev_n hn0
          have hHd0 : (0 : ℤ) ≤ (H : ℤ) * (d : ℤ) := by positivity
          exact (hp_n1.cross hp_m2 (by linarith) (by linarith)).2
      exact ⟨u, q₁, q₂,
        fun h ↦ ⟨(hev_n h).2.1, (hev_n h).2.2.1, (hev_n h).2.2.2⟩,
        fun h ↦ ⟨(hodd_n h).2.1, (hodd_n h).2.2.1, (hodd_n h).2.2.2⟩,
        hp_pre.trans hcross, hp_n2⟩
  obtain ⟨u, v, _, _, _, hp_final, _⟩ := hchain (M - 1) (Nat.sub_lt hM zero_lt_one)
  rw [Nat.sub_add_cancel hM] at hp_final
  exact ⟨u, v, hp_final⟩

/-- Part (3) of the Kuczek–Liggett supercritical 1D theorem: expected extinction time on
`pathGraph (n + 1)` grows exponentially in `n`. -/
theorem exists_pathGraph_exp_extinction_proof {rate : ℝ}
    (hrate : contactCritRate intLineGraph 0 < ENNReal.ofReal rate) :
    ∃ c_seg > 0, ∀ n : ℕ,
      Real.exp (c_seg * (n : ℝ)) ≤ contactExpectedExtinctionTime (pathGraph (n + 1)) rate := by
  let P := contactGraphicalMeasure ℤ
  have hlt_top := contactCritRate_intLineGraph_lt_top 0
  have hhalf := half_le_contactCritRate_intLineGraph 0
  have hrate_pos : 0 < rate := by
    have h1 : (contactCritRate intLineGraph 0).toReal < rate :=
      (ENNReal.lt_ofReal_iff_toReal_lt hlt_top.ne).mp hrate
    have h2 : (1 : ℝ) / 2 ≤ (contactCritRate intLineGraph 0).toReal := by
      simpa using ENNReal.toReal_mono hlt_top.ne hhalf
    linarith
  obtain ⟨T, d, K, hT, hd, _, hrenorm⟩ := exists_tilted_macro_renormalization hrate
  let n₀ : ℕ := 15 * 15 * d + 4 * K + 1
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast (by omega : 0 < n₀)
  let c_large : ℝ := Real.log 2 / (60 * (d : ℝ))
  let c_small : ℝ := Real.log (3 / 2) / (n₀ : ℝ)
  have hc_large_pos : 0 < c_large :=
    div_pos (Real.log_pos one_lt_two) (by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith)
  have hc_small_pos : 0 < c_small :=
    div_pos (Real.log_pos (by norm_num)) hn₀_pos
  let c_seg : ℝ := min c_large c_small
  refine ⟨c_seg, lt_min hc_large_pos hc_small_pos, fun n ↦ ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    rw [Nat.cast_zero, mul_zero, Real.exp_zero, zero_add]
    convert (contactExpectedExtinctionTime_eq_one_of_unique (pathGraph 1) rate).ge
  · by_cases hnsmall : n < n₀
    · have h32 := three_halves_le_contactExpectedExtinctionTime_pathGraph (n := n)
        (by omega) hrate_pos
      refine le_trans ?_ h32
      calc Real.exp (c_seg * (n : ℝ))
          ≤ Real.exp (c_small * (n₀ : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 : c_seg ≤ c_small := min_le_right _ _
            have h2 : (n : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hnsmall.le
            nlinarith
        _ = 3 / 2 := by
            dsimp [c_small]
            rw [div_mul_cancel₀ _ hn₀_pos.ne', Real.exp_log (by norm_num)]
    · have hn_ge : n₀ ≤ n := le_of_not_gt hnsmall
      let H : ℕ := (n - 2 * K) / (15 * d)
      have hH_ge : 15 ≤ H := by
        dsimp [H]
        refine (Nat.le_div_iff_mul_le (by omega : 0 < 15 * d)).mpr ?_
        dsimp [n₀] at hn_ge
        omega
      let R : ℕ := 15 * H * d + 2 * K
      have hR_le_n : R ≤ n := by
        have h1 : H * (15 * d) ≤ n - 2 * K := Nat.div_mul_le_self (n - 2 * K) (15 * d)
        have h2 : 15 * H * d = H * (15 * d) := by ring
        dsimp [R, n₀] at hn_ge ⊢
        omega
      let Δ : ℕ := 4 * H * T
      let M : ℕ := 2 ^ (H - 2)
      have hM_ge : 1 ≤ M := Nat.one_le_pow _ _ zero_lt_two
      let Bad : ℕ → Set (ContactGraphicalSample ℤ) := fun m ↦
        {ω | ¬ ∃ (z₀ : ℕ × ℕ) (seq : ℕ → ℕ × ℕ),
          z₀.1 + z₀.2 = H ∧ seq 0 = z₀ ∧
          (∀ k, OrientedQuadStep (seq k) (seq (k + 1))) ∧
          ∀ k, blockGoodAt rate T d K
            ((K : ℤ) + macroX d (seq k)) (m * Δ + macroT T (seq k))
            (if m % 2 = 0 then ω else comapGraphicalSample (fun x : ℤ ↦ (R : ℤ) - x) ω)}
      have hBad_le : ∀ m : ℕ, P.real (Bad m) ≤ (1 / 2 : ℝ) ^ H := by
        intro m
        by_cases hev : m % 2 = 0
        · have heq : Bad m = {ω | ¬ ∃ (z₀ : ℕ × ℕ) (seq : ℕ → ℕ × ℕ),
              z₀.1 + z₀.2 = H ∧ seq 0 = z₀ ∧
              (∀ k, OrientedQuadStep (seq k) (seq (k + 1))) ∧
              ∀ k, blockGoodAt rate T d K
                ((K : ℤ) + macroX d (seq k)) (m * Δ + macroT T (seq k)) ω} := by
            ext ω; simp [Bad, hev]
          rw [heq]
          exact hrenorm H (by omega) (K : ℤ) (m * Δ)
        · have heq : Bad m = comapGraphicalSample (fun x : ℤ ↦ (R : ℤ) - x) ⁻¹'
              {ω | ¬ ∃ (z₀ : ℕ × ℕ) (seq : ℕ → ℕ × ℕ),
                z₀.1 + z₀.2 = H ∧ seq 0 = z₀ ∧
                (∀ k, OrientedQuadStep (seq k) (seq (k + 1))) ∧
                ∀ k, blockGoodAt rate T d K
                  ((K : ℤ) + macroX d (seq k)) (m * Δ + macroT T (seq k)) ω} := by
            ext ω; simp [Bad, hev]
          rw [heq]
          have hinv : Function.Involutive (fun x : ℤ ↦ (R : ℤ) - x) := fun x ↦ by ring
          change (contactGraphicalMeasure ℤ).real _ ≤ _
          rw [measureReal_preimage_comap_invol hinv]
          exact hrenorm H (by omega) (K : ℤ) (m * Δ)
      let S_seg : Set (ContactGraphicalSample ℤ) :=
        {ω | ∃ u v : ℤ,
          HasOpenPathIn (canonicalHarrisEnv rate ω) rate 0 (n : ℤ)
            ((2 * H * T : ℕ) : ℝ) u ((2 * H * T + M * Δ : ℕ) : ℝ) v}
      have hS_meas : MeasurableSet S_seg := by
        have heq : S_seg = ⋃ u : ℤ, ⋃ v : ℤ,
            {ω | HasOpenPathIn (canonicalHarrisEnv rate ω) rate 0 (n : ℤ)
              ((2 * H * T : ℕ) : ℝ) u ((2 * H * T + M * Δ : ℕ) : ℝ) v} := by
          ext ω; simp [S_seg]
        rw [heq]
        exact MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun v ↦
          measurableSet_hasOpenPathIn rate _ _ _ _ _ _
      have hS_compl_sub : S_segᶜ ⊆ ⋃ m ∈ Finset.range M, Bad m := by
        intro ω hω
        by_contra hnone
        simp only [Set.mem_iUnion, Finset.mem_range, not_exists] at hnone
        have hbr : ∀ m < M,
            ∃ (z₀ : ℕ × ℕ) (seq : ℕ → ℕ × ℕ),
              z₀.1 + z₀.2 = H ∧ seq 0 = z₀ ∧
              (∀ k, OrientedQuadStep (seq k) (seq (k + 1))) ∧
              ∀ k, blockGoodAt rate T d K
                ((K : ℤ) + macroX d (seq k)) (m * (4 * H * T) + macroT T (seq k))
                (if m % 2 = 0 then ω
                 else comapGraphicalSample
                   (fun x : ℤ ↦ ((15 * H * d + 2 * K : ℕ) : ℤ) - x) ω) := by
          intro m hm
          by_contra hc
          exact hnone m hm hc
        obtain ⟨u, v, hp⟩ := exists_confined_path_of_bridges hd hH_ge hM_ge hbr
        exact hω ⟨u, v, hp.mono_box le_rfl (by exact_mod_cast hR_le_n)⟩
      have hS_ge_half : (1 / 2 : ℝ) ≤ P.real S_seg := by
        have hbad_sum : P.real S_segᶜ ≤ 1 / 4 := by
          calc P.real S_segᶜ
              ≤ P.real (⋃ m ∈ Finset.range M, Bad m) :=
                measureReal_mono hS_compl_sub (measure_ne_top P _)
            _ ≤ ∑ m ∈ Finset.range M, P.real (Bad m) :=
                measureReal_biUnion_finset_le (Finset.range M) Bad
            _ ≤ ∑ _ ∈ Finset.range M, (1 / 2 : ℝ) ^ H :=
                Finset.sum_le_sum fun m _ ↦ hBad_le m
            _ = (M : ℝ) * (1 / 2 : ℝ) ^ H := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ = 1 / 4 := by
                have hM_real : (M : ℝ) = (2 : ℝ) ^ (H - 2) := by dsimp [M]; push_cast; rfl
                rw [hM_real]
                conv_lhs =>
                  arg 2
                  rw [show H = (H - 2) + 2 by omega]
                rw [pow_add, ← mul_assoc, ← mul_pow]
                norm_num
        have hcompl := probReal_compl_eq_one_sub (μ := P) hS_meas
        linarith
      let t_M : ℝ := ((M * Δ : ℕ) : ℝ)
      let P_fin := contactGraphicalMeasure (Fin (n + 1))
      let Surv_fin : ℝ → Set (ContactGraphicalSample (Fin (n + 1))) := fun t ↦
        {ω | ((canonicalHarrisEnv rate ω).infectedSet
          (pathGraph (n + 1)) rate Set.univ t).Nonempty}
      have hSurv_tM : (1 / 2 : ℝ) ≤ P_fin.real (Surv_fin t_M) := by
        let Ψ : ContactGraphicalSample ℤ → ContactGraphicalSample (Fin (n + 1)) :=
          comapGraphicalSample (pathGraphIntEmbedding n) ∘
            timeShiftSample rate ((2 * H * T : ℕ) : ℝ≥0)
        have hmp : MeasurePreserving Ψ P P_fin :=
          (measurePreserving_comapGraphicalSample (pathGraphIntEmbedding n).injective).comp
            (measurePreserving_timeShiftSample rate ((2 * H * T : ℕ) : ℝ≥0))
        have hsub_ae : S_seg ≤ᵐ[P] Ψ ⁻¹' Surv_fin t_M := by
          filter_upwards [ae_mem_goodGraphicalSet (V := ℤ),
            ae_noMarkAt_canonicalHarrisEnv (V := ℤ) rate (Nat.cast_nonneg (2 * H * T))] with
            ω hgood hno
          rintro ⟨u, v, hp⟩
          have hno' : NoMarkAt (canonicalHarrisEnv rate ω)
              (((2 * H * T : ℕ) : ℝ≥0) : ℝ) := by
            change (∀ u : ℤ, (((2 * H * T : ℕ) : ℝ≥0) : ℝ) ∉
                (canonicalHarrisEnv rate ω).recoveries u) ∧
              (∀ u v : ℤ, ((((2 * H * T : ℕ) : ℝ≥0) : ℝ), 0) ∉
                (canonicalHarrisEnv rate ω).arrows u v)
            simpa using hno
          have hp_shift : HasOpenPathIn
              (canonicalHarrisEnv rate (timeShiftSample rate ((2 * H * T : ℕ) : ℝ≥0) ω))
              rate 0 (n : ℤ) 0 u t_M v := by
            rw [hasOpenPathIn_timeShiftSample_iff hrate_pos hgood hno' le_rfl]
            have ht1 : (0 : ℝ) + (((2 * H * T : ℕ) : ℝ≥0) : ℝ) =
                ((2 * H * T : ℕ) : ℝ) := by simp
            have ht2 : t_M + (((2 * H * T : ℕ) : ℝ≥0) : ℝ) =
                ((2 * H * T + M * Δ : ℕ) : ℝ) := by
              dsimp [t_M]; push_cast; ring
            rwa [ht1, ht2]
          obtain ⟨_, _, hp_path⟩ := hasOpenPathIn_to_pathGraph hp_shift
          rw [← canonicalHarrisEnv_comapGraphicalSample] at hp_path
          exact ⟨_, _, trivial, hp_path⟩
        have hm_fin : MeasurableSet (Surv_fin t_M) :=
          measurableSet_nonempty_infectedSet (pathGraph (n + 1)) rate Set.univ measurable_const
        have hle := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)
        rw [← Measure.real_def, ← Measure.real_def,
          hmp.measureReal_preimage hm_fin.nullMeasurableSet] at hle
        exact hS_ge_half.trans hle
      have htM_pos : 0 < t_M := by
        have hposN : 0 < M * Δ := by
          dsimp [Δ]
          have hΔ : 0 < 4 * H * T := by nlinarith
          exact Nat.mul_pos hM_ge hΔ
        exact Nat.cast_pos.mpr hposN
      have hint_fin := integrableOn_pathGraph_surv_Ioi n hrate_pos
      have hge_int : (1 / 2 : ℝ) * t_M ≤
          contactExpectedExtinctionTime (pathGraph (n + 1)) rate := by
        rw [contactExpectedExtinctionTime_eq_integral_graphical]
        calc (1 / 2 : ℝ) * t_M
            = ∫ _ in Set.Ioc (0 : ℝ) t_M, (1 / 2 : ℝ) := by
              rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
                ENNReal.toReal_ofReal htM_pos.le, mul_comm]
          _ ≤ ∫ t in Set.Ioc (0 : ℝ) t_M, P_fin.real (Surv_fin t) := by
              refine setIntegral_mono_on (integrableOn_const (by simp))
                (hint_fin.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht ↦ ?_
              refine hSurv_tM.trans (measureReal_mono ?_ (measure_ne_top P_fin _))
              intro ω ⟨v, u, _, hp⟩
              obtain ⟨w, hp1, _⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid ht.1.le ht.2).mp hp
              exact ⟨w, u, trivial, hp1⟩
          _ ≤ ∫ t in Set.Ioi (0 : ℝ), P_fin.real (Surv_fin t) :=
              setIntegral_mono_set hint_fin (ae_of_all _ fun _ ↦ measureReal_nonneg)
                (Eventually.of_forall Set.Ioc_subset_Ioi_self)
      refine le_trans ?_ hge_int
      have hn_le_H : n ≤ 60 * d * (H - 1) := by
        have h1 : n - 2 * K < (H + 1) * (15 * d) := by
          have hdiv := Nat.div_add_mod (n - 2 * K) (15 * d)
          have hmod := Nat.mod_lt (n - 2 * K) (by omega : 0 < 15 * d)
          dsimp [H] at hdiv ⊢
          nlinarith
        have h2 : n ≤ 2 * (n - 2 * K) := by dsimp [n₀] at hn_ge; omega
        have h3 : H + 1 ≤ 2 * (H - 1) := by omega
        nlinarith
      have hexp_le_pow : Real.exp (c_seg * (n : ℝ)) ≤ (2 : ℝ) ^ (H - 1) := by
        have hpow : (2 : ℝ) ^ (H - 1) = Real.exp (((H - 1 : ℕ) : ℝ) * Real.log 2) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
        rw [hpow]
        refine Real.exp_le_exp.mpr ?_
        have h1 : c_seg ≤ c_large := min_le_left _ _
        have h2 : (n : ℝ) ≤ 60 * (d : ℝ) * ((H - 1 : ℕ) : ℝ) := by exact_mod_cast hn_le_H
        have hd_pos : (0 : ℝ) < 60 * (d : ℝ) := by
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        have h3 : c_large * (n : ℝ) ≤ ((H - 1 : ℕ) : ℝ) * Real.log 2 := by
          dsimp [c_large]
          rw [div_mul_eq_mul_div, div_le_iff₀ hd_pos]
          have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
          nlinarith
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      refine hexp_le_pow.trans ?_
      have h4HT : (4 : ℝ) ≤ (Δ : ℝ) := by
        dsimp [Δ]; exact_mod_cast (by nlinarith : 4 ≤ 4 * H * T)
      have htM_eq : t_M = (2 : ℝ) ^ (H - 2) * (Δ : ℝ) := by
        dsimp [t_M, M]; push_cast; rfl
      have hpow_split : (2 : ℝ) ^ (H - 1) = 2 * (2 : ℝ) ^ (H - 2) := by
        rw [show H - 1 = (H - 2) + 1 by omega, pow_succ, mul_comm]
      rw [htM_eq, hpow_split]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (H - 2)]

end PathGraphExtinction

end ProbabilityTheory
