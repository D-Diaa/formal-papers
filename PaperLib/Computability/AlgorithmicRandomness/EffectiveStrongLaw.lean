module

public import PaperLib.Computability.AlgorithmicRandomness.BernoulliMeasure
public import PaperLib.Computability.AlgorithmicRandomness.ComputableMetric
public import PaperLib.Computability.ComputableAnalysis.CauchyReal
public import TauCeti.Probability.DeFinetti.Correspondence
public import TauCeti.Probability.DeFinetti.Theorem
public import TauCeti.Probability.Exchangeability.PathSpace.Law.Bridge

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.StrongLaw
import TauCeti.Computability.RE

/-!
# Effective Strong Law of Large Numbers and De Finetti Credence Bridge

This module establishes effective strong laws of large numbers for measure-relative Martin-Löf
random sequences on Cantor space and real product space, and connects them to de Finetti's
representation theorem for exchangeable Bernoulli processes:

- Effective strong law for computable Bernoulli product measures and fair-coin Martin-Löf random
  binary sequences
  (`Computability.IsMeasureMLRandom.tendsto_boolPrefixMean_bernoulliProductMeasure`,
  `Computability.IsMartinLofRandom.tendsto_boolPrefixMean`), together with `false`-frequency and
  computable injective / strictly monotone subsequence invariance.
- Effective strong law for computable-mean bounded i.i.d. real sequences
  (`Computability.IsMeasureMLRandom.tendsto_realPrefixMean_infinitePi`).
- De Finetti representation and single-case credence identification: any exchangeable probability
  law on `ℕ → Bool` giving almost sure limiting `true`-frequency `p₀` (in particular, almost sure
  `bernoulliProductMeasure p₀`-Martin-Löf randomness for computable `p₀`) equals
  `bernoulliProductMeasure p₀` and assigns marginal single-trial probability `(p₀ : ℝ)` to `{true}`
  at every coordinate (`Computability.exchangeableLaw_eq_bernoulliProductMeasure_of_ae_tendsto`,
  `Computability.exchangeable_eq_bernoulliProductMeasure_of_ae_isMeasureMLRandom`).
- Non-vacuity and sharpness witnesses under standard Lean axioms.

## Main declarations

- `Computability.boolPrefixMean`,
  `Computability.IsMeasureMLRandom.tendsto_boolPrefixMean_bernoulliProductMeasure`,
  `Computability.IsMeasureMLRandom.tendsto_boolPrefixMean_not_bernoulliProductMeasure`,
  `Computability.IsMartinLofRandom.tendsto_boolPrefixMean`,
  `Computability.IsMeasureMLRandom.tendsto_boolPrefixMean_comp_of_computable_injective`,
  `Computability.IsMartinLofRandom.tendsto_boolPrefixMean_comp_of_computable_injective`.
- `Computability.IsMeasureMLRandom.tendsto_realPrefixMean_infinitePi`.
- `Computability.exchangeableLaw_eq_bernoulliProductMeasure_of_ae_tendsto`,
  `Computability.exchangeableLaw_real_eval_singleton_true_eq_of_ae_tendsto`,
  `Computability.exchangeableLaw_eq_bernoulliProductMeasure_of_ae_isMeasureMLRandom`,
  `Computability.exchangeable_eq_bernoulliProductMeasure_of_ae_tendsto`,
  `Computability.exchangeable_eq_bernoulliProductMeasure_of_ae_isMeasureMLRandom`.
- `Computability.exists_isMartinLofRandom_tendsto_boolPrefixMean_half`,
  `Computability.exists_bool_seq_tendsto_one_not_isMartinLofRandom`,
  `Computability.exists_exchangeableLaw_ne_bernoulliProductMeasure_without_freq`.
-/

public section

namespace Computability

open scoped ENNReal Topology

section ComputableHelpers

private lemma computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} (hp : ComputablePred p) {f : β → α} (hf : Computable f) :
    ComputablePred fun b ↦ p (f b) := by
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.mp hp
  exact ComputablePred.computable_iff.mpr ⟨g ∘ f, hg.comp hf, rfl⟩

private lemma computablePred_encode_eq {α β : Type*} [Primcodable α] [Primcodable β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a ↦ f a = g a :=
  (Computable.computablePred (Primrec.eq.decide.to_comp.comp (Computable.encode.comp hf)
    (Computable.encode.comp hg))).of_eq fun _ ↦ Encodable.encode_inj

private lemma computablePred_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a ↦ p a ∨ q a := by
  obtain ⟨f, hf, hfp⟩ := ComputablePred.computable_iff.mp hp
  obtain ⟨g, hg, hgq⟩ := ComputablePred.computable_iff.mp hq
  refine ComputablePred.computable_iff.mpr
    ⟨fun a ↦ f a || g a, Primrec.or.to_comp.comp hf hg, funext fun a ↦ propext ?_⟩
  rw [Bool.or_eq_true]
  exact or_congr (eq_iff_iff.mp (congrFun hfp a)) (eq_iff_iff.mp (congrFun hgq a))

private lemma dom_assert_unit {P : Prop} : (Part.assert P fun _ ↦ Part.some ()).Dom ↔ P := by
  rw [Part.dom_iff_mem]; simp

private lemma rePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred fun a ↦ p a ∧ q a :=
  (hp.bind (hq.comp Computable.fst).to₂).dom_re.of_eq fun _ ↦ by simp [dom_assert_unit]

private lemma computable_two_pow : Computable (fun n : ℕ ↦ 2 ^ n) := by
  refine (Computable.nat_rec (α := ℕ) Computable.id (Computable.const 1)
    (Primrec.nat_mul.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.const 2)).to₂).of_eq fun n ↦ ?_
  dsimp only [id]
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow_succ]; exact congrArg (· * 2) ih

private lemma computable_list_bool_count (b : Bool) :
    Computable (fun σ : List Bool ↦ σ.count b) := by
  have hb0 : Primrec fun q : List Bool × (Bool × ℕ) ↦ q.2.1 := Primrec.fst.comp Primrec.snd
  have hacc : Primrec fun q : List Bool × (Bool × ℕ) ↦ q.2.2 := Primrec.snd.comp Primrec.snd
  have hstep := Primrec.cond (Primrec.eq.decide.comp hb0 (Primrec.const b))
    (Primrec.succ.comp hacc) hacc
  refine (Primrec.list_foldr Primrec.id (Primrec.const 0) hstep.to₂).to_comp.of_eq fun σ ↦ ?_
  induction σ with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [id] at ih ⊢; rw [List.foldr_cons, ih]; cases x <;> cases b <;> simp

private lemma tendsto_two_zpow_neg :
    Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) Filter.atTop (𝓝 0) := by
  simpa only [zpow_neg, zpow_natCast, inv_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)

end ComputableHelpers

section TelescopingAndChebyshevHelpers

private lemma sum_range_inv_succ_sq_le {K : ℕ} (hK : 1 ≤ K) (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / ((K + k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (K : ℝ) := by
  have hterm : ∀ k : ℕ, (1 : ℝ) / ((K + k + 1 : ℕ) : ℝ) ^ 2 ≤
      1 / ((K + k : ℕ) : ℝ) - 1 / ((K + (k + 1) : ℕ) : ℝ) := fun k ↦ by
    have hk0 : (0 : ℝ) < (K + k : ℕ) := by
      exact_mod_cast Nat.lt_of_lt_of_le hK (Nat.le_add_right K k)
    have hdiff : 1 / ((K + k : ℕ) : ℝ) - 1 / ((K + (k + 1) : ℕ) : ℝ) =
        1 / (((K + k : ℕ) : ℝ) * ((K + k + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp; ring
    rw [hdiff]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    rw [sq]; exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
  calc ∑ k ∈ Finset.range N, (1 : ℝ) / ((K + k + 1 : ℕ) : ℝ) ^ 2
      ≤ ∑ k ∈ Finset.range N,
          (1 / ((K + k : ℕ) : ℝ) - 1 / ((K + (k + 1) : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = 1 / (K : ℝ) - 1 / ((K + N : ℕ) : ℝ) := by
        simpa using Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((K + k : ℕ) : ℝ)) N
    _ ≤ 1 / (K : ℝ) := sub_le_self _ (by positivity)

private lemma eventually_not_mem_of_chebyshev_squares
    {X : Type*} [TopologicalSpace X] [EffectiveRegularSpace X] [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {A : ℕ → Set X}
    (hA : IsUniformSigma01 A) {c : ℝ} (hc : 0 ≤ c)
    (hmeas : ∀ k : ℕ, μ (A k) ≤ ENNReal.ofReal (c / ((k + 1 : ℝ) ^ 2)))
    {x : X} (hx : IsMeasureMLRandom μ x) :
    ∀ᶠ k : ℕ in Filter.atTop, x ∉ A k := by
  obtain ⟨C₀, hC₀⟩ := exists_nat_ge c
  let C : ℕ := max C₀ 1
  have hC1 : 1 ≤ C := le_max_right C₀ 1
  have hcC : c ≤ (C : ℝ) := hC₀.trans (by exact_mod_cast le_max_left C₀ 1)
  let K : ℕ → ℕ := fun m ↦ C * 2 ^ m
  have hK_comp : Computable K :=
    Primrec.nat_mul.to_comp.comp (Computable.const C) computable_two_pow
  let V : ℕ → Set X := fun m ↦ ⋃ k : ℕ, A (K m + k)
  have hV_sig : IsUniformSigma01 V := by
    have hidx : Computable fun mk : ℕ × ℕ ↦ K mk.1 + mk.2 :=
      Primrec.nat_add.to_comp.comp (hK_comp.comp Computable.fst) Computable.snd
    exact (hA.comp_computable hidx).iUnion_nat
  have hV_meas : ∀ m : ℕ, μ (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := fun m ↦ by
    have hKm : 1 ≤ K m := Nat.mul_le_mul hC1 Nat.one_le_two_pow
    have hsum : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, μ (A (K m + k)) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := fun N ↦ by
      have hterm : ∀ k ∈ Finset.range N,
          μ (A (K m + k)) ≤ ENNReal.ofReal (c / (((K m + k + 1 : ℕ) : ℝ) ^ 2)) :=
        fun k _ ↦ by simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hmeas (K m + k)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
      have hreal : ∑ k ∈ Finset.range N, c / (((K m + k + 1 : ℕ) : ℝ) ^ 2) ≤ (2 : ℝ)⁻¹ ^ m := by
        have hfact :
            (∑ k ∈ Finset.range N, c / (((K m + k + 1 : ℕ) : ℝ) ^ 2)) =
              c * ∑ k ∈ Finset.range N, (1 : ℝ) / (((K m + k + 1 : ℕ) : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hfact]
        have hCpos : (C : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hC1
        calc c * ∑ k ∈ Finset.range N, (1 : ℝ) / (((K m + k + 1 : ℕ) : ℝ) ^ 2)
            ≤ c * (1 / (K m : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_range_inv_succ_sq_le hKm N) hc
          _ ≤ (C : ℝ) * (1 / ((C : ℝ) * (2 : ℝ) ^ m)) := by
              refine mul_le_mul hcC ?_ (by positivity) (by positivity)
              dsimp only [K]; push_cast; exact le_rfl
          _ = ((C : ℝ) / (C : ℝ)) * ((2 : ℝ)⁻¹ ^ m) := by rw [inv_pow]; ring
          _ = (2 : ℝ)⁻¹ ^ m := by rw [div_self hCpos, one_mul]
      refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_ofNat]
    calc μ (V m) ≤ ∑' k : ℕ, μ (A (K m + k)) := MeasureTheory.measure_iUnion_le _
      _ = ⨆ N : ℕ, ∑ k ∈ Finset.range N, μ (A (K m + k)) := ENNReal.tsum_eq_iSup_nat
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ m := iSup_le hsum
  have hnot := (isMeasureMLRandom_iff.mp hx) V (isMeasureMLTest_iff.mpr ⟨hV_sig, hV_meas⟩)
  rw [Set.mem_iInter, not_forall] at hnot
  obtain ⟨m, hm⟩ := hnot
  refine Filter.eventually_atTop.mpr ⟨K m, fun k hk hxk ↦ hm ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact Set.mem_iUnion.mpr ⟨j, hxk⟩

private lemma infinitePi_coord_tail_le {α : Type*} [MeasurableSpace α]
    (ν : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure ν]
    {f : α → ℝ} (hf_meas : Measurable f) {a b : ℝ} (hf_bnd : ∀ᵐ x ∂ν, f x ∈ Set.Icc a b)
    {q : ℚ} (hq : 0 < q) (k : ℕ) :
    (MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ ν)
        {Y : ℕ → α | (q : ℝ) <
          |(∑ i ∈ Finset.range ((k + 1) ^ 2), f (Y i)) / (((k + 1) ^ 2 : ℕ) : ℝ) -
            ∫ x : α, f x ∂ν|} ≤
      ENNReal.ofReal (((b - a) / 2) ^ 2 / (q : ℝ) ^ 2 / ((k + 1 : ℝ) ^ 2)) := by
  let μ := MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ ν
  let n : ℕ := (k + 1) ^ 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let Z : ℕ → (ℕ → α) → ℝ := fun i Y ↦ f (Y i)
  have hZ_meas : ∀ i : ℕ, Measurable (Z i) := fun i ↦ hf_meas.comp (measurable_pi_apply i)
  have hZ_bnd : ∀ i : ℕ, ∀ᵐ Y ∂μ, Z i Y ∈ Set.Icc a b := fun i ↦ by
    have hmp : MeasureTheory.MeasurePreserving (Function.eval i) μ ν :=
      ⟨measurable_pi_apply i, MeasureTheory.Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ν) i⟩
    rw [MeasureTheory.ae_iff]
    have hpre : {Y : ℕ → α | ¬ Z i Y ∈ Set.Icc a b} =
        (Function.eval i) ⁻¹' {x : α | ¬ f x ∈ Set.Icc a b} := rfl
    have hnull : ν {x : α | ¬ f x ∈ Set.Icc a b} = 0 := MeasureTheory.ae_iff.mp hf_bnd
    have hmeas_s : MeasurableSet {x : α | ¬ f x ∈ Set.Icc a b} :=
      (measurableSet_Icc.preimage hf_meas).compl
    rw [hpre, hmp.measure_preimage hmeas_s.nullMeasurableSet, hnull]
  have hZ_memLp : ∀ i : ℕ, MeasureTheory.MemLp (Z i) 2 μ := fun i ↦
    MeasureTheory.memLp_of_bounded (hZ_bnd i) (hZ_meas i).aestronglyMeasurable 2
  have hZ_int : ∀ i : ℕ, MeasureTheory.Integrable (Z i) μ := fun i ↦
    (hZ_memLp i).integrable (by norm_num)
  have hZ_exp : ∀ i : ℕ, ∫ Y : ℕ → α, Z i Y ∂μ = ∫ x : α, f x ∂ν := fun i ↦ by
    have hmap : μ.map (fun Y : ℕ → α ↦ Y i) = ν :=
      MeasureTheory.Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ν) i
    calc ∫ Y : ℕ → α, f (Y i) ∂μ
        = ∫ x : α, f x ∂(μ.map (fun Y : ℕ → α ↦ Y i)) :=
          (MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
            hf_meas.aestronglyMeasurable).symm
      _ = ∫ x : α, f x ∂ν := by rw [hmap]
  have hZ_var : ∀ i : ℕ, ProbabilityTheory.variance (Z i) μ ≤ ((b - a) / 2) ^ 2 := fun i ↦
    ProbabilityTheory.variance_le_sq_of_bounded (hZ_bnd i) (hZ_meas i).aemeasurable
  have hZ_indep : ProbabilityTheory.iIndepFun Z μ :=
    ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ hf_meas
  let S : (ℕ → α) → ℝ := fun Y ↦ (∑ i ∈ Finset.range n, f (Y i)) / (n : ℝ)
  have hS_eq : S = fun Y ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i Y := by
    funext Y; simp only [S, Z]; ring
  have hsum_memLp : ∀ m : ℕ, MeasureTheory.MemLp (∑ i ∈ Finset.range m, Z i) 2 μ := fun m ↦ by
    induction m with
    | zero => simp [MeasureTheory.MemLp.zero]
    | succ m ih => rw [Finset.sum_range_succ]; exact ih.add (hZ_memLp m)
  have hS_memLp : MeasureTheory.MemLp S 2 μ := by
    have heq : S = (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Z i := by
      funext Y; simp [S, Z, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [heq]
    exact (hsum_memLp n).const_smul (n : ℝ)⁻¹
  have hS_exp : ∫ Y : ℕ → α, S Y ∂μ = ∫ x : α, f x ∂ν := by
    rw [hS_eq, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun i _ ↦ hZ_int i]
    simp only [hZ_exp, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hS_var : ProbabilityTheory.variance S μ ≤ ((b - a) / 2) ^ 2 / (n : ℝ) := by
    rw [hS_eq, ProbabilityTheory.variance_const_mul]
    have hsum_var : ProbabilityTheory.variance (∑ i ∈ Finset.range n, Z i) μ =
        ∑ i ∈ Finset.range n, ProbabilityTheory.variance (Z i) μ :=
      ProbabilityTheory.IndepFun.variance_sum (fun i _ ↦ hZ_memLp i)
        (fun i _ j _ hij ↦ hZ_indep.indepFun hij)
    have hsum_eq : (fun Y ↦ ∑ i ∈ Finset.range n, Z i Y) = ∑ i ∈ Finset.range n, Z i := by
      funext Y; simp
    rw [hsum_eq, hsum_var]
    have hle_n : ∑ i ∈ Finset.range n, ProbabilityTheory.variance (Z i) μ ≤
        (n : ℝ) * ((b - a) / 2) ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ hZ_var i).trans_eq (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    calc ((n : ℝ)⁻¹) ^ 2 * ∑ i ∈ Finset.range n, ProbabilityTheory.variance (Z i) μ
        ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ((b - a) / 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hle_n (by positivity)
      _ = ((b - a) / 2) ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']
  have hsub : {Y : ℕ → α | (q : ℝ) < |S Y - ∫ x : α, f x ∂ν|} ⊆
      {Y : ℕ → α | (q : ℝ) ≤ |S Y - ∫ ω : ℕ → α, S ω ∂μ|} := fun Y hY ↦ by
    rw [Set.mem_ofPred_eq] at hY ⊢; rw [hS_exp]; exact hY.le
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hS_memLp (Rat.cast_pos.mpr hq)
  refine (MeasureTheory.measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
  have hqsq : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
  calc ProbabilityTheory.variance S μ / (q : ℝ) ^ 2
      ≤ (((b - a) / 2) ^ 2 / (n : ℝ)) / (q : ℝ) ^ 2 := div_le_div_of_nonneg_right hS_var hqsq.le
    _ = ((b - a) / 2) ^ 2 / (q : ℝ) ^ 2 / ((k + 1 : ℝ) ^ 2) := by
        simp only [n]; push_cast; ring

private lemma tendsto_prefixMean_of_squares {f : ℕ → ℝ} {C L : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i : ℕ, |f i| ≤ C)
    (hsq : ∀ q : ℚ, 0 < q →
      ∀ᶠ k : ℕ in Filter.atTop,
        |(∑ i ∈ Finset.range ((k + 1) ^ 2), f i) / (((k + 1) ^ 2 : ℕ) : ℝ) - L| ≤ (q : ℝ)) :
    Filter.Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, f i) / (n : ℝ)) Filter.atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by positivity)
  have hqpos : (0 : ℚ) < q := Rat.cast_pos (K := ℝ).mp hq0
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hsq q hqpos)
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (8 * C / ε)
  let M : ℕ := max (K₀ + 1) (max K₁ 1)
  have hM1 : 1 ≤ M := le_trans (le_max_right K₁ 1) (le_max_right _ _)
  have hMK₀ : K₀ + 1 ≤ M := le_max_left _ _
  have hMK₁ : K₁ ≤ M := le_trans (le_max_left K₁ 1) (le_max_right _ _)
  refine ⟨M ^ 2, fun n hn ↦ ?_⟩
  let k : ℕ := Nat.sqrt n
  have hkM : M ≤ k := Nat.le_sqrt.mpr (by simpa [sq] using hn)
  have hk1 : 1 ≤ k := hM1.trans hkM
  have hK₀_le : K₀ + 1 ≤ k := hMK₀.trans hkM
  have hkK₀ : K₀ ≤ k - 1 := by omega
  have hksq_succ : k = (k - 1) + 1 := by omega
  have hk_err : |(∑ i ∈ Finset.range (k ^ 2), f i) / ((k ^ 2 : ℕ) : ℝ) - L| ≤ (q : ℝ) := by
    have := hK₀ (k - 1) hkK₀
    rwa [← hksq_succ] at this
  have hsq_le : k ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
  have hlt_sq : n < (k + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have hlt_sq' : n < k ^ 2 + 2 * k + 1 := by linarith
  have hndiff : n - k ^ 2 ≤ 2 * k := by omega
  let S : ℕ → ℝ := fun m ↦ ∑ i ∈ Finset.range m, f i
  have hS_sq : |S (k ^ 2)| ≤ ((k ^ 2 : ℕ) : ℝ) * C := by
    calc |S (k ^ 2)| ≤ ∑ i ∈ Finset.range (k ^ 2), |f i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range (k ^ 2), C := Finset.sum_le_sum fun i _ ↦ hC i
      _ = ((k ^ 2 : ℕ) : ℝ) * C := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hS_diff : |S n - S (k ^ 2)| ≤ (2 * (k : ℝ)) * C := by
    have hsplit : S n - S (k ^ 2) = ∑ i ∈ Finset.Ico (k ^ 2) n, f i := by
      have := Finset.sum_range_add_sum_Ico f hsq_le
      linarith [show S (k ^ 2) = ∑ i ∈ Finset.range (k ^ 2), f i from rfl,
        show S n = ∑ i ∈ Finset.range n, f i from rfl]
    rw [hsplit]
    calc |∑ i ∈ Finset.Ico (k ^ 2) n, f i|
        ≤ ∑ i ∈ Finset.Ico (k ^ 2) n, |f i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.Ico (k ^ 2) n, C := Finset.sum_le_sum fun i _ ↦ hC i
      _ = ((n - k ^ 2 : ℕ) : ℝ) * C := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (2 * (k : ℝ)) * C :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hndiff) hC0
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hksq_pos : (0 : ℝ) < ((k ^ 2 : ℕ) : ℝ) := by push_cast; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hsq_le
    exact_mod_cast this
  have hksq_le_n : ((k ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsq_le
  have hdecomp : S n / (n : ℝ) - S (k ^ 2) / ((k ^ 2 : ℕ) : ℝ) =
      (S n - S (k ^ 2)) / (n : ℝ) -
        (S (k ^ 2) / ((k ^ 2 : ℕ) : ℝ)) * (((n : ℝ) - ((k ^ 2 : ℕ) : ℝ)) / (n : ℝ)) := by
    field_simp [hn_pos.ne', hksq_pos.ne']; ring
  have hterm1 : |(S n - S (k ^ 2)) / (n : ℝ)| ≤ 2 * C / (k : ℝ) := by
    rw [abs_div, abs_of_pos hn_pos, div_le_div_iff₀ hn_pos hk_pos]
    calc |S n - S (k ^ 2)| * (k : ℝ)
        ≤ (2 * (k : ℝ) * C) * (k : ℝ) := mul_le_mul_of_nonneg_right hS_diff hk_pos.le
      _ = 2 * C * ((k ^ 2 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 2 * C * (n : ℝ) := mul_le_mul_of_nonneg_left hksq_le_n (by positivity)
  have hterm2 :
      |(S (k ^ 2) / ((k ^ 2 : ℕ) : ℝ)) * (((n : ℝ) - ((k ^ 2 : ℕ) : ℝ)) / (n : ℝ))| ≤
        2 * C / (k : ℝ) := by
    rw [abs_mul, abs_div, abs_of_pos hksq_pos, abs_div, abs_of_pos hn_pos,
      abs_of_nonneg (sub_nonneg.mpr hksq_le_n)]
    have hfrac1 : |S (k ^ 2)| / ((k ^ 2 : ℕ) : ℝ) ≤ C := (div_le_iff₀ hksq_pos).mpr (by linarith)
    have hfrac2 : ((n : ℝ) - ((k ^ 2 : ℕ) : ℝ)) / (n : ℝ) ≤ 2 / (k : ℝ) := by
      rw [div_le_div_iff₀ hn_pos hk_pos]
      have hnd : (n : ℝ) - ((k ^ 2 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
        rw [← Nat.cast_sub hsq_le]; exact_mod_cast hndiff
      calc ((n : ℝ) - ((k ^ 2 : ℕ) : ℝ)) * (k : ℝ)
          ≤ (2 * (k : ℝ)) * (k : ℝ) := mul_le_mul_of_nonneg_right hnd hk_pos.le
        _ = 2 * ((k ^ 2 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left hksq_le_n (by norm_num)
    exact (mul_le_mul hfrac1 hfrac2 (by positivity) hC0).trans_eq (by ring)
  have hosc : |S n / (n : ℝ) - S (k ^ 2) / ((k ^ 2 : ℕ) : ℝ)| ≤ 4 * C / (k : ℝ) := by
    rw [hdecomp]
    calc |(S n - S (k ^ 2)) / (n : ℝ) -
            (S (k ^ 2) / ((k ^ 2 : ℕ) : ℝ)) * (((n : ℝ) - ((k ^ 2 : ℕ) : ℝ)) / (n : ℝ))|
        ≤ |(S n - S (k ^ 2)) / (n : ℝ)| +
            |(S (k ^ 2) / ((k ^ 2 : ℕ) : ℝ)) * (((n : ℝ) - ((k ^ 2 : ℕ) : ℝ)) / (n : ℝ))| :=
          abs_sub _ _
      _ ≤ 2 * C / (k : ℝ) + 2 * C / (k : ℝ) := add_le_add hterm1 hterm2
      _ = 4 * C / (k : ℝ) := by ring
  have hk_bound : 4 * C / (k : ℝ) < ε / 2 := by
    have hK₁k : (K₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hMK₁.trans hkM
    have h8 : 8 * C / ε < (k : ℝ) := hK₁.trans_le hK₁k
    have h8' : 8 * C < (k : ℝ) * ε := (div_lt_iff₀ hε).mp h8
    exact (div_lt_iff₀ hk_pos).mpr (by linarith)
  rw [Real.dist_eq]
  have htri : |S n / (n : ℝ) - L| ≤
      |S n / (n : ℝ) - S (k ^ 2) / ((k ^ 2 : ℕ) : ℝ)| +
        |S (k ^ 2) / ((k ^ 2 : ℕ) : ℝ) - L| := by
    calc |S n / (n : ℝ) - L|
        = |(S n / (n : ℝ) - S (k ^ 2) / ((k ^ 2 : ℕ) : ℝ)) +
            (S (k ^ 2) / ((k ^ 2 : ℕ) : ℝ) - L)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have hk_err' : |S (k ^ 2) / ((k ^ 2 : ℕ) : ℝ) - L| ≤ (q : ℝ) := hk_err
  exact htri.trans_lt
    ((add_lt_add (hosc.trans_lt hk_bound) (hk_err'.trans_lt hqε)).trans_eq (add_halves ε))

end TelescopingAndChebyshevHelpers

section BernoulliStrongLaw

/-- Empirical `true`-frequency of the first `n` coordinates of a binary sequence `X : ℕ → Bool`. -/
noncomputable def boolPrefixMean (X : ℕ → Bool) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, if X i = true then (1 : ℝ) else 0) / (n : ℝ)

/-- Definitional unfolding of `Computability.boolPrefixMean`. -/
theorem boolPrefixMean_def (X : ℕ → Bool) (n : ℕ) :
    boolPrefixMean X n =
      (∑ i ∈ Finset.range n, if X i = true then (1 : ℝ) else 0) / (n : ℝ) := by rfl

/-- At prefix length `0`, `boolPrefixMean X 0 = 0`. -/
@[simp, grind =]
theorem boolPrefixMean_zero (X : ℕ → Bool) : boolPrefixMean X 0 = 0 := by
  simp [boolPrefixMean_def]

/-- Every empirical prefix frequency `boolPrefixMean X n` is nonnegative. -/
theorem boolPrefixMean_nonneg (X : ℕ → Bool) (n : ℕ) : 0 ≤ boolPrefixMean X n := by
  rw [boolPrefixMean_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) (Nat.cast_nonneg n)

/-- Every empirical prefix frequency `boolPrefixMean X n` is at most `1`. -/
theorem boolPrefixMean_le_one (X : ℕ → Bool) (n : ℕ) : boolPrefixMean X n ≤ 1 := by
  rw [boolPrefixMean_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine (div_le_one (by exact_mod_cast hn)).mpr ?_
    calc ∑ i ∈ Finset.range n, (if X i = true then (1 : ℝ) else 0)
        ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
      _ = (n : ℝ) := by simp

private lemma prefixWord_count_true_cast (X : ℕ → Bool) (n : ℕ) :
    ((prefixWord X n).count true : ℝ) =
      ∑ i ∈ Finset.range n, if X i = true then (1 : ℝ) else 0 := by
  induction n with
  | zero => simp [prefixWord_zero]
  | succ n ih =>
    rw [prefixWord_succ, List.count_append, List.count_singleton, Finset.sum_range_succ]
    cases hx : X n <;> simp [ih]

/-- Expression of `boolPrefixMean X n` in terms of `(prefixWord X n).count true`. -/
theorem boolPrefixMean_eq_prefixWord_count (X : ℕ → Bool) (n : ℕ) :
    boolPrefixMean X n = ((prefixWord X n).count true : ℝ) / (n : ℝ) := by
  rw [boolPrefixMean_def, prefixWord_count_true_cast]

/-- For `0 < n`, negating every bit complements the empirical frequency to
`1 - boolPrefixMean X n`. -/
theorem boolPrefixMean_not_eq (X : ℕ → Bool) {n : ℕ} (hn : 0 < n) :
    boolPrefixMean (fun i ↦ !(X i)) n = 1 - boolPrefixMean X n := by
  rw [boolPrefixMean_def, boolPrefixMean_def]
  have hsum :
      (∑ i ∈ Finset.range n, if (!X i) = true then (1 : ℝ) else 0) +
        (∑ i ∈ Finset.range n, if X i = true then (1 : ℝ) else 0) = (n : ℝ) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ i ∈ Finset.range n,
          ((if (!X i) = true then (1 : ℝ) else 0) + (if X i = true then (1 : ℝ) else 0))
        = ∑ _i ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_congr rfl fun i _ ↦ by cases X i <;> norm_num
      _ = (n : ℝ) := by simp
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [eq_sub_iff_add_eq, ← add_div, hsum, div_self hnR]

private lemma bool_indicator_integrable (μ : MeasureTheory.Measure Bool)
    [MeasureTheory.IsFiniteMeasure μ] :
    MeasureTheory.Integrable (fun b : Bool ↦ if b = true then (1 : ℝ) else 0) μ :=
  MeasureTheory.Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun b ↦ by cases b <;> simp)

private lemma integral_bool_indicator (μ : MeasureTheory.Measure Bool)
    [MeasureTheory.IsFiniteMeasure μ] :
    ∫ b : Bool, (if b = true then (1 : ℝ) else 0) ∂μ = μ.real {true} := by
  rw [MeasureTheory.integral_fintype (bool_indicator_integrable μ), Fintype.sum_bool]
  simp

private lemma boolPrefixMean_isUniformSigma01 (p : unitInterval)
    (hp : cauchyRepReal.IsComputablePoint (p : ℝ)) (q : ℚ) :
    IsUniformSigma01 (fun k : ℕ ↦
      {Y : ℕ → Bool | (q : ℝ) < |boolPrefixMean Y ((k + 1) ^ 2) - (p : ℝ)|}) := by
  obtain ⟨r, hr_comp, hr_mem⟩ := Weihrauch.Representation.isComputablePoint_iff.mp hp
  let φ : ℕ → ℚ := fun ℓ ↦ Denumerable.ofNat ℚ (r ℓ)
  have hφ_comp : Computable φ := (Computable.ofNat ℚ).comp hr_comp
  have hφ_err : ∀ ℓ : ℕ, |(p : ℝ) - (φ ℓ : ℝ)| ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) := fun ℓ ↦
    abs_sub_ofNat_le_of_mem_cauchyRepReal hr_mem ℓ
  let R : ℕ × List Bool → Prop := fun kσ ↦
    kσ.2.length = (kσ.1 + 1) ^ 2 ∧
      ∃ ℓ : ℕ, q + (2⁻¹ : ℚ) ^ ℓ <
        |((kσ.2.count true : ℚ) / (((kσ.1 + 1) ^ 2 : ℕ) : ℚ)) - φ ℓ|
  have hsq_comp : Computable fun k : ℕ ↦ (k + 1) ^ 2 :=
    (Primrec.nat_mul.to_comp.comp (Computable.succ.comp Computable.id)
      (Computable.succ.comp Computable.id)).of_eq fun k ↦ (sq (k + 1)).symm
  have hlen_pred : ComputablePred fun kσ : ℕ × List Bool ↦ kσ.2.length = (kσ.1 + 1) ^ 2 :=
    computablePred_encode_eq (Computable.list_length.comp Computable.snd)
      (hsq_comp.comp Computable.fst)
  have hden_comp : Computable fun z : (ℕ × List Bool) × ℕ ↦ (((z.1.1 + 1) ^ 2 : ℕ) : ℚ) :=
    computable_rat_ofNat.comp (hsq_comp.comp (Computable.fst.comp Computable.fst))
  have hnum_comp : Computable fun z : (ℕ × List Bool) × ℕ ↦ (z.1.2.count true : ℚ) :=
    computable_rat_ofNat.comp
      ((computable_list_bool_count true).comp (Computable.snd.comp Computable.fst))
  have hdiff_comp : Computable fun z : (ℕ × List Bool) × ℕ ↦
      |((z.1.2.count true : ℚ) / (((z.1.1 + 1) ^ 2 : ℕ) : ℚ)) - φ z.2| :=
    computable_rat_abs.comp (computable_rat_sub.comp (computable_rat_div.comp hnum_comp hden_comp)
      (hφ_comp.comp Computable.snd))
  have hlhs_comp : Computable fun z : (ℕ × List Bool) × ℕ ↦ q + (2⁻¹ : ℚ) ^ z.2 :=
    computable_rat_add.comp (Computable.const q)
      (computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ)) Computable.snd)
  have hcut_pred : ComputablePred fun z : (ℕ × List Bool) × ℕ ↦
      q + (2⁻¹ : ℚ) ^ z.2 < |((z.1.2.count true : ℚ) / (((z.1.1 + 1) ^ 2 : ℕ) : ℚ)) - φ z.2| :=
    computablePred_comp computablePred_rat_lt (hlhs_comp.pair hdiff_comp)
  have hR_re : REPred R := rePred_and hlen_pred.to_re (ComputablePred.rePred_exists hcut_pred)
  refine isUniformSigma01_iff_isUniformCEOpenSeq.mpr ⟨R, hR_re, fun k ↦ ?_⟩
  ext Y; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  refine ⟨fun hY ↦ ?_, fun ⟨σ, ⟨hlen, ℓ, hℓ⟩, hYσ⟩ ↦ ?_⟩
  · let σ := prefixWord Y ((k + 1) ^ 2)
    have hσ_len : σ.length = (k + 1) ^ 2 := length_prefixWord Y _
    have hmean_eq : boolPrefixMean Y ((k + 1) ^ 2) =
        (σ.count true : ℝ) / (((k + 1) ^ 2 : ℕ) : ℝ) := by
      rw [boolPrefixMean_eq_prefixWord_count]
    rw [hmean_eq] at hY
    have hpos : 0 < (|(σ.count true : ℝ) / (((k + 1) ^ 2 : ℕ) : ℝ) - (p : ℝ)| - (q : ℝ)) / 2 := by
      linarith
    obtain ⟨ℓ, hℓ⟩ := (tendsto_two_zpow_neg.eventually (gt_mem_nhds hpos)).exists
    have herr := hφ_err ℓ
    have htri : |(σ.count true : ℝ) / (((k + 1) ^ 2 : ℕ) : ℝ) - (p : ℝ)| ≤
        |(σ.count true : ℝ) / (((k + 1) ^ 2 : ℕ) : ℝ) - (φ ℓ : ℝ)| +
          |(p : ℝ) - (φ ℓ : ℝ)| := by
      have heq : (σ.count true : ℝ) / (((k + 1) ^ 2 : ℕ) : ℝ) - (p : ℝ) =
          ((σ.count true : ℝ) / (((k + 1) ^ 2 : ℕ) : ℝ) - (φ ℓ : ℝ)) -
            ((p : ℝ) - (φ ℓ : ℝ)) := by ring
      rw [heq]; exact abs_sub _ _
    have hlt_real : (q : ℝ) + (2 : ℝ) ^ (-(ℓ : ℤ)) <
        |(σ.count true : ℝ) / (((k + 1) ^ 2 : ℕ) : ℝ) - (φ ℓ : ℝ)| := by linarith
    have hlt_rat : q + (2⁻¹ : ℚ) ^ ℓ <
        |((σ.count true : ℚ) / (((k + 1) ^ 2 : ℕ) : ℚ)) - φ ℓ| := by
      refine Rat.cast_lt (K := ℝ).mp ?_
      rw [Rat.cast_add, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat, Rat.cast_abs, Rat.cast_sub,
        Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
      rwa [zpow_neg, zpow_natCast, ← inv_pow] at hlt_real
    exact ⟨σ, ⟨hσ_len, ℓ, hlt_rat⟩, prefixWord_self_mem_wordCylinder Y _⟩
  · have hpref : prefixWord Y ((k + 1) ^ 2) = σ := by
      rw [← hlen]; exact mem_wordCylinder_iff_prefixWord.mp hYσ
    have hmean_eq : boolPrefixMean Y ((k + 1) ^ 2) =
        (σ.count true : ℝ) / (((k + 1) ^ 2 : ℕ) : ℝ) := by
      rw [boolPrefixMean_eq_prefixWord_count, hpref]
    have hlt_real : (q : ℝ) + (2 : ℝ) ^ (-(ℓ : ℤ)) <
        |(σ.count true : ℝ) / (((k + 1) ^ 2 : ℕ) : ℝ) - (φ ℓ : ℝ)| := by
      have h' := Rat.cast_lt (K := ℝ).mpr hℓ
      rw [Rat.cast_add, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat, Rat.cast_abs, Rat.cast_sub,
        Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at h'
      rwa [zpow_neg, zpow_natCast, ← inv_pow]
    have herr := hφ_err ℓ
    have htri : |(σ.count true : ℝ) / (((k + 1) ^ 2 : ℕ) : ℝ) - (φ ℓ : ℝ)| ≤
        |(σ.count true : ℝ) / (((k + 1) ^ 2 : ℕ) : ℝ) - (p : ℝ)| +
          |(p : ℝ) - (φ ℓ : ℝ)| := by
      have heq : (σ.count true : ℝ) / (((k + 1) ^ 2 : ℕ) : ℝ) - (φ ℓ : ℝ) =
          ((σ.count true : ℝ) / (((k + 1) ^ 2 : ℕ) : ℝ) - (p : ℝ)) +
            ((p : ℝ) - (φ ℓ : ℝ)) := by ring
      rw [heq]; exact abs_add_le _ _
    rw [hmean_eq]; linarith

private lemma bernoulliProductMeasure_prefixMean_tail_le (p : unitInterval)
    {q : ℚ} (hq : 0 < q) (k : ℕ) :
    bernoulliProductMeasure p
        {Y : ℕ → Bool | (q : ℝ) < |boolPrefixMean Y ((k + 1) ^ 2) - (p : ℝ)|} ≤
      ENNReal.ofReal (1 / 4 / (q : ℝ) ^ 2 / ((k + 1 : ℝ) ^ 2)) := by
  let f : Bool → ℝ := fun b ↦ if b = true then 1 else 0
  have hint : ∫ b : Bool, f b ∂(ProbabilityTheory.bernoulliMeasure true false p) = (p : ℝ) := by
    rw [integral_bool_indicator, bernoulliMeasure_real_singleton_true]
  have htail := infinitePi_coord_tail_le (ProbabilityTheory.bernoulliMeasure true false p)
    (f := f) (Measurable.of_discrete) (a := 0) (b := 1)
    (Filter.Eventually.of_forall fun b ↦ by cases b <;> norm_num [f]) hq k
  rw [hint, ← bernoulliProductMeasure_def] at htail
  have heq : {Y : ℕ → Bool | (q : ℝ) < |boolPrefixMean Y ((k + 1) ^ 2) - (p : ℝ)|} =
      {Y : ℕ → Bool | (q : ℝ) <
        |(∑ i ∈ Finset.range ((k + 1) ^ 2), f (Y i)) / (((k + 1) ^ 2 : ℕ) : ℝ) - (p : ℝ)|} := by
    ext Y; simp only [Set.mem_ofPred_eq, boolPrefixMean_def, f]
  rw [heq]
  exact htail.trans_eq (by congr 1; norm_num)

/-- Effective strong law of large numbers for computable Bernoulli product measures: every
`(bernoulliProductMeasure p)`-Martin-Löf random sequence has limiting `true`-frequency `(p : ℝ)`. -/
theorem IsMeasureMLRandom.tendsto_boolPrefixMean_bernoulliProductMeasure
    {p : unitInterval} (hp : cauchyRepReal.IsComputablePoint (p : ℝ))
    {X : ℕ → Bool} (hX : IsMeasureMLRandom (bernoulliProductMeasure p) X) :
    Filter.Tendsto (boolPrefixMean X) Filter.atTop (𝓝 (p : ℝ)) := by
  refine tendsto_prefixMean_of_squares (C := 1) (by norm_num)
    (fun i ↦ by split_ifs <;> norm_num) fun q hq ↦ ?_
  have hev := eventually_not_mem_of_chebyshev_squares
    (boolPrefixMean_isUniformSigma01 p hp q) (c := 1 / 4 / (q : ℝ) ^ 2) (by positivity)
    (bernoulliProductMeasure_prefixMean_tail_le p hq) hX
  filter_upwards [hev] with k hk; exact not_lt.mp hk

/-- Effective strong law for `false`-frequencies of `(bernoulliProductMeasure p)`-Martin-Löf
random sequences: the empirical `false`-frequency tends to `1 - (p : ℝ)`. -/
theorem IsMeasureMLRandom.tendsto_boolPrefixMean_not_bernoulliProductMeasure
    {p : unitInterval} (hp : cauchyRepReal.IsComputablePoint (p : ℝ))
    {X : ℕ → Bool} (hX : IsMeasureMLRandom (bernoulliProductMeasure p) X) :
    Filter.Tendsto (boolPrefixMean (fun i ↦ !(X i))) Filter.atTop (𝓝 (1 - (p : ℝ))) := by
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (hX.tendsto_boolPrefixMean_bernoulliProductMeasure hp)
  refine ht.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (boolPrefixMean_not_eq X hn).symm

/-- Effective strong law for classical fair-coin Martin-Löf random sequences: the empirical
`true`-frequency tends to `1 / 2`. -/
theorem IsMartinLofRandom.tendsto_boolPrefixMean {X : ℕ → Bool} (hX : IsMartinLofRandom X) :
    Filter.Tendsto (boolPrefixMean X) Filter.atTop (𝓝 ((1 : ℝ) / 2)) := by
  have hhalf : cauchyRepReal.IsComputablePoint
      (((⟨1 / 2, by constructor <;> norm_num⟩ : unitInterval) : ℝ)) := by
    simpa using isComputablePoint_cauchyRepReal_rat (1 / 2)
  have hmlr : IsMeasureMLRandom
      (bernoulliProductMeasure ⟨1 / 2, by constructor <;> norm_num⟩) X := by
    rw [bernoulliProductMeasure_half_eq_fairCoinMeasure, isMeasureMLRandom_fairCoinMeasure_iff]
    exact hX
  simpa using hmlr.tendsto_boolPrefixMean_bernoulliProductMeasure hhalf

/-- Effective strong law for `false`-frequencies of fair-coin Martin-Löf random sequences. -/
theorem IsMartinLofRandom.tendsto_boolPrefixMean_not {X : ℕ → Bool} (hX : IsMartinLofRandom X) :
    Filter.Tendsto (boolPrefixMean (fun i ↦ !(X i))) Filter.atTop (𝓝 ((1 : ℝ) / 2)) := by
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hX.tendsto_boolPrefixMean
  rw [show (1 : ℝ) - (1 : ℝ) / 2 = (1 : ℝ) / 2 by norm_num] at ht
  refine ht.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (boolPrefixMean_not_eq X hn).symm

/-- Effective strong law along computable injective subsequences for computable Bernoulli product
measures. -/
theorem IsMeasureMLRandom.tendsto_boolPrefixMean_comp_of_computable_injective
    {p : unitInterval} (hp : cauchyRepReal.IsComputablePoint (p : ℝ))
    {X : ℕ → Bool} (hX : IsMeasureMLRandom (bernoulliProductMeasure p) X)
    {f : ℕ → ℕ} (hf : Computable f) (hf_inj : Function.Injective f) :
    Filter.Tendsto (boolPrefixMean (fun n ↦ X (f n))) Filter.atTop (𝓝 (p : ℝ)) :=
  (hX.comp_of_computable_injective hf hf_inj).tendsto_boolPrefixMean_bernoulliProductMeasure hp

/-- Effective strong law along computable strictly monotone subsequences for computable Bernoulli
product measures. -/
theorem IsMeasureMLRandom.tendsto_boolPrefixMean_comp_of_computable_strictMono
    {p : unitInterval} (hp : cauchyRepReal.IsComputablePoint (p : ℝ))
    {X : ℕ → Bool} (hX : IsMeasureMLRandom (bernoulliProductMeasure p) X)
    {f : ℕ → ℕ} (hf : Computable f) (hf_mono : StrictMono f) :
    Filter.Tendsto (boolPrefixMean (fun n ↦ X (f n))) Filter.atTop (𝓝 (p : ℝ)) :=
  (hX.comp_of_computable_strictMono hf hf_mono).tendsto_boolPrefixMean_bernoulliProductMeasure hp

/-- Effective strong law along computable injective subsequences for fair-coin Martin-Löf random
sequences (von Mises--Church stochasticity). -/
theorem IsMartinLofRandom.tendsto_boolPrefixMean_comp_of_computable_injective
    {X : ℕ → Bool} (hX : IsMartinLofRandom X)
    {f : ℕ → ℕ} (hf : Computable f) (hf_inj : Function.Injective f) :
    Filter.Tendsto (boolPrefixMean (fun n ↦ X (f n))) Filter.atTop (𝓝 ((1 : ℝ) / 2)) :=
  (hX.comp_of_computable_injective hf hf_inj).tendsto_boolPrefixMean

/-- Effective strong law along computable strictly monotone subsequences for fair-coin Martin-Löf
random sequences. -/
theorem IsMartinLofRandom.tendsto_boolPrefixMean_comp_of_computable_strictMono
    {X : ℕ → Bool} (hX : IsMartinLofRandom X)
    {f : ℕ → ℕ} (hf : Computable f) (hf_mono : StrictMono f) :
    Filter.Tendsto (boolPrefixMean (fun n ↦ X (f n))) Filter.atTop (𝓝 ((1 : ℝ) / 2)) :=
  (hX.comp_of_computable_strictMono hf hf_mono).tendsto_boolPrefixMean

end BernoulliStrongLaw

section BoundedRealStrongLaw

private lemma isUniformSigma01_piNat_eval {Y ι : Type*} [TopologicalSpace Y]
    [EffectiveRegularSpace Y] [Primcodable ι] {U : ι → Set Y} (hU : IsUniformSigma01 U) :
    IsUniformSigma01 (fun p : ι × ℕ ↦ {X : ℕ → Y | X p.2 ∈ U p.1}) := by
  obtain ⟨R, hR, hEq⟩ := isUniformSigma01_iff.mp hU
  have hB : IsUniformSigma01 (EffectiveRegularSpace.basisOpen (X := ℕ → Y)) :=
    isUniformSigma01_iff.mpr ⟨fun q ↦ q.1 = q.2,
      (computablePred_encode_eq Computable.fst Computable.snd).to_re,
      fun k ↦ by ext X; simp⟩
  have hB' : IsUniformSigma01 (fun q : (ι × ℕ) × ℕ ↦
      EffectiveRegularSpace.basisOpen (X := ℕ → Y) (singleCoordBasisCode q.1.2 q.2)) :=
    hB.comp_computable (computable_singleCoordBasisCode.comp
      (Computable.snd.comp Computable.fst) Computable.snd)
  have hR' : REPred fun q : (ι × ℕ) × ℕ ↦ R (q.1.1, q.2) :=
    hR.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
  have hset : (fun p : ι × ℕ ↦ {X : ℕ → Y | X p.2 ∈ U p.1}) =
      fun p : ι × ℕ ↦ ⋃ (k : ℕ) (_ : R (p.1, k)),
        EffectiveRegularSpace.basisOpen (X := ℕ → Y) (singleCoordBasisCode p.2 k) := by
    funext ⟨i, n⟩; rw [hEq i]; ext X
    simp [basisOpen_singleCoordBasisCode]
  rw [hset]
  exact hB'.biUnion_rePred hR'

private def enumBoxesAux (L : List (ℚ × ℚ)) : ℕ → List ((ℚ × ℚ) × ℕ)
  | 0 => []
  | k + 1 => Option.casesOn L[k]? (enumBoxesAux L k) fun b ↦ (b, k) :: enumBoxesAux L k

private def enumBoxes (L : List (ℚ × ℚ)) : List ((ℚ × ℚ) × ℕ) := enumBoxesAux L L.length

private lemma computable_enumBoxes : Computable enumBoxes := by
  let S := List ((ℚ × ℚ) × ℕ)
  have hget : Computable fun p : List (ℚ × ℚ) × (ℕ × S) ↦ p.1[p.2.1]? :=
    Computable.list_getElem?.comp Computable.fst (Computable.fst.comp Computable.snd)
  have hstep : Computable fun p : List (ℚ × ℚ) × (ℕ × S) ↦
      (Option.casesOn p.1[p.2.1]? p.2.2 fun b ↦ (b, p.2.1) :: p.2.2 : S) :=
    (Computable.option_casesOn (σ := S) hget (Computable.snd.comp Computable.snd)
      (Computable.list_cons.comp
        (Computable.snd.pair (Computable.fst.comp (Computable.snd.comp Computable.fst)))
        (Computable.snd.comp (Computable.snd.comp Computable.fst))).to₂).of_eq fun _ ↦ rfl
  have hrec := Computable.nat_rec (α := List (ℚ × ℚ) × ℕ) Computable.snd
    (Computable.const ([] : S)) (hstep.comp ((Computable.fst.comp Computable.fst).pair
      Computable.snd)).to₂
  refine (hrec.comp (Computable.id.pair Computable.list_length)).of_eq fun L ↦ ?_
  have haux : ∀ k : ℕ, Nat.rec ([] : S)
      (fun k ih ↦ Option.casesOn L[k]? ih fun b ↦ (b, k) :: ih) k = enumBoxesAux L k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => dsimp only; rw [ih]; rfl
  exact haux L.length

private lemma mem_enumBoxes_iff (L : List (ℚ × ℚ)) (p : (ℚ × ℚ) × ℕ) :
    p ∈ enumBoxes L ↔ ∃ (j : ℕ) (hj : j < L.length), L[j] = p.1 ∧ p.2 = j := by
  have haux : ∀ k : ℕ, p ∈ enumBoxesAux L k ↔
      ∃ (j : ℕ) (hj : j < min k L.length), L[j] = p.1 ∧ p.2 = j := fun k ↦ by
    induction k with
    | zero => simp [enumBoxesAux]
    | succ k ih =>
      dsimp only [enumBoxesAux]
      by_cases hk : k < L.length
      · rw [List.getElem?_eq_getElem hk]; simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨j, hj, hL, hp2⟩)
          · exact ⟨k, Nat.lt_min.mpr ⟨Nat.lt_succ_self k, hk⟩, rfl, rfl⟩
          · exact ⟨j, Nat.lt_min.mpr ⟨by omega, by omega⟩, hL, hp2⟩
        · rintro ⟨j, hj, hL, hp2⟩
          have hjk : j < k + 1 := (Nat.lt_min.mp hj).1
          by_cases hlt : j < k
          · right; exact ⟨j, Nat.lt_min.mpr ⟨hlt, by omega⟩, hL, hp2⟩
          · left; obtain rfl : j = k := by omega
            exact Prod.ext hL.symm hp2
      · have hle : L.length ≤ k := not_lt.mp hk
        rw [List.getElem?_eq_none hle, ih]
        constructor <;> rintro ⟨j, hj, h1, h2⟩ <;> exact ⟨j, by omega, h1, h2⟩
  simpa [enumBoxes] using haux L.length

private def sumBoxesAux (isSnd : Bool) (L : List (ℚ × ℚ)) : ℕ → ℚ
  | 0 => 0
  | k + 1 => Option.casesOn L[k]? (sumBoxesAux isSnd L k)
      fun b ↦ (if isSnd then b.2 else b.1) + sumBoxesAux isSnd L k

private def sumBoxes (isSnd : Bool) (L : List (ℚ × ℚ)) : ℚ := sumBoxesAux isSnd L L.length

private lemma computable_sumBoxes (isSnd : Bool) : Computable (sumBoxes isSnd) := by
  have hget : Computable fun p : List (ℚ × ℚ) × (ℕ × ℚ) ↦ p.1[p.2.1]? :=
    Computable.list_getElem?.comp Computable.fst (Computable.fst.comp Computable.snd)
  have hcoord : Computable fun q : (List (ℚ × ℚ) × (ℕ × ℚ)) × (ℚ × ℚ) ↦
      if isSnd then q.2.2 else q.2.1 := by
    cases isSnd
    · exact Computable.fst.comp Computable.snd
    · exact Computable.snd.comp Computable.snd
  have hstep : Computable fun p : List (ℚ × ℚ) × (ℕ × ℚ) ↦
      (Option.casesOn p.1[p.2.1]? p.2.2
        fun b ↦ (if isSnd then b.2 else b.1) + p.2.2 : ℚ) :=
    (Computable.option_casesOn (σ := ℚ) hget (Computable.snd.comp Computable.snd)
      (computable_rat_add.comp hcoord
        (Computable.snd.comp (Computable.snd.comp Computable.fst))).to₂).of_eq fun _ ↦ rfl
  have hrec := Computable.nat_rec (α := List (ℚ × ℚ) × ℕ) Computable.snd
    (Computable.const (0 : ℚ)) (hstep.comp ((Computable.fst.comp Computable.fst).pair
      Computable.snd)).to₂
  refine (hrec.comp (Computable.id.pair Computable.list_length)).of_eq fun L ↦ ?_
  have haux : ∀ k : ℕ, Nat.rec (0 : ℚ)
      (fun k ih ↦ Option.casesOn L[k]? ih fun b ↦ (if isSnd then b.2 else b.1) + ih) k =
      sumBoxesAux isSnd L k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => dsimp only; rw [ih]; rfl
  exact haux L.length

private lemma sumBoxes_cast_eq (isSnd : Bool) (L : List (ℚ × ℚ)) :
    (sumBoxes isSnd L : ℝ) = ∑ i ∈ Finset.range L.length,
      if h : i < L.length then ((if isSnd then L[i].2 else L[i].1 : ℚ) : ℝ) else 0 := by
  have haux : ∀ k : ℕ, (sumBoxesAux isSnd L k : ℝ) = ∑ i ∈ Finset.range (min k L.length),
      if h : i < L.length then ((if isSnd then L[i].2 else L[i].1 : ℚ) : ℝ) else 0 := fun k ↦ by
    induction k with
    | zero => simp [sumBoxesAux]
    | succ k ih =>
      dsimp only [sumBoxesAux]
      by_cases hk : k < L.length
      · rw [List.getElem?_eq_getElem hk, Rat.cast_add, ih, Nat.min_eq_left (by omega),
          Nat.min_eq_left (by omega), Finset.sum_range_succ]
        simp [hk, add_comm]
      · have hle : L.length ≤ k := not_lt.mp hk
        rw [List.getElem?_eq_none hle, ih, Nat.min_eq_right hle,
          Nat.min_eq_right (hle.trans (Nat.le_succ k))]
  simpa [sumBoxes] using haux L.length

private lemma realPrefixMean_isUniformSigma01 {m : ℝ}
    (hm : cauchyRepReal.IsComputablePoint m) (q : ℚ) :
    IsUniformSigma01 (fun k : ℕ ↦
      {X : ℕ → ℝ | (q : ℝ) <
        |(∑ i ∈ Finset.range ((k + 1) ^ 2), X i) / (((k + 1) ^ 2 : ℕ) : ℝ) - m|}) := by
  obtain ⟨r, hr_comp, hr_mem⟩ := Weihrauch.Representation.isComputablePoint_iff.mp hm
  let φ : ℕ → ℚ := fun ℓ ↦ Denumerable.ofNat ℚ (r ℓ)
  have hφ_comp : Computable φ := (Computable.ofNat ℚ).comp hr_comp
  have hφ_err : ∀ ℓ : ℕ, |m - (φ ℓ : ℝ)| ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) := fun ℓ ↦
    abs_sub_ofNat_le_of_mem_cauchyRepReal hr_mem ℓ
  let boxCoord : List (ℚ × ℚ) × ((ℚ × ℚ) × ℕ) → Set (ℕ → ℝ) := fun p ↦
    {X : ℕ → ℝ | X p.2.2 ∈ Set.Ioo (p.2.1.1 : ℝ) (p.2.1.2 : ℝ)}
  have hboxCoord_sig : IsUniformSigma01 boxCoord :=
    (isUniformSigma01_piNat_eval isUniformSigma01_real_Ioo_rat).comp_computable Computable.snd
  let boxSet : List (ℚ × ℚ) → Set (ℕ → ℝ) := fun L ↦ ⋂ p ∈ enumBoxes L, boxCoord (L, p)
  have hboxSet_sig : IsUniformSigma01 boxSet :=
    isUniformSigma01_finInter_list hboxCoord_sig computable_enumBoxes
  let P_box : ℕ × List (ℚ × ℚ) → Prop := fun kL ↦
    kL.2.length = (kL.1 + 1) ^ 2 ∧
      ∃ ℓ : ℕ,
        (φ ℓ + q + (2⁻¹ : ℚ) ^ ℓ) * (((kL.1 + 1) ^ 2 : ℕ) : ℚ) < sumBoxes false kL.2 ∨
        sumBoxes true kL.2 < (φ ℓ - q - (2⁻¹ : ℚ) ^ ℓ) * (((kL.1 + 1) ^ 2 : ℕ) : ℚ)
  have hsq_comp : Computable fun k : ℕ ↦ (k + 1) ^ 2 :=
    (Primrec.nat_mul.to_comp.comp (Computable.succ.comp Computable.id)
      (Computable.succ.comp Computable.id)).of_eq fun k ↦ (sq (k + 1)).symm
  have hlen_pred : ComputablePred fun kL : ℕ × List (ℚ × ℚ) ↦
      kL.2.length = (kL.1 + 1) ^ 2 :=
    computablePred_encode_eq (Computable.list_length.comp Computable.snd)
      (hsq_comp.comp Computable.fst)
  have hpow_rat : Computable fun z : (ℕ × List (ℚ × ℚ)) × ℕ ↦ (((z.1.1 + 1) ^ 2 : ℕ) : ℚ) :=
    computable_rat_ofNat.comp (hsq_comp.comp (Computable.fst.comp Computable.fst))
  have hhalf_pow : Computable fun z : (ℕ × List (ℚ × ℚ)) × ℕ ↦ (2⁻¹ : ℚ) ^ z.2 :=
    computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ)) Computable.snd
  have hlo_bound : Computable fun z : (ℕ × List (ℚ × ℚ)) × ℕ ↦
      (φ z.2 + q + (2⁻¹ : ℚ) ^ z.2) * (((z.1.1 + 1) ^ 2 : ℕ) : ℚ) :=
    computable_rat_mul.comp (computable_rat_add.comp
      (computable_rat_add.comp (hφ_comp.comp Computable.snd) (Computable.const q)) hhalf_pow)
      hpow_rat
  have hhi_bound : Computable fun z : (ℕ × List (ℚ × ℚ)) × ℕ ↦
      (φ z.2 - q - (2⁻¹ : ℚ) ^ z.2) * (((z.1.1 + 1) ^ 2 : ℕ) : ℚ) :=
    computable_rat_mul.comp (computable_rat_sub.comp
      (computable_rat_sub.comp (hφ_comp.comp Computable.snd) (Computable.const q)) hhalf_pow)
      hpow_rat
  have hcond1 : ComputablePred fun z : (ℕ × List (ℚ × ℚ)) × ℕ ↦
      (φ z.2 + q + (2⁻¹ : ℚ) ^ z.2) * (((z.1.1 + 1) ^ 2 : ℕ) : ℚ) < sumBoxes false z.1.2 :=
    computablePred_comp computablePred_rat_lt
      (hlo_bound.pair ((computable_sumBoxes false).comp (Computable.snd.comp Computable.fst)))
  have hcond2 : ComputablePred fun z : (ℕ × List (ℚ × ℚ)) × ℕ ↦
      sumBoxes true z.1.2 < (φ z.2 - q - (2⁻¹ : ℚ) ^ z.2) * (((z.1.1 + 1) ^ 2 : ℕ) : ℚ) :=
    computablePred_comp computablePred_rat_lt
      (((computable_sumBoxes true).comp (Computable.snd.comp Computable.fst)).pair hhi_bound)
  have hP_re : REPred P_box :=
    rePred_and hlen_pred.to_re (ComputablePred.rePred_exists (computablePred_or hcond1 hcond2))
  have hUnif := (hboxSet_sig.comp_computable (ι' := ℕ × List (ℚ × ℚ))
    Computable.snd).biUnion_rePred hP_re
  obtain ⟨R_fin, hR_fin, hEq_fin⟩ := isUniformSigma01_iff.mp hUnif
  refine isUniformSigma01_iff.mpr ⟨R_fin, hR_fin, fun k ↦ ?_⟩
  rw [← hEq_fin k]
  ext X; simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
  let n : ℕ := (k + 1) ^ 2
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (by positivity)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  constructor
  · intro hX
    rcases lt_abs.mp hX with hgt | hlt
    · have hpos : 0 < ((∑ i ∈ Finset.range n, X i) / (n : ℝ) - (m + (q : ℝ))) / 4 := by
        linarith
      obtain ⟨ℓ, hℓ⟩ := (tendsto_two_zpow_neg.eventually (gt_mem_nhds hpos)).exists
      have herr := (abs_le.mp (hφ_err ℓ)).1
      let S := ∑ i ∈ Finset.range n, X i
      have hgap : ((φ ℓ : ℝ) + (q : ℝ) + (2 : ℝ) ^ (-(ℓ : ℤ))) * (n : ℝ) < S :=
        (lt_div_iff₀ hnR).mp (by linarith)
      let δ : ℝ := (S - ((φ ℓ : ℝ) + (q : ℝ) + (2 : ℝ) ^ (-(ℓ : ℤ))) * (n : ℝ)) / (n : ℝ)
      have hδ : 0 < δ := div_pos (sub_pos.mpr hgap) hnR
      choose u hu using fun i : Fin n ↦
        exists_rat_btwn (show X i.1 - δ < X i.1 by linarith)
      choose v hv using fun i : Fin n ↦ exists_rat_gt (X i.1)
      let L : List (ℚ × ℚ) := List.ofFn fun i : Fin n ↦ (u i, v i)
      refine ⟨L, ⟨List.length_ofFn, ℓ, Or.inl ?_⟩, ?_⟩
      · dsimp only
        refine Rat.cast_lt (K := ℝ).mp ?_
        have hsum_L : (sumBoxes false L : ℝ) =
            ∑ i ∈ Finset.range n, if h : i < n then (u ⟨i, h⟩ : ℝ) else 0 := by
          rw [sumBoxes_cast_eq false]
          refine Finset.sum_congr (congrArg Finset.range List.length_ofFn) fun i hi ↦ ?_
          have hi' : i < n := Finset.mem_range.mp hi
          simp [hi', L]
        rw [Rat.cast_mul, Rat.cast_add, Rat.cast_add, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat,
          Rat.cast_natCast, inv_pow, ← zpow_natCast, ← zpow_neg, hsum_L]
        have hsum_u : ∑ i ∈ Finset.range n, (X i - δ) <
            ∑ i ∈ Finset.range n, if h : i < n then (u ⟨i, h⟩ : ℝ) else 0 :=
          Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hn_pos⟩ fun i hi ↦ by
            have hi' : i < n := Finset.mem_range.mp hi
            simp only [hi', ↓reduceDIte]; exact (hu ⟨i, hi'⟩).1
        have hsub : ∑ i ∈ Finset.range n, (X i - δ) =
            ((φ ℓ : ℝ) + (q : ℝ) + (2 : ℝ) ^ (-(ℓ : ℤ))) * (n : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp only [δ, S]; field_simp [hnR.ne']; ring
        exact hsub.symm ▸ hsum_u
      · rw [Set.mem_iInter₂]
        intro p hp
        obtain ⟨j, hj, hL, hp2⟩ := (mem_enumBoxes_iff L p).mp hp
        have hj' : j < n := by simpa [L] using hj
        simp only [boxCoord, Set.mem_ofPred_eq, Set.mem_Ioo, hp2, ← hL, L, List.getElem_ofFn]
        exact ⟨(hu ⟨j, hj'⟩).2, hv ⟨j, hj'⟩⟩
    · have hpos : 0 < ((m - (q : ℝ)) - (∑ i ∈ Finset.range n, X i) / (n : ℝ)) / 4 := by
        linarith
      obtain ⟨ℓ, hℓ⟩ := (tendsto_two_zpow_neg.eventually (gt_mem_nhds hpos)).exists
      have herr := (abs_le.mp (hφ_err ℓ)).2
      let S := ∑ i ∈ Finset.range n, X i
      have hgap : S < ((φ ℓ : ℝ) - (q : ℝ) - (2 : ℝ) ^ (-(ℓ : ℤ))) * (n : ℝ) :=
        (div_lt_iff₀ hnR).mp (by linarith)
      let δ : ℝ := (((φ ℓ : ℝ) - (q : ℝ) - (2 : ℝ) ^ (-(ℓ : ℤ))) * (n : ℝ) - S) / (n : ℝ)
      have hδ : 0 < δ := div_pos (sub_pos.mpr hgap) hnR
      choose u hu using fun i : Fin n ↦ exists_rat_lt (X i.1)
      choose v hv using fun i : Fin n ↦
        exists_rat_btwn (show X i.1 < X i.1 + δ by linarith)
      let L : List (ℚ × ℚ) := List.ofFn fun i : Fin n ↦ (u i, v i)
      refine ⟨L, ⟨List.length_ofFn, ℓ, Or.inr ?_⟩, ?_⟩
      · dsimp only
        refine Rat.cast_lt (K := ℝ).mp ?_
        have hsum_L : (sumBoxes true L : ℝ) =
            ∑ i ∈ Finset.range n, if h : i < n then (v ⟨i, h⟩ : ℝ) else 0 := by
          rw [sumBoxes_cast_eq true]
          refine Finset.sum_congr (congrArg Finset.range List.length_ofFn) fun i hi ↦ ?_
          have hi' : i < n := Finset.mem_range.mp hi
          simp [hi', L]
        rw [Rat.cast_mul, Rat.cast_sub, Rat.cast_sub, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat,
          Rat.cast_natCast, inv_pow, ← zpow_natCast, ← zpow_neg, hsum_L]
        have hsum_v : (∑ i ∈ Finset.range n, if h : i < n then (v ⟨i, h⟩ : ℝ) else 0) <
            ∑ i ∈ Finset.range n, (X i + δ) :=
          Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hn_pos⟩ fun i hi ↦ by
            have hi' : i < n := Finset.mem_range.mp hi
            simp only [hi', ↓reduceDIte]; exact (hv ⟨i, hi'⟩).2
        have hadd : ∑ i ∈ Finset.range n, (X i + δ) =
            ((φ ℓ : ℝ) - (q : ℝ) - (2 : ℝ) ^ (-(ℓ : ℤ))) * (n : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp only [δ, S]; field_simp [hnR.ne']; ring
        exact hsum_v.trans_eq hadd
      · rw [Set.mem_iInter₂]
        intro p hp
        obtain ⟨j, hj, hL, hp2⟩ := (mem_enumBoxes_iff L p).mp hp
        have hj' : j < n := by simpa [L] using hj
        simp only [boxCoord, Set.mem_ofPred_eq, Set.mem_Ioo, hp2, ← hL, L, List.getElem_ofFn]
        exact ⟨hu ⟨j, hj'⟩, (hv ⟨j, hj'⟩).1⟩
  · rintro ⟨L, ⟨hlen, ℓ, hℓ⟩, hXL⟩
    dsimp only at hlen hℓ
    have hmem : ∀ (i : ℕ) (hiL : i < L.length), (L[i].1 : ℝ) < X i ∧ X i < (L[i].2 : ℝ) := by
      intro i hiL
      exact Set.mem_Ioo.mp (Set.mem_iInter₂.mp hXL (L[i], i)
        ((mem_enumBoxes_iff L (L[i], i)).mpr ⟨i, hiL, rfl, rfl⟩))
    have hlen' : L.length = n := hlen
    have hsum_lo : (sumBoxes false L : ℝ) < ∑ i ∈ Finset.range n, X i := by
      rw [sumBoxes_cast_eq false, ← hlen']
      refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ fun i hi ↦ ?_
      have hiL : i < L.length := Finset.mem_range.mp hi
      simp only [hiL, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]; exact (hmem i hiL).1
    have hsum_hi : ∑ i ∈ Finset.range n, X i < (sumBoxes true L : ℝ) := by
      rw [sumBoxes_cast_eq true, ← hlen']
      refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ fun i hi ↦ ?_
      have hiL : i < L.length := Finset.mem_range.mp hi
      simp only [hiL, ↓reduceDIte, ↓reduceIte]; exact (hmem i hiL).2
    have herr := abs_le.mp (hφ_err ℓ)
    rcases hℓ with hlt | hlt
    · have hltR := Rat.cast_lt (K := ℝ).mpr hlt
      rw [Rat.cast_mul, Rat.cast_add, Rat.cast_add, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat,
        Rat.cast_natCast, inv_pow, ← zpow_natCast, ← zpow_neg] at hltR
      have h1 : ((φ ℓ : ℝ) + (q : ℝ) + (2 : ℝ) ^ (-(ℓ : ℤ))) * (n : ℝ) <
          ∑ i ∈ Finset.range n, X i := hltR.trans hsum_lo
      have h2 : (φ ℓ : ℝ) + (q : ℝ) + (2 : ℝ) ^ (-(ℓ : ℤ)) <
          (∑ i ∈ Finset.range n, X i) / (n : ℝ) := (lt_div_iff₀ hnR).mpr h1
      exact lt_abs.mpr (Or.inl (by linarith [herr.2]))
    · have hltR := Rat.cast_lt (K := ℝ).mpr hlt
      rw [Rat.cast_mul, Rat.cast_sub, Rat.cast_sub, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat,
        Rat.cast_natCast, inv_pow, ← zpow_natCast, ← zpow_neg] at hltR
      have h1 : ∑ i ∈ Finset.range n, X i <
          ((φ ℓ : ℝ) - (q : ℝ) - (2 : ℝ) ^ (-(ℓ : ℤ))) * (n : ℝ) := hsum_hi.trans hltR
      have h2 : (∑ i ∈ Finset.range n, X i) / (n : ℝ) <
          (φ ℓ : ℝ) - (q : ℝ) - (2 : ℝ) ^ (-(ℓ : ℤ)) := (div_lt_iff₀ hnR).mpr h1
      exact lt_abs.mpr (Or.inr (by linarith [herr.1]))

private lemma infinitePi_bounded_real_coords {ν : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsProbabilityMeasure ν] {a b : ℝ} (hbnd : ν (Set.Icc a b)ᶜ = 0)
    {X : ℕ → ℝ} (hX : IsMeasureMLRandom (MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ ν) X) :
    ∃ A B : ℚ, ∀ i : ℕ, (A : ℝ) ≤ X i ∧ X i ≤ (B : ℝ) := by
  obtain ⟨A, hA⟩ := exists_rat_lt a
  obtain ⟨B, hB⟩ := exists_rat_gt b
  let μ := MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ ν
  let U_lo : ℕ → Set (ℕ → ℝ) := fun i ↦ {Y : ℕ → ℝ | Y i < (A : ℝ)}
  let U_hi : ℕ → Set (ℕ → ℝ) := fun i ↦ {Y : ℕ → ℝ | (B : ℝ) < Y i}
  have hlo_sig : IsUniformSigma01 U_lo :=
    (isUniformSigma01_piNat_eval isUniformSigma01_real_Iio_rat).comp_computable
      ((Computable.const A).pair Computable.id)
  have hhi_sig : IsUniformSigma01 U_hi :=
    (isUniformSigma01_piNat_eval isUniformSigma01_real_Ioi_rat).comp_computable
      ((Computable.const B).pair Computable.id)
  let V : ℕ → Set (ℕ → ℝ) := fun _ ↦ ⋃ i : ℕ, (U_lo i ∪ U_hi i)
  have hV_sig : IsUniformSigma01 V :=
    ((hlo_sig.union hhi_sig).comp_computable Computable.snd).iUnion_nat
  have hV_meas : ∀ m : ℕ, μ (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := fun m ↦ by
    have hcoord_zero : ∀ i : ℕ, μ (U_lo i ∪ U_hi i) = 0 := fun i ↦ by
      have hmp : MeasureTheory.MeasurePreserving (Function.eval i) μ ν :=
        ⟨measurable_pi_apply i, MeasureTheory.Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ν) i⟩
      have hpre : U_lo i ∪ U_hi i =
          (Function.eval i) ⁻¹' (Set.Iio (A : ℝ) ∪ Set.Ioi (B : ℝ)) := by ext Y; rfl
      have hsub : Set.Iio (A : ℝ) ∪ Set.Ioi (B : ℝ) ⊆ (Set.Icc a b)ᶜ := fun x hx ↦ by
        simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]
        rcases hx with hx | hx <;> [exact Or.inl (hx.trans hA); exact Or.inr (hB.trans hx)]
      rw [hpre, hmp.measure_preimage (isOpen_Iio.union isOpen_Ioi).measurableSet.nullMeasurableSet]
      exact le_antisymm ((MeasureTheory.measure_mono hsub).trans hbnd.le) zero_le
    have hzero : μ (V m) = 0 :=
      le_antisymm ((MeasureTheory.measure_iUnion_le _).trans (by simp [hcoord_zero])) zero_le
    rw [hzero]; exact zero_le
  have hnot := (isMeasureMLRandom_iff.mp hX) V (isMeasureMLTest_iff.mpr ⟨hV_sig, hV_meas⟩)
  refine ⟨A, B, fun i ↦ ?_⟩
  have hni : X ∉ U_lo i ∪ U_hi i := fun hmem ↦
    hnot (Set.mem_iInter.mpr fun _ ↦ Set.mem_iUnion.mpr ⟨i, hmem⟩)
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, U_lo, U_hi] at hni
  exact hni

/-- Effective strong law of large numbers for bounded i.i.d. real-valued processes with computable
mean: every `Measure.infinitePi (fun _ ↦ ν)`-Martin-Löf random sequence `X : ℕ → ℝ` satisfies
the strong law `(∑ i ∈ range n, X i) / n → ∫ x, x ∂ν`. -/
theorem IsMeasureMLRandom.tendsto_realPrefixMean_infinitePi
    {ν : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure ν]
    {a b : ℝ} (hbnd : ν (Set.Icc a b)ᶜ = 0)
    (hm : cauchyRepReal.IsComputablePoint (∫ x : ℝ, x ∂ν))
    {X : ℕ → ℝ} (hX : IsMeasureMLRandom (MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ ν) X) :
    Filter.Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i) / (n : ℝ)) Filter.atTop
      (𝓝 (∫ x : ℝ, x ∂ν)) := by
  obtain ⟨A, B, hAB⟩ := infinitePi_bounded_real_coords hbnd hX
  let C : ℝ := max |(A : ℝ)| |(B : ℝ)|
  have hC : ∀ i : ℕ, |X i| ≤ C := fun i ↦ abs_le_max_abs_abs (hAB i).1 (hAB i).2
  refine tendsto_prefixMean_of_squares (C := C) (le_trans (abs_nonneg _) (le_max_left _ _)) hC
    fun q hq ↦ ?_
  have htail : ∀ k : ℕ, (MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ ν)
      {Y : ℕ → ℝ | (q : ℝ) <
        |(∑ i ∈ Finset.range ((k + 1) ^ 2), Y i) / (((k + 1) ^ 2 : ℕ) : ℝ) -
          ∫ x : ℝ, x ∂ν|} ≤
      ENNReal.ofReal (((b - a) / 2) ^ 2 / (q : ℝ) ^ 2 / ((k + 1 : ℝ) ^ 2)) := fun k ↦
    infinitePi_coord_tail_le ν measurable_id
      (MeasureTheory.ae_iff.mpr hbnd) hq k
  have hev := eventually_not_mem_of_chebyshev_squares
    (realPrefixMean_isUniformSigma01 hm q) (c := ((b - a) / 2) ^ 2 / (q : ℝ) ^ 2)
    (by positivity) htail hX
  filter_upwards [hev] with k hk; exact not_lt.mp hk

end BoundedRealStrongLaw

section DeFinettiCredenceBridge

/-- Each coordinate marginal of `bernoulliProductMeasure p` is `bernoulliMeasure true false p`. -/
theorem bernoulliProductMeasure_map_eval (p : unitInterval) (n : ℕ) :
    (bernoulliProductMeasure p).map (fun ω : ℕ → Bool ↦ ω n) =
      ProbabilityTheory.bernoulliMeasure true false p := by
  rw [bernoulliProductMeasure_def]
  exact MeasureTheory.Measure.infinitePi_map_eval
    (μ := fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure true false p) n

/-- Single-coordinate `true` probability under `bernoulliProductMeasure p`. -/
theorem bernoulliProductMeasure_eval_singleton_true (p : unitInterval) (n : ℕ) :
    bernoulliProductMeasure p {ω : ℕ → Bool | ω n = true} = ENNReal.ofReal (p : ℝ) := by
  have hpre : {ω : ℕ → Bool | ω n = true} = (fun ω : ℕ → Bool ↦ ω n) ⁻¹' {true} := rfl
  rw [hpre, ← MeasureTheory.Measure.map_apply (measurable_pi_apply n)
    (measurableSet_singleton true), bernoulliProductMeasure_map_eval,
    bernoulliMeasure_singleton_true]

/-- Real-valued single-coordinate `true` probability under `bernoulliProductMeasure p`. -/
theorem bernoulliProductMeasure_real_eval_singleton_true (p : unitInterval) (n : ℕ) :
    (bernoulliProductMeasure p).real {ω : ℕ → Bool | ω n = true} = (p : ℝ) := by
  rw [MeasureTheory.measureReal_def, bernoulliProductMeasure_eval_singleton_true,
    ENNReal.toReal_ofReal p.2.1]

private lemma measurableSet_tendsto_boolPrefixMean (l : ℝ) :
    MeasurableSet {ω : ℕ → Bool | Filter.Tendsto (boolPrefixMean ω) Filter.atTop (𝓝 l)} := by
  have heq : {ω : ℕ → Bool | Filter.Tendsto (boolPrefixMean ω) Filter.atTop (𝓝 l)} =
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ (n : ℕ) (_ : N ≤ n),
        {ω : ℕ → Bool | |boolPrefixMean ω n - l| < 1 / ((m : ℝ) + 1)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    rw [Metric.tendsto_atTop]
    refine ⟨fun h m ↦ ?_, fun h ε hε ↦ ?_⟩
    · obtain ⟨N, hN⟩ := h (1 / ((m : ℝ) + 1)) (by positivity)
      exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using hN n hn⟩
    · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h m
      exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using (hN n hn).trans hm⟩
  rw [heq]
  refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
  have hm_mean : Measurable fun ω : ℕ → Bool ↦ boolPrefixMean ω n := by
    simp_rw [boolPrefixMean_def]
    refine (Finset.measurable_sum (Finset.range n) fun i _ ↦ ?_).div_const (n : ℝ)
    exact (Measurable.of_discrete (f := fun b : Bool ↦ if b = true then (1 : ℝ) else 0)).comp
      (measurable_pi_apply i)
  exact measurableSet_lt (continuous_abs.measurable.comp (hm_mean.sub_const l)) measurable_const

private lemma probabilityMeasure_eq_bernoulli_of_real_true
    (P : MeasureTheory.ProbabilityMeasure Bool) (p₀ : unitInterval)
    (hp : (P : MeasureTheory.Measure Bool).real {true} = (p₀ : ℝ)) :
    P = ⟨ProbabilityTheory.bernoulliMeasure true false p₀, inferInstance⟩ := by
  apply MeasureTheory.ProbabilityMeasure.toMeasure_injective
  change (P : MeasureTheory.Measure Bool) = ProbabilityTheory.bernoulliMeasure true false p₀
  refine MeasureTheory.Measure.ext_of_singleton fun b ↦ ?_
  have htrue : (P : MeasureTheory.Measure Bool) {true} = ENNReal.ofReal (p₀ : ℝ) := by
    rw [← hp, MeasureTheory.ofReal_measureReal (MeasureTheory.measure_ne_top _ _)]
  cases b
  · have hfalse_compl : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext x; cases x <;> simp
    have hprob : (P : MeasureTheory.Measure Bool) Set.univ = 1 := MeasureTheory.measure_univ
    have h1 : (P : MeasureTheory.Measure Bool) {false} = 1 - ENNReal.ofReal (p₀ : ℝ) := by
      rw [hfalse_compl, MeasureTheory.measure_compl (measurableSet_singleton true)
        (MeasureTheory.measure_ne_top _ _), hprob, htrue]
    have h2 : ProbabilityTheory.bernoulliMeasure true false p₀ {false} =
        1 - ENNReal.ofReal (p₀ : ℝ) := by
      rw [bernoulliMeasure_singleton_false, ENNReal.ofReal_sub _ p₀.2.1, ENNReal.ofReal_one]
    rw [h1, h2]
  · rw [htrue, bernoulliMeasure_singleton_true]

private lemma ae_eq_infinitePi_tendsto_boolPrefixMean
    (P : MeasureTheory.ProbabilityMeasure Bool) :
    ∀ᵐ ω ∂(MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ (P : MeasureTheory.Measure Bool)),
      Filter.Tendsto (boolPrefixMean ω) Filter.atTop
        (𝓝 ((P : MeasureTheory.Measure Bool).real {true})) := by
  let μ := MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ (P : MeasureTheory.Measure Bool)
  let f : Bool → ℝ := fun b ↦ if b = true then 1 else 0
  let Z : ℕ → (ℕ → Bool) → ℝ := fun i ω ↦ f (ω i)
  have hf_meas : Measurable f := Measurable.of_discrete
  have hZ_int : MeasureTheory.Integrable (Z 0) μ :=
    MeasureTheory.Integrable.of_bound
      ((hf_meas.comp (measurable_pi_apply 0)).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun ω ↦ by dsimp only [Z, f]; split_ifs <;> simp)
  have hZ_indep : Pairwise fun i j ↦ ProbabilityTheory.IndepFun (Z i) (Z j) μ :=
    fun i j hij ↦ (ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ hf_meas).indepFun hij
  have hZ_ident : ∀ i : ℕ, ProbabilityTheory.IdentDistrib (Z i) (Z 0) μ μ := fun i ↦
    { aemeasurable_fst := (hf_meas.comp (measurable_pi_apply i)).aemeasurable
      aemeasurable_snd := (hf_meas.comp (measurable_pi_apply 0)).aemeasurable
      map_eq := by
        have hmap : ∀ j : ℕ, μ.map (Z j) = (P : MeasureTheory.Measure Bool).map f := fun j ↦ by
          change μ.map (f ∘ fun ω : ℕ → Bool ↦ ω j) = _
          rw [← MeasureTheory.Measure.map_map hf_meas (measurable_pi_apply j),
            MeasureTheory.Measure.infinitePi_map_eval
              (μ := fun _ : ℕ ↦ (P : MeasureTheory.Measure Bool)) j]
        rw [hmap i, hmap 0] }
  have hslln := ProbabilityTheory.strong_law_ae Z hZ_int hZ_indep hZ_ident
  have hexp : ∫ ω : ℕ → Bool, Z 0 ω ∂μ = (P : MeasureTheory.Measure Bool).real {true} := by
    have hmap : μ.map (fun ω : ℕ → Bool ↦ ω 0) = (P : MeasureTheory.Measure Bool) :=
      MeasureTheory.Measure.infinitePi_map_eval
        (μ := fun _ : ℕ ↦ (P : MeasureTheory.Measure Bool)) 0
    calc ∫ ω : ℕ → Bool, f (ω 0) ∂μ
        = ∫ b : Bool, f b ∂(μ.map (fun ω : ℕ → Bool ↦ ω 0)) :=
          (MeasureTheory.integral_map (measurable_pi_apply 0).aemeasurable
            hf_meas.aestronglyMeasurable).symm
      _ = ∫ b : Bool, f b ∂(P : MeasureTheory.Measure Bool) := by rw [hmap]
      _ = (P : MeasureTheory.Measure Bool).real {true} := integral_bool_indicator _
  rw [hexp] at hslln
  refine hslln.mono fun ω hω ↦ hω.congr fun n ↦ ?_
  simp only [boolPrefixMean_def, Z, f, smul_eq_mul, div_eq_inv_mul]

private lemma measure_eq_dirac_of_ae_eq {α : Type*} [MeasurableSpace α]
    {π : MeasureTheory.Measure α} [MeasureTheory.IsProbabilityMeasure π]
    {a₀ : α} (h : ∀ᵐ a ∂π, a = a₀) : π = MeasureTheory.Measure.dirac a₀ := by
  have hnull : π {a | a ≠ a₀} = 0 := MeasureTheory.ae_iff.mp h
  refine MeasureTheory.Measure.ext fun s hs ↦ ?_
  by_cases ha : a₀ ∈ s
  · have hcompl : sᶜ ⊆ {a | a ≠ a₀} := fun a hac heq ↦ hac (heq ▸ ha)
    have hs_compl : π sᶜ = 0 :=
      le_antisymm ((MeasureTheory.measure_mono hcompl).trans hnull.le) zero_le
    rw [MeasureTheory.Measure.dirac_apply' _ hs, Set.indicator_of_mem ha, Pi.one_apply,
      (MeasureTheory.prob_compl_eq_zero_iff hs).mp hs_compl]
  · have hsub : s ⊆ {a | a ≠ a₀} := fun a has heq ↦ ha (heq ▸ has)
    have hs_zero : π s = 0 :=
      le_antisymm ((MeasureTheory.measure_mono hsub).trans hnull.le) zero_le
    rw [MeasureTheory.Measure.dirac_apply' _ hs, Set.indicator_of_notMem ha, hs_zero]

/-- De Finetti single-case credence identification: any exchangeable probability measure `C` on
`ℕ → Bool` giving `C`-almost sure limiting `true`-frequency `p₀` equals
`bernoulliProductMeasure p₀`. -/
theorem exchangeableLaw_eq_bernoulliProductMeasure_of_ae_tendsto
    {C : MeasureTheory.Measure (ℕ → Bool)} [MeasureTheory.IsProbabilityMeasure C]
    (hC : TauCeti.Probability.ExchangeableLaw C) (p₀ : unitInterval)
    (hfreq : ∀ᵐ ω ∂C, Filter.Tendsto (boolPrefixMean ω) Filter.atTop (𝓝 (p₀ : ℝ))) :
    C = bernoulliProductMeasure p₀ := by
  let ρ : {ρ : MeasureTheory.ProbabilityMeasure (ℕ → Bool) //
      TauCeti.Probability.ExchangeableLaw (ρ : MeasureTheory.Measure (ℕ → Bool))} :=
    ⟨⟨C, inferInstance⟩, hC⟩
  let π := TauCeti.Probability.deFinettiEquiv.symm ρ
  have hC_bary : C = MeasureTheory.Measure.deFinettiBarycenter
      (π : MeasureTheory.Measure (MeasureTheory.ProbabilityMeasure Bool)) :=
    (TauCeti.Probability.deFinettiBarycenter_deFinettiEquiv_symm ρ).symm
  let S : Set (ℕ → Bool) :=
    {ω : ℕ → Bool | Filter.Tendsto (boolPrefixMean ω) Filter.atTop (𝓝 (p₀ : ℝ))}
  have hS_meas : MeasurableSet S := measurableSet_tendsto_boolPrefixMean (p₀ : ℝ)
  have hC_null : C Sᶜ = 0 := MeasureTheory.ae_iff.mp hfreq
  rw [hC_bary, MeasureTheory.Measure.deFinettiBarycenter_apply _ hS_meas.compl] at hC_null
  have hmeas_integrand : Measurable fun P : MeasureTheory.ProbabilityMeasure Bool ↦
      (MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ (P : MeasureTheory.Measure Bool)) Sᶜ :=
    (MeasureTheory.Measure.measurable_coe hS_meas.compl).comp
      TauCeti.MeasureTheory.measurable_infinitePi_const
  have hae_P := (MeasureTheory.lintegral_eq_zero_iff hmeas_integrand).mp hC_null
  let P₀ : MeasureTheory.ProbabilityMeasure Bool :=
    ⟨ProbabilityTheory.bernoulliMeasure true false p₀, inferInstance⟩
  have hae_eq : ∀ᵐ P ∂(π : MeasureTheory.Measure (MeasureTheory.ProbabilityMeasure Bool)),
      P = P₀ := by
    filter_upwards [hae_P] with P hP
    have h1 : ∀ᵐ ω ∂(MeasureTheory.Measure.infinitePi fun _ : ℕ ↦
        (P : MeasureTheory.Measure Bool)), ω ∈ S := MeasureTheory.mem_ae_iff.mpr hP
    have h2 := ae_eq_infinitePi_tendsto_boolPrefixMean P
    obtain ⟨ω, hω1, hω2⟩ := (h1.and h2).exists
    exact probabilityMeasure_eq_bernoulli_of_real_true P p₀
      (tendsto_nhds_unique hω2 hω1)
  have hπ_dirac : (π : MeasureTheory.Measure (MeasureTheory.ProbabilityMeasure Bool)) =
      MeasureTheory.Measure.dirac P₀ := measure_eq_dirac_of_ae_eq hae_eq
  rw [hC_bary, hπ_dirac, MeasureTheory.Measure.deFinettiBarycenter_dirac,
    bernoulliProductMeasure_def]
  rfl

/-- Single-trial `true` probability under an exchangeable law with almost sure limiting
frequency `p₀`. -/
theorem exchangeableLaw_eval_singleton_true_eq_of_ae_tendsto
    {C : MeasureTheory.Measure (ℕ → Bool)} [MeasureTheory.IsProbabilityMeasure C]
    (hC : TauCeti.Probability.ExchangeableLaw C) (p₀ : unitInterval)
    (hfreq : ∀ᵐ ω ∂C, Filter.Tendsto (boolPrefixMean ω) Filter.atTop (𝓝 (p₀ : ℝ))) (n : ℕ) :
    C {ω : ℕ → Bool | ω n = true} = ENNReal.ofReal (p₀ : ℝ) := by
  rw [exchangeableLaw_eq_bernoulliProductMeasure_of_ae_tendsto hC p₀ hfreq]
  exact bernoulliProductMeasure_eval_singleton_true p₀ n

/-- Real-valued single-trial `true` probability under an exchangeable law with almost sure
limiting frequency `p₀`. -/
theorem exchangeableLaw_real_eval_singleton_true_eq_of_ae_tendsto
    {C : MeasureTheory.Measure (ℕ → Bool)} [MeasureTheory.IsProbabilityMeasure C]
    (hC : TauCeti.Probability.ExchangeableLaw C) (p₀ : unitInterval)
    (hfreq : ∀ᵐ ω ∂C, Filter.Tendsto (boolPrefixMean ω) Filter.atTop (𝓝 (p₀ : ℝ))) (n : ℕ) :
    C.real {ω : ℕ → Bool | ω n = true} = (p₀ : ℝ) := by
  rw [exchangeableLaw_eq_bernoulliProductMeasure_of_ae_tendsto hC p₀ hfreq]
  exact bernoulliProductMeasure_real_eval_singleton_true p₀ n

/-- Single-coordinate marginal distribution of an exchangeable law with almost sure limiting
frequency `p₀`. -/
theorem exchangeableLaw_map_eval_eq_bernoulliMeasure_of_ae_tendsto
    {C : MeasureTheory.Measure (ℕ → Bool)} [MeasureTheory.IsProbabilityMeasure C]
    (hC : TauCeti.Probability.ExchangeableLaw C) (p₀ : unitInterval)
    (hfreq : ∀ᵐ ω ∂C, Filter.Tendsto (boolPrefixMean ω) Filter.atTop (𝓝 (p₀ : ℝ))) (n : ℕ) :
    C.map (fun ω : ℕ → Bool ↦ ω n) = ProbabilityTheory.bernoulliMeasure true false p₀ := by
  rw [exchangeableLaw_eq_bernoulliProductMeasure_of_ae_tendsto hC p₀ hfreq]
  exact bernoulliProductMeasure_map_eval p₀ n

/-- De Finetti identification from almost sure `(bernoulliProductMeasure p₀)`-Martin-Löf randomness
when `p₀` is computable. -/
theorem exchangeableLaw_eq_bernoulliProductMeasure_of_ae_isMeasureMLRandom
    {C : MeasureTheory.Measure (ℕ → Bool)} [MeasureTheory.IsProbabilityMeasure C]
    (hC : TauCeti.Probability.ExchangeableLaw C) {p₀ : unitInterval}
    (hp₀ : cauchyRepReal.IsComputablePoint (p₀ : ℝ))
    (hmlr : ∀ᵐ ω ∂C, IsMeasureMLRandom (bernoulliProductMeasure p₀) ω) :
    C = bernoulliProductMeasure p₀ :=
  exchangeableLaw_eq_bernoulliProductMeasure_of_ae_tendsto hC p₀
    (hmlr.mono fun _ hω ↦ hω.tendsto_boolPrefixMean_bernoulliProductMeasure hp₀)

/-- Single-case credence under an exchangeable law assigning full measure to
`(bernoulliProductMeasure p₀)`-Martin-Löf random sequences. -/
theorem exchangeableLaw_real_eval_singleton_true_eq_of_ae_isMeasureMLRandom
    {C : MeasureTheory.Measure (ℕ → Bool)} [MeasureTheory.IsProbabilityMeasure C]
    (hC : TauCeti.Probability.ExchangeableLaw C) {p₀ : unitInterval}
    (hp₀ : cauchyRepReal.IsComputablePoint (p₀ : ℝ))
    (hmlr : ∀ᵐ ω ∂C, IsMeasureMLRandom (bernoulliProductMeasure p₀) ω) (n : ℕ) :
    C.real {ω : ℕ → Bool | ω n = true} = (p₀ : ℝ) := by
  rw [exchangeableLaw_eq_bernoulliProductMeasure_of_ae_isMeasureMLRandom hC hp₀ hmlr]
  exact bernoulliProductMeasure_real_eval_singleton_true p₀ n

/-- Process-level de Finetti identification for general exchangeable Boolean processes `X` on an
arbitrary measurable probability space `(Ω, μ)`. -/
theorem exchangeable_pathLaw_eq_bernoulliProductMeasure_of_ae_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {X : ℕ → Ω → Bool}
    (hX : TauCeti.Probability.Exchangeable μ X) (hX_meas : ∀ n : ℕ, AEMeasurable (X n) μ)
    (p₀ : unitInterval)
    (hfreq : ∀ᵐ ω ∂μ, Filter.Tendsto (boolPrefixMean (fun n ↦ X n ω)) Filter.atTop (𝓝 (p₀ : ℝ))) :
    TauCeti.Probability.pathLaw μ X = bernoulliProductMeasure p₀ := by
  have hlaw : TauCeti.Probability.ExchangeableLaw (TauCeti.Probability.pathLaw μ X) :=
    (TauCeti.Probability.exchangeable_iff_exchangeableLaw_pathLaw hX_meas).mp hX
  have hpath_meas : AEMeasurable (fun ω i ↦ X i ω) μ := AEMeasurable.of_eval hX_meas
  have : MeasureTheory.IsProbabilityMeasure (TauCeti.Probability.pathLaw μ X) :=
    (MeasureTheory.Measure.isProbabilityMeasure_map_iff hpath_meas).mpr inferInstance
  have hS : MeasurableSet
      {y : ℕ → Bool | Filter.Tendsto (boolPrefixMean y) Filter.atTop (𝓝 (p₀ : ℝ))} :=
    measurableSet_tendsto_boolPrefixMean (p₀ : ℝ)
  have hfreq_path : ∀ᵐ y ∂(TauCeti.Probability.pathLaw μ X),
      Filter.Tendsto (boolPrefixMean y) Filter.atTop (𝓝 (p₀ : ℝ)) := by
    rw [TauCeti.Probability.pathLaw_def, MeasureTheory.ae_map_iff hpath_meas hS]
    exact hfreq
  exact exchangeableLaw_eq_bernoulliProductMeasure_of_ae_tendsto hlaw p₀ hfreq_path

/-- Process-level de Finetti identification from almost sure `(bernoulliProductMeasure p₀)`-
Martin-Löf randomness of sample paths. -/
theorem exchangeable_pathLaw_eq_bernoulliProductMeasure_of_ae_isMeasureMLRandom
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {X : ℕ → Ω → Bool}
    (hX : TauCeti.Probability.Exchangeable μ X) (hX_meas : ∀ n : ℕ, AEMeasurable (X n) μ)
    {p₀ : unitInterval} (hp₀ : cauchyRepReal.IsComputablePoint (p₀ : ℝ))
    (hmlr : ∀ᵐ ω ∂μ, IsMeasureMLRandom (bernoulliProductMeasure p₀) (fun n ↦ X n ω)) :
    TauCeti.Probability.pathLaw μ X = bernoulliProductMeasure p₀ :=
  exchangeable_pathLaw_eq_bernoulliProductMeasure_of_ae_tendsto hX hX_meas p₀
    (hmlr.mono fun _ hω ↦ hω.tendsto_boolPrefixMean_bernoulliProductMeasure hp₀)

/-- Coordinate-process formulation (`TauCeti.Probability.Exchangeable C (fun n ω ↦ ω n)`) of
de Finetti single-case credence identification via limiting frequency. -/
theorem exchangeable_eq_bernoulliProductMeasure_of_ae_tendsto
    {C : MeasureTheory.Measure (ℕ → Bool)} [MeasureTheory.IsProbabilityMeasure C]
    (hC : TauCeti.Probability.Exchangeable C (fun n ω ↦ ω n)) (p₀ : unitInterval)
    (hfreq : ∀ᵐ ω ∂C, Filter.Tendsto (boolPrefixMean ω) Filter.atTop (𝓝 (p₀ : ℝ))) :
    C = bernoulliProductMeasure p₀ := by
  have hpath : TauCeti.Probability.pathLaw C (fun n (ω : ℕ → Bool) ↦ ω n) = C := by
    simp [TauCeti.Probability.pathLaw_def]
  rw [← hpath]
  exact exchangeable_pathLaw_eq_bernoulliProductMeasure_of_ae_tendsto hC
    (fun n ↦ (measurable_pi_apply n).aemeasurable) p₀ hfreq

/-- Real-valued single-trial `true` probability under a coordinate-exchangeable law with almost
sure limiting frequency `p₀`. -/
theorem exchangeable_real_eval_singleton_true_eq_of_ae_tendsto
    {C : MeasureTheory.Measure (ℕ → Bool)} [MeasureTheory.IsProbabilityMeasure C]
    (hC : TauCeti.Probability.Exchangeable C (fun n ω ↦ ω n)) (p₀ : unitInterval)
    (hfreq : ∀ᵐ ω ∂C, Filter.Tendsto (boolPrefixMean ω) Filter.atTop (𝓝 (p₀ : ℝ))) (n : ℕ) :
    C.real {ω : ℕ → Bool | ω n = true} = (p₀ : ℝ) := by
  rw [exchangeable_eq_bernoulliProductMeasure_of_ae_tendsto hC p₀ hfreq]
  exact bernoulliProductMeasure_real_eval_singleton_true p₀ n

/-- Coordinate-process formulation of de Finetti single-case credence identification from almost
sure `(bernoulliProductMeasure p₀)`-Martin-Löf randomness. -/
theorem exchangeable_eq_bernoulliProductMeasure_of_ae_isMeasureMLRandom
    {C : MeasureTheory.Measure (ℕ → Bool)} [MeasureTheory.IsProbabilityMeasure C]
    (hC : TauCeti.Probability.Exchangeable C (fun n ω ↦ ω n)) {p₀ : unitInterval}
    (hp₀ : cauchyRepReal.IsComputablePoint (p₀ : ℝ))
    (hmlr : ∀ᵐ ω ∂C, IsMeasureMLRandom (bernoulliProductMeasure p₀) ω) :
    C = bernoulliProductMeasure p₀ :=
  exchangeable_eq_bernoulliProductMeasure_of_ae_tendsto hC p₀
    (hmlr.mono fun _ hω ↦ hω.tendsto_boolPrefixMean_bernoulliProductMeasure hp₀)

/-- Real-valued single-trial `true` probability under a coordinate-exchangeable law assigning full
measure to `(bernoulliProductMeasure p₀)`-Martin-Löf random sequences. -/
theorem exchangeable_real_eval_singleton_true_eq_of_ae_isMeasureMLRandom
    {C : MeasureTheory.Measure (ℕ → Bool)} [MeasureTheory.IsProbabilityMeasure C]
    (hC : TauCeti.Probability.Exchangeable C (fun n ω ↦ ω n)) {p₀ : unitInterval}
    (hp₀ : cauchyRepReal.IsComputablePoint (p₀ : ℝ))
    (hmlr : ∀ᵐ ω ∂C, IsMeasureMLRandom (bernoulliProductMeasure p₀) ω) (n : ℕ) :
    C.real {ω : ℕ → Bool | ω n = true} = (p₀ : ℝ) := by
  rw [exchangeable_eq_bernoulliProductMeasure_of_ae_isMeasureMLRandom hC hp₀ hmlr]
  exact bernoulliProductMeasure_real_eval_singleton_true p₀ n

end DeFinettiCredenceBridge

section Witnesses

/-- Non-vacuity witness: there exists a Martin-Löf random binary sequence with limiting
`true`-frequency `1 / 2`. -/
theorem exists_isMartinLofRandom_tendsto_boolPrefixMean_half :
    ∃ X : ℕ → Bool, IsMartinLofRandom X ∧
      Filter.Tendsto (boolPrefixMean X) Filter.atTop (𝓝 ((1 : ℝ) / 2)) := by
  obtain ⟨X, hX⟩ := exists_isMartinLofRandom
  exact ⟨X, hX, hX.tendsto_boolPrefixMean⟩

/-- Any binary sequence whose empirical frequency converges to `l ≠ 1 / 2` fails Martin-Löf
randomness. -/
theorem not_isMartinLofRandom_of_tendsto_boolPrefixMean_ne {X : ℕ → Bool} {l : ℝ}
    (hlim : Filter.Tendsto (boolPrefixMean X) Filter.atTop (𝓝 l)) (hne : l ≠ 1 / 2) :
    ¬ IsMartinLofRandom X := fun hX ↦
  hne (tendsto_nhds_unique hlim hX.tendsto_boolPrefixMean)

/-- Sharpness witness: the constant `true` sequence has limiting `true`-frequency `1` and is not
Martin-Löf random. -/
theorem exists_bool_seq_tendsto_one_not_isMartinLofRandom :
    ∃ X : ℕ → Bool, Filter.Tendsto (boolPrefixMean X) Filter.atTop (𝓝 1) ∧
      ¬ IsMartinLofRandom X := by
  let X : ℕ → Bool := fun _ ↦ true
  have hlim : Filter.Tendsto (boolPrefixMean X) Filter.atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    simp [boolPrefixMean_def, X, hnR]
  exact ⟨X, hlim, not_isMartinLofRandom_of_tendsto_boolPrefixMean_ne hlim (by norm_num)⟩

/-- Non-vacuity witness for the bounded real effective strong law: fair Bernoulli trials on `{0, 1}`
have a random sample path whose Cesàro means converge to `1 / 2`. -/
theorem exists_isMeasureMLRandom_tendsto_realPrefixMean_bernoulli :
    ∃ (ν : MeasureTheory.Measure ℝ) (_ : MeasureTheory.IsProbabilityMeasure ν) (X : ℕ → ℝ),
      ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      IsMeasureMLRandom (MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ ν) X ∧
      Filter.Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i) / (n : ℝ)) Filter.atTop
        (𝓝 ((1 : ℝ) / 2)) := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let ν : MeasureTheory.Measure ℝ := ProbabilityTheory.bernoulliMeasure (0 : ℝ) 1 p
  have hbnd : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem p
      measurableSet_Icc.compl (by simp) (by simp)]
  have hint : ∫ x : ℝ, x ∂ν = (1 : ℝ) / 2 := by
    rw [show ν = ProbabilityTheory.bernoulliMeasure (0 : ℝ) 1 p from rfl,
      ProbabilityTheory.integral_bernoulliMeasure]
    norm_num [p]
  have hm : cauchyRepReal.IsComputablePoint (∫ x : ℝ, x ∂ν) := by
    rw [hint]; simpa using isComputablePoint_cauchyRepReal_rat (1 / 2)
  obtain ⟨X, hX⟩ := exists_isMeasureMLRandom (MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ ν)
  exact ⟨ν, inferInstance, X, hbnd, hX,
    hint ▸ hX.tendsto_realPrefixMean_infinitePi hbnd hm⟩

/-- Sharpness witness for de Finetti credence: the symmetric mixture of `δ_{0^∞}` and `δ_{1^∞}`
is an exchangeable probability measure on `ℕ → Bool` that coincides with no single
`bernoulliProductMeasure p`. -/
theorem exists_exchangeableLaw_ne_bernoulliProductMeasure_without_freq :
    ∃ C : MeasureTheory.Measure (ℕ → Bool),
      MeasureTheory.IsProbabilityMeasure C ∧ TauCeti.Probability.ExchangeableLaw C ∧
        ∀ p : unitInterval, C ≠ bernoulliProductMeasure p := by
  let p₀ : unitInterval := ⟨0, by constructor <;> norm_num⟩
  let p₁ : unitInterval := ⟨1, by constructor <;> norm_num⟩
  let C : MeasureTheory.Measure (ℕ → Bool) :=
    (2 : ℝ≥0∞)⁻¹ • bernoulliProductMeasure p₀ + (2 : ℝ≥0∞)⁻¹ • bernoulliProductMeasure p₁
  have hprob : MeasureTheory.IsProbabilityMeasure C := ⟨by
    simp only [C, add_apply, smul_apply, smul_eq_mul, bernoulliProductMeasure_univ, mul_one,
      ENNReal.inv_two_add_inv_two]⟩
  have hExch : TauCeti.Probability.ExchangeableLaw C := by
    have h0 : TauCeti.Probability.ExchangeableLaw (bernoulliProductMeasure p₀) := by
      rw [bernoulliProductMeasure_def]
      exact TauCeti.Probability.exchangeableLaw_infinitePi_const
        ⟨ProbabilityTheory.bernoulliMeasure true false p₀, inferInstance⟩
    have h1 : TauCeti.Probability.ExchangeableLaw (bernoulliProductMeasure p₁) := by
      rw [bernoulliProductMeasure_def]
      exact TauCeti.Probability.exchangeableLaw_infinitePi_const
        ⟨ProbabilityTheory.bernoulliMeasure true false p₁, inferInstance⟩
    exact h0.smul_add_smul h1 (2 : ℝ≥0∞)⁻¹ (2 : ℝ≥0∞)⁻¹
  refine ⟨C, hprob, hExch, fun p hCp ↦ ?_⟩
  have hc1t : ([true] : List Bool).count true = 1 := rfl
  have hc1f : ([true] : List Bool).count false = 0 := rfl
  have hc2t : ([true, false] : List Bool).count true = 1 := rfl
  have hc2f : ([true, false] : List Bool).count false = 1 := rfl
  have htrue : C (PiNat.wordCylinder [true]) = (2 : ℝ≥0∞)⁻¹ := by
    simp [C, bernoulliProductMeasure_wordCylinder, p₀, p₁]
  have htf : C (PiNat.wordCylinder [true, false]) = 0 := by
    simp [C, bernoulliProductMeasure_wordCylinder, p₀, p₁]
  rw [hCp, bernoulliProductMeasure_wordCylinder, hc1t, hc1f] at htrue
  rw [hCp, bernoulliProductMeasure_wordCylinder, hc2t, hc2f] at htf
  have hp_val : (p : ℝ) = 1 / 2 := by
    simp only [pow_one, pow_zero, mul_one] at htrue
    have hto := congrArg ENNReal.toReal htrue
    rw [ENNReal.toReal_ofReal p.2.1, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hto
    linarith
  simp only [pow_one, hp_val] at htf
  norm_num at htf

end Witnesses

end Computability
