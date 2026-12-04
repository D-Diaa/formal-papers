module

public import PaperLib.InformationTheory.FeedbackCoding.BscFeedbackTree
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# BSC(p) Information Quantities, Positive Error Probability, and Fano Feedback Bound

This module establishes the information-theoretic quantities and variable-length Fano lower bound
for coding over a binary symmetric channel $\mathrm{BSC}(p)$ with noiseless feedback:

1. **Channel capacity, symmetric divergence, and converse constant**:
   `InformationTheory.bscCapacityBits`, `InformationTheory.bscSymmetricKLBits`, and
   `InformationTheory.burnashevConverseConst`, with reflection symmetry, closed forms, and strict
   positivity on $p \in (0, 1/2)$.
2. **Strict positivity of decoding error probability**:
   `InformationTheory.BscFeedbackCode.errorProb_pos` proves $0 < C.\mathrm{errorProb}\ p$ for every
   randomized $\mathrm{BSC}(p)$ feedback code with $n \ge 2$, $0 < p < 1$, and finite expected
   length over an arbitrary shared-randomness probability space $(C.\Omega_0, C.\mu_0)$.
3. **Simplex entropy calculus and Fano variable-length feedback lower bound**:
   `InformationTheory.bscSimplexEntropy` with one-step Bayesian mutual-information reduction
   `bscSimplexEntropy_bayes_step` and `InformationTheory.BscFeedbackCode.fano_expectedLength_ge`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace InformationTheory

/-! ### Channel Capacity, Symmetric Divergence, and Converse Constant -/

section Quantities

/-- Shannon capacity $C(p) = 1 - h_b(p) / \log 2$ of $\mathrm{BSC}(p)$ in bits per channel use. -/
noncomputable def bscCapacityBits (p : unitInterval) : ℝ :=
  1 - Real.binEntropy (p : ℝ) / Real.log 2

/-- Definitional unfolding of `InformationTheory.bscCapacityBits`. -/
theorem bscCapacityBits_def (p : unitInterval) :
    bscCapacityBits p = 1 - Real.binEntropy (p : ℝ) / Real.log 2 := by rfl

/-- Capacity of the noiseless channel `BSC(0)` equals `1` bit. -/
@[simp] theorem bscCapacityBits_zero : bscCapacityBits 0 = 1 := by simp [bscCapacityBits]

/-- Capacity of the bit-flipping channel `BSC(1)` equals `1` bit. -/
@[simp] theorem bscCapacityBits_one : bscCapacityBits 1 = 1 := by simp [bscCapacityBits]

/-- Reflection symmetry `C(1 - p) = C(p)` of `BSC(p)` capacity. -/
@[simp] theorem bscCapacityBits_symm (p : unitInterval) :
    bscCapacityBits (unitInterval.symm p) = bscCapacityBits p := by
  simp [bscCapacityBits, unitInterval.coe_symm_eq]

/-- Nonnegativity $0 \le C(p)$ for all $p \in [0, 1]$. -/
theorem bscCapacityBits_nonneg (p : unitInterval) : 0 ≤ bscCapacityBits p := by
  rw [bscCapacityBits, sub_nonneg, div_le_one (Real.log_pos (by norm_num))]
  exact Real.binEntropy_le_log_two

/-- Upper bound $C(p) \le 1$ for all $p \in [0, 1]$. -/
theorem bscCapacityBits_le_one (p : unitInterval) : bscCapacityBits p ≤ 1 := by
  rw [bscCapacityBits, sub_le_self_iff]
  exact div_nonneg (Real.binEntropy_nonneg p.2.1 p.2.2) (Real.log_pos (by norm_num)).le

/-- Strict positivity $0 < C(p)$ whenever $p \ne 1 / 2$. -/
theorem bscCapacityBits_pos_of_ne_half {p : unitInterval} (hp : (p : ℝ) ≠ 2⁻¹) :
    0 < bscCapacityBits p := by
  rw [bscCapacityBits, sub_pos, div_lt_one (Real.log_pos (by norm_num))]
  exact Real.binEntropy_lt_log_two.mpr hp

/-- Strict positivity $0 < C(p)$ for $p < 1 / 2$. -/
theorem bscCapacityBits_pos {p : unitInterval} (hp₁ : (p : ℝ) < 1 / 2) :
    0 < bscCapacityBits p :=
  bscCapacityBits_pos_of_ne_half (by linarith)

/-- Symmetric binary Kullback–Leibler divergence $D(\beta_p \Vert \beta_{1 - p}) / \log 2$ of
$\mathrm{BSC}(p)$ in bits per channel use. -/
noncomputable def bscSymmetricKLBits (p : unitInterval) : ℝ :=
  ((p : ℝ) * Real.log ((p : ℝ) / (1 - (p : ℝ))) +
    (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (p : ℝ))) / Real.log 2

/-- Definitional unfolding of `InformationTheory.bscSymmetricKLBits`. -/
theorem bscSymmetricKLBits_def (p : unitInterval) :
    bscSymmetricKLBits p =
      ((p : ℝ) * Real.log ((p : ℝ) / (1 - (p : ℝ))) +
        (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (p : ℝ))) / Real.log 2 := by rfl

/-- Reflection symmetry `C₁(1 - p) = C₁(p)` of the symmetric binary divergence. -/
@[simp] theorem bscSymmetricKLBits_symm (p : unitInterval) :
    bscSymmetricKLBits (unitInterval.symm p) = bscSymmetricKLBits p := by
  simp only [bscSymmetricKLBits, unitInterval.coe_symm_eq, sub_sub_cancel]; ring

/-- For $0 < p < 1$, `bscSymmetricKLBits p` equals `(binaryKL p (unitInterval.symm p)).toReal`
divided by $\log 2$. -/
theorem bscSymmetricKLBits_eq_binaryKL {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    bscSymmetricKLBits p = (binaryKL p (unitInterval.symm p)).toReal / Real.log 2 := by
  have hsymm0 : 0 < (unitInterval.symm p : ℝ) := by rw [unitInterval.coe_symm_eq]; linarith
  have hsymm1 : (unitInterval.symm p : ℝ) < 1 := by rw [unitInterval.coe_symm_eq]; linarith
  have hkl := binaryKL_of_pos_of_lt_one p hsymm0 hsymm1
  have hnn : 0 ≤ (p : ℝ) * Real.log ((p : ℝ) / (1 - (p : ℝ))) +
      (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (p : ℝ)) := by
    have hpinsk := ofReal_two_mul_sq_sub_le_binaryKL p (unitInterval.symm p)
    rw [hkl] at hpinsk
    simp only [unitInterval.coe_symm_eq, sub_sub_cancel] at hpinsk
    by_contra hlt; push Not at hlt
    rw [ENNReal.ofReal_of_nonpos hlt.le, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hpinsk
    have hzero : 2 * ((p : ℝ) - (1 - (p : ℝ))) ^ 2 = 0 := le_antisymm hpinsk (by positivity)
    have hp_half : (p : ℝ) = 1 / 2 := by
      nlinarith [sq_eq_zero_iff.mp (by linarith : ((p : ℝ) - (1 - (p : ℝ))) ^ 2 = 0)]
    rw [hp_half] at hlt; norm_num at hlt
  rw [hkl]
  simp only [unitInterval.coe_symm_eq, sub_sub_cancel, ENNReal.toReal_ofReal hnn,
    bscSymmetricKLBits]

/-- Closed form $C_1(p) = (1 - 2p) \log_2((1 - p) / p)$ for all $p \in [0, 1]$. -/
theorem bscSymmetricKLBits_eq_sub_mul_logb (p : unitInterval) :
    bscSymmetricKLBits p = (1 - 2 * (p : ℝ)) * Real.logb 2 ((1 - (p : ℝ)) / (p : ℝ)) := by
  have hinv : (p : ℝ) / (1 - (p : ℝ)) = ((1 - (p : ℝ)) / (p : ℝ))⁻¹ := by rw [inv_div]
  rw [bscSymmetricKLBits, hinv, Real.log_inv, Real.logb]; ring

/-- Strict positivity $0 < C_1(p)$ for $0 < p < 1 / 2$. -/
theorem bscSymmetricKLBits_pos {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2) :
    0 < bscSymmetricKLBits p := by
  rw [bscSymmetricKLBits_eq_sub_mul_logb]
  refine mul_pos (by linarith) (Real.logb_pos (by norm_num) ?_)
  rw [one_lt_div hp₀]; linarith

/-- Universal additive constant $K(p)$ in Burnashev's variable-length $\mathrm{BSC}(p)$ feedback
converse, depending solely on $p$. -/
noncomputable def burnashevConverseConst (p : unitInterval) : ℝ :=
  2 / bscCapacityBits p +
    (Real.logb 2 (1 / (p : ℝ)) + 1 + 2 / Real.log 2) / bscSymmetricKLBits p

/-- Definitional unfolding of `InformationTheory.burnashevConverseConst`. -/
theorem burnashevConverseConst_def (p : unitInterval) :
    burnashevConverseConst p =
      2 / bscCapacityBits p +
        (Real.logb 2 (1 / (p : ℝ)) + 1 + 2 / Real.log 2) / bscSymmetricKLBits p := by rfl

/-- Strict positivity $0 < K(p)$ for $0 < p < 1 / 2$. -/
theorem burnashevConverseConst_pos {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2) :
    0 < burnashevConverseConst p := by
  rw [burnashevConverseConst]
  have hC := bscCapacityBits_pos hp₁
  have hC1 := bscSymmetricKLBits_pos hp₀ hp₁
  have hlogp : 0 < Real.logb 2 (1 / (p : ℝ)) :=
    Real.logb_pos (by norm_num) (by rw [one_lt_div hp₀]; linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

end Quantities

/-! ### Strict Positivity of Decoding Error Probability -/

section ErrorProbPos

private def zPad {k : ℕ} (z₀ : Fin k → Bool) : ℕ → Bool :=
  fun i ↦ if hi : i < k then z₀ ⟨i, hi⟩ else false

private def forceNoise {n : ℕ} {W : Type*} (C : DetBscFeedbackCode n W) (m : Fin n) :
    (k : ℕ) → (Fin k → Bool) → (Fin k → Bool)
  | 0, _ => ![]
  | k + 1, y =>
    let zPrev := forceNoise C m k (Fin.init y)
    Fin.snoc zPrev (xor (C.channelInput m (zPad zPrev) k) (y (Fin.last k)))

private lemma forceNoise_run_eq {n : ℕ} {W : Type*} (C : DetBscFeedbackCode n W) (m : Fin n) :
    ∀ (k : ℕ) (y : Fin k → Bool) (z : ℕ → Bool),
      (∀ i : Fin k, z i.1 = forceNoise C m k y i) → (C.run m z k).1 = y
  | 0, _, _, _ => Subsingleton.elim _ _
  | k + 1, y, z, hz => by
    let zPrev := forceNoise C m k (Fin.init y)
    have hz_prev : ∀ i : Fin k, z i.1 = zPrev i := fun i ↦ by
      simpa [forceNoise, zPrev] using hz i.castSucc
    have ih := forceNoise_run_eq C m k (Fin.init y) z hz_prev
    have hxk : C.channelInput m z k = C.channelInput m (zPad zPrev) k :=
      C.channelInput_eq_of_eq_lt m fun i hi ↦ by simpa [zPad, hi] using hz_prev ⟨i, hi⟩
    have hzk : z k = xor (C.channelInput m (zPad zPrev) k) (y (Fin.last k)) := by
      simpa [forceNoise, zPrev] using hz (Fin.last k)
    have hxor : xor (C.channelInput m z k) (z k) = y (Fin.last k) := by
      rw [hxk, hzk]
      cases C.channelInput m (zPad zPrev) k <;> cases y (Fin.last k) <;> rfl
    rw [DetBscFeedbackCode.run_succ]; dsimp only; rw [ih, hxor, Fin.snoc_init_self]

namespace BscFeedbackCode

/-- Any randomized variable-length $\mathrm{BSC}(p)$ feedback code on $n \ge 2$ messages with
$0 < p < 1$ and finite expected length has strictly positive decoding error probability
$0 < C.\mathrm{errorProb}\ p$. -/
theorem errorProb_pos {n : ℕ} [NeZero n] (hn : 2 ≤ n) (C : BscFeedbackCode n)
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (hfin : C.IsFiniteExpectedLength p) :
    0 < C.errorProb p := by
  let altMsg : Fin n → Fin n := fun mHat ↦ if mHat.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have halt_ne : ∀ mHat : Fin n, altMsg mHat ≠ mHat := fun mHat heq ↦ by
    have hval := congrArg Fin.val heq
    dsimp only [altMsg] at hval; split_ifs at hval with h0
    · change 1 = mHat.1 at hval; omega
    · change 0 = mHat.1 at hval; omega
  let Wset : (Σ k : ℕ, Fin n × (Fin k → Bool)) → Set C.Ω₀ := fun ⟨k, mHat, z₀⟩ ↦
    {ω₀ : C.Ω₀ | (C.scheme ω₀).decisionAt k
      ((C.scheme ω₀).run (altMsg mHat) (zPad z₀) k).1 = some mHat}
  have hzero_top : (C.μ₀.prod (bscNoiseMeasure p))
      {q : C.Ω₀ × (ℕ → Bool) | ¬ (C.scheme q.1).stoppingTime 0 q.2 < ⊤} = 0 := by
    have hprod_zero : (C.jointMeasure p)
        ({(0 : Fin n)} ×ˢ {q : C.Ω₀ × (ℕ → Bool) | ¬ (C.scheme q.1).stoppingTime 0 q.2 < ⊤}) =
        0 := measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ by
        change ¬ C.stoppingTime x < ⊤
        rw [C.stoppingTime_def, Set.mem_singleton_iff.mp hx1]; exact hx2)
      (ae_iff.mp (C.ae_stoppingTime_lt_top p hfin))
    rw [C.jointMeasure_def, Measure.prod_prod,
      (PMF.uniformFintype (Fin n)).toMeasure_apply_singleton 0 (measurableSet_singleton 0),
      PMF.uniformFintype_apply, Fintype.card_fin, mul_eq_zero] at hprod_zero
    exact hprod_zero.resolve_left (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n))
  have hlt_one : (C.μ₀.prod (bscNoiseMeasure p))
      {q : C.Ω₀ × (ℕ → Bool) | (C.scheme q.1).stoppingTime 0 q.2 < ⊤} = 1 := by
    have hm_lt : MeasurableSet {q : C.Ω₀ × (ℕ → Bool) | (C.scheme q.1).stoppingTime 0 q.2 < ⊤} := by
      have heq_lt : {q : C.Ω₀ × (ℕ → Bool) | (C.scheme q.1).stoppingTime 0 q.2 < ⊤} =
          ((fun q : C.Ω₀ × (ℕ → Bool) ↦ (C.scheme q.1).stoppingTime 0 q.2) ⁻¹' {⊤})ᶜ := by
        ext q; simp [lt_top_iff_ne_top]
      rw [heq_lt]; exact ((C.measurable_stoppingTime_pair 0) (measurableSet_singleton ⊤)).compl
    have hprob := prob_compl_eq_one_sub hm_lt (μ := C.μ₀.prod (bscNoiseMeasure p))
    rw [show {q : C.Ω₀ × (ℕ → Bool) | (C.scheme q.1).stoppingTime 0 q.2 < ⊤}ᶜ =
        {q : C.Ω₀ × (ℕ → Bool) | ¬ (C.scheme q.1).stoppingTime 0 q.2 < ⊤} from rfl,
      hzero_top] at hprob
    exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hprob.symm)
  have hcover : {q : C.Ω₀ × (ℕ → Bool) | (C.scheme q.1).stoppingTime 0 q.2 < ⊤} ⊆
      ⋃ s : Σ k : ℕ, Fin n × (Fin k → Bool), (Wset s ×ˢ (Set.univ : Set (ℕ → Bool))) := by
    intro ⟨ω₀, z⟩ hlt
    lift (C.scheme ω₀).stoppingTime 0 z to ℕ using lt_top_iff_ne_top.mp hlt with k hk
    let mHat := (C.scheme ω₀).estimate 0 z
    have hdec := (C.scheme ω₀).estimate_eq_of_stoppingTime_le 0 z hk.symm.le
    let y := ((C.scheme ω₀).run 0 z k).1
    let z₀ := forceNoise (C.scheme ω₀) (altMsg mHat) k y
    have hrun_eq := forceNoise_run_eq (C.scheme ω₀) (altMsg mHat) k y (zPad z₀)
      fun i ↦ by simp [zPad, z₀]
    refine Set.mem_iUnion.mpr ⟨⟨k, mHat, z₀⟩, ⟨?_, trivial⟩⟩
    change (C.scheme ω₀).decisionAt k ((C.scheme ω₀).run (altMsg mHat) (zPad z₀) k).1 =
      some mHat
    rwa [hrun_eq]
  have hex_pos : ∃ s : Σ k : ℕ, Fin n × (Fin k → Bool), 0 < C.μ₀ (Wset s) := by
    by_contra! hall
    have hnull : (C.μ₀.prod (bscNoiseMeasure p))
        (⋃ s : Σ k : ℕ, Fin n × (Fin k → Bool), (Wset s ×ˢ Set.univ)) = 0 :=
      measure_iUnion_null fun s ↦ by
        rw [Measure.prod_prod, nonpos_iff_eq_zero.mp (hall s), zero_mul]
    exact not_lt_of_ge (by rw [← hlt_one, ← hnull]; exact measure_mono hcover) zero_lt_one
  obtain ⟨⟨k, mHat, z₀⟩, hμW⟩ := hex_pos
  have hcyl_pos_real :
      0 < (bscNoiseMeasure p).real {z : ℕ → Bool | ∀ i : Fin k, z i.1 = z₀ i} :=
    lt_of_lt_of_le (pow_pos (lt_min hp₀ (sub_pos.mpr hp₁)) k)
      (bscNoiseMeasure_cylinder_ge p k z₀).2
  have hcyl_pos : 0 < bscNoiseMeasure p {z : ℕ → Bool | ∀ i : Fin k, z i.1 = z₀ i} := by
    by_contra hle
    rw [measureReal_def, nonpos_iff_eq_zero.mp (not_lt.mp hle),
      ENNReal.toReal_zero] at hcyl_pos_real
    exact lt_irrefl 0 hcyl_pos_real
  let rect : Set (Fin n × C.Ω₀ × (ℕ → Bool)) :=
    {altMsg mHat} ×ˢ (Wset ⟨k, mHat, z₀⟩ ×ˢ {z : ℕ → Bool | ∀ i : Fin k, z i.1 = z₀ i})
  have hsub : rect ⊆ {x : Fin n × C.Ω₀ × (ℕ → Bool) | C.estimate x ≠ x.1} := by
    rintro ⟨m, ω₀, z⟩ ⟨hm_eq, hω, hz⟩
    obtain rfl : m = altMsg mHat := Set.mem_singleton_iff.mp hm_eq
    have hrun_congr : ((C.scheme ω₀).run (altMsg mHat) z k).1 =
        ((C.scheme ω₀).run (altMsg mHat) (zPad z₀) k).1 :=
      congrArg Prod.fst <| (C.scheme ω₀).run_eq_of_eq_lt (altMsg mHat) fun i hi ↦ by
        simpa [zPad, hi] using hz ⟨i, hi⟩
    have hdec_z :
        (C.scheme ω₀).decisionAt k ((C.scheme ω₀).run (altMsg mHat) z k).1 = some mHat := by
      rw [hrun_congr]; exact hω
    have hst_le : (C.scheme ω₀).stoppingTime (altMsg mHat) z ≤ (k : ℕ∞) :=
      ((C.scheme ω₀).stoppingTime_le_iff_decisionAt (altMsg mHat) z k).mpr (by rw [hdec_z]; rfl)
    have hest_some := (C.scheme ω₀).estimate_eq_of_stoppingTime_le (altMsg mHat) z hst_le
    rw [hdec_z] at hest_some
    change C.estimate (altMsg mHat, ω₀, z) ≠ altMsg mHat
    rw [C.estimate_def, ← Option.some.inj hest_some]
    exact (halt_ne mHat).symm
  have hrect_pos : 0 < (C.jointMeasure p) rect := by
    rw [C.jointMeasure_def, Measure.prod_prod, Measure.prod_prod,
      (PMF.uniformFintype (Fin n)).toMeasure_apply_singleton _ (measurableSet_singleton _),
      PMF.uniformFintype_apply, Fintype.card_fin]
    exact ENNReal.mul_pos (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n)).ne'
      (ENNReal.mul_pos hμW.ne' hcyl_pos.ne').ne'
  rw [C.errorProb_def, measureReal_def]
  exact ENNReal.toReal_pos (lt_of_lt_of_le hrect_pos (measure_mono hsub)).ne' (measure_ne_top _ _)

end BscFeedbackCode

end ErrorProbPos

/-! ### Simplex Entropy Calculus and Fano Feedback Lower Bound -/

section FanoLowerBound

/-- Natural-logarithm Shannon entropy `∑ m, -q m * log (q m)` of a finite vector `q`. -/
noncomputable def bscSimplexEntropy {n : ℕ} (q : Fin n → ℝ) : ℝ :=
  ∑ m : Fin n, Real.negMulLog (q m)

/-- Definitional unfolding of `InformationTheory.bscSimplexEntropy`. -/
theorem bscSimplexEntropy_def {n : ℕ} (q : Fin n → ℝ) :
    bscSimplexEntropy q = ∑ m : Fin n, Real.negMulLog (q m) := by rfl

/-- Nonnegativity `0 ≤ bscSimplexEntropy q` on the probability simplex. -/
theorem bscSimplexEntropy_nonneg {n : ℕ} {q : Fin n → ℝ} (hq : IsBscSimplex q) :
    0 ≤ bscSimplexEntropy q := by
  rw [bscSimplexEntropy]
  exact Finset.sum_nonneg fun m _ ↦ Real.negMulLog_nonneg (hq.nonneg m) (hq.le_one m)

private lemma sum_negMulLog_le {n : ℕ} (s : Finset (Fin n)) {q : Fin n → ℝ}
    (hq : ∀ m ∈ s, 0 ≤ q m) :
    ∑ m ∈ s, Real.negMulLog (q m) ≤
      Real.negMulLog (∑ m ∈ s, q m) + (∑ m ∈ s, q m) * Real.log (s.card : ℝ) := by
  set S := ∑ m ∈ s, q m
  rcases (Finset.sum_nonneg hq).eq_or_lt with hS0 | hS_pos
  · have hzero := (Finset.sum_eq_zero_iff_of_nonneg hq).mp hS0.symm
    have hS0' : S = 0 := hS0.symm
    rw [hS0', Real.negMulLog_zero, zero_mul, add_zero,
      Finset.sum_eq_zero fun m hm ↦ by rw [hzero m hm, Real.negMulLog_zero]]
  · have hs_ne : s.Nonempty := Finset.nonempty_of_ne_empty fun he ↦ by simp [he] at hS_pos
    have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
    set u := S / (s.card : ℝ)
    have hu_pos : 0 < u := div_pos hS_pos hcard_pos
    have hterm : ∀ m ∈ s, Real.negMulLog (q m) ≤
        (q m / u) * Real.negMulLog u + (u - q m) := fun m hm ↦ by
      have hmul : q m = u * (q m / u) := (mul_div_cancel₀ (q m) hu_pos.ne').symm
      have h1 := Real.negMulLog_mul u (q m / u)
      rw [← hmul] at h1
      have h2 := mul_le_mul_of_nonneg_left
        (Real.negMulLog_le_one_sub_self (div_nonneg (hq m hm) hu_pos.le)) hu_pos.le
      have h3 : u * (1 - q m / u) = u - q m := by
        rw [mul_sub, mul_one, mul_div_cancel₀ (q m) hu_pos.ne']
      linarith
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib] at hsum_le
    have hsum_diff : ∑ m ∈ s, (u - q m) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      dsimp only [u]; rw [mul_div_cancel₀ _ hcard_pos.ne']; exact sub_self S
    have hSu : S / u = (s.card : ℝ) := by
      dsimp only [u]; rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hS_pos.ne']
    have hsum_div : ∑ m ∈ s, (q m / u) * Real.negMulLog u =
        (s.card : ℝ) * Real.negMulLog (S * (s.card : ℝ)⁻¹) := by
      rw [← Finset.sum_mul, ← Finset.sum_div, show ∑ m ∈ s, q m = S from rfl, hSu,
        show u = S * (s.card : ℝ)⁻¹ from div_eq_mul_inv S _]
    have hexpand : (s.card : ℝ) * Real.negMulLog (S * (s.card : ℝ)⁻¹) =
        Real.negMulLog S + S * Real.log (s.card : ℝ) := by
      rw [Real.negMulLog_mul, Real.negMulLog, Real.negMulLog, Real.log_inv]
      field_simp [hcard_pos.ne']
    linarith

/-- Uniform distribution entropy `bscSimplexEntropy (uniformBscPrior n) = Real.log n`. -/
theorem bscSimplexEntropy_uniformPrior (n : ℕ) [NeZero n] :
    bscSimplexEntropy (uniformBscPrior n) = Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  simp only [bscSimplexEntropy, uniformBscPrior_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Real.negMulLog, Real.log_inv]
  field_simp [hn_pos.ne']

/-- Maximum-entropy bound `bscSimplexEntropy q ≤ Real.log n` on the simplex. -/
theorem bscSimplexEntropy_le_log {n : ℕ} {q : Fin n → ℝ} (hq : IsBscSimplex q) :
    bscSimplexEntropy q ≤ Real.log (n : ℝ) := by
  simpa [bscSimplexEntropy, hq.sum_eq_one] using
    sum_negMulLog_le Finset.univ fun m _ ↦ hq.nonneg m

/-- Fano-type upper bound `bscSimplexEntropy q ≤ Real.log 2 + (1 - q mStar) * Real.log n`. -/
theorem bscSimplexEntropy_le_log_two_add {n : ℕ} {q : Fin n → ℝ}
    (hq : IsBscSimplex q) (mStar : Fin n) :
    bscSimplexEntropy q ≤ Real.log 2 + (1 - q mStar) * Real.log (n : ℝ) := by
  let s := Finset.univ.erase mStar
  have hsplit : bscSimplexEntropy q =
      Real.negMulLog (q mStar) + ∑ m ∈ s, Real.negMulLog (q m) := by
    rw [bscSimplexEntropy, ← Finset.add_sum_erase _ _ (Finset.mem_univ mStar)]
  have hsum_s : ∑ m ∈ s, q m = 1 - q mStar := by
    have := Finset.add_sum_erase Finset.univ q (Finset.mem_univ mStar); linarith [hq.sum_eq_one]
  have hs_bound := sum_negMulLog_le s fun m _ ↦ hq.nonneg m
  rw [hsum_s] at hs_bound
  have hbin : Real.negMulLog (q mStar) + Real.negMulLog (1 - q mStar) =
      Real.binEntropy (q mStar) :=
    (Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub (q mStar)).symm
  have h1q_nn : 0 ≤ 1 - q mStar := by rw [← hsum_s]; exact Finset.sum_nonneg fun m _ ↦ hq.nonneg m
  have hcard_bound :
      (1 - q mStar) * Real.log (s.card : ℝ) ≤ (1 - q mStar) * Real.log (n : ℝ) := by
    rcases s.eq_empty_or_nonempty with hempty | hne
    · have hzero : 1 - q mStar = 0 := by rw [← hsum_s, hempty, Finset.sum_empty]
      simp [hzero]
    · refine mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr hne.card_pos) ?_) h1q_nn
      exact_mod_cast (s.card_le_univ.trans_eq (Fintype.card_fin n))
  linarith [Real.binEntropy_le_log_two (p := q mStar)]

/-- One-step mutual-information identity for `bscSimplexEntropy` under `BSC(p)` observation. -/
theorem bscSimplexEntropy_bayes_step {n : ℕ} (p : unitInterval) {q : Fin n → ℝ}
    (hq : IsBscSimplex q) (x : Fin n → Bool) :
    bscSimplexEntropy q -
        (bscBayesWeight p q x true * bscSimplexEntropy (bscBayesPost p q x true) +
          bscBayesWeight p q x false * bscSimplexEntropy (bscBayesPost p q x false)) =
      Real.binEntropy (bscBayesWeight p q x true) - Real.binEntropy (p : ℝ) := by
  let wt := bscBayesWeight p q x true
  let wf := bscBayesWeight p q x false
  have hwf_eq : wf = 1 - wt := by linarith [bscBayesWeight_add p hq x]
  have hbranch (b : Bool) :
      ∑ m : Fin n, Real.negMulLog (q m * bscLh p (x m) b) =
        Real.negMulLog (bscBayesWeight p q x b) +
          bscBayesWeight p q x b * bscSimplexEntropy (bscBayesPost p q x b) := by
    calc ∑ m : Fin n, Real.negMulLog (q m * bscLh p (x m) b)
        = ∑ m : Fin n, Real.negMulLog (bscBayesWeight p q x b * bscBayesPost p q x b m) :=
          Finset.sum_congr rfl fun m _ ↦ by rw [bscBayesWeight_mul_bscBayesPost p hq x b m]
      _ = ∑ m : Fin n, (bscBayesPost p q x b m * Real.negMulLog (bscBayesWeight p q x b) +
            bscBayesWeight p q x b * Real.negMulLog (bscBayesPost p q x b m)) :=
          Finset.sum_congr rfl fun m _ ↦ Real.negMulLog_mul _ _
      _ = Real.negMulLog (bscBayesWeight p q x b) +
            bscBayesWeight p q x b * bscSimplexEntropy (bscBayesPost p q x b) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            (isBscSimplex_bscBayesPost p hq x b).sum_eq_one, one_mul, bscSimplexEntropy]
  have hmsg (m : Fin n) :
      Real.negMulLog (q m * bscLh p (x m) true) +
          Real.negMulLog (q m * bscLh p (x m) false) =
        Real.negMulLog (q m) + q m * Real.binEntropy (p : ℝ) := by
    rw [Real.negMulLog_mul, Real.negMulLog_mul]
    have hlh_ent : Real.negMulLog (bscLh p (x m) true) + Real.negMulLog (bscLh p (x m) false) =
        Real.binEntropy (p : ℝ) := by
      cases x m <;> simp [bscLh_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm]
    linear_combination Real.negMulLog (q m) * bscLh_add p (x m) + q m * hlh_ent
  have hsum_both :
      (∑ m : Fin n, Real.negMulLog (q m * bscLh p (x m) true)) +
          ∑ m : Fin n, Real.negMulLog (q m * bscLh p (x m) false) =
        bscSimplexEntropy q + Real.binEntropy (p : ℝ) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ m : Fin n, (Real.negMulLog (q m * bscLh p (x m) true) +
            Real.negMulLog (q m * bscLh p (x m) false))
        = ∑ m : Fin n, (Real.negMulLog (q m) + q m * Real.binEntropy (p : ℝ)) :=
          Finset.sum_congr rfl fun m _ ↦ hmsg m
      _ = bscSimplexEntropy q + Real.binEntropy (p : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hq.sum_eq_one, one_mul, bscSimplexEntropy]
  have hbin_wt : Real.negMulLog wt + Real.negMulLog wf = Real.binEntropy wt := by
    rw [hwf_eq, ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  linarith [hbranch true, hbranch false]

private lemma det_fano_horizon {n : ℕ} [NeZero n] {W : Type*} (p : unitInterval)
    (hp₁ : (p : ℝ) < 1 / 2) :
    ∀ (K : ℕ) (C₀ : DetBscFeedbackCode n W) {q : Fin n → ℝ},
      IsBscSimplex q → IsBscFiniteOnSupport p C₀ q →
      bscSimplexEntropy q - (Real.log 2 - Real.binEntropy (p : ℝ)) * bscDetExpectedLength p C₀ q ≤
        Real.log 2 + (bscDetErrorProb p C₀ q + bscDetTailProb p K C₀ q) * Real.log (n : ℝ)
  | 0, C₀, q, hq, _ => by
    have hCnat : 0 ≤ Real.log 2 - Real.binEntropy (p : ℝ) :=
      sub_nonneg.mpr Real.binEntropy_le_log_two
    have hlen_nn := mul_nonneg hCnat (bscDetExpectedLength_nonneg p C₀ hq)
    have herr_nn := mul_nonneg (bscDetErrorProb_nonneg p C₀ hq) (Real.log_natCast_nonneg n)
    rw [bscDetTailProb_zero p C₀ hq]
    linarith [bscSimplexEntropy_le_log hq, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  | K + 1, C₀, q, hq, hfin => by
    cases hinit : C₀.initDecide with
    | some d =>
      obtain ⟨hlen, herr, htail⟩ := det_initDecide_some p C₀ hinit hq K
      rw [hlen, herr, htail, mul_zero, sub_zero, add_zero]
      exact bscSimplexEntropy_le_log_two_add hq d
    | none =>
      obtain ⟨hfin_child, hlen, herr, htail⟩ := det_initDecide_none_step p C₀ hinit hq hfin K
      have hwt_nn := bscBayesWeight_nonneg p hq C₀.firstInput true
      have hwf_nn := bscBayesWeight_nonneg p hq C₀.firstInput false
      have hw_sum := bscBayesWeight_add p hq C₀.firstInput
      have iht : bscBayesWeight p q C₀.firstInput true *
          (bscSimplexEntropy (bscBayesPost p q C₀.firstInput true) -
            (Real.log 2 - Real.binEntropy (p : ℝ)) *
              bscDetExpectedLength p (C₀.stepChild true) (bscBayesPost p q C₀.firstInput true)) ≤
          bscBayesWeight p q C₀.firstInput true * (Real.log 2 +
            (bscDetErrorProb p (C₀.stepChild true) (bscBayesPost p q C₀.firstInput true) +
              bscDetTailProb p K (C₀.stepChild true) (bscBayesPost p q C₀.firstInput true)) *
              Real.log (n : ℝ)) := by
        by_cases hwt0 : bscBayesWeight p q C₀.firstInput true = 0
        · simp [hwt0]
        · exact mul_le_mul_of_nonneg_left (det_fano_horizon p hp₁ K (C₀.stepChild true)
            (isBscSimplex_bscBayesPost p hq C₀.firstInput true) (hfin_child true hwt0)) hwt_nn
      have ihf : bscBayesWeight p q C₀.firstInput false *
          (bscSimplexEntropy (bscBayesPost p q C₀.firstInput false) -
            (Real.log 2 - Real.binEntropy (p : ℝ)) *
              bscDetExpectedLength p (C₀.stepChild false)
                (bscBayesPost p q C₀.firstInput false)) ≤
          bscBayesWeight p q C₀.firstInput false * (Real.log 2 +
            (bscDetErrorProb p (C₀.stepChild false) (bscBayesPost p q C₀.firstInput false) +
              bscDetTailProb p K (C₀.stepChild false) (bscBayesPost p q C₀.firstInput false)) *
              Real.log (n : ℝ)) := by
        by_cases hwf0 : bscBayesWeight p q C₀.firstInput false = 0
        · simp [hwf0]
        · exact mul_le_mul_of_nonneg_left (det_fano_horizon p hp₁ K (C₀.stepChild false)
            (isBscSimplex_bscBayesPost p hq C₀.firstInput false) (hfin_child false hwf0)) hwf_nn
      have hdrop := bscSimplexEntropy_bayes_step p hq C₀.firstInput
      have hbin_wt : Real.binEntropy (bscBayesWeight p q C₀.firstInput true) ≤ Real.log 2 :=
        Real.binEntropy_le_log_two
      have hsum := add_le_add iht ihf
      have hcomb :
          (bscBayesWeight p q C₀.firstInput true *
              bscSimplexEntropy (bscBayesPost p q C₀.firstInput true) +
            bscBayesWeight p q C₀.firstInput false *
              bscSimplexEntropy (bscBayesPost p q C₀.firstInput false)) -
          (Real.log 2 - Real.binEntropy (p : ℝ)) *
            (bscBayesWeight p q C₀.firstInput true *
                bscDetExpectedLength p (C₀.stepChild true)
                  (bscBayesPost p q C₀.firstInput true) +
              bscBayesWeight p q C₀.firstInput false *
                bscDetExpectedLength p (C₀.stepChild false)
                  (bscBayesPost p q C₀.firstInput false)) ≤
          Real.log 2 +
            (bscDetErrorProb p C₀ q + bscDetTailProb p (K + 1) C₀ q) * Real.log (n : ℝ) := by
        rw [herr, htail]
        calc
          _ = bscBayesWeight p q C₀.firstInput true *
                (bscSimplexEntropy (bscBayesPost p q C₀.firstInput true) -
                  (Real.log 2 - Real.binEntropy (p : ℝ)) *
                    bscDetExpectedLength p (C₀.stepChild true)
                      (bscBayesPost p q C₀.firstInput true)) +
              bscBayesWeight p q C₀.firstInput false *
                (bscSimplexEntropy (bscBayesPost p q C₀.firstInput false) -
                  (Real.log 2 - Real.binEntropy (p : ℝ)) *
                    bscDetExpectedLength p (C₀.stepChild false)
                      (bscBayesPost p q C₀.firstInput false)) := by ring
          _ ≤ _ := hsum
          _ = _ := by linear_combination Real.log 2 * hw_sum
      rw [hlen, add_assoc 1, mul_add, mul_one]
      linarith

private lemma det_fano_bound {n : ℕ} [NeZero n] {W : Type*} (p : unitInterval)
    (hp₁ : (p : ℝ) < 1 / 2) (C₀ : DetBscFeedbackCode n W)
    (hfin : ∀ m : Fin n, ∫⁻ z, (C₀.stoppingTime m z : ℝ≥0∞) ∂(bscNoiseMeasure p) ≠ ⊤) :
    ((1 - bscDetErrorProb p C₀ (uniformBscPrior n)) * Real.logb 2 (n : ℝ) - 1) /
        bscCapacityBits p ≤
      bscDetExpectedLength p C₀ (uniformBscPrior n) := by
  have hq0 := isBscSimplex_uniformBscPrior n
  have hfin_q0 : IsBscFiniteOnSupport p C₀ (uniformBscPrior n) :=
    (isBscFiniteOnSupport_iff p C₀ (uniformBscPrior n)).mpr fun m _ ↦ hfin m
  have hlim : bscSimplexEntropy (uniformBscPrior n) -
      (Real.log 2 - Real.binEntropy (p : ℝ)) * bscDetExpectedLength p C₀ (uniformBscPrior n) -
      bscDetErrorProb p C₀ (uniformBscPrior n) * Real.log (n : ℝ) ≤ Real.log 2 := by
    refine le_of_forall_sub_tail_le p C₀ hq0 hfin_q0 (Real.log_natCast_nonneg n) fun K ↦ ?_
    linarith [det_fano_horizon p hp₁ K C₀ hq0 hfin_q0]
  rw [bscSimplexEntropy_uniformPrior n] at hlim
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < bscCapacityBits p := bscCapacityBits_pos hp₁
  have hC_eq : Real.log 2 - Real.binEntropy (p : ℝ) = bscCapacityBits p * Real.log 2 := by
    rw [bscCapacityBits_def]; field_simp [hlog2_pos.ne']
  rw [div_le_iff₀ hC_pos]
  have hdiv2 := (div_le_div_iff_of_pos_right hlog2_pos).mpr hlim
  rw [hC_eq] at hdiv2
  have hident :
      (Real.log (n : ℝ) - bscCapacityBits p * Real.log 2 *
          bscDetExpectedLength p C₀ (uniformBscPrior n) -
          bscDetErrorProb p C₀ (uniformBscPrior n) * Real.log (n : ℝ)) / Real.log 2 =
        (1 - bscDetErrorProb p C₀ (uniformBscPrior n)) * Real.logb 2 (n : ℝ) -
          bscDetExpectedLength p C₀ (uniformBscPrior n) * bscCapacityBits p := by
    rw [Real.logb]; field_simp [hlog2_pos.ne']; ring
  rw [hident, div_self hlog2_pos.ne'] at hdiv2; linarith

namespace BscFeedbackCode

/-- **Fano variable-length $\mathrm{BSC}(p)$ feedback lower bound**: for any randomized feedback
code on $n \ge 1$ messages with crossover probability $p < 1 / 2$ and finite expected length,
$((1 - P_e)\log_2 n - 1) / C(p) \le \mathbb{E}[\tau]$. -/
theorem fano_expectedLength_ge {n : ℕ} [NeZero n] (C : BscFeedbackCode n)
    {p : unitInterval} (hp₁ : (p : ℝ) < 1 / 2) (hfin : C.IsFiniteExpectedLength p) :
    ((1 - C.errorProb p) * Real.logb 2 (n : ℝ) - 1) / bscCapacityBits p ≤
      C.expectedLength p := by
  obtain ⟨hae_fin, hint_len, hint_err, hval_len, hval_err⟩ := C.joint_decomposition p hfin
  have hae_le : ∀ᵐ ω₀ ∂C.μ₀,
      ((1 - bscDetErrorProb p (C.scheme ω₀) (uniformBscPrior n)) * Real.logb 2 (n : ℝ) - 1) /
        bscCapacityBits p ≤
      bscDetExpectedLength p (C.scheme ω₀) (uniformBscPrior n) := by
    filter_upwards [hae_fin] with ω₀ hfin_ω
    exact det_fano_bound p hp₁ (C.scheme ω₀) hfin_ω
  have hint_lhs : Integrable (fun ω₀ ↦
      ((1 - bscDetErrorProb p (C.scheme ω₀) (uniformBscPrior n)) * Real.logb 2 (n : ℝ) - 1) /
        bscCapacityBits p) C.μ₀ :=
    ((((integrable_const 1).sub hint_err).mul_const (Real.logb 2 (n : ℝ))).sub
      (integrable_const 1)).div_const (bscCapacityBits p)
  have hint_ineq := integral_mono_ae hint_lhs hint_len hae_le
  rw [hval_len] at hint_ineq
  have hlhs_eval : ∫ ω₀,
      (((1 - bscDetErrorProb p (C.scheme ω₀) (uniformBscPrior n)) * Real.logb 2 (n : ℝ) - 1) /
        bscCapacityBits p) ∂C.μ₀ =
      ((1 - C.errorProb p) * Real.logb 2 (n : ℝ) - 1) / bscCapacityBits p := by
    have h1 : (fun ω₀ ↦
        (((1 - bscDetErrorProb p (C.scheme ω₀) (uniformBscPrior n)) * Real.logb 2 (n : ℝ) - 1) /
          bscCapacityBits p)) =
        fun ω₀ ↦ (Real.logb 2 (n : ℝ) - 1) / bscCapacityBits p -
          (Real.logb 2 (n : ℝ) / bscCapacityBits p) *
            bscDetErrorProb p (C.scheme ω₀) (uniformBscPrior n) := by ext ω₀; ring
    rw [h1, integral_sub (integrable_const _) (hint_err.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, hval_err]; ring
  rwa [hlhs_eval] at hint_ineq

end BscFeedbackCode

end FanoLowerBound

end InformationTheory
