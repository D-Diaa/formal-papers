module

public import PaperLib.Probability.Exchangeability.BinaryPolya

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.DeFinetti.CanonicalMixture
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Hill--Lane--Sudderth Characterization for Rational Initial Weights

This module formalizes the Hill--Lane--Sudderth characterization of exchangeable processes whose
one-step predictive probabilities are a function `g` of the rational-weight Pólya urn ratio:

1. **Binary Hill--Lane--Sudderth theorem** (`PaperLib.ProbabilityTheory.hls_rational_bool`): if
   `(Z_n)` is an exchangeable, non-i.i.d. Boolean process with positive finite-prefix laws and
   predictive law `P(Z_n = true ∣ Z_0, …, Z_{n-1}) = g ((α + S_n) / (α + β + n))` almost surely
   for rational weights `α, β > 0`, then
   `g ((α + k) / (α + β + n)) = (α + k) / (α + β + n)` for all `0 ≤ k ≤ n`.
2. **Multi-color extension** (`PaperLib.ProbabilityTheory.hls_rational`): for a finite state space
   `ι` with `2 ≤ Fintype.card ι` and strictly positive rational weights `w : ι → ℚ`, any
   exchangeable, non-i.i.d. `ι`-valued process with positive prefix laws satisfying the
   corresponding predictive postulate forces
   `g l ((w l + c) / (∑ r, w r + n)) = (w l + c) / (∑ r, w r + n)`.
3. **Sharpness of rationality**
   (`PaperLib.ProbabilityTheory.polyaRatio_sqrtTwo_sqrtThree_injective`,
   `PaperLib.ProbabilityTheory.polyaUrnMeasure_one_one_condExp_true`,
   `PaperLib.ProbabilityTheory.exists_irrational_hls_counterexample`): injectivity of
   `(n, k) ↦ (√2 + k) / (√2 + √3 + n)` on `ℕ × ℕ` yields a predictive function `g` for
   `polyaUrnMeasure 1 1` with irrational initial weights `(√2, √3)` satisfying
   `g (√2 / (√2 + √3)) = 1 / 2 ≠ √2 / (√2 + √3)`.

## Main declarations

* `PaperLib.ProbabilityTheory.hls_rational_bool`
* `PaperLib.ProbabilityTheory.hls_rational`
* `PaperLib.ProbabilityTheory.polyaRatio_sqrtTwo_sqrtThree_injective`
* `PaperLib.ProbabilityTheory.polyaUrnMeasure_one_one_condExp_true`
* `PaperLib.ProbabilityTheory.exists_irrational_hls_counterexample`
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Binary de Finetti bridge and predictive moment equations -/

private abbrev pSigma {Ω α : Type*} [MeasurableSpace α] (Y : ℕ → Ω → α) (n : ℕ) :
    MeasurableSpace Ω := MeasurableSpace.pi.comap (fun ω (i : Fin n) ↦ Y i.val ω)

private lemma measurableSet_prefix_eq {Ω α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {Y : ℕ → Ω → α} {n : ℕ} (w : Fin n → α) :
    MeasurableSet[pSigma Y n] {ω : Ω | ∀ i : Fin n, Y i.val ω = w i} := by
  refine ⟨{w}, (MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (w i)).congr ?_, ?_⟩
  · ext u; simp [funext_iff]
  · ext ω; simp [funext_iff]

private lemma comap_prefix_le {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {Y : ℕ → Ω → α} (hY : ∀ m, Measurable (Y m)) (n : ℕ) :
    pSigma Y n ≤ ‹MeasurableSpace Ω› := (Measurable.of_eval fun i : Fin n ↦ hY i.val).comap_le

private lemma ae_notMem_set {ν : Measure ℝ} {s : Set ℝ} (hs : ν s = 0) : ∀ᵐ θ ∂ν, θ ∉ s :=
  ae_iff.mpr (by simpa only [not_not])

private lemma map_unitInterval_Icc_compl {μ : Measure unitInterval} :
    (μ.map (Subtype.val : unitInterval → ℝ)) (Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [Measure.map_apply continuous_subtype_val.measurable measurableSet_Icc.compl]
  simp [show (Subtype.val : unitInterval → ℝ) ⁻¹' (Icc (0 : ℝ) 1)ᶜ = ∅ from by ext p; simp]

private lemma iIndepFun_of_hausdorffMeasure_eq_dirac
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → Bool} (hZ : ∀ n, Measurable (Z n))
    (hExch : TauCeti.Probability.Exchangeable P Z) {p₀ : unitInterval}
    (hdirac : TauCeti.hausdorffMeasure (binarySuccessMoment P Z) = Measure.dirac p₀) :
    iIndepFun Z P := by
  have hmap := map_evalTrueUnit_deFinettiMeasure_eq_hausdorffMeasure hExch hZ; rw [hdirac] at hmap
  have heq_dirac : (TauCeti.Probability.deFinettiMeasure P Z : Measure (ProbabilityMeasure Bool)) =
      Measure.dirac (TauCeti.Probability.coinKernel p₀) := by
    refine coinKernelMeasurableEquiv.symm.measurableEmbedding.map_injective ?_
    change ((TauCeti.Probability.deFinettiMeasure P Z : Measure (ProbabilityMeasure Bool)).map
        evalTrueUnit) = (Measure.dirac (TauCeti.Probability.coinKernel p₀)).map evalTrueUnit
    rw [hmap, Measure.map_dirac' measurable_evalTrueUnit, evalTrueUnit_coinKernel]
  have hpath :=
    TauCeti.Probability.pathLaw_eq_bind_infinitePi_deFinettiMeasure_of_exchangeable hExch hZ
  rw [heq_dirac, Measure.dirac_bind TauCeti.MeasureTheory.measurable_infinitePi_const] at hpath
  have hmarg : ∀ n : ℕ, P.map (Z n) = (TauCeti.Probability.coinKernel p₀ : Measure Bool) :=
    fun n ↦ by rw [show Z n = Function.eval n ∘ (fun ω i ↦ Z i ω) from rfl,
      ← Measure.map_map (measurable_pi_apply n) (measurable_pi_iff.mpr hZ),
      ← TauCeti.Probability.pathLaw_def, hpath, Measure.infinitePi_map_eval]
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hZ, ← TauCeti.Probability.pathLaw_def, hpath]
  exact congrArg Measure.infinitePi (funext fun n ↦ (hmarg n).symm)

private lemma real_integral_sub_condExp_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α β : ℚ} {Z : ℕ → Ω → Bool} (hZ : ∀ n, Measurable (Z n))
    (hExch : TauCeti.Probability.Exchangeable P Z) {g : ℝ → ℝ}
    (hPred : ∀ n : ℕ,
      P⟦Z n ⁻¹' {true} | MeasurableSpace.pi.comap (fun ω (i : Fin n) ↦ Z i.val ω)⟧ =ᵐ[P]
        fun ω ↦ g (((α : ℝ) + (trueCount fun i : Fin n ↦ Z i.val ω : ℕ)) /
          ((α : ℝ) + (β : ℝ) + n))) :
    let ν := (TauCeti.hausdorffMeasure (binarySuccessMoment P Z)).map
      (Subtype.val : unitInterval → ℝ)
    ∀ (n k : ℕ), k ≤ n → ∫ θ : ℝ, (θ - g (((α : ℝ) + k) / ((α : ℝ) + (β : ℝ) + n))) *
      θ ^ k * (1 - θ) ^ (n - k) ∂ν = 0 := by
  intro ν n k hk; have := isProbabilityMeasure_hausdorffMeasure_binarySuccessMoment hExch
    fun m ↦ (hZ m).aemeasurable
  let w : Fin n → Bool := canonicalSplitWord k (n - k) ∘ Fin.cast (Nat.add_sub_of_le hk).symm
  have hw_tc : trueCount w = k := by
    rw [show trueCount w = trueCount (canonicalSplitWord k (n - k)) by
      simp only [w, trueCount_def]
      refine Finset.card_bij (fun i _ ↦ Fin.cast (Nat.add_sub_of_le hk).symm i)
        (fun i hi ↦ by simpa using hi) (fun _ _ _ _ h ↦ Fin.cast_injective _ h)
        fun j hj ↦ ⟨Fin.cast (Nat.add_sub_of_le hk) j, by simpa using hj, by simp⟩,
      trueCount_canonicalSplitWord]
  let A : Set Ω := {ω : Ω | ∀ i : Fin n, Z i.val ω = w i}
  have hA_m := measurableSet_prefix_eq (Y := Z) w; have hm_le := comap_prefix_le hZ n
  have hA_rhs : ∫ ω in A, (Z n ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
      (TauCeti.Probability.prefixLaw P Z (n + 1)).real {Fin.snoc w true} := by
    rw [setIntegral_indicator (hZ n (measurableSet_singleton true)), setIntegral_const, smul_eq_mul,
      mul_one, measureReal_def, measureReal_def,
      TauCeti.Probability.prefixLaw_singleton_eq_measure (fun m ↦ (hZ m).aemeasurable)
        (Fin.snoc w true)]
    congr 2; ext ω; simp only [A, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq,
      Fin.forall_fin_succ', Fin.snoc_last, Fin.snoc_castSucc, Fin.val_castSucc]; tauto
  let c : ℝ := g (((α : ℝ) + k) / ((α : ℝ) + (β : ℝ) + n))
  have hA_lhs : ∫ ω in A, (P⟦Z n ⁻¹' {true} |
        MeasurableSpace.pi.comap (fun ω (i : Fin n) ↦ Z i.val ω)⟧) ω ∂P =
      c * (TauCeti.Probability.prefixLaw P Z n).real {w} := by
    have hae : ∀ᵐ ω ∂P, ω ∈ A → (P⟦Z n ⁻¹' {true} |
          MeasurableSpace.pi.comap (fun ω (i : Fin n) ↦ Z i.val ω)⟧) ω = c := by
      filter_upwards [hPred n] with ω hω hωA
      rw [hω, show (fun i : Fin n ↦ Z i.val ω) = w from funext hωA, hw_tc]
    rw [setIntegral_congr_ae (hm_le A hA_m) hae, setIntegral_const, smul_eq_mul, mul_comm,
      measureReal_def, measureReal_def,
      TauCeti.Probability.prefixLaw_singleton_eq_measure (fun m ↦ (hZ m).aemeasurable) w]
  have hrep_n : (TauCeti.Probability.prefixLaw P Z n).real {w} =
      ∫ θ : ℝ, θ ^ k * (1 - θ) ^ (n - k) ∂ν := by
    rw [prefixLaw_real_singleton_eq_integral_hausdorffMeasure hExch (fun m ↦ (hZ m).aemeasurable)
      n w, hw_tc, ← integral_map continuous_subtype_val.aemeasurable
        (by fun_prop : Continuous fun θ : ℝ ↦ θ ^ k * (1 - θ) ^ (n - k)).aestronglyMeasurable]
  have hrep_succ : (TauCeti.Probability.prefixLaw P Z (n + 1)).real {Fin.snoc w true} =
      ∫ θ : ℝ, θ ^ (k + 1) * (1 - θ) ^ (n - k) ∂ν := by
    rw [prefixLaw_real_singleton_eq_integral_hausdorffMeasure hExch
        (fun m ↦ (hZ m).aemeasurable) (n + 1) (Fin.snoc w true),
      show trueCount (Fin.snoc w true) = k + 1 from by simp [hw_tc], Nat.succ_sub_succ_eq_sub,
      ← integral_map continuous_subtype_val.aemeasurable
        (by fun_prop : Continuous fun θ : ℝ ↦ θ ^ (k + 1) * (1 - θ) ^ (n - k)).aestronglyMeasurable]
  have hpow_int : ∀ m r : ℕ, Integrable (fun θ : ℝ ↦ θ ^ m * (1 - θ) ^ r) ν := fun m r ↦ by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
    filter_upwards [ae_iff.mpr map_unitInterval_Icc_compl] with θ hθ
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_of_nonneg hθ.1,
      abs_of_nonneg (sub_nonneg.mpr hθ.2)]
    exact (mul_le_mul (pow_le_one₀ hθ.1 hθ.2)
      (pow_le_one₀ (sub_nonneg.mpr hθ.2) (by linarith [hθ.1]))
      (pow_nonneg (sub_nonneg.mpr hθ.2) _) zero_le_one).trans_eq (mul_one 1)
  have hsub : ∫ θ : ℝ, (θ ^ (k + 1) * (1 - θ) ^ (n - k) -
      c * (θ ^ k * (1 - θ) ^ (n - k))) ∂ν = 0 := by
    rw [integral_sub (hpow_int (k + 1) (n - k)) ((hpow_int k (n - k)).const_mul c),
      integral_const_mul, ← hrep_succ, ← hrep_n, ← hA_rhs, ← hA_lhs, setIntegral_condExp hm_le
        ((integrable_const (1 : ℝ)).indicator (hZ n (measurableSet_singleton true))) hA_m,
      sub_self]
  exact hsub.symm ▸ integral_congr_ae (.of_forall fun θ ↦ by ring)

/-! ### 2. Analytic kernel monotonicity, signed measure pushforward, and gap elimination -/

private lemma hasDerivAt_pow_mul_one_sub_pow {a b : ℕ} (ha : 1 ≤ a) (hab : a + 1 ≤ b) (θ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ a * (1 - x) ^ (b - a))
      (θ ^ (a - 1) * (1 - θ) ^ (b - a - 1) * ((a : ℝ) - b * θ)) θ := by
  have halg : (a : ℝ) * θ ^ (a - 1) * (1 - θ) ^ (b - a) +
      θ ^ a * ((b - a : ℕ) * (1 - θ) ^ (b - a - 1) * (0 - 1)) =
      θ ^ (a - 1) * (1 - θ) ^ (b - a - 1) * ((a : ℝ) - b * θ) := by
    conv_lhs => lhs; rw [(Nat.sub_add_cancel (by omega : 1 ≤ b - a)).symm, pow_succ]
    conv_lhs => rhs; lhs; rw [(Nat.sub_add_cancel ha).symm, pow_succ]
    rw [Nat.cast_sub (by omega : a ≤ b)]; ring
  exact (((hasDerivAt_pow a θ).mul (((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).pow
    (b - a))).congr_of_eventuallyEq (.of_forall fun _ ↦ by simp)).congr_deriv halg

private lemma strictMonoOn_pow_mul_one_sub_pow {a b : ℕ} (ha : 1 ≤ a) (hab : a + 1 ≤ b) :
    StrictMonoOn (fun θ : ℝ ↦ θ ^ a * (1 - θ) ^ (b - a)) (Icc 0 ((a : ℝ) / b)) := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 ((a : ℝ) / b)) (by fun_prop)
    (fun θ _ ↦ (hasDerivAt_pow_mul_one_sub_pow ha hab θ).hasDerivWithinAt) fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ; have hmul : θ * b < a := (lt_div_iff₀ hb_pos).mp hθ.2
  exact mul_pos (mul_pos (pow_pos hθ.1 _) (pow_pos (sub_pos.mpr
    (hθ.2.trans ((div_lt_one hb_pos).mpr (by exact_mod_cast hab)))) _)) (by linarith)

private lemma strictAntiOn_pow_mul_one_sub_pow {a b : ℕ} (ha : 1 ≤ a) (hab : a + 1 ≤ b) :
    StrictAntiOn (fun θ : ℝ ↦ θ ^ a * (1 - θ) ^ (b - a)) (Icc ((a : ℝ) / b) 1) := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc ((a : ℝ) / b) 1) (by fun_prop)
    (fun θ _ ↦ (hasDerivAt_pow_mul_one_sub_pow ha hab θ).hasDerivWithinAt) fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ; have hmul : (a : ℝ) < θ * b := (div_lt_iff₀ hb_pos).mp hθ.1
  exact mul_neg_of_pos_of_neg
    (mul_pos (pow_pos ((div_pos ha_pos hb_pos).trans hθ.1) _) (pow_pos (sub_pos.mpr hθ.2) _))
    (by linarith)

private lemma rat_decompose_pos {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ u w d : ℕ, 0 < u ∧ 0 < w ∧ 0 < d ∧ (α : ℝ) = (u : ℝ) / d ∧ (β : ℝ) = (w : ℝ) / d := by
  refine ⟨α.num.natAbs * β.den, β.num.natAbs * α.den, α.den * β.den,
    Nat.mul_pos (Int.natAbs_pos.mpr (Rat.num_pos.mpr hα).ne') β.den_pos,
    Nat.mul_pos (Int.natAbs_pos.mpr (Rat.num_pos.mpr hβ).ne') α.den_pos,
    Nat.mul_pos α.den_pos β.den_pos, ?_, ?_⟩
  · have hα_num : (α.num.natAbs : ℝ) = α.num := by
      simpa using congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg (Rat.num_pos.mpr hα).le)
    rw [Rat.cast_def, ← hα_num]; push_cast; field_simp
  · have hβ_num : (β.num.natAbs : ℝ) = β.num := by
      simpa using congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg (Rat.num_pos.mpr hβ).le)
    rw [Rat.cast_def, ← hβ_num]; push_cast; field_simp

private lemma h_kernel_mem_Icc {a b : ℕ} {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    θ ^ a * (1 - θ) ^ (b - a) ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (pow_nonneg hθ.1 _) (pow_nonneg (sub_nonneg.mpr hθ.2) _),
    (mul_le_mul (pow_le_one₀ hθ.1 hθ.2) (pow_le_one₀ (sub_nonneg.mpr hθ.2) (by linarith [hθ.1]))
      (pow_nonneg (sub_nonneg.mpr hθ.2) _) zero_le_one).trans_eq (mul_one 1)⟩

private lemma h_kernel_eq_zero_endpoints {a b : ℕ} (ha : 1 ≤ a) (hab : a + 1 ≤ b) :
    (0 : ℝ) ^ a * (1 - 0) ^ (b - a) = 0 ∧ (1 : ℝ) ^ a * (1 - 1) ^ (b - a) = 0 :=
  ⟨by rw [zero_pow (by omega), zero_mul], by rw [sub_self, zero_pow (by omega), mul_zero]⟩

private lemma h_kernel_pos_Ioo {a b : ℕ} {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    0 < θ ^ a * (1 - θ) ^ (b - a) := mul_pos (pow_pos hθ.1 _) (pow_pos (sub_pos.mpr hθ.2) _)

private lemma log_pow_mul_one_sub_pow {a b : ℕ} (ha : a ≤ b) (hb : 0 < b) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : Real.log (x ^ a * (1 - x) ^ (b - a)) =
      (b : ℝ) * (((a : ℝ) / b) * Real.log x + (1 - (a : ℝ) / b) * Real.log (1 - x)) := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  rw [Real.log_mul (pow_ne_zero _ hx.1.ne') (pow_ne_zero _ (sub_pos.mpr hx.2).ne'),
    Real.log_pow, Real.log_pow, Nat.cast_sub ha]; field_simp [hb_pos.ne']

private lemma h_kernel_lt_of_log_lt {a b : ℕ} (ha : a ≤ b) (hb : 0 < b)
    {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hlog : ((a : ℝ) / b) * Real.log x + (1 - (a : ℝ) / b) * Real.log (1 - x) <
      ((a : ℝ) / b) * Real.log y + (1 - (a : ℝ) / b) * Real.log (1 - y)) :
    x ^ a * (1 - x) ^ (b - a) < y ^ a * (1 - y) ^ (b - a) := by
  rw [← Real.log_lt_log_iff (h_kernel_pos_Ioo hx) (h_kernel_pos_Ioo hy),
    log_pow_mul_one_sub_pow ha hb hx, log_pow_mul_one_sub_pow ha hb hy]
  exact mul_lt_mul_of_pos_left hlog (Nat.cast_pos.mpr hb)

private noncomputable def wSigned (c : ℝ) (a b k₀ n₀ : ℕ) (sg θ : ℝ) : ℝ :=
  if θ ∈ Icc (0 : ℝ) 1 then
    max (sg * (θ - c)) 0 * θ ^ k₀ * (1 - θ) ^ (n₀ - k₀) * (θ ^ a * (1 - θ) ^ (b - a))
  else 0

private lemma measurable_wSigned (c : ℝ) (a b k₀ n₀ : ℕ) (sg : ℝ) :
    Measurable (wSigned c a b k₀ n₀ sg) := Measurable.ite measurableSet_Icc (by fun_prop)
  measurable_const

private lemma wSigned_bound {c : ℝ} {a b k₀ n₀ : ℕ} {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) (θ : ℝ) :
    0 ≤ wSigned c a b k₀ n₀ sg θ ∧ wSigned c a b k₀ n₀ sg θ ≤ 1 + |c| := by
  by_cases hθ : θ ∈ Icc (0 : ℝ) 1
  · rw [wSigned, ite_eq_left hθ]; have hh := h_kernel_mem_Icc (a := a) (b := b) hθ
    have hpow := h_kernel_mem_Icc (a := k₀) (b := n₀) hθ
    have hm : max (sg * (θ - c)) 0 ≤ 1 + |c| := hsg.elim
      (fun h1 ↦ by subst h1; exact max_le (by linarith [hθ.2, neg_le_abs c]) (by positivity))
      (fun h2 ↦ by subst h2; exact max_le (by linarith [hθ.1, le_abs_self c]) (by positivity))
    refine ⟨mul_nonneg (mul_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg hθ.1 _))
      (pow_nonneg (sub_nonneg.mpr hθ.2) _)) hh.1, ?_⟩
    calc max (sg * (θ - c)) 0 * θ ^ k₀ * (1 - θ) ^ (n₀ - k₀) * (θ ^ a * (1 - θ) ^ (b - a))
        = max (sg * (θ - c)) 0 * ((θ ^ k₀ * (1 - θ) ^ (n₀ - k₀)) *
            (θ ^ a * (1 - θ) ^ (b - a))) := by ring
      _ ≤ (1 + |c|) * 1 := mul_le_mul hm ((mul_le_mul hpow.2 hh.2 hh.1 zero_le_one).trans_eq
          (mul_one (1 : ℝ))) (mul_nonneg hpow.1 hh.1) (by positivity)
      _ = 1 + |c| := mul_one _
  · rw [wSigned, ite_eq_right hθ]; exact ⟨le_rfl, by positivity⟩

private lemma weighted_pushforward_moment_aux {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Icc (0 : ℝ) 1)ᶜ = 0) {c : ℝ} {a b k₀ n₀ : ℕ} {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) :
    let h : ℝ → ℝ := fun θ ↦ θ ^ a * (1 - θ) ^ (b - a)
    let μw : Measure ℝ := ν.withDensity fun θ ↦ ENNReal.ofReal (wSigned c a b k₀ n₀ sg θ)
    IsFiniteMeasure μw ∧ (μw.map h) (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∀ m : ℕ, Integrable (fun θ ↦ (h θ) ^ m * wSigned c a b k₀ n₀ sg θ) ν ∧
        ∫ y, y ^ m ∂(μw.map h) = ∫ θ, (h θ) ^ m * wSigned c a b k₀ n₀ sg θ ∂ν := by
  intro h μw; have hfin : IsFiniteMeasure μw := ⟨by
    rw [withDensity_apply _ .univ, setLIntegral_univ]
    exact (lintegral_mono fun θ ↦ ENNReal.ofReal_le_ofReal (wSigned_bound hsg θ).2).trans_lt
      (by simp)⟩
  have hh_cont : Continuous h := by fun_prop
  have hsupp_map : (μw.map h) (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.map_apply hh_cont.measurable measurableSet_Icc.compl,
      withDensity_apply _ (hh_cont.measurable measurableSet_Icc.compl),
      Measure.restrict_eq_zero.mpr (measure_mono_null (show h ⁻¹' (Icc (0 : ℝ) 1)ᶜ ⊆
        (Icc (0 : ℝ) 1)ᶜ from fun θ hθ h01 ↦ hθ (h_kernel_mem_Icc h01)) hsupp),
      lintegral_zero_measure]
  refine ⟨hfin, hsupp_map, fun m ↦ ⟨?_, ?_⟩⟩
  · have hmw := measurable_wSigned c a b k₀ n₀ sg
    refine Integrable.mono' (integrable_const (1 + |c|)) (by fun_prop) ?_
    filter_upwards [ae_iff.mpr hsupp] with θ hθ; have hh := h_kernel_mem_Icc (a := a) (b := b) hθ
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hh.1, abs_of_nonneg
      (wSigned_bound hsg θ).1]
    exact (mul_le_mul (pow_le_one₀ hh.1 hh.2) (wSigned_bound hsg θ).2 (wSigned_bound hsg θ).1
      zero_le_one).trans_eq (one_mul _)
  · rw [integral_map hh_cont.aemeasurable
        (by fun_prop : Continuous fun y : ℝ ↦ y ^ m).aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul (Measurable.ennreal_ofReal
        (measurable_wSigned c a b k₀ n₀ sg)) (.of_forall fun θ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun θ ↦ ?_); dsimp only
    rw [ENNReal.toReal_ofReal (wSigned_bound hsg θ).1, smul_eq_mul, mul_comm]

section GapAux

variable {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) {ν : Measure ℝ} [IsProbabilityMeasure ν]
  (hsupp : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0) {g : ℝ → ℝ}
  (hmom : ∀ (n k : ℕ), k ≤ n →
    ∫ θ : ℝ, (θ - g (((α : ℝ) + k) / ((α : ℝ) + (β : ℝ) + n))) *
      θ ^ k * (1 - θ) ^ (n - k) ∂ν = 0)

include hα hβ hsupp hmom in
private lemma lintegral_weighted_pos_eq_neg (n₀ k₀ : ℕ) (hk₀ : k₀ ≤ n₀) :
    ∃ a b : ℕ, 1 ≤ a ∧ a + 1 ≤ b ∧
      ((α : ℝ) + k₀) / ((α : ℝ) + (β : ℝ) + n₀) = (a : ℝ) / b ∧
      ∀ B : Set ℝ, MeasurableSet B →
        ∫⁻ θ in (fun θ : ℝ ↦ θ ^ a * (1 - θ) ^ (b - a)) ⁻¹' B,
            ENNReal.ofReal (wSigned (g ((a : ℝ) / b)) a b k₀ n₀ 1 θ) ∂ν =
          ∫⁻ θ in (fun θ : ℝ ↦ θ ^ a * (1 - θ) ^ (b - a)) ⁻¹' B,
            ENNReal.ofReal (wSigned (g ((a : ℝ) / b)) a b k₀ n₀ (-1) θ) ∂ν := by
  obtain ⟨u, w, d, hu, hw, hd, hα_eq, hβ_eq⟩ := rat_decompose_pos hα hβ
  let a := u + d * k₀; let b := u + w + d * n₀; have ha : 1 ≤ a := by omega
  have hab : a + 1 ≤ b := by have := Nat.mul_le_mul_left d hk₀; omega
  have hp₀ : ((α : ℝ) + k₀) / ((α : ℝ) + (β : ℝ) + n₀) = (a : ℝ) / b := by
    rw [hα_eq, hβ_eq]; have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have : ((u : ℝ) + w + d * n₀) ≠ 0 := by positivity
    simp only [a, b]; push_cast; field_simp
  refine ⟨a, b, ha, hab, hp₀, fun B hB ↦ ?_⟩
  let h : ℝ → ℝ := fun θ ↦ θ ^ a * (1 - θ) ^ (b - a); let c : ℝ := g ((a : ℝ) / b)
  obtain ⟨_, hsuppPos, hmomPos⟩ := weighted_pushforward_moment_aux hsupp
    (c := c) (a := a) (b := b) (k₀ := k₀) (n₀ := n₀) (.inl rfl)
  obtain ⟨_, hsuppNeg, hmomNeg⟩ := weighted_pushforward_moment_aux hsupp
    (c := c) (a := a) (b := b) (k₀ := k₀) (n₀ := n₀) (.inr rfl)
  have hρ_eq : (ν.withDensity fun θ ↦ ENNReal.ofReal (wSigned c a b k₀ n₀ 1 θ)).map h =
      (ν.withDensity fun θ ↦ ENNReal.ofReal (wSigned c a b k₀ n₀ (-1) θ)).map h := by
    refine TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support isCompact_Icc hsuppPos hsuppNeg
      fun m ↦ ?_
    rw [(hmomPos m).2, (hmomNeg m).2, ← sub_eq_zero, ← integral_sub (hmomPos m).1 (hmomNeg m).1]
    let j := m + 1; let n_j := n₀ + j * b; let k_j := k₀ + j * a
    have hratio_j : ((α : ℝ) + k_j) / ((α : ℝ) + (β : ℝ) + n_j) = (a : ℝ) / b := by
      rw [hα_eq, hβ_eq]; have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have : (b : ℝ) ≠ 0 := by positivity
      simp only [n_j, k_j, a, b]; push_cast; field_simp; ring
    have hmom_j := hmom n_j k_j (by have := Nat.mul_le_mul_left j (by omega : a ≤ b); omega)
    rw [hratio_j] at hmom_j; refine (integral_congr_ae ?_).trans hmom_j
    filter_upwards [ae_iff.mpr hsupp] with θ hθ
    simp only [wSigned, ite_eq_left hθ, one_mul, neg_mul, neg_sub]
    have hmax : max (θ - c) 0 - max (c - θ) 0 = θ - c := (le_total θ c).elim
      (fun hle ↦ by simp [sub_nonpos.mpr hle, sub_nonneg.mpr hle])
      (fun hge ↦ by simp [sub_nonneg.mpr hge, sub_nonpos.mpr hge])
    have hsub_nat : n_j - k_j = (n₀ - k₀) + j * (b - a) := by
      have hle : j * a ≤ j * b := Nat.mul_le_mul_left j (by omega)
      simp only [n_j, k_j, Nat.mul_sub]; omega
    calc (h θ) ^ m * (max (θ - c) 0 * θ ^ k₀ * (1 - θ) ^ (n₀ - k₀) * h θ) -
          (h θ) ^ m * (max (c - θ) 0 * θ ^ k₀ * (1 - θ) ^ (n₀ - k₀) * h θ)
        = (max (θ - c) 0 - max (c - θ) 0) * θ ^ k₀ * (1 - θ) ^ (n₀ - k₀) * (h θ) ^ (m + 1) := by
          rw [pow_succ]; ring
      _ = (θ - c) * θ ^ k_j * (1 - θ) ^ (n_j - k_j) := by
          rw [hmax, hsub_nat]; simp only [h, j, k_j, pow_add, pow_mul, mul_pow]; ring
  have hh_cont : Continuous h := by fun_prop
  have hmeas_B := congrArg (fun m : Measure ℝ ↦ m B) hρ_eq
  rwa [Measure.map_apply hh_cont.measurable hB, Measure.map_apply hh_cont.measurable hB,
    withDensity_apply _ (hh_cont.measurable hB), withDensity_apply _ (hh_cont.measurable hB)]
    at hmeas_B

omit [IsProbabilityMeasure ν] α β hα hβ hsupp g hmom in
private lemma null_of_wSigned_pos {a b k₀ n₀ : ℕ} {c sg : ℝ} {ν' : Measure ℝ}
    (hsg : sg = 1 ∨ sg = -1) (hlint : ∀ B : Set ℝ, MeasurableSet B →
      ∫⁻ θ in (fun θ : ℝ ↦ θ ^ a * (1 - θ) ^ (b - a)) ⁻¹' B,
          ENNReal.ofReal (wSigned c a b k₀ n₀ 1 θ) ∂ν' =
        ∫⁻ θ in (fun θ : ℝ ↦ θ ^ a * (1 - θ) ^ (b - a)) ⁻¹' B,
          ENNReal.ofReal (wSigned c a b k₀ n₀ (-1) θ) ∂ν')
    {B V : Set ℝ} (hB : MeasurableSet B) (hV : MeasurableSet V)
    (hVB : V ⊆ (fun θ : ℝ ↦ θ ^ a * (1 - θ) ^ (b - a)) ⁻¹' B)
    (hV_pos : ∀ θ ∈ V, θ ∈ Ioo (0 : ℝ) 1 ∧ 0 < sg * (θ - c))
    (h_ae_opp : ∀ᵐ θ ∂(ν'.restrict ((fun θ : ℝ ↦ θ ^ a * (1 - θ) ^ (b - a)) ⁻¹' B)),
      θ ∈ Icc (0 : ℝ) 1 → 0 ≤ sg * (θ - c)) : ν' V = 0 := by
  have hzero_opp : ∫⁻ θ in (fun θ : ℝ ↦ θ ^ a * (1 - θ) ^ (b - a)) ⁻¹' B,
      ENNReal.ofReal (wSigned c a b k₀ n₀ (-sg) θ) ∂ν' = 0 := by
    rw [lintegral_eq_zero_iff (Measurable.ennreal_ofReal (measurable_wSigned c a b k₀ n₀ (-sg)))]
    filter_upwards [h_ae_opp] with θ hθ; by_cases h01 : θ ∈ Icc (0 : ℝ) 1
    · have hle : -(sg * (θ - c)) ≤ 0 := by linarith [hθ h01]
      rw [wSigned, ite_eq_left h01, neg_mul, max_eq_right hle, zero_mul, zero_mul, zero_mul,
        ENNReal.ofReal_zero]; rfl
    · simp [wSigned, h01]
  have hzero_sg : ∫⁻ θ in (fun θ : ℝ ↦ θ ^ a * (1 - θ) ^ (b - a)) ⁻¹' B,
      ENNReal.ofReal (wSigned c a b k₀ n₀ sg θ) ∂ν' = 0 :=
    hsg.elim (fun h1 ↦ by subst h1; exact (hlint B hB).trans hzero_opp)
      (fun h2 ↦ by subst h2; rw [neg_neg] at hzero_opp; exact (hlint B hB).symm.trans hzero_opp)
  have hV_zero : ∫⁻ θ in V, ENNReal.ofReal (wSigned c a b k₀ n₀ sg θ) ∂ν' = 0 :=
    le_antisymm ((lintegral_mono_set hVB).trans_eq hzero_sg) bot_le
  rw [lintegral_eq_zero_iff (Measurable.ennreal_ofReal (measurable_wSigned c a b k₀ n₀ sg))]
    at hV_zero
  rw [← Measure.restrict_eq_zero (s := V), ← Measure.measure_univ_eq_zero]
  have hfalse : ∀ᵐ _ ∂(ν'.restrict V), False := by
    filter_upwards [hV_zero, ae_restrict_mem hV] with θ hθ0 hθV
    obtain ⟨hθ01, hpos⟩ := hV_pos θ hθV; have hw_pos : 0 < wSigned c a b k₀ n₀ sg θ := by
      rw [wSigned, ite_eq_left ⟨hθ01.1.le, hθ01.2.le⟩]
      exact mul_pos (mul_pos (mul_pos (lt_max_of_lt_left hpos) (pow_pos hθ01.1 _))
        (pow_pos (sub_pos.mpr hθ01.2) _)) (h_kernel_pos_Ioo hθ01)
    exact (ENNReal.ofReal_pos.mpr hw_pos).ne' hθ0
  simpa using ae_iff.mp hfalse

include hα hβ hsupp hmom in
private lemma apply_eq_of_mem_support (n₀ k₀ : ℕ) (hk₀ : k₀ ≤ n₀)
    (hmem : ((α : ℝ) + k₀) / ((α : ℝ) + (β : ℝ) + n₀) ∈ ν.support) :
    g (((α : ℝ) + k₀) / ((α : ℝ) + (β : ℝ) + n₀)) =
      ((α : ℝ) + k₀) / ((α : ℝ) + (β : ℝ) + n₀) := by
  obtain ⟨a, b, ha, hab, hp₀, hlint⟩ := lintegral_weighted_pos_eq_neg hα hβ hsupp hmom n₀ k₀ hk₀
  let h : ℝ → ℝ := fun θ ↦ θ ^ a * (1 - θ) ^ (b - a); let p₀ : ℝ := (a : ℝ) / b; let c := g p₀
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hp₀_pos : 0 < p₀ := div_pos (Nat.cast_pos.mpr ha) hb_pos
  have hp₀_lt_one : p₀ < 1 := (div_lt_one hb_pos).mpr (by exact_mod_cast hab)
  have hmono := strictMonoOn_pow_mul_one_sub_pow ha hab
  have hanti := strictAntiOn_pow_mul_one_sub_pow ha hab; have hh_cont : Continuous h := by fun_prop
  rw [hp₀] at hmem ⊢; by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · let m := max 0 c; have hm_lt : m < p₀ := max_lt hp₀_pos hlt
    let V : Set ℝ := Ioo 0 1 ∩ h ⁻¹' Ioi (h m)
    have hV_open : IsOpen V := isOpen_Ioo.inter (isOpen_Ioi.preimage hh_cont)
    have h_lt_m : ∀ θ ∈ Icc (0 : ℝ) 1, h m < h θ → m < θ := fun θ hθ hθB ↦ by
      by_contra hle; exact not_lt_of_ge (hmono.monotoneOn ⟨hθ.1, (not_lt.mp hle).trans hm_lt.le⟩
        ⟨le_max_left 0 c, hm_lt.le⟩ (not_lt.mp hle)) hθB
    refine ((Measure.mem_support_iff_forall p₀).mp hmem V (hV_open.mem_nhds ⟨⟨hp₀_pos, hp₀_lt_one⟩,
      hmono ⟨le_max_left 0 c, hm_lt.le⟩ ⟨hp₀_pos.le, le_rfl⟩ hm_lt⟩)).ne'
      (null_of_wSigned_pos (Or.inl rfl) hlint measurableSet_Ioi hV_open.measurableSet
      inter_subset_right (fun θ ⟨hθ01, hθB⟩ ↦ ⟨hθ01, by
        have := (le_max_right 0 c).trans_lt (h_lt_m θ ⟨hθ01.1.le, hθ01.2.le⟩ hθB); linarith⟩) ?_)
    filter_upwards [ae_restrict_mem (hh_cont.measurable measurableSet_Ioi)] with θ hθB hθ01
    have := (le_max_right 0 c).trans (h_lt_m θ hθ01 hθB).le; linarith
  · let m := min 1 c; have hp₀_lt_m : p₀ < m := lt_min hp₀_lt_one hgt
    let V : Set ℝ := Ioo 0 1 ∩ h ⁻¹' Ioi (h m)
    have hV_open : IsOpen V := isOpen_Ioo.inter (isOpen_Ioi.preimage hh_cont)
    have h_lt_m : ∀ θ ∈ Icc (0 : ℝ) 1, h m < h θ → θ < m := fun θ hθ hθB ↦ by
      by_contra hle; exact not_lt_of_ge (hanti.antitoneOn ⟨hp₀_lt_m.le, min_le_left 1 c⟩
        ⟨hp₀_lt_m.le.trans (not_lt.mp hle), hθ.2⟩ (not_lt.mp hle)) hθB
    refine ((Measure.mem_support_iff_forall p₀).mp hmem V (hV_open.mem_nhds ⟨⟨hp₀_pos, hp₀_lt_one⟩,
      hanti ⟨le_rfl, hp₀_lt_one.le⟩ ⟨hp₀_lt_m.le, min_le_left 1 c⟩ hp₀_lt_m⟩)).ne'
      (null_of_wSigned_pos (Or.inr rfl) hlint measurableSet_Ioi hV_open.measurableSet
      inter_subset_right (fun θ ⟨hθ01, hθB⟩ ↦ ⟨hθ01, by
        have := (h_lt_m θ ⟨hθ01.1.le, hθ01.2.le⟩ hθB).trans_le (min_le_right 1 c); linarith⟩) ?_)
    filter_upwards [ae_restrict_mem (hh_cont.measurable measurableSet_Ioi)] with θ hθB hθ01
    have := (h_lt_m θ hθ01 hθB).le.trans (min_le_right 1 c); linarith

omit [IsProbabilityMeasure ν] hsupp g hmom in
include hα hβ in
private lemma dense_polyaRatio {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    ∃ n k : ℕ, k ≤ n ∧ ((α : ℝ) + k) / ((α : ℝ) + (β : ℝ) + n) ∈ Ioo x y := by
  have hα_pos : (0 : ℝ) < α := Rat.cast_pos.mpr hα; have hβ_pos : (0 : ℝ) < β := Rat.cast_pos.mpr hβ
  have hy_pos : 0 < y := hx.trans_lt hxy; have h1x_pos : 0 < 1 - x := sub_pos.mpr (hxy.trans_le hy)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (max (((α : ℝ) + 1) / y) (max (1 / (y - x))
    ((x * ((α : ℝ) + (β : ℝ)) - (α : ℝ) + 1) / (1 - x)))))
  have hn1 : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn2 : ((α : ℝ) + 1) / y < n := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn
  have hn3 : 1 / (y - x) < n :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hn
  have hn4 : (x * ((α : ℝ) + (β : ℝ)) - (α : ℝ) + 1) / (1 - x) < n :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hn
  let D : ℝ := (α : ℝ) + (β : ℝ) + n; have hD_pos : 0 < D := by positivity
  have hnD : (n : ℝ) < D := by dsimp [D]; linarith
  let t : ℝ := x * D - α; let k : ℕ := Nat.floor (max 0 t) + 1; refine ⟨n, k, ?_, ?_, ?_⟩
  · by_cases ht : t ≤ 0
    · rw [show k = 1 from by simp [k, max_eq_left ht]]; exact_mod_cast hn1.le
    · have ht_pos : 0 < t := lt_of_not_ge ht; have hmul := (div_lt_iff₀ h1x_pos).mp hn4
      have hk_le : (k : ℝ) ≤ t + 1 := by
        simp only [k, max_eq_right ht_pos.le]; push_cast; linarith [Nat.floor_le ht_pos.le]
      exact_mod_cast hk_le.trans (show t + 1 ≤ (n : ℝ) by dsimp [t, D]; linarith)
  · rw [lt_div_iff₀ hD_pos]; by_cases ht : t ≤ 0
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
      linarith [sub_nonpos.mp ht]
    · have ht_pos : 0 < t := lt_of_not_ge ht; have hk_gt : t < k := by
        simp only [k, max_eq_right ht_pos.le]; push_cast; exact Nat.lt_floor_add_one t
      dsimp [t] at hk_gt; linarith
  · rw [div_lt_iff₀ hD_pos]; by_cases ht : t ≤ 0
    · have hk1 : (k : ℝ) = 1 := by simp [k, max_eq_left ht]
      linarith [(div_lt_iff₀ hy_pos).mp hn2, mul_lt_mul_of_pos_left hnD hy_pos]
    · have ht_pos : 0 < t := lt_of_not_ge ht; have hk_le : (k : ℝ) ≤ t + 1 := by
        simp only [k, max_eq_right ht_pos.le]; push_cast; linarith [Nat.floor_le ht_pos.le]
      linarith [(div_lt_iff₀ (sub_pos.mpr hxy)).mp hn3,
        mul_lt_mul_of_pos_left hnD (sub_pos.mpr hxy)]

private lemma log_kl_lt_zero {a₀ b₀ : ℝ} (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hb₀ : b₀ ∈ Ioo (0 : ℝ) 1)
    (hne : a₀ ≠ b₀) : b₀ * Real.log a₀ + (1 - b₀) * Real.log (1 - a₀) <
      b₀ * Real.log b₀ + (1 - b₀) * Real.log (1 - b₀) := by
  have h1 := Real.log_lt_sub_one_of_pos (div_pos ha₀.1 hb₀.1)
    fun h ↦ hne ((div_eq_one_iff_eq hb₀.1.ne').mp h)
  have h2 := Real.log_lt_sub_one_of_pos (div_pos (sub_pos.mpr ha₀.2) (sub_pos.mpr hb₀.2))
    fun h ↦ hne (by linarith [(div_eq_one_iff_eq (sub_pos.mpr hb₀.2).ne').mp h])
  rw [Real.log_div ha₀.1.ne' hb₀.1.ne'] at h1
  rw [Real.log_div (sub_pos.mpr ha₀.2).ne' (sub_pos.mpr hb₀.2).ne'] at h2
  have hr1 : b₀ * (a₀ / b₀ - 1) = a₀ - b₀ := by field_simp [hb₀.1.ne']
  have hr2 : (1 - b₀) * ((1 - a₀) / (1 - b₀) - 1) = b₀ - a₀ := by
    field_simp [(sub_pos.mpr hb₀.2).ne']; ring
  linarith [mul_lt_mul_of_pos_left h1 hb₀.1, mul_lt_mul_of_pos_left h2 (sub_pos.mpr hb₀.2)]

private lemma two_point_log_ne {a_star b_star p₁ p₂ : ℝ} (ha : a_star ∈ Ioo (0 : ℝ) 1)
    (hb : b_star ∈ Ioo (0 : ℝ) 1) (hab : a_star < b_star) (hp : p₁ < p₂)
    (h1 : p₁ * Real.log a_star + (1 - p₁) * Real.log (1 - a_star) =
      p₁ * Real.log b_star + (1 - p₁) * Real.log (1 - b_star))
    (h2 : p₂ * Real.log a_star + (1 - p₂) * Real.log (1 - a_star) =
      p₂ * Real.log b_star + (1 - p₂) * Real.log (1 - b_star)) : False := by
  have hdiff : (p₁ - p₂) * (Real.log (a_star / (1 - a_star)) -
      Real.log (b_star / (1 - b_star))) = 0 := by
    rw [Real.log_div ha.1.ne' (sub_pos.mpr ha.2).ne', Real.log_div hb.1.ne' (sub_pos.mpr hb.2).ne']
    linarith
  refine (mul_eq_zero.mp hdiff).elim (fun hp0 ↦ hp.ne (sub_eq_zero.mp hp0)) fun hlog ↦ ?_
  have hratio := Real.log_injOn_pos (div_pos ha.1 (sub_pos.mpr ha.2))
    (div_pos hb.1 (sub_pos.mpr hb.2)) (sub_eq_zero.mp hlog)
  have hcross : a_star * (1 - b_star) = (1 - a_star) * b_star := by
    field_simp [(sub_pos.mpr ha.2).ne', (sub_pos.mpr hb.2).ne'] at hratio; exact hratio
  linarith

omit [IsProbabilityMeasure ν] α β hα hβ hsupp g hmom in
private lemma gap_right_endpoint_properties
    {a b k₀ n₀ : ℕ} (ha : 1 ≤ a) (hab : a + 1 ≤ b) {ν' : Measure ℝ} {g' : ℝ → ℝ}
    (hlint : ∀ B : Set ℝ, MeasurableSet B →
      ∫⁻ θ in (fun θ : ℝ ↦ θ ^ a * (1 - θ) ^ (b - a)) ⁻¹' B,
          ENNReal.ofReal (wSigned (g' ((a : ℝ) / b)) a b k₀ n₀ 1 θ) ∂ν' =
        ∫⁻ θ in (fun θ : ℝ ↦ θ ^ a * (1 - θ) ^ (b - a)) ⁻¹' B,
          ENNReal.ofReal (wSigned (g' ((a : ℝ) / b)) a b k₀ n₀ (-1) θ) ∂ν')
    {a₀ b₀ : ℝ} (ha₀ : 0 ≤ a₀) (hab₀ : a₀ < b₀) (hb₀ : b₀ < 1)
    (hb₀_supp : b₀ ∈ ν'.support) (hgap : ν' (Ioo a₀ b₀) = 0) (hp₀_mem : (a : ℝ) / b ∈ Ioo a₀ b₀)
    (h_lt : a₀ = 0 ∨ (0 < a₀ ∧ ((a : ℝ) / b) * Real.log a₀ + (1 - (a : ℝ) / b) * Real.log (1 - a₀) <
      ((a : ℝ) / b) * Real.log b₀ + (1 - (a : ℝ) / b) * Real.log (1 - b₀))) :
    g' ((a : ℝ) / b) = b₀ ∧ 0 < ν' {b₀} ∧ ∃ b₁ ∈ Ioc b₀ 1, (a₀ = 0 → b₁ = 1) ∧
      (0 < a₀ → b₁ < 1 ∧ a₀ ^ a * (1 - a₀) ^ (b - a) = b₁ ^ a * (1 - b₁) ^ (b - a)) ∧
      ν' (Ioo b₀ b₁) = 0 := by
  let h : ℝ → ℝ := fun θ ↦ θ ^ a * (1 - θ) ^ (b - a); let p₀ : ℝ := (a : ℝ) / b
  have hb₀_pos : 0 < b₀ := (ha₀.trans_lt hp₀_mem.1).trans hp₀_mem.2
  have hmono := strictMonoOn_pow_mul_one_sub_pow ha hab
  have hanti := strictAntiOn_pow_mul_one_sub_pow ha hab
  have h01 := h_kernel_eq_zero_endpoints ha hab; have hh_cont : Continuous h := by fun_prop
  have hha₀_lt_b₀ : h a₀ < h b₀ := h_lt.elim
    (fun h0 ↦ by rw [h0, show h 0 = 0 from h01.1]; exact h_kernel_pos_Ioo ⟨hb₀_pos, hb₀⟩)
    (fun ⟨hp, hl⟩ ↦ h_kernel_lt_of_log_lt (by omega) (by omega) ⟨hp, hab₀.trans hb₀⟩
      ⟨hb₀_pos, hb₀⟩ hl)
  have hb₁_ex : ∃ b₁ ∈ Ioc b₀ 1, (a₀ = 0 → b₁ = 1) ∧ (0 < a₀ → b₁ < 1 ∧ h a₀ = h b₁) := by
    by_cases ha₀_zero : a₀ = 0
    · exact ⟨1, ⟨hb₀, le_rfl⟩, fun _ ↦ rfl, fun hpos ↦ (ha₀_zero ▸ hpos).false.elim⟩
    · have ha₀_pos : 0 < a₀ := lt_of_le_of_ne ha₀ (Ne.symm ha₀_zero)
      have hha₀_pos : 0 < h a₀ := h_kernel_pos_Ioo ⟨ha₀_pos, hab₀.trans hb₀⟩
      obtain ⟨b₁, hb₁_mem, hb₁_eq⟩ := intermediate_value_Icc' hb₀.le hh_cont.continuousOn
        ⟨by rw [show h 1 = 0 from h01.2]; exact hha₀_pos.le, hha₀_lt_b₀.le⟩
      exact ⟨b₁, ⟨lt_of_le_of_ne hb₁_mem.1 (fun heq ↦ hha₀_lt_b₀.ne (heq ▸ hb₁_eq).symm),
        hb₁_mem.2⟩, fun h0 ↦ (ha₀_zero h0).elim, fun _ ↦ ⟨lt_of_le_of_ne hb₁_mem.2
          (fun heq ↦ hha₀_pos.ne' (hb₁_eq.symm.trans (heq ▸ h01.2))), hb₁_eq.symm⟩⟩
  obtain ⟨b₁, hb₁_mem, hb₁_zero, hb₁_pos⟩ := hb₁_ex; have hhb₁ : h b₁ = h a₀ :=
    (em (a₀ = 0)).elim (fun h0 ↦ by rw [hb₁_zero h0, h0]; exact h01.2.trans h01.1.symm)
      (fun hne ↦ (hb₁_pos (lt_of_le_of_ne ha₀ (Ne.symm hne))).2.symm)
  have hpre_a₀ : ∀ θ ∈ Icc (0 : ℝ) 1, h a₀ < h θ ↔ θ ∈ Ioo a₀ b₁ := fun θ hθ01 ↦ by
    refine ⟨fun hlt ↦ ⟨?_, ?_⟩, fun ⟨ha₀_lt, hlt_b₁⟩ ↦ ?_⟩
    · by_contra hle; exact not_lt_of_ge (hmono.monotoneOn
        ⟨hθ01.1, (not_lt.mp hle).trans hp₀_mem.1.le⟩ ⟨ha₀, hp₀_mem.1.le⟩ (not_lt.mp hle)) hlt
    · by_contra hle; exact not_lt_of_ge (hhb₁ ▸ hanti.antitoneOn
        ⟨hp₀_mem.2.le.trans hb₁_mem.1.le, hb₁_mem.2⟩
        ⟨hp₀_mem.2.le.trans (hb₁_mem.1.le.trans (not_lt.mp hle)), hθ01.2⟩ (not_lt.mp hle)) hlt
    · rcases le_or_gt θ p₀ with hle | hgt
      · exact hmono ⟨ha₀, hp₀_mem.1.le⟩ ⟨hθ01.1, hle⟩ ha₀_lt
      · rw [← hhb₁]; exact hanti ⟨hgt.le, hlt_b₁.le.trans hb₁_mem.2⟩
          ⟨hp₀_mem.2.le.trans hb₁_mem.1.le, hb₁_mem.2⟩ hlt_b₁
  have hico_pos : ∀ r ∈ Ioo b₀ b₁, 0 < ν' (Ico b₀ r) := fun r hr ↦ calc
    0 < ν' (Ioo a₀ r) :=
        (Measure.mem_support_iff_forall b₀).mp hb₀_supp _ (isOpen_Ioo.mem_nhds ⟨hab₀, hr.1⟩)
    _ ≤ ν' (Ioo a₀ b₀ ∪ Ico b₀ r) := measure_mono fun θ hθ ↦
        (lt_or_ge θ b₀).imp (fun hlt ↦ ⟨hθ.1, hlt⟩) fun hge ↦ ⟨hge, hθ.2⟩
    _ ≤ ν' (Ioo a₀ b₀) + ν' (Ico b₀ r) := measure_union_le _ _
    _ = ν' (Ico b₀ r) := by rw [hgap, zero_add]
  let c : ℝ := g' p₀; have hc_eq : c = b₀ := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · let r : ℝ := (b₀ + b₁) / 2
      have hr : r ∈ Ioo b₀ b₁ :=
        ⟨by dsimp [r]; linarith [hb₁_mem.1], by dsimp [r]; linarith [hb₁_mem.1]⟩
      refine (hico_pos r hr).ne' (null_of_wSigned_pos (Or.inl rfl) hlint measurableSet_Ioi
        measurableSet_Ico (fun θ hθ ↦ (hpre_a₀ θ ⟨hb₀_pos.le.trans hθ.1,
          hθ.2.le.trans (hr.2.le.trans hb₁_mem.2)⟩).mpr ⟨hab₀.trans_le hθ.1, hθ.2.trans hr.2⟩)
        (fun θ hθ ↦ ⟨⟨hb₀_pos.trans_le hθ.1, hθ.2.trans_le (hr.2.le.trans hb₁_mem.2)⟩,
          by have := hlt.trans_le hθ.1; linarith⟩) ?_)
      filter_upwards [ae_restrict_of_ae (ae_notMem_set hgap),
        ae_restrict_mem (hh_cont.measurable measurableSet_Ioi)] with θ hθ_ngap hθB hθ01
      have hb₀_le : b₀ ≤ θ := by
        by_contra hlt_b₀; exact hθ_ngap ⟨((hpre_a₀ θ hθ01).mp hθB).1, not_le.mp hlt_b₀⟩
      linarith
    · have hm_gt : b₀ < min b₁ c := lt_min hb₁_mem.1 hgt; let r : ℝ := (b₀ + min b₁ c) / 2
      have hr_lt_min : r < min b₁ c := by dsimp [r]; linarith [hm_gt]
      have hr : r ∈ Ioo b₀ b₁ :=
        ⟨by dsimp [r]; linarith [hm_gt], hr_lt_min.trans_le (min_le_left _ _)⟩
      have hr_lt_c : r < c := hr_lt_min.trans_le (min_le_right _ _)
      refine (hico_pos r hr).ne' (null_of_wSigned_pos (Or.inr rfl) hlint measurableSet_Ioi
        measurableSet_Ico
        (fun θ hθ ↦ hanti ⟨hp₀_mem.2.le.trans hθ.1, hθ.2.le.trans (hr.2.le.trans hb₁_mem.2)⟩
          ⟨hp₀_mem.2.le.trans hr.1.le, hr.2.le.trans hb₁_mem.2⟩ hθ.2)
        (fun θ hθ ↦ ⟨⟨hb₀_pos.trans_le hθ.1, hθ.2.trans_le (hr.2.le.trans hb₁_mem.2)⟩,
          by have := hθ.2.trans hr_lt_c; linarith⟩) ?_)
      filter_upwards [ae_restrict_mem (hh_cont.measurable measurableSet_Ioi)] with θ hθB hθ01
      have hθ_lt_r : θ < r := by
        by_contra hr_le; exact not_lt_of_ge (hanti.antitoneOn
          ⟨hp₀_mem.2.le.trans hr.1.le, hr.2.le.trans hb₁_mem.2⟩
          ⟨hp₀_mem.2.le.trans (hr.1.le.trans (not_lt.mp hr_le)), hθ01.2⟩ (not_lt.mp hr_le)) hθB
      linarith [hθ_lt_r.trans hr_lt_c]
  have hgc : g' ((a : ℝ) / b) = b₀ := hc_eq; have hb₀_b₁_zero : ν' (Ioo b₀ b₁) = 0 := by
    refine null_of_wSigned_pos (Or.inl rfl) hlint measurableSet_Ioi measurableSet_Ioo
      (fun θ hθ ↦ (hpre_a₀ θ ⟨hb₀_pos.le.trans hθ.1.le, hθ.2.le.trans hb₁_mem.2⟩).mpr
        ⟨hab₀.trans hθ.1, hθ.2⟩)
      (fun θ hθ ↦ ⟨⟨hb₀_pos.trans hθ.1, hθ.2.trans_le hb₁_mem.2⟩,
        by rw [hgc]; linarith [hθ.1]⟩) ?_
    filter_upwards [ae_restrict_of_ae (ae_notMem_set hgap),
      ae_restrict_mem (hh_cont.measurable measurableSet_Ioi)] with θ hθ_ngap hθB hθ01
    have hb₀_le : b₀ ≤ θ := by
      by_contra hlt_b₀; exact hθ_ngap ⟨((hpre_a₀ θ hθ01).mp hθB).1, not_le.mp hlt_b₀⟩
    rw [hgc]; linarith
  have hb₀_atom : 0 < ν' {b₀} := calc
    0 < ν' (Ioo a₀ b₁) := (Measure.mem_support_iff_forall b₀).mp hb₀_supp _
        (isOpen_Ioo.mem_nhds ⟨hab₀, hb₁_mem.1⟩)
    _ ≤ ν' (Ioo a₀ b₀ ∪ ({b₀} ∪ Ioo b₀ b₁)) := measure_mono fun θ hθ ↦ by
        rcases lt_trichotomy θ b₀ with hlt | rfl | hgt
        · exact Or.inl ⟨hθ.1, hlt⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hgt, hθ.2⟩)
    _ ≤ ν' (Ioo a₀ b₀) + (ν' {b₀} + ν' (Ioo b₀ b₁)) :=
        (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ = ν' {b₀} := by rw [hgap, hb₀_b₁_zero, zero_add, add_zero]
  exact ⟨hc_eq, hb₀_atom, b₁, hb₁_mem, hb₁_zero, hb₁_pos, hb₀_b₁_zero⟩

include hα hβ hsupp hmom in
private lemma not_gap_right_endpoint_singleton (hnotdirac : ¬ ∃ θ : ℝ, ν = Measure.dirac θ)
    {b₀ : ℝ} (hb₀ : b₀ ∈ Ioo (0 : ℝ) 1) (hb₀_atom : 0 < ν {b₀})
    (honly : ν.support ∩ Ioo 0 1 = {b₀}) : False := by
  have hS_sub : ν.support ⊆ {0, b₀, 1} := fun θ hθ ↦ by
    have hθ01 := Measure.support_subset_of_isClosed isClosed_Icc hsupp hθ
    rcases eq_or_lt_of_le hθ01.1 with rfl | hpos
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hθ01.2 with rfl | hlt
      · exact Or.inr (Or.inr rfl)
      · have hmem : θ ∈ ν.support ∩ Ioo 0 1 := ⟨hθ, hpos, hlt⟩
        rw [honly] at hmem; exact Or.inr (Or.inl hmem)
  have hcompl_zero : ν ({0, b₀, 1}ᶜ) = 0 := measure_mono_null
    (show ({0, b₀, 1}ᶜ : Set ℝ) ⊆ (ν.support)ᶜ from fun _ hθ hmem ↦ hθ (hS_sub hmem))
    Measure.measure_compl_support
  have hint_three : ∀ f : ℝ → ℝ,
      ∫ θ : ℝ, f θ ∂ν = ν.real {0} * f 0 + ν.real {b₀} * f b₀ + ν.real {1} * f 1 := fun f ↦ by
    conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl_zero)]
    have hfin : ∀ x : ℝ, IntegrableOn f {x} ν := fun x ↦
      (integrableOn_const (C := f x) (hs := (measure_lt_top ν _).ne)).congr_fun
        (fun y (hy : y ∈ ({x} : Set ℝ)) ↦ by rw [mem_singleton_iff.mp hy])
        (measurableSet_singleton x)
    rw [show ({0, b₀, 1} : Set ℝ) = {0} ∪ {b₀, 1} from rfl, setIntegral_union (by simp
        [disjoint_singleton_left, hb₀.1.ne, zero_ne_one]) (by measurability) (hfin 0)
        (by rw [← union_singleton, union_comm]; exact (hfin b₀).union (hfin 1)),
      show ({b₀, 1} : Set ℝ) = {b₀} ∪ {1} from rfl, setIntegral_union (by simp
        [disjoint_singleton_left, hb₀.2.ne]) (measurableSet_singleton 1) (hfin b₀) (hfin 1)]
    simp only [integral_singleton, smul_eq_mul, add_assoc]
  obtain ⟨u, w, d, hu, hw, hd, hα_eq, hβ_eq⟩ := rat_decompose_pos hα hβ
  have hb₀_real_pos : 0 < ν.real {b₀} := ENNReal.toReal_pos hb₀_atom.ne' (measure_ne_top _ _)
  have hg_at : ∀ k₀ a b : ℕ, k₀ ≤ 1 → 1 ≤ a → a + 1 ≤ b →
      ((α : ℝ) + (k₀ + a : ℕ)) / ((α : ℝ) + (β : ℝ) + (1 + b : ℕ)) = (a : ℝ) / b →
      g ((a : ℝ) / b) = b₀ := fun k₀ a b hk₀ ha hab hr₁ ↦ by
    have hm1 := hmom (1 + b) (k₀ + a) (by omega); rw [hint_three, hr₁] at hm1
    simp only [zero_pow (by omega : k₀ + a ≠ 0), mul_zero, sub_self,
      zero_pow (by omega : 1 + b - (k₀ + a) ≠ 0), add_zero] at hm1
    have hpow : 0 < b₀ ^ (k₀ + a) * (1 - b₀) ^ (1 + b - (k₀ + a)) :=
      mul_pos (pow_pos hb₀.1 _) (pow_pos (sub_pos.mpr hb₀.2) _)
    rcases mul_eq_zero.mp (by linarith : ν.real {b₀} * (b₀ - g ((a : ℝ) / b)) *
        (b₀ ^ (k₀ + a) * (1 - b₀) ^ (1 + b - (k₀ + a))) = 0) with hleft | hpow0
    · exact (mul_eq_zero.mp hleft).elim (fun hν0 ↦ (hb₀_real_pos.ne' hν0).elim) fun h ↦ by linarith
    · exact (hpow.ne' hpow0).elim
  have hrat_base : ∀ (k₀ j : ℕ), ((α : ℝ) + (k₀ + j * (u + k₀ * d) : ℕ)) /
      ((α : ℝ) + (β : ℝ) + (1 + j * (u + w + d) : ℕ)) =
      ((u + k₀ * d : ℕ) : ℝ) / ((u + w + d : ℕ) : ℝ) := fun k₀ j ↦ by
    rw [hα_eq, hβ_eq]; have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have : ((u + w + d : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; ring
  have hν0_zero : ν.real {0} = 0 := by
    have hm0 := hmom 1 0 (Nat.zero_le 1); rw [hint_three, Nat.cast_zero, Nat.cast_one,
      show ((α : ℝ) + 0) / ((α : ℝ) + (β : ℝ) + 1) = (u : ℝ) / (u + w + d : ℕ) by
        simpa using hrat_base 0 0, hg_at 0 u (u + w + d) (Nat.zero_le 1) hu (by omega)
        (by simpa using hrat_base 0 1)] at hm0
    simp only [pow_zero, mul_one, Nat.sub_zero, pow_one, sub_self, mul_zero, zero_sub] at hm0
    exact (mul_eq_zero.mp (by linarith : ν.real {0} * -b₀ = 0)).resolve_right
      (neg_ne_zero.mpr hb₀.1.ne')
  have hν1_zero : ν.real {1} = 0 := by
    have hm0 := hmom 1 1 le_rfl; rw [hint_three, Nat.cast_one,
      show ((α : ℝ) + 1) / ((α : ℝ) + (β : ℝ) + 1) = ((u + d : ℕ) : ℝ) / (u + w + d : ℕ) by
        simpa [Nat.one_mul] using hrat_base 1 0, hg_at 1 (u + d) (u + w + d) le_rfl (by omega)
        (by omega) (by simpa [Nat.one_mul] using hrat_base 1 1)] at hm0
    simp only [pow_one, mul_zero, Nat.sub_self, pow_zero, mul_one, sub_self] at hm0
    exact (mul_eq_zero.mp (by linarith : ν.real {1} * (1 - b₀) = 0)).resolve_right
      (sub_pos.mpr hb₀.2).ne'
  have huniv := hint_three (fun _ ↦ 1); rw [integral_const, probReal_univ, one_smul, hν0_zero,
    hν1_zero] at huniv
  have hνb_one : ν {b₀} = 1 := (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    ENNReal.one_ne_top).mp (by rw [← measureReal_def, ENNReal.toReal_one]; linarith)
  refine hnotdirac ⟨b₀, Measure.ext fun s hs ↦ ?_⟩; rw [Measure.dirac_apply' _ hs]
  by_cases hb₀s : b₀ ∈ s
  · rw [indicator_of_mem hb₀s, Pi.one_apply]
    exact le_antisymm ((measure_mono (subset_univ s)).trans_eq measure_univ)
      (hνb_one ▸ measure_mono (singleton_subset_iff.mpr hb₀s))
  · rw [indicator_of_notMem hb₀s]; exact measure_mono_null (fun θ hθs ↦ show θ ∈ ({b₀}ᶜ : Set ℝ)
      from fun hθ_eq ↦ hb₀s (hθ_eq ▸ hθs))
      ((prob_compl_eq_zero_iff (measurableSet_singleton b₀)).mpr hνb_one)

include hα hβ hsupp hmom in
private lemma not_gap_right_endpoint_both
    {a₀ b₀ b₁ a_star b_star : ℝ} (ha₀ : 0 ≤ a₀) (hab₀ : a₀ < b₀) (hb₀ : b₀ < 1)
    (hb₀_supp : b₀ ∈ ν.support) (hgap : ν (Ioo a₀ b₀) = 0) (hb₁_mem : b₁ ∈ Ioc b₀ 1)
    (ha_star_supp : a_star ∈ ν.support) (ha_star_Ioo : a_star ∈ Ioo 0 1)
    (ha_star_le : a_star ≤ a₀) (h_a_star_b₀_zero : ν (Ioo a_star b₀) = 0)
    (hb_star_supp : b_star ∈ ν.support) (hb_star_Ioo : b_star ∈ Ioo 0 1)
    (hb₁_le_b_star : b₁ ≤ b_star) (h_b₀_b_star_zero : ν (Ioo b₀ b_star) = 0)
    {δ₁ : ℝ} (hδ₁_pos : 0 < δ₁) (ha₀_le_δ₁ : a₀ ≤ b₀ - δ₁)
    (hgood₁ : ∀ p₀ ∈ Ioo (b₀ - δ₁) b₀, a₀ = 0 ∨ (0 < a₀ ∧ p₀ * Real.log a₀ +
      (1 - p₀) * Real.log (1 - a₀) < p₀ * Real.log b₀ + (1 - p₀) * Real.log (1 - b₀))) : False := by
  have hb₀_pos : 0 < b₀ := ha₀.trans_lt hab₀; have h_log_eq_of_mem : ∀ (n k : ℕ), k ≤ n →
      ((α : ℝ) + k) / ((α : ℝ) + (β : ℝ) + n) ∈ Ioo (b₀ - δ₁) b₀ →
      let p := ((α : ℝ) + k) / ((α : ℝ) + (β : ℝ) + n)
      p * Real.log a_star + (1 - p) * Real.log (1 - a_star) =
        p * Real.log b_star + (1 - p) * Real.log (1 - b_star) := by
    intro n k hk hp_mem p
    obtain ⟨a, b, ha, hab, hp_eq, hlint⟩ := lintegral_weighted_pos_eq_neg hα hβ hsupp hmom n k hk
    have hp_mem' : (a : ℝ) / b ∈ Ioo (b₀ - δ₁) b₀ := hp_eq ▸ hp_mem
    have hp_gap : (a : ℝ) / b ∈ Ioo a₀ b₀ := ⟨ha₀_le_δ₁.trans_lt hp_mem'.1, hp_mem'.2⟩
    obtain ⟨hg_eq, _, _, _, _, _, _⟩ := gap_right_endpoint_properties ha hab hlint ha₀ hab₀ hb₀
      hb₀_supp hgap hp_gap (hp_eq ▸ hgood₁ _ hp_mem)
    let h' : ℝ → ℝ := fun θ ↦ θ ^ a * (1 - θ) ^ (b - a)
    have hh'_cont : Continuous h' := by fun_prop
    have hmono' := strictMonoOn_pow_mul_one_sub_pow ha hab
    have hanti' := strictAntiOn_pow_mul_one_sub_pow ha hab
    have ha_star_lt_p : a_star < (a : ℝ) / b := ha_star_le.trans_lt hp_gap.1
    have hp_lt_b_star : (a : ℝ) / b < b_star := hp_gap.2.trans (hb₁_mem.1.trans_le hb₁_le_b_star)
    have hh_eq : h' a_star = h' b_star := by
      by_contra hne_h; rcases lt_or_gt_of_ne hne_h with hlt_h | hgt_h
      · let V : Set ℝ := Ioo b₀ 1 ∩ h' ⁻¹' Ioi (h' a_star)
        have hV_open : IsOpen V := isOpen_Ioo.inter (isOpen_Ioi.preimage hh'_cont)
        refine ((Measure.mem_support_iff_forall b_star).mp hb_star_supp V (hV_open.mem_nhds
          ⟨⟨hb₁_mem.1.trans_le hb₁_le_b_star, hb_star_Ioo.2⟩, hlt_h⟩)).ne'
          (null_of_wSigned_pos (Or.inl rfl) hlint measurableSet_Ioi hV_open.measurableSet
          inter_subset_right (fun θ ⟨hθb1, _⟩ ↦
            ⟨⟨hb₀_pos.trans hθb1.1, hθb1.2⟩, by rw [hg_eq]; linarith [hθb1.1]⟩) ?_)
        filter_upwards [ae_restrict_of_ae (ae_notMem_set h_a_star_b₀_zero),
          ae_restrict_mem (hh'_cont.measurable measurableSet_Ioi)] with θ hng1 hθB hθ01
        have ha_lt_θ : a_star < θ := by
          by_contra hle; exact not_lt_of_ge (hmono'.monotoneOn
            ⟨hθ01.1, (not_lt.mp hle).trans ha_star_lt_p.le⟩
            ⟨ha_star_Ioo.1.le, ha_star_lt_p.le⟩ (not_lt.mp hle)) hθB
        have hb₀_le : b₀ ≤ θ := by by_contra hlt_b₀; exact hng1 ⟨ha_lt_θ, not_le.mp hlt_b₀⟩
        rw [hg_eq]; linarith
      · let V : Set ℝ := Ioo 0 b₀ ∩ h' ⁻¹' Ioi (h' b_star)
        have hV_open : IsOpen V := isOpen_Ioo.inter (isOpen_Ioi.preimage hh'_cont)
        refine ((Measure.mem_support_iff_forall a_star).mp ha_star_supp V (hV_open.mem_nhds
          ⟨⟨ha_star_Ioo.1, ha_star_le.trans_lt hab₀⟩, hgt_h⟩)).ne'
          (null_of_wSigned_pos (Or.inr rfl) hlint measurableSet_Ioi hV_open.measurableSet
          inter_subset_right (fun θ ⟨hθ0b, _⟩ ↦
            ⟨⟨hθ0b.1, hθ0b.2.trans hb₀⟩, by rw [hg_eq]; linarith [hθ0b.2]⟩) ?_)
        filter_upwards [ae_restrict_of_ae (ae_notMem_set h_b₀_b_star_zero),
          ae_restrict_mem (hh'_cont.measurable measurableSet_Ioi)] with θ hng2 hθB hθ01
        have hθ_lt_b_star : θ < b_star := by
          by_contra hle; exact not_lt_of_ge (hanti'.antitoneOn ⟨hp_lt_b_star.le, hb_star_Ioo.2.le⟩
            ⟨hp_lt_b_star.le.trans (not_lt.mp hle), hθ01.2⟩ (not_lt.mp hle)) hθB
        have hθ_le : θ ≤ b₀ := by by_contra hlt_b₀; exact hng2 ⟨not_le.mp hlt_b₀, hθ_lt_b_star⟩
        rw [hg_eq]; linarith
    have hlog_eq := congrArg Real.log hh_eq
    rw [log_pow_mul_one_sub_pow (by omega) (by omega) ha_star_Ioo,
      log_pow_mul_one_sub_pow (by omega) (by omega) hb_star_Ioo] at hlog_eq
    have hdiv := mul_left_cancel₀ (Nat.cast_pos.mpr (by omega : 0 < b)).ne' hlog_eq
    rwa [← hp_eq] at hdiv
  have hlow_pos : 0 ≤ max 0 (b₀ - δ₁) := le_max_left _ _
  have hlow_lt : max 0 (b₀ - δ₁) < b₀ := max_lt hb₀_pos (by linarith)
  obtain ⟨n_a, k_a, hk_a, hp_a_mem⟩ := dense_polyaRatio hα hβ hlow_pos hlow_lt hb₀.le
  obtain ⟨n_b, k_b, hk_b, hp_b_mem⟩ :=
    dense_polyaRatio hα hβ (hlow_pos.trans hp_a_mem.1.le) hp_a_mem.2 hb₀.le
  exact two_point_log_ne ha_star_Ioo hb_star_Ioo
    ((ha_star_le.trans_lt hab₀).trans (hb₁_mem.1.trans_le hb₁_le_b_star)) hp_b_mem.1
    (h_log_eq_of_mem n_a k_a hk_a ⟨(le_max_right 0 (b₀ - δ₁)).trans_lt hp_a_mem.1, hp_a_mem.2⟩)
    (h_log_eq_of_mem n_b k_b hk_b
      ⟨(le_max_right 0 (b₀ - δ₁)).trans_lt (hp_a_mem.1.trans hp_b_mem.1), hp_b_mem.2⟩)

include hα hβ hsupp hmom in
private lemma not_gap_right_endpoint (hnotdirac : ¬ ∃ θ : ℝ, ν = Measure.dirac θ)
    {a₀ b₀ : ℝ} (ha₀ : 0 ≤ a₀) (hab₀ : a₀ < b₀) (hb₀ : b₀ < 1)
    (hb₀_supp : b₀ ∈ ν.support) (hgap : ν (Ioo a₀ b₀) = 0) : False := by
  have hb₀_pos : 0 < b₀ := ha₀.trans_lt hab₀; have hK_gap : ν.support ∩ Ioo a₀ b₀ = ∅ := by
    ext θ; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    exact fun h1 h2 ↦ ((Measure.mem_support_iff_forall θ).mp h1 _ (isOpen_Ioo.mem_nhds h2)).ne' hgap
  have hδ₁_ex : ∃ δ₁ > 0, a₀ ≤ b₀ - δ₁ ∧ ∀ p₀ ∈ Ioo (b₀ - δ₁) b₀, a₀ = 0 ∨ (0 < a₀ ∧
      p₀ * Real.log a₀ + (1 - p₀) * Real.log (1 - a₀) <
        p₀ * Real.log b₀ + (1 - p₀) * Real.log (1 - b₀)) := by
    by_cases ha₀_zero : a₀ = 0
    · exact ⟨b₀ - a₀, sub_pos.mpr hab₀, by linarith, fun _ _ ↦ Or.inl ha₀_zero⟩
    · have ha₀_pos : 0 < a₀ := lt_of_le_of_ne ha₀ (Ne.symm ha₀_zero)
      let Φ : ℝ → ℝ := fun p ↦ (p * Real.log b₀ + (1 - p) * Real.log (1 - b₀)) -
        (p * Real.log a₀ + (1 - p) * Real.log (1 - a₀))
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp
        (by fun_prop : Continuous Φ).continuousAt (Φ b₀)
        (sub_pos.mpr (log_kl_lt_zero ⟨ha₀_pos, hab₀.trans hb₀⟩ ⟨hb₀_pos, hb₀⟩ hab₀.ne))
      refine ⟨min (b₀ - a₀) δ, lt_min (sub_pos.mpr hab₀) hδ_pos,
        by linarith [min_le_left (b₀ - a₀) δ], fun p₀ hp₀ ↦ Or.inr ⟨ha₀_pos, ?_⟩⟩
      have hΦ_p₀ := hδ_ball (show dist p₀ b₀ < δ by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hp₀.2)]
        linarith [hp₀.1, min_le_right (b₀ - a₀) δ])
      rw [Real.dist_eq] at hΦ_p₀; linarith [(abs_lt.mp hΦ_p₀).1]
  obtain ⟨δ₁, hδ₁_pos, ha₀_le_δ₁, hgood₁⟩ := hδ₁_ex
  obtain ⟨n₁, k₁, hk₁, hp₁_mem⟩ := dense_polyaRatio hα hβ (ha₀.trans ha₀_le_δ₁) (by linarith) hb₀.le
  obtain ⟨a₁, b_deg₁, ha₁, hab₁, hp₁_eq, hlint₁⟩ :=
    lintegral_weighted_pos_eq_neg hα hβ hsupp hmom n₁ k₁ hk₁
  have hp₁_mem' : (a₁ : ℝ) / b_deg₁ ∈ Ioo (b₀ - δ₁) b₀ := hp₁_eq ▸ hp₁_mem
  have hp₁_gap : (a₁ : ℝ) / b_deg₁ ∈ Ioo a₀ b₀ := ⟨ha₀_le_δ₁.trans_lt hp₁_mem'.1, hp₁_mem'.2⟩
  obtain ⟨hg₁_eq, hb₀_atom, b₁, hb₁_mem, hb₁_zero, _, hb₀_b₁_zero⟩ :=
    gap_right_endpoint_properties ha₁ hab₁ hlint₁ ha₀ hab₀ hb₀ hb₀_supp hgap hp₁_gap
      (hgood₁ _ hp₁_mem')
  let K' : Set ℝ := (ν.support ∩ Ioo 0 1) \ {b₀}; by_cases hK'_empty : K' = ∅
  · refine not_gap_right_endpoint_singleton hα hβ hsupp hmom hnotdirac ⟨hb₀_pos, hb₀⟩ hb₀_atom ?_
    ext θ; refine ⟨fun hθ ↦ by_contra fun hne ↦ by
      have : θ ∈ K' := ⟨hθ, hne⟩; rw [hK'_empty] at this; exact this,
      fun h ↦ h ▸ ⟨hb₀_supp, hb₀_pos, hb₀⟩⟩
  obtain ⟨y_any, hy_any⟩ := nonempty_iff_ne_empty.mpr hK'_empty; have : 0 < a₀ := by
    by_contra ha₀_not_pos; have ha₀_zero : a₀ = 0 := le_antisymm (not_lt.mp ha₀_not_pos) ha₀
    rw [hb₁_zero ha₀_zero] at hb₀_b₁_zero; rw [ha₀_zero] at hgap
    rcases lt_trichotomy y_any b₀ with hlt | rfl | hgt
    · exact ((Measure.mem_support_iff_forall y_any).mp hy_any.1.1 _
        (isOpen_Ioo.mem_nhds ⟨hy_any.1.2.1, hlt⟩)).ne' hgap
    · exact hy_any.2 rfl
    · exact ((Measure.mem_support_iff_forall y_any).mp hy_any.1.1 _
        (isOpen_Ioo.mem_nhds ⟨hgt, hy_any.1.2.2⟩)).ne' hb₀_b₁_zero
  have hK'_split : ∀ θ ∈ K', θ ∈ Ioc 0 a₀ ∨ θ ∈ Ici b₁ := fun θ hθ ↦ by
    rcases lt_trichotomy θ b₀ with hlt | rfl | hgt
    · refine Or.inl ⟨hθ.1.2.1, by_contra fun hlt_a₀ ↦ ?_⟩
      have hmem : θ ∈ ν.support ∩ Ioo a₀ b₀ := ⟨hθ.1.1, not_le.mp hlt_a₀, hlt⟩
      rw [hK_gap] at hmem; exact hmem
    · exact (hθ.2 rfl).elim
    · exact Or.inr (by_contra fun hlt_b₁ ↦ ((Measure.mem_support_iff_forall θ).mp hθ.1.1 _
        (isOpen_Ioo.mem_nhds ⟨hgt, not_le.mp hlt_b₁⟩)).ne' hb₀_b₁_zero)
  have hh₁_cont : Continuous (fun θ : ℝ ↦ θ ^ a₁ * (1 - θ) ^ (b_deg₁ - a₁)) := by fun_prop
  by_cases hleft_empty : (K' ∩ Ioc 0 a₀).Nonempty
  swap
  · have hgap0 : ν (Ioo 0 b₀) = 0 := measure_mono_null (show Ioo 0 b₀ ⊆ (ν.support)ᶜ from
      fun θ hθ hmem ↦ (hK'_split θ ⟨⟨hmem, hθ.1, hθ.2.trans hb₀⟩, hθ.2.ne⟩).elim
        (fun hL ↦ hleft_empty ⟨θ, ⟨⟨hmem, hθ.1, hθ.2.trans hb₀⟩, hθ.2.ne⟩, hL⟩)
        (fun hR ↦ (hθ.2.trans hb₁_mem.1).not_ge hR)) Measure.measure_compl_support
    obtain ⟨z₀, hz₀⟩ : (K' ∩ Ici b₁).Nonempty := (hK'_split y_any hy_any).elim
      (fun hL ↦ (hleft_empty ⟨y_any, hy_any, hL⟩).elim) fun hR ↦ ⟨y_any, hy_any, hR⟩
    refine ((Measure.mem_support_iff_forall z₀).mp hz₀.1.1.1 _
      (isOpen_Ioo.mem_nhds ⟨hb₁_mem.1.trans_le hz₀.2, hz₀.1.1.2.2⟩)).ne'
      (null_of_wSigned_pos (Or.inl rfl) hlint₁ measurableSet_Ioi measurableSet_Ioo
      (fun θ hθ ↦ h_kernel_pos_Ioo ⟨hb₀_pos.trans hθ.1, hθ.2⟩)
      (fun θ hθ ↦ ⟨⟨hb₀_pos.trans hθ.1, hθ.2⟩, by rw [hg₁_eq]; linarith [hθ.1]⟩) ?_)
    filter_upwards [ae_restrict_of_ae (ae_notMem_set hgap0),
      ae_restrict_mem (hh₁_cont.measurable measurableSet_Ioi)] with θ hng hθB hθ01
    have hθ_pos : 0 < θ := lt_of_le_of_ne hθ01.1 fun heq ↦
      (h_kernel_eq_zero_endpoints ha₁ hab₁).1.not_gt (heq ▸ hθB)
    have hb₀_le : b₀ ≤ θ := by by_contra hlt_b₀; exact hng ⟨hθ_pos, not_le.mp hlt_b₀⟩
    rw [hg₁_eq]; linarith
  by_cases hright_empty : (K' ∩ Ici b₁).Nonempty
  swap
  · have hgap1 : ν (Ioo b₀ 1) = 0 := measure_mono_null (show Ioo b₀ 1 ⊆ (ν.support)ᶜ from
      fun θ hθ hmem ↦ (hK'_split θ ⟨⟨hmem, hb₀_pos.trans hθ.1, hθ.2⟩, hθ.1.ne'⟩).elim
        (fun hL ↦ (hab₀.trans hθ.1).not_ge hL.2)
        (fun hR ↦ hright_empty ⟨θ, ⟨⟨hmem, hb₀_pos.trans hθ.1, hθ.2⟩, hθ.1.ne'⟩, hR⟩))
      Measure.measure_compl_support
    obtain ⟨y₀, hy₀⟩ := hleft_empty; refine ((Measure.mem_support_iff_forall y₀).mp hy₀.1.1.1 _
      (isOpen_Ioo.mem_nhds ⟨hy₀.2.1, hy₀.2.2.trans_lt hab₀⟩)).ne'
      (null_of_wSigned_pos (Or.inr rfl) hlint₁ measurableSet_Ioi measurableSet_Ioo
      (fun θ hθ ↦ h_kernel_pos_Ioo ⟨hθ.1, hθ.2.trans hb₀⟩)
      (fun θ hθ ↦ ⟨⟨hθ.1, hθ.2.trans hb₀⟩, by rw [hg₁_eq]; linarith [hθ.2]⟩) ?_)
    filter_upwards [ae_restrict_of_ae (ae_notMem_set hgap1),
      ae_restrict_mem (hh₁_cont.measurable measurableSet_Ioi)] with θ hng hθB hθ01
    have hθ_lt_one : θ < 1 := lt_of_le_of_ne hθ01.2 fun heq ↦
      (h_kernel_eq_zero_endpoints ha₁ hab₁).2.not_gt (heq ▸ hθB)
    have hθ_le : θ ≤ b₀ := by by_contra hlt_b₀; exact hng ⟨not_le.mp hlt_b₀, hθ_lt_one⟩
    rw [hg₁_eq]; linarith
  obtain ⟨y₀, hy₀⟩ := hleft_empty; obtain ⟨z₀, hz₀⟩ := hright_empty
  let Lset : Set ℝ := ν.support ∩ Icc y₀ a₀; have hL_bdd : BddAbove Lset := ⟨a₀, fun _ h ↦ h.2.2⟩
  let a_star : ℝ := sSup Lset; have ha_star_mem : a_star ∈ Lset :=
    (Measure.isClosed_support.inter isClosed_Icc).csSup_mem ⟨y₀, hy₀.1.1.1, le_rfl, hy₀.2.2⟩ hL_bdd
  let Rset : Set ℝ := ν.support ∩ Icc b₁ z₀; have hR_bdd : BddBelow Rset := ⟨b₁, fun _ h ↦ h.2.1⟩
  let b_star : ℝ := sInf Rset; have hb_star_mem : b_star ∈ Rset :=
    (Measure.isClosed_support.inter isClosed_Icc).csInf_mem ⟨z₀, hz₀.1.1.1, hz₀.2, le_rfl⟩ hR_bdd
  exact not_gap_right_endpoint_both hα hβ hsupp hmom ha₀ hab₀ hb₀ hb₀_supp hgap hb₁_mem
    ha_star_mem.1 ⟨hy₀.2.1.trans_le ha_star_mem.2.1, ha_star_mem.2.2.trans_lt (hab₀.trans hb₀)⟩
    ha_star_mem.2.2 (measure_mono_null (show Ioo a_star b₀ ⊆ (ν.support)ᶜ from fun θ hθ hmem ↦
      (le_or_gt θ a₀).elim (fun hle ↦ hθ.1.not_ge (le_csSup hL_bdd
        ⟨hmem, ha_star_mem.2.1.trans hθ.1.le, hle⟩)) (fun hgt ↦ by
        have hmem' : θ ∈ ν.support ∩ Ioo a₀ b₀ := ⟨hmem, hgt, hθ.2⟩; rw [hK_gap] at hmem'
        exact hmem')) Measure.measure_compl_support)
    hb_star_mem.1 ⟨hb₀_pos.trans (hb₁_mem.1.trans_le hb_star_mem.2.1),
      hb_star_mem.2.2.trans_lt hz₀.1.1.2.2⟩ hb_star_mem.2.1
    (measure_mono_null (show Ioo b₀ b_star ⊆ (ν.support)ᶜ from fun θ hθ hmem ↦
      (lt_or_ge θ b₁).elim (fun hlt ↦ ((Measure.mem_support_iff_forall θ).mp hmem _
        (isOpen_Ioo.mem_nhds ⟨hθ.1, hlt⟩)).ne' hb₀_b₁_zero) (fun hge ↦ hθ.2.not_ge
        (csInf_le hR_bdd ⟨hmem, hge, hθ.2.le.trans hb_star_mem.2.2⟩)))
      Measure.measure_compl_support) hδ₁_pos ha₀_le_δ₁ hgood₁

include hα hβ hsupp hmom in
private lemma Ioo_subset_support_of_moments
    (hnotdirac : ¬ ∃ θ : ℝ, ν = Measure.dirac θ) (hIoo_ne : ν (Ioo (0 : ℝ) 1) ≠ 0) :
    Ioo (0 : ℝ) 1 ⊆ ν.support := by
  intro x hx; by_contra hx_supp; have hK_ne : (ν.support ∩ Ioo 0 1).Nonempty := by
    by_contra h_empty; rw [not_nonempty_iff_eq_empty] at h_empty
    exact hIoo_ne (measure_mono_null (show Ioo (0 : ℝ) 1 ⊆ (ν.support)ᶜ from fun θ hθ hmem ↦
      by have : θ ∈ ν.support ∩ Ioo 0 1 := ⟨hmem, hθ⟩; rw [h_empty] at this; exact this)
      Measure.measure_compl_support)
  let K₀ : Set ℝ := ν.support ∪ {0, 1}; have hK₀_closed : IsClosed K₀ :=
    Measure.isClosed_support.union (isClosed_singleton.union isClosed_singleton)
  have hx_not_K₀ : x ∉ K₀ := fun hmem ↦ hmem.elim hx_supp fun h ↦ h.elim hx.1.ne' hx.2.ne
  let Lset : Set ℝ := K₀ ∩ Iic x; let Rset : Set ℝ := K₀ ∩ Ici x
  have hL_bdd : BddAbove Lset := ⟨x, fun _ hθ ↦ hθ.2⟩
  have hR_bdd : BddBelow Rset := ⟨x, fun _ hθ ↦ hθ.2⟩
  let a₀ : ℝ := sSup Lset; let b₀ : ℝ := sInf Rset; have ha₀_mem : a₀ ∈ Lset :=
    (hK₀_closed.inter isClosed_Iic).csSup_mem ⟨0, Or.inr (Or.inl rfl), hx.1.le⟩ hL_bdd
  have hb₀_mem : b₀ ∈ Rset :=
    (hK₀_closed.inter isClosed_Ici).csInf_mem ⟨1, Or.inr (Or.inr rfl), hx.2.le⟩ hR_bdd
  have ha₀_ge : 0 ≤ a₀ := le_csSup hL_bdd ⟨Or.inr (Or.inl rfl), hx.1.le⟩
  have hb₀_le : b₀ ≤ 1 := csInf_le hR_bdd ⟨Or.inr (Or.inr rfl), hx.2.le⟩
  have ha₀_lt_x : a₀ < x := lt_of_le_of_ne ha₀_mem.2 fun heq ↦ hx_not_K₀ (heq ▸ ha₀_mem.1)
  have hx_lt_b₀ : x < b₀ := lt_of_le_of_ne hb₀_mem.2 fun heq ↦ hx_not_K₀ (heq.symm ▸ hb₀_mem.1)
  have hgap : ν (Ioo a₀ b₀) = 0 := measure_mono_null (show Ioo a₀ b₀ ⊆ (ν.support)ᶜ from
    fun θ hθ hmem ↦ (le_or_gt θ x).elim
      (fun hle ↦ hθ.1.not_ge (le_csSup hL_bdd ⟨Or.inl hmem, hle⟩))
      (fun hgt ↦ hθ.2.not_ge (csInf_le hR_bdd ⟨Or.inl hmem, hgt.le⟩))) Measure.measure_compl_support
  obtain ⟨z, hz_supp, hz_Ioo⟩ := hK_ne
  have hz_not_gap : z ∉ Ioo a₀ b₀ := fun hz_gap ↦ (le_or_gt z x).elim
    (fun hle ↦ hz_gap.1.not_ge (le_csSup hL_bdd ⟨Or.inl hz_supp, hle⟩))
    (fun hgt ↦ hz_gap.2.not_ge (csInf_le hR_bdd ⟨Or.inl hz_supp, hgt.le⟩))
  have h_endpt : (a₀ ∈ ν.support ∧ a₀ ∈ Ioo 0 1) ∨ (b₀ ∈ ν.support ∧ b₀ ∈ Ioo 0 1) := by
    rcases not_and_or.mp hz_not_gap with hle | hge
    · have ha₀_Ioo : a₀ ∈ Ioo 0 1 := ⟨hz_Ioo.1.trans_le (not_lt.mp hle), ha₀_lt_x.trans hx.2⟩
      exact ha₀_mem.1.elim (fun h ↦ Or.inl ⟨h, ha₀_Ioo⟩)
        (fun h ↦ h.elim (fun h0 ↦ (ha₀_Ioo.1.ne' h0).elim) fun h1 ↦ (ha₀_Ioo.2.ne h1).elim)
    · have hb₀_Ioo : b₀ ∈ Ioo 0 1 := ⟨hx.1.trans hx_lt_b₀, (not_lt.mp hge).trans_lt hz_Ioo.2⟩
      exact hb₀_mem.1.elim (fun h ↦ Or.inr ⟨h, hb₀_Ioo⟩)
        (fun h ↦ h.elim (fun h0 ↦ (hb₀_Ioo.1.ne' h0).elim) fun h1 ↦ (hb₀_Ioo.2.ne h1).elim)
  rcases h_endpt with ⟨ha₀_supp, ha₀_Ioo⟩ | ⟨hb₀_supp, hb₀_Ioo⟩
  · let e : ℝ ≃ₜ ℝ := Homeomorph.subLeft 1; let ν' : Measure ℝ := ν.map e
    have hν'_supp : ν' (Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [Measure.map_apply e.continuous.measurable measurableSet_Icc.compl,
        show e ⁻¹' (Icc (0 : ℝ) 1)ᶜ = (Icc (0 : ℝ) 1)ᶜ from by ext θ; simp [e], hsupp]
    have hν'_notdirac : ¬ ∃ θ : ℝ, ν' = Measure.dirac θ := by
      rintro ⟨θ, hdir⟩; have h1 := congrArg (Measure.map e.symm) hdir
      rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
        show (e.symm ∘ e) = id from funext fun t ↦ e.symm_apply_apply t, Measure.map_id,
        Measure.map_dirac' e.symm.continuous.measurable] at h1; exact hnotdirac ⟨e.symm θ, h1⟩
    let g' : ℝ → ℝ := fun t ↦ 1 - g (1 - t); have hmom' : ∀ (n k : ℕ), k ≤ n →
        ∫ θ : ℝ, (θ - g' (((β : ℝ) + k) / ((β : ℝ) + (α : ℝ) + n))) *
          θ ^ k * (1 - θ) ^ (n - k) ∂ν' = 0 := fun n k hk ↦ by
      rw [integral_map e.continuous.measurable.aemeasurable (by fun_prop)]
      have h1_sub : 1 - (((β : ℝ) + k) / ((β : ℝ) + (α : ℝ) + n)) =
          ((α : ℝ) + (n - k : ℕ)) / ((α : ℝ) + (β : ℝ) + n) := by
        have hpos : (0 : ℝ) < (α : ℝ) + (β : ℝ) + n := by positivity
        rw [Nat.cast_sub hk]; field_simp [hpos.ne']; ring
      have hfun : (fun θ : ℝ ↦ (e θ - g' (((β : ℝ) + k) / ((β : ℝ) + (α : ℝ) + n))) *
            (e θ) ^ k * (1 - e θ) ^ (n - k)) =
          fun θ : ℝ ↦ -((θ - g (((α : ℝ) + (n - k : ℕ)) / ((α : ℝ) + (β : ℝ) + n))) *
            θ ^ (n - k) * (1 - θ) ^ (n - (n - k))) := by
        ext θ; simp only [e, Homeomorph.subLeft_apply, g', h1_sub, Nat.sub_sub_self hk]; ring
      rw [hfun, integral_neg, hmom n (n - k) (Nat.sub_le n k), neg_zero]
    exact not_gap_right_endpoint hβ hα hν'_supp hmom' hν'_notdirac (sub_nonneg.mpr hb₀_le)
      (sub_lt_sub_left (ha₀_lt_x.trans hx_lt_b₀) 1) (sub_lt_self 1 ha₀_Ioo.1)
      (by rw [Measure.support_map_homeomorph ν e]; exact ⟨a₀, ha₀_supp, rfl⟩)
      (by rw [Measure.map_apply e.continuous.measurable measurableSet_Ioo,
        show e ⁻¹' Ioo (1 - b₀) (1 - a₀) = Ioo a₀ b₀ from by ext θ; simp [e], hgap])
  · exact not_gap_right_endpoint hα hβ hsupp hmom hnotdirac ha₀_ge (ha₀_lt_x.trans hx_lt_b₀)
      hb₀_Ioo.2 hb₀_supp hgap

end GapAux

/-! ### 3. Binary Hill--Lane--Sudderth theorem -/

/-- **Hill--Lane--Sudderth characterization (binary case).** Let `α, β : ℚ` be strictly positive,
and let `Z : ℕ → Ω → Bool` be a measurable exchangeable process under a probability measure `P` that
is not mutually independent and assigns strictly positive probability to every finite Boolean
prefix. If there exists `g : ℝ → ℝ` such that for every `n : ℕ`, the conditional probability of
`Z n = true` given `(Z 0, …, Z (n - 1))` equals `g ((α + S_n) / (α + β + n))` almost surely
(where `S_n` is the prefix success count), then `g ((α + k) / (α + β + n)) = (α + k) / (α + β + n)`
for all `n, k : ℕ` with `k ≤ n`. -/
theorem hls_rational_bool {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) {Z : ℕ → Ω → Bool} (hZ : ∀ n, Measurable (Z n))
    (hExch : TauCeti.Probability.Exchangeable P Z) (hNotInd : ¬ iIndepFun Z P)
    (hPos : ∀ (n : ℕ) (w : Fin n → Bool), 0 < TauCeti.Probability.prefixLaw P Z n {w}) {g : ℝ → ℝ}
    (hPred : ∀ n : ℕ, P⟦Z n ⁻¹' {true} |
        MeasurableSpace.pi.comap (fun ω (i : Fin n) ↦ Z i.val ω)⟧ =ᵐ[P] fun ω ↦
      g (((α : ℝ) + (trueCount fun i : Fin n ↦ Z i.val ω : ℕ)) / ((α : ℝ) + (β : ℝ) + n))) :
    ∀ (n k : ℕ), k ≤ n →
      g (((α : ℝ) + k) / ((α : ℝ) + (β : ℝ) + n)) = ((α : ℝ) + k) / ((α : ℝ) + (β : ℝ) + n) := by
  let μ := TauCeti.hausdorffMeasure (binarySuccessMoment P Z)
  let ν := μ.map (Subtype.val : unitInterval → ℝ); have hμ_prob :=
    isProbabilityMeasure_hausdorffMeasure_binarySuccessMoment hExch fun m ↦ (hZ m).aemeasurable
  have hν_supp : ν (Icc (0 : ℝ) 1)ᶜ = 0 := map_unitInterval_Icc_compl
  have hν_notdirac : ¬ ∃ θ : ℝ, ν = Measure.dirac θ := by
    rintro ⟨θ, hdir⟩; have hθ01 : θ ∈ Icc (0 : ℝ) 1 := by
      by_contra hnot; have hval := congrArg (fun m : Measure ℝ ↦ m (Icc (0 : ℝ) 1)ᶜ) hdir
      rw [hν_supp, Measure.dirac_apply' _ measurableSet_Icc.compl,
        indicator_of_mem hnot, Pi.one_apply] at hval; exact zero_ne_one hval
    have hμ_dirac : μ = Measure.dirac ⟨θ, hθ01⟩ :=
      unitInterval.measurableEmbedding_coe.map_injective (by
        change ν = (Measure.dirac (⟨θ, hθ01⟩ : unitInterval)).map Subtype.val
        rw [hdir, Measure.map_dirac' continuous_subtype_val.measurable])
    exact hNotInd (iIndepFun_of_hausdorffMeasure_eq_dirac hZ hExch hμ_dirac)
  have hIoo_ne : ν (Ioo (0 : ℝ) 1) ≠ 0 := fun hzero ↦ by
    let w : Fin 2 → Bool := ![true, false]
    have hpos : 0 < (TauCeti.Probability.prefixLaw P Z 2).real {w} :=
      ENNReal.toReal_pos (hPos 2 w).ne' (measure_ne_top _ _)
    have hrep := prefixLaw_real_singleton_eq_integral_hausdorffMeasure hExch
      (fun m ↦ (hZ m).aemeasurable) 2 w
    rw [show trueCount w = 1 from by decide, show (2 - 1 : ℕ) = 1 from rfl,
      ← integral_map continuous_subtype_val.aemeasurable
        (by fun_prop : Continuous fun θ : ℝ ↦ θ ^ 1 * (1 - θ) ^ 1).aestronglyMeasurable] at hrep
    simp_rw [pow_one] at hrep; have hae_zero : (fun θ : ℝ ↦ θ * (1 - θ)) =ᵐ[ν] fun _ ↦ 0 := by
      filter_upwards [ae_iff.mpr hν_supp, ae_notMem_set hzero] with θ hθ01 hθ_not_Ioo
      exact (eq_or_lt_of_le hθ01.1).elim (fun h0 ↦ by simp [← h0]) fun hp ↦ by
        simp [le_antisymm hθ01.2 (not_lt.mp fun hlt ↦ hθ_not_Ioo ⟨hp, hlt⟩)]
    rw [integral_congr_ae hae_zero, integral_const, smul_eq_mul, mul_zero] at hrep
    exact hpos.ne' hrep
  have hmom := real_integral_sub_condExp_eq_zero hZ hExch hPred
  have hIoo_sub := Ioo_subset_support_of_moments hα hβ hν_supp hmom hν_notdirac hIoo_ne
  intro n k hk; refine apply_eq_of_mem_support hα hβ hν_supp hmom n k hk (hIoo_sub ⟨?_, ?_⟩) <;>
    (have : (0 : ℝ) < α := Rat.cast_pos.mpr hα; have : (0 : ℝ) < β := Rat.cast_pos.mpr hβ
     first | positivity | (have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
                           rw [div_lt_one (by positivity)]; linarith))

/-! ### 4. Multi-color extension -/

section MultiColorAux

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] {P : Measure Ω} [IsProbabilityMeasure P]
  {w : ι → ℚ} {Y : ℕ → Ω → ι} (hY : ∀ n, Measurable (Y n))
  (hExch : TauCeti.Probability.Exchangeable P Y)

omit [Fintype ι] [DecidableEq ι] [MeasurableSingletonClass ι] [IsProbabilityMeasure P] hY hExch in
private lemma map_eval_eq_map_zero_of_exchangeable {α : Type*} [MeasurableSpace α]
    {P' : Measure Ω} {X : ℕ → Ω → α} (hX : ∀ n, Measurable (X n))
    (hX_exch : TauCeti.Probability.Exchangeable P' X) (n : ℕ) :
    P'.map (X n) = P'.map (X 0) := by
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 ⟨n, Nat.lt_succ_self n⟩
  have heval := congrArg (Measure.map (Function.eval (0 : Fin (n + 1))))
    ((hX_exch (n + 1)).permute σ)
  rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.prefixLaw_def,
    TauCeti.Probability.blockLaw_def,
    Measure.map_map (measurable_pi_apply 0) (Measurable.of_eval fun i ↦ hX _),
    Measure.map_map (measurable_pi_apply 0) (Measurable.of_eval fun i ↦ hX _)] at heval
  simpa [σ, Function.comp_def] using heval

omit [Fintype ι] [DecidableEq ι] in
include hY hExch in
private lemma iIndepFun_of_prefixLaw_condExp_const [Finite ι]
    (hConst : ∀ (n : ℕ) (l : ι), ∃ q : ℝ, P⟦Y n ⁻¹' {l} | pSigma Y n⟧ =ᵐ[P] fun _ ↦ q) :
    iIndepFun Y P := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hmarg : ∀ (n : ℕ) (l : ι), P.real (Y n ⁻¹' {l}) = P.real (Y 0 ⁻¹' {l}) := fun n l ↦ by
    rw [measureReal_def, measureReal_def, ← Measure.map_apply (hY n) (measurableSet_singleton l),
      ← Measure.map_apply (hY 0) (measurableSet_singleton l),
      map_eval_eq_map_zero_of_exchangeable hY hExch n]
  have hq_eq : ∀ (n : ℕ) (l : ι),
      P⟦Y n ⁻¹' {l} | pSigma Y n⟧ =ᵐ[P] fun _ ↦ P.real (Y 0 ⁻¹' {l}) := fun n l ↦ by
    obtain ⟨q, hq⟩ := hConst n l
    have hconst_int : ∫ ω, (P⟦Y n ⁻¹' {l} | pSigma Y n⟧) ω ∂P = q := by
      rw [integral_congr_ae hq, integral_const, probReal_univ, one_smul]
    have hq_val : q = P.real (Y 0 ⁻¹' {l}) := by
      rw [← hconst_int, integral_condExp_indicator (μ := P)
        (Measurable.of_eval fun i : Fin n ↦ hY i.val) (hY n (measurableSet_singleton l)),
        hmarg n l]
    simpa only [hq_val] using hq
  have hpref_prod : ∀ (n : ℕ) (u : Fin n → ι),
      (TauCeti.Probability.prefixLaw P Y n).real {u} = ∏ i : Fin n, P.real (Y i.val ⁻¹' {u i}) := by
    intro n; induction n with
    | zero => intro u; rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
        show {u} = (univ : Set (Fin 0 → ι)) from by ext v; simp [Subsingleton.elim v u],
        measureReal_def, Measure.map_apply (Measurable.of_eval fun i ↦ i.elim0) MeasurableSet.univ,
        preimage_univ, ← measureReal_def, probReal_univ, Finset.univ_eq_empty, Finset.prod_empty]
    | succ n ih =>
      intro u; let u' : Fin n → ι := Fin.init u; let l : ι := u (Fin.last n)
      let A : Set Ω := {ω : Ω | ∀ i : Fin n, Y i.val ω = u' i}
      have hA_m := measurableSet_prefix_eq (Y := Y) u'; have hm_le := comap_prefix_le hY n
      have hA_rhs : ∫ ω in A, (Y n ⁻¹' {l}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
          (TauCeti.Probability.prefixLaw P Y (n + 1)).real {u} := by
        rw [setIntegral_indicator (hY n (measurableSet_singleton l)), setIntegral_const,
          smul_eq_mul, mul_one, measureReal_def, measureReal_def,
          TauCeti.Probability.prefixLaw_singleton_eq_measure (fun m ↦ (hY m).aemeasurable) u]
        congr 2; ext ω; simp only [A, u', l, mem_inter_iff, mem_preimage, mem_singleton_iff,
          mem_ofPred_eq, Fin.forall_fin_succ', Fin.init_def, Fin.val_castSucc, Fin.val_last]
      have hA_lhs : ∫ ω in A, (P⟦Y n ⁻¹' {l} | pSigma Y n⟧) ω ∂P =
          P.real (Y 0 ⁻¹' {l}) * (TauCeti.Probability.prefixLaw P Y n).real {u'} := by
        rw [setIntegral_congr_ae (hm_le A hA_m)
            (by filter_upwards [hq_eq n l] with ω hω _; exact hω),
          setIntegral_const, smul_eq_mul, mul_comm, measureReal_def (s := A)]
        dsimp only [A]
        rw [← TauCeti.Probability.prefixLaw_singleton_eq_measure (fun m ↦ (hY m).aemeasurable) u',
          ← measureReal_def]
      rw [← hA_rhs, ← setIntegral_condExp hm_le ((integrable_const (1 : ℝ)).indicator
          (hY n (measurableSet_singleton l))) hA_m, hA_lhs, ← hmarg n l, ih u',
        Fin.prod_univ_castSucc, mul_comm]; simp [u', l, Fin.init]
  have hpref_pi : ∀ n : ℕ,
      TauCeti.Probability.prefixLaw P Y n = Measure.pi fun i : Fin n ↦ P.map (Y i.val) :=
    fun n ↦ Measure.ext_of_singleton fun u ↦ by
      rw [← ofReal_measureReal (s := {u}), ← ofReal_measureReal (s := {u})]
      congr 1; rw [hpref_prod n u, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [measureReal_def, Measure.map_apply (hY i.val) (measurableSet_singleton (u i))]
  have hpath_eq : TauCeti.Probability.pathLaw P Y = Measure.infinitePi fun n ↦ P.map (Y n) := by
    have : IsFiniteMeasure (TauCeti.Probability.pathLaw P Y) := by
      rw [TauCeti.Probability.pathLaw_def]; infer_instance
    refine TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun n ↦ ?_
    rw [TauCeti.Probability.map_prefixProj_pathLaw P
        (AEMeasurable.of_eval fun m ↦ (hY m).aemeasurable) n, hpref_pi n,
      show TauCeti.Probability.prefixProj ι n = fun x (i : Fin n) ↦ x i.val from rfl,
      Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective]
    refine Measure.ext_of_singleton fun u ↦ ?_
    rw [Measure.pi_singleton, Measure.infinitePi_singleton_of_fintype]
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hY, ← TauCeti.Probability.pathLaw_def, hpath_eq]

include hY in
private lemma hls_unit_sum_eq_one
    (hPos : ∀ (n : ℕ) (u : Fin n → ι), 0 < TauCeti.Probability.prefixLaw P Y n {u})
    {g : ι → ℝ → ℝ} (hPred : ∀ (n : ℕ) (l : ι), P⟦Y n ⁻¹' {l} | pSigma Y n⟧ =ᵐ[P] fun ω ↦
      g l (((w l : ℝ) + (Finset.univ.filter fun i : Fin n ↦ Y i.val ω = l).card) /
        ((∑ r : ι, (w r : ℝ)) + n))) (n : ℕ) (u : Fin n → ι) :
    ∑ s : ι, g s (((w s : ℝ) + (Finset.univ.filter fun i : Fin n ↦ u i = s).card) /
      ((∑ r : ι, (w r : ℝ)) + n)) = 1 := by
  have hsum_ind : ∑ s : ι, (Y n ⁻¹' {s}).indicator (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
    ext ω; rw [Finset.sum_apply, Finset.sum_eq_single (Y n ω)]
    · simp
    · intro s _ hs; simp [indicator_of_notMem, hs.symm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hcond_sum : (∑ s : ι, P⟦Y n ⁻¹' {s} | pSigma Y n⟧) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
    refine (condExp_finsetSum (m := pSigma Y n) (μ := P) (s := Finset.univ) (fun s _ ↦
      (integrable_const (1 : ℝ)).indicator (hY n (measurableSet_singleton s)))).symm.trans ?_
    rw [hsum_ind, condExp_const (comap_prefix_le hY n)]
  have hae_sum : ∀ᵐ ω ∂P, ∑ s : ι, g s (((w s : ℝ) + (Finset.univ.filter fun i : Fin n ↦
      Y i.val ω = s).card) / ((∑ r : ι, (w r : ℝ)) + n)) = 1 := by
    filter_upwards [eventually_all.mpr fun s ↦ hPred n s, hcond_sum] with ω hωs hω1
    rw [← hω1]; simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun s _ ↦ (hωs s).symm
  have hex : ∃ ω ∈ {ω : Ω | ∀ i : Fin n, Y i.val ω = u i}, ∑ s : ι, g s (((w s : ℝ) +
      (Finset.univ.filter fun i : Fin n ↦ Y i.val ω = s).card) /
        ((∑ r : ι, (w r : ℝ)) + n)) = 1 := by
    by_contra hnone; push Not at hnone
    exact (by rw [← TauCeti.Probability.prefixLaw_singleton_eq_measure
        (fun m ↦ (hY m).aemeasurable) u]; exact hPos n u :
        0 < P {ω : Ω | ∀ i : Fin n, Y i.val ω = u i}).ne'
      (measure_mono_null (fun ω hω ↦ hnone ω hω) (ae_iff.mp hae_sum))
  obtain ⟨ω, hωA, hω_eq⟩ := hex; rw [← show (fun i : Fin n ↦ Y i.val ω) = u from funext hωA]
  exact hω_eq

omit [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [IsProbabilityMeasure P] in
private lemma card_filter_if_split {m c : ℕ} (hc : c ≤ m)
    {r l : ι} (hrl : r ≠ l) (u : Fin m → ι) (hu : u = fun i ↦ if i.val < c then r else l) :
    (Finset.univ.filter fun i : Fin m ↦ u i = r).card = c ∧
      (Finset.univ.filter fun i : Fin m ↦ u i = l).card = m - c ∧
      ∀ s : ι, s ≠ l → s ≠ r → (Finset.univ.filter fun i : Fin m ↦ u i = s).card = 0 := by
  subst hu; have hlt : (Finset.univ.filter fun i : Fin m ↦ i.val < c).card = c := by
    simpa using Finset.card_bij (s := Finset.univ.filter fun i : Fin m ↦ i.val < c)
      (t := Finset.range c) (fun i _ ↦ i.val)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun j hj ↦ ⟨⟨j, (Finset.mem_range.mp hj).trans_le hc⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩
  refine ⟨?_, ?_, fun s hsl hsr ↦ ?_⟩
  · rw [show (Finset.univ.filter fun i : Fin m ↦ (if i.val < c then r else l) = r) =
        Finset.univ.filter fun i : Fin m ↦ i.val < c by
      ext i; by_cases h : i.val < c <;> simp [h, Ne.symm hrl], hlt]
  · rw [show (Finset.univ.filter fun i : Fin m ↦ (if i.val < c then r else l) = l) =
        Finset.univ.filter fun i : Fin m ↦ ¬ i.val < c by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h <;> simp [hrl, h]]
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun i ↦ i.val < c); simp only [hlt, Finset.card_univ, Fintype.card_fin] at hadd; omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; by_cases h : i.val < c <;> simp [h, hsr.symm, hsl.symm]

include hY hExch in
private lemma hls_not_iIndepFun_bool (hNotInd : ¬ iIndepFun Y P)
    (hPos : ∀ (n : ℕ) (u : Fin n → ι), 0 < TauCeti.Probability.prefixLaw P Y n {u})
    {g : ι → ℝ → ℝ} (hPred : ∀ (n : ℕ) (l : ι), P⟦Y n ⁻¹' {l} | pSigma Y n⟧ =ᵐ[P] fun ω ↦
      g l (((w l : ℝ) + (Finset.univ.filter fun i : Fin n ↦ Y i.val ω = l).card) /
        ((∑ r : ι, (w r : ℝ)) + n)))
    (l : ι) (Z : ℕ → Ω → Bool) (hZ_meas : ∀ m, Measurable (Z m))
    (hZ_exch : TauCeti.Probability.Exchangeable P Z)
    (hZ_pos : ∀ (m : ℕ) (u : Fin m → Bool), 0 < TauCeti.Probability.prefixLaw P Z m {u})
    (hZ_pred : ∀ m : ℕ, P⟦Z m ⁻¹' {true} | pSigma Z m⟧ =ᵐ[P] fun ω ↦
      g l (((w l : ℝ) + (trueCount fun i : Fin m ↦ Z i.val ω : ℕ)) /
        ((∑ r : ι, (w r : ℝ)) + m))) : ¬ iIndepFun Z P := by
  have hunitsum := hls_unit_sum_eq_one hY hPos hPred; intro hZ_ind
  have hgl_const : ∀ (m c' : ℕ), c' ≤ m →
      g l (((w l : ℝ) + c') / ((∑ r : ι, (w r : ℝ)) + m)) = P.real (Z 0 ⁻¹' {true}) := by
    intro m c' hc'; let φ₁ : (↥(Finset.range m) → Bool) → (Fin m → Bool) :=
      fun f i ↦ f ⟨i.val, Finset.mem_range.mpr i.isLt⟩
    let φ₂ : (↥({m} : Finset ℕ) → Bool) → Bool := fun f ↦ f ⟨m, Finset.mem_singleton_self m⟩
    have hind_pair : IndepFun (fun ω (i : Fin m) ↦ Z i.val ω) (Z m) P :=
      (hZ_ind.indepFun_finset (Finset.range m) {m}
        (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self) hZ_meas).comp
        (measurable_of_countable φ₁) (measurable_of_countable φ₂)
    have hZ_indep_cond := condExp_indep_eq (hZ_meas m).comap_le (comap_prefix_le hZ_meas m)
      (f := (Z m ⁻¹' {true}).indicator fun _ ↦ (1 : ℝ)) (Measurable.indicator measurable_const
        (Measurable.of_comap_le le_rfl (measurableSet_singleton true))).stronglyMeasurable
      hind_pair.symm
    have hint_Z : ∫ ω, (Z m ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        P.real (Z 0 ⁻¹' {true}) := by
      rw [integral_indicator (hZ_meas m (measurableSet_singleton true)), setIntegral_const,
        smul_eq_mul, mul_one, measureReal_def, measureReal_def,
        ← Measure.map_apply (hZ_meas m) (measurableSet_singleton true),
        ← Measure.map_apply (hZ_meas 0) (measurableSet_singleton true),
        map_eval_eq_map_zero_of_exchangeable hZ_meas hZ_exch m]
    rw [hint_Z] at hZ_indep_cond
    let u : Fin m → Bool := canonicalSplitWord c' (m - c') ∘ Fin.cast (Nat.add_sub_of_le hc').symm
    have hu_tc : trueCount u = c' := by
      rw [show trueCount u = trueCount (canonicalSplitWord c' (m - c')) by
        simp only [u, trueCount_def]
        refine Finset.card_bij (fun i _ ↦ Fin.cast (Nat.add_sub_of_le hc').symm i)
          (fun i hi ↦ by simpa using hi) (fun _ _ _ _ h ↦ Fin.cast_injective _ h)
          fun j hj ↦ ⟨Fin.cast (Nat.add_sub_of_le hc') j, by simpa using hj, by simp⟩,
        trueCount_canonicalSplitWord]
    have hae : ∀ᵐ ω ∂P, g l (((w l : ℝ) + (trueCount fun i : Fin m ↦ Z i.val ω : ℕ)) /
        ((∑ r : ι, (w r : ℝ)) + m)) = P.real (Z 0 ⁻¹' {true}) := by
      filter_upwards [hZ_pred m, hZ_indep_cond] with ω h1 h2; exact h1.symm.trans h2
    have hex : ∃ ω ∈ {ω : Ω | ∀ i : Fin m, Z i.val ω = u i},
        g l (((w l : ℝ) + (trueCount fun i : Fin m ↦ Z i.val ω : ℕ)) /
          ((∑ r : ι, (w r : ℝ)) + m)) = P.real (Z 0 ⁻¹' {true}) := by
      by_contra hnone; push Not at hnone
      exact (by rw [← TauCeti.Probability.prefixLaw_singleton_eq_measure
          (fun j ↦ (hZ_meas j).aemeasurable) u]; exact hZ_pos m u :
          0 < P {ω : Ω | ∀ i : Fin m, Z i.val ω = u i}).ne'
        (measure_mono_null (fun ω hω ↦ hnone ω hω) (ae_iff.mp hae))
    obtain ⟨ω, hωA, hω_eq⟩ := hex
    simpa only [show (fun i : Fin m ↦ Z i.val ω) = u from funext hωA, hu_tc] using hω_eq
  have hpred_const : ∀ (m : ℕ) (r : ι), ∃ q : ℝ,
      P⟦Y m ⁻¹' {r} | pSigma Y m⟧ =ᵐ[P] fun _ ↦ q := fun m r ↦ by
    by_cases hrl : r = l
    · subst r; refine ⟨P.real (Z 0 ⁻¹' {true}), ?_⟩
      filter_upwards [hPred m l] with ω hω
      rw [hω, hgl_const m _ ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin m))]
    · refine ⟨g r ((w r : ℝ) / ((∑ s : ι, (w s : ℝ)) + m)), ?_⟩
      filter_upwards [hPred m r] with ω hω; rw [hω]
      let c_r := (Finset.univ.filter fun i : Fin m ↦ Y i.val ω = r).card
      have hc_r : c_r ≤ m := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)
      let u : Fin m → ι := fun i ↦ if i.val < c_r then r else l; let u₀ : Fin m → ι := fun _ ↦ l
      obtain ⟨hu_r, hu_l, hu_other⟩ := card_filter_if_split hc_r hrl u rfl
      have hu₀_l : (Finset.univ.filter fun i : Fin m ↦ u₀ i = l).card = m := by simp [u₀]
      have hu₀_other : ∀ s : ι, s ≠ l →
          (Finset.univ.filter fun i : Fin m ↦ u₀ i = s).card = 0 := fun s hsl ↦ by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; simp [u₀, hsl.symm]
      have hdiff := (hunitsum m u).trans (hunitsum m u₀).symm
      let fTerm : (Fin m → ι) → ι → ℝ := fun v s ↦
        g s (((w s : ℝ) + (Finset.univ.filter fun i : Fin m ↦ v i = s).card) /
          ((∑ t : ι, (w t : ℝ)) + m))
      change ∑ s : ι, fTerm u s = ∑ s : ι, fTerm u₀ s at hdiff
      have hterm_l : fTerm u l = fTerm u₀ l := by simp only [fTerm, hu_l, hu₀_l]; rw [hgl_const m
        (m - c_r) (Nat.sub_le m c_r), hgl_const m m le_rfl]
      have hrem_eq : ∑ s ∈ (Finset.univ.erase l).erase r, fTerm u s =
          ∑ s ∈ (Finset.univ.erase l).erase r, fTerm u₀ s := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs1 := Finset.mem_erase.mp hs; have hs2 := Finset.mem_erase.mp hs1.2
        simp only [fTerm, hu_other s hs2.1 hs1.1, hu₀_other s hs2.1]
      have hr_mem : r ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hrl, Finset.mem_univ r⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ l), ← Finset.add_sum_erase _ _ hr_mem,
        ← Finset.add_sum_erase _ _ hr_mem, hterm_l, hrem_eq] at hdiff
      have hcancel : fTerm u r = fTerm u₀ r := by linarith
      simpa only [fTerm, hu_r, hu₀_other r hrl, Nat.cast_zero, add_zero] using hcancel
  exact hNotInd (iIndepFun_of_prefixLaw_condExp_const hY hExch hpred_const)

end MultiColorAux

/-- **Hill--Lane--Sudderth characterization (multi-color extension).** Let `ι` be a finite
measurable singleton space with `2 ≤ Fintype.card ι`, let `w : ι → ℚ` have strictly positive
weights with sum `W = ∑ r, (w r : ℝ)`, and let `Y : ℕ → Ω → ι` be a measurable exchangeable
process under a probability measure `P` that is not mutually independent and assigns strictly
positive probability to every finite prefix word. If `g : ι → ℝ → ℝ` satisfies the predictive
postulate `P(Y_n = l ∣ Y_0, …, Y_{n-1}) = g l ((w l + N_n(l)) / (W + n))` almost surely for all
`n` and `l`, then `g l ((w l + c) / (W + n)) = (w l + c) / (W + n)` for all `n, c : ℕ` with
`c ≤ n` and every `l : ι`. -/
theorem hls_rational {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (hcard : 2 ≤ Fintype.card ι)
    {P : Measure Ω} [IsProbabilityMeasure P] {w : ι → ℚ} (hw : ∀ l, 0 < w l)
    {Y : ℕ → Ω → ι} (hY : ∀ n, Measurable (Y n))
    (hExch : TauCeti.Probability.Exchangeable P Y) (hNotInd : ¬ iIndepFun Y P)
    (hPos : ∀ (n : ℕ) (u : Fin n → ι), 0 < TauCeti.Probability.prefixLaw P Y n {u}) {g : ι → ℝ → ℝ}
    (hPred : ∀ (n : ℕ) (l : ι), P⟦Y n ⁻¹' {l} |
        MeasurableSpace.pi.comap (fun ω (i : Fin n) ↦ Y i.val ω)⟧ =ᵐ[P] fun ω ↦
      g l (((w l : ℝ) + (Finset.univ.filter fun i : Fin n ↦ Y i.val ω = l).card) /
        ((∑ r : ι, (w r : ℝ)) + n))) : ∀ (n : ℕ) (l : ι) (c : ℕ), c ≤ n →
      g l (((w l : ℝ) + c) / ((∑ r : ι, (w r : ℝ)) + n)) =
        ((w l : ℝ) + c) / ((∑ r : ι, (w r : ℝ)) + n) := by
  intro n l c hc; let Z : ℕ → Ω → Bool := fun m ω ↦ decide (Y m ω = l)
  have hZ_meas : ∀ m, Measurable (Z m) := fun m ↦
    (measurable_of_countable fun s : ι ↦ decide (s = l)).comp (hY m)
  have hZ_exch : TauCeti.Probability.Exchangeable P Z := fun m σ ↦ by
    have hcomp : ∀ k : Fin m → ℕ, TauCeti.Probability.blockLaw P Z k =
        (TauCeti.Probability.blockLaw P Y k).map (fun u (i : Fin m) ↦ decide (u i = l)) :=
      fun k ↦ by rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.blockLaw_def,
        Measure.map_map (measurable_of_countable _) (Measurable.of_eval fun i ↦ hY _)]; rfl
    rw [hcomp, TauCeti.Probability.prefixLaw_def, hcomp, ← TauCeti.Probability.prefixLaw_def,
      (hExch m).permute σ]
  have h_nontriv : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨r₀, hr₀_ne⟩ := exists_ne l
  have hZ_pos : ∀ (m : ℕ) (u : Fin m → Bool), 0 < TauCeti.Probability.prefixLaw P Z m {u} :=
    fun m u ↦ by
      let v : Fin m → ι := fun i ↦ if u i then l else r₀
      rw [TauCeti.Probability.prefixLaw_singleton_eq_measure (fun m ↦ (hZ_meas m).aemeasurable) u]
      refine lt_of_lt_of_le ?_ (measure_mono (show {ω : Ω | ∀ i : Fin m, Y i.val ω = v i} ⊆
        {ω : Ω | ∀ i : Fin m, Z i.val ω = u i} from fun ω hω i ↦ by
          rw [show Z i.val ω = decide (Y i.val ω = l) from rfl, hω i]
          cases hui : u i <;> simp [v, hui, hr₀_ne]))
      rw [← TauCeti.Probability.prefixLaw_singleton_eq_measure (fun m ↦ (hY m).aemeasurable) v]
      exact hPos m v
  let α_l : ℚ := w l; let β_l : ℚ := (∑ r : ι, w r) - w l; have hα_pos : 0 < α_l := hw l
  have hβ_pos : 0 < β_l := by
    have hsum_split := Finset.add_sum_erase Finset.univ w (Finset.mem_univ l)
    rw [show β_l = ∑ r ∈ Finset.univ.erase l, w r from by dsimp [β_l]; linarith]
    exact (hw r₀).trans_le (Finset.single_le_sum (fun r _ ↦ (hw r).le)
      (Finset.mem_erase.mpr ⟨hr₀_ne, Finset.mem_univ _⟩))
  have hαβ_eq : (α_l : ℝ) + (β_l : ℝ) = ∑ r : ι, (w r : ℝ) := by
    simp only [α_l, β_l, Rat.cast_sub, Rat.cast_sum]; ring
  have hZ_pred : ∀ m : ℕ, P⟦Z m ⁻¹' {true} | pSigma Z m⟧ =ᵐ[P] fun ω ↦
      g l (((α_l : ℝ) + (trueCount fun i : Fin m ↦ Z i.val ω : ℕ)) /
        ((α_l : ℝ) + (β_l : ℝ) + m)) := fun m ↦ by
    have hm_ZY : pSigma Z m ≤ pSigma Y m := fun s ⟨t, ht, hst⟩ ↦
      ⟨(fun u (i : Fin m) ↦ decide (u i = l)) ⁻¹' t, (measurable_of_countable _) ht, hst⟩
    have htower := (condExp_condExp_of_le (μ := P) hm_ZY (comap_prefix_le hY m)
      (f := (Y m ⁻¹' {l}).indicator fun _ ↦ (1 : ℝ))).symm
    rw [show Z m ⁻¹' {true} = Y m ⁻¹' {l} from by ext ω; simp [Z]]
    let rhs : Ω → ℝ := fun ω ↦
      g l (((α_l : ℝ) + (trueCount fun i : Fin m ↦ Z i.val ω : ℕ)) / ((α_l : ℝ) + (β_l : ℝ) + m))
    have hrhs_meas : Measurable[pSigma Z m] rhs := @Measurable.comp Ω (Fin m → Bool) ℝ _
      MeasurableSpace.pi _ _ _ (measurable_of_countable fun u ↦
        g l (((α_l : ℝ) + (trueCount u : ℕ)) / ((α_l : ℝ) + (β_l : ℝ) + m)))
      (@Measurable.of_comap_le Ω (Fin m → Bool) _ MeasurableSpace.pi _ le_rfl)
    have hrhs_ae : P⟦Y m ⁻¹' {l} | pSigma Y m⟧ =ᵐ[P] rhs := by
      filter_upwards [hPred m l] with ω hω; dsimp only [rhs]; rw [hω, hαβ_eq, show trueCount
        (fun i : Fin m ↦ Z i.val ω) = (Finset.univ.filter fun i : Fin m ↦ Y i.val ω = l).card
        from by rw [trueCount_def]; simp [Z]]
    have hce := condExp_of_stronglyMeasurable (comap_prefix_le hZ_meas m)
      hrhs_meas.stronglyMeasurable (integrable_condExp.congr hrhs_ae)
    exact (htower.trans (condExp_congr_ae hrhs_ae)).trans (by rw [hce])
  have hZ_notInd : ¬ iIndepFun Z P := hls_not_iIndepFun_bool hY hExch hNotInd hPos hPred l Z
    hZ_meas hZ_exch hZ_pos fun m ↦ by simpa only [α_l, hαβ_eq] using hZ_pred m
  have hres := hls_rational_bool hα_pos hβ_pos hZ_meas hZ_exch hZ_notInd hZ_pos hZ_pred n c hc
  rwa [hαβ_eq] at hres

/-! ### 5. Sharpness of rationality: irrational weights counterexample -/

private lemma irrational_sqrt_six : Irrational √6 := by
  rw [irrational_sqrt_ofNat_iff]; rintro ⟨k, hk⟩; rcases le_or_gt k 2 with hk2 | hk2
  · interval_cases k <;> omega
  · have h9 : 3 * 3 ≤ k * k := Nat.mul_le_mul hk2 hk2; omega

private lemma rat_linIndep_one_sqrtTwo_sqrtThree {a b c : ℚ}
    (h : (a : ℝ) + (b : ℝ) * √2 + (c : ℝ) * √3 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hsqrt3 : Irrational √3 := by simpa using Nat.prime_three.irrational_sqrt
  by_cases hc : c = 0
  · subst hc; rw [Rat.cast_zero, zero_mul, add_zero] at h; by_cases hb : b = 0
    · subst hb; rw [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at h; exact ⟨h, rfl, rfl⟩
    · exact (irrational_sqrt_two.ne_rat (-a / b) (by
        rw [Rat.cast_div, Rat.cast_neg]; field_simp [Rat.cast_ne_zero.mpr hb]; linarith)).elim
  · have hsq : ((b : ℝ) * √2 + (c : ℝ) * √3) ^ 2 = (-(a : ℝ)) ^ 2 := by
      rw [show (b : ℝ) * √2 + (c : ℝ) * √3 = -(a : ℝ) by linarith]
    have hexp : ((b : ℝ) * √2 + (c : ℝ) * √3) ^ 2 =
        2 * (b : ℝ) ^ 2 + 3 * (c : ℝ) ^ 2 + 2 * (b : ℝ) * (c : ℝ) * √6 := by
      have hsqrt6 : √2 * √3 = √6 := by
        rw [← Real.sqrt_mul (by positivity), show (2 : ℝ) * 3 = 6 by norm_num]
      calc ((b : ℝ) * √2 + (c : ℝ) * √3) ^ 2 = (b : ℝ) ^ 2 * (√2 : ℝ) ^ 2 + (c : ℝ) ^ 2 *
            (√3 : ℝ) ^ 2 + 2 * (b : ℝ) * (c : ℝ) * (√2 * √3) := by ring
        _ = 2 * (b : ℝ) ^ 2 + 3 * (c : ℝ) ^ 2 + 2 * (b : ℝ) * (c : ℝ) * √6 := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hsqrt6]; ring
    have hbc : b = 0 := by
      by_contra hb; have hden : ((2 * b * c : ℚ) : ℝ) ≠ 0 := by
        exact_mod_cast mul_ne_zero (mul_ne_zero (by decide : (2 : ℚ) ≠ 0) hb) hc
      exact irrational_sqrt_six.ne_rat (-(2 * b ^ 2 + 3 * c ^ 2 - a ^ 2) / (2 * b * c)) (by
        rw [Rat.cast_div, Rat.cast_neg]; field_simp [hden]; push_cast at *; linarith [hsq, hexp])
    subst hbc; rw [Rat.cast_zero, zero_mul, add_zero] at h; exact (hsqrt3.ne_rat (-a / c)
      (by rw [Rat.cast_div, Rat.cast_neg]; field_simp [Rat.cast_ne_zero.mpr hc]; linarith)).elim

/-- Injectivity of `(n, k) ↦ (√2 + k) / (√2 + √3 + n)` on `ℕ × ℕ`, reflecting the
`ℚ`-linear independence of `{1, √2, √3}`. -/
theorem polyaRatio_sqrtTwo_sqrtThree_injective :
    Function.Injective fun p : ℕ × ℕ ↦ (√2 + (p.2 : ℝ)) / (√2 + √3 + (p.1 : ℝ)) := by
  rintro ⟨n₁, k₁⟩ ⟨n₂, k₂⟩ heq; have hd1 : (0 : ℝ) < √2 + √3 + n₁ := by positivity
  have hd2 : (0 : ℝ) < √2 + √3 + n₂ := by positivity
  have hcross : (√2 + k₁) * (√2 + √3 + n₂) = (√2 + k₂) * (√2 + √3 + n₁) := by
    field_simp [hd1.ne', hd2.ne'] at heq; linarith
  obtain ⟨_, hb0, hc0⟩ := rat_linIndep_one_sqrtTwo_sqrtThree (a := (k₁ : ℚ) * n₂ - k₂ * n₁)
    (b := (n₂ : ℚ) + k₁ - n₁ - k₂) (c := (k₁ : ℚ) - k₂) (by
      push_cast; nlinarith [hcross, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)])
  have hk_eq : k₁ = k₂ := by exact_mod_cast sub_eq_zero.mp hc0
  rw [hk_eq] at hb0; exact Prod.ext (by exact_mod_cast (by linarith : (n₁ : ℚ) = n₂)) hk_eq

/-- Under the uniform Pólya urn law `polyaUrnMeasure 1 1` on `ℕ → Bool`, the conditional
probability that coordinate `n` is `true` given `(x 0, …, x (n - 1))` equals
`(trueCount (x 0, …, x (n - 1)) + 1) / (n + 2)` almost surely (Laplace's rule of succession). -/
theorem polyaUrnMeasure_one_one_condExp_true (n : ℕ) :
    (polyaUrnMeasure 1 1)⟦(fun x : ℕ → Bool ↦ x n) ⁻¹' {true} |
        MeasurableSpace.pi.comap (fun x (i : Fin n) ↦ x i.val)⟧ =ᵐ[polyaUrnMeasure 1 1]
      fun x : ℕ → Bool ↦ ((trueCount fun i : Fin n ↦ x i.val : ℝ) + 1) / (n + 2) := by
  let P := polyaUrnMeasure 1 1
  have hP_prob := isProbabilityMeasure_polyaUrnMeasure zero_lt_one zero_lt_one
  let φ : (ℕ → Bool) → ℝ := fun x ↦ ((trueCount fun i : Fin n ↦ x i.val : ℝ) + 1) / (n + 2)
  have hm_le : MeasurableSpace.pi.comap (fun x : ℕ → Bool ↦ fun i : Fin n ↦ x i.val) ≤
      MeasurableSpace.pi := comap_prefix_le measurable_pi_apply n
  have hφ_meas : StronglyMeasurable[MeasurableSpace.pi.comap
      (fun x : ℕ → Bool ↦ fun i : Fin n ↦ x i.val)] φ :=
    ((measurable_of_countable fun w : Fin n → Bool ↦ ((trueCount w : ℝ) + 1) / (n + 2)).comp
      (@Measurable.of_comap_le (ℕ → Bool) (Fin n → Bool) _
        MeasurableSpace.pi _ le_rfl)).stronglyMeasurable
  have hφ_int : Integrable φ P := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hφ_meas.mono hm_le).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith [show (trueCount fun i : Fin n ↦ x i.val : ℝ) ≤ n from
      by exact_mod_cast trueCount_le fun i : Fin n ↦ x i.val]
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le ((integrable_const (1 : ℝ)).indicator
      (measurable_pi_apply n (measurableSet_singleton true))) (fun _ _ _ ↦ hφ_int.integrableOn)
      (fun A hA _ ↦ ?_) hφ_meas.aestronglyMeasurable).symm
  obtain ⟨S, -, rfl⟩ := hA
  classical
  let F : Finset (Fin n → Bool) := S.toFinset
  let cyl : (Fin n → Bool) → Set (ℕ → Bool) := fun w ↦ {x : ℕ → Bool | ∀ i : Fin n, x i.val = w i}
  have hpre_eq : (fun x : ℕ → Bool ↦ fun i : Fin n ↦ x i.val) ⁻¹' S = ⋃ w ∈ F, cyl w := by
    ext x; simp only [mem_preimage, mem_iUnion, cyl, mem_ofPred_eq, F, mem_toFinset]
    exact ⟨fun hx ↦ ⟨fun i ↦ x i.val, hx, fun _ ↦ rfl⟩,
      fun ⟨w, hwS, hxw⟩ ↦ by rwa [show (fun i : Fin n ↦ x i.val) = w from funext hxw]⟩
  have hcyl_meas : ∀ w : Fin n → Bool, MeasurableSet (cyl w) := fun w ↦
    hm_le _ (measurableSet_prefix_eq (Y := fun (m : ℕ) (x : ℕ → Bool) ↦ x m) w)
  have hcyl_disj : PairwiseDisjoint (F : Set (Fin n → Bool)) cyl := fun w₁ _ w₂ _ hne ↦
    disjoint_left.mpr fun x hx1 hx2 ↦ hne (funext fun i ↦ (hx1 i).symm.trans (hx2 i))
  rw [hpre_eq,
    integral_biUnion_finset F (fun w _ ↦ hcyl_meas w) hcyl_disj (fun _ _ ↦ hφ_int.integrableOn),
    integral_biUnion_finset F (fun w _ ↦ hcyl_meas w) hcyl_disj (fun _ _ ↦ ((integrable_const
      (1 : ℝ)).indicator (measurable_pi_apply n (measurableSet_singleton true))).integrableOn)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hconst : ∫ x in cyl w, φ x ∂P = (((trueCount w : ℝ) + 1) / (n + 2)) * P.real (cyl w) := by
    have hae : ∀ᵐ x ∂P, x ∈ cyl w → φ x = ((trueCount w : ℝ) + 1) / (n + 2) := .of_forall
      fun x hx ↦ by simp only [φ, show (fun i : Fin n ↦ x i.val) = w from funext hx]
    rw [setIntegral_congr_ae (hcyl_meas w) hae, setIntegral_const, smul_eq_mul, mul_comm]
  have hrhs : ∫ x in cyl w, ((fun x : ℕ → Bool ↦ x n) ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) x ∂P =
      P.real {x : ℕ → Bool | (∀ i : Fin n, x i.val = w i) ∧ x n = true} := by
    rw [setIntegral_indicator (measurable_pi_apply n (measurableSet_singleton true)),
      setIntegral_const, smul_eq_mul, mul_one]; congr 2
  rw [hconst, hrhs, ← laplace_rule_of_succession w,
    div_mul_cancel₀ _ (polyaUrnMeasure_real_cylinder_pos zero_lt_one zero_lt_one w).ne']

/-- **Sharpness of rationality in the Hill--Lane--Sudderth characterization.** Under the uniform
Pólya urn law `polyaUrnMeasure 1 1` on `ℕ → Bool`, the coordinate process is exchangeable,
non-independent, and assigns positive probability to every finite prefix, yet admits a function
`g : ℝ → ℝ` satisfying the predictive postulate with irrational initial weights `(√2, √3)` for
which `g (√2 / (√2 + √3)) ≠ √2 / (√2 + √3)`. -/
theorem exists_irrational_hls_counterexample :
    ∃ (P : Measure (ℕ → Bool)) (g : ℝ → ℝ), IsProbabilityMeasure P ∧
      TauCeti.Probability.Exchangeable P (fun n x ↦ x n) ∧ ¬ iIndepFun (fun n x ↦ x n) P ∧
      (∀ (n : ℕ) (w : Fin n → Bool),
        0 < TauCeti.Probability.prefixLaw P (fun m x ↦ x m) n {w}) ∧
      (∀ n : ℕ, P⟦(fun x : ℕ → Bool ↦ x n) ⁻¹' {true} |
          MeasurableSpace.pi.comap (fun x (i : Fin n) ↦ x i.val)⟧ =ᵐ[P] fun x ↦
        g ((√2 + (trueCount fun i : Fin n ↦ x i.val : ℕ)) / (√2 + √3 + n))) ∧
      g ((√2 + (0 : ℕ)) / (√2 + √3 + (0 : ℕ))) ≠ (√2 + (0 : ℕ)) / (√2 + √3 + (0 : ℕ)) := by
  classical
  let g : ℝ → ℝ := fun y ↦
    if h : ∃ p : ℕ × ℕ, (√2 + (p.2 : ℝ)) / (√2 + √3 + (p.1 : ℝ)) = y then
      ((h.choose.2 : ℝ) + 1) / ((h.choose.1 : ℝ) + 2)
    else 0
  have hg_eval : ∀ n k : ℕ,
      g ((√2 + (k : ℝ)) / (√2 + √3 + (n : ℝ))) = ((k : ℝ) + 1) / ((n : ℝ) + 2) := fun n k ↦ by
    have hex : ∃ p : ℕ × ℕ, (√2 + (p.2 : ℝ)) / (√2 + √3 + (p.1 : ℝ)) =
        (√2 + (k : ℝ)) / (√2 + √3 + (n : ℝ)) := ⟨(n, k), rfl⟩
    rw [show g ((√2 + (k : ℝ)) / (√2 + √3 + (n : ℝ))) =
        ((hex.choose.2 : ℝ) + 1) / ((hex.choose.1 : ℝ) + 2) from dite_eq_left hex,
      @polyaRatio_sqrtTwo_sqrtThree_injective hex.choose (n, k) hex.choose_spec]
  refine ⟨polyaUrnMeasure 1 1, g, isProbabilityMeasure_polyaUrnMeasure zero_lt_one zero_lt_one,
    exchangeable_polyaUrnMeasure 1 1, not_iIndepFun_polyaUrnMeasure zero_lt_one zero_lt_one,
    fun n w ↦ ?_, fun n ↦ ?_, ?_⟩
  · have hpos := prefixLaw_polyaUrnMeasure_real_singleton_pos zero_lt_one zero_lt_one w
    rw [measureReal_def] at hpos; exact pos_iff_ne_zero.mpr fun h0 ↦ hpos.ne' (by
      rw [h0, ENNReal.toReal_zero])
  · filter_upwards [polyaUrnMeasure_one_one_condExp_true n] with x hx
    rw [hx, hg_eval n (trueCount fun i : Fin n ↦ x i.val)]
  · rw [hg_eval 0 0]; intro heq; have hd : (0 : ℝ) < √2 + √3 := by positivity
    simp only [Nat.cast_zero, add_zero, zero_add] at heq
    have hsqrt2 : (√2 : ℝ) = √3 := by field_simp [hd.ne'] at heq; linarith
    have h23 := congrArg (fun t : ℝ ↦ t ^ 2) hsqrt2
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h23; norm_num at h23

end PaperLib.ProbabilityTheory
