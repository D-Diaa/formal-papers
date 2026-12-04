module

public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import PaperLib.NumericalAnalysis.NeuralNetwork.PseudoDimension
public import PaperLib.Probability.EmpiricalProcess.Generalization
public import PaperLib.Probability.EmpiricalProcess.PseudoDimension

import PaperLib.Combinatorics.SetFamily.HausslerPacking
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.Topology.MetricSpace.CoveringNumbers

/-!
# Nonparametric GAN Divergence Estimation: Covering, Rademacher, and Oracle Bounds

This module develops paper-independent empirical-process and divergence-estimation results used in
nonparametric distribution estimation and generative adversarial learning:

1. **Countable pointwise density for continuous and ReLU network classes**: every family of
   continuous real-valued functions on a locally compact, second-countable topological space
   admits a countable pointwise-dense subclass; in particular,
   `NeuralNetwork.reluEuclidArchClass` and its uniformly bounded and sign-symmetric subclasses
   are pointwise-separable and Borel-measurable.
2. **Log-$n$-free Haussler $L^2(P_n)$ covering bound**: combining $L^2(P_n)$-to-Hamming
   discretization with Haussler's packing lemma yields a sample-size-free covering bound
   $N(\varepsilon, \mathcal{F}|_{x}, L^2(P_n)) \le e(d + 1)(16 e B^2 / \varepsilon^2)^d$ for
   uniformly bounded classes of pseudo-dimension at most $d$.
3. **Log-$n$-free Dudley chaining and PAC uniform deviation bounds**: integrating the log-$n$-free
   $L^2(P_n)$ entropy bound gives $O(B\sqrt{(d + 1)/n})$ empirical and population Rademacher
   bounds and a high-probability uniform deviation inequality for symmetric bounded classes (with
   direct specialization to bounded Euclidean ReLU networks).
4. **Deterministic IPM, $H^2$-GAN, and KL/Jeffreys-GAN oracle inequalities**: defines the integral
   probability metric `Statistics.ipmDist` and the bounded Hellinger witness
   `Statistics.hellingerWitness`, derives exact variational integral identities and linear
   total-variation control for $H^2$, proves deterministic minimax GAN oracle inequalities for
   both squared Hellinger distance and Jeffreys/KL divergence, and exhibits nontrivial Bernoulli
   and pseudo-dimension non-vacuity/sharpness witnesses.

## Main declarations

- `ProbabilityTheory.hasCountablePointwiseDense_of_continuous`: countable pointwise-dense subclass
  for continuous function classes on locally compact second-countable spaces.
- `NeuralNetwork.continuous_of_mem_reluEuclidArchClass`,
  `NeuralNetwork.measurable_of_mem_reluEuclidArchClass`,
  `NeuralNetwork.hasCountablePointwiseDense_reluEuclidArchClass`,
  `NeuralNetwork.hasCountablePointwiseDense_reluEuclidArchClass_bounded`,
  `NeuralNetwork.neg_image_reluEuclidArchClass_eq`,
  `NeuralNetwork.neg_image_reluEuclidArchClass_bounded_eq`: continuity, Borel measurability,
  pointwise separability, and sign symmetry for Euclidean ReLU network architectures.
- `ProbabilityTheory.coveringNumber_toEmpiricalL2_le_one_of_two_mul_le`,
  `ProbabilityTheory.HasPseudoDimLe.coveringNumber_toEmpiricalL2_ne_top_haussler`,
  `ProbabilityTheory.HasPseudoDimLe.coveringNumber_toEmpiricalL2_le_haussler`: log-$n$-free Haussler
  $L^2(P_n)$ covering-number bounds from Pollard pseudo-dimension.
- `ProbabilityTheory.HasPseudoDimLe.dudleyEntropyIntegral_toEmpiricalL2_le`,
  `ProbabilityTheory.HasPseudoDimLe.empiricalRademacherComplexity_le_of_pseudoDim`,
  `ProbabilityTheory.HasPseudoDimLe.populationRademacherComplexity_le_of_pseudoDim`,
  `ProbabilityTheory.HasPseudoDimLe.measureReal_empiricalSupDiscrepancy_le_pac`,
  `NeuralNetwork.measureReal_empiricalSupDiscrepancy_reluEuclidArchClass_bounded_le_pac`:
  log-$n$-free Dudley entropy, Rademacher complexity, and PAC discrepancy bounds.
- `Statistics.ipmDist`, `Statistics.ipmDist_def`, `Statistics.ipmDist_empty`,
  `Statistics.ipmDist_self`, `Statistics.ipmDist_comm`, `Statistics.ipmDist_nonneg`,
  `Statistics.ipmDist_bddAbove_of_bdd`, `Statistics.abs_integral_sub_integral_le_ipmDist`,
  `Statistics.ipmDist_le_iff`, `Statistics.ipmDist_triangle`,
  `Statistics.ipmDist_le_two_mul_probTvDist`, `Statistics.ipmDist_empiricalMeasureOfFintype_eq`:
  integral probability metric (IPM) API and empirical discrepancy bridge.
- `Statistics.hellingerWitness`, `Statistics.hellingerWitness_def`,
  `Statistics.hellingerWitness_self`, `Statistics.hellingerWitness_comm`,
  `Statistics.abs_hellingerWitness_le_one`, `Statistics.hellingerWitness_mul_sub`,
  `Statistics.hellingerSq_eq_integral_sub_hellingerWitness`,
  `Statistics.tvDist_le_four_mul_of_abs_hellingerWitness_le`,
  `Statistics.probTvDist_le_two_mul_of_abs_hellingerWitness_le`,
  `Statistics.hellingerSq_gan_oracle_le`: Hellinger witness identity, linear TV bound, and
  deterministic $H^2$-GAN oracle inequality.
- `Statistics.toReal_jeffreysDiv_eq_integral_llr_sub`,
  `Statistics.toReal_jeffreysDiv_eq_integral_log_div_of_ac`,
  `Statistics.toReal_jeffreysDiv_gan_oracle_le`, `Statistics.toReal_klDiv_gan_oracle_le`:
  Jeffreys variational identities and deterministic KL-GAN oracle inequalities.
- `Statistics.exists_bernoulli_hellingerWitness_oracle_witness`,
  `ProbabilityTheory.exists_pseudoDim_coveringNumber_pac_witness`: non-vacuity and sharpness
  witnesses under standard Lean axioms.
-/

public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Pointwise Separability for Continuous and ReLU Network Classes -/

namespace ProbabilityTheory

/-- Every family of continuous real-valued functions on a locally compact, second-countable
topological space admits a countable pointwise-dense subclass. -/
theorem hasCountablePointwiseDense_of_continuous {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [LocallyCompactSpace α] {ℱ : Set (α → ℝ)}
    (hcont : ∀ f ∈ ℱ, Continuous f) : HasCountablePointwiseDense ℱ := by
  let S : Set C(α, ℝ) := {g : C(α, ℝ) | (g : α → ℝ) ∈ ℱ}
  let Φ : C(α, ℝ) → α → ℝ := fun g x ↦ g x
  have himg : Φ '' S = ℱ := by
    ext f
    refine ⟨?_, fun hf ↦ ?_⟩
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · exact ⟨⟨f, hcont f hf⟩, hf, rfl⟩
  rw [← himg]
  exact hasCountablePointwiseDense_image_of_continuous S Φ (fun x ↦ continuous_eval_const x)

end ProbabilityTheory

namespace NeuralNetwork

/-- Every function in `reluEuclidArchClass z dims` is continuous on `EuclideanSpace ℝ (Fin z)`. -/
theorem continuous_of_mem_reluEuclidArchClass {z : ℕ} {dims : List ℕ}
    {f : EuclideanSpace ℝ (Fin z) → ℝ} (hf : f ∈ reluEuclidArchClass z dims) :
    Continuous f := by
  obtain ⟨Φ, hin, hout, _, rfl⟩ := mem_reluEuclidArchClass_iff.mp hf
  exact Φ.continuous_realizeEuclidScalar continuous_relu hin hout

/-- Every function in `reluEuclidArchClass z dims` is Borel measurable. -/
theorem measurable_of_mem_reluEuclidArchClass {z : ℕ} {dims : List ℕ}
    {f : EuclideanSpace ℝ (Fin z) → ℝ} (hf : f ∈ reluEuclidArchClass z dims) :
    Measurable f :=
  (continuous_of_mem_reluEuclidArchClass hf).measurable

/-- `reluEuclidArchClass z dims` admits a countable pointwise-dense subclass. -/
theorem hasCountablePointwiseDense_reluEuclidArchClass (z : ℕ) (dims : List ℕ) :
    ProbabilityTheory.HasCountablePointwiseDense (reluEuclidArchClass z dims) :=
  ProbabilityTheory.hasCountablePointwiseDense_of_continuous fun _ hf ↦
    continuous_of_mem_reluEuclidArchClass hf

/-- Any uniformly bounded subclass of `reluEuclidArchClass z dims` admits a countable
pointwise-dense subclass. -/
theorem hasCountablePointwiseDense_reluEuclidArchClass_bounded (z : ℕ) (dims : List ℕ) (B : ℝ) :
    ProbabilityTheory.HasCountablePointwiseDense
      {f ∈ reluEuclidArchClass z dims | ∀ x, |f x| ≤ B} :=
  ProbabilityTheory.hasCountablePointwiseDense_of_continuous fun _ hf ↦
    continuous_of_mem_reluEuclidArchClass hf.1

/-- `reluEuclidArchClass z dims` is closed under negation: `-ℱ = ℱ`. -/
theorem neg_image_reluEuclidArchClass_eq (z : ℕ) (dims : List ℕ) :
    (-·) '' reluEuclidArchClass z dims = reluEuclidArchClass z dims := by
  have hneg_mem : ∀ f ∈ reluEuclidArchClass z dims, -f ∈ reluEuclidArchClass z dims := by
    intro f hf
    obtain ⟨Φ, hin, hout, hdims, rfl⟩ := mem_reluEuclidArchClass_iff.mp hf
    refine mem_reluEuclidArchClass_iff.mpr
      ⟨ANN.scalarMul (-1) Φ, (ANN.inDim_scalarMul (-1) Φ).trans hin,
        (ANN.outDim_scalarMul (-1) Φ).trans hout, (ANN.dims_scalarMul (-1) Φ).trans hdims, ?_⟩
    ext x
    have h1 : (ANN.scalarMul (-1) Φ).realizeEuclidScalar relu
        ((ANN.inDim_scalarMul (-1) Φ).trans hin)
        ((ANN.outDim_scalarMul (-1) Φ).trans hout) x =
        (-1 : ℝ) * Φ.realizeEuclidScalar relu hin hout x := by
      rw [ANN.realizeEuclidScalar_apply, ANN.realizeEuclidScalar_apply]
      exact (congrFun (ANN.realizeAt_scalarMul (-1) Φ relu hin hout x.ofLp) 0).trans (by simp)
    rw [Pi.neg_apply, h1]; ring
  ext f
  refine ⟨?_, fun hf ↦ ⟨-f, hneg_mem f hf, neg_neg f⟩⟩
  rintro ⟨g, hg, rfl⟩
  exact hneg_mem g hg

/-- The uniformly bounded Euclidean ReLU architecture class `{f ∈ reluEuclidArchClass z dims |
∀ x, |f x| ≤ B}` is closed under negation. -/
theorem neg_image_reluEuclidArchClass_bounded_eq (z : ℕ) (dims : List ℕ) (B : ℝ) :
    (-·) '' {f ∈ reluEuclidArchClass z dims | ∀ x, |f x| ≤ B} =
      {f ∈ reluEuclidArchClass z dims | ∀ x, |f x| ≤ B} := by
  have hsub : ∀ f ∈ {f ∈ reluEuclidArchClass z dims | ∀ x, |f x| ≤ B},
      -f ∈ {f ∈ reluEuclidArchClass z dims | ∀ x, |f x| ≤ B} := fun f hf ↦ by
    refine ⟨?_, fun x ↦ by simpa [abs_neg] using hf.2 x⟩
    rw [← neg_image_reluEuclidArchClass_eq z dims]
    exact mem_image_of_mem _ hf.1
  ext f
  refine ⟨?_, fun hf ↦ ⟨-f, hsub f hf, neg_neg f⟩⟩
  rintro ⟨g, hg, rfl⟩
  exact hsub g hg

end NeuralNetwork

/-! ### 2. Log-$n$-Free Haussler $L^2(P_n)$ Covering-Number Bound -/

namespace ProbabilityTheory

private lemma empiricalL2Dist_le_two_mul_of_bdd {α κ : Type*} [Fintype κ] (x : κ → α)
    {B : ℝ} (hB : 0 ≤ B) {f g : α → ℝ} (hf : ∀ a, |f a| ≤ B) (hg : ∀ a, |g a| ≤ B) :
    empiricalL2Dist x f g ≤ 2 * B := by
  rw [empiricalL2Dist_def]
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by linarith))
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp only [empiricalExpectation_of_isEmpty]; positivity
  have hpt : ∀ a : α, (f a - g a) ^ 2 ≤ (2 * B) ^ 2 := fun a ↦ by
    have hab : |f a - g a| ≤ 2 * B := (abs_sub _ _).trans (by linarith [hf a, hg a])
    calc (f a - g a) ^ 2 = |f a - g a| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * B) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
  have hexp := empiricalExpectation_mono (x := x)
    (f := fun a ↦ (f a - g a) ^ 2) (g := fun _ ↦ (2 * B) ^ 2) fun i ↦ hpt (x i)
  rwa [empiricalExpectation_const] at hexp

/-- For `2 * B ≤ ε`, any uniformly `B`-bounded function class has `L^2(P_n)` covering number at
most `1`. -/
theorem coveringNumber_toEmpiricalL2_le_one_of_two_mul_le {α : Type*} {ℱ : Set (α → ℝ)} {n : ℕ}
    {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B) {ε : ℝ} (hεB : 2 * B ≤ ε)
    (x : Fin n → α) :
    Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ) ≤ 1 := by
  refine Metric.coveringNumber_le_one_of_ediam_le (Metric.ediam_le ?_)
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
  rw [edist_dist, dist_toEmpiricalL2, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ (by linarith [hB, hεB])]
  exact ENNReal.ofReal_le_ofReal
    ((empiricalL2Dist_le_two_mul_of_bdd x hB (hbdd f hf) (hbdd g hg)).trans hεB)

private lemma card_slice_le_add_sub {K : ℕ} {B τ : ℝ} (hτ : 0 < τ)
    (hK : 2 * B < ((K : ℝ) + 1) * τ) {u v : ℝ} (hu : -B ≤ u) (hv : v ≤ B) (huv : u ≤ v) :
    let level : Fin K → ℝ := fun k ↦ -B + ((k : ℕ) + 1 : ℝ) * τ
    let slice : ℝ → Finset (Fin K) := fun w ↦ Finset.univ.filter fun k : Fin K ↦ level k < w
    v - u ≤ τ + τ * ((symmDiff (slice u) (slice v)).card : ℝ) := by
  classical
  intro level slice
  let c : ℝ → ℕ := fun w ↦ (slice w).card
  have hlev_mono : ∀ {j k : Fin K}, (j : ℕ) ≤ k → level j ≤ level k := fun {j k} h ↦ by
    dsimp [level]; gcongr
  have hlower : ∀ w, -B ≤ w → (c w : ℝ) * τ ≤ w + B := fun w hw ↦ by
    by_cases h0 : c w = 0
    · simp only [h0, Nat.cast_zero, zero_mul]; linarith
    have hc_lt : c w - 1 < K := by
      have : c w ≤ K := (Finset.card_le_univ (slice w)).trans_eq (Fintype.card_fin K)
      omega
    let k₀ : Fin K := ⟨c w - 1, hc_lt⟩
    have hk₀ : k₀ ∈ slice w := by
      by_contra hnot
      have hsub : slice w ⊆ Finset.univ.filter fun k : Fin K ↦ (k : ℕ) < c w - 1 := fun k hk ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_ge fun hge ↦
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hlev_mono hge).trans_lt (Finset.mem_filter.mp hk).2⟩)⟩
      have hcard_lt : (Finset.univ.filter fun k : Fin K ↦ (k : ℕ) < c w - 1).card ≤ c w - 1 := by
        calc (Finset.univ.filter fun k : Fin K ↦ (k : ℕ) < c w - 1).card
            = ((Finset.univ.filter fun k : Fin K ↦ (k : ℕ) < c w - 1).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.range (c w - 1)).card := Finset.card_le_card fun _ ha ↦ by
              obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
          _ = c w - 1 := Finset.card_range _
      have : c w ≤ c w - 1 := (Finset.card_le_card hsub).trans hcard_lt
      omega
    have hlt := (Finset.mem_filter.mp hk₀).2
    have hcast : ((c w - 1 : ℕ) : ℝ) + 1 = c w := by
      have : 1 ≤ c w := Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0)
      rw [Nat.cast_sub this, Nat.cast_one]; ring
    dsimp [level, k₀] at hlt; rw [hcast] at hlt; linarith
  have hupper : ∀ w, w ≤ B → w + B ≤ ((c w : ℝ) + 1) * τ := fun w hw ↦ by
    by_cases hcK : c w < K
    · let k₁ : Fin K := ⟨c w, hcK⟩
      have hk₁ : k₁ ∉ slice w := fun hmem ↦ by
        have hsub : (Finset.univ.filter fun k : Fin K ↦ (k : ℕ) ≤ c w) ⊆ slice w := fun k hk ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hlev_mono (Finset.mem_filter.mp hk).2).trans_lt (Finset.mem_filter.mp hmem).2⟩
        have hcard_ge : c w + 1 ≤ (Finset.univ.filter fun k : Fin K ↦ (k : ℕ) ≤ c w).card := by
          calc c w + 1 = (Finset.range (c w + 1)).card := (Finset.card_range _).symm
            _ ≤ ((Finset.univ.filter fun k : Fin K ↦ (k : ℕ) ≤ c w).image Fin.val).card :=
                Finset.card_le_card fun j hj ↦ by
                  have hj_le : j ≤ c w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                  exact Finset.mem_image.mpr ⟨⟨j, hj_le.trans_lt hcK⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_le⟩, rfl⟩
            _ = _ := Finset.card_image_of_injective _ Fin.val_injective
        have : c w + 1 ≤ c w := hcard_ge.trans (Finset.card_le_card hsub)
        omega
      have hge := not_lt.mp (by simpa [slice] using hk₁)
      dsimp [level, k₁] at hge; linarith
    · have hceq : c w = K := le_antisymm
        ((Finset.card_le_univ (slice w)).trans_eq (Fintype.card_fin K)) (not_lt.mp hcK)
      rw [hceq]; linarith
  have hsub_uv : slice u ⊆ slice v := fun k hk ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans_le huv⟩
  have hsymm : symmDiff (slice u) (slice v) = slice v \ slice u := by
    ext k; simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun ⟨hu, hv⟩ ↦ False.elim (hv (hsub_uv hu))) id, Or.inr⟩
  have hcast : (((symmDiff (slice u) (slice v)).card : ℕ) : ℝ) = (c v : ℝ) - (c u : ℝ) := by
    rw [hsymm, Finset.card_sdiff_of_subset hsub_uv, Nat.cast_sub (Finset.card_le_card hsub_uv)]
  rw [hcast]; linarith [hlower u hu, hupper v hv]

private lemma abs_sub_le_slice_symmDiff {K : ℕ} {B τ : ℝ} (hτ : 0 < τ)
    (hK : 2 * B < ((K : ℝ) + 1) * τ) {u v : ℝ} (hu : |u| ≤ B) (hv : |v| ≤ B) :
    let level : Fin K → ℝ := fun k ↦ -B + ((k : ℕ) + 1 : ℝ) * τ
    let slice : ℝ → Finset (Fin K) := fun w ↦ Finset.univ.filter fun k : Fin K ↦ level k < w
    |u - v| ≤ τ + τ * ((symmDiff (slice u) (slice v)).card : ℝ) := by
  intro level slice
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
    exact card_slice_le_add_sub hτ hK (abs_le.mp hu).1 (abs_le.mp hv).2 huv
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu), symmDiff_comm]
    exact card_slice_le_add_sub hτ hK (abs_le.mp hv).1 (abs_le.mp hu).2 hvu

private lemma coveringNumber_toEmpiricalL2_le_ofReal {α : Type*} {ℱ : Set (α → ℝ)} {d n : ℕ}
    (hpdim : HasPseudoDimLe ℱ d) {B : ℝ} (hB : 0 < B) (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B)
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hεB : ε ≤ 2 * B) (x : Fin n → α) :
    (Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ) : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp 1 * ((d : ℝ) + 1) * (16 * Real.exp 1 * B ^ 2 / ε ^ 2) ^ d) := by
  classical
  let M : ℝ := Real.exp 1 * ((d : ℝ) + 1) * (16 * Real.exp 1 * B ^ 2 / ε ^ 2) ^ d
  have hM_nn : 0 ≤ M := by positivity
  refine (ENat.toENNReal_mono (Metric.coveringNumber_le_packingNumber _ _)).trans ?_
  refine TauCeti.packingNumber_le_of_forall_finset_card_le
    ENNReal.ofReal_ne_top fun S hS hsep ↦ ?_
  rw [← ENNReal.ofReal_natCast S.card]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · simpa using hM_nn
  let τ : ℝ := ε ^ 2 / (4 * B)
  have hτ : 0 < τ := by positivity
  let K : ℕ := ⌊2 * B / τ⌋₊
  have h2Bτ_eq : 2 * B / τ = 8 * B ^ 2 / ε ^ 2 := by
    dsimp [τ]; field_simp [hB.ne', hε.ne']; ring
  have hK_pos : 1 ≤ K := Nat.le_floor <| by
    rw [Nat.cast_one, h2Bτ_eq, one_le_div (sq_pos_of_pos hε)]
    nlinarith [sq_nonneg (2 * B - ε)]
  have hK_le : (K : ℝ) ≤ 8 * B ^ 2 / ε ^ 2 := (Nat.floor_le (by positivity)).trans_eq h2Bτ_eq
  have hK_lt : 2 * B < ((K : ℝ) + 1) * τ := by
    have := (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one (2 * B / τ))
    linarith
  let level : Fin K → ℝ := fun k ↦ -B + ((k : ℕ) + 1 : ℝ) * τ
  let slice : ℝ → Finset (Fin K) := fun w ↦ Finset.univ.filter fun k : Fin K ↦ level k < w
  let Φ : (α → ℝ) → Finset (Fin n × Fin K) :=
    fun f ↦ Finset.univ.filter fun p : Fin n × Fin K ↦ level p.2 < f (x p.1)
  have hrep : ∀ u : EmpiricalL2 x, ∃ f : α → ℝ, u ∈ S → f ∈ ℱ ∧ toEmpiricalL2 x f = u :=
    fun u ↦ if hu : u ∈ S then let ⟨f, hf, heq⟩ := hS hu; ⟨f, fun _ ↦ ⟨hf, heq⟩⟩
    else ⟨0, fun h ↦ False.elim (hu h)⟩
  choose rep hrep_spec using hrep
  have hhamm_eq : ∀ f g : α → ℝ, (symmDiff (Φ f) (Φ g)).card =
      ∑ i : Fin n, (symmDiff (slice (f (x i))) (slice (g (x i)))).card := fun f g ↦ by
    have hc1 : (symmDiff (Φ f) (Φ g)).card =
        ∑ p : Fin n × Fin K, if p ∈ symmDiff (Φ f) (Φ g) then 1 else 0 := by
      rw [← Finset.card_filter]; congr 1; ext p; simp
    have hc2 : ∀ i : Fin n, (symmDiff (slice (f (x i))) (slice (g (x i)))).card =
        ∑ k : Fin K, if k ∈ symmDiff (slice (f (x i))) (slice (g (x i))) then 1 else 0 :=
      fun i ↦ by rw [← Finset.card_filter]; congr 1; ext k; simp
    rw [hc1, Fintype.sum_prod_type]; simp_rw [hc2]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Φ, slice, Finset.mem_symmDiff]
  have hsep_pair : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      (n : ℝ) < ((symmDiff (Φ (rep u)) (Φ (rep v))).card : ℝ) := by
    intro u hu v hv huv
    obtain ⟨hfu_mem, hfu_eq⟩ := hrep_spec u hu
    obtain ⟨hfv_mem, hfv_eq⟩ := hrep_spec v hv
    have hed : ((Real.toNNReal ε : ℝ≥0) : ℝ≥0∞) < edist u v := hsep hu hv huv
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal ε hε.le] at hed
    have hdist : ε < empiricalL2Dist x (rep u) (rep v) := by
      have hlt := lt_of_not_ge fun hle ↦ hed.not_ge (ENNReal.ofReal_le_ofReal hle)
      rwa [← hfu_eq, ← hfv_eq, dist_toEmpiricalL2] at hlt
    have hsq : ε ^ 2 < empiricalExpectation x (fun a ↦ (rep u a - rep v a) ^ 2) := by
      rw [← empiricalL2Dist_sq]
      exact pow_lt_pow_left₀ hdist hε.le (by decide)
    rw [empiricalExpectation_def, Fintype.card_fin] at hsq
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum_sq : (n : ℝ) * ε ^ 2 < ∑ i : Fin n, (rep u (x i) - rep v (x i)) ^ 2 :=
      (lt_inv_mul_iff₀ hn_pos).mp hsq
    have hsum_abs :
        ∑ i : Fin n, (rep u (x i) - rep v (x i)) ^ 2 ≤
          (2 * B) * ∑ i : Fin n, |rep u (x i) - rep v (x i)| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hbd : |rep u (x i) - rep v (x i)| ≤ 2 * B :=
        (abs_sub _ _).trans (by linarith [hbdd (rep u) hfu_mem (x i), hbdd (rep v) hfv_mem (x i)])
      calc (rep u (x i) - rep v (x i)) ^ 2
          = |rep u (x i) - rep v (x i)| * |rep u (x i) - rep v (x i)| := by rw [← sq_abs, sq]
        _ ≤ (2 * B) * |rep u (x i) - rep v (x i)| :=
            mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
    have hsum_gt : (n : ℝ) * (2 * τ) < ∑ i : Fin n, |rep u (x i) - rep v (x i)| := by
      have h2τ : 2 * τ = ε ^ 2 / (2 * B) := by dsimp [τ]; field_simp [hB.ne']; norm_num
      rw [h2τ, mul_div_assoc']
      exact (div_lt_iff₀' (by positivity : (0 : ℝ) < 2 * B)).mpr (hsum_sq.trans_le hsum_abs)
    have hsum_slice : ∑ i : Fin n, |rep u (x i) - rep v (x i)| ≤
        (n : ℝ) * τ + τ * ((symmDiff (Φ (rep u)) (Φ (rep v))).card : ℝ) := by
      calc ∑ i : Fin n, |rep u (x i) - rep v (x i)|
          ≤ ∑ i : Fin n, (τ + τ *
              ((symmDiff (slice (rep u (x i))) (slice (rep v (x i)))).card : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦
              abs_sub_le_slice_symmDiff hτ hK_lt (hbdd _ hfu_mem _) (hbdd _ hfv_mem _)
        _ = (n : ℝ) * τ + τ *
            ∑ i : Fin n, ((symmDiff (slice (rep u (x i))) (slice (rep v (x i)))).card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum]
        _ = (n : ℝ) * τ + τ * ((symmDiff (Φ (rep u)) (Φ (rep v))).card : ℝ) := by
            congr 2; exact_mod_cast (hhamm_eq (rep u) (rep v)).symm
    nlinarith
  have hΦ_inj : Set.InjOn (fun u ↦ Φ (rep u)) S := fun u hu v hv heq ↦ by
    by_contra hne
    have hlt := hsep_pair u hu v hv hne
    dsimp only at heq
    rw [heq, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty, Nat.cast_zero] at hlt
    linarith [(Nat.cast_pos.mpr hn : (0 : ℝ) < n)]
  let 𝒜 : Finset (Finset (Fin n × Fin K)) := S.image (fun u ↦ Φ (rep u))
  have h𝒜_sep : Finset.IsHammingSeparated (n : ℝ) 𝒜 := fun A hA B hB hAB ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hB
    exact hsep_pair u hu v hv fun huv ↦ hAB (congrArg (fun z ↦ Φ (rep z)) huv)
  have h𝒜_vc : 𝒜.vcDim ≤ d := by
    by_contra! hd_lt
    have h𝒜_ne : 𝒜.Nonempty := hS_ne.image _
    obtain ⟨T, hT_card, hT_shat⟩ := Finset.exists_shatters_card_eq_vcDim h𝒜_ne
    obtain ⟨T', hT'T, hT'_card⟩ := Finset.exists_subset_card_eq (by omega : d + 1 ≤ T.card)
    have hshat' : 𝒜.Shatters T' := hT_shat.mono_right hT'T
    let e : Fin (d + 1) ≃ T' :=
      (Fintype.equivFinOfCardEq (by simpa using hT'_card)).symm
    refine hasPseudoDimLe_iff.mp hpdim (fun j ↦ x (e j).1.1) (fun j ↦ level (e j).1.2)
      fun γ ↦ ?_
    let U : Finset (Fin n × Fin K) :=
      (Finset.univ.filter fun j : Fin (d + 1) ↦ γ j = true).image fun j ↦ (e j).1
    obtain ⟨A, hA, hTA⟩ := hshat' fun p hp ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp; exact (e j).2
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hA
    refine ⟨rep u, (hrep_spec u hu).1, fun j ↦ ?_⟩
    have he_inj : Function.Injective (fun i : Fin (d + 1) ↦ (e i).1) :=
      Subtype.val_injective.comp e.injective
    have hmem1 : level (e j).1.2 < rep u (x (e j).1.1) ↔ (e j).1 ∈ Φ (rep u) := by
      simp [Φ]
    have hmem2 : (e j).1 ∈ Φ (rep u) ↔ (e j).1 ∈ T' ∩ Φ (rep u) := by simp [(e j).2]
    have hmem3 : (e j).1 ∈ U ↔ γ j = true := by
      simp only [U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, heq⟩ ↦ (he_inj heq) ▸ hi, fun hj ↦ ⟨j, hj, rfl⟩⟩
    exact hmem1.trans (hmem2.trans ((congrArg (fun W ↦ (e j).1 ∈ W) hTA).to_iff.trans hmem3))
  have hX_card : (Finset.univ : Finset (Fin n × Fin K)).card = n * K := by simp
  have hhsX : (n : ℝ) ≤ 2 * Real.exp 1 * ((Finset.univ : Finset (Fin n × Fin K)).card : ℝ) := by
    rw [hX_card, Nat.cast_mul]
    have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hK_real : (1 : ℝ) ≤ K := by exact_mod_cast hK_pos
    have h1 : (1 : ℝ) ≤ 2 * Real.exp 1 * (K : ℝ) := by nlinarith
    calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) * (2 * Real.exp 1 * (K : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
      _ = 2 * Real.exp 1 * ((n : ℝ) * (K : ℝ)) := by ring
  have hhaus := h𝒜_sep.card_le_haussler (Finset.subset_univ _) h𝒜_vc
    (Nat.cast_pos.mpr hn) hhsX
  have hcard_eq : 𝒜.card = S.card := Finset.card_image_of_injOn hΦ_inj
  rw [hcard_eq] at hhaus
  refine hhaus.trans ?_
  rw [hX_card, Nat.cast_mul]
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hbase : 2 * Real.exp 1 * ((n : ℝ) * (K : ℝ)) / (n : ℝ) ≤
      16 * Real.exp 1 * B ^ 2 / ε ^ 2 := by
    rw [show 2 * Real.exp 1 * ((n : ℝ) * (K : ℝ)) / (n : ℝ) = 2 * Real.exp 1 * (K : ℝ) by
      field_simp [hn_ne]]
    calc 2 * Real.exp 1 * (K : ℝ) ≤ 2 * Real.exp 1 * (8 * B ^ 2 / ε ^ 2) := by gcongr
      _ = 16 * Real.exp 1 * B ^ 2 / ε ^ 2 := by ring
  gcongr

/-- Finiteness of the empirical $L^2(P_n)$ covering number at every positive radius `ε > 0` for
uniformly bounded function classes of finite pseudo-dimension. -/
theorem HasPseudoDimLe.coveringNumber_toEmpiricalL2_ne_top_haussler {α : Type*} {ℱ : Set (α → ℝ)}
    {d n : ℕ} (hpdim : HasPseudoDimLe ℱ d) {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B)
    {ε : ℝ} (hε : 0 < ε) (x : Fin n → α) :
    Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ) ≠ ⊤ := by
  by_cases hεB : 2 * B ≤ ε
  · exact ne_top_of_le_ne_top (by norm_num)
      (coveringNumber_toEmpiricalL2_le_one_of_two_mul_le hB hbdd hεB x)
  · have hε_lt : ε < 2 * B := lt_of_not_ge hεB
    have hB_pos : 0 < B := by linarith
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hle : Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ) ≤ 1 :=
        Metric.coveringNumber_le_one_of_ediam_le <| Metric.ediam_le <| by
          rintro _ ⟨f, _, rfl⟩ _ ⟨g, _, rfl⟩
          simp [edist_dist]
      exact ne_top_of_le_ne_top (by norm_num) hle
    · have hcov_enn := coveringNumber_toEmpiricalL2_le_ofReal hpdim hB_pos hbdd hn hε hε_lt.le x
      intro htop
      rw [htop, ENat.toENNReal_top] at hcov_enn
      exact ENNReal.ofReal_ne_top (top_unique hcov_enn)

/-- **Log-$n$-free Haussler $L^2(P_n)$ covering bound**: for any function class `ℱ` with
`HasPseudoDimLe ℱ d` uniformly bounded by `B > 0`, any sample size `n ≥ 1`, and any scale
`0 < ε ≤ 2 * B`, the empirical $L^2(P_n)$ covering number satisfies
`N(ε, ℱ|_x, L^2(P_n)) ≤ e(d + 1)(16 e B^2 / ε^2)^d`, with no `log n` dependence. -/
theorem HasPseudoDimLe.coveringNumber_toEmpiricalL2_le_haussler {α : Type*} {ℱ : Set (α → ℝ)}
    {d n : ℕ} (hpdim : HasPseudoDimLe ℱ d) {B : ℝ} (hB : 0 < B) (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B)
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hεB : ε ≤ 2 * B) (x : Fin n → α) :
    ((Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ)).toNat : ℝ) ≤
      Real.exp 1 * ((d : ℝ) + 1) * (16 * Real.exp 1 * B ^ 2 / ε ^ 2) ^ d := by
  have hcov_enn := coveringNumber_toEmpiricalL2_le_ofReal hpdim hB hbdd hn hε hεB x
  have hcov_ne_top := hpdim.coveringNumber_toEmpiricalL2_ne_top_haussler hB.le hbdd hε x
  have hnat_enn :
      ((Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ)).toNat : ℝ≥0∞) ≤
        ENNReal.ofReal (Real.exp 1 * ((d : ℝ) + 1) * (16 * Real.exp 1 * B ^ 2 / ε ^ 2) ^ d) := by
    rwa [← ENat.toENNReal_coe, ENat.natCast_toNat hcov_ne_top]
  simpa [ENNReal.toReal_ofReal (by positivity :
    0 ≤ Real.exp 1 * ((d : ℝ) + 1) * (16 * Real.exp 1 * B ^ 2 / ε ^ 2) ^ d)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hnat_enn

end ProbabilityTheory

/-! ### 3. Log-$n$-Free Dudley Chaining, Rademacher, and PAC Deviation Bounds -/

namespace ProbabilityTheory

private lemma log_four_mul_exp_one_le : Real.log (4 * Real.exp 1) ≤ 3 := by
  have h4 : (4 : ℝ) < Real.exp 2 := by
    have hexp : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq : (4 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hsq
  have hl4 : Real.log 4 < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr h4
  rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
  linarith

private lemma sqrt_log_coveringNumber_le {α : Type*} {ℱ : Set (α → ℝ)} {d n : ℕ}
    (hpdim : HasPseudoDimLe ℱ d) {B : ℝ} (hB : 0 < B) (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B)
    (hn : 1 ≤ n) (hne : ℱ.Nonempty) (x : Fin n → α) {ε : ℝ} (hε : ε ∈ Set.Ioc 0 (2 * B)) :
    √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ)).toNat : ℝ)) ≤
      2 * √((d : ℝ) + 1) +
        2 * √(d : ℝ) * (2 * B) ^ (1 / 4 : ℝ) * ε ^ (-(1 / 4 : ℝ)) := by
  let N : ℝ := ((Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ)).toNat : ℝ)
  have hcov_pos : 0 < Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ) :=
    Metric.coveringNumber_pos_iff.mpr (hne.image _)
  have hcov_ne_top := hpdim.coveringNumber_toEmpiricalL2_ne_top_haussler hB.le hbdd hε.1 x
  have hN_pos : (1 : ℝ) ≤ N := by
    have h1 : 1 ≤ (Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ)).toNat :=
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦
        hcov_pos.ne' ((ENat.natCast_toNat hcov_ne_top).symm.trans (by simp [h0])))
    dsimp [N]; exact_mod_cast h1
  have hN_le := hpdim.coveringNumber_toEmpiricalL2_le_haussler hB hbdd hn hε.1 hε.2 x
  let u : ℝ := 2 * B / ε
  have hu_pos : 0 < u := div_pos (by positivity) hε.1
  have hbase : 16 * Real.exp 1 * B ^ 2 / ε ^ 2 = 4 * Real.exp 1 * u ^ 2 := by
    dsimp [u]; field_simp [hε.1.ne']; ring
  rw [hbase] at hN_le
  have hlog_N : Real.log N ≤ 4 * ((d : ℝ) + 1) + 4 * (d : ℝ) * u ^ (1 / 2 : ℝ) := by
    have h1 := Real.log_le_log (by linarith [hN_pos]) hN_le
    have h2 : Real.log (Real.exp 1 * ((d : ℝ) + 1) * (4 * Real.exp 1 * u ^ 2) ^ d) =
        1 + Real.log ((d : ℝ) + 1) + (d : ℝ) * (Real.log (4 * Real.exp 1) + 2 * Real.log u) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_pow,
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; ring
    have hd_log : Real.log ((d : ℝ) + 1) ≤ (d : ℝ) :=
      (Real.log_le_log (by positivity) (Real.add_one_le_exp (d : ℝ))).trans_eq (Real.log_exp _)
    have hu_log : Real.log u ≤ 2 * u ^ (1 / 2 : ℝ) := by
      have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos (1 / 2 : ℝ))
      rw [Real.log_rpow hu_pos] at hsub
      linarith
    have hconst_le := log_four_mul_exp_one_le
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hsqrt_le : √(Real.log N) ≤ √(4 * ((d : ℝ) + 1)) + √(4 * (d : ℝ) * u ^ (1 / 2 : ℝ)) :=
    (Real.sqrt_le_sqrt hlog_N).trans (Real.sqrt_add_le_add_sqrt _ _)
  have hterm1 : √(4 * ((d : ℝ) + 1)) = 2 * √((d : ℝ) + 1) := by
    rw [show (4 : ℝ) * ((d : ℝ) + 1) = (2 : ℝ) ^ 2 * ((d : ℝ) + 1) by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hterm2 : √(4 * (d : ℝ) * u ^ (1 / 2 : ℝ)) =
      2 * √(d : ℝ) * (2 * B) ^ (1 / 4 : ℝ) * ε ^ (-(1 / 4 : ℝ)) := by
    rw [show (4 : ℝ) * (d : ℝ) * u ^ (1 / 2 : ℝ) =
        (2 : ℝ) ^ 2 * (d : ℝ) * u ^ (1 / 2 : ℝ) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hurpow : √(u ^ (1 / 2 : ℝ)) = (2 * B) ^ (1 / 4 : ℝ) * ε ^ (-(1 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu_pos.le,
        show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num,
        show u = 2 * B / ε from rfl, Real.div_rpow (by positivity) hε.1.le, div_eq_mul_inv,
        ← Real.rpow_neg hε.1.le]
    rw [hurpow]; ring
  exact hsqrt_le.trans_eq (by rw [hterm1, hterm2])

/-- **Log-$n$-free Dudley entropy integral bound**: for every finite class `S` with
`HasPseudoDimLe (S : Set _) d` and uniform bound `|f a| ≤ B`, the $L^2(P_n)$ Dudley entropy
integral over `(0, 2B]` satisfies `dudleyEntropyIntegral (2 * B) (toEmpiricalL2 x '' S) ≤
10 * B * √(d + 1)`, independent of sample size `n`. -/
theorem HasPseudoDimLe.dudleyEntropyIntegral_toEmpiricalL2_le {α : Type*} {S : Finset (α → ℝ)}
    {d n : ℕ} (hpdim : HasPseudoDimLe (S : Set (α → ℝ)) d) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ f ∈ S, ∀ a, |f a| ≤ B) (hn : 1 ≤ n) (x : Fin n → α) :
    dudleyEntropyIntegral (2 * B) (toEmpiricalL2 x '' (S : Set (α → ℝ))) ≤
      10 * B * √((d : ℝ) + 1) := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp only [Finset.coe_empty, image_empty, dudleyEntropyIntegral_empty]; positivity
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · simp
  rw [dudleyEntropyIntegral_eq_intervalIntegral (by positivity)]
  let g : ℝ → ℝ := fun ε ↦
    2 * √((d : ℝ) + 1) + 2 * √(d : ℝ) * (2 * B) ^ (1 / 4 : ℝ) * ε ^ (-(1 / 4 : ℝ))
  have hint_lhs : IntegrableOn
      (fun ε : ℝ ↦ √(Real.log
        ((Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' (S : Set (α → ℝ)))).toNat :
          ℝ))) (Set.Ioc 0 (2 * B)) :=
    integrableOn_dudleyEntropyIntegrand_of_finite (S.finite_toSet.image _) (2 * B)
  have hint_rpow : IntervalIntegrable (fun ε : ℝ ↦ ε ^ (-(1 / 4 : ℝ))) volume 0 (2 * B) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 / 4 : ℝ))
  have hint_rhs : IntervalIntegrable g volume 0 (2 * B) :=
    intervalIntegrable_const.add (hint_rpow.const_mul _)
  have hmono :
      (∫ ε in (0 : ℝ)..(2 * B),
        √(Real.log ((Metric.coveringNumber (Real.toNNReal ε)
          (toEmpiricalL2 x '' (S : Set (α → ℝ)))).toNat : ℝ))) ≤
        ∫ ε in (0 : ℝ)..(2 * B), g ε := by
    rw [intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_of_le (by positivity)]
    refine setIntegral_mono_on hint_lhs
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp hint_rhs)
      measurableSet_Ioc fun ε hε ↦
      sqrt_log_coveringNumber_le hpdim hB_pos (fun f hf ↦ hbdd f (Finset.mem_coe.mp hf)) hn
        (Finset.coe_nonempty.mpr hSne) x hε
  have hcalc : ∫ ε in (0 : ℝ)..(2 * B), g ε =
      (2 * B) * (2 * √((d : ℝ) + 1)) +
        2 * √(d : ℝ) * (2 * B) ^ (1 / 4 : ℝ) * ((2 * B) ^ (3 / 4 : ℝ) / (3 / 4 : ℝ)) := by
    dsimp [g]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hint_rpow.const_mul _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 4 : ℝ))),
      show -(1 / 4 : ℝ) + 1 = 3 / 4 by norm_num, Real.zero_rpow (by norm_num), sub_zero]
  have hrpow_prod : (2 * B) ^ (1 / 4 : ℝ) * (2 * B) ^ (3 / 4 : ℝ) = 2 * B := by
    rw [← Real.rpow_add (by positivity : 0 < 2 * B), show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num,
      Real.rpow_one]
  have hsqrt_d : √(d : ℝ) ≤ √((d : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  refine hmono.trans ?_
  rw [hcalc]
  calc (2 * B) * (2 * √((d : ℝ) + 1)) +
        2 * √(d : ℝ) * (2 * B) ^ (1 / 4 : ℝ) * ((2 * B) ^ (3 / 4 : ℝ) / (3 / 4 : ℝ))
      = 4 * B * √((d : ℝ) + 1) +
          (8 / 3 : ℝ) * √(d : ℝ) * ((2 * B) ^ (1 / 4 : ℝ) * (2 * B) ^ (3 / 4 : ℝ)) := by ring
    _ = 4 * B * √((d : ℝ) + 1) + (16 / 3 : ℝ) * B * √(d : ℝ) := by rw [hrpow_prod]; ring
    _ ≤ 4 * B * √((d : ℝ) + 1) + (16 / 3 : ℝ) * B * √((d : ℝ) + 1) := by gcongr
    _ ≤ 10 * B * √((d : ℝ) + 1) := by nlinarith [Real.sqrt_nonneg ((d : ℝ) + 1)]

private lemma tendsto_sup'_range_rad {ι : Type*} (u : ℕ → ι) (φ : ι → ℝ)
    (hbdd : BddAbove (Set.range fun k ↦ φ (u k))) :
    Tendsto
      (fun m : ℕ ↦ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one fun k ↦ φ (u k))
      atTop (𝓝 (sSup (Set.range fun k ↦ φ (u k)))) :=
  tendsto_atTop_isLUB (fun _ _ hmn ↦ Finset.sup'_mono (fun k ↦ φ (u k))
    (Finset.range_mono (Nat.add_le_add_right hmn 1)) Finset.nonempty_range_add_one)
    ⟨by rintro _ ⟨m, rfl⟩; exact (Finset.sup'_le_iff _ _).mpr fun k _ ↦ le_csSup hbdd ⟨k, rfl⟩,
     fun _ hb ↦ csSup_le (Set.range_nonempty _) fun _ ⟨k, h⟩ ↦
       h ▸ (Finset.le_sup' (fun m ↦ φ (u m))
         (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (hb ⟨k, rfl⟩)⟩

/-- **Log-$n$-free empirical Rademacher complexity bound from pseudo-dimension**:
for any pointwise-separable class `ℱ` with `HasPseudoDimLe ℱ d` uniformly bounded by `B ≥ 0`,
`empiricalRademacherComplexity ℱ x ≤ 120 * B * √((d + 1) / n)` for all `n ≥ 1` and
`x : Fin n → α`. -/
theorem HasPseudoDimLe.empiricalRademacherComplexity_le_of_pseudoDim {α : Type*} {ℱ : Set (α → ℝ)}
    {d n : ℕ} (hpdim : HasPseudoDimLe ℱ d) (hsep : HasCountablePointwiseDense ℱ) {B : ℝ}
    (hB : 0 ≤ B) (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B) (hn : 1 ≤ n) (x : Fin n → α) :
    empiricalRademacherComplexity ℱ x ≤ 120 * B * √(((d : ℝ) + 1) / (n : ℝ)) := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · simp only [empiricalRademacherComplexity_empty]; positivity
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨ℱ₀, hsub, hcnt, hdense⟩ := hsep
  have hne₀ : ℱ₀.Nonempty := let ⟨f, hf⟩ := hne; let ⟨u, hu, _⟩ := hdense f hf; ⟨u 0, hu 0⟩
  rw [empiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hdense x]
  classical
  obtain ⟨g, hg_eq⟩ := hcnt.exists_eq_range hne₀
  let S : ℕ → Finset (α → ℝ) := fun m ↦ (Finset.range (m + 1)).image g
  have hS_ne : ∀ m, (S m).Nonempty := fun _ ↦
    Finset.Nonempty.image Finset.nonempty_range_add_one g
  have hS_sub : ∀ m, (S m : Set (α → ℝ)) ⊆ ℱ := fun m _ hf ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hf
    exact hsub (hg_eq ▸ mem_range_self k)
  have hstep : ∀ m, empiricalRademacherComplexity (S m : Set (α → ℝ)) x ≤
      120 * B * √(((d : ℝ) + 1) / (n : ℝ)) := fun m ↦ by
    have hdud_rad := empiricalRademacherComplexity_finset_le_dudleyEntropyIntegral x (hS_ne m)
      (by positivity : 0 ≤ 2 * B) fun f hf g' hg' ↦
        empiricalL2Dist_le_two_mul_of_bdd x hB (hbdd f (hS_sub m hf)) (hbdd g' (hS_sub m hg'))
    have hdud_ent := (hpdim.mono_left (hS_sub m)).dudleyEntropyIntegral_toEmpiricalL2_le hB
      (fun f hf ↦ hbdd f (hS_sub m hf)) hn x
    have hmul : 12 / √(Fintype.card (Fin n) : ℝ) * (10 * B * √((d : ℝ) + 1)) =
        120 * B * √(((d : ℝ) + 1) / (n : ℝ)) := by
      rw [Fintype.card_fin, Real.sqrt_div (by positivity)]; ring
    exact hdud_rad.trans ((mul_le_mul_of_nonneg_left hdud_ent (by positivity)).trans_eq hmul)
  let rad : (Fin n → ℤˣ) → (α → ℝ) → ℝ :=
    fun ε f ↦ (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)
  have htend_ε : ∀ ε : Fin n → ℤˣ,
      Tendsto (fun m ↦ (S m).sup' (hS_ne m) (rad ε)) atTop (𝓝 (sSup (rad ε '' ℱ₀))) :=
    fun ε ↦ by
      have hsup_eq : (fun m : ℕ ↦ (S m).sup' (hS_ne m) (rad ε)) = fun m ↦
          (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one fun k ↦ rad ε (g k) :=
        funext fun m ↦ by simp [S, Finset.sup'_image]
      have himg_eq : rad ε '' ℱ₀ = Set.range fun k ↦ rad ε (g k) := by
        rw [hg_eq, ← Set.range_comp]; rfl
      rw [hsup_eq, himg_eq]
      refine tendsto_sup'_range_rad g (rad ε) ⟨B, fun _ ⟨k, hk⟩ ↦ hk ▸ ?_⟩
      have hfk : g k ∈ ℱ := hsub (hg_eq ▸ mem_range_self k)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsum_le : |∑ i : Fin n, ((ε i : ℤ) : ℝ) * g k (x i)| ≤ (n : ℝ) * B := by
        calc |∑ i : Fin n, ((ε i : ℤ) : ℝ) * g k (x i)|
            ≤ ∑ i : Fin n, |((ε i : ℤ) : ℝ) * g k (x i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ ↦ by
              rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, hbdd (g k) hfk (x i)]
          _ = (n : ℝ) * B := by simp
      calc rad ε (g k) ≤ |rad ε (g k)| := le_abs_self _
        _ = (n : ℝ)⁻¹ * |∑ i : Fin n, ((ε i : ℤ) : ℝ) * g k (x i)| := by
            rw [abs_mul, Fintype.card_fin, abs_of_pos (inv_pos.mpr hn_pos)]
        _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * B) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
        _ = B := by field_simp [hn_pos.ne']
  have htend : Tendsto (fun m ↦ empiricalRademacherComplexity (S m : Set (α → ℝ)) x) atTop
      (𝓝 (empiricalRademacherComplexity ℱ₀ x)) := by
    let _ := Classical.decEq (Fin n)
    simp_rw [empiricalRademacherComplexity_def]
    have hrew : ∀ m : ℕ,
        (𝔼 ε : Fin n → ℤˣ, sSup (rad ε '' (S m : Set (α → ℝ)))) =
          𝔼 ε : Fin n → ℤˣ, (S m).sup' (hS_ne m) (rad ε) := fun m ↦
      Finset.expect_congr rfl fun ε _ ↦ (Finset.sup'_eq_csSup_image (S m) (hS_ne m) (rad ε)).symm
    change Tendsto (fun m ↦ 𝔼 ε : Fin n → ℤˣ, sSup (rad ε '' (S m : Set (α → ℝ)))) atTop
      (𝓝 (𝔼 ε : Fin n → ℤˣ, sSup (rad ε '' ℱ₀)))
    simp_rw [hrew, Fintype.expect_eq_sum_div_card]
    exact (tendsto_finsetSum Finset.univ fun ε _ ↦ htend_ε ε).div_const _
  exact le_of_tendsto htend (Eventually.of_forall hstep)

/-- **Log-$n$-free population Rademacher complexity bound from pseudo-dimension**. -/
theorem HasPseudoDimLe.populationRademacherComplexity_le_of_pseudoDim {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)} {d n : ℕ}
    (hpdim : HasPseudoDimLe ℱ d) (hsep : HasCountablePointwiseDense ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B)
    (hn : 1 ≤ n) :
    populationRademacherComplexity (Fin n) P ℱ ≤ 120 * B * √(((d : ℝ) + 1) / (n : ℝ)) := by
  obtain ⟨ℱ₀, hsub, hcnt, hdense⟩ := hsep
  rw [populationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub hbdd hdense,
    populationRademacherComplexity_def]
  refine (integral_mono
    (integrable_empiricalRademacherComplexity_of_bdd P hcnt (fun f hf ↦ hmeas f (hsub hf)) hB
      (fun f hf ↦ hbdd f (hsub hf)))
    (integrable_const (120 * B * √(((d : ℝ) + 1) / (n : ℝ)))) fun x ↦ ?_).trans_eq
    (by simp [probReal_univ])
  rw [← empiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hdense x]
  exact hpdim.empiricalRademacherComplexity_le_of_pseudoDim ⟨ℱ₀, hsub, hcnt, hdense⟩ hB hbdd hn x

/-- **Log-$n$-free PAC uniform deviation bound from pseudo-dimension**:
for any symmetric (`-ℱ = ℱ`), pointwise-separable, uniformly `B`-bounded measurable class `ℱ`
with `HasPseudoDimLe ℱ d`, with `P^n`-probability at least `1 - δ` (`0 < δ ≤ 1`, `n ≥ 1`),
`empiricalSupDiscrepancy P ℱ x ≤ 240 * B * √((d + 1) / n) + B * √(2 * log (2 / δ) / n)`. -/
theorem HasPseudoDimLe.measureReal_empiricalSupDiscrepancy_le_pac {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    {ℱ : Set (α → ℝ)} {d : ℕ} (hpdim : HasPseudoDimLe ℱ d) (hsym : (-·) '' ℱ = ℱ)
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → α | empiricalSupDiscrepancy P ℱ x ≤
        240 * B * √(((d : ℝ) + 1) / (n : ℝ)) + B * √(2 * Real.log (2 / δ) / (n : ℝ))} := by
  have hbase :=
    measureReal_empiricalSupDiscrepancy_le_two_mul_absRad_add_ge P hn hsep hmeas hB hbdd hδ hδ1
  have habs_eq : absPopulationRademacherComplexity (Fin n) P ℱ =
      populationRademacherComplexity (Fin n) P ℱ := by
    simp_rw [absPopulationRademacherComplexity_def, populationRademacherComplexity_def,
      absEmpiricalRademacherComplexity_eq_of_neg_eq hsym]
  have hrad_bd := hpdim.populationRademacherComplexity_le_of_pseudoDim P hsep hmeas hB hbdd hn
  have hlog_le : Real.log (1 / δ) ≤ Real.log (2 / δ) :=
    Real.log_le_log (one_div_pos.mpr hδ) (div_le_div_of_nonneg_right (by norm_num) hδ.le)
  have htail_le : B * √(2 * Real.log (1 / δ) / (n : ℝ)) ≤
      B * √(2 * Real.log (2 / δ) / (n : ℝ)) := by gcongr
  refine hbase.trans (measureReal_mono fun x hx ↦ ?_)
  have hx' : empiricalSupDiscrepancy P ℱ x ≤
      2 * absPopulationRademacherComplexity (Fin n) P ℱ +
        B * √(2 * Real.log (1 / δ) / (n : ℝ)) := by simpa only [Set.mem_ofPred_eq] using hx
  rw [habs_eq] at hx'
  change empiricalSupDiscrepancy P ℱ x ≤ _
  linarith

end ProbabilityTheory

namespace NeuralNetwork

/-- **Log-$n$-free PAC uniform deviation bound for bounded Euclidean ReLU networks**, obtained by
combining Bartlett–Harvey–Liaw–Mehrabian (2019) pseudo-dimension, pointwise separability, sign
symmetry, and Haussler–Dudley chaining. -/
theorem measureReal_empiricalSupDiscrepancy_reluEuclidArchClass_bounded_le_pac {z : ℕ}
    (Φ₀ : ANN) (hin₀ : Φ₀.inDim = z) (hout₀ : Φ₀.outDim = 1) (hS : 2 ≤ Φ₀.paramCount)
    (P : Measure (EuclideanSpace ℝ (Fin z))) [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    {B : ℝ} (hB : 0 ≤ B) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let ℱ : Set (EuclideanSpace ℝ (Fin z) → ℝ) :=
      {f ∈ reluEuclidArchClass z Φ₀.dims | ∀ a, |f a| ≤ B}
    let d : ℕ := ⌊24 * (Φ₀.paramCount : ℝ) * (Φ₀.length : ℝ) * Real.log (Φ₀.paramCount : ℝ)⌋₊
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → EuclideanSpace ℝ (Fin z) |
        ProbabilityTheory.empiricalSupDiscrepancy P ℱ x ≤
          240 * B * √(((d : ℝ) + 1) / (n : ℝ)) + B * √(2 * Real.log (2 / δ) / (n : ℝ))} :=
  ProbabilityTheory.HasPseudoDimLe.measureReal_empiricalSupDiscrepancy_le_pac P hn
    ((ANN.hasPseudoDimLe_reluEuclidArchClass Φ₀ hin₀ hout₀ hS).mono_left
      (by rintro _ ⟨h1, _⟩; exact h1))
    (neg_image_reluEuclidArchClass_bounded_eq z Φ₀.dims B)
    (hasCountablePointwiseDense_reluEuclidArchClass_bounded z Φ₀.dims B)
    (fun _ h ↦ measurable_of_mem_reluEuclidArchClass h.1) hB (fun _ h ↦ h.2) hδ hδ1

end NeuralNetwork

/-! ### 4. Integral Probability Metrics, Hellinger Witnesses, and GAN Oracle Bounds -/

namespace Statistics

open InformationTheory ProbabilityTheory

section IPM

variable {α : Type*} [MeasurableSpace α]

/-- The **integral probability metric (IPM)** between measures `P` and `Q` over a discriminator
class `ℱ`: `D_ℱ(P, Q) := sSup { |∫ f dP - ∫ f dQ| | f ∈ ℱ }`. -/
@[expose] def ipmDist (ℱ : Set (α → ℝ)) (P Q : Measure α) : ℝ :=
  sSup ((fun f ↦ |∫ x, f x ∂P - ∫ x, f x ∂Q|) '' ℱ)

/-- Definitional expansion of `ipmDist`. -/
lemma ipmDist_def (ℱ : Set (α → ℝ)) (P Q : Measure α) :
    ipmDist ℱ P Q = sSup ((fun f ↦ |∫ x, f x ∂P - ∫ x, f x ∂Q|) '' ℱ) := rfl

/-- The IPM over an empty discriminator class is zero. -/
@[simp, grind =] theorem ipmDist_empty (P Q : Measure α) : ipmDist (∅ : Set (α → ℝ)) P Q = 0 := by
  simp [ipmDist_def]

/-- The IPM from any measure to itself is zero. -/
@[simp, grind =] theorem ipmDist_self (ℱ : Set (α → ℝ)) (P : Measure α) : ipmDist ℱ P P = 0 := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · simp
  · simp [ipmDist_def, hne]

/-- Symmetry of `ipmDist`. -/
theorem ipmDist_comm (ℱ : Set (α → ℝ)) (P Q : Measure α) : ipmDist ℱ P Q = ipmDist ℱ Q P := by
  rw [ipmDist_def, ipmDist_def]
  congr 1; ext r; simp only [mem_image]
  exact exists_congr fun f ↦ and_congr_right fun _ ↦ by rw [abs_sub_comm]

/-- Nonnegativity of `ipmDist`. -/
theorem ipmDist_nonneg (ℱ : Set (α → ℝ)) (P Q : Measure α) : 0 ≤ ipmDist ℱ P Q :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _

/-- Uniformly bounded classes produce `BddAbove` integral differences for finite measures. -/
theorem ipmDist_bddAbove_of_bdd (ℱ : Set (α → ℝ)) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B) :
    BddAbove ((fun f ↦ |∫ x, f x ∂P - ∫ x, f x ∂Q|) '' ℱ) := by
  refine ⟨B * P.real univ + B * Q.real univ, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  have hbd_int : ∀ (μ : Measure α) [IsFiniteMeasure μ], |∫ x, f x ∂μ| ≤ B * μ.real univ :=
    fun μ _ ↦ by
      by_cases hint : Integrable f μ
      · calc |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f
          _ ≤ ∫ _x, B ∂μ := integral_mono hint.abs (integrable_const B) (hbdd f hf)
          _ = B * μ.real univ := by simp [mul_comm]
      · rw [integral_undef hint, abs_zero]; positivity
  exact (abs_sub _ _).trans (add_le_add (hbd_int P) (hbd_int Q))

/-- Under `BddAbove`, every `f ∈ ℱ` has expectation difference at most `ipmDist ℱ P Q`. -/
theorem abs_integral_sub_integral_le_ipmDist {ℱ : Set (α → ℝ)} {P Q : Measure α}
    (hbdd : BddAbove ((fun f ↦ |∫ x, f x ∂P - ∫ x, f x ∂Q|) '' ℱ)) {f : α → ℝ} (hf : f ∈ ℱ) :
    |∫ x, f x ∂P - ∫ x, f x ∂Q| ≤ ipmDist ℱ P Q :=
  le_csSup hbdd ⟨f, hf, rfl⟩

/-- Least-upper-bound characterization of `ipmDist` against `c ≥ 0` under `BddAbove`. -/
theorem ipmDist_le_iff {ℱ : Set (α → ℝ)} {P Q : Measure α} {c : ℝ} (hc : 0 ≤ c)
    (hbdd : BddAbove ((fun f ↦ |∫ x, f x ∂P - ∫ x, f x ∂Q|) '' ℱ)) :
    ipmDist ℱ P Q ≤ c ↔ ∀ f ∈ ℱ, |∫ x, f x ∂P - ∫ x, f x ∂Q| ≤ c := by
  refine ⟨fun h _ hf ↦ (abs_integral_sub_integral_le_ipmDist hbdd hf).trans h, fun h ↦ ?_⟩
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · simpa using hc
  · exact csSup_le (hne.image _) fun _ ⟨g, hg, heq⟩ ↦ heq ▸ h g hg

/-- Triangle inequality for `ipmDist` when the intermediate differences are bounded above. -/
theorem ipmDist_triangle (ℱ : Set (α → ℝ)) (P Q R : Measure α)
    (hbddPQ : BddAbove ((fun f ↦ |∫ x, f x ∂P - ∫ x, f x ∂Q|) '' ℱ))
    (hbddQR : BddAbove ((fun f ↦ |∫ x, f x ∂Q - ∫ x, f x ∂R|) '' ℱ)) :
    ipmDist ℱ P R ≤ ipmDist ℱ P Q + ipmDist ℱ Q R := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · simp
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨f, hf, rfl⟩
  calc |∫ x, f x ∂P - ∫ x, f x ∂R|
      ≤ |∫ x, f x ∂P - ∫ x, f x ∂Q| + |∫ x, f x ∂Q - ∫ x, f x ∂R| := abs_sub_le ..
    _ ≤ ipmDist ℱ P Q + ipmDist ℱ Q R :=
        add_le_add (abs_integral_sub_integral_le_ipmDist hbddPQ hf)
          (abs_integral_sub_integral_le_ipmDist hbddQR hf)

/-- Total-variation upper bound on `ipmDist`: for uniformly `B`-bounded measurable `ℱ` and
probability measures `P, Q`, `ipmDist ℱ P Q ≤ 2 * B * probTvDist P Q`. -/
theorem ipmDist_le_two_mul_probTvDist {ℱ : Set (α → ℝ)} (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hmeas : ∀ f ∈ ℱ, Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B) :
    ipmDist ℱ P Q ≤ 2 * B * probTvDist P Q := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · simp only [ipmDist_empty]
    exact mul_nonneg (mul_nonneg zero_le_two hB) (probTvDist_nonneg P Q)
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨f, hf, rfl⟩
  exact abs_integral_sub_integral_le_two_mul_probTvDist P Q (hmeas f hf) hB
    (ae_of_all P (hbdd f hf)) (ae_of_all Q (hbdd f hf))

/-- Exact identification of `ipmDist` at the empirical measure `empiricalMeasureOfFintype x` with
`empiricalSupDiscrepancy P ℱ x`. -/
theorem ipmDist_empiricalMeasureOfFintype_eq {κ : Type*} [Fintype κ] [Nonempty κ]
    {ℱ : Set (α → ℝ)} (hmeas : ∀ f ∈ ℱ, Measurable f) (P : Measure α) (x : κ → α) :
    ipmDist ℱ (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) P =
      empiricalSupDiscrepancy P ℱ x := by
  rw [ipmDist_def, empiricalSupDiscrepancy_def]
  congr 1; ext r; simp only [mem_image]
  refine exists_congr fun f ↦ and_congr_right fun hf ↦ ?_
  rw [integral_empiricalMeasureOfFintype_eq_empiricalExpectation (hmeas f hf).stronglyMeasurable]

private lemma integrable_of_abs_le (ν : Measure α) [IsFiniteMeasure ν] {f : α → ℝ}
    (hf : Measurable f) {B : ℝ} (hbd : ∀ x, |f x| ≤ B) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all ν fun x ↦ by
    simpa [Real.norm_eq_abs] using hbd x)

private lemma abs_integral_sub_le_of_abs_le (ν : Measure α) [IsProbabilityMeasure ν]
    {g f : α → ℝ} (hg : Integrable g ν) (hf : Integrable f ν) {ε : ℝ}
    (hbd : ∀ x, |g x - f x| ≤ ε) : |∫ x, g x ∂ν - ∫ x, f x ∂ν| ≤ ε := by
  rw [← integral_sub hg hf]
  calc |∫ x, (g x - f x) ∂ν|
      ≤ ∫ x, |g x - f x| ∂ν := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x ↦ g x - f x)
    _ ≤ ∫ _x, ε ∂ν := integral_mono (hg.sub hf).abs (integrable_const ε) hbd
    _ = ε := by simp

private lemma integral_sub_le_two_mul_add_ipmDist {ℱ : Set (α → ℝ)}
    (hmeas : ∀ f ∈ ℱ, Measurable f) {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B)
    (PStar PHat : Measure α) [IsProbabilityMeasure PStar] [IsProbabilityMeasure PHat]
    {g : α → ℝ} (hg_star : Integrable g PStar) (hg_hat : Integrable g PHat) {εApprox : ℝ}
    (happrox : ∃ f ∈ ℱ, ∀ x, |g x - f x| ≤ εApprox) :
    ∫ x, g x ∂PStar - ∫ x, g x ∂PHat ≤ 2 * εApprox + ipmDist ℱ PStar PHat := by
  obtain ⟨f, hf, hf_approx⟩ := happrox
  have hf_star := integrable_of_abs_le PStar (hmeas f hf) (hbdd f hf)
  have hf_hat := integrable_of_abs_le PHat (hmeas f hf) (hbdd f hf)
  have he1 := (le_abs_self _).trans
    (abs_integral_sub_le_of_abs_le PStar hg_star hf_star hf_approx)
  have he2 := (neg_le_abs _).trans (abs_integral_sub_le_of_abs_le PHat hg_hat hf_hat hf_approx)
  have hipm := (le_abs_self _).trans (abs_integral_sub_integral_le_ipmDist
    (ipmDist_bddAbove_of_bdd ℱ PStar PHat hB hbdd) hf)
  linarith

private lemma ipmDist_gan_bridge {ℱ : Set (α → ℝ)}
    (PStar PTheta PHat PHatN : Measure α) [IsFiniteMeasure PStar] [IsFiniteMeasure PTheta]
    [IsFiniteMeasure PHat] [IsFiniteMeasure PHatN] {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B) (hopt : ipmDist ℱ PHat PHatN ≤ ipmDist ℱ PTheta PHatN) :
    ipmDist ℱ PStar PHat ≤ ipmDist ℱ PTheta PStar + 2 * ipmDist ℱ PStar PHatN := by
  have htri1 := ipmDist_triangle ℱ PStar PHatN PHat
    (ipmDist_bddAbove_of_bdd ℱ PStar PHatN hB hbdd)
    (ipmDist_bddAbove_of_bdd ℱ PHatN PHat hB hbdd)
  have htri2 := ipmDist_triangle ℱ PTheta PStar PHatN
    (ipmDist_bddAbove_of_bdd ℱ PTheta PStar hB hbdd)
    (ipmDist_bddAbove_of_bdd ℱ PStar PHatN hB hbdd)
  have hcomm1 := ipmDist_comm ℱ PHatN PHat
  linarith

end IPM

section HellingerWitness

/-- The bounded **Hellinger witness function** `(√p - √q) / (√p + √q)` (valued `0` when
`√p + √q = 0`), bounded in magnitude by `1` everywhere and satisfying
`hellingerWitness p q * (p - q) = (√p - √q)^2` for `p, q ≥ 0`. -/
@[expose] def hellingerWitness (p q : ℝ) : ℝ :=
  if √p + √q = 0 then 0 else (√p - √q) / (√p + √q)

/-- Definitional expansion of `hellingerWitness`. -/
lemma hellingerWitness_def (p q : ℝ) :
    hellingerWitness p q = if √p + √q = 0 then 0 else (√p - √q) / (√p + √q) := rfl

/-- On equal densities, `hellingerWitness p p = 0`. -/
@[simp, grind =] theorem hellingerWitness_self (p : ℝ) : hellingerWitness p p = 0 := by
  simp [hellingerWitness_def]

/-- Antisymmetry of `hellingerWitness`. -/
theorem hellingerWitness_comm (p q : ℝ) : hellingerWitness p q = -hellingerWitness q p := by
  rw [hellingerWitness_def, hellingerWitness_def, add_comm (√p) (√q)]
  split_ifs <;> [simp; ring]

/-- Unconditional uniform bound `|hellingerWitness p q| ≤ 1`. -/
theorem abs_hellingerWitness_le_one (p q : ℝ) : |hellingerWitness p q| ≤ 1 := by
  rw [hellingerWitness_def]
  split_ifs with h0
  · simp
  · have hpos : 0 < √p + √q :=
      lt_of_le_of_ne (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm h0)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    exact abs_le.mpr ⟨by linarith [Real.sqrt_nonneg p], by linarith [Real.sqrt_nonneg q]⟩

/-- Fundamental density-product identity `hellingerWitness p q * (p - q) = (√p - √q)^2` for
`0 ≤ p, 0 ≤ q`. -/
theorem hellingerWitness_mul_sub {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    hellingerWitness p q * (p - q) = (√p - √q) ^ 2 := by
  rw [hellingerWitness_def]
  split_ifs with h0
  · have hp0 : √p = 0 := by linarith [Real.sqrt_nonneg p, Real.sqrt_nonneg q]
    have hq0 : √q = 0 := by linarith [Real.sqrt_nonneg p, Real.sqrt_nonneg q]
    have hpr : p = 0 := by rw [← Real.sq_sqrt hp, hp0]; norm_num
    have hqr : q = 0 := by rw [← Real.sq_sqrt hq, hq0]; norm_num
    simp [hpr, hqr]
  · have hdiff : p - q = (√p - √q) * (√p + √q) := by
      conv_lhs => rw [← Real.sq_sqrt hp, ← Real.sq_sqrt hq]
      ring
    rw [hdiff]
    field_simp [h0]

variable {α : Type*} [MeasurableSpace α]

private lemma measurable_hellingerWitness_rnDeriv {P Q μ : Measure α} :
    Measurable fun x ↦
      hellingerWitness ((P.rnDeriv μ x).toReal) ((Q.rnDeriv μ x).toReal) := by
  let p : α → ℝ := fun x ↦ (P.rnDeriv μ x).toReal
  let q : α → ℝ := fun x ↦ (Q.rnDeriv μ x).toReal
  have hp : Measurable p := (P.measurable_rnDeriv μ).ennreal_toReal
  have hq : Measurable q := (Q.measurable_rnDeriv μ).ennreal_toReal
  have hden : Measurable fun x ↦ √(p x) + √(q x) := (hp.sqrt).add (hq.sqrt)
  have hnum : Measurable fun x ↦ √(p x) - √(q x) := (hp.sqrt).sub (hq.sqrt)
  simp_rw [hellingerWitness_def]
  exact Measurable.ite (measurableSet_eq_fun hden measurable_const)
    measurable_const (hnum.div hden)

/-- **Variational witness identity for squared Hellinger distance**: for finite measures
`P, Q ≪ μ` with `SigmaFinite μ`, `hellingerSq P Q = ∫ g dP - ∫ g dQ` where
`g(x) = hellingerWitness (p x) (q x)` satisfies `|g x| ≤ 1` everywhere. -/
theorem hellingerSq_eq_integral_sub_hellingerWitness {P Q μ : Measure α} [IsFiniteMeasure P]
    [IsFiniteMeasure Q] [SigmaFinite μ] (hP : P ≪ μ) (hQ : Q ≪ μ) :
    let g : α → ℝ := fun x ↦ hellingerWitness ((P.rnDeriv μ x).toReal) ((Q.rnDeriv μ x).toReal)
    hellingerSq P Q = ∫ x, g x ∂P - ∫ x, g x ∂Q := by
  intro g
  have hg_meas : Measurable g := measurable_hellingerWitness_rnDeriv
  have hint : ∀ (M : Measure α) [IsFiniteMeasure M],
      Integrable (fun x ↦ (M.rnDeriv μ x).toReal * g x) μ := fun M _ ↦
    (Measure.integrable_toReal_rnDeriv).mono'
      ((((M.measurable_rnDeriv μ).ennreal_toReal).mul hg_meas).aestronglyMeasurable)
      (ae_of_all μ fun x ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg (abs_hellingerWitness_le_one _ _))
  rw [← integral_toReal_rnDeriv_mul hP, ← integral_toReal_rnDeriv_mul hQ,
    ← integral_sub (hint P) (hint Q), hellingerSq_eq_integral_of_ac hP hQ]
  refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
  dsimp only [g]
  rw [← sub_mul, mul_comm]
  exact (hellingerWitness_mul_sub ENNReal.toReal_nonneg ENNReal.toReal_nonneg).symm

private lemma abs_sub_le_two_mul_of_abs_hellingerWitness_le {p q η : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hη : |hellingerWitness p q| ≤ η) :
    |p - q| ≤ 2 * η * (p + q) := by
  have hη_nn : 0 ≤ η := (abs_nonneg _).trans hη
  rw [hellingerWitness_def] at hη
  split_ifs at hη with h0
  · have hp0 : √p = 0 := by linarith [Real.sqrt_nonneg p, Real.sqrt_nonneg q]
    have hq0 : √q = 0 := by linarith [Real.sqrt_nonneg p, Real.sqrt_nonneg q]
    have hpr : p = 0 := by rw [← Real.sq_sqrt hp, hp0]; norm_num
    have hqr : q = 0 := by rw [← Real.sq_sqrt hq, hq0]; norm_num
    simp [hpr, hqr]
  · have hpos : 0 < √p + √q :=
      lt_of_le_of_ne (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm h0)
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at hη
    have hdiff : |p - q| = |√p - √q| * (√p + √q) := by
      have hfac : p - q = (√p - √q) * (√p + √q) := by
        conv_lhs => rw [← Real.sq_sqrt hp, ← Real.sq_sqrt hq]
        ring
      rw [hfac, abs_mul, abs_of_pos hpos]
    have hsq_le : (√p + √q) ^ 2 ≤ 2 * (p + q) := by
      have hsq : (√p + √q) ^ 2 + (√p - √q) ^ 2 = 2 * (p + q) := by
        rw [add_sq, sub_sq, Real.sq_sqrt hp, Real.sq_sqrt hq]; ring
      linarith [sq_nonneg (√p - √q)]
    calc |p - q| = |√p - √q| * (√p + √q) := hdiff
      _ ≤ (η * (√p + √q)) * (√p + √q) := mul_le_mul_of_nonneg_right hη hpos.le
      _ = η * (√p + √q) ^ 2 := by ring
      _ ≤ η * (2 * (p + q)) := mul_le_mul_of_nonneg_left hsq_le hη_nn
      _ = 2 * η * (p + q) := by ring

/-- **Linear total-variation bound from the Hellinger witness**: if `P, Q ≪ μ` are probability
measures and `|hellingerWitness (p x) (q x)| ≤ η` `μ`-a.e., then `tvDist P Q ≤ 4 * η`. -/
theorem tvDist_le_four_mul_of_abs_hellingerWitness_le {P Q μ : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [SigmaFinite μ] (hP : P ≪ μ) (hQ : Q ≪ μ) {η : ℝ}
    (hη : ∀ᵐ x ∂μ, |hellingerWitness ((P.rnDeriv μ x).toReal) ((Q.rnDeriv μ x).toReal)| ≤ η) :
    tvDist P Q ≤ 4 * η := by
  obtain ⟨s, h_hahn⟩ := exists_isHahnDecomposition P Q
  have hs : MeasurableSet s := h_hahn.measurableSet
  let p : α → ℝ := fun x ↦ (P.rnDeriv μ x).toReal
  let q : α → ℝ := fun x ↦ (Q.rnDeriv μ x).toReal
  have hp_int : Integrable p μ := Measure.integrable_toReal_rnDeriv
  have hq_int : Integrable q μ := Measure.integrable_toReal_rnDeriv
  have hqp_s : Q.real s - P.real s ≤ ∫ x in s, |p x - q x| ∂μ := by
    rw [← Measure.setIntegral_toReal_rnDeriv hQ s, ← Measure.setIntegral_toReal_rnDeriv hP s,
      ← integral_sub hq_int.integrableOn hp_int.integrableOn]
    exact integral_mono (hq_int.integrableOn.sub hp_int.integrableOn)
      (hp_int.sub hq_int).abs.integrableOn fun x ↦ by
        rw [abs_sub_comm]; exact le_abs_self _
  have hpq_sc : P.real sᶜ - Q.real sᶜ ≤ ∫ x in sᶜ, |p x - q x| ∂μ := by
    rw [← Measure.setIntegral_toReal_rnDeriv hP sᶜ, ← Measure.setIntegral_toReal_rnDeriv hQ sᶜ,
      ← integral_sub hp_int.integrableOn hq_int.integrableOn]
    exact integral_mono (hp_int.integrableOn.sub hq_int.integrableOn)
      (hp_int.sub hq_int).abs.integrableOn fun x ↦ le_abs_self _
  have hint_bd : Integrable (fun x ↦ 2 * η * (p x + q x)) μ :=
    (hp_int.add hq_int).const_mul (2 * η)
  calc tvDist P Q = Q.real s - P.real s + (P.real sᶜ - Q.real sᶜ) := h_hahn.tvDist_eq
    _ ≤ ∫ x in s, |p x - q x| ∂μ + ∫ x in sᶜ, |p x - q x| ∂μ := add_le_add hqp_s hpq_sc
    _ = ∫ x, |p x - q x| ∂μ := integral_add_compl hs (hp_int.sub hq_int).abs
    _ ≤ ∫ x, 2 * η * (p x + q x) ∂μ :=
        integral_mono_ae (hp_int.sub hq_int).abs hint_bd (hη.mono fun x hx ↦
          abs_sub_le_two_mul_of_abs_hellingerWitness_le
            ENNReal.toReal_nonneg ENNReal.toReal_nonneg hx)
    _ = 2 * η * (P.real univ + Q.real univ) := by
        rw [integral_const_mul, integral_add hp_int hq_int,
          Measure.integral_toReal_rnDeriv hP, Measure.integral_toReal_rnDeriv hQ]
    _ = 4 * η := by simp; ring

/-- **Linear normalized total-variation bound from the Hellinger witness**:
`probTvDist P Q ≤ 2 * η` without a square root. -/
theorem probTvDist_le_two_mul_of_abs_hellingerWitness_le {P Q μ : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [SigmaFinite μ] (hP : P ≪ μ) (hQ : Q ≪ μ)
    {η : ℝ}
    (hη : ∀ᵐ x ∂μ, |hellingerWitness ((P.rnDeriv μ x).toReal) ((Q.rnDeriv μ x).toReal)| ≤ η) :
    probTvDist P Q ≤ 2 * η := by
  rw [probTvDist_def]
  linarith [tvDist_le_four_mul_of_abs_hellingerWitness_le hP hQ hη]

/-- **Deterministic $H^2$-GAN minimax oracle inequality (Liang 2021, Theorem 13)**:
for probability measures `PStar, PTheta, PHat, PHatN` with `PStar, PTheta, PHat ≪ μ`, a bounded
measurable discriminator class `ℱ` (`|f| ≤ B`), GAN optimality `ipmDist ℱ PHat PHatN ≤
ipmDist ℱ PTheta PHatN`, witness approximation `∃ f ∈ ℱ, ‖gStarHat - f‖_∞ ≤ εApprox`, and
model-approximation witness bound `|gStarTheta| ≤ ηTheta` `μ`-a.e.,
`hellingerSq PStar PHat ≤ 2 * εApprox + 4 * B * ηTheta + 2 * ipmDist ℱ PStar PHatN`. -/
theorem hellingerSq_gan_oracle_le {PStar PTheta PHat PHatN μ : Measure α}
    [IsProbabilityMeasure PStar] [IsProbabilityMeasure PTheta] [IsProbabilityMeasure PHat]
    [IsProbabilityMeasure PHatN] [SigmaFinite μ] (hPStar : PStar ≪ μ) (hPTheta : PTheta ≪ μ)
    (hPHat : PHat ≪ μ) {ℱ : Set (α → ℝ)} (hmeas : ∀ f ∈ ℱ, Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B)
    (hopt : ipmDist ℱ PHat PHatN ≤ ipmDist ℱ PTheta PHatN)
    {εApprox ηTheta : ℝ}
    (happrox : ∃ f ∈ ℱ, ∀ x,
      |hellingerWitness ((PStar.rnDeriv μ x).toReal) ((PHat.rnDeriv μ x).toReal) - f x| ≤ εApprox)
    (hTheta : ∀ᵐ x ∂μ,
      |hellingerWitness ((PStar.rnDeriv μ x).toReal) ((PTheta.rnDeriv μ x).toReal)| ≤ ηTheta) :
    hellingerSq PStar PHat ≤ 2 * εApprox + 4 * B * ηTheta + 2 * ipmDist ℱ PStar PHatN := by
  let g : α → ℝ := fun x ↦
    hellingerWitness ((PStar.rnDeriv μ x).toReal) ((PHat.rnDeriv μ x).toReal)
  have hg_meas : Measurable g := measurable_hellingerWitness_rnDeriv
  have h1 : hellingerSq PStar PHat ≤ 2 * εApprox + ipmDist ℱ PStar PHat := by
    rw [hellingerSq_eq_integral_sub_hellingerWitness hPStar hPHat]
    exact integral_sub_le_two_mul_add_ipmDist hmeas hB hbdd PStar PHat
      (integrable_of_abs_le PStar hg_meas fun _ ↦ abs_hellingerWitness_le_one _ _)
      (integrable_of_abs_le PHat hg_meas fun _ ↦ abs_hellingerWitness_le_one _ _) happrox
  have hbridge := ipmDist_gan_bridge PStar PTheta PHat PHatN hB hbdd hopt
  have htv_bd : ipmDist ℱ PTheta PStar ≤ 4 * B * ηTheta := by
    have hip := ipmDist_le_two_mul_probTvDist PTheta PStar hmeas hB hbdd
    have htv := probTvDist_le_two_mul_of_abs_hellingerWitness_le hPStar hPTheta hTheta
    rw [probTvDist_comm] at htv
    nlinarith
  linarith

end HellingerWitness

section KLAndJeffreysOracle

variable {α : Type*} [MeasurableSpace α]

/-- **Variational expectation-difference identity for Jeffreys divergence**: for mutually
absolutely continuous probability measures `P, Q` with integrable log-likelihood ratios,
`(jeffreysDiv P Q).toReal = ∫ llr P Q ∂P - ∫ llr P Q ∂Q`. -/
theorem toReal_jeffreysDiv_eq_integral_llr_sub {P Q : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) (h1 : Integrable (llr P Q) P)
    (h2 : Integrable (llr Q P) Q) :
    (jeffreysDiv P Q).toReal = ∫ x, llr P Q x ∂P - ∫ x, llr P Q x ∂Q := by
  rw [jeffreysDiv_def, ENNReal.toReal_add (klDiv_ne_top hPQ h1) (klDiv_ne_top hQP h2),
    toReal_klDiv_of_measure_eq hPQ (by simp), toReal_klDiv_of_measure_eq hQP (by simp)]
  have hneg : llr Q P =ᵐ[Q] fun x ↦ -llr P Q x :=
    (neg_llr hQP).mono fun x hx ↦ by
      rw [Pi.neg_apply, neg_eq_iff_eq_neg] at hx; exact hx
  rw [integral_congr_ae hneg, integral_neg, sub_eq_add_neg]

/-- **Density-ratio integral identity for Jeffreys divergence**: if `Q ≪ μ` (`SigmaFinite μ`)
and `P ≪ Q`, `Q ≪ P` with integrable log-likelihood ratios, then
`(jeffreysDiv P Q).toReal = ∫ log (p / q) ∂P - ∫ log (p / q) ∂Q`. -/
theorem toReal_jeffreysDiv_eq_integral_log_div_of_ac {P Q μ : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [SigmaFinite μ] (hQμ : Q ≪ μ) (hPQ : P ≪ Q)
    (hQP : Q ≪ P) (h1 : Integrable (llr P Q) P) (h2 : Integrable (llr Q P) Q) :
    (jeffreysDiv P Q).toReal =
      ∫ x, Real.log ((P.rnDeriv μ x).toReal / (Q.rnDeriv μ x).toReal) ∂P -
        ∫ x, Real.log ((P.rnDeriv μ x).toReal / (Q.rnDeriv μ x).toReal) ∂Q := by
  rw [toReal_jeffreysDiv_eq_integral_llr_sub hPQ hQP h1 h2]
  let Z : Set α := {x | Q.rnDeriv μ x = 0}
  have hZ_meas : MeasurableSet Z := measurableSet_eq_fun (Q.measurable_rnDeriv μ) measurable_const
  have hQ_Z : Q Z = 0 := by
    have hreal : Q.real Z = 0 := by
      rw [← Measure.setIntegral_toReal_rnDeriv hQμ Z]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem hZ_meas] with x hx
      rw [Set.mem_ofPred_eq] at hx
      simp [hx]
    exact ((ENNReal.toReal_eq_zero_iff (Q Z)).mp hreal).resolve_right (measure_ne_top Q Z)
  have hQ_pos_ae_Q : ∀ᵐ x ∂Q, Q.rnDeriv μ x ≠ 0 := ae_iff.mpr (by simpa [Z] using hQ_Z)
  have hchain_μ := Measure.rnDeriv_mul_rnDeriv (κ := μ) hPQ
  have h_eq_Q : llr P Q =ᵐ[Q]
      fun x ↦ Real.log ((P.rnDeriv μ x).toReal / (Q.rnDeriv μ x).toReal) := by
    filter_upwards [hQμ.ae_le hchain_μ, hQ_pos_ae_Q, hQμ (Q.rnDeriv_ne_top μ),
      hQμ (P.rnDeriv_ne_top μ), P.rnDeriv_ne_top Q] with x hmul hq0 hqtop hptop hpqtop
    have hto : (P.rnDeriv Q x).toReal * (Q.rnDeriv μ x).toReal = (P.rnDeriv μ x).toReal := by
      rw [← ENNReal.toReal_mul]; exact congrArg ENNReal.toReal hmul
    have hq_real_ne : (Q.rnDeriv μ x).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hq0, hqtop⟩
    rw [llr_def]
    dsimp only
    rw [eq_div_of_mul_eq hq_real_ne hto]
  have h_eq_P : llr P Q =ᵐ[P]
      fun x ↦ Real.log ((P.rnDeriv μ x).toReal / (Q.rnDeriv μ x).toReal) := hPQ.ae_le h_eq_Q
  rw [integral_congr_ae h_eq_P, integral_congr_ae h_eq_Q]

/-- **Deterministic Jeffreys-GAN minimax oracle inequality**:
for probability measures `PStar, PTheta, PHat, PHatN` with bounded measurable discriminator class
`ℱ` (`|f| ≤ B`), GAN optimality `ipmDist ℱ PHat PHatN ≤ ipmDist ℱ PTheta PHatN`, finite reference
KL `klDiv PStar PTheta ≠ ∞`, and log-likelihood approximation
`∃ f ∈ ℱ, ‖llr PStar PHat - f‖_∞ ≤ εApprox`,
`(jeffreysDiv PStar PHat).toReal ≤ 2 * εApprox + B * √(2 * (klDiv PStar PTheta).toReal) +
2 * ipmDist ℱ PStar PHatN`. -/
theorem toReal_jeffreysDiv_gan_oracle_le {PStar PTheta PHat PHatN : Measure α}
    [IsProbabilityMeasure PStar] [IsProbabilityMeasure PTheta] [IsProbabilityMeasure PHat]
    [IsProbabilityMeasure PHatN] {ℱ : Set (α → ℝ)} (hmeas : ∀ f ∈ ℱ, Measurable f) {B : ℝ}
    (hB : 0 ≤ B) (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B)
    (hopt : ipmDist ℱ PHat PHatN ≤ ipmDist ℱ PTheta PHatN)
    (hPQ : PStar ≪ PHat) (hQP : PHat ≪ PStar) (h1 : Integrable (llr PStar PHat) PStar)
    (h2 : Integrable (llr PHat PStar) PHat) (hkl_theta : klDiv PStar PTheta ≠ ∞) {εApprox : ℝ}
    (happrox : ∃ f ∈ ℱ, ∀ x, |llr PStar PHat x - f x| ≤ εApprox) :
    (jeffreysDiv PStar PHat).toReal ≤
      2 * εApprox + B * √(2 * (klDiv PStar PTheta).toReal) + 2 * ipmDist ℱ PStar PHatN := by
  have h1_hat : Integrable (llr PStar PHat) PHat := by
    have hneg : llr PStar PHat =ᵐ[PHat] -llr PHat PStar :=
      (neg_llr hQP).mono fun x hx ↦ by dsimp only [Pi.neg_apply] at hx ⊢; linarith
    exact (integrable_congr hneg).mpr h2.neg
  have hJ_le : (jeffreysDiv PStar PHat).toReal ≤ 2 * εApprox + ipmDist ℱ PStar PHat := by
    rw [toReal_jeffreysDiv_eq_integral_llr_sub hPQ hQP h1 h2]
    exact integral_sub_le_two_mul_add_ipmDist hmeas hB hbdd PStar PHat h1 h1_hat happrox
  have hbridge := ipmDist_gan_bridge PStar PTheta PHat PHatN hB hbdd hopt
  have hpinsk : ipmDist ℱ PTheta PStar ≤ B * √(2 * (klDiv PStar PTheta).toReal) := by
    have h1 := ipmDist_le_two_mul_probTvDist PTheta PStar hmeas hB hbdd
    have h2 := probTvDist_le_sqrt_half_klDiv hkl_theta
    rw [probTvDist_comm] at h1
    have hsqrt_eq : 2 * √((klDiv PStar PTheta).toReal / 2) =
        √(2 * (klDiv PStar PTheta).toReal) :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp
        (by rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring)
    calc ipmDist ℱ PTheta PStar ≤ 2 * B * probTvDist PStar PTheta := h1
      _ ≤ 2 * B * √((klDiv PStar PTheta).toReal / 2) := by gcongr
      _ = B * √(2 * (klDiv PStar PTheta).toReal) := by rw [← hsqrt_eq]; ring
  linarith

/-- **Deterministic KL-GAN minimax oracle inequality**: under the hypotheses of
`toReal_jeffreysDiv_gan_oracle_le`,
`(klDiv PStar PHat).toReal ≤ 2 * εApprox + B * √(2 * (klDiv PStar PTheta).toReal) +
2 * ipmDist ℱ PStar PHatN`. -/
theorem toReal_klDiv_gan_oracle_le {PStar PTheta PHat PHatN : Measure α}
    [IsProbabilityMeasure PStar] [IsProbabilityMeasure PTheta] [IsProbabilityMeasure PHat]
    [IsProbabilityMeasure PHatN] {ℱ : Set (α → ℝ)} (hmeas : ∀ f ∈ ℱ, Measurable f) {B : ℝ}
    (hB : 0 ≤ B) (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B)
    (hopt : ipmDist ℱ PHat PHatN ≤ ipmDist ℱ PTheta PHatN)
    (hPQ : PStar ≪ PHat) (hQP : PHat ≪ PStar) (h1 : Integrable (llr PStar PHat) PStar)
    (h2 : Integrable (llr PHat PStar) PHat) (hkl_theta : klDiv PStar PTheta ≠ ∞) {εApprox : ℝ}
    (happrox : ∃ f ∈ ℱ, ∀ x, |llr PStar PHat x - f x| ≤ εApprox) :
    (klDiv PStar PHat).toReal ≤
      2 * εApprox + B * √(2 * (klDiv PStar PTheta).toReal) + 2 * ipmDist ℱ PStar PHatN := by
  have hle : (klDiv PStar PHat).toReal ≤ (jeffreysDiv PStar PHat).toReal := by
    rw [jeffreysDiv_def, ENNReal.toReal_add (klDiv_ne_top hPQ h1) (klDiv_ne_top hQP h2)]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  exact hle.trans (toReal_jeffreysDiv_gan_oracle_le hmeas hB hbdd hopt hPQ hQP h1 h2 hkl_theta
    happrox)

end KLAndJeffreysOracle

end Statistics

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

namespace Statistics

/-- **Non-vacuity witness for the Bernoulli $H^2$ identity and oracle inequality**: on the
nontrivial space `Bool`, `P = Ber(1/4)` and `Q = Ber(3/4)` satisfy `0 < hellingerSq P Q`, the
exact `hellingerWitness` identity against counting measure, and the $H^2$-GAN oracle inequality
on the unit-ball discriminator class. -/
theorem exists_bernoulli_hellingerWitness_oracle_witness :
    Nontrivial Bool ∧
      ∃ (P Q : Measure Bool),
        IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
          P.real {true} = 1 / 4 ∧ Q.real {true} = 3 / 4 ∧
          0 < InformationTheory.hellingerSq P Q ∧
          (let g : Bool → ℝ := fun x ↦
            hellingerWitness ((P.rnDeriv Measure.count x).toReal)
              ((Q.rnDeriv Measure.count x).toReal)
          let ℱ : Set (Bool → ℝ) := {f : Bool → ℝ | ∀ b, |f b| ≤ 1}
          (∀ b, |g b| ≤ 1) ∧
          InformationTheory.hellingerSq P Q = ∫ x, g x ∂P - ∫ x, g x ∂Q ∧
          InformationTheory.hellingerSq P Q ≤ 2 * ipmDist ℱ P Q) := by
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let P : Measure Bool := ProbabilityTheory.bernoulliMeasure true false p
  let Q : Measure Bool := ProbabilityTheory.bernoulliMeasure true false q
  have hP_true : P.real {true} = 1 / 4 := by
    rw [measureReal_def,
      ProbabilityTheory.bernoulliMeasure_apply p (measurableSet_singleton true)]
    simp [p]
  have hQ_true : Q.real {true} = 3 / 4 := by
    rw [measureReal_def,
      ProbabilityTheory.bernoulliMeasure_apply q (measurableSet_singleton true)]
    simp [q]
  have hH_pos : 0 < InformationTheory.hellingerSq P Q := by
    refine lt_of_le_of_ne (InformationTheory.hellingerSq_nonneg P Q) fun h0 ↦ ?_
    have hPQ : P = Q := (InformationTheory.hellingerSq_eq_zero_iff).mp h0.symm
    rw [hPQ, hQ_true] at hP_true
    norm_num at hP_true
  have h_ac : ∀ M : Measure Bool, M ≪ Measure.count := fun M ↦
    Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ by
      rcases (Measure.count_eq_zero_iff (s := s)).mp h0 with rfl; simp
  let g : Bool → ℝ := fun x ↦
    hellingerWitness ((P.rnDeriv Measure.count x).toReal) ((Q.rnDeriv Measure.count x).toReal)
  let ℱ : Set (Bool → ℝ) := {f : Bool → ℝ | ∀ b, |f b| ≤ 1}
  have hg_bd : ∀ b, |g b| ≤ 1 := fun b ↦ abs_hellingerWitness_le_one _ _
  have hid : InformationTheory.hellingerSq P Q = ∫ x, g x ∂P - ∫ x, g x ∂Q :=
    hellingerSq_eq_integral_sub_hellingerWitness (h_ac P) (h_ac Q)
  have horacle : InformationTheory.hellingerSq P Q ≤ 2 * ipmDist ℱ P Q := by
    have h := hellingerSq_gan_oracle_le (PStar := P) (PTheta := P) (PHat := Q) (PHatN := Q)
      (μ := Measure.count) (εApprox := 0) (ηTheta := 0) (h_ac P) (h_ac P) (h_ac Q)
      (ℱ := ℱ) (fun _ _ ↦ measurable_of_countable _) zero_le_one (fun _ hf ↦ hf)
      (by simp only [ipmDist_self]; exact ipmDist_nonneg ℱ P Q)
      ⟨g, hg_bd, fun x ↦ by simp [g]⟩ (ae_of_all _ fun x ↦ by simp)
    linarith
  exact ⟨inferInstance, P, Q, inferInstance, inferInstance, hP_true, hQ_true, hH_pos,
    hg_bd, hid, horacle⟩

end Statistics

namespace ProbabilityTheory

/-- **Non-vacuity and sharpness witness for log-$n$-free covering and PAC bounds**: on `ℝ`, the
bounded symmetric constant class `{f ∈ constRealClass | ∀ x, |f x| ≤ 1}` has pseudo-dimension at
most `1`, admits `2 ≤ coveringNumber (1 / 2)` for every sample `x` (`n ≥ 1`), satisfies the
sample-size-free Haussler covering bound for all `n ≥ 1`, and satisfies the PAC discrepancy bound
under `TauCeti.Probability.rademacherMeasure`. -/
theorem exists_pseudoDim_coveringNumber_pac_witness :
    Nontrivial ℝ ∧
      let ℱ : Set (ℝ → ℝ) := {f ∈ constRealClass | ∀ z, |f z| ≤ 1}
      HasPseudoDimLe ℱ 1 ∧ (-·) '' ℱ = ℱ ∧ HasCountablePointwiseDense ℱ ∧
        (∀ n : ℕ, 1 ≤ n → ∀ x : Fin n → ℝ,
          (2 : ℕ∞) ≤ Metric.coveringNumber (Real.toNNReal (1 / 2)) (toEmpiricalL2 x '' ℱ) ∧
          ∀ ε ∈ Set.Ioo (0 : ℝ) 2,
            ((Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ)).toNat : ℝ) ≤
              Real.exp 1 * 2 * (16 * Real.exp 1 / ε ^ 2)) ∧
        (∀ n : ℕ, 1 ≤ n →
          1 - (1 / 2 : ℝ) ≤
            (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure).real
              {x : Fin n → ℝ |
                empiricalSupDiscrepancy TauCeti.Probability.rademacherMeasure ℱ x ≤
                  240 * √((2 : ℝ) / (n : ℝ)) + √(2 * Real.log 4 / (n : ℝ))}) := by
  let ℱ : Set (ℝ → ℝ) := {f ∈ constRealClass | ∀ z, |f z| ≤ 1}
  have hpdim : HasPseudoDimLe ℱ 1 :=
    hasPseudoDimLe_constRealClass_one.mono_left (by rintro _ ⟨h1, _⟩; exact h1)
  have hsym : (-·) '' ℱ = ℱ := by
    have hneg : ∀ f ∈ ℱ, -f ∈ ℱ := by
      rintro f ⟨⟨c, rfl⟩, hbd⟩
      exact ⟨⟨-c, funext fun z ↦ rfl⟩, fun z ↦ by simpa [abs_neg] using hbd z⟩
    ext f
    exact ⟨by rintro ⟨g, hg, rfl⟩; exact hneg g hg, fun hf ↦ ⟨-f, hneg f hf, neg_neg f⟩⟩
  have hcont : ∀ f ∈ ℱ, Continuous f := by rintro _ ⟨⟨c, rfl⟩, _⟩; exact continuous_const
  have hsep : HasCountablePointwiseDense ℱ := hasCountablePointwiseDense_of_continuous hcont
  have hmeas : ∀ f ∈ ℱ, Measurable f := fun f hf ↦ (hcont f hf).measurable
  have hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ 1 := fun _ h ↦ h.2
  refine ⟨inferInstance, hpdim, hsym, hsep, fun n hn x ↦ ⟨?_, fun ε hε ↦ ?_⟩, fun n hn ↦ ?_⟩
  · simp only [Metric.coveringNumber, le_iInf_iff]
    intro C _ hC_cov
    by_contra! hlt
    have hf0 : Function.const ℝ (-1 : ℝ) ∈ ℱ := ⟨⟨-1, rfl⟩, fun _ ↦ by norm_num⟩
    have hf1 : Function.const ℝ (1 : ℝ) ∈ ℱ := ⟨⟨1, rfl⟩, fun _ ↦ by norm_num⟩
    obtain ⟨c, hc⟩ := hC_cov.nonempty ⟨toEmpiricalL2 x (Function.const ℝ (-1)), ⟨_, hf0, rfl⟩⟩
    have hC_eq : C = {c} :=
      Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨⟨c, hc⟩, fun y hy ↦ by
        by_contra hne
        have h1 : (1 : ℕ∞) < C.encard :=
          Set.one_lt_encard_iff.mpr ⟨c, y, hc, hy, fun h ↦ hne h.symm⟩
        cases hC : C.encard with
        | top => rw [hC] at hlt; exact hlt.not_ge le_top
        | coe k =>
          rw [hC] at h1 hlt
          have hk1 : 1 < k := Nat.cast_lt.mp h1
          have hk2 : k < 2 := Nat.cast_lt.mp hlt
          omega⟩
    rw [hC_eq] at hC_cov
    obtain ⟨u0, hu0, hd0⟩ := hC_cov ⟨_, hf0, rfl⟩
    obtain ⟨u1, hu1, hd1⟩ := hC_cov ⟨_, hf1, rfl⟩
    rw [Set.mem_singleton_iff.mp hu0] at hd0
    rw [Set.mem_singleton_iff.mp hu1] at hd1
    have hed0 : dist (toEmpiricalL2 x (Function.const ℝ (-1))) c ≤ 1 / 2 := by
      simpa [edist_dist, ENNReal.ofReal_le_iff_le_toReal] using hd0
    have hed1 : dist (toEmpiricalL2 x (Function.const ℝ 1)) c ≤ 1 / 2 := by
      simpa [edist_dist, ENNReal.ofReal_le_iff_le_toReal] using hd1
    have hdist2 : dist (toEmpiricalL2 x (Function.const ℝ (-1)))
        (toEmpiricalL2 x (Function.const ℝ 1)) = 2 := by
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      rw [dist_toEmpiricalL2, empiricalL2Dist_def]
      dsimp only [Function.const_apply]
      have hconst : (fun _ : ℝ ↦ ((-1 : ℝ) - 1) ^ 2) = fun _ ↦ (4 : ℝ) := by
        ext _; norm_num
      rw [hconst, empiricalExpectation_const]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [dist_triangle (toEmpiricalL2 x (Function.const ℝ (-1))) c
      (toEmpiricalL2 x (Function.const ℝ 1)),
      dist_comm c (toEmpiricalL2 x (Function.const ℝ 1))]
  · have hcov := hpdim.coveringNumber_toEmpiricalL2_le_haussler (B := 1) zero_lt_one hbdd hn hε.1
      (by linarith [hε.2] : ε ≤ 2 * 1) x
    simpa only [mul_one, one_pow, pow_one, Nat.cast_one,
      show (1 : ℝ) + 1 = 2 by norm_num] using hcov
  · have h := hpdim.measureReal_empiricalSupDiscrepancy_le_pac
      TauCeti.Probability.rademacherMeasure hn hsym hsep hmeas zero_le_one hbdd
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simpa only [mul_one, one_mul, Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num,
      show (2 : ℝ) / (1 / 2 : ℝ) = 4 by norm_num] using h

end ProbabilityTheory
