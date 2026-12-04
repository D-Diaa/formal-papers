module

public import PaperLib.Probability.ParabolicSPDE.ShigaFlow
public import PaperLib.Probability.ParabolicSPDE.ShigaMoment
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.Independence.InfinitePi

/-!
# Common Rademacher Coin Space, BDG Inequality, and Clamped Basis Approximants

This module constructs the common Rademacher coin space `ShigaCoin`, its linearized step
filtration and double-sum Rademacher BDG inequality, and the clamped diffusion nonlinearity
`shigaSigma`, bounded `L²`-basis approximants `shigaBasisClamp`, and positivity-preserving step
sizes `shigaStepSize` used by the discrete Euler–semigroup scheme for Shiga's SPDE.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology TauCeti
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.Shiga

/-! ### Section 1: Common Rademacher Coin Probability Space and Step Filtration -/

section ShigaCoinSpace

/-- Common i.i.d. coin-flip space indexed by `(step, mode, noiseChannel)`. -/
abbrev ShigaCoin : Type := (ℕ × ℕ × Bool) → Bool

/-- Fair Bernoulli probability measure on `Bool`. -/
def uniformBoolMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

instance instIsProbabilityMeasureUniformBool : IsProbabilityMeasure uniformBoolMeasure := by
  constructor
  simp [uniformBoolMeasure, ENNReal.inv_two_add_inv_two]

@[simp] lemma uniformBoolMeasure_singleton_true : uniformBoolMeasure {true} = 2⁻¹ := by
  simp [uniformBoolMeasure]

@[simp] lemma uniformBoolMeasure_singleton_false : uniformBoolMeasure {false} = 2⁻¹ := by
  simp [uniformBoolMeasure]

/-- Product probability measure on `ShigaCoin`. -/
def shigaCoinMeasure : Measure ShigaCoin :=
  Measure.infinitePi fun _ : ℕ × ℕ × Bool ↦ uniformBoolMeasure

instance instIsProbabilityMeasureShigaCoin : IsProbabilityMeasure shigaCoinMeasure := by
  unfold shigaCoinMeasure; infer_instance

/-- Rademacher sign value `±1` associated with a Boolean coin flip. -/
def rademacherVal (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma rademacherVal_true : rademacherVal true = 1 := rfl

@[simp] lemma rademacherVal_false : rademacherVal false = -1 := rfl

@[simp] lemma rademacherVal_sq (b : Bool) : (rademacherVal b) ^ 2 = 1 := by
  cases b <;> norm_num [rademacherVal]

@[simp] lemma abs_rademacherVal (b : Bool) : |rademacherVal b| = 1 := by
  cases b <;> norm_num [rademacherVal]

lemma measurable_rademacherVal : Measurable rademacherVal := measurable_of_finite _

lemma integral_rademacherVal_uniformBool :
    ∫ b : Bool, rademacherVal b ∂uniformBoolMeasure = 0 := by
  have hint : ∀ b : Bool, Integrable rademacherVal (Measure.dirac b) := fun _ ↦
    integrable_dirac (by simp)
  have h2 : (2⁻¹ : ℝ≥0∞) ≠ ∞ := ENNReal.inv_ne_top.mpr two_ne_zero
  simp only [uniformBoolMeasure,
    integral_add_measure ((hint true).smul_measure h2) ((hint false).smul_measure h2),
    integral_smul_measure, integral_dirac, smul_eq_mul, rademacherVal_true, rademacherVal_false]
  ring

/-- First-channel Rademacher innovation `ξ_{j,k}` driving `β_k`. -/
def shigaXi (j k : ℕ) (ω : ShigaCoin) : ℝ := rademacherVal (ω (j, k, false))

/-- Second-channel Rademacher innovation `η_{j,k}` driving `w_k`. -/
def shigaEta (j k : ℕ) (ω : ShigaCoin) : ℝ := rademacherVal (ω (j, k, true))

lemma shigaXi_def (j k : ℕ) (ω : ShigaCoin) :
    shigaXi j k ω = rademacherVal (ω (j, k, false)) := rfl

lemma shigaEta_def (j k : ℕ) (ω : ShigaCoin) :
    shigaEta j k ω = rademacherVal (ω (j, k, true)) := rfl

@[simp] lemma shigaXi_sq (j k : ℕ) (ω : ShigaCoin) : (shigaXi j k ω) ^ 2 = 1 :=
  rademacherVal_sq _

@[simp] lemma shigaEta_sq (j k : ℕ) (ω : ShigaCoin) : (shigaEta j k ω) ^ 2 = 1 :=
  rademacherVal_sq _

@[simp] lemma abs_shigaXi (j k : ℕ) (ω : ShigaCoin) : |shigaXi j k ω| = 1 :=
  abs_rademacherVal _

@[simp] lemma abs_shigaEta (j k : ℕ) (ω : ShigaCoin) : |shigaEta j k ω| = 1 :=
  abs_rademacherVal _

lemma measurable_shigaXi (j k : ℕ) : Measurable (shigaXi j k) :=
  measurable_rademacherVal.comp (measurable_pi_apply (j, k, false))

lemma measurable_shigaEta (j k : ℕ) : Measurable (shigaEta j k) :=
  measurable_rademacherVal.comp (measurable_pi_apply (j, k, true))

private lemma integral_rademacherVal_eval (idx : ℕ × ℕ × Bool) :
    ∫ ω : ShigaCoin, rademacherVal (ω idx) ∂shigaCoinMeasure = 0 := by
  have hmp : MeasurePreserving (Function.eval idx) shigaCoinMeasure uniformBoolMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ × Bool ↦ uniformBoolMeasure) idx
  rw [← integral_map hmp.measurable.aemeasurable measurable_rademacherVal.aestronglyMeasurable,
    hmp.map_eq]
  exact integral_rademacherVal_uniformBool

lemma integral_shigaXi (j k : ℕ) : ∫ ω, shigaXi j k ω ∂shigaCoinMeasure = 0 :=
  integral_rademacherVal_eval (j, k, false)

lemma integral_shigaEta (j k : ℕ) : ∫ ω, shigaEta j k ω ∂shigaCoinMeasure = 0 :=
  integral_rademacherVal_eval (j, k, true)

/-- Linearization of `(step j, mode k < K, channel c : Bool)` into `ℕ`. -/
def shigaCoinIdx (K r : ℕ) : ℕ × ℕ × Bool :=
  (r / (2 * K), (r % (2 * K)) / 2, decide (r % 2 = 1))

@[simp] lemma shigaCoinIdx_zero (K : ℕ) : shigaCoinIdx K 0 = (0, 0, false) := by
  simp [shigaCoinIdx]

lemma shigaCoinIdx_injective (K : ℕ) : Function.Injective (shigaCoinIdx K) := by
  intro r₁ r₂ h
  simp only [shigaCoinIdx, Prod.mk.injEq] at h
  rcases h with ⟨hq, hm, hp⟩
  have hmod2 : r₁ % 2 = r₂ % 2 := by
    have h1 : r₁ % 2 < 2 := Nat.mod_lt r₁ two_pos
    have h2 : r₂ % 2 < 2 := Nat.mod_lt r₂ two_pos
    have hiff : (r₁ % 2 = 1) ↔ (r₂ % 2 = 1) := by simpa using congrArg (· = true) hp
    omega
  have hmod2K : r₁ % (2 * K) = r₂ % (2 * K) := by
    have h1 : (r₁ % (2 * K)) % 2 = r₁ % 2 := Nat.mod_mod_of_dvd r₁ (dvd_mul_right 2 K)
    have h2 : (r₂ % (2 * K)) % 2 = r₂ % 2 := Nat.mod_mod_of_dvd r₂ (dvd_mul_right 2 K)
    omega
  have hdiv1 := Nat.div_add_mod r₁ (2 * K)
  have hdiv2 := Nat.div_add_mod r₂ (2 * K)
  rw [← hdiv1, ← hdiv2, hq, hmod2K]

lemma shigaCoinIdx_even {K : ℕ} (m : ℕ) {k : ℕ} (hk : k < K) :
    shigaCoinIdx K (m * (2 * K) + 2 * k) = (m, k, false) := by
  have hdiv : (m * (2 * K) + 2 * k) / (2 * K) = m := by
    rw [Nat.add_div (by omega), Nat.mul_div_cancel _ (by omega),
      Nat.div_eq_of_lt (by omega : 2 * k < 2 * K), Nat.mul_mod_left, zero_add]
    simp [Nat.mod_eq_of_lt (by omega : 2 * k < 2 * K), show ¬ 2 * K ≤ 2 * k by omega]
  have hmod : (m * (2 * K) + 2 * k) % (2 * K) = 2 * k := by
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega : 2 * k < 2 * K)]
  have hmod2 : (m * (2 * K) + 2 * k) % 2 = 0 := by
    rw [Nat.add_mod, show m * (2 * K) = 2 * (m * K) by ring, Nat.mul_mod_right, zero_add,
      Nat.mod_mod, Nat.mul_mod_right]
  simp [shigaCoinIdx, hdiv, hmod, hmod2, Nat.mul_div_right _ two_pos]

lemma shigaCoinIdx_odd {K : ℕ} (m : ℕ) {k : ℕ} (hk : k < K) :
    shigaCoinIdx K (m * (2 * K) + (2 * k + 1)) = (m, k, true) := by
  have hdiv : (m * (2 * K) + (2 * k + 1)) / (2 * K) = m := by
    rw [Nat.add_div (by omega), Nat.mul_div_cancel _ (by omega),
      Nat.div_eq_of_lt (by omega : 2 * k + 1 < 2 * K), Nat.mul_mod_left, zero_add]
    simp [Nat.mod_eq_of_lt (by omega : 2 * k + 1 < 2 * K), show ¬ 2 * K ≤ 2 * k + 1 by omega]
  have hmod : (m * (2 * K) + (2 * k + 1)) % (2 * K) = 2 * k + 1 := by
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega : 2 * k + 1 < 2 * K)]
  have hmod2 : (m * (2 * K) + (2 * k + 1)) % 2 = 1 := by
    rw [Nat.add_mod, show m * (2 * K) = 2 * (m * K) by ring, Nat.mul_mod_right, zero_add,
      Nat.mod_mod]
    omega
  have hdiv2 : (2 * k + 1) / 2 = k := by omega
  simp [shigaCoinIdx, hdiv, hmod, hmod2, hdiv2]

/-- Finite prefix projection of `ShigaCoin` onto the first `r` linearized coordinates. -/
def shigaCoinPrefix (K r : ℕ) (ω : ShigaCoin) : Fin r → Bool :=
  fun i ↦ ω (shigaCoinIdx K i.1)

@[simp] lemma shigaCoinPrefix_apply (K r : ℕ) (ω : ShigaCoin) (i : Fin r) :
    shigaCoinPrefix K r ω i = ω (shigaCoinIdx K i.1) := rfl

lemma measurable_shigaCoinPrefix (K r : ℕ) : Measurable (shigaCoinPrefix K r) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (shigaCoinIdx K i.1)

lemma shigaCoinPrefix_surjective (K r : ℕ) : Function.Surjective (shigaCoinPrefix K r) := by
  intro v
  refine ⟨fun p ↦
    if h : ∃ i : Fin r, shigaCoinIdx K i.1 = p then v (Classical.choose h) else false, ?_⟩
  ext i
  have hex : ∃ j : Fin r, shigaCoinIdx K j.1 = shigaCoinIdx K i.1 := ⟨i, rfl⟩
  simp only [shigaCoinPrefix_apply, dite_eq_left, hex]
  congr 1
  exact Fin.ext (shigaCoinIdx_injective K (Classical.choose_spec hex))

/-- Discrete step filtration on `ShigaCoin` generated by the first `r` linearized coin flips. -/
def shigaCoinFiltration (K : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace ShigaCoin) where
  seq r := MeasurableSpace.comap (shigaCoinPrefix K r) inferInstance
  mono' r₁ r₂ hr := by
    dsimp only
    let proj : (Fin r₂ → Bool) → (Fin r₁ → Bool) := fun v i ↦ v (Fin.castLE hr i)
    have hcomp : shigaCoinPrefix K r₁ = proj ∘ shigaCoinPrefix K r₂ := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_of_finite proj).comap_le
  le' r := (measurable_shigaCoinPrefix K r).comap_le

/-- The `r`-th linearized Rademacher variable on `ShigaCoin`. -/
def shigaCoinEps (K r : ℕ) (ω : ShigaCoin) : ℝ :=
  rademacherVal (ω (shigaCoinIdx K r))

@[simp] lemma shigaCoinEps_sq (K r : ℕ) (ω : ShigaCoin) : (shigaCoinEps K r ω) ^ 2 = 1 :=
  rademacherVal_sq _

lemma stronglyMeasurable_shigaCoinEps (K r : ℕ) :
    StronglyMeasurable[shigaCoinFiltration K (r + 1)] (shigaCoinEps K r) := by
  let evalLast : (Fin (r + 1) → Bool) → ℝ := fun v ↦ rademacherVal (v ⟨r, Nat.lt_succ_self r⟩)
  have hcomp : shigaCoinEps K r = evalLast ∘ shigaCoinPrefix K (r + 1) := rfl
  rw [hcomp]
  exact (measurable_of_finite evalLast).stronglyMeasurable.comp_measurable
    (comap_measurable (shigaCoinPrefix K (r + 1)))

lemma indepFun_shigaCoinEps_prefix (K r : ℕ) :
    IndepFun (shigaCoinEps K r) (shigaCoinPrefix K r) shigaCoinMeasure := by
  let S : Set (ℕ × ℕ × Bool) := {shigaCoinIdx K r}
  let T : Set (ℕ × ℕ × Bool) := Set.range (fun i : Fin r ↦ shigaCoinIdx K i.1)
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_singleton_left]
    rintro ⟨i, hi⟩
    have := shigaCoinIdx_injective K hi
    omega
  have hind := TauCeti.Probability.indepFun_domRestrict_infinitePi
    (fun _ : ℕ × ℕ × Bool ↦ uniformBoolMeasure) hdisj
  let f₁ : (↥S → Bool) → ℝ := fun v ↦ rademacherVal (v ⟨shigaCoinIdx K r, rfl⟩)
  let f₂ : (↥T → Bool) → (Fin r → Bool) := fun v i ↦ v ⟨shigaCoinIdx K i.1, ⟨i, rfl⟩⟩
  have hf₁ : Measurable f₁ := measurable_rademacherVal.comp (measurable_pi_apply _)
  have hf₂ : Measurable f₂ := Measurable.of_eval fun i ↦ measurable_pi_apply _
  exact hind.comp hf₁ hf₂

lemma condExp_shigaCoinEps_eq_zero (K r : ℕ) :
    shigaCoinMeasure[shigaCoinEps K r | shigaCoinFiltration K r] =ᵐ[shigaCoinMeasure] 0 := by
  have hind : Indep (MeasurableSpace.comap (shigaCoinEps K r) inferInstance)
      (shigaCoinFiltration K r) shigaCoinMeasure :=
    indepFun_shigaCoinEps_prefix K r
  have hmeas_eps : Measurable (shigaCoinEps K r) :=
    measurable_rademacherVal.comp (measurable_pi_apply _)
  have hsm_eps : StronglyMeasurable[MeasurableSpace.comap (shigaCoinEps K r) inferInstance]
      (shigaCoinEps K r) :=
    stronglyMeasurable_id.comp_measurable (comap_measurable _)
  have hcond := condExp_indep_eq hmeas_eps.comap_le ((shigaCoinFiltration K).le r) hsm_eps hind
  have hint0 : ∫ ω, shigaCoinEps K r ω ∂shigaCoinMeasure = 0 :=
    integral_rademacherVal_eval (shigaCoinIdx K r)
  filter_upwards [hcond] with ω hω
  simpa only [Pi.zero_apply, hint0] using hω

private lemma sum_range_mul_block (m M : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ range (m * M), f r = ∑ j ∈ range m, ∑ q ∈ range M, f (j * M + q) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma sum_range_two_mul (K : ℕ) (g : ℕ → ℝ) :
    ∑ q ∈ range (2 * K), g q =
      ∑ k ∈ range K, g (2 * k) + ∑ k ∈ range K, g (2 * k + 1) := by
  induction K with
  | zero => simp
  | succ K' ih =>
    rw [show 2 * (K' + 1) = 2 * K' + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- Double-sum Rademacher BDG inequality for even powers `2p` (`p ≥ 1`) over `j < m`, `k < K`,
and both noise channels `(ξ, η)`. -/
theorem rademacher_bdg_double_sum {K : ℕ} (hK : 1 ≤ K) (m : ℕ)
    (A B : ℕ → ℕ → ShigaCoin → ℝ)
    (hA_meas : ∀ j < m, ∀ k < K,
      StronglyMeasurable[shigaCoinFiltration K (j * (2 * K))] (A j k))
    (hB_meas : ∀ j < m, ∀ k < K,
      StronglyMeasurable[shigaCoinFiltration K (j * (2 * K))] (B j k))
    (hA_bdd : ∀ j < m, ∀ k < K, ∃ C, ∀ ω, |A j k ω| ≤ C)
    (hB_bdd : ∀ j < m, ∀ k < K, ∃ C, ∀ ω, |B j k ω| ≤ C)
    {p : ℕ} (hp : 1 ≤ p) :
    ∫ ω, (∑ j ∈ range m, (∑ k ∈ range K, A j k ω * shigaXi j k ω +
        ∑ k ∈ range K, B j k ω * shigaEta j k ω)) ^ (2 * p) ∂shigaCoinMeasure ≤
      rademacherBdgConst p *
        ∫ ω, (∑ j ∈ range m, (∑ k ∈ range K, (A j k ω) ^ 2 +
          ∑ k ∈ range K, (B j k ω) ^ 2)) ^ p ∂shigaCoinMeasure := by
  let L : ℕ := m * (2 * K)
  let X : ℕ → ShigaCoin → ℝ := fun r ω ↦
    let j := r / (2 * K)
    let k := (r % (2 * K)) / 2
    if r % 2 = 1 then B j k ω else A j k ω
  have hX_meas : ∀ r < L, StronglyMeasurable[shigaCoinFiltration K r] (X r) := by
    intro r hr
    have hj : r / (2 * K) < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hk : (r % (2 * K)) / 2 < K := by
      have h1 : r % (2 * K) < 2 * K := Nat.mod_lt r (by omega)
      omega
    have hle : r / (2 * K) * (2 * K) ≤ r := Nat.div_mul_le_self r (2 * K)
    dsimp only [X]
    split_ifs
    · exact (hB_meas _ hj _ hk).mono ((shigaCoinFiltration K).mono hle)
    · exact (hA_meas _ hj _ hk).mono ((shigaCoinFiltration K).mono hle)
  have hX_bdd : ∀ r < L, ∃ C, ∀ ω, |X r ω| ≤ C := by
    intro r hr
    have hj : r / (2 * K) < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hk : (r % (2 * K)) / 2 < K := by
      have h1 : r % (2 * K) < 2 * K := Nat.mod_lt r (by omega)
      omega
    dsimp only [X]
    split_ifs
    · exact hB_bdd _ hj _ hk
    · exact hA_bdd _ hj _ hk
  have hdiv_even : ∀ j k, k < K → (j * (2 * K) + 2 * k) / (2 * K) = j := fun j k hk' ↦ by
    rw [Nat.add_div (by omega), Nat.mul_div_cancel _ (by omega),
      Nat.div_eq_of_lt (by omega : 2 * k < 2 * K), Nat.mul_mod_left, zero_add]
    simp [Nat.mod_eq_of_lt (by omega : 2 * k < 2 * K), show ¬ 2 * K ≤ 2 * k by omega]
  have hmod_even : ∀ j k, k < K → (j * (2 * K) + 2 * k) % (2 * K) = 2 * k := fun j k hk' ↦ by
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega : 2 * k < 2 * K)]
  have hmod2_even : ∀ j k, (j * (2 * K) + 2 * k) % 2 = 0 := fun j k ↦ by
    rw [Nat.add_mod, show j * (2 * K) = 2 * (j * K) by ring, Nat.mul_mod_right, zero_add,
      Nat.mod_mod, Nat.mul_mod_right]
  have hdiv_odd : ∀ j k, k < K → (j * (2 * K) + (2 * k + 1)) / (2 * K) = j := fun j k hk' ↦ by
    rw [Nat.add_div (by omega), Nat.mul_div_cancel _ (by omega),
      Nat.div_eq_of_lt (by omega : 2 * k + 1 < 2 * K), Nat.mul_mod_left, zero_add]
    simp [Nat.mod_eq_of_lt (by omega : 2 * k + 1 < 2 * K), show ¬ 2 * K ≤ 2 * k + 1 by omega]
  have hmod_odd : ∀ j k, k < K → (j * (2 * K) + (2 * k + 1)) % (2 * K) = 2 * k + 1 :=
    fun j k hk' ↦ by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega : 2 * k + 1 < 2 * K)]
  have hmod2_odd : ∀ j k, (j * (2 * K) + (2 * k + 1)) % 2 = 1 := fun j k ↦ by
    rw [Nat.add_mod, show j * (2 * K) = 2 * (j * K) by ring, Nat.mul_mod_right, zero_add,
      Nat.mod_mod]
    omega
  have hsum_lin : ∀ ω : ShigaCoin,
      ∑ r ∈ range L, X r ω * shigaCoinEps K r ω =
        ∑ j ∈ range m, (∑ k ∈ range K, A j k ω * shigaXi j k ω +
          ∑ k ∈ range K, B j k ω * shigaEta j k ω) := by
    intro ω
    rw [show L = m * (2 * K) from rfl, sum_range_mul_block]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_range_two_mul]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < K := Finset.mem_range.1 hk
      simp only [X, shigaCoinEps, shigaCoinIdx, hdiv_even j k hk', hmod_even j k hk',
        hmod2_even j k, Nat.mul_div_right _ two_pos, show (0 : ℕ) ≠ 1 by decide, decide_false,
        ↓reduceIte, shigaXi]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < K := Finset.mem_range.1 hk
      have hdiv2 : (2 * k + 1) / 2 = k := by omega
      simp only [X, shigaCoinEps, shigaCoinIdx, hdiv_odd j k hk', hmod_odd j k hk',
        hmod2_odd j k, hdiv2, decide_true, ↓reduceIte, shigaEta]
  have hsum_sq : ∀ ω : ShigaCoin,
      ∑ r ∈ range L, (X r ω) ^ 2 =
        ∑ j ∈ range m, (∑ k ∈ range K, (A j k ω) ^ 2 + ∑ k ∈ range K, (B j k ω) ^ 2) := by
    intro ω
    rw [show L = m * (2 * K) from rfl, sum_range_mul_block]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_range_two_mul]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < K := Finset.mem_range.1 hk
      simp only [X, hdiv_even j k hk', hmod_even j k hk', hmod2_even j k,
        Nat.mul_div_right _ two_pos, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < K := Finset.mem_range.1 hk
      have hdiv2 : (2 * k + 1) / 2 = k := by omega
      simp only [X, hdiv_odd j k hk', hmod_odd j k hk', hmod2_odd j k, hdiv2, ↓reduceIte]
  have hbdg := rademacher_bdg_even (shigaCoinFiltration K) L X (shigaCoinEps K)
    hX_meas hX_bdd (fun r _ ↦ stronglyMeasurable_shigaCoinEps K r)
    (fun r _ ω ↦ shigaCoinEps_sq K r ω) (fun r _ ↦ condExp_shigaCoinEps_eq_zero K r) hp
  simpa only [hsum_lin, hsum_sq] using hbdg

end ShigaCoinSpace

/-! ### Section 2: Clamped Nonlinearity, Bounded Basis Approximants, and Step Sizes -/

section ClampedBasisAndSigma

/-- Lipschitz-truncated diffusion coefficient `min (u ^ γ) (c * u)` for `u ≥ 0`, `0` for `u < 0`. -/
def shigaSigma (γ c u : ℝ) : ℝ :=
  if 0 ≤ u then min (u ^ γ) (c * u) else 0

@[simp] lemma shigaSigma_zero {γ : ℝ} (hγ : 0 < γ) (c : ℝ) : shigaSigma γ c 0 = 0 := by
  simp [shigaSigma, Real.zero_rpow hγ.ne']

lemma measurable_shigaSigma (γ c : ℝ) : Measurable (shigaSigma γ c) := by
  unfold shigaSigma
  refine Measurable.ite (measurableSet_Ici : MeasurableSet {u : ℝ | 0 ≤ u}) ?_ measurable_const
  exact (measurable_id.pow_const γ).min (measurable_const.mul measurable_id)

lemma shigaSigma_nonneg {γ c u : ℝ} (hc : 0 ≤ c) : 0 ≤ shigaSigma γ c u := by
  unfold shigaSigma
  split_ifs with hu
  · exact le_min (rpow_nonneg hu γ) (mul_nonneg hc hu)
  · exact le_rfl

lemma shigaSigma_le_mul {γ c u : ℝ} (hu : 0 ≤ u) : shigaSigma γ c u ≤ c * u := by
  simp [shigaSigma, hu]

lemma shigaSigma_le_rpow {γ c u : ℝ} (hu : 0 ≤ u) : shigaSigma γ c u ≤ u ^ γ := by
  simp [shigaSigma, hu]

lemma shigaSigma_le_one_add {γ c u : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hu : 0 ≤ u) :
    shigaSigma γ c u ≤ 1 + u := by
  refine (shigaSigma_le_rpow hu).trans ?_
  by_cases h1 : u ≤ 1
  · have : u ^ γ ≤ 1 := rpow_le_one hu h1 hγ0
    linarith
  · have hu1 : 1 ≤ u := le_of_not_ge h1
    have : u ^ γ ≤ u := by
      simpa using rpow_le_rpow_of_exponent_le hu1 hγ1
    linarith

/-- Uniform deterministic approximation error `|shigaSigma γ c u - u ^ γ| ≤ c⁻¹` for `1/2 ≤ γ < 1`,
`c ≥ 1`, and ALL `u ≥ 0`. -/
lemma abs_shigaSigma_sub_rpow_le {γ c u : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    (hc : 1 ≤ c) (hu : 0 ≤ u) :
    |shigaSigma γ c u - u ^ γ| ≤ c⁻¹ := by
  have hγpos : 0 < γ := by linarith
  have hcpos : 0 < c := by linarith
  simp only [shigaSigma, hu, ↓reduceIte]
  rcases eq_or_lt_of_le hu with rfl | hupos
  · simp [Real.zero_rpow hγpos.ne', inv_nonneg.2 hcpos.le]
  by_cases hmin : u ^ γ ≤ c * u
  · rw [min_eq_left hmin, sub_self, abs_zero]
    exact inv_nonneg.2 hcpos.le
  · have hlt : c * u < u ^ γ := lt_of_not_ge hmin
    rw [min_eq_right hlt.le, abs_of_neg (sub_neg.2 hlt), neg_sub]
    have hu1 : u ≤ 1 := by
      by_contra hgt
      have h1 : 1 < u := lt_of_not_ge hgt
      have hpow : u ^ γ ≤ u := by simpa using rpow_le_rpow_of_exponent_le h1.le hγ₂.le
      have hcu : u ≤ c * u := le_mul_of_one_le_left hupos.le hc
      linarith
    have hhalf : u ^ γ ≤ √u := by
      rw [sqrt_eq_rpow]
      exact rpow_le_rpow_of_exponent_ge hupos hu1 (by linarith)
    have hsq : c * (√u * √u) < √u := by
      rw [mul_self_sqrt hu]; exact lt_of_lt_of_le hlt hhalf
    have hsqrt_pos : 0 < √u := sqrt_pos.2 hupos
    have hcsqrt : c * √u < 1 := by nlinarith
    have hsqrt_le : √u ≤ c⁻¹ := by
      rw [← one_div, le_div_iff₀ hcpos]; linarith
    have hcu_nn : 0 ≤ c * u := mul_nonneg hcpos.le hu
    linarith

/-- Measurable representative of the `k`-th orthonormal basis element of `L²(ℝ)`. -/
def shigaBasisRep (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (k : ℕ) : ℝ → ℝ :=
  (Lp.aestronglyMeasurable (b k)).mk (b k)

lemma measurable_shigaBasisRep (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (k : ℕ) :
    Measurable (shigaBasisRep b k) :=
  (Lp.aestronglyMeasurable (b k)).stronglyMeasurable_mk.measurable

lemma shigaBasisRep_ae_eq (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (k : ℕ) :
    shigaBasisRep b k =ᵐ[volume] (b k : ℝ → ℝ) :=
  (Lp.aestronglyMeasurable (b k)).ae_eq_mk.symm

lemma exists_clamp_radius_sq_le (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (n k : ℕ) :
    ∃ R : ℕ, 1 ≤ R ∧
      ∫ x : ℝ, (max (-(R : ℝ)) (min (R : ℝ) (shigaBasisRep b k x)) -
        shigaBasisRep b k x) ^ 2 ≤ (2 : ℝ)⁻¹ ^ (n + k + 2) := by
  let g : ℝ → ℝ := shigaBasisRep b k
  have hg_mem : MemLp g 2 volume := (Lp.memLp (b k)).ae_eq (shigaBasisRep_ae_eq b k).symm
  have hg_sq_int : Integrable (fun x : ℝ ↦ (g x) ^ 2) := hg_mem.integrable_sq
  have htend : Tendsto
      (fun R : ℕ ↦ ∫ x : ℝ, (max (-(R : ℝ)) (min (R : ℝ) (g x)) - g x) ^ 2)
      atTop (𝓝 (∫ _x : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ (g x) ^ 2) ?_ hg_sq_int ?_ ?_
    · intro R
      have hclamp_meas : Measurable (fun x : ℝ ↦ max (-(R : ℝ)) (min (R : ℝ) (g x))) :=
        measurable_const.max (measurable_const.min (measurable_shigaBasisRep b k))
      exact ((hclamp_meas.sub (measurable_shigaBasisRep b k)).pow_const 2).aestronglyMeasurable
    · intro R
      refine .of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle : |max (-(R : ℝ)) (min (R : ℝ) (g x)) - g x| ≤ |g x| := by
        have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
        rcases le_total (g x) (-(R : ℝ)) with h1 | h1
        · rw [min_eq_right (by linarith), max_eq_left h1, abs_of_nonneg (by linarith),
            abs_of_nonpos (by linarith)]
          linarith
        · rcases le_total (g x) (R : ℝ) with h2 | h2
          · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]
            exact abs_nonneg _
          · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonpos (by linarith),
              abs_of_nonneg (by linarith)]
            linarith
      calc (max (-(R : ℝ)) (min (R : ℝ) (g x)) - g x) ^ 2
          = |max (-(R : ℝ)) (min (R : ℝ) (g x)) - g x| ^ 2 := (sq_abs _).symm
        _ ≤ |g x| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
        _ = (g x) ^ 2 := sq_abs _
    · refine .of_forall fun x ↦ ?_
      have hev : (fun R : ℕ ↦ (max (-(R : ℝ)) (min (R : ℝ) (g x)) - g x) ^ 2) =ᶠ[atTop]
          fun _ ↦ (0 : ℝ) := by
        obtain ⟨N, hN⟩ := exists_nat_ge |g x|
        filter_upwards [Filter.eventually_ge_atTop N] with R hR
        have hle : |g x| ≤ (R : ℝ) := hN.trans (Nat.cast_le.2 hR)
        have habs := abs_le.1 hle
        rw [min_eq_right habs.2, max_eq_right habs.1, sub_self, zero_pow two_ne_zero]
      exact tendsto_const_nhds.congr' hev.symm
  rw [integral_zero] at htend
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + k + 2) := by positivity
  have hev := (htend.eventually (gt_mem_nhds hpos)).and (Filter.eventually_ge_atTop 1)
  obtain ⟨R, hR1, hR2⟩ := hev.exists
  exact ⟨R, hR2, hR1.le⟩

/-- Chosen clamping bound `R_{n,k} ≥ 1` for basis mode `k` at approximation level `n`. -/
def shigaBasisBound (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (n k : ℕ) : ℝ :=
  ((Classical.choose (exists_clamp_radius_sq_le b n k) : ℕ) : ℝ)

/-- Bounded measurable clamped approximant `b̃_{n,k}` of `(b k : ℝ → ℝ)`. -/
def shigaBasisClamp (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (n k : ℕ) (x : ℝ) : ℝ :=
  max (-(shigaBasisBound b n k)) (min (shigaBasisBound b n k) (shigaBasisRep b k x))

lemma shigaBasisBound_ge_one (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (n k : ℕ) :
    1 ≤ shigaBasisBound b n k := by
  unfold shigaBasisBound
  exact_mod_cast (Classical.choose_spec (exists_clamp_radius_sq_le b n k)).1

lemma measurable_shigaBasisClamp (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (n k : ℕ) :
    Measurable (shigaBasisClamp b n k) :=
  measurable_const.max (measurable_const.min (measurable_shigaBasisRep b k))

lemma abs_shigaBasisClamp_le (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (n k : ℕ)
    (x : ℝ) : |shigaBasisClamp b n k x| ≤ shigaBasisBound b n k := by
  have hR0 : 0 ≤ shigaBasisBound b n k := le_trans zero_le_one (shigaBasisBound_ge_one b n k)
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma integral_sq_shigaBasisClamp_sub_le (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (n k : ℕ) :
    ∫ x : ℝ, (shigaBasisClamp b n k x - (b k : ℝ → ℝ) x) ^ 2 ≤ (2 : ℝ)⁻¹ ^ (n + k + 2) := by
  have hae : (fun x : ℝ ↦ (shigaBasisClamp b n k x - (b k : ℝ → ℝ) x) ^ 2) =ᵐ[volume]
      fun x : ℝ ↦ (shigaBasisClamp b n k x - shigaBasisRep b k x) ^ 2 := by
    filter_upwards [shigaBasisRep_ae_eq b k] with x hx
    rw [hx]
  rw [integral_congr_ae hae]
  exact (Classical.choose_spec (exists_clamp_radius_sq_le b n k)).2

lemma memLp_shigaBasisClamp (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (n k : ℕ) :
    MemLp (shigaBasisClamp b n k) 2 volume := by
  have hle : ∀ x : ℝ, |shigaBasisClamp b n k x| ≤ |shigaBasisRep b k x| := fun x ↦ by
    have hR0 : 0 ≤ shigaBasisBound b n k := le_trans zero_le_one (shigaBasisBound_ge_one b n k)
    rcases le_total (shigaBasisRep b k x) (-(shigaBasisBound b n k)) with h1 | h1
    · have hval : shigaBasisClamp b n k x = -(shigaBasisBound b n k) := by
        rw [shigaBasisClamp, min_eq_right (by linarith), max_eq_left h1]
      rw [hval, abs_neg, abs_of_nonneg hR0, abs_of_nonpos (by linarith)]
      linarith
    · rcases le_total (shigaBasisRep b k x) (shigaBasisBound b n k) with h2 | h2
      · simp only [shigaBasisClamp, min_eq_right h2, max_eq_right h1, le_refl]
      · have hval : shigaBasisClamp b n k x = shigaBasisBound b n k := by
          rw [shigaBasisClamp, min_eq_left h2, max_eq_right (by linarith)]
        rw [hval, abs_of_nonneg hR0, abs_of_nonneg (by linarith)]
        exact h2
  have hg : MemLp (shigaBasisRep b k) 2 volume :=
    (Lp.memLp (b k)).ae_eq (shigaBasisRep_ae_eq b k).symm
  exact hg.mono (measurable_shigaBasisClamp b n k).aestronglyMeasurable
    (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hle x)

private lemma sq_integral_mul_le_mul_integral_sq {f g : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    (∫ x : ℝ, f x * g x) ^ 2 ≤ (∫ x : ℝ, (f x) ^ 2) * (∫ x : ℝ, (g x) ^ 2) := by
  let F : Lp ℝ 2 (volume : Measure ℝ) := hf.toLp f
  let G : Lp ℝ 2 (volume : Measure ℝ) := hg.toLp g
  have hinner : inner ℝ F G = ∫ x : ℝ, f x * g x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    rw [RCLike.inner_apply, conj_trivial, hfx, hgx, mul_comm]
  have hF : ‖F‖ ^ 2 = ∫ x : ℝ, (f x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hfx
    rw [RCLike.inner_apply, conj_trivial, hfx, sq]
  have hG : ‖G‖ ^ 2 = ∫ x : ℝ, (g x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hgx
    rw [RCLike.inner_apply, conj_trivial, hgx, sq]
  calc (∫ x : ℝ, f x * g x) ^ 2 = |inner ℝ F G| ^ 2 := by rw [hinner, sq_abs]
    _ ≤ (‖F‖ * ‖G‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm F G) 2
    _ = ‖F‖ ^ 2 * ‖G‖ ^ 2 := mul_pow _ _ _
    _ = (∫ x : ℝ, (f x) ^ 2) * (∫ x : ℝ, (g x) ^ 2) := by rw [hF, hG]

/-- Bessel inequality for the un-clamped Hilbert basis `b` on any `f ∈ L²(ℝ)`. -/
lemma sum_sq_integral_mul_basis_le (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {f : ℝ → ℝ} (hf : MemLp f 2 volume) (K : ℕ) :
    ∑ k ∈ range K, (∫ x : ℝ, f x * (b k : ℝ → ℝ) x) ^ 2 ≤ ∫ x : ℝ, (f x) ^ 2 := by
  let F : Lp ℝ 2 (volume : Measure ℝ) := hf.toLp f
  have hinner : ∀ k : ℕ, inner ℝ F (b k) = ∫ x : ℝ, f x * (b k : ℝ → ℝ) x := fun k ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  have hnorm : inner ℝ F F = ∫ x : ℝ, (f x) ^ 2 := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, sq]
  have hsum : Summable (fun k : ℕ ↦ (∫ x : ℝ, f x * (b k : ℝ → ℝ) x) ^ 2) := by
    refine (b.summable_inner_mul_inner F F).congr fun k ↦ ?_
    rw [real_inner_comm F (b k), hinner k, sq]
  have htsum : ∑' k : ℕ, (∫ x : ℝ, f x * (b k : ℝ → ℝ) x) ^ 2 = ∫ x : ℝ, (f x) ^ 2 := by
    have heq : (fun k : ℕ ↦ (∫ x : ℝ, f x * (b k : ℝ → ℝ) x) ^ 2) =
        fun k : ℕ ↦ inner ℝ F (b k) * inner ℝ (b k) F := by
      ext k; rw [real_inner_comm F (b k), hinner k, sq]
    rw [heq, b.tsum_inner_mul_inner F F, hnorm]
  rw [← htsum]
  exact hsum.sum_le_tsum (range K) (fun k _ ↦ sq_nonneg _)

/-- Approximate Bessel inequality for the clamped basis `shigaBasisClamp b n`:
`∑_{k < n+1} (∫ f b̃_{n,k})² ≤ 3 ∫ f²` uniformly in `n` and `f ∈ L²(ℝ)`. -/
lemma sum_sq_integral_mul_shigaBasisClamp_le
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) {f : ℝ → ℝ} (hf : MemLp f 2 volume)
    (n : ℕ) :
    ∑ k ∈ range (n + 1), (∫ x : ℝ, f x * shigaBasisClamp b n k x) ^ 2 ≤
      3 * ∫ x : ℝ, (f x) ^ 2 := by
  have hcs : ∀ k : ℕ,
      (∫ x : ℝ, f x * (shigaBasisClamp b n k x - (b k : ℝ → ℝ) x)) ^ 2 ≤
        (∫ x : ℝ, (f x) ^ 2) * (2 : ℝ)⁻¹ ^ (n + k + 2) := fun k ↦ by
    have hdiff : MemLp (fun x ↦ shigaBasisClamp b n k x - (b k : ℝ → ℝ) x) 2 volume :=
      (memLp_shigaBasisClamp b n k).sub (Lp.memLp (b k))
    exact (sq_integral_mul_le_mul_integral_sq hf hdiff).trans
      (mul_le_mul_of_nonneg_left (integral_sq_shigaBasisClamp_sub_le b n k)
        (integral_nonneg fun _ ↦ sq_nonneg _))
  have hsplit : ∀ k : ℕ,
      (∫ x : ℝ, f x * shigaBasisClamp b n k x) ^ 2 ≤
        2 * (∫ x : ℝ, f x * (b k : ℝ → ℝ) x) ^ 2 +
          2 * ((∫ x : ℝ, (f x) ^ 2) * (2 : ℝ)⁻¹ ^ (n + k + 2)) := fun k ↦ by
    have h1 : Integrable (fun x ↦ f x * (b k : ℝ → ℝ) x) := hf.integrable_mul (Lp.memLp (b k))
    have h2 : Integrable (fun x ↦ f x * (shigaBasisClamp b n k x - (b k : ℝ → ℝ) x)) :=
      hf.integrable_mul ((memLp_shigaBasisClamp b n k).sub (Lp.memLp (b k)))
    have heq : ∫ x : ℝ, f x * shigaBasisClamp b n k x =
        (∫ x : ℝ, f x * (b k : ℝ → ℝ) x) +
          (∫ x : ℝ, f x * (shigaBasisClamp b n k x - (b k : ℝ → ℝ) x)) := by
      rw [← integral_add h1 h2]
      refine integral_congr_ae (.of_forall fun x ↦ by ring)
    rw [heq]
    have hsq : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := fun u v ↦ by
      nlinarith [sq_nonneg (u - v)]
    exact (hsq _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hcs k) zero_le_two))
  have hgeom : ∑ k ∈ range (n + 1), (2 : ℝ)⁻¹ ^ (n + k + 2) ≤ 1 / 2 := by
    have hpow : ∀ k : ℕ, (2 : ℝ)⁻¹ ^ (n + k + 2) ≤ (2 : ℝ)⁻¹ ^ (k + 2) := fun k ↦
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc ∑ k ∈ range (n + 1), (2 : ℝ)⁻¹ ^ (n + k + 2)
        ≤ ∑ k ∈ range (n + 1), (2 : ℝ)⁻¹ ^ (k + 2) := sum_le_sum fun k _ ↦ hpow k
      _ = (1 / 4 : ℝ) * ∑ k ∈ range (n + 1), (2 : ℝ)⁻¹ ^ k := by
          rw [mul_sum]; refine sum_congr rfl fun k _ ↦ ?_; rw [pow_add]; norm_num; ring
      _ ≤ (1 / 4 : ℝ) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1),
            show ((2 : ℝ)⁻¹ - 1) = -(1 / 2) by norm_num]
          have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
          linarith
      _ = 1 / 2 := by norm_num
  calc ∑ k ∈ range (n + 1), (∫ x : ℝ, f x * shigaBasisClamp b n k x) ^ 2
      ≤ ∑ k ∈ range (n + 1), (2 * (∫ x : ℝ, f x * (b k : ℝ → ℝ) x) ^ 2 +
          2 * ((∫ x : ℝ, (f x) ^ 2) * (2 : ℝ)⁻¹ ^ (n + k + 2))) :=
        sum_le_sum fun k _ ↦ hsplit k
    _ = 2 * (∑ k ∈ range (n + 1), (∫ x : ℝ, f x * (b k : ℝ → ℝ) x) ^ 2) +
          2 * (∫ x : ℝ, (f x) ^ 2) * ∑ k ∈ range (n + 1), (2 : ℝ)⁻¹ ^ (n + k + 2) := by
        rw [sum_add_distrib, ← mul_sum]
        congr 1
        rw [mul_sum]
        refine sum_congr rfl fun k _ ↦ by ring
    _ ≤ 2 * (∫ x : ℝ, (f x) ^ 2) + 2 * (∫ x : ℝ, (f x) ^ 2) * (1 / 2) := by
        refine add_le_add (mul_le_mul_of_nonneg_left
          (sum_sq_integral_mul_basis_le b hf (n + 1)) zero_le_two)
          (mul_le_mul_of_nonneg_left hgeom
            (mul_nonneg zero_le_two (integral_nonneg fun _ ↦ sq_nonneg _)))
    _ = 3 * ∫ x : ℝ, (f x) ^ 2 := by ring

/-- Uniform error between the clamped-basis and true-basis finite sums of squared inner products. -/
lemma abs_sum_sq_shigaBasisClamp_sub_basis_le
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) {f : ℝ → ℝ} (hf : MemLp f 2 volume)
    (n : ℕ) :
    |∑ k ∈ range (n + 1), (∫ x : ℝ, f x * shigaBasisClamp b n k x) ^ 2 -
        ∑ k ∈ range (n + 1), (∫ x : ℝ, f x * (b k : ℝ → ℝ) x) ^ 2| ≤
      4 * (2 : ℝ)⁻¹ ^ (n / 2) * ∫ x : ℝ, (f x) ^ 2 := by
  let A : ℕ → ℝ := fun k ↦ ∫ x : ℝ, f x * shigaBasisClamp b n k x
  let B : ℕ → ℝ := fun k ↦ ∫ x : ℝ, f x * (b k : ℝ → ℝ) x
  have hf2_nn : 0 ≤ ∫ x : ℝ, (f x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hdiff_sum : ∑ k ∈ range (n + 1), (A k - B k) ^ 2 ≤
      (2 : ℝ)⁻¹ ^ (n + 1) * ∫ x : ℝ, (f x) ^ 2 := by
    have hterm : ∀ k : ℕ, (A k - B k) ^ 2 ≤ (∫ x : ℝ, (f x) ^ 2) * (2 : ℝ)⁻¹ ^ (n + k + 2) := by
      intro k
      have h1 : Integrable (fun x ↦ f x * shigaBasisClamp b n k x) :=
        hf.integrable_mul (memLp_shigaBasisClamp b n k)
      have h2 : Integrable (fun x ↦ f x * (b k : ℝ → ℝ) x) := hf.integrable_mul (Lp.memLp (b k))
      have heq : A k - B k = ∫ x : ℝ, f x * (shigaBasisClamp b n k x - (b k : ℝ → ℝ) x) := by
        dsimp only [A, B]
        rw [← integral_sub h1 h2]
        refine integral_congr_ae (.of_forall fun x ↦ by ring)
      rw [heq]
      have hdiff : MemLp (fun x ↦ shigaBasisClamp b n k x - (b k : ℝ → ℝ) x) 2 volume :=
        (memLp_shigaBasisClamp b n k).sub (Lp.memLp (b k))
      exact (sq_integral_mul_le_mul_integral_sq hf hdiff).trans
        (mul_le_mul_of_nonneg_left (integral_sq_shigaBasisClamp_sub_le b n k) hf2_nn)
    have hgeom : ∑ k ∈ range (n + 1), (2 : ℝ)⁻¹ ^ (n + k + 2) ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by
      have hfac : ∑ k ∈ range (n + 1), (2 : ℝ)⁻¹ ^ (n + k + 2) =
          (2 : ℝ)⁻¹ ^ (n + 2) * ∑ k ∈ range (n + 1), (2 : ℝ)⁻¹ ^ k := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [← pow_add]; congr 1; omega
      rw [hfac, geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
      have hle2 : ((2 : ℝ)⁻¹ ^ (n + 1) - 1) / ((2 : ℝ)⁻¹ - 1) ≤ 2 := by
        rw [show ((2 : ℝ)⁻¹ - 1) = -(1 / 2) by norm_num]
        have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
        linarith
      calc (2 : ℝ)⁻¹ ^ (n + 2) * (((2 : ℝ)⁻¹ ^ (n + 1) - 1) / ((2 : ℝ)⁻¹ - 1))
          ≤ (2 : ℝ)⁻¹ ^ (n + 2) * 2 := mul_le_mul_of_nonneg_left hle2 (by positivity)
        _ = (2 : ℝ)⁻¹ ^ (n + 1) := by rw [pow_succ]; ring
    calc ∑ k ∈ range (n + 1), (A k - B k) ^ 2
        ≤ ∑ k ∈ range (n + 1), (∫ x : ℝ, (f x) ^ 2) * (2 : ℝ)⁻¹ ^ (n + k + 2) :=
          sum_le_sum fun k _ ↦ hterm k
      _ = (∫ x : ℝ, (f x) ^ 2) * ∑ k ∈ range (n + 1), (2 : ℝ)⁻¹ ^ (n + k + 2) :=
          (mul_sum _ _ _).symm
      _ ≤ (∫ x : ℝ, (f x) ^ 2) * (2 : ℝ)⁻¹ ^ (n + 1) := mul_le_mul_of_nonneg_left hgeom hf2_nn
      _ = (2 : ℝ)⁻¹ ^ (n + 1) * ∫ x : ℝ, (f x) ^ 2 := mul_comm _ _
  have hadd_sum : ∑ k ∈ range (n + 1), (A k + B k) ^ 2 ≤ 8 * ∫ x : ℝ, (f x) ^ 2 := by
    have h1 : ∑ k ∈ range (n + 1), (A k + B k) ^ 2 ≤
        2 * (∑ k ∈ range (n + 1), (A k) ^ 2) + 2 * (∑ k ∈ range (n + 1), (B k) ^ 2) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun k _ ↦ by nlinarith [sq_nonneg (A k - B k)]
    have hA := sum_sq_integral_mul_shigaBasisClamp_le b hf n
    have hB := sum_sq_integral_mul_basis_le b hf (n + 1)
    linarith
  have hcs_fin :
      |∑ k ∈ range (n + 1), (A k ^ 2 - B k ^ 2)| ^ 2 ≤
        (∑ k ∈ range (n + 1), (A k - B k) ^ 2) * (∑ k ∈ range (n + 1), (A k + B k) ^ 2) := by
    have hfac : ∑ k ∈ range (n + 1), (A k ^ 2 - B k ^ 2) =
        ∑ k ∈ range (n + 1), (A k - B k) * (A k + B k) :=
      sum_congr rfl fun k _ ↦ by ring
    rw [hfac, sq_abs]
    exact Finset.sum_mul_sq_le_sq_mul_sq (range (n + 1)) (fun k ↦ A k - B k) (fun k ↦ A k + B k)
  have hsq_le : |∑ k ∈ range (n + 1), A k ^ 2 - ∑ k ∈ range (n + 1), B k ^ 2| ^ 2 ≤
      (4 * (2 : ℝ)⁻¹ ^ (n / 2) * ∫ x : ℝ, (f x) ^ 2) ^ 2 := by
    rw [← sum_sub_distrib]
    refine hcs_fin.trans ?_
    have hprod : (∑ k ∈ range (n + 1), (A k - B k) ^ 2) *
        (∑ k ∈ range (n + 1), (A k + B k) ^ 2) ≤
        ((2 : ℝ)⁻¹ ^ (n + 1) * ∫ x : ℝ, (f x) ^ 2) * (8 * ∫ x : ℝ, (f x) ^ 2) :=
      mul_le_mul hdiff_sum hadd_sum (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    refine hprod.trans ?_
    have hpow_le : (2 : ℝ)⁻¹ ^ (n + 1) ≤ ((2 : ℝ)⁻¹ ^ (n / 2)) ^ 2 := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc ((2 : ℝ)⁻¹ ^ (n + 1) * ∫ x : ℝ, (f x) ^ 2) * (8 * ∫ x : ℝ, (f x) ^ 2)
        ≤ (((2 : ℝ)⁻¹ ^ (n / 2)) ^ 2 * ∫ x : ℝ, (f x) ^ 2) * (8 * ∫ x : ℝ, (f x) ^ 2) := by
          gcongr
      _ = 8 * (((2 : ℝ)⁻¹ ^ (n / 2)) * ∫ x : ℝ, (f x) ^ 2) ^ 2 := by ring
      _ ≤ 16 * (((2 : ℝ)⁻¹ ^ (n / 2)) * ∫ x : ℝ, (f x) ^ 2) ^ 2 := by
          nlinarith [sq_nonneg (((2 : ℝ)⁻¹ ^ (n / 2)) * ∫ x : ℝ, (f x) ^ 2)]
      _ = (4 * (2 : ℝ)⁻¹ ^ (n / 2) * ∫ x : ℝ, (f x) ^ 2) ^ 2 := by ring
  nlinarith [abs_nonneg (∑ k ∈ range (n + 1), A k ^ 2 - ∑ k ∈ range (n + 1), B k ^ 2),
    show (0 : ℝ) ≤ 4 * (2 : ℝ)⁻¹ ^ (n / 2) * ∫ x : ℝ, (f x) ^ 2 by positivity]

/-- Number of discrete time steps per unit time `N_n ≥ n + 1`, chosen large enough that the
positivity-preservation factor is bounded by `1 / 2`. -/
def shigaStepsPerUnit (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n : ℕ) : ℕ :=
  max (n + 1)
    (⌈(2 * ∑ k ∈ range (n + 1),
      (shigaBasisBound b n k * (n + 1 : ℝ) + √(max M_h 0))) ^ 2⌉₊ + 1)

lemma shigaStepsPerUnit_ge (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (M_h : ℝ)
    (n : ℕ) : n + 1 ≤ shigaStepsPerUnit b M_h n :=
  le_max_left _ _

lemma shigaStepsPerUnit_pos (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (M_h : ℝ)
    (n : ℕ) : 0 < shigaStepsPerUnit b M_h n :=
  Nat.lt_of_lt_of_le (Nat.succ_pos n) (shigaStepsPerUnit_ge b M_h n)

/-- Discrete time step `δ_n = 1 / N_n ∈ (0, 1]`. -/
def shigaStepSize (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (M_h : ℝ) (n : ℕ) : ℝ :=
  1 / (shigaStepsPerUnit b M_h n : ℝ)

lemma shigaStepSize_pos (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (M_h : ℝ) (n : ℕ) :
    0 < shigaStepSize b M_h n := by
  unfold shigaStepSize
  have : 0 < (shigaStepsPerUnit b M_h n : ℝ) := Nat.cast_pos.2 (shigaStepsPerUnit_pos b M_h n)
  positivity

lemma shigaStepSize_le_inv (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (M_h : ℝ)
    (n : ℕ) : shigaStepSize b M_h n ≤ 1 / (n + 1 : ℝ) := by
  unfold shigaStepSize
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact_mod_cast shigaStepsPerUnit_ge b M_h n

lemma shigaStepSize_le_one (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (M_h : ℝ)
    (n : ℕ) : shigaStepSize b M_h n ≤ 1 := by
  refine (shigaStepSize_le_inv b M_h n).trans ?_
  rw [div_le_one (by positivity)]; linarith

lemma sqrt_shigaStepSize_mul_coeff_le_half
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (M_h : ℝ) (n : ℕ) :
    √(shigaStepSize b M_h n) *
        (∑ k ∈ range (n + 1), (shigaBasisBound b n k * (n + 1 : ℝ) + √(max M_h 0))) ≤ 1 / 2 := by
  set S : ℝ := ∑ k ∈ range (n + 1), (shigaBasisBound b n k * (n + 1 : ℝ) + √(max M_h 0))
  have hS_nn : 0 ≤ S := sum_nonneg fun k _ ↦
    add_nonneg (mul_nonneg (le_trans zero_le_one (shigaBasisBound_ge_one b n k)) (by positivity))
      (sqrt_nonneg _)
  have hN_ge : (2 * S) ^ 2 ≤ (shigaStepsPerUnit b M_h n : ℝ) := by
    have h1 : ⌈(2 * S) ^ 2⌉₊ ≤ shigaStepsPerUnit b M_h n :=
      (Nat.le_succ _).trans (le_max_right _ _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hsqrtN : 2 * S ≤ √(shigaStepsPerUnit b M_h n : ℝ) := by
    have h := sqrt_le_sqrt hN_ge
    rwa [sqrt_sq (by positivity)] at h
  have hNpos : 0 < (shigaStepsPerUnit b M_h n : ℝ) :=
    Nat.cast_pos.2 (shigaStepsPerUnit_pos b M_h n)
  rw [shigaStepSize, one_div, sqrt_inv]
  have hsqrt_pos : 0 < √(shigaStepsPerUnit b M_h n : ℝ) := sqrt_pos.2 hNpos
  calc (√(shigaStepsPerUnit b M_h n : ℝ))⁻¹ * S
      = S / √(shigaStepsPerUnit b M_h n : ℝ) := by rw [div_eq_inv_mul]
    _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hsqrt_pos two_pos]; linarith

end ClampedBasisAndSigma

end ProbabilityTheory.Shiga
