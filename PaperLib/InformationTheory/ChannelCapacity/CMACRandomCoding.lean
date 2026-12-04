module

public import PaperLib.InformationTheory.ChannelCapacity.CMACConfidential
public import PaperLib.InformationTheory.ChannelCapacity.CMACInformationDensity
public import PaperLib.InformationTheory.ChannelCapacity.ConditionalSoftCovering

import PaperLib.InformationTheory.ChannelCapacity.CMACCommonRate
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Superposition-Binning Random Coding Achievability for the CMAC-CM

This module proves the single-letter Liang–Poor (2008) achievability theorem for discrete
memoryless Cognitive Multiple-Access Channels with Confidential Messages (CMAC-CM) unconditionally
under standard Lean axioms.

Given a single-letter auxiliary distribution $p_{Q, X_2}$, conditional cloud-center kernel
$p_{U \mid Q}$, stochastic prefix channel $p_{X_1 \mid U}$, and CMAC-CM transition kernel $W$, we
construct a superposition-binning block code `cmacSuperpositionCode` with deterministic User 2
codewords $x_2^n(w_0)$, randomized bin codewords $u^n(w_0, w_1, \ell)$ passed through the prefix
channel $p_{X_1 \mid U}^n$, and a joint-and-conditional likelihood-ratio threshold decoder at the
destination. Averaging over independent random cloud-center and bin codebooks yields explicit
finite-blocklength expected block error and secrecy leakage bounds, from which simultaneous
existence of a deterministic codebook, strict-interior achievability, and the full closure
inclusion `cmacSingleLetterRegion W ⊆ operationalCMACSecrecyRegion W` follow.

## Main definitions

- `PaperLib.InformationTheory.cmacSuperpositionCode`: superposition-binning stochastic CMAC-CM
  block code with joint-and-conditional threshold decoding.

## Main results

- `PaperLib.InformationTheory.cmacSuperpositionCode_avgBlockError_eq`: exact destination average
  block error probability of `cmacSuperpositionCode`.
- `PaperLib.InformationTheory.cmacSuperpositionCode_secrecyLeakageRate_eq`: exact normalized
  secrecy leakage rate of `cmacSuperpositionCode` in terms of conditional soft-covering output
  distributions.
- `PaperLib.InformationTheory.expected_cmacSuperpositionCode_avgBlockError_le`: finite-blocklength
  expected destination block error bound over the random superposition-binning ensemble.
- `PaperLib.InformationTheory.expected_cmacSuperpositionCode_secrecyLeakageRate_le`:
  finite-blocklength expected secrecy leakage rate bound from conditional soft covering.
- `PaperLib.InformationTheory.exists_cmacBlockCode_error_and_leakage_le`: simultaneous existence
  of a CMAC-CM block code achieving both error and leakage bounds.
- `PaperLib.InformationTheory.strict_interior_mem_operationalCMACSecrecyRegion`: operational
  achievability of every strict-interior single-letter rate pair.
- `PaperLib.InformationTheory.cmacSingleLetterRegion_subset_operationalCMACSecrecyRegion`: full
  Liang–Poor single-letter achievability inclusion
  `cmacSingleLetterRegion W ⊆ operationalCMACSecrecyRegion W`.

## References

- Y. Liang and H. V. Poor, *"Multiple-Access Channels With Confidential Messages"*,
  *IEEE Trans. Inf. Theory* 54(3), 976–1002, 2008, DOI: 10.1109/TIT.2007.915706.
- P. Cuff, *"Distributed Channel Synthesis"*, *IEEE Trans. Inf. Theory* 59(11), 7071–7096, 2013,
  DOI: 10.1109/TIT.2013.2276775.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006,
  ISBN: 978-0-471-24195-9.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set _root_.InformationTheory

namespace PaperLib.InformationTheory

/-! ### Section 1: Product-Distribution Marginalization and Probabilistic Method -/

section ProductMarginalization

private lemma piSplit_toReal_dep {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → PMF α) (i₀ : ι) (a : α) (rest : {k : ι // k ≠ i₀} → α) :
    (PMF.pi p ((Equiv.piSplitAt i₀ (fun _ ↦ α)).symm (a, rest))).toReal =
      (p i₀ a).toReal * (PMF.pi (fun j : {k : ι // k ≠ i₀} ↦ p j.1) rest).toReal := by
  let eqv := (Equiv.piSplitAt i₀ (fun _ ↦ α)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hi : eqv (a, rest) i₀ = a := by simp [eqv]
  rw [hi]; congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i₀)]
  let esub : ↥(Finset.univ.erase i₀) ≃ {k : ι // k ≠ i₀} :=
    { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
      invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.1 = rest k := by simp [eqv, k.2]
  change (p k.1 (eqv (a, rest) k.1)).toReal = (p k.1 (rest k)).toReal; rw [hk]

private lemma sum_pi_toReal_mul_eval {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : ι → PMF α) (i₀ : ι) (g : α → ℝ) :
    (∑ f : ι → α, (PMF.pi p f).toReal * g (f i₀)) = ∑ a : α, (p i₀ a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i₀ (fun _ ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (rest : {k : ι // k ≠ i₀} → α),
      (PMF.pi p (eqv (a, rest))).toReal * g (eqv (a, rest) i₀) =
        ((p i₀ a).toReal * g a) *
          (PMF.pi (fun j : {k : ι // k ≠ i₀} ↦ p j.1) rest).toReal := fun a rest ↦ by
    have hi : eqv (a, rest) i₀ = a := by simp [eqv]
    rw [hi, piSplit_toReal_dep p i₀ a rest]; ring
  simp_rw [hterm, ← Finset.mul_sum,
    (PMF.pi (fun j : {k : ι // k ≠ i₀} ↦ p j.1)).sum_toReal_eq_one, mul_one]

private lemma sum_pi_toReal_mul_eval_pair {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : ι → PMF α) {i₀ i₁ : ι} (hne : i₁ ≠ i₀) (g : α → α → ℝ) :
    (∑ f : ι → α, (PMF.pi p f).toReal * g (f i₀) (f i₁)) =
      ∑ a : α, (p i₀ a).toReal * ∑ b : α, (p i₁ b).toReal * g a b := by
  let eqv := (Equiv.piSplitAt i₀ (fun _ ↦ α)).symm
  let j₁ : {k : ι // k ≠ i₀} := ⟨i₁, hne⟩
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (rest : {k : ι // k ≠ i₀} → α),
      (PMF.pi p (eqv (a, rest))).toReal * g (eqv (a, rest) i₀) (eqv (a, rest) i₁) =
        (p i₀ a).toReal *
          ((PMF.pi (fun j : {k : ι // k ≠ i₀} ↦ p j.1) rest).toReal * g a (rest j₁)) :=
    fun a rest ↦ by
      have h0 : eqv (a, rest) i₀ = a := by simp [eqv]
      have h1 : eqv (a, rest) i₁ = rest j₁ := by simp [eqv, j₁, hne]
      rw [h0, h1, piSplit_toReal_dep p i₀ a rest]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sum_pi_toReal_mul_eval (fun j : {k : ι // k ≠ i₀} ↦ p j.1) j₁ (g a)]

private lemma exists_le_of_sum_pmf_mul_le {α : Type*} [Fintype α] (p : PMF α)
    {f : α → ℝ} {B : ℝ} (hsum : ∑ a : α, (p a).toReal * f a ≤ B) :
    ∃ a : α, f a ≤ B := by
  by_contra h
  push Not at h
  obtain ⟨a₀, ha₀⟩ := p.support_nonempty
  have hp₀ : 0 < (p a₀).toReal := ENNReal.toReal_pos ha₀ (p.apply_ne_top a₀)
  have hlt : ∑ a : α, (p a).toReal * B < ∑ a : α, (p a).toReal * f a :=
    Finset.sum_lt_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (h a).le ENNReal.toReal_nonneg)
      ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (h a₀) hp₀⟩
  rw [← Finset.sum_mul, p.sum_toReal_eq_one, one_mul] at hlt
  linarith

private lemma sum_weighted_add {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (q : α → β → ℝ) (f g : α → β → ℝ) :
    (∑ a, p a * ∑ b, q a b * (f a b + g a b)) =
      (∑ a, p a * ∑ b, q a b * f a b) + (∑ a, p a * ∑ b, q a b * g a b) := by
  simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]

private lemma sum_weighted_sum {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (p : α → ℝ) (q : α → β → ℝ) (f : α → β → ι → ℝ) :
    (∑ a, p a * ∑ b, q a b * ∑ i, f a b i) = ∑ i, ∑ a, p a * ∑ b, q a b * f a b i := by
  have h1 : ∀ a, (∑ b, q a b * ∑ i, f a b i) = ∑ i, ∑ b, q a b * f a b i := fun a ↦ by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  simp_rw [h1, Finset.mul_sum]; exact Finset.sum_comm

private lemma sum_weighted_inner_sum {α β γ ι : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (s : Finset ι) (p : α → ℝ) (q : α → β → ℝ) (h : α → β → γ → ι → ℝ) :
    (∑ a, p a * ∑ b, q a b * ∑ c, ∑ i ∈ s, h a b c i) =
      ∑ i ∈ s, ∑ a, p a * ∑ b, q a b * ∑ c, h a b c i := by
  have hbc : ∀ a b, (∑ c, ∑ i ∈ s, h a b c i) = ∑ i ∈ s, ∑ c, h a b c i :=
    fun _ _ ↦ Finset.sum_comm
  have hab : ∀ a, (∑ b, q a b * ∑ i ∈ s, ∑ c, h a b c i) =
      ∑ i ∈ s, ∑ b, q a b * ∑ c, h a b c i := fun a ↦ by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  simp_rw [hbc, hab, Finset.mul_sum]; exact Finset.sum_comm

private lemma sum_weighted_const_add {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (p : PMF α) (q : α → PMF β) (c D K : ℝ) (f : α → β → ι → ℝ) :
    (∑ a, (p a).toReal * ∑ b, (q a b).toReal * (c * ((∑ i, f a b i) / D) + K)) =
      c * ((∑ i, ∑ a, (p a).toReal * ∑ b, (q a b).toReal * f a b i) / D) + K := by
  have h1 : ∀ a b, (q a b).toReal * (c * ((∑ i, f a b i) / D) + K) =
      (c / D) * (∑ i, (q a b).toReal * f a b i) + (q a b).toReal * K := fun a b ↦ by
    rw [← Finset.mul_sum]; ring
  have h2 : ∀ a, (∑ b, (q a b).toReal * (c * ((∑ i, f a b i) / D) + K)) =
      (c / D) * (∑ i, ∑ b, (q a b).toReal * f a b i) + K := fun a ↦ by
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      (q a).sum_toReal_eq_one, one_mul]
    congr 2; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  simp_rw [h2, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
  congr 1
  have h3 : (∑ a, (p a).toReal * ((c / D) * ∑ i, ∑ b, (q a b).toReal * f a b i)) =
      (c / D) * ∑ i, ∑ a, (p a).toReal * ∑ b, (q a b).toReal * f a b i := by
    simp_rw [mul_left_comm _ (c / D), ← Finset.mul_sum]; congr 1
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [h3]; ring

private lemma pmf_bind_const {α β : Type*} (p : PMF α) (q : PMF β) :
    p.bind (fun _ ↦ q) = q := by
  ext y; rw [PMF.bind_apply, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

private lemma pmf_map_const {α β : Type*} (p : PMF α) (b : β) :
    p.map (fun _ ↦ b) = PMF.pure b := by
  classical
  ext y; rw [PMF.map_apply, PMF.pure_apply]
  by_cases h : y = b
  · subst h; simp [p.tsum_coe]
  · simp [h]

private lemma pmf_uniformFintype_prod_bind {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    (PMF.uniformFintype α).bind (fun a ↦ (PMF.uniformFintype β).map (fun b ↦ (a, b))) =
      PMF.uniformFintype (α × β) := by
  classical
  ext ⟨a, b⟩
  rw [PMF.bind_apply, PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)),
    tsum_eq_single a]
  · rw [PMF.uniformFintype_apply, PMF.map_apply, tsum_eq_single b]
    · simp [PMF.uniformFintype_apply]
    · intro b' hb'; simp [hb'.symm]
  · intro a' ha'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [ha'.symm], mul_zero]

end ProductMarginalization

/-! ### Section 2: Superposition-Binning CMAC-CM Code and Exact Performance Identities -/

section SuperpositionCode

variable {Q U X₁ X₂ Y Y₂ : Type*}

private lemma pmf_bind_pair_apply {α β : Type*} (p : PMF α) (W : α → PMF β) (a : α) (b : β) :
    (p.bind fun a' ↦ (W a').map fun b' ↦ (a', b')) (a, b) = p a * W a b := by
  classical
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp
    · intro b' hb'; simp [hb'.symm]
  · intro a' ha'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [ha'.symm], mul_zero]

private lemma pmfShannonEntropyReal_bind_pair {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (W : α → PMF β) :
    pmfShannonEntropyReal (p.bind fun a ↦ (W a).map fun b ↦ (a, b)) =
      pmfShannonEntropyReal p + ∑ a : α, (p a).toReal * pmfShannonEntropyReal (W a) := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type, pmfShannonEntropyReal_def]
  simp_rw [pmfShannonEntropyReal_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsum :
      (∑ b : β, Real.negMulLog ((p.bind fun a' ↦ (W a').map fun b' ↦ (a', b')) (a, b)).toReal) =
      ∑ b : β, ((W a b).toReal * Real.negMulLog (p a).toReal +
        (p a).toReal * Real.negMulLog (W a b).toReal) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [pmf_bind_pair_apply, ENNReal.toReal_mul]
    by_cases ha : (p a).toReal = 0
    · simp [ha, Real.negMulLog]
    · by_cases hb : (W a b).toReal = 0
      · simp [hb, Real.negMulLog]
      · simp only [Real.negMulLog_def, Real.log_mul ha hb]; ring
  rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Superposition-binning stochastic CMAC-CM block code with deterministic User 2 cloud-center
codewords `x₂^n(w₀)`, uniform bin randomization `u^n(w₀, w₁, l)` passed through the memoryless
prefix channel `PMF.pi (pX₁ ∘ u)`, and joint-and-conditional likelihood-ratio threshold decoding at
the destination. -/
def cmacSuperpositionCode
    (n M₀ M₁ L : ℕ) (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (hL : 0 < L)
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) (τ₁ τ₀ : ℝ)
    (qx₂ : Fin M₀ → Fin n → Q × X₂)
    (u : Fin M₀ → Fin M₁ → Fin L → Fin n → U) :
    CMACBlockCode X₁ X₂ Y Y₂ n M₀ M₁ where
  enc₁ w₀ w₁ :=
    let _ : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
    (PMF.uniformFintype (Fin L)).bind fun l ↦ PMF.pi fun i ↦ pX₁ (u w₀ w₁ l i)
  enc₂ w₀ := PMF.pure fun i ↦ (qx₂ w₀ i).2
  dec y := by
    classical
    exact if h : ∃ w₀ w₁ l,
        (qx₂ w₀, u w₀ w₁ l, y) ∈
          cmacDestCondThresholdSet n pU pX₁ W τ₁ ∩
            cmacDestJointThresholdSet n pQX₂ pU pX₁ W τ₀
      then (h.choose, h.choose_spec.choose)
      else (⟨0, hM₀⟩, ⟨0, hM₁⟩)

/-- Exact destination average block error probability of `cmacSuperpositionCode` in terms of the
effective destination channel `cmacEffDestChannel pX₁ W`. -/
theorem cmacSuperpositionCode_avgBlockError_eq
    [Finite X₁] [Fintype Y] [Finite Y₂]
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace Y₂]
    (n M₀ M₁ L : ℕ) (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (hL : 0 < L)
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) (τ₁ τ₀ : ℝ)
    (qx₂ : Fin M₀ → Fin n → Q × X₂)
    (u : Fin M₀ → Fin M₁ → Fin L → Fin n → U) :
    let C := cmacSuperpositionCode n M₀ M₁ L hM₀ hM₁ hL pQX₂ pU pX₁ W τ₁ τ₀ qx₂ u
    C.avgBlockError W hM₀ hM₁ =
      (∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁, ∑ l : Fin L, ∑ y : Fin n → Y,
        if C.dec y ≠ (w₀, w₁) then
          (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (u w₀ w₁ l i, (qx₂ w₀ i).2)) y).toReal
        else 0) / ((M₀ : ℝ) * (M₁ : ℝ) * (L : ℝ)) := by
  intro C; classical
  let _ : Nonempty (Fin M₀) := Fin.pos_iff_nonempty.mp hM₀
  let _ : Nonempty (Fin M₁) := Fin.pos_iff_nonempty.mp hM₁
  let _ : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  let proj : Fin M₀ × Fin M₁ × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y) × (Fin n → Y₂) →
      Fin M₀ × Fin M₁ × (Fin n → Y) := fun ω ↦ (ω.1, ω.2.1, ω.2.2.2.2.1)
  have hproj : Measurable proj := by fun_prop
  let ν : PMF (Fin M₀ × Fin M₁ × (Fin n → Y)) :=
    (PMF.uniformFintype (Fin M₀)).bind fun w₀ ↦ (PMF.uniformFintype (Fin M₁)).bind fun w₁ ↦
      (PMF.uniformFintype (Fin L)).bind fun l ↦
        (PMF.pi fun i ↦ cmacEffDestChannel pX₁ W (u w₀ w₁ l i, (qx₂ w₀ i).2)).map
          fun y ↦ (w₀, w₁, y)
  have hmap : (C.jointPMF W hM₀ hM₁).map proj = ν := by
    rw [CMACBlockCode.jointPMF_def]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, proj, C, cmacSuperpositionCode,
      PMF.bind_bind, PMF.pure_bind, ν]
    congr 1; funext w₀; congr 1; funext w₁; congr 1; funext l
    have hcomp : ((PMF.pi fun i ↦ pX₁ (u w₀ w₁ l i)).bind fun x₁ ↦
        (PMF.pi fun i ↦ W (x₁ i, (qx₂ w₀ i).2)).map fun yy₂ ↦
          (w₀, w₁, fun i ↦ (yy₂ i).1)) =
        ((PMF.pi fun i ↦ pX₁ (u w₀ w₁ l i)).bind fun x₁ ↦
          (PMF.pi fun i ↦ W (x₁ i, (qx₂ w₀ i).2)).map fun yy₂ i ↦ (yy₂ i).1).map
          fun y ↦ (w₀, w₁, y) := by
      rw [PMF.map_bind]; congr 1; funext x₁; rw [PMF.map_comp]; rfl
    rw [hcomp, pi_pX₁_bind_dest n pX₁ W (u w₀ w₁ l) (fun i ↦ (qx₂ w₀ i).2)]
  have hν_apply : ∀ (w₀ : Fin M₀) (w₁ : Fin M₁) (y : Fin n → Y),
      ν (w₀, w₁, y) =
        ((M₀ : ℝ≥0∞) * (M₁ : ℝ≥0∞) * (L : ℝ≥0∞))⁻¹ *
          ∑ l : Fin L, PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (u w₀ w₁ l i, (qx₂ w₀ i).2)) y :=
    fun w₀ w₁ y ↦ by
      dsimp only [ν]; rw [PMF.bind_apply, tsum_eq_single w₀]
      · rw [PMF.uniformFintype_apply, Fintype.card_fin, PMF.bind_apply, tsum_eq_single w₁]
        · rw [PMF.uniformFintype_apply, Fintype.card_fin, PMF.bind_apply, tsum_fintype]
          have hterm : ∀ l : Fin L,
              PMF.uniformFintype (Fin L) l *
                ((PMF.pi fun i ↦ cmacEffDestChannel pX₁ W (u w₀ w₁ l i, (qx₂ w₀ i).2)).map
                  fun y' ↦ (w₀, w₁, y')) (w₀, w₁, y) =
                (L : ℝ≥0∞)⁻¹ *
                  PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (u w₀ w₁ l i, (qx₂ w₀ i).2)) y :=
            fun l ↦ by
              rw [PMF.uniformFintype_apply, Fintype.card_fin, PMF.map_apply, tsum_eq_single y]
              · simp
              · intro y' hy'; simp [hy'.symm]
          simp_rw [hterm, ← Finset.mul_sum]
          rw [ENNReal.mul_inv (Or.inl (by positivity))
              (Or.inl (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))),
            ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
          ring
        · intro w₁' hw₁'
          rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun l ↦ by
            rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [hw₁'.symm], mul_zero],
            mul_zero]
      · intro w₀' hw₀'
        rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun w₁' ↦ by
          rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun l ↦ by
            rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [hw₀'.symm], mul_zero],
            mul_zero],
          mul_zero]
  let E : Set (Fin M₀ × Fin M₁ × (Fin n → Y)) := {p | C.dec p.2.2 ≠ (p.1, p.2.1)}
  have hE_meas : MeasurableSet E := Set.Finite.measurableSet (Set.toFinite E)
  rw [CMACBlockCode.avgBlockError_def, show {ω | C.dec ω.2.2.2.2.1 ≠ (ω.1, ω.2.1)} = proj ⁻¹' E
      from rfl, CMACBlockCode.jointMeasure_def, Measure.real,
    ← Measure.map_apply hproj hE_meas, PMF.toMeasure_map _ _ hproj, hmap,
    PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum fun p _ ↦ by
      by_cases hp : p ∈ E
      · rw [Set.indicator_of_mem hp]; exact ν.apply_ne_top p
      · rw [Set.indicator_of_notMem hp]; exact ENNReal.zero_ne_top,
    Fintype.sum_prod_type, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w₀ _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hdec : C.dec y ≠ (w₀, w₁)
  · rw [Set.indicator_of_mem (show (w₀, w₁, y) ∈ E from hdec), hν_apply, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_sum fun l _ ↦ (PMF.pi _).apply_ne_top y]
    simp [hdec]
  · rw [Set.indicator_of_notMem (show (w₀, w₁, y) ∉ E from hdec), ENNReal.toReal_zero]; simp [hdec]

/-- Exact normalized secrecy leakage rate of `cmacSuperpositionCode` in terms of the conditional
soft-covering output distributions at the eavesdropper. -/
theorem cmacSuperpositionCode_secrecyLeakageRate_eq
    [Finite X₁] [Finite X₂] [Finite Y] [Fintype Y₂]
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y] [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    (n M₀ M₁ L : ℕ) (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (hL : 0 < L)
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) (τ₁ τ₀ : ℝ)
    (qx₂ : Fin M₀ → Fin n → Q × X₂)
    (u : Fin M₀ → Fin M₁ → Fin L → Fin n → U) :
    let _ : Nonempty (Fin M₁) := Fin.pos_iff_nonempty.mp hM₁
    let C := cmacSuperpositionCode n M₀ M₁ L hM₀ hM₁ hL pQX₂ pU pX₁ W τ₁ τ₀ qx₂ u
    let V_E : U × (Q × X₂) → PMF Y₂ := fun p ↦ cmacEffEavesChannel pX₁ W (p.1, p.2.2)
    let P_eaves : Fin M₀ → Fin M₁ → PMF (Fin n → Y₂) :=
      fun w₀ w₁ ↦ condSoftCoveringOutputPMF n L hL V_E (qx₂ w₀) (u w₀ w₁)
    C.secrecyLeakageRate W hM₀ hM₁ =
      ((∑ w₀ : Fin M₀,
          (pmfShannonEntropyReal ((PMF.uniformFintype (Fin M₁)).bind (P_eaves w₀)) -
            (∑ w₁ : Fin M₁, pmfShannonEntropyReal (P_eaves w₀ w₁)) / (M₁ : ℝ))) / (M₀ : ℝ)) /
        (n : ℝ) := by
  dsimp only
  have := Fintype.ofFinite X₂
  let _ : Nonempty (Fin M₀) := Fin.pos_iff_nonempty.mp hM₀
  let _ : Nonempty (Fin M₁) := Fin.pos_iff_nonempty.mp hM₁
  let _ : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  let C := cmacSuperpositionCode n M₀ M₁ L hM₀ hM₁ hL pQX₂ pU pX₁ W τ₁ τ₀ qx₂ u
  let V_E : U × (Q × X₂) → PMF Y₂ := fun p ↦ cmacEffEavesChannel pX₁ W (p.1, p.2.2)
  let P_eaves : Fin M₀ → Fin M₁ → PMF (Fin n → Y₂) :=
    fun w₀ w₁ ↦ condSoftCoveringOutputPMF n L hL V_E (qx₂ w₀) (u w₀ w₁)
  let Pbar : Fin M₀ → PMF (Fin n → Y₂) :=
    fun w₀ ↦ (PMF.uniformFintype (Fin M₁)).bind (P_eaves w₀)
  let Ω := Fin M₀ × Fin M₁ × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y) × (Fin n → Y₂)
  let A : Ω → Fin M₁ := fun ω ↦ ω.2.1
  let B : Ω → (Fin n → Y₂) × (Fin n → X₂) × Fin M₀ := fun ω ↦ (ω.2.2.2.2.2, ω.2.2.2.1, ω.1)
  have hA : Measurable A := by fun_prop
  have hB : Measurable B := by fun_prop
  rw [CMACBlockCode.secrecyLeakageRate_def]
  congr 1
  rw [toReal_mutualInfoRV_eq_add_sub_joint hA.aemeasurable hB.aemeasurable,
    shannonEntropyRVReal_def, shannonEntropyRVReal_def, shannonEntropyRVReal_def,
    CMACBlockCode.jointMeasure_def, PMF.toMeasure_map _ _ hA, PMF.toMeasure_map _ _ hB,
    PMF.toMeasure_map _ _ (hA.prodMk hB),
    shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure]
  have hP_eaves_bind : ∀ (w₀ : Fin M₀) (w₁ : Fin M₁),
      ((C.enc₁ w₀ w₁).bind fun x₁ ↦
          (PMF.pi fun i ↦ W (x₁ i, (qx₂ w₀ i).2)).map fun yy₂ i ↦ (yy₂ i).2) =
        P_eaves w₀ w₁ := fun w₀ w₁ ↦ by
    ext y₂; dsimp only [C, cmacSuperpositionCode, P_eaves, V_E]; rw [PMF.bind_bind]
    have hstep : (fun l : Fin L ↦ (PMF.pi fun i ↦ pX₁ (u w₀ w₁ l i)).bind fun x₁ ↦
        (PMF.pi fun i ↦ W (x₁ i, (qx₂ w₀ i).2)).map fun yy₂ i ↦ (yy₂ i).2) =
        (fun l : Fin L ↦ PMF.pi fun i ↦ cmacEffEavesChannel pX₁ W (u w₀ w₁ l i, (qx₂ w₀ i).2)) :=
      funext fun l ↦ pi_pX₁_bind_eaves n pX₁ W (u w₀ w₁ l) (fun i ↦ (qx₂ w₀ i).2)
    rw [hstep, condSoftCoveringOutputPMF_apply, PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformFintype_apply, Fintype.card_fin]
    rw [← Finset.mul_sum, ENNReal.div_eq_inv_mul]
  have hmapA : (C.jointPMF W hM₀ hM₁).map A = PMF.uniformFintype (Fin M₁) := by
    rw [CMACBlockCode.jointPMF_def]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, A, pmf_map_const, pmf_bind_const,
      PMF.bind_pure]
  let fB : Fin M₀ × (Fin n → Y₂) → (Fin n → Y₂) × (Fin n → X₂) × Fin M₀ :=
    fun p ↦ (p.2, fun i ↦ (qx₂ p.1 i).2, p.1)
  have hfB : Function.Injective fB := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; exact Prod.ext (congrArg (fun t ↦ t.2.2) h) (congrArg Prod.fst h)
  have hmapB : (C.jointPMF W hM₀ hM₁).map B =
      ((PMF.uniformFintype (Fin M₀)).bind fun w₀ ↦ (Pbar w₀).map fun y₂ ↦ (w₀, y₂)).map fB := by
    rw [CMACBlockCode.jointPMF_def]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, B, C, cmacSuperpositionCode,
      PMF.pure_bind, Pbar, fB]
    congr 1; funext w₀
    have hinner : ((PMF.uniformFintype (Fin M₁)).bind fun w₁ ↦
        (C.enc₁ w₀ w₁).bind fun x₁ ↦
          (PMF.pi fun i ↦ W (x₁ i, (qx₂ w₀ i).2)).map fun yy₂ ↦
            (fun i ↦ (yy₂ i).2, fun i ↦ (qx₂ w₀ i).2, w₀)) =
        ((PMF.uniformFintype (Fin M₁)).bind fun w₁ ↦
          (C.enc₁ w₀ w₁).bind fun x₁ ↦
            (PMF.pi fun i ↦ W (x₁ i, (qx₂ w₀ i).2)).map fun yy₂ i ↦ (yy₂ i).2).map
          fun y₂ ↦ (y₂, fun i ↦ (qx₂ w₀ i).2, w₀) := by
      rw [PMF.map_bind]; congr 1; funext w₁; rw [PMF.map_bind]; congr 1; funext x₁
      rw [PMF.map_comp]; rfl
    change ((PMF.uniformFintype (Fin M₁)).bind fun w₁ ↦
        (C.enc₁ w₀ w₁).bind fun x₁ ↦
          (PMF.pi fun i ↦ W (x₁ i, (qx₂ w₀ i).2)).map fun yy₂ ↦
            (fun i ↦ (yy₂ i).2, fun i ↦ (qx₂ w₀ i).2, w₀)) = _
    rw [hinner]; simp_rw [hP_eaves_bind w₀]; rw [PMF.map_bind]
  let fAB : (Fin M₀ × Fin M₁) × (Fin n → Y₂) →
      Fin M₁ × ((Fin n → Y₂) × (Fin n → X₂) × Fin M₀) :=
    fun p ↦ (p.1.2, (p.2, fun i ↦ (qx₂ p.1.1 i).2, p.1.1))
  have hfAB : Function.Injective fAB := by
    rintro ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩ h
    exact Prod.ext (Prod.ext (congrArg (fun t ↦ t.2.2.2) h) (congrArg Prod.fst h))
      (congrArg (fun t ↦ t.2.1) h)
  have hmapAB : (C.jointPMF W hM₀ hM₁).map (fun ω ↦ (A ω, B ω)) =
      ((PMF.uniformFintype (Fin M₀ × Fin M₁)).bind fun p ↦
        (P_eaves p.1 p.2).map fun y₂ ↦ (p, y₂)).map fAB := by
    rw [CMACBlockCode.jointPMF_def,
      ← pmf_uniformFintype_prod_bind (α := Fin M₀) (β := Fin M₁)]
    simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def,
      A, B, fAB]
    congr 1; funext w₀; congr 1; funext w₁
    change ((C.enc₁ w₀ w₁).bind fun x₁ ↦
        (PMF.pure fun i ↦ (qx₂ w₀ i).2).bind fun x₂ ↦
          (PMF.pi fun i ↦ W (x₁ i, x₂ i)).map fun yy₂ ↦
            (w₁, fun i ↦ (yy₂ i).2, x₂, w₀)) =
      (P_eaves w₀ w₁).map fun y₂ ↦ (w₁, y₂, fun i ↦ (qx₂ w₀ i).2, w₀)
    simp only [PMF.pure_bind]
    have hinner : ((C.enc₁ w₀ w₁).bind fun x₁ ↦
        (PMF.pi fun i ↦ W (x₁ i, (qx₂ w₀ i).2)).map fun yy₂ ↦
          (w₁, fun i ↦ (yy₂ i).2, fun i ↦ (qx₂ w₀ i).2, w₀)) =
        ((C.enc₁ w₀ w₁).bind fun x₁ ↦
          (PMF.pi fun i ↦ W (x₁ i, (qx₂ w₀ i).2)).map fun yy₂ i ↦ (yy₂ i).2).map
          fun y₂ ↦ (w₁, y₂, fun i ↦ (qx₂ w₀ i).2, w₀) := by
      rw [PMF.map_bind]; congr 1; funext x₁; rw [PMF.map_comp]; rfl
    rw [hinner, hP_eaves_bind w₀ w₁]
  have hH_A : pmfShannonEntropyReal ((C.jointPMF W hM₀ hM₁).map A) = Real.log (M₁ : ℝ) := by
    rw [hmapA, (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_fin]
  have hH_B : pmfShannonEntropyReal ((C.jointPMF W hM₀ hM₁).map B) =
      Real.log (M₀ : ℝ) + (∑ w₀ : Fin M₀, pmfShannonEntropyReal (Pbar w₀)) / (M₀ : ℝ) := by
    rw [hmapB, pmfShannonEntropyReal_map_of_injective _ hfB, pmfShannonEntropyReal_bind_pair,
      (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_fin]
    congr 1
    simp only [PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ← Finset.mul_sum, div_eq_inv_mul]
  have hH_AB : pmfShannonEntropyReal ((C.jointPMF W hM₀ hM₁).map (fun ω ↦ (A ω, B ω))) =
      Real.log (M₀ : ℝ) + Real.log (M₁ : ℝ) +
        (∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁, pmfShannonEntropyReal (P_eaves w₀ w₁)) /
          ((M₀ : ℝ) * (M₁ : ℝ)) := by
    rw [hmapAB, pmfShannonEntropyReal_map_of_injective _ hfAB,
      pmfShannonEntropyReal_bind_pair,
      (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr hM₀.ne') (Nat.cast_ne_zero.mpr hM₁.ne')]
    congr 1; rw [Fintype.sum_prod_type]
    simp only [PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← Finset.mul_sum,
      div_eq_inv_mul]
  rw [hH_A, hH_B, hH_AB, Finset.sum_sub_distrib, sub_div, ← Finset.sum_div, div_div,
    mul_comm (M₁ : ℝ) (M₀ : ℝ)]
  ring

end SuperpositionCode

/-! ### Section 3: Random Codebook Ensemble Error and Leakage Bounds -/

section RandomEnsembleBounds

variable {Q U X₁ X₂ Y Y₂ : Type*}

private lemma indicator_dec_ne_le
    {n M₀ M₁ L : ℕ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (hL : 0 < L)
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) (τ₁ τ₀ : ℝ)
    (qx₂ : Fin M₀ → Fin n → Q × X₂)
    (u : Fin M₀ → Fin M₁ → Fin L → Fin n → U)
    (w₀ : Fin M₀) (w₁ : Fin M₁) (l : Fin L) (y : Fin n → Y) :
    let C := cmacSuperpositionCode n M₀ M₁ L hM₀ hM₁ hL pQX₂ pU pX₁ W τ₁ τ₀ qx₂ u
    let T₁ := cmacDestCondThresholdSet n pU pX₁ W τ₁
    let T₀ := cmacDestJointThresholdSet n pQX₂ pU pX₁ W τ₀
    (if C.dec y ≠ (w₀, w₁) then (1 : ℝ) else 0) ≤
      T₁ᶜ.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀, u w₀ w₁ l, y) +
      T₀ᶜ.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀, u w₀ w₁ l, y) +
      (∑ w₁' ∈ Finset.univ.erase w₁, ∑ l' : Fin L,
        T₁.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀, u w₀ w₁' l', y)) +
      (∑ w₀' ∈ Finset.univ.erase w₀, ∑ w₁' : Fin M₁, ∑ l' : Fin L,
        T₀.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀', u w₀' w₁' l', y)) := by
  intro C T₁ T₀; classical
  have hnn1 : 0 ≤ T₁ᶜ.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀, u w₀ w₁ l, y) :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hnn2 : 0 ≤ T₀ᶜ.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀, u w₀ w₁ l, y) :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hnn3 : 0 ≤ ∑ w₁' ∈ Finset.univ.erase w₁, ∑ l' : Fin L,
      T₁.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀, u w₀ w₁' l', y) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hnn4 : 0 ≤ ∑ w₀' ∈ Finset.univ.erase w₀, ∑ w₁' : Fin M₁, ∑ l' : Fin L,
      T₀.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀', u w₀' w₁' l', y) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  by_cases herr : C.dec y ≠ (w₀, w₁)
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h herr)]
    by_cases h1 : (qx₂ w₀, u w₀ w₁ l, y) ∈ T₁
    · by_cases h0 : (qx₂ w₀, u w₀ w₁ l, y) ∈ T₀
      · have hex : ∃ a b c, (qx₂ a, u a b c, y) ∈ T₁ ∩ T₀ := ⟨w₀, w₁, l, h1, h0⟩
        have hdec : C.dec y = (hex.choose, hex.choose_spec.choose) := by
          change (if h : ∃ a b c, (qx₂ a, u a b c, y) ∈ T₁ ∩ T₀
            then (h.choose, h.choose_spec.choose) else (⟨0, hM₀⟩, ⟨0, hM₁⟩)) = _
          simp only [hex, ↓reduceDIte]
        obtain ⟨a₀, b₀, l', hdec', hl'⟩ :
            ∃ a₀ b₀ l', C.dec y = (a₀, b₀) ∧ (qx₂ a₀, u a₀ b₀ l', y) ∈ T₁ ∩ T₀ :=
          ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose, hdec,
            hex.choose_spec.choose_spec.choose_spec⟩
        by_cases hw₀ : a₀ = w₀
        · subst hw₀
          have hw₁ : b₀ ≠ w₁ := fun heq ↦ herr (by rw [hdec', heq])
          have hle3 : (1 : ℝ) ≤ ∑ w₁' ∈ Finset.univ.erase w₁, ∑ l'' : Fin L,
              T₁.indicator (fun _ ↦ (1 : ℝ)) (qx₂ a₀, u a₀ w₁' l'', y) :=
            calc (1 : ℝ) = T₁.indicator (fun _ ↦ (1 : ℝ)) (qx₂ a₀, u a₀ b₀ l', y) :=
                  (Set.indicator_of_mem hl'.1 (fun _ ↦ (1 : ℝ))).symm
              _ ≤ ∑ l'' : Fin L, T₁.indicator (fun _ ↦ (1 : ℝ)) (qx₂ a₀, u a₀ b₀ l'', y) :=
                  Finset.single_le_sum
                    (f := fun l'' ↦ T₁.indicator (fun _ ↦ (1 : ℝ)) (qx₂ a₀, u a₀ b₀ l'', y))
                    (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (Finset.mem_univ l')
              _ ≤ ∑ w₁' ∈ Finset.univ.erase w₁, ∑ l'' : Fin L,
                    T₁.indicator (fun _ ↦ (1 : ℝ)) (qx₂ a₀, u a₀ w₁' l'', y) :=
                  Finset.single_le_sum
                    (f := fun w₁' ↦ ∑ l'' : Fin L,
                      T₁.indicator (fun _ ↦ (1 : ℝ)) (qx₂ a₀, u a₀ w₁' l'', y))
                    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
                    (Finset.mem_erase.mpr ⟨hw₁, Finset.mem_univ _⟩)
          linarith
        · have hle4 : (1 : ℝ) ≤ ∑ w₀' ∈ Finset.univ.erase w₀, ∑ w₁' : Fin M₁, ∑ l'' : Fin L,
              T₀.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀', u w₀' w₁' l'', y) :=
            calc (1 : ℝ) = T₀.indicator (fun _ ↦ (1 : ℝ)) (qx₂ a₀, u a₀ b₀ l', y) :=
                  (Set.indicator_of_mem hl'.2 (fun _ ↦ (1 : ℝ))).symm
              _ ≤ ∑ l'' : Fin L, T₀.indicator (fun _ ↦ (1 : ℝ)) (qx₂ a₀, u a₀ b₀ l'', y) :=
                  Finset.single_le_sum
                    (f := fun l'' ↦ T₀.indicator (fun _ ↦ (1 : ℝ)) (qx₂ a₀, u a₀ b₀ l'', y))
                    (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (Finset.mem_univ l')
              _ ≤ ∑ w₁' : Fin M₁, ∑ l'' : Fin L,
                    T₀.indicator (fun _ ↦ (1 : ℝ)) (qx₂ a₀, u a₀ w₁' l'', y) :=
                  Finset.single_le_sum
                    (f := fun w₁' ↦ ∑ l'' : Fin L,
                      T₀.indicator (fun _ ↦ (1 : ℝ)) (qx₂ a₀, u a₀ w₁' l'', y))
                    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (Finset.mem_univ b₀)
              _ ≤ ∑ w₀' ∈ Finset.univ.erase w₀, ∑ w₁' : Fin M₁, ∑ l'' : Fin L,
                    T₀.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀', u w₀' w₁' l'', y) :=
                  Finset.single_le_sum
                    (f := fun w₀' ↦ ∑ w₁' : Fin M₁, ∑ l'' : Fin L,
                      T₀.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀', u w₀' w₁' l'', y))
                    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
                    (Finset.mem_erase.mpr ⟨hw₀, Finset.mem_univ _⟩)
          linarith
      · have h2 : T₀ᶜ.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀, u w₀ w₁ l, y) = 1 :=
          Set.indicator_of_mem h0 _; linarith
    · have h1' : T₁ᶜ.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀, u w₀ w₁ l, y) = 1 :=
        Set.indicator_of_mem h1 _; linarith
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (herr h)]; linarith

private lemma sum_bin_eval_single [Fintype U] {n M₁ L : ℕ} (μ : PMF (Fin n → U))
    (w₁ : Fin M₁) (l : Fin L) (g : (Fin n → U) → ℝ) :
    (∑ u0 : Fin M₁ → Fin L → Fin n → U,
      (PMF.pi (fun _ : Fin M₁ ↦ PMF.pi fun _ : Fin L ↦ μ) u0).toReal * g (u0 w₁ l)) =
      ∑ u1 : Fin n → U, (μ u1).toReal * g u1 := by
  rw [sum_pi_toReal_mul_eval (fun _ : Fin M₁ ↦ PMF.pi fun _ : Fin L ↦ μ) w₁ (fun c ↦ g (c l)),
    sum_pi_toReal_mul_eval (fun _ : Fin L ↦ μ) l g]

private lemma sum_bin_eval_triple [Fintype U] {n M₀ M₁ L : ℕ}
    (μ : Fin M₀ → PMF (Fin n → U)) (w₀ : Fin M₀) (w₁ : Fin M₁) (l : Fin L)
    (g : (Fin n → U) → ℝ) :
    (∑ u : Fin M₀ → Fin M₁ → Fin L → Fin n → U,
      (PMF.pi (fun a : Fin M₀ ↦ PMF.pi fun _ : Fin M₁ ↦ PMF.pi fun _ : Fin L ↦ μ a) u).toReal *
        g (u w₀ w₁ l)) =
      ∑ u1 : Fin n → U, (μ w₀ u1).toReal * g u1 := by
  rw [sum_pi_toReal_mul_eval (fun a : Fin M₀ ↦ PMF.pi fun _ : Fin M₁ ↦ PMF.pi fun _ : Fin L ↦ μ a)
      w₀ (fun u0 ↦ g (u0 w₁ l))]
  exact sum_bin_eval_single (μ w₀) w₁ l g

private lemma sum_bin_eval_sameCloud_pair [Fintype U] {n M₀ M₁ L : ℕ}
    (μ : Fin M₀ → PMF (Fin n → U)) (w₀ : Fin M₀) {w₁ w₁' : Fin M₁} (hw₁ : w₁' ≠ w₁)
    (l l' : Fin L) (g : (Fin n → U) → (Fin n → U) → ℝ) :
    (∑ u : Fin M₀ → Fin M₁ → Fin L → Fin n → U,
      (PMF.pi (fun a : Fin M₀ ↦ PMF.pi fun _ : Fin M₁ ↦ PMF.pi fun _ : Fin L ↦ μ a) u).toReal *
        g (u w₀ w₁ l) (u w₀ w₁' l')) =
      ∑ u1 : Fin n → U, (μ w₀ u1).toReal * ∑ u' : Fin n → U, (μ w₀ u').toReal * g u1 u' := by
  rw [sum_pi_toReal_mul_eval (fun a : Fin M₀ ↦ PMF.pi fun _ : Fin M₁ ↦ PMF.pi fun _ : Fin L ↦ μ a)
      w₀ (fun u0 ↦ g (u0 w₁ l) (u0 w₁' l')),
    sum_pi_toReal_mul_eval_pair (fun _ : Fin M₁ ↦ PMF.pi fun _ : Fin L ↦ μ w₀) hw₁
      (fun c c' ↦ g (c l) (c' l'))]
  have hs1 : ∀ c : Fin L → Fin n → U,
      (∑ c' : Fin L → Fin n → U, (PMF.pi (fun _ : Fin L ↦ μ w₀) c').toReal * g (c l) (c' l')) =
        ∑ u' : Fin n → U, (μ w₀ u').toReal * g (c l) u' := fun c ↦
    sum_pi_toReal_mul_eval (fun _ : Fin L ↦ μ w₀) l' (fun u' ↦ g (c l) u')
  simp_rw [hs1]
  exact sum_pi_toReal_mul_eval (fun _ : Fin L ↦ μ w₀) l
    (fun u1 ↦ ∑ u' : Fin n → U, (μ w₀ u').toReal * g u1 u')

private lemma sum_bin_eval_diffCloud_pair [Fintype U] {n M₀ M₁ L : ℕ}
    (μ : Fin M₀ → PMF (Fin n → U)) {w₀ w₀' : Fin M₀} (hw₀ : w₀' ≠ w₀)
    (w₁ w₁' : Fin M₁) (l l' : Fin L) (g : (Fin n → U) → (Fin n → U) → ℝ) :
    (∑ u : Fin M₀ → Fin M₁ → Fin L → Fin n → U,
      (PMF.pi (fun a : Fin M₀ ↦ PMF.pi fun _ : Fin M₁ ↦ PMF.pi fun _ : Fin L ↦ μ a) u).toReal *
        g (u w₀ w₁ l) (u w₀' w₁' l')) =
      ∑ u1 : Fin n → U, (μ w₀ u1).toReal * ∑ u' : Fin n → U, (μ w₀' u').toReal * g u1 u' := by
  rw [sum_pi_toReal_mul_eval_pair
    (fun a : Fin M₀ ↦ PMF.pi fun _ : Fin M₁ ↦ PMF.pi fun _ : Fin L ↦ μ a) hw₀
    (fun u0 u0' ↦ g (u0 w₁ l) (u0' w₁' l'))]
  have hs1 : ∀ u0 : Fin M₁ → Fin L → Fin n → U,
      (∑ u0' : Fin M₁ → Fin L → Fin n → U,
        (PMF.pi (fun _ : Fin M₁ ↦ PMF.pi fun _ : Fin L ↦ μ w₀') u0').toReal *
          g (u0 w₁ l) (u0' w₁' l')) =
        ∑ u' : Fin n → U, (μ w₀' u').toReal * g (u0 w₁ l) u' := fun u0 ↦
    sum_bin_eval_single (μ w₀') w₁' l' (fun u' ↦ g (u0 w₁ l) u')
  simp_rw [hs1]
  exact sum_bin_eval_single (μ w₀) w₁ l
    (fun u1 ↦ ∑ u' : Fin n → U, (μ w₀' u').toReal * g u1 u')

private lemma sum_effDest_indep_eq [Fintype U] [Fintype Y] {n : ℕ}
    (pU : Q → PMF U) (pX₁ : U → PMF X₁) (W : CMACTransitionKernel X₁ X₂ Y Y₂)
    (qx qx' : Fin n → Q × X₂) (g : (Fin n → U) → (Fin n → Y) → ℝ) :
    (∑ u1 : Fin n → U, (PMF.pi (fun i ↦ pU (qx i).1) u1).toReal *
      ∑ u' : Fin n → U, (PMF.pi (fun i ↦ pU (qx' i).1) u').toReal * ∑ y : Fin n → Y,
        (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (u1 i, (qx i).2)) y).toReal * g u' y) =
      ∑ u' : Fin n → U, (PMF.pi (fun i ↦ pU (qx' i).1) u').toReal * ∑ y : Fin n → Y,
        (PMF.pi (fun i ↦ cmacCondDestPMF pU pX₁ W (qx i)) y).toReal * g u' y := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u' _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hterm : ∀ u1 : Fin n → U,
      (PMF.pi (fun i ↦ pU (qx i).1) u1).toReal * ((PMF.pi (fun i ↦ pU (qx' i).1) u').toReal *
        ((PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (u1 i, (qx i).2)) y).toReal * g u' y)) =
        ((PMF.pi (fun i ↦ pU (qx i).1) u1).toReal *
          (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (u1 i, (qx i).2)) y).toReal) *
          ((PMF.pi (fun i ↦ pU (qx' i).1) u').toReal * g u' y) := fun _ ↦ by ring
  simp_rw [hterm, ← Finset.sum_mul, sum_pi_cmacEffDestChannel_eq n pU pX₁ W qx y]; ring

private lemma expected_miss_set_eq [Fintype Q] [Fintype U] [Fintype X₂] [Fintype Y]
    {n M₀ M₁ L : ℕ} (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂)
    (S : Set ((Fin n → Q × X₂) × (Fin n → U) × (Fin n → Y)))
    (w₀ : Fin M₀) (w₁ : Fin M₁) (l : Fin L) :
    (∑ qx₂ : Fin M₀ → Fin n → Q × X₂,
      (PMF.pi (fun _ : Fin M₀ ↦ PMF.pi fun _ : Fin n ↦ pQX₂) qx₂).toReal *
        ∑ u : Fin M₀ → Fin M₁ → Fin L → Fin n → U,
          (PMF.pi (fun a : Fin M₀ ↦ PMF.pi fun _ : Fin M₁ ↦
            PMF.pi fun _ : Fin L ↦ PMF.pi fun i : Fin n ↦ pU (qx₂ a i).1) u).toReal *
            ∑ y : Fin n → Y,
              (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (u w₀ w₁ l i, (qx₂ w₀ i).2)) y).toReal *
                S.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀, u w₀ w₁ l, y)) =
      ∑ z : (Fin n → Q × X₂) × (Fin n → U) × (Fin n → Y),
        S.indicator (fun z ↦ (cmacBlockDestJointPMF n pQX₂ pU pX₁ W z).toReal) z := by
  have houter : ∀ qx₂ : Fin M₀ → Fin n → Q × X₂,
      (∑ u : Fin M₀ → Fin M₁ → Fin L → Fin n → U,
        (PMF.pi (fun a : Fin M₀ ↦ PMF.pi fun _ : Fin M₁ ↦
          PMF.pi fun _ : Fin L ↦ PMF.pi fun i : Fin n ↦ pU (qx₂ a i).1) u).toReal *
          ∑ y : Fin n → Y,
            (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (u w₀ w₁ l i, (qx₂ w₀ i).2)) y).toReal *
              S.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀, u w₀ w₁ l, y)) =
        ∑ u0 : Fin n → U, (PMF.pi (fun i ↦ pU (qx₂ w₀ i).1) u0).toReal * ∑ y : Fin n → Y,
          (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (u0 i, (qx₂ w₀ i).2)) y).toReal *
            S.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀, u0, y) := fun qx₂ ↦
    sum_bin_eval_triple (fun a ↦ PMF.pi fun i ↦ pU (qx₂ a i).1) w₀ w₁ l
      (fun u0 ↦ ∑ y : Fin n → Y,
        (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (u0 i, (qx₂ w₀ i).2)) y).toReal *
          S.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀, u0, y))
  simp_rw [houter]
  rw [sum_pi_toReal_mul_eval (fun _ : Fin M₀ ↦ PMF.pi fun _ : Fin n ↦ pQX₂) w₀
    (fun qx ↦ ∑ u0 : Fin n → U, (PMF.pi (fun i ↦ pU (qx i).1) u0).toReal * ∑ y : Fin n → Y,
      (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (u0 i, (qx i).2)) y).toReal *
        S.indicator (fun _ ↦ (1 : ℝ)) (qx, u0, y)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun qx _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u0 _ ↦ ?_
  rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hmem : (qx, u0, y) ∈ S
  · simp only [Set.indicator_of_mem hmem, toReal_cmacBlockDestJointPMF]; ring
  · simp only [Set.indicator_of_notMem hmem, mul_zero]

private lemma expected_sameCloud_collision_le [Fintype Q] [Fintype U] [Fintype X₂] [Fintype Y]
    {n M₀ M₁ L : ℕ} (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) (τ₁ : ℝ)
    (w₀ : Fin M₀) {w₁ w₁' : Fin M₁} (hw₁ : w₁' ≠ w₁) (l l' : Fin L) :
    (∑ qx₂ : Fin M₀ → Fin n → Q × X₂,
      (PMF.pi (fun _ : Fin M₀ ↦ PMF.pi fun _ : Fin n ↦ pQX₂) qx₂).toReal *
        ∑ u : Fin M₀ → Fin M₁ → Fin L → Fin n → U,
          (PMF.pi (fun a : Fin M₀ ↦ PMF.pi fun _ : Fin M₁ ↦
            PMF.pi fun _ : Fin L ↦ PMF.pi fun i : Fin n ↦ pU (qx₂ a i).1) u).toReal *
            ∑ y : Fin n → Y,
              (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (u w₀ w₁ l i, (qx₂ w₀ i).2)) y).toReal *
                (cmacDestCondThresholdSet n pU pX₁ W τ₁).indicator (fun _ ↦ (1 : ℝ))
                  (qx₂ w₀, u w₀ w₁' l', y)) ≤
      Real.exp (-τ₁) := by
  let T₁ := cmacDestCondThresholdSet n pU pX₁ W τ₁
  calc _ ≤ ∑ qx₂ : Fin M₀ → Fin n → Q × X₂,
        (PMF.pi (fun _ : Fin M₀ ↦ PMF.pi fun _ : Fin n ↦ pQX₂) qx₂).toReal * Real.exp (-τ₁) := by
          refine Finset.sum_le_sum fun qx₂ _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rw [sum_bin_eval_sameCloud_pair (fun a ↦ PMF.pi fun i ↦ pU (qx₂ a i).1) w₀ hw₁ l l'
            (fun u1 u' ↦ ∑ y : Fin n → Y,
              (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (u1 i, (qx₂ w₀ i).2)) y).toReal *
                T₁.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀, u', y)),
            sum_effDest_indep_eq pU pX₁ W (qx₂ w₀) (qx₂ w₀)]
          refine (Finset.sum_congr rfl fun u' _ ↦ ?_).trans_le
            (cmacDestCondThresholdSet_prob_le n pU pX₁ W (qx₂ w₀) τ₁)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases hmem : (qx₂ w₀, u', y) ∈ cmacDestCondThresholdSet n pU pX₁ W τ₁
          · simp only [T₁, Set.indicator_of_mem hmem]; ring
          · simp only [T₁, Set.indicator_of_notMem hmem, mul_zero]
    _ = Real.exp (-τ₁) := by rw [← Finset.sum_mul, (PMF.pi _).sum_toReal_eq_one, one_mul]

private lemma expected_diffCloud_collision_le [Fintype Q] [Fintype U] [Fintype X₂] [Fintype Y]
    {n M₀ M₁ L : ℕ} (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) (τ₀ : ℝ)
    {w₀ w₀' : Fin M₀} (hw₀ : w₀' ≠ w₀) (w₁ w₁' : Fin M₁) (l l' : Fin L) :
    (∑ qx₂ : Fin M₀ → Fin n → Q × X₂,
      (PMF.pi (fun _ : Fin M₀ ↦ PMF.pi fun _ : Fin n ↦ pQX₂) qx₂).toReal *
        ∑ u : Fin M₀ → Fin M₁ → Fin L → Fin n → U,
          (PMF.pi (fun a : Fin M₀ ↦ PMF.pi fun _ : Fin M₁ ↦
            PMF.pi fun _ : Fin L ↦ PMF.pi fun i : Fin n ↦ pU (qx₂ a i).1) u).toReal *
            ∑ y : Fin n → Y,
              (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (u w₀ w₁ l i, (qx₂ w₀ i).2)) y).toReal *
                (cmacDestJointThresholdSet n pQX₂ pU pX₁ W τ₀).indicator (fun _ ↦ (1 : ℝ))
                  (qx₂ w₀', u w₀' w₁' l', y)) ≤
      Real.exp (-τ₀) := by
  let T₀ := cmacDestJointThresholdSet n pQX₂ pU pX₁ W τ₀
  have heq : (∑ qx₂ : Fin M₀ → Fin n → Q × X₂,
      (PMF.pi (fun _ : Fin M₀ ↦ PMF.pi fun _ : Fin n ↦ pQX₂) qx₂).toReal *
        ∑ u : Fin M₀ → Fin M₁ → Fin L → Fin n → U,
          (PMF.pi (fun a : Fin M₀ ↦ PMF.pi fun _ : Fin M₁ ↦
            PMF.pi fun _ : Fin L ↦ PMF.pi fun i : Fin n ↦ pU (qx₂ a i).1) u).toReal *
            ∑ y : Fin n → Y,
              (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (u w₀ w₁ l i, (qx₂ w₀ i).2)) y).toReal *
                T₀.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀', u w₀' w₁' l', y)) =
      ∑ qx₂ : Fin M₀ → Fin n → Q × X₂,
        (PMF.pi (fun _ : Fin M₀ ↦ PMF.pi fun _ : Fin n ↦ pQX₂) qx₂).toReal *
          ∑ u' : Fin n → U, (PMF.pi (fun i ↦ pU (qx₂ w₀' i).1) u').toReal * ∑ y : Fin n → Y,
            (PMF.pi (fun i ↦ cmacCondDestPMF pU pX₁ W (qx₂ w₀ i)) y).toReal *
              T₀.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀', u', y) := by
    refine Finset.sum_congr rfl fun qx₂ _ ↦ congrArg _ ?_
    rw [sum_bin_eval_diffCloud_pair (fun a ↦ PMF.pi fun i ↦ pU (qx₂ a i).1) hw₀ w₁ w₁' l l'
      (fun u1 u' ↦ ∑ y : Fin n → Y,
        (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (u1 i, (qx₂ w₀ i).2)) y).toReal *
          T₀.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀', u', y)),
      sum_effDest_indep_eq pU pX₁ W (qx₂ w₀) (qx₂ w₀')]
  refine heq.trans_le ?_
  rw [sum_pi_toReal_mul_eval_pair (fun _ : Fin M₀ ↦ PMF.pi fun _ : Fin n ↦ pQX₂) hw₀
    (fun qx qx' ↦ ∑ u' : Fin n → U, (PMF.pi (fun i ↦ pU (qx' i).1) u').toReal * ∑ y : Fin n → Y,
      (PMF.pi (fun i ↦ cmacCondDestPMF pU pX₁ W (qx i)) y).toReal *
        T₀.indicator (fun _ ↦ (1 : ℝ)) (qx', u', y))]
  have hrearr :
      (∑ qx : Fin n → Q × X₂, (PMF.pi (fun _ : Fin n ↦ pQX₂) qx).toReal *
        ∑ qx' : Fin n → Q × X₂, (PMF.pi (fun _ : Fin n ↦ pQX₂) qx').toReal *
          ∑ u' : Fin n → U, (PMF.pi (fun i ↦ pU (qx' i).1) u').toReal * ∑ y : Fin n → Y,
            (PMF.pi (fun i ↦ cmacCondDestPMF pU pX₁ W (qx i)) y).toReal *
              T₀.indicator (fun _ ↦ (1 : ℝ)) (qx', u', y)) =
        ∑ qx' : Fin n → Q × X₂, ∑ u' : Fin n → U, ∑ y : Fin n → Y,
          T₀.indicator (fun _ ↦ (PMF.pi (fun _ : Fin n ↦ pQX₂) qx').toReal *
            (PMF.pi (fun i ↦ pU (qx' i).1) u').toReal *
            (PMF.pi (fun _ : Fin n ↦ cmacDestOutputPMF pQX₂ pU pX₁ W) y).toReal)
            (qx', u', y) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun qx' _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u' _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hterm : ∀ qx : Fin n → Q × X₂,
        (PMF.pi (fun _ : Fin n ↦ pQX₂) qx).toReal *
          ((PMF.pi (fun _ : Fin n ↦ pQX₂) qx').toReal *
            ((PMF.pi (fun i ↦ pU (qx' i).1) u').toReal *
              ((PMF.pi (fun i ↦ cmacCondDestPMF pU pX₁ W (qx i)) y).toReal *
                T₀.indicator (fun _ ↦ (1 : ℝ)) (qx', u', y)))) =
          ((PMF.pi (fun _ : Fin n ↦ pQX₂) qx).toReal *
            (PMF.pi (fun i ↦ cmacCondDestPMF pU pX₁ W (qx i)) y).toReal) *
            ((PMF.pi (fun _ : Fin n ↦ pQX₂) qx').toReal *
              (PMF.pi (fun i ↦ pU (qx' i).1) u').toReal *
              T₀.indicator (fun _ ↦ (1 : ℝ)) (qx', u', y)) := fun _ ↦ by ring
    simp_rw [hterm, ← Finset.sum_mul, sum_pi_cmacCondDestPMF_eq n pQX₂ pU pX₁ W y]
    by_cases hmem : (qx', u', y) ∈ T₀
    · simp only [Set.indicator_of_mem hmem]; ring
    · simp only [Set.indicator_of_notMem hmem, mul_zero]
  rw [hrearr]; exact cmacDestJointThresholdSet_prob_le n pQX₂ pU pX₁ W τ₀

private abbrev cmacCloudPMF {Q X₂ : Type*} (n M₀ : ℕ) (pQX₂ : PMF (Q × X₂)) :
    PMF (Fin M₀ → Fin n → Q × X₂) :=
  PMF.pi fun _ : Fin M₀ ↦ PMF.pi fun _ : Fin n ↦ pQX₂

private abbrev cmacBinPMF {Q U X₂ : Type*} {n M₀ : ℕ} (M₁ L : ℕ) (pU : Q → PMF U)
    (qx₂ : Fin M₀ → Fin n → Q × X₂) :
    PMF (Fin M₀ → Fin M₁ → Fin L → Fin n → U) :=
  PMF.pi fun a : Fin M₀ ↦ PMF.pi fun _ : Fin M₁ ↦
    PMF.pi fun _ : Fin L ↦ PMF.pi fun i : Fin n ↦ pU (qx₂ a i).1

/-- **Expected destination block error bound**: averaging `cmacSuperpositionCode.avgBlockError` over
independent i.i.d. cloud-center codewords `qx₂` and conditional bin codewords `u` yields a
finite-blocklength Chebyshev-plus-union-bound error estimate. -/
theorem expected_cmacSuperpositionCode_avgBlockError_le
    [Fintype Q] [Fintype U] [Finite X₁] [Fintype X₂] [Fintype Y] [Finite Y₂]
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace Y₂]
    {n M₀ M₁ L : ℕ} (hn : 1 ≤ n) (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (hL : 0 < L)
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) {δ : ℝ} (hδ : 0 < δ) :
    let I₁ := ∑ z : (Q × X₂) × U × Y,
      (cmacReducedDestJointPMF pQX₂ pU pX₁ W z).toReal * cmacDestCondInfoDensity pU pX₁ W z
    let I₀ := ∑ z : (Q × X₂) × U × Y,
      (cmacReducedDestJointPMF pQX₂ pU pX₁ W z).toReal * cmacDestJointInfoDensity pQX₂ pU pX₁ W z
    let τ₁ := (n : ℝ) * (I₁ - δ)
    let τ₀ := (n : ℝ) * (I₀ - δ)
    (∑ qx₂ : Fin M₀ → Fin n → Q × X₂,
      (PMF.pi (fun _ : Fin M₀ ↦ PMF.pi fun _ : Fin n ↦ pQX₂) qx₂).toReal *
        ∑ u : Fin M₀ → Fin M₁ → Fin L → Fin n → U,
          (PMF.pi (fun a : Fin M₀ ↦ PMF.pi fun _ : Fin M₁ ↦
            PMF.pi fun _ : Fin L ↦ PMF.pi fun i : Fin n ↦ pU (qx₂ a i).1) u).toReal *
            (cmacSuperpositionCode n M₀ M₁ L hM₀ hM₁ hL pQX₂ pU pX₁ W τ₁ τ₀ qx₂ u).avgBlockError
              W hM₀ hM₁) ≤
      cmacDestCondInfoVariance pQX₂ pU pX₁ W / ((n : ℝ) * δ ^ 2) +
        cmacDestJointInfoVariance pQX₂ pU pX₁ W / ((n : ℝ) * δ ^ 2) +
        (M₁ : ℝ) * (L : ℝ) * Real.exp (-τ₁) +
        (M₀ : ℝ) * (M₁ : ℝ) * (L : ℝ) * Real.exp (-τ₀) := by
  intro I₁ I₀ τ₁ τ₀
  let T₁ := cmacDestCondThresholdSet n pU pX₁ W τ₁
  let T₀ := cmacDestJointThresholdSet n pQX₂ pU pX₁ W τ₀
  let P_cloud := cmacCloudPMF n M₀ pQX₂
  let P_bin := cmacBinPMF (X₂ := X₂) (n := n) (M₀ := M₀) M₁ L pU
  let py : (Fin M₀ → Fin n → Q × X₂) → (Fin M₀ → Fin M₁ → Fin L → Fin n → U) →
      Fin M₀ → Fin M₁ → Fin L → (Fin n → Y) → ℝ :=
    fun qx₂ u w₀ w₁ l y ↦
      (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (u w₀ w₁ l i, (qx₂ w₀ i).2)) y).toReal
  let B : ℝ :=
    cmacDestCondInfoVariance pQX₂ pU pX₁ W / ((n : ℝ) * δ ^ 2) +
      cmacDestJointInfoVariance pQX₂ pU pX₁ W / ((n : ℝ) * δ ^ 2) +
      (M₁ : ℝ) * (L : ℝ) * Real.exp (-τ₁) +
      (M₀ : ℝ) * (M₁ : ℝ) * (L : ℝ) * Real.exp (-τ₀)
  have hden_pos : (0 : ℝ) < (M₀ : ℝ) * (M₁ : ℝ) * (L : ℝ) := by positivity
  have hfixed : ∀ (w₀ : Fin M₀) (w₁ : Fin M₁) (l : Fin L),
      (∑ qx₂, (P_cloud qx₂).toReal * ∑ u, (P_bin qx₂ u).toReal * ∑ y : Fin n → Y,
        if (cmacSuperpositionCode n M₀ M₁ L hM₀ hM₁ hL pQX₂ pU pX₁ W τ₁ τ₀ qx₂ u).dec y ≠
            (w₀, w₁)
        then py qx₂ u w₀ w₁ l y else 0) ≤ B := fun w₀ w₁ l ↦ by
    have hpt : ∀ qx₂ u y,
        (if (cmacSuperpositionCode n M₀ M₁ L hM₀ hM₁ hL pQX₂ pU pX₁ W τ₁ τ₀ qx₂ u).dec y ≠
            (w₀, w₁) then py qx₂ u w₀ w₁ l y else 0) ≤
          py qx₂ u w₀ w₁ l y * T₁ᶜ.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀, u w₀ w₁ l, y) +
          py qx₂ u w₀ w₁ l y * T₀ᶜ.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀, u w₀ w₁ l, y) +
          (∑ w₁' ∈ Finset.univ.erase w₁, ∑ l' : Fin L,
            py qx₂ u w₀ w₁ l y * T₁.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀, u w₀ w₁' l', y)) +
          (∑ w₀' ∈ Finset.univ.erase w₀, ∑ w₁' : Fin M₁, ∑ l' : Fin L,
            py qx₂ u w₀ w₁ l y * T₀.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀', u w₀' w₁' l', y)) :=
      fun qx₂ u y ↦ by
        have hind := indicator_dec_ne_le hM₀ hM₁ hL pQX₂ pU pX₁ W τ₁ τ₀ qx₂ u w₀ w₁ l y
        have hpy_nn : 0 ≤ py qx₂ u w₀ w₁ l y := ENNReal.toReal_nonneg
        have hmul := mul_le_mul_of_nonneg_left hind hpy_nn
        have hlhs : py qx₂ u w₀ w₁ l y *
            (if (cmacSuperpositionCode n M₀ M₁ L hM₀ hM₁ hL pQX₂ pU pX₁ W τ₁ τ₀ qx₂ u).dec y ≠
                (w₀, w₁) then (1 : ℝ) else 0) =
            if (cmacSuperpositionCode n M₀ M₁ L hM₀ hM₁ hL pQX₂ pU pX₁ W τ₁ τ₀ qx₂ u).dec y ≠
                (w₀, w₁) then py qx₂ u w₀ w₁ l y else 0 := by split_ifs <;> simp
        rw [← hlhs]
        exact hmul.trans_eq (by simp only [py, T₁, T₀, mul_add, Finset.mul_sum])
    have hsplit : (∑ qx₂, (P_cloud qx₂).toReal * ∑ u, (P_bin qx₂ u).toReal * ∑ y : Fin n → Y,
        if (cmacSuperpositionCode n M₀ M₁ L hM₀ hM₁ hL pQX₂ pU pX₁ W τ₁ τ₀ qx₂ u).dec y ≠
            (w₀, w₁) then py qx₂ u w₀ w₁ l y else 0) ≤
        (∑ qx₂, (P_cloud qx₂).toReal * ∑ u, (P_bin qx₂ u).toReal * ∑ y,
          py qx₂ u w₀ w₁ l y * T₁ᶜ.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀, u w₀ w₁ l, y)) +
        (∑ qx₂, (P_cloud qx₂).toReal * ∑ u, (P_bin qx₂ u).toReal * ∑ y,
          py qx₂ u w₀ w₁ l y * T₀ᶜ.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀, u w₀ w₁ l, y)) +
        (∑ w₁' ∈ Finset.univ.erase w₁, ∑ l' : Fin L,
          ∑ qx₂, (P_cloud qx₂).toReal * ∑ u, (P_bin qx₂ u).toReal * ∑ y,
            py qx₂ u w₀ w₁ l y * T₁.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀, u w₀ w₁' l', y)) +
        (∑ w₀' ∈ Finset.univ.erase w₀, ∑ w₁' : Fin M₁, ∑ l' : Fin L,
          ∑ qx₂, (P_cloud qx₂).toReal * ∑ u, (P_bin qx₂ u).toReal * ∑ y,
            py qx₂ u w₀ w₁ l y * T₀.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀', u w₀' w₁' l', y)) := by
      calc _ ≤ ∑ qx₂, (P_cloud qx₂).toReal * ∑ u, (P_bin qx₂ u).toReal * ∑ y,
            (py qx₂ u w₀ w₁ l y * T₁ᶜ.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀, u w₀ w₁ l, y) +
              py qx₂ u w₀ w₁ l y * T₀ᶜ.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀, u w₀ w₁ l, y) +
              (∑ w₁' ∈ Finset.univ.erase w₁, ∑ l' : Fin L,
                py qx₂ u w₀ w₁ l y * T₁.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀, u w₀ w₁' l', y)) +
              (∑ w₀' ∈ Finset.univ.erase w₀, ∑ w₁' : Fin M₁, ∑ l' : Fin L,
                py qx₂ u w₀ w₁ l y * T₀.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀', u w₀' w₁' l', y))) :=
          Finset.sum_le_sum fun qx₂ _ ↦ mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun y _ ↦ hpt qx₂ u y) ENNReal.toReal_nonneg)
            ENNReal.toReal_nonneg
        _ = _ := by
          simp_rw [Finset.sum_add_distrib, sum_weighted_add]
          congr 1
          · congr 1; rw [sum_weighted_inner_sum (Finset.univ.erase w₁)]
            exact Finset.sum_congr rfl fun _ _ ↦ sum_weighted_inner_sum Finset.univ ..
          · rw [sum_weighted_inner_sum (Finset.univ.erase w₀)]
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [sum_weighted_inner_sum Finset.univ]
            exact Finset.sum_congr rfl fun _ _ ↦ sum_weighted_inner_sum Finset.univ ..
    have h1 := (expected_miss_set_eq pQX₂ pU pX₁ W T₁ᶜ w₀ w₁ l).trans_le
      (chebyshev_not_cmacDestCondThresholdSet hn pQX₂ pU pX₁ W hδ)
    have h2 := (expected_miss_set_eq pQX₂ pU pX₁ W T₀ᶜ w₀ w₁ l).trans_le
      (chebyshev_not_cmacDestJointThresholdSet hn pQX₂ pU pX₁ W hδ)
    have h3 : (∑ w₁' ∈ Finset.univ.erase w₁, ∑ l' : Fin L,
        ∑ qx₂, (P_cloud qx₂).toReal * ∑ u, (P_bin qx₂ u).toReal * ∑ y,
          py qx₂ u w₀ w₁ l y * T₁.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀, u w₀ w₁' l', y)) ≤
        (M₁ : ℝ) * (L : ℝ) * Real.exp (-τ₁) := by
      calc _ ≤ ∑ _w₁' ∈ Finset.univ.erase w₁, ∑ _l' : Fin L, Real.exp (-τ₁) :=
            Finset.sum_le_sum fun w₁' hw₁' ↦ Finset.sum_le_sum fun l' _ ↦
              expected_sameCloud_collision_le pQX₂ pU pX₁ W τ₁ w₀ (Finset.mem_erase.mp hw₁').1 l l'
        _ = ((Finset.univ.erase w₁).card : ℝ) * ((L : ℝ) * Real.exp (-τ₁)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M₁ : ℝ) * ((L : ℝ) * Real.exp (-τ₁)) := by
            gcongr; exact_mod_cast (Finset.card_erase_le (s := (Finset.univ : Finset (Fin M₁)))
              (a := w₁)).trans_eq (by simp)
        _ = (M₁ : ℝ) * (L : ℝ) * Real.exp (-τ₁) := by ring
    have h4 : (∑ w₀' ∈ Finset.univ.erase w₀, ∑ w₁' : Fin M₁, ∑ l' : Fin L,
        ∑ qx₂, (P_cloud qx₂).toReal * ∑ u, (P_bin qx₂ u).toReal * ∑ y,
          py qx₂ u w₀ w₁ l y * T₀.indicator (fun _ ↦ (1 : ℝ)) (qx₂ w₀', u w₀' w₁' l', y)) ≤
        (M₀ : ℝ) * (M₁ : ℝ) * (L : ℝ) * Real.exp (-τ₀) := by
      calc _ ≤ ∑ _w₀' ∈ Finset.univ.erase w₀, ∑ _w₁' : Fin M₁, ∑ _l' : Fin L, Real.exp (-τ₀) :=
            Finset.sum_le_sum fun w₀' hw₀' ↦ Finset.sum_le_sum fun w₁' _ ↦
              Finset.sum_le_sum fun l' _ ↦
                expected_diffCloud_collision_le pQX₂ pU pX₁ W τ₀ (Finset.mem_erase.mp hw₀').1
                  w₁ w₁' l l'
        _ = ((Finset.univ.erase w₀).card : ℝ) * ((M₁ : ℝ) * ((L : ℝ) * Real.exp (-τ₀))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M₀ : ℝ) * ((M₁ : ℝ) * ((L : ℝ) * Real.exp (-τ₀))) := by
            gcongr; exact_mod_cast (Finset.card_erase_le (s := (Finset.univ : Finset (Fin M₀)))
              (a := w₀)).trans_eq (by simp)
        _ = (M₀ : ℝ) * (M₁ : ℝ) * (L : ℝ) * Real.exp (-τ₀) := by ring
    dsimp only [T₁, T₀, P_cloud, P_bin, py] at hsplit h3 h4; linarith
  have herr_eq : ∀ qx₂ u,
      (cmacSuperpositionCode n M₀ M₁ L hM₀ hM₁ hL pQX₂ pU pX₁ W τ₁ τ₀ qx₂ u).avgBlockError
        W hM₀ hM₁ =
      (∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁, ∑ l : Fin L, ∑ y : Fin n → Y,
        if (cmacSuperpositionCode n M₀ M₁ L hM₀ hM₁ hL pQX₂ pU pX₁ W τ₁ τ₀ qx₂ u).dec y ≠
            (w₀, w₁) then py qx₂ u w₀ w₁ l y else 0) / ((M₀ : ℝ) * (M₁ : ℝ) * (L : ℝ)) :=
    fun qx₂ u ↦ cmacSuperpositionCode_avgBlockError_eq n M₀ M₁ L hM₀ hM₁ hL pQX₂ pU pX₁ W
      τ₁ τ₀ qx₂ u
  change (∑ qx₂, (P_cloud qx₂).toReal * ∑ u, (P_bin qx₂ u).toReal *
      (cmacSuperpositionCode n M₀ M₁ L hM₀ hM₁ hL pQX₂ pU pX₁ W τ₁ τ₀ qx₂ u).avgBlockError
        W hM₀ hM₁) ≤ B
  simp_rw [herr_eq, ← mul_div_assoc, ← Finset.sum_div, ← mul_div_assoc, ← Finset.sum_div]
  rw [sum_weighted_sum]
  have hswap : ∀ w₀ : Fin M₀,
      (∑ qx₂, (P_cloud qx₂).toReal * ∑ u, (P_bin qx₂ u).toReal *
        ∑ w₁ : Fin M₁, ∑ l : Fin L, ∑ y : Fin n → Y,
          if (cmacSuperpositionCode n M₀ M₁ L hM₀ hM₁ hL pQX₂ pU pX₁ W τ₁ τ₀ qx₂ u).dec y ≠
              (w₀, w₁) then py qx₂ u w₀ w₁ l y else 0) =
      ∑ w₁ : Fin M₁, ∑ l : Fin L, ∑ qx₂, (P_cloud qx₂).toReal * ∑ u, (P_bin qx₂ u).toReal *
        ∑ y : Fin n → Y,
          if (cmacSuperpositionCode n M₀ M₁ L hM₀ hM₁ hL pQX₂ pU pX₁ W τ₁ τ₀ qx₂ u).dec y ≠
              (w₀, w₁) then py qx₂ u w₀ w₁ l y else 0 := fun w₀ ↦ by
    rw [sum_weighted_sum]; exact Finset.sum_congr rfl fun _ _ ↦ sum_weighted_sum ..
  simp_rw [hswap]
  calc _ ≤ (∑ _w₀ : Fin M₀, ∑ _w₁ : Fin M₁, ∑ _l : Fin L, B) / ((M₀ : ℝ) * (M₁ : ℝ) * (L : ℝ)) :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun w₀ _ ↦ Finset.sum_le_sum fun w₁ _ ↦ Finset.sum_le_sum fun l _ ↦
            hfixed w₀ w₁ l)
          hden_pos.le
    _ = (((M₀ : ℝ) * (M₁ : ℝ) * (L : ℝ)) * B) / ((M₀ : ℝ) * (M₁ : ℝ) * (L : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ = B := mul_div_cancel_left₀ B hden_pos.ne'

/-- **Expected secrecy leakage rate bound**: averaging `cmacSuperpositionCode.secrecyLeakageRate`
over independent i.i.d. cloud-center codewords `qx₂` and conditional bin codewords `u` yields a
finite-blocklength conditional soft-covering leakage estimate. -/
theorem expected_cmacSuperpositionCode_secrecyLeakageRate_le
    [Fintype Q] [Fintype U] [Finite X₁] [Fintype X₂] [Finite Y] [Fintype Y₂]
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y] [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    {n M₀ M₁ L : ℕ} (hn : 1 ≤ n) (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (hL : 0 < L)
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) (τ₁ τ₀ : ℝ) {γ : ℝ}
    (hγ : condChannelInfoMean pQX₂ (fun s ↦ pU s.1)
      (fun p ↦ cmacEffEavesChannel pX₁ W (p.1, p.2.2)) < γ) :
    let V_E : U × (Q × X₂) → PMF Y₂ := fun p ↦ cmacEffEavesChannel pX₁ W (p.1, p.2.2)
    let I_E := condChannelInfoMean pQX₂ (fun s ↦ pU s.1) V_E
    (∑ qx₂ : Fin M₀ → Fin n → Q × X₂,
      (PMF.pi (fun _ : Fin M₀ ↦ PMF.pi fun _ : Fin n ↦ pQX₂) qx₂).toReal *
        ∑ u : Fin M₀ → Fin M₁ → Fin L → Fin n → U,
          (PMF.pi (fun a : Fin M₀ ↦ PMF.pi fun _ : Fin M₁ ↦
            PMF.pi fun _ : Fin L ↦ PMF.pi fun i : Fin n ↦ pU (qx₂ a i).1) u).toReal *
            (cmacSuperpositionCode n M₀ M₁ L hM₀ hM₁ hL pQX₂ pU pX₁ W τ₁ τ₀ qx₂ u
              ).secrecyLeakageRate W hM₀ hM₁) ≤
      (2 * Real.log (Fintype.card Y₂)) *
        (Real.sqrt (Real.exp ((n : ℝ) * γ) / (L : ℝ)) / 2 +
          condChannelInfoVariance pQX₂ (fun s ↦ pU s.1) V_E /
            ((n : ℝ) * (γ - I_E) ^ 2)) +
        2 * Real.log 2 / (n : ℝ) := by
  intro V_E I_E
  let P_cloud := cmacCloudPMF n M₀ pQX₂
  let P_bin := cmacBinPMF (X₂ := X₂) (n := n) (M₀ := M₀) M₁ L pU
  let d : (Fin M₀ → Fin n → Q × X₂) → (Fin M₀ → Fin M₁ → Fin L → Fin n → U) →
      Fin M₀ × Fin M₁ → ℝ :=
    fun qx₂ u p ↦
      pmfTVDist (condSoftCoveringOutputPMF n L hL V_E (qx₂ p.1) (u p.1 p.2))
        (condTargetOutputPMF n (fun s ↦ pU s.1) V_E (qx₂ p.1))
  have hM_pos : (0 : ℝ) < (M₀ : ℝ) * (M₁ : ℝ) := by positivity
  have hpt : ∀ qx₂ u,
      (cmacSuperpositionCode n M₀ M₁ L hM₀ hM₁ hL pQX₂ pU pX₁ W τ₁ τ₀ qx₂ u).secrecyLeakageRate
          W hM₀ hM₁ ≤
        (2 * Real.log (Fintype.card Y₂)) *
          ((∑ p : Fin M₀ × Fin M₁, d qx₂ u p) / ((M₀ : ℝ) * (M₁ : ℝ))) +
          2 * Real.log 2 / (n : ℝ) :=
    fun qx₂ u ↦ by
      have heq := cmacSuperpositionCode_secrecyLeakageRate_eq n M₀ M₁ L hM₀ hM₁ hL pQX₂ pU pX₁ W
        τ₁ τ₀ qx₂ u
      have hbd := condSoftCovering_mutualInfo_div_le hn hM₀ hM₁
        (fun w₀ w₁ ↦ condSoftCoveringOutputPMF n L hL V_E (qx₂ w₀) (u w₀ w₁))
        (fun w₀ ↦ condTargetOutputPMF n (fun s ↦ pU s.1) V_E (qx₂ w₀))
      dsimp only at heq hbd; rw [heq, Fintype.sum_prod_type]; exact hbd
  set R := Real.sqrt (Real.exp ((n : ℝ) * γ) / (L : ℝ)) / 2 +
    condChannelInfoVariance pQX₂ (fun s ↦ pU s.1) V_E / ((n : ℝ) * (γ - I_E) ^ 2)
  have hterm_le : ∀ p : Fin M₀ × Fin M₁,
      (∑ qx₂, (P_cloud qx₂).toReal * ∑ u, (P_bin qx₂ u).toReal * d qx₂ u p) ≤ R :=
    fun ⟨w₀, w₁⟩ ↦ by
      have hred : ∀ qx₂,
          (∑ u, (P_bin qx₂ u).toReal * d qx₂ u (w₀, w₁)) =
            ∑ c : Fin L → Fin n → U,
              (PMF.pi (fun _ : Fin L ↦ PMF.pi fun i : Fin n ↦ pU (qx₂ w₀ i).1) c).toReal *
                pmfTVDist (condSoftCoveringOutputPMF n L hL V_E (qx₂ w₀) c)
                  (condTargetOutputPMF n (fun s ↦ pU s.1) V_E (qx₂ w₀)) := fun qx₂ ↦ by
        rw [sum_pi_toReal_mul_eval (fun a : Fin M₀ ↦ PMF.pi fun _ : Fin M₁ ↦
              PMF.pi fun _ : Fin L ↦ PMF.pi fun i : Fin n ↦ pU (qx₂ a i).1) w₀
              (fun u0 ↦ pmfTVDist (condSoftCoveringOutputPMF n L hL V_E (qx₂ w₀) (u0 w₁))
                (condTargetOutputPMF n (fun s ↦ pU s.1) V_E (qx₂ w₀))),
          sum_pi_toReal_mul_eval (fun _ : Fin M₁ ↦
              PMF.pi fun _ : Fin L ↦ PMF.pi fun i : Fin n ↦ pU (qx₂ w₀ i).1) w₁
              (fun c ↦ pmfTVDist (condSoftCoveringOutputPMF n L hL V_E (qx₂ w₀) c)
                (condTargetOutputPMF n (fun s ↦ pU s.1) V_E (qx₂ w₀)))]
      simp_rw [hred]
      rw [sum_pi_toReal_mul_eval (fun _ : Fin M₀ ↦ PMF.pi fun _ : Fin n ↦ pQX₂) w₀
        (fun s ↦ ∑ c : Fin L → Fin n → U,
          (PMF.pi (fun _ : Fin L ↦ PMF.pi fun i : Fin n ↦ pU (s i).1) c).toReal *
            pmfTVDist (condSoftCoveringOutputPMF n L hL V_E s c)
              (condTargetOutputPMF n (fun s ↦ pU s.1) V_E s))]
      exact (expected_condSoftCovering_tvDist_le pQX₂ (fun s ↦ pU s.1) V_E n L hL γ).trans
        (add_le_add_right
          (chebyshev_condSoftCoveringThresholdSet_le pQX₂ (fun s ↦ pU s.1) V_E hn hγ) _)
  calc _ ≤ ∑ qx₂, (P_cloud qx₂).toReal * ∑ u, (P_bin qx₂ u).toReal *
        ((2 * Real.log (Fintype.card Y₂)) *
          ((∑ p : Fin M₀ × Fin M₁, d qx₂ u p) / ((M₀ : ℝ) * (M₁ : ℝ))) +
          2 * Real.log 2 / (n : ℝ)) :=
        Finset.sum_le_sum fun qx₂ _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hpt qx₂ u) ENNReal.toReal_nonneg)
          ENNReal.toReal_nonneg
    _ = (2 * Real.log (Fintype.card Y₂)) *
          ((∑ p : Fin M₀ × Fin M₁, ∑ qx₂, (P_cloud qx₂).toReal *
              ∑ u, (P_bin qx₂ u).toReal * d qx₂ u p) / ((M₀ : ℝ) * (M₁ : ℝ))) +
          2 * Real.log 2 / (n : ℝ) :=
        sum_weighted_const_add P_cloud P_bin (2 * Real.log (Fintype.card Y₂))
          ((M₀ : ℝ) * (M₁ : ℝ)) (2 * Real.log 2 / (n : ℝ)) d
    _ ≤ (2 * Real.log (Fintype.card Y₂)) * R + 2 * Real.log 2 / (n : ℝ) := by
        have havg : (∑ p : Fin M₀ × Fin M₁, ∑ qx₂, (P_cloud qx₂).toReal *
            ∑ u, (P_bin qx₂ u).toReal * d qx₂ u p) / ((M₀ : ℝ) * (M₁ : ℝ)) ≤ R := by
          calc _ ≤ (∑ _p : Fin M₀ × Fin M₁, R) / ((M₀ : ℝ) * (M₁ : ℝ)) :=
                div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ ↦ hterm_le p) hM_pos.le
            _ = (((M₀ : ℝ) * (M₁ : ℝ)) * R) / ((M₀ : ℝ) * (M₁ : ℝ)) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
                  Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
            _ = R := mul_div_cancel_left₀ R hM_pos.ne'
        gcongr

end RandomEnsembleBounds

/-! ### Section 4: Simultaneous Existence, Strict-Interior Achievability, and Liang–Poor Region -/

section Achievability

variable {Q U X₁ X₂ Y Y₂ : Type*}

/-- Simultaneous existence of a deterministic-codebook CMAC-CM block code achieving the combined
finite-blocklength error and secrecy-leakage bound. -/
theorem exists_cmacBlockCode_error_and_leakage_le
    [Fintype Q] [Fintype U] [Finite X₁] [Fintype X₂] [Fintype Y] [Fintype Y₂]
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    {n M₀ M₁ L : ℕ} (hn : 1 ≤ n) (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (hL : 0 < L)
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) {δ γ : ℝ} (hδ : 0 < δ)
    (hγ : condChannelInfoMean pQX₂ (fun s ↦ pU s.1)
      (fun p ↦ cmacEffEavesChannel pX₁ W (p.1, p.2.2)) < γ) :
    let I₁ := ∑ z : (Q × X₂) × U × Y,
      (cmacReducedDestJointPMF pQX₂ pU pX₁ W z).toReal * cmacDestCondInfoDensity pU pX₁ W z
    let I₀ := ∑ z : (Q × X₂) × U × Y,
      (cmacReducedDestJointPMF pQX₂ pU pX₁ W z).toReal * cmacDestJointInfoDensity pQX₂ pU pX₁ W z
    let V_E : U × (Q × X₂) → PMF Y₂ := fun p ↦ cmacEffEavesChannel pX₁ W (p.1, p.2.2)
    let I_E := condChannelInfoMean pQX₂ (fun s ↦ pU s.1) V_E
    let B : ℝ :=
      cmacDestCondInfoVariance pQX₂ pU pX₁ W / ((n : ℝ) * δ ^ 2) +
        cmacDestJointInfoVariance pQX₂ pU pX₁ W / ((n : ℝ) * δ ^ 2) +
        (M₁ : ℝ) * (L : ℝ) * Real.exp (-((n : ℝ) * (I₁ - δ))) +
        (M₀ : ℝ) * (M₁ : ℝ) * (L : ℝ) * Real.exp (-((n : ℝ) * (I₀ - δ))) +
        ((2 * Real.log (Fintype.card Y₂)) *
          (Real.sqrt (Real.exp ((n : ℝ) * γ) / (L : ℝ)) / 2 +
            condChannelInfoVariance pQX₂ (fun s ↦ pU s.1) V_E /
              ((n : ℝ) * (γ - I_E) ^ 2)) + 2 * Real.log 2 / (n : ℝ))
    ∃ C : CMACBlockCode X₁ X₂ Y Y₂ n M₀ M₁,
      C.avgBlockError W hM₀ hM₁ ≤ B ∧ C.secrecyLeakageRate W hM₀ hM₁ ≤ B := by
  intro I₁ I₀ V_E I_E B
  let τ₁ := (n : ℝ) * (I₁ - δ)
  let τ₀ := (n : ℝ) * (I₀ - δ)
  let P_cloud := cmacCloudPMF n M₀ pQX₂
  let P_bin := cmacBinPMF (X₂ := X₂) (n := n) (M₀ := M₀) M₁ L pU
  have herr := expected_cmacSuperpositionCode_avgBlockError_le hn hM₀ hM₁ hL pQX₂ pU pX₁ W hδ
  have hleak := expected_cmacSuperpositionCode_secrecyLeakageRate_le hn hM₀ hM₁ hL pQX₂ pU pX₁ W
    τ₁ τ₀ hγ
  have hcomb :
      (∑ qx₂, (P_cloud qx₂).toReal * ∑ u, (P_bin qx₂ u).toReal *
          ((cmacSuperpositionCode n M₀ M₁ L hM₀ hM₁ hL pQX₂ pU pX₁ W τ₁ τ₀ qx₂ u).avgBlockError
              W hM₀ hM₁ +
            (cmacSuperpositionCode n M₀ M₁ L hM₀ hM₁ hL pQX₂ pU pX₁ W τ₁ τ₀ qx₂ u
              ).secrecyLeakageRate W hM₀ hM₁)) ≤ B := by
    rw [sum_weighted_add]; exact add_le_add herr hleak
  obtain ⟨qx₂, hqx₂⟩ := exists_le_of_sum_pmf_mul_le P_cloud hcomb
  obtain ⟨u, hu⟩ := exists_le_of_sum_pmf_mul_le (P_bin qx₂) hqx₂
  let C := cmacSuperpositionCode n M₀ M₁ L hM₀ hM₁ hL pQX₂ pU pX₁ W τ₁ τ₀ qx₂ u
  exact ⟨C, by linarith [C.secrecyLeakageRate_nonneg W hM₀ hM₁],
    by linarith [C.avgBlockError_nonneg W hM₀ hM₁]⟩

private lemma condChannelInfoMean_cmacEaves_eq
    [Fintype Q] [Fintype U] [Finite X₁] [Fintype X₂] [Finite Y] [Fintype Y₂]
    [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) :
    condChannelInfoMean pQX₂ (fun s ↦ pU s.1) (fun p ↦ cmacEffEavesChannel pX₁ W (p.1, p.2.2)) =
      condMutualInfoRVReal (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2.2)
        (fun ω ↦ (ω.2.2.2.1, ω.1)) (cmacSingleLetterMeasure pQX₂ pU pX₁ W) := by
  have := Fintype.ofFinite X₁; have := Fintype.ofFinite Y
  let V_E : U × (Q × X₂) → PMF Y₂ := fun p ↦ cmacEffEavesChannel pX₁ W (p.1, p.2.2)
  rw [condChannelInfoMean_eq_sum_entropy_sub]
  let P := cmacSingleLetterMeasure pQX₂ pU pX₁ W
  let J := cmacSingleLetterPMF pQX₂ pU pX₁ W
  have hU_m : Measurable (fun ω : Q × U × X₁ × X₂ × Y × Y₂ ↦ ω.2.1) := by fun_prop
  have hY₂_m : Measurable (fun ω : Q × U × X₁ × X₂ × Y × Y₂ ↦ ω.2.2.2.2.2) := by fun_prop
  have hX₂Q_m : Measurable (fun ω : Q × U × X₁ × X₂ × Y × Y₂ ↦ (ω.2.2.2.1, ω.1)) := by fun_prop
  have hc1 := shannonEntropyReal_eq_snd_add_condEntropyReal
    (P.map fun ω ↦ (ω.2.2.2.2.2, (ω.2.2.2.1, ω.1)))
  have hc2 := shannonEntropyReal_eq_snd_add_condEntropyReal
    (P.map fun ω ↦ (ω.2.2.2.2.2, (ω.2.1, (ω.2.2.2.1, ω.1))))
  rw [Measure.snd_map_prodMk₀ hY₂_m.aemeasurable hX₂Q_m.aemeasurable] at hc1
  rw [Measure.snd_map_prodMk₀ hY₂_m.aemeasurable (hU_m.prodMk hX₂Q_m).aemeasurable] at hc2
  have hrhs_sub :
      condMutualInfoRVReal (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2.2)
        (fun ω ↦ (ω.2.2.2.1, ω.1)) P =
        (shannonEntropyReal (P.map fun ω ↦ (ω.2.2.2.2.2, (ω.2.2.2.1, ω.1))) -
          shannonEntropyReal (P.map fun ω ↦ (ω.2.2.2.1, ω.1))) -
        (shannonEntropyReal (P.map fun ω ↦ (ω.2.2.2.2.2, (ω.2.1, (ω.2.2.2.1, ω.1)))) -
          shannonEntropyReal (P.map fun ω ↦ (ω.2.1, (ω.2.2.2.1, ω.1)))) := by
    rw [condMutualInfoRVReal_comm hU_m.aemeasurable hY₂_m.aemeasurable hX₂Q_m.aemeasurable,
      condMutualInfoRVReal_eq_cond_sub hY₂_m.aemeasurable hU_m.aemeasurable hX₂Q_m.aemeasurable,
      condEntropyRVReal_def, condEntropyRVReal_def]
    linarith
  change _ = condMutualInfoRVReal (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2.2)
    (fun ω ↦ (ω.2.2.2.1, ω.1)) P
  rw [hrhs_sub]
  dsimp only [P]; rw [cmacSingleLetterMeasure_def,
    PMF.toMeasure_map _ _ (hY₂_m.prodMk hX₂Q_m), PMF.toMeasure_map _ _ hX₂Q_m,
    PMF.toMeasure_map _ _ (hY₂_m.prodMk (hU_m.prodMk hX₂Q_m)),
    PMF.toMeasure_map _ _ (hU_m.prodMk hX₂Q_m),
    shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure,
    shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure]
  let qY₂ : Q × X₂ → PMF Y₂ := fun s ↦ condChannelOutputPMF (fun s ↦ pU s.1) V_E s
  let pQX₂U : PMF ((Q × X₂) × U) := pQX₂.bind fun s ↦ (pU s.1).map fun u ↦ (s, u)
  have hE_bind : ∀ (s : Q × X₂) (u : U),
      ((pX₁ u).bind fun x₁ ↦ (W (x₁, s.2)).map Prod.snd) = V_E (u, s) := fun s u ↦ by
    ext y₂
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    dsimp only [V_E]
    rw [toReal_cmacEffEavesChannel, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun x₁ _ ↦
        ENNReal.mul_ne_top ((pX₁ u).apply_ne_top x₁) (((W (x₁, s.2)).map Prod.snd).apply_ne_top y₂)]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [ENNReal.toReal_mul, PMF.map_snd_apply_fintype,
      ENNReal.toReal_sum fun y _ ↦ (W (x₁, s.2)).apply_ne_top (y, y₂)]
  have hmap_X₂Q : J.map (fun ω ↦ (ω.2.2.2.1, ω.1)) = pQX₂.map Prod.swap := by
    dsimp only [J]; rw [cmacSingleLetterPMF_def]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_const, pmf_bind_const]; rfl
  have hmap_Y₂X₂Q : J.map (fun ω ↦ (ω.2.2.2.2.2, (ω.2.2.2.1, ω.1))) =
      (pQX₂.bind fun s ↦ (qY₂ s).map fun y₂ ↦ (s, y₂)).map (fun p ↦ (p.2, (p.1.2, p.1.1))) := by
    dsimp only [J]; rw [cmacSingleLetterPMF_def]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, qY₂, map_condChannelOutputPMF]
    congr 1; funext s; congr 1; funext u
    have h1 : ((pX₁ u).bind fun x₁ ↦ (W (x₁, s.2)).map fun yy₂ ↦ (yy₂.2, s.2, s.1)) =
        ((pX₁ u).bind fun x₁ ↦ (W (x₁, s.2)).map Prod.snd).map fun y₂ ↦ (y₂, s.2, s.1) := by
      rw [PMF.map_bind]; congr 1; funext x₁; rw [PMF.map_comp]; rfl
    rw [h1, hE_bind s u]
  have hmap_UX₂Q : J.map (fun ω ↦ (ω.2.1, (ω.2.2.2.1, ω.1))) =
      pQX₂U.map (fun p ↦ (p.2, (p.1.2, p.1.1))) := by
    dsimp only [J, pQX₂U]; rw [cmacSingleLetterPMF_def]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_const, pmf_bind_const]
    congr 1
  have hmap_Y₂UX₂Q : J.map (fun ω ↦ (ω.2.2.2.2.2, (ω.2.1, (ω.2.2.2.1, ω.1)))) =
      (pQX₂U.bind fun su ↦ (V_E (su.2, su.1)).map fun y₂ ↦ (su, y₂)).map
        (fun p ↦ (p.2, (p.1.2, (p.1.1.2, p.1.1.1)))) := by
    dsimp only [J, pQX₂U]; rw [cmacSingleLetterPMF_def]
    simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    congr 1; funext s; congr 1; funext u
    have h1 : ((pX₁ u).bind fun x₁ ↦ (W (x₁, s.2)).map fun yy₂ ↦ (yy₂.2, u, s.2, s.1)) =
        ((pX₁ u).bind fun x₁ ↦ (W (x₁, s.2)).map Prod.snd).map fun y₂ ↦ (y₂, u, s.2, s.1) := by
      rw [PMF.map_bind]; congr 1; funext x₁; rw [PMF.map_comp]; rfl
    rw [h1, hE_bind s u]
  have hinj1 : Function.Injective (fun p : (Q × X₂) × Y₂ ↦ (p.2, (p.1.2, p.1.1))) := by
    rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h; simp only [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext h.2.2 h.2.1) h.1
  have hinj2 : Function.Injective (fun p : (Q × X₂) × U ↦ (p.2, (p.1.2, p.1.1))) := by
    rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h; simp only [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext h.2.2 h.2.1) h.1
  have hinj3 : Function.Injective
      (fun p : ((Q × X₂) × U) × Y₂ ↦ (p.2, (p.1.2, (p.1.1.2, p.1.1.1)))) := by
    rintro ⟨⟨⟨_, _⟩, _⟩, _⟩ ⟨⟨⟨_, _⟩, _⟩, _⟩ h; simp only [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext (Prod.ext h.2.2.2 h.2.2.1) h.2.1) h.1
  rw [hmap_X₂Q, hmap_Y₂X₂Q, hmap_UX₂Q, hmap_Y₂UX₂Q,
    pmfShannonEntropyReal_map_of_injective _ Prod.swap_injective,
    pmfShannonEntropyReal_map_of_injective _ hinj1,
    pmfShannonEntropyReal_map_of_injective _ hinj2,
    pmfShannonEntropyReal_map_of_injective _ hinj3,
    pmfShannonEntropyReal_bind_pair pQX₂ qY₂,
    pmfShannonEntropyReal_bind_pair pQX₂U (fun su ↦ V_E (su.2, su.1)),
    Fintype.sum_prod_type (α₁ := Q × X₂) (α₂ := U)]
  have hrow : ∀ s : Q × X₂,
      (∑ u : U, (pQX₂U (s, u)).toReal * pmfShannonEntropyReal (V_E (u, s))) =
        (pQX₂ s).toReal * ∑ u : U, (pU s.1 u).toReal * pmfShannonEntropyReal (V_E (u, s)) :=
    fun s ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only [pQX₂U]; rw [pmf_bind_pair_apply, ENNReal.toReal_mul, mul_assoc]
  simp_rw [hrow, mul_sub, Finset.sum_sub_distrib]; ring

private lemma tendsto_const_div_nat_mul {C : ℝ} :
    Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) := by
  simpa using tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))

private lemma tendsto_exp_neg_mul_nat {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * c))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (Filter.Tendsto.atTop_mul_const hc (tendsto_natCast_atTop_atTop (R := ℝ))))

private lemma nat_ceil_exp_le_two_mul {x : ℝ} (hx : 0 ≤ x) :
    (⌈Real.exp x⌉₊ : ℝ) ≤ 2 * Real.exp x := by
  have h1 := Real.one_le_exp hx
  have h2 := Nat.ceil_lt_add_one (a := Real.exp x) (Real.exp_pos _).le
  linarith

/-- **Strict-interior achievability for the CMAC-CM**: every rate pair `(r₀, r₁)` with `0 ≤ r₀`,
`0 < r₁`, `r₁ < I(U; Y | X₂, Q) - I(U; Y₂ | X₂, Q)`, and
`r₀ + r₁ < I(U, X₂, Q; Y) - I(U; Y₂ | X₂, Q)` belongs to `operationalCMACSecrecyRegion W`. -/
theorem strict_interior_mem_operationalCMACSecrecyRegion
    [Fintype Q] [Fintype U] [Finite X₁] [Fintype X₂] [Fintype Y] [Fintype Y₂]
    [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) {r₀ r₁ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₁ : 0 < r₁)
    (h1 : r₁ < condMutualInfoRVReal (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2.1)
          (fun ω ↦ (ω.2.2.2.1, ω.1)) (cmacSingleLetterMeasure pQX₂ pU pX₁ W) -
        condMutualInfoRVReal (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2.2)
          (fun ω ↦ (ω.2.2.2.1, ω.1)) (cmacSingleLetterMeasure pQX₂ pU pX₁ W))
    (hsum : r₀ + r₁ < (mutualInfoRV (fun ω ↦ (ω.2.1, ω.2.2.2.1, ω.1))
          (fun ω ↦ ω.2.2.2.2.1) (cmacSingleLetterMeasure pQX₂ pU pX₁ W)).toReal -
        condMutualInfoRVReal (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2.2)
          (fun ω ↦ (ω.2.2.2.1, ω.1)) (cmacSingleLetterMeasure pQX₂ pU pX₁ W)) :
    (r₀, r₁) ∈ operationalCMACSecrecyRegion W := by
  let V_E : U × (Q × X₂) → PMF Y₂ := fun p ↦ cmacEffEavesChannel pX₁ W (p.1, p.2.2)
  let I₁ := ∑ z : (Q × X₂) × U × Y,
    (cmacReducedDestJointPMF pQX₂ pU pX₁ W z).toReal * cmacDestCondInfoDensity pU pX₁ W z
  let I₀ := ∑ z : (Q × X₂) × U × Y,
    (cmacReducedDestJointPMF pQX₂ pU pX₁ W z).toReal * cmacDestJointInfoDensity pQX₂ pU pX₁ W z
  let I_E := condChannelInfoMean pQX₂ (fun s ↦ pU s.1) V_E
  have hI₁ := sum_cmacDestCondInfoDensity_eq pQX₂ pU pX₁ W
  have hI₀ := sum_cmacDestJointInfoDensity_eq pQX₂ pU pX₁ W
  have hI_E := condChannelInfoMean_cmacEaves_eq pQX₂ pU pX₁ W
  have hI_E_nn : 0 ≤ I_E := condChannelInfoMean_nonneg pQX₂ (fun s ↦ pU s.1) V_E
  rw [← hI₁, ← hI_E] at h1; rw [← hI₀, ← hI_E] at hsum
  let Δ : ℝ := min (I₁ - I_E - r₁) (I₀ - I_E - (r₀ + r₁))
  let δ : ℝ := Δ / 8
  have hδ_pos : 0 < δ := by
    dsimp only [δ, Δ]
    exact div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  have hδ1 : r₁ + I_E + 3 * δ - I₁ ≤ -(5 * δ) := by
    have := min_le_left (I₁ - I_E - r₁) (I₀ - I_E - (r₀ + r₁)); dsimp only [δ, Δ] at *; linarith
  have hδ0 : r₀ + r₁ + I_E + 3 * δ - I₀ ≤ -(5 * δ) := by
    have := min_le_right (I₁ - I_E - r₁) (I₀ - I_E - (r₀ + r₁)); dsimp only [δ, Δ] at *; linarith
  let γ : ℝ := I_E + δ
  have hγ : I_E < γ := by dsimp only [γ]; linarith
  have hγ_sub : γ - I_E = δ := by dsimp only [γ]; ring
  let V₁ := cmacDestCondInfoVariance pQX₂ pU pX₁ W
  let V₀ := cmacDestJointInfoVariance pQX₂ pU pX₁ W
  let V_e := condChannelInfoVariance pQX₂ (fun s ↦ pU s.1) V_E
  let U_bound : ℕ → ℝ := fun n ↦
    (V₁ / δ ^ 2) / (n : ℝ) + (V₀ / δ ^ 2) / (n : ℝ) +
      4 * Real.exp (-((n : ℝ) * (5 * δ))) + 8 * Real.exp (-((n : ℝ) * (5 * δ))) +
      ((2 * Real.log (Fintype.card Y₂)) *
        (Real.exp (-((n : ℝ) * (δ / 2))) / 2 + (V_e / δ ^ 2) / (n : ℝ)) +
        (2 * Real.log 2) / (n : ℝ))
  have htend_U : Tendsto U_bound atTop (𝓝 0) := by
    have h_e5 := tendsto_exp_neg_mul_nat (by positivity : 0 < 5 * δ)
    have h_ef := (((tendsto_exp_neg_mul_nat (by positivity : 0 < δ / 2)).div_const 2).add
      (tendsto_const_div_nat_mul (C := V_e / δ ^ 2))).const_mul
      (2 * Real.log (Fintype.card Y₂))
    simpa [U_bound] using ((((tendsto_const_div_nat_mul (C := V₁ / δ ^ 2)).add
      (tendsto_const_div_nat_mul (C := V₀ / δ ^ 2))).add (h_e5.const_mul 4)).add
      (h_e5.const_mul 8)).add (h_ef.add (tendsto_const_div_nat_mul (C := 2 * Real.log 2)))
  rw [mem_operationalCMACSecrecyRegion_iff, isAchievableCMACRatePair_iff]
  refine ⟨hr₀, hr₁.le, fun ε hε ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (htend_U.eventually (gt_mem_nhds hε))
  refine ⟨max N₀ 1, lt_of_lt_of_le Nat.one_pos (le_max_right _ _), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let M₀ : ℕ := ⌈Real.exp ((n : ℝ) * r₀)⌉₊; let M₁ : ℕ := ⌈Real.exp ((n : ℝ) * r₁)⌉₊
  let L : ℕ := ⌈Real.exp ((n : ℝ) * (I_E + 2 * δ))⌉₊
  have hM₀_pos : 0 < M₀ := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hM₁_pos : 0 < M₁ := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hL_pos : 0 < L := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hM₀_le := nat_ceil_exp_le_two_mul (mul_nonneg hn_pos.le hr₀)
  have hM₁_le := nat_ceil_exp_le_two_mul (mul_nonneg hn_pos.le hr₁.le)
  have hL_le := nat_ceil_exp_le_two_mul (mul_nonneg hn_pos.le (by linarith : 0 ≤ I_E + 2 * δ))
  have hL_ge : Real.exp ((n : ℝ) * (I_E + 2 * δ)) ≤ (L : ℝ) := Nat.le_ceil _
  obtain ⟨C, herr, hleak⟩ :=
    exists_cmacBlockCode_error_and_leakage_le hn1 hM₀_pos hM₁_pos hL_pos pQX₂ pU pX₁ W hδ_pos hγ
  have hrate : ∀ {r : ℝ} {M : ℕ}, Real.exp ((n : ℝ) * r) ≤ (M : ℝ) →
      r - ε ≤ Real.log (M : ℝ) / (n : ℝ) := fun {r M} hM ↦ by
    have hlog : (n : ℝ) * r ≤ Real.log (M : ℝ) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hM
    linarith [(le_div_iff₀ hn_pos).mpr (by linarith : r * (n : ℝ) ≤ Real.log (M : ℝ))]
  have hB_le_U :
      V₁ / ((n : ℝ) * δ ^ 2) + V₀ / ((n : ℝ) * δ ^ 2) +
        (M₁ : ℝ) * (L : ℝ) * Real.exp (-((n : ℝ) * (I₁ - δ))) +
        (M₀ : ℝ) * (M₁ : ℝ) * (L : ℝ) * Real.exp (-((n : ℝ) * (I₀ - δ))) +
        ((2 * Real.log (Fintype.card Y₂)) *
          (Real.sqrt (Real.exp ((n : ℝ) * γ) / (L : ℝ)) / 2 +
            V_e / ((n : ℝ) * (γ - I_E) ^ 2)) + 2 * Real.log 2 / (n : ℝ)) ≤ U_bound n := by
    have h1_eq : V₁ / ((n : ℝ) * δ ^ 2) = (V₁ / δ ^ 2) / (n : ℝ) := by
      rw [div_div, mul_comm (δ ^ 2) (n : ℝ)]
    have h2_eq : V₀ / ((n : ℝ) * δ ^ 2) = (V₀ / δ ^ 2) / (n : ℝ) := by
      rw [div_div, mul_comm (δ ^ 2) (n : ℝ)]
    have h3_le : (M₁ : ℝ) * (L : ℝ) * Real.exp (-((n : ℝ) * (I₁ - δ))) ≤
        4 * Real.exp (-((n : ℝ) * (5 * δ))) := by
      calc _ ≤ (2 * Real.exp ((n : ℝ) * r₁)) * (2 * Real.exp ((n : ℝ) * (I_E + 2 * δ))) *
              Real.exp (-((n : ℝ) * (I₁ - δ))) := by gcongr
        _ = 4 * Real.exp ((n : ℝ) * (r₁ + I_E + 3 * δ - I₁)) := by
            have he : Real.exp ((n : ℝ) * r₁) * Real.exp ((n : ℝ) * (I_E + 2 * δ)) *
                Real.exp (-((n : ℝ) * (I₁ - δ))) =
                Real.exp ((n : ℝ) * (r₁ + I_E + 3 * δ - I₁)) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            linarith
        _ ≤ 4 * Real.exp (-((n : ℝ) * (5 * δ))) := by
            gcongr; nlinarith [mul_le_mul_of_nonneg_left hδ1 hn_pos.le]
    have h4_le : (M₀ : ℝ) * (M₁ : ℝ) * (L : ℝ) * Real.exp (-((n : ℝ) * (I₀ - δ))) ≤
        8 * Real.exp (-((n : ℝ) * (5 * δ))) := by
      calc _ ≤ (2 * Real.exp ((n : ℝ) * r₀)) * (2 * Real.exp ((n : ℝ) * r₁)) *
              (2 * Real.exp ((n : ℝ) * (I_E + 2 * δ))) * Real.exp (-((n : ℝ) * (I₀ - δ))) := by
            gcongr
        _ = 8 * Real.exp ((n : ℝ) * (r₀ + r₁ + I_E + 3 * δ - I₀)) := by
            have he : Real.exp ((n : ℝ) * r₀) * Real.exp ((n : ℝ) * r₁) *
                Real.exp ((n : ℝ) * (I_E + 2 * δ)) * Real.exp (-((n : ℝ) * (I₀ - δ))) =
                Real.exp ((n : ℝ) * (r₀ + r₁ + I_E + 3 * δ - I₀)) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
            linarith
        _ ≤ 8 * Real.exp (-((n : ℝ) * (5 * δ))) := by
            gcongr; nlinarith [mul_le_mul_of_nonneg_left hδ0 hn_pos.le]
    have h5_le : Real.sqrt (Real.exp ((n : ℝ) * γ) / (L : ℝ)) ≤
        Real.exp (-((n : ℝ) * (δ / 2))) := by
      have hdiv : Real.exp ((n : ℝ) * γ) / (L : ℝ) ≤ Real.exp (-((n : ℝ) * (δ / 2))) ^ 2 := by
        calc _ ≤ Real.exp ((n : ℝ) * γ) / Real.exp ((n : ℝ) * (I_E + 2 * δ)) :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hL_ge
          _ = Real.exp ((n : ℝ) * γ - (n : ℝ) * (I_E + 2 * δ)) := (Real.exp_sub _ _).symm
          _ = Real.exp (-((n : ℝ) * (δ / 2)) + -((n : ℝ) * (δ / 2))) := by
              congr 1; dsimp only [γ]; ring
          _ = Real.exp (-((n : ℝ) * (δ / 2))) ^ 2 := by rw [Real.exp_add, sq]
      exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (Real.exp_pos _).le)
    have h6_eq : V_e / ((n : ℝ) * (γ - I_E) ^ 2) = (V_e / δ ^ 2) / (n : ℝ) := by
      rw [hγ_sub, div_div, mul_comm (δ ^ 2) (n : ℝ)]
    dsimp only [U_bound]; rw [h1_eq, h2_eq, h6_eq]; gcongr
  have hU_lt : U_bound n < ε := hN₀ n (le_trans (le_max_left _ _) hn)
  exact ⟨M₀, M₁, hM₀_pos, hM₁_pos, C, hrate (Nat.le_ceil _), hrate (Nat.le_ceil _),
    herr.trans (hB_le_U.trans hU_lt.le), hleak.trans (hB_le_U.trans hU_lt.le)⟩

universe u in
/-- **Liang–Poor CMAC-CM Single-Letter Achievability Theorem**: for every finite discrete
memoryless Cognitive Multiple-Access Channel with Confidential Messages `W`, every rate pair in
the single-letter region `cmacSingleLetterRegion W` belongs to `operationalCMACSecrecyRegion W`. -/
theorem cmacSingleLetterRegion_subset_operationalCMACSecrecyRegion
    {X₁ X₂ Y Y₂ : Type u}
    [Finite X₁] [Fintype X₂] [Fintype Y] [Fintype Y₂]
    [MeasurableSpace X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) :
    cmacSingleLetterRegion W ⊆ operationalCMACSecrecyRegion W := by
  intro R hR
  rw [cmacSingleLetterRegion_def] at hR
  obtain ⟨hR₁_nn, hR₂_nn, Q, U, hFQ, hFU, hMQ, hMSQ, hMU, hMSU, pQX₂, pU, pX₁, hbound₁, hbound₂⟩ :=
    hR
  rcases eq_or_lt_of_le hR₂_nn with hR₂_zero | hR₂_pos
  · have hIE_nn : 0 ≤ condMutualInfoRVReal (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2.2)
        (fun ω ↦ (ω.2.2.2.1, ω.1)) (cmacSingleLetterMeasure pQX₂ pU pX₁ W) :=
      condMutualInfoRVReal_nonneg (by fun_prop) (by fun_prop) (by fun_prop)
    have hpair : R = (R.1, (0 : ℝ)) := Prod.ext rfl hR₂_zero.symm
    rw [hpair]
    exact zero_confRate_mem_operationalCMACSecrecyRegion pQX₂ pU pX₁ W hR₁_nn (by linarith)
  · have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      exact h.congr fun k ↦ by simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]; ring
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
    have hf : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) * R.1) atTop (𝓝 R.1) := by
      simpa using h1.mul_const R.1
    have hs : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) * R.2) atTop (𝓝 R.2) := by
      simpa using h1.mul_const R.2
    refine (isClosed_operationalCMACSecrecyRegion W).mem_of_tendsto (hf.prodMk_nhds hs)
      (Filter.Eventually.of_forall fun k ↦ ?_)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hfrac_pos : 0 < 1 / ((k : ℝ) + 2) := one_div_pos.mpr hk_pos
    have hfrac_lt : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one hk_pos]; linarith
    have ht_pos : 0 < 1 - 1 / ((k : ℝ) + 2) := by linarith
    refine strict_interior_mem_operationalCMACSecrecyRegion pQX₂ pU pX₁ W
      (mul_nonneg ht_pos.le hR₁_nn) (mul_pos ht_pos hR₂_pos) (by nlinarith) (by nlinarith)

end Achievability

end PaperLib.InformationTheory
