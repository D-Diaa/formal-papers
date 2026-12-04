module

public import PaperLib.Probability.PointProcess.PoissonSobolevDensity
public import PaperLib.Probability.PointProcess.MehlerCoupling

import PaperLib.Probability.PointProcess.ConfigurationShift

/-!
# Poisson Skorokhod Divergence Isometry

Proves the elementary-tensor Kabanov divergence identity and its commutator formula, uniqueness of
the Poisson Skorokhod divergence `HasPoissonSkorokhodDiv`, existence of `poissonSkorokhodDiv` on the
Poisson Sobolev space `L^{1,2}(Λ.prod Λ.poissonLaw)`, and the exact quadratic Skorokhod–Kabanov
energy isometry under standard Lean axioms.

## Main declarations

* `PaperLib.ProbabilityTheory.hasPoissonSkorokhodDiv_elemTensor`: explicit Kabanov integral
  divergence `K ∈ InPoissonSobolev Λ` and commutator `δ(D_y u) = D_y K - u(y, ·)` for strictly
  positive-base elementary tensors.
* `PaperLib.ProbabilityTheory.ae_eq_of_hasPoissonSkorokhodDiv`: `Λ.poissonLaw`-a.e. uniqueness of
  the Poisson Skorokhod divergence.
* `PaperLib.ProbabilityTheory.hasPoissonSkorokhodDiv_of_inPoissonSobolev_param`: existence of the
  Poisson Skorokhod divergence on `L^{1,2}(Λ.prod Λ.poissonLaw)`.
* `PaperLib.ProbabilityTheory.hasPoissonSkorokhodDiv_isometry`: exact Skorokhod isometry for any
  pair satisfying `HasPoissonSkorokhodDiv Λ u K` with `addOneDiff`-Sobolev regularity.
* `PaperLib.ProbabilityTheory.poissonSkorokhodDiv_isometry`: exact Skorokhod isometry for the
  canonical divergence `poissonSkorokhodDiv Λ u` on `L^{1,2}(Λ.prod Λ.poissonLaw)`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability
open _root_.ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace _root_.ProbabilityTheory RealInnerProductSpace
  Topology

namespace PaperLib.ProbabilityTheory

private lemma l2_inner_eq_integral_mul {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} {F G : Lp ℝ 2 ν} (hF : (F : α → ℝ) =ᵐ[ν] f) (hG : (G : α → ℝ) =ᵐ[ν] g) :
    inner ℝ F G = ∫ a, g a * f a ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF, hG] with a ha hb
  rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, ha, hb]

private lemma l2_norm_sq_eq_integral_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} {F : Lp ℝ 2 ν} (hF : (F : α → ℝ) =ᵐ[ν] f) :
    ‖F‖ ^ 2 = ∫ a, f a ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, l2_inner_eq_integral_mul hF hF]
  simp_rw [sq]

private lemma memLp_two_mul_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → ℝ} {g : β → ℝ}
    (hf_m : Measurable f) (hg_m : Measurable g) (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun p : α × β ↦ f p.1 * g p.2) 2 (μ.prod ν) := by
  have hm : Measurable fun p : α × β ↦ f p.1 * g p.2 :=
    (hf_m.comp measurable_fst).mul (hg_m.comp measurable_snd)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  simpa only [mul_pow] using hf.integrable_sq.mul_prod hg.integrable_sq

private lemma hsd_meas_u {X : Type*} [MeasurableSpace X] {Λ : Measure X} [SigmaFinite Λ]
    {u : X × Measure X → ℝ} {K : Measure X → ℝ} (h : HasPoissonSkorokhodDiv Λ u K) :
    Measurable u :=
  (hasPoissonSkorokhodDiv_iff.mp h).1

private lemma hsd_memLp_u {X : Type*} [MeasurableSpace X] {Λ : Measure X} [SigmaFinite Λ]
    {u : X × Measure X → ℝ} {K : Measure X → ℝ} (h : HasPoissonSkorokhodDiv Λ u K) :
    MemLp u 2 (Λ.prod Λ.poissonLaw) :=
  (hasPoissonSkorokhodDiv_iff.mp h).2.1

private lemma hsd_meas_K {X : Type*} [MeasurableSpace X] {Λ : Measure X} [SigmaFinite Λ]
    {u : X × Measure X → ℝ} {K : Measure X → ℝ} (h : HasPoissonSkorokhodDiv Λ u K) :
    Measurable K :=
  (hasPoissonSkorokhodDiv_iff.mp h).2.2.1

private lemma hsd_memLp_K {X : Type*} [MeasurableSpace X] {Λ : Measure X} [SigmaFinite Λ]
    {u : X × Measure X → ℝ} {K : Measure X → ℝ} (h : HasPoissonSkorokhodDiv Λ u K) :
    MemLp K 2 Λ.poissonLaw :=
  (hasPoissonSkorokhodDiv_iff.mp h).2.2.2.1

private lemma hsd_ibp {X : Type*} [MeasurableSpace X] {Λ : Measure X} [SigmaFinite Λ]
    {u : X × Measure X → ℝ} {K : Measure X → ℝ} (h : HasPoissonSkorokhodDiv Λ u K)
    {G : Measure X → ℝ} (hG : InPoissonSobolev Λ G) :
    ∫ p : X × Measure X, addOneDiff G p.1 p.2 * u p ∂(Λ.prod Λ.poissonLaw) =
      ∫ μ, G μ * K μ ∂Λ.poissonLaw :=
  (hasPoissonSkorokhodDiv_iff.mp h).2.2.2.2 G hG

/-! ### 1. $L^4$ Moment Helpers for Real Poisson Wick Exponentials and Counts -/

section L4Moments

variable {X : Type*} [MeasurableSpace X]

private lemma nat_cast_le_two_pow_real (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [Nat.cast_succ, pow_succ]
    linarith

private lemma memLp_four_of_integrable_pow_four {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : Measurable f) (hint : Integrable (fun a ↦ f a ^ 4) ν) :
    MemLp f 4 ν := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofNat]
  have heq : (fun a ↦ ‖f a‖ₑ ^ (4 : ℝ)) = fun a ↦ ‖f a ^ 4‖ₑ := by
    ext a
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, eNorm_pow]
  rw [heq]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hint.2.ne

private lemma integrable_pow_four_realWickFun {Λ : Measure X} [SigmaFinite Λ]
    (P : RealPoissonPart X Λ) :
    Integrable (fun μ ↦ realWickFun Λ P.sets P.coeff μ ^ 4) Λ.poissonLaw := by
  let Q : RealPoissonPart X Λ :=
    ⟨P.card, P.sets, P.measurable, P.measure_lt_top, P.disjoint,
      fun i ↦ 2 * P.coeff i + P.coeff i ^ 2⟩
  let C : ℝ := Real.exp (∑ i : Fin P.card, P.coeff i ^ 2 * (Λ (P.sets i)).toReal)
  have hsq_eq : (fun μ ↦ realWickFun Λ P.sets P.coeff μ ^ 2) =
      fun μ ↦ C * realWickFun Λ Q.sets Q.coeff μ := by
    ext μ
    rw [realWickFun_apply, realWickFun_apply, mul_pow, ← Real.exp_nat_mul, ← Finset.prod_pow]
    have hexp : C * Real.exp (-∑ i : Fin P.card, Q.coeff i * (Λ (P.sets i)).toReal) =
        Real.exp ((2 : ℕ) * (-∑ i : Fin P.card, P.coeff i * (Λ (P.sets i)).toReal)) := by
      dsimp only [C, Q]
      rw [← Real.exp_add]
      congr 1
      push_cast
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      ring
    have hprod : (∏ i : Fin P.card, ((1 + P.coeff i) ^ ⌊(μ (P.sets i)).toNNReal⌋₊) ^ 2) =
        ∏ i : Fin P.card, (1 + Q.coeff i) ^ ⌊(μ (P.sets i)).toNNReal⌋₊ := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← pow_mul, mul_comm, pow_mul]
      congr 1
      dsimp only [Q]
      ring
    rw [hprod, ← mul_assoc, hexp]
  have hL2 : MemLp (fun μ ↦ realWickFun Λ P.sets P.coeff μ ^ 2) 2 Λ.poissonLaw := by
    rw [hsq_eq]
    exact (memLp_realWickFun Q).const_mul C
  simpa only [show ∀ μ, (realWickFun Λ P.sets P.coeff μ ^ 2) ^ 2 =
      realWickFun Λ P.sets P.coeff μ ^ 4 from fun _ ↦ by ring] using hL2.integrable_sq

private lemma memLp_four_realWickFun {Λ : Measure X} [SigmaFinite Λ] (P : RealPoissonPart X Λ) :
    MemLp (realWickFun Λ P.sets P.coeff) 4 Λ.poissonLaw :=
  memLp_four_of_integrable_pow_four (measurable_realWickFun Λ P.measurable P.coeff)
    (integrable_pow_four_realWickFun P)

private lemma integrable_pow_four_measureReal {Λ : Measure X} [SigmaFinite Λ]
    {S : Set X} (hS : MeasurableSet S) (hSfin : Λ S < ⊤) :
    Integrable (fun μ : Measure X ↦ (μ S).toReal ^ 4) Λ.poissonLaw := by
  let Q : RealPoissonPart X Λ :=
    ⟨1, fun _ ↦ S, fun _ ↦ hS, fun _ ↦ hSfin,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij, fun _ ↦ 15⟩
  let C : ℝ := Real.exp (15 * (Λ S).toReal)
  have hp := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ
  have hae_nat := hp.ae_natCast_natFloor_eq hS hSfin
  have hmeas : Measurable (fun μ : Measure X ↦ (μ S).toReal ^ 4) :=
    ((Measure.measurable_coe hS).ennreal_toReal).pow_const 4
  have hdom : Integrable (fun μ ↦ C * realWickFun Λ Q.sets Q.coeff μ) Λ.poissonLaw :=
    (integrable_realWickFun Q).const_mul C
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [hae_nat] with μ hμ
  dsimp only [id_eq] at hμ
  have htoReal : (μ S).toReal = (⌊(μ S).toNNReal⌋₊ : ℝ) := by
    conv_lhs => rw [← hμ]
    rw [ENNReal.toReal_natCast]
  rw [Real.norm_of_nonneg (pow_nonneg ENNReal.toReal_nonneg 4), htoReal]
  have hn_le : (⌊(μ S).toNNReal⌋₊ : ℝ) ^ 4 ≤ (16 : ℝ) ^ ⌊(μ S).toNNReal⌋₊ := by
    calc (⌊(μ S).toNNReal⌋₊ : ℝ) ^ 4
        ≤ ((2 : ℝ) ^ ⌊(μ S).toNNReal⌋₊) ^ 4 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (nat_cast_le_two_pow_real _) 4
      _ = (16 : ℝ) ^ ⌊(μ S).toNNReal⌋₊ := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hwick : C * realWickFun Λ Q.sets Q.coeff μ = (16 : ℝ) ^ ⌊(μ S).toNNReal⌋₊ := by
    rw [realWickFun_apply]
    simp only [Q, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Finset.prod_singleton]
    have hexp : C * Real.exp (-(15 * (Λ S).toReal)) = 1 := by
      dsimp only [C]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [← mul_assoc, hexp, one_mul]
    norm_num
  rwa [hwick]

private lemma memLp_four_measureReal {Λ : Measure X} [SigmaFinite Λ]
    {S : Set X} (hS : MeasurableSet S) (hSfin : Λ S < ⊤) :
    MemLp (fun μ : Measure X ↦ (μ S).toReal) 4 Λ.poissonLaw :=
  memLp_four_of_integrable_pow_four ((Measure.measurable_coe hS).ennreal_toReal)
    (integrable_pow_four_measureReal hS hSfin)

private lemma memLp_two_measureReal_mul_realWickFun {Λ : Measure X} [SigmaFinite Λ]
    {S : Set X} (hS : MeasurableSet S) (hSfin : Λ S < ⊤) (P : RealPoissonPart X Λ) :
    MemLp (fun μ : Measure X ↦ (μ S).toReal * realWickFun Λ P.sets P.coeff μ) 2 Λ.poissonLaw := by
  have hm : Measurable fun μ : Measure X ↦ (μ S).toReal * realWickFun Λ P.sets P.coeff μ :=
    ((Measure.measurable_coe hS).ennreal_toReal).mul (measurable_realWickFun Λ P.measurable P.coeff)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have hint_sum : Integrable (fun μ : Measure X ↦
      ((μ S).toReal ^ 4 + realWickFun Λ P.sets P.coeff μ ^ 4) / 2) Λ.poissonLaw :=
    ((integrable_pow_four_measureReal hS hSfin).add (integrable_pow_four_realWickFun P)).div_const 2
  refine hint_sum.mono' (hm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun μ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg ((μ S).toReal ^ 2 - realWickFun Λ P.sets P.coeff μ ^ 2)]

end L4Moments

/-! ### 2. Elementary Tensor Kabanov Divergence and Commutator Identity -/

section ElemTensor

variable {X : Type*} [MeasurableSpace X]

private def realInvShift {Λ : Measure X} (P : RealPoissonPart X Λ) (x : X) : ℝ :=
  1 + ∑ i : Fin P.card, (P.sets i).indicator (fun _ ↦ (1 + P.coeff i)⁻¹ - 1) x

private lemma measurable_realInvShift {Λ : Measure X} (P : RealPoissonPart X Λ) :
    Measurable (realInvShift P) :=
  measurable_const.add (Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.indicator (P.measurable i))

private lemma abs_realInvShift_le {Λ : Measure X} (P : RealPoissonPart X Λ) (x : X) :
    |realInvShift P x| ≤ 1 + ∑ i : Fin P.card, |(1 + P.coeff i)⁻¹ - 1| := by
  dsimp only [realInvShift]
  refine (abs_add_le _ _).trans ?_
  rw [abs_one]
  refine add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hx : x ∈ P.sets i
  · simp [hx]
  · simp [hx]

private lemma realInvShift_mul_realWickFun_add_dirac {Λ : Measure X} (P : RealPoissonPart X Λ)
    (hpos : ∀ i, 0 < 1 + P.coeff i) {μ : Measure X}
    (hμ : ∀ j : Fin P.card, (⌊(μ (P.sets j)).toNNReal⌋₊ : ℝ≥0∞) = μ (P.sets j)) (x : X) :
    realInvShift P x * realWickFun Λ P.sets P.coeff (μ + Measure.dirac x) =
      realWickFun Λ P.sets P.coeff μ := by
  rw [realWickFun_apply, realWickFun_apply]
  by_cases hx : ∃ i₀ : Fin P.card, x ∈ P.sets i₀
  · obtain ⟨i₀, hxi₀⟩ := hx
    have hnot : ∀ i : Fin P.card, i ≠ i₀ → x ∉ P.sets i := fun i hne hxi ↦
      disjoint_left.mp (P.disjoint hne) hxi hxi₀
    have hinv : realInvShift P x = (1 + P.coeff i₀)⁻¹ := by
      dsimp only [realInvShift]
      rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ indicator_of_notMem (hnot i hne) _)
        (fun hm ↦ absurd (Finset.mem_univ i₀) hm), indicator_of_mem hxi₀]
      ring
    have hpow_i₀ : ⌊((μ + Measure.dirac x) (P.sets i₀)).toNNReal⌋₊ =
        ⌊(μ (P.sets i₀)).toNNReal⌋₊ + 1 := by
      have hdir : Measure.dirac x (P.sets i₀) = 1 := by
        rw [Measure.dirac_apply' _ (P.measurable i₀), indicator_of_mem hxi₀, Pi.one_apply]
      have hadd : (μ + Measure.dirac x) (P.sets i₀) =
          ((⌊(μ (P.sets i₀)).toNNReal⌋₊ + 1 : ℕ) : ℝ≥0∞) := by
        conv_lhs => rw [add_apply, hdir, ← hμ i₀]
        norm_cast
      rw [hadd, ENNReal.toNNReal_natCast, Nat.floor_natCast]
    have hpow_ne : ∀ i : Fin P.card, i ≠ i₀ →
        ⌊((μ + Measure.dirac x) (P.sets i)).toNNReal⌋₊ = ⌊(μ (P.sets i)).toNNReal⌋₊ := by
      intro i hne
      have hdir : Measure.dirac x (P.sets i) = 0 := by
        rw [Measure.dirac_apply' _ (P.measurable i), indicator_of_notMem (hnot i hne)]
      rw [add_apply, hdir, add_zero]
    have hprod_add : (∏ i : Fin P.card,
          (1 + P.coeff i) ^ ⌊((μ + Measure.dirac x) (P.sets i)).toNNReal⌋₊) =
        (1 + P.coeff i₀) * ∏ i : Fin P.card, (1 + P.coeff i) ^ ⌊(μ (P.sets i)).toNNReal⌋₊ := by
      rw [← Finset.mul_prod_erase Finset.univ
          (fun i ↦ (1 + P.coeff i) ^ ⌊((μ + Measure.dirac x) (P.sets i)).toNNReal⌋₊)
          (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ
          (fun i ↦ (1 + P.coeff i) ^ ⌊(μ (P.sets i)).toNNReal⌋₊)
          (Finset.mem_univ i₀),
        hpow_i₀, pow_succ', mul_assoc]
      congr 1; congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [hpow_ne i (Finset.mem_erase.mp hi).1]
    rw [hinv, hprod_add, mul_left_comm (Real.exp _), ← mul_assoc, inv_mul_cancel₀ (hpos i₀).ne',
      one_mul]
  · push Not at hx
    have hinv : realInvShift P x = 1 := by
      dsimp only [realInvShift]
      rw [Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (hx i) _, add_zero]
    have hpow : ∀ i : Fin P.card,
        ⌊((μ + Measure.dirac x) (P.sets i)).toNNReal⌋₊ = ⌊(μ (P.sets i)).toNNReal⌋₊ := fun i ↦ by
      have hdir : Measure.dirac x (P.sets i) = 0 := by
        rw [Measure.dirac_apply' _ (P.measurable i), indicator_of_notMem (hx i)]
      rw [add_apply, hdir, add_zero]
    simp_rw [hinv, hpow, one_mul]

private lemma addOneDiff_realWickFun_of_nat {Λ : Measure X} (P : RealPoissonPart X Λ)
    {μ : Measure X}
    (hμ : ∀ j : Fin P.card, (⌊(μ (P.sets j)).toNNReal⌋₊ : ℝ≥0∞) = μ (P.sets j)) (x : X) :
    addOneDiff (realWickFun Λ P.sets P.coeff) x μ =
      (∑ i : Fin P.card, (P.sets i).indicator (fun _ ↦ P.coeff i) x) *
        realWickFun Λ P.sets P.coeff μ := by
  rw [addOneDiff_apply, realWickFun_apply, realWickFun_apply]
  by_cases hx : ∃ i₀ : Fin P.card, x ∈ P.sets i₀
  · obtain ⟨i₀, hxi₀⟩ := hx
    have hnot : ∀ i : Fin P.card, i ≠ i₀ → x ∉ P.sets i := fun i hne hxi ↦
      disjoint_left.mp (P.disjoint hne) hxi hxi₀
    have hind : (∑ i : Fin P.card, (P.sets i).indicator (fun _ ↦ P.coeff i) x) = P.coeff i₀ := by
      rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ indicator_of_notMem (hnot i hne) _)
        (fun hm ↦ absurd (Finset.mem_univ i₀) hm), indicator_of_mem hxi₀]
    have hpow_i₀ : ⌊((μ + Measure.dirac x) (P.sets i₀)).toNNReal⌋₊ =
        ⌊(μ (P.sets i₀)).toNNReal⌋₊ + 1 := by
      have hdir : Measure.dirac x (P.sets i₀) = 1 := by
        rw [Measure.dirac_apply' _ (P.measurable i₀), indicator_of_mem hxi₀, Pi.one_apply]
      have hadd : (μ + Measure.dirac x) (P.sets i₀) =
          ((⌊(μ (P.sets i₀)).toNNReal⌋₊ + 1 : ℕ) : ℝ≥0∞) := by
        conv_lhs => rw [add_apply, hdir, ← hμ i₀]
        norm_cast
      rw [hadd, ENNReal.toNNReal_natCast, Nat.floor_natCast]
    have hpow_ne : ∀ i : Fin P.card, i ≠ i₀ →
        ⌊((μ + Measure.dirac x) (P.sets i)).toNNReal⌋₊ = ⌊(μ (P.sets i)).toNNReal⌋₊ := by
      intro i hne
      have hdir : Measure.dirac x (P.sets i) = 0 := by
        rw [Measure.dirac_apply' _ (P.measurable i), indicator_of_notMem (hnot i hne)]
      rw [add_apply, hdir, add_zero]
    have hprod_add : (∏ i : Fin P.card,
          (1 + P.coeff i) ^ ⌊((μ + Measure.dirac x) (P.sets i)).toNNReal⌋₊) =
        (1 + P.coeff i₀) * ∏ i : Fin P.card, (1 + P.coeff i) ^ ⌊(μ (P.sets i)).toNNReal⌋₊ := by
      rw [← Finset.mul_prod_erase Finset.univ
          (fun i ↦ (1 + P.coeff i) ^ ⌊((μ + Measure.dirac x) (P.sets i)).toNNReal⌋₊)
          (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ
          (fun i ↦ (1 + P.coeff i) ^ ⌊(μ (P.sets i)).toNNReal⌋₊)
          (Finset.mem_univ i₀),
        hpow_i₀, pow_succ', mul_assoc]
      congr 1; congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [hpow_ne i (Finset.mem_erase.mp hi).1]
    rw [hind, hprod_add]
    ring
  · push Not at hx
    have hind : (∑ i : Fin P.card, (P.sets i).indicator (fun _ ↦ P.coeff i) x) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (hx i) _
    have hpow : ∀ i : Fin P.card,
        ⌊((μ + Measure.dirac x) (P.sets i)).toNNReal⌋₊ = ⌊(μ (P.sets i)).toNNReal⌋₊ := fun i ↦ by
      have hdir : Measure.dirac x (P.sets i) = 0 := by
        rw [Measure.dirac_apply' _ (P.measurable i), indicator_of_notMem (hx i)]
      rw [add_apply, hdir, add_zero]
    simp_rw [hpow, hind, zero_mul, sub_self]

private lemma ae_nat_add_dirac {Λ : Measure X} (P : RealPoissonPart X Λ) {μ : Measure X}
    (hμ : ∀ j : Fin P.card, (⌊(μ (P.sets j)).toNNReal⌋₊ : ℝ≥0∞) = μ (P.sets j)) (z : X) :
    ∀ j : Fin P.card,
      (⌊((μ + Measure.dirac z) (P.sets j)).toNNReal⌋₊ : ℝ≥0∞) = (μ + Measure.dirac z) (P.sets j) :=
  fun j ↦ by
  by_cases hzj : z ∈ P.sets j
  · have hdir : Measure.dirac z (P.sets j) = 1 := by
      rw [Measure.dirac_apply' _ (P.measurable j), indicator_of_mem hzj, Pi.one_apply]
    have hadd : (μ + Measure.dirac z) (P.sets j) =
        ((⌊(μ (P.sets j)).toNNReal⌋₊ + 1 : ℕ) : ℝ≥0∞) := by
      conv_lhs => rw [add_apply, hdir, ← hμ j]
      norm_cast
    rw [hadd, ENNReal.toNNReal_natCast, Nat.floor_natCast]
  · have hdir : Measure.dirac z (P.sets j) = 0 := by
      rw [Measure.dirac_apply' _ (P.measurable j), indicator_of_notMem hzj]
    rw [add_apply, hdir, add_zero, hμ j]

private lemma hasPoissonSkorokhodDiv_const_mul {Λ : Measure X} [SigmaFinite Λ] (a : ℝ)
    {u : X × Measure X → ℝ} {K : Measure X → ℝ} (h : HasPoissonSkorokhodDiv Λ u K) :
    HasPoissonSkorokhodDiv Λ (fun q ↦ a * u q) (fun μ ↦ a * K μ) := by
  refine hasPoissonSkorokhodDiv_iff.mpr ⟨measurable_const.mul (hsd_meas_u h),
    (hsd_memLp_u h).const_mul a, measurable_const.mul (hsd_meas_K h),
    (hsd_memLp_K h).const_mul a, fun G hG ↦ ?_⟩
  simp_rw [mul_left_comm (addOneDiff G _ _), mul_left_comm (G _), integral_const_mul, hsd_ibp h hG]

/-- **Elementary tensor Skorokhod divergence and commutator**: for every measurable finite-measure
set `S`, real scalar `c`, and finite disjoint partition `P` with `∀ i, 0 < 1 + P.coeff i`, the
elementary tensor `u(x, μ) = c * 1_S(x) * realWickFun Λ P.sets P.coeff μ` admits a Skorokhod
divergence `K ∈ InPoissonSobolev Λ` whose add-one difference satisfies
`δ(D_y u) = D_y K - u(y, ·)` for `Λ`-almost every `y`. -/
theorem hasPoissonSkorokhodDiv_elemTensor {Λ : Measure X} [SigmaFinite Λ]
    (c : ℝ) {S : Set X} (hS : MeasurableSet S) (hSfin : Λ S < ⊤)
    (P : RealPoissonPart X Λ) (hpos : ∀ i, 0 < 1 + P.coeff i) :
    let u : X × Measure X → ℝ :=
      fun p ↦ c * S.indicator 1 p.1 * realWickFun Λ P.sets P.coeff p.2
    ∃ K : Measure X → ℝ, InPoissonSobolev Λ K ∧ HasPoissonSkorokhodDiv Λ u K ∧
      ∀ᵐ y ∂Λ, HasPoissonSkorokhodDiv Λ
        (fun q : X × Measure X ↦ addOneDiff (fun ν ↦ u (q.1, ν)) y q.2)
        (fun μ ↦ addOneDiff K y μ - u (y, μ)) := by
  intro u
  have hp := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ
  let f₁ : X → ℝ := fun x ↦ realInvShift P x * c * S.indicator 1 x
  let v : X × Measure X → ℝ := fun q ↦ f₁ q.1 * realWickFun Λ P.sets P.coeff q.2
  let K : Measure X → ℝ := poissonKabanovInt Λ v
  let M_inv : ℝ := 1 + ∑ i : Fin P.card, |(1 + P.coeff i)⁻¹ - 1|
  have hM_inv_nn : 0 ≤ M_inv := by dsimp only [M_inv]; positivity
  let g_P : X → ℝ := fun x ↦ ∑ i : Fin P.card, (P.sets i).indicator (fun _ ↦ P.coeff i) x
  have hf₁_m : Measurable f₁ :=
    ((measurable_realInvShift P).mul measurable_const).mul (measurable_one.indicator hS)
  have hwick_m : Measurable (realWickFun Λ P.sets P.coeff) :=
    measurable_realWickFun Λ P.measurable P.coeff
  have hu_m : Measurable u :=
    ((measurable_const.mul (measurable_one.indicator hS)).comp measurable_fst).mul
      (hwick_m.comp measurable_snd)
  have hv_m : Measurable v := (hf₁_m.comp measurable_fst).mul (hwick_m.comp measurable_snd)
  have hg_P_m : Measurable g_P :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.indicator (P.measurable i)
  have hf₁_bd : ∀ x : X, |f₁ x| ≤ (M_inv * |c|) * S.indicator 1 x := fun x ↦ by
    dsimp only [f₁]
    rw [abs_mul, abs_mul]
    by_cases hx : x ∈ S
    · simp only [hx, indicator_of_mem, Pi.one_apply, abs_one, mul_one]
      exact mul_le_mul_of_nonneg_right (abs_realInvShift_le P x) (abs_nonneg c)
    · simp [hx]
  have hK_m : Measurable K := by
    have hK_eq : K = fun μ ↦ (∫ x, v (x, μ) ∂μ) - ∫ x, v (x, μ + Measure.dirac x) ∂Λ :=
      funext fun μ ↦ poissonKabanovInt_apply Λ v μ
    have h1 : (fun μ : Measure X ↦ ∫ x, v (x, μ) ∂μ) =
        fun μ ↦ (∫ x, f₁ x ∂μ) * realWickFun Λ P.sets P.coeff μ := by
      ext μ
      exact integral_mul_const (realWickFun Λ P.sets P.coeff μ) f₁
    have hm1 : Measurable fun μ : Measure X ↦ ∫ x, v (x, μ) ∂μ := by
      rw [h1]
      exact (measurable_integral_measure hf₁_m).mul hwick_m
    have hm2 : Measurable fun μ : Measure X ↦ ∫ x, v (x, μ + Measure.dirac x) ∂Λ :=
      ((hv_m.comp (measurable_fst.prodMk
        Measure.measurable_add_dirac)).stronglyMeasurable.integral_prod_left').measurable
    rw [hK_eq]
    exact hm1.sub hm2
  have hS_L2 : MemLp (fun x : X ↦ c * S.indicator 1 x) 2 Λ := by
    have heq : (fun x : X ↦ c * S.indicator 1 x) = S.indicator (fun _ ↦ c) := by
      ext x; by_cases hx : x ∈ S <;> simp [hx]
    rw [heq]
    exact memLp_indicator_const 2 hS.nullMeasurableSet c (Or.inr hSfin.ne)
  have hS_L1 : Integrable (fun x : X ↦ c * S.indicator 1 x) Λ := by
    have heq : (fun x : X ↦ c * S.indicator 1 x) = S.indicator (fun _ ↦ c) := by
      ext x; by_cases hx : x ∈ S <;> simp [hx]
    rw [heq]
    exact (integrableOn_const hSfin.ne).integrable_indicator hS
  have hu_L2 : MemLp u 2 (Λ.prod Λ.poissonLaw) := by
    rw [memLp_two_iff_integrable_sq hu_m.aestronglyMeasurable]
    have hsq : (fun p : X × Measure X ↦ u p ^ 2) =
        fun p ↦ (c * S.indicator 1 p.1) ^ 2 * realWickFun Λ P.sets P.coeff p.2 ^ 2 := by
      ext p; dsimp only [u]; ring
    rw [hsq]
    exact hS_L2.integrable_sq.mul_prod (memLp_realWickFun P).integrable_sq
  have hμ_nat : ∀ᵐ μ ∂Λ.poissonLaw,
      ∀ j : Fin P.card, (⌊(μ (P.sets j)).toNNReal⌋₊ : ℝ≥0∞) = μ (P.sets j) :=
    ae_all_iff.mpr fun j ↦ hp.ae_natCast_natFloor_eq (P.measurable j) (P.measure_lt_top j)
  have hμ_finS : ∀ᵐ μ ∂Λ.poissonLaw, μ S < ⊤ := hp.ae_lt_top hS hSfin
  have hv_add_eq : ∀ {μ : Measure X},
      (∀ j : Fin P.card, (⌊(μ (P.sets j)).toNNReal⌋₊ : ℝ≥0∞) = μ (P.sets j)) →
      ∀ x : X, v (x, μ + Measure.dirac x) = u (x, μ) := fun {μ} hμ x ↦ by
    dsimp only [v, f₁, u]
    calc realInvShift P x * c * S.indicator 1 x * realWickFun Λ P.sets P.coeff (μ + Measure.dirac x)
        = c * S.indicator 1 x * (realInvShift P x *
            realWickFun Λ P.sets P.coeff (μ + Measure.dirac x)) := by ring
      _ = c * S.indicator 1 x * realWickFun Λ P.sets P.coeff μ := by
          rw [realInvShift_mul_realWickFun_add_dirac P hpos hμ x]
  have h_v_int : ∀ (μ ν : Measure X), μ S < ⊤ → Integrable (fun z ↦ v (z, ν)) μ :=
    fun μ ν hμS ↦ by
      let B : ℝ := M_inv * |c| * |realWickFun Λ P.sets P.coeff ν|
      have hint : Integrable (fun z ↦ S.indicator (fun _ ↦ B) z) μ :=
        (integrableOn_const hμS.ne).integrable_indicator hS
      refine hint.mono' (hf₁_m.mul_const (realWickFun Λ P.sets P.coeff ν)).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hle := mul_le_mul_of_nonneg_right (hf₁_bd z)
        (abs_nonneg (realWickFun Λ P.sets P.coeff ν))
      by_cases hz : z ∈ S
      · rw [indicator_of_mem hz, Pi.one_apply, mul_one] at hle
        rw [indicator_of_mem hz]
        exact hle
      · rw [indicator_of_notMem hz, mul_zero, zero_mul] at hle
        rw [indicator_of_notMem hz]
        exact hle
  have hK_bd : ∀ᵐ μ ∂Λ.poissonLaw,
      |K μ| ≤ (M_inv * |c|) * ((μ S).toReal * |realWickFun Λ P.sets P.coeff μ|) +
        (|c| * (Λ S).toReal) * |realWickFun Λ P.sets P.coeff μ| := by
    filter_upwards [hμ_nat, hμ_finS] with μ hnat hfinS
    have h1_int : Integrable (fun x ↦ v (x, μ)) μ := h_v_int μ μ hfinS
    have h1_bd : |∫ x, v (x, μ) ∂μ| ≤
        (M_inv * |c|) * ((μ S).toReal * |realWickFun Λ P.sets P.coeff μ|) := by
      refine abs_integral_le_integral_abs.trans ?_
      have hint_dom : Integrable (fun x ↦
          S.indicator (fun _ ↦ M_inv * |c| * |realWickFun Λ P.sets P.coeff μ|) x) μ :=
        (integrableOn_const hfinS.ne).integrable_indicator hS
      refine (integral_mono h1_int.abs hint_dom fun x ↦ ?_).trans_eq ?_
      · rw [abs_mul]
        have hle := mul_le_mul_of_nonneg_right (hf₁_bd x)
          (abs_nonneg (realWickFun Λ P.sets P.coeff μ))
        by_cases hx : x ∈ S
        · rw [indicator_of_mem hx, Pi.one_apply, mul_one] at hle
          rw [indicator_of_mem hx]
          exact hle
        · rw [indicator_of_notMem hx, mul_zero, zero_mul] at hle
          rw [indicator_of_notMem hx]
          exact hle
      · rw [integral_indicator hS, setIntegral_const, Measure.real_def, smul_eq_mul]
        ring
    have h2_eq : ∫ x, v (x, μ + Measure.dirac x) ∂Λ =
        c * (Λ S).toReal * realWickFun Λ P.sets P.coeff μ := by
      simp_rw [hv_add_eq hnat]
      dsimp only [u]
      rw [integral_mul_const, integral_const_mul, integral_indicator_one hS, Measure.real_def]
    have h2_bd : |∫ x, v (x, μ + Measure.dirac x) ∂Λ| ≤
        (|c| * (Λ S).toReal) * |realWickFun Λ P.sets P.coeff μ| := by
      rw [h2_eq, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    dsimp only [K]
    rw [poissonKabanovInt_apply]
    exact (abs_sub _ _).trans (add_le_add h1_bd h2_bd)
  have hK_L2 : MemLp K 2 Λ.poissonLaw := by
    let g₁ : Measure X → ℝ := fun μ ↦
      (M_inv * |c|) * ((μ S).toReal * realWickFun Λ P.sets P.coeff μ)
    let g₂ : Measure X → ℝ := fun μ ↦ (|c| * (Λ S).toReal) * realWickFun Λ P.sets P.coeff μ
    have hdom1 : MemLp g₁ 2 Λ.poissonLaw :=
      (memLp_two_measureReal_mul_realWickFun hS hSfin P).const_mul (M_inv * |c|)
    have hdom2 : MemLp g₂ 2 Λ.poissonLaw :=
      (memLp_realWickFun P).const_mul (|c| * (Λ S).toReal)
    refine (hdom1.norm.add hdom2.norm).mono hK_m.aestronglyMeasurable
      (hK_bd.mono fun μ hμ ↦ ?_)
    have h1 : ‖g₁ μ‖ = (M_inv * |c|) * ((μ S).toReal * |realWickFun Λ P.sets P.coeff μ|) := by
      dsimp only [g₁]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs, abs_of_nonneg hM_inv_nn, abs_mul,
        abs_of_nonneg ENNReal.toReal_nonneg]
    have h2 : ‖g₂ μ‖ = (|c| * (Λ S).toReal) * |realWickFun Λ P.sets P.coeff μ| := by
      dsimp only [g₂]
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (abs_nonneg c) ENNReal.toReal_nonneg)]
    change ‖K μ‖ ≤ ‖‖g₁ μ‖ + ‖g₂ μ‖‖
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), Real.norm_eq_abs, h1, h2]
    exact hμ
  have hv_add_ae : (fun p : X × Measure X ↦ v (p.1, p.2 + Measure.dirac p.1))
      =ᵐ[Λ.prod Λ.poissonLaw] u := by
    have hm1 : Measurable fun p : X × Measure X ↦ v (p.1, p.2 + Measure.dirac p.1) :=
      hv_m.comp (measurable_fst.prodMk Measure.measurable_add_dirac)
    rw [Filter.EventuallyEq, Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm1 hu_m)]
    exact Eventually.of_forall fun x ↦ hμ_nat.mono fun μ hnat ↦ hv_add_eq hnat x
  have hdiv_u : HasPoissonSkorokhodDiv Λ u K := by
    refine hasPoissonSkorokhodDiv_iff.mpr ⟨hu_m, hu_L2, hK_m, hK_L2, fun G hG ↦ ?_⟩
    have hv_int : Integrable (fun p : X × Measure X ↦ v (p.1, p.2 + Measure.dirac p.1))
        (Λ.prod Λ.poissonLaw) :=
      (hS_L1.mul_prod (integrable_realWickFun P)).congr hv_add_ae.symm
    have hGu_int : Integrable (fun p : X × Measure X ↦ G p.2 * u p) (Λ.prod Λ.poissonLaw) := by
      have hGwick : Integrable (fun μ ↦ realWickFun Λ P.sets P.coeff μ * G μ) Λ.poissonLaw :=
        (memLp_realWickFun P).integrable_mul hG.memLp
      refine (hS_L1.mul_prod hGwick).congr (Eventually.of_forall fun p ↦ ?_)
      dsimp only [u]; ring
    have hGv_int : Integrable (fun p : X × Measure X ↦
        G p.2 * v (p.1, p.2 + Measure.dirac p.1)) (Λ.prod Λ.poissonLaw) :=
      hGu_int.congr (hv_add_ae.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp])
    have hDGv_int : Integrable (fun p : X × Measure X ↦
        addOneDiff G p.1 p.2 * v (p.1, p.2 + Measure.dirac p.1)) (Λ.prod Λ.poissonLaw) :=
      (hG.memLp_addOneDiff.integrable_mul hu_L2).congr
        (hv_add_ae.mono fun p hp ↦ by dsimp only [Pi.mul_apply] at hp ⊢; rw [hp])
    have hGv_add : Integrable (fun p : X × Measure X ↦
        G (p.2 + Measure.dirac p.1) * v (p.1, p.2 + Measure.dirac p.1)) (Λ.prod Λ.poissonLaw) :=
      (hGv_int.add hDGv_int).congr (Eventually.of_forall fun p ↦ by
        simp only [Pi.add_apply, addOneDiff_apply]; ring)
    have hmecke := (hp.integral_mul_poissonKabanovInt hG.measurable hv_m hv_int hGv_add hGv_int).2
    simp only [id_eq] at hmecke
    have hrhs : ∫ x, ∫ μ, addOneDiff G x μ * v (x, μ + Measure.dirac x) ∂Λ.poissonLaw ∂Λ =
        ∫ p : X × Measure X, addOneDiff G p.1 p.2 * u p ∂(Λ.prod Λ.poissonLaw) := by
      rw [← integral_prod _ hDGv_int]
      exact integral_congr_ae (hv_add_ae.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp])
    exact hrhs.symm.trans hmecke.symm
  have hDK_ae : ∀ y : X, ∀ᵐ μ ∂Λ.poissonLaw, addOneDiff K y μ = u (y, μ) + g_P y * K μ := by
    intro y
    filter_upwards [hμ_nat, hμ_finS] with μ hnat hfinS
    have hμ_int : Integrable (fun z ↦ v (z, μ)) μ := h_v_int μ μ hfinS
    have hμ_add_int : Integrable (fun z ↦ v (z, μ + Measure.dirac y)) μ :=
      h_v_int μ (μ + Measure.dirac y) hfinS
    have hΛ_int : Integrable (fun z ↦ v (z, μ + Measure.dirac z)) Λ := by
      simp_rw [hv_add_eq hnat]
      exact hS_L1.mul_const (realWickFun Λ P.sets P.coeff μ)
    have hΛ_add_int : Integrable (fun z ↦ v (z, μ + Measure.dirac y + Measure.dirac z)) Λ := by
      simp_rw [hv_add_eq (ae_nat_add_dirac P hnat y)]
      exact hS_L1.mul_const (realWickFun Λ P.sets P.coeff (μ + Measure.dirac y))
    have hcomm := addOneDiff_poissonKabanovInt hv_m hμ_int hμ_add_int hΛ_int hΛ_add_int
    dsimp only [K]
    rw [hcomm, hv_add_eq hnat y]
    congr 1
    rw [poissonKabanovInt_apply, poissonKabanovInt_apply]
    have hterm1 : (fun z ↦ v (z, μ + Measure.dirac y) - v (z, μ)) =
        fun z ↦ g_P y * v (z, μ) := by
      ext z
      dsimp only [v]
      rw [← mul_sub, ← addOneDiff_apply, addOneDiff_realWickFun_of_nat P hnat y]
      dsimp only [g_P]
      ring
    have hterm2 : (fun z ↦ v (z, μ + Measure.dirac z + Measure.dirac y) -
          v (z, μ + Measure.dirac z)) =
        fun z ↦ g_P y * v (z, μ + Measure.dirac z) := by
      ext z
      dsimp only [v]
      rw [← mul_sub, ← addOneDiff_apply,
        addOneDiff_realWickFun_of_nat P (ae_nat_add_dirac P hnat z) y]
      dsimp only [g_P]
      ring
    rw [hterm1, hterm2, integral_const_mul, integral_const_mul]
    ring
  have hDK_prod_ae : (fun p : X × Measure X ↦ addOneDiff K p.1 p.2)
      =ᵐ[Λ.prod Λ.poissonLaw] fun p ↦ u p + g_P p.1 * K p.2 := by
    have hm_rhs : Measurable fun p : X × Measure X ↦ u p + g_P p.1 * K p.2 :=
      hu_m.add ((hg_P_m.comp measurable_fst).mul (hK_m.comp measurable_snd))
    rw [Filter.EventuallyEq, Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (Measurable.addOneDiff hK_m) hm_rhs)]
    exact Eventually.of_forall hDK_ae
  have hg_P_L2 : MemLp g_P 2 Λ :=
    memLp_finsetSum Finset.univ fun i _ ↦
      memLp_indicator_const (2 : ℝ≥0∞) (P.measurable i).nullMeasurableSet (P.coeff i)
        (Or.inr (P.measure_lt_top i).ne)
  have hK_sob : InPoissonSobolev Λ K := inPoissonSobolev_iff.mpr
    ⟨hK_m, hK_L2, (hu_L2.add (memLp_two_mul_prod hg_P_m hK_m hg_P_L2 hK_L2)).ae_eq
      hDK_prod_ae.symm⟩
  refine ⟨K, hK_sob, hdiv_u, Eventually.of_forall fun y ↦ ?_⟩
  have hDu_y_m : Measurable fun q : X × Measure X ↦ addOneDiff (fun ν ↦ u (q.1, ν)) y q.2 := by
    simp_rw [addOneDiff_apply]
    exact (hu_m.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub hu_m
  have hDK_y_m : Measurable fun μ : Measure X ↦ addOneDiff K y μ - u (y, μ) :=
    ((Measurable.addOneDiff hK_m).comp (measurable_const.prodMk measurable_id)).sub
      (hu_m.comp (measurable_const.prodMk measurable_id))
  have hDu_y_ae : (fun q : X × Measure X ↦ g_P y * u q) =ᵐ[Λ.prod Λ.poissonLaw]
      fun q ↦ addOneDiff (fun ν ↦ u (q.1, ν)) y q.2 := by
    rw [Filter.EventuallyEq, Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (hu_m.const_mul (g_P y)) hDu_y_m)]
    exact Eventually.of_forall fun x ↦ hμ_nat.mono fun μ hnat ↦ by
      dsimp only [u]
      rw [addOneDiff_const_mul, addOneDiff_realWickFun_of_nat P hnat y]
      dsimp only [g_P]
      ring
  have hDK_y_ae : (fun μ : Measure X ↦ g_P y * K μ) =ᵐ[Λ.poissonLaw]
      fun μ ↦ addOneDiff K y μ - u (y, μ) :=
    (hDK_ae y).mono fun μ hμ ↦ by dsimp only; rw [hμ, add_sub_cancel_left]
  exact ((hasPoissonSkorokhodDiv_const_mul (g_P y) hdiv_u).congr_u hDu_y_m hDu_y_ae).congr_K
    hDK_y_m hDK_y_ae

end ElemTensor

/-! ### 3. Uniqueness of the Poisson Skorokhod Divergence -/

section Uniqueness

variable {X : Type*} [MeasurableSpace X]

/-- **Uniqueness of the Poisson Skorokhod divergence**: if both `K₁` and `K₂` satisfy
`HasPoissonSkorokhodDiv Λ u`, then `K₁ = K₂` `Λ.poissonLaw`-almost everywhere. -/
theorem ae_eq_of_hasPoissonSkorokhodDiv {Λ : Measure X} [SigmaFinite Λ]
    {u : X × Measure X → ℝ} {K₁ K₂ : Measure X → ℝ}
    (h₁ : HasPoissonSkorokhodDiv Λ u K₁) (h₂ : HasPoissonSkorokhodDiv Λ u K₂) :
    K₁ =ᵐ[Λ.poissonLaw] K₂ := by
  let D_Lp : Lp ℝ 2 Λ.poissonLaw := (hsd_memLp_K h₁).toLp K₁ - (hsd_memLp_K h₂).toLp K₂
  have hD_ae : (D_Lp : Measure X → ℝ) =ᵐ[Λ.poissonLaw] fun μ ↦ K₁ μ - K₂ μ := by
    filter_upwards [Lp.coeFn_sub ((hsd_memLp_K h₁).toLp K₁) ((hsd_memLp_K h₂).toLp K₂),
      (hsd_memLp_K h₁).coeFn_toLp, (hsd_memLp_K h₂).coeFn_toLp] with μ hsub hK1 hK2
    dsimp only [Pi.sub_apply] at hsub
    rw [hsub, hK1, hK2]
  let S : Submodule ℝ (Lp ℝ 2 Λ.poissonLaw) := Submodule.span ℝ (Set.range
    (fun P : {P : RealPoissonPart X Λ // ∀ i, 0 < 1 + P.coeff i} ↦
      (memLp_realWickFun P.1).toLp (realWickFun Λ P.1.sets P.1.coeff)))
  have hD_orth : D_Lp ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal]; rintro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨P, rfl⟩
      rw [l2_inner_eq_integral_mul (memLp_realWickFun P.1).coeFn_toLp hD_ae]
      have hint1 : Integrable (fun μ ↦ realWickFun Λ P.1.sets P.1.coeff μ * K₁ μ) Λ.poissonLaw :=
        (memLp_realWickFun P.1).integrable_mul (hsd_memLp_K h₁)
      have hint2 : Integrable (fun μ ↦ realWickFun Λ P.1.sets P.1.coeff μ * K₂ μ) Λ.poissonLaw :=
        (memLp_realWickFun P.1).integrable_mul (hsd_memLp_K h₂)
      have hsub : (fun μ ↦ (K₁ μ - K₂ μ) * realWickFun Λ P.1.sets P.1.coeff μ) =
          fun μ ↦ realWickFun Λ P.1.sets P.1.coeff μ * K₁ μ -
            realWickFun Λ P.1.sets P.1.coeff μ * K₂ μ := funext fun _ ↦ by ring
      rw [hsub, integral_sub hint1 hint2, ← hsd_ibp h₁ (inPoissonSobolev_realWickFun P.1),
        ← hsd_ibp h₂ (inPoissonSobolev_realWickFun P.1), sub_self]
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, starRingEnd_apply, star_trivial, hx, mul_zero]
  have hS_bot : Sᗮ = ⊥ := Submodule.topologicalClosure_eq_top_iff.mp
    (Submodule.dense_iff_topologicalClosure_eq_top.mp (dense_span_realWickFun_pos_Lp Λ))
  have hD_zero : D_Lp = 0 := by rw [hS_bot] at hD_orth; simpa only [Submodule.mem_bot] using hD_orth
  filter_upwards [hD_ae, Lp.coeFn_zero ℝ 2 Λ.poissonLaw] with μ h1 h2
  rw [hD_zero] at h1
  exact sub_eq_zero.mp (h1.symm.trans h2)

end Uniqueness

/-! ### 4. Finite-Sum Isometry and $L^{1,2}$ Completion -/

section Isometry

private def swap12Equiv (X : Type*) [MeasurableSpace X] :
    X × X × Measure X ≃ᵐ X × X × Measure X :=
  (MeasurableEquiv.prodAssoc).symm.trans
    (((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl _)).trans
      MeasurableEquiv.prodAssoc)

variable {X : Type*} [MeasurableSpace X]

private lemma measurePreserving_swap12 (Λ : Measure X) [SigmaFinite Λ] :
    MeasurePreserving (swap12Equiv X)
      (Λ.prod (Λ.prod Λ.poissonLaw)) (Λ.prod (Λ.prod Λ.poissonLaw)) :=
  (measurePreserving_prodAssoc Λ Λ Λ.poissonLaw).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id Λ.poissonLaw)).comp
      (measurePreserving_prodAssoc Λ Λ Λ.poissonLaw).symm)

private lemma hasPoissonSkorokhodDiv_zero (Λ : Measure X) [SigmaFinite Λ] :
    HasPoissonSkorokhodDiv Λ (0 : X × Measure X → ℝ) (0 : Measure X → ℝ) :=
  hasPoissonSkorokhodDiv_iff.mpr
    ⟨measurable_const, MemLp.zero, measurable_const, MemLp.zero, fun _ _ ↦ by simp⟩

private lemma hasPoissonSkorokhodDiv_add {Λ : Measure X} [SigmaFinite Λ]
    {u₁ u₂ : X × Measure X → ℝ} {K₁ K₂ : Measure X → ℝ}
    (h₁ : HasPoissonSkorokhodDiv Λ u₁ K₁) (h₂ : HasPoissonSkorokhodDiv Λ u₂ K₂) :
    HasPoissonSkorokhodDiv Λ (fun q ↦ u₁ q + u₂ q) (fun μ ↦ K₁ μ + K₂ μ) := by
  refine hasPoissonSkorokhodDiv_iff.mpr ⟨(hsd_meas_u h₁).add (hsd_meas_u h₂),
    (hsd_memLp_u h₁).add (hsd_memLp_u h₂), (hsd_meas_K h₁).add (hsd_meas_K h₂),
    (hsd_memLp_K h₁).add (hsd_memLp_K h₂), fun G hG ↦ ?_⟩
  have hi1 : Integrable (fun p : X × Measure X ↦ addOneDiff G p.1 p.2 * u₁ p)
      (Λ.prod Λ.poissonLaw) := hG.memLp_addOneDiff.integrable_mul (hsd_memLp_u h₁)
  have hi2 : Integrable (fun p : X × Measure X ↦ addOneDiff G p.1 p.2 * u₂ p)
      (Λ.prod Λ.poissonLaw) := hG.memLp_addOneDiff.integrable_mul (hsd_memLp_u h₂)
  have hk1 : Integrable (fun μ ↦ G μ * K₁ μ) Λ.poissonLaw :=
    hG.memLp.integrable_mul (hsd_memLp_K h₁)
  have hk2 : Integrable (fun μ ↦ G μ * K₂ μ) Λ.poissonLaw :=
    hG.memLp.integrable_mul (hsd_memLp_K h₂)
  simp_rw [mul_add]
  rw [integral_add hi1 hi2, integral_add hk1 hk2, hsd_ibp h₁ hG, hsd_ibp h₂ hG]

private lemma hasPoissonSkorokhodDiv_sub {Λ : Measure X} [SigmaFinite Λ]
    {u₁ u₂ : X × Measure X → ℝ} {K₁ K₂ : Measure X → ℝ}
    (h₁ : HasPoissonSkorokhodDiv Λ u₁ K₁) (h₂ : HasPoissonSkorokhodDiv Λ u₂ K₂) :
    HasPoissonSkorokhodDiv Λ (fun q ↦ u₁ q - u₂ q) (fun μ ↦ K₁ μ - K₂ μ) := by
  refine hasPoissonSkorokhodDiv_iff.mpr ⟨(hsd_meas_u h₁).sub (hsd_meas_u h₂),
    (hsd_memLp_u h₁).sub (hsd_memLp_u h₂), (hsd_meas_K h₁).sub (hsd_meas_K h₂),
    (hsd_memLp_K h₁).sub (hsd_memLp_K h₂), fun G hG ↦ ?_⟩
  have hi1 : Integrable (fun p : X × Measure X ↦ addOneDiff G p.1 p.2 * u₁ p)
      (Λ.prod Λ.poissonLaw) := hG.memLp_addOneDiff.integrable_mul (hsd_memLp_u h₁)
  have hi2 : Integrable (fun p : X × Measure X ↦ addOneDiff G p.1 p.2 * u₂ p)
      (Λ.prod Λ.poissonLaw) := hG.memLp_addOneDiff.integrable_mul (hsd_memLp_u h₂)
  have hk1 : Integrable (fun μ ↦ G μ * K₁ μ) Λ.poissonLaw :=
    hG.memLp.integrable_mul (hsd_memLp_K h₁)
  have hk2 : Integrable (fun μ ↦ G μ * K₂ μ) Λ.poissonLaw :=
    hG.memLp.integrable_mul (hsd_memLp_K h₂)
  simp_rw [mul_sub]
  rw [integral_sub hi1 hi2, integral_sub hk1 hk2, hsd_ibp h₁ hG, hsd_ibp h₂ hG]

private structure NiceSkorokhodPair (Λ : Measure X) [SigmaFinite Λ]
    (u : X × Measure X → ℝ) (K : Measure X → ℝ) : Prop where
  sobK : InPoissonSobolev Λ K
  div : HasPoissonSkorokhodDiv Λ u K
  memLp_Du : MemLp
    (fun q : X × X × Measure X ↦ addOneDiff (fun ν ↦ u (q.1, ν)) q.2.1 q.2.2) 2
    (Λ.prod (Λ.prod Λ.poissonLaw))
  slice_sob : ∀ᵐ y ∂Λ, InPoissonSobolev Λ (fun μ ↦ u (y, μ))
  comm : ∀ᵐ y ∂Λ, HasPoissonSkorokhodDiv Λ
    (fun q : X × Measure X ↦ addOneDiff (fun ν ↦ u (q.1, ν)) y q.2)
    (fun μ ↦ addOneDiff K y μ - u (y, μ))

private lemma niceSkorokhodPair_zero (Λ : Measure X) [SigmaFinite Λ] :
    NiceSkorokhodPair Λ (0 : X × Measure X → ℝ) (0 : Measure X → ℝ) where
  sobK := InPoissonSobolev.zero
  div := hasPoissonSkorokhodDiv_zero Λ
  memLp_Du := by simp [addOneDiff_apply]
  slice_sob := Eventually.of_forall fun _ ↦ InPoissonSobolev.zero
  comm := Eventually.of_forall fun y ↦ by
    have h0 := hasPoissonSkorokhodDiv_zero (X := X) Λ
    have hu : (fun q : X × Measure X ↦ addOneDiff (fun ν ↦ (0 : X × Measure X → ℝ) (q.1, ν))
        y q.2) = 0 := by ext q; simp [addOneDiff_apply]
    have hK : (fun μ : Measure X ↦ addOneDiff (0 : Measure X → ℝ) y μ -
        (0 : X × Measure X → ℝ) (y, μ)) = 0 := by ext μ; simp [addOneDiff_apply]
    simpa only [hu, hK] using h0

private lemma niceSkorokhodPair_add {Λ : Measure X} [SigmaFinite Λ]
    {u₁ u₂ : X × Measure X → ℝ} {K₁ K₂ : Measure X → ℝ}
    (h₁ : NiceSkorokhodPair Λ u₁ K₁) (h₂ : NiceSkorokhodPair Λ u₂ K₂) :
    NiceSkorokhodPair Λ (fun q ↦ u₁ q + u₂ q) (fun μ ↦ K₁ μ + K₂ μ) where
  sobK := h₁.sobK.add h₂.sobK
  div := hasPoissonSkorokhodDiv_add h₁.div h₂.div
  memLp_Du := (h₁.memLp_Du.add h₂.memLp_Du).ae_eq (Eventually.of_forall fun q ↦ by
    simp only [Pi.add_apply, addOneDiff_apply]; ring)
  slice_sob := h₁.slice_sob.mp (h₂.slice_sob.mono fun _ hy₂ hy₁ ↦ hy₁.add hy₂)
  comm := by
    filter_upwards [h₁.comm, h₂.comm] with y hy₁ hy₂
    have hadd := hasPoissonSkorokhodDiv_add hy₁ hy₂
    have heq_u : (fun q : X × Measure X ↦ addOneDiff (fun ν ↦ u₁ (q.1, ν)) y q.2 +
        addOneDiff (fun ν ↦ u₂ (q.1, ν)) y q.2) =
        fun q ↦ addOneDiff (fun ν ↦ u₁ (q.1, ν) + u₂ (q.1, ν)) y q.2 := by
      ext q; simp only [addOneDiff_apply]; ring
    have heq_K : (fun μ : Measure X ↦
        (addOneDiff K₁ y μ - u₁ (y, μ)) + (addOneDiff K₂ y μ - u₂ (y, μ))) =
        fun μ ↦ addOneDiff (fun ν ↦ K₁ ν + K₂ ν) y μ - (u₁ (y, μ) + u₂ (y, μ)) := by
      ext μ; simp only [addOneDiff_apply]; ring
    rwa [heq_u, heq_K] at hadd

private lemma niceSkorokhodPair_sub {Λ : Measure X} [SigmaFinite Λ]
    {u₁ u₂ : X × Measure X → ℝ} {K₁ K₂ : Measure X → ℝ}
    (h₁ : NiceSkorokhodPair Λ u₁ K₁) (h₂ : NiceSkorokhodPair Λ u₂ K₂) :
    NiceSkorokhodPair Λ (fun q ↦ u₁ q - u₂ q) (fun μ ↦ K₁ μ - K₂ μ) where
  sobK := h₁.sobK.sub h₂.sobK
  div := hasPoissonSkorokhodDiv_sub h₁.div h₂.div
  memLp_Du := (h₁.memLp_Du.sub h₂.memLp_Du).ae_eq (Eventually.of_forall fun q ↦ by
    simp only [Pi.sub_apply, addOneDiff_apply]; ring)
  slice_sob := h₁.slice_sob.mp (h₂.slice_sob.mono fun _ hy₂ hy₁ ↦ hy₁.sub hy₂)
  comm := by
    filter_upwards [h₁.comm, h₂.comm] with y hy₁ hy₂
    have hsub := hasPoissonSkorokhodDiv_sub hy₁ hy₂
    have heq_u : (fun q : X × Measure X ↦ addOneDiff (fun ν ↦ u₁ (q.1, ν)) y q.2 -
        addOneDiff (fun ν ↦ u₂ (q.1, ν)) y q.2) =
        fun q ↦ addOneDiff (fun ν ↦ u₁ (q.1, ν) - u₂ (q.1, ν)) y q.2 := by
      ext q; simp only [addOneDiff_apply]; ring
    have heq_K : (fun μ : Measure X ↦
        (addOneDiff K₁ y μ - u₁ (y, μ)) - (addOneDiff K₂ y μ - u₂ (y, μ))) =
        fun μ ↦ addOneDiff (fun ν ↦ K₁ ν - K₂ ν) y μ - (u₁ (y, μ) - u₂ (y, μ)) := by
      ext μ; simp only [addOneDiff_apply]; ring
    rwa [heq_u, heq_K] at hsub

private lemma niceSkorokhodPair_isometry {Λ : Measure X} [SigmaFinite Λ]
    {u : X × Measure X → ℝ} {K : Measure X → ℝ} (h : NiceSkorokhodPair Λ u K) :
    ∫ μ, K μ ^ 2 ∂Λ.poissonLaw =
      (∫ p : X × Measure X, u p ^ 2 ∂(Λ.prod Λ.poissonLaw)) +
        ∫ q : X × X × Measure X,
          addOneDiff (fun ν ↦ u (q.1, ν)) q.2.1 q.2.2 *
            addOneDiff (fun ν ↦ u (q.2.1, ν)) q.1 q.2.2
          ∂(Λ.prod (Λ.prod Λ.poissonLaw)) := by
  have h1 : ∫ μ, K μ ^ 2 ∂Λ.poissonLaw =
      ∫ p : X × Measure X, addOneDiff K p.1 p.2 * u p ∂(Λ.prod Λ.poissonLaw) := by
    simp_rw [sq]
    exact (hsd_ibp h.div h.sobK).symm
  have hsplit_eq : (fun p : X × Measure X ↦ addOneDiff K p.1 p.2 * u p) =
      fun p ↦ u p ^ 2 + u p * (addOneDiff K p.1 p.2 - u p) := by
    ext p; ring
  have hint_u_sq : Integrable (fun p : X × Measure X ↦ u p ^ 2) (Λ.prod Λ.poissonLaw) :=
    (hsd_memLp_u h.div).integrable_sq
  have hint_rem : Integrable (fun p : X × Measure X ↦ u p * (addOneDiff K p.1 p.2 - u p))
      (Λ.prod Λ.poissonLaw) :=
    (hsd_memLp_u h.div).integrable_mul (h.sobK.memLp_addOneDiff.sub (hsd_memLp_u h.div))
  let Du : X × X × Measure X → ℝ :=
    fun q ↦ addOneDiff (fun ν ↦ u (q.1, ν)) q.2.1 q.2.2
  have hDu_swap : MemLp (fun q : X × X × Measure X ↦ Du (q.2.1, q.1, q.2.2)) 2
      (Λ.prod (Λ.prod Λ.poissonLaw)) :=
    h.memLp_Du.comp_measurePreserving (measurePreserving_swap12 Λ)
  have hint_prod : Integrable (fun q : X × X × Measure X ↦
      Du q * addOneDiff (fun ν ↦ u (q.2.1, ν)) q.1 q.2.2) (Λ.prod (Λ.prod Λ.poissonLaw)) :=
    h.memLp_Du.integrable_mul hDu_swap
  have hcomm_int : (∫ y, ∫ μ, u (y, μ) * (addOneDiff K y μ - u (y, μ)) ∂Λ.poissonLaw ∂Λ) =
      ∫ q : X × X × Measure X,
        addOneDiff (fun ν ↦ u (q.1, ν)) q.2.1 q.2.2 *
          addOneDiff (fun ν ↦ u (q.2.1, ν)) q.1 q.2.2
        ∂(Λ.prod (Λ.prod Λ.poissonLaw)) := by
    rw [integral_prod _ hint_prod]
    refine integral_congr_ae ?_
    filter_upwards [h.slice_sob, h.comm] with y hsob_y hcomm_y
    rw [← hsd_ibp hcomm_y hsob_y]
  rw [h1, hsplit_eq, integral_add hint_u_sq hint_rem, integral_prod _ hint_rem, hcomm_int]

private lemma niceSkorokhodPair_sq_le {Λ : Measure X} [SigmaFinite Λ]
    {u : X × Measure X → ℝ} {K : Measure X → ℝ} (h : NiceSkorokhodPair Λ u K) :
    ∫ μ, K μ ^ 2 ∂Λ.poissonLaw ≤
      (∫ p : X × Measure X, u p ^ 2 ∂(Λ.prod Λ.poissonLaw)) +
        ∫ q : X × X × Measure X,
          addOneDiff (fun ν ↦ u (q.1, ν)) q.2.1 q.2.2 ^ 2
          ∂(Λ.prod (Λ.prod Λ.poissonLaw)) := by
  rw [niceSkorokhodPair_isometry h]
  refine add_le_add le_rfl ?_
  let Du : X × X × Measure X → ℝ :=
    fun q ↦ addOneDiff (fun ν ↦ u (q.1, ν)) q.2.1 q.2.2
  have hswap := measurePreserving_swap12 Λ
  have hDu_swap : MemLp (fun q : X × X × Measure X ↦ Du (q.2.1, q.1, q.2.2)) 2
      (Λ.prod (Λ.prod Λ.poissonLaw)) := h.memLp_Du.comp_measurePreserving hswap
  have hint_prod : Integrable (fun q : X × X × Measure X ↦
      Du q * Du (q.2.1, q.1, q.2.2)) (Λ.prod (Λ.prod Λ.poissonLaw)) :=
    h.memLp_Du.integrable_mul hDu_swap
  have hint_avg : Integrable (fun q : X × X × Measure X ↦
      (Du q ^ 2 + Du (q.2.1, q.1, q.2.2) ^ 2) / 2) (Λ.prod (Λ.prod Λ.poissonLaw)) :=
    (h.memLp_Du.integrable_sq.add hDu_swap.integrable_sq).div_const 2
  have hle : ∫ q : X × X × Measure X, Du q * Du (q.2.1, q.1, q.2.2)
      ∂(Λ.prod (Λ.prod Λ.poissonLaw)) ≤
      ∫ q : X × X × Measure X, (Du q ^ 2 + Du (q.2.1, q.1, q.2.2) ^ 2) / 2
        ∂(Λ.prod (Λ.prod Λ.poissonLaw)) :=
    integral_mono hint_prod hint_avg fun q ↦ by
      nlinarith [sq_nonneg (Du q - Du (q.2.1, q.1, q.2.2))]
  have hswap_eq : ∫ q : X × X × Measure X, Du (q.2.1, q.1, q.2.2) ^ 2
      ∂(Λ.prod (Λ.prod Λ.poissonLaw)) =
      ∫ q : X × X × Measure X, Du q ^ 2 ∂(Λ.prod (Λ.prod Λ.poissonLaw)) :=
    hswap.integral_comp' (fun q ↦ Du q ^ 2)
  refine hle.trans_eq ?_
  rw [integral_div, integral_add h.memLp_Du.integrable_sq hDu_swap.integrable_sq, hswap_eq]
  ring

private lemma niceSkorokhodPair_elemTensor {Λ : Measure X} [SigmaFinite Λ]
    (c : ℝ) {S : Set X} (hS : MeasurableSet S) (hSfin : Λ S < ⊤)
    (P : RealPoissonPart X Λ) (hpos : ∀ i, 0 < 1 + P.coeff i) :
    ∃ K : Measure X → ℝ, NiceSkorokhodPair Λ
      (fun p ↦ c * S.indicator 1 p.1 * realWickFun Λ P.sets P.coeff p.2) K := by
  obtain ⟨K, hK_sob, hdiv, hcomm⟩ := hasPoissonSkorokhodDiv_elemTensor c hS hSfin P hpos
  let f_ind : X → ℝ := fun x ↦ c * S.indicator 1 x
  let g_P : X → ℝ := fun y ↦ ∑ i : Fin P.card, (P.sets i).indicator (fun _ ↦ P.coeff i) y
  have hf_m : Measurable f_ind := measurable_const.mul (measurable_one.indicator hS)
  have hg_m : Measurable g_P :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.indicator (P.measurable i)
  have hf_L2 : MemLp f_ind 2 Λ := by
    have heq : f_ind = S.indicator (fun _ ↦ c) := by
      ext x; dsimp only [f_ind]; by_cases hx : x ∈ S <;> simp [hx]
    rw [heq]
    exact memLp_indicator_const 2 hS.nullMeasurableSet c (Or.inr hSfin.ne)
  have hg_L2 : MemLp g_P 2 Λ := memLp_finsetSum Finset.univ fun i _ ↦
    memLp_indicator_const (2 : ℝ≥0∞) (P.measurable i).nullMeasurableSet (P.coeff i)
      (Or.inr (P.measure_lt_top i).ne)
  have hf_L2_prod : MemLp (fun q : X × X ↦ f_ind q.1 * g_P q.2) 2 (Λ.prod Λ) :=
    memLp_two_mul_prod hf_m hg_m hf_L2 hg_L2
  have hDu_ae : (fun q : X × X × Measure X ↦ addOneDiff (fun ν ↦
        c * S.indicator 1 q.1 * realWickFun Λ P.sets P.coeff ν) q.2.1 q.2.2)
      =ᵐ[Λ.prod (Λ.prod Λ.poissonLaw)]
      fun q ↦ (f_ind q.1 * g_P q.2.1) * realWickFun Λ P.sets P.coeff q.2.2 := by
    have hwick_ae := addOneDiff_realWickFun_ae_eq P
    have hm_lhs : Measurable fun q : X × X × Measure X ↦ addOneDiff (fun ν ↦
        c * S.indicator 1 q.1 * realWickFun Λ P.sets P.coeff ν) q.2.1 q.2.2 := by
      simp_rw [addOneDiff_apply]
      have h1 : Measurable fun q : X × X × Measure X ↦
          c * S.indicator 1 q.1 * realWickFun Λ P.sets P.coeff (q.2.2 + Measure.dirac q.2.1) :=
        ((measurable_const.mul (measurable_one.indicator hS)).comp measurable_fst).mul
          ((measurable_realWickFun Λ P.measurable P.coeff).comp
            ((measurable_snd.comp measurable_snd).add
              (Measure.measurable_dirac.comp (measurable_fst.comp measurable_snd))))
      have h2 : Measurable fun q : X × X × Measure X ↦
          c * S.indicator 1 q.1 * realWickFun Λ P.sets P.coeff q.2.2 :=
        ((measurable_const.mul (measurable_one.indicator hS)).comp measurable_fst).mul
          ((measurable_realWickFun Λ P.measurable P.coeff).comp
            (measurable_snd.comp measurable_snd))
      exact h1.sub h2
    have hm_rhs : Measurable fun q : X × X × Measure X ↦
        (f_ind q.1 * g_P q.2.1) * realWickFun Λ P.sets P.coeff q.2.2 :=
      ((hf_m.comp measurable_fst).mul (hg_m.comp (measurable_fst.comp measurable_snd))).mul
        ((measurable_realWickFun Λ P.measurable P.coeff).comp (measurable_snd.comp measurable_snd))
    rw [Filter.EventuallyEq, Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm_lhs hm_rhs)]
    refine Eventually.of_forall fun _ ↦ hwick_ae.mono fun p hp ↦ ?_
    dsimp only [f_ind, g_P] at hp ⊢
    rw [addOneDiff_const_mul, hp]
    ring
  have hDu_L2 : MemLp (fun q : X × X × Measure X ↦ addOneDiff (fun ν ↦
      c * S.indicator 1 q.1 * realWickFun Λ P.sets P.coeff ν) q.2.1 q.2.2) 2
      (Λ.prod (Λ.prod Λ.poissonLaw)) := by
    have hprod := (memLp_two_mul_prod
      ((hf_m.comp measurable_fst).mul (hg_m.comp measurable_snd))
      (measurable_realWickFun Λ P.measurable P.coeff)
      hf_L2_prod (memLp_realWickFun P)).comp_measurePreserving
      (measurePreserving_prodAssoc Λ Λ Λ.poissonLaw).symm
    exact hprod.ae_eq hDu_ae.symm
  refine ⟨K, hK_sob, hdiv, hDu_L2, Eventually.of_forall fun y ↦ ?_, hcomm⟩
  exact (inPoissonSobolev_realWickFun P).const_mul (c * S.indicator 1 y)

private lemma niceSkorokhodPair_finsetSum {Λ : Measure X} [SigmaFinite Λ] (k : ℕ)
    (c : Fin k → ℝ) (S : Fin k → Set X) (hS : ∀ i, MeasurableSet (S i) ∧ Λ (S i) < ⊤)
    (P : Fin k → RealPoissonPart X Λ) (hpos : ∀ i j, 0 < 1 + (P i).coeff j) :
    ∃ K : Measure X → ℝ, NiceSkorokhodPair Λ (fun p : X × Measure X ↦
      ∑ i : Fin k, c i * (S i).indicator 1 p.1 * realWickFun Λ (P i).sets (P i).coeff p.2) K := by
  have h_each : ∀ i : Fin k, ∃ K : Measure X → ℝ, NiceSkorokhodPair Λ
      (fun p ↦ c i * (S i).indicator 1 p.1 * realWickFun Λ (P i).sets (P i).coeff p.2) K :=
    fun i ↦ niceSkorokhodPair_elemTensor (c i) (hS i).1 (hS i).2 (P i) (hpos i)
  choose K_i hK_i using h_each
  refine ⟨fun μ ↦ ∑ i : Fin k, K_i i μ, ?_⟩
  suffices hs : ∀ s : Finset (Fin k), NiceSkorokhodPair Λ (fun p : X × Measure X ↦
      ∑ i ∈ s, c i * (S i).indicator 1 p.1 * realWickFun Λ (P i).sets (P i).coeff p.2)
      (fun μ ↦ ∑ i ∈ s, K_i i μ) from hs Finset.univ
  intro s
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := niceSkorokhodPair_zero (X := X) Λ
    have hu : (fun p : X × Measure X ↦ ∑ i ∈ (∅ : Finset (Fin k)),
        c i * (S i).indicator 1 p.1 * realWickFun Λ (P i).sets (P i).coeff p.2) = 0 := by
      ext p; simp
    have hK : (fun μ : Measure X ↦ ∑ i ∈ (∅ : Finset (Fin k)), K_i i μ) = 0 := by
      ext μ; simp
    simpa only [hu, hK] using h0
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact niceSkorokhodPair_add (hK_i i) ih

private lemma dist_toLp_lt_of_eLpNorm_sub_lt {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) {ε : ℝ}
    (herr : eLpNorm (fun a ↦ f a - g a) 2 ν < ENNReal.ofReal ε) :
    dist (hf.toLp f) (hg.toLp g) < ε := by
  have hae : (⇑(hf.toLp f) - ⇑(hg.toLp g) : α → ℝ) =ᵐ[ν] fun a ↦ f a - g a := by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with a h1 h2
    dsimp only [Pi.sub_apply]
    rw [h1, h2]
  rw [Lp.dist_def, eLpNorm_congr_ae hae]
  exact ENNReal.toReal_lt_of_lt_ofReal herr

private lemma tendsto_inv_two_pow_atTop : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)

private lemma exists_niceSkorokhodPair_approx {Λ : Measure X} [SigmaFinite Λ]
    {u : X × Measure X → ℝ} (hu_m : Measurable u)
    (hu_L2 : MemLp u 2 (Λ.prod Λ.poissonLaw))
    (hDu_L2 : MemLp (fun q : X × X × Measure X ↦ addOneDiff (fun ν ↦ u (q.1, ν)) q.2.1 q.2.2) 2
      (Λ.prod (Λ.prod Λ.poissonLaw))) :
    ∃ (w : ℕ → X × Measure X → ℝ) (K : ℕ → Measure X → ℝ) (K_lim : Measure X → ℝ)
      (hw : ∀ n, NiceSkorokhodPair Λ (w n) (K n)) (hlim : HasPoissonSkorokhodDiv Λ u K_lim),
      Tendsto (fun n ↦ (hsd_memLp_u (hw n).div).toLp (w n)) atTop (𝓝 (hu_L2.toLp u)) ∧
      Tendsto (fun n ↦ (hw n).memLp_Du.toLp
        (fun q : X × X × Measure X ↦ addOneDiff (fun ν ↦ w n (q.1, ν)) q.2.1 q.2.2))
        atTop (𝓝 (hDu_L2.toLp
          (fun q : X × X × Measure X ↦ addOneDiff (fun ν ↦ u (q.1, ν)) q.2.1 q.2.2))) ∧
      Tendsto (fun n ↦ (hw n).sobK.memLp.toLp (K n)) atTop
        (𝓝 ((hsd_memLp_K hlim).toLp K_lim)) := by
  let Du : X × X × Measure X → ℝ :=
    fun q ↦ addOneDiff (fun ν ↦ u (q.1, ν)) q.2.1 q.2.2
  have happrox : ∀ n : ℕ, ∃ (k : ℕ) (c : Fin k → ℝ) (S : Fin k → Set X)
      (P : Fin k → RealPoissonPart X Λ),
      (∀ i, MeasurableSet (S i) ∧ Λ (S i) < ⊤) ∧ (∀ i j, 0 < 1 + (P i).coeff j) ∧
      eLpNorm (fun p : X × Measure X ↦ u p -
        ∑ i : Fin k, c i * (S i).indicator 1 p.1 * realWickFun Λ (P i).sets (P i).coeff p.2) 2
        (Λ.prod Λ.poissonLaw) < ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) ∧
      eLpNorm (fun q : X × X × Measure X ↦ Du q -
        addOneDiff (fun ν ↦ ∑ i : Fin k, c i * (S i).indicator 1 q.1 *
          realWickFun Λ (P i).sets (P i).coeff ν) q.2.1 q.2.2) 2
        (Λ.prod (Λ.prod Λ.poissonLaw)) < ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) :=
    fun n ↦ dense_span_elemTensor_poissonSobolev hu_m hu_L2 hDu_L2 (by positivity)
  choose k c S P hS hpos herr1 herr2 using happrox
  let w : ℕ → X × Measure X → ℝ := fun n p ↦
    ∑ i : Fin (k n), c n i * (S n i).indicator 1 p.1 *
      realWickFun Λ (P n i).sets (P n i).coeff p.2
  have hK_ex : ∀ n : ℕ, ∃ K : Measure X → ℝ, NiceSkorokhodPair Λ (w n) K :=
    fun n ↦ niceSkorokhodPair_finsetSum (k n) (c n) (S n) (hS n) (P n) (hpos n)
  choose K hw using hK_ex
  let w_Lp : ℕ → Lp ℝ 2 (Λ.prod Λ.poissonLaw) := fun n ↦ (hsd_memLp_u (hw n).div).toLp (w n)
  let Dw : ℕ → X × X × Measure X → ℝ :=
    fun n q ↦ addOneDiff (fun ν ↦ w n (q.1, ν)) q.2.1 q.2.2
  let Dw_Lp : ℕ → Lp ℝ 2 (Λ.prod (Λ.prod Λ.poissonLaw)) :=
    fun n ↦ (hw n).memLp_Du.toLp (Dw n)
  let K_Lp : ℕ → Lp ℝ 2 Λ.poissonLaw := fun n ↦ (hw n).sobK.memLp.toLp (K n)
  have ht_w : Tendsto w_Lp atTop (𝓝 (hu_L2.toLp u)) := by
    refine tendsto_iff_dist_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_inv_two_pow_atTop
        (fun _ ↦ dist_nonneg) fun n ↦ ?_)
    rw [dist_comm]
    exact (dist_toLp_lt_of_eLpNorm_sub_lt hu_L2 (hsd_memLp_u (hw n).div) (herr1 n)).le
  have ht_Dw : Tendsto Dw_Lp atTop (𝓝 (hDu_L2.toLp Du)) := by
    refine tendsto_iff_dist_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_inv_two_pow_atTop
        (fun _ ↦ dist_nonneg) fun n ↦ ?_)
    rw [dist_comm]
    exact (dist_toLp_lt_of_eLpNorm_sub_lt hDu_L2 (hw n).memLp_Du (herr2 n)).le
  have hK_cauchy : CauchySeq K_Lp := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ : 0 < ε / 2 := half_pos hε
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp ht_w.cauchySeq (ε / 2) hδ
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp ht_Dw.cauchySeq (ε / 2) hδ
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have hm1 := hN₁ m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
    have hm2 := hN₂ m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
    have hdiff_K : ((K_Lp m - K_Lp n : Lp ℝ 2 Λ.poissonLaw) : Measure X → ℝ)
        =ᵐ[Λ.poissonLaw] fun μ ↦ K m μ - K n μ := by
      filter_upwards [Lp.coeFn_sub (K_Lp m) (K_Lp n), (hw m).sobK.memLp.coeFn_toLp,
        (hw n).sobK.memLp.coeFn_toLp] with μ h1 h2 h3
      dsimp only [K_Lp] at h1 h2 h3
      rw [h1]
      dsimp only [Pi.sub_apply]
      rw [h2, h3]
    have hdiff_w : ((w_Lp m - w_Lp n : Lp ℝ 2 (Λ.prod Λ.poissonLaw)) : X × Measure X → ℝ)
        =ᵐ[Λ.prod Λ.poissonLaw] fun p ↦ w m p - w n p := by
      filter_upwards [Lp.coeFn_sub (w_Lp m) (w_Lp n), (hsd_memLp_u (hw m).div).coeFn_toLp,
        (hsd_memLp_u (hw n).div).coeFn_toLp] with p h1 h2 h3
      dsimp only [w_Lp] at h1 h2 h3
      rw [h1]
      dsimp only [Pi.sub_apply]
      rw [h2, h3]
    have hdiff_Dw : ((Dw_Lp m - Dw_Lp n : Lp ℝ 2 (Λ.prod (Λ.prod Λ.poissonLaw))) :
          X × X × Measure X → ℝ) =ᵐ[Λ.prod (Λ.prod Λ.poissonLaw)]
        fun q ↦ addOneDiff (fun ν ↦ w m (q.1, ν) - w n (q.1, ν)) q.2.1 q.2.2 := by
      filter_upwards [Lp.coeFn_sub (Dw_Lp m) (Dw_Lp n), (hw m).memLp_Du.coeFn_toLp,
        (hw n).memLp_Du.coeFn_toLp] with q h1 h2 h3
      dsimp only [Dw_Lp, Dw] at h1 h2 h3
      rw [h1]
      dsimp only [Pi.sub_apply]
      rw [h2, h3, addOneDiff_apply, addOneDiff_apply, addOneDiff_apply]
      ring
    have hsq_le : dist (K_Lp m) (K_Lp n) ^ 2 ≤ dist (w_Lp m) (w_Lp n) ^ 2 +
        dist (Dw_Lp m) (Dw_Lp n) ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
        l2_norm_sq_eq_integral_sq hdiff_K, l2_norm_sq_eq_integral_sq hdiff_w,
        l2_norm_sq_eq_integral_sq hdiff_Dw]
      exact niceSkorokhodPair_sq_le (niceSkorokhodPair_sub (hw m) (hw n))
    have hsq_lt : dist (K_Lp m) (K_Lp n) ^ 2 < ε ^ 2 := by
      have hsum_lt : dist (w_Lp m) (w_Lp n) ^ 2 + dist (Dw_Lp m) (Dw_Lp n) ^ 2 <
          (ε / 2) ^ 2 + (ε / 2) ^ 2 := add_lt_add
        (pow_lt_pow_left₀ hm1 dist_nonneg two_ne_zero)
        (pow_lt_pow_left₀ hm2 dist_nonneg two_ne_zero)
      have hhalf : (ε / 2) ^ 2 + (ε / 2) ^ 2 ≤ ε ^ 2 := by nlinarith
      exact hsq_le.trans_lt (hsum_lt.trans_le hhalf)
    nlinarith [dist_nonneg (x := K_Lp m) (y := K_Lp n)]
  obtain ⟨K_lim_Lp, ht_K⟩ := cauchySeq_tendsto_of_complete hK_cauchy
  let K_lim : Measure X → ℝ := (Lp.aestronglyMeasurable K_lim_Lp).aemeasurable.mk K_lim_Lp
  have hK_lim_m : Measurable K_lim := (Lp.aestronglyMeasurable K_lim_Lp).aemeasurable.measurable_mk
  have hK_lim_ae : (K_lim_Lp : Measure X → ℝ) =ᵐ[Λ.poissonLaw] K_lim :=
    (Lp.aestronglyMeasurable K_lim_Lp).aemeasurable.ae_eq_mk
  have hK_lim_L2 : MemLp K_lim 2 Λ.poissonLaw := (Lp.memLp K_lim_Lp).ae_eq hK_lim_ae
  have hK_lim_toLp : hK_lim_L2.toLp K_lim = K_lim_Lp :=
    Lp.ext (hK_lim_L2.coeFn_toLp.trans hK_lim_ae.symm)
  have hdiv_lim : HasPoissonSkorokhodDiv Λ u K_lim := by
    refine hasPoissonSkorokhodDiv_iff.mpr ⟨hu_m, hu_L2, hK_lim_m, hK_lim_L2, fun G hG ↦ ?_⟩
    let G_Lp : Lp ℝ 2 Λ.poissonLaw := hG.memLp.toLp G
    let DG_Lp : Lp ℝ 2 (Λ.prod Λ.poissonLaw) :=
      hG.memLp_addOneDiff.toLp (fun p ↦ addOneDiff G p.1 p.2)
    have ht_lhs : Tendsto (fun n ↦ inner ℝ (w_Lp n) DG_Lp) atTop
        (𝓝 (inner ℝ (hu_L2.toLp u) DG_Lp)) :=
      ht_w.inner tendsto_const_nhds
    have ht_rhs : Tendsto (fun n ↦ inner ℝ (K_Lp n) G_Lp) atTop
        (𝓝 (inner ℝ K_lim_Lp G_Lp)) :=
      ht_K.inner tendsto_const_nhds
    have heq_n : ∀ n : ℕ, inner ℝ (w_Lp n) DG_Lp = inner ℝ (K_Lp n) G_Lp := fun n ↦ by
      dsimp only [w_Lp, DG_Lp, K_Lp, G_Lp]
      rw [l2_inner_eq_integral_mul (hsd_memLp_u (hw n).div).coeFn_toLp
          hG.memLp_addOneDiff.coeFn_toLp,
        l2_inner_eq_integral_mul (hw n).sobK.memLp.coeFn_toLp hG.memLp.coeFn_toLp]
      exact hsd_ibp (hw n).div hG
    have heq_lim : inner ℝ (hu_L2.toLp u) DG_Lp = inner ℝ K_lim_Lp G_Lp :=
      tendsto_nhds_unique (ht_lhs.congr fun n ↦ heq_n n) ht_rhs
    dsimp only [DG_Lp, G_Lp] at heq_lim
    rw [l2_inner_eq_integral_mul hu_L2.coeFn_toLp hG.memLp_addOneDiff.coeFn_toLp,
      l2_inner_eq_integral_mul hK_lim_ae hG.memLp.coeFn_toLp] at heq_lim
    exact heq_lim
  refine ⟨w, K, K_lim, hw, hdiv_lim, ht_w, ht_Dw, ?_⟩
  have hK_toLp_eq : (hsd_memLp_K hdiv_lim).toLp K_lim = K_lim_Lp := hK_lim_toLp
  rwa [hK_toLp_eq]

/-- **Existence of the Poisson Skorokhod divergence on `L^{1,2}(Λ × Λ.poissonLaw)`**: every
jointly measurable `u ∈ L²(Λ.prod Λ.poissonLaw)` whose add-one difference
`(x, y, μ) ↦ addOneDiff (u (x, ·)) y μ` belongs to `L²(Λ.prod (Λ.prod Λ.poissonLaw))` admits
a Skorokhod divergence `K : Measure X → ℝ`. -/
theorem hasPoissonSkorokhodDiv_of_inPoissonSobolev_param {Λ : Measure X} [SigmaFinite Λ]
    {u : X × Measure X → ℝ} (hu_m : Measurable u)
    (hu_L2 : MemLp u 2 (Λ.prod Λ.poissonLaw))
    (hDu_L2 : MemLp (fun q : X × X × Measure X ↦ addOneDiff (fun ν ↦ u (q.1, ν)) q.2.1 q.2.2) 2
      (Λ.prod (Λ.prod Λ.poissonLaw))) :
    ∃ K : Measure X → ℝ, HasPoissonSkorokhodDiv Λ u K :=
  let ⟨_, _, K_lim, _, hlim, _⟩ := exists_niceSkorokhodPair_approx hu_m hu_L2 hDu_L2
  ⟨K_lim, hlim⟩

/-- **Poisson Skorokhod isometry (relational form)**: whenever `HasPoissonSkorokhodDiv Λ u K`
holds and `(x, y, μ) ↦ addOneDiff (u (x, ·)) y μ` lies in `L²(Λ.prod (Λ.prod Λ.poissonLaw))`,
`∫ K² dP_Λ = ∫ u² d(Λ × P_Λ) + ∫ D_y u(x) D_x u(y) d(Λ × Λ × P_Λ)`. -/
theorem hasPoissonSkorokhodDiv_isometry {Λ : Measure X} [SigmaFinite Λ]
    {u : X × Measure X → ℝ} {K : Measure X → ℝ}
    (hDu_L2 : MemLp (fun q : X × X × Measure X ↦ addOneDiff (fun ν ↦ u (q.1, ν)) q.2.1 q.2.2) 2
      (Λ.prod (Λ.prod Λ.poissonLaw)))
    (hdiv : HasPoissonSkorokhodDiv Λ u K) :
    ∫ μ, K μ ^ 2 ∂Λ.poissonLaw =
      (∫ p : X × Measure X, u p ^ 2 ∂(Λ.prod Λ.poissonLaw)) +
        ∫ q : X × X × Measure X,
          addOneDiff (fun ν ↦ u (q.1, ν)) q.2.1 q.2.2 *
            addOneDiff (fun ν ↦ u (q.2.1, ν)) q.1 q.2.2
          ∂(Λ.prod (Λ.prod Λ.poissonLaw)) := by
  obtain ⟨w, K_n, K_lim, hw, hlim, ht_w, ht_Du, ht_K⟩ :=
    exists_niceSkorokhodPair_approx (hsd_meas_u hdiv) (hsd_memLp_u hdiv) hDu_L2
  have hK_ae : K =ᵐ[Λ.poissonLaw] K_lim := ae_eq_of_hasPoissonSkorokhodDiv hdiv hlim
  let Du : X × X × Measure X → ℝ :=
    fun q ↦ addOneDiff (fun ν ↦ u (q.1, ν)) q.2.1 q.2.2
  have hswap := measurePreserving_swap12 Λ
  let Du_Lp : Lp ℝ 2 (Λ.prod (Λ.prod Λ.poissonLaw)) := hDu_L2.toLp Du
  let Du_swap_Lp : Lp ℝ 2 (Λ.prod (Λ.prod Λ.poissonLaw)) :=
    (hDu_L2.comp_measurePreserving hswap).toLp (Du ∘ swap12Equiv X)
  let Dw_Lp : ℕ → Lp ℝ 2 (Λ.prod (Λ.prod Λ.poissonLaw)) := fun n ↦
    (hw n).memLp_Du.toLp (fun q : X × X × Measure X ↦ addOneDiff (fun ν ↦ w n (q.1, ν)) q.2.1 q.2.2)
  let Dw_swap_Lp : ℕ → Lp ℝ 2 (Λ.prod (Λ.prod Λ.poissonLaw)) := fun n ↦
    ((hw n).memLp_Du.comp_measurePreserving hswap).toLp
      ((fun q : X × X × Measure X ↦ addOneDiff (fun ν ↦ w n (q.1, ν)) q.2.1 q.2.2) ∘
        swap12Equiv X)
  have ht_Dw_swap : Tendsto Dw_swap_Lp atTop (𝓝 Du_swap_Lp) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hdist_eq : ∀ n : ℕ, dist (Dw_swap_Lp n) Du_swap_Lp = dist (Dw_Lp n) Du_Lp := fun n ↦ by
      have hae1 : (⇑(Dw_swap_Lp n) - ⇑Du_swap_Lp : X × X × Measure X → ℝ)
          =ᵐ[Λ.prod (Λ.prod Λ.poissonLaw)]
          ((fun q : X × X × Measure X ↦
            addOneDiff (fun ν ↦ w n (q.1, ν)) q.2.1 q.2.2 - Du q) ∘ swap12Equiv X) := by
        filter_upwards [((hw n).memLp_Du.comp_measurePreserving hswap).coeFn_toLp,
          (hDu_L2.comp_measurePreserving hswap).coeFn_toLp] with q h2 h3
        dsimp only [Dw_swap_Lp, Du_swap_Lp, Function.comp_apply, Pi.sub_apply]
        rw [h2, h3]
        rfl
      have hae2 : (⇑(Dw_Lp n) - ⇑Du_Lp : X × X × Measure X → ℝ)
          =ᵐ[Λ.prod (Λ.prod Λ.poissonLaw)]
          fun q ↦ addOneDiff (fun ν ↦ w n (q.1, ν)) q.2.1 q.2.2 - Du q := by
        filter_upwards [(hw n).memLp_Du.coeFn_toLp, hDu_L2.coeFn_toLp] with q h2 h3
        dsimp only [Dw_Lp, Du_Lp, Pi.sub_apply]
        rw [h2, h3]
      rw [Lp.dist_def, Lp.dist_def, eLpNorm_congr_ae hae1, eLpNorm_congr_ae hae2]
      congr 1
      exact eLpNorm_comp_measurePreserving
        ((hw n).memLp_Du.aestronglyMeasurable.sub hDu_L2.aestronglyMeasurable) hswap
    simp_rw [hdist_eq]
    exact tendsto_iff_dist_tendsto_zero.mp ht_Du
  have ht_lhs : Tendsto (fun n ↦ ‖(hw n).sobK.memLp.toLp (K_n n)‖ ^ 2) atTop
      (𝓝 (‖(hsd_memLp_K hlim).toLp K_lim‖ ^ 2)) :=
    ((tendsto_norm.comp ht_K).pow 2)
  have ht_rhs : Tendsto (fun n ↦ ‖(hsd_memLp_u (hw n).div).toLp (w n)‖ ^ 2 +
      inner ℝ (Dw_swap_Lp n) (Dw_Lp n)) atTop
      (𝓝 (‖(hsd_memLp_u hdiv).toLp u‖ ^ 2 + inner ℝ Du_swap_Lp Du_Lp)) :=
    ((tendsto_norm.comp ht_w).pow 2).add (ht_Dw_swap.inner ht_Du)
  have heq_n : ∀ n : ℕ, ‖(hw n).sobK.memLp.toLp (K_n n)‖ ^ 2 =
      ‖(hsd_memLp_u (hw n).div).toLp (w n)‖ ^ 2 + inner ℝ (Dw_swap_Lp n) (Dw_Lp n) := fun n ↦ by
    dsimp only [Dw_swap_Lp, Dw_Lp]
    rw [l2_norm_sq_eq_integral_sq (hw n).sobK.memLp.coeFn_toLp,
      l2_norm_sq_eq_integral_sq (hsd_memLp_u (hw n).div).coeFn_toLp,
      l2_inner_eq_integral_mul ((hw n).memLp_Du.comp_measurePreserving hswap).coeFn_toLp
        (hw n).memLp_Du.coeFn_toLp]
    exact niceSkorokhodPair_isometry (hw n)
  have heq_lim := tendsto_nhds_unique (ht_lhs.congr fun n ↦ heq_n n) ht_rhs
  have hlhs_eq : ∫ μ, K μ ^ 2 ∂Λ.poissonLaw = ‖(hsd_memLp_K hlim).toLp K_lim‖ ^ 2 := by
    rw [l2_norm_sq_eq_integral_sq (hsd_memLp_K hlim).coeFn_toLp]
    exact integral_congr_ae (hK_ae.mono fun μ hμ ↦ by dsimp only; rw [hμ])
  have hrhs_eq : ‖(hsd_memLp_u hdiv).toLp u‖ ^ 2 + inner ℝ Du_swap_Lp Du_Lp =
      (∫ p : X × Measure X, u p ^ 2 ∂(Λ.prod Λ.poissonLaw)) +
        ∫ q : X × X × Measure X,
          addOneDiff (fun ν ↦ u (q.1, ν)) q.2.1 q.2.2 *
            addOneDiff (fun ν ↦ u (q.2.1, ν)) q.1 q.2.2
          ∂(Λ.prod (Λ.prod Λ.poissonLaw)) := by
    dsimp only [Du_swap_Lp, Du_Lp]
    rw [l2_norm_sq_eq_integral_sq (hsd_memLp_u hdiv).coeFn_toLp,
      l2_inner_eq_integral_mul (hDu_L2.comp_measurePreserving hswap).coeFn_toLp
        hDu_L2.coeFn_toLp]
    rfl
  rw [hlhs_eq, heq_lim, hrhs_eq]

/-- **Poisson Skorokhod isometry**: for every jointly measurable `u ∈ L²(Λ.prod Λ.poissonLaw)`
whose add-one difference `(x, y, μ) ↦ addOneDiff (u (x, ·)) y μ` belongs to
`L²(Λ.prod (Λ.prod Λ.poissonLaw))`,
`∫ (poissonSkorokhodDiv Λ u)² dP_Λ = ∫ u² d(Λ × P_Λ) + ∫ D_y u(x) D_x u(y) d(Λ × Λ × P_Λ)`. -/
theorem poissonSkorokhodDiv_isometry {Λ : Measure X} [SigmaFinite Λ]
    {u : X × Measure X → ℝ} (hu_m : Measurable u)
    (hu_L2 : MemLp u 2 (Λ.prod Λ.poissonLaw))
    (hDu_L2 : MemLp (fun q : X × X × Measure X ↦ addOneDiff (fun ν ↦ u (q.1, ν)) q.2.1 q.2.2) 2
      (Λ.prod (Λ.prod Λ.poissonLaw))) :
    ∫ μ, poissonSkorokhodDiv Λ u μ ^ 2 ∂Λ.poissonLaw =
      (∫ p : X × Measure X, u p ^ 2 ∂(Λ.prod Λ.poissonLaw)) +
        ∫ q : X × X × Measure X,
          addOneDiff (fun ν ↦ u (q.1, ν)) q.2.1 q.2.2 *
            addOneDiff (fun ν ↦ u (q.2.1, ν)) q.1 q.2.2
          ∂(Λ.prod (Λ.prod Λ.poissonLaw)) :=
  hasPoissonSkorokhodDiv_isometry hDu_L2
    ((inPoissonDivDomain_iff.mpr
      (hasPoissonSkorokhodDiv_of_inPoissonSobolev_param hu_m hu_L2 hDu_L2)).hasPoissonSkorokhodDiv)

end Isometry

end PaperLib.ProbabilityTheory
