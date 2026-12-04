/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.BernoulliProcess.Defs

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Bernoulli Multi-Coordinate Contraction and Coordinate Removal

Multi-coordinate contraction principle and coordinate-removal monotonicity for canonical
Bernoulli processes on $\ell^2(\Lambda)$, following Bednorz–Latała (2014), Corollary 2.4:

1. **Single-coordinate multi-branch contraction** (`finset_integral_sup'_add_sum_le`): if
   $\sum_{l \in L} |q_l(u) - q_l(v)| \le |p(u) - p(v)|$ for all $u, v \in \mathbb{R}$, then
   replacing $p(x(t))\varepsilon$ by $\sum_{l \in L} q_l(x(t)) \eta_l$ in a finite maximum does
   not increase expectation.
2. **Multi-coordinate contraction** (`ennrealBernoulliSup_image_le_of_contraction` and
   `ennrealBernoulliSup_range_le_of_contraction`): for countable $\Lambda, \Gamma$ partitioned into
   fibers $\pi^{-1}(\{i\})$ with $\sum_{l \in J} |q_l(x) - q_l(y)| \le |p_i(x) - p_i(y)|$ on all
   finite fiber subsets $J$, $b_v^\infty(D) \le b_u^\infty(D)$ and $b_v(D) \le b_u(D)$ (when
   $b_u^\infty(D) < \infty$). Also includes a $1$-Lipschitz specialization.
3. **Coordinate removal** (`ennrealBernoulliSup_image_le_of_sum`, `bernoulliSup_image_le_of_sum`,
   and `ennrealBernoulliSup_restrict_le`): dropping a block of independent coordinates on
   $\iota_1 \oplus \iota_2$ (or restricting to a coordinate subset $S \subseteq \Lambda$) does not
   increase `ennrealBernoulliSup`, via conditional Jensen's inequality.
4. **Witnesses on $\ell^2(\mathbb{N})$**: private coordinate-splitting witness and sharpness
   (`not_bernoulliSup_contraction_without_lip`) when the contraction bound fails.

## Main declarations

* `PaperLib.ProbabilityTheory.rademacherSeqMeasure_map_neg`
* `PaperLib.ProbabilityTheory.finset_integral_sup'_add_sum_le`
* `PaperLib.ProbabilityTheory.ennrealBernoulliSup_image_le_of_contraction`,
  `PaperLib.ProbabilityTheory.ennrealBernoulliSup_range_le_of_contraction`,
  `PaperLib.ProbabilityTheory.bernoulliSup_image_le_of_contraction`,
  `PaperLib.ProbabilityTheory.ennrealBernoulliSup_image_le_of_oneLipschitz`
* `PaperLib.ProbabilityTheory.ennrealBernoulliSup_image_le_of_sum`,
  `PaperLib.ProbabilityTheory.ennrealBernoulliSup_range_le_of_sum`,
  `PaperLib.ProbabilityTheory.bernoulliSup_image_le_of_sum`,
  `PaperLib.ProbabilityTheory.ennrealBernoulliSup_restrict_le`
* `PaperLib.ProbabilityTheory.not_bernoulliSup_contraction_without_lip`
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Negation Invariance and Single-Coordinate Multi-Branch Contraction -/

section OneStep

open scoped Pointwise in
/-- The canonical Rademacher product measure on `RademacherSeq Γ` is invariant under negation. -/
theorem rademacherSeqMeasure_map_neg (Γ : Type*) :
    (rademacherSeqMeasure Γ).map (fun η : RademacherSeq Γ ↦ -η) = rademacherSeqMeasure Γ := by
  rw [rademacherSeqMeasure_def]
  refine Measure.eq_infinitePi (fun _ ↦ TauCeti.Probability.rademacherMeasure) fun s t mt ↦ ?_
  have hs_meas : MeasurableSet ((s : Set Γ).pi t) :=
    MeasurableSet.pi s.countable_toSet fun i _ ↦ mt i
  rw [Measure.map_apply measurable_neg hs_meas]
  have hpre : ((fun η : RademacherSeq Γ ↦ -η) ⁻¹' ((s : Set Γ).pi t)) =
      (s : Set Γ).pi (fun i ↦ -t i) := by
    ext η; simp [Set.mem_pi, Set.mem_neg]
  have hmneg : ∀ i ∈ s, MeasurableSet (-t i) := fun i _ ↦ (mt i).neg
  rw [hpre, Measure.infinitePi_pi _ hmneg]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmap := TauCeti.Probability.rademacherMeasure_map_neg
  have hpre_i : TauCeti.Probability.rademacherMeasure (-t i) =
      (TauCeti.Probability.rademacherMeasure.map (fun x : ℝ ↦ -x)) (t i) := by
    rw [Measure.map_apply measurable_neg (mt i)]
    rfl
  rw [hpre_i, hmap]

private lemma integrable_sup'_of_integrable {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} (F : Finset β) (hF : F.Nonempty) (f : β → α → ℝ)
    (hf_int : ∀ t, Integrable (f t) μ) :
    Integrable (fun ω ↦ F.sup' hF fun t ↦ f t ω) μ := by
  refine Finset.Nonempty.cons_induction (fun t ↦ hf_int t) (fun t s hts hs ih ↦ ?_) hF
  have heq : (fun ω ↦ (Finset.cons t s hts).sup' (Finset.cons_nonempty hts) fun u ↦ f u ω) =
      fun ω ↦ (f t ω + s.sup' hs (fun u ↦ f u ω) +
        |f t ω - s.sup' hs (fun u ↦ f u ω)|) / 2 := by
    ext ω
    rw [Finset.sup'_cons hs]
    rcases le_total (f t ω) (s.sup' hs fun u ↦ f u ω) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [heq]
  exact (((hf_int t).add ih).add ((hf_int t).sub ih).abs).div_const 2

private lemma integrable_finset_sup'_add_rademacher {B : Type*} (F : Finset B) (hF : F.Nonempty)
    {Γ : Type*} (L : Finset Γ) (h : B → ℝ) (c : B → Γ → ℝ) :
    Integrable (fun η : RademacherSeq Γ ↦ F.sup' hF fun t ↦ h t + ∑ l ∈ L, c t l * η l)
      (rademacherSeqMeasure Γ) := by
  have hint : ∀ t : B, Integrable (fun η : RademacherSeq Γ ↦ h t + ∑ l ∈ L, c t l * η l)
      (rademacherSeqMeasure Γ) := fun t ↦
    (integrable_const (h t)).add
      (integrable_finsetSum L fun l _ ↦ (integrable_eval_rademacherSeq Γ l).const_mul (c t l))
  exact integrable_sup'_of_integrable (α := RademacherSeq Γ) (μ := rademacherSeqMeasure Γ)
    F hF (fun (t : B) (η : RademacherSeq Γ) ↦ h t + ∑ l ∈ L, c t l * η l) hint

private lemma rademacherSeqMeasure_sum_symm_eq {B Γ : Type*} (F : Finset B) (hF : F.Nonempty)
    (L : Finset Γ) (h : B → ℝ) (c : B → Γ → ℝ) :
    (∫ η : RademacherSeq Γ, F.sup' hF (fun t ↦ h t + ∑ l ∈ L, c t l * η l)
        ∂(rademacherSeqMeasure Γ)) =
      (1 / 2 : ℝ) * ∫ η : RademacherSeq Γ,
        (F.sup' hF (fun t ↦ h t + ∑ l ∈ L, c t l * η l) +
          F.sup' hF (fun t ↦ h t - ∑ l ∈ L, c t l * η l)) ∂(rademacherSeqMeasure Γ) := by
  have hint1 := integrable_finset_sup'_add_rademacher F hF L h c
  have hint2 := integrable_finset_sup'_add_rademacher F hF L h (fun t l ↦ -c t l)
  have hneg_eq : (fun η : RademacherSeq Γ ↦ F.sup' hF fun t ↦ h t - ∑ l ∈ L, c t l * η l) =
      fun η ↦ F.sup' hF fun t ↦ h t + ∑ l ∈ L, (-c t l) * η l := by
    ext η; congr 1 with t; simp [sub_eq_add_neg, Finset.sum_neg_distrib]
  have hint2' : Integrable (fun η : RademacherSeq Γ ↦ F.sup' hF fun t ↦ h t - ∑ l ∈ L, c t l * η l)
      (rademacherSeqMeasure Γ) := hneg_eq ▸ hint2
  have hsymm :
      ∫ η : RademacherSeq Γ, F.sup' hF (fun t ↦ h t - ∑ l ∈ L, c t l * η l)
          ∂(rademacherSeqMeasure Γ) =
        ∫ η : RademacherSeq Γ, F.sup' hF (fun t ↦ h t + ∑ l ∈ L, c t l * η l)
          ∂(rademacherSeqMeasure Γ) := by
    have hmap : ∫ η : RademacherSeq Γ, F.sup' hF (fun t ↦ h t + ∑ l ∈ L, c t l * η l)
        ∂((rademacherSeqMeasure Γ).map (fun η : RademacherSeq Γ ↦ -η)) =
        ∫ η : RademacherSeq Γ, F.sup' hF (fun t ↦ h t + ∑ l ∈ L, c t l * (-η) l)
          ∂(rademacherSeqMeasure Γ) :=
      integral_map measurable_neg.aemeasurable
        (by rw [rademacherSeqMeasure_map_neg Γ]; exact hint1.aestronglyMeasurable)
    rw [rademacherSeqMeasure_map_neg Γ] at hmap
    rw [hmap]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    refine congr_arg (F.sup' hF) (funext fun t ↦ ?_)
    simp [sub_eq_add_neg, Finset.sum_neg_distrib]
  rw [integral_add hint1 hint2', hsymm]
  ring

/-- **Single-coordinate multi-branch contraction** (`\label{lem:bp-contraction-one-step}`):
for finite nonempty `F`, finite `L`, and `∑ l ∈ L, |q l u - q l v| ≤ |p u - p v|`,
`𝔼[max_{t ∈ F} (h t + ∑ l ∈ L, q l (x t) η_l)] ≤ 𝔼[max_{t ∈ F} (h t + p (x t) ε)]`. -/
theorem finset_integral_sup'_add_sum_le {B Γ : Type*} (F : Finset B) (hF : F.Nonempty)
    (L : Finset Γ) (h x : B → ℝ) (p : ℝ → ℝ) (q : Γ → ℝ → ℝ)
    (hcontr : ∀ u v : ℝ, ∑ l ∈ L, |q l u - q l v| ≤ |p u - p v|) :
    ∫ η : RademacherSeq Γ, F.sup' hF (fun t ↦ h t + ∑ l ∈ L, q l (x t) * η l)
        ∂(rademacherSeqMeasure Γ) ≤
      ∫ ε : ℝ, F.sup' hF (fun t ↦ h t + p (x t) * ε) ∂TauCeti.Probability.rademacherMeasure := by
  let lhsMax : RademacherSeq Γ → ℝ := fun η ↦
    F.sup' hF (fun t ↦ h t + ∑ l ∈ L, q l (x t) * η l) +
      F.sup' hF (fun t ↦ h t - ∑ l ∈ L, q l (x t) * η l)
  let rhsConst : ℝ :=
    F.sup' hF (fun t ↦ h t + p (x t)) + F.sup' hF (fun t ↦ h t - p (x t))
  have hrhs : ∫ ε : ℝ, F.sup' hF (fun t ↦ h t + p (x t) * ε)
      ∂TauCeti.Probability.rademacherMeasure = (1 / 2 : ℝ) * rhsConst := by
    rw [TauCeti.Probability.integral_rademacherMeasure]
    simp only [smul_eq_mul, mul_neg_one, ← sub_eq_add_neg, mul_one, rhsConst]
    ring
  rw [rademacherSeqMeasure_sum_symm_eq F hF L h (fun t l ↦ q l (x t)), hrhs]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hint_l : Integrable lhsMax (rademacherSeqMeasure Γ) := by
    refine (integrable_finset_sup'_add_rademacher F hF L h (fun t l ↦ q l (x t))).add ?_
    have hneg_eq : (fun η : RademacherSeq Γ ↦ F.sup' hF fun t ↦ h t - ∑ l ∈ L, q l (x t) * η l) =
        fun η ↦ F.sup' hF fun t ↦ h t + ∑ l ∈ L, (-q l (x t)) * η l := by
      ext η; congr 1 with t; simp [sub_eq_add_neg, Finset.sum_neg_distrib]
    exact hneg_eq ▸ integrable_finset_sup'_add_rademacher F hF L h (fun t l ↦ -q l (x t))
  have hae_le : ∀ᵐ η ∂(rademacherSeqMeasure Γ), lhsMax η ≤ rhsConst := by
    have hae_L : ∀ᵐ η ∂(rademacherSeqMeasure Γ), ∀ l ∈ L, |η l| = 1 :=
      (ae_ball_iff L.countable_toSet).mpr fun l _ ↦ ae_abs_eval_rademacherSeq_eq_one Γ l
    filter_upwards [hae_L] with η hη
    obtain ⟨s, hs, hs_sup⟩ := Finset.exists_mem_eq_sup' hF
      fun t ↦ h t + ∑ l ∈ L, q l (x t) * η l
    obtain ⟨t, ht, ht_sup⟩ := Finset.exists_mem_eq_sup' hF
      fun t ↦ h t - ∑ l ∈ L, q l (x t) * η l
    dsimp only [lhsMax]
    rw [hs_sup, ht_sup]
    have hsum_le : ∑ l ∈ L, (q l (x s) - q l (x t)) * η l ≤ |p (x s) - p (x t)| := by
      calc ∑ l ∈ L, (q l (x s) - q l (x t)) * η l
          ≤ ∑ l ∈ L, |(q l (x s) - q l (x t)) * η l| :=
            Finset.sum_le_sum fun l _ ↦ le_abs_self _
        _ = ∑ l ∈ L, |q l (x s) - q l (x t)| := Finset.sum_congr rfl fun l hl ↦ by
            rw [abs_mul, hη l hl, mul_one]
        _ ≤ |p (x s) - p (x t)| := hcontr (x s) (x t)
    have hcombine : h s + ∑ l ∈ L, q l (x s) * η l + (h t - ∑ l ∈ L, q l (x t) * η l) ≤
        h s + h t + |p (x s) - p (x t)| := by
      have hid : h s + ∑ l ∈ L, q l (x s) * η l + (h t - ∑ l ∈ L, q l (x t) * η l) =
          h s + h t + ∑ l ∈ L, (q l (x s) - q l (x t)) * η l := by
        simp only [sub_mul, Finset.sum_sub_distrib]; ring
      linarith
    rcases le_total (p (x t)) (p (x s)) with hps | hps
    · rw [abs_of_nonneg (sub_nonneg.mpr hps)] at hcombine
      have h1 : h s + p (x s) ≤ F.sup' hF fun u ↦ h u + p (x u) :=
        Finset.le_sup' (fun u ↦ h u + p (x u)) hs
      have h2 : h t - p (x t) ≤ F.sup' hF fun u ↦ h u - p (x u) :=
        Finset.le_sup' (fun u ↦ h u - p (x u)) ht
      dsimp only [rhsConst]; linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hps)] at hcombine
      have h1 : h t + p (x t) ≤ F.sup' hF fun u ↦ h u + p (x u) :=
        Finset.le_sup' (fun u ↦ h u + p (x u)) ht
      have h2 : h s - p (x s) ≤ F.sup' hF fun u ↦ h u - p (x u) :=
        Finset.le_sup' (fun u ↦ h u - p (x u)) hs
      dsimp only [rhsConst]; linarith
  calc ∫ η, lhsMax η ∂(rademacherSeqMeasure Γ)
      ≤ ∫ _ : RademacherSeq Γ, rhsConst ∂(rademacherSeqMeasure Γ) :=
        integral_mono_ae hint_l (integrable_const rhsConst) hae_le
    _ = rhsConst := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

end OneStep

/-! ### 2. Multi-Coordinate Contraction on Countable Sets -/

section MultiCoordinateContraction

private lemma finset_sup'_eval_rademacherSeq_sum_step {B Λ : Type*}
    (F : Finset B) (hF : F.Nonempty) (I : Finset Λ) {Γ : Type*} (h : B → ℝ) (J : Λ → Finset Γ)
    (hJ_disj : Pairwise fun i₁ i₂ ↦ Disjoint (J i₁) (J i₂))
    (coord : B → Λ → ℝ) (p : Λ → ℝ → ℝ) (q : Γ → ℝ → ℝ)
    (hcontr : ∀ i ∈ I, ∀ u v : ℝ, ∑ l ∈ J i, |q l u - q l v| ≤ |p i u - p i v|) :
    ∫ η : RademacherSeq Γ,
        F.sup' hF (fun t ↦ h t + ∑ i ∈ I, ∑ l ∈ J i, q l (coord t i) * η l)
        ∂(rademacherSeqMeasure Γ) ≤
      ∫ ε : RademacherSeq Λ,
        F.sup' hF (fun t ↦ h t + ∑ i ∈ I, p i (coord t i) * ε i)
        ∂(rademacherSeqMeasure Λ) := by
  classical
  induction I using Finset.induction generalizing Γ h J hJ_disj q with
  | empty =>
    simp [integral_const, probReal_univ]
  | @insert i₀ I' hi₀ ih =>
    have hdisj_i₀ : ∀ i ∈ I', Disjoint (J i₀) (J i) := fun i hi ↦
      hJ_disj (fun heq ↦ hi₀ (heq ▸ hi))
    have hJ_sub_not : ∀ i ∈ I', ∀ l ∈ J i, l ∉ J i₀ := fun i hi l hl hl0 ↦
      Finset.disjoint_left.mp (hdisj_i₀ i hi) hl0 hl
    let Γ₁ := {l : Γ // l ∈ J i₀}
    let Γ₂ := {l : Γ // l ∉ J i₀}
    let eΓ : Γ₁ ⊕ Γ₂ ≃ Γ :=
      ⟨fun x ↦ match x with | .inl a => a.1 | .inr b => b.1,
       fun l ↦ if hl : l ∈ J i₀ then .inl ⟨l, hl⟩ else .inr ⟨l, hl⟩,
       fun x ↦ by cases x with
         | inl a => simp [a.2]
         | inr b => simp [b.2],
       fun l ↦ by by_cases hl : l ∈ J i₀ <;> simp [hl]⟩
    let L₁ : Finset Γ₁ := (J i₀).attach
    let J₂ : Λ → Finset Γ₂ := fun i ↦
      if hi : i ∈ I' then (J i).attach.map
        ⟨fun l : ↥(J i) ↦ (⟨l.1, hJ_sub_not i hi l.1 l.2⟩ : Γ₂),
          by intro _ _ hab; exact Subtype.ext (congrArg (Subtype.val : Γ₂ → Γ) hab)⟩
      else ∅
    have hJ₂_disj : Pairwise fun i₁ i₂ ↦ Disjoint (J₂ i₁) (J₂ i₂) := by
      intro i₁ i₂ h12
      rw [Finset.disjoint_left]
      intro ⟨l, hl⟩ hl1 hl2
      by_cases hi1 : i₁ ∈ I'
      · by_cases hi2 : i₂ ∈ I'
        · simp only [J₂, dite_eq_left hi1, dite_eq_left hi2, Finset.mem_map] at hl1 hl2
          obtain ⟨⟨a, ha⟩, _, hab1⟩ := hl1
          obtain ⟨⟨b, hb⟩, _, hab2⟩ := hl2
          have ha' : a = l := congrArg (Subtype.val : Γ₂ → Γ) hab1
          have hb' : b = l := congrArg (Subtype.val : Γ₂ → Γ) hab2
          exact Finset.disjoint_left.mp (hJ_disj h12) ha ((ha'.trans hb'.symm) ▸ hb)
        · simp [J₂, hi2] at hl2
      · simp [J₂, hi1] at hl1
    have hmpΓ := (measurePreserving_rademacherSeq_sum Γ₁ Γ₂).comp
      (measurePreserving_rademacherSeq_comp_equiv eΓ)
    let fΓ : RademacherSeq Γ₁ × RademacherSeq Γ₂ → ℝ := fun pΓ ↦
      F.sup' hF fun t ↦
        (h t + ∑ i ∈ I', ∑ l ∈ J₂ i, q l.1 (coord t i) * pΓ.2 l) +
          ∑ l ∈ L₁, q l.1 (coord t i₀) * pΓ.1 l
    let bigL : Finset (Γ₁ ⊕ Γ₂) := L₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (I'.biUnion J₂).map ⟨Sum.inr, Sum.inr_injective⟩
    let cΓ : B → Γ₁ ⊕ Γ₂ → ℝ := fun t x ↦ match x with
      | .inl l => q l.1 (coord t i₀)
      | .inr l => ∑ i ∈ I', if l ∈ J₂ i then q l.1 (coord t i) else 0
    have hfΓ_int : Integrable fΓ ((rademacherSeqMeasure Γ₁).prod (rademacherSeqMeasure Γ₂)) := by
      have hint0 := integrable_finset_sup'_add_rademacher F hF bigL h cΓ
      have hmpS := measurePreserving_rademacherSeq_sum Γ₁ Γ₂
      let eS : RademacherSeq (Γ₁ ⊕ Γ₂) ≃ᵐ RademacherSeq Γ₁ × RademacherSeq Γ₂ :=
        MeasurableEquiv.sumPiEquivProdPi (fun _ : Γ₁ ⊕ Γ₂ ↦ ℝ)
      have heq_f : ∀ ω : RademacherSeq (Γ₁ ⊕ Γ₂),
          (F.sup' hF fun t ↦ h t + ∑ x ∈ bigL, cΓ t x * ω x) = fΓ (eS ω) := fun ω ↦ by
        dsimp only [fΓ, bigL]
        congr 1; ext t
        have hdisj_b : Disjoint (L₁.map ⟨Sum.inl, Sum.inl_injective⟩)
            ((I'.biUnion J₂).map ⟨Sum.inr, Sum.inr_injective⟩) := by
          rw [Finset.disjoint_left]; simp
        rw [Finset.sum_union hdisj_b, Finset.sum_map, Finset.sum_map,
          add_comm (∑ l ∈ L₁, _), ← add_assoc]
        congr 1
        congr 1
        change ∑ x ∈ I'.biUnion J₂, cΓ t (.inr x) * ω (.inr x) =
          ∑ i ∈ I', ∑ l ∈ J₂ i, q l.1 (coord t i) * (eS ω).2 l
        simp only [cΓ]
        have h1 : ∑ x ∈ I'.biUnion J₂,
            (∑ i ∈ I', if x ∈ J₂ i then q (↑x) (coord t i) else 0) * ω (Sum.inr x) =
            ∑ i ∈ I', ∑ x ∈ I'.biUnion J₂,
              if x ∈ J₂ i then q (↑x) (coord t i) * ω (Sum.inr x) else 0 := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs <;> ring
        rw [h1]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← Finset.sum_filter]
        have hfilt : (I'.biUnion J₂).filter (fun x ↦ x ∈ J₂ i) = J₂ i := by
          ext x; simp only [Finset.mem_filter, Finset.mem_biUnion]
          exact ⟨fun h ↦ h.2, fun hx ↦ ⟨⟨i, hi, hx⟩, hx⟩⟩
        rw [hfilt]; rfl
      have hcomp_int : Integrable (fun ω ↦ fΓ (eS ω)) (rademacherSeqMeasure (Γ₁ ⊕ Γ₂)) := by
        simpa only [← heq_f] using hint0
      exact (hmpS.integrable_comp_emb eS.measurableEmbedding).mp hcomp_int
    let eΓ' : RademacherSeq Γ → RademacherSeq Γ₁ × RademacherSeq Γ₂ :=
      fun η ↦ (fun a ↦ η (eΓ (.inl a)), fun b ↦ η (eΓ (.inr b)))
    have h_fΓ_eq : ∀ η : RademacherSeq Γ,
        (F.sup' hF fun t ↦ h t + ∑ i ∈ insert i₀ I', ∑ l ∈ J i, q l (coord t i) * η l) =
          fΓ (eΓ' η) := fun η ↦ by
      dsimp only [fΓ, eΓ']
      congr 1; ext t
      rw [Finset.sum_insert hi₀, add_comm (∑ l ∈ J i₀, _), ← add_assoc]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [J₂, dite_eq_left hi, Finset.sum_map]
        rw [← Finset.sum_attach (J i) fun l ↦ q l (coord t i) * η l]
        rfl
      · rw [← Finset.sum_attach (J i₀) fun l ↦ q l (coord t i₀) * η l]; rfl
    have hmapΓ := integral_map (μ := rademacherSeqMeasure Γ) hmpΓ.measurable.aemeasurable
      (hmpΓ.map_eq ▸ hfΓ_int.aestronglyMeasurable)
    rw [hmpΓ.map_eq] at hmapΓ
    have hLHS_swap :
        ∫ η : RademacherSeq Γ,
            F.sup' hF (fun t ↦ h t + ∑ i ∈ insert i₀ I', ∑ l ∈ J i, q l (coord t i) * η l)
            ∂(rademacherSeqMeasure Γ) =
          ∫ η₂ : RademacherSeq Γ₂, ∫ η₁ : RademacherSeq Γ₁,
            fΓ (η₁, η₂) ∂(rademacherSeqMeasure Γ₁) ∂(rademacherSeqMeasure Γ₂) := by
      have hcongr : ∫ η : RademacherSeq Γ,
          F.sup' hF (fun t ↦ h t + ∑ i ∈ insert i₀ I', ∑ l ∈ J i, q l (coord t i) * η l)
          ∂(rademacherSeqMeasure Γ) =
          ∫ η : RademacherSeq Γ, fΓ (eΓ' η) ∂(rademacherSeqMeasure Γ) :=
        integral_congr_ae (ae_of_all _ h_fΓ_eq)
      have hmapΓ' : ∫ η : RademacherSeq Γ, fΓ (eΓ' η) ∂(rademacherSeqMeasure Γ) =
          ∫ y : RademacherSeq Γ₁ × RademacherSeq Γ₂, fΓ y
            ∂((rademacherSeqMeasure Γ₁).prod (rademacherSeqMeasure Γ₂)) := by
        simpa only [eΓ', Function.comp_def] using hmapΓ.symm
      rw [hcongr, hmapΓ', integral_prod_symm _ hfΓ_int]
    -- Apply one-step contraction for each η₂
    let step1 : RademacherSeq Γ₂ → ℝ := fun η₂ ↦
      ∫ ε₀ : ℝ, F.sup' hF (fun t ↦
        (h t + ∑ i ∈ I', ∑ l ∈ J₂ i, q l.1 (coord t i) * η₂ l) + p i₀ (coord t i₀) * ε₀)
        ∂TauCeti.Probability.rademacherMeasure
    have h_inner_le : ∀ η₂ : RademacherSeq Γ₂,
        ∫ η₁ : RademacherSeq Γ₁, fΓ (η₁, η₂) ∂(rademacherSeqMeasure Γ₁) ≤ step1 η₂ :=
      fun η₂ ↦ finset_integral_sup'_add_sum_le F hF L₁
        (fun t ↦ h t + ∑ i ∈ I', ∑ l ∈ J₂ i, q l.1 (coord t i) * η₂ l)
        (fun t ↦ coord t i₀) (p i₀) (fun l u ↦ q l.1 u) fun u v ↦ by
          have hc0 := hcontr i₀ (Finset.mem_insert_self i₀ I') u v
          rwa [show ∑ l ∈ L₁, |q l.1 u - q l.1 v| = ∑ l ∈ J i₀, |q l u - q l v| from
            Finset.sum_attach (J i₀) fun l ↦ |q l u - q l v|]
    -- Split Λ as Λ₁ ⊕ Λ₂ with Λ₁ = {i // i = i₀} and Λ₂ = {i // i ≠ i₀}
    let Λ₁ := {i : Λ // i = i₀}
    let Λ₂ := {i : Λ // i ≠ i₀}
    let eΛ : Λ₁ ⊕ Λ₂ ≃ Λ :=
      ⟨fun x ↦ match x with | .inl a => a.1 | .inr b => b.1,
       fun i ↦ if hi : i = i₀ then .inl ⟨i, hi⟩ else .inr ⟨i, hi⟩,
       fun x ↦ by cases x with
         | inl a => rcases a with ⟨a, rfl⟩; simp
         | inr b => simp [b.2],
       fun i ↦ by by_cases hi : i = i₀ <;> simp [hi]⟩
    let bridge : RademacherSeq Γ₂ × RademacherSeq Λ₁ → ℝ := fun ⟨η₂, ε₁⟩ ↦
      F.sup' hF fun t ↦
        (h t + p i₀ (coord t i₀) * ε₁ ⟨i₀, rfl⟩) +
          ∑ i ∈ I', ∑ l ∈ J₂ i, q l.1 (coord t i) * η₂ l
    have hbridge_int :
        Integrable bridge ((rademacherSeqMeasure Γ₂).prod (rademacherSeqMeasure Λ₁)) := by
      let bigB : Finset (Γ₂ ⊕ Λ₁) :=
        (I'.biUnion J₂).map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr ⟨i₀, rfl⟩}
      let cB : B → Γ₂ ⊕ Λ₁ → ℝ := fun t x ↦ match x with
        | .inl l => ∑ i ∈ I', if l ∈ J₂ i then q l.1 (coord t i) else 0
        | .inr _ => p i₀ (coord t i₀)
      have hintB := integrable_finset_sup'_add_rademacher F hF bigB h cB
      have hmpB := measurePreserving_rademacherSeq_sum Γ₂ Λ₁
      let eB : RademacherSeq (Γ₂ ⊕ Λ₁) ≃ᵐ RademacherSeq Γ₂ × RademacherSeq Λ₁ :=
        MeasurableEquiv.sumPiEquivProdPi (fun _ : Γ₂ ⊕ Λ₁ ↦ ℝ)
      have hBeq : ∀ ω : RademacherSeq (Γ₂ ⊕ Λ₁),
          (F.sup' hF fun t ↦ h t + ∑ x ∈ bigB, cB t x * ω x) = bridge (eB ω) := fun ω ↦ by
        dsimp only [bridge, bigB]
        congr 1; ext t
        have hdisjB : Disjoint ((I'.biUnion J₂).map ⟨Sum.inl, Sum.inl_injective⟩)
            ({Sum.inr ⟨i₀, rfl⟩} : Finset (Γ₂ ⊕ Λ₁)) := by
          rw [Finset.disjoint_left]; simp
        rw [Finset.sum_union hdisjB, Finset.sum_map, Finset.sum_singleton]
        change h t + (∑ x ∈ I'.biUnion J₂, cB t (.inl x) * ω (.inl x) +
          cB t (.inr ⟨i₀, rfl⟩) * ω (.inr ⟨i₀, rfl⟩)) = _
        have hsumB : ∑ x ∈ I'.biUnion J₂, cB t (.inl x) * ω (.inl x) =
            ∑ i ∈ I', ∑ l ∈ J₂ i, q l.1 (coord t i) * ω (.inl l) := by
          simp_rw [cB]
          have h1 : ∑ x ∈ I'.biUnion J₂,
              (∑ i ∈ I', if x ∈ J₂ i then q (↑x) (coord t i) else 0) * ω (.inl x) =
              ∑ i ∈ I', ∑ x ∈ I'.biUnion J₂,
                if x ∈ J₂ i then q (↑x) (coord t i) * ω (.inl x) else 0 := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
            split_ifs <;> ring
          rw [h1]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [← Finset.sum_filter]
          have hfilt : (I'.biUnion J₂).filter (fun x ↦ x ∈ J₂ i) = J₂ i := by
            ext x; simp only [Finset.mem_filter, Finset.mem_biUnion]
            exact ⟨fun h ↦ h.2, fun hx ↦ ⟨⟨i, hi, hx⟩, hx⟩⟩
          rw [hfilt]
        have heB1 : ∀ x : Γ₂, (eB ω).1 x = ω (.inl x) := fun _ ↦ rfl
        have heB2 : ∀ y : Λ₁, (eB ω).2 y = ω (.inr y) := fun _ ↦ rfl
        simp_rw [hsumB, heB1, heB2]
        dsimp only [cB]
        ring
      have hcomp_int : Integrable (fun ω ↦ bridge (eB ω)) (rademacherSeqMeasure (Γ₂ ⊕ Λ₁)) := by
        simpa only [← hBeq] using hintB
      exact (hmpB.integrable_comp_emb eB.measurableEmbedding).mp hcomp_int
    have hstep1_eq : ∀ η₂ : RademacherSeq Γ₂, step1 η₂ =
        ∫ ε₁ : RademacherSeq Λ₁, bridge (η₂, ε₁) ∂(rademacherSeqMeasure Λ₁) := fun η₂ ↦ by
      have hmarg : (rademacherSeqMeasure Λ₁).map (fun ε₁ : RademacherSeq Λ₁ ↦ ε₁ ⟨i₀, rfl⟩) =
          TauCeti.Probability.rademacherMeasure :=
        measure_map_eval_rademacherSeq Λ₁ ⟨i₀, rfl⟩
      have hcont : Continuous (fun ε₀ : ℝ ↦ F.sup' hF fun t ↦
          (h t + ∑ i ∈ I', ∑ l ∈ J₂ i, q l.1 (coord t i) * η₂ l) +
            p i₀ (coord t i₀) * ε₀) :=
        Continuous.finset_sup'_apply hF fun t _ ↦
          continuous_const.add (continuous_const.mul continuous_id)
      have hmap := integral_map (μ := rademacherSeqMeasure Λ₁)
        (measurable_pi_apply (⟨i₀, rfl⟩ : Λ₁)).aemeasurable hcont.aestronglyMeasurable
      rw [hmarg] at hmap
      dsimp only [step1]
      rw [hmap]
      refine integral_congr_ae (ae_of_all _ fun ε₁ ↦ ?_)
      dsimp only [bridge]
      congr 1; ext t; ring
    have hstep1_int : Integrable step1 (rademacherSeqMeasure Γ₂) :=
      hbridge_int.integral_prod_left.congr (ae_of_all _ fun η₂ ↦ (hstep1_eq η₂).symm)
    have hle1 :
        ∫ η : RademacherSeq Γ,
            F.sup' hF (fun t ↦ h t + ∑ i ∈ insert i₀ I', ∑ l ∈ J i, q l (coord t i) * η l)
            ∂(rademacherSeqMeasure Γ) ≤
          ∫ ε₁ : RademacherSeq Λ₁, ∫ η₂ : RademacherSeq Γ₂, bridge (η₂, ε₁)
            ∂(rademacherSeqMeasure Γ₂) ∂(rademacherSeqMeasure Λ₁) := by
      rw [hLHS_swap]
      calc ∫ η₂, ∫ η₁, fΓ (η₁, η₂) ∂(rademacherSeqMeasure Γ₁) ∂(rademacherSeqMeasure Γ₂)
          ≤ ∫ η₂, step1 η₂ ∂(rademacherSeqMeasure Γ₂) :=
            integral_mono hfΓ_int.swap.integral_prod_left hstep1_int h_inner_le
        _ = ∫ η₂, ∫ ε₁, bridge (η₂, ε₁) ∂(rademacherSeqMeasure Λ₁) ∂(rademacherSeqMeasure Γ₂) :=
            integral_congr_ae (ae_of_all _ hstep1_eq)
        _ = ∫ ε₁, ∫ η₂, bridge (η₂, ε₁) ∂(rademacherSeqMeasure Γ₂) ∂(rademacherSeqMeasure Λ₁) :=
            integral_integral_swap hbridge_int
    have hcontr' : ∀ i ∈ I', ∀ u v : ℝ, ∑ l ∈ J₂ i, |q l.1 u - q l.1 v| ≤ |p i u - p i v| := by
      intro i hi u v
      have hci := hcontr i (Finset.mem_insert_of_mem hi) u v
      refine le_trans (le_of_eq ?_) hci
      simp only [J₂, dite_eq_left hi, Finset.sum_map]
      change ∑ x ∈ (J i).attach, |q x.1 u - q x.1 v| = ∑ l ∈ J i, |q l u - q l v|
      exact Finset.sum_attach (J i) fun l ↦ |q l u - q l v|
    have h_ih_each : ∀ ε₁ : RademacherSeq Λ₁,
        ∫ η₂ : RademacherSeq Γ₂, bridge (η₂, ε₁) ∂(rademacherSeqMeasure Γ₂) ≤
          ∫ ε : RademacherSeq Λ,
            F.sup' hF (fun t ↦ (h t + p i₀ (coord t i₀) * ε₁ ⟨i₀, rfl⟩) +
              ∑ i ∈ I', p i (coord t i) * ε i)
            ∂(rademacherSeqMeasure Λ) := fun ε₁ ↦
      ih (fun t ↦ h t + p i₀ (coord t i₀) * ε₁ ⟨i₀, rfl⟩) J₂ hJ₂_disj (fun l u ↦ q l.1 u) hcontr'
    let I₂ : Finset Λ₂ := I'.attach.map
      ⟨fun i : ↥I' ↦ (⟨i.1, fun heq ↦ hi₀ (heq ▸ i.2)⟩ : Λ₂),
        by intro _ _ hab; exact Subtype.ext (congrArg (Subtype.val : Λ₂ → Λ) hab)⟩
    let bridge2 : RademacherSeq Λ₁ × RademacherSeq Λ₂ → ℝ := fun ⟨ε₁, ε₂⟩ ↦
      F.sup' hF fun t ↦
        (h t + p i₀ (coord t i₀) * ε₁ ⟨i₀, rfl⟩) +
          ∑ j ∈ I₂, p j.1 (coord t j.1) * ε₂ j
    have hbridge2_int :
        Integrable bridge2 ((rademacherSeqMeasure Λ₁).prod (rademacherSeqMeasure Λ₂)) := by
      let bigR : Finset (Λ₁ ⊕ Λ₂) := {Sum.inl ⟨i₀, rfl⟩} ∪ I₂.map ⟨Sum.inr, Sum.inr_injective⟩
      let cR : B → Λ₁ ⊕ Λ₂ → ℝ := fun t x ↦ match x with
        | .inl _ => p i₀ (coord t i₀)
        | .inr j => p j.1 (coord t j.1)
      have hintR := integrable_finset_sup'_add_rademacher F hF bigR h cR
      have hmpR := measurePreserving_rademacherSeq_sum Λ₁ Λ₂
      let eR : RademacherSeq (Λ₁ ⊕ Λ₂) ≃ᵐ RademacherSeq Λ₁ × RademacherSeq Λ₂ :=
        MeasurableEquiv.sumPiEquivProdPi (fun _ : Λ₁ ⊕ Λ₂ ↦ ℝ)
      have hReq : ∀ ω : RademacherSeq (Λ₁ ⊕ Λ₂),
          (F.sup' hF fun t ↦ h t + ∑ x ∈ bigR, cR t x * ω x) = bridge2 (eR ω) := fun ω ↦ by
        dsimp only [bridge2, bigR]
        congr 1; ext t
        have hdisjR : Disjoint ({Sum.inl ⟨i₀, rfl⟩} : Finset (Λ₁ ⊕ Λ₂))
            (I₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
          rw [Finset.disjoint_left]; simp
        rw [Finset.sum_union hdisjR, Finset.sum_singleton, Finset.sum_map, ← add_assoc]
        rfl
      have hcomp_int : Integrable (fun ω ↦ bridge2 (eR ω)) (rademacherSeqMeasure (Λ₁ ⊕ Λ₂)) := by
        simpa only [← hReq] using hintR
      exact (hmpR.integrable_comp_emb eR.measurableEmbedding).mp hcomp_int
    have h_each_eq : ∀ ε₁ : RademacherSeq Λ₁,
        (∫ ε : RademacherSeq Λ,
          F.sup' hF (fun t ↦ (h t + p i₀ (coord t i₀) * ε₁ ⟨i₀, rfl⟩) +
            ∑ i ∈ I', p i (coord t i) * ε i) ∂(rademacherSeqMeasure Λ)) =
          ∫ ε₂ : RademacherSeq Λ₂, bridge2 (ε₁, ε₂) ∂(rademacherSeqMeasure Λ₂) := fun ε₁ ↦ by
      have hmpΛ := (measurePreserving_rademacherSeq_sum Λ₁ Λ₂).comp
        (measurePreserving_rademacherSeq_comp_equiv eΛ)
      have hmp_snd : MeasurePreserving (fun ε : RademacherSeq Λ ↦ fun j : Λ₂ ↦ ε j.1)
          (rademacherSeqMeasure Λ) (rademacherSeqMeasure Λ₂) := measurePreserving_snd.comp hmpΛ
      have hcont2 : Integrable (fun ε₂ : RademacherSeq Λ₂ ↦ bridge2 (ε₁, ε₂))
          (rademacherSeqMeasure Λ₂) :=
        integrable_finset_sup'_add_rademacher F hF I₂
          (fun t ↦ h t + p i₀ (coord t i₀) * ε₁ ⟨i₀, rfl⟩) (fun t j ↦ p j.1 (coord t j.1))
      have hmap2 := integral_map (μ := rademacherSeqMeasure Λ) hmp_snd.measurable.aemeasurable
        (hmp_snd.map_eq ▸ hcont2.aestronglyMeasurable)
      rw [hmp_snd.map_eq] at hmap2
      rw [hmap2]
      refine integral_congr_ae (ae_of_all _ fun ε ↦ ?_)
      dsimp only [bridge2]
      congr 1; ext t; congr 1
      simp only [I₂, Finset.sum_map]
      exact (Finset.sum_attach I' fun i ↦ p i (coord t i) * ε i).symm
    have hRHS_split :
        (∫ ε₁ : RademacherSeq Λ₁, ∫ ε : RademacherSeq Λ,
            F.sup' hF (fun t ↦ (h t + p i₀ (coord t i₀) * ε₁ ⟨i₀, rfl⟩) +
              ∑ i ∈ I', p i (coord t i) * ε i) ∂(rademacherSeqMeasure Λ)
            ∂(rademacherSeqMeasure Λ₁)) =
          ∫ ε : RademacherSeq Λ,
            F.sup' hF (fun t ↦ h t + ∑ i ∈ insert i₀ I', p i (coord t i) * ε i)
            ∂(rademacherSeqMeasure Λ) := by
      have hmpΛ := (measurePreserving_rademacherSeq_sum Λ₁ Λ₂).comp
        (measurePreserving_rademacherSeq_comp_equiv eΛ)
      have hmapΛ := integral_map (μ := rademacherSeqMeasure Λ) hmpΛ.measurable.aemeasurable
        (hmpΛ.map_eq ▸ hbridge2_int.aestronglyMeasurable)
      rw [hmpΛ.map_eq] at hmapΛ
      simp_rw [h_each_eq]
      rw [← integral_prod _ hbridge2_int, hmapΛ]
      refine integral_congr_ae (ae_of_all _ fun ε ↦ ?_)
      dsimp only [bridge2, Function.comp_apply]
      congr 1; ext t
      rw [Finset.sum_insert hi₀, ← add_assoc]
      congr 1
      simp only [I₂, Finset.sum_map]
      change ∑ x ∈ I'.attach, p x.1 (coord t x.1) * ε x.1 = ∑ i ∈ I', p i (coord t i) * ε i
      exact Finset.sum_attach I' fun i ↦ p i (coord t i) * ε i
    have h_int_outer_L : Integrable
        (fun ε₁ : RademacherSeq Λ₁ ↦ ∫ η₂ : RademacherSeq Γ₂, bridge (η₂, ε₁)
          ∂(rademacherSeqMeasure Γ₂)) (rademacherSeqMeasure Λ₁) :=
      hbridge_int.integral_prod_right
    have h_int_outer_R : Integrable
        (fun ε₁ : RademacherSeq Λ₁ ↦ ∫ ε : RademacherSeq Λ,
          F.sup' hF (fun t ↦ (h t + p i₀ (coord t i₀) * ε₁ ⟨i₀, rfl⟩) +
            ∑ i ∈ I', p i (coord t i) * ε i) ∂(rademacherSeqMeasure Λ))
        (rademacherSeqMeasure Λ₁) := by
      simp_rw [h_each_eq]
      exact hbridge2_int.integral_prod_left
    exact hle1.trans ((integral_mono h_int_outer_L h_int_outer_R h_ih_each).trans_eq hRHS_split)

private lemma abs_finset_sup'_sub_finset_sup'_le {B : Type*} (F : Finset B) (hF : F.Nonempty)
    (a b : B → ℝ) :
    |F.sup' hF a - F.sup' hF b| ≤ ∑ t ∈ F, |a t - b t| := by
  have h1 : F.sup' hF a - F.sup' hF b ≤ ∑ t ∈ F, |a t - b t| := by
    obtain ⟨t₀, ht₀, hsup⟩ := Finset.exists_mem_eq_sup' hF a
    rw [hsup]
    have htb : b t₀ ≤ F.sup' hF b := Finset.le_sup' b ht₀
    have hab : a t₀ - b t₀ ≤ ∑ t ∈ F, |a t - b t| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun t ↦ |a t - b t|)
        (fun _ _ ↦ abs_nonneg _) ht₀)
    linarith
  have h2 : F.sup' hF b - F.sup' hF a ≤ ∑ t ∈ F, |a t - b t| := by
    obtain ⟨t₀, ht₀, hsup⟩ := Finset.exists_mem_eq_sup' hF b
    rw [hsup]
    have hta : a t₀ ≤ F.sup' hF a := Finset.le_sup' a ht₀
    have hab : b t₀ - a t₀ ≤ ∑ t ∈ F, |a t - b t| := by
      have hc : b t₀ - a t₀ ≤ |a t₀ - b t₀| := by
        rw [abs_sub_comm]; exact le_abs_self _
      exact hc.trans (Finset.single_le_sum (f := fun t ↦ |a t - b t|)
        (fun _ _ ↦ abs_nonneg _) ht₀)
    linarith
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

private lemma tendsto_integral_finset_sup'_exhaustion {B ι : Type*} [Countable ι]
    (F : Finset B) (hF : F.Nonempty) (z : B → lp (fun _ : ι ↦ ℝ) 2)
    (E : ℕ → Finset ι) (hE_mono : Monotone E) (hE_cov : ⋃ n, (E n : Set ι) = Set.univ) :
    Tendsto (fun n ↦ ∫ ω : RademacherSeq ι, F.sup' hF (fun t ↦ ∑ i ∈ E n, z t i * ω i)
        ∂(rademacherSeqMeasure ι)) atTop
      (𝓝 (∫ ω : RademacherSeq ι, F.sup' hF (fun t ↦ bernoulliRV (z t) ω)
        ∂(rademacherSeqMeasure ι))) := by
  let μ := rademacherSeqMeasure ι
  have hS_meas : ∀ t : B, ∀ n, Measurable (fun ω : RademacherSeq ι ↦ ∑ i ∈ E n, z t i * ω i) :=
    fun t n ↦ Finset.measurable_sum (E n) fun i _ ↦
      (measurable_const_mul (z t i)).comp (measurable_pi_apply i)
  have h_l1_err : ∀ t : B, Tendsto (fun n ↦
      ∫ ω, |bernoulliRV (z t) ω - ∑ i ∈ E n, z t i * ω i| ∂μ) atTop (𝓝 0) := by
    intro t
    have hL2 : Tendsto (fun n ↦
        ∫ ω, (bernoulliRV (z t) ω - ∑ i ∈ E n, z t i * ω i) ^ 2 ∂μ) atTop (𝓝 0) := by
      have hL2_eq : ∀ n, ∫ ω, (bernoulliRV (z t) ω - ∑ i ∈ E n, z t i * ω i) ^ 2 ∂μ =
          ‖z t‖ ^ 2 - ∑ i ∈ E n, z t i ^ 2 :=
        fun n ↦ integral_sq_bernoulliRV_sub_sum (z t) (E n)
      simp_rw [hL2_eq]
      have hsumm : Summable fun i ↦ z t i ^ 2 := by
        simpa [Real.rpow_two] using (lp.memℓp (z t)).summable (by norm_num)
      have htsum : ∑' i, z t i ^ 2 = ‖z t‖ ^ 2 := by
        simpa [Real.rpow_two] using (lp.norm_rpow_eq_tsum (by norm_num) (z t)).symm
      have htend_fin : Tendsto E atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro s
        have hex : ∃ N, s ⊆ E N := by
          classical
          induction s using Finset.induction with
          | empty => exact ⟨0, Finset.empty_subset _⟩
          | @insert a s' _ ih =>
            obtain ⟨N₁, hN₁⟩ := ih
            have ha : a ∈ ⋃ n, (E n : Set ι) := hE_cov ▸ Set.mem_univ a
            obtain ⟨N₂, hN₂⟩ := Set.mem_iUnion.mp ha
            exact ⟨max N₁ N₂, Finset.insert_subset_iff.mpr
              ⟨hE_mono (le_max_right N₁ N₂) hN₂, hN₁.trans (hE_mono (le_max_left N₁ N₂))⟩⟩
        obtain ⟨N, hN⟩ := hex
        exact ⟨N, fun n hn ↦ hN.trans (hE_mono hn)⟩
      have hlim : Tendsto (fun n ↦ ∑ i ∈ E n, z t i ^ 2) atTop (𝓝 (‖z t‖ ^ 2)) := by
        rw [← htsum]; exact hsumm.hasSum.comp htend_fin
      convert (tendsto_const_nhds (x := ‖z t‖ ^ 2)).sub hlim using 1
      rw [sub_self]
    have hle_L2 : ∀ n, ∫ ω, |bernoulliRV (z t) ω - ∑ i ∈ E n, z t i * ω i| ∂μ ≤
        Real.sqrt (∫ ω, (bernoulliRV (z t) ω - ∑ i ∈ E n, z t i * ω i) ^ 2 ∂μ) := by
      intro n
      let f : RademacherSeq ι → ℝ := fun ω ↦ bernoulliRV (z t) ω - ∑ i ∈ E n, z t i * ω i
      have hf_int : Integrable f μ := (integrable_bernoulliRV (z t)).sub
        (integrable_finsetSum (E n) fun i _ ↦ (integrable_eval_rademacherSeq ι i).const_mul (z t i))
      have hS_sq : Integrable (fun ω ↦ (∑ i ∈ E n, z t i * ω i) ^ 2) μ := by
        refine Integrable.mono' (integrable_const ((∑ i ∈ E n, |z t i|) ^ 2))
          ((hS_meas t n).pow_const 2).aestronglyMeasurable ?_
        have hae : ∀ᵐ ω ∂μ, ∀ i ∈ E n, |ω i| = 1 :=
          (ae_ball_iff (E n).countable_toSet).mpr fun i _ ↦ ae_abs_eval_rademacherSeq_eq_one ι i
        filter_upwards [hae] with ω hω
        rw [Real.norm_eq_abs, abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) 2
        exact Finset.sum_congr rfl fun i hi ↦ by rw [abs_mul, hω i hi, mul_one]
      have hS_mem : MemLp (fun ω ↦ ∑ i ∈ E n, z t i * ω i) 2 μ :=
        (memLp_two_iff_integrable_sq (hS_meas t n).aestronglyMeasurable).mpr hS_sq
      have hf_mem : MemLp f 2 μ := (memLp_two_bernoulliRV (z t)).sub hS_mem
      have hf_sq : Integrable (fun ω ↦ f ω ^ 2) μ := hf_mem.integrable_sq
      let a : ℝ := ∫ ω, |f ω| ∂μ
      have hquad : 0 ≤ ∫ ω, (|f ω| - a) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hint_mid : Integrable (fun ω ↦ 2 * a * |f ω|) μ := hf_int.abs.const_mul (2 * a)
      have hint_sub : Integrable (fun ω ↦ f ω ^ 2 - 2 * a * |f ω|) μ := hf_sq.sub hint_mid
      have hsplit : (∫ ω, (|f ω| - a) ^ 2 ∂μ) =
          ∫ ω, f ω ^ 2 ∂μ - 2 * a * a + a ^ 2 := by
        have hexp : (fun ω ↦ (|f ω| - a) ^ 2) = fun ω ↦ (f ω ^ 2 - 2 * a * |f ω|) + a ^ 2 := by
          ext ω; rw [sub_sq, sq_abs]; ring
        rw [hexp, integral_add hint_sub (integrable_const (a ^ 2)),
          integral_sub hf_sq hint_mid, integral_const_mul, integral_const,
          probReal_univ, smul_eq_mul, one_mul]
      rw [hsplit] at hquad
      have ha_sq : a ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by linarith
      exact Real.le_sqrt_of_sq_le ha_sq
    have hsqrt_lim : Tendsto (fun n ↦
        Real.sqrt (∫ ω, (bernoulliRV (z t) ω - ∑ i ∈ E n, z t i * ω i) ^ 2 ∂μ)) atTop (𝓝 0) := by
      have hc := (Real.continuous_sqrt.tendsto 0).comp hL2
      rw [Real.sqrt_zero] at hc
      exact hc
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hle_L2 hsqrt_lim
  have hsum_lim : Tendsto (fun n ↦ ∑ t ∈ F,
      ∫ ω, |bernoulliRV (z t) ω - ∑ i ∈ E n, z t i * ω i| ∂μ) atTop (𝓝 0) := by
    classical
    clear hF
    induction F using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa only [zero_add] using (h_l1_err a).add ih
  rw [Metric.tendsto_atTop] at hsum_lim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hsum_lim ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hN' := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ abs_nonneg _)] at hN'
  let X1 : RademacherSeq ι → ℝ := fun ω ↦ F.sup' hF fun t ↦ ∑ i ∈ E n, z t i * ω i
  let X2 : RademacherSeq ι → ℝ := fun ω ↦ F.sup' hF fun t ↦ bernoulliRV (z t) ω
  have hX1_int : Integrable X1 μ := by
    simpa only [zero_add] using
      integrable_finset_sup'_add_rademacher F hF (E n) (fun _ ↦ 0) (fun t i ↦ z t i)
  have hX2_int : Integrable X2 μ :=
    integrable_sup'_of_integrable F hF (fun t ω ↦ bernoulliRV (z t) ω)
      fun t ↦ integrable_bernoulliRV (z t)
  have hint_diff :
      Integrable (fun ω ↦ ∑ t ∈ F, |∑ i ∈ E n, z t i * ω i - bernoulliRV (z t) ω|) μ :=
    integrable_finsetSum F fun t _ ↦ by
      have hmS : Integrable (fun ω ↦ ∑ i ∈ E n, z t i * ω i) μ :=
        integrable_finsetSum (E n) fun i _ ↦ (integrable_eval_rademacherSeq ι i).const_mul (z t i)
      exact (hmS.sub (integrable_bernoulliRV (z t))).abs
  have hdist_le : dist (∫ ω, X1 ω ∂μ) (∫ ω, X2 ω ∂μ) ≤
      ∑ t ∈ F, ∫ ω, |bernoulliRV (z t) ω - ∑ i ∈ E n, z t i * ω i| ∂μ := by
    rw [Real.dist_eq, ← integral_sub hX1_int hX2_int]
    calc |∫ ω, (X1 ω - X2 ω) ∂μ|
        ≤ ∫ ω, |X1 ω - X2 ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, ∑ t ∈ F, |∑ i ∈ E n, z t i * ω i - bernoulliRV (z t) ω| ∂μ := by
          refine integral_mono (hX1_int.sub hX2_int).abs hint_diff fun ω ↦ ?_
          exact abs_finset_sup'_sub_finset_sup'_le F hF _ _
      _ = ∑ t ∈ F, ∫ ω, |∑ i ∈ E n, z t i * ω i - bernoulliRV (z t) ω| ∂μ := by
          refine integral_finsetSum F fun t _ ↦ ?_
          have hmS : Integrable (fun ω ↦ ∑ i ∈ E n, z t i * ω i) μ :=
            integrable_finsetSum (E n) fun i _ ↦
              (integrable_eval_rademacherSeq ι i).const_mul (z t i)
          exact (hmS.sub (integrable_bernoulliRV (z t))).abs
      _ = ∑ t ∈ F, ∫ ω, |bernoulliRV (z t) ω - ∑ i ∈ E n, z t i * ω i| ∂μ := by
          refine Finset.sum_congr rfl fun t _ ↦ integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          exact abs_sub_comm _ _
  exact lt_of_le_of_lt hdist_le hN'

/-- **Multi-coordinate contraction (`ennrealBernoulliSup` over a set `D`)**
(`\label{thm:bp-contraction}`): if `u : B → ℓ²(Λ)` and `v : B → ℓ²(Γ)` decompose along a map
`coord : B → Λ → ℝ` and a fiber map `proj : Γ → Λ` via `u t i = p i (coord t i)`,
`v t l = q l (coord t (proj l))`, and `∑ l ∈ J, |q l x - q l y| ≤ |p i x - p i y|` on every finite
subset `J` of the fiber `proj⁻¹({i})`, then
`ennrealBernoulliSup (v '' D) ≤ ennrealBernoulliSup (u '' D)`. -/
theorem ennrealBernoulliSup_image_le_of_contraction {Λ Γ B : Type*} [Countable Λ] [Countable Γ]
    (proj : Γ → Λ) (coord : B → Λ → ℝ) (p : Λ → ℝ → ℝ) (q : Γ → ℝ → ℝ)
    (u : B → lp (fun _ : Λ ↦ ℝ) 2) (v : B → lp (fun _ : Γ ↦ ℝ) 2)
    (hu : ∀ t i, u t i = p i (coord t i))
    (hv : ∀ t l, v t l = q l (coord t (proj l)))
    (hcontr : ∀ i : Λ, ∀ J : Finset Γ, (∀ l ∈ J, proj l = i) →
      ∀ x y : ℝ, ∑ l ∈ J, |q l x - q l y| ≤ |p i x - p i y|)
    (D : Set B) :
    ennrealBernoulliSup (v '' D) ≤ ennrealBernoulliSup (u '' D) := by
  classical
  refine ennrealBernoulliSup_le_iff.mpr fun G hGv ↦ ?_
  by_cases hG : G.Nonempty
  · have hex_F : ∃ F : Finset B, (F : Set B) ⊆ D ∧ G ⊆ F.image v := by
      have h_each : ∀ g ∈ G, ∃ t : B, t ∈ D ∧ v t = g :=
        fun g hg ↦ hGv (Finset.mem_coe.mpr hg)
      choose f hf using fun g : {g // g ∈ G} ↦ h_each g.1 g.2
      refine ⟨G.attach.image f, fun t ht ↦ ?_, fun g hg ↦ ?_⟩
      · obtain ⟨⟨g', hg'⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
        exact (hf ⟨g', hg'⟩).1
      · exact Finset.mem_image.mpr
          ⟨f ⟨g, hg⟩, Finset.mem_image_of_mem f (Finset.mem_attach G ⟨g, hg⟩), (hf ⟨g, hg⟩).2⟩
    obtain ⟨F, hFD, hGF⟩ := hex_F
    have hF : F.Nonempty := by
      obtain ⟨g₀, hg₀⟩ := hG
      obtain ⟨t₀, ht₀, _⟩ := Finset.mem_image.mp (hGF hg₀)
      exact ⟨t₀, ht₀⟩
    have hfin_mono : finsetBernoulliSup G ≤ finsetBernoulliSup (F.image v) :=
      finsetBernoulliSup_mono hGF
    have hFu : ((F.image u : Finset (lp (fun _ : Λ ↦ ℝ) 2)) :
        Set (lp (fun _ : Λ ↦ ℝ) 2)) ⊆ u '' D := by
      intro x hx
      obtain ⟨t, htF, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact ⟨t, hFD htF, rfl⟩
    refine (ENNReal.ofReal_le_ofReal hfin_mono).trans ?_
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (finsetBernoulliSup_le_ennrealBernoulliSup hFu)
    have hv_eq : finsetBernoulliSup (F.image v) =
        ∫ η : RademacherSeq Γ, F.sup' hF (fun t ↦ bernoulliRV (v t) η)
          ∂(rademacherSeqMeasure Γ) := by
      rw [finsetBernoulliSup_def, dite_eq_left (hF.image v)]
      refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
      exact Finset.sup'_image (hF.image v) fun w ↦ bernoulliRV w η
    have hu_eq : finsetBernoulliSup (F.image u) =
        ∫ ε : RademacherSeq Λ, F.sup' hF (fun t ↦ bernoulliRV (u t) ε)
          ∂(rademacherSeqMeasure Λ) := by
      rw [finsetBernoulliSup_def, dite_eq_left (hF.image u)]
      refine integral_congr_ae (ae_of_all _ fun ε ↦ ?_)
      exact Finset.sup'_image (hF.image u) fun w ↦ bernoulliRV w ε
    rw [hv_eq, hu_eq]
    let I : ℕ → Finset Λ := fun n ↦
      canonicalExhaustion Λ n ∪ (canonicalExhaustion Γ n).image proj
    have hI_mono : Monotone I := fun m n hmn ↦
      Finset.union_subset_union (canonicalExhaustion_mono Λ hmn)
        (Finset.image_subset_image (canonicalExhaustion_mono Γ hmn))
    have hI_cov : ⋃ n, (I n : Set Λ) = Set.univ := by
      ext i; simp only [I, Finset.coe_union, Set.mem_iUnion, Set.mem_union, Finset.mem_coe,
        Set.mem_univ, iff_true]
      have hi : i ∈ ⋃ n, (canonicalExhaustion Λ n : Set Λ) :=
        (iUnion_canonicalExhaustion Λ).symm ▸ Set.mem_univ i
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hi
      exact ⟨n, Or.inl hn⟩
    let J : ℕ → Λ → Finset Γ := fun n i ↦
      (canonicalExhaustion Γ n).filter fun l ↦ proj l = i
    have hJ_disj : ∀ n, Pairwise fun i₁ i₂ ↦ Disjoint (J n i₁) (J n i₂) := fun n i₁ i₂ h12 ↦ by
      dsimp only
      rw [Finset.disjoint_left]
      intro l hl1 hl2
      exact h12 (((Finset.mem_filter.mp hl1).2.symm).trans (Finset.mem_filter.mp hl2).2)
    have hstep_n : ∀ n : ℕ,
        (∫ η : RademacherSeq Γ,
          F.sup' hF (fun t ↦ ∑ l ∈ canonicalExhaustion Γ n, v t l * η l)
          ∂(rademacherSeqMeasure Γ)) ≤
          ∫ ε : RademacherSeq Λ,
            F.sup' hF (fun t ↦ ∑ i ∈ I n, u t i * ε i)
            ∂(rademacherSeqMeasure Λ) := fun n ↦ by
      have hLHS_rewrite :
          (fun η : RademacherSeq Γ ↦
            F.sup' hF fun t ↦ ∑ l ∈ canonicalExhaustion Γ n, v t l * η l) =
            fun η ↦ F.sup' hF fun t ↦ (0 : ℝ) +
              ∑ i ∈ I n, ∑ l ∈ J n i, q l (coord t i) * η l := by
        ext η; congr 1; ext t; rw [zero_add]
        have hfib := Finset.sum_fiberwise_of_maps_to (s := canonicalExhaustion Γ n) (t := I n)
          (g := proj) (fun l hl ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem proj hl))
          (fun l ↦ v t l * η l)
        rw [← hfib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l hl ↦ ?_
        have hproj : proj l = i := (Finset.mem_filter.mp hl).2
        rw [hv t l, hproj]
      have hRHS_rewrite :
          (fun ε : RademacherSeq Λ ↦ F.sup' hF fun t ↦ ∑ i ∈ I n, u t i * ε i) =
            fun ε ↦ F.sup' hF fun t ↦ (0 : ℝ) + ∑ i ∈ I n, p i (coord t i) * ε i := by
        ext ε; congr 1; ext t; rw [zero_add]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hu t i]
      rw [hLHS_rewrite, hRHS_rewrite]
      exact finset_sup'_eval_rademacherSeq_sum_step F hF (I n) (fun _ ↦ 0) (J n) (hJ_disj n)
        coord p q fun i _ x y ↦ hcontr i (J n i) (fun l hl ↦ (Finset.mem_filter.mp hl).2) x y
    have hlim_LHS := tendsto_integral_finset_sup'_exhaustion F hF v (canonicalExhaustion Γ)
      (canonicalExhaustion_mono Γ) (iUnion_canonicalExhaustion Γ)
    have hlim_RHS := tendsto_integral_finset_sup'_exhaustion F hF u I hI_mono hI_cov
    exact le_of_tendsto_of_tendsto hlim_LHS hlim_RHS (Eventually.of_forall hstep_n)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hG]; simp

/-- Range form of multi-coordinate contraction (`\label{thm:bp-contraction}`):
`ennrealBernoulliSup (Set.range v) ≤ ennrealBernoulliSup (Set.range u)`. -/
theorem ennrealBernoulliSup_range_le_of_contraction {Λ Γ B : Type*} [Countable Λ] [Countable Γ]
    (proj : Γ → Λ) (coord : B → Λ → ℝ) (p : Λ → ℝ → ℝ) (q : Γ → ℝ → ℝ)
    (u : B → lp (fun _ : Λ ↦ ℝ) 2) (v : B → lp (fun _ : Γ ↦ ℝ) 2)
    (hu : ∀ t i, u t i = p i (coord t i))
    (hv : ∀ t l, v t l = q l (coord t (proj l)))
    (hcontr : ∀ i : Λ, ∀ J : Finset Γ, (∀ l ∈ J, proj l = i) →
      ∀ x y : ℝ, ∑ l ∈ J, |q l x - q l y| ≤ |p i x - p i y|) :
    ennrealBernoulliSup (Set.range v) ≤ ennrealBernoulliSup (Set.range u) := by
  simpa only [Set.image_univ] using
    ennrealBernoulliSup_image_le_of_contraction proj coord p q u v hu hv hcontr Set.univ

/-- Real-valued multi-coordinate contraction (`\label{thm:bp-contraction}`), guarded by
`ennrealBernoulliSup (u '' D) ≠ ⊤`. -/
theorem bernoulliSup_image_le_of_contraction {Λ Γ B : Type*} [Countable Λ] [Countable Γ]
    (proj : Γ → Λ) (coord : B → Λ → ℝ) (p : Λ → ℝ → ℝ) (q : Γ → ℝ → ℝ)
    (u : B → lp (fun _ : Λ ↦ ℝ) 2) (v : B → lp (fun _ : Γ ↦ ℝ) 2)
    (hu : ∀ t i, u t i = p i (coord t i))
    (hv : ∀ t l, v t l = q l (coord t (proj l)))
    (hcontr : ∀ i : Λ, ∀ J : Finset Γ, (∀ l ∈ J, proj l = i) →
      ∀ x y : ℝ, ∑ l ∈ J, |q l x - q l y| ≤ |p i x - p i y|)
    (D : Set B) (hfin : ennrealBernoulliSup (u '' D) ≠ ⊤) :
    bernoulliSup (v '' D) ≤ bernoulliSup (u '' D) := by
  rw [bernoulliSup_def, bernoulliSup_def]
  exact ENNReal.toReal_mono hfin
    (ennrealBernoulliSup_image_le_of_contraction proj coord p q u v hu hv hcontr D)

/-- Same-index `1`-Lipschitz contraction specialization: if `|q i x - q i y| ≤ |x - y|` for all
`i, x, y` and `v t i = q i (u t i)`, then
`ennrealBernoulliSup (v '' D) ≤ ennrealBernoulliSup (u '' D)`. -/
theorem ennrealBernoulliSup_image_le_of_oneLipschitz {Λ B : Type*} [Countable Λ]
    (q : Λ → ℝ → ℝ) (u v : B → lp (fun _ : Λ ↦ ℝ) 2)
    (hv : ∀ t i, v t i = q i (u t i))
    (hcontr : ∀ i : Λ, ∀ x y : ℝ, |q i x - q i y| ≤ |x - y|)
    (D : Set B) :
    ennrealBernoulliSup (v '' D) ≤ ennrealBernoulliSup (u '' D) := by
  classical
  refine ennrealBernoulliSup_image_le_of_contraction id (fun t i ↦ u t i) (fun _ ↦ id) q u v
    (fun _ _ ↦ rfl) hv (fun i J hJ x y ↦ ?_) D
  by_cases hi : i ∈ J
  · have hJ_eq : J = {i} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨⟨i, hi⟩, fun l hl ↦ hJ l hl⟩
    simpa [hJ_eq] using hcontr i x y
  · have hJ_empty : J = ∅ := Finset.eq_empty_of_forall_notMem fun l hl ↦ hi (hJ l hl ▸ hl)
    simp [hJ_empty, abs_nonneg]

end MultiCoordinateContraction

/-! ### 3. Coordinate Removal Monotonicity via Conditional Jensen -/

section CoordinateRemoval

private lemma finset_sup'_rademacherSeq_snd_le_sum {B ι₁ ι₂ : Type*}
    (F : Finset B) (hF : F.Nonempty) (I₁ : Finset ι₁) (I₂ : Finset ι₂)
    (a : B → ι₁ → ℝ) (b : B → ι₂ → ℝ) :
    ∫ ω₂ : RademacherSeq ι₂, F.sup' hF (fun t ↦ ∑ j ∈ I₂, b t j * ω₂ j)
        ∂(rademacherSeqMeasure ι₂) ≤
      ∫ ω : RademacherSeq (ι₁ ⊕ ι₂),
        F.sup' hF (fun t ↦ (∑ i ∈ I₁, a t i * ω (.inl i)) + ∑ j ∈ I₂, b t j * ω (.inr j))
        ∂(rademacherSeqMeasure (ι₁ ⊕ ι₂)) := by
  let e : RademacherSeq (ι₁ ⊕ ι₂) ≃ᵐ RademacherSeq ι₁ × RademacherSeq ι₂ :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : ι₁ ⊕ ι₂ ↦ ℝ)
  have hmp : MeasurePreserving e (rademacherSeqMeasure (ι₁ ⊕ ι₂))
      ((rademacherSeqMeasure ι₁).prod (rademacherSeqMeasure ι₂)) :=
    measurePreserving_rademacherSeq_sum ι₁ ι₂
  let f : RademacherSeq ι₁ × RademacherSeq ι₂ → ℝ := fun ⟨ω₁, ω₂⟩ ↦
    F.sup' hF fun t ↦ (∑ i ∈ I₁, a t i * ω₁ i) + ∑ j ∈ I₂, b t j * ω₂ j
  have hf_int : Integrable f ((rademacherSeqMeasure ι₁).prod (rademacherSeqMeasure ι₂)) := by
    classical
    let bigL : Finset (ι₁ ⊕ ι₂) :=
      I₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ I₂.map ⟨Sum.inr, Sum.inr_injective⟩
    let c : B → ι₁ ⊕ ι₂ → ℝ := fun t x ↦ match x with
      | .inl i => if i ∈ I₁ then a t i else 0
      | .inr j => if j ∈ I₂ then b t j else 0
    have hint0 := integrable_finset_sup'_add_rademacher F hF bigL (fun _ ↦ 0) c
    have h_eq : ∀ ω : RademacherSeq (ι₁ ⊕ ι₂),
        (F.sup' hF fun t ↦ (0 : ℝ) + ∑ x ∈ bigL, c t x * ω x) = f (e ω) := fun ω ↦ by
      dsimp only [f, bigL, e]
      congr 1; ext t; rw [zero_add]
      have hdisj : Disjoint (I₁.map ⟨Sum.inl, Sum.inl_injective⟩)
          (I₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]; simp
      rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        change c t (Sum.inl i) * ω (Sum.inl i) = a t i * (e ω).1 i
        simp only [c, hi, ↓reduceIte]
        rfl
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        change c t (Sum.inr j) * ω (Sum.inr j) = b t j * (e ω).2 j
        simp only [c, hj, ↓reduceIte]
        rfl
    have hcomp_int : Integrable (fun ω ↦ f (e ω)) (rademacherSeqMeasure (ι₁ ⊕ ι₂)) := by
      simpa only [← h_eq] using hint0
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mp hcomp_int
  have hRHS_eq :
      ∫ ω : RademacherSeq (ι₁ ⊕ ι₂),
          F.sup' hF (fun t ↦ (∑ i ∈ I₁, a t i * ω (.inl i)) + ∑ j ∈ I₂, b t j * ω (.inr j))
          ∂(rademacherSeqMeasure (ι₁ ⊕ ι₂)) =
        ∫ ω₂ : RademacherSeq ι₂, ∫ ω₁ : RademacherSeq ι₁,
          f (ω₁, ω₂) ∂(rademacherSeqMeasure ι₁) ∂(rademacherSeqMeasure ι₂) := by
    have hmap := integral_map (μ := rademacherSeqMeasure (ι₁ ⊕ ι₂)) hmp.measurable.aemeasurable
      (hmp.map_eq ▸ hf_int.aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    have hcongr :
        (∫ ω : RademacherSeq (ι₁ ⊕ ι₂),
          F.sup' hF (fun t ↦ (∑ i ∈ I₁, a t i * ω (.inl i)) + ∑ j ∈ I₂, b t j * ω (.inr j))
          ∂(rademacherSeqMeasure (ι₁ ⊕ ι₂))) =
          ∫ ω : RademacherSeq (ι₁ ⊕ ι₂), f (e ω) ∂(rademacherSeqMeasure (ι₁ ⊕ ι₂)) := rfl
    rw [hcongr, ← hmap, integral_prod_symm _ hf_int]
  rw [hRHS_eq]
  have hint_snd : Integrable (fun ω₂ : RademacherSeq ι₂ ↦
      F.sup' hF fun t ↦ ∑ j ∈ I₂, b t j * ω₂ j) (rademacherSeqMeasure ι₂) := by
    simpa only [zero_add] using
      integrable_finset_sup'_add_rademacher F hF I₂ (fun _ ↦ 0) b
  refine integral_mono hint_snd hf_int.swap.integral_prod_left fun ω₂ ↦ ?_
  obtain ⟨t₀, ht₀, hsup⟩ := Finset.exists_mem_eq_sup' hF fun t ↦ ∑ j ∈ I₂, b t j * ω₂ j
  rw [hsup]
  have hint_sum1 : Integrable (fun ω₁ : RademacherSeq ι₁ ↦
      ∑ i ∈ I₁, a t₀ i * ω₁ i + ∑ j ∈ I₂, b t₀ j * ω₂ j) (rademacherSeqMeasure ι₁) :=
    (integrable_finsetSum I₁ fun i _ ↦
      (integrable_eval_rademacherSeq ι₁ i).const_mul (a t₀ i)).add (integrable_const _)
  have hint_f1 : Integrable (fun ω₁ : RademacherSeq ι₁ ↦ f (ω₁, ω₂))
      (rademacherSeqMeasure ι₁) := by
    simpa only [zero_add] using integrable_finset_sup'_add_rademacher F hF I₁
      (fun t ↦ ∑ j ∈ I₂, b t j * ω₂ j) a |>.congr (ae_of_all _ fun ω₁ ↦ by
        dsimp only [f]; congr 1; ext t; ring)
  have hzero1 :
      ∫ ω₁ : RademacherSeq ι₁, ∑ i ∈ I₁, a t₀ i * ω₁ i ∂(rademacherSeqMeasure ι₁) = 0 := by
    rw [integral_finsetSum I₁ fun i _ ↦ (integrable_eval_rademacherSeq ι₁ i).const_mul (a t₀ i)]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [integral_const_mul, integral_eval_rademacherSeq, mul_zero]
  have hmean : ∑ j ∈ I₂, b t₀ j * ω₂ j =
      ∫ ω₁ : RademacherSeq ι₁,
        (∑ i ∈ I₁, a t₀ i * ω₁ i + ∑ j ∈ I₂, b t₀ j * ω₂ j) ∂(rademacherSeqMeasure ι₁) := by
    rw [integral_add (integrable_finsetSum I₁ fun i _ ↦
        (integrable_eval_rademacherSeq ι₁ i).const_mul (a t₀ i)) (integrable_const _),
      hzero1, zero_add, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hmean]
  exact integral_mono hint_sum1 hint_f1 fun ω₁ ↦
    Finset.le_sup' (fun t ↦ (∑ i ∈ I₁, a t i * ω₁ i) + ∑ j ∈ I₂, b t j * ω₂ j) ht₀

/-- **Coordinate removal monotonicity** (`\label{thm:bp-contraction-removal}` second part):
if `z t : ℓ²(ι₁ ⊕ ι₂)` splits into `x t : ℓ²(ι₁)` on `.inl` and `y t : ℓ²(ι₂)` on `.inr`,
then dropping the `ι₁` coordinates does not increase `ennrealBernoulliSup`:
`ennrealBernoulliSup (y '' D) ≤ ennrealBernoulliSup (z '' D)`. -/
theorem ennrealBernoulliSup_image_le_of_sum {ι₁ ι₂ B : Type*} [Countable ι₁] [Countable ι₂]
    (x : B → lp (fun _ : ι₁ ↦ ℝ) 2) (y : B → lp (fun _ : ι₂ ↦ ℝ) 2)
    (z : B → lp (fun _ : ι₁ ⊕ ι₂ ↦ ℝ) 2)
    (hx : ∀ t i, z t (.inl i) = x t i) (hy : ∀ t j, z t (.inr j) = y t j) (D : Set B) :
    ennrealBernoulliSup (y '' D) ≤ ennrealBernoulliSup (z '' D) := by
  classical
  refine ennrealBernoulliSup_le_iff.mpr fun G hGy ↦ ?_
  by_cases hG : G.Nonempty
  · have h_each : ∀ g ∈ G, ∃ t : B, t ∈ D ∧ y t = g := fun g hg ↦ hGy (Finset.mem_coe.mpr hg)
    choose f hf using fun g : {g // g ∈ G} ↦ h_each g.1 g.2
    let F : Finset B := G.attach.image f
    have hFD : (F : Set B) ⊆ D := fun t ht ↦ by
      obtain ⟨⟨g', hg'⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
      exact (hf ⟨g', hg'⟩).1
    have hGF : G ⊆ F.image y := fun g hg ↦ Finset.mem_image.mpr
      ⟨f ⟨g, hg⟩, Finset.mem_image_of_mem f (Finset.mem_attach G ⟨g, hg⟩), (hf ⟨g, hg⟩).2⟩
    have hF : F.Nonempty := by
      obtain ⟨g₀, hg₀⟩ := hG
      obtain ⟨t₀, ht₀, _⟩ := Finset.mem_image.mp (hGF hg₀)
      exact ⟨t₀, ht₀⟩
    have hFz : ((F.image z : Finset (lp (fun _ : ι₁ ⊕ ι₂ ↦ ℝ) 2)) :
        Set (lp (fun _ : ι₁ ⊕ ι₂ ↦ ℝ) 2)) ⊆ z '' D := fun w hw ↦ by
      obtain ⟨t, htF, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
      exact ⟨t, hFD htF, rfl⟩
    refine (ENNReal.ofReal_le_ofReal (finsetBernoulliSup_mono hGF)).trans ?_
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (finsetBernoulliSup_le_ennrealBernoulliSup hFz)
    have hy_eq : finsetBernoulliSup (F.image y) =
        ∫ ω₂ : RademacherSeq ι₂, F.sup' hF (fun t ↦ bernoulliRV (y t) ω₂)
          ∂(rademacherSeqMeasure ι₂) := by
      rw [finsetBernoulliSup_def, dite_eq_left (hF.image y)]
      exact integral_congr_ae (ae_of_all _ fun ω₂ ↦
        Finset.sup'_image (hF.image y) fun w ↦ bernoulliRV w ω₂)
    have hz_eq : finsetBernoulliSup (F.image z) =
        ∫ ω : RademacherSeq (ι₁ ⊕ ι₂), F.sup' hF (fun t ↦ bernoulliRV (z t) ω)
          ∂(rademacherSeqMeasure (ι₁ ⊕ ι₂)) := by
      rw [finsetBernoulliSup_def, dite_eq_left (hF.image z)]
      exact integral_congr_ae (ae_of_all _ fun ω ↦
        Finset.sup'_image (hF.image z) fun w ↦ bernoulliRV w ω)
    rw [hy_eq, hz_eq]
    let E : ℕ → Finset (ι₁ ⊕ ι₂) := fun n ↦
      (canonicalExhaustion ι₁ n).image Sum.inl ∪ (canonicalExhaustion ι₂ n).image Sum.inr
    have hE_mono : Monotone E := fun m n hmn ↦ Finset.union_subset_union
      (Finset.image_subset_image (canonicalExhaustion_mono ι₁ hmn))
      (Finset.image_subset_image (canonicalExhaustion_mono ι₂ hmn))
    have hE_cov : ⋃ n, (E n : Set (ι₁ ⊕ ι₂)) = Set.univ := by
      ext p
      simp only [E, Finset.coe_union, Finset.coe_image, Set.mem_iUnion, Set.mem_union,
        Set.mem_image, Set.mem_univ, iff_true]
      cases p with
      | inl i =>
        have hi : i ∈ ⋃ n, (canonicalExhaustion ι₁ n : Set ι₁) :=
          (iUnion_canonicalExhaustion ι₁).symm ▸ Set.mem_univ i
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hi
        exact ⟨n, Or.inl ⟨i, hn, rfl⟩⟩
      | inr j =>
        have hj : j ∈ ⋃ n, (canonicalExhaustion ι₂ n : Set ι₂) :=
          (iUnion_canonicalExhaustion ι₂).symm ▸ Set.mem_univ j
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hj
        exact ⟨n, Or.inr ⟨j, hn, rfl⟩⟩
    have hstep : ∀ n : ℕ,
        (∫ ω₂ : RademacherSeq ι₂,
          F.sup' hF (fun t ↦ ∑ j ∈ canonicalExhaustion ι₂ n, y t j * ω₂ j)
          ∂(rademacherSeqMeasure ι₂)) ≤
          ∫ ω : RademacherSeq (ι₁ ⊕ ι₂),
            F.sup' hF (fun t ↦ ∑ p ∈ E n, z t p * ω p)
            ∂(rademacherSeqMeasure (ι₁ ⊕ ι₂)) := fun n ↦ by
      have h_eq_rhs :
          (fun ω : RademacherSeq (ι₁ ⊕ ι₂) ↦ F.sup' hF fun t ↦ ∑ p ∈ E n, z t p * ω p) =
            fun ω ↦ F.sup' hF fun t ↦
              (∑ i ∈ canonicalExhaustion ι₁ n, x t i * ω (.inl i)) +
                ∑ j ∈ canonicalExhaustion ι₂ n, y t j * ω (.inr j) := by
        ext ω; congr 1; ext t
        have hdisj : Disjoint ((canonicalExhaustion ι₁ n).image Sum.inl)
            ((canonicalExhaustion ι₂ n).image Sum.inr) := by
          rw [Finset.disjoint_left]; simp
        dsimp only [E]
        rw [Finset.sum_union hdisj,
          Finset.sum_image (fun a _ b _ h ↦ Sum.inl.inj h),
          Finset.sum_image (fun a _ b _ h ↦ Sum.inr.inj h)]
        simp_rw [hx, hy]
      rw [h_eq_rhs]
      exact finset_sup'_rademacherSeq_snd_le_sum F hF (canonicalExhaustion ι₁ n)
        (canonicalExhaustion ι₂ n) (fun t i ↦ x t i) (fun t j ↦ y t j)
    have hlim_LHS := tendsto_integral_finset_sup'_exhaustion F hF y (canonicalExhaustion ι₂)
      (canonicalExhaustion_mono ι₂) (iUnion_canonicalExhaustion ι₂)
    have hlim_RHS := tendsto_integral_finset_sup'_exhaustion F hF z E hE_mono hE_cov
    exact le_of_tendsto_of_tendsto hlim_LHS hlim_RHS (Eventually.of_forall hstep)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hG]; simp

/-- Range form of coordinate removal monotonicity (`\label{thm:bp-contraction-removal}`). -/
theorem ennrealBernoulliSup_range_le_of_sum {ι₁ ι₂ B : Type*} [Countable ι₁] [Countable ι₂]
    (x : B → lp (fun _ : ι₁ ↦ ℝ) 2) (y : B → lp (fun _ : ι₂ ↦ ℝ) 2)
    (z : B → lp (fun _ : ι₁ ⊕ ι₂ ↦ ℝ) 2)
    (hx : ∀ t i, z t (.inl i) = x t i) (hy : ∀ t j, z t (.inr j) = y t j) :
    ennrealBernoulliSup (Set.range y) ≤ ennrealBernoulliSup (Set.range z) := by
  simpa only [Set.image_univ] using ennrealBernoulliSup_image_le_of_sum x y z hx hy Set.univ

/-- Real-valued coordinate removal monotonicity (`\label{thm:bp-contraction-removal}`), guarded by
`ennrealBernoulliSup (z '' D) ≠ ⊤`. -/
theorem bernoulliSup_image_le_of_sum {ι₁ ι₂ B : Type*} [Countable ι₁] [Countable ι₂]
    (x : B → lp (fun _ : ι₁ ↦ ℝ) 2) (y : B → lp (fun _ : ι₂ ↦ ℝ) 2)
    (z : B → lp (fun _ : ι₁ ⊕ ι₂ ↦ ℝ) 2)
    (hx : ∀ t i, z t (.inl i) = x t i) (hy : ∀ t j, z t (.inr j) = y t j)
    (D : Set B) (hfin : ennrealBernoulliSup (z '' D) ≠ ⊤) :
    bernoulliSup (y '' D) ≤ bernoulliSup (z '' D) := by
  rw [bernoulliSup_def, bernoulliSup_def]
  exact ENNReal.toReal_mono hfin (ennrealBernoulliSup_image_le_of_sum x y z hx hy D)

/-- Same-index coordinate restriction: zeroing out coordinates outside `S ⊆ Λ` does not increase
`ennrealBernoulliSup`. -/
theorem ennrealBernoulliSup_restrict_le {Λ B : Type*} [Countable Λ] (S : Set Λ)
    (z y : B → lp (fun _ : Λ ↦ ℝ) 2)
    (hy_in : ∀ t, ∀ i ∈ S, y t i = z t i) (hy_out : ∀ t, ∀ i ∉ S, y t i = 0)
    (D : Set B) :
    ennrealBernoulliSup (y '' D) ≤ ennrealBernoulliSup (z '' D) := by
  classical
  refine ennrealBernoulliSup_image_le_of_oneLipschitz
    (fun i u ↦ if i ∈ S then u else 0) z y (fun t i ↦ ?_) (fun i u v ↦ ?_) D
  · by_cases hi : i ∈ S
    · simp [hi, hy_in t i hi]
    · simp [hi, hy_out t i hi]
  · by_cases hi : i ∈ S <;> simp [hi, abs_nonneg]

end CoordinateRemoval

/-! ### 4. Non-Vacuity and Sharpness Witnesses on `ℓ²(ℕ)` -/

section Witnesses

/-- Nontrivial contraction witness on `ℓ²(ℕ)`: splitting coordinate `0` of `{0, e₀}` into
`(1/2, 1/2)` along coordinates `{0, 1}` decreases `bernoulliSup` from `1/2` to `1/4`. -/
private theorem bernoulliSup_split_pair_witness :
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1
    let v0 : lp (fun _ : ℕ ↦ ℝ) 2 := 0
    let v1 : lp (fun _ : ℕ ↦ ℝ) 2 := (1 / 2 : ℝ) • (lp.single 2 0 1 + lp.single 2 1 1)
    bernoulliSup ({v0, v1} : Set (lp (fun _ : ℕ ↦ ℝ) 2)) ≤
      bernoulliSup ({0, e₀} : Set (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      bernoulliSup ({v0, v1} : Set (lp (fun _ : ℕ ↦ ℝ) 2)) <
        bernoulliSup ({0, e₀} : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  dsimp only
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1
  let v1 : lp (fun _ : ℕ ↦ ℝ) 2 := (1 / 2 : ℝ) • (lp.single 2 0 1 + lp.single 2 1 1)
  have hb_orig : bernoulliSup ({0, e₀} : Set (lp (fun _ : ℕ ↦ ℝ) 2)) = 1 / 2 :=
    bernoulliSup_zero_single_zero
  have hv1_eq : bernoulliRV v1 =ᵐ[rademacherSeqMeasure ℕ] fun ω ↦ (1 / 2 : ℝ) * (ω 0 + ω 1) := by
    have hae := ae_tendsto_bernoulliRV_of_exhaustion (canonicalExhaustion_mono ℕ)
      (iUnion_canonicalExhaustion ℕ) v1
    have hex : ∃ N, ({0, 1} : Finset ℕ) ⊆ canonicalExhaustion ℕ N := by
      have h0 : (0 : ℕ) ∈ ⋃ n, (canonicalExhaustion ℕ n : Set ℕ) :=
        (iUnion_canonicalExhaustion ℕ).symm ▸ Set.mem_univ 0
      have h1 : (1 : ℕ) ∈ ⋃ n, (canonicalExhaustion ℕ n : Set ℕ) :=
        (iUnion_canonicalExhaustion ℕ).symm ▸ Set.mem_univ 1
      obtain ⟨N0, hN0⟩ := Set.mem_iUnion.mp h0
      obtain ⟨N1, hN1⟩ := Set.mem_iUnion.mp h1
      exact ⟨max N0 N1, Finset.insert_subset_iff.mpr
        ⟨canonicalExhaustion_mono ℕ (le_max_left _ _) hN0,
          Finset.singleton_subset_iff.mpr (canonicalExhaustion_mono ℕ (le_max_right _ _) hN1)⟩⟩
    obtain ⟨N, hN⟩ := hex
    filter_upwards [hae] with ω hω
    have hconst : Tendsto (fun n ↦ ∑ i ∈ canonicalExhaustion ℕ n, v1 i * ω i) atTop
        (𝓝 ((1 / 2 : ℝ) * (ω 0 + ω 1))) := by
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      dsimp only
      have hsub : ({0, 1} : Finset ℕ) ⊆ canonicalExhaustion ℕ n :=
        hN.trans (canonicalExhaustion_mono ℕ hn)
      have hv1_eval : ∀ k : ℕ, v1 k = (1 / 2 : ℝ) * ((if k = 0 then 1 else 0) +
          (if k = 1 then 1 else 0)) := fun k ↦ by
        dsimp only [v1]
        rw [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          lp.single_apply, lp.single_apply]
        simp [Pi.single_apply]
      have hzero : ∀ i ∈ canonicalExhaustion ℕ n, i ∉ ({0, 1} : Finset ℕ) → v1 i * ω i = 0 := by
        intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp only [hv1_eval i, hi.1, hi.2, ↓reduceIte, add_zero, mul_zero, zero_mul]
      rw [← Finset.sum_subset hsub hzero, Finset.sum_pair (by decide), hv1_eval 0, hv1_eval 1]
      norm_num; ring
    exact tendsto_nhds_unique hω hconst
  have hb_split : bernoulliSup ({0, v1} : Set (lp (fun _ : ℕ ↦ ℝ) 2)) = 1 / 4 := by
    rw [bernoulliSup_pair_eq 0 v1]
    have hae_abs :
        (fun ω ↦ |bernoulliRV ((0 : lp (fun _ : ℕ ↦ ℝ) 2) - v1) ω|) =ᵐ[rademacherSeqMeasure ℕ]
          fun ω ↦ (1 / 2 : ℝ) * |ω 0 + ω 1| := by
      have hsub := bernoulliRV_sub_ae (0 : lp (fun _ : ℕ ↦ ℝ) 2) v1
      filter_upwards [hsub, hv1_eq] with ω h1 h2
      rw [h1, bernoulliRV_zero, zero_sub, abs_neg, h2, abs_mul, abs_of_nonneg (by norm_num)]
    rw [integral_congr_ae hae_abs, integral_const_mul]
    have h01 : ∫ ω : RademacherSeq ℕ, |ω 0 + ω 1| ∂(rademacherSeqMeasure ℕ) = 1 := by
      have hind : IndepFun (fun ω : RademacherSeq ℕ ↦ ω 0) (fun ω : RademacherSeq ℕ ↦ ω 1)
          (rademacherSeqMeasure ℕ) :=
        (iIndepFun_rademacherSeq ℕ).indepFun (by decide : (0 : ℕ) ≠ 1)
      have hmap_prod := hind.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
        (measurable_pi_apply 1).aemeasurable
      rw [measure_map_eval_rademacherSeq ℕ 0, measure_map_eval_rademacherSeq ℕ 1] at hmap_prod
      have h_int_eq : ∫ ω : RademacherSeq ℕ, |ω 0 + ω 1| ∂(rademacherSeqMeasure ℕ) =
          ∫ p : ℝ × ℝ, |p.1 + p.2| ∂((TauCeti.Probability.rademacherMeasure).prod
            TauCeti.Probability.rademacherMeasure) := by
        have hm : Measurable (fun p : ℝ × ℝ ↦ |p.1 + p.2|) := by fun_prop
        rw [← hmap_prod,
          integral_map ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).aemeasurable
            hm.aestronglyMeasurable]
      have hint_p : Integrable (fun p : ℝ × ℝ ↦ |p.1 + p.2|)
          ((TauCeti.Probability.rademacherMeasure).prod
            TauCeti.Probability.rademacherMeasure) := by
        have hsum : Integrable (fun p : ℝ × ℝ ↦ p.1 + p.2)
            ((TauCeti.Probability.rademacherMeasure).prod
              TauCeti.Probability.rademacherMeasure) := by
          have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1)
              ((TauCeti.Probability.rademacherMeasure).prod
                TauCeti.Probability.rademacherMeasure) :=
            (TauCeti.Probability.integrable_rademacherMeasure id).comp_fst
              (ν := TauCeti.Probability.rademacherMeasure)
          have h2 : Integrable (fun p : ℝ × ℝ ↦ p.2)
              ((TauCeti.Probability.rademacherMeasure).prod
                TauCeti.Probability.rademacherMeasure) :=
            (TauCeti.Probability.integrable_rademacherMeasure id).comp_snd
              (μ := TauCeti.Probability.rademacherMeasure)
          exact h1.add h2
        exact hsum.abs
      rw [h_int_eq, integral_prod _ hint_p]
      simp_rw [TauCeti.Probability.integral_rademacherMeasure]
      norm_num
    rw [h01]; norm_num
  rw [hb_orig, hb_split]
  constructor <;> norm_num

/-- Sharpness witness: dropping the contraction condition allows `bernoulliSup` to increase. -/
theorem not_bernoulliSup_contraction_without_lip :
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1
    let e₂ : lp (fun _ : ℕ ↦ ℝ) 2 := (2 : ℝ) • lp.single 2 0 1
    ¬ (bernoulliSup ({0, e₂} : Set (lp (fun _ : ℕ ↦ ℝ) 2)) ≤
      bernoulliSup ({0, e₀} : Set (lp (fun _ : ℕ ↦ ℝ) 2))) := by
  dsimp only
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1
  let e₂ : lp (fun _ : ℕ ↦ ℝ) 2 := (2 : ℝ) • lp.single 2 0 1
  have h1 : bernoulliSup ({0, e₀} : Set (lp (fun _ : ℕ ↦ ℝ) 2)) = 1 / 2 :=
    bernoulliSup_zero_single_zero
  have h2 : bernoulliSup ({0, e₂} : Set (lp (fun _ : ℕ ↦ ℝ) 2)) = 1 := by
    have hpair2 := bernoulliSup_pair_eq (0 : lp (fun _ : ℕ ↦ ℝ) 2) e₂
    have hpair0 := bernoulliSup_pair_eq (0 : lp (fun _ : ℕ ↦ ℝ) 2) e₀
    have hae :
        (fun ω ↦ |bernoulliRV ((0 : lp (fun _ : ℕ ↦ ℝ) 2) - e₂) ω|) =ᵐ[rademacherSeqMeasure ℕ]
          fun ω ↦ 2 * |bernoulliRV ((0 : lp (fun _ : ℕ ↦ ℝ) 2) - e₀) ω| := by
      have hsub2 := bernoulliRV_sub_ae (0 : lp (fun _ : ℕ ↦ ℝ) 2) e₂
      have hsub0 := bernoulliRV_sub_ae (0 : lp (fun _ : ℕ ↦ ℝ) 2) e₀
      have hsmul := bernoulliRV_smul_ae (2 : ℝ) e₀
      filter_upwards [hsub2, hsub0, hsmul] with ω hs2 hs0 hsm
      rw [hs2, hs0, bernoulliRV_zero, zero_sub, zero_sub, abs_neg, abs_neg]
      change |bernoulliRV ((2 : ℝ) • e₀) ω| = 2 * |bernoulliRV e₀ ω|
      rw [hsm, abs_mul, abs_of_nonneg (by norm_num)]
    rw [hpair2, integral_congr_ae hae, integral_const_mul]
    rw [bernoulliSup_zero_single_zero] at hpair0
    linarith
  linarith

end Witnesses

end PaperLib.ProbabilityTheory
