module

public import PaperLib.Optimization.Control.LQG.PurifiedRollout
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Gaussian LQG Shock Model and Noise-Only Linearity Helpers

Defines `Optimization.IsGaussianLQGShocks`, builds measure-theoretic product-independence and
multivariate Gaussian second-moment extraction helpers, establishes linearity, truncation,
measurability, and $L^2(\mu)$ properties of the noise-only Kalman rollout, and proves causal
past-future shock independence lemmas used for stationary filtering and regret proofs.

## Main declarations

- `Optimization.IsGaussianLQGShocks`, `Optimization.isGaussianLQGShocks_iff`,
  `Optimization.IsGaussianLQGShocks.stateFeedback`,
  `Optimization.IsGaussianLQGShocks.of_isGaussianRealization`.
- `Optimization.indepFun_prod_of_indepFun`, `Optimization.indepFun_prod_of_indepFun_prod`,
  `Optimization.moments_of_hasLaw_multivariateGaussian`,
  `Optimization.vecCov_mulVec_sub_mulVec_indep`.
- `Optimization.measurable_noiseOnlyOutputPrefix`, `Optimization.memLp_noiseOnlyError`,
  `Optimization.indepFun_past_future`, `Optimization.indepFun_past_v`.
-/

public section

open scoped Matrix RealInnerProductSpace
open MeasureTheory ProbabilityTheory WithLp

namespace Optimization

section ShockModel

/-- **Gaussian LQG shock model**: measurable auxiliary randomization `aux`, initial state `x₀`,
process noise `w`, and measurement noise `v` on `(Ω, μ)` with centered multivariate Gaussian laws
`x₀ ~ N(0, S)`, `w_t ~ N(0, SigmaW)`, `v_t ~ N(0, SigmaV)`, mutual independence across
`(x₀, w, v)`, and independence of `aux` from `(x₀, w, v)`. -/
structure IsGaussianLQGShocks {nx ny Ω Ωaux : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    [MeasurableSpace Ω] [MeasurableSpace Ωaux]
    (μ : Measure Ω) (S SigmaW : Matrix nx nx ℝ) (SigmaV : Matrix ny ny ℝ)
    (aux : Ω → Ωaux) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → ny → ℝ) : Prop where
  measurable_aux : Measurable aux
  measurable_x₀ : Measurable x₀
  measurable_w : ∀ t, Measurable (w t)
  measurable_v : ∀ t, Measurable (v t)
  hasLaw_x₀ : HasLaw (fun ω ↦ toLp 2 (x₀ ω)) (multivariateGaussian 0 S) μ
  hasLaw_w : ∀ t, HasLaw (fun ω ↦ toLp 2 (w t ω)) (multivariateGaussian 0 SigmaW) μ
  hasLaw_v : ∀ t, HasLaw (fun ω ↦ toLp 2 (v t ω)) (multivariateGaussian 0 SigmaV) μ
  indep_x₀_w : iIndepFun (Option.elim · x₀ w) μ
  indep_v : iIndepFun v μ
  indep_x₀w_v : IndepFun (fun ω ↦ (x₀ ω, fun t ↦ w t ω)) (fun ω t ↦ v t ω) μ
  indep_aux : IndepFun aux (fun ω ↦ (x₀ ω, fun t ↦ w t ω, fun t ↦ v t ω)) μ

/-- Definitional characterization of `IsGaussianLQGShocks`. -/
@[simp, grind =]
lemma isGaussianLQGShocks_iff {nx ny Ω Ωaux : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    [MeasurableSpace Ω] [MeasurableSpace Ωaux]
    (μ : Measure Ω) (S SigmaW : Matrix nx nx ℝ) (SigmaV : Matrix ny ny ℝ)
    (aux : Ω → Ωaux) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → ny → ℝ) :
    IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v ↔
      Measurable aux ∧ Measurable x₀ ∧ (∀ t, Measurable (w t)) ∧ (∀ t, Measurable (v t)) ∧
      HasLaw (fun ω ↦ toLp 2 (x₀ ω)) (multivariateGaussian 0 S) μ ∧
      (∀ t, HasLaw (fun ω ↦ toLp 2 (w t ω)) (multivariateGaussian 0 SigmaW) μ) ∧
      (∀ t, HasLaw (fun ω ↦ toLp 2 (v t ω)) (multivariateGaussian 0 SigmaV) μ) ∧
      iIndepFun (Option.elim · x₀ w) μ ∧ iIndepFun v μ ∧
      IndepFun (fun ω ↦ (x₀ ω, fun t ↦ w t ω)) (fun ω t ↦ v t ω) μ ∧
      IndepFun aux (fun ω ↦ (x₀ ω, fun t ↦ w t ω, fun t ↦ v t ω)) μ :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩

private lemma hasLaw_zero_multivariateGaussian_zero {nx Ω : Type*}
    [Fintype nx] [DecidableEq nx] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    HasLaw (fun _ : Ω ↦ (0 : EuclideanSpace ℝ nx))
      (multivariateGaussian 0 (0 : Matrix nx nx ℝ)) μ where
  aemeasurable := aemeasurable_const
  map_eq := by
    have hmg : multivariateGaussian (0 : EuclideanSpace ℝ nx) (0 : Matrix nx nx ℝ) =
        Measure.dirac 0 := by
      simp [multivariateGaussian, Measure.map_const]
    rw [hmg, Measure.map_const, measure_univ, one_smul]

/-- State-feedback specialization (`v ≡ 0`, `SigmaV = 0`) of `IsGaussianLQGShocks`. -/
theorem IsGaussianLQGShocks.stateFeedback {nx Ω Ωaux : Type*}
    [Fintype nx] [DecidableEq nx] [MeasurableSpace Ω] [MeasurableSpace Ωaux]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (S SigmaW : Matrix nx nx ℝ)
    {aux : Ω → Ωaux} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ}
    (haux : Measurable aux) (hx₀ : Measurable x₀) (hw : ∀ t, Measurable (w t))
    (hx₀_law : HasLaw (fun ω ↦ toLp 2 (x₀ ω)) (multivariateGaussian 0 S) μ)
    (hw_law : ∀ t, HasLaw (fun ω ↦ toLp 2 (w t ω)) (multivariateGaussian 0 SigmaW) μ)
    (hind_xw : iIndepFun (Option.elim · x₀ w) μ)
    (hind_aux : IndepFun aux (fun ω ↦ (x₀ ω, fun t ↦ w t ω)) μ) :
    IsGaussianLQGShocks μ S SigmaW (0 : Matrix nx nx ℝ) aux x₀ w 0 where
  measurable_aux := haux
  measurable_x₀ := hx₀
  measurable_w := hw
  measurable_v _ := measurable_const
  hasLaw_x₀ := hx₀_law
  hasLaw_w := hw_law
  hasLaw_v _ := by
    simpa [toLp_zero] using hasLaw_zero_multivariateGaussian_zero (nx := nx) μ
  indep_x₀_w := hind_xw
  indep_v := iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S sets _ ↦ by
    simp only [Pi.zero_apply]
    by_cases hex : ∃ t ∈ S, (0 : nx → ℝ) ∉ sets t
    · obtain ⟨t₀, ht₀, hn0⟩ := hex
      have hinter : (⋂ t ∈ S, (0 : Ω → nx → ℝ) ⁻¹' sets t) = ∅ := by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ hn0 (h t₀ ht₀)
      have hzero : (0 : Ω → nx → ℝ) ⁻¹' sets t₀ = ∅ := by ext ω; simp [hn0]
      rw [hinter, measure_empty, Finset.prod_eq_zero ht₀ (by rw [hzero, measure_empty])]
    · push Not at hex
      have hinter : (⋂ t ∈ S, (0 : Ω → nx → ℝ) ⁻¹' sets t) = Set.univ := by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
        exact fun t ht ↦ hex t ht
      have huniv : ∀ t ∈ S, (0 : Ω → nx → ℝ) ⁻¹' sets t = Set.univ := fun t ht ↦ by
        ext ω; simp [hex t ht]
      rw [hinter, measure_univ, Finset.prod_eq_one fun t ht ↦ by rw [huniv t ht, measure_univ]]
  indep_x₀w_v := by
    have heq : (fun (_ : Ω) (t : ℕ) ↦ (0 : nx → ℝ)) = fun _ ↦ (fun _ ↦ 0) := rfl
    simpa only [Pi.zero_apply, heq] using
      indepFun_const_right (μ := μ) (fun ω ↦ (x₀ ω, fun t ↦ w t ω)) (fun _ : ℕ ↦ (0 : nx → ℝ))
  indep_aux := by
    have hmap : (fun ω ↦ (x₀ ω, fun t ↦ w t ω, fun t ↦ (0 : ℕ → Ω → nx → ℝ) t ω)) =
        (fun q : (nx → ℝ) × (ℕ → nx → ℝ) ↦ (q.1, q.2, (0 : ℕ → nx → ℝ))) ∘
          (fun ω ↦ (x₀ ω, fun t ↦ w t ω)) := rfl
    rw [hmap]
    exact hind_aux.comp measurable_id
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

/-- Bridge from `ProbabilityTheory.IsGaussianRealization` (with zero initial mean and constant
noise covariances) to `Optimization.IsGaussianLQGShocks` when `nx` and `ny` share a universe. -/
theorem IsGaussianLQGShocks.of_isGaussianRealization.{u} {nx ny : Type u} {Ω Ωaux : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    [MeasurableSpace Ω] [MeasurableSpace Ωaux]
    {μ : Measure Ω} (S SigmaW : Matrix nx nx ℝ) (SigmaV : Matrix ny ny ℝ)
    {aux : Ω → Ωaux} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (haux : Measurable aux) (hx₀ : Measurable x₀) (hw : ∀ t, Measurable (w t))
    (hv : ∀ t, Measurable (v t))
    (hG : IsGaussianRealization 0 S (fun _ ↦ SigmaW) (fun _ ↦ SigmaV) μ x₀ w v)
    (hind_aux : IndepFun aux (fun ω ↦ (x₀ ω, fun t ↦ w t ω, fun t ↦ v t ω)) μ) :
    IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v := by
  rcases hG with ⟨hx₀_law, hw_law, hv_law, hind_all⟩
  let g₁ : Option ℕ → Unit ⊕ ℕ ⊕ ℕ
    | none => Sum.inl ()
    | some t => Sum.inr (Sum.inl t)
  have hg₁_inj : Function.Injective g₁ := by
    rintro (_ | a) (_ | b) h
    · rfl
    · cases h
    · cases h
    · exact congrArg some (Sum.inl.inj (Sum.inr.inj h))
  have hind_xw : iIndepFun (Option.elim · x₀ w) μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let sets' : (idx : Unit ⊕ ℕ ⊕ ℕ) → Set (ShockSpace nx nx ny idx)
      | Sum.inl () => sets none
      | Sum.inr (Sum.inl t) => sets (some t)
      | Sum.inr (Sum.inr _) => Set.univ
    have hsets' : ∀ idx ∈ S.map ⟨g₁, hg₁_inj⟩, MeasurableSet (sets' idx) := by
      intro idx hidx
      rcases Finset.mem_map.mp hidx with ⟨_ | t, ht, rfl⟩
      · exact hsets none ht
      · exact hsets (some t) ht
    have hpre := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind_all)
      (S.map ⟨g₁, hg₁_inj⟩) (sets := sets') hsets'
    have hinter : (⋂ o ∈ S, Option.elim o x₀ w ⁻¹' sets o) =
        ⋂ idx ∈ S.map ⟨g₁, hg₁_inj⟩, shockFamily x₀ w v idx ⁻¹' sets' idx := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro h _ ⟨_ | t, ht, rfl⟩ <;> exact h _ ht
      · intro h o ho
        rcases o with _ | t
        · exact h (g₁ none) ⟨none, ho, rfl⟩
        · exact h (g₁ (some t)) ⟨some t, ho, rfl⟩
    have hprod : (∏ idx ∈ S.map ⟨g₁, hg₁_inj⟩, μ (shockFamily x₀ w v idx ⁻¹' sets' idx)) =
        ∏ o ∈ S, μ (Option.elim o x₀ w ⁻¹' sets o) := by
      rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun o _ ↦ ?_
      rcases o with _ | t <;> rfl
    rw [hinter, hpre, hprod]
  have hind_v : iIndepFun v μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let g₂ : ℕ → Unit ⊕ ℕ ⊕ ℕ := fun t ↦ Sum.inr (Sum.inr t)
    have hg₂_inj : Function.Injective g₂ := fun _ _ h ↦ by simpa [g₂] using h
    let sets' : (idx : Unit ⊕ ℕ ⊕ ℕ) → Set (ShockSpace nx nx ny idx)
      | Sum.inl () => Set.univ
      | Sum.inr (Sum.inl _) => Set.univ
      | Sum.inr (Sum.inr t) => sets t
    have hsets' : ∀ idx ∈ S.map ⟨g₂, hg₂_inj⟩, MeasurableSet (sets' idx) := by
      intro idx hidx
      rcases Finset.mem_map.mp hidx with ⟨t, ht, rfl⟩
      exact hsets t ht
    have hpre := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind_all)
      (S.map ⟨g₂, hg₂_inj⟩) (sets := sets') hsets'
    have hinter : (⋂ t ∈ S, v t ⁻¹' sets t) =
        ⋂ idx ∈ S.map ⟨g₂, hg₂_inj⟩, shockFamily x₀ w v idx ⁻¹' sets' idx := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro h _ ⟨t, ht, rfl⟩; exact h t ht
      · intro h t ht; exact h (g₂ t) ⟨t, ht, rfl⟩
    have hprod : (∏ idx ∈ S.map ⟨g₂, hg₂_inj⟩, μ (shockFamily x₀ w v idx ⁻¹' sets' idx)) =
        ∏ t ∈ S, μ (v t ⁻¹' sets t) := by
      rw [Finset.prod_map]; rfl
    rw [hinter, hpre, hprod]
  have hind_xwv : IndepFun (fun ω ↦ (x₀ ω, fun t ↦ w t ω)) (fun ω t ↦ v t ω) μ := by
    let S₁ : Set (Unit ⊕ ℕ ⊕ ℕ) :=
      {Sum.inl ()} ∪ Set.range (fun t : ℕ ↦ Sum.inr (Sum.inl t))
    let S₂ : Set (Unit ⊕ ℕ ⊕ ℕ) := Set.range (fun t : ℕ ↦ Sum.inr (Sum.inr t))
    have hdisj : Disjoint S₁ S₂ := by
      rw [Set.disjoint_left]; rintro x hx₁ ⟨t, rfl⟩; simp [S₁] at hx₁
    have hm_fam : ∀ idx : Unit ⊕ ℕ ⊕ ℕ, Measurable (shockFamily x₀ w v idx) := by
      rintro (⟨⟨⟩⟩ | k | k) <;> [exact hx₀; exact hw k; exact hv k]
    have hset := hind_all.indepFun_set S₁ S₂ hdisj hm_fam
    let i₀ : S₁ := ⟨Sum.inl (), by simp [S₁]⟩
    let i₁ : ℕ → S₁ := fun t ↦ ⟨Sum.inr (Sum.inl t), by simp [S₁]⟩
    let i₂ : ℕ → S₂ := fun t ↦ ⟨Sum.inr (Sum.inr t), by simp [S₂]⟩
    let φ₁ : ((idx : S₁) → ShockSpace nx nx ny idx.1) → (nx → ℝ) × (ℕ → nx → ℝ) :=
      fun f ↦ (f i₀, fun t ↦ f (i₁ t))
    let φ₂ : ((idx : S₂) → ShockSpace nx nx ny idx.1) → (ℕ → ny → ℝ) :=
      fun f t ↦ f (i₂ t)
    have hφ₁ : Measurable φ₁ :=
      (measurable_pi_apply i₀).prodMk (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (i₁ t))
    have hφ₂ : Measurable φ₂ := measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (i₂ t)
    simpa only [Function.comp_def, φ₁, φ₂, i₀, i₁, i₂, shockFamily_inl, shockFamily_inr_inl,
      shockFamily_inr_inr] using hset.comp hφ₁ hφ₂
  exact ⟨haux, hx₀, hw, hv, by simpa [toLp_zero] using hx₀_law, hw_law, hv_law,
    hind_xw, hind_v, hind_xwv, hind_aux⟩

end ShockModel

section MeasureHelpers

/-- Combining `X₁ ⟂ᵢ[μ] X₂` and `(X₁, X₂) ⟂ᵢ[μ] Y` yields `(X₁, Y) ⟂ᵢ[μ] X₂`. -/
theorem indepFun_prod_of_indepFun
    {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X₁ : Ω → α} {X₂ : Ω → β} {Y : Ω → γ}
    (mX₁ : Measurable X₁) (mX₂ : Measurable X₂) (mY : Measurable Y)
    (h₁₂ : X₁ ⟂ᵢ[μ] X₂) (h₁₂Y : (fun ω ↦ (X₁ ω, X₂ ω)) ⟂ᵢ[μ] Y) :
    (fun ω ↦ (X₁ ω, Y ω)) ⟂ᵢ[μ] X₂ := by
  refine (indepFun_iff_map_prod_eq_prod_map_map
    (mX₁.prodMk mY).aemeasurable mX₂.aemeasurable).mpr ?_
  let e : (α × β) × γ ≃ᵐ (α × γ) × β :=
    (MeasurableEquiv.prodAssoc (α := α) (β := β) (γ := γ)).trans
      (((MeasurableEquiv.refl α).prodCongr (MeasurableEquiv.prodComm : β × γ ≃ᵐ γ × β)).trans
        (MeasurableEquiv.prodAssoc (α := α) (β := γ) (γ := β)).symm)
  have hmp : MeasurePreserving e (((μ.map X₁).prod (μ.map X₂)).prod (μ.map Y))
      (((μ.map X₁).prod (μ.map Y)).prod (μ.map X₂)) :=
    ((measurePreserving_prodAssoc (μ.map X₁) (μ.map Y) (μ.map X₂)).symm _).comp
      (((MeasurePreserving.id (μ.map X₁)).prod
        (Measure.measurePreserving_swap (μ := μ.map X₂) (ν := μ.map Y))).comp
        (measurePreserving_prodAssoc (μ.map X₁) (μ.map X₂) (μ.map Y)))
  have hmap : μ.map (fun ω ↦ ((X₁ ω, Y ω), X₂ ω)) =
      (μ.map (fun ω ↦ ((X₁ ω, X₂ ω), Y ω))).map e := by
    rw [Measure.map_map e.measurable ((mX₁.prodMk mX₂).prodMk mY)]; rfl
  rw [hmap, h₁₂Y.map_prod_eq_prod_map_map (mX₁.prodMk mX₂).aemeasurable mY.aemeasurable,
    h₁₂.map_prod_eq_prod_map_map mX₁.aemeasurable mX₂.aemeasurable, hmp.map_eq,
    ← (h₁₂Y.comp measurable_fst measurable_id).map_prod_eq_prod_map_map
      mX₁.aemeasurable mY.aemeasurable]

/-- Combining `X₁ ⟂ᵢ[μ] X₂`, `Y₁ ⟂ᵢ[μ] Y₂`, and `(X₁, X₂) ⟂ᵢ[μ] (Y₁, Y₂)` yields
`(X₁, Y₁) ⟂ᵢ[μ] (X₂, Y₂)`. -/
theorem indepFun_prod_of_indepFun_prod
    {Ω α₁ α₂ β₁ β₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace β₁] [MeasurableSpace β₂] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y₁ : Ω → β₁} {Y₂ : Ω → β₂}
    (mX₁ : Measurable X₁) (mX₂ : Measurable X₂) (mY₁ : Measurable Y₁) (mY₂ : Measurable Y₂)
    (hX : X₁ ⟂ᵢ[μ] X₂) (hY : Y₁ ⟂ᵢ[μ] Y₂)
    (hXY : (fun ω ↦ (X₁ ω, X₂ ω)) ⟂ᵢ[μ] (fun ω ↦ (Y₁ ω, Y₂ ω))) :
    (fun ω ↦ (X₁ ω, Y₁ ω)) ⟂ᵢ[μ] (fun ω ↦ (X₂ ω, Y₂ ω)) := by
  refine (indepFun_iff_map_prod_eq_prod_map_map
    (mX₁.prodMk mY₁).aemeasurable (mX₂.prodMk mY₂).aemeasurable).mpr ?_
  let e₁ : (α₁ × α₂) × (β₁ × β₂) ≃ᵐ α₁ × (α₂ × (β₁ × β₂)) :=
    MeasurableEquiv.prodAssoc
  let e₂ : α₁ × (α₂ × (β₁ × β₂)) ≃ᵐ α₁ × ((α₂ × β₁) × β₂) :=
    (MeasurableEquiv.refl α₁).prodCongr MeasurableEquiv.prodAssoc.symm
  let e₃ : α₁ × ((α₂ × β₁) × β₂) ≃ᵐ α₁ × ((β₁ × α₂) × β₂) :=
    (MeasurableEquiv.refl α₁).prodCongr
      (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl β₂))
  let e₄ : α₁ × ((β₁ × α₂) × β₂) ≃ᵐ α₁ × (β₁ × (α₂ × β₂)) :=
    (MeasurableEquiv.refl α₁).prodCongr MeasurableEquiv.prodAssoc
  let e₅ : α₁ × (β₁ × (α₂ × β₂)) ≃ᵐ (α₁ × β₁) × (α₂ × β₂) :=
    MeasurableEquiv.prodAssoc.symm
  let e : (α₁ × α₂) × (β₁ × β₂) ≃ᵐ (α₁ × β₁) × (α₂ × β₂) :=
    e₁.trans (e₂.trans (e₃.trans (e₄.trans e₅)))
  have h1 : MeasurePreserving e₁ (((μ.map X₁).prod (μ.map X₂)).prod ((μ.map Y₁).prod (μ.map Y₂)))
      ((μ.map X₁).prod ((μ.map X₂).prod ((μ.map Y₁).prod (μ.map Y₂)))) :=
    measurePreserving_prodAssoc _ _ _
  have h2 : MeasurePreserving e₂
      ((μ.map X₁).prod ((μ.map X₂).prod ((μ.map Y₁).prod (μ.map Y₂))))
      ((μ.map X₁).prod (((μ.map X₂).prod (μ.map Y₁)).prod (μ.map Y₂))) :=
    (MeasurePreserving.id _).prod ((measurePreserving_prodAssoc _ _ _).symm _)
  have h3 : MeasurePreserving e₃
      ((μ.map X₁).prod (((μ.map X₂).prod (μ.map Y₁)).prod (μ.map Y₂)))
      ((μ.map X₁).prod (((μ.map Y₁).prod (μ.map X₂)).prod (μ.map Y₂))) :=
    (MeasurePreserving.id _).prod
      ((Measure.measurePreserving_swap).prod (MeasurePreserving.id _))
  have h4 : MeasurePreserving e₄
      ((μ.map X₁).prod (((μ.map Y₁).prod (μ.map X₂)).prod (μ.map Y₂)))
      ((μ.map X₁).prod ((μ.map Y₁).prod ((μ.map X₂).prod (μ.map Y₂)))) :=
    (MeasurePreserving.id _).prod (measurePreserving_prodAssoc _ _ _)
  have h5 : MeasurePreserving e₅
      ((μ.map X₁).prod ((μ.map Y₁).prod ((μ.map X₂).prod (μ.map Y₂))))
      (((μ.map X₁).prod (μ.map Y₁)).prod ((μ.map X₂).prod (μ.map Y₂))) :=
    (measurePreserving_prodAssoc _ _ _).symm _
  have hmp : MeasurePreserving e
      (((μ.map X₁).prod (μ.map X₂)).prod ((μ.map Y₁).prod (μ.map Y₂)))
      (((μ.map X₁).prod (μ.map Y₁)).prod ((μ.map X₂).prod (μ.map Y₂))) :=
    h5.comp (h4.comp (h3.comp (h2.comp h1)))
  have hmap : μ.map (fun ω ↦ ((X₁ ω, Y₁ ω), (X₂ ω, Y₂ ω))) =
      (μ.map (fun ω ↦ ((X₁ ω, X₂ ω), (Y₁ ω, Y₂ ω)))).map e := by
    rw [Measure.map_map e.measurable ((mX₁.prodMk mX₂).prodMk (mY₁.prodMk mY₂))]; rfl
  rw [hmap, hXY.map_prod_eq_prod_map_map (mX₁.prodMk mX₂).aemeasurable
      (mY₁.prodMk mY₂).aemeasurable,
    hX.map_prod_eq_prod_map_map mX₁.aemeasurable mX₂.aemeasurable,
    hY.map_prod_eq_prod_map_map mY₁.aemeasurable mY₂.aemeasurable, hmp.map_eq,
    ← (hXY.comp measurable_fst measurable_fst).map_prod_eq_prod_map_map
      mX₁.aemeasurable mY₁.aemeasurable,
    ← (hXY.comp measurable_snd measurable_snd).map_prod_eq_prod_map_map
      mX₂.aemeasurable mY₂.aemeasurable]

/-- Coordinatewise $L^2(\mu)$, mean, and covariance of a random vector with multivariate Gaussian
law `multivariateGaussian (toLp 2 m) S`. -/
theorem moments_of_hasLaw_multivariateGaussian {Ω d : Type*} [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] {μ : Measure Ω} {X : Ω → d → ℝ} {m : d → ℝ} {S : Matrix d d ℝ}
    (hS : S.PosSemidef)
    (hLaw : HasLaw (fun ω ↦ toLp 2 (X ω)) (multivariateGaussian (toLp 2 m) S) μ) :
    (∀ i, MemLp (fun ω ↦ X ω i) 2 μ) ∧ vecMean μ X = m ∧ vecCov μ X = S := by
  have : IsProbabilityMeasure μ := hLaw.hasGaussianLaw.isProbabilityMeasure
  have hXi : ∀ i : d, HasLaw (fun ω ↦ X ω i) (gaussianReal (m i) (S i i).toNNReal) μ := fun i ↦
    (measurePreserving_eval_multivariateGaussian (μ := toLp 2 m) hS (i := i)).hasLaw.comp hLaw
  refine ⟨fun i ↦ (hXi i).hasGaussianLaw.memLp_two,
    funext fun i ↦ by rw [vecMean_apply, (hXi i).integral_eq, integral_id_gaussianReal], ?_⟩
  ext i j; rw [vecCov_apply]
  have hcov := covariance_map (μ := μ)
    (X := fun z : EuclideanSpace ℝ d ↦ z i) (Y := fun z : EuclideanSpace ℝ d ↦ z j)
    (Z := fun ω ↦ toLp 2 (X ω)) (by fun_prop) (by fun_prop) hLaw.aemeasurable
  simpa [Function.comp_def, hLaw.map_eq, covariance_eval_multivariateGaussian hS] using hcov.symm

/-- Negating a random vector preserves its covariance matrix `vecCov`. -/
theorem vecCov_neg {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (X : Ω → ι → ℝ) :
    vecCov μ (fun ω ↦ -X ω) = vecCov μ X := by
  ext i j
  simp only [vecCov_apply, Pi.neg_apply]
  change cov[-(fun ω ↦ X ω i), -(fun ω ↦ X ω j); μ] = _
  rw [covariance_neg_left, covariance_neg_right, neg_neg]

/-- Covariance of a difference of uncorrelated $L^2(\mu)$ random vectors. -/
theorem vecCov_sub_of_isVecUncorrelated {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ι → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 μ)
    (hXY : IsVecUncorrelated μ X Y) :
    vecCov μ (fun ω ↦ X ω - Y ω) = vecCov μ X + vecCov μ Y := by
  have hfun : (fun ω ↦ X ω - Y ω) = fun ω ↦ X ω + (-Y ω) := funext fun ω ↦ sub_eq_add_neg _ _
  rw [hfun, vecCov_add_of_isVecUncorrelated hX (Y := fun ω ↦ -Y ω) (fun i ↦ (hY i).neg)
    (isVecUncorrelated_neg_right hXY), vecCov_neg]

/-- Covariance of `M₁ *ᵥ X₁ - M₂ *ᵥ X₂` when `X₁` and `X₂` are independent $L^2(\mu)$ vectors. -/
theorem vecCov_mulVec_sub_mulVec_indep {Ω ι₁ ι₂ κ : Type*}
    [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M₁ : Matrix κ ι₁ ℝ) (M₂ : Matrix κ ι₂ ℝ)
    {X₁ : Ω → ι₁ → ℝ} {X₂ : Ω → ι₂ → ℝ}
    (hX₁ : ∀ i, MemLp (fun ω ↦ X₁ ω i) 2 μ) (hX₂ : ∀ j, MemLp (fun ω ↦ X₂ ω j) 2 μ)
    (h12 : X₁ ⟂ᵢ[μ] X₂) :
    vecCov μ (fun ω ↦ M₁ *ᵥ X₁ ω - M₂ *ᵥ X₂ ω) =
      M₁ * vecCov μ X₁ * M₁ᵀ + M₂ * vecCov μ X₂ * M₂ᵀ := by
  have hM₁ := memLp_mulVec M₁ hX₁
  have hM₂ := memLp_mulVec M₂ hX₂
  have hunc : IsVecUncorrelated μ (fun ω ↦ M₁ *ᵥ X₁ ω) (fun ω ↦ M₂ *ᵥ X₂ ω) :=
    isVecUncorrelated_mulVec_left hX₁ hM₂
      (isVecUncorrelated_mulVec_right hX₁ hX₂ (h12.isVecUncorrelated hX₁ hX₂) M₂) M₁
  rw [vecCov_sub_of_isVecUncorrelated hM₁ hM₂ hunc, vecCov_mulVec M₁ hX₁, vecCov_mulVec M₂ hX₂]

end MeasureHelpers

section LinearityAndMeasurability

variable {nx ny : Type*} [Fintype nx]

/-- Additivity of `noiseOnlyState` in `(x₀, w)`. -/
theorem noiseOnlyState_add (A : Matrix nx nx ℝ) (x₁ x₂ : nx → ℝ) (w₁ w₂ : ℕ → nx → ℝ)
    (t : ℕ) :
    noiseOnlyState A (x₁ + x₂) (w₁ + w₂) t =
      noiseOnlyState A x₁ w₁ t + noiseOnlyState A x₂ w₂ t := by
  induction t with
  | zero => simp [noiseOnlyState_zero]
  | succ t ih => simp only [noiseOnlyState_succ, ih, Pi.add_apply, Matrix.mulVec_add]; abel

/-- Positive homogeneity of `noiseOnlyState` in `(x₀, w)`. -/
theorem noiseOnlyState_smul (A : Matrix nx nx ℝ) (c : ℝ) (x₀ : nx → ℝ) (w : ℕ → nx → ℝ)
    (t : ℕ) : noiseOnlyState A (c • x₀) (c • w) t = c • noiseOnlyState A x₀ w t := by
  induction t with
  | zero => simp [noiseOnlyState_zero]
  | succ t ih => simp only [noiseOnlyState_succ, ih, Pi.smul_apply, Matrix.mulVec_smul, smul_add]

/-- Causal congruence of `noiseOnlyState` on `w s` for `s < t`. -/
theorem noiseOnlyState_congr_w (A : Matrix nx nx ℝ) (x₀ : nx → ℝ)
    {w₁ w₂ : ℕ → nx → ℝ} (t : ℕ) (hw : ∀ s < t, w₁ s = w₂ s) :
    noiseOnlyState A x₀ w₁ t = noiseOnlyState A x₀ w₂ t := by
  induction t with
  | zero => simp [noiseOnlyState_zero]
  | succ t ih =>
    simp only [noiseOnlyState_succ]
    rw [ih fun s hs ↦ hw s (Nat.lt_succ_of_lt hs), hw t (Nat.lt_succ_self t)]

/-- Additivity of `noiseOnlyOutput` in `(x₀, w, v)`. -/
theorem noiseOnlyOutput_add (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (x₁ x₂ : nx → ℝ) (w₁ w₂ : ℕ → nx → ℝ) (v₁ v₂ : ℕ → ny → ℝ) (t : ℕ) :
    noiseOnlyOutput A C (x₁ + x₂) (w₁ + w₂) (v₁ + v₂) t =
      noiseOnlyOutput A C x₁ w₁ v₁ t + noiseOnlyOutput A C x₂ w₂ v₂ t := by
  simp only [noiseOnlyOutput_apply, noiseOnlyState_add, Matrix.mulVec_add, Pi.add_apply]; abel

/-- Scalar homogeneity of `noiseOnlyOutput` in `(x₀, w, v)`. -/
theorem noiseOnlyOutput_smul (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (c : ℝ) (x₀ : nx → ℝ) (w : ℕ → nx → ℝ) (v : ℕ → ny → ℝ) (t : ℕ) :
    noiseOnlyOutput A C (c • x₀) (c • w) (c • v) t = c • noiseOnlyOutput A C x₀ w v t := by
  simp only [noiseOnlyOutput_apply, noiseOnlyState_smul, Matrix.mulVec_smul, Pi.smul_apply,
    smul_add]

/-- Causal congruence of `noiseOnlyOutput` on `w s` (`s < t`) and `v t`. -/
theorem noiseOnlyOutput_congr (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) (x₀ : nx → ℝ)
    {w₁ w₂ : ℕ → nx → ℝ} {v₁ v₂ : ℕ → ny → ℝ} (t : ℕ)
    (hw : ∀ s < t, w₁ s = w₂ s) (hv : v₁ t = v₂ t) :
    noiseOnlyOutput A C x₀ w₁ v₁ t = noiseOnlyOutput A C x₀ w₂ v₂ t := by
  simp only [noiseOnlyOutput_apply, noiseOnlyState_congr_w A x₀ t hw, hv]

/-- Additivity of `noiseOnlyFilteredState` in `(x₀, w, v)`. -/
theorem noiseOnlyFilteredState_add [Fintype ny] (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (F : Matrix nx ny ℝ) (x₁ x₂ : nx → ℝ) (w₁ w₂ : ℕ → nx → ℝ) (v₁ v₂ : ℕ → ny → ℝ) (t : ℕ) :
    noiseOnlyFilteredState A C F (x₁ + x₂) (w₁ + w₂) (v₁ + v₂) t =
      noiseOnlyFilteredState A C F x₁ w₁ v₁ t + noiseOnlyFilteredState A C F x₂ w₂ v₂ t := by
  induction t with
  | zero =>
    simp only [noiseOnlyFilteredState_zero, noiseOnlyOutput_add, Matrix.mulVec_add]
  | succ t ih =>
    simp only [noiseOnlyFilteredState_succ, ih, noiseOnlyOutput_add, Matrix.mulVec_add,
      Matrix.mulVec_sub]; abel

/-- Scalar homogeneity of `noiseOnlyFilteredState` in `(x₀, w, v)`. -/
theorem noiseOnlyFilteredState_smul [Fintype ny] (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (F : Matrix nx ny ℝ) (c : ℝ) (x₀ : nx → ℝ) (w : ℕ → nx → ℝ) (v : ℕ → ny → ℝ) (t : ℕ) :
    noiseOnlyFilteredState A C F (c • x₀) (c • w) (c • v) t =
      c • noiseOnlyFilteredState A C F x₀ w v t := by
  induction t with
  | zero =>
    simp only [noiseOnlyFilteredState_zero, noiseOnlyOutput_smul, Matrix.mulVec_smul]
  | succ t ih =>
    simp only [noiseOnlyFilteredState_succ, ih, noiseOnlyOutput_smul, Matrix.mulVec_smul]
    rw [← smul_sub, Matrix.mulVec_smul, ← smul_add]

/-- Causal congruence of `noiseOnlyFilteredState` on `w s` (`s < t`) and `v s` (`s ≤ t`). -/
theorem noiseOnlyFilteredState_congr [Fintype ny] (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (F : Matrix nx ny ℝ) (x₀ : nx → ℝ) {w₁ w₂ : ℕ → nx → ℝ} {v₁ v₂ : ℕ → ny → ℝ} (t : ℕ)
    (hw : ∀ s < t, w₁ s = w₂ s) (hv : ∀ s ≤ t, v₁ s = v₂ s) :
    noiseOnlyFilteredState A C F x₀ w₁ v₁ t = noiseOnlyFilteredState A C F x₀ w₂ v₂ t := by
  induction t with
  | zero =>
    simp only [noiseOnlyFilteredState_zero]
    rw [noiseOnlyOutput_congr A C x₀ 0 (fun _ hs ↦ False.elim (Nat.not_lt_zero _ hs)) (hv 0 le_rfl)]
  | succ t ih =>
    simp only [noiseOnlyFilteredState_succ]
    rw [ih (fun s hs ↦ hw s (Nat.lt_succ_of_lt hs)) (fun s hs ↦ hv s (Nat.le_succ_of_le hs)),
      noiseOnlyOutput_congr A C x₀ (t + 1) hw (hv (t + 1) le_rfl)]

/-- Additivity of `noiseOnlyError` in `(x₀, w, v)`. -/
theorem noiseOnlyError_add [Fintype ny] (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (F : Matrix nx ny ℝ) (x₁ x₂ : nx → ℝ) (w₁ w₂ : ℕ → nx → ℝ) (v₁ v₂ : ℕ → ny → ℝ) (t : ℕ) :
    noiseOnlyError A C F (x₁ + x₂) (w₁ + w₂) (v₁ + v₂) t =
      noiseOnlyError A C F x₁ w₁ v₁ t + noiseOnlyError A C F x₂ w₂ v₂ t := by
  simp only [noiseOnlyError_apply, noiseOnlyState_add, noiseOnlyFilteredState_add]; abel

/-- Scalar homogeneity of `noiseOnlyError` in `(x₀, w, v)`. -/
theorem noiseOnlyError_smul [Fintype ny] (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (F : Matrix nx ny ℝ) (c : ℝ) (x₀ : nx → ℝ) (w : ℕ → nx → ℝ) (v : ℕ → ny → ℝ) (t : ℕ) :
    noiseOnlyError A C F (c • x₀) (c • w) (c • v) t = c • noiseOnlyError A C F x₀ w v t := by
  simp only [noiseOnlyError_apply, noiseOnlyState_smul, noiseOnlyFilteredState_smul, smul_sub]

/-- Causal congruence of `noiseOnlyError` on `w s` (`s < t`) and `v s` (`s ≤ t`). -/
theorem noiseOnlyError_congr [Fintype ny] (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (F : Matrix nx ny ℝ) (x₀ : nx → ℝ) {w₁ w₂ : ℕ → nx → ℝ} {v₁ v₂ : ℕ → ny → ℝ} (t : ℕ)
    (hw : ∀ s < t, w₁ s = w₂ s) (hv : ∀ s ≤ t, v₁ s = v₂ s) :
    noiseOnlyError A C F x₀ w₁ v₁ t = noiseOnlyError A C F x₀ w₂ v₂ t := by
  simp only [noiseOnlyError_apply, noiseOnlyState_congr_w A x₀ t hw,
    noiseOnlyFilteredState_congr A C F x₀ t hw hv]

/-- Additivity of `noiseOnlyInnov` in `(x₀, w, v)`. -/
theorem noiseOnlyInnov_add [Fintype ny] (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (F : Matrix nx ny ℝ) (x₁ x₂ : nx → ℝ) (w₁ w₂ : ℕ → nx → ℝ) (v₁ v₂ : ℕ → ny → ℝ) (t : ℕ) :
    noiseOnlyInnov A C F (x₁ + x₂) (w₁ + w₂) (v₁ + v₂) t =
      noiseOnlyInnov A C F x₁ w₁ v₁ t + noiseOnlyInnov A C F x₂ w₂ v₂ t := by
  simp only [noiseOnlyInnov_apply, noiseOnlyOutput_add, noiseOnlyFilteredState_add,
    Matrix.mulVec_add, Matrix.mulVec_sub]; abel

/-- Scalar homogeneity of `noiseOnlyInnov` in `(x₀, w, v)`. -/
theorem noiseOnlyInnov_smul [Fintype ny] (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (F : Matrix nx ny ℝ) (c : ℝ) (x₀ : nx → ℝ) (w : ℕ → nx → ℝ) (v : ℕ → ny → ℝ) (t : ℕ) :
    noiseOnlyInnov A C F (c • x₀) (c • w) (c • v) t = c • noiseOnlyInnov A C F x₀ w v t := by
  simp only [noiseOnlyInnov_apply, noiseOnlyOutput_smul, noiseOnlyFilteredState_smul,
    Matrix.mulVec_smul]
  rw [← smul_sub, Matrix.mulVec_smul]

/-- Causal congruence of `noiseOnlyInnov` on `w s` (`s ≤ t`) and `v s` (`s ≤ t + 1`). -/
theorem noiseOnlyInnov_congr [Fintype ny] (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (F : Matrix nx ny ℝ) (x₀ : nx → ℝ) {w₁ w₂ : ℕ → nx → ℝ} {v₁ v₂ : ℕ → ny → ℝ} (t : ℕ)
    (hw : ∀ s ≤ t, w₁ s = w₂ s) (hv : ∀ s ≤ t + 1, v₁ s = v₂ s) :
    noiseOnlyInnov A C F x₀ w₁ v₁ t = noiseOnlyInnov A C F x₀ w₂ v₂ t := by
  simp only [noiseOnlyInnov_apply]
  rw [noiseOnlyOutput_congr A C x₀ (t + 1) (fun s hs ↦ hw s (Nat.le_of_lt_succ hs))
      (hv (t + 1) le_rfl),
    noiseOnlyFilteredState_congr A C F x₀ t (fun s hs ↦ hw s (Nat.le_of_lt hs))
      (fun s hs ↦ hv s (Nat.le_succ_of_le hs))]

/-- Causal congruence of `noiseOnlyOutputPrefix` on `w s` (`s < t`) and `v s` (`s ≤ t`). -/
theorem noiseOnlyOutputPrefix_congr (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (x₀ : nx → ℝ) {w₁ w₂ : ℕ → nx → ℝ} {v₁ v₂ : ℕ → ny → ℝ} (t : ℕ)
    (hw : ∀ s < t, w₁ s = w₂ s) (hv : ∀ s ≤ t, v₁ s = v₂ s) :
    noiseOnlyOutputPrefix A C x₀ w₁ v₁ t = noiseOnlyOutputPrefix A C x₀ w₂ v₂ t := by
  funext s; simp only [noiseOnlyOutputPrefix_apply]
  exact noiseOnlyOutput_congr A C x₀ s.1
    (fun r hr ↦ hw r (lt_of_lt_of_le hr (Nat.le_of_lt_succ s.2))) (hv s.1 (Nat.le_of_lt_succ s.2))

private lemma measurable_mulVec_const' {Ω ι κ : Type*} [Fintype ι] [MeasurableSpace Ω]
    (M : Matrix κ ι ℝ) {f : Ω → ι → ℝ} (hf : Measurable f) : Measurable (fun ω ↦ M *ᵥ f ω) :=
  measurable_pi_iff.mpr fun _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul ((measurable_pi_apply j).comp hf)

/-- Measurability of `noiseOnlyState` given measurable `(x₀, w)`. -/
theorem measurable_noiseOnlyState {Ω : Type*} [MeasurableSpace Ω] (A : Matrix nx nx ℝ)
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} (hx₀ : Measurable x₀) (hw : ∀ t, Measurable (w t))
    (t : ℕ) : Measurable (fun ω ↦ noiseOnlyState A (x₀ ω) (fun s ↦ w s ω) t) := by
  induction t with
  | zero => simpa [noiseOnlyState_zero] using hx₀
  | succ t ih => simp_rw [noiseOnlyState_succ]; exact (measurable_mulVec_const' A ih).add (hw t)

/-- Measurability of `noiseOnlyOutput` given measurable `(x₀, w, v)`. -/
theorem measurable_noiseOnlyOutput {Ω : Type*} [MeasurableSpace Ω] (A : Matrix nx nx ℝ)
    (C : Matrix ny nx ℝ) {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hx₀ : Measurable x₀) (hw : ∀ t, Measurable (w t)) (hv : ∀ t, Measurable (v t)) (t : ℕ) :
    Measurable (fun ω ↦ noiseOnlyOutput A C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) := by
  simp_rw [noiseOnlyOutput_apply]
  exact (measurable_mulVec_const' C (measurable_noiseOnlyState A hx₀ hw t)).add (hv t)

/-- Measurability of `noiseOnlyOutputPrefix` given measurable `(x₀, w, v)`. -/
theorem measurable_noiseOnlyOutputPrefix {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ}
    {v : ℕ → Ω → ny → ℝ} (hx₀ : Measurable x₀) (hw : ∀ t, Measurable (w t))
    (hv : ∀ t, Measurable (v t)) (t : ℕ) :
    Measurable (fun ω ↦ noiseOnlyOutputPrefix A C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) :=
  measurable_pi_iff.mpr fun s ↦ by
    simp_rw [noiseOnlyOutputPrefix_apply]
    exact measurable_noiseOnlyOutput A C hx₀ hw hv s.1

/-- Measurability of `noiseOnlyFilteredState` given measurable `(x₀, w, v)`. -/
theorem measurable_noiseOnlyFilteredState [Fintype ny] {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) (F : Matrix nx ny ℝ)
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hx₀ : Measurable x₀) (hw : ∀ t, Measurable (w t)) (hv : ∀ t, Measurable (v t)) (t : ℕ) :
    Measurable (fun ω ↦ noiseOnlyFilteredState A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) := by
  induction t with
  | zero =>
    simp_rw [noiseOnlyFilteredState_zero]
    exact measurable_mulVec_const' F (measurable_noiseOnlyOutput A C hx₀ hw hv 0)
  | succ t ih =>
    simp_rw [noiseOnlyFilteredState_succ]
    have hxp := measurable_mulVec_const' A ih
    exact hxp.add (measurable_mulVec_const' F
      ((measurable_noiseOnlyOutput A C hx₀ hw hv (t + 1)).sub (measurable_mulVec_const' C hxp)))

/-- Measurability of `noiseOnlyError` given measurable `(x₀, w, v)`. -/
theorem measurable_noiseOnlyError [Fintype ny] {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) (F : Matrix nx ny ℝ)
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hx₀ : Measurable x₀) (hw : ∀ t, Measurable (w t)) (hv : ∀ t, Measurable (v t)) (t : ℕ) :
    Measurable (fun ω ↦ noiseOnlyError A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) := by
  simp_rw [noiseOnlyError_apply]
  exact (measurable_noiseOnlyState A hx₀ hw t).sub
    (measurable_noiseOnlyFilteredState A C F hx₀ hw hv t)

/-- Measurability of `noiseOnlyInnov` given measurable `(x₀, w, v)`. -/
theorem measurable_noiseOnlyInnov [Fintype ny] {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) (F : Matrix nx ny ℝ)
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hx₀ : Measurable x₀) (hw : ∀ t, Measurable (w t)) (hv : ∀ t, Measurable (v t)) (t : ℕ) :
    Measurable (fun ω ↦ noiseOnlyInnov A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t) := by
  simp_rw [noiseOnlyInnov_apply]
  exact measurable_mulVec_const' F ((measurable_noiseOnlyOutput A C hx₀ hw hv (t + 1)).sub
    (measurable_mulVec_const' C (measurable_mulVec_const' A
      (measurable_noiseOnlyFilteredState A C F hx₀ hw hv t))))

/-- Coordinatewise $L^2(\mu)$ membership of `noiseOnlyState`. -/
theorem memLp_noiseOnlyState {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : Matrix nx nx ℝ) {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ}
    (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 μ) (hw : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (t : ℕ) (i : nx) :
    MemLp (fun ω ↦ noiseOnlyState A (x₀ ω) (fun s ↦ w s ω) t i) 2 μ := by
  induction t generalizing i with
  | zero => simpa [noiseOnlyState_zero] using hx₀ i
  | succ t ih => simp only [noiseOnlyState_succ,
    Pi.add_apply]; exact (memLp_mulVec A ih i).add (hw t i)

/-- Coordinatewise $L^2(\mu)$ membership of `noiseOnlyOutput`. -/
theorem memLp_noiseOnlyOutput {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 μ) (hw : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (hv : ∀ k j, MemLp (fun ω ↦ v k ω j) 2 μ) (t : ℕ) (j : ny) :
    MemLp (fun ω ↦ noiseOnlyOutput A C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t j) 2 μ := by
  simp only [noiseOnlyOutput_apply, Pi.add_apply]
  exact (memLp_mulVec C (memLp_noiseOnlyState A hx₀ hw t) j).add (hv t j)

/-- Coordinatewise $L^2(\mu)$ membership of `noiseOnlyFilteredState`. -/
theorem memLp_noiseOnlyFilteredState [Fintype ny] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (F : Matrix nx ny ℝ) {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 μ) (hw : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (hv : ∀ k j, MemLp (fun ω ↦ v k ω j) 2 μ) (t : ℕ) (i : nx) :
    MemLp (fun ω ↦ noiseOnlyFilteredState A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t i)
      2 μ := by
  induction t generalizing i with
  | zero =>
    simp only [noiseOnlyFilteredState_zero]
    exact memLp_mulVec F (memLp_noiseOnlyOutput A C hx₀ hw hv 0) i
  | succ t ih =>
    simp only [noiseOnlyFilteredState_succ, Pi.add_apply]
    have hxp := memLp_mulVec A ih
    have hres := fun j ↦ (memLp_noiseOnlyOutput A C hx₀ hw hv (t + 1) j).sub (memLp_mulVec C hxp j)
    exact (hxp i).add (memLp_mulVec F hres i)

/-- Coordinatewise $L^2(\mu)$ membership of `noiseOnlyError`. -/
theorem memLp_noiseOnlyError [Fintype ny] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) (F : Matrix nx ny ℝ)
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 μ) (hw : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (hv : ∀ k j, MemLp (fun ω ↦ v k ω j) 2 μ) (t : ℕ) (i : nx) :
    MemLp (fun ω ↦ noiseOnlyError A C F (x₀ ω) (fun s ↦ w s ω) (fun s ↦ v s ω) t i) 2 μ := by
  simp only [noiseOnlyError_apply, Pi.sub_apply]
  exact (memLp_noiseOnlyState A hx₀ hw t i).sub (memLp_noiseOnlyFilteredState A C F hx₀ hw hv t i)

end LinearityAndMeasurability

section CausalIndependence

/-- Under `IsGaussianLQGShocks`, the past shock prefix `((x₀, w_{< t}), v_{≤ t})` is independent
of the future shock pair `(w_t, v_{t + 1})`. -/
theorem indepFun_past_future {nx ny Ω Ωaux : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    [MeasurableSpace Ω] [MeasurableSpace Ωaux]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S SigmaW : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    {aux : Ω → Ωaux} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v) (t : ℕ) :
    IndepFun (fun ω ↦ ((x₀ ω, fun s : Fin t ↦ w s.1 ω), fun s : Fin (t + 1) ↦ v s.1 ω))
      (fun ω ↦ (w t ω, v (t + 1) ω)) μ := by
  let S_xw : Finset (Option ℕ) :=
    insert none ((Finset.range t).map ⟨some, Option.some_injective _⟩)
  have hdisj₁ : Disjoint S_xw {some t} := by
    rw [Finset.disjoint_singleton_right]; simp [S_xw]
  let Xxw : Option ℕ → Ω → nx → ℝ := fun o ω ↦ Option.elim o (x₀ ω) (fun s ↦ w s ω)
  have hXxw_ind : iIndepFun Xxw μ := by
    convert hshocks.indep_x₀_w using 1
    funext o ω; rcases o with _ | s <;> rfl
  have hf_meas : ∀ o : Option ℕ, Measurable (Xxw o) := by
    rintro (_ | s) <;> [exact hshocks.measurable_x₀; exact hshocks.measurable_w s]
  have hX : IndepFun (fun ω (a : S_xw) ↦ Option.elim a.1 (x₀ ω) (fun s ↦ w s ω)) (w t) μ := by
    have hcomp := (hXxw_ind.indepFun_finset S_xw {some t} hdisj₁ hf_meas).comp
      measurable_id (measurable_pi_apply ⟨some t, Finset.mem_singleton_self _⟩)
    simpa only [Function.comp_def, id_eq, Xxw, Option.elim_some] using hcomp
  let S_v := Finset.range (t + 1)
  have hY : IndepFun (fun ω (s : S_v) ↦ v s.1 ω) (v (t + 1)) μ := by
    have hcomp := (hshocks.indep_v.indepFun_finset S_v {t + 1} (by simp [S_v])
      hshocks.measurable_v).comp
      measurable_id (measurable_pi_apply ⟨t + 1, Finset.mem_singleton_self _⟩)
    simpa only [Function.comp_def, id_eq] using hcomp
  have hmX₁ : Measurable (fun ω (a : S_xw) ↦ Option.elim a.1 (x₀ ω) (fun s ↦ w s ω)) :=
    measurable_pi_iff.mpr fun a ↦ by
      rcases a with ⟨_ | s, _⟩ <;> [exact hshocks.measurable_x₀; exact hshocks.measurable_w s]
  have hmY₁ : Measurable (fun ω (s : S_v) ↦ v s.1 ω) :=
    measurable_pi_iff.mpr fun s ↦ hshocks.measurable_v s.1
  let ψ₁ : (nx → ℝ) × (ℕ → nx → ℝ) → (S_xw → nx → ℝ) × (nx → ℝ) :=
    fun p ↦ (fun a ↦ Option.elim a.1 p.1 p.2, p.2 t)
  let ψ₂ : (ℕ → ny → ℝ) → (S_v → ny → ℝ) × (ny → ℝ) :=
    fun q ↦ (fun s ↦ q s.1, q (t + 1))
  have hψ₁ : Measurable ψ₁ :=
    (measurable_pi_iff.mpr fun a ↦ by
      rcases a with ⟨_ | s, _⟩ <;>
        [exact measurable_fst; exact (measurable_pi_apply s).comp measurable_snd]).prodMk
      ((measurable_pi_apply t).comp measurable_snd)
  have hψ₂ : Measurable ψ₂ :=
    (measurable_pi_iff.mpr fun s ↦ measurable_pi_apply s.1).prodMk (measurable_pi_apply (t + 1))
  have hprod : (fun ω ↦ (fun a : S_xw ↦ Option.elim a.1 (x₀ ω) (fun s ↦ w s ω),
      fun s : S_v ↦ v s.1 ω)) ⟂ᵢ[μ] fun ω ↦ (w t ω, v (t + 1) ω) := by
    simpa only [Function.comp_def, ψ₁, ψ₂] using
      indepFun_prod_of_indepFun_prod hmX₁ (hshocks.measurable_w t)
        hmY₁ (hshocks.measurable_v (t + 1)) hX hY (hshocks.indep_x₀w_v.comp hψ₁ hψ₂)
  have hnone : (none : Option ℕ) ∈ S_xw := Finset.mem_insert_self _ _
  let φ : (S_xw → nx → ℝ) × (S_v → ny → ℝ) →
      ((nx → ℝ) × (Fin t → nx → ℝ)) × (Fin (t + 1) → ny → ℝ) :=
    fun p ↦ ((p.1 ⟨none, hnone⟩, fun s : Fin t ↦
      p.1 ⟨some s.1, Finset.mem_insert_of_mem (Finset.mem_map.mpr
        ⟨s.1, Finset.mem_range.mpr s.2, rfl⟩)⟩),
      fun s : Fin (t + 1) ↦ p.2 ⟨s.1, Finset.mem_range.mpr s.2⟩)
  have hφ : Measurable φ :=
    (((measurable_pi_apply _).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_fst)).prodMk
      (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_snd)
  simpa only [Function.comp_def, id_eq, φ, Option.elim_none, Option.elim_some] using
    hprod.comp hφ measurable_id

/-- Under `IsGaussianLQGShocks`, the shock prefix `((x₀, w_{≤ t}), v_{≤ t})` is independent
of `v (t + 1)`. -/
theorem indepFun_past_v {nx ny Ω Ωaux : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    [MeasurableSpace Ω] [MeasurableSpace Ωaux]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S SigmaW : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    {aux : Ω → Ωaux} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → ny → ℝ}
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v) (t : ℕ) :
    IndepFun (fun ω ↦ ((x₀ ω, fun s : Fin (t + 1) ↦ w s.1 ω), fun s : Fin (t + 1) ↦ v s.1 ω))
      (v (t + 1)) μ := by
  let S_le := Finset.range (t + 1)
  have h12 : IndepFun (fun ω (s : S_le) ↦ v s.1 ω) (v (t + 1)) μ := by
    have hcomp := (hshocks.indep_v.indepFun_finset S_le {t + 1} (by simp [S_le])
      hshocks.measurable_v).comp
      measurable_id (measurable_pi_apply ⟨t + 1, Finset.mem_singleton_self _⟩)
    simpa only [Function.comp_def, id_eq] using hcomp
  have hm1 : Measurable (fun ω (s : S_le) ↦ v s.1 ω) :=
    measurable_pi_iff.mpr fun s ↦ hshocks.measurable_v s.1
  have hmY : Measurable (fun ω ↦ (x₀ ω, fun s ↦ w s ω)) :=
    hshocks.measurable_x₀.prodMk (measurable_pi_iff.mpr hshocks.measurable_w)
  have h12Y : IndepFun (fun ω ↦ (fun s : S_le ↦ v s.1 ω, v (t + 1) ω))
      (fun ω ↦ (x₀ ω, fun s ↦ w s ω)) μ := by
    exact hshocks.indep_x₀w_v.symm.comp
      ((measurable_pi_iff.mpr fun (s : S_le) ↦ measurable_pi_apply s.1).prodMk
        (measurable_pi_apply (t + 1)))
      measurable_id
  have hprod := indepFun_prod_of_indepFun hm1 (hshocks.measurable_v (t + 1)) hmY h12 h12Y
  let φ : (S_le → ny → ℝ) × ((nx → ℝ) × (ℕ → nx → ℝ)) →
      ((nx → ℝ) × (Fin (t + 1) → nx → ℝ)) × (Fin (t + 1) → ny → ℝ) :=
    fun p ↦ ((p.2.1, fun s : Fin (t + 1) ↦ p.2.2 s.1),
      fun s : Fin (t + 1) ↦ p.1 ⟨s.1, Finset.mem_range.mpr s.2⟩)
  have hφ : Measurable φ :=
    ((measurable_fst.comp measurable_snd).prodMk
      (measurable_pi_iff.mpr fun s ↦
        (measurable_pi_apply s.1).comp (measurable_snd.comp measurable_snd))).prodMk
      (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_fst)
  simpa only [Function.comp_def, id_eq, φ] using hprod.comp hφ measurable_id

end CausalIndependence

end Optimization
