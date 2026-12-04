/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomWalk.PoissonBoundary.Boundary

import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Uniqueness of the Poisson Boundary

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module proves
Furman's uniqueness theorem for the Poisson boundary of a countable symmetric measured group
$(\Gamma, p)$: any two standard Borel $(\Gamma, p)$-spaces $(B_1, m_1)$ and $(B_2, m_2)$
satisfying isometric surjectivity of the Poisson transform and pathwise boundary convergence admit
$\Gamma$-invariant Borel conull subsets $U_1 \subseteq B_1$ and $U_2 \subseteq B_2$ together with
a $\Gamma$-equivariant measure-preserving Borel isomorphism $e : U_1 \simeq^m U_2$. It also gives
an explicit Poisson boundary realization on $\mathrm{Multiplicative}(\mathbb{Z}/2)$.

## Main results

- `PaperLib.ProbabilityTheory.poissonBoundary_unique`: uniqueness up to $\Gamma$-equivariant
  measure-preserving Borel isomorphism on conull invariant subsets from the unbundled Poisson
  boundary properties.
- `PaperLib.ProbabilityTheory.exists_conull_equiv_of_poissonBoundary`: uniqueness for any two
  realizations satisfying `ProbabilityTheory.IsPoissonBoundary`.
- `PaperLib.ProbabilityTheory.isPoissonBoundary_zmod2_unit`: concrete Poisson boundary realization
  on `Multiplicative (ZMod 2)` with uniform step measure and one-point boundary `Unit`.

## References

- A. Furman, *Random walks on groups and random transformations*, in
  *Handbook of Dynamical Systems*, Vol. 1A, North-Holland, 2002, pp. 931–1014,
  doi:10.1016/s1874-575x(02)80014-5.
- V. A. Kaimanovich and A. M. Vershik, *Random walks on discrete groups: boundary and entropy*,
  *Ann. Probab.* **11** (1983), no. 3, 457–490, doi:10.1214/aop/1176993497.
- V. A. Kaimanovich, *The Poisson formula for groups with hyperbolic properties*,
  *Ann. of Math.* (2) **152** (2000), no. 3, 659–692, doi:10.2307/2661351.
- W. Woess, *Random Walks on Infinite Graphs and Groups*, Cambridge Tracts in Mathematics 138,
  Cambridge University Press, 2000, doi:10.1017/cbo9780511470967.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  doi:10.1007/978-3-030-61871-1.

## Tags

Poisson boundary, random walk, harmonic function, stationary measure, Furman uniqueness
-/

public section

noncomputable section

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

section Helpers

private def boundedRealEmbedding (B : Type*) [MeasurableSpace B] [StandardBorelSpace B] :
    B → ℝ :=
  fun b ↦ (unitInterval.sigmoid (embeddingReal B b) : ℝ)

private lemma measurableEmbedding_boundedRealEmbedding
    (B : Type*) [MeasurableSpace B] [StandardBorelSpace B] :
    MeasurableEmbedding (boundedRealEmbedding B) :=
  (MeasurableEmbedding.subtype_coe measurableSet_Icc).comp
    (measurableEmbedding_sigmoid_comp_embeddingReal B)

private lemma abs_boundedRealEmbedding_le_one
    (B : Type*) [MeasurableSpace B] [StandardBorelSpace B] (b : B) :
    |boundedRealEmbedding B b| ≤ 1 := by
  have h1 : (0 : ℝ) ≤ unitInterval.sigmoid (embeddingReal B b) :=
    (unitInterval.sigmoid (embeddingReal B b)).2.1
  have h2 : (unitInterval.sigmoid (embeddingReal B b) : ℝ) ≤ 1 :=
    (unitInterval.sigmoid (embeddingReal B b)).2.2
  exact abs_le.mpr ⟨by dsimp only [boundedRealEmbedding]; linarith, h2⟩

private lemma measurableSet_ne_of_injective_measurable {α B : Type*}
    [MeasurableSpace α] [MeasurableSpace B]
    {φ : B → ℝ} (hφ : Measurable φ) {f g : α → B}
    (hf : Measurable f) (hg : Measurable g) (hinj : Function.Injective φ) :
    MeasurableSet {x : α | f x ≠ g x} := by
  have heq : {x : α | f x ≠ g x} = {x : α | φ (f x) ≠ φ (g x)} := by
    ext x
    simp [hinj.eq_iff]
  rw [heq]
  exact (measurableSet_eq_fun (hφ.comp hf) (hφ.comp hg)).compl

private def smulBoundedLp {Γ B : Type*} [MeasurableSpace B] [SMul Γ B]
    [MeasurableConstSMul Γ B] (m : Measure B) [IsFiniteMeasure m] (φ : B → ℝ)
    (hφm : Measurable φ) (hφb : ∀ b, |φ b| ≤ 1) (γ : Γ) : Lp ℝ ⊤ m :=
  (MemLp.of_bound (hφm.comp (measurable_const_smul γ)).aestronglyMeasurable 1
    (ae_of_all m fun b ↦ hφb (γ • b))).toLp (fun b ↦ φ (γ • b))

private lemma ae_embedding_smul_eq {Γ B₁ B₂ : Type*} [Group Γ] [MeasurableSpace Γ]
    [MeasurableSpace B₁] [MulAction Γ B₁] [MeasurableConstSMul Γ B₁]
    [MeasurableSpace B₂] [SMul Γ B₂]
    {p : Measure Γ} {m₁ : Measure B₁} [IsFiniteMeasure m₁] {m₂ : Measure B₂}
    {φ₁ : B₁ → ℝ} (hφ₁m : Measurable φ₁) (hφ₁b : ∀ b₁, |φ₁ b₁| ≤ 1)
    {G₂ : Γ → Lp ℝ ⊤ m₂}
    (hG₂_eq : ∀ γ : Γ,
      poissonTransform (Γ := Γ) m₂ (G₂ γ) =
        poissonTransform m₁ (smulBoundedLp m₁ φ₁ hφ₁m hφ₁b γ))
    {Ω₁ Ω₂ : Set (ℕ → Γ)} {Z₁ : (ℕ → Γ) → B₁} {Z₂ : (ℕ → Γ) → B₂}
    (hΩ₁c : (Measure.infinitePi fun _ : ℕ ↦ p) Ω₁ᶜ = 0)
    (hΩ₂c : (Measure.infinitePi fun _ : ℕ ↦ p) Ω₂ᶜ = 0)
    (hZ₁m : Measurable Z₁) (hZ₁map : (Measure.infinitePi fun _ : ℕ ↦ p).map Z₁ = m₁)
    (hconvΩ₁ : ∀ ω ∈ Ω₁, ∀ γ : Γ,
      Tendsto (fun n ↦
          poissonTransform m₁ (smulBoundedLp m₁ φ₁ hφ₁m hφ₁b γ) (groupWalk n ω))
        atTop (𝓝 ((smulBoundedLp m₁ φ₁ hφ₁m hφ₁b γ) (Z₁ ω))))
    (hconvΩ₂ : ∀ ω ∈ Ω₂, ∀ γ : Γ,
      Tendsto (fun n ↦ poissonTransform m₂ (G₂ γ) (groupWalk n ω))
        atTop (𝓝 ((G₂ γ) (Z₂ ω))))
    (γ : Γ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ p), φ₁ (γ • Z₁ ω) = (G₂ γ) (Z₂ ω) := by
  let P := Measure.infinitePi fun _ : ℕ ↦ p
  have hae_F₁ : ∀ᵐ ω ∂P, (smulBoundedLp m₁ φ₁ hφ₁m hφ₁b γ) (Z₁ ω) = φ₁ (γ • Z₁ ω) := by
    have hm_ae : ⇑(smulBoundedLp m₁ φ₁ hφ₁m hφ₁b γ) =ᵐ[m₁] fun b₁ ↦ φ₁ (γ • b₁) :=
      MemLp.coeFn_toLp _
    have h_ae : ∀ᵐ b₁ ∂(P.map Z₁),
        (smulBoundedLp m₁ φ₁ hφ₁m hφ₁b γ) b₁ = φ₁ (γ • b₁) := by
      rwa [hZ₁map]
    exact ae_of_ae_map hZ₁m.aemeasurable h_ae
  have hae_Ω : ∀ᵐ ω ∂P, ω ∈ Ω₁ ∩ Ω₂ := by
    rw [ae_iff]
    simp only [Set.mem_inter_iff, not_and_or, Set.ofPred_or]
    exact measure_union_null hΩ₁c hΩ₂c
  filter_upwards [hae_F₁, hae_Ω] with ω hF₁_ω ⟨hω₁, hω₂⟩
  have ht₁ := hconvΩ₁ ω hω₁ γ
  have ht₂ := hconvΩ₂ ω hω₂ γ
  have heq_seq :
      (fun n ↦ poissonTransform m₁ (smulBoundedLp m₁ φ₁ hφ₁m hφ₁b γ) (groupWalk n ω)) =
      (fun n ↦ poissonTransform m₂ (G₂ γ) (groupWalk n ω)) := by
    ext n
    rw [hG₂_eq γ]
  rw [heq_seq] at ht₁
  rw [← hF₁_ω]
  exact tendsto_nhds_unique ht₁ ht₂

private def pullInvMap {B₁ B₂ : Type*} [MeasurableSpace B₁] [Nonempty B₁]
    (φ₁ : B₁ → ℝ) (hφ₁ : MeasurableEmbedding φ₁) (b₁₀ : B₁) (g : B₂ → ℝ) : B₂ → B₁ :=
  fun b₂ ↦ @ite _ (g b₂ ∈ Set.range φ₁) (Classical.propDecidable _) (hφ₁.invFun (g b₂)) b₁₀

private lemma measurable_pullInvMap {B₁ B₂ : Type*} [MeasurableSpace B₁] [MeasurableSpace B₂]
    [Nonempty B₁] (φ₁ : B₁ → ℝ) (hφ₁ : MeasurableEmbedding φ₁) (b₁₀ : B₁)
    {g : B₂ → ℝ} (hg : Measurable g) :
    Measurable (pullInvMap φ₁ hφ₁ b₁₀ g) :=
  Measurable.ite (hφ₁.measurableSet_range.preimage hg)
    (hφ₁.measurable_invFun.comp hg) measurable_const

private lemma ae_pullInvMap_comp {Ω B₁ B₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace B₁] [Nonempty B₁]
    {P : Measure Ω} {φ₁ : B₁ → ℝ} (hφ₁ : MeasurableEmbedding φ₁) (b₁₀ : B₁)
    {g : B₂ → ℝ} {Z₁ : Ω → B₁} {Z₂ : Ω → B₂}
    (hfg : ∀ᵐ ω ∂P, φ₁ (Z₁ ω) = g (Z₂ ω)) :
    (pullInvMap φ₁ hφ₁ b₁₀ g ∘ Z₂) =ᵐ[P] Z₁ := by
  filter_upwards [hfg] with ω hω
  have hmem : g (Z₂ ω) ∈ Set.range φ₁ := ⟨Z₁ ω, hω⟩
  dsimp only [Function.comp_apply, pullInvMap]
  split_ifs
  rw [← hω, hφ₁.leftInverse_invFun]

private lemma ae_comp_eq_id_of_ae_walk {Ω B₁ B₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace B₁] [MeasurableSpace B₂]
    {P : Measure Ω} {m₁ : Measure B₁} {Z₁ : Ω → B₁} {Z₂ : Ω → B₂}
    (hZ₁m : Measurable Z₁) (hZ₁map : P.map Z₁ = m₁)
    {φ₁ : B₁ → ℝ} (hφ₁ : MeasurableEmbedding φ₁)
    {ψ₁₂ : B₁ → B₂} {ψ₂₁ : B₂ → B₁}
    (hψ₁₂m : Measurable ψ₁₂) (hψ₂₁m : Measurable ψ₂₁)
    (hψ₁₂_Z : (ψ₁₂ ∘ Z₁) =ᵐ[P] Z₂) (hψ₂₁_Z : (ψ₂₁ ∘ Z₂) =ᵐ[P] Z₁) :
    (ψ₂₁ ∘ ψ₁₂) =ᵐ[m₁] id := by
  have hmeas_bad : MeasurableSet {b₁ : B₁ | ¬ (ψ₂₁ ∘ ψ₁₂) b₁ = id b₁} :=
    measurableSet_ne_of_injective_measurable hφ₁.measurable
      (hψ₂₁m.comp hψ₁₂m) measurable_id hφ₁.injective
  rw [EventuallyEq, ae_iff, ← hZ₁map, Measure.map_apply hZ₁m hmeas_bad]
  have hae_P : ∀ᵐ ω ∂P, (ψ₂₁ ∘ ψ₁₂) (Z₁ ω) = id (Z₁ ω) := by
    filter_upwards [hψ₁₂_Z, hψ₂₁_Z] with ω h12 h21
    simp only [Function.comp_apply, id_eq] at h12 h21 ⊢
    rw [h12, h21]
  exact ae_iff.mp hae_P

private lemma norm_le_poissonTransformCLM_of_conv {Γ B : Type*}
    [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    [MeasurableSpace B] [MulAction Γ B] [MeasurableConstSMul Γ B]
    {p : Measure Γ} (hsym : IsSymmetricMeasure p) (hgen : IsGeneratingMeasure Γ p)
    {m : Measure B} (hm : IsStationaryActionMeasure p m)
    (hconv : ∀ 𝒜 : Set (Lp ℝ ⊤ m), 𝒜.Countable →
      ∃ (Ω₀ : Set (ℕ → Γ)) (Z_inf : (ℕ → Γ) → B),
        MeasurableSet Ω₀ ∧ (Measure.infinitePi fun _ : ℕ ↦ p) Ω₀ᶜ = 0 ∧
        Measurable Z_inf ∧ Measure.map Z_inf (Measure.infinitePi fun _ : ℕ ↦ p) = m ∧
        ∀ ω ∈ Ω₀, ∀ g ∈ 𝒜,
          Tendsto (fun n ↦ poissonTransform m g (groupWalk n ω)) atTop (𝓝 (g (Z_inf ω))))
    (g : Lp ℝ ⊤ m) :
    ‖g‖ ≤ ‖poissonTransformCLM hsym hgen hm g‖ := by
  obtain ⟨Ωg, Zg, _, hΩgc, hZgm, hZgmap, hconvg⟩ := hconv {g} (Set.countable_singleton g)
  have hae : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ p),
      Tendsto (fun n ↦ poissonTransform m g (groupWalk n ω)) atTop (𝓝 (g (Zg ω))) := by
    rw [ae_iff]
    have hsub : {ω : ℕ → Γ | ¬ Tendsto (fun n ↦ poissonTransform m g (groupWalk n ω))
        atTop (𝓝 (g (Zg ω)))} ⊆ Ωgᶜ := fun ω hnot hmem ↦ hnot (hconvg ω hmem g rfl)
    exact le_antisymm ((measure_mono hsub).trans hΩgc.le) zero_le
  exact norm_le_poissonTransform_of_ae_tendsto hsym hgen hm hZgm hZgmap g hae

private lemma badSet_null_and_meas {Γ B₁ B₂ : Type*}
    [Monoid Γ] [Countable Γ] [MeasurableSpace B₁] [MeasurableSpace B₂]
    [MulAction Γ B₁] [MeasurableConstSMul Γ B₁]
    [SMul Γ B₂] [MeasurableConstSMul Γ B₂]
    {m₁ : Measure B₁}
    {φ₁ : B₁ → ℝ} (hφ₁ : MeasurableEmbedding φ₁)
    {φ₂ : B₂ → ℝ} (hφ₂ : MeasurableEmbedding φ₂)
    {ψ₁₂ : B₁ → B₂} {ψ₂₁ : B₂ → B₁}
    (hψ₁₂m : Measurable ψ₁₂) (hψ₂₁m : Measurable ψ₂₁)
    (hinv₁₂ : (ψ₂₁ ∘ ψ₁₂) =ᵐ[m₁] id)
    (hequiv₁₂ : ∀ γ : Γ, ∀ᵐ b₁ ∂m₁, ψ₁₂ (γ • b₁) = γ • ψ₁₂ b₁) :
    let Bad₁ : Set B₁ :=
      {b₁ | ψ₂₁ (ψ₁₂ b₁) ≠ b₁} ∪ ⋃ γ : Γ, {b₁ | ψ₁₂ (γ • b₁) ≠ γ • ψ₁₂ b₁}
    MeasurableSet Bad₁ ∧ m₁ Bad₁ = 0 := by
  have hN_meas : MeasurableSet {b₁ : B₁ | ψ₂₁ (ψ₁₂ b₁) ≠ b₁} :=
    measurableSet_ne_of_injective_measurable hφ₁.measurable
      (hψ₂₁m.comp hψ₁₂m) measurable_id hφ₁.injective
  have hE_meas : ∀ γ : Γ, MeasurableSet {b₁ : B₁ | ψ₁₂ (γ • b₁) ≠ γ • ψ₁₂ b₁} := fun γ ↦
    measurableSet_ne_of_injective_measurable hφ₂.measurable
      (hψ₁₂m.comp (measurable_const_smul γ))
      ((measurable_const_smul γ).comp hψ₁₂m) hφ₂.injective
  exact ⟨hN_meas.union (MeasurableSet.iUnion hE_meas),
    measure_union_null (ae_iff.mp hinv₁₂) (measure_iUnion_null fun γ ↦ ae_iff.mp (hequiv₁₂ γ))⟩

private lemma invariantCore_null_and_inv {Γ B₁ B₂ : Type*}
    [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    [MeasurableSpace B₁] [MulAction Γ B₁] [MeasurableConstSMul Γ B₁]
    [MeasurableSpace B₂]
    {p : Measure Γ} (hsym : IsSymmetricMeasure p) (hgen : IsGeneratingMeasure Γ p)
    {m₁ : Measure B₁} {m₂ : Measure B₂}
    (hm₁ : IsStationaryActionMeasure p m₁)
    {ψ₁₂ : B₁ → B₂} (hψ₁₂m : Measurable ψ₁₂) (hmap₁₂ : m₁.map ψ₁₂ = m₂)
    {Bad₁ : Set B₁} {Bad₂ : Set B₂}
    (hBad₁m : MeasurableSet Bad₁) (hBad₂m : MeasurableSet Bad₂)
    (hBad₁_null : m₁ Bad₁ = 0) (hBad₂_null : m₂ Bad₂ = 0) :
    let U₁ : Set B₁ := ⋂ g : Γ, (fun b₁ : B₁ ↦ g • b₁) ⁻¹' (Bad₁ ∪ ψ₁₂ ⁻¹' Bad₂)ᶜ
    MeasurableSet U₁ ∧ m₁ U₁ᶜ = 0 ∧ (∀ (γ : Γ) (b₁ : B₁), b₁ ∈ U₁ → γ • b₁ ∈ U₁) := by
  let Good₁ : Set B₁ := (Bad₁ ∪ ψ₁₂ ⁻¹' Bad₂)ᶜ
  have hGood₁m : MeasurableSet Good₁ := (hBad₁m.union (hBad₂m.preimage hψ₁₂m)).compl
  have hGood₁_null : m₁ Good₁ᶜ = 0 := by
    rw [compl_compl]
    refine measure_union_null hBad₁_null ?_
    rw [← Measure.map_apply hψ₁₂m hBad₂m, hmap₁₂, hBad₂_null]
  refine ⟨MeasurableSet.iInter fun g ↦ hGood₁m.preimage (measurable_const_smul g), ?_, ?_⟩
  · rw [Set.compl_iInter]
    refine measure_iUnion_null fun g ↦ ?_
    rw [← Set.preimage_compl, ← Measure.map_apply (measurable_const_smul g) hGood₁m.compl]
    exact (hm₁.quasiMeasurePreserving hsym hgen g).absolutelyContinuous hGood₁_null
  · intro γ b₁ hb₁
    rw [Set.mem_iInter] at hb₁ ⊢
    intro g
    simpa [mul_smul] using hb₁ (g * γ)

private lemma good_subset_equiv_props {Γ B₁ B₂ : Type*}
    [Monoid Γ] [MulAction Γ B₁] [MulAction Γ B₂]
    {ψ₁₂ : B₁ → B₂} {ψ₂₁ : B₂ → B₁}
    {Bad₁ : Set B₁} {Bad₂ : Set B₂}
    (hBad₁ : Bad₁ = {b₁ | ψ₂₁ (ψ₁₂ b₁) ≠ b₁} ∪ ⋃ γ : Γ, {b₁ | ψ₁₂ (γ • b₁) ≠ γ • ψ₁₂ b₁})
    (hBad₂ : Bad₂ = {b₂ | ψ₁₂ (ψ₂₁ b₂) ≠ b₂} ∪ ⋃ γ : Γ, {b₂ | ψ₂₁ (γ • b₂) ≠ γ • ψ₂₁ b₂}) :
    let Good₁ : Set B₁ := (Bad₁ ∪ ψ₁₂ ⁻¹' Bad₂)ᶜ
    let Good₂ : Set B₂ := (Bad₂ ∪ ψ₂₁ ⁻¹' Bad₁)ᶜ
    ∀ x : B₁, x ∈ Good₁ →
      ψ₂₁ (ψ₁₂ x) = x ∧ (∀ γ : Γ, ψ₁₂ (γ • x) = γ • ψ₁₂ x) ∧ ψ₁₂ x ∈ Good₂ := by
  intro Good₁ Good₂ x hx
  simp only [Good₁, hBad₁, hBad₂, Set.mem_compl_iff, Set.mem_union, Set.mem_preimage,
    Set.mem_iUnion, not_or, not_exists, not_not, Set.mem_ofPred_eq] at hx
  rcases hx with ⟨⟨hinv_x, heq_x⟩, hnot₂, heq₂⟩
  refine ⟨hinv_x, heq_x, ?_⟩
  simp only [Good₂, hBad₁, hBad₂, Set.mem_compl_iff, Set.mem_union, Set.mem_preimage,
    Set.mem_iUnion, not_or, not_exists, not_not, Set.mem_ofPred_eq]
  refine ⟨⟨hnot₂, heq₂⟩, ?_, ?_⟩
  · rw [hinv_x]
    exact hinv_x
  · intro γ
    rw [hinv_x]
    exact heq_x γ

end Helpers

section Uniqueness

/-- **Furman's Poisson Boundary Uniqueness Theorem** (unbundled boundary-convergence form): any two
standard Borel `(Γ, p)`-spaces `(B₁, m₁)` and `(B₂, m₂)` with surjective Poisson transforms and
pathwise boundary convergence admit `Γ`-invariant Borel conull subsets `U₁ ⊆ B₁` and `U₂ ⊆ B₂`
together with a `Γ`-equivariant measure-preserving Borel isomorphism `e : U₁ ≃ᵐ U₂`. -/
theorem poissonBoundary_unique
    {Γ : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    {p : Measure Γ}
    (hsym : IsSymmetricMeasure p) (hgen : IsGeneratingMeasure Γ p)
    {B₁ B₂ : Type*} [MeasurableSpace B₁] [StandardBorelSpace B₁]
    [MulAction Γ B₁] [MeasurableConstSMul Γ B₁]
    [MeasurableSpace B₂] [StandardBorelSpace B₂]
    [MulAction Γ B₂] [MeasurableConstSMul Γ B₂]
    {m₁ : Measure B₁} {m₂ : Measure B₂}
    (hm₁ : IsStationaryActionMeasure p m₁) (hm₂ : IsStationaryActionMeasure p m₂)
    (hsurj₁ : Function.Surjective (poissonTransformCLM hsym hgen hm₁))
    (hsurj₂ : Function.Surjective (poissonTransformCLM hsym hgen hm₂))
    (hconv₁ : ∀ 𝒜 : Set (Lp ℝ ⊤ m₁), 𝒜.Countable →
      ∃ (Ω₀ : Set (ℕ → Γ)) (Z_inf : (ℕ → Γ) → B₁),
        MeasurableSet Ω₀ ∧ (Measure.infinitePi fun _ : ℕ ↦ p) Ω₀ᶜ = 0 ∧
        Measurable Z_inf ∧ Measure.map Z_inf (Measure.infinitePi fun _ : ℕ ↦ p) = m₁ ∧
        ∀ ω ∈ Ω₀, ∀ f ∈ 𝒜,
          Tendsto (fun n ↦ poissonTransform m₁ f (groupWalk n ω)) atTop (𝓝 (f (Z_inf ω))))
    (hconv₂ : ∀ 𝒜 : Set (Lp ℝ ⊤ m₂), 𝒜.Countable →
      ∃ (Ω₀ : Set (ℕ → Γ)) (Z_inf : (ℕ → Γ) → B₂),
        MeasurableSet Ω₀ ∧ (Measure.infinitePi fun _ : ℕ ↦ p) Ω₀ᶜ = 0 ∧
        Measurable Z_inf ∧ Measure.map Z_inf (Measure.infinitePi fun _ : ℕ ↦ p) = m₂ ∧
        ∀ ω ∈ Ω₀, ∀ g ∈ 𝒜,
          Tendsto (fun n ↦ poissonTransform m₂ g (groupWalk n ω)) atTop (𝓝 (g (Z_inf ω)))) :
    ∃ (U₁ : Set B₁) (U₂ : Set B₂),
      MeasurableSet U₁ ∧ MeasurableSet U₂ ∧
      m₁ U₁ᶜ = 0 ∧ m₂ U₂ᶜ = 0 ∧
      ∃ (hU₁ : ∀ (γ : Γ) (b₁ : B₁), b₁ ∈ U₁ → γ • b₁ ∈ U₁),
        (∀ (γ : Γ) (b₂ : B₂), b₂ ∈ U₂ → γ • b₂ ∈ U₂) ∧
        ∃ e : U₁ ≃ᵐ U₂,
          (∀ (γ : Γ) (b₁ : U₁), (e ⟨γ • b₁.1, hU₁ γ b₁.1 b₁.2⟩ : B₂) = γ • (e b₁ : B₂)) ∧
          MeasurePreserving e (m₁.comap Subtype.val) (m₂.comap Subtype.val) := by
  classical
  -- Step 1: Embed `B₁`, `B₂` into `[0, 1]` and lift `Γ`-translates to `L∞` and their duals.
  have : IsProbabilityMeasure p := hm₁.isProbabilityMeasure_left
  have : IsProbabilityMeasure m₁ := hm₁.isProbabilityMeasure_right
  have : IsProbabilityMeasure m₂ := hm₂.isProbabilityMeasure_right
  have hne₁ : Nonempty B₁ := m₁.nonempty_of_neZero
  have hne₂ : Nonempty B₂ := m₂.nonempty_of_neZero
  let b₁₀ : B₁ := Classical.arbitrary B₁
  let b₂₀ : B₂ := Classical.arbitrary B₂
  let P : Measure (ℕ → Γ) := Measure.infinitePi (fun _ : ℕ ↦ p)
  let φ₁ : B₁ → ℝ := boundedRealEmbedding B₁
  let φ₂ : B₂ → ℝ := boundedRealEmbedding B₂
  have hφ₁ : MeasurableEmbedding φ₁ := measurableEmbedding_boundedRealEmbedding B₁
  have hφ₂ : MeasurableEmbedding φ₂ := measurableEmbedding_boundedRealEmbedding B₂
  have hφ₁_bdd : ∀ b₁ : B₁, |φ₁ b₁| ≤ 1 := abs_boundedRealEmbedding_le_one B₁
  have hφ₂_bdd : ∀ b₂ : B₂, |φ₂ b₂| ≤ 1 := abs_boundedRealEmbedding_le_one B₂
  let F₁ : Γ → Lp ℝ ⊤ m₁ := smulBoundedLp m₁ φ₁ hφ₁.measurable hφ₁_bdd
  let F₂ : Γ → Lp ℝ ⊤ m₂ := smulBoundedLp m₂ φ₂ hφ₂.measurable hφ₂_bdd
  let G₂ : Γ → Lp ℝ ⊤ m₂ := fun γ ↦ (hsurj₂ (poissonTransformCLM hsym hgen hm₁ (F₁ γ))).choose
  let G₁ : Γ → Lp ℝ ⊤ m₁ := fun γ ↦ (hsurj₁ (poissonTransformCLM hsym hgen hm₂ (F₂ γ))).choose
  have hG₂_eq : ∀ γ : Γ, poissonTransform m₂ (G₂ γ) = poissonTransform m₁ (F₁ γ) := fun γ ↦
    funext fun γ' ↦ BoundedRightHarmonic.ext_iff.mp
      (hsurj₂ (poissonTransformCLM hsym hgen hm₁ (F₁ γ))).choose_spec γ'
  have hG₁_eq : ∀ γ : Γ, poissonTransform m₁ (G₁ γ) = poissonTransform m₂ (F₂ γ) := fun γ ↦
    funext fun γ' ↦ BoundedRightHarmonic.ext_iff.mp
      (hsurj₁ (poissonTransformCLM hsym hgen hm₂ (F₂ γ))).choose_spec γ'
  -- Step 2: Apply pathwise boundary convergence to the countable families `{Fᵢ γ, Gᵢ γ}`.
  let 𝒜₁ : Set (Lp ℝ ⊤ m₁) := Set.range F₁ ∪ Set.range G₁
  let 𝒜₂ : Set (Lp ℝ ⊤ m₂) := Set.range F₂ ∪ Set.range G₂
  obtain ⟨Ω₁, Z₁, _, hΩ₁c, hZ₁m, hZ₁map, hconvΩ₁⟩ :=
    hconv₁ 𝒜₁ ((Set.countable_range F₁).union (Set.countable_range G₁))
  obtain ⟨Ω₂, Z₂, _, hΩ₂c, hZ₂m, hZ₂map, hconvΩ₂⟩ :=
    hconv₂ 𝒜₂ ((Set.countable_range F₂).union (Set.countable_range G₂))
  have hiso₂ : ∀ g : Lp ℝ ⊤ m₂, ‖g‖ ≤ ‖poissonTransformCLM hsym hgen hm₂ g‖ :=
    norm_le_poissonTransformCLM_of_conv hsym hgen hm₂ hconv₂
  have hFG₁₂ : ∀ γ : Γ, ∀ᵐ ω ∂P, φ₁ (γ • Z₁ ω) = (G₂ γ) (Z₂ ω) :=
    ae_embedding_smul_eq hφ₁.measurable hφ₁_bdd hG₂_eq hΩ₁c hΩ₂c hZ₁m hZ₁map
      (fun ω hω γ ↦ hconvΩ₁ ω hω (F₁ γ) (Or.inl ⟨γ, rfl⟩))
      (fun ω hω γ ↦ hconvΩ₂ ω hω (G₂ γ) (Or.inr ⟨γ, rfl⟩))
  have hFG₂₁ : ∀ γ : Γ, ∀ᵐ ω ∂P, φ₂ (γ • Z₂ ω) = (G₁ γ) (Z₁ ω) :=
    ae_embedding_smul_eq hφ₂.measurable hφ₂_bdd hG₁_eq hΩ₂c hΩ₁c hZ₂m hZ₂map
      (fun ω hω γ ↦ hconvΩ₂ ω hω (F₂ γ) (Or.inl ⟨γ, rfl⟩))
      (fun ω hω γ ↦ hconvΩ₁ ω hω (G₁ γ) (Or.inr ⟨γ, rfl⟩))
  -- Step 3: Pull back `G₂ 1` and `G₁ 1` to Borel maps `ψ₂₁ : B₂ → B₁` and `ψ₁₂ : B₁ → B₂`.
  let ψ₂₁ : B₂ → B₁ := pullInvMap φ₁ hφ₁ b₁₀ (G₂ 1)
  let ψ₁₂ : B₁ → B₂ := pullInvMap φ₂ hφ₂ b₂₀ (G₁ 1)
  have hψ₂₁_meas : Measurable ψ₂₁ :=
    measurable_pullInvMap φ₁ hφ₁ b₁₀ (Lp.stronglyMeasurable (G₂ 1)).measurable
  have hψ₁₂_meas : Measurable ψ₁₂ :=
    measurable_pullInvMap φ₂ hφ₂ b₂₀ (Lp.stronglyMeasurable (G₁ 1)).measurable
  have hψ₂₁_Z : (ψ₂₁ ∘ Z₂) =ᵐ[P] Z₁ := by
    have h1 : ∀ᵐ ω ∂P, φ₁ (Z₁ ω) = (G₂ 1) (Z₂ ω) := by simpa only [one_smul] using hFG₁₂ 1
    exact ae_pullInvMap_comp hφ₁ b₁₀ h1
  have hψ₁₂_Z : (ψ₁₂ ∘ Z₁) =ᵐ[P] Z₂ := by
    have h1 : ∀ᵐ ω ∂P, φ₂ (Z₂ ω) = (G₁ 1) (Z₁ ω) := by simpa only [one_smul] using hFG₂₁ 1
    exact ae_pullInvMap_comp hφ₂ b₂₀ h1
  have hmap₁₂ : m₁.map ψ₁₂ = m₂ := by
    rw [← hZ₁map, Measure.map_map hψ₁₂_meas hZ₁m, Measure.map_congr hψ₁₂_Z, hZ₂map]
  have hmap₂₁ : m₂.map ψ₂₁ = m₁ := by
    rw [← hZ₂map, Measure.map_map hψ₂₁_meas hZ₂m, Measure.map_congr hψ₂₁_Z, hZ₁map]
  have hinv₁₂ : (ψ₂₁ ∘ ψ₁₂) =ᵐ[m₁] id :=
    ae_comp_eq_id_of_ae_walk hZ₁m hZ₁map hφ₁ hψ₁₂_meas hψ₂₁_meas hψ₁₂_Z hψ₂₁_Z
  have hinv₂₁ : (ψ₁₂ ∘ ψ₂₁) =ᵐ[m₂] id :=
    ae_comp_eq_id_of_ae_walk hZ₂m hZ₂map hφ₂ hψ₂₁_meas hψ₁₂_meas hψ₂₁_Z hψ₁₂_Z
  -- Step 4: Prove `m₂`-a.e. and `m₁`-a.e. `Γ`-equivariance via Poisson transform injectivity.
  have hG₂_1_ae : (⇑(G₂ 1)) =ᵐ[m₂] (φ₁ ∘ ψ₂₁) := by
    have hmeas_bad : MeasurableSet {b₂ : B₂ | ¬ (G₂ 1) b₂ = (φ₁ ∘ ψ₂₁) b₂} :=
      (measurableSet_eq_fun (Lp.stronglyMeasurable (G₂ 1)).measurable
        (hφ₁.measurable.comp hψ₂₁_meas)).compl
    rw [EventuallyEq, ae_iff]
    nth_rw 1 [← hZ₂map]
    rw [Measure.map_apply hZ₂m hmeas_bad]
    have hae_P : ∀ᵐ ω ∂P, (G₂ 1) (Z₂ ω) = (φ₁ ∘ ψ₂₁) (Z₂ ω) := by
      filter_upwards [hFG₁₂ 1, hψ₂₁_Z] with ω hfg h21
      simp only [one_smul] at hfg
      simp only [Function.comp_apply] at h21 ⊢
      rw [h21, hfg]
    exact ae_iff.mp hae_P
  have hequiv₂₁ : ∀ γ : Γ, ∀ᵐ b₂ ∂m₂, ψ₂₁ (γ • b₂) = γ • ψ₂₁ b₂ := by
    intro γ
    have hH₂_meas : Measurable (fun b₂ : B₂ ↦ φ₁ (ψ₂₁ (γ • b₂))) :=
      hφ₁.measurable.comp (hψ₂₁_meas.comp (measurable_const_smul γ))
    let H₂ : Lp ℝ ⊤ m₂ :=
      (MemLp.of_bound hH₂_meas.aestronglyMeasurable 1
        (ae_of_all m₂ fun b₂ ↦ hφ₁_bdd (ψ₂₁ (γ • b₂)))).toLp
        (fun b₂ ↦ φ₁ (ψ₂₁ (γ • b₂)))
    have hH₂_poisson : poissonTransformCLM hsym hgen hm₂ H₂ =
        poissonTransformCLM hsym hgen hm₂ (G₂ γ) := by
      ext γ'
      simp only [poissonTransformCLM_apply, poissonTransform_apply]
      have hae_H₂ : (fun b₂ : B₂ ↦ H₂ (γ' • b₂)) =ᵐ[m₂]
          (fun b₂ : B₂ ↦ φ₁ (ψ₂₁ (γ • (γ' • b₂)))) :=
        (hm₂.quasiMeasurePreserving hsym hgen γ').ae_eq_comp (MemLp.coeFn_toLp _)
      have hae_G₂ : (fun b₂ : B₂ ↦ (G₂ 1) (γ • (γ' • b₂))) =ᵐ[m₂]
          (fun b₂ : B₂ ↦ φ₁ (ψ₂₁ (γ • (γ' • b₂)))) := by
        have hq : (fun b₂ : B₂ ↦ (G₂ 1) ((γ * γ') • b₂)) =ᵐ[m₂]
            (fun b₂ : B₂ ↦ φ₁ (ψ₂₁ ((γ * γ') • b₂))) :=
          (hm₂.quasiMeasurePreserving hsym hgen (γ * γ')).ae_eq_comp hG₂_1_ae
        filter_upwards [hq] with b₂ hb₂
        simpa only [mul_smul] using hb₂
      have hlhs : ∫ b₂, H₂ (γ' • b₂) ∂m₂ = poissonTransform m₂ (G₂ 1) (γ * γ') := by
        rw [integral_congr_ae hae_H₂, ← integral_congr_ae hae_G₂]
        simp only [poissonTransform_apply, mul_smul]
      have hae_F₁_1 : (fun b₁ : B₁ ↦ (F₁ 1) ((γ * γ') • b₁)) =ᵐ[m₁]
          (fun b₁ : B₁ ↦ φ₁ ((γ * γ') • b₁)) := by
        have h1_lp : (⇑(F₁ 1)) =ᵐ[m₁] fun b₁ ↦ φ₁ ((1 : Γ) • b₁) := MemLp.coeFn_toLp _
        have h1 : (⇑(F₁ 1)) =ᵐ[m₁] φ₁ := by
          filter_upwards [h1_lp] with b₁ hb₁
          simpa only [one_smul] using hb₁
        exact (hm₁.quasiMeasurePreserving hsym hgen (γ * γ')).ae_eq_comp h1
      have hae_F₁_γ : (fun b₁ : B₁ ↦ (F₁ γ) (γ' • b₁)) =ᵐ[m₁]
          (fun b₁ : B₁ ↦ φ₁ (γ • (γ' • b₁))) := by
        have hγ_lp : (⇑(F₁ γ)) =ᵐ[m₁] fun b₁ ↦ φ₁ (γ • b₁) := MemLp.coeFn_toLp _
        exact (hm₁.quasiMeasurePreserving hsym hgen γ').ae_eq_comp hγ_lp
      have hrhs : poissonTransform m₂ (G₂ 1) (γ * γ') = poissonTransform m₂ (G₂ γ) γ' := by
        rw [hG₂_eq 1, hG₂_eq γ]
        simp only [poissonTransform_apply]
        rw [integral_congr_ae hae_F₁_1, integral_congr_ae hae_F₁_γ]
        simp only [mul_smul]
      exact hlhs.trans hrhs
    have hnorm0 : ‖H₂ - G₂ γ‖ = 0 := by
      have hle := hiso₂ (H₂ - G₂ γ)
      rw [map_sub, hH₂_poisson, sub_self, norm_zero] at hle
      exact le_antisymm hle (norm_nonneg _)
    have hae_m₂ : (fun b₂ : B₂ ↦ φ₁ (ψ₂₁ (γ • b₂))) =ᵐ[m₂] (⇑(G₂ γ)) := by
      have h1 : (⇑H₂) =ᵐ[m₂] (fun b₂ : B₂ ↦ φ₁ (ψ₂₁ (γ • b₂))) := MemLp.coeFn_toLp _
      rw [sub_eq_zero.mp (norm_eq_zero.mp hnorm0)] at h1
      exact h1.symm
    have hae_P : ∀ᵐ ω ∂P, φ₁ (ψ₂₁ (γ • Z₂ ω)) = (G₂ γ) (Z₂ ω) := by
      have hmeas_eq : MeasurableSet {b₂ : B₂ | ¬ φ₁ (ψ₂₁ (γ • b₂)) = (G₂ γ) b₂} :=
        (measurableSet_eq_fun hH₂_meas (Lp.stronglyMeasurable (G₂ γ)).measurable).compl
      rw [ae_iff]
      have hzero : P (Z₂ ⁻¹' {b₂ : B₂ | ¬ φ₁ (ψ₂₁ (γ • b₂)) = (G₂ γ) b₂}) = 0 := by
        rw [← Measure.map_apply hZ₂m hmeas_eq, hZ₂map]
        exact ae_iff.mp hae_m₂
      exact hzero
    have hae_Z : ∀ᵐ ω ∂P, ψ₂₁ (γ • Z₂ ω) = γ • ψ₂₁ (Z₂ ω) := by
      filter_upwards [hae_P, hFG₁₂ γ, hψ₂₁_Z] with ω h1 h2 h3
      apply hφ₁.injective
      change ψ₂₁ (Z₂ ω) = Z₁ ω at h3
      rw [h1, ← h2, h3]
    have hmeas_bad : MeasurableSet {b₂ : B₂ | ¬ ψ₂₁ (γ • b₂) = γ • ψ₂₁ b₂} :=
      measurableSet_ne_of_injective_measurable hφ₁.measurable
        (hψ₂₁_meas.comp (measurable_const_smul γ))
        ((measurable_const_smul γ).comp hψ₂₁_meas) hφ₁.injective
    rw [ae_iff, ← hZ₂map, Measure.map_apply hZ₂m hmeas_bad]
    exact ae_iff.mp hae_Z
  have hequiv₁₂ : ∀ γ : Γ, ∀ᵐ b₁ ∂m₁, ψ₁₂ (γ • b₁) = γ • ψ₁₂ b₁ := by
    intro γ
    have hqmp₁ := hm₁.quasiMeasurePreserving hsym hgen γ
    have hqmp₂ := hm₂.quasiMeasurePreserving hsym hgen γ
    have hae1 : ∀ᵐ b₁ ∂m₁, ψ₂₁ (γ • ψ₁₂ b₁) = γ • ψ₂₁ (ψ₁₂ b₁) := by
      rw [← hmap₁₂] at hequiv₂₁
      exact ae_of_ae_map hψ₁₂_meas.aemeasurable (hequiv₂₁ γ)
    have hae2 : ∀ᵐ b₁ ∂m₁, ψ₂₁ (ψ₁₂ (γ • b₁)) = γ • b₁ := hqmp₁.ae hinv₁₂
    have hae3 : ∀ᵐ b₁ ∂m₁, ψ₁₂ (ψ₂₁ (ψ₁₂ (γ • b₁))) = ψ₁₂ (γ • b₁) := by
      have h121 : ∀ᵐ b₁ ∂m₁, ψ₁₂ (ψ₂₁ (ψ₁₂ b₁)) = ψ₁₂ b₁ := by
        rw [← hmap₁₂] at hinv₂₁
        exact ae_of_ae_map hψ₁₂_meas.aemeasurable hinv₂₁
      exact hqmp₁.ae h121
    have hae4 : ∀ᵐ b₁ ∂m₁, ψ₁₂ (ψ₂₁ (γ • ψ₁₂ b₁)) = γ • ψ₁₂ b₁ := by
      have h21g : ∀ᵐ b₂ ∂m₂, ψ₁₂ (ψ₂₁ (γ • b₂)) = γ • b₂ := hqmp₂.ae hinv₂₁
      rw [← hmap₁₂] at h21g
      exact ae_of_ae_map hψ₁₂_meas.aemeasurable h21g
    filter_upwards [hae1, hae2, hae3, hae4, hinv₁₂] with b₁ hb1 hb2 hb3 hb4 hb5
    dsimp only [Function.comp_apply] at hb5
    have hcomp : ψ₂₁ (ψ₁₂ (γ • b₁)) = ψ₂₁ (γ • ψ₁₂ b₁) := by
      rw [hb2, hb1, hb5]
      rfl
    have hcomp' := congrArg ψ₁₂ hcomp
    rwa [hb3, hb4] at hcomp'
  -- Step 5: Excise countable `Γ`-orbits of the null bad sets to obtain invariant conull cores.
  let Bad₁ : Set B₁ :=
    {b₁ | ψ₂₁ (ψ₁₂ b₁) ≠ b₁} ∪ ⋃ γ : Γ, {b₁ | ψ₁₂ (γ • b₁) ≠ γ • ψ₁₂ b₁}
  let Bad₂ : Set B₂ :=
    {b₂ | ψ₁₂ (ψ₂₁ b₂) ≠ b₂} ∪ ⋃ γ : Γ, {b₂ | ψ₂₁ (γ • b₂) ≠ γ • ψ₂₁ b₂}
  obtain ⟨hBad₁_meas, hBad₁_null⟩ :=
    badSet_null_and_meas hφ₁ hφ₂ hψ₁₂_meas hψ₂₁_meas hinv₁₂ hequiv₁₂
  obtain ⟨hBad₂_meas, hBad₂_null⟩ :=
    badSet_null_and_meas hφ₂ hφ₁ hψ₂₁_meas hψ₁₂_meas hinv₂₁ hequiv₂₁
  let Good₁ : Set B₁ := (Bad₁ ∪ ψ₁₂ ⁻¹' Bad₂)ᶜ
  let Good₂ : Set B₂ := (Bad₂ ∪ ψ₂₁ ⁻¹' Bad₁)ᶜ
  let U₁ : Set B₁ := ⋂ g : Γ, (fun b₁ : B₁ ↦ g • b₁) ⁻¹' Good₁
  let U₂ : Set B₂ := ⋂ g : Γ, (fun b₂ : B₂ ↦ g • b₂) ⁻¹' Good₂
  obtain ⟨hU₁_meas, hU₁_null, hU₁_inv⟩ := invariantCore_null_and_inv hsym hgen hm₁
    hψ₁₂_meas hmap₁₂ hBad₁_meas hBad₂_meas hBad₁_null hBad₂_null
  obtain ⟨hU₂_meas, hU₂_null, hU₂_inv⟩ := invariantCore_null_and_inv hsym hgen hm₂
    hψ₂₁_meas hmap₂₁ hBad₂_meas hBad₁_meas hBad₂_null hBad₁_null
  have hGood₁_sub := good_subset_equiv_props (Γ := Γ) rfl rfl (Bad₁ := Bad₁) (Bad₂ := Bad₂)
  have hGood₂_sub := good_subset_equiv_props (Γ := Γ) rfl rfl (Bad₁ := Bad₂) (Bad₂ := Bad₁)
  have hU₁_Good₁ : ∀ x : B₁, x ∈ U₁ → x ∈ Good₁ := fun x hx ↦ by
    simpa using (Set.mem_iInter.mp hx 1)
  have hU₂_Good₂ : ∀ y : B₂, y ∈ U₂ → y ∈ Good₂ := fun y hy ↦ by
    simpa using (Set.mem_iInter.mp hy 1)
  have hU₁_map : ∀ x : B₁, x ∈ U₁ → ψ₁₂ x ∈ U₂ := by
    intro x hx
    rw [Set.mem_iInter]
    intro g
    have hx_good := hGood₁_sub x (hU₁_Good₁ x hx)
    have hgx_good := hGood₁_sub (g • x) (hU₁_Good₁ (g • x) (hU₁_inv g x hx))
    simpa only [Set.mem_preimage, hx_good.2.1 g] using hgx_good.2.2
  have hU₂_map : ∀ y : B₂, y ∈ U₂ → ψ₂₁ y ∈ U₁ := by
    intro y hy
    rw [Set.mem_iInter]
    intro g
    have hy_good := hGood₂_sub y (hU₂_Good₂ y hy)
    have hgy_good := hGood₂_sub (g • y) (hU₂_Good₂ (g • y) (hU₂_inv g y hy))
    simpa only [Set.mem_preimage, hy_good.2.1 g] using hgy_good.2.2
  -- Step 6: Package the restricted Borel isomorphism `e : U₁ ≃ᵐ U₂` and verify measure-preserving.
  let e : U₁ ≃ᵐ U₂ :=
    { toFun := fun b₁ ↦ ⟨ψ₁₂ b₁.1, hU₁_map b₁.1 b₁.2⟩
      invFun := fun b₂ ↦ ⟨ψ₂₁ b₂.1, hU₂_map b₂.1 b₂.2⟩
      left_inv := fun b₁ ↦ Subtype.ext (hGood₁_sub b₁.1 (hU₁_Good₁ b₁.1 b₁.2)).1
      right_inv := fun b₂ ↦ Subtype.ext (hGood₂_sub b₂.1 (hU₂_Good₂ b₂.1 b₂.2)).1
      measurable_toFun := (hψ₁₂_meas.comp measurable_subtype_coe).subtype_mk
      measurable_invFun := (hψ₂₁_meas.comp measurable_subtype_coe).subtype_mk }
  refine ⟨U₁, U₂, hU₁_meas, hU₂_meas, hU₁_null, hU₂_null, hU₁_inv, hU₂_inv, e, ?_, ?_⟩
  · intro γ b₁
    exact (hGood₁_sub b₁.1 (hU₁_Good₁ b₁.1 b₁.2)).2.1 γ
  · refine ⟨e.measurable, Measure.ext fun S hS ↦ ?_⟩
    have hS' : MeasurableSet (Subtype.val '' S) :=
      (MeasurableEmbedding.subtype_coe hU₂_meas).measurableSet_image.mpr hS
    have hpre_img : Subtype.val '' (e ⁻¹' S) = U₁ ∩ ψ₁₂ ⁻¹' (Subtype.val '' S) := by
      ext b₁
      simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right, Set.mem_inter_iff]
      refine ⟨fun ⟨hb₁, hb₁_mem⟩ ↦ ⟨hb₁, hU₁_map b₁ hb₁, hb₁_mem⟩, ?_⟩
      rintro ⟨hb₁, _, hb₂_mem⟩
      exact ⟨hb₁, hb₂_mem⟩
    have hadd := measure_inter_add_sdiff (ψ₁₂ ⁻¹' (Subtype.val '' S)) hU₁_meas (μ := m₁)
    have hzero : m₁ ((ψ₁₂ ⁻¹' (Subtype.val '' S)) \ U₁) = 0 :=
      measure_mono_null (Set.sdiff_subset_compl _ _) hU₁_null
    rw [hzero, add_zero] at hadd
    rw [Measure.map_apply e.measurable hS,
      Measure.comap_apply Subtype.val Subtype.coe_injective
        (fun _ hs ↦ (MeasurableEmbedding.subtype_coe hU₁_meas).measurableSet_image.mpr hs) _
        (hS.preimage e.measurable),
      Measure.comap_apply Subtype.val Subtype.coe_injective
        (fun _ hs ↦ (MeasurableEmbedding.subtype_coe hU₂_meas).measurableSet_image.mpr hs) _ hS,
      hpre_img, ← hmap₁₂, Measure.map_apply hψ₁₂_meas hS', Set.inter_comm]
    exact hadd

/-- **Furman's Poisson Boundary Uniqueness Theorem**: any two standard Borel Poisson boundaries
`(B₁, m₁)` and `(B₂, m₂)` of a countable symmetric measured group `(Γ, p)` are isomorphic via a
`Γ`-equivariant measure-preserving Borel isomorphism between `Γ`-invariant conull Borel sets. -/
theorem exists_conull_equiv_of_poissonBoundary
    {Γ : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    {p : Measure Γ}
    (hsym : IsSymmetricMeasure p) (hgen : IsGeneratingMeasure Γ p)
    {B₁ B₂ : Type*} [MeasurableSpace B₁] [StandardBorelSpace B₁]
    [MulAction Γ B₁] [MeasurableConstSMul Γ B₁]
    [MeasurableSpace B₂] [StandardBorelSpace B₂]
    [MulAction Γ B₂] [MeasurableConstSMul Γ B₂]
    {m₁ : Measure B₁} {m₂ : Measure B₂}
    (h₁ : IsPoissonBoundary p m₁) (h₂ : IsPoissonBoundary p m₂) :
    ∃ (U₁ : Set B₁) (U₂ : Set B₂),
      MeasurableSet U₁ ∧ MeasurableSet U₂ ∧
      m₁ U₁ᶜ = 0 ∧ m₂ U₂ᶜ = 0 ∧
      ∃ (hU₁ : ∀ (γ : Γ) (b₁ : B₁), b₁ ∈ U₁ → γ • b₁ ∈ U₁),
        (∀ (γ : Γ) (b₂ : B₂), b₂ ∈ U₂ → γ • b₂ ∈ U₂) ∧
        ∃ e : U₁ ≃ᵐ U₂,
          (∀ (γ : Γ) (b₁ : U₁), (e ⟨γ • b₁.1, hU₁ γ b₁.1 b₁.2⟩ : B₂) = γ • (e b₁ : B₂)) ∧
          MeasurePreserving e (m₁.comap Subtype.val) (m₂.comap Subtype.val) :=
  poissonBoundary_unique hsym hgen h₁.1.isStationaryMeasure h₂.1.isStationaryMeasure
    (fun y ↦ by
      obtain ⟨f, hf⟩ := h₁.2.2.1 y
      exact ⟨f, BoundedRightHarmonic.ext fun γ ↦ congr_fun hf γ⟩)
    (fun y ↦ by
      obtain ⟨f, hf⟩ := h₂.2.2.1 y
      exact ⟨f, BoundedRightHarmonic.ext fun γ ↦ congr_fun hf γ⟩)
    h₁.2.2.2 h₂.2.2.2

/-- Concrete nontrivial Poisson boundary realization on `Multiplicative (ZMod 2)` with uniform
step measure and the one-point boundary `Unit`. -/
theorem isPoissonBoundary_zmod2_unit :
    let _ : MeasurableSpace (Multiplicative (ZMod 2)) := ⊤
    let _ : MulAction (Multiplicative (ZMod 2)) Unit :=
      { smul := fun _ u ↦ u
        one_smul := fun _ ↦ rfl
        mul_smul := fun _ _ _ ↦ rfl }
    let p : Measure (Multiplicative (ZMod 2)) :=
      (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 1 + Measure.dirac (Multiplicative.ofAdd 1))
    let m : Measure Unit := Measure.dirac ()
    IsProbabilityMeasure p ∧ IsSymmetricMeasure p ∧
      IsGeneratingMeasure (Multiplicative (ZMod 2)) p ∧ IsPoissonBoundary p m := by
  classical
  let instMS : MeasurableSpace (Multiplicative (ZMod 2)) := ⊤
  have instMSC : MeasurableSingletonClass (Multiplicative (ZMod 2)) := ⟨fun _ ↦ trivial⟩
  let g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let p : Measure (Multiplicative (ZMod 2)) :=
    (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 1 + Measure.dirac g₁)
  -- Step 1: Verify `p` is a symmetric generating probability measure on `Multiplicative (ZMod 2)`.
  have hp_univ : p Set.univ = 1 := by
    simp only [p, smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
    rw [← two_mul, mul_one, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hp_prob : IsProbabilityMeasure p := ⟨hp_univ⟩
  have hinv_eq : ∀ γ : Multiplicative (ZMod 2), γ⁻¹ = γ := by
    intro γ
    obtain ⟨x, rfl⟩ := Multiplicative.toAdd.symm.surjective γ
    change Multiplicative.ofAdd (-x) = Multiplicative.ofAdd x
    fin_cases x <;> rfl
  have hsym : IsSymmetricMeasure p := fun γ ↦ by rw [hinv_eq γ]
  have hp_pos : ∀ γ : Multiplicative (ZMod 2), p {γ} ≠ 0 := by
    intro γ
    obtain ⟨x, rfl⟩ := Multiplicative.toAdd.symm.surjective γ
    fin_cases x
    · change p {1} ≠ 0
      simp only [p, smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_singleton _),
        smul_eq_mul]
      exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (by norm_num)) (by simp)
    · change p {g₁} ≠ 0
      simp only [p, g₁, smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_singleton _),
        smul_eq_mul]
      exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (by norm_num)) (by simp)
  have hgen : IsGeneratingMeasure (Multiplicative (ZMod 2)) p := by
    rw [isGeneratingMeasure_iff, Subgroup.eq_top_iff']
    exact fun γ ↦ Subgroup.subset_closure (hp_pos γ)
  -- Step 2: Show `m = Measure.dirac ()` is ergodic `p`-stationary and every harmonic is constant.
  let instMA : MulAction (Multiplicative (ZMod 2)) Unit :=
    { smul := fun _ u ↦ u
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  let m : Measure Unit := Measure.dirac ()
  have hm_stat : IsStationaryActionMeasure p m := by
    refine Dynamics.isStationaryMeasure_iff.mpr ⟨hp_prob, inferInstance, fun E _ ↦ ?_⟩
    have hpre : (fun b : Unit ↦ (b : Unit)) ⁻¹' E = E := rfl
    simp [hpre, lintegral_const, hp_univ]
  have hm_erg : IsErgodicStationaryMeasure p m := by
    refine Dynamics.isStationaryErgodicMeasure_iff.mpr ⟨hm_stat, fun E _ _ ↦ ?_⟩
    by_cases hmem : () ∈ E
    · right
      simp [m, Measure.dirac_apply_of_mem hmem]
    · left
      simp [m, hmem]
  have hharm_const : ∀ (h : BoundedRightHarmonic (Multiplicative (ZMod 2)) p)
      (γ : Multiplicative (ZMod 2)), h γ = h 1 := by
    intro h γ
    have h1 := h.isRightHarmonic.apply_eq 1
    simp only [one_mul] at h1
    have hsum : ∫ γ', h γ' ∂p = (2 : ℝ)⁻¹ * h 1 + (2 : ℝ)⁻¹ * h g₁ := by
      have hint1 : Integrable (⇑h) (Measure.dirac (1 : Multiplicative (ZMod 2))) :=
        integrable_dirac (by norm_num)
      have hint2 : Integrable (⇑h) (Measure.dirac g₁) := integrable_dirac (by norm_num)
      simp only [p]
      rw [integral_smul_measure, integral_add_measure hint1 hint2, integral_dirac, integral_dirac]
      simp [mul_add]
    have heq1 : h g₁ = h 1 := by linarith
    obtain ⟨x, rfl⟩ := Multiplicative.toAdd.symm.surjective γ
    fin_cases x
    · rfl
    · exact heq1
  -- Step 3: Verify isometric surjectivity of the Poisson transform and pathwise convergence.
  have hP_transform : ∀ (f : Lp ℝ ⊤ m) (γ : Multiplicative (ZMod 2)),
      poissonTransform m f γ = f () := by
    intro f γ
    rw [poissonTransform_apply]
    exact integral_dirac (fun b : Unit ↦ f (γ • b)) ()
  have hnorm_unit : ∀ f : Lp ℝ ⊤ m, ‖f‖ = |f ()| := by
    intro f
    have hae : (⇑f) =ᵐ[m] fun _ : Unit ↦ f () := by
      refine ae_iff.mpr ?_
      have hemp : {b : Unit | ¬ f b = f ()} = ∅ := by
        ext ⟨⟩
        simp
      rw [hemp, measure_empty]
    have hmem : MemLp (fun _ : Unit ↦ f ()) ⊤ m := memLp_const (f ())
    have hlp : f = hmem.toLp (fun _ : Unit ↦ f ()) := by
      ext1
      exact hae.trans (MemLp.coeFn_toLp hmem).symm
    rw [hlp, Lp.norm_toLp]
    simp [m]
  refine ⟨hp_prob, hsym, hgen, hm_erg, fun (f : Lp ℝ ⊤ m) ↦ ?_, fun h ↦ ?_,
    fun (𝒜 : Set (Lp ℝ ⊤ m)) _ ↦ ?_⟩
  · refine ⟨⟨fun γ ↦ by
        change Integrable (fun γ' ↦ poissonTransform m f (γ * γ')) p
        simp_rw [hP_transform f]
        exact integrable_const _,
      funext fun γ ↦ ?_⟩, ⟨|(f : Unit → ℝ) ()|, fun γ ↦ by rw [hP_transform f γ]⟩, ?_⟩
    · change rightConv (poissonTransform m f) p γ = poissonTransform m f γ
      rw [rightConv_apply]
      simp_rw [hP_transform f]
      rw [integral_const, smul_eq_mul, Measure.real_def, hp_univ, ENNReal.toReal_one, one_mul]
    · change (⨆ γ, |poissonTransform m f γ|) = ‖f‖
      rw [hnorm_unit f]
      simp_rw [hP_transform f]
      exact ciSup_const
  · let f : Lp ℝ ⊤ m := (memLp_const (h 1)).toLp (fun _ : Unit ↦ h 1)
    refine ⟨f, funext fun γ ↦ ?_⟩
    change poissonTransform m f γ = h γ
    rw [hP_transform f γ, hharm_const h γ]
    have hae : (⇑f) =ᵐ[m] fun _ : Unit ↦ h 1 := MemLp.coeFn_toLp _
    have hmem : () ∈ {b : Unit | f b = h 1}ᶜ → False := by
      intro hnot
      have hm0 : m {b : Unit | f b = h 1}ᶜ = 0 := ae_iff.mp hae
      have hsub : ({()} : Set Unit) ⊆ {b : Unit | f b = h 1}ᶜ :=
        Set.singleton_subset_iff.mpr hnot
      have h1 : (1 : ℝ≥0∞) ≤ 0 := by
        calc
          (1 : ℝ≥0∞) = m {()} := by simp [m]
          _ ≤ m {b : Unit | f b = h 1}ᶜ := measure_mono hsub
          _ = 0 := hm0
      exact one_ne_zero (le_antisymm h1 zero_le)
    by_contra hne
    exact hmem hne
  · refine ⟨Set.univ, fun _ ↦ (), MeasurableSet.univ, by simp, measurable_const,
      ?_, fun ω _ (f : Lp ℝ ⊤ m) _ ↦ ?_⟩
    · change Measure.map (fun _ : ℕ → Multiplicative (ZMod 2) ↦ ())
        (Measure.infinitePi fun _ : ℕ ↦ p) = m
      rw [Measure.map_const, measure_univ, one_smul]
    · change Tendsto (fun n ↦ poissonTransform m f (groupWalk n ω)) atTop (𝓝 (f ()))
      simp_rw [hP_transform f]
      exact tendsto_const_nhds

private theorem exists_symmetric_generating_nontrivial_witness :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Nontrivial Γ) (_ : Countable Γ)
      (_ : MeasurableSpace Γ) (_ : MeasurableSingletonClass Γ)
      (p : Measure Γ) (_ : IsProbabilityMeasure p)
      (B : Type) (_ : MeasurableSpace B) (_ : StandardBorelSpace B)
      (_ : MulAction Γ B) (_ : MeasurableConstSMul Γ B) (m : Measure B),
      IsSymmetricMeasure p ∧ IsGeneratingMeasure Γ p ∧ IsPoissonBoundary p m := by
  let instMS : MeasurableSpace (Multiplicative (ZMod 2)) := ⊤
  have instMSC : MeasurableSingletonClass (Multiplicative (ZMod 2)) := ⟨fun _ ↦ trivial⟩
  let instMA : MulAction (Multiplicative (ZMod 2)) Unit :=
    { smul := fun _ u ↦ u
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  have instMCS : MeasurableConstSMul (Multiplicative (ZMod 2)) Unit :=
    ⟨fun _ ↦ measurable_const⟩
  obtain ⟨hp_prob, hsym, hgen, hm⟩ := isPoissonBoundary_zmod2_unit
  exact ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, inferInstance, instMS,
    instMSC, _, hp_prob, Unit, inferInstance, inferInstance, instMA, instMCS,
    Measure.dirac (), hsym, hgen, hm⟩

end Uniqueness

end PaperLib.ProbabilityTheory

end

end
