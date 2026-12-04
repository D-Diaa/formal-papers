module

public import PaperLib.Probability.ParabolicSPDE.GramSchmidtRep
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Spatial Predictability and Countable Smooth Test Density

This module provides the (under standard Lean axioms) predictable-version and countable-density
bridge for the 1D
Konno–Shiga cylindrical martingale representation:

1. **Iterated a.e. congruence** (`IsCylindricalWienerIntegral.congr_ae_ae`) allowing integrand
   modifications on iterated `P`-a.e. / `nnvolume`-a.e. sets.
2. **Predictable `EReal` `limsup` and indicator tools** (`isStronglyPredictable_limsup_ereal`,
   `isStronglyPredictable_Iic_indicator`, `isStronglyPredictable_Ioc_mul`).
3. **Countable dense sequence in $C_c^\infty(\mathbb{R})$** (`denseTestSeq`,
   `exists_denseTestSeq_approx`) via rational polynomials multiplied by `ContDiffBump`.
4. **Raw-`ℱ` predictable spatial pairings** via dyadic left-endpoint time approximation, Dynkin
   $\pi$-$\lambda$ induction on Borel sets in `(-R, R)`, and truncation for `u_s h_k φ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability Polynomial
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Iterated a.e. congruence for cylindrical Wiener integrals -/

section CylindricalCongr

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Iterated `P`-a.e. / `nnvolume`-a.e. equality of cylindrical integrands on `(0, T]` preserves
`IsCylindricalWienerIntegral`. -/
theorem IsCylindricalWienerIntegral.congr_ae_ae {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {β : ℕ → ℝ≥0 → Ω → ℝ} {Φ₁ Φ₂ : ℝ≥0 → Ω → ℕ → ℝ} {I : ℝ≥0 → Ω → ℝ}
    (h : IsCylindricalWienerIntegral ℱ P T β Φ₁ I)
    (hae : ∀ᵐ ω ∂P, ∀ᵐ r ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)),
      ∀ k : ℕ, Φ₁ r ω k = Φ₂ r ω k) :
    IsCylindricalWienerIntegral ℱ P T β Φ₂ I := by
  have hae_sub {t : ℝ≥0} (ht : t ≤ T) :
      ∀ᵐ ω ∂P, ∀ᵐ r ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)),
        ∀ k : ℕ, Φ₁ r ω k = Φ₂ r ω k :=
    hae.mono fun ω hω ↦
      ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl) hω
  have hbr_ae {t : ℝ≥0} (ht : t ≤ T) :
      cylindricalBracket Φ₁ t =ᵐ[P] cylindricalBracket Φ₂ t := by
    filter_upwards [hae_sub ht] with ω hω
    simp only [cylindricalBracket_apply]
    exact integral_congr_ae (hω.mono fun r hr ↦ tsum_congr fun k ↦ by rw [hr k])
  have hmode_ae (k : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
      (fun ω ↦ ∫ r in Set.Ioc (0 : ℝ≥0) t, Φ₁ r ω k ∂nnvolume) =ᵐ[P]
        fun ω ↦ ∫ r in Set.Ioc (0 : ℝ≥0) t, Φ₂ r ω k ∂nnvolume := by
    filter_upwards [hae_sub ht] with ω hω
    exact integral_congr_ae (hω.mono fun r hr ↦ hr k)
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · filter_upwards [h.2.2.2.2.1.1, hae] with ω hsum hω
    filter_upwards [hsum, hω] with r hr heq
    exact hr.congr fun k ↦ by rw [heq k]
  · filter_upwards [h.2.2.2.2.1.2.1, hae] with ω hint hω
    exact hint.congr (hω.mono fun r hr ↦ tsum_congr fun k ↦ by rw [hr k])
  · intro k
    filter_upwards [h.2.2.2.2.1.2.2 k, hae] with ω hint hω
    exact hint.congr (hω.mono fun r hr ↦ hr k)
  · intro t ht
    exact (h.2.2.2.2.2.1.1 t ht).congr (hbr_ae ht)
  · intro s t hst ht
    have h1 : (fun ω ↦ I t ω ^ 2 - cylindricalBracket Φ₂ t ω) =ᵐ[P]
        fun ω ↦ I t ω ^ 2 - cylindricalBracket Φ₁ t ω :=
      (hbr_ae ht).mono fun ω hω ↦ by simp [hω]
    have h2 : (fun ω ↦ I s ω ^ 2 - cylindricalBracket Φ₁ s ω) =ᵐ[P]
        fun ω ↦ I s ω ^ 2 - cylindricalBracket Φ₂ s ω :=
      (hbr_ae (hst.trans ht)).mono fun ω hω ↦ by simp [hω]
    exact ((condExp_congr_ae h1).trans (h.2.2.2.2.2.1.2 hst ht)).trans h2
  · intro k t ht
    exact ⟨(h.2.2.2.2.2.2.1 k t ht).1, (h.2.2.2.2.2.2.1 k t ht).2.congr (hmode_ae k ht)⟩
  · intro k s t hst ht
    have h1 : (fun ω ↦ I t ω * β k t ω - ∫ r in Set.Ioc (0 : ℝ≥0) t, Φ₂ r ω k ∂nnvolume) =ᵐ[P]
        fun ω ↦ I t ω * β k t ω - ∫ r in Set.Ioc (0 : ℝ≥0) t, Φ₁ r ω k ∂nnvolume :=
      (hmode_ae k ht).mono fun ω hω ↦ by simp [hω]
    have h2 : (fun ω ↦ I s ω * β k s ω - ∫ r in Set.Ioc (0 : ℝ≥0) s, Φ₁ r ω k ∂nnvolume) =ᵐ[P]
        fun ω ↦ I s ω * β k s ω - ∫ r in Set.Ioc (0 : ℝ≥0) s, Φ₂ r ω k ∂nnvolume :=
      (hmode_ae k (hst.trans ht)).mono fun ω hω ↦ by simp [hω]
    exact ((condExp_congr_ae h1).trans (h.2.2.2.2.2.2.2 k hst ht)).trans h2

end CylindricalCongr

/-! ### 2. Predictable `EReal` `limsup` and elementary indicator tools -/

section PredictableTools

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma measurable_limsup_ereal {α : Type*} [MeasurableSpace α] {f : ℕ → α → EReal}
    (hf : ∀ n, Measurable (f n)) :
    Measurable (fun x ↦ Filter.limsup (fun n ↦ f n x) Filter.atTop) :=
  Measurable.limsup hf

/-- The real part of the `EReal` `limsup` of a sequence of strongly predictable real processes is
strongly predictable. -/
theorem isStronglyPredictable_limsup_ereal {ℱ : Filtration ℝ≥0 mΩ} {f : ℕ → ℝ≥0 → Ω → ℝ}
    (hf : ∀ n, IsStronglyPredictable ℱ (f n)) :
    IsStronglyPredictable ℱ
      (fun s ω ↦ (Filter.limsup (fun n ↦ (f n s ω : EReal)) Filter.atTop).toReal) := by
  have hm : ∀ n, @Measurable (ℝ≥0 × Ω) EReal ℱ.predictable _
      (fun p ↦ (f n p.1 p.2 : EReal)) := fun n ↦
    measurable_coe_real_ereal.comp (hf n).measurable
  have hlim : @Measurable (ℝ≥0 × Ω) EReal ℱ.predictable _
      (fun p ↦ Filter.limsup (fun n ↦ (f n p.1 p.2 : EReal)) Filter.atTop) :=
    @measurable_limsup_ereal (ℝ≥0 × Ω) ℱ.predictable _ hm
  exact (measurable_ereal_toReal.comp hlim).stronglyMeasurable

/-- If `a n → L` in `ℝ`, then `(limsup (a n : EReal)).toReal = L`. -/
theorem toReal_limsup_coe_eq {a : ℕ → ℝ} {L : ℝ} (h : Tendsto a atTop (𝓝 L)) :
    (Filter.limsup (fun n ↦ (a n : EReal)) Filter.atTop).toReal = L := by
  have hE : Tendsto (fun n ↦ (a n : EReal)) atTop (𝓝 (L : EReal)) :=
    (continuous_coe_real_ereal.tendsto L).comp h
  rw [hE.limsup_eq, EReal.toReal_coe]

/-- The set `{(s, ω) | s ≤ T}` is predictable. -/
theorem measurableSet_predictable_Iic {ℱ : Filtration ℝ≥0 mΩ} (T : ℝ≥0) :
    MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | p.1 ≤ T} := by
  have heq : {p : ℝ≥0 × Ω | p.1 ≤ T} =
      ({(0 : ℝ≥0)} ×ˢ (Set.univ : Set Ω)) ∪ (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)) := by
    ext ⟨s, ω⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
      Set.mem_univ, and_true, Set.mem_Ioc]
    rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ s) with h0 | hpos
    · rw [← h0]; simp
    · exact ⟨fun h ↦ Or.inr ⟨hpos, h⟩, fun h ↦ h.elim (fun h0 ↦ absurd h0 hpos.ne') (fun h ↦ h.2)⟩
  rw [heq]
  have h0 : MeasurableSet[ℱ.predictable] ({(0 : ℝ≥0)} ×ˢ (Set.univ : Set Ω)) := by
    simpa only [NNReal.bot_eq_zero] using
      measurableSet_predictable_singleton_bot_prod (𝓕 := ℱ) MeasurableSet.univ
  exact h0.union (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)

/-- Truncating a strongly predictable process to `s ≤ T` preserves strong predictability. -/
theorem isStronglyPredictable_Iic_indicator {ℱ : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ}
    (hG : IsStronglyPredictable ℱ G) (T : ℝ≥0) :
    IsStronglyPredictable ℱ (fun s ω ↦ if s ≤ T then G s ω else 0) :=
  StronglyMeasurable.ite (measurableSet_predictable_Iic T) hG stronglyMeasurable_const

/-- An elementary left-endpoint indicator process `1_{(a, b]}(s) * g(ω)` with `g` strongly
`ℱ a`-measurable is strongly predictable. -/
theorem isStronglyPredictable_Ioc_mul {ℱ : Filtration ℝ≥0 mΩ} {a b : ℝ≥0} {g : Ω → ℝ}
    (hg : StronglyMeasurable[ℱ a] g) :
    IsStronglyPredictable ℱ (fun s ω ↦ if s ∈ Set.Ioc a b then g ω else 0) := by
  refine Measurable.stronglyMeasurable ?_
  intro B hB
  by_cases h0 : (0 : ℝ) ∈ B
  · have hpre : (Function.uncurry fun s ω ↦ if s ∈ Set.Ioc a b then g ω else 0) ⁻¹' B =
        (Set.Ioc a b ×ˢ (g ⁻¹' B)) ∪ (Set.Ioc a b ×ˢ (Set.univ : Set Ω))ᶜ := by
      ext ⟨s, ω⟩
      simp only [Set.mem_preimage, Function.uncurry, Set.mem_union, Set.mem_prod, Set.mem_compl_iff,
        Set.mem_univ, and_true]
      by_cases hs : s ∈ Set.Ioc a b
      · rw [ite_eq_left hs]; simp [hs]
      · rw [ite_eq_right hs]; simp [hs, h0]
    rw [hpre]
    exact (measurableSet_predictable_Ioc_prod a b (hg.measurable hB)).union
      (measurableSet_predictable_Ioc_prod a b MeasurableSet.univ).compl
  · have hpre : (Function.uncurry fun s ω ↦ if s ∈ Set.Ioc a b then g ω else 0) ⁻¹' B =
        Set.Ioc a b ×ˢ (g ⁻¹' B) := by
      ext ⟨s, ω⟩
      simp only [Set.mem_preimage, Function.uncurry, Set.mem_prod]
      by_cases hs : s ∈ Set.Ioc a b
      · rw [ite_eq_left hs]; simp [hs]
      · rw [ite_eq_right hs]; simp [hs, h0]
    rw [hpre]
    exact measurableSet_predictable_Ioc_prod a b (hg.measurable hB)

/-- Continuity of `t ↦ ∫ s in (0, t], g s ∂nnvolume` on `[0, T]` when `g` is integrable on
`(0, T]`. -/
theorem continuousOn_setIntegral_Ioc_nnvolume {T : ℝ≥0} {g : ℝ≥0 → ℝ}
    (hg : IntegrableOn g (Set.Ioc (0 : ℝ≥0) T) nnvolume) :
    ContinuousOn (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc (0 : ℝ≥0) t, g s ∂nnvolume) (Set.Icc 0 T) := by
  have hsub (t : ℝ≥0) (ht : t ≤ T) :
      ∫ s in Set.Ioc (0 : ℝ≥0) t, g s ∂nnvolume =
        ∫ s, (Set.Ioc (0 : ℝ≥0) t).indicator g s ∂(nnvolume.restrict (Set.Ioc 0 T)) := by
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc_right ht)]
  intro t ht
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  have htend : Tendsto (fun u : ℝ≥0 ↦ ∫ s, (Set.Ioc (0 : ℝ≥0) u).indicator g s
        ∂(nnvolume.restrict (Set.Ioc 0 T))) (𝓝[Set.Icc 0 T] t)
      (𝓝 (∫ s, (Set.Ioc (0 : ℝ≥0) t).indicator g s ∂(nnvolume.restrict (Set.Ioc 0 T)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖g s‖)
      (.of_forall fun u ↦ hg.aestronglyMeasurable.indicator measurableSet_Ioc)
      (.of_forall fun u ↦ .of_forall fun s ↦ by
        by_cases hs : s ∈ Set.Ioc 0 u <;> simp [hs])
      hg.norm ?_
    have hne : ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)), s ≠ t := by
      rw [ae_iff]
      have hsub_s : {s : ℝ≥0 | ¬ s ≠ t} ⊆ {t} := fun s hs ↦ by simpa using hs
      have hzero : nnvolume ({t} : Set ℝ≥0) = 0 := by
        rw [nnvolume_apply, Set.image_singleton, Real.volume_singleton]
      exact measure_mono_null hsub_s
        (le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hzero) bot_le)
    filter_upwards [hne] with s hst
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hlt)] with u hu
      by_cases hs0 : 0 < s
      · simp [Set.mem_Ioc, hs0, hlt.le, hu.le]
      · simp [Set.mem_Ioc, hs0]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hgt)] with u hu
      have h1 : s ∉ Set.Ioc 0 u := fun h ↦ not_lt.mpr h.2 hu
      have h2 : s ∉ Set.Ioc 0 t := fun h ↦ not_lt.mpr h.2 hgt
      simp [h1, h2]
  have htend' := htend.congr' (by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (hsub u hu.2).symm)
  rw [← hsub t ht.2] at htend'
  exact Metric.tendsto_nhdsWithin_nhds.mp htend'

end PredictableTools

/-! ### 3. Countable dense family in $C_c^\infty(\mathbb{R})$ -/

section CountableDenseSmooth

/-- Smooth compactly supported bump equal to `1` on `[-(k+1), k+1]` and `0` outside
`(-(k+2), k+2)`. -/
def smoothBump1D (k : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨(k : ℝ) + 1, (k : ℝ) + 2, by positivity, by linarith⟩

/-- Inner radius of `smoothBump1D k`. -/
@[simp] theorem smoothBump1D_rIn (k : ℕ) : (smoothBump1D k).rIn = (k : ℝ) + 1 := rfl

/-- Outer radius of `smoothBump1D k`. -/
@[simp] theorem smoothBump1D_rOut (k : ℕ) : (smoothBump1D k).rOut = (k : ℝ) + 2 := rfl

/-- Every `smoothBump1D k` is infinitely differentiable and compactly supported. -/
theorem smoothBump1D_smooth_compact (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothBump1D k) ∧ HasCompactSupport (smoothBump1D k) :=
  ⟨(smoothBump1D k).contDiff, (smoothBump1D k).hasCompactSupport⟩

/-- `ℕ × Polynomial ℚ` is countable. -/
theorem countable_nat_prod_ratPoly : Countable (ℕ × Polynomial ℚ) := by
  let enc : Polynomial ℚ → List ℚ :=
    fun p ↦ List.ofFn fun i : Fin (p.natDegree + 1) ↦ p.coeff i.1
  have henc : Function.Injective enc := by
    intro p q h
    have hlen : p.natDegree + 1 = q.natDegree + 1 := by
      have h1 := congrArg List.length h
      simpa [enc] using h1
    refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
    by_cases hn : n < p.natDegree + 1
    · have h1 : (enc p)[n]'(by simp [enc, hn]) = p.coeff n := List.getElem_ofFn _
      have h2 : (enc q)[n]'(by simp [enc, ← hlen, hn]) = q.coeff n := List.getElem_ofFn _
      rw [← h1, ← h2]
      simp [h]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hpoly : Countable (Polynomial ℚ) := Function.Injective.countable henc
  exact @instCountableProd ℕ (Polynomial ℚ) inferInstance hpoly

/-- Surjective enumeration of `ℕ × Polynomial ℚ` used to index `denseTestSeq`. -/
def denseTestEnum : ℕ → ℕ × Polynomial ℚ :=
  Classical.choose (@exists_surjective_nat (ℕ × Polynomial ℚ) _ countable_nat_prod_ratPoly)

/-- Surjectivity of `denseTestEnum`. -/
theorem denseTestEnum_surjective : Function.Surjective denseTestEnum :=
  Classical.choose_spec (@exists_surjective_nat (ℕ × Polynomial ℚ) _ countable_nat_prod_ratPoly)

/-- Explicit countable dense sequence in $C_c^\infty(\mathbb{R})$ formed by multiplying rational
polynomials by `smoothBump1D`. -/
def denseTestSeq (n : ℕ) (x : ℝ) : ℝ :=
  ((denseTestEnum n).2.map (Rat.castHom ℝ)).eval x * smoothBump1D (denseTestEnum n).1 x

/-- Every function in `denseTestSeq` is infinitely smooth and compactly supported. -/
theorem denseTestSeq_smooth_compact (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (denseTestSeq n) ∧ HasCompactSupport (denseTestSeq n) := by
  let p : Polynomial ℝ := (denseTestEnum n).2.map (Rat.castHom ℝ)
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ p.eval x) := by
    have heq : (fun x : ℝ ↦ p.eval x) =
        fun x ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i := by
      ext x; rw [Polynomial.eval_eq_sum_range]
    rw [heq]
    exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)
  exact ⟨hp.mul (smoothBump1D (denseTestEnum n).1).contDiff,
    (smoothBump1D (denseTestEnum n).1).hasCompactSupport.mul_left⟩

/-- Uniform approximation of any `φ ∈ C_c^\infty(ℝ)` by a subsequence of `denseTestSeq` with
uniformly bounded common support `[-R, R]`. -/
theorem exists_denseTestSeq_approx {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ) :
    ∃ (R : ℕ) (seq : ℕ → ℕ), 0 < R ∧
      (∀ x : ℝ, (R : ℝ) < |x| → φ x = 0) ∧
      (∀ r : ℕ, ∀ x : ℝ, (R : ℝ) < |x| → denseTestSeq (seq r) x = 0) ∧
      (∀ r : ℕ, ∀ x : ℝ, |denseTestSeq (seq r) x - φ x| ≤ 1 / ((r : ℝ) + 1)) := by
  obtain ⟨r₀, hr₀⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hφ.2.isBounded
  obtain ⟨k, hk⟩ := exists_nat_gt (max r₀ 0)
  have hφ_zero_k : ∀ x : ℝ, (k : ℝ) + 1 < |x| → φ x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ Metric.closedBall (0 : ℝ) r₀ := hr₀ (subset_tsupport φ hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    linarith [le_max_left r₀ 0]
  have hφ_mul (x : ℝ) : φ x = φ x * smoothBump1D k x := by
    by_cases hx : |x| ≤ (k : ℝ) + 1
    · have hmem : x ∈ Metric.closedBall (0 : ℝ) (smoothBump1D k).rIn := by
        simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, smoothBump1D] using hx
      rw [(smoothBump1D k).one_of_mem_closedBall hmem, mul_one]
    · rw [hφ_zero_k x (lt_of_not_ge hx), zero_mul]
  let R : ℕ := k + 2
  have hR_pos : 0 < R := by omega
  have hR_cast : (R : ℝ) = (k : ℝ) + 2 := by push_cast [R]; ring
  have hstep (r : ℕ) : ∃ n : ℕ,
      (∀ x : ℝ, (R : ℝ) < |x| → denseTestSeq n x = 0) ∧
      (∀ x : ℝ, |denseTestSeq n x - φ x| ≤ 1 / ((r : ℝ) + 1)) := by
    let ε : ℝ := 1 / (2 * ((r : ℝ) + 1))
    have hε : 0 < ε := by positivity
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-(R : ℝ)) (R : ℝ) φ
      hφ.1.continuous.continuousOn ε hε
    let d : ℕ := p.natDegree
    let B : ℝ := ((d : ℝ) + 1) * (max 1 (R : ℝ)) ^ d
    have hB_pos : 0 < B := by positivity
    have hrat (j : ℕ) : ∃ q : ℚ, |(q : ℝ) - p.coeff j| < ε / B := by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
        (show p.coeff j - ε / B < p.coeff j + ε / B by linarith [div_pos hε hB_pos])
      exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
    choose qf hqf using hrat
    let q : Polynomial ℚ := ∑ j ∈ Finset.range (d + 1), Polynomial.C (qf j) * Polynomial.X ^ j
    obtain ⟨n, hn⟩ := denseTestEnum_surjective (k, q)
    refine ⟨n, fun x hx ↦ ?_, fun x ↦ ?_⟩
    · simp only [denseTestSeq, hn]
      have hdist : (smoothBump1D k).rOut ≤ dist x 0 := by
        rw [dist_zero_right, Real.norm_eq_abs]
        change (k : ℝ) + 2 ≤ |x|
        linarith
      rw [(smoothBump1D k).zero_of_le_dist hdist, mul_zero]
    · simp only [denseTestSeq, hn]
      by_cases hx : |x| ≤ (R : ℝ)
      · have hx_mem : x ∈ Set.Icc (-(R : ℝ)) (R : ℝ) := abs_le.mp hx
        have hq_eval : (q.map (Rat.castHom ℝ)).eval x =
            ∑ j ∈ Finset.range (d + 1), (qf j : ℝ) * x ^ j := by
          dsimp only [q]
          rw [Polynomial.map_sum]
          change (Polynomial.evalRingHom x) _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [Polynomial.evalRingHom]
        have hp_eval : p.eval x = ∑ j ∈ Finset.range (d + 1), p.coeff j * x ^ j :=
          Polynomial.eval_eq_sum_range (p := p) (x := x)
        have hqp : |(q.map (Rat.castHom ℝ)).eval x - p.eval x| ≤ ε := by
          rw [hq_eval, hp_eval, ← Finset.sum_sub_distrib]
          calc |∑ j ∈ Finset.range (d + 1), ((qf j : ℝ) * x ^ j - p.coeff j * x ^ j)|
              ≤ ∑ j ∈ Finset.range (d + 1), |(qf j : ℝ) * x ^ j - p.coeff j * x ^ j| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ Finset.range (d + 1), (ε / ((d : ℝ) + 1)) := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                have hpow : |x| ^ j ≤ (max 1 (R : ℝ)) ^ d := by
                  calc |x| ^ j ≤ (max 1 (R : ℝ)) ^ j :=
                        pow_le_pow_left₀ (abs_nonneg x) (hx.trans (le_max_right 1 (R : ℝ))) j
                    _ ≤ (max 1 (R : ℝ)) ^ d :=
                        pow_le_pow_right₀ (le_max_left 1 (R : ℝ)) hjd
                have hfac : |(qf j : ℝ) * x ^ j - p.coeff j * x ^ j| =
                    |(qf j : ℝ) - p.coeff j| * |x| ^ j := by
                  rw [← sub_mul, abs_mul, abs_pow]
                rw [hfac]
                calc |(qf j : ℝ) - p.coeff j| * |x| ^ j
                    ≤ (ε / B) * (max 1 (R : ℝ)) ^ d :=
                      mul_le_mul (hqf j).le hpow (pow_nonneg (abs_nonneg x) j)
                        (div_pos hε hB_pos).le
                  _ = ε / ((d : ℝ) + 1) := by
                      dsimp only [B]; field_simp
            _ = ε := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
                field_simp
        have hqφ : |(q.map (Rat.castHom ℝ)).eval x - φ x| ≤ 2 * ε := by
          calc |(q.map (Rat.castHom ℝ)).eval x - φ x|
              ≤ |(q.map (Rat.castHom ℝ)).eval x - p.eval x| + |p.eval x - φ x| :=
                abs_sub_le _ _ _
            _ ≤ ε + ε := add_le_add hqp (hp x hx_mem).le
            _ = 2 * ε := by ring
        have h2ε : 2 * ε = 1 / ((r : ℝ) + 1) := by dsimp only [ε]; field_simp
        rw [hφ_mul x, ← sub_mul, abs_mul, abs_of_nonneg (smoothBump1D k).nonneg]
        calc |(q.map (Rat.castHom ℝ)).eval x - φ x| * smoothBump1D k x
            ≤ (2 * ε) * 1 := mul_le_mul hqφ (smoothBump1D k).le_one
              (smoothBump1D k).nonneg (by positivity)
          _ = 1 / ((r : ℝ) + 1) := by rw [mul_one, h2ε]
      · have hgt : (R : ℝ) < |x| := lt_of_not_ge hx
        have hdist : (smoothBump1D k).rOut ≤ dist x 0 := by
          rw [dist_zero_right, Real.norm_eq_abs]
          change (k : ℝ) + 2 ≤ |x|
          linarith
        rw [(smoothBump1D k).zero_of_le_dist hdist, mul_zero,
          hφ_zero_k x (by linarith), sub_self, abs_zero]
        positivity
  choose seq hseq_supp hseq_bd using hstep
  exact ⟨R, seq, hR_pos, fun x hx ↦ hφ_zero_k x (by linarith), hseq_supp, hseq_bd⟩

end CountableDenseSmooth

/-! ### 4. Raw-`ℱ` predictable versions of spatial pairings -/

section SpatialPredictablePairings

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Dyadic left-endpoint approximation produces a strongly predictable version of
`(s, ω) ↦ ∫ x, u s ω x * φ x` on `(0, T]` whenever the pairing is adapted and a.s. continuous on
`[0, T]`. -/
theorem exists_predictable_pairing_smooth {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (hT : 0 < T) {u : ℝ≥0 → Ω → ℝ → ℝ} {φ : ℝ → ℝ}
    (hsm : ∀ t ≤ T, StronglyMeasurable[ℱ t] (fun ω ↦ ∫ x, u t ω x * φ x))
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ ∫ x, u t ω x * φ x) (Set.Icc 0 T)) :
    ∃ G : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ G ∧ (∀ s ω, T < s → G s ω = 0) ∧
      ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc (0 : ℝ≥0) T, G s ω = ∫ x, u s ω x * φ x := by
  let pt (n j : ℕ) : ℝ≥0 := T * ((j : ℝ≥0) / (2 ^ n : ℝ≥0))
  have hpt_le (n j : ℕ) (hj : j ≤ 2 ^ n) : pt n j ≤ T := by
    have hdiv : (j : ℝ≥0) / (2 ^ n : ℝ≥0) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast hj
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiv bot_le
  let A (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
    ∑ j ∈ Finset.range (2 ^ n),
      if s ∈ Set.Ioc (pt n j) (pt n (j + 1)) then ∫ x, u (pt n j) ω x * φ x else 0
  have hA_sp (n : ℕ) : IsStronglyPredictable ℱ (A n) := by
    refine isStronglyPredictable_finsetSum (Finset.range (2 ^ n)) fun j hj ↦ ?_
    have hj_le : j ≤ 2 ^ n := (Finset.mem_range.mp hj).le
    exact isStronglyPredictable_Ioc_mul (hsm (pt n j) (hpt_le n j hj_le))
  let G (s : ℝ≥0) (ω : Ω) : ℝ :=
    if s ≤ T then (Filter.limsup (fun n ↦ (A n s ω : EReal)) Filter.atTop).toReal else 0
  have hG_sp : IsStronglyPredictable ℱ G :=
    isStronglyPredictable_Iic_indicator (isStronglyPredictable_limsup_ereal hA_sp) T
  have hG_0 (s : ℝ≥0) (ω : Ω) (hs : T < s) : G s ω = 0 := by
    simp [G, not_le.mpr hs]
  refine ⟨G, hG_sp, hG_0, ?_⟩
  filter_upwards [hcont] with ω hω
  intro s hs
  have hidx (n : ℕ) : ∃ j < 2 ^ n, s ∈ Set.Ioc (pt n j) (pt n (j + 1)) := by
    have hlt_pow : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    let r : ℝ := ((s : ℝ) / (T : ℝ)) * (2 ^ n : ℝ)
    have hr_pos : 0 < r := by
      have hs0 : (0 : ℝ) < (s : ℝ) := hs.1
      have hT0 : (0 : ℝ) < (T : ℝ) := hT
      positivity
    have hr_le : r ≤ (2 ^ n : ℝ) := by
      have hsT : (s : ℝ) / (T : ℝ) ≤ 1 :=
        (div_le_one (show (0 : ℝ) < (T : ℝ) from hT)).mpr (by exact_mod_cast hs.2)
      nlinarith
    let m : ℕ := Nat.ceil r
    have hm_pos : 0 < m := Nat.ceil_pos.mpr hr_pos
    have hm_le : m ≤ 2 ^ n := Nat.ceil_le.mpr (by exact_mod_cast hr_le)
    let j : ℕ := m - 1
    have hj_lt : j < 2 ^ n := by omega
    have hj1 : j + 1 = m := by omega
    refine ⟨j, hj_lt, ?_, ?_⟩
    · have hj_lt_r : (j : ℝ) < r := by
        by_contra hge
        have hle : r ≤ (j : ℝ) := not_lt.mp hge
        have : m ≤ j := Nat.ceil_le.mpr hle
        omega
      have hT0 : (0 : ℝ) < (T : ℝ) := hT
      rw [← NNReal.coe_lt_coe]
      push_cast [pt]
      have : (T : ℝ) * ((j : ℝ) / (2 ^ n : ℝ)) < (T : ℝ) * (r / (2 ^ n : ℝ)) :=
        mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hj_lt_r hlt_pow) hT0
      have hr_eq : (T : ℝ) * (r / (2 ^ n : ℝ)) = (s : ℝ) := by
        dsimp only [r]; field_simp
      linarith
    · have hr_le_m : r ≤ (j + 1 : ℕ) := by rw [hj1]; exact Nat.le_ceil r
      have hT0 : (0 : ℝ) < (T : ℝ) := hT
      rw [← NNReal.coe_le_coe]
      push_cast [pt]
      have : (T : ℝ) * (r / (2 ^ n : ℝ)) ≤ (T : ℝ) * (((j : ℝ) + 1) / (2 ^ n : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hlt_pow.le) hT0.le
        exact_mod_cast hr_le_m
      have hr_eq : (T : ℝ) * (r / (2 ^ n : ℝ)) = (s : ℝ) := by
        dsimp only [r]; field_simp
      linarith
  choose jf hjf_lt hjf_mem using hidx
  have hpt_mono (n a b : ℕ) (hab : a ≤ b) : pt n a ≤ pt n b := by
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ bot_le) bot_le
    exact_mod_cast hab
  have hA_eq (n : ℕ) : A n s ω = ∫ x, u (pt n (jf n)) ω x * φ x := by
    dsimp only [A]
    rw [Finset.sum_eq_single (jf n)]
    · exact ite_eq_left (hjf_mem n)
    · intro k _ hkne
      refine ite_eq_right fun hkmem ↦ ?_
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · exact not_lt.mpr (hkmem.2.trans (hpt_mono n (k + 1) (jf n) (Nat.succ_le_of_lt hlt)))
          (hjf_mem n).1
      · exact not_lt.mpr ((hjf_mem n).2.trans (hpt_mono n (jf n + 1) k (Nat.succ_le_of_lt hgt)))
          hkmem.1
    · intro hnot; exact absurd (Finset.mem_range.mpr (hjf_lt n)) hnot
  have hpt_tend : Tendsto (fun n ↦ pt n (jf n)) atTop (𝓝[Set.Icc 0 T] s) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, .of_forall fun n ↦ ⟨bot_le, hpt_le n (jf n) (hjf_lt n).le⟩⟩
    rw [← NNReal.tendsto_coe]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hpow : Tendsto (fun n : ℕ ↦ (T : ℝ) / (2 ^ n : ℝ)) atTop (𝓝 0) := by
      simp_rw [div_eq_mul_inv]
      have hinv : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      simpa only [mul_zero] using hinv.const_mul (T : ℝ)
    filter_upwards [(Metric.tendsto_nhds.mp hpow) ε hε] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
    rw [Real.dist_eq]
    have h1 : (pt n (jf n) : ℝ) < (s : ℝ) := by exact_mod_cast (hjf_mem n).1
    have h2 : (s : ℝ) ≤ (pt n (jf n + 1) : ℝ) := by exact_mod_cast (hjf_mem n).2
    have hdiff : (pt n (jf n + 1) : ℝ) - (pt n (jf n) : ℝ) = (T : ℝ) / (2 ^ n : ℝ) := by
      push_cast [pt]; ring
    rw [abs_of_neg (sub_neg.mpr h1)]
    linarith
  have hA_tend : Tendsto (fun n ↦ A n s ω) atTop (𝓝 (∫ x, u s ω x * φ x)) := by
    simp_rw [hA_eq]
    exact (hω s ⟨hs.1.le, hs.2⟩).tendsto.comp hpt_tend
  simp only [G, ite_eq_left hs.2]
  exact toReal_limsup_coe_eq hA_tend

/-- Every open interval `(a, b)` admits a sequence of compactly supported smooth bumps converging
pointwise to `1_{(a, b)}` with `0 ≤ φ_m ≤ 1_{(a, b)}`. -/
private lemma exists_smooth_approx_Ioo (a b : ℝ) :
    ∃ φ : ℕ → ℝ → ℝ, (∀ m, ContDiff ℝ (⊤ : ℕ∞) (φ m) ∧ HasCompactSupport (φ m)) ∧
      (∀ m x, 0 ≤ φ m x) ∧ (∀ m x, φ m x ≤ (Set.Ioo a b).indicator 1 x) ∧
      ∀ x : ℝ, Tendsto (fun m ↦ φ m x) atTop (𝓝 ((Set.Ioo a b).indicator 1 x)) := by
  by_cases hab : a < b
  · let c : ℝ := (a + b) / 2
    let r : ℝ := (b - a) / 2
    have hr : 0 < r := by dsimp only [r]; linarith
    let bf (m : ℕ) : ContDiffBump c :=
      ⟨r * ((m : ℝ) + 1) / ((m : ℝ) + 3), r * ((m : ℝ) + 2) / ((m : ℝ) + 3),
        by positivity, by
          refine div_lt_div_of_pos_right ?_ (by positivity)
          nlinarith⟩
    refine ⟨fun m x ↦ bf m x, fun m ↦ ⟨(bf m).contDiff, (bf m).hasCompactSupport⟩,
      fun m x ↦ (bf m).nonneg, fun m x ↦ ?_, fun x ↦ ?_⟩
    · by_cases hx : x ∈ Set.Ioo a b
      · rw [Set.indicator_of_mem hx, Pi.one_apply]
        exact (bf m).le_one
      · rw [Set.indicator_of_notMem hx]
        have hdist : (bf m).rOut ≤ dist x c := by
          rw [Real.dist_eq]
          have hge : r ≤ |x - c| := by
            by_contra hlt
            have hlt' := abs_lt.mp (lt_of_not_ge hlt)
            exact hx ⟨by dsimp only [c, r] at hlt'; linarith,
              by dsimp only [c, r] at hlt'; linarith⟩
          have hrout : (bf m).rOut ≤ r := by
            dsimp only [bf]
            rw [div_le_iff₀ (by positivity)]
            nlinarith
          exact hrout.trans hge
        dsimp only
        rw [(bf m).zero_of_le_dist hdist]
    · by_cases hx : x ∈ Set.Ioo a b
      · rw [Set.indicator_of_mem hx, Pi.one_apply]
        have hdist : dist x c < r := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by dsimp only [c, r]; linarith [hx.1], by dsimp only [c, r]; linarith [hx.2]⟩
        obtain ⟨N, hN⟩ := exists_nat_gt (2 * r / (r - dist x c))
        refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
        have hgap : 0 < r - dist x c := sub_pos.mpr hdist
        have hm' : 2 * r / (r - dist x c) < (m : ℝ) + 3 := by
          have : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        have hmul : 2 * r < ((m : ℝ) + 3) * (r - dist x c) := (div_lt_iff₀ hgap).mp hm'
        have hmem : x ∈ Metric.closedBall c (bf m).rIn := by
          rw [Metric.mem_closedBall]
          dsimp only [bf]
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        exact ((bf m).one_of_mem_closedBall hmem).symm
      · rw [Set.indicator_of_notMem hx]
        refine tendsto_const_nhds.congr fun m ↦ ?_
        have hdist : (bf m).rOut ≤ dist x c := by
          rw [Real.dist_eq]
          have hge : r ≤ |x - c| := by
            by_contra hlt
            have hlt' := abs_lt.mp (lt_of_not_ge hlt)
            exact hx ⟨by dsimp only [c, r] at hlt'; linarith,
              by dsimp only [c, r] at hlt'; linarith⟩
          have hrout : (bf m).rOut ≤ r := by
            dsimp only [bf]
            rw [div_le_iff₀ (by positivity)]
            nlinarith
          exact hrout.trans hge
        exact ((bf m).zero_of_le_dist hdist).symm
  · have hemp : Set.Ioo a b = ∅ := Set.Ioo_eq_empty hab
    refine ⟨fun _ _ ↦ 0, fun _ ↦ ⟨contDiff_const, HasCompactSupport.zero⟩,
      fun _ _ ↦ le_rfl, fun _ _ ↦ by simp [hemp], fun _ ↦ by simp [hemp]⟩

/-- Dynkin $\pi$-$\lambda$ construction of raw-`ℱ` predictable spatial pairings for all Borel sets
intersected with `(-R, R)`. -/
theorem exists_predictable_pairing_indicator_Ioo {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {u : ℝ≥0 → Ω → ℝ → ℝ} (R : ℕ)
    (hu_nn : ∀ t ≤ T, ∀ ω x, 0 ≤ u t ω x)
    (hu_int : ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T),
      IntegrableOn (u s ω) (Set.Ioo (-(R : ℝ)) (R : ℝ)) volume)
    (hsmooth : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ →
      ∃ G : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ G ∧ (∀ s ω, T < s → G s ω = 0) ∧
        ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), G s ω = ∫ x, u s ω x * φ x)
    {E : Set ℝ} (hE : MeasurableSet E) :
    ∃ G : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ G ∧ (∀ s ω, T < s → G s ω = 0) ∧
      ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T),
        G s ω = ∫ x, u s ω x * (E ∩ Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator 1 x := by
  have hIoo (a b : ℝ) (ha : -(R : ℝ) ≤ a) (hb : b ≤ (R : ℝ)) :
      ∃ G : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ G ∧ (∀ s ω, T < s → G s ω = 0) ∧
        ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T),
          G s ω = ∫ x, u s ω x * (Set.Ioo a b).indicator 1 x := by
    obtain ⟨φ, hφ_sc, hφ_nn, hφ_le, hφ_tend⟩ := exists_smooth_approx_Ioo a b
    have hG_step (m : ℕ) := hsmooth (φ m) (hφ_sc m)
    choose Gm hGm_sp hGm_0 hGm_ae using hG_step
    let G (s : ℝ≥0) (ω : Ω) : ℝ :=
      if s ≤ T then (Filter.limsup (fun m ↦ (Gm m s ω : EReal)) Filter.atTop).toReal else 0
    refine ⟨G, isStronglyPredictable_Iic_indicator (isStronglyPredictable_limsup_ereal hGm_sp) T,
      fun s ω hs ↦ by simp [G, not_le.mpr hs], ?_⟩
    filter_upwards [hu_int, ae_all_iff.mpr hGm_ae] with ω hω_int hω_Gm
    have hmem_T : ∀ᵐ s ∂(timeMeasure T), s ≤ T := by
      rw [timeMeasure_eq_nnvolume_restrict]
      exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hs.2
    filter_upwards [hω_int, ae_all_iff.mpr hω_Gm, hmem_T] with s hs_int hs_Gm hsT
    have hsub : Set.Ioo a b ⊆ Set.Ioo (-(R : ℝ)) (R : ℝ) := Set.Ioo_subset_Ioo ha hb
    have hbound_int : Integrable (fun x ↦ (Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator (u s ω) x)
        volume := hs_int.integrable_indicator measurableSet_Ioo
    have hmeas_u : AEStronglyMeasurable
        (fun x ↦ (Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator (u s ω) x) volume :=
      hbound_int.aestronglyMeasurable
    have hlim : Tendsto (fun m ↦ ∫ x, u s ω x * φ m x) atTop
        (𝓝 (∫ x, u s ω x * (Set.Ioo a b).indicator 1 x)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ (Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator (u s ω) x) ?_ hbound_int ?_ ?_
      · intro m
        have heq : (fun x ↦ u s ω x * φ m x) =
            fun x ↦ (Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator (u s ω) x * φ m x := by
          ext x
          by_cases hx : x ∈ Set.Ioo (-(R : ℝ)) (R : ℝ)
          · simp [hx]
          · have hx' : x ∉ Set.Ioo a b := fun h ↦ hx (hsub h)
            have hle0 : φ m x ≤ 0 := by simpa [hx'] using hφ_le m x
            have h0 : φ m x = 0 := le_antisymm hle0 (hφ_nn m x)
            simp [hx, h0]
        rw [heq]
        exact hmeas_u.mul (hφ_sc m).1.continuous.aestronglyMeasurable
      · intro m
        refine .of_forall fun x ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hu_nn s hsT ω x) (hφ_nn m x))]
        by_cases hx : x ∈ Set.Ioo (-(R : ℝ)) (R : ℝ)
        · rw [Set.indicator_of_mem hx]
          have hle1 : φ m x ≤ 1 := by
            have h1 := hφ_le m x
            by_cases hx' : x ∈ Set.Ioo a b <;> simp [hx'] at h1 <;> linarith
          nlinarith [hu_nn s hsT ω x]
        · have hx' : x ∉ Set.Ioo a b := fun h ↦ hx (hsub h)
          have h0 : φ m x = 0 := le_antisymm (by simpa [hx'] using hφ_le m x) (hφ_nn m x)
          simp [hx, h0]
      · refine .of_forall fun x ↦ (hφ_tend x).const_mul (u s ω x)
    have hGm_lim : Tendsto (fun m ↦ Gm m s ω) atTop
        (𝓝 (∫ x, u s ω x * (Set.Ioo a b).indicator 1 x)) := by
      simpa only [hs_Gm] using hlim
    simp only [G, ite_eq_left hsT]
    exact toReal_limsup_coe_eq hGm_lim
  obtain ⟨G_all, hG_all_sp, hG_all_0, hG_all_ae⟩ := hIoo (-(R : ℝ)) (R : ℝ) le_rfl le_rfl
  refine MeasurableSpace.induction_on_inter
    (C := fun S _ ↦ ∃ G : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ G ∧ (∀ s ω, T < s → G s ω = 0) ∧
      ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T),
        G s ω = ∫ x, u s ω x * (S ∩ Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator 1 x)
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iio ℝ)) isPiSystem_Iio ?_ ?_ ?_ ?_ E hE
  · refine ⟨fun _ _ ↦ 0, stronglyMeasurable_const, fun _ _ _ ↦ rfl,
      .of_forall fun _ ↦ .of_forall fun _ ↦ by simp⟩
  · rintro _ ⟨a, rfl⟩
    have heq : Set.Iio a ∩ Set.Ioo (-(R : ℝ)) (R : ℝ) = Set.Ioo (-(R : ℝ)) (min a (R : ℝ)) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo, lt_min_iff]; tauto
    rw [heq]
    exact hIoo (-(R : ℝ)) (min a (R : ℝ)) le_rfl (min_le_right _ _)
  · rintro S hS ⟨GS, hGS_sp, hGS_0, hGS_ae⟩
    refine ⟨fun s ω ↦ G_all s ω - GS s ω, hG_all_sp.sub hGS_sp,
      fun s ω hs ↦ by simp [hG_all_0 s ω hs, hGS_0 s ω hs], ?_⟩
    filter_upwards [hu_int, hG_all_ae, hGS_ae] with ω hω_int hω_all hω_S
    filter_upwards [hω_int, hω_all, hω_S] with s hs_int hs_all hs_S
    rw [hs_all, hs_S]
    have hint_all : Integrable (fun x ↦ u s ω x * (Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator 1 x)
        volume := by
      have heq : (fun x ↦ u s ω x * (Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator 1 x) =
          (Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator (u s ω) := by
        ext x; by_cases hx : x ∈ Set.Ioo (-(R : ℝ)) (R : ℝ) <;> simp [hx]
      rw [heq]; exact hs_int.integrable_indicator measurableSet_Ioo
    have hint_S : Integrable (fun x ↦ u s ω x * (S ∩ Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator 1 x)
        volume := by
      have heq : (fun x ↦ u s ω x * (S ∩ Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator 1 x) =
          S.indicator (fun x ↦ u s ω x * (Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator 1 x) := by
        ext x
        by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ Set.Ioo (-(R : ℝ)) (R : ℝ) <;> simp [h1, h2]
      rw [heq]; exact hint_all.indicator hS
    rw [← integral_sub hint_all hint_S]
    congr 1; ext x
    by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ Set.Ioo (-(R : ℝ)) (R : ℝ) <;> simp [h1, h2]
  · intro f hf_disj hf_meas hIH
    choose Gf hGf_sp hGf_0 hGf_ae using hIH
    let Sn (N : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := ∑ n ∈ Finset.range N, Gf n s ω
    have hSn_sp (N : ℕ) : IsStronglyPredictable ℱ (Sn N) :=
      isStronglyPredictable_finsetSum (Finset.range N) fun n _ ↦ hGf_sp n
    let G (s : ℝ≥0) (ω : Ω) : ℝ :=
      if s ≤ T then (Filter.limsup (fun N ↦ (Sn N s ω : EReal)) Filter.atTop).toReal else 0
    refine ⟨G, isStronglyPredictable_Iic_indicator (isStronglyPredictable_limsup_ereal hSn_sp) T,
      fun s ω hs ↦ by simp [G, not_le.mpr hs], ?_⟩
    filter_upwards [hu_int, ae_all_iff.mpr hGf_ae] with ω hω_int hω_Gf
    have hmem_T : ∀ᵐ s ∂(timeMeasure T), s ≤ T := by
      rw [timeMeasure_eq_nnvolume_restrict]
      exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hs.2
    filter_upwards [hω_int, ae_all_iff.mpr hω_Gf, hmem_T] with s hs_int hs_Gf hsT
    have hbound : Integrable (fun x ↦ (Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator (u s ω) x) volume :=
      hs_int.integrable_indicator measurableSet_Ioo
    have hint_n (n : ℕ) : Integrable
        (fun x ↦ u s ω x * (f n ∩ Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator 1 x) volume := by
      have heq : (fun x ↦ u s ω x * (f n ∩ Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator 1 x) =
          (f n).indicator ((Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator (u s ω)) := by
        ext x
        by_cases h1 : x ∈ f n <;> by_cases h2 : x ∈ Set.Ioo (-(R : ℝ)) (R : ℝ) <;> simp [h1, h2]
      rw [heq]; exact hbound.indicator (hf_meas n)
    have hSn_eq (N : ℕ) : Sn N s ω =
        ∫ x, (∑ n ∈ Finset.range N,
          u s ω x * (f n ∩ Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator 1 x) := by
      dsimp only [Sn]
      simp_rw [hs_Gf]
      exact (integral_finsetSum (Finset.range N) fun n _ ↦ hint_n n).symm
    have hlim : Tendsto (fun N ↦ Sn N s ω) atTop
        (𝓝 (∫ x, u s ω x * ((⋃ n, f n) ∩ Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator 1 x)) := by
      simp_rw [hSn_eq]
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ (Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator (u s ω) x)
        (fun N ↦ (integrable_finsetSum (Finset.range N) fun n _ ↦ hint_n n).aestronglyMeasurable)
        hbound (fun N ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
      · rw [Real.norm_eq_abs]
        have hsum_nn : 0 ≤ ∑ n ∈ Finset.range N,
            u s ω x * (f n ∩ Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator 1 x :=
          Finset.sum_nonneg fun n _ ↦ mul_nonneg (hu_nn s hsT ω x)
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
        rw [abs_of_nonneg hsum_nn]
        by_cases hx : x ∈ Set.Ioo (-(R : ℝ)) (R : ℝ)
        · rw [Set.indicator_of_mem hx]
          by_cases hex : ∃ n ∈ Finset.range N, x ∈ f n
          · obtain ⟨n₀, hn₀, hx₀⟩ := hex
            rw [Finset.sum_eq_single n₀]
            · simp [hx₀, hx]
            · intro n _ hne
              have hnot : x ∉ f n := fun hxn ↦
                Set.disjoint_left.mp (hf_disj hne) hxn hx₀
              simp [hnot]
            · intro hnot; exact absurd hn₀ hnot
          · push Not at hex
            have h0 : ∑ n ∈ Finset.range N,
                u s ω x * (f n ∩ Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator 1 x = 0 :=
              Finset.sum_eq_zero fun n hn ↦ by simp [hex n hn]
            rw [h0]; exact hu_nn s hsT ω x
        · simp [hx]
      · by_cases hx : x ∈ (⋃ n, f n) ∩ Set.Ioo (-(R : ℝ)) (R : ℝ)
        · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
          obtain ⟨⟨_, ⟨n₀, rfl⟩, hx₀⟩, hxI⟩ := hx
          refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨n₀ + 1, fun N hN ↦ ?_⟩)
          dsimp only
          symm
          rw [Finset.sum_eq_single n₀]
          · simp [hx₀, hxI]
          · intro n _ hne
            have hnot : x ∉ f n := fun hxn ↦
              Set.disjoint_left.mp (hf_disj hne) hxn hx₀
            simp [hnot]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [Set.indicator_of_notMem hx, mul_zero]
          refine tendsto_const_nhds.congr fun N ↦ ?_
          symm
          refine Finset.sum_eq_zero fun n _ ↦ ?_
          have hnot : x ∉ f n ∩ Set.Ioo (-(R : ℝ)) (R : ℝ) := fun h ↦
            hx ⟨Set.mem_iUnion.mpr ⟨n, h.1⟩, h.2⟩
          simp [hnot]
    simp only [G, ite_eq_left hsT]
    exact toReal_limsup_coe_eq hlim

/-- Raw-`ℱ` predictable spatial pairing for any bounded nonnegative measurable function supported in
`(-R, R)`. -/
private lemma exists_predictable_pairing_nonneg_bounded_Ioo {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {u : ℝ≥0 → Ω → ℝ → ℝ} (R : ℕ)
    (hu_nn : ∀ t ≤ T, ∀ ω x, 0 ≤ u t ω x)
    (hu_int : ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T),
      IntegrableOn (u s ω) (Set.Ioo (-(R : ℝ)) (R : ℝ)) volume)
    (hsmooth : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ →
      ∃ G : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ G ∧ (∀ s ω, T < s → G s ω = 0) ∧
        ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), G s ω = ∫ x, u s ω x * φ x)
    {g : ℝ → ℝ} (hg_meas : Measurable g) {C : ℝ} (hC : 0 ≤ C)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_le : ∀ x, g x ≤ C)
    (hg_supp : ∀ x, x ∉ Set.Ioo (-(R : ℝ)) (R : ℝ) → g x = 0) :
    ∃ G : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ G ∧ (∀ s ω, T < s → G s ω = 0) ∧
      ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), G s ω = ∫ x, u s ω x * g x := by
  let E (n j : ℕ) : Set ℝ := g ⁻¹' Set.Ici (C * ((j : ℝ) + 1) / (2 ^ n : ℝ))
  have hE_meas (n j : ℕ) : MeasurableSet (E n j) := hg_meas measurableSet_Ici
  have hE_step (n j : ℕ) := exists_predictable_pairing_indicator_Ioo R hu_nn hu_int hsmooth
    (hE_meas n j)
  choose Ge hGe_sp hGe_0 hGe_ae using hE_step
  let Gn (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
    (C / (2 ^ n : ℝ)) * ∑ j ∈ Finset.range (2 ^ n), Ge n j s ω
  have hGn_sp (n : ℕ) : IsStronglyPredictable ℱ (Gn n) :=
    stronglyMeasurable_const.mul
      (isStronglyPredictable_finsetSum (Finset.range (2 ^ n)) fun j _ ↦ hGe_sp n j)
  let G (s : ℝ≥0) (ω : Ω) : ℝ :=
    if s ≤ T then (Filter.limsup (fun n ↦ (Gn n s ω : EReal)) Filter.atTop).toReal else 0
  refine ⟨G, isStronglyPredictable_Iic_indicator (isStronglyPredictable_limsup_ereal hGn_sp) T,
    fun s ω hs ↦ by simp [G, not_le.mpr hs], ?_⟩
  have hGe_all : ∀ᵐ ω ∂P, ∀ n j, ∀ᵐ s ∂(timeMeasure T),
      Ge n j s ω = ∫ x, u s ω x * (E n j ∩ Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator 1 x :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun j ↦ hGe_ae n j
  filter_upwards [hu_int, hGe_all] with ω hω_int hω_Ge
  have hmem_T : ∀ᵐ s ∂(timeMeasure T), s ≤ T := by
    rw [timeMeasure_eq_nnvolume_restrict]
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hs.2
  have hs_Ge_all : ∀ᵐ s ∂(timeMeasure T), ∀ n j,
      Ge n j s ω = ∫ x, u s ω x * (E n j ∩ Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator 1 x :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun j ↦ hω_Ge n j
  filter_upwards [hω_int, hs_Ge_all, hmem_T] with s hs_int hs_Ge hsT
  have hbound : Integrable (fun x ↦ (Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator (u s ω) x) volume :=
    hs_int.integrable_indicator measurableSet_Ioo
  let gn (n : ℕ) (x : ℝ) : ℝ :=
    (C / (2 ^ n : ℝ)) * ∑ j ∈ Finset.range (2 ^ n),
      (E n j ∩ Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator 1 x
  have hgn_approx (n : ℕ) (x : ℝ) : 0 ≤ gn n x ∧ gn n x ≤ g x ∧ g x - gn n x ≤ C / (2 ^ n : ℝ) := by
    by_cases hx : x ∈ Set.Ioo (-(R : ℝ)) (R : ℝ)
    · by_cases hC0 : C = 0
      · have hgx : g x = 0 := le_antisymm (hC0 ▸ hg_le x) (hg_nn x)
        simp [gn, hC0, hgx]
      · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
        have hpow : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
        let r : ℝ := (g x / C) * (2 ^ n : ℝ)
        have hr_nn : 0 ≤ r := mul_nonneg (div_nonneg (hg_nn x) hC) hpow.le
        have hr_le : r ≤ (2 ^ n : ℝ) := by
          have : g x / C ≤ 1 := (div_le_one hCpos).mpr (hg_le x)
          dsimp only [r]; nlinarith
        let k : ℕ := Nat.floor r
        have hk_le : k ≤ 2 ^ n := Nat.floor_le_of_le (by exact_mod_cast hr_le)
        have hsum_eq : ∑ j ∈ Finset.range (2 ^ n),
            (E n j ∩ Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator (1 : ℝ → ℝ) x = (k : ℝ) := by
          have hmem_iff (j : ℕ) :
              x ∈ E n j ∩ Set.Ioo (-(R : ℝ)) (R : ℝ) ↔ j < k := by
            simp only [Set.mem_inter_iff, hx, and_true, E, Set.mem_preimage, Set.mem_Ici]
            constructor
            · intro hle
              have h1 : ((j + 1 : ℕ) : ℝ) ≤ r := by
                dsimp only [r]
                rw [div_le_iff₀ hpow] at hle
                have h2 : ((j : ℝ) + 1) ≤ (g x / C) * (2 ^ n : ℝ) := by
                  rw [div_mul_eq_mul_div, le_div_iff₀ hCpos]; linarith
                exact_mod_cast h2
              exact Nat.lt_of_succ_le (Nat.le_floor h1)
            · intro hlt
              have h1 : ((j + 1 : ℕ) : ℝ) ≤ r :=
                (Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)).trans (Nat.floor_le hr_nn)
              rw [div_le_iff₀ hpow]
              have h2 : ((j : ℝ) + 1) ≤ (g x / C) * (2 ^ n : ℝ) := by
                dsimp only [r] at h1; push_cast at h1; exact h1
              rw [div_mul_eq_mul_div, le_div_iff₀ hCpos] at h2
              linarith
          have hterm (j : ℕ) : (E n j ∩ Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator (1 : ℝ → ℝ) x =
              if j < k then 1 else 0 := by
            by_cases hj : j < k
            · rw [Set.indicator_of_mem ((hmem_iff j).mpr hj), ite_eq_left hj, Pi.one_apply]
            · rw [Set.indicator_of_notMem (fun h ↦ hj ((hmem_iff j).mp h)), ite_eq_right hj]
          simp_rw [hterm, Finset.sum_boole]
          have hfilt : (Finset.range (2 ^ n)).filter (· < k) = Finset.range k := by
            ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfilt, Finset.card_range]
        have hgn_val : gn n x = (C / (2 ^ n : ℝ)) * (k : ℝ) := by
          dsimp only [gn]; rw [hsum_eq]
        have hk_le_r : (k : ℝ) ≤ r := Nat.floor_le hr_nn
        have hr_lt_k1 : r < (k : ℝ) + 1 := Nat.lt_floor_add_one r
        have hg_eq : g x = (C / (2 ^ n : ℝ)) * r := by dsimp only [r]; field_simp
        refine ⟨by rw [hgn_val]; positivity, ?_, ?_⟩
        · rw [hgn_val, hg_eq]; exact mul_le_mul_of_nonneg_left hk_le_r (by positivity)
        · rw [hgn_val, hg_eq]; nlinarith [div_nonneg hC hpow.le]
    · simp [gn, hx, hg_supp x hx, div_nonneg hC (by positivity : (0 : ℝ) ≤ 2 ^ n)]
  have hGn_eq (n : ℕ) : Gn n s ω = ∫ x, u s ω x * gn n x := by
    have hint_j (j : ℕ) : Integrable
        (fun x ↦ u s ω x * (E n j ∩ Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator 1 x) volume := by
      have heq : (fun x ↦ u s ω x * (E n j ∩ Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator 1 x) =
          (E n j).indicator ((Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator (u s ω)) := by
        ext x
        by_cases h1 : x ∈ E n j <;> by_cases h2 : x ∈ Set.Ioo (-(R : ℝ)) (R : ℝ) <;> simp [h1, h2]
      rw [heq]; exact hbound.indicator (hE_meas n j)
    dsimp only [Gn]
    simp_rw [hs_Ge]
    rw [← integral_finsetSum (Finset.range (2 ^ n)) fun j _ ↦ hint_j j, ← integral_const_mul]
    congr 1; ext x; dsimp only [gn]; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hlim : Tendsto (fun n ↦ Gn n s ω) atTop (𝓝 (∫ x, u s ω x * g x)) := by
    simp_rw [hGn_eq]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ C * (Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator (u s ω) x)
      (fun n ↦ ?_) (hbound.const_mul C) (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · have heq : (fun x ↦ u s ω x * gn n x) =
          fun x ↦ (Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator (u s ω) x * gn n x := by
        ext x; by_cases hx : x ∈ Set.Ioo (-(R : ℝ)) (R : ℝ) <;> simp [gn, hx]
      rw [heq]
      have hgn_meas : Measurable (gn n) := measurable_const.mul
        (Finset.measurable_sum (Finset.range (2 ^ n)) fun j _ ↦
          measurable_const.indicator ((hE_meas n j).inter measurableSet_Ioo))
      exact hbound.aestronglyMeasurable.mul hgn_meas.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hu_nn s hsT ω x) (hgn_approx n x).1)]
      by_cases hx : x ∈ Set.Ioo (-(R : ℝ)) (R : ℝ)
      · rw [Set.indicator_of_mem hx]
        nlinarith [(hgn_approx n x).2.1, hg_le x, hu_nn s hsT ω x]
      · simp [gn, hx]
    · have hgn_tend : Tendsto (fun n ↦ gn n x) atTop (𝓝 (g x)) := by
        refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
        have hpow : Tendsto (fun n : ℕ ↦ C / (2 ^ n : ℝ)) atTop (𝓝 0) := by
          simp_rw [div_eq_mul_inv]
          have hinv : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
          simpa only [mul_zero] using hinv.const_mul C
        filter_upwards [(Metric.tendsto_nhds.mp hpow) ε hε] with n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hgn_approx n x).2.1)]
        linarith [(hgn_approx n x).2.2]
      exact hgn_tend.const_mul (u s ω x)
  simp only [G, ite_eq_left hsT]
  exact toReal_limsup_coe_eq hlim

/-- Raw-`ℱ` predictable spatial pairing for any bounded measurable function supported in
`(-R, R)`. -/
theorem exists_predictable_pairing_bounded_Ioo {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {u : ℝ≥0 → Ω → ℝ → ℝ} (R : ℕ)
    (hu_nn : ∀ t ≤ T, ∀ ω x, 0 ≤ u t ω x)
    (hu_int : ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T),
      IntegrableOn (u s ω) (Set.Ioo (-(R : ℝ)) (R : ℝ)) volume)
    (hsmooth : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ →
      ∃ G : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ G ∧ (∀ s ω, T < s → G s ω = 0) ∧
        ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), G s ω = ∫ x, u s ω x * φ x)
    {g : ℝ → ℝ} (hg_meas : Measurable g) {C : ℝ} (hC : 0 ≤ C)
    (hg_bd : ∀ x, |g x| ≤ C)
    (hg_supp : ∀ x, x ∉ Set.Ioo (-(R : ℝ)) (R : ℝ) → g x = 0) :
    ∃ G : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ G ∧ (∀ s ω, T < s → G s ω = 0) ∧
      ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), G s ω = ∫ x, u s ω x * g x := by
  let gp (x : ℝ) : ℝ := max (g x) 0
  let gm (x : ℝ) : ℝ := max (-g x) 0
  obtain ⟨Gp, hGp_sp, hGp_0, hGp_ae⟩ := exists_predictable_pairing_nonneg_bounded_Ioo R hu_nn hu_int
    hsmooth (hg_meas.max measurable_const) hC (fun _ ↦ le_max_right _ _)
    (fun x ↦ max_le ((le_abs_self _).trans (hg_bd x)) hC)
    (fun x hx ↦ by simp [hg_supp x hx])
  obtain ⟨Gm, hGm_sp, hGm_0, hGm_ae⟩ := exists_predictable_pairing_nonneg_bounded_Ioo R hu_nn hu_int
    hsmooth (hg_meas.neg.max measurable_const) hC (fun _ ↦ le_max_right _ _)
    (fun x ↦ max_le ((neg_le_abs _).trans (hg_bd x)) hC)
    (fun x hx ↦ by simp [hg_supp x hx])
  refine ⟨fun s ω ↦ Gp s ω - Gm s ω, hGp_sp.sub hGm_sp,
    fun s ω hs ↦ by simp [hGp_0 s ω hs, hGm_0 s ω hs], ?_⟩
  filter_upwards [hu_int, hGp_ae, hGm_ae] with ω hω_int hω_p hω_m
  have hmem_T : ∀ᵐ s ∂(timeMeasure T), s ≤ T := by
    rw [timeMeasure_eq_nnvolume_restrict]
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hs.2
  filter_upwards [hω_int, hω_p, hω_m, hmem_T] with s hs_int hs_p hs_m hsT
  rw [hs_p, hs_m]
  have hbound : Integrable (fun x ↦ C * (Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator (u s ω) x) volume :=
    (hs_int.integrable_indicator measurableSet_Ioo).const_mul C
  have hint_p : Integrable (fun x ↦ u s ω x * gp x) volume := by
    have heq : (fun x ↦ u s ω x * gp x) =
        fun x ↦ (Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator (u s ω) x * gp x := by
      ext x; by_cases hx : x ∈ Set.Ioo (-(R : ℝ)) (R : ℝ) <;> simp [gp, hx, hg_supp]
    rw [heq]
    refine hbound.mono'
      ((hs_int.integrable_indicator measurableSet_Ioo).aestronglyMeasurable.mul
        (hg_meas.max measurable_const).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Set.Ioo (-(R : ℝ)) (R : ℝ)
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hu_nn s hsT ω x) (le_max_right _ _))]
      have hle : gp x ≤ C := max_le ((le_abs_self _).trans (hg_bd x)) hC
      nlinarith [hu_nn s hsT ω x]
    · simp [hx]
  have hint_m : Integrable (fun x ↦ u s ω x * gm x) volume := by
    have heq : (fun x ↦ u s ω x * gm x) =
        fun x ↦ (Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator (u s ω) x * gm x := by
      ext x; by_cases hx : x ∈ Set.Ioo (-(R : ℝ)) (R : ℝ) <;> simp [gm, hx, hg_supp]
    rw [heq]
    refine hbound.mono'
      ((hs_int.integrable_indicator measurableSet_Ioo).aestronglyMeasurable.mul
        (hg_meas.neg.max measurable_const).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Set.Ioo (-(R : ℝ)) (R : ℝ)
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hu_nn s hsT ω x) (le_max_right _ _))]
      have hle : gm x ≤ C := max_le ((neg_le_abs _).trans (hg_bd x)) hC
      nlinarith [hu_nn s hsT ω x]
    · simp [hx]
  change (∫ x, u s ω x * gp x) - (∫ x, u s ω x * gm x) = _
  rw [← integral_sub hint_p hint_m]
  congr 1; ext x
  dsimp only [gp, gm]
  by_cases hgx : 0 ≤ g x
  · rw [max_eq_left hgx, max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring

/-- Raw-`ℱ` predictable spatial pairing for `x ↦ u s ω x * h_k x * φ x` via symmetric truncation
and dominated convergence. -/
theorem exists_predictable_pairing_env {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {u : ℝ≥0 → Ω → ℝ → ℝ} (R : ℕ)
    (hu_nn : ∀ t ≤ T, ∀ ω x, 0 ≤ u t ω x)
    (hu_int : ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T),
      IntegrableOn (u s ω) (Set.Ioo (-(R : ℝ)) (R : ℝ)) volume)
    (hsmooth : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ →
      ∃ G : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ G ∧ (∀ s ω, T < s → G s ω = 0) ∧
        ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), G s ω = ∫ x, u s ω x * φ x)
    {hk φ : ℝ → ℝ} (hhk : Measurable hk) (hφ_meas : Measurable φ)
    (hφ_supp : ∀ x, x ∉ Set.Ioo (-(R : ℝ)) (R : ℝ) → φ x = 0)
    (hint : ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), Integrable (fun x ↦ u s ω x * hk x * φ x) volume) :
    ∃ G : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ G ∧ (∀ s ω, T < s → G s ω = 0) ∧
      ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), G s ω = ∫ x, u s ω x * hk x * φ x := by
  let g (x : ℝ) : ℝ := hk x * φ x
  let gm (m : ℕ) (x : ℝ) : ℝ := max (-(m : ℝ)) (min (m : ℝ) (g x))
  have hgm_step (m : ℕ) := exists_predictable_pairing_bounded_Ioo R hu_nn hu_int hsmooth
    (g := gm m) (measurable_const.max (measurable_const.min (hhk.mul hφ_meas)))
    (Nat.cast_nonneg m)
    (fun x ↦ abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) m])
      (min_le_left _ _)⟩)
    (fun x hx ↦ by
      have h0 : g x = 0 := by simp [g, hφ_supp x hx]
      simp [gm, h0])
  choose Gm hGm_sp hGm_0 hGm_ae using hgm_step
  let G (s : ℝ≥0) (ω : Ω) : ℝ :=
    if s ≤ T then (Filter.limsup (fun m ↦ (Gm m s ω : EReal)) Filter.atTop).toReal else 0
  refine ⟨G, isStronglyPredictable_Iic_indicator (isStronglyPredictable_limsup_ereal hGm_sp) T,
    fun s ω hs ↦ by simp [G, not_le.mpr hs], ?_⟩
  filter_upwards [hu_int, hint, ae_all_iff.mpr hGm_ae] with ω hω_int hω_hint hω_Gm
  have hmem_T : ∀ᵐ s ∂(timeMeasure T), s ≤ T := by
    rw [timeMeasure_eq_nnvolume_restrict]
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hs.2
  filter_upwards [hω_int, hω_hint, ae_all_iff.mpr hω_Gm, hmem_T] with s hs_int hs_hint hs_Gm hsT
  have hbound : Integrable (fun x ↦ |u s ω x * hk x * φ x|) volume := hs_hint.norm
  have hlim : Tendsto (fun m ↦ ∫ x, u s ω x * gm m x) atTop
      (𝓝 (∫ x, u s ω x * hk x * φ x)) := by
    have htarget : (fun x ↦ u s ω x * hk x * φ x) = fun x ↦ u s ω x * g x := by
      ext x; dsimp only [g]; ring
    rw [htarget]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |u s ω x * hk x * φ x|)
      (fun m ↦ ?_) hbound (fun m ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · have heq : (fun x ↦ u s ω x * gm m x) =
          fun x ↦ (Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator (u s ω) x * gm m x := by
        ext x
        by_cases hx : x ∈ Set.Ioo (-(R : ℝ)) (R : ℝ)
        · simp [hx]
        · have h0 : g x = 0 := by simp [g, hφ_supp x hx]
          simp [gm, hx, h0]
      rw [heq]
      exact (hs_int.integrable_indicator measurableSet_Ioo).aestronglyMeasurable.mul
        (measurable_const.max (measurable_const.min (hhk.mul hφ_meas))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu_nn s hsT ω x), mul_assoc, abs_mul,
        abs_of_nonneg (hu_nn s hsT ω x)]
      refine mul_le_mul_of_nonneg_left ?_ (hu_nn s hsT ω x)
      dsimp only [gm, g]
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      rcases le_total (hk x * φ x) (-(m : ℝ)) with h1 | h1
      · rw [min_eq_right (by linarith), max_eq_left h1, abs_neg, abs_of_nonneg hm_nn,
          abs_of_nonpos (by linarith)]; linarith
      · rcases le_total (hk x * φ x) (m : ℝ) with h2 | h2
        · rw [min_eq_right h2, max_eq_right h1]
        · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonneg hm_nn,
            abs_of_nonneg (by linarith)]; exact h2
    · obtain ⟨N, hN⟩ := exists_nat_gt |g x|
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
      have hm' : |g x| < (m : ℝ) := hN.trans_le (Nat.cast_le.mpr hm)
      have ⟨h1, h2⟩ := abs_lt.mp hm'
      dsimp only [gm]
      rw [min_eq_right h2.le, max_eq_right h1.le]
  have hGm_lim : Tendsto (fun m ↦ Gm m s ω) atTop (𝓝 (∫ x, u s ω x * hk x * φ x)) := by
    simpa only [hs_Gm] using hlim
  simp only [G, ite_eq_left hsT]
  exact toReal_limsup_coe_eq hGm_lim

end SpatialPredictablePairings

end ProbabilityTheory
