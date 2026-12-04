module

public import PaperLib.Probability.StochasticIntegration.PoissonIntegral.Process

import PaperLib.Probability.StochasticIntegration.PoissonIntegral.L2Isometry
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Pathwise Representation of Compensated Poisson Integrals on Finite-Intensity Sets

Pathwise decomposition of the $L^2$ compensated Poisson stochastic integral
`compensatedPoissonIntegral ℱ N ν μ K T` on any Borel set $A \subseteq Z$ with $\nu(A) < \infty$:
when `K : ℝ≥0 → Ω → Z → ℝ` is `IsCompensatedPoissonIntegrable ℱ ν μ K` and vanishes outside $A$,
almost surely for $\omega \in \Omega$, $K(\cdot, \omega, \cdot)$ is integrable on
$(0, T] \times A$ against $N(\omega)$ and on $\mathbb{R}_{\ge 0} \times Z$ against
$\lambda_T \otimes (\nu|_A)$, and
`compensatedPoissonIntegral ℱ N ν μ K T ω =`
`(∫ p in Set.Ioc 0 T ×ˢ A, K p.1 ω p.2 ∂(N ω)) - ∫ p, K p.1 ω p.2 ∂(timeMeasure T × ν.restrict A)`.

## Main declarations

* `PaperLib.ProbabilityTheory.compensatedPoissonIntegral_eq_setIntegral_sub_of_finite`:
  pathwise compensated-Poisson representation `∫ dN - ∫ dt dν` for integrands supported on a
  finite-intensity spatial set `ν A < ∞`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

section FiniteIntensity

private lemma elementarySets_isPiSystem {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 mΩ) : IsPiSystem ℱ.elementarySets := by
  rintro E₁ hE₁ E₂ hE₂ -
  rcases ℱ.mem_elementarySets_iff.mp hE₁ with ⟨A₁, hA₁, rfl⟩ | ⟨a₁, b₁, A₁, hA₁, rfl⟩ <;>
    rcases ℱ.mem_elementarySets_iff.mp hE₂ with ⟨A₂, hA₂, rfl⟩ | ⟨a₂, b₂, A₂, hA₂, rfl⟩
  · rw [Set.prod_inter_prod, Set.inter_self]
    exact ℱ.singleton_bot_prod_mem_elementarySets (hA₁.inter hA₂)
  · rw [show ({⊥} ×ˢ A₁) ∩ (Set.Ioc a₂ b₂ ×ˢ A₂) = {⊥} ×ˢ (∅ : Set Ω) by
      ext ⟨t, ω⟩; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff,
        Set.mem_Ioc, Set.mem_empty_iff_false, and_false, iff_false]
      rintro ⟨⟨rfl, _⟩, ⟨hat, _⟩, _⟩; exact (not_lt.mpr bot_le) hat]
    exact ℱ.singleton_bot_prod_mem_elementarySets (@MeasurableSet.empty _ (ℱ ⊥))
  · rw [show (Set.Ioc a₁ b₁ ×ˢ A₁) ∩ ({⊥} ×ˢ A₂) = {⊥} ×ˢ (∅ : Set Ω) by
      ext ⟨t, ω⟩; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc,
        Set.mem_singleton_iff, Set.mem_empty_iff_false, and_false, iff_false]
      rintro ⟨⟨⟨hat, _⟩, _⟩, rfl, _⟩; exact (not_lt.mpr bot_le) hat]
    exact ℱ.singleton_bot_prod_mem_elementarySets (@MeasurableSet.empty _ (ℱ ⊥))
  · rw [Set.prod_inter_prod, Set.Ioc_inter_Ioc]
    exact ℱ.Ioc_prod_mem_elementarySets (max a₁ a₂) (min b₁ b₂)
      ((ℱ.mono (le_max_left a₁ a₂) _ hA₁).inter (ℱ.mono (le_max_right a₁ a₂) _ hA₂))

private lemma elementary_prod_isPiSystem {Ω Z : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Z] (ℱ : Filtration ℝ≥0 mΩ) :
    IsPiSystem {S : Set ((ℝ≥0 × Ω) × Z) |
      ∃ E ∈ ℱ.elementarySets, ∃ B : Set Z, MeasurableSet B ∧ S = E ×ˢ B} := by
  rintro _ ⟨E₁, hE₁, B₁, hB₁, rfl⟩ _ ⟨E₂, hE₂, B₂, hB₂, rfl⟩ hne
  rw [Set.prod_inter_prod]
  have hEne : (E₁ ∩ E₂).Nonempty := let ⟨p, hp⟩ := hne; ⟨p.1, hp.1.1, hp.2.1⟩
  exact ⟨E₁ ∩ E₂, elementarySets_isPiSystem ℱ E₁ hE₁ E₂ hE₂ hEne, B₁ ∩ B₂, hB₁.inter hB₂, rfl⟩

private lemma predictable_prod_eq_generateFrom_elementary {Ω Z : Type*} [mΩ : MeasurableSpace Ω]
    [mZ : MeasurableSpace Z] (ℱ : Filtration ℝ≥0 mΩ) :
    (ℱ.predictable.prod mZ : MeasurableSpace ((ℝ≥0 × Ω) × Z)) =
      MeasurableSpace.generateFrom {S : Set ((ℝ≥0 × Ω) × Z) |
        ∃ E ∈ ℱ.elementarySets, ∃ B : Set Z, MeasurableSet B ∧ S = E ×ˢ B} := by
  refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
  · rw [MeasurableSpace.comap_le_iff_le_map, ℱ.predictable_eq_generateFrom_elementarySets]
    refine MeasurableSpace.generateFrom_le fun E hE ↦ ?_
    change MeasurableSet[MeasurableSpace.generateFrom _] (Prod.fst ⁻¹' E)
    rw [show (Prod.fst ⁻¹' E : Set ((ℝ≥0 × Ω) × Z)) = E ×ˢ (Set.univ : Set Z) from by
      ext p; simp]
    exact MeasurableSpace.measurableSet_generateFrom ⟨E, hE, Set.univ, MeasurableSet.univ, rfl⟩
  · refine MeasurableSpace.comap_le_iff_le_map.mpr fun B hB ↦ ?_
    change MeasurableSet[MeasurableSpace.generateFrom _] (Prod.snd ⁻¹' B)
    have hcov : (Prod.snd ⁻¹' B : Set ((ℝ≥0 × Ω) × Z)) =
        (({⊥} ×ˢ (Set.univ : Set Ω)) ×ˢ B) ∪
          ⋃ n : ℕ, ((Set.Ioc (0 : ℝ≥0) (n : ℝ≥0) ×ˢ (Set.univ : Set Ω)) ×ˢ B) := by
      ext ⟨⟨t, ω⟩, z⟩
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
        Set.mem_univ, Set.mem_iUnion, Set.mem_Ioc, NNReal.bot_eq_zero, and_true]
      constructor
      · intro hz
        rcases eq_or_lt_of_le (bot_le : (⊥ : ℝ≥0) ≤ t) with ht0 | ht
        · exact Or.inl ⟨ht0.symm, hz⟩
        · obtain ⟨n, hn⟩ := exists_nat_ge (t : ℝ)
          exact Or.inr ⟨n, ⟨by simpa [NNReal.bot_eq_zero] using ht, by exact_mod_cast hn⟩, hz⟩
      · rintro (⟨_, hz⟩ | ⟨n, _, hz⟩) <;> exact hz
    rw [hcov]
    refine MeasurableSet.union (MeasurableSpace.measurableSet_generateFrom
      ⟨{⊥} ×ˢ Set.univ, ℱ.singleton_bot_prod_mem_elementarySets MeasurableSet.univ, B, hB, rfl⟩)
      (MeasurableSet.iUnion fun n ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨Set.Ioc 0 (n : ℝ≥0) ×ˢ Set.univ,
          ℱ.Ioc_prod_mem_elementarySets 0 (n : ℝ≥0) MeasurableSet.univ, B, hB, rfl⟩)
  · rintro _ ⟨E, hE, B, hB, rfl⟩
    exact (ℱ.measurableSet_predictable_of_mem_elementarySets hE).prod hB

private lemma l2_norm_sq_eq_integral {α : Type*} [m : MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [sq]

private lemma measure_inter_right_ne_top {X : Type*} [mX : MeasurableSpace X]
    (m : Measure X) {G A : Set X} (hA : m A < ∞) : m (G ∩ A) ≠ ∞ :=
  ne_of_lt ((measure_mono Set.inter_subset_right).trans_lt hA)

private lemma measure_compl_inter_add {X : Type*} [MeasurableSpace X]
    (m : Measure X) {G A : Set X} (hG : MeasurableSet G) (hA : MeasurableSet A) :
    m A = m (Gᶜ ∩ A) + m (G ∩ A) := by
  have hu : (Gᶜ ∩ A) ∪ (G ∩ A) = A := by ext p; by_cases hp : p ∈ G <;> simp [hp]
  have hd : Disjoint (Gᶜ ∩ A) (G ∩ A) :=
    disjoint_compl_left.mono Set.inter_subset_left Set.inter_subset_left
  nth_rw 1 [← hu]; rw [measure_union hd (hG.inter hA)]

private lemma measure_iUnion_inter {X : Type*} [MeasurableSpace X]
    (m : Measure X) {f : ℕ → Set X} {A : Set X}
    (hdj : Pairwise (Disjoint on fun i ↦ f i ∩ A))
    (hf : ∀ i, MeasurableSet (f i)) (hA : MeasurableSet A) :
    m ((⋃ i, f i) ∩ A) = ∑' i, m (f i ∩ A) := by
  rw [Set.iUnion_inter]; exact measure_iUnion hdj fun i ↦ (hf i).inter hA

private lemma measure_sdiff_eq_zero_of_eq {X : Type*} [MeasurableSpace X]
    (m : Measure X) {A B : Set X} (hB : MeasurableSet B) (hsub : B ⊆ A)
    (hA_fin : m A ≠ ∞) (heq : m A = m B) : m (A \ B) = 0 := by
  rw [measure_sdiff hsub hB.nullMeasurableSet (heq ▸ hA_fin), heq, tsub_self]

private lemma lintegral_eq_setLIntegral_of_eq_indicator {X : Type*} [MeasurableSpace X]
    (m : Measure X) {A : Set X} (hA : MeasurableSet A) {f : X → ℝ≥0∞}
    (hsupp : ∀ x, x ∉ A → f x = 0) :
    (∫⁻ x, f x ∂m) = ∫⁻ x in A, f x ∂m := by
  have hind : f = A.indicator f := by
    ext x; by_cases hx : x ∈ A <;> simp [hx, hsupp x]
  conv_lhs => rw [hind, lintegral_indicator hA]

private lemma lintegral_lt_top_of_memLp_restrict {X : Type*} [MeasurableSpace X]
    (m : Measure X) {A : Set X} (hA : MeasurableSet A) (hmA : m A < ∞)
    {f : X → ℝ} (hf : MemLp f 2 m) (hsupp : ∀ x, x ∉ A → f x = 0) :
    ∫⁻ x, (‖f x‖₊ : ℝ≥0∞) ∂m < ∞ := by
  have : IsFiniteMeasure (m.restrict A) := isFiniteMeasure_restrict.mpr hmA.ne
  have hint := (hf.restrict A).integrable one_le_two
  rw [lintegral_eq_setLIntegral_of_eq_indicator m hA fun x hx ↦ by simp [hsupp x hx]]
  exact hint.2

private lemma indicatorConstLp_zero_of_measure_zero {X : Type*} [MeasurableSpace X]
    (m : Measure X) {s : Set X} (hs : MeasurableSet s) (hfin : m s ≠ ∞) (h0 : m s = 0) :
    indicatorConstLp 2 hs hfin (1 : ℝ) = 0 := by
  refine Lp.ext ?_
  have h1 : ((indicatorConstLp 2 hs hfin (1 : ℝ) : Lp ℝ 2 m) : X → ℝ) =ᵐ[m]
      s.indicator fun _ ↦ 1 :=
    indicatorConstLp_coeFn
  have h2 : ∀ᵐ x ∂m, x ∉ s := ae_iff.mpr (by simp only [not_not]; exact h0)
  filter_upwards [h1, h2, Lp.coeFn_zero ℝ 2 m] with x hx1 hx2 hx0
  rw [hx1, Set.indicator_of_notMem hx2]
  exact hx0.symm

private lemma indicatorConstLp_restrict_eq {X : Type*} [MeasurableSpace X]
    (m : Measure X) {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hsub : B ⊆ A) (h0 : m (A \ B) = 0) (hA_fin : m A ≠ ∞) (hB_fin : m B ≠ ∞) :
    indicatorConstLp 2 hA hA_fin (1 : ℝ) = indicatorConstLp 2 hB hB_fin (1 : ℝ) := by
  refine Lp.ext ?_
  have hae : ∀ᵐ x ∂m, x ∉ A \ B := ae_iff.mpr (by convert h0 using 2; ext x; simp)
  filter_upwards [indicatorConstLp_coeFn (μ := m) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (μ := m) (c := (1 : ℝ)), hae] with x h1 h2 hx
  rw [h1, h2]
  by_cases hA_x : x ∈ A <;> by_cases hB_x : x ∈ B
  · simp [hA_x, hB_x]
  · exact absurd ⟨hA_x, hB_x⟩ hx
  · exact absurd (hsub hB_x) hA_x
  · simp [hA_x, hB_x]

private lemma indicatorConstLp_congr_set {X : Type*} [mX : MeasurableSpace X]
    (m : Measure X) {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (heq : A = B) (hA_fin : m A ≠ ∞) (hB_fin : m B ≠ ∞) (c : ℝ) :
    indicatorConstLp 2 hA hA_fin c = indicatorConstLp 2 hB hB_fin c := by
  refine Lp.ext ?_
  filter_upwards [indicatorConstLp_coeFn (μ := m) (c := c),
    indicatorConstLp_coeFn (μ := m) (c := c)] with x h1 h2
  rw [h1, h2, heq]

private lemma indicatorConstLp_compl_inter_eq_sub {X : Type*} [MeasurableSpace X]
    (m : Measure X) {G A : Set X} (hG : MeasurableSet G) (hA : MeasurableSet A)
    (hA_fin : m A ≠ ∞) (hGc_fin : m (Gᶜ ∩ A) ≠ ∞) (hG_fin : m (G ∩ A) ≠ ∞) :
    indicatorConstLp 2 (hG.compl.inter hA) hGc_fin (1 : ℝ) =
      indicatorConstLp 2 hA hA_fin 1 - indicatorConstLp 2 (hG.inter hA) hG_fin 1 := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (indicatorConstLp 2 hA hA_fin (1 : ℝ))
    (indicatorConstLp 2 (hG.inter hA) hG_fin 1),
    indicatorConstLp_coeFn (μ := m) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (μ := m) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (μ := m) (c := (1 : ℝ))] with q hsub hp1 hp2 hp3
  rw [hp1, hsub, Pi.sub_apply, hp2, hp3]
  by_cases hqG : q ∈ G <;> by_cases hqA : q ∈ A <;> simp [hqG, hqA]

private lemma indicatorConstLp_union_inter_eq_add {X : Type*} [MeasurableSpace X]
    (m : Measure X) {G₁ G₂ A : Set X} (hG₁ : MeasurableSet G₁) (hG₂ : MeasurableSet G₂)
    (hA : MeasurableSet A) (hdj : Disjoint G₁ G₂)
    (h12_fin : m ((G₁ ∪ G₂) ∩ A) ≠ ∞) (h1_fin : m (G₁ ∩ A) ≠ ∞) (h2_fin : m (G₂ ∩ A) ≠ ∞) :
    indicatorConstLp 2 ((hG₁.union hG₂).inter hA) h12_fin (1 : ℝ) =
      indicatorConstLp 2 (hG₁.inter hA) h1_fin 1 +
        indicatorConstLp 2 (hG₂.inter hA) h2_fin 1 := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (indicatorConstLp 2 (hG₁.inter hA) h1_fin (1 : ℝ))
    (indicatorConstLp 2 (hG₂.inter hA) h2_fin 1),
    indicatorConstLp_coeFn (μ := m) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (μ := m) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (μ := m) (c := (1 : ℝ))] with q hadd hqa hqb hqc
  rw [hqa, hadd, Pi.add_apply, hqb, hqc]
  by_cases hq1 : q ∈ G₁ <;> by_cases hq2 : q ∈ G₂ <;> by_cases hqA : q ∈ A
  · exact absurd (Set.disjoint_left.mp hdj hq1 hq2) id
  all_goals simp [hq1, hq2, hqA]

private lemma indicatorConstLp_iUnion_tendsto {X : Type*} [MeasurableSpace X]
    (m : Measure X) {S : ℕ → Set X} {U A : Set X}
    (hSm : ∀ k, MeasurableSet (S k)) (hUm : MeasurableSet U) (hA : MeasurableSet A)
    (hS_mono : Monotone S) (hS_eq : (⋃ k, S k) = U)
    (hU_fin : m (U ∩ A) ≠ ∞) (hS_fin : ∀ k, m (S k ∩ A) ≠ ∞) :
    Tendsto (fun k ↦ indicatorConstLp 2 ((hSm k).inter hA) (hS_fin k) (1 : ℝ))
      atTop (𝓝 (indicatorConstLp 2 (hUm.inter hA) hU_fin (1 : ℝ))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsub_SU : ∀ k, (S k ∩ A) ⊆ (U ∩ A) := fun k q hq ↦
    ⟨hS_eq ▸ Set.mem_iUnion.mpr ⟨k, hq.1⟩, hq.2⟩
  have hm_diff : ∀ k, m ((U ∩ A) \ (S k ∩ A)) ≠ ∞ := fun k ↦
    ne_of_lt ((measure_mono Set.sdiff_subset).trans_lt hU_fin.lt_top)
  have hnorm_eq : ∀ k,
      ‖indicatorConstLp 2 ((hSm k).inter hA) (hS_fin k) (1 : ℝ) -
        indicatorConstLp 2 (hUm.inter hA) hU_fin 1‖ =
      (m.real ((U ∩ A) \ (S k ∩ A))) ^ (1 / 2 : ℝ) := fun k ↦ by
    rw [norm_sub_rev]
    have hlp_d : indicatorConstLp 2 (hUm.inter hA) hU_fin (1 : ℝ) -
        indicatorConstLp 2 ((hSm k).inter hA) (hS_fin k) 1 =
        indicatorConstLp 2 ((hUm.inter hA).diff ((hSm k).inter hA)) (hm_diff k) 1 := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (indicatorConstLp 2 (hUm.inter hA) hU_fin (1 : ℝ))
        (indicatorConstLp 2 ((hSm k).inter hA) (hS_fin k) 1),
        indicatorConstLp_coeFn (μ := m) (c := (1 : ℝ)),
        indicatorConstLp_coeFn (μ := m) (c := (1 : ℝ)),
        indicatorConstLp_coeFn (μ := m) (c := (1 : ℝ))] with q hsub h1 h2 h3
      rw [hsub, Pi.sub_apply, h1, h2, h3]
      by_cases hA_q : q ∈ U ∩ A <;> by_cases hB_q : q ∈ S k ∩ A
      · simp [hA_q, hB_q]
      · simp [hA_q, hB_q]
      · exact absurd (hsub_SU k hB_q) hA_q
      · simp [hA_q, hB_q]
    rw [hlp_d, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul]
    norm_num
  simp_rw [hnorm_eq]
  have hSA_mono : Monotone fun k ↦ S k ∩ A := fun i j hij ↦
    Set.inter_subset_inter_left A (hS_mono hij)
  have hSA_iUnion : (⋃ k, S k ∩ A) = U ∩ A := by rw [← Set.iUnion_inter, hS_eq]
  have h_lim_m : Tendsto (fun k ↦ m (S k ∩ A)) atTop (𝓝 (m (U ∩ A))) := by
    rw [← hSA_iUnion]; exact tendsto_measure_iUnion_atTop hSA_mono
  have h_lim_diff : Tendsto (fun k ↦ m ((U ∩ A) \ (S k ∩ A))) atTop (𝓝 0) := by
    have heq : (fun k ↦ m ((U ∩ A) \ (S k ∩ A))) =
        fun k ↦ m (U ∩ A) - m (S k ∩ A) := funext fun k ↦
      measure_sdiff (hsub_SU k) ((hSm k).inter hA).nullMeasurableSet (hS_fin k)
    rw [heq, ← tsub_self (m (U ∩ A))]
    exact ENNReal.Tendsto.sub tendsto_const_nhds h_lim_m (Or.inr hU_fin)
  have h_lim_real : Tendsto (fun k ↦ m.real ((U ∩ A) \ (S k ∩ A))) atTop (𝓝 0) := by
    change Tendsto (fun k ↦ (m ((U ∩ A) \ (S k ∩ A))).toReal) atTop (𝓝 0)
    rw [← ENNReal.toReal_zero]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_lim_diff
  simpa using h_lim_real.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))

private lemma memLp_two_bounded_of_supp {Ω Z : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Z] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ν : Measure Z} [SigmaFinite ν] (S : ℝ≥0) {A : Set Z} (hA : MeasurableSet A) (hνA : ν A < ∞)
    {F : (ℝ≥0 × Ω) × Z → ℝ} (hF_aem : AEStronglyMeasurable F
      (((TauCeti.Probability.timeMeasure S).prod μ).prod ν))
    (C : ℝ) (hC : ∀ q, ‖F q‖ ≤ C) (hsupp : ∀ s ω z, z ∉ A → F ((s, ω), z) = 0) :
    MemLp F 2 (((TauCeti.Probability.timeMeasure S).prod μ).prod ν) := by
  have hfin : (((TauCeti.Probability.timeMeasure S).prod μ).prod ν) (Set.univ ×ˢ A) ≠ ∞ := by
    rw [Measure.prod_prod, ← Set.univ_prod_univ (α := ℝ≥0) (β := Ω), Measure.prod_prod,
      TauCeti.Probability.timeMeasure_univ]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top μ _)) hνA.ne
  refine (memLp_indicator_const 2 (MeasurableSet.univ.prod hA).nullMeasurableSet C
    (Or.inr hfin)).of_le hF_aem (.of_forall fun ⟨⟨s, ω⟩, z⟩ ↦ ?_)
  by_cases hz : z ∈ A
  · simpa [hz, Real.norm_eq_abs] using (hC ((s, ω), z)).trans (le_abs_self C)
  · simp [hz, hsupp s ω z hz]

private lemma measurable_slice_of_mP {Ω Z β : Type*} [mΩ : MeasurableSpace Ω]
    [mZ : MeasurableSpace Z] [mP : MeasurableSpace ((ℝ≥0 × Ω) × Z)] [mβ : MeasurableSpace β]
    (hle : mP ≤ @Prod.instMeasurableSpace (ℝ≥0 × Ω) Z Prod.instMeasurableSpace mZ)
    (ω : Ω) {f : (ℝ≥0 × Ω) × Z → β} (hf : Measurable f) :
    @Measurable (ℝ≥0 × Z) β (@Prod.instMeasurableSpace ℝ≥0 Z inferInstance mZ) mβ
      (fun p ↦ f ((p.1, ω), p.2)) :=
  (hf.mono hle le_rfl).comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)

private lemma setLIntegral_N_eq_of_eapprox {Ω Z : Type*}
    [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z}
    {μ : Measure Ω} (T : ℝ≥0) {A : Set Z}
    (hunivA : MeasurableSet[ℱ.predictable.prod mZ] (Set.univ ×ˢ A))
    (hle : ℱ.predictable.prod mZ ≤
      @Prod.instMeasurableSpace (ℝ≥0 × Ω) Z Prod.instMeasurableSpace mZ)
    (hset_aem : ∀ {G : Set ((ℝ≥0 × Ω) × Z)}, MeasurableSet[ℱ.predictable.prod mZ] G →
      AEMeasurable (fun ω ↦ ∫⁻ p in Set.Ioc 0 T ×ˢ A,
        (G ∩ (Set.univ ×ˢ A)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂(N ω)) μ)
    (h_ind : ∀ (G : Set ((ℝ≥0 × Ω) × Z)), MeasurableSet[ℱ.predictable.prod mZ] G →
      ∫⁻ ω, ∫⁻ p in Set.Ioc 0 T ×ˢ A,
        (G ∩ (Set.univ ×ˢ A)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂(N ω) ∂μ =
      compensatedPoissonMeasure ℱ μ ν T (G ∩ (Set.univ ×ˢ A)))
    {F : (ℝ≥0 × Ω) × Z → ℝ≥0∞} (hF : Measurable[ℱ.predictable.prod mZ] F)
    (hF_supp : ∀ s ω z, z ∉ A → F ((s, ω), z) = 0) :
    AEMeasurable (fun ω ↦ ∫⁻ p in Set.Ioc 0 T ×ˢ A, F ((p.1, ω), p.2) ∂(N ω)) μ ∧
    ∫⁻ ω, ∫⁻ p in Set.Ioc 0 T ×ˢ A, F ((p.1, ω), p.2) ∂(N ω) ∂μ =
      ∫⁻ q, F q ∂(compensatedPoissonMeasure ℱ μ ν T) := by
  classical
  let mP := ℱ.predictable.prod mZ
  have h_sf : ∀ s : @SimpleFunc ((ℝ≥0 × Ω) × Z) mP ℝ≥0∞,
      (∀ s' ω z, z ∉ A → s ((s', ω), z) = 0) →
      AEMeasurable (fun ω ↦ ∫⁻ p in Set.Ioc 0 T ×ˢ A, s ((p.1, ω), p.2) ∂(N ω)) μ ∧
      ∫⁻ ω, ∫⁻ p in Set.Ioc 0 T ×ˢ A, s ((p.1, ω), p.2) ∂(N ω) ∂μ =
        ∫⁻ q, s q ∂(compensatedPoissonMeasure ℱ μ ν T) := by
    intro s hs_supp
    have hs_eq : (s : (ℝ≥0 × Ω) × Z → ℝ≥0∞) =
        @SimpleFunc.restrict _ _ mP _ s (Set.univ ×ˢ A) := by
      ext ⟨⟨t, ω⟩, z⟩
      rw [SimpleFunc.restrict_apply s hunivA]
      by_cases hz : z ∈ A <;> simp [hz, hs_supp t ω z]
    rw [hs_eq]
    refine @SimpleFunc.induction ((ℝ≥0 × Ω) × Z) ℝ≥0∞ mP _
      (fun g : @SimpleFunc ((ℝ≥0 × Ω) × Z) mP ℝ≥0∞ ↦
        let gA := @SimpleFunc.restrict _ _ mP _ g (Set.univ ×ˢ A)
        AEMeasurable (fun ω ↦ ∫⁻ p in Set.Ioc 0 T ×ˢ A, gA ((p.1, ω), p.2) ∂(N ω)) μ ∧
        ∫⁻ ω, ∫⁻ p in Set.Ioc 0 T ×ˢ A, gA ((p.1, ω), p.2) ∂(N ω) ∂μ =
          ∫⁻ q, gA q ∂(compensatedPoissonMeasure ℱ μ ν T)) ?_ ?_ s
    · intro c G hG
      dsimp only
      have hgA : ∀ q, (@SimpleFunc.restrict _ _ mP _ (@SimpleFunc.piecewise _ _ mP G hG
          (@SimpleFunc.const _ _ mP c) (@SimpleFunc.const _ _ mP 0)) (Set.univ ×ˢ A)) q =
          c * (G ∩ (Set.univ ×ˢ A)).indicator (fun _ ↦ (1 : ℝ≥0∞)) q := fun q ↦ by
        rw [SimpleFunc.restrict_apply _ hunivA]
        by_cases hAq : q ∈ Set.univ ×ˢ A
        · rw [Set.indicator_of_mem hAq]
          by_cases hq : q ∈ G
          · rw [Set.indicator_of_mem (show q ∈ G ∩ (Set.univ ×ˢ A) from ⟨hq, hAq⟩)]
            simp [SimpleFunc.piecewise_apply, hq]
          · rw [Set.indicator_of_notMem (show q ∉ G ∩ (Set.univ ×ˢ A) from fun h ↦ hq h.1)]
            simp [SimpleFunc.piecewise_apply, hq]
        · rw [Set.indicator_of_notMem hAq,
            Set.indicator_of_notMem (show q ∉ G ∩ (Set.univ ×ˢ A) from fun h ↦ hAq h.2),
            mul_zero]
      simp_rw [hgA]
      have hm_ind : Measurable[mP] ((G ∩ (Set.univ ×ˢ A)).indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
        measurable_const.indicator (@MeasurableSet.inter _ mP G _ hG hunivA)
      have h1 : ∀ ω, ∫⁻ p in Set.Ioc 0 T ×ˢ A,
          c * (G ∩ (Set.univ ×ˢ A)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂(N ω) =
          c * ∫⁻ p in Set.Ioc 0 T ×ˢ A,
            (G ∩ (Set.univ ×ˢ A)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂(N ω) :=
        fun ω ↦ lintegral_const_mul c (measurable_slice_of_mP hle ω hm_ind)
      simp_rw [h1]
      refine ⟨(hset_aem hG).const_mul c, ?_⟩
      rw [lintegral_const_mul'' c (hset_aem hG), h_ind G hG, lintegral_const_mul c hm_ind]
      congr 1
      exact (lintegral_indicator_one (@MeasurableSet.inter _ mP G _ hG hunivA)).symm
    · intro f g _ ⟨haem_f, hf_eq⟩ ⟨haem_g, hg_eq⟩
      let fA := @SimpleFunc.restrict _ _ mP _ f (Set.univ ×ˢ A)
      let gA := @SimpleFunc.restrict _ _ mP _ g (Set.univ ×ˢ A)
      have hadd : ∀ q, (@SimpleFunc.restrict _ _ mP _ (f + g) (Set.univ ×ˢ A)) q =
          fA q + gA q := fun q ↦ by
        dsimp only [fA, gA]
        rw [SimpleFunc.restrict_apply (f + g) hunivA,
          SimpleFunc.restrict_apply f hunivA, SimpleFunc.restrict_apply g hunivA]
        by_cases hq : q ∈ Set.univ ×ˢ A <;> simp [hq]
      simp_rw [hadd]
      have hN_add : ∀ ω, ∫⁻ p in Set.Ioc 0 T ×ˢ A,
          (fA ((p.1, ω), p.2) + gA ((p.1, ω), p.2)) ∂(N ω) =
          (∫⁻ p in Set.Ioc 0 T ×ˢ A, fA ((p.1, ω), p.2) ∂(N ω)) +
          ∫⁻ p in Set.Ioc 0 T ×ˢ A, gA ((p.1, ω), p.2) ∂(N ω) := fun ω ↦
        lintegral_add_left (measurable_slice_of_mP hle ω (@SimpleFunc.measurable _ _ mP _ fA)) _
      simp_rw [hN_add]
      refine ⟨haem_f.add haem_g, ?_⟩
      rw [lintegral_add_left' haem_f, hf_eq, hg_eq,
        ← lintegral_add_left (@SimpleFunc.measurable _ _ mP _ fA)]
  let sn : ℕ → @SimpleFunc ((ℝ≥0 × Ω) × Z) mP ℝ≥0∞ := @SimpleFunc.eapprox _ mP F
  have hsn_mono : Monotone sn := @SimpleFunc.monotone_eapprox _ mP F
  have hsn_supp : ∀ n s' ω z, z ∉ A → sn n ((s', ω), z) = 0 := fun n s' ω z hz ↦ by
    have hle_F : sn n ((s', ω), z) ≤ F ((s', ω), z) :=
      (le_iSup (fun m ↦ sn m ((s', ω), z)) n).trans_eq
        (@SimpleFunc.iSup_eapprox_apply _ mP F hF _)
    simpa [hF_supp s' ω z hz] using hle_F
  have hsn_eq : ∀ n, AEMeasurable (fun ω ↦ ∫⁻ p in Set.Ioc 0 T ×ˢ A,
        sn n ((p.1, ω), p.2) ∂(N ω)) μ ∧
      ∫⁻ ω, ∫⁻ p in Set.Ioc 0 T ×ˢ A, sn n ((p.1, ω), p.2) ∂(N ω) ∂μ =
        ∫⁻ q, sn n q ∂(compensatedPoissonMeasure ℱ μ ν T) := fun n ↦ h_sf (sn n) (hsn_supp n)
  have hiSup_inner : ∀ ω, ∫⁻ p in Set.Ioc 0 T ×ˢ A, F ((p.1, ω), p.2) ∂(N ω) =
      ⨆ n, ∫⁻ p in Set.Ioc 0 T ×ˢ A, sn n ((p.1, ω), p.2) ∂(N ω) := fun ω ↦ by
    have hpt : (fun p : ℝ≥0 × Z ↦ F ((p.1, ω), p.2)) =
        fun p ↦ ⨆ n, sn n ((p.1, ω), p.2) := by
      ext p; exact (@SimpleFunc.iSup_eapprox_apply _ mP F hF ((p.1, ω), p.2)).symm
    rw [hpt]
    exact lintegral_iSup
      (fun n ↦ measurable_slice_of_mP hle ω (@SimpleFunc.measurable _ _ mP _ (sn n)))
      (fun m n hmn p ↦ hsn_mono hmn ((p.1, ω), p.2))
  simp_rw [hiSup_inner]
  refine ⟨AEMeasurable.iSup (fun n ↦ (hsn_eq n).1), ?_⟩
  rw [lintegral_iSup' (fun n ↦ (hsn_eq n).1)
      (.of_forall fun ω m n hmn ↦ lintegral_mono fun p ↦ hsn_mono hmn ((p.1, ω), p.2))]
  simp_rw [(hsn_eq _).2]
  rw [← lintegral_iSup (fun n ↦ @SimpleFunc.measurable _ _ mP _ (sn n))
      (fun m n hmn q ↦ hsn_mono hmn q)]
  congr 1; ext q
  exact @SimpleFunc.iSup_eapprox_apply _ mP F hF q

private lemma setIntegral_indicator_eq_measureReal_N {Z : Type*} [MeasurableSpace Z]
    (M : Measure (ℝ≥0 × Z)) (T : ℝ≥0) {A : Set Z} (_hA : MeasurableSet A)
    {S : Set (ℝ≥0 × Z)} (hS : MeasurableSet S) (hfin : M (Set.Ioc 0 T ×ˢ A) < ∞) :
    (∫ p in Set.Ioc 0 T ×ˢ A, S.indicator (fun _ ↦ (1 : ℝ)) p ∂M) =
      (M ((Set.Ioc 0 T ×ˢ A) ∩ S)).toReal := by
  have : IsFiniteMeasure (M.restrict (Set.Ioc 0 T ×ˢ A)) :=
    isFiniteMeasure_restrict.mpr hfin.ne
  rw [setIntegral_indicator hS, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]

private lemma compensatedPoissonMeasure_univ_prod_lt_top {Ω Z : Type*}
    [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] (ℱ : Filtration ℝ≥0 mΩ)
    (ν : Measure Z) [SigmaFinite ν] (μ : Measure Ω) [IsFiniteMeasure μ] (T : ℝ≥0)
    {A : Set Z} (hA : MeasurableSet A) (hνA : ν A < ∞) :
    compensatedPoissonMeasure ℱ μ ν T (Set.univ ×ˢ A) < ∞ := by
  have hunivA : MeasurableSet[ℱ.predictable.prod mZ] (Set.univ ×ˢ A) :=
    @MeasurableSet.prod _ _ ℱ.predictable mZ _ _ (@MeasurableSet.univ _ ℱ.predictable) hA
  rw [compensatedPoissonMeasure_apply ℱ μ ν T hunivA, Measure.prod_prod,
    ← Set.univ_prod_univ (α := ℝ≥0) (β := Ω), Measure.prod_prod,
    TauCeti.Probability.timeMeasure_univ]
  exact ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top μ Set.univ)) hνA

private lemma lintegral_setLIntegral_N_and_L2_indicator {Ω Z : Type*}
    [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] {ℱ : Filtration ℝ≥0 mΩ}
    {N : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} [SigmaFinite ν] {μ : Measure Ω}
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν μ) (T : ℝ≥0) {A : Set Z} (hA : MeasurableSet A)
    (hνA : ν A < ∞) :
    let mP : MeasurableSpace ((ℝ≥0 × Ω) × Z) := ℱ.predictable.prod mZ
    let hunivA : MeasurableSet[mP] (Set.univ ×ˢ A) :=
      @MeasurableSet.prod _ _ ℱ.predictable mZ _ _ (@MeasurableSet.univ _ ℱ.predictable) hA
    let m_T := compensatedPoissonMeasure ℱ μ ν T
    let hfin_set : ∀ (G : Set ((ℝ≥0 × Ω) × Z)), MeasurableSet[mP] G →
        m_T (G ∩ (Set.univ ×ˢ A)) ≠ ∞ := fun _ _ ↦
      have := hN.isProbabilityMeasure
      measure_inter_right_ne_top (mX := mP) m_T
        (compensatedPoissonMeasure_univ_prod_lt_top ℱ ν μ T hA hνA)
    (∀ {G : Set ((ℝ≥0 × Ω) × Z)}, MeasurableSet[mP] G →
      AEMeasurable (fun ω ↦ ∫⁻ p in Set.Ioc 0 T ×ˢ A,
        (G ∩ (Set.univ ×ˢ A)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂(N ω)) μ) ∧
    (∀ (G : Set ((ℝ≥0 × Ω) × Z)) (hG : MeasurableSet[mP] G),
      (∫⁻ ω, ∫⁻ p in Set.Ioc 0 T ×ˢ A,
        (G ∩ (Set.univ ×ˢ A)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂(N ω) ∂μ =
        m_T (G ∩ (Set.univ ×ˢ A))) ∧
      (compensatedPoissonIntegralL2 hN T
        (indicatorConstLp 2 (hG.inter hunivA) (hfin_set G hG) 1) =ᵐ[μ]
        fun ω ↦ (N ω {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ G}).toReal -
          (((TauCeti.Probability.timeMeasure T).prod (ν.restrict A))
            {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ G}).toReal)) := by
  intro mP hunivA m_T hfin_set
  have := hN.isProbabilityMeasure
  have hle : mP ≤ Prod.instMeasurableSpace := compensatedPoisson_predictable_prod_le ℱ
  let mV : Measure (ℝ≥0 × Z) := (TauCeti.Probability.timeMeasure T).prod (ν.restrict A)
  have : IsFiniteMeasure (ν.restrict A) := isFiniteMeasure_restrict.mpr hνA.ne
  have hmV_fin : IsFiniteMeasure mV := inferInstance
  have hfin_Ioc : (TauCeti.nnvolume.prod ν) (Set.Ioc 0 T ×ˢ A) < ∞ := by
    rw [Measure.prod_prod, TauCeti.nnvolume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hνA
  have hN_fin_ae : ∀ᵐ ω ∂μ, N ω (Set.Ioc 0 T ×ˢ A) < ∞ := by
    filter_upwards [hN.isPoisson.ae_exists_eq_natCast (measurableSet_Ioc.prod hA) hfin_Ioc]
      with ω ⟨n, hn⟩
    exact hn.symm ▸ ENNReal.natCast_lt_top n
  let κn : ℕ → Kernel Ω (ℝ≥0 × Z) := fun n ↦
    { toFun := fun ω ↦
        if N ω (Set.Ioc 0 T ×ˢ A) = (n : ℝ≥0∞) then (N ω).restrict (Set.Ioc 0 T ×ˢ A) else 0
      measurable' := Measure.measurable_measure.mpr fun S hS ↦ by
        have hcond : MeasurableSet {ω | N ω (Set.Ioc 0 T ×ˢ A) = (n : ℝ≥0∞)} :=
          ((Measure.measurable_coe (measurableSet_Ioc.prod hA)).comp hN.measurable)
            (measurableSet_singleton _)
        have h_eq : (fun ω ↦ (if N ω (Set.Ioc 0 T ×ˢ A) = (n : ℝ≥0∞)
            then (N ω).restrict (Set.Ioc 0 T ×ˢ A) else 0) S) =
            fun ω ↦ if N ω (Set.Ioc 0 T ×ˢ A) = (n : ℝ≥0∞)
              then N ω (S ∩ (Set.Ioc 0 T ×ˢ A)) else 0 := by
          ext ω; split_ifs <;> simp [Measure.restrict_apply hS]
        rw [h_eq]
        exact Measurable.ite hcond
          ((Measure.measurable_coe (hS.inter (measurableSet_Ioc.prod hA))).comp hN.measurable)
          measurable_const }
  have hκn_fin : ∀ n : ℕ, IsFiniteKernel (κn n) := fun n ↦
    IsFiniteKernel.mk ⟨n, ENNReal.natCast_lt_top n, fun ω ↦ by
      dsimp [κn]; split_ifs with h
      · rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, h]
      · simp⟩
  let κ : Kernel Ω (ℝ≥0 × Z) := Kernel.sum κn
  have hκ_sfin : IsSFiniteKernel κ := Kernel.isSFiniteKernel_sum
  have hκ_ae : ∀ᵐ ω ∂μ, κ ω = (N ω).restrict (Set.Ioc 0 T ×ˢ A) := by
    filter_upwards [hN.isPoisson.ae_exists_eq_natCast (measurableSet_Ioc.prod hA) hfin_Ioc]
      with ω ⟨n₀, hn₀⟩
    rw [Kernel.sum_apply]; ext S hS; rw [Measure.sum_apply _ hS, tsum_eq_single n₀]
    · simp [κn, hn₀]
    · intro n hn
      dsimp [κn]
      split_ifs with h
      · rw [hn₀] at h; exact absurd (Nat.cast_injective h).symm hn
      · rfl
  have hset_aem : ∀ {G : Set ((ℝ≥0 × Ω) × Z)}, MeasurableSet[mP] G →
      AEMeasurable (fun ω ↦ ∫⁻ p in Set.Ioc 0 T ×ˢ A,
        (G ∩ (Set.univ ×ˢ A)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂(N ω)) μ := by
    intro G hG
    let tG : Set (Ω × (ℝ≥0 × Z)) := {q | ((q.2.1, q.1), q.2.2) ∈ G}
    have htG_meas : MeasurableSet tG := by
      have hmap : @Measurable (Ω × (ℝ≥0 × Z)) ((ℝ≥0 × Ω) × Z) _ Prod.instMeasurableSpace
          (fun q ↦ ((q.2.1, q.1), q.2.2)) :=
        ((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
          (measurable_snd.comp measurable_snd)
      exact hmap (hle G hG)
    refine ⟨fun ω ↦ κ ω (Prod.mk ω ⁻¹' tG), Kernel.measurable_kernel_prodMk_left htG_meas, ?_⟩
    filter_upwards [hκ_ae] with ω hω
    rw [hω]
    have hpre : MeasurableSet {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ G} :=
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd) (hle G hG)
    have hpre_eq : Prod.mk ω ⁻¹' tG = {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ G} := rfl
    rw [hpre_eq, ← lintegral_indicator_one hpre]
    refine lintegral_congr_ae (ae_restrict_mem (measurableSet_Ioc.prod hA) |>.mono fun p hp ↦ ?_)
    by_cases hG_p : ((p.1, ω), p.2) ∈ G <;> simp [hG_p, hp.2]
  refine ⟨hset_aem, ?_⟩
  let C : (G : Set ((ℝ≥0 × Ω) × Z)) → MeasurableSet[mP] G → Prop := fun G hG ↦
    (∫⁻ ω, ∫⁻ p in Set.Ioc 0 T ×ˢ A,
      (G ∩ (Set.univ ×ˢ A)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂(N ω) ∂μ =
      m_T (G ∩ (Set.univ ×ˢ A))) ∧
    (compensatedPoissonIntegralL2 hN T
      (indicatorConstLp 2 (hG.inter hunivA) (hfin_set G hG) 1) =ᵐ[μ]
      fun ω ↦ (N ω {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ G}).toReal -
        (mV {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ G}).toReal)
  have h_rect : ∀ {a b : ℝ≥0} (hab : a ≤ b) {E : Set Ω} (hE : MeasurableSet[ℱ a] E)
      {B : Set Z} (hB : MeasurableSet B)
      (hmem : MeasurableSet[mP] ((Set.Ioc a b ×ˢ E) ×ˢ B)), C ((Set.Ioc a b ×ˢ E) ×ˢ B) hmem := by
    intro a b hab E hE B hB hmem
    let S : Set (ℝ≥0 × Z) := Set.Ioc (min a T) (min b T) ×ˢ (B ∩ A)
    have hνBA : ν (B ∩ A) < ∞ := (measure_mono Set.inter_subset_right).trans_lt hνA
    have hm_set : (((Set.Ioc a b ×ˢ E) ×ˢ B) ∩ (Set.univ ×ˢ A)) =
        (Set.Ioc a b ×ˢ E) ×ˢ (B ∩ A) := by
      ext ⟨⟨u, ω⟩, z⟩
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ]
      tauto
    constructor
    · have heq_ω : ∀ ω, ∫⁻ p in Set.Ioc 0 T ×ˢ A,
          (((Set.Ioc a b ×ˢ E) ×ˢ B) ∩ (Set.univ ×ˢ A)).indicator (fun _ ↦ (1 : ℝ≥0∞))
            ((p.1, ω), p.2) ∂(N ω) = E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω * N ω S := fun ω ↦ by
        have hind_eq : (fun p : ℝ≥0 × Z ↦
            (((Set.Ioc a b ×ˢ E) ×ˢ B) ∩ (Set.univ ×ˢ A)).indicator (fun _ ↦ (1 : ℝ≥0∞))
              ((p.1, ω), p.2)) =
            (Set.Ioc a b ×ˢ (B ∩ A)).indicator (fun _ ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) := by
          ext ⟨u, z⟩
          by_cases hω : ω ∈ E <;> by_cases hzB : z ∈ B <;> by_cases hzA : z ∈ A <;>
            by_cases hu : u ∈ Set.Ioc a b <;> simp [hω, hzB, hzA, hu]
        rw [hind_eq, setLIntegral_indicator (measurableSet_Ioc.prod (hB.inter hA)),
          lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        have hinter : (Set.Ioc a b ×ˢ (B ∩ A)) ∩ (Set.Ioc 0 T ×ˢ A) = S := by
          ext ⟨u, z⟩
          simp only [S, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc, le_min_iff, min_lt_iff]
          constructor
          · rintro ⟨⟨⟨hau, hub⟩, hzB, hzA⟩, ⟨_, huT⟩, _⟩
            exact ⟨⟨Or.inl hau, hub, huT⟩, hzB, hzA⟩
          · rintro ⟨⟨(hau | hTu), hub, huT⟩, hzB, hzA⟩
            · exact ⟨⟨⟨hau, hub⟩, hzB, hzA⟩,
                ⟨(zero_le : (0 : ℝ≥0) ≤ a).trans_lt hau, huT⟩, hzA⟩
            · exact absurd hTu (not_lt.mpr huT)
        rw [hinter, mul_comm]
      simp_rw [heq_ω]
      rw [hm_set, compensatedPoissonMeasure_Ioc_prod_prod _ _ _ _ _ _ hE (hB.inter hA)]
      rcases le_or_gt T a with hTa | haT
      · have hSe : S = ∅ := by
          ext ⟨u, z⟩; simp [S, min_eq_right hTa, min_eq_right (hTa.trans hab)]
        rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr
          ((min_le_right b T).trans hTa)))]
        simp [hSe]
      · have hSN_lt : ∀ᵐ ω ∂μ, N ω S < ∞ := hN_fin_ae.mono fun ω hlt ↦
          (measure_mono (Set.prod_mono
            (Set.Ioc_subset_Ioc zero_le (min_le_right b T))
            Set.inter_subset_right)).trans_lt hlt
        let e : Ω → ℝ := elemCompPoisson N ν a b E (B ∩ A) T
        let g : Ω → ℝ := fun ω ↦ E.indicator (1 : Ω → ℝ) ω * (N ω S).toReal
        let c0 : ℝ :=
          (TauCeti.Probability.timeMeasure T (Set.Ioc a b)).toReal * (ν (B ∩ A)).toReal
        have he_int : Integrable e μ :=
          (memLp_elemCompPoisson hN hab hE (hB.inter hA) hνBA T).integrable one_le_two
        have hc0_int : Integrable (fun ω ↦ E.indicator (1 : Ω → ℝ) ω * c0) μ :=
          ((integrable_const c0).indicator (ℱ.le a E hE)).congr
            (.of_forall fun ω ↦ by by_cases h : ω ∈ E <;> simp [h])
        have hg_eq : g = fun ω ↦ e ω + E.indicator (1 : Ω → ℝ) ω * c0 := by
          ext ω; simp only [e, c0, elemCompPoisson_apply, g]; ring
        have hg_int_eq : ∫ ω, g ω ∂μ = μ.real E * c0 := by
          rw [hg_eq, integral_add he_int hc0_int,
            integral_elemCompPoisson_eq_zero hN hab hE (hB.inter hA) hνBA T, zero_add,
            integral_mul_const, integral_indicator_one (ℱ.le a E hE)]
        have hofReal_eq : (fun ω ↦ ENNReal.ofReal (g ω)) =ᵐ[μ]
            fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω * N ω S := by
          filter_upwards [hSN_lt] with ω hlt
          by_cases hω : ω ∈ E <;> simp [g, hω, ENNReal.ofReal_toReal hlt.ne]
        have hc0_eq : ENNReal.ofReal (TauCeti.Probability.timeMeasure T (Set.Ioc a b)).toReal =
            ENNReal.ofReal ((min b T : ℝ≥0) - (a : ℝ≥0) : ℝ) := by
          rw [TauCeti.Probability.timeMeasure_Ioc, ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
        rw [← lintegral_congr_ae hofReal_eq,
          ← ofReal_integral_eq_lintegral_ofReal (hg_eq ▸ he_int.add hc0_int)
            (ae_of_all _ fun ω ↦ by by_cases hω : ω ∈ E <;> simp [g, hω, ENNReal.toReal_nonneg]),
          hg_int_eq, ENNReal.ofReal_mul measureReal_nonneg,
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top μ E), hc0_eq, ENNReal.ofReal_toReal hνBA.ne]
        ring
    · have hfin_BA : m_T ((Set.Ioc a b ×ˢ E) ×ˢ (B ∩ A)) ≠ ∞ := by
        rw [compensatedPoissonMeasure_Ioc_prod_prod _ _ _ _ _ _ hE (hB.inter hA)]
        exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ E))
          hνBA.ne
      have h_lp_eq : indicatorConstLp 2 (hmem.inter hunivA) (hfin_set _ hmem) (1 : ℝ) =
          indicatorConstLp 2 ((measurableSet_predictable_Ioc_prod a b hE).prod (hB.inter hA))
            hfin_BA (1 : ℝ) :=
        indicatorConstLp_congr_set (mX := mP) m_T _ _ hm_set (hfin_set _ hmem) hfin_BA 1
      rw [h_lp_eq, compensatedPoissonIntegralL2_indicatorConstLp hN T a b hab hE (hB.inter hA)
        hνBA 1, one_smul]
      filter_upwards [(memLp_elemCompPoisson hN hab hE (hB.inter hA) hνBA T).coeFn_toLp]
        with ω hω
      rw [hω, elemCompPoisson_apply]
      by_cases hEω : ω ∈ E
      · have hS1 : {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ (Set.Ioc a b ×ˢ E) ×ˢ B} = S := by
          ext ⟨u, z⟩
          simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc,
            hEω, and_true, le_min_iff, min_lt_iff]
          constructor
          · rintro ⟨⟨⟨_, huT⟩, hzA⟩, ⟨hau, hub⟩, hzB⟩
            exact ⟨⟨Or.inl hau, hub, huT⟩, hzB, hzA⟩
          · rintro ⟨⟨(hau | hTu), hub, huT⟩, hzB, hzA⟩
            · exact ⟨⟨⟨(bot_le : (0 : ℝ≥0) ≤ a).trans_lt hau, huT⟩, hzA⟩, ⟨hau, hub⟩, hzB⟩
            · exact absurd hTu (not_lt.mpr huT)
        have hS2 : {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ (Set.Ioc a b ×ˢ E) ×ˢ B} =
            Set.Ioc a b ×ˢ B := by
          ext ⟨u, z⟩; simp [hEω]
        have hmV_eq : mV (Set.Ioc a b ×ˢ B) =
            TauCeti.Probability.timeMeasure T (Set.Ioc a b) * ν (B ∩ A) := by
          rw [Measure.prod_prod, Measure.restrict_apply hB, Set.inter_comm]
        rw [hS1, hS2, hmV_eq, ENNReal.toReal_mul]
        simp [S, hEω]
      · simp [hEω]
  refine @MeasurableSpace.induction_on_inter _ mP C _
    (predictable_prod_eq_generateFrom_elementary ℱ) (elementary_prod_isPiSystem ℱ)
    ⟨by simp, by
      have h0 : indicatorConstLp 2 ((@MeasurableSet.empty _ mP).inter hunivA)
          (hfin_set ∅ (@MeasurableSet.empty _ mP)) (1 : ℝ) = 0 :=
        indicatorConstLp_zero_of_measure_zero m_T _ _ (by simp)
      rw [h0, map_zero]
      exact .of_forall fun ω ↦ by simp⟩ ?_ ?_ ?_
  · rintro _ ⟨E, hE, B, hB, rfl⟩
    have hmem : MeasurableSet[mP] (E ×ˢ B) :=
      (ℱ.measurableSet_predictable_of_mem_elementarySets hE).prod hB
    rcases ℱ.mem_elementarySets_iff.mp hE with ⟨E₀, hE₀, rfl⟩ | ⟨a, b, E₀, hE₀, rfl⟩
    · have hsub0 : (({⊥} ×ˢ E₀) ×ˢ B) ∩ (Set.univ ×ˢ A) ⊆
          (({⊥} : Set ℝ≥0) ×ˢ Set.univ) ×ˢ Set.univ :=
        fun _ h ↦ ⟨⟨h.1.1.1, trivial⟩, trivial⟩
      have hm0 : m_T ((({⊥} ×ˢ E₀) ×ˢ B) ∩ (Set.univ ×ˢ A)) = 0 :=
        measure_mono_null hsub0 (compensatedPoissonMeasure_singleton_zero_prod ℱ μ ν T
          MeasurableSet.univ MeasurableSet.univ)
      constructor
      · rw [hm0]
        trans ∫⁻ _ : Ω, (0 : ℝ≥0∞) ∂μ
        · refine lintegral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          have hae_m : AEMeasurable (fun p : ℝ≥0 × Z ↦
              ((({⊥} ×ˢ E₀) ×ˢ B) ∩ (Set.univ ×ˢ A)).indicator (fun _ ↦ (1 : ℝ≥0∞))
                ((p.1, ω), p.2)) ((N ω).restrict (Set.Ioc 0 T ×ˢ A)) :=
            (measurable_const.indicator (((measurable_fst.prodMk measurable_const).prodMk
              measurable_snd) (hle _ (hmem.inter hunivA)))).aemeasurable
          refine (lintegral_eq_zero_iff' hae_m).mpr ?_
          refine ae_restrict_mem (measurableSet_Ioc.prod hA) |>.mono fun ⟨u, z⟩ hp ↦ ?_
          exact Set.indicator_of_notMem
            (fun (h : ((u, ω), z) ∈ (({⊥} ×ˢ E₀) ×ˢ B) ∩ (Set.univ ×ˢ A)) ↦
              absurd h.1.1.1 (ne_of_gt (by simpa [NNReal.bot_eq_zero] using hp.1.1))) _
        · simp
      · rw [indicatorConstLp_zero_of_measure_zero m_T _ _ hm0, map_zero]
        filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ω h0
        have hS1 : {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ ({⊥} ×ˢ E₀) ×ˢ B} = ∅ := by
          ext ⟨u, z⟩
          simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioc, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨⟨hu, _⟩, _⟩, ⟨hbot, _⟩, _⟩
          exact absurd hbot (ne_of_gt (by simpa [NNReal.bot_eq_zero] using hu))
        have hmV0 : mV {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ ({⊥} ×ˢ E₀) ×ˢ B} = 0 := by
          refine measure_mono_null (t := ({⊥} : Set ℝ≥0) ×ˢ (Set.univ : Set Z))
            (fun p (h : ((p.1, ω), p.2) ∈ ({⊥} ×ˢ E₀) ×ˢ B) ↦ ⟨h.1.1, trivial⟩) ?_
          rw [show mV = (TauCeti.Probability.timeMeasure T).prod (ν.restrict A) from rfl,
            Measure.prod_prod, TauCeti.Probability.timeMeasure_def,
            Measure.restrict_apply (measurableSet_singleton (⊥ : ℝ≥0))]
          simp
        rw [h0, hS1, hmV0]; simp
    · rcases le_or_gt a b with hab | hba
      · exact h_rect hab hE₀ hB hmem
      · have hemp : Set.Ioc a b = ∅ := Set.Ioc_eq_empty_of_le hba.le
        simp only [C, hemp, Set.empty_prod, Set.empty_inter]
        constructor
        · simp
        · rw [indicatorConstLp_zero_of_measure_zero m_T _ _ (by simp), map_zero]
          exact .of_forall fun ω ↦ by simp
  · have h_univA := h_rect (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ hA
      ((measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ).prod hA)
    have hfin_univA : m_T (Set.univ ×ˢ A) ≠ ∞ := by
      have h := hfin_set (Set.univ ×ˢ A) hunivA; rwa [Set.inter_self] at h
    have hIocT_eq :
        (((Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)) ×ˢ A) ∩ ((Set.univ : Set (ℝ≥0 × Ω)) ×ˢ A)) =
        (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)) ×ˢ A := by
      ext ⟨⟨u, ω⟩, z⟩; simp [Set.mem_inter_iff]
    have hm_T_IocT : m_T (Set.univ ×ˢ A) =
        m_T (((Set.Ioc 0 T ×ˢ Set.univ) ×ˢ A) ∩ (Set.univ ×ˢ A)) := by
      have hIocT : MeasurableSet[mP] (((Set.Ioc 0 T ×ˢ Set.univ) ×ˢ A) ∩ (Set.univ ×ˢ A)) :=
        ((measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ).prod hA).inter hunivA
      rw [compensatedPoissonMeasure_apply ℱ μ ν T hunivA,
        compensatedPoissonMeasure_apply ℱ μ ν T hIocT, hIocT_eq,
        Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
        ← Set.univ_prod_univ (α := ℝ≥0) (β := Ω), Measure.prod_prod,
        TauCeti.Probability.timeMeasure_def, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter, Measure.restrict_apply measurableSet_Ioc, Set.inter_self]
    have h_univA_1 : ∫⁻ ω, ∫⁻ p in Set.Ioc 0 T ×ˢ A,
        (Set.univ ×ˢ A).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂(N ω) ∂μ =
        m_T (Set.univ ×ˢ A) := by
      have hlhs : ∀ ω, ∫⁻ p in Set.Ioc 0 T ×ˢ A,
          (Set.univ ×ˢ A).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂(N ω) =
          ∫⁻ p in Set.Ioc 0 T ×ˢ A,
            (((Set.Ioc 0 T ×ˢ Set.univ) ×ˢ A) ∩ (Set.univ ×ˢ A)).indicator
              (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂(N ω) := fun ω ↦
        lintegral_congr_ae (ae_restrict_mem (measurableSet_Ioc.prod hA) |>.mono fun p hp ↦ by
          simp [hp.1, hp.2])
      simp_rw [hlhs]; rw [hm_T_IocT]; exact h_univA.1
    have h_univA_2 : compensatedPoissonIntegralL2 hN T
        (indicatorConstLp 2 hunivA hfin_univA 1) =ᵐ[μ]
        fun ω ↦ (N ω (Set.Ioc 0 T ×ˢ A)).toReal - (mV Set.univ).toReal := by
      let hIocT0 : MeasurableSet[mP] ((Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)) ×ˢ A) :=
        (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ).prod hA
      let hIocT : MeasurableSet[mP] (((Set.Ioc 0 T ×ˢ Set.univ) ×ˢ A) ∩ (Set.univ ×ˢ A)) :=
        hIocT0.inter hunivA
      have hm_diff0 : m_T ((Set.univ ×ˢ A) \
          (((Set.Ioc 0 T ×ˢ Set.univ) ×ˢ A) ∩ (Set.univ ×ˢ A))) = 0 :=
        measure_sdiff_eq_zero_of_eq m_T hIocT Set.inter_subset_right hfin_univA hm_T_IocT
      have hlp_eq : indicatorConstLp 2 hunivA hfin_univA (1 : ℝ) =
          indicatorConstLp 2 hIocT (hfin_set _ hIocT0) 1 :=
        indicatorConstLp_restrict_eq m_T hunivA hIocT Set.inter_subset_right hm_diff0
          hfin_univA (hfin_set _ hIocT0)
      rw [hlp_eq]
      filter_upwards [h_univA.2] with ω hω
      rw [hω]
      have hN_set : {p ∈ Set.Ioc 0 T ×ˢ A |
          ((p.1, ω), p.2) ∈ (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)) ×ˢ A} = Set.Ioc 0 T ×ˢ A := by
        ext ⟨u, z⟩
        simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h⟩⟩
      have hmV_set : mV {p : ℝ≥0 × Z |
          ((p.1, ω), p.2) ∈ (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)) ×ˢ A} = mV Set.univ := by
        have hpre : {p : ℝ≥0 × Z |
            ((p.1, ω), p.2) ∈ (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)) ×ˢ A} = Set.Ioc 0 T ×ˢ A := by
          ext ⟨u, z⟩
          simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true]
        rw [hpre, Measure.prod_prod, ← Set.univ_prod_univ (α := ℝ≥0) (β := Z), Measure.prod_prod,
          TauCeti.Probability.timeMeasure_def]
        simp only [Measure.restrict_apply MeasurableSet.univ,
          Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply hA,
          Set.univ_inter, Set.inter_self]
      rw [hN_set, hmV_set]
    intro G hG ⟨hCG1, hCG2⟩
    constructor
    · have hcompl_add : ∀ ω, ∫⁻ p in Set.Ioc 0 T ×ˢ A,
            (Gᶜ ∩ (Set.univ ×ˢ A)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂(N ω) +
          ∫⁻ p in Set.Ioc 0 T ×ˢ A,
            (G ∩ (Set.univ ×ˢ A)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂(N ω) =
          ∫⁻ p in Set.Ioc 0 T ×ˢ A,
            (Set.univ ×ˢ A).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂(N ω) := fun ω ↦ by
        rw [← lintegral_add_left]
        · refine lintegral_congr_ae (ae_restrict_mem (measurableSet_Ioc.prod hA) |>.mono
            fun p hp ↦ ?_)
          by_cases hGp : ((p.1, ω), p.2) ∈ G <;> simp [hGp, hp.2]
        · exact measurable_const.indicator
            (((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
              (hle _ (hG.compl.inter hunivA)))
      have h_split : m_T (Set.univ ×ˢ A) =
          m_T (Gᶜ ∩ (Set.univ ×ˢ A)) + m_T (G ∩ (Set.univ ×ˢ A)) :=
        measure_compl_inter_add m_T hG hunivA
      have h_sum_int :
          ∫⁻ ω, ∫⁻ p in Set.Ioc 0 T ×ˢ A,
            (Gᶜ ∩ (Set.univ ×ˢ A)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂(N ω) ∂μ +
          m_T (G ∩ (Set.univ ×ˢ A)) =
          m_T (Gᶜ ∩ (Set.univ ×ˢ A)) + m_T (G ∩ (Set.univ ×ˢ A)) := by
        calc _ = ∫⁻ ω, (∫⁻ p in Set.Ioc 0 T ×ˢ A,
              (Gᶜ ∩ (Set.univ ×ˢ A)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂(N ω) +
            ∫⁻ p in Set.Ioc 0 T ×ˢ A,
              (G ∩ (Set.univ ×ˢ A)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂(N ω)) ∂μ := by
              rw [lintegral_add_left' (hset_aem hG.compl), hCG1]
          _ = ∫⁻ ω, ∫⁻ p in Set.Ioc 0 T ×ˢ A,
              (Set.univ ×ˢ A).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂(N ω) ∂μ := by
              simp_rw [hcompl_add]
          _ = m_T (Set.univ ×ˢ A) := h_univA_1
          _ = m_T (Gᶜ ∩ (Set.univ ×ˢ A)) + m_T (G ∩ (Set.univ ×ˢ A)) := h_split
      rw [add_comm _ (m_T (G ∩ (Set.univ ×ˢ A))), add_comm _ (m_T (G ∩ (Set.univ ×ˢ A)))]
        at h_sum_int
      exact (ENNReal.add_right_inj (hfin_set G hG)).mp h_sum_int
    · have hlp_compl : indicatorConstLp 2 (hG.compl.inter hunivA) (hfin_set _ hG.compl) (1 : ℝ) =
          indicatorConstLp 2 hunivA hfin_univA 1 -
            indicatorConstLp 2 (hG.inter hunivA) (hfin_set _ hG) 1 :=
        indicatorConstLp_compl_inter_eq_sub m_T hG hunivA hfin_univA
          (hfin_set _ hG.compl) (hfin_set _ hG)
      rw [hlp_compl, map_sub]
      filter_upwards [Lp.coeFn_sub (compensatedPoissonIntegralL2 hN T
          (indicatorConstLp 2 hunivA hfin_univA 1))
        (compensatedPoissonIntegralL2 hN T
          (indicatorConstLp 2 (hG.inter hunivA) (hfin_set _ hG) 1)),
        h_univA_2, hCG2, hN_fin_ae] with ω hsub hUω hGω hfinω
      rw [hsub, Pi.sub_apply, hUω, hGω]
      have hN_pre : MeasurableSet {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ G} :=
        ((measurable_fst.prodMk measurable_const).prodMk measurable_snd) (hle G hG)
      have hN_diff : {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ Gᶜ} =
          (Set.Ioc 0 T ×ˢ A) \ {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ G} := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_compl_iff]; tauto
      have hN_sub : {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ G} ⊆ Set.Ioc 0 T ×ˢ A :=
        fun _ h ↦ h.1
      have hN_meas_diff : N ω {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ Gᶜ} =
          N ω (Set.Ioc 0 T ×ˢ A) - N ω {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ G} := by
        rw [hN_diff, measure_sdiff hN_sub
          ((measurableSet_Ioc.prod hA).inter hN_pre).nullMeasurableSet
          ((measure_mono hN_sub).trans_lt hfinω).ne]
      have hmV_diff : {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ Gᶜ} =
          Set.univ \ {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ G} := by
        ext p; simp
      have hmV_meas_diff : mV {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ Gᶜ} =
          mV Set.univ - mV {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ G} := by
        rw [hmV_diff, measure_sdiff (Set.subset_univ _) hN_pre.nullMeasurableSet
          (measure_ne_top mV _)]
      rw [hN_meas_diff, hmV_meas_diff,
        ENNReal.toReal_sub_of_le (measure_mono hN_sub) hfinω.ne,
        ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ _)) (measure_ne_top mV _)]
      ring
  · intro f hdisj hfm hCf
    have hf_inter_disj : Pairwise (Disjoint on fun i ↦ f i ∩ (Set.univ ×ˢ A)) := fun i j hij ↦
      (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
    constructor
    · have h_ind_tsum : ∀ q,
          ((⋃ i, f i) ∩ (Set.univ ×ˢ A)).indicator (fun _ ↦ (1 : ℝ≥0∞)) q =
            ∑' i, (f i ∩ (Set.univ ×ˢ A)).indicator (fun _ ↦ (1 : ℝ≥0∞)) q := fun q ↦ by
        rw [Set.iUnion_inter]
        by_cases hq : ∃ i, q ∈ f i ∩ (Set.univ ×ˢ A)
        · obtain ⟨i, hi⟩ := hq
          rw [Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨i, hi⟩), tsum_eq_single i]
          · exact (Set.indicator_of_mem hi (f := fun _ ↦ (1 : ℝ≥0∞))).symm
          · intro j hj
            exact Set.indicator_of_notMem (fun hj_mem ↦
              Set.disjoint_left.mp (hf_inter_disj hj) hj_mem hi) (f := fun _ ↦ (1 : ℝ≥0∞))
        · push Not at hq
          rw [Set.indicator_of_notMem (by simpa [Set.mem_iUnion] using hq)]
          simp [Set.indicator_of_notMem (hq _)]
      have hlhs : ∀ ω, ∫⁻ p in Set.Ioc 0 T ×ˢ A,
          ((⋃ i, f i) ∩ (Set.univ ×ˢ A)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂(N ω) =
          ∑' i, ∫⁻ p in Set.Ioc 0 T ×ˢ A,
            (f i ∩ (Set.univ ×ˢ A)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂(N ω) :=
        fun ω ↦ by
          simp_rw [h_ind_tsum]
          exact lintegral_tsum fun i ↦ (measurable_const.indicator
            (((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
              (hle _ ((hfm i).inter hunivA)))).aemeasurable
      simp_rw [hlhs]
      rw [lintegral_tsum (fun i ↦ hset_aem (hfm i)), measure_iUnion_inter m_T hf_inter_disj hfm
        hunivA]
      exact tsum_congr fun i ↦ (hCf i).1
    · have hC_union : ∀ {G₁ G₂ : Set ((ℝ≥0 × Ω) × Z)}
          (hG₁ : MeasurableSet[mP] G₁) (hG₂ : MeasurableSet[mP] G₂),
          Disjoint G₁ G₂ →
          (compensatedPoissonIntegralL2 hN T
            (indicatorConstLp 2 (hG₁.inter hunivA) (hfin_set G₁ hG₁) 1) =ᵐ[μ]
            fun ω ↦ (N ω {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ G₁}).toReal -
              (mV {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ G₁}).toReal) →
          (compensatedPoissonIntegralL2 hN T
            (indicatorConstLp 2 (hG₂.inter hunivA) (hfin_set G₂ hG₂) 1) =ᵐ[μ]
            fun ω ↦ (N ω {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ G₂}).toReal -
              (mV {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ G₂}).toReal) →
          compensatedPoissonIntegralL2 hN T
            (indicatorConstLp 2 ((hG₁.union hG₂).inter hunivA) (hfin_set _ (hG₁.union hG₂)) 1) =ᵐ[μ]
            fun ω ↦ (N ω {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ G₁ ∪ G₂}).toReal -
              (mV {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ G₁ ∪ G₂}).toReal := by
        intro G₁ G₂ hG₁ hG₂ hdj h1 h2
        have hlp_add : indicatorConstLp 2 ((hG₁.union hG₂).inter hunivA)
            (hfin_set _ (hG₁.union hG₂)) (1 : ℝ) =
            indicatorConstLp 2 (hG₁.inter hunivA) (hfin_set G₁ hG₁) 1 +
              indicatorConstLp 2 (hG₂.inter hunivA) (hfin_set G₂ hG₂) 1 :=
          indicatorConstLp_union_inter_eq_add m_T hG₁ hG₂ hunivA hdj
            (hfin_set _ (hG₁.union hG₂)) (hfin_set G₁ hG₁) (hfin_set G₂ hG₂)
        rw [hlp_add, map_add]
        filter_upwards [Lp.coeFn_add
          (compensatedPoissonIntegralL2 hN T
            (indicatorConstLp 2 (hG₁.inter hunivA) (hfin_set G₁ hG₁) 1))
          (compensatedPoissonIntegralL2 hN T
            (indicatorConstLp 2 (hG₂.inter hunivA) (hfin_set G₂ hG₂) 1)),
          h1, h2, hN_fin_ae] with ω hadd h1ω h2ω hfinω
        rw [hadd, Pi.add_apply, h1ω, h2ω]
        have hN_pre2 : MeasurableSet {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ G₂} :=
          (measurableSet_Ioc.prod hA).inter
            (((measurable_fst.prodMk measurable_const).prodMk measurable_snd) (hle G₂ hG₂))
        have hmV_pre2 : MeasurableSet {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ G₂} :=
          ((measurable_fst.prodMk measurable_const).prodMk measurable_snd) (hle G₂ hG₂)
        have hd_N : Disjoint {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ G₁}
            {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ G₂} :=
          Set.disjoint_left.mpr fun p hp1 hp2 ↦ Set.disjoint_left.mp hdj hp1.2 hp2.2
        have hd_V : Disjoint {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ G₁}
            {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ G₂} :=
          Set.disjoint_left.mpr fun p hp1 hp2 ↦ Set.disjoint_left.mp hdj hp1 hp2
        have hNu : {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ G₁ ∪ G₂} =
            {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ G₁} ∪
              {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ G₂} := by ext p; simp [and_or_left]
        have hVu : {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ G₁ ∪ G₂} =
            {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ G₁} ∪ {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ G₂} := by
          ext p; simp
        have hN1_lt : N ω {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ G₁} ≠ ∞ :=
          ne_top_of_le_ne_top hfinω.ne (measure_mono fun _ h ↦ h.1)
        have hN2_lt : N ω {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ G₂} ≠ ∞ :=
          ne_top_of_le_ne_top hfinω.ne (measure_mono fun _ h ↦ h.1)
        rw [hNu, hVu, measure_union hd_N hN_pre2, measure_union hd_V hmV_pre2,
          ENNReal.toReal_add hN1_lt hN2_lt,
          ENNReal.toReal_add (measure_ne_top mV _) (measure_ne_top mV _)]
        ring
      let S : ℕ → Set ((ℝ≥0 × Ω) × Z) := fun k ↦ ⋃ i ∈ Finset.range k, f i
      have hSm : ∀ k, MeasurableSet[mP] (S k) := fun k ↦
        @MeasurableSet.biUnion _ _ mP _ _ (Finset.range k).countable_toSet fun i _ ↦ hfm i
      have hSC : ∀ k, compensatedPoissonIntegralL2 hN T
          (indicatorConstLp 2 ((hSm k).inter hunivA) (hfin_set (S k) (hSm k)) 1) =ᵐ[μ]
          fun ω ↦ (N ω {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ S k}).toReal -
            (mV {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ S k}).toReal := by
        intro k; induction k with
        | zero =>
          have hS0 : S 0 = ∅ := by simp [S]
          have h0 : indicatorConstLp 2 ((hSm 0).inter hunivA) (hfin_set _ (hSm 0)) (1 : ℝ) = 0 :=
            indicatorConstLp_zero_of_measure_zero m_T _ _ (by simp [hS0])
          rw [h0, map_zero]
          exact .of_forall fun ω ↦ by simp [hS0]
        | succ k ih =>
          have hSk_eq : S (k + 1) = S k ∪ f k := by
            ext q
            simp only [S, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, le_iff_lt_or_eq,
              exists_prop, Set.mem_union]
            constructor
            · rintro ⟨i, (hi | rfl), hqi⟩
              · exact Or.inl ⟨i, hi, hqi⟩
              · exact Or.inr hqi
            · rintro (⟨i, hi, hqi⟩ | hqk)
              · exact ⟨i, Or.inl hi, hqi⟩
              · exact ⟨k, Or.inr rfl, hqk⟩
          have hSk_dj : Disjoint (S k) (f k) :=
            Set.disjoint_left.mpr fun q hq1 hq2 ↦ by
              simp only [S, Set.mem_iUnion, Finset.mem_range] at hq1
              obtain ⟨i, hi, hqi⟩ := hq1
              exact Set.disjoint_left.mp (hdisj hi.ne) hqi hq2
          have h_step := hC_union (hSm k) (hfm k) hSk_dj ih (hCf k).2
          have hlp_eq : indicatorConstLp 2 ((hSm (k + 1)).inter hunivA)
              (hfin_set (S (k + 1)) (hSm (k + 1))) (1 : ℝ) =
              indicatorConstLp 2 (((hSm k).union (hfm k)).inter hunivA)
                (hfin_set _ ((hSm k).union (hfm k))) (1 : ℝ) :=
            indicatorConstLp_congr_set (mX := mP) m_T _ _ (by rw [hSk_eq])
              (hfin_set (S (k + 1)) (hSm (k + 1))) (hfin_set _ ((hSm k).union (hfm k))) 1
          rw [hlp_eq]
          filter_upwards [h_step] with ω hω
          rw [hω]
          simp [← hSk_eq]
      let U := ⋃ i, f i
      have hUm : MeasurableSet[mP] U := @MeasurableSet.iUnion _ _ mP _ f hfm
      have hS_mono : Monotone S := fun i j hij q hq ↦ by
        simp only [S, Set.mem_iUnion, Finset.mem_range] at hq ⊢
        exact let ⟨n, hn, hqn⟩ := hq; ⟨n, hn.trans_le hij, hqn⟩
      have hS_eq : (⋃ k, S k) = U := by
        ext q; simp only [U, S, Set.mem_iUnion, Finset.mem_range]
        constructor
        · rintro ⟨_, i, _, hi⟩; exact ⟨i, hi⟩
        · rintro ⟨i, hi⟩; exact ⟨i + 1, i, Nat.lt_succ_self i, hi⟩
      have hL2_tendsto : Tendsto (fun k ↦ compensatedPoissonIntegralL2 hN T
          (indicatorConstLp 2 ((hSm k).inter hunivA) (hfin_set (S k) (hSm k)) 1)) atTop
          (𝓝 (compensatedPoissonIntegralL2 hN T
            (indicatorConstLp 2 (hUm.inter hunivA) (hfin_set U hUm) 1))) :=
        (compensatedPoissonIntegralL2 hN T).continuous.continuousAt.tendsto.comp
          (indicatorConstLp_iUnion_tendsto m_T hSm hUm hunivA hS_mono hS_eq
            (hfin_set U hUm) fun k ↦ hfin_set (S k) (hSm k))
      obtain ⟨ns, hns_mono, hns_ae⟩ :=
        (tendstoInMeasure_of_tendsto_Lp hL2_tendsto).exists_seq_tendsto_ae
      filter_upwards [hns_ae, ae_all_iff.mpr hSC, hN_fin_ae] with ω hω_lim hω_SC hfinω
      have hN_lim : Tendsto (fun j ↦
          (N ω {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ S (ns j)}).toReal) atTop
          (𝓝 (N ω {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ U}).toReal) := by
        have hm : Monotone (fun k ↦ {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ S k}) :=
          fun i j hij p hp ↦ ⟨hp.1, hS_mono hij hp.2⟩
        have hu : (⋃ k, {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ S k}) =
            {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ U} := by
          ext p; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, ← hS_eq]
          exact ⟨fun ⟨k, hp, hk⟩ ↦ ⟨hp, k, hk⟩, fun ⟨hp, k, hk⟩ ↦ ⟨k, hp, hk⟩⟩
        have ht := (tendsto_measure_iUnion_atTop (μ := N ω) hm).comp hns_mono.tendsto_atTop
        rw [hu] at ht
        exact (ENNReal.tendsto_toReal (ne_top_of_le_ne_top hfinω.ne
          (measure_mono fun _ (h : _ ∈ {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ U}) ↦
            h.1))).comp ht
      have hmV_lim : Tendsto (fun j ↦
          (mV {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ S (ns j)}).toReal) atTop
          (𝓝 (mV {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ U}).toReal) := by
        have hm : Monotone (fun k ↦ {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ S k}) :=
          fun i j hij p hp ↦ hS_mono hij hp
        have hu : (⋃ k, {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ S k}) =
            {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ U} := by
          ext p; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, ← hS_eq]
        have ht := (tendsto_measure_iUnion_atTop (μ := mV) hm).comp hns_mono.tendsto_atTop
        rw [hu] at ht
        exact (ENNReal.tendsto_toReal (measure_ne_top mV _)).comp ht
      have hω_sub_lim : Tendsto (fun j ↦
          (compensatedPoissonIntegralL2 hN T
            (indicatorConstLp 2 ((hSm (ns j)).inter hunivA)
              (hfin_set (S (ns j)) (hSm (ns j))) 1) : Ω → ℝ) ω) atTop
          (𝓝 ((N ω {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ U}).toReal -
            (mV {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ U}).toReal)) := by
        have heq : (fun j ↦ (compensatedPoissonIntegralL2 hN T
            (indicatorConstLp 2 ((hSm (ns j)).inter hunivA)
              (hfin_set (S (ns j)) (hSm (ns j))) 1) : Ω → ℝ) ω) =
            fun j ↦ (N ω {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ S (ns j)}).toReal -
              (mV {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ S (ns j)}).toReal :=
          funext fun j ↦ hω_SC (ns j)
        rw [heq]; exact hN_lim.sub hmV_lim
      exact tendsto_nhds_unique hω_lim hω_sub_lim

private lemma compensatedPoissonIntegralL2_of_simpleFunc {Ω Z : Type*}
    [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} [SigmaFinite ν]
    {μ : Measure Ω} (hN : IsFilteredPoissonRandomMeasure ℱ N ν μ) (T : ℝ≥0)
    {A : Set Z} [DecidablePred (· ∈ A)] (hA : MeasurableSet A) (hνA : ν A < ∞)
    (hunivA : MeasurableSet[ℱ.predictable.prod mZ] (Set.univ ×ˢ A))
    (hle : ℱ.predictable.prod mZ ≤
      @Prod.instMeasurableSpace (ℝ≥0 × Ω) Z Prod.instMeasurableSpace mZ)
    (hfin_set : ∀ G : Set ((ℝ≥0 × Ω) × Z), MeasurableSet[ℱ.predictable.prod mZ] G →
      compensatedPoissonMeasure ℱ μ ν T (G ∩ (Set.univ ×ˢ A)) ≠ ∞)
    (h_ind : ∀ (G : Set ((ℝ≥0 × Ω) × Z)) (hG : MeasurableSet[ℱ.predictable.prod mZ] G),
      compensatedPoissonIntegralL2 hN T (indicatorConstLp (m := ℱ.predictable.prod mZ) 2
          (@MeasurableSet.inter _ (ℱ.predictable.prod mZ) G _ hG hunivA) (hfin_set G hG) 1) =ᵐ[μ]
        fun ω ↦ (N ω {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ G}).toReal -
          (((TauCeti.Probability.timeMeasure T).prod (ν.restrict A))
            {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ G}).toReal)
    (s : @SimpleFunc ((ℝ≥0 × Ω) × Z) (ℱ.predictable.prod mZ) ℝ) :
    let mP := ℱ.predictable.prod mZ
    let K : ℝ≥0 → Ω → Z → ℝ := fun t ω z ↦ if z ∈ A then s ((t, ω), z) else 0
    have hKm : StronglyMeasurable[mP] (fun q : (ℝ≥0 × Ω) × Z ↦ K q.1.1 q.1.2 q.2) := by
      let hsr := @SimpleFunc.restrict _ _ mP _ s (Set.univ ×ˢ A)
      have h_eq : (fun q : (ℝ≥0 × Ω) × Z ↦ K q.1.1 q.1.2 q.2) = ⇑hsr := by
        ext ⟨⟨t, ω⟩, z⟩
        dsimp only [hsr]; rw [SimpleFunc.restrict_apply s hunivA]
        by_cases hz : z ∈ A <;> simp [K, hz]
      rw [h_eq]; exact @SimpleFunc.stronglyMeasurable _ _ mP _ hsr
    have hK_mem : ∀ S : ℝ≥0, MemLp (fun q : (ℝ≥0 × Ω) × Z ↦ K q.1.1 q.1.2 q.2) 2
        (((TauCeti.Probability.timeMeasure S).prod μ).prod ν) := fun S ↦ by
      have := hN.isProbabilityMeasure
      obtain ⟨C, hC⟩ := s.exists_forall_norm_le
      refine memLp_two_bounded_of_supp S hA hνA (hKm.mono hle).aestronglyMeasurable (max C 0)
        (fun ⟨⟨t, ω⟩, z⟩ ↦ by
          dsimp only [K]; split_ifs
          · exact (hC ((t, ω), z)).trans (le_max_left _ _)
          · rw [norm_zero]; exact le_max_right C 0)
        (fun t ω z hz ↦ by dsimp only [K]; rw [ite_eq_right]; exact fun h ↦ absurd h hz)
    let hK : IsCompensatedPoissonIntegrable ℱ ν μ K := ⟨hKm, hK_mem⟩
    compensatedPoissonIntegralL2 hN T (hK.toLp T) =ᵐ[μ]
      fun ω ↦ (∫ p in Set.Ioc 0 T ×ˢ A, K p.1 ω p.2 ∂(N ω)) -
        ∫ p : ℝ≥0 × Z, K p.1 ω p.2 ∂((TauCeti.Probability.timeMeasure T).prod (ν.restrict A)) := by
  intro mP _ hKm hK_mem _
  have := hN.isProbabilityMeasure
  let mV : Measure (ℝ≥0 × Z) := (TauCeti.Probability.timeMeasure T).prod (ν.restrict A)
  have : IsFiniteMeasure (ν.restrict A) := isFiniteMeasure_restrict.mpr hνA.ne
  have hmV_fin : IsFiniteMeasure mV := inferInstance
  have hfin_Ioc : (TauCeti.nnvolume.prod ν) (Set.Ioc 0 T ×ˢ A) < ∞ := by
    rw [Measure.prod_prod, TauCeti.nnvolume_Ioc]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top hνA
  have hN_fin_ae : ∀ᵐ ω ∂μ, N ω (Set.Ioc 0 T ×ˢ A) < ∞ := by
    filter_upwards [hN.isPoisson.ae_exists_eq_natCast (measurableSet_Ioc.prod hA) hfin_Ioc]
      with ω ⟨n, hn⟩; exact hn.symm ▸ ENNReal.natCast_lt_top n
  refine @SimpleFunc.induction ((ℝ≥0 × Ω) × Z) ℝ mP _
    (fun g : @SimpleFunc ((ℝ≥0 × Ω) × Z) mP ℝ ↦
      ∀ (hKm : StronglyMeasurable[mP]
            (fun q : (ℝ≥0 × Ω) × Z ↦ if q.2 ∈ A then g ((q.1.1, q.1.2), q.2) else 0))
        (hK_mem : ∀ S : ℝ≥0, MemLp
            (fun q : (ℝ≥0 × Ω) × Z ↦ if q.2 ∈ A then g ((q.1.1, q.1.2), q.2) else 0) 2
          (((TauCeti.Probability.timeMeasure S).prod μ).prod ν)),
        compensatedPoissonIntegralL2 hN T
          (IsCompensatedPoissonIntegrable.toLp
            (H := fun t ω z ↦ if z ∈ A then g ((t, ω), z) else 0) ⟨hKm, hK_mem⟩ T) =ᵐ[μ]
          fun ω ↦ (∫ p in Set.Ioc 0 T ×ˢ A, (if p.2 ∈ A then g ((p.1, ω), p.2) else 0) ∂(N ω)) -
            ∫ p : ℝ≥0 × Z, (if p.2 ∈ A then g ((p.1, ω), p.2) else 0) ∂mV)
    ?_ ?_ s hKm hK_mem
  · intro c G hG hKm hK_mem
    let K : ℝ≥0 → Ω → Z → ℝ := fun t ω z ↦
      if z ∈ A then (@SimpleFunc.piecewise _ _ mP G hG (@SimpleFunc.const _ _ mP c)
        (@SimpleFunc.const _ _ mP 0)) ((t, ω), z) else 0
    have hK_eq : (fun q : (ℝ≥0 × Ω) × Z ↦ K q.1.1 q.1.2 q.2) =
        (G ∩ (Set.univ ×ˢ A)).indicator (fun _ ↦ c) := by
      ext ⟨⟨t, ω⟩, z⟩
      by_cases hA_z : z ∈ A
      · by_cases hG_q : ((t, ω), z) ∈ G <;> simp [K, hG_q, hA_z, SimpleFunc.piecewise_apply]
      · simp [K, hA_z]
    let hK_int : IsCompensatedPoissonIntegrable ℱ ν μ K := ⟨hKm, hK_mem⟩
    let indLp := indicatorConstLp (m := mP) 2 (@MeasurableSet.inter _ mP G _ hG hunivA)
      (hfin_set G hG) (1 : ℝ)
    have hlp_smul : hK_int.toLp T = c • indLp := by
      refine Lp.ext ?_
      have h1 := (hK_int.memLp_compensatedPoissonMeasure T).coeFn_toLp
      have h2 := indicatorConstLp_coeFn (m := mP) (p := 2)
        (hs := @MeasurableSet.inter _ mP G _ hG hunivA) (hμs := hfin_set G hG) (c := (1 : ℝ))
      filter_upwards [h1, Lp.coeFn_smul c indLp, h2] with q hq1 hq_sm hq2
      rw [hq_sm, Pi.smul_apply, hq2, smul_eq_mul, IsCompensatedPoissonIntegrable.toLp_def, hq1,
        congrFun hK_eq q]
      by_cases hq : q ∈ G ∩ (Set.univ ×ˢ A) <;> simp [hq]
    rw [hlp_smul, map_smul]
    filter_upwards [Lp.coeFn_smul c (compensatedPoissonIntegralL2 hN T indLp),
      h_ind G hG, hN_fin_ae] with ω hsm hω hfinω
    rw [hsm, Pi.smul_apply, smul_eq_mul, hω]
    have hN_pre : MeasurableSet {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ G} :=
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd) (hle G hG)
    have hK_slice : ∀ p ∈ Set.Ioc 0 T ×ˢ A, K p.1 ω p.2 =
        c * {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ G}.indicator (fun _ ↦ (1 : ℝ)) p :=
      fun ⟨t, z⟩ hp ↦ by
        by_cases hGt : ((t, ω), z) ∈ G <;> simp [K, hp.2, hGt, SimpleFunc.piecewise_apply]
    have hK_N_int : (∫ p in Set.Ioc 0 T ×ˢ A, K p.1 ω p.2 ∂(N ω)) =
        c * (N ω {p ∈ Set.Ioc 0 T ×ˢ A | ((p.1, ω), p.2) ∈ G}).toReal := by
      rw [setIntegral_congr_fun (measurableSet_Ioc.prod hA) hK_slice, integral_const_mul,
        setIntegral_indicator_eq_measureReal_N (N ω) T hA hN_pre hfinω]; rfl
    have hK_V_int : (∫ p : ℝ≥0 × Z, K p.1 ω p.2 ∂mV) =
        c * (mV {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ G}).toReal := by
      have hmV_A : ∀ᵐ p ∂mV, p.2 ∈ A := by
        rw [ae_iff, show {a : ℝ≥0 × Z | ¬a.2 ∈ A} = Set.univ ×ˢ Aᶜ from by ext ⟨_, _⟩; simp,
          Measure.prod_prod, Measure.restrict_apply hA.compl, Set.compl_inter_self, measure_empty,
          mul_zero]
      have hK_slice' : (fun p : ℝ≥0 × Z ↦ K p.1 ω p.2) =ᵐ[mV]
          fun p ↦ c * {p : ℝ≥0 × Z | ((p.1, ω), p.2) ∈ G}.indicator 1 p := by
        filter_upwards [hmV_A] with ⟨t, z⟩ hz
        by_cases hGt : ((t, ω), z) ∈ G <;> simp [K, hz, hGt, SimpleFunc.piecewise_apply]
      rw [integral_congr_ae hK_slice', integral_const_mul, integral_indicator_one hN_pre,
        Measure.real_def]
    rw [hK_N_int, hK_V_int]; ring
  · intro f g _ ihf ihg hKm_fg hK_mem_fg
    let Kf : ℝ≥0 → Ω → Z → ℝ := fun t ω z ↦ if z ∈ A then f ((t, ω), z) else 0
    let Kg : ℝ≥0 → Ω → Z → ℝ := fun t ω z ↦ if z ∈ A then g ((t, ω), z) else 0
    let Kfg : ℝ≥0 → Ω → Z → ℝ := fun t ω z ↦ if z ∈ A then (f + g) ((t, ω), z) else 0
    have hKm_f : StronglyMeasurable[mP] (fun q : (ℝ≥0 × Ω) × Z ↦ Kf q.1.1 q.1.2 q.2) := by
      let hsr := @SimpleFunc.restrict _ _ mP _ f (Set.univ ×ˢ A)
      have h_eq : (fun q : (ℝ≥0 × Ω) × Z ↦ Kf q.1.1 q.1.2 q.2) = ⇑hsr := by
        ext ⟨⟨t, ω⟩, z⟩; dsimp only [hsr]; rw [SimpleFunc.restrict_apply f hunivA]
        by_cases hz : z ∈ A <;> simp [Kf, hz]
      rw [h_eq]; exact @SimpleFunc.stronglyMeasurable _ _ mP _ hsr
    have hKm_g : StronglyMeasurable[mP] (fun q : (ℝ≥0 × Ω) × Z ↦ Kg q.1.1 q.1.2 q.2) := by
      let hsr := @SimpleFunc.restrict _ _ mP _ g (Set.univ ×ˢ A)
      have h_eq : (fun q : (ℝ≥0 × Ω) × Z ↦ Kg q.1.1 q.1.2 q.2) = ⇑hsr := by
        ext ⟨⟨t, ω⟩, z⟩; dsimp only [hsr]; rw [SimpleFunc.restrict_apply g hunivA]
        by_cases hz : z ∈ A <;> simp [Kg, hz]
      rw [h_eq]; exact @SimpleFunc.stronglyMeasurable _ _ mP _ hsr
    obtain ⟨Cf, hCf⟩ := f.exists_forall_norm_le
    obtain ⟨Cg, hCg⟩ := g.exists_forall_norm_le
    have hK_mem_f : ∀ S : ℝ≥0, MemLp (fun q : (ℝ≥0 × Ω) × Z ↦ Kf q.1.1 q.1.2 q.2) 2
        (((TauCeti.Probability.timeMeasure S).prod μ).prod ν) := fun S ↦
      memLp_two_bounded_of_supp S hA hνA (hKm_f.mono hle).aestronglyMeasurable (max Cf 0)
        (fun ⟨⟨t, ω⟩, z⟩ ↦ by
          dsimp only [Kf]; split_ifs
          · exact (hCf ((t, ω), z)).trans (le_max_left _ _)
          · rw [norm_zero]; exact le_max_right Cf 0)
        (fun t ω z hz ↦ by dsimp only [Kf]; rw [ite_eq_right]; exact fun h ↦ absurd h hz)
    have hK_mem_g : ∀ S : ℝ≥0, MemLp (fun q : (ℝ≥0 × Ω) × Z ↦ Kg q.1.1 q.1.2 q.2) 2
        (((TauCeti.Probability.timeMeasure S).prod μ).prod ν) := fun S ↦
      memLp_two_bounded_of_supp S hA hνA (hKm_g.mono hle).aestronglyMeasurable (max Cg 0)
        (fun ⟨⟨t, ω⟩, z⟩ ↦ by
          dsimp only [Kg]; split_ifs
          · exact (hCg ((t, ω), z)).trans (le_max_left _ _)
          · rw [norm_zero]; exact le_max_right Cg 0)
        (fun t ω z hz ↦ by dsimp only [Kg]; rw [ite_eq_right]; exact fun h ↦ absurd h hz)
    have hKfg_eq : Kfg = fun t ω z ↦ Kf t ω z + Kg t ω z := by
      ext t ω z; by_cases hz : z ∈ A <;> simp [Kfg, Kf, Kg, hz]
    let hKf_int : IsCompensatedPoissonIntegrable ℱ ν μ Kf := ⟨hKm_f, hK_mem_f⟩
    let hKg_int : IsCompensatedPoissonIntegrable ℱ ν μ Kg := ⟨hKm_g, hK_mem_g⟩
    let hKfg_int : IsCompensatedPoissonIntegrable ℱ ν μ Kfg := ⟨hKm_fg, hK_mem_fg⟩
    have hlp_add : hKfg_int.toLp T = hKf_int.toLp T + hKg_int.toLp T := by
      refine Lp.ext ?_
      filter_upwards [(hKfg_int.memLp_compensatedPoissonMeasure T).coeFn_toLp,
        Lp.coeFn_add (hKf_int.toLp T) (hKg_int.toLp T),
        (hKf_int.memLp_compensatedPoissonMeasure T).coeFn_toLp,
        (hKg_int.memLp_compensatedPoissonMeasure T).coeFn_toLp] with q h1 hadd hf hg
      rw [hadd, Pi.add_apply]; simp_rw [IsCompensatedPoissonIntegrable.toLp_def]
      rw [h1, hf, hg, hKfg_eq]
    rw [hlp_add, map_add]
    filter_upwards [Lp.coeFn_add (compensatedPoissonIntegralL2 hN T (hKf_int.toLp T))
        (compensatedPoissonIntegralL2 hN T (hKg_int.toLp T)),
      ihf hKm_f hK_mem_f, ihg hKm_g hK_mem_g, hN_fin_ae] with ω hadd hfω hgω hfinω
    have : IsFiniteMeasure ((N ω).restrict (Set.Ioc 0 T ×ˢ A)) :=
      isFiniteMeasure_restrict.mpr hfinω.ne
    have hfs : Measurable fun p : ℝ≥0 × Z ↦ Kf p.1 ω p.2 :=
      measurable_slice_of_mP hle ω hKm_f.measurable
    have hgs : Measurable fun p : ℝ≥0 × Z ↦ Kg p.1 ω p.2 :=
      measurable_slice_of_mP hle ω hKm_g.measurable
    have hfb : ∀ p : ℝ≥0 × Z, ‖Kf p.1 ω p.2‖ ≤ max Cf 0 := fun ⟨t, z⟩ ↦ by
      dsimp only [Kf]; split_ifs
      · exact (hCf ((t, ω), z)).trans (le_max_left _ _)
      · rw [norm_zero]; exact le_max_right Cf 0
    have hgb : ∀ p : ℝ≥0 × Z, ‖Kg p.1 ω p.2‖ ≤ max Cg 0 := fun ⟨t, z⟩ ↦ by
      dsimp only [Kg]; split_ifs
      · exact (hCg ((t, ω), z)).trans (le_max_left _ _)
      · rw [norm_zero]; exact le_max_right Cg 0
    have hfN : IntegrableOn (fun p : ℝ≥0 × Z ↦ Kf p.1 ω p.2) (Set.Ioc 0 T ×ˢ A) (N ω) :=
      Integrable.of_bound hfs.aestronglyMeasurable (max Cf 0) (.of_forall hfb)
    have hgN : IntegrableOn (fun p : ℝ≥0 × Z ↦ Kg p.1 ω p.2) (Set.Ioc 0 T ×ˢ A) (N ω) :=
      Integrable.of_bound hgs.aestronglyMeasurable (max Cg 0) (.of_forall hgb)
    have hfV : Integrable (fun p : ℝ≥0 × Z ↦ Kf p.1 ω p.2) mV :=
      Integrable.of_bound hfs.aestronglyMeasurable (max Cf 0) (.of_forall hfb)
    have hgV : Integrable (fun p : ℝ≥0 × Z ↦ Kg p.1 ω p.2) mV :=
      Integrable.of_bound hgs.aestronglyMeasurable (max Cg 0) (.of_forall hgb)
    have hKfg_slice : (fun p : ℝ≥0 × Z ↦ Kfg p.1 ω p.2) =
        fun p ↦ Kf p.1 ω p.2 + Kg p.1 ω p.2 := funext fun p ↦ by simp [hKfg_eq]
    rw [hadd, Pi.add_apply, hfω, hgω, hKfg_slice, integral_add hfN hgN, integral_add hfV hgV]
    ring

private lemma compensatedPoissonIntegralL2_tendsto_of_dom {Ω Z : Type*}
    [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] {ℱ : Filtration ℝ≥0 mΩ}
    {N : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} [SigmaFinite ν] {μ : Measure Ω}
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν μ) (T : ℝ≥0)
    {A : Set Z} (_hA : MeasurableSet A)
    {Fn : ℕ → ℝ≥0 → Ω → Z → ℝ} {F : ℝ≥0 → Ω → Z → ℝ}
    (hFn : ∀ n, IsCompensatedPoissonIntegrable ℱ ν μ (Fn n))
    (hF : IsCompensatedPoissonIntegrable ℱ ν μ F)
    (hFn_eq : ∀ n, compensatedPoissonIntegralL2 hN T ((hFn n).toLp T) =ᵐ[μ]
      fun ω ↦ (∫ p in Set.Ioc 0 T ×ˢ A, Fn n p.1 ω p.2 ∂(N ω)) -
        ∫ p : ℝ≥0 × Z, Fn n p.1 ω p.2 ∂((TauCeti.Probability.timeMeasure T).prod (ν.restrict A)))
    (B : (ℝ≥0 × Ω) × Z → ℝ)
    (hB_lp : MemLp B 2 (((TauCeti.Probability.timeMeasure T).prod μ).prod ν))
    (h_bound : ∀ (n : ℕ) (q : (ℝ≥0 × Ω) × Z), ‖Fn n q.1.1 q.1.2 q.2‖ ≤ B q)
    (h_lim : ∀ (q : (ℝ≥0 × Ω) × Z),
      Tendsto (fun n ↦ Fn n q.1.1 q.1.2 q.2) atTop (𝓝 (F q.1.1 q.1.2 q.2)))
    (hB_N : ∀ᵐ ω ∂μ, IntegrableOn (fun p : ℝ≥0 × Z ↦ B ((p.1, ω), p.2)) (Set.Ioc 0 T ×ˢ A) (N ω))
    (hB_V : ∀ᵐ ω ∂μ, Integrable (fun p : ℝ≥0 × Z ↦ B ((p.1, ω), p.2))
      ((TauCeti.Probability.timeMeasure T).prod (ν.restrict A))) :
    compensatedPoissonIntegralL2 hN T (hF.toLp T) =ᵐ[μ]
      fun ω ↦ (∫ p in Set.Ioc 0 T ×ˢ A, F p.1 ω p.2 ∂(N ω)) -
        ∫ p : ℝ≥0 × Z, F p.1 ω p.2 ∂((TauCeti.Probability.timeMeasure T).prod (ν.restrict A)) := by
  have := hN.isProbabilityMeasure
  let mP : MeasurableSpace ((ℝ≥0 × Ω) × Z) := ℱ.predictable.prod mZ
  have hle : mP ≤ Prod.instMeasurableSpace := compensatedPoisson_predictable_prod_le ℱ
  let m_T := compensatedPoissonMeasure ℱ μ ν T
  let amb_T := ((TauCeti.Probability.timeMeasure T).prod μ).prod ν
  let mV := (TauCeti.Probability.timeMeasure T).prod (ν.restrict A)
  have hF_bound : ∀ q, ‖F q.1.1 q.1.2 q.2‖ ≤ B q := fun q ↦
    le_of_tendsto (h_lim q).norm (.of_forall fun n ↦ h_bound n q)
  have hL2_sq_tendsto : Tendsto (fun n ↦ ‖(hFn n).toLp T - hF.toLp T‖ ^ 2) atTop (𝓝 0) := by
    have hsq_eq : ∀ n, ‖(hFn n).toLp T - hF.toLp T‖ ^ 2 =
        ∫ q : (ℝ≥0 × Ω) × Z, (Fn n q.1.1 q.1.2 q.2 - F q.1.1 q.1.2 q.2) ^ 2 ∂amb_T := fun n ↦ by
      rw [l2_norm_sq_eq_integral]
      have hsub_lp : ∫ q, (((hFn n).toLp T - hF.toLp T : Lp ℝ 2 m_T) q) ^ 2 ∂m_T =
          ∫ q : (ℝ≥0 × Ω) × Z, (Fn n q.1.1 q.1.2 q.2 - F q.1.1 q.1.2 q.2) ^ 2 ∂m_T := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((hFn n).toLp T) (hF.toLp T),
          ((hFn n).memLp_compensatedPoissonMeasure T).coeFn_toLp,
          (hF.memLp_compensatedPoissonMeasure T).coeFn_toLp] with q hsub hqn hqF
        rw [hsub, Pi.sub_apply, IsCompensatedPoissonIntegrable.toLp_def,
          IsCompensatedPoissonIntegrable.toLp_def, hqn, hqF]
      have hsm_sq : StronglyMeasurable[mP]
          (fun q : (ℝ≥0 × Ω) × Z ↦ (Fn n q.1.1 q.1.2 q.2 - F q.1.1 q.1.2 q.2) ^ 2) :=
        (((hFn n).stronglyMeasurable.sub hF.stronglyMeasurable).pow 2)
      rw [hsub_lp, ← integral_compensatedPoissonMeasure ℱ μ ν hsm_sq T]
    simp_rw [hsq_eq]
    have hB_sq_int : Integrable (fun q : (ℝ≥0 × Ω) × Z ↦ 4 * B q ^ 2) amb_T :=
      hB_lp.integrable_sq.const_mul 4
    have h_dom := tendsto_integral_of_dominated_convergence (fun q ↦ 4 * B q ^ 2)
      (fun n ↦ (((((hFn n).stronglyMeasurable.sub hF.stronglyMeasurable).pow 2).mono
        hle).aestronglyMeasurable))
      hB_sq_int
      (fun n ↦ .of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : |Fn n q.1.1 q.1.2 q.2 - F q.1.1 q.1.2 q.2| ≤ 2 * B q := by
          have := (norm_sub_le (Fn n q.1.1 q.1.2 q.2) (F q.1.1 q.1.2 q.2)).trans
            (add_le_add (h_bound n q) (hF_bound q))
          simpa only [Real.norm_eq_abs, two_mul] using this
        have hsq : |Fn n q.1.1 q.1.2 q.2 - F q.1.1 q.1.2 q.2| ^ 2 ≤ (2 * B q) ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg (Fn n q.1.1 q.1.2 q.2 - F q.1.1 q.1.2 q.2)]) h1
        simpa only [Pi.sub_apply, Pi.pow_apply, sq_abs, mul_pow,
          show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq)
      (.of_forall fun q ↦ by simpa using ((h_lim q).sub tendsto_const_nhds).pow 2)
    simpa using h_dom
  have hL2_tendsto : Tendsto (fun n ↦ compensatedPoissonIntegralL2 hN T ((hFn n).toLp T)) atTop
      (𝓝 (compensatedPoissonIntegralL2 hN T (hF.toLp T))) := by
    refine (compensatedPoissonIntegralL2 hN T).continuous.continuousAt.tendsto.comp ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have : (fun n ↦ ‖(hFn n).toLp T - hF.toLp T‖) =
        fun n ↦ Real.sqrt (‖(hFn n).toLp T - hF.toLp T‖ ^ 2) :=
      funext fun n ↦ (Real.sqrt_sq (norm_nonneg _)).symm
    rw [this]
    change Tendsto (fun n ↦ Real.sqrt (‖(hFn n).toLp T - hF.toLp T‖ ^ 2)) atTop (𝓝 0)
    rw [← Real.sqrt_zero]; exact (Real.continuous_sqrt.tendsto 0).comp hL2_sq_tendsto
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hL2_tendsto).exists_seq_tendsto_ae
  filter_upwards [hns_ae, ae_all_iff.mpr hFn_eq, hB_N, hB_V] with ω hω_lim hω_Fn hB_Nω hB_Vω
  have hN_tend : Tendsto (fun j ↦ ∫ p in Set.Ioc 0 T ×ˢ A, Fn (ns j) p.1 ω p.2 ∂(N ω)) atTop
      (𝓝 (∫ p in Set.Ioc 0 T ×ˢ A, F p.1 ω p.2 ∂(N ω))) :=
    tendsto_integral_of_dominated_convergence (fun p : ℝ≥0 × Z ↦ B ((p.1, ω), p.2))
      (fun j ↦ ((measurable_slice_of_mP (mP := mP) hle ω
        (hFn (ns j)).stronglyMeasurable.measurable).aestronglyMeasurable))
      hB_Nω (fun j ↦ .of_forall fun p ↦ h_bound (ns j) ((p.1, ω), p.2))
      (.of_forall fun p ↦ (h_lim ((p.1, ω), p.2)).comp hns_mono.tendsto_atTop)
  have hV_tend : Tendsto (fun j ↦ ∫ p : ℝ≥0 × Z, Fn (ns j) p.1 ω p.2 ∂mV) atTop
      (𝓝 (∫ p : ℝ≥0 × Z, F p.1 ω p.2 ∂mV)) :=
    tendsto_integral_of_dominated_convergence (fun p : ℝ≥0 × Z ↦ B ((p.1, ω), p.2))
      (fun j ↦ ((measurable_slice_of_mP (mP := mP) hle ω
        (hFn (ns j)).stronglyMeasurable.measurable).aestronglyMeasurable))
      hB_Vω (fun j ↦ .of_forall fun p ↦ h_bound (ns j) ((p.1, ω), p.2))
      (.of_forall fun p ↦ (h_lim ((p.1, ω), p.2)).comp hns_mono.tendsto_atTop)
  have h_sub_tend : Tendsto (fun j ↦
      (compensatedPoissonIntegralL2 hN T ((hFn (ns j)).toLp T) : Ω → ℝ) ω) atTop
      (𝓝 ((∫ p in Set.Ioc 0 T ×ˢ A, F p.1 ω p.2 ∂(N ω)) -
        ∫ p : ℝ≥0 × Z, F p.1 ω p.2 ∂mV)) := by
    have heq : (fun j ↦ (compensatedPoissonIntegralL2 hN T ((hFn (ns j)).toLp T) : Ω → ℝ) ω) =
        fun j ↦ (∫ p in Set.Ioc 0 T ×ˢ A, Fn (ns j) p.1 ω p.2 ∂(N ω)) -
          ∫ p : ℝ≥0 × Z, Fn (ns j) p.1 ω p.2 ∂mV := funext fun j ↦ hω_Fn (ns j)
    rw [heq]; exact hN_tend.sub hV_tend
  exact tendsto_nhds_unique hω_lim h_sub_tend

/-- **Pathwise representation of `compensatedPoissonIntegral` on finite-intensity spatial sets**:
if `K : ℝ≥0 → Ω → Z → ℝ` is `IsCompensatedPoissonIntegrable ℱ ν μ K` and supported inside a Borel
set `A` with `ν A < ∞`, then `μ`-almost surely `K p.1 ω p.2` is integrable against `N ω` on
`Set.Ioc 0 T ×ˢ A` and against `(timeMeasure T).prod (ν.restrict A)`, and
`compensatedPoissonIntegral ℱ N ν μ K T ω = (∫ p in Set.Ioc 0 T ×ˢ A, K p.1 ω p.2 ∂(N ω)) -`
`∫ p, K p.1 ω p.2 ∂((timeMeasure T).prod (ν.restrict A))`. -/
theorem compensatedPoissonIntegral_eq_setIntegral_sub_of_finite {Ω Z : Type*}
    [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] {ℱ : Filtration ℝ≥0 mΩ}
    {N : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} [SigmaFinite ν] {μ : Measure Ω}
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν μ) (T : ℝ≥0)
    {A : Set Z} (hA : MeasurableSet A) (hνA : ν A < ∞)
    {K : ℝ≥0 → Ω → Z → ℝ} (hK : IsCompensatedPoissonIntegrable ℱ ν μ K)
    (hK_supp : ∀ s ω z, z ∉ A → K s ω z = 0) :
    ∀ᵐ ω ∂μ,
      IntegrableOn (fun p : ℝ≥0 × Z ↦ K p.1 ω p.2) (Set.Ioc 0 T ×ˢ A) (N ω) ∧
      Integrable (fun p : ℝ≥0 × Z ↦ K p.1 ω p.2)
        ((TauCeti.Probability.timeMeasure T).prod (ν.restrict A)) ∧
      compensatedPoissonIntegral ℱ N ν μ K T ω =
        (∫ p in Set.Ioc 0 T ×ˢ A, K p.1 ω p.2 ∂(N ω)) -
          ∫ p : ℝ≥0 × Z, K p.1 ω p.2
            ∂((TauCeti.Probability.timeMeasure T).prod (ν.restrict A)) := by
  classical
  have := hN.isProbabilityMeasure
  let mP : MeasurableSpace ((ℝ≥0 × Ω) × Z) := ℱ.predictable.prod mZ
  have hle : mP ≤ Prod.instMeasurableSpace := compensatedPoisson_predictable_prod_le ℱ
  have hunivA : MeasurableSet[mP] (Set.univ ×ˢ A) :=
    @MeasurableSet.prod _ _ ℱ.predictable mZ _ _ (@MeasurableSet.univ _ ℱ.predictable) hA
  let m_T := compensatedPoissonMeasure ℱ μ ν T
  let amb_T := ((TauCeti.Probability.timeMeasure T).prod μ).prod ν
  let mV : Measure (ℝ≥0 × Z) := (TauCeti.Probability.timeMeasure T).prod (ν.restrict A)
  have : IsFiniteMeasure (ν.restrict A) := isFiniteMeasure_restrict.mpr hνA.ne
  have hmV_fin : IsFiniteMeasure mV := inferInstance
  have hm_T_univA : m_T (Set.univ ×ˢ A) < ∞ :=
    compensatedPoissonMeasure_univ_prod_lt_top ℱ ν μ T hA hνA
  have hfin_set : ∀ (G : Set ((ℝ≥0 × Ω) × Z)), MeasurableSet[mP] G →
      m_T (G ∩ (Set.univ ×ˢ A)) ≠ ∞ := fun _ _ ↦
    measure_inter_right_ne_top (mX := mP) m_T hm_T_univA
  obtain ⟨hset_aem, h_ind⟩ := lintegral_setLIntegral_N_and_L2_indicator hN T hA hνA
  obtain ⟨hN_aem, h_eapprox⟩ := setLIntegral_N_eq_of_eapprox T hunivA hle hset_aem
    (fun G hG ↦ (h_ind G hG).1) (F := fun q ↦ (‖K q.1.1 q.1.2 q.2‖₊ : ℝ≥0∞))
    hK.stronglyMeasurable.measurable.nnNorm.coe_nnreal_ennreal
    (fun s ω z hz ↦ by simp [hK_supp s ω z hz])
  have h_K_lint : ∫⁻ q : (ℝ≥0 × Ω) × Z, (‖K q.1.1 q.1.2 q.2‖₊ : ℝ≥0∞) ∂m_T < ∞ :=
    lintegral_lt_top_of_memLp_restrict m_T hunivA hm_T_univA (hK.memLp_compensatedPoissonMeasure T)
      fun ⟨⟨t, ω⟩, z⟩ hz ↦ hK_supp t ω z (mt (fun h ↦ ⟨Set.mem_univ _, h⟩) hz)
  have hint_N : ∀ᵐ ω ∂μ,
      IntegrableOn (fun p : ℝ≥0 × Z ↦ K p.1 ω p.2) (Set.Ioc 0 T ×ˢ A) (N ω) := by
    rw [← h_eapprox] at h_K_lint
    refine (ae_lt_top' hN_aem h_K_lint.ne).mono fun ω hlt ↦ ⟨?_, hlt⟩
    exact (measurable_slice_of_mP hle ω hK.stronglyMeasurable.measurable).aestronglyMeasurable
  have h_V_lint : ∫⁻ ω, ∫⁻ p : ℝ≥0 × Z, (‖K p.1 ω p.2‖₊ : ℝ≥0∞) ∂mV ∂μ =
      ∫⁻ q : (ℝ≥0 × Ω) × Z, (‖K q.1.1 q.1.2 q.2‖₊ : ℝ≥0∞) ∂m_T := by
    have hKm_norm : @Measurable _ _ mP _ fun q : (ℝ≥0 × Ω) × Z ↦
        (‖K q.1.1 q.1.2 q.2‖₊ : ℝ≥0∞) :=
      hK.stronglyMeasurable.measurable.nnNorm.coe_nnreal_ennreal
    dsimp only [m_T]
    rw [compensatedPoissonMeasure_def, lintegral_trim hle hKm_norm]
    have hK_amb : @Measurable ((ℝ≥0 × Ω) × Z) ℝ≥0∞
        (@Prod.instMeasurableSpace (ℝ≥0 × Ω) Z Prod.instMeasurableSpace mZ) _
        fun q ↦ (‖K q.1.1 q.1.2 q.2‖₊ : ℝ≥0∞) := hKm_norm.mono hle le_rfl
    rw [lintegral_prod _ hK_amb.aemeasurable]
    have hinner : ∀ q : ℝ≥0 × Ω, (∫⁻ z : Z, (‖K q.1 q.2 z‖₊ : ℝ≥0∞) ∂ν) =
        ∫⁻ z : Z, (‖K q.1 q.2 z‖₊ : ℝ≥0∞) ∂(ν.restrict A) := fun ⟨s, ω⟩ ↦ by
      rw [← lintegral_indicator hA]; congr 1; ext z
      by_cases hz : z ∈ A <;> simp [hz, hK_supp s ω z]
    simp_rw [hinner]
    have hm_outer : Measurable fun q : ℝ≥0 × Ω ↦
        ∫⁻ z : Z, (‖K q.1 q.2 z‖₊ : ℝ≥0∞) ∂(ν.restrict A) := hK_amb.lintegral_prod_right'
    rw [lintegral_prod_symm _ hm_outer.aemeasurable]
    refine lintegral_congr_ae (.of_forall fun ω ↦ ?_)
    have hKω : Measurable fun q : ℝ≥0 × Z ↦ (‖K q.1 ω q.2‖₊ : ℝ≥0∞) :=
      hK_amb.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    dsimp only [mV]
    exact lintegral_prod (μ := TauCeti.Probability.timeMeasure T) (ν := ν.restrict A)
      _ hKω.aemeasurable
  have hV_meas : Measurable fun ω ↦ ∫⁻ p : ℝ≥0 × Z, (‖K p.1 ω p.2‖₊ : ℝ≥0∞) ∂mV :=
    ((hK.stronglyMeasurable.measurable.nnNorm.coe_nnreal_ennreal.mono hle le_rfl).comp
      (((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))).lintegral_prod_right'
  have hint_V : ∀ᵐ ω ∂μ, Integrable (fun p : ℝ≥0 × Z ↦ K p.1 ω p.2) mV := by
    rw [← h_V_lint] at h_K_lint
    refine (ae_lt_top' hV_meas.aemeasurable h_K_lint.ne).mono fun ω hlt ↦ ⟨?_, hlt⟩
    exact (measurable_slice_of_mP hle ω hK.stronglyMeasurable.measurable).aestronglyMeasurable
  have hN_fin_ae : ∀ᵐ ω ∂μ, N ω (Set.Ioc 0 T ×ˢ A) < ∞ := by
    have hIoc : (TauCeti.nnvolume.prod ν) (Set.Ioc 0 T ×ˢ A) < ∞ := by
      rw [Measure.prod_prod, TauCeti.nnvolume_Ioc]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top hνA
    exact (hN.isPoisson.ae_exists_eq_natCast (measurableSet_Ioc.prod hA) hIoc).mono fun _ ⟨n, hn⟩ ↦
      hn.symm ▸ ENNReal.natCast_lt_top n
  let KM : ℕ → ℝ≥0 → Ω → Z → ℝ := fun M s ω z ↦ if ‖K s ω z‖ ≤ (M : ℝ) then K s ω z else 0
  have hKM_sm : ∀ M : ℕ, StronglyMeasurable[mP]
      (fun q : (ℝ≥0 × Ω) × Z ↦ KM M q.1.1 q.1.2 q.2) := fun M ↦
    StronglyMeasurable.ite (measurableSet_le (mδ := mP) hK.stronglyMeasurable.measurable.norm
      measurable_const) hK.stronglyMeasurable stronglyMeasurable_zero
  have hKM_le : ∀ (M : ℕ) (q : (ℝ≥0 × Ω) × Z), ‖KM M q.1.1 q.1.2 q.2‖ ≤ (M : ℝ) :=
    fun M ⟨⟨s, ω⟩, z⟩ ↦ by dsimp [KM]; split_ifs with h <;> simp [*]
  have hKM_supp : ∀ M s ω z, z ∉ A → KM M s ω z = 0 := fun M s ω z hz ↦ by
    dsimp [KM]; simp [hK_supp s ω z hz]
  have hKM_int : ∀ M : ℕ, IsCompensatedPoissonIntegrable ℱ ν μ (KM M) := fun M ↦
    ⟨hKM_sm M, fun S ↦ memLp_two_bounded_of_supp S hA hνA
      ((hKM_sm M).mono hle).aestronglyMeasurable (M : ℝ) (hKM_le M) (hKM_supp M)⟩
  have hKM_eq : ∀ M : ℕ, compensatedPoissonIntegralL2 hN T ((hKM_int M).toLp T) =ᵐ[μ]
      fun ω ↦ (∫ p in Set.Ioc 0 T ×ˢ A, KM M p.1 ω p.2 ∂(N ω)) -
        ∫ p : ℝ≥0 × Z, KM M p.1 ω p.2 ∂mV := fun M ↦ by
    let sf : ℕ → @SimpleFunc ((ℝ≥0 × Ω) × Z) mP ℝ := (hKM_sm M).approxBounded (M : ℝ)
    let KMn : ℕ → ℝ≥0 → Ω → Z → ℝ := fun n s ω z ↦ if z ∈ A then sf n ((s, ω), z) else 0
    have hKMn_sm : ∀ n, StronglyMeasurable[mP]
        (fun q : (ℝ≥0 × Ω) × Z ↦ KMn n q.1.1 q.1.2 q.2) := fun n ↦ by
      let hsr := @SimpleFunc.restrict _ _ mP _ (sf n) (Set.univ ×ˢ A)
      have h_eq : (fun q : (ℝ≥0 × Ω) × Z ↦ KMn n q.1.1 q.1.2 q.2) = ⇑hsr := by
        ext ⟨⟨t, ω⟩, z⟩; dsimp only [hsr]; rw [SimpleFunc.restrict_apply (sf n) hunivA]
        by_cases hz : z ∈ A <;> simp [KMn, hz]
      rw [h_eq]; exact @SimpleFunc.stronglyMeasurable _ _ mP _ hsr
    have hKMn_le : ∀ (n : ℕ) (q : (ℝ≥0 × Ω) × Z), ‖KMn n q.1.1 q.1.2 q.2‖ ≤ (M : ℝ) :=
      fun n ⟨⟨t, ω⟩, z⟩ ↦ by
        by_cases hz : z ∈ A
        · simpa [KMn, hz] using
            (hKM_sm M).norm_approxBounded_le (Nat.cast_nonneg M) n ((t, ω), z)
        · simp [KMn, hz]
    have hKMn_int : ∀ n, IsCompensatedPoissonIntegrable ℱ ν μ (KMn n) := fun n ↦
      ⟨hKMn_sm n, fun S ↦ memLp_two_bounded_of_supp S hA hνA
        ((hKMn_sm n).mono hle).aestronglyMeasurable (M : ℝ) (hKMn_le n)
        (fun s ω z hz ↦ by simp only [KMn, hz, ↓reduceIte])⟩
    have hKMn_eq : ∀ n, compensatedPoissonIntegralL2 hN T ((hKMn_int n).toLp T) =ᵐ[μ]
        fun ω ↦ (∫ p in Set.Ioc 0 T ×ˢ A, KMn n p.1 ω p.2 ∂(N ω)) -
          ∫ p : ℝ≥0 × Z, KMn n p.1 ω p.2 ∂mV := fun n ↦
      compensatedPoissonIntegralL2_of_simpleFunc hN T hA hνA hunivA hle
        hfin_set (fun G hG ↦ (h_ind G hG).2) (sf n)
    let BM : (ℝ≥0 × Ω) × Z → ℝ := fun q ↦ if q.2 ∈ A then (M : ℝ) else 0
    have hBM_m : @Measurable ((ℝ≥0 × Ω) × Z) ℝ
        (@Prod.instMeasurableSpace (ℝ≥0 × Ω) Z Prod.instMeasurableSpace mZ) _ BM :=
      Measurable.ite (measurable_snd hA) measurable_const measurable_const
    have hBM_lp : MemLp BM 2 amb_T := memLp_two_bounded_of_supp T hA hνA hBM_m.aestronglyMeasurable
      (M : ℝ) (fun q ↦ by by_cases hz : q.2 ∈ A <;> simp [BM, hz]) (fun s ω z hz ↦ by simp [BM, hz])
    have hBM_bound : ∀ (n : ℕ) (q : (ℝ≥0 × Ω) × Z), ‖KMn n q.1.1 q.1.2 q.2‖ ≤ BM q :=
      fun n ⟨⟨s, ω⟩, z⟩ ↦ by
        by_cases hz : z ∈ A
        · simpa [BM, KMn, hz] using
            (hKM_sm M).norm_approxBounded_le (Nat.cast_nonneg M) n ((s, ω), z)
        · simp [BM, KMn, hz]
    have hBM_lim : ∀ q : (ℝ≥0 × Ω) × Z,
        Tendsto (fun n ↦ KMn n q.1.1 q.1.2 q.2) atTop (𝓝 (KM M q.1.1 q.1.2 q.2)) :=
      fun ⟨⟨s, ω⟩, z⟩ ↦ by
        by_cases hz : z ∈ A
        · simpa [KMn, hz] using (hKM_sm M).tendsto_approxBounded_of_norm_le (hKM_le M ((s, ω), z))
        · simp [KMn, hz, hKM_supp M s ω z hz]
    have hBM_N : ∀ᵐ ω ∂μ, IntegrableOn (fun p : ℝ≥0 × Z ↦ BM ((p.1, ω), p.2))
        (Set.Ioc 0 T ×ˢ A) (N ω) := by
      filter_upwards [hN_fin_ae] with ω hfinω
      have : IsFiniteMeasure ((N ω).restrict (Set.Ioc 0 T ×ˢ A)) :=
        isFiniteMeasure_restrict.mpr hfinω.ne
      have hslice : Measurable fun p : ℝ≥0 × Z ↦ BM ((p.1, ω), p.2) :=
        hBM_m.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
      exact Integrable.of_bound hslice.aestronglyMeasurable (M : ℝ)
        (.of_forall fun ⟨s, z⟩ ↦ by by_cases hz : z ∈ A <;> simp [BM, hz])
    have hBM_V : ∀ᵐ ω ∂μ, Integrable (fun p : ℝ≥0 × Z ↦ BM ((p.1, ω), p.2)) mV := by
      refine .of_forall fun ω ↦ Integrable.of_bound ?_ (M : ℝ)
        (.of_forall fun ⟨s, z⟩ ↦ by by_cases hz : z ∈ A <;> simp [BM, hz])
      exact (hBM_m.comp ((measurable_fst.prodMk measurable_const).prodMk
        measurable_snd)).aestronglyMeasurable
    exact compensatedPoissonIntegralL2_tendsto_of_dom hN T hA hKMn_int (hKM_int M) hKMn_eq BM
      hBM_lp hBM_bound hBM_lim hBM_N hBM_V
  let BK : (ℝ≥0 × Ω) × Z → ℝ := fun q ↦ ‖K q.1.1 q.1.2 q.2‖
  have hK_L2 : compensatedPoissonIntegralL2 hN T (hK.toLp T) =ᵐ[μ]
      fun ω ↦ (∫ p in Set.Ioc 0 T ×ˢ A, K p.1 ω p.2 ∂(N ω)) -
        ∫ p : ℝ≥0 × Z, K p.1 ω p.2 ∂mV := by
    refine compensatedPoissonIntegralL2_tendsto_of_dom hN T hA hKM_int hK hKM_eq BK
      (hK.memLp T).norm (fun M q ↦ by dsimp [KM, BK]; split_ifs <;> simp) ?_
      (hint_N.mono fun ω h ↦ h.norm) (hint_V.mono fun ω h ↦ h.norm)
    intro ⟨⟨s, ω⟩, z⟩; obtain ⟨M₀, hM₀⟩ := exists_nat_ge ‖K s ω z‖
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop M₀).mono fun M hM ↦ ?_)
    have hleM : ‖K s ω z‖ ≤ (M : ℝ) := hM₀.trans (Nat.cast_le.mpr hM)
    simp only [KM, hleM, ↓reduceIte]
  filter_upwards [hint_N, hint_V, ae_eq_compensatedPoissonIntegralL2 hN hK T, hK_L2]
    with ω h1 h2 h3 h4; exact ⟨h1, h2, h3.trans h4⟩

end FiniteIntensity

end PaperLib.ProbabilityTheory
