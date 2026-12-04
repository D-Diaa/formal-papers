module

public import PaperLib.Analysis.BoundedVariation.LambdaVariation.HarmonicContinuity
public import PaperLib.Analysis.Fourier.MultipleFourier.DirichletPairing
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Bakhvalov $4^d$ Box Decomposition and $CV_H(T^d)$ Orthant Convergence

This module establishes the multidimensional $4^d$ box decomposition of orthant Dirichlet integrals
and derives pointwise and compact-uniform convergence of orthant Fourier integrals for functions
continuous in harmonic variation ($CV_H(T^d)$), all under standard Lean axioms:

* `shiftHarmonicSum` and `tendsto_shiftHarmonicSum_of_mem_cvH`: the finite sum of shifted
  harmonic variations across all nonempty coordinate subsets and active coordinates, tending to $0$
  for every $f \in CV_H(T^d)$.
* `bakhvalov_orthant_integral_bound`: the quantitative orthant integral estimate obtained by
  partitioning $[0, \pi]^d$ into $4^d$ coordinate boxes, bounding the $2^d$ corner boxes directly
  by local oscillation, and controlling each remaining tail or far-paired box via
  `abs_integral_box_paired_le` and `variationFiniteSum_orthantShift_sub_le`.
* `tendsto_integral_orthant_sub_of_mem_cvH` and
  `tendstoUniformlyOn_integral_orthant_sub_of_mem_cvH`: Pringsheim convergence to $0$ of the
  orthant remainder integrals at any point with an orthant limit and uniformly on any compact set
  inside an open continuity neighborhood.
-/

public section
noncomputable section

namespace MultipleFourier

open Set Filter Topology BigOperators Finset MeasureTheory LambdaVariation
open scoped ENNReal

/-! ## Part 1: Sum of Shifted Harmonic Variations -/

/-- Finite sum of shifted harmonic variations over all nonempty coordinate subsets and active
coordinates at shift $J + 1$. -/
def shiftHarmonicSum (d : ℕ) (f : (Fin d → ℝ) → ℝ) (J : ℕ) : ℝ :=
  ∑ α ∈ nonemptyIndexSets d, ∑ k ∈ α,
    (shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α k (J + 1) f).toReal

theorem shiftHarmonicSum_def (d : ℕ) (f : (Fin d → ℝ) → ℝ) (J : ℕ) :
    shiftHarmonicSum d f J =
      ∑ α ∈ nonemptyIndexSets d, ∑ k ∈ α,
        (shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α k (J + 1) f).toReal := by rfl

/-- The sum of shifted harmonic variations is nonnegative. -/
theorem shiftHarmonicSum_nonneg (d : ℕ) (f : (Fin d → ℝ) → ℝ) (J : ℕ) :
    0 ≤ shiftHarmonicSum d f J :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Each individual shifted harmonic variation term is bounded by `shiftHarmonicSum`. -/
theorem shiftedIndexSetVariation_toReal_le_shiftHarmonicSum {d : ℕ}
    (f : (Fin d → ℝ) → ℝ) {α : Finset (Fin d)} (hα : α.Nonempty)
    {k : Fin d} (hk : k ∈ α) (J : ℕ) :
    (shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α k (J + 1) f).toReal ≤
      shiftHarmonicSum d f J := by
  rw [shiftHarmonicSum_def]
  refine (Finset.single_le_sum
    (f := fun j ↦ (shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α j (J + 1) f).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg) hk).trans ?_
  exact Finset.single_le_sum
    (f := fun β ↦ ∑ j ∈ β, (shiftedIndexSetVariation (fun _ ↦ harmonicSeq) β j (J + 1) f).toReal)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    (mem_nonemptyIndexSets_iff.mpr hα)

private theorem tendsto_finset_sum_zero {ι α : Type*} {l : Filter α} (s : Finset ι)
    {g : ι → α → ℝ} (hg : ∀ i ∈ s, Tendsto (g i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, g i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds (x := (0 : ℝ))
  | @insert a s ha ih =>
    have hadd : (fun x ↦ ∑ i ∈ insert a s, g i x) = fun x ↦ g a x + ∑ i ∈ s, g i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hadd]
    simpa using (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- For every function in $CV_H(T^d)$, the sum of shifted harmonic variations tends to $0$ as the
shift parameter $J \to \infty$. -/
theorem tendsto_shiftHarmonicSum_of_mem_cvH {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : f ∈ CVH d) :
    Tendsto (fun J : ℕ ↦ shiftHarmonicSum d f J) atTop (𝓝 0) := by
  rw [mem_cvH_iff, mem_cvLambda_iff] at hf
  have hterm : ∀ α ∈ nonemptyIndexSets d, ∀ k ∈ α,
      Tendsto (fun J : ℕ ↦ (shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α k (J + 1) f).toReal)
        atTop (𝓝 0) := fun α hα k hk ↦ by
    have hlim := (hf.2 α (mem_nonemptyIndexSets_iff.mp hα) k hk).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  have hsum := tendsto_finset_sum_zero (nonemptyIndexSets d) fun α hα ↦
    tendsto_finset_sum_zero α fun k hk ↦ hterm α hα k hk
  simpa [shiftHarmonicSum_def] using hsum

/-! ## Part 2: Measure Partitioning and Shifted Variation Helpers -/

private theorem restrict_univ_pi_eq_measure_pi {ι : Type*} [Fintype ι] (I : ι → Set ℝ) :
    (volume : Measure (ι → ℝ)).restrict (Set.univ.pi I) =
      Measure.pi (fun s : ι ↦ (volume : Measure ℝ).restrict (I s)) := by
  symm; refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs),
    show Set.univ.pi s ∩ Set.univ.pi I = Set.univ.pi (fun i ↦ s i ∩ I i) by
      ext x; simp only [Set.mem_inter_iff, Set.mem_univ_pi, forall_and]]
  change (Measure.pi fun _ : ι ↦ (volume : Measure ℝ)) (Set.univ.pi fun i ↦ s i ∩ I i) =
    ∏ i : ι, ((volume : Measure ℝ).restrict (I i)) (s i)
  rw [Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.restrict_apply (hs i)).symm

private theorem restrict_Icc_eq_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (volume : Measure ℝ).restrict (Set.Icc a c) =
      (volume : Measure ℝ).restrict (Set.Icc a b) +
        (volume : Measure ℝ).restrict (Set.Icc b c) := by
  rw [← Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc,
    ← Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc,
    ← Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc,
    ← Set.Ioc_union_Ioc_eq_Ioc hab hbc,
    Measure.restrict_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]

private theorem measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (S : Finset ι) (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ S, μ i) E = ∑ i ∈ S, μ i E := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private theorem measure_pi_finset_sum {d k : ℕ} (ν : Fin d → Fin k → Measure ℝ)
    [∀ s c, IsFiniteMeasure (ν s c)] :
    Measure.pi (fun s : Fin d ↦ ∑ c : Fin k, ν s c) =
      ∑ c : Fin d → Fin k, Measure.pi (fun s : Fin d ↦ ν s (c s)) := by
  refine Measure.ext_pi fun E hE ↦ ?_
  rw [Measure.pi_pi]
  have h1 : ∀ s : Fin d, (∑ c : Fin k, ν s c) (E s) = ∑ c : Fin k, ν s c (E s) := fun s ↦
    measure_finset_sum_apply Finset.univ (ν s) (E s)
  simp_rw [h1, Fintype.prod_sum]
  rw [measure_finset_sum_apply Finset.univ]
  exact Finset.sum_congr rfl fun c _ ↦ (Measure.pi_pi _ _).symm

private theorem integrable_finset_sum_measure_aux {α ι : Type*} [MeasurableSpace α]
    (S : Finset ι) (μ : ι → Measure α) {F : α → ℝ}
    (hF : ∀ i ∈ S, Integrable F (μ i)) :
    Integrable F (∑ i ∈ S, μ i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a S)).add_measure
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_measure_aux {α ι : Type*} [MeasurableSpace α]
    (S : Finset ι) (μ : ι → Measure α) {F : α → ℝ}
    (hF : ∀ i ∈ S, Integrable F (μ i)) :
    ∫ x, F x ∂(∑ i ∈ S, μ i) = ∑ i ∈ S, ∫ x, F x ∂(μ i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      MeasureTheory.integral_add_measure (hF a (Finset.mem_insert_self a S))
        (integrable_finset_sum_measure_aux S μ fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))]

private theorem integrableOn_pi_of_bounded {d : ℕ} {I : Fin d → Set ℝ}
    (hI_meas : ∀ s, MeasurableSet (I s)) (hI_fin : ∀ s, volume (I s) < ⊤)
    {φ : (Fin d → ℝ) → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ x ∈ Set.univ.pi I, |φ x| ≤ C) : IntegrableOn φ (Set.univ.pi I) := by
  have hfin : volume (Set.univ.pi I) < ⊤ := by
    change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) (Set.univ.pi I) < ⊤
    rw [Measure.pi_pi]; exact ENNReal.prod_lt_top fun s _ ↦ hI_fin s
  have : IsFiniteMeasure ((volume : Measure (Fin d → ℝ)).restrict (Set.univ.pi I)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  refine Integrable.of_bound hφ.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi hI_meas)] with x hx
  simpa [Real.norm_eq_abs] using hC x hx

private theorem variationFiniteSum_mono_weight {d : ℕ}
    {Λ₁ Λ₂ : Fin d → ℕ → ℝ} {α : Finset (Fin d)}
    (hpos : ∀ j ∈ α, ∀ r : ℕ, 1 ≤ r → 0 < Λ₁ j r)
    (hle : ∀ j ∈ α, ∀ r : ℕ, 1 ≤ r → Λ₁ j r ≤ Λ₂ j r)
    (g : (Fin d → ℝ) → ℝ) (m : Fin d → ℕ)
    (a b : ∀ j : Fin d, Fin (m j) → ℝ) (y : Fin d → ℝ) :
    variationFiniteSum Λ₂ α g m a b y ≤ variationFiniteSum Λ₁ α g m a b y := by
  rw [variationFiniteSum_def, variationFiniteSum_def]
  refine Finset.sum_le_sum fun q _ ↦ ENNReal.ofReal_le_ofReal ?_
  refine div_le_div_of_nonneg_left (abs_nonneg _)
    (Finset.prod_pos fun j hj ↦ abs_pos.mpr (hpos j hj (q j + 1) (Nat.succ_pos _)).ne') ?_
  refine Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j hj ↦ ?_
  have h1 := hpos j hj (q j + 1) (Nat.succ_pos _)
  have h2 := hle j hj (q j + 1) (Nat.succ_pos _)
  rw [abs_of_pos h1, abs_of_pos (h1.trans_le h2)]
  exact h2

private theorem shiftedIndexSetVariation_le_indexSetVariation {d : ℕ}
    (α : Finset (Fin d)) (k : Fin d) {n : ℕ} (hn : 1 ≤ n) (f : (Fin d → ℝ) → ℝ) :
    shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α k n f ≤
      indexSetVariation (fun _ ↦ harmonicSeq) α f := by
  rw [shiftedIndexSetVariation_def, indexSetVariation_def, indexSetVariation_def]
  refine iSup₂_le fun x hx ↦ le_iSup₂_of_le x hx ?_
  rw [sliceVariation_def, sliceVariation_def]
  refine iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦
    le_iSup_of_le m <| le_iSup_of_le a <| le_iSup_of_le b <| le_iSup_of_le hab ?_
  refine variationFiniteSum_mono_weight
    (fun _ _ r hr ↦ harmonicSeq_pos hr)
    (fun j _ r hr ↦ ?_) f m a b x
  by_cases hj : j = k
  · subst hj
    simp only [Function.update_self, shiftSeq_apply, harmonicSeq_apply]
    exact_mod_cast (by omega : r ≤ n + r - 1)
  · simp [hj]

private theorem measurable_orthantShift {d : ℕ} (x : Fin d → ℝ) (ε : Fin d → Bool) :
    Measurable (fun t : Fin d → ℝ ↦ orthantShift x t ε) :=
  measurable_pi_iff.mpr fun s ↦ by
    have hfun : (fun t : Fin d → ℝ ↦ orthantShift x t ε s) =
        fun t ↦ if ε s then x s + t s else x s - t s := funext fun t ↦ orthantShift_apply x t ε s
    rw [hfun]
    cases ε s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact measurable_const.sub (measurable_pi_apply s)
    · simp only [↓reduceIte]
      exact measurable_const.add (measurable_pi_apply s)

private theorem variationFiniteSum_orthantShift_sub_harmonic_le {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf_per : IsCoordPeriodic f) (hf_bv : f ∈ BVH d)
    {M : ℝ} (hM : 0 ≤ M) (x : Fin d → ℝ) (ε : Fin d → Bool) (L : ℝ)
    (lo : Fin d → ℕ) {α : Finset (Fin d)} (hα : α.Nonempty)
    (m : Fin d → ℕ) (a b : ∀ j : Fin d, Fin (m j) → ℝ)
    (hab : ∀ j ∈ α, (∀ k : Fin (m j), 0 < a j k ∧ a j k < b j k ∧ b j k < Real.pi) ∧
      Pairwise (fun i k ↦ Disjoint (Set.Ioo (a j i) (b j i)) (Set.Ioo (a j k) (b j k))))
    (y : Fin d → ℝ) :
    variationFiniteSum (fun s ↦ shiftSeq harmonicSeq (lo s + 1)) α
        (fun t ↦ f (orthantShift x t ε) - L) m a b y ≤
      ENNReal.ofReal (2 * M + (2 : ℝ) ^ d * (totalVariation (fun _ ↦ harmonicSeq) f).toReal) := by
  have hg_eq : (fun t : Fin d → ℝ ↦ f (orthantShift x t ε) - L) =
      fun t ↦ f (fun s ↦ if ε s then x s + t s else x s - t s) - L :=
    funext fun t ↦ by congr 2; funext s; exact orthantShift_apply x t ε s
  rw [hg_eq]
  have h1 : variationFiniteSum (fun s ↦ shiftSeq harmonicSeq (lo s + 1)) α
        (fun t ↦ f (fun s ↦ if ε s then x s + t s else x s - t s) - L) m a b y ≤
      variationFiniteSum (fun _ ↦ harmonicSeq) α
        (fun t ↦ f (fun s ↦ if ε s then x s + t s else x s - t s) - L) m a b y :=
    variationFiniteSum_mono_weight
      (fun _ _ r hr ↦ harmonicSeq_pos hr)
      (fun j _ r hr ↦ by
        simp only [shiftSeq_apply, harmonicSeq_apply]
        exact_mod_cast (by omega : r ≤ lo j + 1 + r - 1)) _ _ _ _ _
  have hhalf : ∀ j ∈ α, IsHalfTorusIntervalFamily (m j) (a j) (b j) := fun j hj ↦
    isHalfTorusIntervalFamily_iff.mpr
      ⟨fun k ↦ ⟨((hab j hj).1 k).1.le, ((hab j hj).1 k).2.1, ((hab j hj).1 k).2.2.le⟩,
        (hab j hj).2⟩
  have h2 := variationFiniteSum_orthantShift_sub_le
    (Λ := fun _ : Fin d ↦ harmonicSeq)
    (fun _ _ hr ↦ harmonicSeq_pos hr)
    (fun _ r₁ _ r₂ _ hle ↦ by simp only [harmonicSeq_apply]; exact_mod_cast hle)
    hf_per x ε L hα m a b hhalf y
  have hcard : (2 : ℝ≥0∞) ^ α.card ≤ (2 : ℝ≥0∞) ^ d :=
    pow_le_pow_right₀ (by norm_num) (by simpa using Finset.card_le_univ α)
  have htot_le : indexSetVariation (fun _ ↦ harmonicSeq) α f ≤
      totalVariation (fun _ ↦ harmonicSeq) f := by
    rw [totalVariation_def]
    exact Finset.single_le_sum (f := fun β ↦ indexSetVariation (fun _ ↦ harmonicSeq) β f)
      (fun _ _ ↦ zero_le) (mem_nonemptyIndexSets_iff.mpr hα)
  have htot_fin : totalVariation (fun _ ↦ harmonicSeq) f < ⊤ := by
    rw [mem_bvH_iff, mem_bvLambda_iff, totalVariationIso_def] at hf_bv; exact hf_bv
  have h3 : (2 : ℝ≥0∞) ^ α.card * indexSetVariation (fun _ ↦ harmonicSeq) α f ≤
      (2 : ℝ≥0∞) ^ d * totalVariation (fun _ ↦ harmonicSeq) f :=
    mul_le_mul' hcard htot_le
  have h4 : (2 : ℝ≥0∞) ^ d * totalVariation (fun _ ↦ harmonicSeq) f =
      ENNReal.ofReal ((2 : ℝ) ^ d * (totalVariation (fun _ ↦ harmonicSeq) f).toReal) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal htot_fin.ne]
  exact (h1.trans (h2.trans h3)).trans <| h4 ▸ ENNReal.ofReal_le_ofReal (by linarith)

private theorem variationFiniteSum_orthantShift_sub_shifted_le {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf_per : IsCoordPeriodic f) (hf_bv : f ∈ BVH d)
    (x : Fin d → ℝ) (ε : Fin d → Bool) (L : ℝ) (J : ℕ)
    (lo : Fin d → ℕ) {s₀ : Fin d} (hlo_s₀ : lo s₀ = J)
    {α : Finset (Fin d)} (hα : α.Nonempty) (hs₀ : s₀ ∈ α)
    (m : Fin d → ℕ) (a b : ∀ j : Fin d, Fin (m j) → ℝ)
    (hab : ∀ j ∈ α, (∀ k : Fin (m j), 0 < a j k ∧ a j k < b j k ∧ b j k < Real.pi) ∧
      Pairwise (fun i k ↦ Disjoint (Set.Ioo (a j i) (b j i)) (Set.Ioo (a j k) (b j k))))
    (y : Fin d → ℝ) :
    variationFiniteSum (fun s ↦ shiftSeq harmonicSeq (lo s + 1)) α
        (fun t ↦ f (orthantShift x t ε) - L) m a b y ≤
      ENNReal.ofReal ((2 : ℝ) ^ d * shiftHarmonicSum d f J) := by
  have hg_eq : (fun t : Fin d → ℝ ↦ f (orthantShift x t ε) - L) =
      fun t ↦ f (fun s ↦ if ε s then x s + t s else x s - t s) - L :=
    funext fun t ↦ by congr 2; funext s; exact orthantShift_apply x t ε s
  rw [hg_eq]
  let Λ₀ : Fin d → ℕ → ℝ :=
    Function.update (fun _ : Fin d ↦ harmonicSeq) s₀ (shiftSeq harmonicSeq (J + 1))
  have hΛ₀_pos : ∀ j : Fin d, ∀ r : ℕ, 1 ≤ r → 0 < Λ₀ j r := fun j r hr ↦ by
    dsimp only [Λ₀]; by_cases hj : j = s₀
    · subst hj; simp only [Function.update_self, shiftSeq_apply, harmonicSeq_apply]
      exact_mod_cast (by omega : 0 < J + 1 + r - 1)
    · simp only [Function.update_of_ne hj]; exact harmonicSeq_pos hr
  have hΛ₀_mono : ∀ j : Fin d, MonotoneOn (Λ₀ j) (Set.Ici 1) := fun j r₁ hr₁ r₂ _ hle ↦ by
    have hr₁' : 1 ≤ r₁ := hr₁
    dsimp only [Λ₀]; by_cases hj : j = s₀
    · subst hj; simp only [Function.update_self, shiftSeq_apply, harmonicSeq_apply]
      exact_mod_cast (by omega : J + 1 + r₁ - 1 ≤ J + 1 + r₂ - 1)
    · simp only [Function.update_of_ne hj, harmonicSeq_apply]; exact_mod_cast hle
  have h1 : variationFiniteSum (fun s ↦ shiftSeq harmonicSeq (lo s + 1)) α
        (fun t ↦ f (fun s ↦ if ε s then x s + t s else x s - t s) - L) m a b y ≤
      variationFiniteSum Λ₀ α
        (fun t ↦ f (fun s ↦ if ε s then x s + t s else x s - t s) - L) m a b y :=
    variationFiniteSum_mono_weight
      (fun j _ r hr ↦ hΛ₀_pos j r hr)
      (fun j _ r hr ↦ by
        dsimp only [Λ₀]; by_cases hj : j = s₀
        · subst hj; simp [hlo_s₀]
        · simp only [Function.update_of_ne hj, shiftSeq_apply, harmonicSeq_apply]
          exact_mod_cast (by omega : r ≤ lo j + 1 + r - 1)) _ _ _ _ _
  have hhalf : ∀ j ∈ α, IsHalfTorusIntervalFamily (m j) (a j) (b j) := fun j hj ↦
    isHalfTorusIntervalFamily_iff.mpr
      ⟨fun k ↦ ⟨((hab j hj).1 k).1.le, ((hab j hj).1 k).2.1, ((hab j hj).1 k).2.2.le⟩,
        (hab j hj).2⟩
  have h2 := variationFiniteSum_orthantShift_sub_le hΛ₀_pos hΛ₀_mono
    hf_per x ε L hα m a b hhalf y
  have hcard : (2 : ℝ≥0∞) ^ α.card ≤ (2 : ℝ≥0∞) ^ d :=
    pow_le_pow_right₀ (by norm_num) (by simpa using Finset.card_le_univ α)
  have hfin_idx : indexSetVariation (fun _ ↦ harmonicSeq) α f < ⊤ := by
    rw [mem_bvH_iff, mem_bvLambda_iff_forall_nonempty] at hf_bv; exact hf_bv α hα
  have hfin_shift : shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α s₀ (J + 1) f < ⊤ :=
    (shiftedIndexSetVariation_le_indexSetVariation α s₀ (Nat.succ_pos J) f).trans_lt hfin_idx
  have h3 : (2 : ℝ≥0∞) ^ α.card * indexSetVariation Λ₀ α f ≤
      (2 : ℝ≥0∞) ^ d * shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α s₀ (J + 1) f := by
    rw [← shiftedIndexSetVariation_def]
    exact mul_le_mul' hcard le_rfl
  have h4 : (2 : ℝ≥0∞) ^ d * shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α s₀ (J + 1) f =
      ENNReal.ofReal ((2 : ℝ) ^ d *
        (shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α s₀ (J + 1) f).toReal) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hfin_shift.ne]
  exact (h1.trans (h2.trans h3)).trans <| h4 ▸ ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left
      (shiftedIndexSetVariation_toReal_le_shiftHarmonicSum f hα hs₀ J) (by positivity))

/-! ## Part 3: The $4^d$ Box Decomposition and Quantitative Orthant Bound -/

private def partInterval (N : ℕ) (J : ℕ) (c : Fin 4) : Set ℝ :=
  match c with
  | ⟨0, _⟩ => Set.Icc (0 : ℝ) (gridPt N 1)
  | ⟨1, _⟩ => Set.Icc (gridPt N 1) (gridPt N (2 * J + 1))
  | ⟨2, _⟩ => Set.Icc (gridPt N (2 * J + 1)) (gridPt N (2 * ((N - 1) / 2) + 1))
  | ⟨3, _⟩ => Set.Icc (gridPt N (2 * ((N - 1) / 2) + 1)) Real.pi

private theorem restrict_Icc_zero_pi_eq_sum_partInterval {N J : ℕ} (hN : 2 * J + 4 ≤ N) :
    (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) Real.pi) =
      ∑ c : Fin 4, (volume : Measure ℝ).restrict (partInterval N J c) := by
  have h01 : (0 : ℝ) ≤ gridPt N 1 := by rw [← gridPt_zero N]; exact gridPt_mono N (by omega)
  have h12 : gridPt N 1 ≤ gridPt N (2 * J + 1) := gridPt_mono N (by omega)
  have h23 : gridPt N (2 * J + 1) ≤ gridPt N (2 * ((N - 1) / 2) + 1) := gridPt_mono N (by omega)
  have h34 : gridPt N (2 * ((N - 1) / 2) + 1) ≤ Real.pi := gridPt_le_pi (by omega)
  rw [Fin.sum_univ_four]
  simp only [partInterval]
  rw [restrict_Icc_eq_add h01 (h12.trans (h23.trans h34)),
    restrict_Icc_eq_add h12 (h23.trans h34), restrict_Icc_eq_add h23 h34, add_assoc, add_assoc]

private theorem restrict_Icc_corner_eq_sum_partInterval {N J : ℕ} :
    (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) (gridPt N (2 * J + 1))) =
      ∑ c : Fin 2, (volume : Measure ℝ).restrict
        (partInterval N J (if c = 0 then 0 else 1)) := by
  have h01 : (0 : ℝ) ≤ gridPt N 1 := by rw [← gridPt_zero N]; exact gridPt_mono N (by omega)
  have h12 : gridPt N 1 ≤ gridPt N (2 * J + 1) := gridPt_mono N (by omega)
  rw [Fin.sum_univ_two]
  simpa [partInterval] using restrict_Icc_eq_add h01 h12

private theorem noncorner_box_bound {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f) (hf_per : IsCoordPeriodic f)
    (hf_bv : f ∈ BVH d)
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ z : Fin d → ℝ, |f z| ≤ M)
    (x : Fin d → ℝ) (ε : Fin d → Bool) {L : ℝ} (hL : |L| ≤ M)
    (J : ℕ) (N : Fin d → ℕ) (hN : ∀ s : Fin d, 2 * J + 4 ≤ N s)
    (c : Fin d → Fin 4) (hc : ¬ ∀ s : Fin d, c s = 0 ∨ c s = 1) :
    let B_var : ℝ := 2 * M + (2 : ℝ) ^ d * (totalVariation (fun _ ↦ harmonicSeq) f).toReal
    |∫ t in Set.univ.pi (fun s : Fin d ↦ partInterval (N s) J (c s)),
      (f (orthantShift x t ε) - L) * ∏ s : Fin d, dirichletKernel (N s) (t s)| ≤
      (2 * Real.pi) ^ d * (6 : ℝ) ^ d *
        (B_var * (∑ s : Fin d, (1 / ((N s : ℝ) + 1 / 2))) +
         (2 : ℝ) ^ d * shiftHarmonicSum d f J +
         B_var / ((2 * J + 1 : ℕ) : ℝ)) := by
  intro B_var
  have hB_ge : 2 * M ≤ B_var :=
    le_add_of_nonneg_right (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
  have hB_nn : 0 ≤ B_var := (by linarith : 0 ≤ 2 * M).trans hB_ge
  have h2pi_ge : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  let g : (Fin d → ℝ) → ℝ := fun t ↦ f (orthantShift x t ε) - L
  have hg_meas : Measurable g := (hf_meas.comp (measurable_orthantShift x ε)).sub measurable_const
  have hg_bd : ∀ t ∈ piCube d, |g t| ≤ 2 * M := fun t _ ↦ by
    dsimp only [g]
    calc |f (orthantShift x t ε) - L| ≤ |f (orthantShift x t ε)| + |L| := abs_sub _ _
      _ ≤ M + M := add_le_add (hf_bd _) hL
      _ = 2 * M := by ring
  let S : Finset (Fin d) := Finset.univ.filter (fun s : Fin d ↦ c s = 1 ∨ c s = 2)
  let lo : Fin d → ℕ := fun s ↦ if c s = 1 then 0 else J
  let hi : Fin d → ℕ := fun s ↦ if c s = 1 then J else (N s - 1) / 2
  let a_box : Fin d → ℝ :=
    fun s ↦ if c s = 0 then 0 else gridPt (N s) (2 * ((N s - 1) / 2) + 1)
  let b_box : Fin d → ℝ := fun s ↦ if c s = 0 then gridPt (N s) 1 else Real.pi
  have hN1 : ∀ s : Fin d, 1 ≤ N s := fun s ↦ by have := hN s; omega
  have hlo_hi : ∀ s ∈ S, lo s ≤ hi s ∧ 2 * hi s + 1 ≤ N s := fun s hs ↦ by
    have hNs := hN s
    have hcs : c s = 1 ∨ c s = 2 := (Finset.mem_filter.mp hs).2
    rcases hcs with h1 | h2
    · simp only [lo, hi, h1, ↓reduceIte]; omega
    · have hne : c s ≠ 1 := by rw [h2]; decide
      simp only [lo, hi, hne, ↓reduceIte]; omega
  have hbox : ∀ s ∉ S, 0 ≤ a_box s ∧ a_box s ≤ b_box s ∧ b_box s ≤ Real.pi := fun s hs ↦ by
    have hNs := hN s
    have hnot : ¬ (c s = 1 ∨ c s = 2) := fun h ↦ hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩)
    have h03 : c s = 0 ∨ c s = 3 := by
      generalize h : c s = v at hnot ⊢
      fin_cases v <;> simp_all
    rcases h03 with h0 | h3
    · simp only [a_box, b_box, h0, ↓reduceIte]
      exact ⟨le_rfl, by rw [← gridPt_zero (N s)]; exact gridPt_mono (N s) (by omega),
        gridPt_le_pi (by omega)⟩
    · have hne : c s ≠ 0 := by rw [h3]; decide
      simp only [a_box, b_box, hne, ↓reduceIte]
      exact ⟨by rw [← gridPt_zero (N s)]; exact gridPt_mono (N s) (by omega),
        gridPt_le_pi (by omega), le_rfl⟩
  have hbox_eq : Set.univ.pi (fun s : Fin d ↦ partInterval (N s) J (c s)) =
      Set.univ.pi (fun s : Fin d ↦
        if s ∈ S then Set.Icc (gridPt (N s) (2 * lo s + 1)) (gridPt (N s) (2 * hi s + 1))
        else Set.Icc (a_box s) (b_box s)) := by
    congr 1; ext s
    generalize h : c s = v
    fin_cases v
    · have hs : s ∉ S := by simp [S, h]
      simp [partInterval, hs, a_box, b_box, h]
    · have hs : s ∈ S := by simp [S, h]
      simp [partInterval, hs, lo, hi, h]
    · have hs : s ∈ S := by simp [S, h]
      simp [partInterval, hs, lo, hi, h]
    · have hs : s ∉ S := by simp [S, h]
      simp [partInterval, hs, a_box, b_box, h]
  have hI_nn : ∀ s : Fin d, 0 ≤ ∫ t in Set.Icc (a_box s) (b_box s), |dirichletKernel (N s) t| :=
    fun s ↦ MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _
  have hI_le_2pi : ∀ s ∈ Sᶜ,
      ∫ t in Set.Icc (a_box s) (b_box s), |dirichletKernel (N s) t| ≤ 2 * Real.pi := fun s hs ↦ by
    have hNs := hN s
    have hnot : ¬ (c s = 1 ∨ c s = 2) := fun h ↦
      (Finset.mem_compl.mp hs) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩)
    have h03 : c s = 0 ∨ c s = 3 := by
      generalize h : c s = v at hnot ⊢
      fin_cases v <;> simp_all
    rcases h03 with h0 | h3
    · simp only [a_box, b_box, h0, ↓reduceIte]
      simpa using integral_abs_dirichletKernel_initial_le (N s) 0
    · have hne : c s ≠ 0 := by rw [h3]; decide
      simp only [a_box, b_box, hne, ↓reduceIte]
      refine (integral_abs_dirichletKernel_tail_le (N s) (by omega)).trans ?_
      exact div_le_self (by positivity)
        (by linarith [show (4 : ℝ) ≤ N s by exact_mod_cast (by omega : 4 ≤ N s)])
  have hprod_lo_le_one : ∀ α : Finset (Fin d),
      ∏ s ∈ S \ α, (1 / ((2 * lo s + 1 : ℕ) : ℝ)) ≤ 1 := fun α ↦ by
    simpa using Finset.prod_le_prod₀ (s := S \ α)
      (f := fun s ↦ (1 : ℝ) / ((2 * lo s + 1 : ℕ) : ℝ)) (g := fun _ ↦ (1 : ℝ))
      (fun _ _ ↦ by positivity) fun s _ ↦
        div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ 2 * lo s + 1)) (by positivity)
  have hcard_S : S.card ≤ d := by simpa using Finset.card_le_univ S
  have hcard_Sc : Sᶜ.card ≤ d := by simpa using Finset.card_le_univ Sᶜ
  have h3_le : (3 : ℝ) ^ S.card ≤ (3 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hcard_S
  have hpow_card : (S.powerset.card : ℝ) ≤ (2 : ℝ) ^ d := by
    rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) hcard_S
  rw [hbox_eq]
  by_cases htail : ∃ s₀ : Fin d, c s₀ = 3
  · rcases htail with ⟨s₀, hs₀⟩
    have hpair := abs_integral_box_paired_le N hN1 S lo hi hlo_hi a_box b_box hbox
      hg_meas (by linarith : 0 ≤ 2 * M) hg_bd (fun _ ↦ B_var)
      (fun _ _ ↦ hB_nn) hB_ge
      (fun α _ hα m a b hab y ↦
        variationFiniteSum_orthantShift_sub_harmonic_le hf_per hf_bv hM x ε L lo hα m a b hab y)
    have hs₀_Sc : s₀ ∈ Sᶜ := by simp [S, hs₀]
    have hI_s₀ : ∫ t in Set.Icc (a_box s₀) (b_box s₀), |dirichletKernel (N s₀) t| ≤
        2 * Real.pi / ((N s₀ : ℝ) + 1 / 2) := by
      have hne : c s₀ ≠ 0 := by rw [hs₀]; decide
      simp only [a_box, b_box, hne, ↓reduceIte]
      exact integral_abs_dirichletKernel_tail_le (N s₀) (by have := hN s₀; omega)
    have hprod_Sc :
        (∏ s ∈ Sᶜ, ∫ t in Set.Icc (a_box s) (b_box s), |dirichletKernel (N s) t|) ≤
          (2 * Real.pi) ^ d * ∑ s : Fin d, (1 / ((N s : ℝ) + 1 / 2)) := by
      rw [← Finset.mul_prod_erase Sᶜ _ hs₀_Sc]
      have hrest :
          (∏ s ∈ Sᶜ.erase s₀, ∫ t in Set.Icc (a_box s) (b_box s), |dirichletKernel (N s) t|) ≤
            (2 * Real.pi) ^ (Sᶜ.erase s₀).card := by
        calc _ ≤ ∏ _s ∈ Sᶜ.erase s₀, (2 * Real.pi) :=
              Finset.prod_le_prod₀ (fun s _ ↦ hI_nn s)
                (fun s hs ↦ hI_le_2pi s (Finset.mem_of_mem_erase hs))
          _ = (2 * Real.pi) ^ (Sᶜ.erase s₀).card := by simp
      have hmul :
          (∫ t in Set.Icc (a_box s₀) (b_box s₀), |dirichletKernel (N s₀) t|) *
              (∏ s ∈ Sᶜ.erase s₀, ∫ t in Set.Icc (a_box s) (b_box s), |dirichletKernel (N s) t|) ≤
            (2 * Real.pi / ((N s₀ : ℝ) + 1 / 2)) * (2 * Real.pi) ^ (Sᶜ.erase s₀).card :=
        mul_le_mul hI_s₀ hrest (Finset.prod_nonneg fun s _ ↦ hI_nn s) (by positivity)
      have hcard_eq : (Sᶜ.erase s₀).card + 1 = Sᶜ.card := Finset.card_erase_add_one hs₀_Sc
      have hpow_le : (2 * Real.pi) ^ Sᶜ.card ≤ (2 * Real.pi) ^ d :=
        pow_le_pow_right₀ h2pi_ge hcard_Sc
      calc _ ≤ (2 * Real.pi / ((N s₀ : ℝ) + 1 / 2)) * (2 * Real.pi) ^ (Sᶜ.erase s₀).card := hmul
        _ = (2 * Real.pi) ^ Sᶜ.card * (1 / ((N s₀ : ℝ) + 1 / 2)) := by
            rw [← hcard_eq, pow_succ]; ring
        _ ≤ (2 * Real.pi) ^ d * (1 / ((N s₀ : ℝ) + 1 / 2)) :=
            mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ ≤ (2 * Real.pi) ^ d * ∑ s : Fin d, (1 / ((N s : ℝ) + 1 / 2)) :=
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun s : Fin d ↦ 1 / ((N s : ℝ) + 1 / 2))
                (fun _ _ ↦ by positivity) (Finset.mem_univ s₀)) (by positivity)
    have hsum_pow :
        (∑ α ∈ S.powerset, (3 : ℝ) ^ S.card * B_var *
            ∏ s ∈ S \ α, (1 / ((2 * lo s + 1 : ℕ) : ℝ))) ≤
          (6 : ℝ) ^ d * B_var := by
      calc _ ≤ ∑ _α ∈ S.powerset, ((3 : ℝ) ^ d * B_var) := Finset.sum_le_sum fun α _ ↦ by
            have h1 : (3 : ℝ) ^ S.card * B_var * ∏ s ∈ S \ α, (1 / ((2 * lo s + 1 : ℕ) : ℝ)) ≤
                (3 : ℝ) ^ S.card * B_var * 1 :=
              mul_le_mul_of_nonneg_left (hprod_lo_le_one α) (by positivity)
            linarith [mul_le_mul_of_nonneg_right h3_le hB_nn]
        _ = (S.powerset.card : ℝ) * ((3 : ℝ) ^ d * B_var) := by simp
        _ ≤ (2 : ℝ) ^ d * ((3 : ℝ) ^ d * B_var) :=
            mul_le_mul_of_nonneg_right hpow_card (by positivity)
        _ = (6 : ℝ) ^ d * B_var := by
            rw [show (6 : ℝ) ^ d = (2 : ℝ) ^ d * (3 : ℝ) ^ d by
              rw [← mul_pow]; norm_num]; ring
    have hsum_nn : 0 ≤ ∑ α ∈ S.powerset, (3 : ℝ) ^ S.card * B_var *
        ∏ s ∈ S \ α, (1 / ((2 * lo s + 1 : ℕ) : ℝ)) :=
      Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (mul_nonneg (by positivity) hB_nn) (Finset.prod_nonneg fun _ _ ↦ by positivity)
    refine hpair.trans ?_
    calc _ ≤ ((2 * Real.pi) ^ d * ∑ s : Fin d, (1 / ((N s : ℝ) + 1 / 2))) *
            ((6 : ℝ) ^ d * B_var) :=
          mul_le_mul hprod_Sc hsum_pow hsum_nn (by positivity)
      _ = (2 * Real.pi) ^ d * (6 : ℝ) ^ d *
            (B_var * ∑ s : Fin d, (1 / ((N s : ℝ) + 1 / 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
            (by
              have hsh_nn : 0 ≤ (2 : ℝ) ^ d * shiftHarmonicSum d f J :=
                mul_nonneg (by positivity) (shiftHarmonicSum_nonneg d f J)
              have hdiv_nn : 0 ≤ B_var / ((2 * J + 1 : ℕ) : ℝ) :=
                div_nonneg hB_nn (by positivity)
              linarith)
            (by positivity)
  · push Not at htail
    have hex2 : ∃ s₀ : Fin d, c s₀ = 2 := by
      push Not at hc
      rcases hc with ⟨s₀, h0, h1⟩
      refine ⟨s₀, ?_⟩
      have h3 := htail s₀
      generalize h : c s₀ = v at h0 h1 h3 ⊢
      fin_cases v <;> simp_all
    rcases hex2 with ⟨s₀, hs₀⟩
    have hs₀_S : s₀ ∈ S := by simp [S, hs₀]
    have hlo_s₀ : lo s₀ = J := by
      have hne : c s₀ ≠ 1 := by rw [hs₀]; decide
      simp [lo, hne]
    let W : Finset (Fin d) → ℝ :=
      fun α ↦ if s₀ ∈ α then (2 : ℝ) ^ d * shiftHarmonicSum d f J else B_var
    have hW_nn : ∀ α ∈ S.powerset, 0 ≤ W α := fun α _ ↦ by
      dsimp only [W]; split_ifs
      · exact mul_nonneg (by positivity) (shiftHarmonicSum_nonneg d f J)
      · exact hB_nn
    have hW_empty : 2 * M ≤ W ∅ := by simp [W, hB_ge]
    have hpair := abs_integral_box_paired_le N hN1 S lo hi hlo_hi a_box b_box hbox
      hg_meas (by linarith : 0 ≤ 2 * M) hg_bd W hW_nn hW_empty
      (fun α _ hα m a b hab y ↦ by
        dsimp only [W]; split_ifs with hs₀α
        · exact variationFiniteSum_orthantShift_sub_shifted_le hf_per hf_bv x ε L J lo
            hlo_s₀ hα hs₀α m a b hab y
        · exact variationFiniteSum_orthantShift_sub_harmonic_le hf_per hf_bv hM x ε L lo
            hα m a b hab y)
    have hprod_Sc :
        (∏ s ∈ Sᶜ, ∫ t in Set.Icc (a_box s) (b_box s), |dirichletKernel (N s) t|) ≤
          (2 * Real.pi) ^ d := by
      calc _ ≤ ∏ _s ∈ Sᶜ, (2 * Real.pi) :=
            Finset.prod_le_prod₀ (fun s _ ↦ hI_nn s) (fun s hs ↦ hI_le_2pi s hs)
        _ = (2 * Real.pi) ^ Sᶜ.card := by simp
        _ ≤ (2 * Real.pi) ^ d := pow_le_pow_right₀ h2pi_ge hcard_Sc
    let E : ℝ := (2 : ℝ) ^ d * shiftHarmonicSum d f J + B_var / ((2 * J + 1 : ℕ) : ℝ)
    have hE_nn : 0 ≤ E := add_nonneg
      (mul_nonneg (by positivity) (shiftHarmonicSum_nonneg d f J))
      (div_nonneg hB_nn (by positivity))
    have hterm_le : ∀ α ∈ S.powerset,
        (3 : ℝ) ^ S.card * W α * ∏ s ∈ S \ α, (1 / ((2 * lo s + 1 : ℕ) : ℝ)) ≤
          (3 : ℝ) ^ d * E := fun α hα ↦ by
      dsimp only [W]
      split_ifs with hs₀α
      · have h1 : (3 : ℝ) ^ S.card * ((2 : ℝ) ^ d * shiftHarmonicSum d f J) *
              ∏ s ∈ S \ α, (1 / ((2 * lo s + 1 : ℕ) : ℝ)) ≤
            (3 : ℝ) ^ S.card * ((2 : ℝ) ^ d * shiftHarmonicSum d f J) * 1 :=
          mul_le_mul_of_nonneg_left (hprod_lo_le_one α)
            (mul_nonneg (by positivity)
              (mul_nonneg (by positivity) (shiftHarmonicSum_nonneg d f J)))
        have h2 : (3 : ℝ) ^ S.card * ((2 : ℝ) ^ d * shiftHarmonicSum d f J) ≤
            (3 : ℝ) ^ d * ((2 : ℝ) ^ d * shiftHarmonicSum d f J) :=
          mul_le_mul_of_nonneg_right h3_le
            (mul_nonneg (by positivity) (shiftHarmonicSum_nonneg d f J))
        have h3 : (3 : ℝ) ^ d * ((2 : ℝ) ^ d * shiftHarmonicSum d f J) ≤ (3 : ℝ) ^ d * E :=
          mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (div_nonneg hB_nn (by positivity))) (by positivity)
        linarith
      · have hs₀_diff : s₀ ∈ S \ α := Finset.mem_sdiff.mpr ⟨hs₀_S, hs₀α⟩
        have hprod_le : ∏ s ∈ S \ α, (1 / ((2 * lo s + 1 : ℕ) : ℝ)) ≤
            1 / ((2 * J + 1 : ℕ) : ℝ) := by
          rw [← Finset.mul_prod_erase (S \ α) _ hs₀_diff, hlo_s₀]
          have hrest_le : ∏ s ∈ (S \ α).erase s₀, (1 / ((2 * lo s + 1 : ℕ) : ℝ)) ≤ 1 := by
            simpa using Finset.prod_le_prod₀ (s := (S \ α).erase s₀)
              (f := fun s ↦ (1 : ℝ) / ((2 * lo s + 1 : ℕ) : ℝ)) (g := fun _ ↦ (1 : ℝ))
              (fun _ _ ↦ by positivity) fun s _ ↦
                div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ 2 * lo s + 1)) (by positivity)
          simpa using mul_le_mul_of_nonneg_left hrest_le
            (by positivity : (0 : ℝ) ≤ 1 / ((2 * J + 1 : ℕ) : ℝ))
        have h1 : (3 : ℝ) ^ S.card * B_var * ∏ s ∈ S \ α, (1 / ((2 * lo s + 1 : ℕ) : ℝ)) ≤
            (3 : ℝ) ^ S.card * B_var * (1 / ((2 * J + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_le (mul_nonneg (by positivity) hB_nn)
        have h2 : (3 : ℝ) ^ S.card * (B_var / ((2 * J + 1 : ℕ) : ℝ)) ≤
            (3 : ℝ) ^ d * (B_var / ((2 * J + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right h3_le (div_nonneg hB_nn (by positivity))
        have h3 : (3 : ℝ) ^ d * (B_var / ((2 * J + 1 : ℕ) : ℝ)) ≤ (3 : ℝ) ^ d * E :=
          mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left
              (mul_nonneg (by positivity) (shiftHarmonicSum_nonneg d f J))) (by positivity)
        have hrew : (3 : ℝ) ^ S.card * B_var * (1 / ((2 * J + 1 : ℕ) : ℝ)) =
            (3 : ℝ) ^ S.card * (B_var / ((2 * J + 1 : ℕ) : ℝ)) := by ring
        linarith
    have hsum_pow :
        (∑ α ∈ S.powerset, (3 : ℝ) ^ S.card * W α *
            ∏ s ∈ S \ α, (1 / ((2 * lo s + 1 : ℕ) : ℝ))) ≤
          (6 : ℝ) ^ d * E := by
      calc _ ≤ ∑ _α ∈ S.powerset, ((3 : ℝ) ^ d * E) := Finset.sum_le_sum hterm_le
        _ = (S.powerset.card : ℝ) * ((3 : ℝ) ^ d * E) := by simp
        _ ≤ (2 : ℝ) ^ d * ((3 : ℝ) ^ d * E) :=
            mul_le_mul_of_nonneg_right hpow_card (by positivity)
        _ = (6 : ℝ) ^ d * E := by
            rw [show (6 : ℝ) ^ d = (2 : ℝ) ^ d * (3 : ℝ) ^ d by
              rw [← mul_pow]; norm_num]; ring
    have hsum_nn : 0 ≤ ∑ α ∈ S.powerset, (3 : ℝ) ^ S.card * W α *
        ∏ s ∈ S \ α, (1 / ((2 * lo s + 1 : ℕ) : ℝ)) :=
      Finset.sum_nonneg fun α hα ↦
        mul_nonneg (mul_nonneg (by positivity) (hW_nn α hα))
          (Finset.prod_nonneg fun _ _ ↦ by positivity)
    refine hpair.trans ?_
    calc _ ≤ (2 * Real.pi) ^ d * ((6 : ℝ) ^ d * E) :=
          mul_le_mul hprod_Sc hsum_pow hsum_nn (by positivity)
      _ = (2 * Real.pi) ^ d * (6 : ℝ) ^ d * E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
            (by
              dsimp only [E]
              have htail_nn : 0 ≤ B_var * ∑ s : Fin d, (1 / ((N s : ℝ) + 1 / 2)) :=
                mul_nonneg hB_nn (Finset.sum_nonneg fun _ _ ↦ by positivity)
              linarith)
            (by positivity)

/-- Master quantitative orthant integral estimate via the $4^d$ Bakhvalov box decomposition on
$[0, \pi]^d$, controlled by local oscillation near the origin, total harmonic variation, shifted
harmonic variation at shift $J + 1$, and the tail parameters $N_s$. -/
theorem bakhvalov_orthant_integral_bound {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f) (hf_per : IsCoordPeriodic f)
    (hf_bv : f ∈ BVH d)
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ z : Fin d → ℝ, |f z| ≤ M)
    (x : Fin d → ℝ) (ε : Fin d → Bool) {L : ℝ} (hL : |L| ≤ M)
    (J : ℕ) (N : Fin d → ℕ) (hN : ∀ s : Fin d, 2 * J + 4 ≤ N s)
    {η : ℝ} (hη : 0 ≤ η)
    (hsmall : ∀ t : Fin d → ℝ,
      (∀ s : Fin d, 0 < t s ∧ t s < gridPt (N s) (2 * J + 1)) →
      |f (orthantShift x t ε) - L| ≤ η) :
    let B_var : ℝ := 2 * M + (2 : ℝ) ^ d * (totalVariation (fun _ ↦ harmonicSeq) f).toReal
    |∫ t in piCube d,
      (f (orthantShift x t ε) - L) * ∏ s : Fin d, dirichletKernel (N s) (t s)| ≤
      η * (2 * Real.pi * ((2 * J + 1 : ℕ) : ℝ)) ^ d +
      (4 : ℝ) ^ d * (2 * Real.pi) ^ d * (6 : ℝ) ^ d *
        (B_var * (∑ s : Fin d, (1 / ((N s : ℝ) + 1 / 2))) +
         (2 : ℝ) ^ d * shiftHarmonicSum d f J +
         B_var / ((2 * J + 1 : ℕ) : ℝ)) := by
  intro B_var
  let F : (Fin d → ℝ) → ℝ :=
    fun t ↦ (f (orthantShift x t ε) - L) * ∏ s : Fin d, dirichletKernel (N s) (t s)
  have hD_meas : Measurable (fun t : Fin d → ℝ ↦ ∏ s : Fin d, dirichletKernel (N s) (t s)) :=
    Finset.measurable_prod _ fun s _ ↦
      (continuous_dirichletKernel (N s)).measurable.comp (measurable_pi_apply s)
  have hF_meas : Measurable F :=
    ((hf_meas.comp (measurable_orthantShift x ε)).sub measurable_const).mul hD_meas
  have hD_bd : ∀ t : Fin d → ℝ, |∏ s : Fin d, dirichletKernel (N s) (t s)| ≤
      ∏ s : Fin d, ((N s : ℝ) + 1) := fun t ↦ by
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s _ ↦ abs_dirichletKernel_le (N s) (t s)
  have hF_bd : ∀ t : Fin d → ℝ, |F t| ≤ (2 * M) * ∏ s : Fin d, ((N s : ℝ) + 1) := fun t ↦ by
    dsimp only [F]; rw [abs_mul]
    have hg : |f (orthantShift x t ε) - L| ≤ 2 * M := by
      calc _ ≤ |f (orthantShift x t ε)| + |L| := abs_sub _ _
        _ ≤ M + M := add_le_add (hf_bd _) hL
        _ = 2 * M := by ring
    exact mul_le_mul hg (hD_bd t) (abs_nonneg _) (by linarith)
  have hpart_meas : ∀ (s : Fin d) (c : Fin 4), MeasurableSet (partInterval (N s) J c) :=
    fun s c ↦ by fin_cases c <;> exact measurableSet_Icc
  have hpart_fin : ∀ (s : Fin d) (c : Fin 4), volume (partInterval (N s) J c) < ⊤ :=
    fun s c ↦ by fin_cases c <;> simp only [partInterval, Real.volume_Icc, ENNReal.ofReal_lt_top]
  have hbox_int : ∀ c : Fin d → Fin 4,
      IntegrableOn F (Set.univ.pi (fun s ↦ partInterval (N s) J (c s))) := fun c ↦
    integrableOn_pi_of_bounded (fun s ↦ hpart_meas s (c s)) (fun s ↦ hpart_fin s (c s))
      hF_meas (fun t _ ↦ hF_bd t)
  have : ∀ (s : Fin d) (c : Fin 4),
      IsFiniteMeasure ((volume : Measure ℝ).restrict (partInterval (N s) J c)) := fun s c ↦
    ⟨by rw [Measure.restrict_apply_univ]; exact hpart_fin s c⟩
  have hdecomp : ∫ t in piCube d, F t =
      ∑ c : Fin d → Fin 4,
        ∫ t in Set.univ.pi (fun s : Fin d ↦ partInterval (N s) J (c s)), F t := by
    rw [piCube_def, restrict_univ_pi_eq_measure_pi]
    have hμ : (fun s : Fin d ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) Real.pi)) =
        fun s : Fin d ↦ ∑ c : Fin 4, (volume : Measure ℝ).restrict (partInterval (N s) J c) :=
      funext fun s ↦ restrict_Icc_zero_pi_eq_sum_partInterval (hN s)
    rw [hμ, measure_pi_finset_sum]
    have hF_pi : ∀ c ∈ (Finset.univ : Finset (Fin d → Fin 4)),
        Integrable F (Measure.pi (fun s : Fin d ↦
          (volume : Measure ℝ).restrict (partInterval (N s) J (c s)))) := fun c _ ↦ by
      rw [← restrict_univ_pi_eq_measure_pi]; exact hbox_int c
    rw [integral_finset_sum_measure_aux Finset.univ _ hF_pi]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [← restrict_univ_pi_eq_measure_pi]
  let cornerSet : Finset (Fin d → Fin 4) :=
    Finset.univ.filter (fun c : Fin d → Fin 4 ↦ ∀ s : Fin d, c s = 0 ∨ c s = 1)
  have hcorner_eq :
      (∑ c ∈ cornerSet,
        ∫ t in Set.univ.pi (fun s : Fin d ↦ partInterval (N s) J (c s)), F t) =
      ∫ t in Set.univ.pi (fun s : Fin d ↦ Set.Ioo (0 : ℝ) (gridPt (N s) (2 * J + 1))), F t := by
    let e : (Fin d → Fin 2) → (Fin d → Fin 4) := fun b s ↦ if b s = 0 then 0 else 1
    have he_inj : Function.Injective e := fun b₁ b₂ h ↦ funext fun s ↦ by
      have hs := congrFun h s; dsimp only [e] at hs
      generalize hb₁ : b₁ s = v₁ at hs ⊢
      generalize hb₂ : b₂ s = v₂ at hs ⊢
      fin_cases v₁ <;> fin_cases v₂ <;> simp_all
    have hcorner_img : cornerSet = Finset.univ.image e := by
      ext c; simp only [cornerSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hc ↦ ⟨fun s ↦ if c s = 0 then 0 else 1, funext fun s ↦ ?_⟩, ?_⟩
      · rcases hc s with h0 | h1
        · simp [e, h0]
        · simp [e, h1]
      · rintro ⟨b, rfl⟩ s; dsimp only [e]; split_ifs <;> simp
    have hIoo_eq :
        (volume : Measure (Fin d → ℝ)).restrict
            (Set.univ.pi (fun s : Fin d ↦ Set.Ioo (0 : ℝ) (gridPt (N s) (2 * J + 1)))) =
          (volume : Measure (Fin d → ℝ)).restrict
            (Set.univ.pi (fun s : Fin d ↦ Set.Icc (0 : ℝ) (gridPt (N s) (2 * J + 1)))) := by
      rw [restrict_univ_pi_eq_measure_pi, restrict_univ_pi_eq_measure_pi]
      congr 1; funext s; exact Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc
    rw [hIoo_eq, restrict_univ_pi_eq_measure_pi]
    have hμ2 : (fun s : Fin d ↦
          (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) (gridPt (N s) (2 * J + 1)))) =
        fun s : Fin d ↦ ∑ b : Fin 2,
          (volume : Measure ℝ).restrict (partInterval (N s) J (if b = 0 then 0 else 1)) :=
      funext fun s ↦ restrict_Icc_corner_eq_sum_partInterval
    rw [hμ2, measure_pi_finset_sum]
    have hF_pi2 : ∀ b ∈ (Finset.univ : Finset (Fin d → Fin 2)),
        Integrable F (Measure.pi (fun s : Fin d ↦
          (volume : Measure ℝ).restrict (partInterval (N s) J (e b s)))) := fun b _ ↦ by
      rw [← restrict_univ_pi_eq_measure_pi]; exact hbox_int (e b)
    rw [integral_finset_sum_measure_aux Finset.univ _ hF_pi2, hcorner_img,
      Finset.sum_image (fun _ _ _ _ h ↦ he_inj h)]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [← restrict_univ_pi_eq_measure_pi]
  have hcorner_bd :
      |∑ c ∈ cornerSet,
        ∫ t in Set.univ.pi (fun s : Fin d ↦ partInterval (N s) J (c s)), F t| ≤
      η * (2 * Real.pi * ((2 * J + 1 : ℕ) : ℝ)) ^ d := by
    rw [hcorner_eq]
    let I_oo : Fin d → Set ℝ := fun s ↦ Set.Ioo (0 : ℝ) (gridPt (N s) (2 * J + 1))
    let I_cc : Fin d → Set ℝ := fun s ↦ Set.Icc (0 : ℝ) (gridPt (N s) (2 * J + 1))
    have hIoo_meas : ∀ s, MeasurableSet (I_oo s) := fun _ ↦ measurableSet_Ioo
    have hIoo_fin : ∀ s, volume (I_oo s) < ⊤ := fun _ ↦ by
      simp only [I_oo, Real.volume_Ioo, ENNReal.ofReal_lt_top]
    have hF_abs_int : IntegrableOn (fun t ↦ |F t|) (Set.univ.pi I_oo) :=
      integrableOn_pi_of_bounded hIoo_meas hIoo_fin (continuous_abs.measurable.comp hF_meas)
        fun t _ ↦ by rw [abs_abs]; exact hF_bd t
    have hRHS_int : IntegrableOn
        (fun t : Fin d → ℝ ↦ η * ∏ s : Fin d, |dirichletKernel (N s) (t s)|)
        (Set.univ.pi I_oo) :=
      integrableOn_pi_of_bounded hIoo_meas hIoo_fin
        (measurable_const.mul (Finset.measurable_prod _ fun s _ ↦
          (continuous_abs.comp (continuous_dirichletKernel (N s))).measurable.comp
            (measurable_pi_apply s)))
        (C := η * ∏ s : Fin d, ((N s : ℝ) + 1)) fun t _ ↦ by
          rw [abs_of_nonneg (mul_nonneg hη (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _))]
          exact mul_le_mul_of_nonneg_left (by simpa [Finset.abs_prod] using hD_bd t) hη
    have hpt : ∀ t ∈ Set.univ.pi I_oo, |F t| ≤ η * ∏ s : Fin d, |dirichletKernel (N s) (t s)| :=
      fun t ht ↦ by
        dsimp only [F]; rw [abs_mul, Finset.abs_prod]
        exact mul_le_mul_of_nonneg_right
          (hsmall t fun s ↦ by simpa only [I_oo, Set.mem_Ioo] using ht s trivial)
          (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    have hIoo_eq : (volume : Measure (Fin d → ℝ)).restrict (Set.univ.pi I_oo) =
        Measure.pi (fun s : Fin d ↦ (volume : Measure ℝ).restrict (I_cc s)) := by
      rw [restrict_univ_pi_eq_measure_pi]
      congr 1; funext s; exact Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc
    calc |∫ t in Set.univ.pi I_oo, F t|
        ≤ ∫ t in Set.univ.pi I_oo, |F t| := MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.univ.pi I_oo, η * ∏ s : Fin d, |dirichletKernel (N s) (t s)| :=
          MeasureTheory.setIntegral_mono_on hF_abs_int hRHS_int
            (MeasurableSet.univ_pi hIoo_meas) hpt
      _ = η * ∫ t in Set.univ.pi I_oo, ∏ s : Fin d, |dirichletKernel (N s) (t s)| :=
          MeasureTheory.integral_const_mul η _
      _ = η * ∏ s : Fin d, ∫ u in I_cc s, |dirichletKernel (N s) u| := by
          rw [hIoo_eq, MeasureTheory.integral_fintype_prod_eq_prod
            (fun s u ↦ |dirichletKernel (N s) u|)]
      _ ≤ η * ∏ _s : Fin d, (2 * Real.pi * ((2 * J + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀
              (fun s _ ↦ MeasureTheory.setIntegral_nonneg measurableSet_Icc
                fun _ _ ↦ abs_nonneg _)
              (fun s _ ↦ integral_abs_dirichletKernel_initial_le (N s) J))
            hη
      _ = η * (2 * Real.pi * ((2 * J + 1 : ℕ) : ℝ)) ^ d := by simp
  let R : ℝ :=
    (2 * Real.pi) ^ d * (6 : ℝ) ^ d *
      (B_var * (∑ s : Fin d, (1 / ((N s : ℝ) + 1 / 2))) +
       (2 : ℝ) ^ d * shiftHarmonicSum d f J +
       B_var / ((2 * J + 1 : ℕ) : ℝ))
  have hB_nn : 0 ≤ B_var :=
    add_nonneg (by linarith) (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
  have hR_nn : 0 ≤ R :=
    mul_nonneg (by positivity) <| add_nonneg
      (add_nonneg (mul_nonneg hB_nn (Finset.sum_nonneg fun _ _ ↦ by positivity))
        (mul_nonneg (by positivity) (shiftHarmonicSum_nonneg d f J)))
      (div_nonneg hB_nn (by positivity))
  have hnoncorner_bd :
      |∑ c ∈ cornerSetᶜ,
        ∫ t in Set.univ.pi (fun s : Fin d ↦ partInterval (N s) J (c s)), F t| ≤
      (4 : ℝ) ^ d * R := by
    calc |∑ c ∈ cornerSetᶜ,
            ∫ t in Set.univ.pi (fun s : Fin d ↦ partInterval (N s) J (c s)), F t|
        ≤ ∑ c ∈ cornerSetᶜ,
            |∫ t in Set.univ.pi (fun s : Fin d ↦ partInterval (N s) J (c s)), F t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c ∈ cornerSetᶜ, R := Finset.sum_le_sum fun c hc ↦
          noncorner_box_bound hf_meas hf_per hf_bv hM hf_bd x ε hL J N hN c
            (by simpa [cornerSet] using hc)
      _ = (cornerSetᶜ.card : ℝ) * R := by simp
      _ ≤ (4 : ℝ) ^ d * R := mul_le_mul_of_nonneg_right (by
          have hcard : cornerSetᶜ.card ≤ (Finset.univ : Finset (Fin d → Fin 4)).card :=
            Finset.card_le_univ _
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
          exact_mod_cast hcard) hR_nn
  change |∫ t in piCube d, F t| ≤ _
  rw [hdecomp, ← Finset.sum_add_sum_compl cornerSet]
  calc _ ≤ |∑ c ∈ cornerSet,
              ∫ t in Set.univ.pi (fun s : Fin d ↦ partInterval (N s) J (c s)), F t| +
            |∑ c ∈ cornerSetᶜ,
              ∫ t in Set.univ.pi (fun s : Fin d ↦ partInterval (N s) J (c s)), F t| :=
        abs_add_le _ _
    _ ≤ η * (2 * Real.pi * ((2 * J + 1 : ℕ) : ℝ)) ^ d + (4 : ℝ) ^ d * R :=
        add_le_add hcorner_bd hnoncorner_bd
    _ = _ := by dsimp only [R]; ring

/-! ## Part 4: Pointwise and Compact-Uniform Convergence for `torusClass (CVH d)` -/

private theorem exists_params_of_mem_cvH {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : f ∈ torusClass (CVH d))
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ z : Fin d → ℝ, |f z| ≤ M)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (δ : Fin d → ℝ), (∀ s, 0 < δ s) →
        ∃ N₀ : Fin d → ℕ, ∀ (N : Fin d → ℕ), (∀ s, N₀ s ≤ N s) →
          ∀ (x : Fin d → ℝ) (ε : Fin d → Bool) (L : ℝ),
            |L| ≤ M →
            (∀ t : Fin d → ℝ, (∀ s : Fin d, 0 < t s ∧ t s < δ s) →
              |f (orthantShift x t ε) - L| ≤ η) →
            |∫ t in piCube d,
              (f (orthantShift x t ε) - L) * ∏ s : Fin d, dirichletKernel (N s) (t s)| < ε₀ := by
  have hf_cv : f ∈ CVH d := (mem_torusClass_iff.mp hf).1
  have hf_bv : f ∈ BVH d := cvH_subset_bvH d hf_cv
  have hf_meas : Measurable f := (isTorusFunction_iff.mp (mem_torusClass_iff.mp hf).2).1
  have hf_per : IsCoordPeriodic f := (isTorusFunction_iff.mp (mem_torusClass_iff.mp hf).2).2
  let B_var : ℝ := 2 * M + (2 : ℝ) ^ d * (totalVariation (fun _ ↦ harmonicSeq) f).toReal
  have hB_nn : 0 ≤ B_var :=
    add_nonneg (by linarith) (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
  let C₀ : ℝ := (4 : ℝ) ^ d * (2 * Real.pi) ^ d * (6 : ℝ) ^ d
  have hC₀_pos : 0 < C₀ := by positivity
  have hsh_lim := tendsto_shiftHarmonicSum_of_mem_cvH hf_cv
  have hsh_ev : ∀ᶠ J : ℕ in atTop,
      C₀ * ((2 : ℝ) ^ d * shiftHarmonicSum d f J) < ε₀ / 4 := by
    have hmul : Tendsto (fun J : ℕ ↦ C₀ * ((2 : ℝ) ^ d * shiftHarmonicSum d f J))
        atTop (𝓝 0) := by
      simpa using (hsh_lim.const_mul ((2 : ℝ) ^ d)).const_mul C₀
    exact (Metric.tendsto_nhds.mp hmul (ε₀ / 4) (by linarith)).mono fun J hJ ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (mul_nonneg hC₀_pos.le (mul_nonneg (by positivity) (shiftHarmonicSum_nonneg d f J)))] at hJ
      exact hJ
  have hJ_ev : ∀ᶠ J : ℕ in atTop, C₀ * (B_var / ((2 * J + 1 : ℕ) : ℝ)) < ε₀ / 4 := by
    have hdiv : Tendsto (fun J : ℕ ↦ C₀ * (B_var / ((2 * J + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have hden : Tendsto (fun J : ℕ ↦ ((2 * J + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp
          (Filter.tendsto_atTop_mono (fun J ↦ (by omega : J ≤ 2 * J + 1)) tendsto_id)
      simpa using (tendsto_const_nhds.div_atTop hden).const_mul C₀
    exact (Metric.tendsto_nhds.mp hdiv (ε₀ / 4) (by linarith)).mono fun J hJ ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hJ
      exact hJ
  rcases (hsh_ev.and hJ_ev).exists with ⟨J, hJ_sh, hJ_div⟩
  let K_J : ℝ := (2 * Real.pi * ((2 * J + 1 : ℕ) : ℝ)) ^ d
  have hKJ_pos : 0 < K_J := by positivity
  let η : ℝ := ε₀ / (4 * K_J)
  have hη_pos : 0 < η := by positivity
  refine ⟨η, hη_pos, fun δ hδ ↦ ?_⟩
  have hN₀_ex : ∀ s : Fin d, ∃ n₀ : ℕ,
      2 * J + 4 ≤ n₀ ∧
      gridPt n₀ (2 * J + 1) ≤ δ s ∧
      C₀ * B_var * (1 / ((n₀ : ℝ) + 1 / 2)) < ε₀ / (4 * ((d : ℝ) + 1)) := fun s ↦ by
    have hgrid_lim : Tendsto (fun n : ℕ ↦ gridPt n (2 * J + 1)) atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1 / 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [gridPt_def, mul_div_assoc'] using
        (tendsto_const_nhds (x := ((2 * J + 1 : ℕ) : ℝ) * Real.pi)).div_atTop hden
    have h1 : ∀ᶠ n : ℕ in atTop, 2 * J + 4 ≤ n := Filter.eventually_ge_atTop (2 * J + 4)
    have h2 : ∀ᶠ n : ℕ in atTop, gridPt n (2 * J + 1) ≤ δ s :=
      (Metric.tendsto_nhds.mp hgrid_lim (δ s) (hδ s)).mono fun n hn ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by rw [gridPt_def]; positivity)] at hn
        exact hn.le
    have h3 : ∀ᶠ n : ℕ in atTop,
        C₀ * B_var * (1 / ((n : ℝ) + 1 / 2)) < ε₀ / (4 * ((d : ℝ) + 1)) := by
      have hlim : Tendsto (fun n : ℕ ↦ C₀ * B_var * (1 / ((n : ℝ) + 1 / 2))) atTop (𝓝 0) := by
        have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1 / 2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa using (tendsto_const_nhds (x := (1 : ℝ)).div_atTop hden).const_mul (C₀ * B_var)
      exact (Metric.tendsto_nhds.mp hlim (ε₀ / (4 * ((d : ℝ) + 1))) (by positivity)).mono
        fun n hn ↦ by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
          exact hn
    rcases (h1.and (h2.and h3)).exists with ⟨n₀, hn1, hn2, hn3⟩
    exact ⟨n₀, hn1, hn2, hn3⟩
  choose N₀ hN₀_ge hN₀_grid hN₀_tail using hN₀_ex
  refine ⟨N₀, fun N hN x ε L hL hsmall ↦ ?_⟩
  have hN_ge : ∀ s, 2 * J + 4 ≤ N s := fun s ↦ (hN₀_ge s).trans (hN s)
  have hgrid_le : ∀ s, gridPt (N s) (2 * J + 1) ≤ δ s := fun s ↦ by
    have hmono : gridPt (N s) (2 * J + 1) ≤ gridPt (N₀ s) (2 * J + 1) := by
      rw [gridPt_def, gridPt_def]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
          (by linarith [show (N₀ s : ℝ) ≤ N s from Nat.cast_le.mpr (hN s)]))
        (by positivity)
    exact hmono.trans (hN₀_grid s)
  have hbd := bakhvalov_orthant_integral_bound hf_meas hf_per hf_bv hM hf_bd x ε hL J N hN_ge
    hη_pos.le (fun t ht ↦ hsmall t fun s ↦ ⟨(ht s).1, (ht s).2.trans_le (hgrid_le s)⟩)
  have hη_term : η * K_J = ε₀ / 4 := by
    dsimp only [η]; field_simp [hKJ_pos.ne']
  have htail_term :
      C₀ * (B_var * ∑ s : Fin d, (1 / ((N s : ℝ) + 1 / 2))) < ε₀ / 4 := by
    have hle_sum : C₀ * (B_var * ∑ s : Fin d, (1 / ((N s : ℝ) + 1 / 2))) ≤
        ∑ _s : Fin d, (ε₀ / (4 * ((d : ℝ) + 1))) := by
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      have hinv : (1 : ℝ) / ((N s : ℝ) + 1 / 2) ≤ 1 / ((N₀ s : ℝ) + 1 / 2) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by linarith [show (N₀ s : ℝ) ≤ N s from Nat.cast_le.mpr (hN s)])
      exact (mul_le_mul_of_nonneg_left hinv (by positivity)).trans (hN₀_tail s).le
    have hsum_lt : (∑ _s : Fin d, (ε₀ / (4 * ((d : ℝ) + 1)))) < ε₀ / 4 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      rw [show (d : ℝ) * (ε₀ / (4 * ((d : ℝ) + 1))) = (ε₀ / 4) * ((d : ℝ) / ((d : ℝ) + 1))
        by field_simp [hd1.ne']]
      have hfrac : (d : ℝ) / ((d : ℝ) + 1) < 1 := (div_lt_one hd1).mpr (by linarith)
      nlinarith
    exact hle_sum.trans_lt hsum_lt
  have hexp :
      η * (2 * Real.pi * ((2 * J + 1 : ℕ) : ℝ)) ^ d +
        (4 : ℝ) ^ d * (2 * Real.pi) ^ d * (6 : ℝ) ^ d *
          (B_var * (∑ s : Fin d, (1 / ((N s : ℝ) + 1 / 2))) +
           (2 : ℝ) ^ d * shiftHarmonicSum d f J +
           B_var / ((2 * J + 1 : ℕ) : ℝ)) =
      η * K_J + C₀ * (B_var * ∑ s : Fin d, (1 / ((N s : ℝ) + 1 / 2))) +
        C₀ * ((2 : ℝ) ^ d * shiftHarmonicSum d f J) +
        C₀ * (B_var / ((2 * J + 1 : ℕ) : ℝ)) := by
    dsimp only [K_J, C₀]; ring
  calc |∫ t in piCube d,
          (f (orthantShift x t ε) - L) * ∏ s : Fin d, dirichletKernel (N s) (t s)|
      ≤ _ := hbd
    _ = η * K_J + C₀ * (B_var * ∑ s : Fin d, (1 / ((N s : ℝ) + 1 / 2))) +
          C₀ * ((2 : ℝ) ^ d * shiftHarmonicSum d f J) +
          C₀ * (B_var / ((2 * J + 1 : ℕ) : ℝ)) := hexp
    _ < ε₀ := by linarith

/-- Pointwise Pringsheim convergence to $0$ of the orthant remainder integral for any function in
`torusClass (CVH d)` admitting an orthant limit $L$ at $x$. -/
theorem tendsto_integral_orthant_sub_of_mem_cvH {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : f ∈ torusClass (CVH d))
    (x : Fin d → ℝ) (ε : Fin d → Bool) {L : ℝ}
    (hL : Tendsto (fun t : Fin d → ℝ ↦ f (orthantShift x t ε))
      (Filter.pi fun _ : Fin d ↦ 𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Tendsto (fun N : Fin d → ℕ ↦
      ∫ t in piCube d, (f (orthantShift x t ε) - L) * ∏ s : Fin d, dirichletKernel (N s) (t s))
      (Filter.pi fun _ : Fin d ↦ atTop) (𝓝 0) := by
  have hf_bv : f ∈ torusClass (BVH d) :=
    mem_torusClass_iff.mpr ⟨cvH_subset_bvH d (mem_torusClass_iff.mp hf).1,
      (mem_torusClass_iff.mp hf).2⟩
  rcases exists_bound_of_mem_torusClass_bvH hf_bv with ⟨M, hM, hf_bd⟩
  have hL_bd : |L| ≤ M := by
    have : ∀ _ : Fin d, (𝓝[>] (0 : ℝ)).NeBot := fun _ ↦ nhdsWithin_Ioi_neBot le_rfl
    exact le_of_tendsto hL.abs (Filter.Eventually.of_forall fun t ↦ hf_bd (orthantShift x t ε))
  rw [Metric.tendsto_nhds]
  intro ε₀ hε₀
  rcases exists_params_of_mem_cvH hf hM hf_bd hε₀ with ⟨η, hη_pos, hparam⟩
  have hmem : {t : Fin d → ℝ | |f (orthantShift x t ε) - L| < η} ∈
      Filter.pi fun _ : Fin d ↦ 𝓝[>] (0 : ℝ) := by
    have hev : ∀ᶠ t : Fin d → ℝ in Filter.pi fun _ : Fin d ↦ 𝓝[>] (0 : ℝ),
        |f (orthantShift x t ε) - L| < η := by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hL η hη_pos
    exact hev
  rcases Filter.mem_pi'.mp hmem with ⟨I, S, hS_nhds, hS_sub⟩
  have hδ_ex : ∀ s : Fin d, ∃ δs : ℝ, 0 < δs ∧ Set.Ioo (0 : ℝ) δs ⊆ S s := fun s ↦ by
    rcases Metric.mem_nhdsWithin_iff.mp (hS_nhds s) with ⟨r, hr, hball⟩
    refine ⟨r, hr, fun u ⟨hu0, hur⟩ ↦ hball ⟨?_, hu0⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu0]
    exact hur
  choose δ hδ_pos hδ_sub using hδ_ex
  rcases hparam δ hδ_pos with ⟨N₀, hN₀⟩
  have hmem_pi : Set.univ.pi (fun s : Fin d ↦ Set.Ici (N₀ s)) ∈
      Filter.pi fun _ : Fin d ↦ atTop :=
    Filter.mem_pi'.mpr ⟨Finset.univ, fun s ↦ Set.Ici (N₀ s),
      fun s ↦ Filter.Ici_mem_atTop (N₀ s), by simp⟩
  filter_upwards [hmem_pi] with N hN
  rw [Real.dist_eq, sub_zero]
  refine hN₀ N (fun s ↦ hN s trivial) x ε L hL_bd fun t ht ↦ ?_
  have htS : t ∈ (↑I : Set (Fin d)).pi S := fun s _ ↦ hδ_sub s ⟨(ht s).1, (ht s).2⟩
  exact (hS_sub htS).le

/-- Compact-uniform Pringsheim convergence to $0$ of the orthant remainder integral for any
function in `torusClass (CVH d)` that is continuous on a neighborhood of a compact set $K$. -/
theorem tendstoUniformlyOn_integral_orthant_sub_of_mem_cvH {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : f ∈ torusClass (CVH d))
    {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hU : ∃ U ∈ 𝓝ˢ K, ContinuousOn f U) (ε : Fin d → Bool) :
    TendstoUniformlyOn
      (fun N : Fin d → ℕ ↦ fun x : Fin d → ℝ ↦
        ∫ t in piCube d,
          (f (orthantShift x t ε) - f x) * ∏ s : Fin d, dirichletKernel (N s) (t s))
      (fun _ ↦ 0) (Filter.pi fun _ : Fin d ↦ atTop) K := by
  have hf_bv : f ∈ torusClass (BVH d) :=
    mem_torusClass_iff.mpr ⟨cvH_subset_bvH d (mem_torusClass_iff.mp hf).1,
      (mem_torusClass_iff.mp hf).2⟩
  rcases exists_bound_of_mem_torusClass_bvH hf_bv with ⟨M, hM, hf_bd⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε₀ hε₀
  by_cases hKe : K = ∅
  · subst hKe; exact Filter.Eventually.of_forall fun _ _ hx ↦ False.elim hx
  rcases hU with ⟨U, hU_nhds, hf_cont⟩
  rcases mem_nhdsSet_iff_exists.mp hU_nhds with ⟨V, hV_open, hKV, hVU⟩
  rcases hK.exists_thickening_subset_open hV_open hKV with ⟨r, hr_pos, hr_sub⟩
  let C : Set (Fin d → ℝ) := Metric.cthickening (r / 2) K
  have hC_sub_U : C ⊆ U :=
    (Metric.cthickening_subset_thickening' hr_pos (half_lt_self hr_pos) K).trans
      (hr_sub.trans hVU)
  have hC_compact : IsCompact C := by
    refine Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening ?_
    exact hK.isBounded.cthickening
  have hf_ucont : UniformContinuousOn f C :=
    hC_compact.uniformContinuousOn_of_continuous (hf_cont.mono hC_sub_U)
  rcases exists_params_of_mem_cvH hf hM hf_bd hε₀ with ⟨η, hη_pos, hparam⟩
  rcases Metric.uniformContinuousOn_iff.mp hf_ucont η hη_pos with ⟨δ₁, hδ₁_pos, hδ₁⟩
  let δ₀ : ℝ := min (r / 2) δ₁
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hr_pos) hδ₁_pos
  rcases hparam (fun _ ↦ δ₀) (fun _ ↦ hδ₀_pos) with ⟨N₀, hN₀⟩
  have hmem_pi : Set.univ.pi (fun s : Fin d ↦ Set.Ici (N₀ s)) ∈
      Filter.pi fun _ : Fin d ↦ atTop :=
    Filter.mem_pi'.mpr ⟨Finset.univ, fun s ↦ Set.Ici (N₀ s),
      fun s ↦ Filter.Ici_mem_atTop (N₀ s), by simp⟩
  filter_upwards [hmem_pi] with N hN x hxK
  rw [dist_comm, Real.dist_eq, sub_zero]
  refine hN₀ N (fun s ↦ hN s trivial) x ε (f x) (hf_bd x) fun t ht ↦ ?_
  have hdist : dist (orthantShift x t ε) x < δ₀ := by
    rw [dist_pi_lt_iff hδ₀_pos]
    intro s
    rw [Real.dist_eq, orthantShift_apply]
    cases ε s
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_sub_cancel_left, abs_neg,
        abs_of_pos (ht s).1]
      exact (ht s).2
    · simp only [↓reduceIte, add_sub_cancel_left, abs_of_pos (ht s).1]
      exact (ht s).2
  have hxC : x ∈ C := Metric.self_subset_cthickening K hxK
  have hshiftC : orthantShift x t ε ∈ C :=
    Metric.closedBall_subset_cthickening hxK (r / 2)
      (Metric.mem_closedBall.mpr (hdist.le.trans (min_le_left _ _)))
  have hlt := hδ₁ (orthantShift x t ε) hshiftC x hxC (hdist.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at hlt
  exact hlt.le

end MultipleFourier
