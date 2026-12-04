module

public import PaperLib.Geometry.FractionalPerimeter.Basic

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Lower Semicontinuity and Sequential Stability of Fractional Almost Minimizers

This module establishes local convergence in measure (`L¹_loc` convergence) of sets, lower
semicontinuity of the nonlocal interaction functional `MeasureTheory.nonlocalInteraction` and the
localized fractional `s`-perimeter `MeasureTheory.fractionalPerimeter`, unconditional collar-tail
vanishing for every null-measurable domain `Ω` with finite exterior interaction
`nonlocalInteraction s Ω Ωᶜ < ⊤` (in particular every Euclidean ball for `0 < s < 1`), and
sequential stability and perimeter convergence for fractional `Λ`-almost minimizers.

## Main declarations

* `MeasureTheory.TendstoSetLocallyInMeasure`: local convergence in measure (`L¹_loc` convergence of
  indicators) of a family of sets along a filter, with equivalences on bounded sets
  (`MeasureTheory.tendstoSetLocallyInMeasure_iff_isBounded`) and balls
  (`MeasureTheory.tendstoSetLocallyInMeasure_iff_ball`).
* `MeasureTheory.nonlocalInteraction_le_liminf` and
  `MeasureTheory.fractionalPerimeter_le_liminf`: Fatou lower semicontinuity of `L_s(A, B)` and
  `Per_s(E₀, Ω)` under local convergence in measure along any countably generated `NeBot` filter.
* `MeasureTheory.fractionalPerimeter_splice_le`: sharp `ℝ≥0∞` splicing inequality bounding
  `Per_s((F ∩ Ω) ∪ (E₁ \ Ω), Ω)` by `Per_s(F, Ω) + L_s(Ω, (E₁ ∆ E₀) \ Ω)`.
* `MeasureTheory.tendsto_nonlocalInteraction_symmDiff_sdiff_of_lt_top` and
  `MeasureTheory.tendsto_nonlocalInteraction_ball_symmDiff_sdiff`: unconditional collar-tail
  vanishing for domains with finite exterior interaction and for Euclidean balls when `0 < s < 1`.
* `MeasureTheory.isFractionalAlmostMinimalOn_of_tendsto` and
  `MeasureTheory.tendsto_fractionalPerimeter_of_isFractionalAlmostMinimalOn`: sequential stability
  of fractional `Λ`-almost minimizers and convergence of localized `s`-perimeters under collar-tail
  vanishing, with unconditional specializations for Euclidean balls
  (`MeasureTheory.isFractionalAlmostMinimalOn_ball_of_tendsto`,
  `MeasureTheory.tendsto_fractionalPerimeter_ball_of_isFractionalAlmostMinimalOn`) and local almost
  minimizers (`MeasureTheory.isFractionalLocallyAlmostMinimal_of_tendsto`).
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Measure Metric Module Set Topology
open scoped ENNReal NNReal symmDiff

/-! ### Local convergence in measure of sets -/

section LocallyInMeasure

/-- Local convergence in measure (equivalently, `L¹_loc` convergence of indicator functions)
of a family of sets `E` to `E₀` with respect to `μ` along a filter `l`: for every compact
set `K`, `μ ((E i ∆ E₀) ∩ K) → 0` along `l`. -/
def TendstoSetLocallyInMeasure {α ι : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ : Measure α) (E : ι → Set α) (l : Filter ι) (E₀ : Set α) : Prop :=
  ∀ K : Set α, IsCompact K → Tendsto (fun i ↦ μ ((E i ∆ E₀) ∩ K)) l (𝓝 0)

theorem tendstoSetLocallyInMeasure_def {α ι : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ : Measure α) (E : ι → Set α) (l : Filter ι) (E₀ : Set α) :
    TendstoSetLocallyInMeasure μ E l E₀ ↔
      ∀ K : Set α, IsCompact K → Tendsto (fun i ↦ μ ((E i ∆ E₀) ∩ K)) l (𝓝 0) :=
  Iff.rfl

section General

variable {α ι κ : Type*} [TopologicalSpace α] [MeasurableSpace α] {μ : Measure α}
  {E E' : ι → Set α} {l v : Filter ι} {E₀ E'₀ : Set α}

theorem TendstoSetLocallyInMeasure.mono (hvl : v ≤ l)
    (h : TendstoSetLocallyInMeasure μ E l E₀) :
    TendstoSetLocallyInMeasure μ E v E₀ :=
  fun K hK ↦ (h K hK).mono_left hvl

theorem TendstoSetLocallyInMeasure.comp {w : Filter κ} {ns : κ → ι}
    (h : TendstoSetLocallyInMeasure μ E l E₀) (hns : Tendsto ns w l) :
    TendstoSetLocallyInMeasure μ (E ∘ ns) w E₀ :=
  fun K hK ↦ (h K hK).comp hns

@[simp]
theorem tendstoSetLocallyInMeasure_const (μ : Measure α) (l : Filter ι) (E₀ : Set α) :
    TendstoSetLocallyInMeasure μ (fun _ ↦ E₀) l E₀ :=
  fun K _ ↦ by simpa using tendsto_const_nhds (x := (0 : ℝ≥0∞))

theorem TendstoSetLocallyInMeasure.compl (h : TendstoSetLocallyInMeasure μ E l E₀) :
    TendstoSetLocallyInMeasure μ (fun i ↦ (E i)ᶜ) l E₀ᶜ :=
  fun K hK ↦ by simpa [compl_symmDiff_compl] using h K hK

theorem TendstoSetLocallyInMeasure.inter_const (h : TendstoSetLocallyInMeasure μ E l E₀)
    (Ω : Set α) :
    TendstoSetLocallyInMeasure μ (fun i ↦ E i ∩ Ω) l (E₀ ∩ Ω) := by
  intro K hK
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h K hK)
    (fun _ ↦ zero_le) fun i ↦ measure_mono fun x hx ↦ ?_
  simp only [mem_inter_iff, mem_symmDiff] at hx ⊢
  refine ⟨?_, hx.2⟩
  rcases hx.1 with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
  · exact Or.inl ⟨h1, fun h0 ↦ h3 ⟨h0, h2⟩⟩
  · exact Or.inr ⟨h1, fun h0 ↦ h3 ⟨h0, h2⟩⟩

theorem TendstoSetLocallyInMeasure.diff_const (h : TendstoSetLocallyInMeasure μ E l E₀)
    (Ω : Set α) :
    TendstoSetLocallyInMeasure μ (fun i ↦ E i \ Ω) l (E₀ \ Ω) :=
  h.inter_const Ωᶜ

theorem TendstoSetLocallyInMeasure.congr_ae (h : TendstoSetLocallyInMeasure μ E l E₀)
    (hE : ∀ᶠ i in l, E i =ᵐ[μ] E' i) (hE₀ : E₀ =ᵐ[μ] E'₀) :
    TendstoSetLocallyInMeasure μ E' l E'₀ := by
  intro K hK
  refine (h K hK).congr' (hE.mono fun i hi ↦ measure_congr ?_)
  exact (hi.symmDiff hE₀).inter EventuallyEqSet.rfl

end General

section ProperMetric

variable {α ι : Type*} [PseudoMetricSpace α] [ProperSpace α] [MeasurableSpace α]
  {μ : Measure α} {E : ι → Set α} {l : Filter ι} {E₀ : Set α}

/-- On a proper pseudo-metric space, local convergence in measure on compact sets is equivalent
to convergence in measure on every bounded set. -/
theorem tendstoSetLocallyInMeasure_iff_isBounded :
    TendstoSetLocallyInMeasure μ E l E₀ ↔
      ∀ B : Set α, Bornology.IsBounded B → Tendsto (fun i ↦ μ ((E i ∆ E₀) ∩ B)) l (𝓝 0) := by
  refine ⟨fun h B hB ↦ ?_, fun h K hK ↦ h K hK.isBounded⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h (closure B) hB.isCompact_closure) (fun _ ↦ zero_le) fun i ↦
      measure_mono (inter_subset_inter_right _ subset_closure)

/-- On a proper pseudo-metric space, local convergence in measure is equivalent to convergence
in measure on every open ball centered at a fixed point `x₀`. -/
theorem tendstoSetLocallyInMeasure_iff_ball (x₀ : α) :
    TendstoSetLocallyInMeasure μ E l E₀ ↔
      ∀ R : ℝ, Tendsto (fun i ↦ μ ((E i ∆ E₀) ∩ ball x₀ R)) l (𝓝 0) := by
  rw [tendstoSetLocallyInMeasure_iff_isBounded]
  refine ⟨fun h R ↦ h (ball x₀ R) isBounded_ball, fun h B hB ↦ ?_⟩
  obtain ⟨R, hR⟩ := hB.subset_ball x₀
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h R)
    (fun _ ↦ zero_le) fun i ↦ measure_mono (inter_subset_inter_right _ hR)

theorem TendstoSetLocallyInMeasure.tendsto_symmDiff_inter_of_isBounded
    (h : TendstoSetLocallyInMeasure μ E l E₀) {B : Set α} (hB : Bornology.IsBounded B) :
    Tendsto (fun i ↦ μ ((E i ∆ E₀) ∩ B)) l (𝓝 0) :=
  (tendstoSetLocallyInMeasure_iff_isBounded.mp h) B hB

end ProperMetric

private theorem tendsto_measure_of_tendsto_measure_symmDiff {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {l : Filter ι} {S : ι → Set α} {S₀ : Set α}
    (h : Tendsto (fun i ↦ μ (S i ∆ S₀)) l (𝓝 0)) :
    Tendsto (fun i ↦ μ (S i)) l (𝓝 (μ S₀)) := by
  have hle (A B : Set α) : μ A ≤ μ B + μ (A ∆ B) := by
    have hsub : A ⊆ B ∪ (A ∆ B) := fun x hx ↦ by
      by_cases hxB : x ∈ B
      · exact Or.inl hxB
      · exact Or.inr (Or.inl ⟨hx, hxB⟩)
    exact (measure_mono hsub).trans (measure_union_le B (A ∆ B))
  by_cases htop : μ S₀ = ⊤
  · rw [htop]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.eventually (Iio_mem_nhds ENNReal.zero_lt_top)] with i hi
    have hS : μ S₀ ≤ μ (S i) + μ (S i ∆ S₀) := by
      simpa [symmDiff_comm] using hle S₀ (S i)
    rw [htop, top_le_iff] at hS
    by_contra hne
    exact ENNReal.add_ne_top.mpr ⟨Ne.symm hne, hi.ne⟩ hS
  · have hlower : Tendsto (fun i ↦ μ S₀ - μ (S i ∆ S₀)) l (𝓝 (μ S₀)) := by
      simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := μ S₀)) h
        (Or.inr ENNReal.zero_ne_top)
    have hupper : Tendsto (fun i ↦ μ S₀ + μ (S i ∆ S₀)) l (𝓝 (μ S₀)) := by
      simpa using (tendsto_const_nhds (x := μ S₀)).add h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [tsub_le_iff_right]
      simpa [symmDiff_comm] using hle S₀ (S i)
    · exact hle (S i) S₀

/-- If `E_i → E₀` locally in measure and `Ω` is bounded, then `μ ((E_i ∆ F) ∩ Ω)` converges to
`μ ((E₀ ∆ F) ∩ Ω)` for every set `F`. -/
theorem TendstoSetLocallyInMeasure.tendsto_measure_symmDiff_inter {α ι : Type*}
    [PseudoMetricSpace α] [ProperSpace α] [MeasurableSpace α] {μ : Measure α}
    {E : ι → Set α} {l : Filter ι} {E₀ : Set α}
    (h : TendstoSetLocallyInMeasure μ E l E₀) {Ω : Set α} (hΩ : Bornology.IsBounded Ω)
    (F : Set α) :
    Tendsto (fun i ↦ μ ((E i ∆ F) ∩ Ω)) l (𝓝 (μ ((E₀ ∆ F) ∩ Ω))) := by
  refine tendsto_measure_of_tendsto_measure_symmDiff ?_
  have hsym (i : ι) : ((E i ∆ F) ∩ Ω) ∆ ((E₀ ∆ F) ∩ Ω) = (E i ∆ E₀) ∩ Ω := by
    ext x
    simp only [mem_symmDiff, mem_inter_iff]
    tauto
  simpa only [hsym] using h.tendsto_symmDiff_inter_of_isBounded hΩ

end LocallyInMeasure

/-! ### Lower semicontinuity of nonlocal interaction and fractional perimeter -/

section LowerSemicontinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem measurable_nonlocalKernel (s : ℝ) :
    Measurable fun p : E × E ↦
      (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) := by
  refine Measurable.pow_const ?_ _
  exact ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal).inv

private theorem nonlocalInteraction_eq_lintegral_prod (s : ℝ) {A B : Set E}
    (hA : NullMeasurableSet A volume) (hB : NullMeasurableSet B volume) :
    nonlocalInteraction s A B =
      ∫⁻ p : E × E, (A ×ˢ B).indicator
        (fun q : E × E ↦ (ENNReal.ofReal ‖q.1 - q.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)) p
        ∂((volume : Measure E).prod (volume : Measure E)) := by
  let K : E × E → ℝ≥0∞ := fun q ↦
    (ENNReal.ofReal ‖q.1 - q.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
  have hmeas : AEMeasurable ((A ×ˢ B).indicator K)
      ((volume : Measure E).prod (volume : Measure E)) :=
    (measurable_nonlocalKernel s).aemeasurable.indicator₀ (hA.prod hB)
  rw [lintegral_prod_symm _ hmeas, nonlocalInteraction_def, ← lintegral_indicator₀ hB]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ B
  · rw [indicator_of_mem hy, ← lintegral_indicator₀ hA]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, indicator_of_mem (show (x, y) ∈ A ×ˢ B from ⟨hx, hy⟩)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (show (x, y) ∉ A ×ˢ B from fun h ↦ hx h.1)]
  · rw [indicator_of_notMem hy]
    have hzero : ∀ x : E, (A ×ˢ B).indicator K (x, y) = 0 := fun x ↦
      indicator_of_notMem (show (x, y) ∉ A ×ˢ B from fun hxy ↦ hy hxy.2) _
    simp [hzero]

private theorem exists_strictMono_ae_eventually_notMem {S : ℕ → Set E}
    (hS : ∀ m : ℕ, Tendsto (fun k ↦ (volume : Measure E) (S k ∩ ball (0 : E) (m + 1)))
      atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂(volume : Measure E), ∀ᶠ j in atTop, x ∉ S (φ j) := by
  have hstep : ∀ (m N : ℕ), ∃ k : ℕ, N < k ∧
      (volume : Measure E) (S k ∩ ball (0 : E) (m + 1)) < (1 / 2 : ℝ≥0∞) ^ m := by
    intro m N
    have hpos : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ m :=
      ENNReal.pow_pos (ENNReal.div_pos one_ne_zero ENNReal.ofNat_ne_top) m
    have hev : ∀ᶠ k in atTop, N < k ∧
        (volume : Measure E) (S k ∩ ball (0 : E) (m + 1)) < (1 / 2 : ℝ≥0∞) ^ m :=
      (eventually_gt_atTop N).and ((hS m).eventually (Iio_mem_nhds hpos))
    exact hev.exists
  let φ : ℕ → ℕ := Nat.rec
    (Classical.choose (hstep 0 0))
    (fun m prev ↦ Classical.choose (hstep (m + 1) prev))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦
    (Classical.choose_spec (hstep (m + 1) (φ m))).1
  have hφ_bound : ∀ m : ℕ,
      (volume : Measure E) (S (φ m) ∩ ball (0 : E) (m + 1)) < (1 / 2 : ℝ≥0∞) ^ m := by
    intro m
    cases m with
    | zero => exact (Classical.choose_spec (hstep 0 0)).2
    | succ m => exact (Classical.choose_spec (hstep (m + 1) (φ m))).2
  refine ⟨φ, hφ_strict, ?_⟩
  have hball : ∀ R : ℕ, ∀ᵐ x ∂(volume : Measure E), x ∈ ball (0 : E) (R + 1) →
      ∀ᶠ j in atTop, x ∉ S (φ j) := by
    intro R
    have htsum : (∑' j : ℕ, (volume : Measure E) (S (φ (j + R)) ∩ ball (0 : E) (R + 1))) ≠ ⊤ := by
      have hle : ∀ j : ℕ, (volume : Measure E) (S (φ (j + R)) ∩ ball (0 : E) (R + 1)) ≤
          (1 / 2 : ℝ≥0∞) ^ j := by
        intro j
        calc
          (volume : Measure E) (S (φ (j + R)) ∩ ball (0 : E) (R + 1))
            ≤ (volume : Measure E) (S (φ (j + R)) ∩ ball (0 : E) ((j + R : ℕ) + 1)) := by
              refine measure_mono (inter_subset_inter_right _ (ball_subset_ball ?_))
              exact_mod_cast Nat.add_le_add_right (Nat.le_add_left R j) 1
          _ ≤ (1 / 2 : ℝ≥0∞) ^ (j + R) := (hφ_bound (j + R)).le
          _ ≤ (1 / 2 : ℝ≥0∞) ^ j :=
              pow_le_pow_of_le_one zero_le
                (ENNReal.div_le_of_le_mul (by norm_num)) (Nat.le_add_right j R)
      have hgeom : (∑' j : ℕ, (1 / 2 : ℝ≥0∞) ^ j) ≠ ⊤ := by
        rw [ENNReal.tsum_geometric]
        exact ENNReal.inv_ne_top.mpr (by norm_num)
      exact ne_top_of_le_ne_top hgeom (tsum_le_tsum hle)
    have hbc := MeasureTheory.ae_finite_setOfPred_mem (μ := (volume : Measure E)) htsum
    filter_upwards [hbc] with x hx hxR
    rw [eventually_atTop]
    obtain ⟨M, hM⟩ := hx.bddAbove
    refine ⟨M + R + 1, fun j hj hxS ↦ ?_⟩
    have hjR : j - R ∈ {i : ℕ | x ∈ S (φ (i + R)) ∩ ball (0 : E) (R + 1)} := by
      simp only [mem_ofPred_eq, mem_inter_iff]
      refine ⟨?_, hxR⟩
      rwa [Nat.sub_add_cancel (by omega)]
    have hleM : j - R ≤ M := hM hjR
    omega
  have hall : ∀ᵐ x ∂(volume : Measure E), ∀ R : ℕ, x ∈ ball (0 : E) (R + 1) →
      ∀ᶠ j in atTop, x ∉ S (φ j) := ae_all_iff.mpr hball
  filter_upwards [hall] with x hx
  obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
  exact hx R (by simpa [mem_ball_zero_iff] using lt_trans hR (by exact_mod_cast Nat.lt_succ_self R))

/-- Fatou lower semicontinuity of `nonlocalInteraction` under local convergence in measure along
any countably generated `NeBot` filter. -/
theorem nonlocalInteraction_le_liminf {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] (s : ℝ) {A B : ι → Set E} {A₀ B₀ : Set E}
    (hA : ∀ᶠ i in l, NullMeasurableSet (A i) volume)
    (hB : ∀ᶠ i in l, NullMeasurableSet (B i) volume)
    (hA₀ : NullMeasurableSet A₀ volume) (hB₀ : NullMeasurableSet B₀ volume)
    (hconvA : TendstoSetLocallyInMeasure (volume : Measure E) A l A₀)
    (hconvB : TendstoSetLocallyInMeasure (volume : Measure E) B l B₀) :
    nonlocalInteraction s A₀ B₀ ≤
      l.liminf (fun i ↦ nonlocalInteraction s (A i) (B i)) := by
  obtain ⟨u, hu_lim, hu_l⟩ := exists_seq_tendsto_liminf
    (f := l) (u := fun i ↦ nonlocalInteraction s (A i) (B i))
  have hS : ∀ m : ℕ, Tendsto
      (fun k ↦ (volume : Measure E)
        (((A (u k) ∆ A₀) ∪ (B (u k) ∆ B₀)) ∩ ball (0 : E) (m + 1))) atTop (𝓝 0) := by
    intro m
    have hA' : Tendsto (fun k ↦ (volume : Measure E) ((A (u k) ∆ A₀) ∩ ball (0 : E) (m + 1)))
        atTop (𝓝 0) := (hconvA.comp hu_l).tendsto_symmDiff_inter_of_isBounded isBounded_ball
    have hB' : Tendsto (fun k ↦ (volume : Measure E) ((B (u k) ∆ B₀) ∩ ball (0 : E) (m + 1)))
        atTop (𝓝 0) := (hconvB.comp hu_l).tendsto_symmDiff_inter_of_isBounded isBounded_ball
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hA'.add hB') (fun _ ↦ zero_le) fun k ↦ ?_
    rw [union_inter_distrib_right]
    exact measure_union_le _ _
  obtain ⟨φ, hφ_strict, hφ_ae⟩ := exists_strictMono_ae_eventually_notMem hS
  have hφ_l : Tendsto (u ∘ φ) atTop l := hu_l.comp hφ_strict.tendsto_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hφ_l.eventually (hA.and hB))
  let ψ : ℕ → ι := fun j ↦ u (φ (j + N))
  have hψ_measA (j : ℕ) : NullMeasurableSet (A (ψ j)) volume := (hN (j + N) (Nat.le_add_left N j)).1
  have hψ_measB (j : ℕ) : NullMeasurableSet (B (ψ j)) volume := (hN (j + N) (Nat.le_add_left N j)).2
  have hψ_lim : Tendsto (fun j ↦ nonlocalInteraction s (A (ψ j)) (B (ψ j))) atTop
      (𝓝 (l.liminf (fun i ↦ nonlocalInteraction s (A i) (B i)))) :=
    hu_lim.comp (hφ_strict.tendsto_atTop.comp (tendsto_add_atTop_nat N))
  have hψ_ae : ∀ᵐ x ∂(volume : Measure E),
      ∀ᶠ j in atTop, (x ∈ A (ψ j) ↔ x ∈ A₀) ∧ (x ∈ B (ψ j) ↔ x ∈ B₀) := by
    filter_upwards [hφ_ae] with x hx
    rw [eventually_atTop] at hx ⊢
    rcases hx with ⟨M, hM⟩
    refine ⟨M, fun j hj ↦ ?_⟩
    have hnot : x ∉ (A (ψ j) ∆ A₀) ∪ (B (ψ j) ∆ B₀) := hM (j + N) (by omega)
    simp only [mem_union, mem_symmDiff, not_or] at hnot
    constructor <;> constructor <;> intro hx' <;> by_contra hn <;> tauto
  let K : E × E → ℝ≥0∞ := fun q ↦
    (ENNReal.ofReal ‖q.1 - q.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
  let μ₂ : Measure (E × E) := (volume : Measure E).prod (volume : Measure E)
  have hprod_ae : ∀ᵐ p ∂μ₂, ∀ᶠ j in atTop,
      ((A (ψ j) ×ˢ B (ψ j)).indicator K p) = (A₀ ×ˢ B₀).indicator K p := by
    have h1 : ∀ᵐ p ∂μ₂, ∀ᶠ j in atTop, p.1 ∈ A (ψ j) ↔ p.1 ∈ A₀ :=
      Measure.quasiMeasurePreserving_fst.ae (hψ_ae.mono fun x hx ↦ hx.mono fun _ h ↦ h.1)
    have h2 : ∀ᵐ p ∂μ₂, ∀ᶠ j in atTop, p.2 ∈ B (ψ j) ↔ p.2 ∈ B₀ :=
      Measure.quasiMeasurePreserving_snd.ae (hψ_ae.mono fun y hy ↦ hy.mono fun _ h ↦ h.2)
    filter_upwards [h1, h2] with p hp1 hp2
    filter_upwards [hp1, hp2] with j hj1 hj2
    by_cases hp : p ∈ A₀ ×ˢ B₀
    · have hp' : p ∈ A (ψ j) ×ˢ B (ψ j) := ⟨hj1.mpr hp.1, hj2.mpr hp.2⟩
      rw [indicator_of_mem hp', indicator_of_mem hp]
    · have hp' : p ∉ A (ψ j) ×ˢ B (ψ j) := fun h ↦ hp ⟨hj1.mp h.1, hj2.mp h.2⟩
      rw [indicator_of_notMem hp', indicator_of_notMem hp]
  have hliminf_ae : ∀ᵐ p ∂μ₂,
      (A₀ ×ˢ B₀).indicator K p =
        atTop.liminf (fun j ↦ (A (ψ j) ×ˢ B (ψ j)).indicator K p) := by
    filter_upwards [hprod_ae] with p hp
    exact ((tendsto_const_nhds (x := (A₀ ×ˢ B₀).indicator K p)).congr'
      (hp.mono fun _ h ↦ h.symm)).liminf_eq.symm
  calc
    nonlocalInteraction s A₀ B₀
      = ∫⁻ p, (A₀ ×ˢ B₀).indicator K p ∂μ₂ :=
        nonlocalInteraction_eq_lintegral_prod s hA₀ hB₀
    _ = ∫⁻ p, atTop.liminf (fun j ↦ (A (ψ j) ×ˢ B (ψ j)).indicator K p) ∂μ₂ :=
        lintegral_congr_ae hliminf_ae
    _ ≤ atTop.liminf (fun j ↦ ∫⁻ p, (A (ψ j) ×ˢ B (ψ j)).indicator K p ∂μ₂) :=
        lintegral_liminf_le' fun j ↦
          (measurable_nonlocalKernel s).aemeasurable.indicator₀
            ((hψ_measA j).prod (hψ_measB j))
    _ = atTop.liminf (fun j ↦ nonlocalInteraction s (A (ψ j)) (B (ψ j))) := by
        congr 1
        ext j
        exact (nonlocalInteraction_eq_lintegral_prod s (hψ_measA j) (hψ_measB j)).symm
    _ = l.liminf (fun i ↦ nonlocalInteraction s (A i) (B i)) := hψ_lim.liminf_eq

private theorem ennreal_le_liminf_add {ι : Type*} {l : Filter ι} (u v : ι → ℝ≥0∞) :
    l.liminf u + l.liminf v ≤ l.liminf (fun i ↦ u i + v i) := by
  by_cases hu : l.liminf u = 0
  · rw [hu, zero_add]
    exact liminf_le_liminf (Eventually.of_forall fun i ↦ le_add_left le_rfl)
  by_cases hv : l.liminf v = 0
  · rw [hv, add_zero]
    exact liminf_le_liminf (Eventually.of_forall fun i ↦ le_add_right le_rfl)
  rw [Filter.le_liminf_iff]
  intro b hb
  obtain ⟨a₁, ha₁, a₂, ha₂, hba⟩ :
      ∃ a₁ < l.liminf u, ∃ a₂ < l.liminf v, b ≤ a₁ + a₂ := by
    by_cases hbu : b < l.liminf u
    · exact ⟨b, hbu, 0, pos_iff_ne_zero.mpr hv, le_self_add⟩
    · have hub : l.liminf u ≤ b := not_lt.mp hbu
      have hsub_lt : b - l.liminf u < l.liminf v := by
        by_contra hle
        exact hb.not_ge ((add_le_add_right (not_lt.mp hle) _).trans_eq (add_tsub_cancel_of_le hub))
      obtain ⟨a₂, ha₂_gt, ha₂_lt⟩ := exists_between hsub_lt
      have hsub2 : b - a₂ < l.liminf u := by
        by_cases hle : a₂ ≤ b
        · by_contra hle'
          have h1 : l.liminf u + a₂ ≤ b :=
            (add_le_add_left (not_lt.mp hle') a₂).trans_eq (tsub_add_cancel_of_le hle)
          have h2 : b < l.liminf u + a₂ := by
            have hu_ne : l.liminf u ≠ ⊤ := ne_top_of_le_ne_top hb.ne_top hub
            simpa only [add_tsub_cancel_of_le hub] using ENNReal.add_lt_add_left hu_ne ha₂_gt
          exact h2.not_ge h1
        · rw [tsub_eq_zero_of_le (not_le.mp hle).le]
          exact pos_iff_ne_zero.mpr hu
      obtain ⟨a₁, ha₁_gt, ha₁_lt⟩ := exists_between hsub2
      exact ⟨a₁, ha₁_lt, a₂, ha₂_lt, tsub_le_iff_right.mp ha₁_gt.le⟩
  filter_upwards [eventually_lt_of_lt_liminf ha₁, eventually_lt_of_lt_liminf ha₂] with i h1 h2
  exact lt_of_le_of_lt hba (ENNReal.add_lt_add h1 h2)

/-- Fatou lower semicontinuity of the localized fractional `s`-perimeter under local convergence
in measure along any countably generated `NeBot` filter (`prop:fp-stability`). -/
theorem fractionalPerimeter_le_liminf {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] (s : ℝ) {E_seq : ι → Set E} {E₀ Ω : Set E}
    (hE_seq : ∀ᶠ i in l, NullMeasurableSet (E_seq i) volume)
    (hE₀ : NullMeasurableSet E₀ volume) (hΩ : NullMeasurableSet Ω volume)
    (hconv : TendstoSetLocallyInMeasure (volume : Measure E) E_seq l E₀) :
    fractionalPerimeter s E₀ Ω ≤
      l.liminf (fun i ↦ fractionalPerimeter s (E_seq i) Ω) := by
  have h1 := nonlocalInteraction_le_liminf s
    (hE_seq.mono fun _ h ↦ h.inter hΩ) (hE_seq.mono fun _ h ↦ h.compl)
    (hE₀.inter hΩ) hE₀.compl (hconv.inter_const Ω) hconv.compl
  have h2 := nonlocalInteraction_le_liminf s
    (hE_seq.mono fun _ h ↦ h.diff hΩ) (hE_seq.mono fun _ h ↦ h.compl.inter hΩ)
    (hE₀.diff hΩ) (hE₀.compl.inter hΩ) (hconv.diff_const Ω) (hconv.compl.inter_const Ω)
  calc
    fractionalPerimeter s E₀ Ω
      = nonlocalInteraction s (E₀ ∩ Ω) E₀ᶜ + nonlocalInteraction s (E₀ \ Ω) (E₀ᶜ ∩ Ω) :=
        fractionalPerimeter_def s E₀ Ω
    _ ≤ l.liminf (fun i ↦ nonlocalInteraction s (E_seq i ∩ Ω) (E_seq i)ᶜ) +
          l.liminf (fun i ↦ nonlocalInteraction s (E_seq i \ Ω) ((E_seq i)ᶜ ∩ Ω)) :=
        add_le_add h1 h2
    _ ≤ l.liminf (fun i ↦ fractionalPerimeter s (E_seq i) Ω) :=
        ennreal_le_liminf_add _ _

end LowerSemicontinuity

/-! ### Splicing inequality and collar-tail vanishing -/

section CollarTail

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Sharp `ℝ≥0∞` splicing inequality: replacing a competitor `F` (which agrees with `E₀` outside
`Ω`) by the spliced competitor `F' = (F ∩ Ω) ∪ (E₁ \ Ω)` increases the localized `s`-perimeter
in `Ω` by at most `L_s(Ω, (E₁ ∆ E₀) \ Ω)`. -/
theorem fractionalPerimeter_splice_le (s : ℝ) {E₀ E₁ F Ω : Set E}
    (hE₁ : NullMeasurableSet E₁ volume)
    (hF : NullMeasurableSet F volume) (hΩ : NullMeasurableSet Ω volume)
    (hagree : F \ Ω = E₀ \ Ω) :
    fractionalPerimeter s ((F ∩ Ω) ∪ (E₁ \ Ω)) Ω ≤
      fractionalPerimeter s F Ω + nonlocalInteraction s Ω ((E₁ ∆ E₀) \ Ω) := by
  let F' : Set E := (F ∩ Ω) ∪ (E₁ \ Ω)
  have hF'_inter : F' ∩ Ω = F ∩ Ω := by
    ext x; simp only [F', mem_inter_iff, mem_union, Set.mem_sdiff]; tauto
  have hF'_sdiff : F' \ Ω = E₁ \ Ω := by
    ext x; simp only [F', Set.mem_sdiff, mem_union, mem_inter_iff]; tauto
  have hF'_compl_inter : F'ᶜ ∩ Ω = Fᶜ ∩ Ω := by
    ext x; simp only [F', mem_inter_iff, mem_compl_iff, mem_union, Set.mem_sdiff]; tauto
  have hF'_compl_sdiff : F'ᶜ \ Ω = E₁ᶜ \ Ω := by
    ext x; simp only [F', Set.mem_sdiff, mem_compl_iff, mem_union, mem_inter_iff]; tauto
  have hF_compl_sdiff : Fᶜ \ Ω = E₀ᶜ \ Ω := by
    ext x
    have hx := Set.ext_iff.mp hagree x
    simp only [Set.mem_sdiff, mem_compl_iff] at hx ⊢
    tauto
  have hsplit (S : Set E) : Sᶜ = (Sᶜ ∩ Ω) ∪ (Sᶜ \ Ω) := (Set.inter_union_sdiff Sᶜ Ω).symm
  have hd (S : Set E) : Disjoint (Sᶜ ∩ Ω) (Sᶜ \ Ω) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2
  have hPerF' : fractionalPerimeter s F' Ω =
      nonlocalInteraction s (F ∩ Ω) (Fᶜ ∩ Ω) +
        nonlocalInteraction s (F ∩ Ω) (E₁ᶜ \ Ω) +
        nonlocalInteraction s (E₁ \ Ω) (Fᶜ ∩ Ω) := by
    rw [fractionalPerimeter_def, hF'_inter, hF'_sdiff, hF'_compl_inter]
    conv_lhs => lhs; rhs; rw [hsplit F']
    rw [nonlocalInteraction_disjoint_union_right s (F ∩ Ω)
      (((hF.inter hΩ).union (hE₁.diff hΩ)).compl.diff hΩ) (hd F').aedisjoint,
      hF'_compl_inter, hF'_compl_sdiff]
  have hPerF : fractionalPerimeter s F Ω =
      nonlocalInteraction s (F ∩ Ω) (Fᶜ ∩ Ω) +
        nonlocalInteraction s (F ∩ Ω) (E₀ᶜ \ Ω) +
        nonlocalInteraction s (E₀ \ Ω) (Fᶜ ∩ Ω) := by
    rw [fractionalPerimeter_def, hagree]
    conv_lhs => lhs; rhs; rw [hsplit F]
    rw [nonlocalInteraction_disjoint_union_right s (F ∩ Ω) (hF.compl.diff hΩ) (hd F).aedisjoint,
      hF_compl_sdiff]
  have hsub1 : E₁ᶜ \ Ω ⊆ (E₀ᶜ \ Ω) ∪ ((E₁ ∆ E₀) \ Ω) := by
    intro x ⟨hx1, hxΩ⟩
    by_cases hx0 : x ∈ E₀
    · exact Or.inr ⟨Or.inr ⟨hx0, hx1⟩, hxΩ⟩
    · exact Or.inl ⟨hx0, hxΩ⟩
  have hsub2 : E₁ \ Ω ⊆ (E₀ \ Ω) ∪ ((E₁ ∆ E₀) \ Ω) := by
    intro x ⟨hx1, hxΩ⟩
    by_cases hx0 : x ∈ E₀
    · exact Or.inl ⟨hx0, hxΩ⟩
    · exact Or.inr ⟨Or.inl ⟨hx1, hx0⟩, hxΩ⟩
  have h1 : nonlocalInteraction s (F ∩ Ω) (E₁ᶜ \ Ω) ≤
      nonlocalInteraction s (F ∩ Ω) (E₀ᶜ \ Ω) +
        nonlocalInteraction s (F ∩ Ω) ((E₁ ∆ E₀) \ Ω) :=
    (nonlocalInteraction_mono Subset.rfl hsub1).trans (nonlocalInteraction_union_right s _ _ _)
  have h2 : nonlocalInteraction s (E₁ \ Ω) (Fᶜ ∩ Ω) ≤
      nonlocalInteraction s (E₀ \ Ω) (Fᶜ ∩ Ω) +
        nonlocalInteraction s (Fᶜ ∩ Ω) ((E₁ ∆ E₀) \ Ω) := by
    calc
      nonlocalInteraction s (E₁ \ Ω) (Fᶜ ∩ Ω)
        ≤ nonlocalInteraction s ((E₀ \ Ω) ∪ ((E₁ ∆ E₀) \ Ω)) (Fᶜ ∩ Ω) :=
          nonlocalInteraction_mono hsub2 Subset.rfl
      _ ≤ nonlocalInteraction s (E₀ \ Ω) (Fᶜ ∩ Ω) +
            nonlocalInteraction s ((E₁ ∆ E₀) \ Ω) (Fᶜ ∩ Ω) :=
          nonlocalInteraction_union_left s _ _ _
      _ = nonlocalInteraction s (E₀ \ Ω) (Fᶜ ∩ Ω) +
            nonlocalInteraction s (Fᶜ ∩ Ω) ((E₁ ∆ E₀) \ Ω) := by
          rw [nonlocalInteraction_comm s ((E₁ ∆ E₀) \ Ω) (Fᶜ ∩ Ω)]
  have hΩ_union : (F ∩ Ω) ∪ (Fᶜ ∩ Ω) = Ω := by
    ext x; simp only [mem_union, mem_inter_iff, mem_compl_iff]; tauto
  have hΩ_disj : Disjoint (F ∩ Ω) (Fᶜ ∩ Ω) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ h2.1 h1.1
  have hsum : nonlocalInteraction s (F ∩ Ω) ((E₁ ∆ E₀) \ Ω) +
      nonlocalInteraction s (Fᶜ ∩ Ω) ((E₁ ∆ E₀) \ Ω) =
      nonlocalInteraction s Ω ((E₁ ∆ E₀) \ Ω) := by
    rw [← nonlocalInteraction_disjoint_union_left s (hF.compl.inter hΩ) hΩ_disj.aedisjoint,
      hΩ_union]
  rw [hPerF', hPerF, ← hsum]
  calc
    nonlocalInteraction s (F ∩ Ω) (Fᶜ ∩ Ω) +
        nonlocalInteraction s (F ∩ Ω) (E₁ᶜ \ Ω) +
        nonlocalInteraction s (E₁ \ Ω) (Fᶜ ∩ Ω)
      ≤ nonlocalInteraction s (F ∩ Ω) (Fᶜ ∩ Ω) +
          (nonlocalInteraction s (F ∩ Ω) (E₀ᶜ \ Ω) +
            nonlocalInteraction s (F ∩ Ω) ((E₁ ∆ E₀) \ Ω)) +
          (nonlocalInteraction s (E₀ \ Ω) (Fᶜ ∩ Ω) +
            nonlocalInteraction s (Fᶜ ∩ Ω) ((E₁ ∆ E₀) \ Ω)) := by gcongr
    _ = nonlocalInteraction s (F ∩ Ω) (Fᶜ ∩ Ω) +
          nonlocalInteraction s (F ∩ Ω) (E₀ᶜ \ Ω) +
          nonlocalInteraction s (E₀ \ Ω) (Fᶜ ∩ Ω) +
          (nonlocalInteraction s (F ∩ Ω) ((E₁ ∆ E₀) \ Ω) +
            nonlocalInteraction s (Fᶜ ∩ Ω) ((E₁ ∆ E₀) \ Ω)) := by abel

/-- Unconditional collar-tail vanishing for any null-measurable set `Ω` with finite exterior
nonlocal interaction `L_s(Ω, Ωᶜ) < ⊤`: if `E_i → E₀` locally in measure, then
`L_s(Ω, (E_i ∆ E₀) \ Ω) → 0`. -/
theorem tendsto_nonlocalInteraction_symmDiff_sdiff_of_lt_top {ι : Type*} {l : Filter ι}
    {s : ℝ} {Ω : Set E} (hΩ : NullMeasurableSet Ω volume)
    (hfin : nonlocalInteraction s Ω Ωᶜ < ⊤) {E_seq : ι → Set E} {E₀ : Set E}
    (hconv : TendstoSetLocallyInMeasure (volume : Measure E) E_seq l E₀) :
    Tendsto (fun i ↦ nonlocalInteraction s Ω ((E_seq i ∆ E₀) \ Ω)) l (𝓝 0) := by
  let g : E → ℝ≥0∞ := fun y ↦
    ∫⁻ x in Ω, (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
  let g' : E → ℝ≥0∞ := Ωᶜ.indicator g
  have hg'_int : ∫⁻ y, g' y ∂(volume : Measure E) ≠ ⊤ := by
    rw [lintegral_indicator₀ hΩ.compl]
    exact hfin.ne
  have hle_set (A : Set E) : nonlocalInteraction s Ω (A \ Ω) ≤
      ∫⁻ y in A, g' y ∂(volume : Measure E) := by
    have hae : ∀ᵐ y ∂((volume : Measure E).restrict (A \ Ω)), g y = g' y := by
      have hsub : A \ Ω ⊆ Ωᶜ := fun _ hx ↦ hx.2
      have hmem : ∀ᵐ y ∂((volume : Measure E).restrict (A \ Ω)), y ∈ Ωᶜ :=
        ae_mono (Measure.restrict_mono hsub le_rfl) (ae_restrict_mem₀ hΩ.compl)
      filter_upwards [hmem] with y hy
      exact (indicator_of_mem hy g).symm
    calc
      nonlocalInteraction s Ω (A \ Ω)
        = ∫⁻ y in A \ Ω, g y := nonlocalInteraction_def s Ω (A \ Ω)
      _ = ∫⁻ y in A \ Ω, g' y := lintegral_congr_ae hae
      _ ≤ ∫⁻ y in A, g' y := lintegral_mono_set Set.sdiff_subset
  let ν : Measure E := (volume : Measure E).withDensity g'
  have hν_fin : IsFiniteMeasure ν :=
    ⟨by rw [withDensity_apply g' MeasurableSet.univ]; simpa [ν] using hg'_int.lt_top⟩
  have hν_ball : Tendsto (fun m : ℕ ↦ ν (ball (0 : E) m)ᶜ) atTop (𝓝 0) := by
    have hanti : Antitone (fun m : ℕ ↦ (ball (0 : E) (m : ℝ))ᶜ) := fun m n hmn ↦
      compl_subset_compl.mpr (ball_subset_ball (Nat.cast_le.mpr hmn))
    have hiInter : (⋂ m : ℕ, (ball (0 : E) (m : ℝ))ᶜ) = ∅ := by
      ext y
      simp only [mem_iInter, mem_compl_iff, mem_ball_zero_iff, mem_empty_iff_false, iff_false,
        not_forall, not_not]
      exact exists_nat_gt ‖y‖
    have hmeas : ∀ m : ℕ, NullMeasurableSet (ball (0 : E) (m : ℝ))ᶜ ν := fun m ↦
      measurableSet_ball.compl.nullMeasurableSet
    simpa [Function.comp_def, hiInter] using
      tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top ν _⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨m, hm⟩ := (hν_ball.eventually (Iio_mem_nhds hε2)).exists
  have hinner : Tendsto (fun i ↦ ∫⁻ y in (E_seq i ∆ E₀) ∩ ball (0 : E) m, g' y) l (𝓝 0) :=
    tendsto_setLIntegral_zero hg'_int (hconv.tendsto_symmDiff_inter_of_isBounded isBounded_ball)
  filter_upwards [hinner.eventually (Iio_mem_nhds hε2)] with i hi
  have hsplit : (E_seq i ∆ E₀) \ Ω ⊆
      (((E_seq i ∆ E₀) ∩ ball (0 : E) m) \ Ω) ∪ ((ball (0 : E) (m : ℝ))ᶜ \ Ω) := by
    intro y ⟨hy1, hyΩ⟩
    by_cases hym : y ∈ ball (0 : E) (m : ℝ)
    · exact Or.inl ⟨⟨hy1, hym⟩, hyΩ⟩
    · exact Or.inr ⟨hym, hyΩ⟩
  calc
    nonlocalInteraction s Ω ((E_seq i ∆ E₀) \ Ω)
      ≤ nonlocalInteraction s Ω
          ((((E_seq i ∆ E₀) ∩ ball (0 : E) m) \ Ω) ∪ ((ball (0 : E) (m : ℝ))ᶜ \ Ω)) :=
        nonlocalInteraction_mono Subset.rfl hsplit
    _ ≤ nonlocalInteraction s Ω (((E_seq i ∆ E₀) ∩ ball (0 : E) m) \ Ω) +
          nonlocalInteraction s Ω ((ball (0 : E) (m : ℝ))ᶜ \ Ω) :=
        nonlocalInteraction_union_right s _ _ _
    _ ≤ (∫⁻ y in (E_seq i ∆ E₀) ∩ ball (0 : E) m, g' y) +
          (∫⁻ y in (ball (0 : E) (m : ℝ))ᶜ, g' y) :=
        add_le_add (hle_set _) (hle_set _)
    _ = (∫⁻ y in (E_seq i ∆ E₀) ∩ ball (0 : E) m, g' y) + ν (ball (0 : E) m)ᶜ := by
        rw [withDensity_apply g' measurableSet_ball.compl]
    _ ≤ ε / 2 + ε / 2 := add_le_add hi.le hm.le
    _ = ε := ENNReal.add_halves ε

/-- Unconditional collar-tail vanishing for every Euclidean ball `ball x₀ r` (`0 ≤ r`) when
`0 < s < 1`: if `E_i → E₀` locally in measure, then
`L_s(ball x₀ r, (E_i ∆ E₀) \ ball x₀ r) → 0`. -/
theorem tendsto_nonlocalInteraction_ball_symmDiff_sdiff {ι : Type*} {l : Filter ι}
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (x₀ : E) {r : ℝ} (hr : 0 ≤ r)
    {E_seq : ι → Set E} {E₀ : Set E}
    (hconv : TendstoSetLocallyInMeasure (volume : Measure E) E_seq l E₀) :
    Tendsto (fun i ↦ nonlocalInteraction s (ball x₀ r) ((E_seq i ∆ E₀) \ ball x₀ r)) l (𝓝 0) := by
  have hfin : nonlocalInteraction s (ball x₀ r) (ball x₀ r)ᶜ < ⊤ := by
    have hpre : (· + x₀) ⁻¹' ball x₀ r = ball (0 : E) r := by
      ext y; simp [mem_ball, dist_eq_norm]
    have hpre_c : (· + x₀) ⁻¹' (ball x₀ r)ᶜ = (ball (0 : E) r)ᶜ := by
      rw [preimage_compl, hpre]
    rw [← nonlocalInteraction_preimage_addRight s x₀ (ball x₀ r) (ball x₀ r)ᶜ, hpre, hpre_c]
    exact nonlocalInteraction_ball_compl_ball_lt_top hs0 hs1 hr
  exact tendsto_nonlocalInteraction_symmDiff_sdiff_of_lt_top measurableSet_ball.nullMeasurableSet
    hfin hconv

end CollarTail

/-! ### Sequential stability of fractional almost minimizers and perimeter convergence -/

section Stability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem limsup_fractionalPerimeter_le_of_isFractionalAlmostMinimalOn {ι : Type*}
    {l : Filter ι} [l.NeBot] {s Λ : ℝ} {Λ_seq : ι → ℝ} {Ω E₀ F : Set E} {E_seq : ι → Set E}
    (hΩ : NullMeasurableSet Ω volume) (hΩ_bdd : Bornology.IsBounded Ω)
    (hF : NullMeasurableSet F volume)
    (hagree : F \ Ω = E₀ \ Ω)
    (hmin : ∀ᶠ i in l, IsFractionalAlmostMinimalOn s (Λ_seq i) Ω (E_seq i))
    (hΛ : Tendsto Λ_seq l (𝓝 Λ))
    (hconv : TendstoSetLocallyInMeasure (volume : Measure E) E_seq l E₀)
    (htail : Tendsto (fun i ↦ nonlocalInteraction s Ω ((E_seq i ∆ E₀) \ Ω)) l (𝓝 0)) :
    l.limsup (fun i ↦ fractionalPerimeter s (E_seq i) Ω) ≤
      fractionalPerimeter s F Ω + ENNReal.ofReal Λ * volume (E₀ ∆ F) := by
  have hsym_eq : (E₀ ∆ F) ∩ Ω = E₀ ∆ F := by
    ext x
    simp only [mem_inter_iff, mem_symmDiff, and_iff_left_iff_imp]
    intro hx
    by_contra hxΩ
    have hmem := Set.ext_iff.mp hagree x
    simp only [Set.mem_sdiff] at hmem
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (hmem.mpr ⟨h1, hxΩ⟩).1
    · exact h2 (hmem.mp ⟨h1, hxΩ⟩).1
  have hvol_fin : volume (E₀ ∆ F) ≠ ⊤ := by
    have hsub : E₀ ∆ F ⊆ Ω := by rw [← hsym_eq]; exact inter_subset_right
    exact (measure_mono hsub |>.trans_lt hΩ_bdd.measure_lt_top).ne
  have hvol_tend : Tendsto (fun i ↦ volume ((E_seq i ∆ F) ∩ Ω)) l (𝓝 (volume (E₀ ∆ F))) := by
    simpa only [hsym_eq] using hconv.tendsto_measure_symmDiff_inter hΩ_bdd F
  have hmul_tend : Tendsto (fun i ↦ ENNReal.ofReal (Λ_seq i) * volume ((E_seq i ∆ F) ∩ Ω)) l
      (𝓝 (ENNReal.ofReal Λ * volume (E₀ ∆ F))) :=
    ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal hΛ) (Or.inr hvol_fin)
      hvol_tend (Or.inr ENNReal.ofReal_ne_top)
  have hrhs_tend : Tendsto
      (fun i ↦ fractionalPerimeter s F Ω + nonlocalInteraction s Ω ((E_seq i ∆ E₀) \ Ω) +
        ENNReal.ofReal (Λ_seq i) * volume ((E_seq i ∆ F) ∩ Ω)) l
      (𝓝 (fractionalPerimeter s F Ω + ENNReal.ofReal Λ * volume (E₀ ∆ F))) := by
    have h1 := ((tendsto_const_nhds (x := fractionalPerimeter s F Ω)).add htail).add hmul_tend
    simpa only [add_zero] using h1
  have hev : ∀ᶠ i in l, fractionalPerimeter s (E_seq i) Ω ≤
      fractionalPerimeter s F Ω + nonlocalInteraction s Ω ((E_seq i ∆ E₀) \ Ω) +
        ENNReal.ofReal (Λ_seq i) * volume ((E_seq i ∆ F) ∩ Ω) := by
    filter_upwards [hmin] with i hi
    rcases hi with ⟨_, hEi, _, hmin_i⟩
    let Fi : Set E := (F ∩ Ω) ∪ (E_seq i \ Ω)
    have hFi : NullMeasurableSet Fi volume := (hF.inter hΩ).union (hEi.diff hΩ)
    have hFi_agree : Fi \ Ω = E_seq i \ Ω := by
      ext x; simp only [Fi, Set.mem_sdiff, mem_union, mem_inter_iff]; tauto
    have hsym_i : E_seq i ∆ Fi = (E_seq i ∆ F) ∩ Ω := by
      ext x; simp only [Fi, mem_symmDiff, mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
    calc
      fractionalPerimeter s (E_seq i) Ω
        ≤ fractionalPerimeter s Fi Ω + ENNReal.ofReal (Λ_seq i) * volume (E_seq i ∆ Fi) :=
          hmin_i Fi hFi hFi_agree
      _ ≤ fractionalPerimeter s F Ω + nonlocalInteraction s Ω ((E_seq i ∆ E₀) \ Ω) +
            ENNReal.ofReal (Λ_seq i) * volume ((E_seq i ∆ F) ∩ Ω) := by
          rw [hsym_i]
          gcongr
          exact fractionalPerimeter_splice_le s hEi hF hΩ hagree
  calc
    l.limsup (fun i ↦ fractionalPerimeter s (E_seq i) Ω)
      ≤ l.limsup (fun i ↦ fractionalPerimeter s F Ω +
          nonlocalInteraction s Ω ((E_seq i ∆ E₀) \ Ω) +
          ENNReal.ofReal (Λ_seq i) * volume ((E_seq i ∆ F) ∩ Ω)) :=
        limsup_le_limsup hev
    _ = fractionalPerimeter s F Ω + ENNReal.ofReal Λ * volume (E₀ ∆ F) :=
        hrhs_tend.limsup_eq

/-- Sequential stability of fractional `Λ`-almost minimizers on a bounded null-measurable domain
`Ω` satisfying collar-tail vanishing (`prop:fp-stability`, `prop::conv_almost_min`). -/
theorem isFractionalAlmostMinimalOn_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {s Λ : ℝ} {Λ_seq : ι → ℝ} {Ω E₀ : Set E} {E_seq : ι → Set E}
    (hΩ : NullMeasurableSet Ω volume) (hΩ_bdd : Bornology.IsBounded Ω)
    (hE₀ : NullMeasurableSet E₀ volume) (hPer : fractionalPerimeter s E₀ Ω < ⊤)
    (hmin : ∀ᶠ i in l, IsFractionalAlmostMinimalOn s (Λ_seq i) Ω (E_seq i))
    (hΛ : Tendsto Λ_seq l (𝓝 Λ))
    (hconv : TendstoSetLocallyInMeasure (volume : Measure E) E_seq l E₀)
    (htail : Tendsto (fun i ↦ nonlocalInteraction s Ω ((E_seq i ∆ E₀) \ Ω)) l (𝓝 0)) :
    IsFractionalAlmostMinimalOn s Λ Ω E₀ := by
  have hΛ0 : 0 ≤ Λ := ge_of_tendsto hΛ (hmin.mono fun _ h ↦ h.1)
  have hE_meas : ∀ᶠ i in l, NullMeasurableSet (E_seq i) volume := hmin.mono fun _ h ↦ h.2.1
  refine ⟨hΛ0, hE₀, hPer, fun F hF hagree ↦ ?_⟩
  calc
    fractionalPerimeter s E₀ Ω
      ≤ l.liminf (fun i ↦ fractionalPerimeter s (E_seq i) Ω) :=
        fractionalPerimeter_le_liminf s hE_meas hE₀ hΩ hconv
    _ ≤ l.limsup (fun i ↦ fractionalPerimeter s (E_seq i) Ω) := liminf_le_limsup
    _ ≤ fractionalPerimeter s F Ω + ENNReal.ofReal Λ * volume (E₀ ∆ F) :=
        limsup_fractionalPerimeter_le_of_isFractionalAlmostMinimalOn
          hΩ hΩ_bdd hF hagree hmin hΛ hconv htail

/-- Sequential convergence of localized fractional `s`-perimeters for a convergent family of
fractional `Λ_i`-almost minimizers on a bounded null-measurable domain `Ω` satisfying collar-tail
vanishing (`prop:fp-stability`, `lapers`). -/
theorem tendsto_fractionalPerimeter_of_isFractionalAlmostMinimalOn {ι : Type*} {l : Filter ι}
    [l.NeBot] [l.IsCountablyGenerated] {s Λ : ℝ} {Λ_seq : ι → ℝ} {Ω E₀ : Set E}
    {E_seq : ι → Set E}
    (hΩ : NullMeasurableSet Ω volume) (hΩ_bdd : Bornology.IsBounded Ω)
    (hE₀ : NullMeasurableSet E₀ volume)
    (hmin : ∀ᶠ i in l, IsFractionalAlmostMinimalOn s (Λ_seq i) Ω (E_seq i))
    (hΛ : Tendsto Λ_seq l (𝓝 Λ))
    (hconv : TendstoSetLocallyInMeasure (volume : Measure E) E_seq l E₀)
    (htail : Tendsto (fun i ↦ nonlocalInteraction s Ω ((E_seq i ∆ E₀) \ Ω)) l (𝓝 0)) :
    Tendsto (fun i ↦ fractionalPerimeter s (E_seq i) Ω) l (𝓝 (fractionalPerimeter s E₀ Ω)) := by
  have hE_meas : ∀ᶠ i in l, NullMeasurableSet (E_seq i) volume := hmin.mono fun _ h ↦ h.2.1
  refine tendsto_of_le_liminf_of_limsup_le
    (fractionalPerimeter_le_liminf s hE_meas hE₀ hΩ hconv) ?_
  have hup := limsup_fractionalPerimeter_le_of_isFractionalAlmostMinimalOn
    hΩ hΩ_bdd hE₀ rfl hmin hΛ hconv htail
  simpa only [symmDiff_self, Set.bot_eq_empty, measure_empty, mul_zero, add_zero] using hup

/-- Unconditional sequential stability of fractional `Λ`-almost minimizers on any Euclidean ball
`ball x₀ r` (`0 ≤ r`, `0 < s < 1`). -/
theorem isFractionalAlmostMinimalOn_ball_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {s Λ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {Λ_seq : ι → ℝ}
    (x₀ : E) {r : ℝ} (hr : 0 ≤ r) {E₀ : Set E} {E_seq : ι → Set E}
    (hE₀ : NullMeasurableSet E₀ volume) (hPer : fractionalPerimeter s E₀ (ball x₀ r) < ⊤)
    (hmin : ∀ᶠ i in l, IsFractionalAlmostMinimalOn s (Λ_seq i) (ball x₀ r) (E_seq i))
    (hΛ : Tendsto Λ_seq l (𝓝 Λ))
    (hconv : TendstoSetLocallyInMeasure (volume : Measure E) E_seq l E₀) :
    IsFractionalAlmostMinimalOn s Λ (ball x₀ r) E₀ :=
  isFractionalAlmostMinimalOn_of_tendsto measurableSet_ball.nullMeasurableSet isBounded_ball
    hE₀ hPer hmin hΛ hconv
    (tendsto_nonlocalInteraction_ball_symmDiff_sdiff hs0 hs1 x₀ hr hconv)

/-- Unconditional convergence of localized fractional `s`-perimeters on any Euclidean ball
`ball x₀ r` (`0 ≤ r`, `0 < s < 1`) along a convergent family of almost minimizers. -/
theorem tendsto_fractionalPerimeter_ball_of_isFractionalAlmostMinimalOn {ι : Type*} {l : Filter ι}
    [l.NeBot] [l.IsCountablyGenerated] {s Λ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {Λ_seq : ι → ℝ}
    (x₀ : E) {r : ℝ} (hr : 0 ≤ r) {E₀ : Set E} {E_seq : ι → Set E}
    (hE₀ : NullMeasurableSet E₀ volume)
    (hmin : ∀ᶠ i in l, IsFractionalAlmostMinimalOn s (Λ_seq i) (ball x₀ r) (E_seq i))
    (hΛ : Tendsto Λ_seq l (𝓝 Λ))
    (hconv : TendstoSetLocallyInMeasure (volume : Measure E) E_seq l E₀) :
    Tendsto (fun i ↦ fractionalPerimeter s (E_seq i) (ball x₀ r)) l
      (𝓝 (fractionalPerimeter s E₀ (ball x₀ r))) :=
  tendsto_fractionalPerimeter_of_isFractionalAlmostMinimalOn measurableSet_ball.nullMeasurableSet
    isBounded_ball hE₀ hmin hΛ hconv
    (tendsto_nonlocalInteraction_ball_symmDiff_sdiff hs0 hs1 x₀ hr hconv)

/-- Unconditional sequential stability of global local fractional `Λ`-almost minimality on
`Set.univ` for `0 < s < 1`: if `E_i` are locally `Λ_i`-almost minimal on `Set.univ`, `Λ_i → Λ`,
`E_i → E₀` locally in measure, and `Per_s(E₀, ball 0 R) < ⊤` for all `R ≥ 0`, then `E₀` is
locally `Λ`-almost minimal on `Set.univ`. -/
theorem isFractionalLocallyAlmostMinimal_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {s Λ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {Λ_seq : ι → ℝ}
    {E₀ : Set E} {E_seq : ι → Set E}
    (hE₀ : NullMeasurableSet E₀ volume)
    (hPer : ∀ R : ℝ, 0 ≤ R → fractionalPerimeter s E₀ (ball (0 : E) R) < ⊤)
    (hmin : ∀ᶠ i in l, IsFractionalLocallyAlmostMinimal s (Λ_seq i) Set.univ (E_seq i))
    (hΛ : Tendsto Λ_seq l (𝓝 Λ))
    (hconv : TendstoSetLocallyInMeasure (volume : Measure E) E_seq l E₀) :
    IsFractionalLocallyAlmostMinimal s Λ Set.univ E₀ := by
  have hΛ0 : 0 ≤ Λ := ge_of_tendsto hΛ (hmin.mono fun _ h ↦ h.1)
  refine ⟨hΛ0, hE₀, fun K hKopen hKbdd _ ↦ ?_⟩
  obtain ⟨R, hR⟩ := hKbdd.subset_ball (0 : E)
  let R' : ℝ := max R 0
  have hKR' : K ⊆ ball (0 : E) R' := hR.trans (ball_subset_ball (le_max_left R 0))
  have hmin_ball : ∀ᶠ i in l,
      IsFractionalAlmostMinimalOn s (Λ_seq i) (ball (0 : E) R') (E_seq i) :=
    hmin.mono fun i hi ↦ hi.2.2 (ball (0 : E) R') isOpen_ball isBounded_ball (subset_univ _)
  have hE₀_ball : IsFractionalAlmostMinimalOn s Λ (ball (0 : E) R') E₀ :=
    isFractionalAlmostMinimalOn_ball_of_tendsto hs0 hs1 0 (le_max_right R 0) hE₀
      (hPer R' (le_max_right R 0)) hmin_ball hΛ hconv
  exact hE₀_ball.mono_domain hKopen.measurableSet.nullMeasurableSet
    measurableSet_ball.nullMeasurableSet hKR'

end Stability

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Non-vacuity witness for `TendstoSetLocallyInMeasure`: on any nontrivial space `E`, shrinking
balls `ball 0 (1 / (k + 1))` converge locally in measure to `∅`. -/
theorem tendstoSetLocallyInMeasure_ball_inv_empty [Nontrivial E] :
    TendstoSetLocallyInMeasure (volume : Measure E)
      (fun k : ℕ ↦ ball (0 : E) ((k + 1 : ℝ)⁻¹)) atTop ∅ := by
  rw [tendstoSetLocallyInMeasure_iff_isBounded]
  intro B _
  have hball : Tendsto (fun k : ℕ ↦ (volume : Measure E) (ball (0 : E) ((k + 1 : ℝ)⁻¹)))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹) ^ Module.finrank ℝ E) atTop (𝓝 0) := by
      have hdim : 0 < Module.finrank ℝ E := Module.finrank_pos
      have hinv : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [zero_pow hdim.ne'] using hinv.pow (Module.finrank ℝ E)
    have hvol : (fun k : ℕ ↦ (volume : Measure E) (ball (0 : E) ((k + 1 : ℝ)⁻¹))) =
        fun k : ℕ ↦ ENNReal.ofReal (((k + 1 : ℝ)⁻¹) ^ Module.finrank ℝ E) *
          volume (ball (0 : E) 1) := by
      ext k
      exact Measure.addHaar_ball_of_pos volume 0 (inv_pos.mpr (by positivity))
    rw [hvol]
    simpa using ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal hpow) (Or.inr measure_ball_lt_top.ne)
      (tendsto_const_nhds (x := volume (ball (0 : E) 1))) (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hball
    (fun _ ↦ zero_le) fun k ↦ ?_
  have hsub : (ball (0 : E) ((k + 1 : ℝ)⁻¹) ∆ ∅) ∩ B ⊆ ball (0 : E) ((k + 1 : ℝ)⁻¹) :=
    fun _ hx ↦ by simpa [Set.mem_symmDiff] using hx.1
  exact measure_mono hsub

/-- Negative witness for `TendstoSetLocallyInMeasure`: on any nontrivial space `E`, the constant
sequence `Set.univ` does not converge locally in measure to `∅`. -/
theorem not_tendstoSetLocallyInMeasure_univ_empty :
    ¬ TendstoSetLocallyInMeasure (volume : Measure E)
      (fun _ : ℕ ↦ (Set.univ : Set E)) atTop ∅ := by
  intro h
  have h1 := h (closedBall (0 : E) 1) (isCompact_closedBall 0 1)
  have hconst : (fun _ : ℕ ↦ (volume : Measure E) ((Set.univ ∆ ∅) ∩ closedBall (0 : E) 1)) =
      fun _ : ℕ ↦ volume (closedBall (0 : E) 1) := by
    ext _
    congr 1
    ext x
    simp [Set.mem_symmDiff]
  rw [hconst] at h1
  have hzero : volume (closedBall (0 : E) 1) = 0 := tendsto_nhds_unique tendsto_const_nhds h1
  have hpos : 0 < volume (ball (0 : E) 1) :=
    isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩
  exact (hpos.trans_le (measure_mono ball_subset_closedBall)).ne' hzero

/-- Active witness for `isFractionalAlmostMinimalOn_ball_of_tendsto` on any finite-dimensional real
inner product space `E` with `0 < s < 1`: a convergent sequence of `((k + 1)⁻¹)`-almost minimal
empty sets produces a `0`-minimizer in `ball 0 1` with converging fractional perimeter. -/
theorem isFractionalAlmostMinimalOn_ball_of_tendsto_witness
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    IsFractionalAlmostMinimalOn s 0 (ball (0 : E) 1) ∅ ∧
      Tendsto (fun _ : ℕ ↦ fractionalPerimeter s (∅ : Set E) (ball (0 : E) 1))
        atTop (𝓝 (fractionalPerimeter s (∅ : Set E) (ball (0 : E) 1))) := by
  have hΛ : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hmin : ∀ᶠ k : ℕ in atTop,
      IsFractionalAlmostMinimalOn s ((k + 1 : ℝ)⁻¹) (ball (0 : E) 1) ∅ :=
    Eventually.of_forall fun k ↦ isFractionalAlmostMinimalOn_empty (by positivity) _
  exact ⟨isFractionalAlmostMinimalOn_ball_of_tendsto hs0 hs1 0 zero_le_one
      MeasurableSet.empty.nullMeasurableSet (by simp) hmin hΛ
      (tendstoSetLocallyInMeasure_const volume atTop ∅),
    tendsto_fractionalPerimeter_ball_of_isFractionalAlmostMinimalOn hs0 hs1 0 zero_le_one
      MeasurableSet.empty.nullMeasurableSet hmin hΛ
      (tendstoSetLocallyInMeasure_const volume atTop ∅)⟩

end Witnesses

end MeasureTheory

end
