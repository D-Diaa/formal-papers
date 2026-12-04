/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.RealKernelEstimates

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Proof-Free Heat Kernel Slices and Joint Kernel Measurability

Provides the proof-free `Lp ℂ 2 μ` heat kernel slice `MeasureTheory.kernelSliceLp` and proves exact
joint measurability on `Y × Y` of `(x, y) ↦ ⟪kernelSliceLp μ P s x, T (kernelSliceLp μ P s y)⟫_ℂ`
for any bounded linear operator `T` on `Lp ℂ 2 μ` under `(D)`, `(UG)`, and `IsSemigroupKernel`,
without assuming `[BorelSpace Y]` or `[SeparableSpace Y]`.

## Main definitions and results

* `MeasureTheory.kernelSliceLp`: canonical `Lp ℂ 2 μ` slice `x ↦ (P t x y : ℂ)` (defaulting to `0`
  when not in `L²(μ)`), agreeing with `realKernelLp` under `(D)`, `(UG)`, and `IsSemigroupKernel`.
* `MeasureTheory.measurable_uncurry_inner_kernelSliceLp`: exact joint measurability of
  `(x, y) ↦ ⟪kernelSliceLp μ P s x, T (kernelSliceLp μ P s y)⟫_ℂ` on `Y × Y`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Topology Real
open Filter Metric Set TauCeti PaperLib.Spectral PaperLib.MeasureTheory

namespace MeasureTheory

section KernelSlice

variable {Y : Type*} [MeasurableSpace Y]

/-- Canonical `Lp ℂ 2 μ` slice of a real kernel family `P` at time `t` and basepoint `y`
(defaulting to `0` when the slice does not lie in `L²(μ)`). -/
def kernelSliceLp (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (t : ℝ) (y : Y) : Lp ℂ 2 μ := by
  classical
  exact if h : MemLp (fun x ↦ (P t x y : ℂ)) 2 μ then h.toLp (fun x ↦ (P t x y : ℂ)) else 0

/-- Definitional unfolding of `MeasureTheory.kernelSliceLp`. -/
theorem kernelSliceLp_def (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (t : ℝ) (y : Y) :
    kernelSliceLp μ P t y =
      @dite _ (MemLp (fun x ↦ (P t x y : ℂ)) 2 μ) (Classical.propDecidable _)
        (fun h ↦ h.toLp (fun x ↦ (P t x y : ℂ))) (fun _ ↦ 0) :=
  rfl

/-- When the kernel slice lies in `L²(μ)`, `kernelSliceLp` equals `MemLp.toLp`. -/
theorem kernelSliceLp_of_memLp {μ : Measure Y} {P : ℝ → Y → Y → ℝ} {t : ℝ} {y : Y}
    (h : MemLp (fun x ↦ (P t x y : ℂ)) 2 μ) :
    kernelSliceLp μ P t y = h.toLp (fun x ↦ (P t x y : ℂ)) := by
  classical
  simp only [kernelSliceLp_def, h, ↓reduceDIte]

/-- Almost-everywhere representative of `kernelSliceLp` when the slice lies in `L²(μ)`. -/
theorem kernelSliceLp_coe_ae_of_memLp {μ : Measure Y} {P : ℝ → Y → Y → ℝ} {t : ℝ} {y : Y}
    (h : MemLp (fun x ↦ (P t x y : ℂ)) 2 μ) :
    (kernelSliceLp μ P t y : Y → ℂ) =ᵐ[μ] fun x ↦ (P t x y : ℂ) := by
  rw [kernelSliceLp_of_memLp h]
  exact h.coeFn_toLp

end KernelSlice

section JointMeasurability

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

/-- Under `(D)`, `(UG)`, and measurability of slices, `kernelSliceLp` agrees with `realKernelLp`. -/
theorem kernelSliceLp_eq_realKernelLp {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    {t : ℝ} (ht : 0 < t) (y : Y) (hm : Measurable (fun x ↦ P t x y)) :
    kernelSliceLp μ P t y = realKernelLp hD hUG ht y hm :=
  kernelSliceLp_of_memLp (hUG.memLp_two_kernel hD ht y hm)

/-- Almost-everywhere pointwise representative of `kernelSliceLp` under `(D)` and `(UG)`. -/
theorem kernelSliceLp_coe_ae {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    {t : ℝ} (ht : 0 < t) (y : Y) (hm : Measurable (fun x ↦ P t x y)) :
    (kernelSliceLp μ P t y : Y → ℂ) =ᵐ[μ] fun x ↦ (P t x y : ℂ) :=
  kernelSliceLp_coe_ae_of_memLp (hUG.memLp_two_kernel hD ht y hm)

/-- Inner product against `kernelSliceLp` computes the Bochner integral against the real kernel. -/
theorem inner_kernelSliceLp {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    {t : ℝ} (ht : 0 < t) (y : Y) (hm : Measurable (fun x ↦ P t x y)) (v : Lp ℂ 2 μ) :
    ⟪kernelSliceLp μ P t y, v⟫_ℂ = ∫ x, (P t x y : ℂ) * (v : Y → ℂ) x ∂μ := by
  rw [kernelSliceLp_eq_realKernelLp hD hUG ht y hm]
  exact inner_realKernelLp hD hUG ht y hm v

private lemma exists_countable_measurableSet_prod {α β : Type*} [mα : MeasurableSpace α]
    [mβ : MeasurableSpace β] {S : Set (α × β)} (hS : MeasurableSet S) :
    ∃ ℬ : Set (Set β), ℬ.Countable ∧ (∀ B ∈ ℬ, MeasurableSet B) ∧
      @MeasurableSet (α × β) (mα.prod (MeasurableSpace.generateFrom ℬ)) S := by
  let C : Set (Set (α × β)) :=
    Set.image2 (· ×ˢ ·) {A : Set α | MeasurableSet A} {B : Set β | MeasurableSet B}
  have hS' : @MeasurableSet (α × β) (MeasurableSpace.generateFrom C) S := by
    rwa [generateFrom_prod]
  refine MeasurableSpace.generateFrom_induction C
    (p := fun S _ ↦ ∃ ℬ : Set (Set β), ℬ.Countable ∧ (∀ B ∈ ℬ, MeasurableSet B) ∧
      @MeasurableSet (α × β) (mα.prod (MeasurableSpace.generateFrom ℬ)) S)
    ?_ ?_ ?_ ?_ S hS'
  · rintro _ ⟨A, hA, B, hB, rfl⟩ _
    refine ⟨{B}, Set.countable_singleton B, fun B' hB' ↦ by rwa [Set.mem_singleton_iff.mp hB'], ?_⟩
    exact @MeasurableSet.prod α β mα (MeasurableSpace.generateFrom {B}) A B hA
      (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton B))
  · exact ⟨∅, Set.countable_empty, fun _ h ↦ False.elim h,
      @MeasurableSet.empty (α × β) (mα.prod (MeasurableSpace.generateFrom ∅))⟩
  · rintro T _ ⟨ℬ, hℬc, hℬm, hTm⟩
    exact ⟨ℬ, hℬc, hℬm, hTm.compl⟩
  · intro f _ hf
    choose ℬ hℬc hℬm hfm using hf
    refine ⟨⋃ n, ℬ n, Set.countable_iUnion hℬc, fun B hB ↦ ?_, ?_⟩
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hB
      exact hℬm n B hn
    · refine @MeasurableSet.iUnion (α × β) _ (mα.prod (MeasurableSpace.generateFrom (⋃ k, ℬ k))) _
        _ fun n ↦ ?_
      exact (MeasurableSpace.prod_mono le_rfl
        (MeasurableSpace.generateFrom_mono (Set.subset_iUnion ℬ n))) _ (hfm n)

private lemma exists_countable_measurable_slices {α β : Type*} [mα : MeasurableSpace α]
    [mβ : MeasurableSpace β] {F : α × β → ℝ} (hF : Measurable F) :
    ∃ ℬ : Set (Set β), ℬ.Countable ∧ (∀ B ∈ ℬ, MeasurableSet B) ∧
      ∀ x : α, @Measurable β ℝ (MeasurableSpace.generateFrom ℬ) _ (fun y ↦ F (x, y)) := by
  obtain ⟨U, hUc, -, hUb⟩ := TopologicalSpace.exists_countable_basis ℝ
  have hpre : ∀ u : U, ∃ ℬ : Set (Set β), ℬ.Countable ∧ (∀ B ∈ ℬ, MeasurableSet B) ∧
      @MeasurableSet (α × β) (mα.prod (MeasurableSpace.generateFrom ℬ)) (F ⁻¹' u.1) := fun u ↦
    exists_countable_measurableSet_prod (hF (hUb.isOpen u.2).measurableSet)
  choose ℬ hℬc hℬm hℬu using hpre
  have : Countable U := hUc.to_subtype
  refine ⟨⋃ u : U, ℬ u, Set.countable_iUnion hℬc, fun B hB ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hB
    exact hℬm u B hu
  · let m₀ : MeasurableSpace β := MeasurableSpace.generateFrom (⋃ u : U, ℬ u)
    have hF_prod : @Measurable (α × β) ℝ (mα.prod m₀) _ F := by
      have hbor : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom U := by
        rw [BorelSpace.measurable_eq (α := ℝ)]
        exact hUb.borel_eq_generateFrom
      intro s hs
      have hs' : @MeasurableSet ℝ (MeasurableSpace.generateFrom U) s := by rwa [← hbor]
      refine MeasurableSpace.generateFrom_induction U
        (p := fun s _ ↦ @MeasurableSet (α × β) (mα.prod m₀) (F ⁻¹' s))
        ?_ ?_ ?_ ?_ s hs'
      · intro u hu _
        exact (MeasurableSpace.prod_mono le_rfl
          (MeasurableSpace.generateFrom_mono (Set.subset_iUnion ℬ ⟨u, hu⟩))) _ (hℬu ⟨u, hu⟩)
      · exact @MeasurableSet.empty (α × β) (mα.prod m₀)
      · intro _ _ ht; exact ht.compl
      · intro f _ hf
        rw [Set.preimage_iUnion]
        exact @MeasurableSet.iUnion (α × β) _ (mα.prod m₀) _ _ hf
    have hmk : @Measurable β (α × β) m₀ (mα.prod m₀) (fun y ↦ (x, y)) := by
      let _ : MeasurableSpace β := m₀
      exact measurable_const.prodMk measurable_id
    exact hF_prod.comp hmk

private def indicatorLp {α : Type*} [MeasurableSpace α] (μ : Measure α) (s : Set α) :
    Lp ℂ 2 μ := by
  classical
  exact if h : MeasurableSet s ∧ μ s < ⊤ then
    (memLp_indicator_const 2 h.1.nullMeasurableSet (1 : ℂ) (Or.inr h.2.ne)).toLp
      (s.indicator fun _ ↦ (1 : ℂ))
  else 0

private lemma indicatorLp_coe_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    (hs : MeasurableSet s) (hfin : μ s < ⊤) :
    (indicatorLp μ s : α → ℂ) =ᵐ[μ] s.indicator fun _ ↦ (1 : ℂ) := by
  classical
  have h : MeasurableSet s ∧ μ s < ⊤ := ⟨hs, hfin⟩
  simp only [indicatorLp, h]
  exact (memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℂ) (Or.inr hfin.ne)).coeFn_toLp

private lemma exists_simpleFunc_approx {α : Type*} (m₀ : MeasurableSpace α) {g : α → ℂ}
    (hg : @Measurable α ℂ m₀ _ g) :
    ∃ sf : ℕ → α → ℂ,
      (∀ n, ∃ s : Finset ℂ, (∀ x, sf n x ∈ s) ∧ ∀ c ∈ s, @MeasurableSet α m₀ (sf n ⁻¹' {c})) ∧
      (∀ n x, ‖sf n x‖ ≤ 2 * ‖g x‖) ∧ ∀ x, Tendsto (fun n ↦ sf n x) atTop (𝓝 (g x)) := by
  let _ : MeasurableSpace α := m₀
  refine ⟨fun n x ↦ SimpleFunc.approxOn g hg Set.univ 0 (Set.mem_univ 0) n x,
    fun n ↦ ⟨(SimpleFunc.approxOn g hg Set.univ 0 (Set.mem_univ 0) n).range,
      fun x ↦ SimpleFunc.mem_range_self _ x,
      fun c _ ↦ SimpleFunc.measurableSet_fiber _ c⟩,
    fun n x ↦ by
      have h := SimpleFunc.norm_approxOn_zero_le hg (Set.mem_univ 0) x n
      linarith,
    fun x ↦ SimpleFunc.tendsto_approxOn hg (Set.mem_univ 0) (by simp)⟩

private lemma separableSpace_topologicalClosure_span_countable {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {G : Set H} (hGc : G.Countable) :
    TopologicalSpace.SeparableSpace ((Submodule.span ℂ G).topologicalClosure) := by
  have : Countable G := hGc.to_subtype
  let Qℂ : Set ℂ := Set.range fun q : ℚ × ℚ ↦ (q.1 : ℂ) + (q.2 : ℂ) * Complex.I
  have hQℂ_dense : Dense Qℂ := by
    rw [Metric.dense_iff]
    intro z r hr
    obtain ⟨a, ha⟩ := Rat.denseRange_cast.exists_dist_lt z.re (half_pos hr)
    obtain ⟨b, hb⟩ := Rat.denseRange_cast.exists_dist_lt z.im (half_pos hr)
    refine ⟨(a : ℂ) + (b : ℂ) * Complex.I, ?_, ⟨(a, b), rfl⟩⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hre : ((a : ℂ) + (b : ℂ) * Complex.I - z).re = (a : ℝ) - z.re := by simp
    have him : ((a : ℂ) + (b : ℂ) * Complex.I - z).im = (b : ℝ) - z.im := by simp
    have hle := Complex.norm_le_abs_re_add_abs_im ((a : ℂ) + (b : ℂ) * Complex.I - z)
    rw [hre, him, abs_sub_comm (a : ℝ), abs_sub_comm (b : ℝ)] at hle
    rw [Real.dist_eq] at ha hb
    linarith
  let D : Set H := Set.range fun l : List ((ℚ × ℚ) × G) ↦
    (l.map fun p ↦ ((p.1.1 : ℂ) + (p.1.2 : ℂ) * Complex.I) • p.2.1).sum
  have hDc : D.Countable := Set.countable_range _
  let V : Submodule ℂ H := (Submodule.span ℂ G).topologicalClosure
  have hDV : D ⊆ (V : Set H) := by
    rintro _ ⟨l, rfl⟩
    refine Submodule.le_topologicalClosure _ ?_
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span a.2.2)) ih
  have hD_add : ∀ x ∈ D, ∀ y ∈ D, x + y ∈ D := by
    rintro _ ⟨lx, rfl⟩ _ ⟨ly, rfl⟩
    refine ⟨lx ++ ly, ?_⟩
    dsimp only
    rw [List.map_append, List.sum_append]
  have hD_qsmul : ∀ q ∈ Qℂ, ∀ x ∈ D, q • x ∈ D := by
    rintro _ ⟨⟨a, b⟩, rfl⟩ _ ⟨l, rfl⟩
    refine ⟨l.map fun p ↦ ((a * p.1.1 - b * p.1.2, a * p.1.2 + b * p.1.1), p.2), ?_⟩
    dsimp only
    induction l with
    | nil => simp
    | cons p t ih =>
      simp only [List.map_cons, List.sum_cons, smul_add, ih, smul_smul]
      congr 2
      push_cast; ring_nf; rw [Complex.I_sq]; ring
  let W : Submodule ℂ H :=
    { carrier := closure D
      zero_mem' := subset_closure ⟨[], by simp⟩
      add_mem' := fun {x y} hx hy ↦ by
        have h1 : (x, y) ∈ closure (D ×ˢ D) := by rw [closure_prod_eq]; exact ⟨hx, hy⟩
        exact (image_closure_subset_closure_image continuous_add ⟨(x, y), h1, rfl⟩) |>
          fun h ↦ closure_mono (by rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; exact hD_add u hu v hv) h
      smul_mem' := fun c {x} hx ↦ by
        have h1 : (c, x) ∈ closure (Qℂ ×ˢ D) := by
          rw [closure_prod_eq, hQℂ_dense.closure_eq]; exact ⟨Set.mem_univ c, hx⟩
        exact (image_closure_subset_closure_image continuous_smul ⟨(c, x), h1, rfl⟩) |>
          fun h ↦ closure_mono (by rintro _ ⟨⟨q, u⟩, ⟨hq, hu⟩, rfl⟩; exact hD_qsmul q hq u hu) h }
  have hV_sub : (V : Set H) ⊆ closure D := by
    have hspan : Submodule.span ℂ G ≤ W := Submodule.span_le.mpr fun g hg ↦
      subset_closure ⟨[((1, 0), ⟨g, hg⟩)], by simp⟩
    exact closure_minimal hspan isClosed_closure
  refine ⟨⟨Subtype.val ⁻¹' D, hDc.preimage Subtype.val_injective, ?_⟩⟩
  rw [dense_iff_closure_eq]
  ext ⟨x, hx⟩
  simp only [Set.mem_univ, iff_true]
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  have himg : (Subtype.val : V → H) '' (Subtype.val ⁻¹' D) = D :=
    Set.image_preimage_eq_iff.mpr (by simpa [Subtype.range_coe] using hDV)
  change x ∈ closure ((Subtype.val : V → H) '' (Subtype.val ⁻¹' D))
  rw [himg]
  exact hV_sub hx

private lemma exists_separable_submodule_of_countable_gen {α : Type*} [mα : MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {ℬ : Set (Set α)} (hℬc : ℬ.Countable)
    (hℬm : ∀ B ∈ ℬ, MeasurableSet B) :
    ∃ V : Submodule ℂ (Lp ℂ 2 μ), IsClosed (V : Set (Lp ℂ 2 μ)) ∧
      TopologicalSpace.SeparableSpace V ∧
      ∀ (f : Lp ℂ 2 μ) (g : α → ℂ),
        @Measurable α ℂ (MeasurableSpace.generateFrom ℬ) _ g → (f : α → ℂ) =ᵐ[μ] g → f ∈ V := by
  classical
  have : Countable ℬ := hℬc.to_subtype
  let E : ℕ → Set α := spanningSets μ
  have hEm : ∀ n, MeasurableSet (E n) := measurableSet_spanningSets μ
  have hEf : ∀ n, μ (E n) < ⊤ := measure_spanningSets_lt_top μ
  let eval : Finset ℬ → Set α := fun s ↦ ⋂ b ∈ s, b.1
  let G : Set (Lp ℂ 2 μ) := Set.range fun p : ℕ × Finset ℬ ↦ indicatorLp μ (eval p.2 ∩ E p.1)
  let V : Submodule ℂ (Lp ℂ 2 μ) := (Submodule.span ℂ G).topologicalClosure
  have hVc : IsClosed (V : Set (Lp ℂ 2 μ)) := Submodule.isClosed_topologicalClosure _
  have hVsep : TopologicalSpace.SeparableSpace V :=
    separableSpace_topologicalClosure_span_countable (Set.countable_range _)
  have hm₀_le : MeasurableSpace.generateFrom ℬ ≤ mα := MeasurableSpace.generateFrom_le hℬm
  have hind_mem : ∀ (n : ℕ) (B : Set α), @MeasurableSet α (MeasurableSpace.generateFrom ℬ) B →
      indicatorLp μ (B ∩ E n) ∈ V := by
    intro n
    let 𝒜 : Set (Set α) := Set.range eval
    have h𝒜_eq : MeasurableSpace.generateFrom ℬ = MeasurableSpace.generateFrom 𝒜 := by
      refine le_antisymm ?_ ?_
      · exact MeasurableSpace.generateFrom_mono fun B hB ↦ ⟨{⟨B, hB⟩}, by
          ext x; simp only [eval, Finset.mem_singleton, Set.mem_iInter, Subtype.forall]
          exact ⟨fun h ↦ h B hB rfl, fun h _ _ hi ↦ by cases hi; exact h⟩⟩
      · refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨s, rfl⟩
        exact @MeasurableSet.biInter _ _ (MeasurableSpace.generateFrom ℬ) _ _ s.countable_toSet
          fun b _ ↦ MeasurableSpace.measurableSet_generateFrom b.2
    have h𝒜_pi : IsPiSystem 𝒜 := by
      rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ _
      exact ⟨s₁ ∪ s₂, by ext x; simp [eval, or_imp, forall_and]⟩
    intro B hB
    refine @MeasurableSpace.induction_on_inter α (MeasurableSpace.generateFrom ℬ)
      (fun S _ ↦ indicatorLp μ (S ∩ E n) ∈ V) 𝒜 h𝒜_eq h𝒜_pi ?_ ?_ ?_ ?_ B hB
    · have h0 : indicatorLp μ (∅ ∩ E n) = 0 := by
        ext1
        filter_upwards [indicatorLp_coe_ae (MeasurableSet.empty.inter (hEm n)) (by simp),
          Lp.coeFn_zero ℂ 2 μ] with x h1 h2
        rw [h1, h2]; simp
      rw [h0]; exact V.zero_mem
    · rintro _ ⟨s, rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(n, s), rfl⟩)
    · intro S hSm hSV
      have hSm' : MeasurableSet S := hm₀_le S hSm
      have hE_mem : indicatorLp μ (E n) ∈ V := by
        have h1 : E n = eval ∅ ∩ E n := by simp [eval]
        rw [h1]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(n, ∅), rfl⟩)
      have heq : indicatorLp μ (Sᶜ ∩ E n) = indicatorLp μ (E n) - indicatorLp μ (S ∩ E n) := by
        ext1
        filter_upwards [indicatorLp_coe_ae (hSm'.compl.inter (hEm n))
            ((measure_mono Set.inter_subset_right).trans_lt (hEf n)),
          indicatorLp_coe_ae (hEm n) (hEf n),
          indicatorLp_coe_ae (hSm'.inter (hEm n))
            ((measure_mono Set.inter_subset_right).trans_lt (hEf n)),
          Lp.coeFn_sub (indicatorLp μ (E n)) (indicatorLp μ (S ∩ E n))] with x h1 h2 h3 h4
        rw [h1, h4, Pi.sub_apply, h2, h3]
        by_cases hxE : x ∈ E n <;> by_cases hxS : x ∈ S <;> simp [hxE, hxS]
      rw [heq]
      exact V.sub_mem hE_mem hSV
    · intro f hdisj hfm hfV
      have hfm' : ∀ k, MeasurableSet (f k) := fun k ↦ hm₀_le _ (hfm k)
      have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, indicatorLp μ (f k ∩ E n))
          atTop (𝓝 (indicatorLp μ ((⋃ k, f k) ∩ E n))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hsq : Tendsto (fun N : ℕ ↦
            ‖(∑ k ∈ Finset.range N, indicatorLp μ (f k ∩ E n)) -
              indicatorLp μ ((⋃ k, f k) ∩ E n)‖ ^ 2) atTop (𝓝 0) := by
          have hfinU : μ ((⋃ k, f k) ∩ E n) < ⊤ :=
            (measure_mono Set.inter_subset_right).trans_lt (hEf n)
          let gN : ℕ → α → ℝ := fun N x ↦
            (((⋃ k, f k) \ ⋃ k ∈ Finset.range N, f k) ∩ E n).indicator (fun _ ↦ (1 : ℝ)) x
          have hset : ∀ N : ℕ,
              ‖(∑ k ∈ Finset.range N, indicatorLp μ (f k ∩ E n)) -
                indicatorLp μ ((⋃ k, f k) ∩ E n)‖ ^ 2 = ∫ x, gN N x ∂μ := by
            intro N
            rw [lp_norm_sq_eq_integral]
            have hsum_ae : ((∑ k ∈ Finset.range N, indicatorLp μ (f k ∩ E n) : Lp ℂ 2 μ) : α → ℂ)
                =ᵐ[μ] fun x ↦ ∑ k ∈ Finset.range N, (f k ∩ E n).indicator (fun _ ↦ (1 : ℂ)) x := by
              induction N with
              | zero =>
                filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
                simp only [Finset.range_zero, Finset.sum_empty]
                exact hx
              | succ N ih =>
                rw [Finset.sum_range_succ]
                filter_upwards [Lp.coeFn_add (∑ k ∈ Finset.range N, indicatorLp μ (f k ∩ E n))
                    (indicatorLp μ (f N ∩ E n)), ih,
                  indicatorLp_coe_ae ((hfm' N).inter (hEm n))
                    ((measure_mono Set.inter_subset_right).trans_lt (hEf n))] with x h1 h2 h3
                rw [h1, Pi.add_apply, h2, h3, Finset.sum_range_succ]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_sub (∑ k ∈ Finset.range N, indicatorLp μ (f k ∩ E n))
                (indicatorLp μ ((⋃ k, f k) ∩ E n)), hsum_ae,
              indicatorLp_coe_ae ((MeasurableSet.iUnion hfm').inter (hEm n)) hfinU] with x h1 h2 h3
            rw [h1, Pi.sub_apply, h2, h3]
            dsimp only [gN]
            by_cases hxE : x ∈ E n
            · by_cases hxU : x ∈ ⋃ k, f k
              · obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hxU
                have hsum_val : (∑ k ∈ Finset.range N,
                    (f k ∩ E n).indicator (fun _ ↦ (1 : ℂ)) x) = if k₀ < N then 1 else 0 := by
                  split_ifs with hkN
                  · rw [Finset.sum_eq_single k₀]
                    · simp [hk₀, hxE]
                    · intro k _ hkne
                      simp [Set.disjoint_left.mp (hdisj hkne.symm) hk₀]
                    · intro hnot; exact absurd (Finset.mem_range.mpr hkN) hnot
                  · refine Finset.sum_eq_zero fun k hk ↦ ?_
                    have hkne : k ≠ k₀ := fun h ↦ hkN (h ▸ Finset.mem_range.mp hk)
                    simp [Set.disjoint_left.mp (hdisj hkne.symm) hk₀]
                rw [hsum_val, Set.indicator_of_mem (Set.mem_inter hxU hxE)]
                by_cases hkN : k₀ < N
                · simp only [hkN, ↓reduceIte, sub_self, norm_zero, zero_pow two_ne_zero]
                  have hmem : x ∈ ⋃ k ∈ Finset.range N, f k :=
                    Set.mem_biUnion (Finset.mem_range.mpr hkN) hk₀
                  exact (Set.indicator_of_notMem
                    (s := ((⋃ k, f k) \ ⋃ k ∈ Finset.range N, f k) ∩ E n)
                    (fun h ↦ h.1.2 hmem) (fun _ ↦ (1 : ℝ))).symm
                · simp only [hkN, ↓reduceIte, zero_sub, norm_neg, norm_one, one_pow]
                  have hxnlt : x ∉ ⋃ k ∈ Finset.range N, f k := by
                    intro hmem
                    rcases Set.mem_iUnion₂.mp hmem with ⟨k, hk, hxk⟩
                    have hne : k ≠ k₀ := fun h ↦ hkN (h ▸ Finset.mem_range.mp hk)
                    exact Set.disjoint_left.mp (hdisj hne) hxk hk₀
                  exact (Set.indicator_of_mem
                    (s := ((⋃ k, f k) \ ⋃ k ∈ Finset.range N, f k) ∩ E n)
                    ⟨⟨hxU, hxnlt⟩, hxE⟩ (fun _ ↦ (1 : ℝ))).symm
              · have h0 : (∑ k ∈ Finset.range N, (f k ∩ E n).indicator (fun _ ↦ (1 : ℂ)) x) = 0 :=
                  Finset.sum_eq_zero fun k _ ↦ by
                    simp [show x ∉ f k from fun h ↦ hxU (Set.mem_iUnion.mpr ⟨k, h⟩)]
                simp [h0, hxU]
            · simp [hxE]
          simp_rw [hset]
          have hdct := tendsto_integral_of_dominated_convergence
            (F := gN) (f := fun _ : α ↦ (0 : ℝ))
            (bound := fun x ↦ (E n).indicator (fun _ ↦ (1 : ℝ)) x)
            (fun N ↦ (measurable_const.indicator
              (((MeasurableSet.iUnion hfm').diff
                (MeasurableSet.biUnion (Finset.range N).countable_toSet fun k _ ↦ hfm' k)).inter
                  (hEm n))).aestronglyMeasurable)
            ((integrableOn_const (μ := μ) (C := (1 : ℝ)) (hs := (hEf n).ne)).integrable_indicator
              (hEm n))
            (fun N ↦ .of_forall fun x ↦ by
              dsimp only [gN]
              rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
              by_cases hxE : x ∈ E n
              · rw [Set.indicator_of_mem hxE]
                by_cases hmem : x ∈ ((⋃ k, f k) \ ⋃ k ∈ Finset.range N, f k) ∩ E n
                · rw [Set.indicator_of_mem hmem]
                · rw [Set.indicator_of_notMem hmem]; exact zero_le_one
              · simp [hxE])
            (.of_forall fun x ↦ by
              dsimp only [gN]
              by_cases hxU : x ∈ ⋃ k, f k
              · obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hxU
                refine tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun N hN ↦ ?_
                have hmem : x ∈ ⋃ k ∈ Finset.range N, f k :=
                  Set.mem_biUnion (Finset.mem_range.mpr (by omega)) hk₀
                exact Set.indicator_of_notMem
                  (s := ((⋃ k, f k) \ ⋃ k ∈ Finset.range N, f k) ∩ E n)
                  (fun h ↦ h.1.2 hmem) _
              · exact tendsto_const_nhds.congr fun N ↦ by simp [hxU])
          simpa only [integral_zero] using hdct
        simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
      exact hVc.mem_of_tendsto htend (Eventually.of_forall fun N ↦ V.sum_mem fun k _ ↦ hfV k)
  refine ⟨V, hVc, hVsep, fun f g hg hfg ↦ ?_⟩
  have hg_mem : MemLp g 2 μ := (Lp.memLp f).ae_eq hfg
  have hg_sq : Integrable (fun x ↦ ‖g x‖ ^ 2) μ := hg_mem.norm.integrable_sq
  obtain ⟨sf, hsf_fin, hsf_norm, hsf_tend⟩ :=
    exists_simpleFunc_approx (MeasurableSpace.generateFrom ℬ) hg
  have hsf_meas : ∀ n, Measurable (sf n) := fun n ↦ by
    obtain ⟨s, hs_mem, hs_fib⟩ := hsf_fin n
    intro T _
    have heq : sf n ⁻¹' T = ⋃ c ∈ s, if c ∈ T then sf n ⁻¹' {c} else ∅ := by
      ext x; simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
      constructor
      · intro hx; exact ⟨sf n x, hs_mem x, by simp [hx]⟩
      · rintro ⟨c, -, hc⟩
        split_ifs at hc with hT'
        · rw [Set.mem_preimage, Set.mem_singleton_iff] at hc; rwa [hc]
        · exact False.elim hc
    rw [heq]
    refine MeasurableSet.biUnion s.countable_toSet fun c hc ↦ ?_
    split_ifs
    · exact hm₀_le _ (hs_fib c hc)
    · exact MeasurableSet.empty
  let uFn : ℕ → α → ℂ := fun n ↦ (E n).indicator (sf n)
  have hu_mem : ∀ n, MemLp (uFn n) 2 μ := fun n ↦
    (hg_mem.const_mul (2 : ℂ)).mono (((hsf_meas n).indicator (hEm n)).aestronglyMeasurable)
      (.of_forall fun x ↦ by
        simp only [norm_mul, Complex.norm_ofNat]
        by_cases hx : x ∈ E n
        · simpa [uFn, hx] using hsf_norm n x
        · simp [uFn, hx])
  let u : ℕ → Lp ℂ 2 μ := fun n ↦ (hu_mem n).toLp (uFn n)
  have huV : ∀ n, u n ∈ V := fun n ↦ by
    obtain ⟨s, hs_mem, hs_fib⟩ := hsf_fin n
    have heq : u n = ∑ c ∈ s, c • indicatorLp μ ((sf n ⁻¹' {c}) ∩ E n) := by
      ext1
      have hfib' : ∀ c ∈ s, MeasurableSet (sf n ⁻¹' {c}) := fun c hc ↦ hm₀_le _ (hs_fib c hc)
      have hsum_ae : ((∑ c ∈ s, c • indicatorLp μ ((sf n ⁻¹' {c}) ∩ E n) : Lp ℂ 2 μ) : α → ℂ)
          =ᵐ[μ] fun x ↦ ∑ c ∈ s, c * ((sf n ⁻¹' {c}) ∩ E n).indicator (fun _ ↦ (1 : ℂ)) x := by
        clear hs_mem hs_fib
        induction s using Finset.cons_induction with
        | empty =>
          filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
          simp only [Finset.sum_empty]
          exact hx
        | cons c t hct ih =>
          rw [Finset.sum_cons]
          have hcm : MeasurableSet (sf n ⁻¹' {c}) := hfib' c (Finset.mem_cons_self c t)
          have ih' := ih (fun d hd ↦ hfib' d (Finset.mem_cons_of_mem hd))
          filter_upwards [Lp.coeFn_add (c • indicatorLp μ (sf n ⁻¹' {c} ∩ E n))
              (∑ d ∈ t, d • indicatorLp μ (sf n ⁻¹' {d} ∩ E n)),
            Lp.coeFn_smul c (indicatorLp μ (sf n ⁻¹' {c} ∩ E n)),
            indicatorLp_coe_ae (hcm.inter (hEm n))
              ((measure_mono Set.inter_subset_right).trans_lt (hEf n)), ih'] with x h1 h2 h3 h4
          rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Finset.sum_cons]
      filter_upwards [(hu_mem n).coeFn_toLp, hsum_ae] with x h1 h2
      rw [h1, h2]
      by_cases hxE : x ∈ E n
      · rw [show uFn n x = sf n x by simp [uFn, hxE], Finset.sum_eq_single (sf n x)]
        · simp [hxE]
        · intro c _ hne; simp [Set.mem_preimage, hne.symm]
        · intro hnot; exact absurd (hs_mem x) hnot
      · simp [uFn, hxE]
    rw [heq]
    exact V.sum_mem fun c hc ↦ V.smul_mem c (hind_mem n _ (hs_fib c hc))
  have hutend : Tendsto u atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun n ↦ ‖u n - f‖ ^ 2) atTop (𝓝 0) := by
      have hnorm : ∀ n, ‖u n - f‖ ^ 2 = ∫ x, ‖uFn n x - g x‖ ^ 2 ∂μ := fun n ↦ by
        rw [lp_norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (u n) f, (hu_mem n).coeFn_toLp, hfg] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      simp_rw [hnorm]
      simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
        (F := fun n x ↦ ‖uFn n x - g x‖ ^ 2) (f := fun _ : α ↦ (0 : ℝ))
        (fun x ↦ 9 * ‖g x‖ ^ 2)
        (fun n ↦ (((((hsf_meas n).indicator (hEm n)).sub
          (hg.mono hm₀_le le_rfl)).norm.pow_const 2)).aestronglyMeasurable)
        (hg_sq.const_mul 9)
        (fun n ↦ .of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hle : ‖uFn n x - g x‖ ≤ 3 * ‖g x‖ := by
            calc ‖uFn n x - g x‖ ≤ ‖uFn n x‖ + ‖g x‖ := norm_sub_le _ _
              _ ≤ 2 * ‖g x‖ + ‖g x‖ := by
                  gcongr; by_cases hx : x ∈ E n
                  · simpa [uFn, hx] using hsf_norm n x
                  · simp [uFn, hx]
              _ = 3 * ‖g x‖ := by ring
          nlinarith [norm_nonneg (uFn n x - g x), norm_nonneg (g x)])
        (.of_forall fun x ↦ by
          obtain ⟨N, hN⟩ := Set.mem_iUnion.mp (iUnion_spanningSets μ ▸ Set.mem_univ x)
          have hev : ∀ᶠ n in atTop, uFn n x = sf n x := by
            filter_upwards [eventually_ge_atTop N] with n hn
            exact Set.indicator_of_mem (monotone_spanningSets μ hn hN) _
          have ht : Tendsto (fun n ↦ uFn n x - g x) atTop (𝓝 0) := by
            simpa using (tendsto_sub_nhds_zero_iff.mpr (hsf_tend x)).congr'
              (hev.mono fun n hn ↦ by simp [hn])
          simpa using (ht.norm.pow 2))
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  exact hVc.mem_of_tendsto hutend (Eventually.of_forall huV)

private lemma countable_of_orthonormal {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [TopologicalSpace.SeparableSpace H] {v : ι → H}
    (hv : Orthonormal ℂ v) : Countable ι := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense H
  have : Countable D := hDc.to_subtype
  have hex : ∀ i : ι, ∃ d : D, d.1 ∈ Metric.ball (v i) (1 / 2 : ℝ) := fun i ↦ by
    obtain ⟨x, hxB, hxD⟩ := hDd.inter_open_nonempty (Metric.ball (v i) (1 / 2 : ℝ))
      isOpen_ball (nonempty_ball.mpr (by norm_num))
    exact ⟨⟨x, hxD⟩, hxB⟩
  choose d hd using hex
  have hinj : Function.Injective d := fun i j hij ↦ by
    by_contra hne
    have h1 := Metric.mem_ball.mp (hd i)
    have h2 : dist (d i).1 (v j) < 1 / 2 := hij ▸ Metric.mem_ball.mp (hd j)
    have hlt : dist (v i) (v j) < 1 := by linarith [dist_triangle_left (v i) (v j) (d i).1]
    have hsq : dist (v i) (v j) ^ 2 = 2 := by
      rw [dist_eq_norm, @norm_sub_sq ℂ H _ _ _ (v i) (v j), hv.1 i, hv.1 j, hv.2 hne]
      norm_num
    nlinarith [dist_nonneg (x := v i) (y := v j)]
  exact hinj.countable

/-- **Exact joint measurability of kernel bilinear forms**: under `(D)`, `(UG)`, and
`IsSemigroupKernel`, for any `s > 0` and any bounded operator `T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ`,
`(x, y) ↦ ⟪kernelSliceLp μ P s x, T (kernelSliceLp μ P s y)⟫_ℂ` is jointly measurable on
`Y × Y` (with zero `[BorelSpace Y]` or `[SeparableSpace Y]` requirement). -/
theorem measurable_uncurry_inner_kernelSliceLp {E : ProjValMeasure ℝ (Lp ℂ 2 μ)}
    {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) {s : ℝ} (hs : 0 < s) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    Measurable fun p : Y × Y ↦
      ⟪kernelSliceLp μ P s p.1, T (kernelSliceLp μ P s p.2)⟫_ℂ := by
  by_cases hne : Nonempty Y
  · obtain ⟨x₀⟩ := hne
    rcases eq_or_ne (μ (ball x₀ (Real.sqrt s))) ⊤ with htop | hfin
    · have hzero : ∀ p : Y × Y,
          ⟪kernelSliceLp μ P s p.1, T (kernelSliceLp μ P s p.2)⟫_ℂ = 0 := fun p ↦ by
        have htop_p : μ (ball p.1 (Real.sqrt s)) = ⊤ :=
          (hD.measure_ball_eq_top_iff x₀ p.1 (Real.sqrt_pos.mpr hs) (Real.sqrt_pos.mpr hs)).mp htop
        have hP0 : ∀ w, P s w p.1 = 0 := fun w ↦ by
          have h1 := hUG.2.2 s hs w p.1
          rw [htop_p, ENNReal.toReal_top, inv_zero, mul_zero, zero_mul] at h1
          exact abs_nonpos_iff.mp h1
        have hk0 : kernelSliceLp μ P s p.1 = 0 := by
          ext1
          filter_upwards [kernelSliceLp_coe_ae hD hUG hs p.1 (hK.measurable_left hs p.1),
            Lp.coeFn_zero ℂ 2 μ] with w h1 h2
          rw [h1, h2]; simp [hP0 w]
        simp [hk0]
      simp_rw [hzero]
      exact measurable_const
    · have : SigmaFinite μ := hD.sigmaFinite_of_ball_ne_top x₀ (Real.sqrt_pos.mpr hs) hfin
      obtain ⟨ℬ, hℬc, hℬm, hslice⟩ := exists_countable_measurable_slices (hK.measurable_uncurry hs)
      obtain ⟨V, hVc, hVsep, hVmem⟩ := exists_separable_submodule_of_countable_gen (μ := μ) hℬc hℬm
      have : CompleteSpace V := hVc.completeSpace_coe
      have : TopologicalSpace.SeparableSpace V := hVsep
      obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ V
      have : Countable ι := countable_of_orthonormal b.orthonormal
      have hkV : ∀ x : Y, kernelSliceLp μ P s x ∈ V := fun x ↦
        hVmem (kernelSliceLp μ P s x) (fun w ↦ (P s w x : ℂ))
          (Complex.continuous_ofReal.measurable.comp
            (by simpa [Function.uncurry, hK.symm hs] using hslice x))
          (kernelSliceLp_coe_ae hD hUG hs x (hK.measurable_left hs x))
      have hmeas_inner : ∀ v : Lp ℂ 2 μ,
          Measurable fun x : Y ↦ ⟪kernelSliceLp μ P s x, v⟫_ℂ := fun v ↦ by
        have heq : (fun x : Y ↦ ⟪kernelSliceLp μ P s x, v⟫_ℂ) =
            fun x : Y ↦ ∫ w, (P s x w : ℂ) * (v : Y → ℂ) w ∂μ := funext fun x ↦ by
          rw [inner_kernelSliceLp hD hUG hs x (hK.measurable_left hs x) v]
          exact integral_congr_ae (.of_forall fun w ↦ by dsimp only; rw [hK.symm hs x w])
        rw [heq]
        have hsmP : StronglyMeasurable fun q : Y × Y ↦ (P s q.1 q.2 : ℂ) :=
          (Complex.continuous_ofReal.measurable.comp (hK.measurable_uncurry hs)).stronglyMeasurable
        have hsm : StronglyMeasurable fun q : Y × Y ↦ (P s q.1 q.2 : ℂ) * (v : Y → ℂ) q.2 :=
          hsmP.mul ((Lp.stronglyMeasurable v).comp_measurable measurable_snd)
        exact hsm.integral_prod_right.measurable
      have hexp : ∀ p : Y × Y,
          ⟪kernelSliceLp μ P s p.1, T (kernelSliceLp μ P s p.2)⟫_ℂ =
            ∑' i : ι, ⟪kernelSliceLp μ P s p.1, (b i : Lp ℂ 2 μ)⟫_ℂ *
              conj ⟪kernelSliceLp μ P s p.2, T.adjoint (b i : Lp ℂ 2 μ)⟫_ℂ := fun p ↦ by
        let kxV : V := ⟨kernelSliceLp μ P s p.1, hkV p.1⟩
        have hsumV : HasSum (fun i : ι ↦ ⟪b i, kxV⟫_ℂ • b i) kxV := by
          simpa only [b.repr_apply_apply] using b.hasSum_repr kxV
        have hsumL : HasSum (fun i : ι ↦ ⟪(b i : Lp ℂ 2 μ), kernelSliceLp μ P s p.1⟫_ℂ •
            (b i : Lp ℂ 2 μ)) (kernelSliceLp μ P s p.1) :=
          hsumV.map (V.subtypeL) V.subtypeL.continuous
        let L : Lp ℂ 2 μ →L[ℝ] ℂ :=
          Complex.conjCLE.toContinuousLinearMap.comp
            ((innerSL ℂ (T (kernelSliceLp μ P s p.2))).restrictScalars ℝ)
        have hL_apply : ∀ w : Lp ℂ 2 μ, L w = ⟪w, T (kernelSliceLp μ P s p.2)⟫_ℂ := fun w ↦ by
          simp [L, inner_conj_symm]
        have hmap := hsumL.map L L.continuous
        have hterm : ∀ i : ι,
            L (⟪(b i : Lp ℂ 2 μ), kernelSliceLp μ P s p.1⟫_ℂ • (b i : Lp ℂ 2 μ)) =
              ⟪kernelSliceLp μ P s p.1, (b i : Lp ℂ 2 μ)⟫_ℂ *
                conj ⟪kernelSliceLp μ P s p.2, T.adjoint (b i : Lp ℂ 2 μ)⟫_ℂ := fun i ↦ by
          rw [hL_apply, inner_smul_left, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left,
            ← inner_conj_symm (kernelSliceLp μ P s p.2), starRingEnd_self_apply]
        have hsumC : HasSum (fun i : ι ↦ ⟪kernelSliceLp μ P s p.1, (b i : Lp ℂ 2 μ)⟫_ℂ *
            conj ⟪kernelSliceLp μ P s p.2, T.adjoint (b i : Lp ℂ 2 μ)⟫_ℂ)
            ⟪kernelSliceLp μ P s p.1, T (kernelSliceLp μ P s p.2)⟫_ℂ := by
          rw [← hL_apply]
          simpa only [Function.comp_def, hterm] using hmap
        exact hsumC.tsum_eq.symm
      simp_rw [hexp]
      refine Measurable.tsum fun i ↦ ?_
      exact ((hmeas_inner (b i : Lp ℂ 2 μ)).comp measurable_fst).mul
        (Complex.continuous_conj.measurable.comp
          ((hmeas_inner (T.adjoint (b i : Lp ℂ 2 μ))).comp measurable_snd))
  · have : IsEmpty Y := not_nonempty_iff.mp hne
    exact measurable_of_empty _

end JointMeasurability

end MeasureTheory
