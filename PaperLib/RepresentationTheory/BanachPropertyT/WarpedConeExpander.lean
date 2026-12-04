module

public import PaperLib.RepresentationTheory.BanachPropertyT.WarpedConeNet
public import Mathlib.Dynamics.Ergodic.Action.Basic

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Warped Cone Super-Expanders: Sawicki's Theorem and Refutation Counterexamples

This module proves Sawicki's warped-cone super-expander theorem
(`BanachPropertyT.isQuasiIsometricToSuperExpander_warpedCone_of_hasBanachPropertyT`) in Lean with
standard axioms
from Banach property `(T)` via Ahlfors Voronoi packings, `(4, 1)`-quasi-isometries onto
bounded-degree warped cone graphs, and ergodic Koopman representations on `L²(M, μ; E)`, and gives
pure-refutation under standard Lean axioms counterexamples on `PUnit` and for the trivial action
on `[0, 1]`.

## Main declarations

- **Sawicki's warped-cone super-expander theorem**:
  `BanachPropertyT.isQuasiIsometricToSuperExpander_warpedCone_of_hasBanachPropertyT`.
- **Sharpness & refutation counterexamples**:
  `BanachPropertyT.not_isQuasiIsometricToSuperExpander_warpedCone_punit`,
  `BanachPropertyT.not_isQuasiIsometricToSuperExpander_warpedCone_trivial_unitInterval`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace BanachPropertyT

universe u v w

/-! ### 3. Ergodic Koopman Representation and Sawicki's Warped-Cone Super-Expander Theorem -/

section SawickiTheorem

private lemma exists_typeZero_ergodic_equiv {Γ : Type v} [Group Γ] {M : Type w}
    [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M]
    (μ : Measure M) [IsProbabilityMeasure μ] [MulAction Γ M]
    (hmp : ∀ g : Γ, MeasurePreserving (fun x : M ↦ g • x) μ μ) (herg : ErgodicSMul Γ M μ) :
    ∃ (M₀ : Type) (m₀ : MeasurableSpace M₀) (μ₀ : @Measure M₀ m₀)
      (_ : @IsProbabilityMeasure M₀ m₀ μ₀) (_ : MulAction Γ M₀) (e : M ≃ᵐ M₀),
      (∀ (g : Γ) (x : M), e (g • x) = g • e x) ∧
      (∀ g : Γ, @MeasurePreserving M₀ M₀ m₀ m₀ (fun y : M₀ ↦ g • y) μ₀ μ₀) ∧
      @ErgodicSMul Γ M₀ _ m₀ μ₀ ∧ (∀ s : Set M, MeasurableSet s → μ₀ (e '' s) = μ s) := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq M
  let embed : M → (ℕ → ℝ) := fun x n ↦ dist x (d n)
  have hinj : Function.Injective embed := fun x y hxy ↦
    eq_of_dist_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
      rw [zero_add]; obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hd x (ε / 2) (half_pos hε)
      linarith [dist_triangle_right x y (d n), (congrFun hxy n).symm]) dist_nonneg)
  let M₀ : Type := Set.range embed; let e₀ : M ≃ M₀ := Equiv.ofInjective embed hinj
  let m₀ : MeasurableSpace M₀ := MeasurableSpace.map e₀ ‹MeasurableSpace M›
  let e : @MeasurableEquiv M M₀ _ m₀ :=
    { toEquiv := e₀
      measurable_toFun := fun _ hs ↦ hs
      measurable_invFun := fun s hs ↦ by
        change MeasurableSet (e₀ ⁻¹' (e₀.symm ⁻¹' s)); rw [Set.preimage_preimage]
        simpa only [Equiv.symm_apply_apply, Set.preimage_id'] using hs }
  let μ₀ : @Measure M₀ m₀ := @Measure.map M M₀ _ m₀ e μ
  have hprob₀ : @IsProbabilityMeasure M₀ m₀ μ₀ :=
    ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let instAct : MulAction Γ M₀ :=
    { smul := fun g y ↦ e (g • e.symm y)
      one_smul := fun y ↦ show e ((1 : Γ) • e.symm y) = y by rw [one_smul, e.apply_symm_apply]
      mul_smul := fun g h y ↦ show e ((g * h) • e.symm y) = e (g • e.symm (e (h • e.symm y))) by
        rw [e.symm_apply_apply, mul_smul] }
  have hequiv : ∀ (g : Γ) (x : M), e (g • x) = instAct.smul g (e x) := fun g x ↦ by
    change e (g • x) = e (g • e.symm (e x)); rw [e.symm_apply_apply]
  have hmp_e : @MeasurePreserving M M₀ _ m₀ e μ μ₀ := ⟨e.measurable, rfl⟩
  have hmp_symm : @MeasurePreserving M₀ M m₀ _ e.symm μ₀ μ :=
    ⟨e.symm.measurable, by rw [Measure.map_map e.symm.measurable e.measurable]; simp⟩
  have hmp₀ : ∀ g : Γ, @MeasurePreserving M₀ M₀ m₀ m₀ (fun y : M₀ ↦ instAct.smul g y) μ₀ μ₀ :=
    fun g ↦ (hmp_e.comp (hmp g)).comp hmp_symm
  have hmeas_img : ∀ s : Set M, MeasurableSet s → μ₀ (e '' s) = μ s := fun s hs ↦ by
    rw [e.image_eq_preimage_symm s, Measure.map_apply e.measurable (e.symm.measurable hs),
      Set.preimage_preimage]; simp
  have herg₀ : @ErgodicSMul Γ M₀ instAct.toSMul m₀ μ₀ :=
    { measure_preimage_smul := fun g s hs ↦ (hmp₀ g).measure_preimage hs.nullMeasurableSet
      aeconst_of_forall_preimage_smul_ae_eq := fun {s} hs hinv ↦ by
        rw [← hmp_e.aeconst_preimage hs.nullMeasurableSet]
        refine herg.aeconst_of_forall_preimage_smul_ae_eq (e.measurable hs) fun g ↦ ?_
        have h1 : e ⁻¹' ((fun y : M₀ ↦ instAct.smul g y) ⁻¹' s) =ᵐ[μ] e ⁻¹' s :=
          hmp_e.quasiMeasurePreserving.preimage_ae_eq (hinv g)
        have hpre : e ⁻¹' ((fun y : M₀ ↦ instAct.smul g y) ⁻¹' s) = (g • ·) ⁻¹' (e ⁻¹' s) := by
          ext x; simp [hequiv]
        rwa [hpre] at h1 }
  exact ⟨M₀, m₀, μ₀, hprob₀, instAct, e, hequiv, hmp₀, herg₀, hmeas_img⟩

private noncomputable def koopmanRep {Γ M₀ E : Type*} [Group Γ] [MeasurableSpace M₀]
    (μ₀ : Measure M₀) [MulAction Γ M₀]
    (hmp : ∀ g : Γ, MeasurePreserving (fun y : M₀ ↦ g • y) μ₀ μ₀)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Γ →* (Lp E 2 μ₀ ≃ₗᵢ[ℝ] Lp E 2 μ₀) := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hcomp_id (f : M₀ → M₀) (hf : MeasurePreserving f μ₀ μ₀) (hid : f = id) (v : Lp E 2 μ₀) :
      Lp.compMeasurePreserving f hf v = v := Lp.ext <|
    (Lp.coeFn_compMeasurePreserving v hf).trans (by subst hid; exact EventuallyEq.rfl)
  exact
    { toFun := fun g ↦
        { toLinearMap := (Lp.compMeasurePreservingₗᵢ ℝ (fun y : M₀ ↦ g⁻¹ • y) (hmp g⁻¹)).toLinearMap
          invFun := Lp.compMeasurePreserving (fun y : M₀ ↦ g • y) (hmp g)
          left_inv := fun f ↦ by
            change Lp.compMeasurePreserving (g • ·) (hmp g)
              (Lp.compMeasurePreserving (g⁻¹ • ·) (hmp g⁻¹) f) = f
            rw [← Lp.compMeasurePreserving_comp_apply f (hmp g⁻¹) (hmp g)]
            exact hcomp_id _ _ (funext fun y ↦ inv_smul_smul g y) f
          right_inv := fun f ↦ by
            change Lp.compMeasurePreserving (g⁻¹ • ·) (hmp g⁻¹)
              (Lp.compMeasurePreserving (g • ·) (hmp g) f) = f
            rw [← Lp.compMeasurePreserving_comp_apply f (hmp g) (hmp g⁻¹)]
            exact hcomp_id _ _ (funext fun y ↦ smul_inv_smul g y) f
          norm_map' := fun f ↦ Lp.norm_compMeasurePreserving f (hmp g⁻¹) }
      map_one' := by ext1 f; exact hcomp_id _ (hmp 1⁻¹) (funext fun y ↦ by simp) f
      map_mul' := fun g h ↦ by
        ext1 f
        change Lp.compMeasurePreserving (fun y : M₀ ↦ (g * h)⁻¹ • y) (hmp (g * h)⁻¹) f =
          Lp.compMeasurePreserving (fun y : M₀ ↦ g⁻¹ • y) (hmp g⁻¹)
            (Lp.compMeasurePreserving (fun y : M₀ ↦ h⁻¹ • y) (hmp h⁻¹) f)
        rw [← Lp.compMeasurePreserving_comp_apply f (hmp h⁻¹) (hmp g⁻¹)]
        have hcomp : (fun y : M₀ ↦ (g * h)⁻¹ • y) = (fun y : M₀ ↦ h⁻¹ • (g⁻¹ • y)) := by
          ext y; simp [mul_inv_rev, mul_smul]
        exact Lp.ext <| (Lp.coeFn_compMeasurePreserving f (hmp (g * h)⁻¹)).trans <|
          (Lp.coeFn_compMeasurePreserving f ((hmp h⁻¹).comp (hmp g⁻¹))).mono fun y hy ↦ by
            simpa only [Function.comp_apply, hcomp] using hy.symm }

private lemma ae_eq_const_of_mem_invariantSubmodule_koopmanRep {Γ M₀ E : Type*} [Group Γ]
    [MeasurableSpace M₀] {μ₀ : Measure M₀} [MulAction Γ M₀]
    (hmp : ∀ g : Γ, MeasurePreserving (fun y : M₀ ↦ g • y) μ₀ μ₀)
    [ErgodicSMul Γ M₀ μ₀] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : Lp E 2 μ₀} (hw : w ∈ NormedSpace.invariantSubmodule (koopmanRep μ₀ hmp (E := E))) :
    ∃ c : E, (w : M₀ → E) =ᵐ[μ₀] Function.const M₀ c := by
  have hinv (g : Γ) : (fun y ↦ w (g • y)) =ᵐ[μ₀] (w : M₀ → E) := by
    have hg : Lp.compMeasurePreserving (fun y : M₀ ↦ (g⁻¹)⁻¹ • y) (hmp (g⁻¹)⁻¹) w = w :=
      (NormedSpace.mem_invariantSubmodule_iff _).mp hw g⁻¹
    have hcoe := Lp.coeFn_compMeasurePreserving w (hmp (g⁻¹)⁻¹); rw [hg] at hcoe
    exact Filter.EventuallyEq.symm (hcoe.mono fun y hy ↦ by
      simpa only [inv_inv, Function.comp_apply] using hy)
  borelize E; rcases (Lp.aestronglyMeasurable w).isSeparable_ae_range with ⟨t, ht, hwt⟩
  have : SecondCountableTopology t := ht.secondCountableTopology
  refine exists_eventuallyEq_const_of_eventually_mem_of_forall_separating MeasurableSet hwt
    fun U hU ↦ ?_
  have h01 := aeconst_of_forall_preimage_smul_ae_eq Γ
    ((Lp.aestronglyMeasurable w).aemeasurable.nullMeasurable hU) fun g ↦
      ((hinv g).mono fun y hy ↦ by simp only [Set.mem_preimage, hy]).set_eq
  rcases Filter.eventuallyEmptyOrUniv_iff.mp h01 with hEmpty | hUniv
  · exact Or.inl (by filter_upwards [hEmpty] with y hy; simpa only [Set.mem_preimage] using hy)
  · exact Or.inr (by filter_upwards [hUniv] with y hy; simpa only [Set.mem_preimage] using hy)

private lemma norm_le_two_norm_quotient_of_integral_zero {Γ M₀ E : Type*} [Group Γ]
    [MeasurableSpace M₀] {μ₀ : Measure M₀} [IsProbabilityMeasure μ₀] [MulAction Γ M₀]
    (hmp : ∀ g : Γ, MeasurePreserving (fun y : M₀ ↦ g • y) μ₀ μ₀)
    [ErgodicSMul Γ M₀ μ₀] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v : Lp E 2 μ₀} (hv_zero : ∫ y, v y ∂μ₀ = 0) :
    let π := koopmanRep μ₀ hmp (E := E)
    ‖v‖ ≤ 2 * ‖(Submodule.Quotient.mk v : Lp E 2 μ₀ ⧸ NormedSpace.invariantSubmodule π)‖ := by
  intro π; have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let q : Lp E 2 μ₀ ⧸ NormedSpace.invariantSubmodule π := Submodule.Quotient.mk v
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨u, hu_eq, hu_norm⟩ := Submodule.Quotient.norm_mk_lt q (half_pos hδ)
  obtain ⟨c, hc⟩ := ae_eq_const_of_mem_invariantSubmodule_koopmanRep hmp
    ((Submodule.Quotient.eq _).mp hu_eq.symm)
  have hdiff_ae : (fun y ↦ v y - u y) =ᵐ[μ₀] Function.const M₀ c := (Lp.coeFn_sub v u).symm.trans hc
  have hint_c : c = - ∫ y, u y ∂μ₀ := by
    have h1 : ∫ y, (v y - u y) ∂μ₀ = c := by
      rw [integral_congr_ae hdiff_ae]; simp [probReal_univ]
    rw [integral_sub ((Lp.memLp v).integrable one_le_two) ((Lp.memLp u).integrable one_le_two),
      hv_zero, zero_sub] at h1; exact h1.symm
  have hc_le_u : ‖c‖ ≤ ‖u‖ := by
    rw [hint_c, norm_neg]
    calc ‖∫ y, u y ∂μ₀‖ ≤ ∫ y, ‖u y‖ ∂μ₀ := norm_integral_le_integral_norm _
      _ ≤ (μ₀ Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal * ‖u‖ := Lp.integral_norm_le_mul_norm u
      _ = ‖u‖ := by simp
  have hconst_mem : MemLp (Function.const M₀ c) 2 μ₀ := memLp_const c
  have hv_eq : v = u + hconst_mem.toLp (Function.const M₀ c) := Lp.ext <| by
    filter_upwards [Lp.coeFn_add u (hconst_mem.toLp (Function.const M₀ c)),
      hconst_mem.coeFn_toLp, hdiff_ae] with y hadd hct hsub
    rw [hadd, Pi.add_apply, hct]; exact eq_add_of_sub_eq' hsub
  have hconst_norm : ‖hconst_mem.toLp (Function.const M₀ c)‖ = ‖c‖ := by
    have hsq : ‖hconst_mem.toLp (Function.const M₀ c)‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [hconst_mem.norm_toLp_sq]; simp [Function.const]
    nlinarith [norm_nonneg (hconst_mem.toLp (Function.const M₀ c)), norm_nonneg c]
  have hv_le : ‖v‖ ≤ 2 * ‖u‖ := by
    linarith [congrArg norm hv_eq ▸ norm_add_le u (hconst_mem.toLp (Function.const M₀ c))]
  linarith

private lemma piecewise_partition_memLp_and_stats {M₀ ι E : Type*} [MeasurableSpace M₀]
    (μ₀ : Measure M₀) [IsFiniteMeasure μ₀] [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : ι → Set M₀) (hA_meas : ∀ k, MeasurableSet (A k))
    (hA_disj : Pairwise fun j k ↦ Disjoint (A j) (A k)) (hA_cov : ∀ y : M₀, ∃ k, y ∈ A k)
    (c : ι → E) :
    let F : M₀ → E := fun y ↦ ∑ k : ι, (A k).indicator (fun _ ↦ c k) y
    ∃ hF : MemLp F 2 μ₀,
      (∫ y, F y ∂μ₀ = ∑ k : ι, (μ₀ (A k)).toReal • c k) ∧
      (‖hF.toLp F‖ ^ 2 = ∑ k : ι, (μ₀ (A k)).toReal * ‖c k‖ ^ 2) := by
  intro F
  have hmem_k (k : ι) : MemLp ((A k).indicator (fun _ ↦ c k)) 2 μ₀ :=
    memLp_indicator_const 2 (hA_meas k).nullMeasurableSet (c k) (Or.inr (measure_ne_top μ₀ _))
  have hF : MemLp F 2 μ₀ := by
    change MemLp (fun y ↦ ∑ k : ι, (A k).indicator (fun _ ↦ c k) y) 2 μ₀
    simpa only [← Finset.sum_fn] using memLp_finsetSum' Finset.univ fun k _ ↦ hmem_k k
  have hint_F : ∫ y, F y ∂μ₀ = ∑ k : ι, (μ₀ (A k)).toReal • c k := by
    rw [integral_finsetSum Finset.univ (fun k _ ↦ (hmem_k k).integrable one_le_two)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_indicator_const (c k) (hA_meas k), measureReal_def]
  have hnorm_pt (y : M₀) : ‖F y‖ ^ 2 = ∑ k : ι, (A k).indicator (fun _ ↦ ‖c k‖ ^ 2) y := by
    obtain ⟨k₀, hk₀⟩ := hA_cov y
    have hF_val : F y = c k₀ := by
      dsimp only [F]
      rw [Finset.sum_eq_single k₀ (fun k _ hk ↦
        Set.indicator_of_notMem (Set.disjoint_left.mp (hA_disj hk.symm) hk₀) _)
        (fun h ↦ absurd (Finset.mem_univ k₀) h), Set.indicator_of_mem hk₀]
    rw [hF_val]; symm
    rw [Finset.sum_eq_single k₀ (fun k _ hk ↦
      Set.indicator_of_notMem (Set.disjoint_left.mp (hA_disj hk.symm) hk₀) _)
      (fun h ↦ absurd (Finset.mem_univ k₀) h), Set.indicator_of_mem hk₀]
  have hnorm_sq : ‖hF.toLp F‖ ^ 2 = ∑ k : ι, (μ₀ (A k)).toReal * ‖c k‖ ^ 2 := by
    rw [hF.norm_toLp_sq]; simp_rw [hnorm_pt]
    rw [integral_finsetSum Finset.univ fun k _ ↦
      (memLp_indicator_const 2 (hA_meas k).nullMeasurableSet (‖c k‖ ^ 2)
        (Or.inr (measure_ne_top μ₀ _))).integrable one_le_two]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_indicator_const (‖c k‖ ^ 2) (hA_meas k), measureReal_def, smul_eq_mul]
  exact ⟨hF, hint_F, hnorm_sq⟩

private lemma exists_word_bound_symm {Γ : Type*} [Group Γ] {S : Finset Γ}
    (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set Γ) = ⊤) (F : Finset Γ) :
    ∃ L : ℕ, ∀ g ∈ F, ∃ l : List Γ, l.length ≤ L ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod = g := by
  classical
  have hword : ∀ g : Γ, ∃ l : List Γ, (∀ s ∈ l, s ∈ S) ∧ l.prod = g := fun g ↦
    Subgroup.closure_induction (p := fun x _ ↦ ∃ l : List Γ, (∀ s ∈ l, s ∈ S) ∧ l.prod = x)
      (fun s hs ↦ ⟨[s], by simpa using hs, by simp⟩) ⟨[], by simp, rfl⟩
      (fun _ _ _ _ ⟨l₁, h₁, p₁⟩ ⟨l₂, h₂, p₂⟩ ↦ ⟨l₁ ++ l₂, fun s hs ↦
        (List.mem_append.mp hs).elim (h₁ s) (h₂ s), by rw [List.prod_append, p₁, p₂]⟩)
      (fun _ _ ⟨l, h, p⟩ ↦ ⟨(l.map (·⁻¹)).reverse, fun s hs ↦ by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); exact hS t (h t ht),
        by rw [← List.prod_inv_reverse, p]⟩) (hgen ▸ Subgroup.mem_top g)
  choose w hw_mem hw_prod using hword
  exact ⟨F.sup fun g ↦ (w g).length, fun g hg ↦
    ⟨w g, Finset.le_sup (f := fun x ↦ (w x).length) hg, hw_mem g, hw_prod g⟩⟩

private lemma norm_sub_list_prod_le_aux {Γ E : Type*} [Group Γ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (π : Γ →* (E ≃ₗᵢ[ℝ] E)) (v : E) :
    ∀ l : List Γ, ‖π l.prod v - v‖ ≤ (l.map fun s ↦ ‖π s v - v‖).sum
  | [] => by simp
  | s :: t => by
    simp only [List.prod_cons, List.map_cons, List.sum_cons, map_mul]
    have h1 : ‖(π s) ((π t.prod) v) - (π s) v‖ = ‖(π t.prod) v - v‖ := by
      rw [← map_sub, (π s).norm_map]
    have htri := norm_add_le ((π s) ((π t.prod) v) - (π s) v) ((π s) v - v)
    rw [sub_add_sub_cancel] at htri
    change ‖(π s) ((π t.prod) v) - v‖ ≤ _
    linarith [norm_sub_list_prod_le_aux π v t]

private lemma norm_sub_sq_sum_le_aux {α E : Type*} [Fintype α] [NormedAddCommGroup E] (f : α → E) :
    ∑ u : α, ∑ v : α, ‖f u - f v‖ ^ 2 ≤ 4 * (Fintype.card α : ℝ) * ∑ u : α, ‖f u‖ ^ 2 := by
  have hpt (u v : α) : ‖f u - f v‖ ^ 2 ≤ 2 * ‖f u‖ ^ 2 + 2 * ‖f v‖ ^ 2 := by
    have := norm_sub_le (f u) (f v)
    nlinarith [sq_nonneg (‖f u‖ - ‖f v‖), norm_nonneg (f u - f v),
      norm_nonneg (f u), norm_nonneg (f v)]
  calc ∑ u : α, ∑ v : α, ‖f u - f v‖ ^ 2
      ≤ ∑ u : α, ∑ v : α, (2 * ‖f u‖ ^ 2 + 2 * ‖f v‖ ^ 2) :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpt u v
    _ = ∑ u : α, ((Fintype.card α : ℝ) * (2 * ‖f u‖ ^ 2) + 2 * ∑ v : α, ‖f v‖ ^ 2) :=
        Finset.sum_congr rfl fun u _ ↦ by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum]
    _ = 4 * (Fintype.card α : ℝ) * ∑ u : α, ‖f u‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Finset.mul_sum]; ring

private lemma spectral_gap_from_kazhdan {Γ E : Type*} [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] {S : Finset Γ} (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hS_gen : Subgroup.closure (S : Set Γ) = ⊤)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (π : Γ →* (E ≃ₗᵢ[ℝ] E))
    (hT : HasBanachPropertyT Γ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : E,
      ‖(Submodule.Quotient.mk v : E ⧸ NormedSpace.invariantSubmodule π)‖ ^ 2 ≤
        C * ∑ s ∈ S, ‖π s v - v‖ ^ 2 := by
  classical
  have hNoAIV := (hasBanachPropertyT_iff Γ _).mp hT π (IsStronglyContinuous.of_discreteTopology π)
  rw [hasAlmostInvariantVectors_iff] at hNoAIV; push Not at hNoAIV
  obtain ⟨Kc, hKc_comp, ε, hε_pos, hKc_gap⟩ := hNoAIV
  have hKc_fin : Kc.Finite := hKc_comp.finite_of_discrete
  obtain ⟨L, hL⟩ := exists_word_bound_symm hS_symm hS_gen hKc_fin.toFinset
  let Mbound : ℝ := (L : ℝ) + 1
  refine ⟨(Mbound / ε) ^ 2, by positivity, fun v ↦ ?_⟩
  let q : E ⧸ NormedSpace.invariantSubmodule π := Submodule.Quotient.mk v
  rcases (norm_nonneg q).eq_or_lt with hq0 | hq_pos
  · rw [← hq0, zero_pow two_ne_zero]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · obtain ⟨g, hgK, hg_ge⟩ := hKc_gap (‖q‖⁻¹ • q) (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le), inv_mul_cancel₀ hq_pos.ne'])
    have hq_step : ε * ‖q‖ ≤ ‖π g v - v‖ := by
      have h1 : quotientRep π g (‖q‖⁻¹ • q) - ‖q‖⁻¹ • q =
          ‖q‖⁻¹ • Submodule.Quotient.mk (π g v - v) := by
        simp only [q, map_smul, smul_sub, quotientRep_mk, Submodule.Quotient.mk_sub]
      rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le),
        le_inv_mul_iff₀ hq_pos, mul_comm] at hg_ge
      exact hg_ge.trans (Submodule.Quotient.norm_mk_le _ _)
    obtain ⟨l, hl_len, hl_mem, hl_prod⟩ := hL g (hKc_fin.mem_toFinset.mpr hgK)
    have hlist_le : ‖π g v - v‖ ≤ (l.map fun s ↦ ‖π s v - v‖).sum := by
      rw [← hl_prod]; exact norm_sub_list_prod_le_aux π v l
    have hmax : ∃ s₀ ∈ S, ‖π g v - v‖ ≤ (L : ℝ) * ‖π s₀ v - v‖ := by
      cases l with
      | nil =>
        simp only [List.map_nil, List.sum_nil] at hlist_le
        exfalso; linarith [mul_pos hε_pos hq_pos]
      | cons s₀ tl =>
        let tFin : Finset Γ := (s₀ :: tl).toFinset
        obtain ⟨s, hs, hmax⟩ := tFin.exists_max_image (fun r ↦ ‖π r v - v‖)
          ⟨s₀, List.mem_toFinset.mpr List.mem_cons_self⟩
        have hsum_le : ((s₀ :: tl).map fun r ↦ ‖π r v - v‖).sum ≤
            ((s₀ :: tl).length : ℝ) * ‖π s v - v‖ := by
          simpa only [List.length_map, nsmul_eq_mul] using
            List.sum_le_length_nsmul ((s₀ :: tl).map fun r ↦ ‖π r v - v‖) ‖π s v - v‖ fun x hx ↦ by
              obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; exact hmax r (List.mem_toFinset.mpr hr)
        exact ⟨s, hl_mem s (List.mem_toFinset.mp hs), hlist_le.trans (hsum_le.trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hl_len) (norm_nonneg _)))⟩
    obtain ⟨s₀, hs₀, hs₀_bound⟩ := hmax
    have hq_le : ‖q‖ ≤ (Mbound / ε) * ‖π s₀ v - v‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hε_pos]
      have hLM : (L : ℝ) * ‖π s₀ v - v‖ ≤ Mbound * ‖π s₀ v - v‖ :=
        mul_le_mul_of_nonneg_right (by simp [Mbound]) (norm_nonneg _)
      linarith
    exact ((pow_le_pow_left₀ (norm_nonneg q) hq_le 2).trans_eq (mul_pow _ _ 2)).trans
      (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖π r v - v‖) hs₀)
        (sq_nonneg _))

private lemma generator_energy_le_graph_energy {Γ M M₀ E : Type*} [Group Γ]
    [MetricSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    [MulAction Γ M] [MeasurableSpace M₀] {μ₀ : Measure M₀} [IsProbabilityMeasure μ₀]
    [MulAction Γ M₀] (hmp₀ : ∀ g : Γ, MeasurePreserving (fun y : M₀ ↦ g • y) μ₀ μ₀)
    (e : M ≃ᵐ M₀) (hequiv : ∀ (g : Γ) (x : M), e (g • x) = g • e x)
    (hmeas_img : ∀ s : Set M, MeasurableSet s → μ₀ (e '' s) = μ s)
    {S : Finset Γ} (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) {t r Ctop : ℝ} (ht : 0 < t) (hr_t : t * r ≤ 1)
    {N : Finset M} (hN : N.Nonempty) (hcov : ∀ x : M, ∃ v ∈ N, dist x v < r)
    (hcell_ub : ∀ u : {a : M // a ∈ N}, (μ (voronoiCell N u)).toReal ≤ Ctop * (N.card : ℝ)⁻¹)
    [DecidableRel (warpedConeGraph hS_symm ht.le N).Adj]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (φ ψ : {a : M // a ∈ N} → E) (hψ_diff : ∀ u w, φ u - φ w = ψ u - ψ w)
    (hF : MemLp (fun y : M₀ ↦ ∑ u : {a : M // a ∈ N},
      (e '' voronoiCell N u).indicator (fun _ ↦ ψ u) y) 2 μ₀) {s : Γ} (hs : s ∈ S) :
    let v := hF.toLp _
    ‖koopmanRep μ₀ hmp₀ (E := E) s v - v‖ ^ 2 ≤
      Ctop * (Fintype.card {a : M // a ∈ N} : ℝ)⁻¹ *
        ∑ u : {a : M // a ∈ N}, ∑ w ∈ (warpedConeGraph hS_symm ht.le N).neighborFinset u,
          ‖φ u - φ w‖ ^ 2 := by
  classical
  intro v
  let A (u : {a : M // a ∈ N}) : Set M₀ := e '' voronoiCell N u
  have hA_meas (u) : MeasurableSet (A u) :=
    e.measurableEmbedding.measurableSet_image.mpr (measurableSet_voronoiCell N u)
  have hA_disj : Pairwise fun u w ↦ Disjoint (A u) (A w) := fun _ _ huw ↦
    Set.disjoint_left.mpr fun _ ⟨x, hxu, hx⟩ ⟨y, hyw, hy⟩ ↦ huw
      (((voronoiAssign_eq_iff N hN y _).mpr
      (e.injective (hx.trans hy.symm) ▸ hxu)).symm.trans ((voronoiAssign_eq_iff N hN y _).mpr hyw))
  have hA_cov (y : M₀) : ∃ u, y ∈ A u := ⟨voronoiAssign N hN (e.symm y), e.symm y,
    (voronoiAssign_eq_iff N hN _ _).mp rfl, e.apply_symm_apply y⟩
  let P (p : {a : M // a ∈ N} × {a : M // a ∈ N}) : Set M₀ :=
    A p.1 ∩ (fun y : M₀ ↦ s⁻¹ • y) ⁻¹' (A p.2)
  have hP_meas (p) : MeasurableSet (P p) :=
    (hA_meas p.1).inter ((hmp₀ s⁻¹).measurable (hA_meas p.2))
  have hP_disj : Pairwise fun p₁ p₂ ↦ Disjoint (P p₁) (P p₂) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ ⟨h11, h12⟩ ⟨h21, h22⟩ ↦ hne (Prod.ext
      (by by_contra h; exact Set.disjoint_left.mp (hA_disj h) h11 h21)
      (by by_contra h; exact Set.disjoint_left.mp (hA_disj h) h12 h22))
  have hP_cov (y : M₀) : ∃ p, y ∈ P p := by
    obtain ⟨u, hu⟩ := hA_cov y; obtain ⟨w, hw⟩ := hA_cov (s⁻¹ • y); exact ⟨(u, w), hu, hw⟩
  obtain ⟨hDmem, _, hD_norm_sq⟩ :=
    piecewise_partition_memLp_and_stats μ₀ P hP_meas hP_disj hP_cov (fun p ↦ ψ p.2 - ψ p.1)
  let Dfun : M₀ → E := fun y ↦ ∑ p, (P p).indicator (fun _ ↦ ψ p.2 - ψ p.1) y
  have hpi_eq : koopmanRep μ₀ hmp₀ (E := E) s v - v = hDmem.toLp Dfun := Lp.ext <| by
    have hcomp_ae : (koopmanRep μ₀ hmp₀ (E := E) s v : M₀ → E) =ᵐ[μ₀]
        (v : M₀ → E) ∘ fun y : M₀ ↦ s⁻¹ • y :=
      Lp.coeFn_compMeasurePreserving v (hmp₀ s⁻¹)
    filter_upwards [Lp.coeFn_sub (koopmanRep μ₀ hmp₀ (E := E) s v) v, hcomp_ae, hF.coeFn_toLp,
      (hmp₀ s⁻¹).quasiMeasurePreserving.ae_eq_comp hF.coeFn_toLp, hDmem.coeFn_toLp] with
      y hsub hcomp hFy hFsy hDy
    simp only [Function.comp_apply] at hFsy hcomp
    rw [hsub, Pi.sub_apply, hcomp]; dsimp only [v]
    rw [hFsy, hFy, hDy]; obtain ⟨u, hu⟩ := hA_cov y; obtain ⟨w, hw⟩ := hA_cov (s⁻¹ • y)
    have hA_val (z : M₀) (k : {a : M // a ∈ N}) (hk : z ∈ A k) :
        ∑ j, (A j).indicator (fun _ ↦ ψ j) z = ψ k := by
      rw [Finset.sum_eq_single k (fun j _ hj ↦
        Set.indicator_of_notMem (Set.disjoint_left.mp (hA_disj hj.symm) hk) _)
        (fun h ↦ absurd (Finset.mem_univ k) h), Set.indicator_of_mem hk]
    have hDy_val : (∑ p, (P p).indicator (fun _ ↦ ψ p.2 - ψ p.1) y) = ψ w - ψ u := by
      have hyP : y ∈ P (u, w) := ⟨hu, hw⟩
      rw [Finset.sum_eq_single (u, w) (fun p _ hp ↦
        Set.indicator_of_notMem (Set.disjoint_left.mp (hP_disj hp.symm) hyP) _)
        (fun h ↦ absurd (Finset.mem_univ _) h), Set.indicator_of_mem hyP]
    rw [hA_val (s⁻¹ • y) w hw, hA_val y u hu]; exact hDy_val.symm
  rw [hpi_eq, hD_norm_sq, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_; rw [Finset.mul_sum]
  have hsplit : ∑ w, (μ₀ (P (u, w))).toReal * ‖ψ w - ψ u‖ ^ 2 =
      ∑ w ∈ (warpedConeGraph hS_symm ht.le N).neighborFinset u,
        (μ₀ (P (u, w))).toReal * ‖ψ w - ψ u‖ ^ 2 := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw_not ↦ ?_
    by_cases huw : u = w
    · subst huw; simp
    · have hemp : P (u, w) = ∅ := by
        by_contra hne
        obtain ⟨_, ⟨x, hxu, rfl⟩, ⟨x', hx'w, hx'eq⟩⟩ := Set.nonempty_iff_ne_empty.mpr hne
        have hx'_eq : x' = s⁻¹ • x := e.injective (hx'eq.trans (hequiv s⁻¹ x).symm); subst hx'_eq
        have h1 : warpedConeDist S t u.1 x ≤ 1 := by
          rw [warpedConeDist_symm hS_symm ht.le]
          exact (warpedConeDist_le_mul_dist S ht.le x u.1).trans ((mul_le_mul_of_nonneg_left
            (Metric.mem_ball.mp (voronoiCell_subset_ball hcov u hxu)).le ht.le).trans hr_t)
        have h3 : warpedConeDist S t (s⁻¹ • x) w.1 ≤ 1 :=
          (warpedConeDist_le_mul_dist S ht.le (s⁻¹ • x) w.1).trans ((mul_le_mul_of_nonneg_left
            (Metric.mem_ball.mp (voronoiCell_subset_ball hcov w hx'w)).le ht.le).trans hr_t)
        exact hw_not ((SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨huw, by
          linarith [warpedConeDist_triangle S ht.le u.1 x w.1,
            warpedConeDist_triangle S ht.le x (s⁻¹ • x) w.1,
            warpedConeDist_smul_le_one ht.le x (hS_symm s hs)]⟩)
      rw [hemp, measure_empty, ENNReal.toReal_zero, zero_mul]
  rw [hsplit]; refine Finset.sum_le_sum fun w _ ↦ ?_
  have hP_le : (μ₀ (P (u, w))).toReal ≤ Ctop * (Fintype.card {a : M // a ∈ N} : ℝ)⁻¹ := by
    have hcard_eq : (Fintype.card {a : M // a ∈ N} : ℝ) = (N.card : ℝ) := by simp [Fintype.card_coe]
    calc (μ₀ (P (u, w))).toReal ≤ (μ₀ (A u)).toReal :=
          ENNReal.toReal_mono (measure_ne_top μ₀ _) (measure_mono Set.inter_subset_left)
      _ = (μ (voronoiCell N u)).toReal := by rw [hmeas_img _ (measurableSet_voronoiCell N u)]
      _ ≤ Ctop * (Fintype.card {a : M // a ∈ N} : ℝ)⁻¹ := hcard_eq ▸ hcell_ub u
  rw [← hψ_diff, norm_sub_rev]; exact mul_le_mul_of_nonneg_right hP_le (sq_nonneg _)

/-- **Sawicki's warped-cone super-expander theorem.** Let `Γ` be a discrete finitely generated
group with finite symmetric generating set `S` acting by Lipschitz, measure-preserving, ergodic
transformations on a compact nontrivial Ahlfors `α`-regular length-chain Borel probability space
`(M, d, μ)`. If `Γ` has Banach property `(T)` for all complete super-reflexive real Banach spaces
in universe `u`, and `t : ℕ → ℝ` is a positive sequence tending to `∞`, then the warped cone family
`(WarpedConeSpace M S (t i))` is uniformly quasi-isometric to a super-expander family. -/
theorem isQuasiIsometricToSuperExpander_warpedCone_of_hasBanachPropertyT
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    {S : Finset Γ} (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_gen : Subgroup.closure (S : Set Γ) = ⊤)
    {M : Type w} [MetricSpace M] [CompactSpace M] [Nontrivial M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    {α : ℝ} (hAhl : IsAhlforsRegular μ α) (hLen : IsLengthChainSpace M)
    [MulAction Γ M]
    (hLip : ∀ s ∈ S, ∃ K : NNReal, LipschitzWith K (fun x : M ↦ s • x))
    (hmp : ∀ g : Γ, MeasurePreserving (fun x : M ↦ g • x) μ μ)
    (herg : ErgodicSMul Γ M μ)
    (hT : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      NormedSpace.IsSuperReflexive E → HasBanachPropertyT Γ E)
    {t : ℕ → ℝ} (ht_pos : ∀ i, 0 < t i) (ht_top : Tendsto t atTop atTop) :
    @IsQuasiIsometricToSuperExpander.{u, w} (fun i ↦ WarpedConeSpace M S (t i))
      (fun i ↦ pseudoMetricSpaceWarpedCone hS_symm (ht_pos i).le) := by
  classical
  let instPM (i : ℕ) : PseudoMetricSpace (WarpedConeSpace M S (t i)) :=
    pseudoMetricSpaceWarpedCone hS_symm (ht_pos i).le
  obtain ⟨hα, hD, c₁, c₂, hc₁, hc₂, hball⟩ := hAhl
  set D_M : ℝ := Metric.diam (Set.univ : Set M); set a₁ : ℝ := c₁ * (1 / 2 : ℝ) ^ α
  have ha₁_pos : 0 < a₁ := mul_pos hc₁ (Real.rpow_pos_of_pos (by norm_num) α)
  choose Ks hKs using hLip
  let Knn : ℝ≥0 := max 1 (S.sup fun s ↦ if hs : s ∈ S then Ks s hs else 0)
  let K : ℝ := (Knn : ℝ); have hK1 : 1 ≤ K := by exact_mod_cast le_max_left (1 : ℝ≥0) _
  have hLipK : ∀ s ∈ S, ∀ x y : M, dist (s • x) (s • y) ≤ K * dist x y := fun s hs x y ↦ by
    have hsup : Ks s hs ≤ S.sup (fun r ↦ if hr : r ∈ S then Ks r hr else 0) := by
      simpa only [hs, ↓reduceDIte] using
        Finset.le_sup (f := fun r ↦ if hr : r ∈ S then Ks r hr else 0) hs
    exact ((hKs s hs).dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hsup.trans (le_max_right _ _)) dist_nonneg)
  let r : ℕ → ℝ := fun i ↦ min (1 / t i) (D_M / 2)
  have hr_pos (i) : 0 < r i := lt_min (one_div_pos.mpr (ht_pos i)) (half_pos hD)
  have hr_D (i) : r i ≤ D_M := (min_le_right _ _).trans (by linarith)
  have hr_t (i) : t i * r i ≤ 1 := (mul_le_mul_of_nonneg_left (min_le_left _ _)
    (ht_pos i).le).trans_eq (mul_one_div_cancel (ht_pos i).ne')
  choose N hN_ne hN_sep hN_cov using fun i ↦ exists_maximal_separated_net (M := M) (hr_pos i)
  let V : ℕ → Type w := fun i ↦ {a : M // a ∈ N i}
  let G : ∀ i, SimpleGraph (V i) := fun i ↦ warpedConeGraph hS_symm (ht_pos i).le (N i)
  choose hconn hqi using fun i ↦
    warpedConeGraph_connected_and_qi hS_symm (ht_pos i) hLen (hN_ne i) (hr_t i) (hN_cov i)
  let Ddeg : ℕ :=
    max ((S.card + 1) ^ 4 * Nat.ceil (max c₂ (1 / D_M ^ α) * (5 * K ^ 4 + 1) ^ α / a₁))
      (Nat.ceil (1 / (a₁ * (D_M / 2) ^ α)))
  have hdeg (i : ℕ) (u : V i) : (G i).degree u ≤ Ddeg :=
    degree_warpedConeGraph_le hS_symm hK1 hLipK hα hD hc₁ hc₂ hball (ht_pos i)
      (hN_ne i) (hN_sep i) (hN_cov i) u
  have hcard_top : Tendsto (fun i ↦ Fintype.card (V i)) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    have hr0 : Tendsto r atTop (𝓝 0) :=
      squeeze_zero (fun i ↦ (hr_pos i).le) (fun i ↦ min_le_left _ _)
        ((tendsto_inv_atTop_zero.comp ht_top).congr fun i ↦ (one_div (t i)).symm)
    have hrα0 : Tendsto (fun i ↦ r i ^ α) atTop (𝓝 0) := by
      have h1 := (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.comp hr0
      rwa [Real.zero_rpow hα.ne'] at h1
    obtain ⟨I, hI⟩ := (Metric.tendsto_atTop.mp hrα0) _
      (by positivity : 0 < 1 / (c₂ * ((b : ℝ) + 1)))
    refine ⟨I, fun i hi ↦ ?_⟩
    have hlt : r i ^ α < 1 / (c₂ * ((b : ℝ) + 1)) := by
      have h1 := hI i hi
      rwa [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos (hr_pos i) α)] at h1
    have hN_low := (voronoi_ahlfors_bounds hc₁ hc₂ hball (hN_ne i) (hr_pos i) (hr_D i)
      (hN_sep i) (hN_cov i)).2.1.1
    have hge : (b : ℝ) + 1 ≤ (Fintype.card (V i) : ℝ) := by
      rw [show (Fintype.card (V i) : ℝ) = ((N i).card : ℝ) by simp [V, Fintype.card_coe]]
      refine le_trans ?_ hN_low
      rw [le_div_iff₀ (mul_pos hc₂ (Real.rpow_pos_of_pos (hr_pos i) α))]
      linarith [(lt_div_iff₀ (by positivity : 0 < c₂ * ((b : ℝ) + 1))).mp hlt]
    exact_mod_cast (by linarith : (b : ℝ) ≤ (Fintype.card (V i) : ℝ))
  obtain ⟨M₀, m₀, μ₀, hprob₀, instAct, e, hequiv, hmp₀, herg₀, hmeas_img⟩ :=
    exists_typeZero_ergodic_equiv μ hmp herg
  rw [@isQuasiIsometricToSuperExpander_iff (fun i ↦ WarpedConeSpace M S (t i)) instPM]
  refine ⟨V, fun _ ↦ inferInstance, G, fun _ ↦ Classical.decRel _, hconn,
    (isSuperExpanderFamily_iff_uniformConvex G).mpr ⟨⟨Ddeg, hdeg⟩, hcard_top, ?_⟩,
    4, 1, fun i ↦ ⟨fun x ↦ voronoiAssign (N i) (hN_ne i) (ofWarpedConeSpace S (t i) x), hqi i⟩⟩
  intro E _ _ _ _
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : UniformConvexSpace (Lp E 2 μ₀) :=
    MeasureTheory.Lp.uniformConvexSpace (E := E) (μ := μ₀) (p := 2) (by norm_num) (by norm_num)
  let π := koopmanRep μ₀ hmp₀ (E := E)
  obtain ⟨Cgap, hCgap, hgap⟩ := spectral_gap_from_kazhdan hS_symm hS_gen π
    (hT (Lp E 2 μ₀) (NormedSpace.isSuperReflexive_of_uniformConvexSpace (Lp E 2 μ₀)))
  let γ : ℝ := 16 * (c₂ / a₁) ^ 2 * Cgap * ((S.card : ℝ) + 1)
  rw [hasPoincareInequality_iff]
  refine ⟨2, γ, by norm_num, by positivity, fun i φ ↦ ?_⟩
  have hcard_eq : (Fintype.card (V i) : ℝ) = ((N i).card : ℝ) := by simp [V, Fintype.card_coe]
  have hcard_pos : (0 : ℝ) < (Fintype.card (V i) : ℝ) :=
    hcard_eq ▸ Nat.cast_pos.mpr (hN_ne i).card_pos
  have hvol := (voronoi_ahlfors_bounds hc₁ hc₂ hball (hN_ne i) (hr_pos i) (hr_D i)
    (hN_sep i) (hN_cov i)).2.2
  let ψ : V i → E := fun u ↦ φ u - ∑ w : V i, (μ (voronoiCell (N i) w)).toReal • φ w
  have hψ_diff (u w : V i) : φ u - φ w = ψ u - ψ w := by simp [ψ]
  let A (u : V i) : Set M₀ := e '' voronoiCell (N i) u
  have hA_meas (u) : MeasurableSet (A u) :=
    e.measurableEmbedding.measurableSet_image.mpr (measurableSet_voronoiCell (N i) u)
  have hA_disj : Pairwise fun u w ↦ Disjoint (A u) (A w) := fun _ _ huw ↦
    Set.disjoint_left.mpr fun _ ⟨x, hxu, hx⟩ ⟨y, hyw, hy⟩ ↦ huw (((voronoiAssign_eq_iff (N i)
      (hN_ne i) y _).mpr (e.injective (hx.trans hy.symm) ▸ hxu)).symm.trans
      ((voronoiAssign_eq_iff (N i) (hN_ne i) y _).mpr hyw))
  have hA_cov (y : M₀) : ∃ u, y ∈ A u := ⟨voronoiAssign (N i) (hN_ne i) (e.symm y), e.symm y,
    (voronoiAssign_eq_iff (N i) (hN_ne i) _ _).mp rfl, e.apply_symm_apply y⟩
  obtain ⟨hF, hF_int, hF_norm_sq⟩ :=
    piecewise_partition_memLp_and_stats μ₀ A hA_meas hA_disj hA_cov ψ
  let v : Lp E 2 μ₀ := hF.toLp _
  have hv_zero : ∫ y, v y ∂μ₀ = 0 := by
    rw [integral_congr_ae hF.coeFn_toLp, hF_int]
    have hμA : ∀ x : V i, (μ₀ (A x)).toReal = (μ (voronoiCell (N i) x)).toReal := fun x ↦ by
      rw [hmeas_img _ (measurableSet_voronoiCell (N i) x)]
    simp_rw [hμA]; set c₀ : E := ∑ w : V i, (μ (voronoiCell (N i) w)).toReal • φ w
    calc ∑ k : V i, (μ (voronoiCell (N i) k)).toReal • (φ k - c₀)
        = (∑ k : V i, (μ (voronoiCell (N i) k)).toReal • φ k) -
            ∑ k : V i, (μ (voronoiCell (N i) k)).toReal • c₀ := by
          simp_rw [smul_sub, Finset.sum_sub_distrib]
      _ = c₀ - (∑ k : V i, (μ (voronoiCell (N i) k)).toReal) • c₀ := by rw [← Finset.sum_smul]
      _ = 0 := by rw [sum_voronoiCell_measure_eq_one μ (N i) (hN_ne i), one_smul, sub_self]
  have hv_sq : ‖v‖ ^ 2 = ∑ u : V i, (μ (voronoiCell (N i) u)).toReal * ‖ψ u‖ ^ 2 := by
    rw [hF_norm_sq]; exact Finset.sum_congr rfl fun u _ ↦ by
      rw [hmeas_img _ (measurableSet_voronoiCell (N i) u)]
  have hv_le_gap : ‖v‖ ^ 2 ≤ 4 * Cgap * ∑ s ∈ S, ‖π s v - v‖ ^ 2 := by
    have hq := norm_le_two_norm_quotient_of_integral_zero hmp₀ hv_zero
    have hsq : ‖v‖ ^ 2 ≤
        4 * ‖(Submodule.Quotient.mk v : Lp E 2 μ₀ ⧸ NormedSpace.invariantSubmodule π)‖ ^ 2 := by
      nlinarith [norm_nonneg v,
        norm_nonneg (Submodule.Quotient.mk v : Lp E 2 μ₀ ⧸ NormedSpace.invariantSubmodule π)]
    linarith [mul_le_mul_of_nonneg_left (hgap v) (by norm_num : (0 : ℝ) ≤ 4)]
  have hsum_gen :
      ∑ s ∈ S, ‖π s v - v‖ ^ 2 ≤ ((S.card : ℝ) + 1) * ((c₂ / a₁) * (Fintype.card (V i) : ℝ)⁻¹ *
          ∑ u : V i, ∑ w ∈ (G i).neighborFinset u, ‖φ u - φ w‖ ^ 2) := by
    calc ∑ s ∈ S, ‖π s v - v‖ ^ 2
        ≤ ∑ _s ∈ S, ((c₂ / a₁) * (Fintype.card (V i) : ℝ)⁻¹ *
            ∑ u : V i, ∑ w ∈ (G i).neighborFinset u, ‖φ u - φ w‖ ^ 2) :=
          Finset.sum_le_sum fun s hs ↦
            generator_energy_le_graph_energy hmp₀ e hequiv hmeas_img hS_symm (ht_pos i) (hr_t i)
              (hN_ne i) (hN_cov i) (fun u ↦ (hvol u).2) φ ψ hψ_diff hF hs
      _ = (S.card : ℝ) * ((c₂ / a₁) * (Fintype.card (V i) : ℝ)⁻¹ *
            ∑ u : V i, ∑ w ∈ (G i).neighborFinset u, ‖φ u - φ w‖ ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hnorm_low : (a₁ / c₂) * (Fintype.card (V i) : ℝ)⁻¹ * ∑ u : V i, ‖ψ u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [hv_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ ↦
      mul_le_mul_of_nonneg_right (hcard_eq.symm ▸ (hvol u).1) (sq_nonneg _)
  have hdouble :
      (Fintype.card (V i) : ℝ)⁻¹ ^ 2 * ∑ u : V i, ∑ w : V i, ‖φ u - φ w‖ ^ 2 ≤
        4 * (c₂ / a₁) * ‖v‖ ^ 2 := by
    have h1 : ∑ u : V i, ∑ w : V i, ‖φ u - φ w‖ ^ 2 ≤
        4 * (Fintype.card (V i) : ℝ) * ∑ u : V i, ‖ψ u‖ ^ 2 := by
      simp_rw [hψ_diff]; exact norm_sub_sq_sum_le_aux ψ
    have h2 : (Fintype.card (V i) : ℝ)⁻¹ * ∑ u : V i, ‖ψ u‖ ^ 2 ≤ (c₂ / a₁) * ‖v‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hnorm_low (div_nonneg hc₂.le ha₁_pos.le)
      have hcancel : (c₂ / a₁) * (a₁ / c₂) = 1 := by field_simp [ha₁_pos.ne', hc₂.ne']
      rwa [← mul_assoc, ← mul_assoc, hcancel, one_mul] at hmul
    calc (Fintype.card (V i) : ℝ)⁻¹ ^ 2 * ∑ u : V i, ∑ w : V i, ‖φ u - φ w‖ ^ 2
        ≤ (Fintype.card (V i) : ℝ)⁻¹ ^ 2 * (4 * (Fintype.card (V i) : ℝ) * ∑ u : V i, ‖ψ u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = 4 * ((Fintype.card (V i) : ℝ)⁻¹ * ∑ u : V i, ‖ψ u‖ ^ 2) := by field_simp [hcard_pos.ne']
      _ ≤ 4 * (c₂ / a₁) * ‖v‖ ^ 2 := by linarith
  simp_rw [Real.rpow_two]
  calc (Fintype.card (V i) : ℝ)⁻¹ ^ 2 * ∑ u : V i, ∑ w : V i, ‖φ u - φ w‖ ^ 2
      ≤ 4 * (c₂ / a₁) * (4 * Cgap * ∑ s ∈ S, ‖π s v - v‖ ^ 2) :=
        hdouble.trans (mul_le_mul_of_nonneg_left hv_le_gap (by positivity))
    _ ≤ 4 * (c₂ / a₁) * (4 * Cgap * (((S.card : ℝ) + 1) * ((c₂ / a₁) *
          (Fintype.card (V i) : ℝ)⁻¹ *
            ∑ u : V i, ∑ w ∈ (G i).neighborFinset u, ‖φ u - φ w‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_gen (by positivity)) (by positivity)
    _ = γ * (Fintype.card (V i) : ℝ)⁻¹ *
          ∑ u : V i, ∑ w ∈ (G i).neighborFinset u, ‖φ u - φ w‖ ^ 2 := by simp only [γ]; ring

end SawickiTheorem

/-! ### 4. standard Lean axioms Refutation Counterexamples -/

section Refutations

private lemma card_graphBall_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {D : ℕ} (hdeg : ∀ v : V, G.degree v ≤ D) (hconn : G.Connected) (v₀ : V) :
    ∀ R : ℕ, (Finset.univ.filter fun v : V ↦ G.dist v₀ v ≤ R).card ≤ (D + 1) ^ R
  | 0 => by
    classical
    have hsub : (Finset.univ.filter fun v : V ↦ G.dist v₀ v ≤ 0) ⊆ {v₀} := fun v hv ↦
      Finset.mem_singleton.mpr ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp
        (Nat.eq_zero_of_le_zero (Finset.mem_filter.mp hv).2)).resolve_right
        (not_not.mpr (hconn v₀ v))).symm
    exact (Finset.card_le_card hsub).trans (by simp)
  | R + 1 => by
    classical
    let B := Finset.univ.filter fun v : V ↦ G.dist v₀ v ≤ R
    have hsub : (Finset.univ.filter fun v : V ↦ G.dist v₀ v ≤ R + 1) ⊆
        B ∪ B.biUnion fun u ↦ G.neighborFinset u := fun v hv ↦ by
      have hv_le := (Finset.mem_filter.mp hv).2
      by_cases hle : G.dist v₀ v ≤ R
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      · obtain ⟨w, hw_len⟩ := hconn.exists_walk_length_eq_dist v₀ v
        have hwrev_len : w.reverse.length = R + 1 := by simp [hw_len]; omega
        cases hwrev_eq : w.reverse with
        | nil => simp [hwrev_eq] at hwrev_len
        | @cons _ u _ hadj w' =>
          have hw'_len : w'.length = R := by
            rw [hwrev_eq, SimpleGraph.Walk.length_cons] at hwrev_len; omega
          have huB : u ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa [hw'_len] using G.dist_le w'.reverse⟩
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨u, huB, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm⟩)
    calc (Finset.univ.filter fun v : V ↦ G.dist v₀ v ≤ R + 1).card
        ≤ B.card + ∑ u ∈ B, (G.neighborFinset u).card :=
          ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
            (Nat.add_le_add_left Finset.card_biUnion_le _)
      _ ≤ B.card + ∑ _u ∈ B, D := Nat.add_le_add_left (Finset.sum_le_sum fun u _ ↦ hdeg u) _
      _ = (D + 1) * B.card := by rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ (D + 1) ^ (R + 1) := by
          rw [pow_succ']; exact Nat.mul_le_mul_left _ (card_graphBall_le G hdeg hconn v₀ R)

/-- **Refutation on a one-point space**: for any group `Γ`, any action on `PUnit`, any finite
symmetric subset `S`, and any nonnegative sequence `t : ℕ → ℝ`, the warped cone sequence
`(WarpedConeSpace PUnit S (t i))` is never uniformly quasi-isometric to a super-expander family. -/
theorem not_isQuasiIsometricToSuperExpander_warpedCone_punit {Γ : Type*} [Group Γ]
    [MulAction Γ PUnit] {S : Finset Γ} (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    {t : ℕ → ℝ} (ht_nonneg : ∀ i, 0 ≤ t i) :
    ¬ @IsQuasiIsometricToSuperExpander.{u, v} (fun i ↦ WarpedConeSpace PUnit S (t i))
        (fun i ↦ pseudoMetricSpaceWarpedCone hS_symm (ht_nonneg i)) := by
  classical
  let instPM (i : ℕ) : PseudoMetricSpace (WarpedConeSpace PUnit S (t i)) :=
    pseudoMetricSpaceWarpedCone hS_symm (ht_nonneg i)
  rw [@isQuasiIsometricToSuperExpander_iff (fun i ↦ WarpedConeSpace PUnit S (t i)) instPM]
  rintro ⟨V, instF, G, instDec, hconn, hSE, L, C, hqi⟩
  obtain ⟨⟨D, hdeg⟩, hcard_top, _⟩ := (isSuperExpanderFamily_iff G).mp hSE
  have hcard_le (i : ℕ) : Fintype.card (V i) ≤ (D + 1) ^ Nat.floor C := by
    obtain ⟨f, _, hdense⟩ := hqi i; let v₀ : V i := f (toWarpedConeSpace S (t i) PUnit.unit)
    have hall (v : V i) : (G i).dist v₀ v ≤ Nat.floor C := by
      obtain ⟨x, hx⟩ := hdense v
      have hx_eq : x = toWarpedConeSpace S (t i) PUnit.unit :=
        (ofWarpedConeSpace S (t i)).injective (Subsingleton.elim _ _)
      rw [hx_eq] at hx; exact Nat.le_floor (hx : ((G i).dist v₀ v : ℝ) ≤ C)
    have huniv : (Finset.univ : Finset (V i)) =
        Finset.univ.filter fun v : V i ↦ (G i).dist v₀ v ≤ Nat.floor C := by ext v; simp [hall v]
    exact (congrArg Finset.card huniv).trans_le (card_graphBall_le (G i) (hdeg i) (hconn i) v₀ _)
  obtain ⟨i, hi⟩ := (tendsto_atTop_atTop.mp hcard_top) ((D + 1) ^ Nat.floor C + 1)
  have := hi i le_rfl; have := hcard_le i; omega

private lemma interval_slice_card_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {D : ℕ} (hdeg : ∀ v : V, G.degree v ≤ D) (hconn : G.Connected)
    (φ : V → ℝ) {R0 : ℕ}
    (hclose : ∀ u w : V, |φ u - φ w| ≤ 1 → G.dist u w ≤ R0) (a W : ℝ) (hW : 0 ≤ W) :
    ((Finset.univ.filter fun w : V ↦ a ≤ φ w ∧ φ w ≤ a + W).card : ℝ) ≤
      (W + 1) * ((D + 1) ^ R0 : ℕ) := by
  classical
  let m : ℕ := Nat.floor W + 1
  let slice (k : Fin m) : Finset V :=
    Finset.univ.filter fun w : V ↦ a + (k.1 : ℝ) ≤ φ w ∧ φ w < a + (k.1 : ℝ) + 1
  have hcov :
      (Finset.univ.filter fun w : V ↦ a ≤ φ w ∧ φ w ≤ a + W) ⊆ Finset.univ.biUnion slice := by
    intro w hw; obtain ⟨hw_lo, hw_hi⟩ := (Finset.mem_filter.mp hw).2
    let k : ℕ := Nat.floor (φ w - a)
    have hk_lt : k < m := by have := Nat.floor_mono (by linarith : φ w - a ≤ W); omega
    exact Finset.mem_biUnion.mpr ⟨⟨k, hk_lt⟩, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by linarith [Nat.floor_le (sub_nonneg.mpr hw_lo)],
        by linarith [Nat.lt_floor_add_one (φ w - a)]⟩⟩
  have hslice_le (k : Fin m) : (slice k).card ≤ (D + 1) ^ R0 := by
    by_cases hne : (slice k).Nonempty
    · obtain ⟨w₀, hw₀⟩ := hne; obtain ⟨hw₀_lo, hw₀_hi⟩ := (Finset.mem_filter.mp hw₀).2
      have hsub : slice k ⊆ Finset.univ.filter fun w : V ↦ G.dist w₀ w ≤ R0 := fun w hw ↦ by
        obtain ⟨hw_lo, hw_hi⟩ := (Finset.mem_filter.mp hw).2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hclose w₀ w (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
      exact (Finset.card_le_card hsub).trans (card_graphBall_le G hdeg hconn w₀ R0)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  have hnat : (Finset.univ.filter fun w : V ↦ a ≤ φ w ∧ φ w ≤ a + W).card ≤ m * (D + 1) ^ R0 :=
    ((Finset.card_le_card hcov).trans Finset.card_biUnion_le).trans
      ((Finset.sum_le_sum fun k _ ↦ hslice_le k).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]))
  have hm_le : (m : ℝ) ≤ W + 1 := by
    simp only [m, Nat.cast_add, Nat.cast_one]; linarith [Nat.floor_le hW]
  have hreal : ((Finset.univ.filter fun w : V ↦ a ≤ φ w ∧ φ w ≤ a + W).card : ℝ) ≤
      (m : ℝ) * (((D + 1) ^ R0 : ℕ) : ℝ) := by exact_mod_cast hnat
  exact hreal.trans (mul_le_mul_of_nonneg_right hm_le (Nat.cast_nonneg _))

/-- **Refutation for the trivial action on `[0, 1]`**: for any group `Γ` acting trivially on
`Set.Icc (0 : ℝ) 1`, any finite symmetric subset `S`, and any positive sequence `t : ℕ → ℝ`, the
warped cone sequence `(WarpedConeSpace (Set.Icc (0 : ℝ) 1) S (t i))` is never uniformly
quasi-isometric to a super-expander family. -/
theorem not_isQuasiIsometricToSuperExpander_warpedCone_trivial_unitInterval {Γ : Type*} [Group Γ]
    [MulAction Γ (Set.Icc (0 : ℝ) 1)]
    (htriv : ∀ (g : Γ) (x : Set.Icc (0 : ℝ) 1), g • x = x)
    {S : Finset Γ} (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    {t : ℕ → ℝ} (ht_pos : ∀ i, 0 < t i) :
    ¬ @IsQuasiIsometricToSuperExpander.{u, v}
        (fun i ↦ WarpedConeSpace (Set.Icc (0 : ℝ) 1) S (t i))
        (fun i ↦ pseudoMetricSpaceWarpedCone hS_symm (ht_pos i).le) := by
  classical
  let instPM (i : ℕ) : PseudoMetricSpace (WarpedConeSpace (Set.Icc (0 : ℝ) 1) S (t i)) :=
    pseudoMetricSpaceWarpedCone hS_symm (ht_pos i).le
  rw [@isQuasiIsometricToSuperExpander_iff
    (fun i ↦ WarpedConeSpace (Set.Icc (0 : ℝ) 1) S (t i)) instPM]
  rintro ⟨V, instF, G, instDec, hconn, hSE, L, C, hqi⟩
  obtain ⟨⟨D, hdeg⟩, hcard_top, hSR⟩ := (isSuperExpanderFamily_iff G).mp hSE
  have hdist_triv (i : ℕ) (x y : Set.Icc (0 : ℝ) 1) :
      warpedConeDist S (t i) x y = t i * dist x y :=
    le_antisymm (warpedConeDist_le_mul_dist S (ht_pos i).le x y)
      (le_warpedConeDist_of_pseudoMetric S (t i) (fun a b ↦ t i * dist a b) (fun _ ↦ by simp)
        (fun a b c ↦ by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle a b c) (ht_pos i).le)
        (fun _ _ ↦ le_rfl)
        (fun a s _ ↦ by rw [htriv s a, dist_self, mul_zero]; exact zero_le_one) x y)
  have hPoinc_R : HasPoincareInequality G ℝ :=
    (hSR (PUnit.{u + 1} → ℝ) (NormedSpace.isSuperReflexive_real.of_continuousLinearEquiv
      (ContinuousLinearEquiv.funUnique PUnit.{u + 1} ℝ ℝ).symm)).of_continuousLinearEquiv
      (ContinuousLinearEquiv.funUnique PUnit.{u + 1} ℝ ℝ).symm
  obtain ⟨p, γ, hp_pos, hγ_pos, hineq⟩ := (hasPoincareInequality_iff G ℝ).mp hPoinc_R
  obtain ⟨_, ⟨hL1, hC0, _⟩, _⟩ := hqi 0
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  set M0 : ℝ := L * (3 * C + 1); set R0 : ℕ := Nat.floor (L + 3 * C)
  set B0 : ℝ := (((D + 1) ^ R0 : ℕ) : ℝ)
  have hB0_pos : 0 < B0 := by
    have h1nat : 1 ≤ (D + 1) ^ R0 := one_le_pow₀ (Nat.succ_pos D)
    have h1 : (1 : ℝ) ≤ (((D + 1) ^ R0 : ℕ) : ℝ) := by exact_mod_cast h1nat
    linarith [show B0 = (((D + 1) ^ R0 : ℕ) : ℝ) from rfl]
  set RHS_const : ℝ := γ * (D : ℝ) * M0 ^ p; have hRHS_nn : 0 ≤ RHS_const := by positivity
  set Nthresh : ℝ := max (4 * B0) (8 * B0 * (2 * RHS_const + 2) ^ p⁻¹)
  obtain ⟨i, hi⟩ := (tendsto_atTop_atTop.mp hcard_top) (Nat.ceil Nthresh + 1)
  set Ncard : ℝ := (Fintype.card (V i) : ℝ)
  have hN_ge : Nthresh < Ncard := by
    have h1 : ((Nat.ceil Nthresh + 1 : ℕ) : ℝ) ≤ (Fintype.card (V i) : ℝ) := by
      exact_mod_cast hi i le_rfl
    push_cast at h1; linarith [Nat.le_ceil Nthresh, show Ncard = (Fintype.card (V i) : ℝ) from rfl]
  have hN_pos : 0 < Ncard := by linarith [(le_max_left _ _).trans_lt hN_ge]
  obtain ⟨f, ⟨_, _, hqi_dist⟩, hqi_dense⟩ := hqi i; choose xof hxof using hqi_dense
  let g : V i → Set.Icc (0 : ℝ) 1 := fun v ↦ ofWarpedConeSpace S (t i) (xof v)
  let φ : V i → ℝ := fun v ↦ t i * (g v).1
  have hwc_eq (u w : V i) : warpedConeDist S (t i) (g u) (g w) = |φ u - φ w| := by
    rw [hdist_triv i (g u) (g w), Subtype.dist_eq, Real.dist_eq]
    simp only [φ, ← mul_sub, abs_mul, abs_of_pos (ht_pos i)]
  have hdist_fg (v : V i) : ((G i).dist (f (xof v)) v : ℝ) ≤ C := hxof v
  have hedge (u w : V i) (hadj : (G i).Adj u w) : |φ u - φ w| ≤ M0 := by
    have hduw : ((G i).dist u w : ℝ) ≤ 1 := by
      exact_mod_cast (G i).dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
    have htri1 : ((G i).dist (f (xof u)) (f (xof w)) : ℝ) ≤
        ((G i).dist (f (xof u)) u : ℝ) + ((G i).dist u (f (xof w)) : ℝ) := by
      exact_mod_cast (hconn i).dist_triangle
    have htri2 : ((G i).dist u (f (xof w)) : ℝ) ≤
        ((G i).dist u w : ℝ) + ((G i).dist w (f (xof w)) : ℝ) := by
      exact_mod_cast (hconn i).dist_triangle
    have hlow : L⁻¹ * |φ u - φ w| - C ≤ ((G i).dist (f (xof u)) (f (xof w)) : ℝ) :=
      hwc_eq u w ▸ (hqi_dist (xof u) (xof w)).1
    have hcomm : (G i).dist w (f (xof w)) = (G i).dist (f (xof w)) w := (G i).dist_comm
    rw [hcomm] at htri2; exact (inv_mul_le_iff₀ hL_pos).mp (by linarith [hdist_fg u, hdist_fg w])
  have hRHS_le :
      γ * Ncard⁻¹ * ∑ u : V i, ∑ w ∈ (G i).neighborFinset u, ‖φ u - φ w‖ ^ p ≤ RHS_const := by
    have houter : ∑ u : V i, ∑ w ∈ (G i).neighborFinset u, ‖φ u - φ w‖ ^ p ≤
        Ncard * ((D : ℝ) * M0 ^ p) := by
      calc ∑ u : V i, ∑ w ∈ (G i).neighborFinset u, ‖φ u - φ w‖ ^ p
          ≤ ∑ _u : V i, ((D : ℝ) * M0 ^ p) := Finset.sum_le_sum fun u _ ↦
            (Finset.sum_le_sum fun w hw ↦ Real.rpow_le_rpow (norm_nonneg _)
              (by simpa [Real.norm_eq_abs] using
                hedge u w ((SimpleGraph.mem_neighborFinset _ _ _).mp hw))
              hp_pos.le).trans (by
                rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg i u) (by positivity))
        _ = Ncard * ((D : ℝ) * M0 ^ p) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc γ * Ncard⁻¹ * ∑ u : V i, ∑ w ∈ (G i).neighborFinset u, ‖φ u - φ w‖ ^ p
        ≤ γ * Ncard⁻¹ * (Ncard * ((D : ℝ) * M0 ^ p)) := by
          exact mul_le_mul_of_nonneg_left houter (by positivity)
      _ = RHS_const := by simp only [RHS_const]; field_simp [hN_pos.ne']
  have hclose (u w : V i) (h1 : |φ u - φ w| ≤ 1) : (G i).dist u w ≤ R0 := by
    have hub : ((G i).dist (f (xof u)) (f (xof w)) : ℝ) ≤ L * |φ u - φ w| + C :=
      hwc_eq u w ▸ (hqi_dist (xof u) (xof w)).2
    have htri1 : ((G i).dist u w : ℝ) ≤
        ((G i).dist u (f (xof u)) : ℝ) + ((G i).dist (f (xof u)) w : ℝ) := by
      exact_mod_cast (hconn i).dist_triangle
    have htri2 : ((G i).dist (f (xof u)) w : ℝ) ≤
        ((G i).dist (f (xof u)) (f (xof w)) : ℝ) + ((G i).dist (f (xof w)) w : ℝ) := by
      exact_mod_cast (hconn i).dist_triangle
    have hcomm : (G i).dist u (f (xof u)) = (G i).dist (f (xof u)) u := (G i).dist_comm
    rw [hcomm] at htri1; exact Nat.le_floor (by nlinarith [hdist_fg u, hdist_fg w])
  set W : ℝ := Ncard / (4 * B0) - 1 / 2
  have hW_ge : Ncard / (8 * B0) ≤ W := by
    have hhalf : 1 / 2 ≤ Ncard / (8 * B0) := (le_div_iff₀ (by positivity)).mpr
      (by linarith [(le_max_left _ _).trans_lt hN_ge])
    have hdouble : Ncard / (4 * B0) = 2 * (Ncard / (8 * B0)) := by ring
    change Ncard / (8 * B0) ≤ Ncard / (4 * B0) - 1 / 2; linarith [hhalf, hdouble]
  have hW_pos : 0 < W := lt_of_lt_of_le (by positivity) hW_ge
  have hfar_sum (u : V i) : (Ncard / 2) * W ^ p ≤ ∑ w : V i, ‖φ u - φ w‖ ^ p := by
    let close := Finset.univ.filter fun w : V i ↦ |φ u - φ w| ≤ W
    let far := Finset.univ.filter fun w : V i ↦ ¬ (|φ u - φ w| ≤ W)
    have hclose_eq :
        close = Finset.univ.filter fun w : V i ↦ φ u - W ≤ φ w ∧ φ w ≤ (φ u - W) + 2 * W := by
      ext w; simp only [close, Finset.mem_filter, Finset.mem_univ, true_and, abs_le]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hclose_card : (close.card : ℝ) ≤ Ncard / 2 := by
      rw [hclose_eq]
      have h1 := interval_slice_card_le (G i) (hdeg i) (hconn i) φ hclose (φ u - W)
        (2 * W) (by linarith)
      have h2 : (2 * W + 1) * B0 = Ncard / 2 := by simp only [W]; field_simp [hB0_pos.ne']; ring
      linarith
    have hadd : (close.card : ℝ) + (far.card : ℝ) = Ncard := by
      have hnat : close.card + far.card = Fintype.card (V i) :=
        (Finset.univ : Finset (V i)).card_filter_add_card_filter_not (fun w : V i ↦ |φ u - φ w| ≤ W)
      change (close.card : ℝ) + (far.card : ℝ) = (Fintype.card (V i) : ℝ); exact_mod_cast hnat
    calc (Ncard / 2) * W ^ p ≤ (far.card : ℝ) * W ^ p :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hW_pos.le p)
      _ = ∑ _w ∈ far, W ^ p := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ far, ‖φ u - φ w‖ ^ p := Finset.sum_le_sum fun w hw ↦ Real.rpow_le_rpow hW_pos.le
          (by simpa [Real.norm_eq_abs] using
            (lt_of_not_ge (Finset.mem_filter.mp hw).2).le) hp_pos.le
      _ ≤ ∑ w : V i, ‖φ u - φ w‖ ^ p :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hLHS_ge : (1 / 2 : ℝ) * W ^ p ≤ Ncard⁻¹ ^ 2 * ∑ u : V i, ∑ w : V i, ‖φ u - φ w‖ ^ p := by
    have hsum_u : Ncard * ((Ncard / 2) * W ^ p) ≤ ∑ u : V i, ∑ w : V i, ‖φ u - φ w‖ ^ p :=
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] :
        Ncard * ((Ncard / 2) * W ^ p) = ∑ _u : V i, ((Ncard / 2) * W ^ p)).trans_le
        (Finset.sum_le_sum fun u _ ↦ hfar_sum u)
    calc (1 / 2 : ℝ) * W ^ p = Ncard⁻¹ ^ 2 * (Ncard * ((Ncard / 2) * W ^ p)) := by
          field_simp [hN_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_u (sq_nonneg _)
  have hWp_gt : 2 * RHS_const + 2 < W ^ p := by
    have h1 : (2 * RHS_const + 2) ^ p⁻¹ < W := ((lt_div_iff₀ (by positivity : 0 < 8 * B0)).mpr
      (by linarith [(le_max_right _ _).trans_lt hN_ge])).trans_le hW_ge
    have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg (by linarith) _) h1 hp_pos
    rwa [Real.rpow_inv_rpow (by linarith) hp_pos.ne'] at h2
  linarith [hineq i φ]

end Refutations

end BanachPropertyT
