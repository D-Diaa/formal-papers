module

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.MeasureTheory.Integral.WeakL1
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.Approximation
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.L1Space.WeakCompact
import TauCeti.MeasureTheory.Function.Lp.Exponent
import TauCeti.MeasureTheory.Function.Lp.FiniteDimensional
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Vector-Valued Weak-$L^1$ Compactness, Mazur Convergence, Selection, and $AC$ Compactness

This module develops weak-$L^1$ compactness, convexification, Carathéodory measurable selection,
and $AC([a, b]; H)$ compactness for Banach- and Hilbert-valued integrable functions:
1. **Hilbert-valued $L^1(\mu; H)$ weak compactness and testing**: uniform integrability of dominated
   families, Dunford--Pettis relative weak compactness in `Lp E 1 μ` for uniformly convex Banach
   and Hilbert spaces, weakly convergent subsequences, finite-dimensional converse uniform
   integrability, and dual testing against bounded vector fields and set integrals.
2. **Mazur weak-to-pointwise convex convergence and Carathéodory usc convergence**: tail convex
   combinations converging strongly in $L^1$ and a.e. along a subsequence, pointwise tail
   convex-hull membership, weak-dominated convergence, and Carathéodory usc convergence.
3. **Measurable selection along measurable curves**: for an Effros-measurable Carathéodory
   multifunction $G : T \to H \to \mathcal{P}(H)$ with a.e. nonempty closed convex values,
   norm-to-weak usc in the state variable, and an $L^1$ norm bound $\psi$, every a.e. strongly
   measurable $u$ admits an integrable selection $v(t) \in G(t, u(t))$ with $\|v\| \le \psi$ a.e.
4. **Compactness in $AC([a, b]; H)$**: curves $x_n(t) = x_n(a) + \int_a^t f_n(s)\,ds$ with
   $\|f_n\| \le \psi$ and $x_n(a) \to x_0$ admit a subsequence converging weakly at every $t$ and
   weakly in $L^1([a, b]; H)$ to $x(t) = x_0 + \int_a^t f(s)\,ds$ with $\|f\| \le \psi$ a.e.

## Main declarations

- `MeasureTheory.uniformIntegrable_of_dominated`,
  `MeasureTheory.isCompact_closure_toWeakSpace_of_uniformIntegrable_uniformConvex`,
  `MeasureTheory.isCompact_closure_toWeakSpace_of_uniformIntegrable_hilbert`,
  `MeasureTheory.exists_subseq_tendsto_toWeakSpace_of_uniformIntegrable_hilbert`,
  `MeasureTheory.exists_subseq_tendsto_toWeakSpace_of_dominated_hilbert`,
  `MeasureTheory.uniformIntegrable_of_forall_dual_uniformIntegrable`,
  `MeasureTheory.uniformIntegrable_of_isCompact_closure_toWeakSpace_finiteDimensional`,
  `MeasureTheory.uniformIntegrable_of_tendsto_toWeakSpace_finiteDimensional`,
  `MeasureTheory.Lp.integralInnerCLM`,
  `MeasureTheory.tendsto_integral_inner_of_tendsto_toWeakSpace`,
  `MeasureTheory.tendsto_integral_inner_Icc_of_tendsto_toWeakSpace_of_measurable`,
  `MeasureTheory.tendsto_toWeakSpace_setIntegral_of_tendsto_toWeakSpace`,
  `MeasureTheory.tendsto_toWeakSpace_setIntegral_Icc_of_tendsto_toWeakSpace`,
  `MeasureTheory.tendstoWeaklyL1On_inner_of_tendsto_toWeakSpace`,
  `MeasureTheory.exists_tendsto_sum_smul_Ici_of_tendsto_toWeakSpace`,
  `MeasureTheory.exists_ae_tendsto_sum_smul_Ici_of_tendsto_toWeakSpace`,
  `MeasureTheory.ae_mem_iInter_closure_convexHull_of_tendsto_toWeakSpace`,
  `MeasureTheory.ae_mem_iInter_closure_convexHull_of_integrable_tendsto_toWeakSpace`,
  `MeasureTheory.ae_eq_of_tendsto_toWeakSpace_of_ae_tendsto_weak`,
  `MeasureTheory.tendsto_toWeakSpace_of_dominated_of_ae_tendsto_weak`,
  `MeasureTheory.ae_mem_of_tendsto_toWeakSpace_of_usc`,
  `MeasureTheory.ae_mem_of_integrable_tendsto_toWeakSpace_of_usc`,
  `MeasureTheory.upperHemicontinuousAt_toWeakSpace_of_seqClosed_of_locallyBounded`,
  `MeasureTheory.ae_mem_of_tendsto_toWeakSpace_of_seqClosed_of_locallyBounded`,
  `MeasureTheory.SimpleFunc.measurable_comp_selection`,
  `MeasureTheory.LowerHemicontinuous.isEffrosMeasurable`,
  `MeasureTheory.Measurable.isEffrosMeasurable_closedBall`,
  `MeasureTheory.Continuous.isEffrosMeasurable_closedBall`,
  `MeasureTheory.Continuous.upperHemicontinuous_toWeakSpace_closedBall`,
  `MeasureTheory.exists_integrable_ae_mem_of_stronglyMeasurable`,
  `MeasureTheory.exists_integrable_ae_mem_of_aestronglyMeasurable`,
  `MeasureTheory.exists_measurable_integrable_ae_mem_of_aestronglyMeasurable`,
  `MeasureTheory.exists_integrableOn_Icc_ae_mem_of_aestronglyMeasurable`,
  `MeasureTheory.integrableOn_Icc_of_eq_add_intervalIntegral`,
  `MeasureTheory.exists_subseq_tendsto_toWeakSpace_of_intervalIntegral_dominated`,
  `MeasureTheory.Ell2Seq`, `MeasureTheory.not_finiteDimensional_ell2_witness`,
  `MeasureTheory.tendsto_toWeakSpace_ell2_single_zero`,
  `MeasureTheory.exists_subseq_ell2_weak_not_norm_witness`,
  `MeasureTheory.exists_not_tendsto_toWeakSpace_unbounded_ell2`,
  `MeasureTheory.not_ae_mem_sphere_of_tendsto_toWeakSpace_ell2`,
  `MeasureTheory.exists_integrableOn_Icc_ae_mem_ell2_witness`,
  `MeasureTheory.exists_subseq_ac_ell2_nonzero_limit_witness`.
-/

public section

noncomputable section

open Bornology Filter Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

namespace MeasureTheory

private lemma surjective_inclusionInDoubleDual_hilbert (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let R := InnerProductSpace.toDual ℝ H
  let ψ : StrongDual ℝ H :=
    { toFun := fun x ↦ Φ (R x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun c x ↦ by simp only [map_smul, RingHom.id_apply]
      cont := Φ.continuous.comp R.continuous }
  refine ⟨R.symm ψ, ContinuousLinearMap.ext fun φ ↦ ?_⟩
  change φ (R.symm ψ) = Φ φ
  have hφ : R (R.symm φ) = φ := R.apply_symm_apply φ
  calc φ (R.symm ψ) = R (R.symm φ) (R.symm ψ) := by rw [hφ]
    _ = ⟪R.symm φ, R.symm ψ⟫_ℝ := rfl
    _ = ⟪R.symm ψ, R.symm φ⟫_ℝ := real_inner_comm _ _
    _ = ψ (R.symm φ) := InnerProductSpace.toDual_symm_apply
    _ = Φ φ := by simp [ψ, hφ]

private lemma isCompact_toWeakSpace_closedBall_hilbert (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (c : H) (r : ℝ) :
    IsCompact (toWeakSpace ℝ H '' Metric.closedBall c r) :=
  TauCeti.isCompact_toWeakSpace_closedBall (surjective_inclusionInDoubleDual_hilbert H) c r

/-! ### Part 1: Hilbert-valued `L¹` weak compactness and weak testing -/

section HilbertWeakCompactness

/-- Any family of `AEStronglyMeasurable` maps pointwise dominated a.e. by an integrable real
function `ψ` is uniformly integrable in `L¹(μ)`. -/
theorem uniformIntegrable_of_dominated {T E ι : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup E] {u : ι → T → E} {ψ : T → ℝ}
    (hu_meas : ∀ i, AEStronglyMeasurable (u i) μ) (hψ : Integrable ψ μ)
    (hdom : ∀ i, ∀ᵐ t ∂μ, ‖u i t‖ ≤ ψ t) :
    UniformIntegrable u 1 μ := by
  have hψ_memLp : MemLp ψ 1 μ := memLp_one_iff_integrable.2 hψ
  have henorm (i : ι) : ∀ᵐ t ∂μ, ‖u i t‖ₑ ≤ ‖ψ t‖ₑ :=
    (hdom i).mono fun _ ht ↦ by
      rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
        coe_nnNorm, coe_nnNorm, Real.norm_eq_abs]
      exact ht.trans (le_abs_self _)
  have hunif : UnifIntegrable u 1 μ := by
    refine unifIntegrable_iff'.2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδ'⟩ := unifIntegrable_iff'.1
      (unifIntegrable_const (ι := Unit) le_rfl ENNReal.one_ne_top hψ_memLp) ε hε
    exact ⟨δ, hδ, fun i s hs hμs ↦ (eLpNorm_mono_eNorm_ae (hu_meas i).restrict
      ((henorm i).filter_mono ae_restrict_le)).trans (hδ' () s hs hμs)⟩
  exact ⟨hunif, (iSup_le fun i ↦ eLpNorm_mono_eNorm_ae (hu_meas i) (henorm i)).trans_lt
    hψ_memLp.eLpNorm_lt_top⟩

/-- For a finite measure `μ` and a uniformly convex real Banach space `E`, every uniformly
integrable subset of `Lp E 1 μ` has weakly compact closure in `WeakSpace ℝ (Lp E 1 μ)`. -/
theorem isCompact_closure_toWeakSpace_of_uniformIntegrable_uniformConvex
    {T E : Type*} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [UniformConvexSpace E]
    {A : Set (Lp E 1 μ)}
    (hA : UniformIntegrable (fun f : A ↦ (f : T → E)) 1 μ) :
    IsCompact (closure (toWeakSpace ℝ (Lp E 1 μ) '' A)) := by
  refine TauCeti.isCompact_closure_toWeakSpace_of_forall_exists_isCompact fun ε hε ↦ ?_
  obtain ⟨C, hC⟩ := hA.spec one_ne_zero ENNReal.one_ne_top (ENNReal.ofReal_pos.2 hε)
  set R : ℝ := measureUnivNNReal μ ^ (2 : ℝ≥0∞).toReal⁻¹ * C
  set ι : Lp E 2 μ →L[ℝ] Lp E 1 μ := Lp.ofExponentLEL ℝ E one_le_two
  refine ⟨ι '' closedBall 0 R, ?_, fun f hf ↦ ?_⟩
  · have hcomp : toWeakSpace ℝ (Lp E 1 μ) ∘ ι =
        WeakSpace.map ι ∘ toWeakSpace ℝ (Lp E 2 μ) :=
      funext fun g ↦ (WeakSpace.map_apply ι g).symm
    rw [← image_comp, hcomp, image_comp]
    exact (TauCeti.isCompact_toWeakSpace_closedBall
      (Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := E) (by norm_num) (by norm_num))
      0 R).image (WeakSpace.map ι).continuous
  · set s := {x | C ≤ ‖(f : T → E) x‖₊}
    have hs : MeasurableSet s :=
      measurableSet_le measurable_const (Lp.stronglyMeasurable f).nnNorm.measurable
    set g := sᶜ.indicator (f : T → E)
    have hgC (x : T) : ‖g x‖ ≤ C := by
      by_cases hx : x ∈ s
      · simp [g, hx]
      · have hgx : g x = (f : T → E) x := indicator_of_mem (mem_compl hx) _
        rw [hgx]
        exact_mod_cast (not_le.1 hx).le
    have hg : MemLp g 2 μ :=
      MemLp.of_bound ((Lp.aestronglyMeasurable f).indicator hs.compl) C (.of_forall hgC)
    refine ⟨ι (hg.toLp g), mem_image_of_mem _ ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      exact Lp.norm_le_of_ae_bound C.coe_nonneg (hg.coeFn_toLp.mono fun x hx ↦ hx ▸ hgC x)
    · have hae : ⇑(f - ι (hg.toLp g)) =ᵐ[μ] s.indicator f := by
        filter_upwards [Lp.coeFn_sub f (ι (hg.toLp g)), hg.coeFn_toLp] with x h₁ h₃
        simp only [h₁, Pi.sub_apply, ι, Lp.coeFn_ofExponentLEL, h₃]
        simp [g, indicator_compl]
      rw [Lp.norm_def, eLpNorm_congr_ae hae]
      exact ENNReal.toReal_le_of_le_ofReal hε.le (hC ⟨f, hf⟩)

/-- **Hilbert-valued Dunford--Pettis weak compactness**: for a finite measure `μ` and a real
Hilbert space `H`, every uniformly integrable subset of `Lp H 1 μ` has weakly compact closure in
`WeakSpace ℝ (Lp H 1 μ)`. -/
theorem isCompact_closure_toWeakSpace_of_uniformIntegrable_hilbert
    {T H : Type*} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : Set (Lp H 1 μ)}
    (hA : UniformIntegrable (fun f : A ↦ (f : T → H)) 1 μ) :
    IsCompact (closure (toWeakSpace ℝ (Lp H 1 μ) '' A)) :=
  isCompact_closure_toWeakSpace_of_uniformIntegrable_uniformConvex hA

/-- Any sequence in `Lp H 1 μ` (for a finite measure `μ` and a real Hilbert space `H`) whose
representatives are uniformly integrable has a weakly convergent subsequence in `Lp H 1 μ`. -/
theorem exists_subseq_tendsto_toWeakSpace_of_uniformIntegrable_hilbert
    {T H : Type*} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {u : ℕ → Lp H 1 μ} (hu : UniformIntegrable (fun n ↦ (u n : T → H)) 1 μ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : Lp H 1 μ,
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp H 1 μ) (u (φ k))) atTop
        (𝓝 (toWeakSpace ℝ (Lp H 1 μ) v)) := by
  have hA : UniformIntegrable (fun f : Set.range u ↦ (f : T → H)) 1 μ := by
    refine ⟨unifIntegrable_iff'.2 fun ε hε ↦ ?_, ?_⟩
    · obtain ⟨δ, hδ, hδ'⟩ := unifIntegrable_iff'.1 hu.unifIntegrable ε hε
      exact ⟨δ, hδ, fun f s hs hμs ↦ by
        obtain ⟨n, hn⟩ := f.2
        exact (congrArg (fun g : Lp H 1 μ ↦ eLpNorm (g : T → H) 1 (μ.restrict s))
          hn.symm).trans_le (hδ' n s hs hμs)⟩
    · refine (iSup_le fun f ↦ ?_).trans_lt hu.iSup_eLpNorm_lt
      obtain ⟨n, hn⟩ := f.2
      exact (congrArg (fun g : Lp H 1 μ ↦ eLpNorm (g : T → H) 1 μ) hn.symm).le.trans
        (le_iSup (fun k ↦ eLpNorm (u k : T → H) 1 μ) n)
  have hK : IsCompact (closure (toWeakSpace ℝ (Lp H 1 μ) '' Set.range u)) :=
    isCompact_closure_toWeakSpace_of_uniformIntegrable_hilbert hA
  obtain ⟨v, φ, hφ, hlim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    hK (u := u) fun n ↦ mem_range_self n
  exact ⟨φ, hφ, v, hlim⟩

/-- Any sequence `u : ℕ → T → H` of `AEStronglyMeasurable` maps dominated a.e. by an integrable
real function `ψ` on a finite measure space has a subsequence converging weakly in `Lp H 1 μ`. -/
theorem exists_subseq_tendsto_toWeakSpace_of_dominated_hilbert
    {T H : Type*} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {u : ℕ → T → H} {ψ : T → ℝ}
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) μ) (hψ : Integrable ψ μ)
    (hdom : ∀ n, ∀ᵐ t ∂μ, ‖u n t‖ ≤ ψ t) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : Lp H 1 μ,
      ∀ hu_mem : ∀ n, MemLp (u n) 1 μ,
        Tendsto (fun k ↦ toWeakSpace ℝ (Lp H 1 μ) ((hu_mem (φ k)).toLp (u (φ k)))) atTop
          (𝓝 (toWeakSpace ℝ (Lp H 1 μ) v)) := by
  have hui : UniformIntegrable u 1 μ := uniformIntegrable_of_dominated hu_meas hψ hdom
  let uLp : ℕ → Lp H 1 μ := fun n ↦ (hui.memLp n).toLp (u n)
  have huLp_ui : UniformIntegrable (fun n ↦ (uLp n : T → H)) 1 μ :=
    hui.ae_eq fun n ↦ (MemLp.coeFn_toLp (hui.memLp n)).symm
  obtain ⟨φ, hφ, v, hlim⟩ := exists_subseq_tendsto_toWeakSpace_of_uniformIntegrable_hilbert huLp_ui
  exact ⟨φ, hφ, v, fun _ ↦ hlim⟩

/-- In a finite-dimensional real normed space `Y`, a family of `AEStronglyMeasurable` maps whose
scalar projections along every continuous linear functional are uniformly integrable is itself
uniformly integrable in `L¹(μ)`. -/
theorem uniformIntegrable_of_forall_dual_uniformIntegrable
    {T Y ι : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {u : ι → T → Y} (hu_meas : ∀ i, AEStronglyMeasurable (u i) μ)
    (hdual : ∀ ℓ : Y →L[ℝ] ℝ, UniformIntegrable (fun i t ↦ ℓ (u i t)) 1 μ) :
    UniformIntegrable u 1 μ := by
  classical
  let b := Module.finBasis ℝ Y
  have hcoord_ui (j : Fin (Module.finrank ℝ Y)) :
      UniformIntegrable (fun i t ↦ b.coord j (u i t)) 1 μ :=
    hdual (b.coord j).toContinuousLinearMap
  have hbound : ⨆ i, eLpNorm (u i) 1 μ < ∞ := by
    let Cj (j : Fin (Module.finrank ℝ Y)) : ℝ≥0 :=
      (⨆ k, eLpNorm (fun t ↦ b.coord j (u k t)) 1 μ).toNNReal
    refine (iSup_le fun i ↦
      (b.eLpNorm_le_sum_enorm_mul_eLpNorm_coord (hu_meas i)).trans ?_).trans_lt
        (ENNReal.coe_lt_top (r := ∑ j, ‖b j‖₊ * Cj j))
    calc ∑ j, ‖b j‖ₑ * eLpNorm (fun t ↦ b.coord j (u i t)) 1 μ
        ≤ ∑ j, (‖b j‖₊ : ℝ≥0∞) * (Cj j : ℝ≥0∞) := Finset.sum_le_sum fun j _ ↦ by
          rw [eNorm_eq_nnNorm]; refine mul_le_mul_of_nonneg_left ?_ bot_le
          exact (le_iSup (fun k ↦ eLpNorm (fun t ↦ b.coord j (u k t)) 1 μ) i).trans_eq
            (ENNReal.coe_toNNReal (hcoord_ui j).iSup_eLpNorm_lt.ne).symm
      _ = ((∑ j : Fin (Module.finrank ℝ Y), ‖b j‖₊ * Cj j : ℝ≥0) : ℝ≥0∞) := by
          simp [ENNReal.coe_mul]
  refine ⟨unifIntegrable_iff'.2 fun ε hε ↦ ?_, hbound⟩
  let d : ℕ := Module.finrank ℝ Y
  by_cases hd : d = 0
  · refine ⟨1, zero_lt_one, fun i s _ _ ↦ ?_⟩
    have : Subsingleton Y := Module.finrank_zero_iff.mp hd
    have hzero : u i = 0 := funext fun _ ↦ Subsingleton.elim _ _
    simp [hzero]
  · have hd_pos : 0 < (d : ℝ≥0∞) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
    have hne : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    have hεd : 0 < ε / d := ENNReal.div_pos hε.ne' (ENNReal.natCast_ne_top d)
    have h_each (j : Fin d) : ∃ δ > (0 : ℝ≥0∞), ∀ i s, MeasurableSet s → μ s ≤ δ →
        ‖b j‖ₑ * eLpNorm (fun t ↦ b.coord j (u i t)) 1 (μ.restrict s) ≤ ε / d := by
      by_cases hbj : ‖b j‖ₑ = 0
      · exact ⟨1, zero_lt_one, fun _ _ _ _ ↦ by simp [hbj]⟩
      · obtain ⟨δ, hδ, hδ'⟩ := unifIntegrable_iff'.1 (hcoord_ui j).unifIntegrable
          ((ε / d) / ‖b j‖ₑ) (ENNReal.div_pos hεd.ne' eNorm_ne_top)
        exact ⟨δ, hδ, fun i s hs hμs ↦
          (mul_le_mul_of_nonneg_left (hδ' i s hs hμs) bot_le).trans_eq
            (ENNReal.mul_div_cancel hbj eNorm_ne_top)⟩
    choose δ hδ_pos hδ using h_each
    refine ⟨Finset.univ.inf' Finset.univ_nonempty δ,
      (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun j _ ↦ hδ_pos j, fun i s hs hμs ↦ ?_⟩
    calc eLpNorm (u i) 1 (μ.restrict s)
        ≤ ∑ j : Fin d, ‖b j‖ₑ * eLpNorm (fun t ↦ b.coord j (u i t)) 1 (μ.restrict s) :=
          b.eLpNorm_le_sum_enorm_mul_eLpNorm_coord ((hu_meas i).restrict)
      _ ≤ ∑ _j : Fin d, ε / d := Finset.sum_le_sum fun j _ ↦
          hδ j i s hs (hμs.trans (Finset.inf'_le _ (Finset.mem_univ j)))
      _ = ε := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact ENNReal.mul_div_cancel hd_pos.ne' (ENNReal.natCast_ne_top d)

/-- In a finite-dimensional real normed space `Y`, every subset `A` of `Lp Y 1 μ` with weakly
compact closure in `WeakSpace ℝ (Lp Y 1 μ)` is uniformly integrable. -/
theorem uniformIntegrable_of_isCompact_closure_toWeakSpace_finiteDimensional
    {T Y : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {A : Set (Lp Y 1 μ)}
    (hA : IsCompact (closure (toWeakSpace ℝ (Lp Y 1 μ) '' A))) :
    UniformIntegrable (fun f : A ↦ (f : T → Y)) 1 μ := by
  refine uniformIntegrable_of_forall_dual_uniformIntegrable
    (fun f ↦ Lp.aestronglyMeasurable f.1) fun ℓ ↦ ?_
  let L : Lp Y 1 μ →L[ℝ] Lp ℝ 1 μ := ℓ.compLpL 1 μ
  have hcomp : toWeakSpace ℝ (Lp ℝ 1 μ) '' (L '' A) =
      WeakSpace.map L '' (toWeakSpace ℝ (Lp Y 1 μ) '' A) := by
    ext z; constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨toWeakSpace ℝ (Lp Y 1 μ) f, mem_image_of_mem _ hf, rfl⟩
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨L f, mem_image_of_mem _ hf, rfl⟩
  have hK : IsCompact (closure (toWeakSpace ℝ (Lp ℝ 1 μ) '' (L '' A))) := by
    have himg : IsCompact (WeakSpace.map L '' closure (toWeakSpace ℝ (Lp Y 1 μ) '' A)) :=
      hA.image (WeakSpace.map L).continuous
    refine IsCompact.of_isClosed_subset himg isClosed_closure (closure_minimal ?_ himg.isClosed)
    rw [hcomp]; exact image_mono subset_closure
  have hUI := Lp.uniformIntegrable_of_isCompact_closure_toWeakSpace hK
  refine ⟨unifIntegrable_iff'.2 fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨δ, hδ, hδ'⟩ := unifIntegrable_iff'.1 hUI.unifIntegrable ε hε
    refine ⟨δ, hδ, fun f s hs hμs ↦ ?_⟩
    rw [eLpNorm_congr_ae (((ℓ.coeFn_compLpL f.1).symm).filter_mono ae_restrict_le)]
    exact hδ' ⟨L f.1, mem_image_of_mem _ f.2⟩ s hs hμs
  · refine (iSup_le fun f ↦ ?_).trans_lt hUI.iSup_eLpNorm_lt
    rw [eLpNorm_congr_ae (ℓ.coeFn_compLpL f.1).symm]
    exact le_iSup (fun g : L '' A ↦ eLpNorm (g : T → ℝ) 1 μ) ⟨L f.1, mem_image_of_mem _ f.2⟩

/-- In a finite-dimensional real normed space `Y`, every weakly convergent sequence in `Lp Y 1 μ`
is uniformly integrable. -/
theorem uniformIntegrable_of_tendsto_toWeakSpace_finiteDimensional
    {T Y : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {u : ℕ → Lp Y 1 μ} {v : Lp Y 1 μ}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp Y 1 μ) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp Y 1 μ) v))) :
    UniformIntegrable (fun n ↦ (u n : T → Y)) 1 μ := by
  have hK_ins := hu.isCompact_insert_range
  have hK : IsCompact (closure (toWeakSpace ℝ (Lp Y 1 μ) '' Set.range u)) := by
    refine IsCompact.of_isClosed_subset hK_ins isClosed_closure (closure_minimal ?_ hK_ins.isClosed)
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact Or.inr ⟨n, rfl⟩
  have hA := uniformIntegrable_of_isCompact_closure_toWeakSpace_finiteDimensional hK
  refine ⟨unifIntegrable_iff'.2 fun ε hε ↦ ?_,
    (iSup_le fun n ↦ le_iSup (fun f : Set.range u ↦ eLpNorm (f : T → Y) 1 μ)
      ⟨u n, mem_range_self n⟩).trans_lt hA.iSup_eLpNorm_lt⟩
  obtain ⟨δ, hδ, hδ'⟩ := unifIntegrable_iff'.1 hA.unifIntegrable ε hε
  exact ⟨δ, hδ, fun n s hs hμs ↦ hδ' ⟨u n, mem_range_self n⟩ s hs hμs⟩

/-- Integration against an essentially bounded `AEStronglyMeasurable` Hilbert-valued test function
`g` defines a continuous linear functional `f ↦ ∫ t, ⟪f t, g t⟫_ℝ ∂μ` on `Lp H 1 μ`. -/
@[expose] def Lp.integralInnerCLM {T H : Type*} [MeasurableSpace T] (μ : Measure T)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : T → H) (hg_meas : AEStronglyMeasurable g μ)
    (hg_bdd : ∃ C : ℝ, ∀ᵐ t ∂μ, ‖g t‖ ≤ C) :
    StrongDual ℝ (Lp H 1 μ) :=
  let C₀ : ℝ := max hg_bdd.choose 0
  have hpt (f : Lp H 1 μ) : ∀ᵐ t ∂μ, ‖⟪(f : T → H) t, g t⟫_ℝ‖ ≤ C₀ * ‖(f : T → H) t‖ :=
    hg_bdd.choose_spec.mono fun t ht ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (ht.trans (le_max_left _ _)) (norm_nonneg _)).trans_eq
          (mul_comm _ _))
  have hint (f : Lp H 1 μ) : Integrable (fun t ↦ ⟪(f : T → H) t, g t⟫_ℝ) μ :=
    ((L1.integrable_coeFn f).norm.const_mul C₀).mono'
      (AEStronglyMeasurable.inner (Lp.aestronglyMeasurable f) hg_meas) (hpt f)
  let L : Lp H 1 μ →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ t, ⟪(f : T → H) t, g t⟫_ℝ ∂μ
      map_add' := fun f₁ f₂ ↦ by
        rw [← integral_add (hint f₁) (hint f₂)]
        exact integral_congr_ae ((Lp.coeFn_add f₁ f₂).mono fun t ht ↦ by
          simp only [ht, Pi.add_apply, inner_add_left])
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae ((Lp.coeFn_smul c f).mono fun t ht ↦ by
          simp only [ht, Pi.smul_apply, real_inner_smul_left]) }
  LinearMap.mkContinuous L C₀ fun f ↦ by
    change ‖∫ t, ⟪(f : T → H) t, g t⟫_ℝ ∂μ‖ ≤ C₀ * ‖f‖
    calc ‖∫ t, ⟪(f : T → H) t, g t⟫_ℝ ∂μ‖
        ≤ ∫ t, ‖⟪(f : T → H) t, g t⟫_ℝ‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ t, C₀ * ‖(f : T → H) t‖ ∂μ :=
          integral_mono_ae (hint f).norm ((L1.integrable_coeFn f).norm.const_mul C₀) (hpt f)
      _ = C₀ * ‖f‖ := by rw [integral_const_mul, L1.norm_eq_integral_norm]

@[simp]
theorem Lp.integralInnerCLM_apply {T H : Type*} [MeasurableSpace T] (μ : Measure T)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : T → H) (hg_meas : AEStronglyMeasurable g μ)
    (hg_bdd : ∃ C : ℝ, ∀ᵐ t ∂μ, ‖g t‖ ≤ C) (f : Lp H 1 μ) :
    Lp.integralInnerCLM μ g hg_meas hg_bdd f = ∫ t, ⟪(f : T → H) t, g t⟫_ℝ ∂μ :=
  rfl

/-- Weak convergence `u n ⇀ v` in `Lp H 1 μ` implies `∫ ⟪u n t, g t⟫ ∂μ → ∫ ⟪v t, g t⟫ ∂μ`
for every essentially bounded `AEStronglyMeasurable` test function `g : T → H`. -/
theorem tendsto_integral_inner_of_tendsto_toWeakSpace
    {T H : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : ℕ → Lp H 1 μ} {v : Lp H 1 μ}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ (Lp H 1 μ) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp H 1 μ) v)))
    {g : T → H} (hg_meas : AEStronglyMeasurable g μ)
    (hg_bdd : ∃ C : ℝ, ∀ᵐ t ∂μ, ‖g t‖ ≤ C) :
    Tendsto (fun n ↦ ∫ t, ⟪(u n : T → H) t, g t⟫_ℝ ∂μ) atTop
      (𝓝 (∫ t, ⟪(v : T → H) t, g t⟫_ℝ ∂μ)) := by
  simpa only [Lp.integralInnerCLM_apply] using
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hlim
      (Lp.integralInnerCLM μ g hg_meas hg_bdd)

/-- If `H` is separable and `u n ⇀ v` weakly in `Lp H 1 (volume.restrict (Icc a b))`, then
`∫ x in Icc a b, ⟪u n x, g x⟫_ℝ → ∫ x in Icc a b, ⟪v x, g x⟫_ℝ` for every bounded Borel measurable
test function `g : ℝ → H`. -/
theorem tendsto_integral_inner_Icc_of_tendsto_toWeakSpace_of_measurable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H] {a b : ℝ}
    {u : ℕ → Lp H 1 (volume.restrict (Icc a b))} {v : Lp H 1 (volume.restrict (Icc a b))}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ (Lp H 1 (volume.restrict (Icc a b))) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp H 1 (volume.restrict (Icc a b))) v)))
    {g : ℝ → H} (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Icc a b), ‖g x‖ ≤ C) :
    Tendsto (fun n ↦ ∫ x in Icc a b, ⟪(u n : ℝ → H) x, g x⟫_ℝ) atTop
      (𝓝 (∫ x in Icc a b, ⟪(v : ℝ → H) x, g x⟫_ℝ)) :=
  tendsto_integral_inner_of_tendsto_toWeakSpace hlim hg_meas.aestronglyMeasurable hg_bdd

/-- Weak convergence `u n ⇀ v` in `Lp E 1 μ` implies weak convergence of every set integral
`∫ t in S, u n t ∂μ ⇀ ∫ t in S, v t ∂μ` in `WeakSpace ℝ E`, for any `S : Set T` of finite
measure. -/
theorem tendsto_toWeakSpace_setIntegral_of_tendsto_toWeakSpace
    {T E : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : ℕ → Lp E 1 μ} {v : Lp E 1 μ}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ (Lp E 1 μ) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp E 1 μ) v)))
    {S : Set T} (hμS : μ S < ∞) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (∫ t in S, (u n : T → E) t ∂μ)) atTop
      (𝓝 (toWeakSpace ℝ E (∫ t in S, (v : T → E) t ∂μ))) := by
  let L := Set.setIntegralLp (𝕜 := ℝ) (E := T) (F := E) (μ := μ) (p := 1) S hμS
  have hcomp := ((WeakSpace.map L).continuous.tendsto (toWeakSpace ℝ (Lp E 1 μ) v)).comp hlim
  have hseq : (fun n ↦ WeakSpace.map L (toWeakSpace ℝ (Lp E 1 μ) (u n))) =
      fun n ↦ toWeakSpace ℝ E (∫ t in S, (u n : T → E) t ∂μ) := by
    funext n
    change toWeakSpace ℝ E (L (u n)) = _
    rw [Set.setIntegralLp_apply]
  have hval : WeakSpace.map L (toWeakSpace ℝ (Lp E 1 μ) v) =
      toWeakSpace ℝ E (∫ t in S, (v : T → E) t ∂μ) := by
    change toWeakSpace ℝ E (L v) = _
    rw [Set.setIntegralLp_apply]
  simpa only [Function.comp_def, hseq, hval] using hcomp

/-- For a measurable subset `S ⊆ Icc a b`, weak convergence `u n ⇀ v` in
`Lp E 1 (volume.restrict (Icc a b))` implies weak convergence `∫ x in S, u n x ⇀ ∫ x in S, v x`
in `WeakSpace ℝ E`. -/
theorem tendsto_toWeakSpace_setIntegral_Icc_of_tendsto_toWeakSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ}
    {u : ℕ → Lp E 1 (volume.restrict (Icc a b))} {v : Lp E 1 (volume.restrict (Icc a b))}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ (Lp E 1 (volume.restrict (Icc a b))) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp E 1 (volume.restrict (Icc a b))) v)))
    {S : Set ℝ} (hS : MeasurableSet S) (hSub : S ⊆ Icc a b) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (∫ x in S, (u n : ℝ → E) x)) atTop
      (𝓝 (toWeakSpace ℝ E (∫ x in S, (v : ℝ → E) x))) := by
  have hres := tendsto_toWeakSpace_setIntegral_of_tendsto_toWeakSpace hlim
    (measure_lt_top (volume.restrict (Icc a b)) S)
  rwa [Measure.restrict_restrict hS, inter_eq_self_of_subset_left hSub] at hres

/-- Scalar projections of a weakly convergent sequence in `Lp H 1 (volume.restrict (Icc a b))`
converge weakly in scalar `L¹([a, b])` in the sense of `MeasureTheory.TendstoWeaklyL1On`. -/
theorem tendstoWeaklyL1On_inner_of_tendsto_toWeakSpace
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a b : ℝ}
    {u : ℕ → Lp H 1 (volume.restrict (Icc a b))} {v : Lp H 1 (volume.restrict (Icc a b))}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ (Lp H 1 (volume.restrict (Icc a b))) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp H 1 (volume.restrict (Icc a b))) v)))
    (y : H) :
    TendstoWeaklyL1On (fun n x ↦ ⟪(u n : ℝ → H) x, y⟫_ℝ) (fun x ↦ ⟪(v : ℝ → H) x, y⟫_ℝ) a b := by
  refine tendstoWeaklyL1On_iff.2 ⟨fun k ↦ (L1.integrable_coeFn (u k)).inner_const y,
    (L1.integrable_coeFn v).inner_const y, fun g hg ⟨C, hC⟩ ↦ ?_⟩
  have htest := tendsto_integral_inner_of_tendsto_toWeakSpace hlim
    (hg.smul_const y) ⟨max C 0 * ‖y‖, hC.mono fun x hx ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left _ _)) (norm_nonneg _)⟩
  have hseq (k : ℕ) :
      ∫ x in Icc a b, ⟪(u k : ℝ → H) x, g x • y⟫_ℝ =
        ∫ x in Icc a b, ⟪(u k : ℝ → H) x, y⟫_ℝ * g x :=
    integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [real_inner_smul_right, mul_comm])
  have hval :
      ∫ x in Icc a b, ⟪(v : ℝ → H) x, g x • y⟫_ℝ =
        ∫ x in Icc a b, ⟪(v : ℝ → H) x, y⟫_ℝ * g x :=
    integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [real_inner_smul_right, mul_comm])
  simpa only [hseq, hval] using htest

end HilbertWeakCompactness

/-! ### Part 2: Mazur weak-to-pointwise convex convergence and Carathéodory usc convergence -/

section MazurCaratheodory

/-- **Mazur's lemma** with tail index sets `s k ⊆ Ici k`: every weakly convergent sequence in a
real normed space admits finite convex combinations from successive tails converging in norm. -/
theorem exists_tendsto_sum_smul_Ici_of_tendsto_toWeakSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℕ → E} {v : E}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E v))) :
    ∃ (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ),
      (∀ k i, i ∈ s k → k ≤ i) ∧ (∀ k i, i ∈ s k → 0 ≤ w k i) ∧
        (∀ k, (∑ i ∈ s k, w k i) = 1) ∧
          Tendsto (fun k ↦ ∑ i ∈ s k, w k i • u i) atTop (𝓝 v) := by
  obtain ⟨s₀, w₀, hw₀, hsum₀, hlim₀⟩ := TauCeti.exists_tendsto_sum_smul_of_tendsto_weak hu
  refine ⟨fun k ↦ (s₀ k).image (k + ·), fun k j ↦ w₀ k (j - k), fun k i hi ↦ ?_,
    fun k i hi ↦ ?_, fun k ↦ ?_, ?_⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hi; omega
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi; simpa using hw₀ k j hj
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ add_left_cancel h)]; simpa using hsum₀ k
  · refine hlim₀.congr fun k ↦ ?_
    rw [Finset.sum_image (fun _ _ _ _ h ↦ add_left_cancel h)]; simp

/-- Passing from weak convergence in `Lp E 1 μ` to tail convex combinations converging strongly in
`Lp E 1 μ` and along a further subsequence `μ`-almost everywhere. -/
theorem exists_ae_tendsto_sum_smul_Ici_of_tendsto_toWeakSpace
    {T E : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → Lp E 1 μ} {v : Lp E 1 μ}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp E 1 μ) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp E 1 μ) v))) :
    ∃ (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (φ : ℕ → ℕ),
      (∀ k i, i ∈ s k → k ≤ i) ∧ (∀ k i, i ∈ s k → 0 ≤ w k i) ∧
        (∀ k, (∑ i ∈ s k, w k i) = 1) ∧
        Tendsto (fun k ↦ ∑ i ∈ s k, w k i • u i) atTop (𝓝 v) ∧ StrictMono φ ∧
        ∀ᵐ t ∂μ, Tendsto (fun m ↦ ∑ i ∈ s (φ m), w (φ m) i • (u i : T → E) t) atTop
          (𝓝 ((v : T → E) t)) := by
  obtain ⟨s, w, hge, hnn, hsum, hlim⟩ := exists_tendsto_sum_smul_Ici_of_tendsto_toWeakSpace hu
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hcoe (k : ℕ) :
      ((∑ i ∈ s k, w k i • u i : Lp E 1 μ) : T → E) =ᵐ[μ]
        fun t ↦ ∑ i ∈ s k, w k i • (u i : T → E) t := by
    filter_upwards [Lp.coeFn_fun_finsetSum (s k) (fun i ↦ w k i • u i),
      ae_all_iff.2 fun i ↦ Lp.coeFn_smul (w k i) (u i)] with t hsum_t hsmul_t
    rw [hsum_t]
    exact Finset.sum_congr rfl fun i _ ↦ hsmul_t i
  refine ⟨s, w, φ, hge, hnn, hsum, hlim, hφ_mono, ?_⟩
  filter_upwards [hφ_ae, ae_all_iff.2 hcoe] with t ht_lim ht_coe
  exact ht_lim.congr fun m ↦ ht_coe (φ m)

/-- **Pointwise tail convex-hull inclusion**: if `u n ⇀ v` weakly in `Lp E 1 μ`, then for `μ`-a.e.
`t`, `v t` belongs to `⋂ N : ℕ, closure (convexHull ℝ {x : E | ∃ n ≥ N, x = u n t})`. -/
theorem ae_mem_iInter_closure_convexHull_of_tendsto_toWeakSpace
    {T E : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → Lp E 1 μ} {v : Lp E 1 μ}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp E 1 μ) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp E 1 μ) v))) :
    ∀ᵐ t ∂μ, (v : T → E) t ∈
      ⋂ N : ℕ, closure (convexHull ℝ {x : E | ∃ n ≥ N, x = (u n : T → E) t}) := by
  obtain ⟨s, w, φ, hge, hnn, hsum, -, hφ_mono, hae⟩ :=
    exists_ae_tendsto_sum_smul_Ici_of_tendsto_toWeakSpace hu
  filter_upwards [hae] with t ht
  rw [mem_iInter]
  intro N
  refine mem_closure_of_tendsto ht (eventually_atTop.2 ⟨N, fun m hm ↦ ?_⟩)
  refine (convex_convexHull ℝ _).sum_mem (fun i hi ↦ hnn _ _ hi) (hsum _) fun i hi ↦ ?_
  exact subset_convexHull ℝ _ ⟨i, (hm.trans (hφ_mono.id_le m)).trans (hge _ _ hi), rfl⟩

/-- Function-level version of `ae_mem_iInter_closure_convexHull_of_tendsto_toWeakSpace` for a
sequence of integrable functions converging weakly in `Lp E 1 μ`. -/
theorem ae_mem_iInter_closure_convexHull_of_integrable_tendsto_toWeakSpace
    {T E : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → T → E} {v : T → E} (hu_int : ∀ n, Integrable (u n) μ) (hv_int : Integrable v μ)
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp E 1 μ)
      ((memLp_one_iff_integrable.2 (hu_int n)).toLp (u n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp E 1 μ) ((memLp_one_iff_integrable.2 hv_int).toLp v)))) :
    ∀ᵐ t ∂μ, v t ∈ ⋂ N : ℕ, closure (convexHull ℝ {x : E | ∃ n ≥ N, x = u n t}) := by
  have hmem := ae_mem_iInter_closure_convexHull_of_tendsto_toWeakSpace hu
  have hcoe_u (n : ℕ) :
      (((memLp_one_iff_integrable.2 (hu_int n)).toLp (u n) : Lp E 1 μ) : T → E) =ᵐ[μ] u n :=
    MemLp.coeFn_toLp _
  have hcoe_v :
      (((memLp_one_iff_integrable.2 hv_int).toLp v : Lp E 1 μ) : T → E) =ᵐ[μ] v :=
    MemLp.coeFn_toLp _
  filter_upwards [hmem, hcoe_v, ae_all_iff.2 hcoe_u] with t ht htv htu
  rw [← htv]
  simpa only [htu] using ht

private lemma ae_norm_le_of_tendsto_toWeakSpace_dominated {T H : Type*} [MeasurableSpace T]
    {μ : Measure T} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : ℕ → Lp H 1 μ} {v : Lp H 1 μ} {ψ : T → ℝ}
    (hdom : ∀ n, ∀ᵐ s ∂μ, ‖(u n : T → H) s‖ ≤ ψ s)
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ (Lp H 1 μ) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp H 1 μ) v))) :
    ∀ᵐ s ∂μ, ‖(v : T → H) s‖ ≤ ψ s := by
  filter_upwards [ae_mem_iInter_closure_convexHull_of_tendsto_toWeakSpace hlim,
    ae_all_iff.2 hdom] with s hs_hull hs_dom
  have hsub : {y : H | ∃ n ≥ 0, y = (u n : T → H) s} ⊆ Metric.closedBall (0 : H) (ψ s) := by
    rintro _ ⟨n, -, rfl⟩; simpa [mem_closedBall, dist_zero_right] using hs_dom n
  have hmem : (v : T → H) s ∈ Metric.closedBall (0 : H) (ψ s) :=
    closure_minimal (convexHull_min hsub (convex_closedBall 0 (ψ s))) isClosed_closedBall
      ((mem_iInter.1 hs_hull) 0)
  simpa [mem_closedBall, dist_zero_right] using hmem

/-- If `u n ⇀ v` weakly in `Lp E 1 μ` and `(u n : T → E) t ⇀ x t` weakly in `WeakSpace ℝ E`
for `μ`-a.e. `t`, then `(v : T → E) =ᵐ[μ] x`. -/
theorem ae_eq_of_tendsto_toWeakSpace_of_ae_tendsto_weak
    {T E : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → Lp E 1 μ} {v : Lp E 1 μ} {x : T → E}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp E 1 μ) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp E 1 μ) v)))
    (hx : ∀ᵐ t ∂μ, Tendsto (fun n ↦ toWeakSpace ℝ E ((u n : T → E) t)) atTop
      (𝓝 (toWeakSpace ℝ E (x t)))) :
    (v : T → E) =ᵐ[μ] x := by
  filter_upwards [ae_mem_iInter_closure_convexHull_of_tendsto_toWeakSpace hu, hx] with t ht htx
  refine SeparatingDual.eq_iff_forall_dual_eq (R := ℝ) |>.2 fun φ ↦ ?_
  have hφ_lim : Tendsto (fun n ↦ φ ((u n : T → E) t)) atTop (𝓝 (φ (x t))) :=
    ((WeakBilin.eval_continuous (topDualPairing ℝ E).flip φ).tendsto
      (toWeakSpace ℝ E (x t))).comp htx
  have hε (ε : ℝ) (hε_pos : 0 < ε) : |φ ((v : T → E) t) - φ (x t)| ≤ ε := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hφ_lim ε hε_pos)
    let K : Set E := φ.toLinearMap ⁻¹' Metric.closedBall (φ (x t)) ε
    have hK_conv : Convex ℝ K := (convex_closedBall (φ (x t)) ε).linear_preimage φ.toLinearMap
    have hK_closed : IsClosed K := isClosed_closedBall.preimage φ.continuous
    have hsub : {y : E | ∃ n ≥ N, y = (u n : T → E) t} ⊆ K := by
      rintro _ ⟨n, hn, rfl⟩
      simpa [K, Real.dist_eq] using (hN n hn).le
    have hmem : (v : T → E) t ∈ K :=
      closure_minimal (convexHull_min hsub hK_conv) hK_closed ((mem_iInter.1 ht) N)
    simpa [K, Real.dist_eq] using hmem
  rw [← sub_eq_zero, ← abs_eq_zero]
  exact le_antisymm
    (le_of_forall_pos_le_add fun ε hε_pos ↦ by simpa only [zero_add] using hε ε hε_pos)
    (abs_nonneg _)

/-- **Hilbert weak dominated convergence theorem**: on a finite measure space, a sequence in
`Lp H 1 μ` dominated a.e. by an integrable real function `ψ` that converges `μ`-a.e. in
`WeakSpace ℝ H` to `v` converges weakly to `v` in `Lp H 1 μ`. -/
theorem tendsto_toWeakSpace_of_dominated_of_ae_tendsto_weak
    {T H : Type*} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {u : ℕ → Lp H 1 μ} {v : Lp H 1 μ} {ψ : T → ℝ} (hψ : Integrable ψ μ)
    (hdom : ∀ n, ∀ᵐ t ∂μ, ‖(u n : T → H) t‖ ≤ ψ t)
    (hx : ∀ᵐ t ∂μ, Tendsto (fun n ↦ toWeakSpace ℝ H ((u n : T → H) t)) atTop
      (𝓝 (toWeakSpace ℝ H ((v : T → H) t)))) :
    Tendsto (fun n ↦ toWeakSpace ℝ (Lp H 1 μ) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp H 1 μ) v)) := by
  refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun Φ ↦ ?_
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ns', hns', hcomp_mono⟩ := strictMono_subseq_of_tendsto_atTop hns
  have hui : UniformIntegrable (fun k ↦ ((u (ns (ns' k)) : Lp H 1 μ) : T → H)) 1 μ :=
    uniformIntegrable_of_dominated
      (fun k ↦ Lp.aestronglyMeasurable (u (ns (ns' k)))) hψ (fun k ↦ hdom (ns (ns' k)))
  obtain ⟨φ, hφ, y, hy⟩ := exists_subseq_tendsto_toWeakSpace_of_uniformIntegrable_hilbert hui
  have hxy : ∀ᵐ t ∂μ, Tendsto (fun m ↦ toWeakSpace ℝ H ((u (ns (ns' (φ m))) : T → H) t))
      atTop (𝓝 (toWeakSpace ℝ H ((v : T → H) t))) :=
    hx.mono fun t ht ↦ ht.comp (hcomp_mono.comp hφ).tendsto_atTop
  have hy_v : y = v := Lp.ext (ae_eq_of_tendsto_toWeakSpace_of_ae_tendsto_weak hy hxy)
  refine ⟨ns' ∘ φ, ?_⟩
  have hΦ := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hy Φ
  simpa only [Function.comp_def, hy_v] using hΦ

/-- **Carathéodory upper-semicontinuous convergence theorem**: if `G t (x₀ t)` is closed and
convex a.e., `G t` is norm-to-weak upper hemicontinuous at `x₀ t` a.e., `xSeq n t → x₀ t` a.e.,
`vSeq n t ∈ G t (xSeq n t)` a.e., and `vSeq n ⇀ v` weakly in `Lp E 1 μ`, then `v t ∈ G t (x₀ t)`
for `μ`-a.e. `t`. -/
theorem ae_mem_of_tendsto_toWeakSpace_of_usc
    {T X E : Type*} [MeasurableSpace T] {μ : Measure T} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : T → X → Set E} {xSeq : ℕ → T → X} {x₀ : T → X}
    {vSeq : ℕ → Lp E 1 μ} {v : Lp E 1 μ}
    (hclosed : ∀ᵐ t ∂μ, IsClosed (G t (x₀ t)))
    (hconv : ∀ᵐ t ∂μ, Convex ℝ (G t (x₀ t)))
    (husc : ∀ᵐ t ∂μ, UpperHemicontinuousAt (fun x ↦ toWeakSpace ℝ E '' G t x) (x₀ t))
    (hx : ∀ᵐ t ∂μ, Tendsto (fun n ↦ xSeq n t) atTop (𝓝 (x₀ t)))
    (hv_mem : ∀ n, ∀ᵐ t ∂μ, (vSeq n : T → E) t ∈ G t (xSeq n t))
    (hv_weak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp E 1 μ) (vSeq n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp E 1 μ) v))) :
    ∀ᵐ t ∂μ, (v : T → E) t ∈ G t (x₀ t) := by
  filter_upwards [hclosed, hconv, husc, hx, ae_all_iff.2 hv_mem,
    ae_mem_iInter_closure_convexHull_of_tendsto_toWeakSpace hv_weak] with
    t ht_closed ht_conv ht_usc ht_x ht_mem ht_hull
  by_contra hnot
  obtain ⟨φ, α, hG_lt, hlt_v⟩ :=
    geometric_hahn_banach_closed_point ht_conv ht_closed hnot
  let U : Set (WeakSpace ℝ E) := {z : WeakSpace ℝ E | φ ((toWeakSpace ℝ E).symm z) < α}
  have hU_open : IsOpen U :=
    isOpen_Iio.preimage (WeakBilin.eval_continuous (topDualPairing ℝ E).flip φ)
  have hG_sub_U : toWeakSpace ℝ E '' G t (x₀ t) ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact hG_lt y hy
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht_x.eventually (ht_usc.forall_isOpen U hU_open hG_sub_U))
  let Hα : Set E := {y : E | φ y ≤ α}
  have htail_sub : {y : E | ∃ n ≥ N, y = (vSeq n : T → E) t} ⊆ Hα := by
    rintro _ ⟨n, hn, rfl⟩
    have hlt : φ ((vSeq n : T → E) t) < α := hN n hn (mem_image_of_mem _ (ht_mem n))
    exact hlt.le
  have hv_le : φ ((v : T → E) t) ≤ α :=
    closure_minimal (convexHull_min htail_sub (convex_halfSpace_le φ.toLinearMap.isLinear α))
      (isClosed_Iic.preimage φ.continuous) ((mem_iInter.1 ht_hull) N)
  exact hlt_v.not_ge hv_le

/-- Function-level version of `ae_mem_of_tendsto_toWeakSpace_of_usc` for integrable maps. -/
theorem ae_mem_of_integrable_tendsto_toWeakSpace_of_usc
    {T X E : Type*} [MeasurableSpace T] {μ : Measure T} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : T → X → Set E} {xSeq : ℕ → T → X} {x₀ : T → X}
    {vSeq : ℕ → T → E} {v : T → E}
    (hvSeq_int : ∀ n, Integrable (vSeq n) μ) (hv_int : Integrable v μ)
    (hclosed : ∀ᵐ t ∂μ, IsClosed (G t (x₀ t)))
    (hconv : ∀ᵐ t ∂μ, Convex ℝ (G t (x₀ t)))
    (husc : ∀ᵐ t ∂μ, UpperHemicontinuousAt (fun x ↦ toWeakSpace ℝ E '' G t x) (x₀ t))
    (hx : ∀ᵐ t ∂μ, Tendsto (fun n ↦ xSeq n t) atTop (𝓝 (x₀ t)))
    (hv_mem : ∀ n, ∀ᵐ t ∂μ, vSeq n t ∈ G t (xSeq n t))
    (hv_weak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp E 1 μ)
      ((memLp_one_iff_integrable.2 (hvSeq_int n)).toLp (vSeq n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp E 1 μ) ((memLp_one_iff_integrable.2 hv_int).toLp v)))) :
    ∀ᵐ t ∂μ, v t ∈ G t (x₀ t) := by
  let vSeqLp : ℕ → Lp E 1 μ := fun n ↦ (memLp_one_iff_integrable.2 (hvSeq_int n)).toLp (vSeq n)
  have hvSeq_mem : ∀ n, ∀ᵐ t ∂μ, (vSeqLp n : T → E) t ∈ G t (xSeq n t) := fun n ↦
    (MemLp.coeFn_toLp (memLp_one_iff_integrable.2 (hvSeq_int n))).mp
      ((hv_mem n).mono fun t ht hcoe ↦ hcoe ▸ ht)
  have hres := ae_mem_of_tendsto_toWeakSpace_of_usc hclosed hconv husc hx hvSeq_mem hv_weak
  filter_upwards [MemLp.coeFn_toLp (memLp_one_iff_integrable.2 hv_int), hres] with t hcoe ht
  rwa [← hcoe]

/-- On a first-countable space `X`, any locally bounded correspondence `G : X → Set H` into a real
Hilbert space whose graph is sequentially norm-to-weak closed at `x₀` is norm-to-weak upper
hemicontinuous at `x₀`. -/
theorem upperHemicontinuousAt_toWeakSpace_of_seqClosed_of_locallyBounded
    {X H : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {G : X → Set H} {x₀ : X}
    (hbdd : ∃ U ∈ 𝓝 x₀, ∃ R : ℝ, ∀ x ∈ U, ∀ y ∈ G x, ‖y‖ ≤ R)
    (hseq : ∀ (x : ℕ → X) (y : ℕ → H) (y₀ : H),
      Tendsto x atTop (𝓝 x₀) → (∀ n, y n ∈ G (x n)) →
      Tendsto (fun n ↦ toWeakSpace ℝ H (y n)) atTop (𝓝 (toWeakSpace ℝ H y₀)) → y₀ ∈ G x₀) :
    UpperHemicontinuousAt (fun x ↦ toWeakSpace ℝ H '' G x) x₀ := by
  refine UpperHemicontinuousAt.of_forall_isOpen fun U hU hGU ↦ ?_
  by_contra hnot
  obtain ⟨V, hVx₀, R, hR⟩ := hbdd
  obtain ⟨B, hB⟩ := Filter.exists_antitone_basis (𝓝 x₀)
  have hbad (n : ℕ) : ∃ x ∈ B n ∩ V, ∃ y ∈ G x, toWeakSpace ℝ H y ∉ U := by
    by_contra hnone
    push Not at hnone
    have hev : ∀ᶠ x in 𝓝 x₀, toWeakSpace ℝ H '' G x ⊆ U := by
      refine Filter.mem_of_superset (inter_mem (hB.mem n) hVx₀) ?_
      rintro x hx _ ⟨y, hy, rfl⟩
      exact hnone x hx y hy
    exact hnot hev
  choose x hxV y hyG hyU using hbad
  have hx_tend : Tendsto x atTop (𝓝 x₀) :=
    hB.toHasBasis.tendsto_right_iff.2 fun n _ ↦
      eventually_atTop.2 ⟨n, fun m hm ↦ hB.antitone hm (hxV m).1⟩
  have hK : IsCompact (toWeakSpace ℝ H '' closedBall (0 : H) (max R 0)) :=
    isCompact_toWeakSpace_closedBall_hilbert H 0 (max R 0)
  have hK_cl : IsCompact (closure (toWeakSpace ℝ H '' closedBall (0 : H) (max R 0))) := by
    rw [hK.isClosed.closure_eq]
    exact hK
  obtain ⟨y₀, φ, hφ, hlim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hK_cl
    (u := y) fun n ↦ by
      rw [mem_closedBall_zero_iff]
      exact (hR (x n) (hxV n).2 (y n) (hyG n)).trans (le_max_left _ _)
  have hy₀_mem : y₀ ∈ G x₀ :=
    hseq (x ∘ φ) (y ∘ φ) y₀ (hx_tend.comp hφ.tendsto_atTop) (fun k ↦ hyG (φ k)) hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (hU.mem_nhds (hGU (mem_image_of_mem _ hy₀_mem)))).exists
  exact hyU (φ k) hk

/-- Sequential Carathéodory convergence theorem in a real Hilbert space: if `G t` has closed
convex values a.e., is locally bounded and sequentially norm-to-weak closed at `x₀ t` a.e.,
`xSeq n t → x₀ t` a.e., `vSeq n t ∈ G t (xSeq n t)` a.e., and `vSeq n ⇀ v` weakly in `Lp H 1 μ`,
then `v t ∈ G t (x₀ t)` a.e. -/
theorem ae_mem_of_tendsto_toWeakSpace_of_seqClosed_of_locallyBounded
    {T X H : Type*} [MeasurableSpace T] {μ : Measure T}
    [TopologicalSpace X] [FirstCountableTopology X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {G : T → X → Set H} {xSeq : ℕ → T → X} {x₀ : T → X}
    {vSeq : ℕ → Lp H 1 μ} {v : Lp H 1 μ}
    (hclosed : ∀ᵐ t ∂μ, IsClosed (G t (x₀ t)))
    (hconv : ∀ᵐ t ∂μ, Convex ℝ (G t (x₀ t)))
    (hbdd : ∀ᵐ t ∂μ, ∃ U ∈ 𝓝 (x₀ t), ∃ R : ℝ, ∀ x ∈ U, ∀ y ∈ G t x, ‖y‖ ≤ R)
    (hseq : ∀ᵐ t ∂μ, ∀ (x : ℕ → X) (y : ℕ → H) (y₀ : H),
      Tendsto x atTop (𝓝 (x₀ t)) → (∀ n, y n ∈ G t (x n)) →
      Tendsto (fun n ↦ toWeakSpace ℝ H (y n)) atTop (𝓝 (toWeakSpace ℝ H y₀)) →
        y₀ ∈ G t (x₀ t))
    (hx : ∀ᵐ t ∂μ, Tendsto (fun n ↦ xSeq n t) atTop (𝓝 (x₀ t)))
    (hv_mem : ∀ n, ∀ᵐ t ∂μ, (vSeq n : T → H) t ∈ G t (xSeq n t))
    (hv_weak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp H 1 μ) (vSeq n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp H 1 μ) v))) :
    ∀ᵐ t ∂μ, (v : T → H) t ∈ G t (x₀ t) := by
  have husc : ∀ᵐ t ∂μ, UpperHemicontinuousAt (fun x ↦ toWeakSpace ℝ H '' G t x) (x₀ t) :=
    hbdd.mp (hseq.mono fun t ht_seq ht_bdd ↦
      upperHemicontinuousAt_toWeakSpace_of_seqClosed_of_locallyBounded ht_bdd ht_seq)
  exact ae_mem_of_tendsto_toWeakSpace_of_usc hclosed hconv husc hx hv_mem hv_weak

end MazurCaratheodory

/-! ### Part 3: Measurable selection along measurable curves -/

section CaratheodorySelection

/-- Selecting along a finite-range simple function `s : T →ₛ Y` from a family of measurable
selectors `sel : Y → T → Z` preserves measurability. -/
theorem SimpleFunc.measurable_comp_selection {T Y Z : Type*} [MeasurableSpace T]
    [MeasurableSpace Z] {sel : Y → T → Z} (hsel : ∀ y : Y, Measurable (sel y))
    (s : SimpleFunc T Y) :
    Measurable (fun t ↦ sel (s t) t) := by
  intro A hA
  have heq : (fun t ↦ sel (s t) t) ⁻¹' A = ⋃ c ∈ s.range, (s ⁻¹' {c} ∩ (sel c) ⁻¹' A) := by
    ext t
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, exists_prop]
    constructor
    · intro ht; exact ⟨s t, s.mem_range_self t, rfl, ht⟩
    · rintro ⟨c, -, rfl, ht⟩; exact ht
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun c _ ↦ (s.measurableSet_fiber c).inter ((hsel c) hA)

/-- Any lower-hemicontinuous set-valued map on a topological space with `OpensMeasurableSpace`
is Effros measurable. -/
theorem LowerHemicontinuous.isEffrosMeasurable {T Y : Type*} [TopologicalSpace T]
    [MeasurableSpace T] [OpensMeasurableSpace T] [TopologicalSpace Y]
    {Φ : T → Set Y} (hΦ : LowerHemicontinuous Φ) :
    IsEffrosMeasurable Φ := fun U hU ↦
  (lowerHemicontinuous_iff_isOpen_inter_nonempty.1 hΦ U hU).measurableSet

private lemma isEffrosMeasurable_closedBall_of_openPreimage {T Y : Type*} [MeasurableSpace T]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [SeparableSpace Y]
    {f : T → Y} (hpre : ∀ V : Set Y, IsOpen V → MeasurableSet (f ⁻¹' V)) {r : ℝ} (hr : 0 ≤ r) :
    IsEffrosMeasurable (fun t ↦ Metric.closedBall (f t) r) := by
  classical
  intro U hU
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have heq : SetValuedMap.preimage (fun t ↦ Metric.closedBall (f t) 0) U = f ⁻¹' U := by
      ext t; rw [SetValuedMap.mem_preimage_iff]; simp
    rw [heq]; exact hpre U hU
  · obtain ⟨d, hd⟩ := exists_dense_seq Y
    have heq : SetValuedMap.preimage (fun t ↦ Metric.closedBall (f t) r) U =
        ⋃ k : ℕ, if d k ∈ U then f ⁻¹' Metric.ball (d k) r else ∅ := by
      ext t
      simp only [SetValuedMap.mem_preimage_iff, mem_iUnion]
      constructor
      · rintro ⟨y, hy_ball, hy_U⟩
        have hcl : y ∈ closure (Metric.ball (f t) r) := by
          rwa [closure_ball (f t) hr_pos.ne']
        obtain ⟨k, hk⟩ := hd.exists_mem_open (isOpen_ball.inter hU)
          (closure_inter_open_nonempty_iff hU |>.1 ⟨y, hcl, hy_U⟩)
        exact ⟨k, by simp [hk.2, mem_ball_comm.1 hk.1]⟩
      · rintro ⟨k, hk⟩
        by_cases hdk : d k ∈ U
        · simp only [hdk, ↓reduceIte, mem_preimage] at hk
          exact ⟨d k, mem_closedBall.2 (mem_ball_comm.1 hk).le, hdk⟩
        · simp [hdk] at hk
    rw [heq]
    refine MeasurableSet.iUnion fun k ↦ ?_
    by_cases hdk : d k ∈ U
    · simp only [hdk, ↓reduceIte]; exact hpre _ isOpen_ball
    · simp [hdk]

/-- For a measurable map `f : T → Y` into a separable normed space and `0 ≤ r`, the closed-ball
multifunction `t ↦ Metric.closedBall (f t) r` is Effros measurable. -/
theorem Measurable.isEffrosMeasurable_closedBall {T Y : Type*} [MeasurableSpace T]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [SeparableSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : T → Y} (hf : Measurable f) {r : ℝ} (hr : 0 ≤ r) :
    IsEffrosMeasurable (fun t ↦ Metric.closedBall (f t) r) :=
  isEffrosMeasurable_closedBall_of_openPreimage (fun _ hV ↦ hf hV.measurableSet) hr

/-- For a continuous map `f : T → Y` into a separable normed space and `0 ≤ r`, the closed-ball
multifunction `t ↦ Metric.closedBall (f t) r` is Effros measurable. -/
theorem Continuous.isEffrosMeasurable_closedBall {T Y : Type*} [TopologicalSpace T]
    [MeasurableSpace T] [OpensMeasurableSpace T]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [SeparableSpace Y]
    {f : T → Y} (hf : Continuous f) {r : ℝ} (hr : 0 ≤ r) :
    IsEffrosMeasurable (fun t ↦ Metric.closedBall (f t) r) :=
  isEffrosMeasurable_closedBall_of_openPreimage (fun _ hV ↦ (hf.isOpen_preimage _ hV).measurableSet)
    hr

/-- If `g : X → H` is continuous into a real Hilbert space, then `x ↦ closedBall (g x) r` is
norm-to-weak upper hemicontinuous. -/
theorem Continuous.upperHemicontinuous_toWeakSpace_closedBall
    {X H : Type*} [TopologicalSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {g : X → H} (hg : Continuous g) (r : ℝ) :
    UpperHemicontinuous (fun x ↦ toWeakSpace ℝ H '' Metric.closedBall (g x) r) := by
  intro x₀
  refine UpperHemicontinuousAt.of_forall_isOpen fun U hU hGU ↦ ?_
  have hK : IsCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) r) :=
    isCompact_toWeakSpace_closedBall_hilbert H 0 r
  let Φ : X × WeakSpace ℝ H → WeakSpace ℝ H := fun p ↦ toWeakSpace ℝ H (g p.1) + p.2
  have hΦ_cont : Continuous Φ :=
    ((toWeakSpaceCLM ℝ H).continuous.comp hg).comp continuous_fst |>.add continuous_snd
  have hprod_sub : ({x₀} : Set X) ×ˢ (toWeakSpace ℝ H '' Metric.closedBall (0 : H) r) ⊆
      Φ ⁻¹' U := by
    rintro ⟨x, z⟩ ⟨hx, y, hy, rfl⟩
    dsimp only at hx
    rw [mem_singleton_iff.1 hx]
    change toWeakSpace ℝ H (g x₀) + toWeakSpace ℝ H y ∈ U
    rw [← map_add]
    refine hGU (mem_image_of_mem (toWeakSpace ℝ H) ?_)
    simpa [mem_closedBall, dist_eq_norm] using hy
  obtain ⟨V, W, hV, hW, hx₀V, hKW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hK (hU.preimage hΦ_cont) hprod_sub
  filter_upwards [hV.mem_nhds (hx₀V (mem_singleton x₀))] with x hxV
  rintro _ ⟨y, hy, rfl⟩
  have hsub : y - g x ∈ Metric.closedBall (0 : H) r := by
    simpa [mem_closedBall, dist_eq_norm] using hy
  have hmem := @hVW (x, toWeakSpace ℝ H (y - g x))
    ⟨hxV, hKW (mem_image_of_mem (toWeakSpace ℝ H) hsub)⟩
  change toWeakSpace ℝ H (g x) + toWeakSpace ℝ H (y - g x) ∈ U at hmem
  rwa [← map_add, add_sub_cancel] at hmem

private lemma exists_integrable_ae_mem_of_stronglyMeasurable_borel
    {T H : Type*} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {G : T → H → Set H} {ψ : T → ℝ} {u : T → H}
    (hG_ne : ∀ᵐ t ∂μ, ∀ x, (G t x).Nonempty)
    (hG_closed : ∀ᵐ t ∂μ, ∀ x, IsClosed (G t x))
    (hG_conv : ∀ᵐ t ∂μ, ∀ x, Convex ℝ (G t x))
    (hG_meas : ∀ x : H, IsEffrosMeasurable (fun t ↦ G t x))
    (hG_usc : ∀ᵐ t ∂μ, UpperHemicontinuous (fun x ↦ toWeakSpace ℝ H '' G t x))
    (hψ : Integrable ψ μ) (hG_bdd : ∀ᵐ t ∂μ, ∀ x, ∀ w ∈ G t x, ‖w‖ ≤ ψ t)
    (hu : StronglyMeasurable u) :
    ∃ v : T → H, StronglyMeasurable v ∧ Integrable v μ ∧
      (∀ᵐ t ∂μ, ‖v t‖ ≤ ψ t) ∧ ∀ᵐ t ∂μ, v t ∈ G t (u t) := by
  classical
  let N : Set T := toMeasurable μ
    {t | ¬((∀ x, (G t x).Nonempty) ∧ (∀ x, IsClosed (G t x)) ∧ (∀ x, Convex ℝ (G t x)))}
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : μ N = 0 :=
    (measure_toMeasurable _).trans (ae_iff.1 (hG_ne.and (hG_closed.and hG_conv)))
  let S : Set T := Nᶜ
  have hSm : MeasurableSet S := hNm.compl
  have hS_ae : ∀ᵐ t ∂μ, t ∈ S := ae_iff.2 (by simpa [S] using hN0)
  let G' : T → H → Set H := fun t x ↦ if t ∈ S then G t x else {0}
  have hG'_good (t : T) (ht : t ∈ S) :
      (∀ x, (G t x).Nonempty) ∧ (∀ x, IsClosed (G t x)) ∧ (∀ x, Convex ℝ (G t x)) := by
    by_contra hbad; exact ht (subset_toMeasurable _ _ hbad)
  have hG'_ne (c : H) (t : T) : (G' t c).Nonempty := by
    by_cases ht : t ∈ S
    · simp only [G', ht, ↓reduceIte]; exact (hG'_good t ht).1 c
    · simp [G', ht]
  have hG'_closed (c : H) (t : T) : IsClosed (G' t c) := by
    by_cases ht : t ∈ S
    · simp only [G', ht, ↓reduceIte]; exact (hG'_good t ht).2.1 c
    · simp only [G', ht, ↓reduceIte]; exact isClosed_singleton
  have hG'_meas (c : H) : IsEffrosMeasurable (fun t ↦ G' t c) := by
    intro U hU
    have heq : SetValuedMap.preimage (fun t ↦ G' t c) U =
        (S ∩ SetValuedMap.preimage (fun t ↦ G t c) U) ∪
          (N ∩ if (0 : H) ∈ U then Set.univ else ∅) := by
      ext t; by_cases ht : t ∈ S
      · have hnotN : t ∉ N := ht
        simp [G', ht, hnotN]
      · have hinN : t ∈ N := not_not.1 ht
        simp [G', ht, hinN]
    rw [heq]
    refine (hSm.inter (hG_meas c U hU)).union (hNm.inter ?_)
    by_cases h0 : (0 : H) ∈ U <;> simp [h0]
  let sel : H → T → H := fun c ↦ measurableSelection (hG'_ne c) (hG'_closed c) (hG'_meas c)
  have hsel_spec (c : H) :=
    isEverywhereMeasurableSelection_measurableSelection (hG'_ne c) (hG'_closed c) (hG'_meas c)
  let uApprox : ℕ → SimpleFunc T H := hu.approx
  let w : ℕ → T → H := fun m t ↦ sel (uApprox m t) t
  have hw_meas (m : ℕ) : AEStronglyMeasurable (w m) μ :=
    (SimpleFunc.measurable_comp_selection (fun c ↦ (hsel_spec c).1)
      (uApprox m)).aestronglyMeasurable
  have hw_mem (m : ℕ) : ∀ᵐ t ∂μ, w m t ∈ G t (uApprox m t) :=
    hS_ae.mono fun t ht ↦ by simpa [w, G', ht] using (hsel_spec (uApprox m t)).2 t
  have hw_dom (m : ℕ) : ∀ᵐ t ∂μ, ‖w m t‖ ≤ ψ t :=
    (hw_mem m).mp (hG_bdd.mono fun t hbdd hwt ↦ hbdd (uApprox m t) (w m t) hwt)
  obtain ⟨φ, hφ, vLp, hvLp_lim⟩ :=
    exists_subseq_tendsto_toWeakSpace_of_dominated_hilbert hw_meas hψ hw_dom
  have hw_memLp (m : ℕ) : MemLp (w m) 1 μ :=
    memLp_one_iff_integrable.2 (hψ.mono' (hw_meas m) (hw_dom m))
  have hv_lim := hvLp_lim hw_memLp
  let wLpSeq : ℕ → Lp H 1 μ := fun k ↦ (hw_memLp (φ k)).toLp (w (φ k))
  have hv_mem_G : ∀ᵐ t ∂μ, (vLp : T → H) t ∈ G t (u t) := by
    have hw_ae (k : ℕ) : ∀ᵐ t ∂μ, (wLpSeq k : T → H) t ∈ G t (uApprox (φ k) t) :=
      (MemLp.coeFn_toLp (hw_memLp (φ k))).mp ((hw_mem (φ k)).mono fun _ h2 h1 ↦ h1 ▸ h2)
    exact ae_mem_of_tendsto_toWeakSpace_of_usc
      (hG_closed.mono fun t ht ↦ ht (u t)) (hG_conv.mono fun t ht ↦ ht (u t))
      (hG_usc.mono fun t ht ↦ ht (u t))
      (ae_of_all _ fun t ↦ (hu.tendsto_approx t).comp hφ.tendsto_atTop) hw_ae hv_lim
  have hv_norm : ∀ᵐ t ∂μ, ‖(vLp : T → H) t‖ ≤ ψ t :=
    ae_norm_le_of_tendsto_toWeakSpace_dominated
      (fun k ↦ (MemLp.coeFn_toLp (hw_memLp (φ k))).mp ((hw_dom (φ k)).mono fun _ h2 h1 ↦ h1 ▸ h2))
      hv_lim
  exact ⟨(vLp : T → H), Lp.stronglyMeasurable vLp, L1.integrable_coeFn vLp, hv_norm, hv_mem_G⟩

/-- **Carathéodory measurable selection theorem**: for a separable real Hilbert space `H`, a
finite measure `μ`, a multifunction `G : T → H → Set H` with a.e. nonempty closed convex values,
Effros-measurable sections `t ↦ G t x`, a.e. norm-to-weak upper hemicontinuity in `x`, and an
integrable norm bound `ψ`, every `StronglyMeasurable` map `u : T → H` admits an integrable
selection `v : T → H` satisfying `‖v t‖ ≤ ψ t` and `v t ∈ G t (u t)` `μ`-a.e. -/
theorem exists_integrable_ae_mem_of_stronglyMeasurable
    {T H : Type*} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    {G : T → H → Set H} {ψ : T → ℝ} {u : T → H}
    (hG_ne : ∀ᵐ t ∂μ, ∀ x, (G t x).Nonempty)
    (hG_closed : ∀ᵐ t ∂μ, ∀ x, IsClosed (G t x))
    (hG_conv : ∀ᵐ t ∂μ, ∀ x, Convex ℝ (G t x))
    (hG_meas : ∀ x : H, IsEffrosMeasurable (fun t ↦ G t x))
    (hG_usc : ∀ᵐ t ∂μ, UpperHemicontinuous (fun x ↦ toWeakSpace ℝ H '' G t x))
    (hψ : Integrable ψ μ) (hG_bdd : ∀ᵐ t ∂μ, ∀ x, ∀ w ∈ G t x, ‖w‖ ≤ ψ t)
    (hu : StronglyMeasurable u) :
    ∃ v : T → H, StronglyMeasurable v ∧ Integrable v μ ∧
      (∀ᵐ t ∂μ, ‖v t‖ ≤ ψ t) ∧ ∀ᵐ t ∂μ, v t ∈ G t (u t) :=
  @exists_integrable_ae_mem_of_stronglyMeasurable_borel T H _ μ _ _ _ _ _
    (borel H) (@BorelSpace.mk H _ (borel H) rfl)
    G ψ u hG_ne hG_closed hG_conv hG_meas hG_usc hψ hG_bdd hu

/-- Carathéodory measurable selection for any `AEStronglyMeasurable` map `u : T → H`. -/
theorem exists_integrable_ae_mem_of_aestronglyMeasurable
    {T H : Type*} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    {G : T → H → Set H} {ψ : T → ℝ} {u : T → H}
    (hG_ne : ∀ᵐ t ∂μ, ∀ x, (G t x).Nonempty)
    (hG_closed : ∀ᵐ t ∂μ, ∀ x, IsClosed (G t x))
    (hG_conv : ∀ᵐ t ∂μ, ∀ x, Convex ℝ (G t x))
    (hG_meas : ∀ x : H, IsEffrosMeasurable (fun t ↦ G t x))
    (hG_usc : ∀ᵐ t ∂μ, UpperHemicontinuous (fun x ↦ toWeakSpace ℝ H '' G t x))
    (hψ : Integrable ψ μ)
    (hG_bdd : ∀ᵐ t ∂μ, ∀ x, ∀ w ∈ G t x, ‖w‖ ≤ ψ t)
    (hu : AEStronglyMeasurable u μ) :
    ∃ v : T → H, StronglyMeasurable v ∧ Integrable v μ ∧
      (∀ᵐ t ∂μ, ‖v t‖ ≤ ψ t) ∧ ∀ᵐ t ∂μ, v t ∈ G t (u t) := by
  obtain ⟨v, hv_sm, hv_int, hv_norm, hv_mem⟩ :=
    exists_integrable_ae_mem_of_stronglyMeasurable hG_ne hG_closed hG_conv hG_meas hG_usc
      hψ hG_bdd hu.stronglyMeasurable_mk
  exact ⟨v, hv_sm, hv_int, hv_norm, hv_mem.mp (hu.ae_eq_mk.mono fun _ htu hvt ↦ htu ▸ hvt)⟩

/-- Borel-measurable version of `exists_integrable_ae_mem_of_aestronglyMeasurable` when `H`
carries a `BorelSpace` structure. -/
theorem exists_measurable_integrable_ae_mem_of_aestronglyMeasurable
    {T H : Type*} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {G : T → H → Set H} {ψ : T → ℝ} {u : T → H}
    (hG_ne : ∀ᵐ t ∂μ, ∀ x, (G t x).Nonempty)
    (hG_closed : ∀ᵐ t ∂μ, ∀ x, IsClosed (G t x))
    (hG_conv : ∀ᵐ t ∂μ, ∀ x, Convex ℝ (G t x))
    (hG_meas : ∀ x : H, IsEffrosMeasurable (fun t ↦ G t x))
    (hG_usc : ∀ᵐ t ∂μ, UpperHemicontinuous (fun x ↦ toWeakSpace ℝ H '' G t x))
    (hψ : Integrable ψ μ)
    (hG_bdd : ∀ᵐ t ∂μ, ∀ x, ∀ w ∈ G t x, ‖w‖ ≤ ψ t)
    (hu : AEStronglyMeasurable u μ) :
    ∃ v : T → H, Measurable v ∧ Integrable v μ ∧
      (∀ᵐ t ∂μ, ‖v t‖ ≤ ψ t) ∧ ∀ᵐ t ∂μ, v t ∈ G t (u t) := by
  obtain ⟨v, hv_sm, hv_int, hv_norm, hv_mem⟩ :=
    exists_integrable_ae_mem_of_aestronglyMeasurable hG_ne hG_closed hG_conv hG_meas hG_usc
      hψ hG_bdd hu
  exact ⟨v, hv_sm.measurable, hv_int, hv_norm, hv_mem⟩

/-- Compact-interval specialization of Carathéodory measurable selection on `Icc a b`. -/
theorem exists_integrableOn_Icc_ae_mem_of_aestronglyMeasurable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    {a b : ℝ} {G : ℝ → H → Set H} {ψ : ℝ → ℝ} {u : ℝ → H}
    (hG_ne : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, (G t x).Nonempty)
    (hG_closed : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, IsClosed (G t x))
    (hG_conv : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, Convex ℝ (G t x))
    (hG_meas : ∀ x : H, IsEffrosMeasurable (fun t ↦ G t x))
    (hG_usc : ∀ᵐ t ∂volume.restrict (Icc a b),
      UpperHemicontinuous (fun x ↦ toWeakSpace ℝ H '' G t x))
    (hψ : IntegrableOn ψ (Icc a b))
    (hG_bdd : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, ∀ w ∈ G t x, ‖w‖ ≤ ψ t)
    (hu : AEStronglyMeasurable u (volume.restrict (Icc a b))) :
    ∃ v : ℝ → H, StronglyMeasurable v ∧ IntegrableOn v (Icc a b) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), ‖v t‖ ≤ ψ t) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), v t ∈ G t (u t) :=
  exists_integrable_ae_mem_of_aestronglyMeasurable hG_ne hG_closed hG_conv hG_meas hG_usc
    hψ hG_bdd hu

end CaratheodorySelection

/-! ### Part 4: Compactness criterion in `AC([a, b]; H)` -/

section ACCompactness

/-- Any curve `x : ℝ → E` given on `Icc a b` (`a ≤ b`) by `x t = c + ∫ s in a..t, g s` for
`IntegrableOn g (Icc a b)` is continuous on `Icc a b` and hence `IntegrableOn x (Icc a b)`. -/
theorem integrableOn_Icc_of_eq_add_intervalIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {x g : ℝ → E} {c : E}
    (hg : IntegrableOn g (Icc a b))
    (hx : ∀ t ∈ Icc a b, x t = c + ∫ s in a..t, g s) :
    ContinuousOn x (Icc a b) ∧ IntegrableOn x (Icc a b) := by
  have hg_uIcc : IntegrableOn g (uIcc a b) := by rwa [uIcc_of_le hab]
  have hcont_prim : ContinuousOn (fun t ↦ c + ∫ s in a..t, g s) (Icc a b) := by
    rw [← uIcc_of_le hab]
    exact continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval hg_uIcc)
  have hcont : ContinuousOn x (Icc a b) := hcont_prim.congr fun t ht ↦ hx t ht
  exact ⟨hcont, hcont.integrableOn_Icc⟩

private lemma exists_norm_le_of_tendsto {H : Type*} [NormedAddCommGroup H]
    {z : ℕ → H} {x₀ : H} (hz : Tendsto z atTop (𝓝 x₀)) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ n, ‖z n‖ ≤ M₀ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hz 1 zero_lt_one)
  let M₀ : ℝ := max (‖x₀‖ + 1)
    ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩ fun n ↦ ‖z n‖)
  refine ⟨M₀, le_trans (by positivity) (le_max_left _ _), fun n ↦ ?_⟩
  by_cases hn : n < N
  · exact (Finset.le_sup' (fun m ↦ ‖z m‖) (Finset.mem_range.2 (by omega))).trans (le_max_right _ _)
  · have hle : ‖z n‖ ≤ ‖x₀‖ + 1 := by
      have := norm_sub_norm_le (z n) x₀; rw [← dist_eq_norm] at this
      linarith [hN n (not_lt.1 hn)]
    exact hle.trans (le_max_left _ _)

private lemma ac_pointwise_weak_of_derivative_weak
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b : ℝ} {x f : ℕ → ℝ → H} {fLp : Lp H 1 (volume.restrict (Icc a b))}
    {x₀ : H} {φ : ℕ → ℕ}
    (hf_mem : ∀ n, MemLp (f n) 1 (volume.restrict (Icc a b)))
    (hfLp_lim : Tendsto (fun k ↦ toWeakSpace ℝ (Lp H 1 (volume.restrict (Icc a b)))
      ((hf_mem (φ k)).toLp (f (φ k)))) atTop
      (𝓝 (toWeakSpace ℝ (Lp H 1 (volume.restrict (Icc a b))) fLp)))
    (hx_eq : ∀ n, ∀ t ∈ Icc a b, x n t = x n a + ∫ s in a..t, f n s)
    (hx_init : Tendsto (fun k ↦ x (φ k) a) atTop (𝓝 x₀)) :
    ∀ t ∈ Icc a b, Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k) t)) atTop
      (𝓝 (toWeakSpace ℝ H (x₀ + ∫ s in a..t, (fLp : ℝ → H) s))) := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  intro t ht
  have hsub : Ioc a t ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hset := tendsto_toWeakSpace_setIntegral_of_tendsto_toWeakSpace hfLp_lim
    (measure_lt_top μ (Ioc a t))
  rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left hsub] at hset
  have hint_eq (k : ℕ) :
      toWeakSpace ℝ H (∫ s in Ioc a t,
        (((hf_mem (φ k)).toLp (f (φ k)) : Lp H 1 μ) : ℝ → H) s) =
        toWeakSpace ℝ H (∫ s in a..t, f (φ k) s) := by
    congr 1; rw [intervalIntegral.integral_of_le ht.1]
    exact setIntegral_congr_ae measurableSet_Ioc
      (((ae_restrict_iff' measurableSet_Icc).1 (MemLp.coeFn_toLp (hf_mem (φ k)))).mono
        fun _ hs hsIoc ↦ hs (hsub hsIoc))
  have hset' : Tendsto (fun k ↦ toWeakSpace ℝ H (∫ s in a..t, f (φ k) s)) atTop
      (𝓝 (toWeakSpace ℝ H (∫ s in a..t, (fLp : ℝ → H) s))) := by
    simpa only [hint_eq, intervalIntegral.integral_of_le ht.1] using hset
  have hinit' : Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k) a)) atTop (𝓝 (toWeakSpace ℝ H x₀)) :=
    ((toWeakSpaceCLM ℝ H).continuous.tendsto x₀).comp hx_init
  have hadd : Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k) a + ∫ s in a..t, f (φ k) s)) atTop
      (𝓝 (toWeakSpace ℝ H (x₀ + ∫ s in a..t, (fLp : ℝ → H) s))) := by
    simpa only [← map_add] using hinit'.add hset'
  exact hadd.congr fun k ↦ by rw [hx_eq (φ k) t ht]

private lemma toLp_eq_toLp {T E : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup E] {f : T → E} (h₁ h₂ : MemLp f 1 μ) :
    h₁.toLp f = h₂.toLp f :=
  rfl

private lemma ac_L1_weak_of_pt_weak
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b : ℝ} {x f : ℕ → ℝ → H} {ψ : ℝ → ℝ} {x₀ : H} {fLim : ℝ → H} {φ : ℕ → ℕ}
    (hf_int : ∀ n, IntegrableOn (f n) (Icc a b)) (hψ : IntegrableOn ψ (Icc a b))
    (hf_dom : ∀ n, ∀ᵐ s ∂volume.restrict (Icc a b), ‖f n s‖ ≤ ψ s)
    (hx_eq : ∀ n, ∀ t ∈ Icc a b, x n t = x n a + ∫ s in a..t, f n s)
    (hx_init : Tendsto (fun n ↦ x n a) atTop (𝓝 x₀))
    (hx_pt : ∀ t ∈ Icc a b, Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k) t)) atTop
      (𝓝 (toWeakSpace ℝ H (x₀ + ∫ s in a..t, fLim s))))
    (hx_mem : ∀ k, MemLp (x (φ k)) 1 (volume.restrict (Icc a b)))
    (hxLim_mem : MemLp (fun t ↦ x₀ + ∫ s in a..t, fLim s) 1 (volume.restrict (Icc a b))) :
    Tendsto (fun k ↦ toWeakSpace ℝ (Lp H 1 (volume.restrict (Icc a b)))
      ((hx_mem k).toLp (x (φ k)))) atTop
      (𝓝 (toWeakSpace ℝ (Lp H 1 (volume.restrict (Icc a b)))
        (hxLim_mem.toLp (fun t ↦ x₀ + ∫ s in a..t, fLim s)))) := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  obtain ⟨M₀, -, hM₀⟩ := exists_norm_le_of_tendsto hx_init
  have hx_dom : ∀ k, ∀ᵐ t ∂μ,
      ‖(((hx_mem k).toLp (x (φ k)) : Lp H 1 μ) : ℝ → H) t‖ ≤ M₀ + ∫ s in Icc a b, |ψ s| := by
    intro k
    filter_upwards [MemLp.coeFn_toLp (hx_mem k), ae_restrict_mem measurableSet_Icc] with t hcoe ht
    rw [hcoe, hx_eq (φ k) t ht]
    have hsub : Ioc a t ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hIoc : volume.restrict (Ioc a t) = μ.restrict (Ioc a t) := by
      rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left hsub]
    have hint_le : ∫ s in a..t, ‖f (φ k) s‖ ≤ ∫ s in Icc a b, |ψ s| := by
      rw [intervalIntegral.integral_of_le ht.1]
      refine (integral_mono_ae ((hf_int (φ k)).mono_set hsub).norm (hψ.mono_set hsub).abs
        (((hf_dom (φ k)).filter_mono (hIoc ▸ @ae_restrict_le ℝ _ μ (Ioc a t))).mono
          fun _ hs ↦ hs.trans (le_abs_self _))).trans ?_
      exact setIntegral_mono_set hψ.abs (ae_of_all _ fun _ ↦ abs_nonneg _) hsub.eventuallySubset
    calc ‖x (φ k) a + ∫ s in a..t, f (φ k) s‖
        ≤ ‖x (φ k) a‖ + ‖∫ s in a..t, f (φ k) s‖ := norm_add_le _ _
      _ ≤ M₀ + ∫ s in a..t, ‖f (φ k) s‖ :=
          add_le_add (hM₀ (φ k)) (intervalIntegral.norm_integral_le_integral_norm ht.1)
      _ ≤ M₀ + ∫ s in Icc a b, |ψ s| := add_le_add_right hint_le M₀
  have hx_ae_pt : ∀ᵐ t ∂μ, Tendsto (fun k ↦ toWeakSpace ℝ H
      ((((hx_mem k).toLp (x (φ k)) : Lp H 1 μ) : ℝ → H) t)) atTop
      (𝓝 (toWeakSpace ℝ H (((hxLim_mem.toLp
        (fun t ↦ x₀ + ∫ s in a..t, fLim s) : Lp H 1 μ) : ℝ → H) t))) := by
    have hcoe_all : ∀ k, (((hx_mem k).toLp (x (φ k)) : Lp H 1 μ) : ℝ → H) =ᵐ[μ] x (φ k) :=
      fun k ↦ MemLp.coeFn_toLp _
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_all_iff.2 hcoe_all,
      MemLp.coeFn_toLp hxLim_mem] with t ht hcoe_k hcoe_lim
    rw [hcoe_lim]; exact (hx_pt t ht).congr fun k ↦ by rw [hcoe_k k]
  exact tendsto_toWeakSpace_of_dominated_of_ae_tendsto_weak
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) hx_dom hx_ae_pt

/-- **Compactness criterion in `AC([a, b]; H)`**: if `x_n t = x_n a + ∫ s in a..t, f_n s` on
`Icc a b` (`a ≤ b`), `‖f_n s‖ ≤ ψ s` a.e. on `Icc a b` with `ψ ∈ L¹(Icc a b)`, and
`x_n a → x₀` in `H`, then there exist a strictly increasing subsequence `φ : ℕ → ℕ` and
`fLim ∈ L¹(Icc a b; H)` such that `xLim t := x₀ + ∫ s in a..t, fLim s` satisfies pointwise weak
convergence on `Icc a b`, `L¹` weak convergence of `x (φ k)` and `f (φ k)`, and `‖fLim‖ ≤ ψ` a.e.
-/
theorem exists_subseq_tendsto_toWeakSpace_of_intervalIntegral_dominated
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b : ℝ} (hab : a ≤ b) {x : ℕ → ℝ → H} {f : ℕ → ℝ → H} {ψ : ℝ → ℝ} {x₀ : H}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) (volume.restrict (Icc a b)))
    (hψ : IntegrableOn ψ (Icc a b))
    (hf_dom : ∀ n, ∀ᵐ s ∂volume.restrict (Icc a b), ‖f n s‖ ≤ ψ s)
    (hx_eq : ∀ n, ∀ t ∈ Icc a b, x n t = x n a + ∫ s in a..t, f n s)
    (hx_init : Tendsto (fun n ↦ x n a) atTop (𝓝 x₀)) :
    let μ : Measure ℝ := volume.restrict (Icc a b)
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ fLim : ℝ → H, IntegrableOn fLim (Icc a b) ∧
      IntegrableOn (fun t ↦ x₀ + ∫ s in a..t, fLim s) (Icc a b) ∧
      (∀ n, IntegrableOn (x n) (Icc a b)) ∧ (∀ n, IntegrableOn (f n) (Icc a b)) ∧
      (∀ t ∈ Icc a b,
        Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k) t)) atTop
          (𝓝 (toWeakSpace ℝ H (x₀ + ∫ s in a..t, fLim s)))) ∧
      (∀ (hx_mem : ∀ k, MemLp (x (φ k)) 1 μ)
         (hxLim_mem : MemLp (fun t ↦ x₀ + ∫ s in a..t, fLim s) 1 μ),
        Tendsto (fun k ↦ toWeakSpace ℝ (Lp H 1 μ) ((hx_mem k).toLp (x (φ k)))) atTop
          (𝓝 (toWeakSpace ℝ (Lp H 1 μ)
            (hxLim_mem.toLp (fun t ↦ x₀ + ∫ s in a..t, fLim s))))) ∧
      (∀ (hf_mem : ∀ k, MemLp (f (φ k)) 1 μ) (hfLim_mem : MemLp fLim 1 μ),
        Tendsto (fun k ↦ toWeakSpace ℝ (Lp H 1 μ) ((hf_mem k).toLp (f (φ k)))) atTop
          (𝓝 (toWeakSpace ℝ (Lp H 1 μ) (hfLim_mem.toLp fLim)))) ∧
      (∀ᵐ s ∂μ, ‖fLim s‖ ≤ ψ s) := by
  intro μ
  obtain ⟨φ, hφ_mono, fLp, hfLp_lim⟩ :=
    exists_subseq_tendsto_toWeakSpace_of_dominated_hilbert hf_meas hψ hf_dom
  have hf_int : ∀ n, IntegrableOn (f n) (Icc a b) := fun n ↦ hψ.mono' (hf_meas n) (hf_dom n)
  have hf_mem : ∀ n, MemLp (f n) 1 μ := fun n ↦ memLp_one_iff_integrable.2 (hf_int n)
  have hfLp_lim' := hfLp_lim hf_mem
  let fLim : ℝ → H := (fLp : ℝ → H)
  have hfLim_int : IntegrableOn fLim (Icc a b) := L1.integrable_coeFn fLp
  have hfLim_lp : (memLp_one_iff_integrable.2 hfLim_int).toLp fLim = fLp := Lp.toLp_coeFn fLp _
  have hx_int_all : ∀ n, IntegrableOn (x n) (Icc a b) := fun n ↦
    (integrableOn_Icc_of_eq_add_intervalIntegral hab (hf_int n) (hx_eq n)).2
  have hxLim_int : IntegrableOn (fun t ↦ x₀ + ∫ s in a..t, fLim s) (Icc a b) :=
    (integrableOn_Icc_of_eq_add_intervalIntegral hab hfLim_int (fun _ _ ↦ rfl)).2
  have hfLim_dom : ∀ᵐ s ∂μ, ‖fLim s‖ ≤ ψ s :=
    ae_norm_le_of_tendsto_toWeakSpace_dominated
      (fun k ↦ (MemLp.coeFn_toLp (hf_mem (φ k))).mp ((hf_dom (φ k)).mono fun _ h2 h1 ↦ h1 ▸ h2))
      hfLp_lim'
  have hx_pt_weak := ac_pointwise_weak_of_derivative_weak hf_mem hfLp_lim' hx_eq
    (hx_init.comp hφ_mono.tendsto_atTop)
  refine ⟨φ, hφ_mono, fLim, hfLim_int, hxLim_int, hx_int_all, hf_int, hx_pt_weak,
    fun hx_mem hxLim_mem ↦ ac_L1_weak_of_pt_weak hf_int hψ hf_dom hx_eq hx_init hx_pt_weak
      hx_mem hxLim_mem,
    fun hf_mem' hfLim_mem' ↦ ?_, hfLim_dom⟩
  have h1 : (fun k ↦ toWeakSpace ℝ (Lp H 1 μ) ((hf_mem' k).toLp (f (φ k)))) =
      fun k ↦ toWeakSpace ℝ (Lp H 1 μ) ((hf_mem (φ k)).toLp (f (φ k))) :=
    funext fun k ↦ congrArg _ (toLp_eq_toLp _ _)
  have h2 : hfLim_mem'.toLp fLim = fLp :=
    (toLp_eq_toLp _ (memLp_one_iff_integrable.2 hfLim_int)).trans hfLim_lp
  rw [h1, h2]; exact hfLp_lim'

end ACCompactness

/-! ### Part 5: Infinite-dimensional $\ell^2$ and sharpness witnesses -/

section Witnesses

/-- Standard real $\ell^2(\mathbb{N})$ Hilbert sequence space used in witnesses. -/
abbrev Ell2Seq : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- Real $\ell^2(\mathbb{N})$ is separable and not finite-dimensional. -/
theorem not_finiteDimensional_ell2_witness :
    SeparableSpace Ell2Seq ∧ ¬ FiniteDimensional ℝ Ell2Seq :=
  ⟨lp.separableSpace (by simp), fun _ ↦
    Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2)).finite⟩

/-- The constant-in-time orthonormal coordinate sequence `n ↦ (fun _ ↦ lp.single 2 n (1 : ℝ))`
converges weakly to `0` in `Lp Ell2Seq 1 (volume.restrict (Icc 0 1))`. -/
theorem tendsto_toWeakSpace_ell2_single_zero :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let u : ℕ → Lp Ell2Seq 1 μ := fun n ↦
      (memLp_const (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))).toLp _
    Tendsto (fun n ↦ toWeakSpace ℝ (Lp Ell2Seq 1 μ) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp Ell2Seq 1 μ) 0)) := by
  intro μ u
  have hdom : ∀ n, ∀ᵐ t ∂μ, ‖(u n : ℝ → Ell2Seq) t‖ ≤ (1 : ℝ) := fun n ↦
    (MemLp.coeFn_toLp (memLp_const (μ := μ)
      (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)))).mono fun _ ht ↦ by rw [ht]; simp
  have hpt : ∀ᵐ t ∂μ, Tendsto (fun n ↦ toWeakSpace ℝ Ell2Seq ((u n : ℝ → Ell2Seq) t)) atTop
      (𝓝 (toWeakSpace ℝ Ell2Seq (((0 : Lp Ell2Seq 1 μ) : ℝ → Ell2Seq) t))) := by
    have hcoe_all : ∀ n, ((u n : Lp Ell2Seq 1 μ) : ℝ → Ell2Seq) =ᵐ[μ]
        fun _ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) := fun n ↦ MemLp.coeFn_toLp _
    filter_upwards [ae_all_iff.2 hcoe_all, Lp.coeFn_zero Ell2Seq 1 μ] with t ht h0
    rw [h0, Pi.zero_apply]
    refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun φ ↦ ?_
    have hinner (n : ℕ) : φ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) =
        ((InnerProductSpace.toDual ℝ Ell2Seq).symm φ) n := by
      have hsym := (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Ell2Seq) (y := φ)
        (x := lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))).symm
      rw [hsym, lp.inner_single_right]; simp
    have hsum : Summable fun n ↦ (((InnerProductSpace.toDual ℝ Ell2Seq).symm φ) n) ^ 2 := by
      simpa [Real.rpow_two] using
        (lp.memℓp ((InnerProductSpace.toDual ℝ Ell2Seq).symm φ)).summable (by norm_num)
    have hlim_abs : Tendsto (fun n ↦ |((InnerProductSpace.toDual ℝ Ell2Seq).symm φ) n|)
        atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
    simpa [ht, hinner] using (tendsto_zero_iff_abs_tendsto_zero _).2 hlim_abs
  exact tendsto_toWeakSpace_of_dominated_of_ae_tendsto_weak
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) hdom hpt

/-- **Non-strong weak compactness witness**: in `L¹([0, 1]; ℓ²)`, `n ↦ const (e_n)` has a weakly
convergent subsequence, yet no subsequence is norm-Cauchy since `‖e_n - e_m‖_{ℓ²} = √2`
(`n ≠ m`). -/
theorem exists_subseq_ell2_weak_not_norm_witness :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let f : ℕ → ℝ → Ell2Seq := fun n _ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : Lp Ell2Seq 1 μ,
      ∀ hf_mem : ∀ n, MemLp (f n) 1 μ,
        Tendsto (fun k ↦ toWeakSpace ℝ (Lp Ell2Seq 1 μ) ((hf_mem (φ k)).toLp (f (φ k)))) atTop
          (𝓝 (toWeakSpace ℝ (Lp Ell2Seq 1 μ) v))) ∧
      ∀ n m : ℕ, n ≠ m →
        ‖(memLp_const (p := 1) (μ := μ) (f n 0)).toLp (f n) -
          (memLp_const (p := 1) (μ := μ) (f m 0)).toLp (f m)‖ = √2 := by
  refine ⟨exists_subseq_tendsto_toWeakSpace_of_dominated_hilbert (ψ := fun _ ↦ (1 : ℝ))
    (fun _ ↦ aestronglyMeasurable_const)
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
    (fun _ ↦ ae_of_all _ fun _ ↦ by simp), fun n m hnm ↦ ?_⟩
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let u : ℕ → Lp Ell2Seq 1 μ := fun k ↦
    (memLp_const (p := 1) (μ := μ) (lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ))).toLp _
  have hsq : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) -
      lp.single (E := fun _ : ℕ ↦ ℝ) 2 m (1 : ℝ)‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, lp.inner_single_right, lp.coeFn_single, Pi.single_eq_of_ne hnm.symm]
    simp; norm_num
  have hnorm_pt : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) -
      lp.single (E := fun _ : ℕ ↦ ℝ) 2 m (1 : ℝ)‖ = √2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hnorm_ae : (fun t ↦ ‖((u n - u m : Lp Ell2Seq 1 μ) : ℝ → Ell2Seq) t‖) =ᵐ[μ] fun _ ↦ √2 := by
    filter_upwards [Lp.coeFn_sub (u n) (u m),
      MemLp.coeFn_toLp (memLp_const (p := 1) (μ := μ) (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))),
      MemLp.coeFn_toLp (memLp_const (p := 1) (μ := μ) (lp.single (E := fun _ : ℕ ↦ ℝ) 2 m (1 : ℝ)))]
      with t hsub hn hm
    rw [hsub, Pi.sub_apply, hn, hm, hnorm_pt]
  change ‖u n - u m‖ = √2
  rw [L1.norm_eq_integral_norm, integral_congr_ae hnorm_ae]
  dsimp only [μ]
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le zero_le_one]; simp

/-- **Sharpness witness for boundedness in weak compactness**: `n ↦ const (n • e_0)` in
`L¹([0, 1]; ℓ²)` has no weakly convergent subsequence. -/
theorem exists_not_tendsto_toWeakSpace_unbounded_ell2 :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let u : ℕ → Lp Ell2Seq 1 μ := fun n ↦
      (memLp_const ((n : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ))).toLp _
    ∀ (φ : ℕ → ℕ) (v : Lp Ell2Seq 1 μ), StrictMono φ →
      ¬ Tendsto (fun k ↦ toWeakSpace ℝ (Lp Ell2Seq 1 μ) (u (φ k))) atTop
        (𝓝 (toWeakSpace ℝ (Lp Ell2Seq 1 μ) v)) := by
  intro μ u φ v hφ hlim
  let e₀ : Ell2Seq := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
  have hsc := tendsto_integral_inner_of_tendsto_toWeakSpace hlim
    (g := fun _ ↦ e₀) aestronglyMeasurable_const ⟨1, ae_of_all _ fun _ ↦ by simp [e₀]⟩
  have heval (k : ℕ) : ∫ t, ⟪(u (φ k) : ℝ → Ell2Seq) t, e₀⟫_ℝ ∂μ = (φ k : ℝ) := by
    have hae : (fun t ↦ ⟪(u (φ k) : ℝ → Ell2Seq) t, e₀⟫_ℝ) =ᵐ[μ] fun _ ↦ (φ k : ℝ) := by
      filter_upwards [MemLp.coeFn_toLp (memLp_const (μ := μ) ((φ k : ℝ) • e₀))] with t ht
      rw [ht, real_inner_smul_left, real_inner_self_eq_norm_sq]; simp [e₀]
    rw [integral_congr_ae hae]
    dsimp only [μ]
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le zero_le_one]; simp
  simp only [heval] at hsc
  exact not_tendsto_atTop_of_tendsto_nhds hsc (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)

/-- **Sharpness witness for convexity in Carathéodory usc convergence**: `G t x := sphere 0 1`
in `ℓ²` is closed and usc, `u_n t = e_n ∈ G t 0` converges weakly to `0`, yet `0 ∉ sphere 0 1`. -/
theorem not_ae_mem_sphere_of_tendsto_toWeakSpace_ell2 :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let u : ℕ → Lp Ell2Seq 1 μ := fun n ↦
      (memLp_const (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))).toLp _
    (∀ n, ∀ᵐ t ∂μ, (u n : ℝ → Ell2Seq) t ∈ Metric.sphere (0 : Ell2Seq) 1) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (Lp Ell2Seq 1 μ) (u n)) atTop
        (𝓝 (toWeakSpace ℝ (Lp Ell2Seq 1 μ) 0)) ∧
      ¬ ∀ᵐ t ∂μ, ((0 : Lp Ell2Seq 1 μ) : ℝ → Ell2Seq) t ∈ Metric.sphere (0 : Ell2Seq) 1 := by
  intro μ u
  refine ⟨fun n ↦ (MemLp.coeFn_toLp (memLp_const (μ := μ)
    (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)))).mono fun _ ht ↦ by rw [ht]; simp,
    tendsto_toWeakSpace_ell2_single_zero, fun h ↦ ?_⟩
  have hmem : ∀ᵐ _t ∂μ, (0 : Ell2Seq) ∈ Metric.sphere (0 : Ell2Seq) 1 :=
    h.mp ((Lp.coeFn_zero Ell2Seq 1 μ).mono fun _ h0 ht ↦ by rwa [h0, Pi.zero_apply] at ht)
  have h0 : μ Set.univ = 0 := by rw [← ae_iff.1 hmem]; congr 1; ext t; simp
  have hpos : μ Set.univ ≠ 0 := by simp [μ]
  exact hpos h0

/-- **Non-trivial `ℓ²` Carathéodory measurable selection witness**: on `[0, 1]` into `ℓ²`,
`G t x := closedBall ((Real.sin t / (1 + ‖x‖)) • e₀) 1` along `u t := t • e₁` admits an
integrable selection `v t ∈ G t (u t)` a.e. with `‖v t‖ ≤ 2` a.e. -/
theorem exists_integrableOn_Icc_ae_mem_ell2_witness :
    let e₀ : Ell2Seq := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
    let e₁ : Ell2Seq := lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 (1 : ℝ)
    let G : ℝ → Ell2Seq → Set Ell2Seq := fun t x ↦
      Metric.closedBall ((Real.sin t / (1 + ‖x‖)) • e₀) 1
    let u : ℝ → Ell2Seq := fun t ↦ t • e₁
    ∃ v : ℝ → Ell2Seq, StronglyMeasurable v ∧ IntegrableOn v (Icc (0 : ℝ) 1) ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ‖v t‖ ≤ 2) ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), v t ∈ G t (u t) := by
  intro e₀ e₁ G u
  have _hsep : SeparableSpace Ell2Seq := not_finiteDimensional_ell2_witness.1
  refine exists_integrableOn_Icc_ae_mem_of_aestronglyMeasurable (ψ := fun _ ↦ (2 : ℝ))
    (ae_of_all _ fun _ _ ↦ nonempty_closedBall.2 zero_le_one)
    (ae_of_all _ fun _ _ ↦ isClosed_closedBall) (ae_of_all _ fun _ _ ↦ convex_closedBall _ _)
    (fun x ↦ ?_) (ae_of_all _ fun t ↦ ?_)
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (ae_of_all _ fun t x w hw ↦ ?_)
    (continuous_id.smul continuous_const).aestronglyMeasurable
  · have hcont : Continuous (fun t : ℝ ↦ (Real.sin t / (1 + ‖x‖)) • e₀) :=
      (Real.continuous_sin.div_const (1 + ‖x‖)).smul continuous_const
    exact Continuous.isEffrosMeasurable_closedBall hcont zero_le_one
  · have hcont : Continuous (fun x : Ell2Seq ↦ (Real.sin t / (1 + ‖x‖)) • e₀) :=
      (continuous_const.div (continuous_const.add continuous_norm)
        fun x ↦ ne_of_gt (add_pos_of_pos_of_nonneg one_pos (norm_nonneg x))).smul continuous_const
    exact Continuous.upperHemicontinuous_toWeakSpace_closedBall hcont 1
  · rw [mem_closedBall, dist_eq_norm] at hw
    have hpos : 0 < 1 + ‖x‖ := add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)
    have hcenter : ‖(Real.sin t / (1 + ‖x‖)) • e₀‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, lp.norm_single (by norm_num), norm_one, mul_one,
        abs_of_pos hpos]
      exact div_le_one_of_le₀
        ((Real.abs_sin_le_one t).trans (le_add_of_nonneg_right (norm_nonneg x))) hpos.le
    calc ‖w‖ = ‖(w - (Real.sin t / (1 + ‖x‖)) • e₀) + (Real.sin t / (1 + ‖x‖)) • e₀‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖w - (Real.sin t / (1 + ‖x‖)) • e₀‖ + ‖(Real.sin t / (1 + ‖x‖)) • e₀‖ :=
          norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add hw hcenter
      _ = 2 := by norm_num

/-- **Non-trivial `AC([0, 1]; ℓ²)` compactness witness with nonzero weak limit**: for
`f_n s = e₀ + e_{n+1}` and `x_n t = t • (e₀ + e_{n+1})`, the curves converge weakly on `[0, 1]`
to `x t = t • e₀` while failing norm convergence since `‖x_n 1 - x 1‖ = 1`. -/
theorem exists_subseq_ac_ell2_nonzero_limit_witness :
    let e₀ : Ell2Seq := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
    let x : ℕ → ℝ → Ell2Seq := fun n t ↦ t • (e₀ + lp.single (E := fun _ : ℕ ↦ ℝ) 2 (n + 1) (1 : ℝ))
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ fLim : ℝ → Ell2Seq, IntegrableOn fLim (Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        Tendsto (fun k ↦ toWeakSpace ℝ Ell2Seq (x (φ k) t)) atTop
          (𝓝 (toWeakSpace ℝ Ell2Seq (∫ s in (0 : ℝ)..t, fLim s)))) ∧
      (∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), ‖fLim s‖ ≤ √2)) ∧
      (∀ n, ‖x n 1 - (1 : ℝ) • e₀‖ = 1) := by
  intro e₀ x
  let f : ℕ → ℝ → Ell2Seq := fun n _ ↦ e₀ + lp.single (E := fun _ : ℕ ↦ ℝ) 2 (n + 1) (1 : ℝ)
  have hnorm_f (n : ℕ) (s : ℝ) : ‖f n s‖ = √2 := by
    have hsq : ‖e₀ + lp.single (E := fun _ : ℕ ↦ ℝ) 2 (n + 1) (1 : ℝ)‖ ^ 2 = 2 := by
      rw [norm_add_sq_real, show e₀ = lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) from rfl,
        lp.inner_single_right, lp.coeFn_single, Pi.single_eq_of_ne (Nat.succ_ne_zero n)]
      simp; norm_num
    rw [← Real.sqrt_sq (norm_nonneg _)]
    simpa [f] using congrArg Real.sqrt hsq
  have hx_eq (n : ℕ) (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) :
      x n t = x n 0 + ∫ s in (0 : ℝ)..t, f n s := by simp [x, f]
  obtain ⟨φ, hφ, fLim, hfLim_int, _, _, _, hx_pt, _, _, hfLim_dom⟩ :=
    exists_subseq_tendsto_toWeakSpace_of_intervalIntegral_dominated (x₀ := (0 : Ell2Seq))
      (zero_le_one' ℝ) (fun _ ↦ aestronglyMeasurable_const)
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (fun n ↦ ae_of_all _ fun s ↦ (hnorm_f n s).le) hx_eq (by simp [x])
  exact ⟨⟨φ, hφ, fLim, hfLim_int, by simpa only [zero_add] using hx_pt, hfLim_dom⟩,
    fun n ↦ by simp [x]⟩

end Witnesses

end MeasureTheory
