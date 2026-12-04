module

public import PaperLib.Analysis.Variational.SobolevConcentrationCompactness.PointwiseAtom

import PaperLib.MeasureTheory.Measure.ReverseHolderAtomic
import PaperLib.MeasureTheory.Measure.VagueCompactness
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Whole-Space Lions Concentration-Compactness Atomic Decomposition

This module derives Lions' whole-space concentration-compactness atomic decomposition on
`D^{1,p}_0(E)`, under standard Lean axioms:

* `Variational.d1p0_lions_concentration_compactness_top`: decomposes `ν = |u₀|^{p⋆} dx + ∑ ν_x δ_x`
  and `μ ≥ |∇u₀|^p dx + ∑ μ_x δ_x` with `ν_x^{p/p⋆} ≤ C^p μ_x` across a countable set `J`.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped CompactlySupported ContDiff ENNReal Gradient NNReal Topology

public section

noncomputable section

namespace Variational

private lemma integral_restrict_top_eq {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    {ρ : Measure E} {f : E → ℝ} :
    ∫ x in (⊤ : Opens E), f x ∂ρ = ∫ x, f x ∂ρ := by
  have htop : ρ.restrict (⊤ : Opens E) = ρ := by rw [Opens.coe_top, Measure.restrict_univ]
  exact congrArg (fun ν ↦ ∫ x, f x ∂ν) htop

private lemma sum_singleton_dirac_eq_restrict {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] (μ : Measure E) {J : Set E} (hJ : J.Countable) :
    Measure.sum (fun x : J ↦ μ {x.1} • Measure.dirac x.1) = μ.restrict J := by
  classical
  have : Countable J := hJ.to_subtype
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.sum_apply _ hs, Measure.restrict_apply hs]
  have hU : s ∩ J = ⋃ x : J, (if x.1 ∈ s then ({x.1} : Set E) else ∅) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨hys, hyJ⟩
      exact ⟨⟨y, hyJ⟩, by simp [hys]⟩
    · rintro ⟨⟨x, hxJ⟩, hy⟩
      split_ifs at hy with hxs
      · rw [Set.mem_singleton_iff.mp hy]
        exact ⟨hxs, hxJ⟩
      · exact (Set.notMem_empty y hy).elim
  rw [hU, measure_iUnion]
  · refine tsum_congr fun x ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' x.1 hs]
    split_ifs with hxs
    · simp [Set.indicator_of_mem hxs]
    · simp [Set.indicator_of_notMem hxs]
  · intro x y hxy
    have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    dsimp only [Function.onFun]
    split_ifs
    · exact Set.disjoint_singleton.mpr hne
    · exact disjoint_empty _
    · exact empty_disjoint _
    · exact disjoint_empty _
  · intro x
    split_ifs
    · exact measurableSet_singleton x.1
    · exact MeasurableSet.empty

section Atoms

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- **Whole-space Lions' concentration-compactness atomic decomposition on `D^{1,p}_0(E)`**:
if `u_k ⇀ u₀` weakly in `D^{1,p}_0(E)`, `|∇u_k|^p dx ⇀ μ` vaguely, and `|u_k|^{p⋆} dx ⇀ ν`
vaguely, then `ν = |u₀|^{p⋆} dx + ∑_{x ∈ J} ν_x δ_x` and `μ ≥ |∇u₀|^p dx + ∑_{x ∈ J} μ_x δ_x` with
`ν_x^{p/p⋆} ≤ C^p μ_x` for all `x ∈ J`. -/
theorem d1p0_lions_concentration_compactness_top {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {C : ℝ} (hC : 0 ≤ C)
    (hSob : ∀ u' : TauCeti.D1p0 ρ ⊤ p, ‖TauCeti.D1p0.sobolevEmbeddingL hexp u'‖ ≤ C * ‖u'‖)
    {u : ℕ → TauCeti.D1p0 ρ ⊤ p} {u₀ : TauCeti.D1p0 ρ ⊤ p}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.D1p0 ρ ⊤ p) (u k))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.D1p0 ρ ⊤ p) u₀)))
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ f : C_c(E, ℝ), Tendsto (fun k ↦ ∫ x, f x *
      ‖(u k : Lp E p (ρ.restrict (⊤ : Opens E))) x‖ ^ p.toReal ∂ρ) atTop (𝓝 (∫ x, f x ∂μ)))
    (hν : ∀ f : C_c(E, ℝ), Tendsto (fun k ↦ ∫ x, f x *
      |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x| ^ pstar.toReal ∂ρ)
      atTop (𝓝 (∫ x, f x ∂ν))) :
    ∃ (J : Set E) (νj μj : E → ℝ),
      J.Countable ∧
      (∀ x ∈ J, 0 < νj x ∧ 0 ≤ μj x) ∧
      (∀ x ∉ J, νj x = 0 ∧ μj x = 0) ∧
      ν = ρ.withDensity (fun x ↦
        ENNReal.ofReal (|(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x| ^ pstar.toReal)) +
        Measure.sum (fun x : J ↦ ENNReal.ofReal (νj x) • Measure.dirac x.1) ∧
      ρ.withDensity (fun x ↦
        ENNReal.ofReal (‖(u₀ : Lp E p (ρ.restrict (⊤ : Opens E))) x‖ ^ p.toReal)) +
        Measure.sum (fun x : J ↦ ENNReal.ofReal (μj x) • Measure.dirac x.1) ≤ μ ∧
      (∀ x ∈ J, νj x ^ (p.toReal / pstar.toReal) ≤ C ^ p.toReal * μj x) := by
  let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
  obtain ⟨_, hp_top, _, _, hn_two, hp_real, hp_lt_pstar_real, _⟩ :=
    sobolev_exp_props (E := E) hpstar hexp
  have hp₀_pos : 0 < p.toReal := zero_lt_one.trans_le hp_real
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (hn_two.trans_lt' (by norm_num))
  have hno_null : NullSingletonClass ρ :=
    ⟨fun x ↦ by rw [← Metric.sphere_zero]; exact Measure.addHaar_sphere ρ x 0⟩
  have hgrad_le := d1p0_withDensity_le_of_vague_tendsto hp_top hweak hμ
  obtain ⟨ν_def, hν_def_fin, hdecomp, hν_def_lim⟩ :=
    d1p0_exists_defectMeasure hpstar hexp hweak hν
  obtain ⟨M, hM⟩ :=
    (hweak.isBounded_range_of_toWeakSpace).subset_closedBall (0 : TauCeti.D1p0 ρ ⊤ p)
  have hu_norm : ∀ k, ‖u k‖ ≤ M := fun k ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hM (Set.mem_range_self k)
  let v : ℕ → TauCeti.D1p0 ρ ⊤ p := fun k ↦ u k - u₀
  have hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.D1p0 ρ ⊤ p) (v k)) atTop (𝓝 0) := by
    simpa only [v, map_sub, sub_self] using
      hweak.sub (tendsto_const_nhds (x := toWeakSpace ℝ (TauCeti.D1p0 ρ ⊤ p) u₀))
  let Mv : ℝ := M + ‖u₀‖
  have hv_norm : ∀ k, ‖v k‖ ≤ Mv :=
    fun k ↦ (norm_sub_le _ _).trans (add_le_add (hu_norm k) le_rfl)
  let σ : ℕ → Measure E := fun k ↦
    (ρ.restrict (⊤ : Opens E)).withDensity fun x ↦
      ENNReal.ofReal (‖(v k : Lp E p (ρ.restrict (⊤ : Opens E))) x‖ ^ p.toReal)
  have hσ_mass : ∀ k, σ k Set.univ ≤ ENNReal.ofReal (Mv ^ p.toReal) := fun k ↦
    d1p0_grad_withDensity_univ_le hp_top (v k) (hv_norm k)
  obtain ⟨μ₁, τ, -, hμ₁_fin, -, hτ_mono, hσ_lim⟩ :=
    MeasureTheory.exists_subseq_vague_tendsto σ ENNReal.ofReal_ne_top hσ_mass
  have hσ_int (k : ℕ) (f : C_c(E, ℝ)) :
      ∫ x, f x ∂σ (τ k) =
        ∫ x, f x * ‖(v (τ k) : Lp E p (ρ.restrict (⊤ : Opens E))) x‖ ^ p.toReal ∂ρ := by
    simpa only [integral_restrict_top_eq] using d1p0_integral_grad_withDensity hp_top (v (τ k)) f
  have hRH := d1p0_reverseHolder_of_vague_null hpstar hexp hC hSob
    (hv_weak.comp hτ_mono.tendsto_atTop)
    (fun f ↦ by simpa only [hσ_int] using hσ_lim f)
    (fun f ↦ (hν_def_lim f).comp hτ_mono.tendsto_atTop)
  obtain ⟨hJ_ct, hν_atomic, -, -⟩ :=
    MeasureTheory.reverseHolder_atomic_decomposition_of_compactlySupported
      hp₀_pos hp_lt_pstar_real hC hRH
  let J : Set E := {x : E | 0 < ν_def {x}}
  have : Countable J := hJ_ct.to_subtype
  classical
  let νj : E → ℝ := fun x ↦ if x ∈ J then ν_def.real {x} else 0
  let μj : E → ℝ := fun x ↦ if x ∈ J then μ.real {x} else 0
  refine ⟨J, νj, μj, hJ_ct, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨?_, ?_⟩
    · simp only [νj, hx, ↓reduceIte, Measure.real]
      exact ENNReal.toReal_pos hx.ne' (measure_ne_top ν_def {x})
    · simp only [μj, hx, ↓reduceIte]
      exact measureReal_nonneg
  · intro x hx
    simp [νj, μj, hx]
  · rw [hdecomp]
    congr 1
    rw [hν_atomic]
    refine congrArg Measure.sum (funext fun x ↦ ?_)
    dsimp only [νj]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd x.2 h, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top ν_def {x.1})]
  · have hsum_le : Measure.sum (fun x : J ↦ ENNReal.ofReal (μj x) • Measure.dirac x.1) ≤
        μ.restrict J := by
      have heq : Measure.sum (fun x : J ↦ ENNReal.ofReal (μj x) • Measure.dirac x.1) =
          Measure.sum (fun x : J ↦ μ {x.1} • Measure.dirac x.1) := by
        refine congrArg Measure.sum (funext fun x ↦ ?_)
        dsimp only [μj]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd x.2 h, Measure.real,
          ENNReal.ofReal_toReal (measure_ne_top μ {x.1})]
      rw [heq, sum_singleton_dirac_eq_restrict μ hJ_ct]
    let μ₀ : Measure E := ρ.withDensity (fun x ↦
      ENNReal.ofReal (‖(u₀ : Lp E p (ρ.restrict (⊤ : Opens E))) x‖ ^ p.toReal))
    have hμ₀_J : μ₀ J = 0 := by
      rw [withDensity_apply _ hJ_ct.measurableSet,
        Measure.restrict_eq_zero.mpr (hJ_ct.measure_zero ρ), lintegral_zero_measure]
    have hμ₀_compl : μ₀ ≤ μ.restrict Jᶜ := by
      refine Measure.le_iff.mpr fun s hs ↦ ?_
      have hsplit : μ₀ s = μ₀ (s ∩ Jᶜ) + μ₀ (s ∩ J) := by
        rw [← measure_inter_add_sdiff s hJ_ct.measurableSet, add_comm, Set.sdiff_eq]
      have hsJ : μ₀ (s ∩ J) = 0 := measure_mono_null Set.inter_subset_right hμ₀_J
      rw [hsplit, hsJ, add_zero, Measure.restrict_apply hs]
      exact hgrad_le (s ∩ Jᶜ)
    calc μ₀ + Measure.sum (fun x : J ↦ ENNReal.ofReal (μj x) • Measure.dirac x.1)
        ≤ μ.restrict Jᶜ + μ.restrict J := add_le_add hμ₀_compl hsum_le
      _ = μ := by
          rw [add_comm]
          exact MeasureTheory.Measure.restrict_add_restrict_compl hJ_ct.measurableSet
  · intro x hx
    have hpt := d1p0_reverseHolder_at_point hpstar hexp hC hSob hweak hμ hν x
    have hν_eq : ν.real {x} = ν_def.real {x} := by
      have hwd : ρ.withDensity (fun y ↦ ENNReal.ofReal
          (|(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) y| ^ pstar.toReal)) {x} = 0 := by
        rw [withDensity_apply _ (MeasurableSingletonClass.measurableSet_singleton x),
          Measure.restrict_singleton, measure_singleton]
        simp
      have hnat : ν {x} = ν_def {x} := by
        conv_lhs => rw [hdecomp]
        rw [add_apply, hwd, zero_add]
      simp [Measure.real, hnat]
    simpa only [νj, μj, hx, ↓reduceIte, hν_eq] using hpt

end Atoms

end Variational
