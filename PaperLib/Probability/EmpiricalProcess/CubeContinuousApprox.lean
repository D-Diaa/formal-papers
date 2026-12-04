module

public import PaperLib.Probability.EmpiricalProcess.CubeTightness
public import PaperLib.Probability.FunctionalLimit.PathConvergence
public import Mathlib.Analysis.Normed.Lp.lpSpace

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Copula.Measure
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.Tight.ContinuousMap
import TauCeti.Probability.Independence.InfinitePi

/-!
# Cube Empirical Process Continuous Approximation and Outer-Expectation Weak Convergence

This module isolates the `DavydovZitikisSpace`-free core of the multivariate empirical functional
central limit theorem on `Cube01 l := Fin l → unitInterval` together with Hoffmann–Jørgensen
outer-expectation weak convergence in the canonical supremum space
`ℓ^∞(Cube01 l, ℝ) := lp (fun _ : Cube01 l ↦ ℝ) ⊤`:

1. **Measurable empirical suprema**: `measurable_sSup_abs_cubeEmpiricalProcess` and
   `measurable_sSup_abs_cubeEmpiricalProcess_sub_continuous` (countable reduction to rational-or-`1`
   grid points).
2. **Product-space Sklar–PIT coupling & continuous approximation**:
   `exists_row_sklar_pit_coupling_cube` and `exists_coupled_continuous_approx_cube`, realizing the
   auxiliary space as `(P n).prod (Q n)` with `Prod.fst` for Fubini outer-expectation transfer.
3. **Canonical `ℓ^∞(Cube01 l, ℝ)` embeddings, outer/inner expectations, and weak convergence**:
   `cubeContinuousToLInf : C(Cube01 l, ℝ) →ₗᵢ[ℝ] lp (fun _ : Cube01 l ↦ ℝ) ⊤`,
   `cubeBoundedFunToLInf`, `cubeEmpiricalProcessLInf`, `outerExpectation`, `innerExpectation`,
   `TendstoWeaklyLInf`, `TendstoWeaklyLInf.continuous_comp`,
   `tendstoWeaklyLInf_of_coupled_continuous_approx`, `TendstoWeaklyLInf.of_dist_le_measurable`,
   `tendstoWeaklyLInf_cubeEmpiricalProcess`, and `exists_tendstoWeaklyLInf_uniform_cubeOne`.
-/

public section

noncomputable section

universe u

open BoundedContinuousFunction Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

/-! ### 1. Measurability of Empirical Suprema on `Cube01 l` -/

section MeasurableSupremum

private def ratOneCubeSet (l : ℕ) : Set (Cube01 l) :=
  {x | ∀ r : Fin l, (x r : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) ∪ {(1 : ℝ)}}

private lemma countable_ratOneCubeSet (l : ℕ) : (ratOneCubeSet l).Countable := by
  let T : Set ℝ := Set.range ((↑) : ℚ → ℝ) ∪ {(1 : ℝ)}
  have : Countable {y : ℝ // y ∈ T} :=
    ((Set.countable_range _).union (Set.countable_singleton _)).to_subtype
  exact Function.Injective.countable
    (f := fun x : ratOneCubeSet l ↦ fun r ↦ (⟨(x.1 r : ℝ), x.2 r⟩ : {y : ℝ // y ∈ T}))
    fun _ _ h ↦ Subtype.ext (funext fun r ↦ Subtype.ext
      (congrArg (Subtype.val : {y : ℝ // y ∈ T} → ℝ) (congrFun h r)))

private lemma exists_antitone_ratOneCubeSet_tendsto {l : ℕ} (x : Cube01 l) :
    ∃ q : ℕ → Cube01 l, (∀ m, q m ∈ ratOneCubeSet l) ∧ (∀ m, x ≤ q m) ∧ Antitone q ∧
      ∀ r : Fin l, Tendsto (fun m ↦ (q m r : ℝ)) atTop (𝓝 (x r : ℝ)) := by
  have hcoord (r : Fin l) : ∃ s : ℕ → I,
      (∀ m, (s m : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) ∪ {(1 : ℝ)}) ∧ (∀ m, x r ≤ s m) ∧
      Antitone s ∧ Tendsto (fun m ↦ (s m : ℝ)) atTop (𝓝 (x r : ℝ)) := by
    rcases eq_or_lt_of_le (x r).2.2 with hx1 | hx1
    · exact ⟨fun _ ↦ 1, fun _ ↦ Or.inr rfl, fun _ ↦ unitInterval.le_one',
        fun _ _ _ ↦ le_rfl, by simp [hx1]⟩
    · choose q₀ hgt hlt using fun m : ℕ ↦ exists_rat_btwn (lt_min hx1
        (lt_add_of_pos_right (x r : ℝ) (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))))
      let sℚ (m : ℕ) : ℚ :=
        Finset.inf' (Finset.range (m + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ q₀
      have hb (m : ℕ) : (x r : ℝ) ≤ sℚ m ∧ (sℚ m : ℝ) ≤ 1 := by
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf'
          ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ q₀
        change sℚ m = q₀ j at hj; exact ⟨hj ▸ (hgt j).le, hj ▸ (hlt j).le.trans (min_le_left _ _)⟩
      refine ⟨fun m ↦ ⟨sℚ m, (x r).2.1.trans (hb m).1, (hb m).2⟩, fun m ↦ Or.inl ⟨sℚ m, rfl⟩,
        fun m ↦ (hb m).1, fun _ _ h ↦ Rat.cast_le.mpr
          (Finset.inf'_mono q₀ (Finset.range_mono (Nat.succ_le_succ h)) _),
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using
          ((tendsto_const_nhds (x := (x r : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat))
          (Eventually.of_forall fun m ↦ (hb m).1) (Eventually.of_forall fun m ↦ (Rat.cast_le.mpr
            (Finset.inf'_le q₀ (Finset.mem_range.mpr (Nat.lt_succ_self m)))).trans
            ((hlt m).le.trans (min_le_right _ _)))⟩
  choose s hm hg ha ht using hcoord
  exact ⟨fun m r ↦ s r m, fun m r ↦ hm r m, fun m r ↦ hg r m, fun _ _ h r ↦ ha r h, ht⟩

private lemma bddAbove_range_abs_cubeEmpiricalProcess_sub {l : ℕ} {Ω : Type*} (k : ℕ)
    (Y : ℕ → Ω → Cube01 l) (ν : Measure (Cube01 l)) [IsFiniteMeasure ν] (ω : Ω)
    (f : Cube01 l → ℝ) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    BddAbove (Set.range fun x : Cube01 l ↦ |cubeEmpiricalProcess k Y (cubeCdf ν) ω x - f x|) := by
  refine ⟨√(k : ℝ) * (1 + ν.real Set.univ) + B, fun _ ⟨x, hx⟩ ↦ hx ▸ ?_⟩
  have h1 : |cubeEmpiricalProcess k Y (cubeCdf ν) ω x| ≤ √(k : ℝ) * (1 + ν.real Set.univ) := by
    rw [cubeEmpiricalProcess_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), cubeCdf_def]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) (Real.sqrt_nonneg _)
    · linarith [cubeEmpiricalCdf_nonneg k Y ω x,
        measureReal_mono (μ := ν) (Set.subset_univ (cubeQuadrant x))]
    · linarith [cubeEmpiricalCdf_le_one k Y ω x, measureReal_nonneg (μ := ν) (s := cubeQuadrant x),
        measureReal_nonneg (μ := ν) (s := Set.univ)]
  linarith [abs_sub (cubeEmpiricalProcess k Y (cubeCdf ν) ω x) (f x), hB x]

private lemma bddAbove_range_abs_cubeEmpiricalProcess {l : ℕ} {Ω : Type*} (k : ℕ)
    (Y : ℕ → Ω → Cube01 l) (ν : Measure (Cube01 l)) [IsFiniteMeasure ν] (ω : Ω) :
    BddAbove (Set.range fun x : Cube01 l ↦ |cubeEmpiricalProcess k Y (cubeCdf ν) ω x|) := by
  simpa using bddAbove_range_abs_cubeEmpiricalProcess_sub k Y ν ω 0 (B := 0) (fun _ ↦ by simp)

private lemma sSup_abs_cubeEmpiricalProcess_sub_continuous_eq_ratOne {l : ℕ} {Ω : Type*} (k : ℕ)
    (Y : ℕ → Ω → Cube01 l) (ν : Measure (Cube01 l)) [IsFiniteMeasure ν]
    (f : C(Cube01 l, ℝ)) (ω : Ω) :
    sSup (Set.range fun x : Cube01 l ↦ |cubeEmpiricalProcess k Y (cubeCdf ν) ω x - f x|) =
      sSup (Set.range fun q : ratOneCubeSet l ↦
        |cubeEmpiricalProcess k Y (cubeCdf ν) ω q.1 - f q.1|) := by
  obtain ⟨B, hB⟩ := bddAbove_range_abs_cubeEmpiricalProcess_sub k Y ν ω f
    (ContinuousMap.norm_coe_le_norm f)
  have hbddS : BddAbove (Set.range fun q : ratOneCubeSet l ↦
      |cubeEmpiricalProcess k Y (cubeCdf ν) ω q.1 - f q.1|) :=
    ⟨B, by rintro _ ⟨q, rfl⟩; exact hB ⟨q.1, rfl⟩⟩
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
    (csSup_le ⟨_, ⟨⟨1, fun _ ↦ Or.inr rfl⟩, rfl⟩⟩ fun _ ⟨q, hq⟩ ↦ hq ▸ le_csSup ⟨B, hB⟩ ⟨q.1, rfl⟩)
  rintro _ ⟨x, rfl⟩; dsimp only
  obtain ⟨q, hq_mem, hq_ge, hq_anti, hq_tend⟩ := exists_antitone_ratOneCubeSet_tendsto x
  have hInter : (⋂ m : ℕ, cubeQuadrant (q m)) = cubeQuadrant x := by
    ext z; simp only [Set.mem_iInter, mem_cubeQuadrant]
    exact ⟨fun hz r ↦ Subtype.coe_le_coe.mp (le_of_tendsto_of_tendsto'
        (tendsto_const_nhds (x := (z r : ℝ))) (hq_tend r) fun m ↦ Subtype.coe_le_coe.mpr (hz m r)),
      fun hz m r ↦ (hz r).trans (hq_ge m r)⟩
  have hind (i : ℕ) : Tendsto (fun m ↦ cubeQuadrantIndicator (q m) (Y i ω)) atTop
      (𝓝 (cubeQuadrantIndicator x (Y i ω))) := by
    by_cases hz : Y i ω ∈ cubeQuadrant x
    · exact tendsto_const_nhds.congr fun m ↦ by simp [hz, cubeQuadrant_mono (hq_ge m) hz]
    · obtain ⟨M, hM⟩ := by
        have := hInter.symm ▸ hz; simpa only [Set.mem_iInter, not_forall] using this
      exact tendsto_const_nhds.congr' ((eventually_ge_atTop M).mono fun m hm ↦ by
        simp [hz, show Y i ω ∉ cubeQuadrant (q m) from
          fun hm' ↦ hM (cubeQuadrant_mono (hq_anti hm) hm')])
  have hsum : ∀ j, Tendsto (fun m ↦ ∑ i ∈ Finset.range j, cubeQuadrantIndicator (q m) (Y i ω))
      atTop (𝓝 (∑ i ∈ Finset.range j, cubeQuadrantIndicator x (Y i ω))) :=
    Nat.rec tendsto_const_nhds fun i ih ↦ by simpa [Finset.sum_range_succ] using ih.add (hind i)
  have hcdf : Tendsto (fun m ↦ cubeCdf ν (q m)) atTop (𝓝 (cubeCdf ν x)) := by
    have ht := tendsto_measure_iInter_atTop
      (fun m ↦ (measurableSet_cubeQuadrant _).nullMeasurableSet)
      (fun _ _ h ↦ cubeQuadrant_mono (hq_anti h)) ⟨0, measure_ne_top ν _⟩
    rw [hInter] at ht
    simpa only [Function.comp_def, ← measureReal_def, ← cubeCdf_def] using
      (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp ht
  have hq_cube : Tendsto q atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr fun r ↦ tendsto_subtype_rng.mpr (hq_tend r)
  have hf_tend : Tendsto (fun m ↦ f (q m)) atTop (𝓝 (f x)) :=
    (f.continuous.tendsto x).comp hq_cube
  have hV : Tendsto (fun m ↦ |cubeEmpiricalProcess k Y (cubeCdf ν) ω (q m) - f (q m)|) atTop
      (𝓝 |cubeEmpiricalProcess k Y (cubeCdf ν) ω x - f x|) := by
    refine (Continuous.tendsto continuous_abs _).comp ?_
    simp_rw [cubeEmpiricalProcess_def, cubeEmpiricalCdf_def]
    exact (tendsto_const_nhds.mul ((tendsto_const_nhds.mul (hsum k)).sub hcdf)).sub hf_tend
  exact le_of_tendsto hV (Eventually.of_forall fun m ↦ le_csSup hbddS ⟨⟨q m, hq_mem m⟩, rfl⟩)

/-- **Measurability of empirical-minus-continuous supremum**: when `Y i` (`i < k`) and
`W : Ω → C(Cube01 l, ℝ)` are measurable, the supremum norm
`ω ↦ sSup (Set.range fun x ↦ |cubeEmpiricalProcess k Y (cubeCdf ν) ω x - W ω x|)` is measurable. -/
theorem measurable_sSup_abs_cubeEmpiricalProcess_sub_continuous {l : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (k : ℕ) {Y : ℕ → Ω → Cube01 l} (hY : ∀ i < k, Measurable (Y i))
    (ν : Measure (Cube01 l)) [IsFiniteMeasure ν] {W : Ω → C(Cube01 l, ℝ)} (hW : Measurable W) :
    Measurable (fun ω ↦ sSup (Set.range fun x : Cube01 l ↦
      |cubeEmpiricalProcess k Y (cubeCdf ν) ω x - W ω x|)) := by
  have : Countable (ratOneCubeSet l) := (countable_ratOneCubeSet l).to_subtype
  have heq : (fun ω ↦ sSup (Set.range fun x : Cube01 l ↦
        |cubeEmpiricalProcess k Y (cubeCdf ν) ω x - W ω x|)) = fun ω ↦ (⨆ q : ratOneCubeSet l,
        ENNReal.ofReal |cubeEmpiricalProcess k Y (cubeCdf ν) ω q.1 - W ω q.1|).toReal := by
    ext ω; rw [sSup_abs_cubeEmpiricalProcess_sub_continuous_eq_ratOne]
    obtain ⟨B, hB⟩ := bddAbove_range_abs_cubeEmpiricalProcess_sub k Y ν ω (W ω)
      (ContinuousMap.norm_coe_le_norm (W ω))
    have hbdd : BddAbove (Set.range fun q : ratOneCubeSet l ↦
        |cubeEmpiricalProcess k Y (cubeCdf ν) ω q.1 - W ω q.1|) :=
      ⟨B, by rintro _ ⟨q, rfl⟩; exact hB ⟨q.1, rfl⟩⟩
    have htop : (⨆ q : ratOneCubeSet l,
        ENNReal.ofReal |cubeEmpiricalProcess k Y (cubeCdf ν) ω q.1 - W ω q.1|) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (iSup_le fun q ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨q, rfl⟩))
    have hen : ENNReal.ofReal (sSup (Set.range fun q : ratOneCubeSet l ↦
          |cubeEmpiricalProcess k Y (cubeCdf ν) ω q.1 - W ω q.1|)) =
        ⨆ q : ratOneCubeSet l,
          ENNReal.ofReal |cubeEmpiricalProcess k Y (cubeCdf ν) ω q.1 - W ω q.1| :=
      le_antisymm ((ENNReal.ofReal_le_iff_le_toReal htop).mpr <| csSup_le ⟨_, ⟨⟨1,
        fun _ ↦ Or.inr rfl⟩, rfl⟩⟩ fun _ ⟨q, hq⟩ ↦ hq ▸ (ENNReal.ofReal_le_iff_le_toReal htop).mp
        (le_iSup (fun y : ratOneCubeSet l ↦
          ENNReal.ofReal |cubeEmpiricalProcess k Y (cubeCdf ν) ω y.1 - W ω y.1|) q))
        (iSup_le fun q ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨q, rfl⟩))
    rw [← hen, ENNReal.toReal_ofReal
      (le_csSup_of_le hbdd ⟨⟨1, fun _ ↦ Or.inr rfl⟩, rfl⟩ (abs_nonneg _))]
  rw [heq]; refine ENNReal.measurable_toReal.comp <| Measurable.iSup fun q ↦
    ENNReal.measurable_ofReal.comp <| continuous_abs.measurable.comp ?_
  simp_rw [cubeEmpiricalProcess_def, cubeEmpiricalCdf_def]
  exact (measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun i hi ↦
    (measurable_cubeQuadrantIndicator q.1).comp (hY i (Finset.mem_range.mp hi)))).sub
      measurable_const)).sub ((ContinuousMap.measurable_eval q.1).comp hW)

/-- **Measurability of uniform empirical supremum**: when `Y i` is measurable for all `i < k`,
`ω ↦ sSup (Set.range fun x ↦ |cubeEmpiricalProcess k Y (cubeCdf ν) ω x|)` is measurable. -/
theorem measurable_sSup_abs_cubeEmpiricalProcess {l : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (k : ℕ) {Y : ℕ → Ω → Cube01 l} (hY : ∀ i < k, Measurable (Y i))
    (ν : Measure (Cube01 l)) [IsFiniteMeasure ν] :
    Measurable (fun ω ↦ sSup (Set.range fun x : Cube01 l ↦
      |cubeEmpiricalProcess k Y (cubeCdf ν) ω x|)) := by
  simpa using measurable_sSup_abs_cubeEmpiricalProcess_sub_continuous k hY ν
    (W := fun _ ↦ (0 : C(Cube01 l, ℝ))) measurable_const

end MeasurableSupremum

/-! ### 2. Product-Space Sklar–PIT Coupling and Continuous Approximation -/

section ContinuousApproximation

private abbrev empV {l : ℕ} {Ω : Type*} (k : ℕ) (Y : ℕ → Ω → Cube01 l) (ν : Measure (Cube01 l)) :=
  cubeEmpiricalProcess k Y (cubeCdf ν)

private lemma iIndepFun_prod_pi {Ω β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableSpace γ] {P : Measure Ω} {ν₀ : Measure γ}
    [IsProbabilityMeasure ν₀] {m : ℕ} {Y : Fin m → Ω → β} (hY_meas : ∀ i, Measurable (Y i))
    (hY_ind : iIndepFun Y P) :
    iIndepFun (fun i : Fin m ↦ fun p : Ω × (Fin m → γ) ↦ (Y i p.1, p.2 i))
      (P.prod (Measure.pi fun _ : Fin m ↦ ν₀)) := by
  let ν : Measure (Fin m → γ) := Measure.pi fun _ : Fin m ↦ ν₀
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  let sets' : Fin m → Set (β × γ) := fun i ↦ if i ∈ S then sets i else Set.univ
  have hsets' (i : Fin m) : MeasurableSet (sets' i) := by
    by_cases hi : i ∈ S <;> simp [sets', hi, hsets]
  have hinter_eq : (⋂ i ∈ S, (fun p : Ω × (Fin m → γ) ↦ (Y i p.1, p.2 i)) ⁻¹' sets i) =
      ⋂ i ∈ S, (fun p : Ω × (Fin m → γ) ↦ (Y i p.1, p.2 i)) ⁻¹' sets' i :=
    Set.iInter₂_congr fun i hi ↦ by simp [sets', hi]
  let f (i : Fin m) (p : Ω × (Fin m → γ)) : ℝ≥0∞ :=
    (sets' i).indicator (fun _ ↦ (1 : ℝ≥0∞)) (Y i p.1, p.2 i)
  have hm_pair (i : Fin m) : Measurable (fun p : Ω × (Fin m → γ) ↦ (Y i p.1, p.2 i)) :=
    ((hY_meas i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hf_meas (i : Fin m) : Measurable (f i) :=
    (measurable_const.indicator (hsets' i)).comp (hm_pair i)
  have hlhs_ind : (⋂ i ∈ S, (fun p : Ω × (Fin m → γ) ↦ (Y i p.1, p.2 i)) ⁻¹' sets' i).indicator 1 =
      fun p ↦ ∏ i ∈ S, f i p := by
    ext p; by_cases hp : p ∈ ⋂ i ∈ S, (fun p : Ω × (Fin m → γ) ↦ (Y i p.1, p.2 i)) ⁻¹' sets' i
    · rw [Set.indicator_of_mem hp]; simp only [Set.mem_iInter, Set.mem_preimage] at hp
      exact (Finset.prod_eq_one fun i hi ↦ Set.indicator_of_mem (hp i hi) _).symm
    · rw [Set.indicator_of_notMem hp]
      simp only [Set.mem_iInter, Set.mem_preimage, not_forall] at hp
      obtain ⟨i, hi, hn⟩ := hp; exact (Finset.prod_eq_zero hi (Set.indicator_of_notMem hn _)).symm
  have hθ_ind (ω : Ω) : iIndepFun (fun i : Fin m ↦ fun θ : Fin m → γ ↦ f i (ω, θ)) ν :=
    (iIndepFun_pi (μ := fun _ : Fin m ↦ ν₀) fun _ ↦ measurable_id.aemeasurable).comp
      (fun i c ↦ (sets' i).indicator (fun _ ↦ (1 : ℝ≥0∞)) (Y i ω, c))
      fun i ↦ (measurable_const.indicator (hsets' i)).comp (measurable_const.prodMk measurable_id)
  let φ (i : Fin m) (z : β) : ℝ≥0∞ :=
    ∫⁻ θ : Fin m → γ, (sets' i).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, θ i) ∂ν
  have hφ_meas (i : Fin m) : Measurable (φ i) := Measurable.lintegral_prod_right' (ν := ν)
    ((measurable_const.indicator (hsets' i)).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  rw [hinter_eq, ← lintegral_indicator_one
      (Finset.measurableSet_biInter S fun i _ ↦ (hsets' i).preimage (hm_pair i)),
    hlhs_ind, lintegral_prod _ (Finset.measurable_prod S fun i _ ↦ hf_meas i).aemeasurable,
    lintegral_congr fun ω ↦ lintegral_prod_eq_prod_lintegral_of_indepFun S
      (fun i θ ↦ f i (ω, θ)) (hθ_ind ω) fun i ↦ (measurable_const.indicator (hsets' i)).comp
        ((measurable_const (a := Y i ω)).prodMk (measurable_pi_apply i)),
    lintegral_prod_eq_prod_lintegral_of_indepFun S (fun i ω ↦ φ i (Y i ω))
      (hY_ind.comp φ hφ_meas) fun i ↦ (hφ_meas i).comp (hY_meas i)]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [show sets i = sets' i from by simp [sets', hi],
    ← lintegral_indicator_one ((hsets' i).preimage (hm_pair i)),
    show ((fun p : Ω × (Fin m → γ) ↦ (Y i p.1, p.2 i)) ⁻¹' sets' i).indicator 1 = f i from rfl,
    lintegral_prod _ (hf_meas i).aemeasurable]

/-- **Row-wise Sklar–PIT coupling on a concrete product probability space**: given an
independent identically distributed family `Y 0, ..., Y (k - 1)` on `(Ω, P)` with values in
`Cube01 l`, constructs an explicit auxiliary probability space `(Θ, ν_Θ)` (with `Θ : Type u`
and `P' := P.prod ν_Θ`, `π := Prod.fst`) and i.i.d. random vectors `U i : Ω × Θ → Cube01 l` with
`1`-Lipschitz marginals such that `cubeQuadrantIndicator x (Y i p.1)` agrees almost surely with
`cubeQuadrantIndicator (cubeMarginalMap (P.map (Y 0)) x) (U i p)`. -/
theorem exists_row_sklar_pit_coupling_cube {l : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ) {Y : ℕ → Ω → Cube01 l}
    (hY_meas : ∀ i < k, Measurable (Y i)) (hindep : iIndepFun ((Finset.range k).restrict Y) P)
    (hiid : ∀ i < k, P.map (Y i) = P.map (Y 0)) :
    ∃ (Θ : Type u) (_ : MeasurableSpace Θ) (ν_Θ : Measure Θ) (_ : IsProbabilityMeasure ν_Θ)
      (U : ℕ → Ω × Θ → Cube01 l),
      let P' : Measure (Ω × Θ) := P.prod ν_Θ
      (∀ i < k, Measurable (U i)) ∧ Measurable (U 0) ∧
      iIndepFun ((Finset.range k).restrict U) P' ∧ (∀ i < k, P'.map (U i) = P'.map (U 0)) ∧
      HasLipschitzCubeMarginals (P'.map (U 0)) ∧
      (1 ≤ k → (∀ᵐ p ∂P', ∀ i < k, ∀ x : Cube01 l,
        cubeQuadrantIndicator x (Y i p.1) =
          cubeQuadrantIndicator (cubeMarginalMap (P.map (Y 0)) x) (U i p)) ∧
        (∀ x : Cube01 l, cubeCdf (P.map (Y 0)) x =
          cubeCdf (P'.map (U 0)) (cubeMarginalMap (P.map (Y 0)) x))) := by
  let ν_coord : Measure (Fin l → ℝ) := Measure.pi fun _ : Fin l ↦ unitUniformMeasure
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · let Θ₀ : Type u := ULift.{u, 0} (Fin l → ℝ)
    let ν₀ : Measure Θ₀ := ν_coord.map ULift.up
    have hmp_down : MeasurePreserving ULift.down ν₀ ν_coord := by
      refine ⟨measurable_down, ?_⟩
      rw [Measure.map_map measurable_down measurable_up]
      exact Measure.map_id
    have : IsProbabilityMeasure ν₀ :=
      (Measure.isProbabilityMeasure_map_iff measurable_up.aemeasurable).mpr inferInstance
    let P' : Measure (Ω × Θ₀) := P.prod ν₀
    let U : ℕ → Ω × Θ₀ → Cube01 l :=
      fun _ p r ↦ Set.projIcc 0 1 zero_le_one (p.2.down r)
    have hU0_meas : Measurable (U 0) := measurable_pi_iff.mpr fun r ↦
      continuous_projIcc.measurable.comp
        ((measurable_pi_apply r).comp (measurable_down.comp measurable_snd))
    have hθ_law (r : Fin l) :
        P'.map (fun p : Ω × Θ₀ ↦ p.2.down r) = unitUniformMeasure := by
      rw [show (fun p : Ω × Θ₀ ↦ p.2.down r) =
          (fun θ : Fin l → ℝ ↦ θ r) ∘ ULift.down ∘ Prod.snd from rfl,
        ← Measure.map_map (measurable_pi_apply r) (measurable_down.comp measurable_snd),
        ← Measure.map_map measurable_down measurable_snd, measurePreserving_snd.map_eq,
        hmp_down.map_eq, (measurePreserving_eval (fun _ : Fin l ↦ unitUniformMeasure) r).map_eq]
    have hU_ind : iIndepFun ((Finset.range 0).restrict U) P' := by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S _ _
      have hS : S = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦
        (Nat.not_lt_zero x.1 (Finset.mem_range.mp x.2)).elim
      rw [hS, Finset.prod_empty]; simp
    have hU_lip : HasLipschitzCubeMarginals (P'.map (U 0)) := by
      have : IsProbabilityMeasure (P'.map (U 0)) :=
        (Measure.isProbabilityMeasure_map_iff hU0_meas.aemeasurable).mpr inferInstance
      refine hasLipschitzCubeMarginals_of_uniform_marginals fun r t ↦ ?_
      have hm_θ : Measurable (fun p : Ω × Θ₀ ↦ p.2.down r) :=
        (measurable_pi_apply r).comp (measurable_down.comp measurable_snd)
      have hset_eq : (U 0) ⁻¹' {z : Cube01 l | z r ≤ t} =ᵐ[P']
          {p : Ω × Θ₀ | p.2.down r ≤ (t : ℝ)} :=
        ((ae_map_iff hm_θ.aemeasurable measurableSet_Icc).mp
          (hθ_law r ▸ ae_mem_Icc_unitUniformMeasure)).mono fun p hp ↦ by
            change (Set.projIcc 0 1 zero_le_one (p.2.down r) : ℝ) ≤ (t : ℝ) ↔ p.2.down r ≤ (t : ℝ)
            rw [congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hp)]
      rw [cubeMarginalCdf_eq_measureReal, map_measureReal_apply hU0_meas
        (isClosed_le (continuous_apply r) continuous_const).measurableSet]
      change P'.real ((U 0) ⁻¹' {z : Cube01 l | z r ≤ t}) = _
      rw [measureReal_congr hset_eq, show {p : Ω × Θ₀ | p.2.down r ≤ (t : ℝ)} =
        (fun p ↦ p.2.down r) ⁻¹' Set.Iic (t : ℝ) from rfl, ← map_measureReal_apply hm_θ
        measurableSet_Iic, hθ_law r, measureReal_Iic_unitUniformMeasure_of_mem_Icc t.2]
    exact ⟨Θ₀, inferInstance, ν₀, inferInstance, U,
      fun _ hi ↦ absurd hi (Nat.not_lt_zero _), hU0_meas, hU_ind,
      fun _ hi ↦ absurd hi (Nat.not_lt_zero _), hU_lip, fun h1 ↦ absurd h1 (by omega)⟩
  · let Θ₀ : Type u := ULift.{u, 0} (Fin l → ℝ)
    let ν₀ : Measure Θ₀ := ν_coord.map ULift.up
    have : IsProbabilityMeasure ν₀ :=
      (Measure.isProbabilityMeasure_map_iff measurable_up.aemeasurable).mpr inferInstance
    let Θ : Type u := Fin k → Θ₀
    let ν : Measure Θ := Measure.pi fun _ : Fin k ↦ ν₀
    let P' : Measure (Ω × Θ) := P.prod ν
    have : IsProbabilityMeasure (P.map (Y 0)) :=
      (Measure.isProbabilityMeasure_map_iff (hY_meas 0 hk_pos).aemeasurable).mpr inferInstance
    let F : Fin l → ℝ → ℝ := cubeMarginalUnitCdf (P.map (Y 0))
    have hF (r : Fin l) : IsUnitCdf (F r) := isUnitCdf_cubeMarginalUnitCdf (P.map (Y 0)) r
    let pitMap : Cube01 l × Θ₀ → Cube01 l := fun q r ↦
      Set.projIcc 0 1 zero_le_one (distributionalTransform (F r) (q.1 r : ℝ) (q.2.down r))
    have hpit_meas : Measurable pitMap := measurable_pi_iff.mpr fun r ↦
      continuous_projIcc.measurable.comp <| (measurable_distributionalTransform (hF r)).comp <|
        ((measurable_cubeCoordReal r).comp measurable_fst).prodMk
          ((measurable_pi_apply r).comp (measurable_down.comp measurable_snd))
    let U : ℕ → Ω × Θ → Cube01 l := fun i p ↦
      if hi : i < k then pitMap (Y i p.1, p.2 ⟨i, hi⟩) else 0
    have hU_meas (i : ℕ) (hi : i < k) : Measurable (U i) := by
      rw [show U i = fun p ↦ pitMap (Y i p.1, p.2 ⟨i, hi⟩) from funext fun p ↦ by simp [U, hi]]
      exact hpit_meas.comp
        (((hY_meas i hi).comp measurable_fst).prodMk ((measurable_pi_apply _).comp measurable_snd))
    have hU_ind : iIndepFun ((Finset.range k).restrict U) P' := by
      rw [show (Finset.range k).restrict U = fun r : Finset.range k ↦ fun p ↦
          pitMap (Y r.1 p.1, p.2 ⟨r.1, Finset.mem_range.mp r.2⟩) from
        funext fun r ↦ funext fun p ↦ by simp [U, Finset.mem_range.mp r.2]]
      exact ((iIndepFun_prod_pi (ν₀ := ν₀) (fun j : Fin k ↦ hY_meas j.1 j.2)
        (hindep.precomp (g := fun j : Fin k ↦ (⟨j.1, Finset.mem_range.mpr j.2⟩ : Finset.range k))
          fun _ _ h ↦ Fin.ext (congrArg Subtype.val h))).comp
        (fun _ ↦ pitMap) (fun _ ↦ hpit_meas)).precomp
        (g := fun r : Finset.range k ↦ (⟨r.1, Finset.mem_range.mp r.2⟩ : Fin k))
        fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)
    have hU_iid (i : ℕ) (hi : i < k) : P'.map (U i) = P'.map (U 0) := by
      let pairMap (j : ℕ) (hj : j < k) (p : Ω × Θ) := (Y j p.1, p.2 ⟨j, hj⟩)
      have hp_meas (j : ℕ) (hj : j < k) : Measurable (pairMap j hj) :=
        ((hY_meas j hj).comp measurable_fst).prodMk ((measurable_pi_apply _).comp measurable_snd)
      have hp_eq (j : ℕ) (hj : j < k) : P'.map (pairMap j hj) = (P.map (Y 0)).prod ν₀ := by
        change P'.map (Prod.map (Y j) (fun θ : Θ ↦ θ ⟨j, hj⟩)) = _
        rw [← Measure.map_prod_map P ν (hY_meas j hj) (measurable_pi_apply _), hiid j hj,
          (measurePreserving_eval (fun _ : Fin k ↦ ν₀) ⟨j, hj⟩).map_eq]
      rw [show U i = pitMap ∘ pairMap i hi from funext fun p ↦ by simp [U, pairMap, hi],
        show U 0 = pitMap ∘ pairMap 0 hk_pos from funext fun p ↦ by simp [U, pairMap, hk_pos],
        ← Measure.map_map hpit_meas (hp_meas i hi),
        ← Measure.map_map hpit_meas (hp_meas 0 hk_pos), hp_eq i hi, hp_eq 0 hk_pos]
    have hθ_law (j : Fin k) (r : Fin l) :
        P'.map (fun p : Ω × Θ ↦ p.2 j |>.down r) = unitUniformMeasure := by
      have hm_down : ν₀.map ULift.down = ν_coord := by
        dsimp [ν₀]
        rw [Measure.map_map measurable_down measurable_up]
        exact Measure.map_id
      rw [show (fun p : Ω × Θ ↦ p.2 j |>.down r) =
          (fun θ : Fin l → ℝ ↦ θ r) ∘ ULift.down ∘ ((fun θ : Θ ↦ θ j) ∘ Prod.snd) from rfl,
        ← Measure.map_map (measurable_pi_apply r)
          (measurable_down.comp ((measurable_pi_apply j).comp measurable_snd)),
        ← Measure.map_map measurable_down ((measurable_pi_apply j).comp measurable_snd),
        ← Measure.map_map (measurable_pi_apply j) measurable_snd, measurePreserving_snd.map_eq,
        (measurePreserving_eval (fun _ : Fin k ↦ ν₀) j).map_eq, hm_down,
        (measurePreserving_eval (fun _ : Fin l ↦ unitUniformMeasure) r).map_eq]
    have hae_θ (j : Fin k) : ∀ᵐ p ∂P', ∀ r : Fin l, (p.2 j).down r ∈ Set.Icc (0 : ℝ) 1 :=
      ae_all_iff.mpr fun r ↦ (ae_map_iff ((measurable_pi_apply r).comp
        (measurable_down.comp ((measurable_pi_apply j).comp measurable_snd))).aemeasurable
        measurableSet_Icc).mp (hθ_law j r ▸ ae_mem_Icc_unitUniformMeasure)
    have hY_cdf (j : Fin k) (r : Fin l) (y : ℝ) :
        P'.real {p : Ω × Θ | (Y j.1 p.1 r : ℝ) ≤ y} = F r y := by
      have hm_yr := (measurable_cubeCoordReal r).comp (hY_meas j.1 j.2)
      change P'.real (Prod.fst ⁻¹' (((fun z : Cube01 l ↦ (z r : ℝ)) ∘ Y j.1) ⁻¹' Set.Iic y)) = _
      rw [← map_measureReal_apply measurable_fst (hm_yr measurableSet_Iic),
        measurePreserving_fst.map_eq, Set.preimage_comp,
        ← map_measureReal_apply (hY_meas j.1 j.2) ((measurable_cubeCoordReal r) measurableSet_Iic),
        hiid j.1 j.2]; simp only [F, cubeMarginalUnitCdf_def, cdf_eq_real]
      rw [map_measureReal_apply (measurable_cubeCoordReal r) measurableSet_Iic]
    have hU_lip : HasLipschitzCubeMarginals (P'.map (U 0)) := by
      have : IsProbabilityMeasure (P'.map (U 0)) :=
        (Measure.isProbabilityMeasure_map_iff (hU_meas 0 hk_pos).aemeasurable).mpr inferInstance
      refine hasLipschitzCubeMarginals_of_uniform_marginals fun r t ↦ ?_
      let j0 : Fin k := ⟨0, hk_pos⟩
      have hset_eq : (U 0) ⁻¹' {z : Cube01 l | z r ≤ t} =ᵐ[P']
          {p : Ω × Θ | distributionalTransform (F r) (Y 0 p.1 r : ℝ) ((p.2 j0).down r) ≤ (t : ℝ)} :=
        (hae_θ j0).mono fun p hp ↦ by
          change (U 0 p r : ℝ) ≤ (t : ℝ) ↔
            distributionalTransform (F r) (Y 0 p.1 r : ℝ) ((p.2 j0).down r) ≤ (t : ℝ)
          simp only [U, hk_pos, ↓reduceDIte, pitMap, j0]
          rw [congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
            (distributionalTransform_mem_Icc (hF r) _ (hp r)))]
      rw [cubeMarginalCdf_eq_measureReal, map_measureReal_apply (hU_meas 0 hk_pos)
        (isClosed_le (continuous_apply r) continuous_const).measurableSet]
      change P'.real ((U 0) ⁻¹' {z : Cube01 l | z r ≤ t}) = _
      rw [measureReal_congr hset_eq]
      exact distributionalTransform_measureReal_le (hF r)
        ((measurable_cubeCoordReal r).comp ((hY_meas 0 hk_pos).comp measurable_fst))
        ((measurable_pi_apply r).comp (measurable_down.comp
          ((measurable_pi_apply j0).comp measurable_snd)))
        (fun y ↦ by simpa only [Function.comp_def, j0] using hY_cdf j0 r y) (hθ_law j0 r)
        (indepFun_prod (μ := P) (ν := ν) ((measurable_cubeCoordReal r).comp (hY_meas 0 hk_pos))
          ((measurable_pi_apply r).comp (measurable_down.comp (measurable_pi_apply j0)))) t.2
    have hae_all : ∀ᵐ p ∂P', ∀ i < k, ∀ x : Cube01 l, cubeQuadrantIndicator x (Y i p.1) =
        cubeQuadrantIndicator (cubeMarginalMap (P.map (Y 0)) x) (U i p) := by
      have hae_i (j : Fin k) : ∀ᵐ p ∂P', ∀ x : Cube01 l, cubeQuadrantIndicator x (Y j.1 p.1) =
          cubeQuadrantIndicator (cubeMarginalMap (P.map (Y 0)) x) (U j.1 p) := by
        have hae_rec (r : Fin l) : ∀ᵐ p ∂P', unitQuantile (F r)
            (distributionalTransform (F r) (Y j.1 p.1 r : ℝ) ((p.2 j).down r)) =
              (Y j.1 p.1 r : ℝ) :=
          ae_unitQuantile_distributionalTransform_eq (hF r)
            ((measurable_cubeCoordReal r).comp ((hY_meas j.1 j.2).comp measurable_fst))
            ((measurable_pi_apply r).comp (measurable_down.comp
              ((measurable_pi_apply j).comp measurable_snd)))
            (hY_cdf j r) (hθ_law j r)
        filter_upwards [hae_θ j, ae_all_iff.mpr hae_rec] with p hpθ hprec x
        have hiff : Y j.1 p.1 ∈ cubeQuadrant x ↔
            U j.1 p ∈ cubeQuadrant (cubeMarginalMap (P.map (Y 0)) x) := forall_congr' fun r ↦ by
          have hpU : (U j.1 p r : ℝ) =
              distributionalTransform (F r) (Y j.1 p.1 r : ℝ) ((p.2 j).down r) := by
            simp only [U, j.2, ↓reduceDIte, pitMap]
            exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
              (distributionalTransform_mem_Icc (hF r) _ (hpθ r)))
          change (Y j.1 p.1 r : ℝ) ≤ (x r : ℝ) ↔
            (U j.1 p r : ℝ) ≤ cubeMarginalCdf (P.map (Y 0)) r (x r)
          rw [← hprec r, ← hpU, unitQuantile_le_iff (hF r) (U j.1 p r).2.2 (x r).2]
          dsimp only [F]; rw [cubeMarginalUnitCdf_coe]
        by_cases hx : Y j.1 p.1 ∈ cubeQuadrant x
        · rw [cubeQuadrantIndicator_of_mem hx, cubeQuadrantIndicator_of_mem (hiff.mp hx)]
        · rw [cubeQuadrantIndicator_of_notMem hx, cubeQuadrantIndicator_of_notMem (mt hiff.mpr hx)]
      filter_upwards [ae_all_iff.mpr hae_i] with p hp i hi x; exact hp ⟨i, hi⟩ x
    refine ⟨Θ, inferInstance, ν, inferInstance, U,
      hU_meas, hU_meas 0 hk_pos, hU_ind, hU_iid, hU_lip,
      fun _ ↦ ⟨hae_all, fun x ↦ ?_⟩⟩
    have hlhs : ∫ p, cubeQuadrantIndicator x (Y 0 p.1) ∂P' = cubeCdf (P.map (Y 0)) x := by
      change ∫ p, (cubeQuadrantIndicator x ∘ Y 0) (Prod.fst p) ∂P' = _
      rw [← integral_map measurable_fst.aemeasurable
          ((measurable_cubeQuadrantIndicator x).comp (hY_meas 0 hk_pos)).aestronglyMeasurable,
        (measurePreserving_fst (μ := P) (ν := ν)).map_eq]
      dsimp only [Function.comp_def]
      rw [← integral_cubeQuadrantIndicator (P.map (Y 0)) x,
        integral_map (hY_meas 0 hk_pos).aemeasurable
          (measurable_cubeQuadrantIndicator x).aestronglyMeasurable]
    rw [← hlhs, ← integral_cubeQuadrantIndicator, integral_map (hU_meas 0 hk_pos).aemeasurable
      (measurable_cubeQuadrantIndicator _).aestronglyMeasurable]
    exact integral_congr_ae (hae_all.mono fun p hp ↦ hp 0 hk_pos x)

/-- **Product-space continuous Gaussian bridge approximation for cube empirical processes**:
given a triangular array of row-wise i.i.d. random vectors `Y n i : Ω n → Cube01 l` with
`k n → ∞` and row CDFs converging uniformly to `cubeCdf μ` (`Continuous (cubeCdf μ)`), constructs
for each `n` an explicit auxiliary probability space `(Θ n, Q n)` such that on
`P_big n := (P n).prod (Q n)`, there exist measurable paths
`W_hat n : Ω n × Θ n → C(Cube01 l, ℝ)` converging in distribution to `pinnedBridgeLaw μ hcont` while
approximating `cubeEmpiricalProcess (k n) (Y n) (cubeCdf ((P n).map (Y n 0))) p.1` uniformly in
probability. -/
theorem exists_coupled_continuous_approx_cube {l : ℕ}
    {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {Y : (n : ℕ) → ℕ → Ω n → Cube01 l} (hY_meas : ∀ n, ∀ i < k n, Measurable (Y n i))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (Y n)) (P n))
    (hiid : ∀ n, ∀ i < k n, (P n).map (Y n i) = (P n).map (Y n 0))
    {μ : Measure (Cube01 l)} [IsProbabilityMeasure μ] (hcont : Continuous (cubeCdf μ))
    (hJ : TendstoUniformly (fun n ↦ cubeCdf ((P n).map (Y n 0))) (cubeCdf μ) atTop) :
    ∃ (Θ : ℕ → Type u) (_ : ∀ n, MeasurableSpace (Θ n)) (Q : (n : ℕ) → Measure (Θ n))
      (_ : ∀ n, IsProbabilityMeasure (Q n)) (W_hat : (n : ℕ) → Ω n × Θ n → C(Cube01 l, ℝ)),
      let P_big : (n : ℕ) → Measure (Ω n × Θ n) := fun n ↦ (P n).prod (Q n)
      (∀ n, Measurable (W_hat n)) ∧
      TendstoInDistribution W_hat atTop id P_big
        (pinnedBridgeLaw μ hcont : Measure C(Cube01 l, ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P_big n).real {p | ε ≤ sSup (Set.range fun x ↦
        |cubeEmpiricalProcess (k n) (Y n) (cubeCdf ((P n).map (Y n 0))) p.1 x - W_hat n p x|)})
        atTop (𝓝 0) := by
  choose Θ _ Q _ U hrow using fun n ↦
    exists_row_sklar_pit_coupling_cube (P n) (k n) (hY_meas n) (hindep n) (hiid n)
  let P_big : (n : ℕ) → Measure (Ω n × Θ n) := fun n ↦ (P n).prod (Q n)
  let V_tilde (n : ℕ) (p : Ω n × Θ n) : C(Cube01 l, ℝ) :=
    cubeMultilinearInterp (k n) (empV (k n) (U n) ((P_big n).map (U n 0)) p)
  have hV_meas (n : ℕ) : Measurable (V_tilde n) :=
    (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun x _ ↦
      Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul <| measurable_const.mul
        ((measurable_const.mul (Finset.measurable_sum _ fun i hi ↦
          (measurable_cubeQuadrantIndicator _).comp
            ((hrow n).1 i (Finset.mem_range.mp hi)))).sub measurable_const)
  let ψ : C(Cube01 l, Cube01 l) := ⟨cubeMarginalMap μ, continuous_cubeMarginalMap hcont⟩
  let Ψ : C(Cube01 l, ℝ) → C(Cube01 l, ℝ) := fun g ↦ g.comp ψ
  have hΨ_cont : Continuous Ψ := ContinuousMap.continuous_precomp ψ
  let W_hat (n : ℕ) (p : Ω n × Θ n) : C(Cube01 l, ℝ) := Ψ (V_tilde n p)
  have hW_meas (n : ℕ) : Measurable (W_hat n) := hΨ_cont.measurable.comp (hV_meas n)
  have hTight_V : IsTightMeasureSet (Set.range fun n ↦ (P_big n).map (V_tilde n)) :=
    isTightMeasureSet_range_map_cubeMultilinearInterp k (fun n ↦ (hrow n).1)
      (fun n ↦ (hrow n).2.2.1) (fun n ↦ (hrow n).2.2.2.1) (fun n ↦ (hrow n).2.2.2.2.1)
  have hTight_W : IsTightMeasureSet (Set.range fun n ↦ (P_big n).map (W_hat n)) := by
    rw [show (Set.range fun n ↦ (P_big n).map (W_hat n)) = (fun Q₀ : Measure C(Cube01 l, ℝ) ↦
        Q₀.map Ψ) '' Set.range fun n ↦ (P_big n).map (V_tilde n) from by
      ext Q₀; simp only [Set.mem_range, Set.mem_image, W_hat]
      exact ⟨fun ⟨n, h⟩ ↦ ⟨_, ⟨n, rfl⟩, h ▸ Measure.map_map hΨ_cont.measurable (hV_meas n)⟩,
        fun ⟨_, ⟨n, rfl⟩, h⟩ ↦ ⟨n, h ▸ (Measure.map_map hΨ_cont.measurable (hV_meas n)).symm⟩⟩]
    exact hTight_V.map hΨ_cont
  have hdisc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P_big n).real {p | ε ≤ sSup (Set.range fun x ↦
      |empV (k n) (Y n) ((P n).map (Y n 0)) p.1 x - W_hat n p x|)}) atTop (𝓝 0) := by
    intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨δ, hδ, hmod⟩ := hTight_V.exists_measure_continuity_modulus_le (ε / 3) (by positivity)
      (ENNReal.ofReal (η / 2)) (ENNReal.ofReal_pos.mpr (by positivity))
    obtain ⟨N₁, hN₁⟩ := (Metric.tendstoUniformly_iff.mp hJ δ hδ).exists_forall_of_atTop
    have hinterp := tendsto_measureReal_sSup_abs_cubeEmpiricalProcess_sub_interp_ge hk
      (fun n ↦ (hrow n).1) (fun n ↦ (hrow n).2.2.1) (fun n ↦ (hrow n).2.2.2.1)
      (fun n ↦ (hrow n).2.2.2.2.1) (ε := ε / 3) (by positivity)
    filter_upwards [hk.eventually (eventually_ge_atTop 1), eventually_ge_atTop N₁,
      hinterp.eventually (gt_mem_nhds (half_pos hη))] with n hk1 hn1 hi_lt
    have : IsProbabilityMeasure ((P n).map (Y n 0)) :=
      (Measure.isProbabilityMeasure_map_iff (hY_meas n 0 hk1).aemeasurable).mpr inferInstance
    let ψ_n : Cube01 l → Cube01 l := cubeMarginalMap ((P n).map (Y n 0))
    have hψ_dist (x : Cube01 l) : dist (ψ_n x) (ψ x) < δ := (dist_pi_lt_iff hδ).mpr fun r ↦ by
      change dist (cubeMarginalCdf ((P n).map (Y n 0)) r (x r)) (cubeMarginalCdf μ r (x r)) < δ
      simpa [cubeMarginalCdf_def, dist_comm] using hN₁ n hn1 (Function.update 1 r (x r))
    obtain ⟨hae_ind, hsklar⟩ := (hrow n).2.2.2.2.2 hk1
    let E_null : Set (Ω n × Θ n) := {p | ¬ (∀ i < k n, ∀ x : Cube01 l,
      cubeQuadrantIndicator x (Y n i p.1) = cubeQuadrantIndicator (ψ_n x) (U n i p))}
    let E_int : Set (Ω n × Θ n) := {p | ε / 3 ≤ sSup (Set.range fun u : Cube01 l ↦
      |empV (k n) (U n) ((P_big n).map (U n 0)) p u - V_tilde n p u|)}
    let M_set : Set C(Cube01 l, ℝ) := {γ | ∃ s t, dist s t < δ ∧ ε / 3 ≤ dist (γ s) (γ t)}
    let E_mod : Set (Ω n × Θ n) := V_tilde n ⁻¹' M_set
    have hsub : {p : Ω n × Θ n | ε ≤ sSup (Set.range fun x : Cube01 l ↦
        |empV (k n) (Y n) ((P n).map (Y n 0)) p.1 x - W_hat n p x|)} ⊆
        E_null ∪ E_int ∪ E_mod := by
      intro p hp
      by_cases hpE : p ∈ E_null
      · exact Or.inl (Or.inl hpE)
      · have hp_good : ∀ i < k n, ∀ x : Cube01 l,
            cubeQuadrantIndicator x (Y n i p.1) = cubeQuadrantIndicator (ψ_n x) (U n i p) := by
          simpa [E_null] using hpE
        have hV_eq (x : Cube01 l) : empV (k n) (Y n) ((P n).map (Y n 0)) p.1 x =
            empV (k n) (U n) ((P_big n).map (U n 0)) p (ψ_n x) := by
          simp only [empV, cubeEmpiricalProcess_def, cubeEmpiricalCdf_def]
          rw [Finset.sum_congr rfl fun i hi ↦ hp_good i (Finset.mem_range.mp hi) x, ← hsklar x]
        have hbdd_int := bddAbove_range_abs_cubeEmpiricalProcess_sub (k n) (U n)
          ((P_big n).map (U n 0)) p (V_tilde n p) (ContinuousMap.norm_coe_le_norm (V_tilde n p))
        obtain ⟨_, ⟨x, rfl⟩, hx_gt⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _)
          ((show (2 * ε / 3 : ℝ) < ε by linarith).trans_le hp)
        dsimp only at hx_gt; have hW : W_hat n p x = V_tilde n p (ψ x) := rfl
        rw [hV_eq x, hW] at hx_gt
        have htri : 2 * ε / 3 < |empV (k n) (U n) ((P_big n).map (U n 0)) p (ψ_n x) -
            V_tilde n p (ψ_n x)| + |V_tilde n p (ψ_n x) - V_tilde n p (ψ x)| := by
          linarith [abs_sub_le (empV (k n) (U n) ((P_big n).map (U n 0)) p (ψ_n x))
            (V_tilde n p (ψ_n x)) (V_tilde n p (ψ x))]
        by_cases h1 : ε / 3 ≤ |empV (k n) (U n) ((P_big n).map (U n 0)) p (ψ_n x) -
            V_tilde n p (ψ_n x)|
        · exact Or.inl (Or.inr (h1.trans (le_csSup hbdd_int ⟨ψ_n x, rfl⟩)))
        · exact Or.inr ⟨ψ_n x, ψ x, hψ_dist x, by rw [Real.dist_eq]; linarith⟩
    have hE_null : (P_big n).real E_null = 0 := by
      rw [measureReal_def, ae_iff.mp hae_ind, ENNReal.toReal_zero]
    have hE_mod : (P_big n).real E_mod ≤ η / 2 := by
      rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity)
        ((Measure.le_map_apply (μ := P_big n) (hV_meas n).aemeasurable M_set).trans
          (hmod ((P_big n).map (V_tilde n)) ⟨n, rfl⟩))
    have hle_enn : P_big n {p : Ω n × Θ n | ε ≤ sSup (Set.range fun x : Cube01 l ↦
        |empV (k n) (Y n) ((P n).map (Y n 0)) p.1 x - W_hat n p x|)} ≤
        P_big n E_null + P_big n E_int + P_big n E_mod :=
      (measure_mono hsub).trans
        ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨measure_ne_top _ _, measure_ne_top _ _⟩, measure_ne_top _ _⟩) hle_enn
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (measure_ne_top _ _), ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h1
    change (P_big n).real _ ≤ (P_big n).real E_null + (P_big n).real E_int +
      (P_big n).real E_mod at h1
    have hbound : (P_big n).real {p : Ω n × Θ n | ε ≤ sSup (Set.range fun x : Cube01 l ↦
        |empV (k n) (Y n) ((P n).map (Y n 0)) p.1 x - W_hat n p x|)} < η := by linarith
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hFDD_W (T : Finset (Cube01 l)) :
      TendstoInDistribution (fun n ↦ ContinuousMap.evalFinset T ∘ W_hat n) atTop
        (ContinuousMap.evalFinset T) P_big (pinnedBridgeLaw μ hcont : Measure C(Cube01 l, ℝ)) := by
    have hFDD_Y := tendstoInDistribution_evalFinset_cubeEmpiricalProcess hk hY_meas hindep hiid
      hcont (fun x ↦ hJ.tendsto_at x) T
    let V_eval (n : ℕ) (p : Ω n × Θ n) (x : T) : ℝ :=
      empV (k n) (Y n) ((P n).map (Y n 0)) p.1 x.1
    have hFDD_V : TendstoInDistribution V_eval atTop (ContinuousMap.evalFinset T) P_big
        (pinnedBridgeLaw μ hcont : Measure C(Cube01 l, ℝ)) := by
      have hm_base (n : ℕ) : Measurable (fun ω (x : T) ↦
          empV (k n) (Y n) ((P n).map (Y n 0)) ω x.1) := measurable_pi_iff.mpr fun x ↦ by
        simp only [empV, cubeEmpiricalProcess_def, cubeEmpiricalCdf_def]
        exact measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun i hi ↦
          (measurable_cubeQuadrantIndicator x.1).comp
            (hY_meas n i (Finset.mem_range.mp hi)))).sub measurable_const)
      refine ⟨fun n ↦ ((hm_base n).comp measurable_fst).aemeasurable,
        hFDD_Y.aemeasurable_limit, hFDD_Y.tendsto.congr fun n ↦
          ProbabilityMeasure.toMeasure_injective ?_⟩
      simp only [ProbabilityMeasure.coe_mk]
      change _ = (P_big n).map ((fun ω (x : T) ↦ empV (k n) (Y n) ((P n).map (Y n 0)) ω x.1) ∘
        Prod.fst)
      rw [← Measure.map_map (hm_base n) measurable_fst,
        (measurePreserving_fst (μ := P n) (ν := Q n)).map_eq]
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hFDD_V
      (fun n ↦ ((ContinuousMap.measurable_evalFinset T).comp (hW_meas n)).aemeasurable)
      fun ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hdisc ε hε)
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦
          measureReal_mono (fun p hp ↦ ?_) (measure_ne_top _ _))
    have hbdd := bddAbove_range_abs_cubeEmpiricalProcess_sub (k n) (Y n) ((P n).map (Y n 0))
      p.1 (W_hat n p) (ContinuousMap.norm_coe_le_norm (W_hat n p))
    exact hp.trans ((dist_pi_le_iff (le_csSup_of_le hbdd ⟨0, rfl⟩ (abs_nonneg _))).mpr fun a ↦ by
      simpa [Real.dist_eq, abs_sub_comm, ContinuousMap.evalFinset_apply, V_eval] using
        le_csSup hbdd ⟨a.1, rfl⟩)
  exact ⟨Θ, inferInstance, Q, inferInstance, W_hat, hW_meas,
    tendstoInDistribution_continuousMap_iff_isTightMeasureSet_and_forall_finset.mpr
      ⟨hTight_W, hFDD_W⟩, hdisc⟩

end ContinuousApproximation

/-! ### 3. `ℓ^∞(Cube01 l)` Embeddings and Outer/Inner Expectations -/

section LInfAndOuterExpectation

/-- Canonical linear isometric embedding of `C(Cube01 l, ℝ)` into `lp (fun _ : Cube01 l ↦ ℝ) ⊤`. -/
def cubeContinuousToLInf (l : ℕ) : C(Cube01 l, ℝ) →ₗᵢ[ℝ] lp (fun _ : Cube01 l ↦ ℝ) ⊤ where
  toFun f := ⟨fun x ↦ f x, memℓp_infty ⟨‖f‖, fun _ ⟨x, hx⟩ ↦ hx ▸ f.norm_coe_le_norm x⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    let y : lp (fun _ : Cube01 l ↦ ℝ) ⊤ :=
      ⟨fun x ↦ f x, memℓp_infty ⟨‖f‖, fun _ ⟨x, hx⟩ ↦ hx ▸ f.norm_coe_le_norm x⟩⟩
    exact le_antisymm
      (lp.norm_le_of_forall_le (norm_nonneg f) fun x ↦ f.norm_coe_le_norm x)
      ((ContinuousMap.norm_le f (lp.norm_nonneg' y)).mpr fun x ↦
        lp.norm_apply_le_norm ENNReal.top_ne_zero y x)

theorem cubeContinuousToLInf_def (l : ℕ) (f : C(Cube01 l, ℝ)) :
    cubeContinuousToLInf l f =
      ⟨fun x ↦ f x, memℓp_infty ⟨‖f‖, fun _ ⟨x, hx⟩ ↦ hx ▸ f.norm_coe_le_norm x⟩⟩ := by rfl

@[simp, grind =]
theorem cubeContinuousToLInf_apply (l : ℕ) (f : C(Cube01 l, ℝ)) (x : Cube01 l) :
    cubeContinuousToLInf l f x = f x := by rfl

@[continuity, fun_prop]
theorem continuous_cubeContinuousToLInf (l : ℕ) :
    Continuous (cubeContinuousToLInf l) :=
  (cubeContinuousToLInf l).continuous

/-- Realize any uniformly bounded function `f : Cube01 l → ℝ` as an element of
`lp (fun _ : Cube01 l ↦ ℝ) ⊤`. -/
def cubeBoundedFunToLInf {l : ℕ} (f : Cube01 l → ℝ) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    lp (fun _ : Cube01 l ↦ ℝ) ⊤ :=
  ⟨f, memℓp_infty ⟨B, fun _ ⟨x, hx⟩ ↦ hx ▸ hB x⟩⟩

theorem cubeBoundedFunToLInf_def {l : ℕ} (f : Cube01 l → ℝ) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    cubeBoundedFunToLInf f hB = ⟨f, memℓp_infty ⟨B, fun _ ⟨x, hx⟩ ↦ hx ▸ hB x⟩⟩ := by rfl

@[simp, grind =]
theorem cubeBoundedFunToLInf_apply {l : ℕ} (f : Cube01 l → ℝ) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    (x : Cube01 l) :
    cubeBoundedFunToLInf f hB x = f x := by rfl

/-- Realize the multivariate empirical process `cubeEmpiricalProcess k Y J ω` (for uniformly bounded
centering `J`) as an element of `lp (fun _ : Cube01 l ↦ ℝ) ⊤`. -/
def cubeEmpiricalProcessLInf {l : ℕ} {Ω : Type*} (k : ℕ) (Y : ℕ → Ω → Cube01 l)
    (J : Cube01 l → ℝ) {B : ℝ} (hB : ∀ x, |J x| ≤ B) (ω : Ω) :
    lp (fun _ : Cube01 l ↦ ℝ) ⊤ :=
  cubeBoundedFunToLInf (B := √(k : ℝ) * (1 + B)) (cubeEmpiricalProcess k Y J ω) (fun x ↦ by
    rw [cubeEmpiricalProcess_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have h1 : |cubeEmpiricalCdf k Y ω x| ≤ 1 :=
      abs_le.mpr ⟨by linarith [cubeEmpiricalCdf_nonneg k Y ω x], cubeEmpiricalCdf_le_one k Y ω x⟩
    linarith [abs_sub (cubeEmpiricalCdf k Y ω x) (J x), hB x])

@[simp, grind =]
theorem cubeEmpiricalProcessLInf_apply {l : ℕ} {Ω : Type*} (k : ℕ) (Y : ℕ → Ω → Cube01 l)
    (J : Cube01 l → ℝ) {B : ℝ} (hB : ∀ x, |J x| ≤ B) (ω : Ω) (x : Cube01 l) :
    cubeEmpiricalProcessLInf k Y J hB ω x = cubeEmpiricalProcess k Y J ω x := by
  rw [cubeEmpiricalProcessLInf, cubeBoundedFunToLInf_apply]

/-- Outer expectation `E^*[h]` of a real-valued function `h : Ω → ℝ` with respect to `μ`: the
infimum of `∫ g dμ` over measurable `μ`-integrable majorants `g ≥ h`. -/
def outerExpectation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (h : Ω → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ g : Ω → ℝ, Measurable g ∧ Integrable g μ ∧ (∀ ω, h ω ≤ g ω) ∧
    r = ∫ ω, g ω ∂μ}

theorem outerExpectation_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (h : Ω → ℝ) :
    outerExpectation μ h = sInf {r : ℝ | ∃ g : Ω → ℝ, Measurable g ∧ Integrable g μ ∧
      (∀ ω, h ω ≤ g ω) ∧ r = ∫ ω, g ω ∂μ} := by rfl

/-- Inner expectation `E_*[h] := -E^*[-h]` of a real-valued function `h : Ω → ℝ`. -/
def innerExpectation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (h : Ω → ℝ) : ℝ :=
  -outerExpectation μ (fun ω ↦ -h ω)

theorem innerExpectation_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (h : Ω → ℝ) :
    innerExpectation μ h = -outerExpectation μ (fun ω ↦ -h ω) := by rfl

private lemma bddBelow_outerExpectationSet {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h g₀ : Ω → ℝ} (hg₀ : Integrable g₀ μ) (h_le : ∀ ω, g₀ ω ≤ h ω) :
    BddBelow {r : ℝ | ∃ g : Ω → ℝ, Measurable g ∧ Integrable g μ ∧
      (∀ ω, h ω ≤ g ω) ∧ r = ∫ ω, g ω ∂μ} :=
  ⟨∫ ω, g₀ ω ∂μ, fun _ ⟨_, _, hg_int, h_ge, hr⟩ ↦
    hr ▸ integral_mono hg₀ hg_int (fun ω ↦ (h_le ω).trans (h_ge ω))⟩

private lemma bddBelow_outerExpectationSet_of_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {h : Ω → ℝ} {B : ℝ} (hB : ∀ ω, |h ω| ≤ B) :
    BddBelow {r : ℝ | ∃ g : Ω → ℝ, Measurable g ∧ Integrable g μ ∧
      (∀ ω, h ω ≤ g ω) ∧ r = ∫ ω, g ω ∂μ} :=
  bddBelow_outerExpectationSet (integrable_const (-B)) fun ω ↦ (abs_le.mp (hB ω)).1

private lemma nonempty_outerExpectationSet_of_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {h : Ω → ℝ} {B : ℝ} (hB : ∀ ω, |h ω| ≤ B) :
    {r : ℝ | ∃ g : Ω → ℝ, Measurable g ∧ Integrable g μ ∧
      (∀ ω, h ω ≤ g ω) ∧ r = ∫ ω, g ω ∂μ}.Nonempty :=
  ⟨∫ _ : Ω, B ∂μ, fun _ ↦ B, measurable_const, integrable_const B,
    fun ω ↦ (abs_le.mp (hB ω)).2, rfl⟩

/-- `outerExpectation μ h` is bounded above by `∫ g dμ` for every measurable integrable majorant
`g ≥ h`, provided `h` is bounded uniformly in absolute value. -/
theorem outerExpectation_le_integral_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {h : Ω → ℝ} {B : ℝ} (hB : ∀ ω, |h ω| ≤ B) {g : Ω → ℝ}
    (hg_meas : Measurable g) (hg_int : Integrable g μ) (h_le : ∀ ω, h ω ≤ g ω) :
    outerExpectation μ h ≤ ∫ ω, g ω ∂μ :=
  csInf_le (bddBelow_outerExpectationSet_of_abs_le hB) ⟨g, hg_meas, hg_int, h_le, rfl⟩

/-- Lower bound for `outerExpectation μ h` from a uniform lower bound over all measurable
integrable majorants `g ≥ h`. -/
theorem le_outerExpectation_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {h : Ω → ℝ} {B c : ℝ} (hB : ∀ ω, |h ω| ≤ B)
    (hle : ∀ g : Ω → ℝ, Measurable g → Integrable g μ → (∀ ω, h ω ≤ g ω) →
      c ≤ ∫ ω, g ω ∂μ) : c ≤ outerExpectation μ h :=
  le_csInf (nonempty_outerExpectationSet_of_abs_le hB) fun _ ⟨g, hgm, hgi, hlg, hr⟩ ↦
    hr ▸ hle g hgm hgi hlg

/-- `innerExpectation μ h` is bounded below by `∫ g dμ` for every measurable integrable minorant
`g ≤ h`. -/
theorem integral_le_innerExpectation_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {h : Ω → ℝ} {B : ℝ} (hB : ∀ ω, |h ω| ≤ B) {g : Ω → ℝ}
    (hg_meas : Measurable g) (hg_int : Integrable g μ) (h_ge : ∀ ω, g ω ≤ h ω) :
    ∫ ω, g ω ∂μ ≤ innerExpectation μ h := by
  have hB' : ∀ ω, |-h ω| ≤ B := fun ω ↦ by simpa [abs_neg] using hB ω
  have hle := (outerExpectation_le_integral_of_abs_le hB' hg_meas.neg hg_int.neg
    fun ω ↦ neg_le_neg (h_ge ω)).trans_eq (integral_neg g)
  rw [innerExpectation_def]; linarith

/-- Lower bound / upper bound pair: `innerExpectation μ h ≤ outerExpectation μ h` for bounded `h`.
-/
theorem innerExpectation_le_outerExpectation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {h : Ω → ℝ} {B : ℝ} (hB : ∀ ω, |h ω| ≤ B) :
    innerExpectation μ h ≤ outerExpectation μ h := by
  rw [innerExpectation_def]
  have hB' : ∀ ω, |-h ω| ≤ B := fun ω ↦ by simpa [abs_neg] using hB ω
  refine le_outerExpectation_of_abs_le hB fun g hgm hgi hlg ↦ ?_
  have hle := le_outerExpectation_of_abs_le hB' (c := -∫ ω, g ω ∂μ) fun g₂ _ hgi₂ hlg₂ ↦ by
    have hsum : 0 ≤ ∫ ω, g ω ∂μ + ∫ ω, g₂ ω ∂μ := by
      rw [← integral_add hgi hgi₂]
      exact integral_nonneg fun ω ↦ by change 0 ≤ g ω + g₂ ω; linarith [hlg ω, hlg₂ ω]
    linarith
  linarith

/-- For a measurable integrable function `h`, `outerExpectation μ h = ∫ ω, h ω ∂μ`. -/
theorem outerExpectation_eq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h : Ω → ℝ} (hm : Measurable h) (hint : Integrable h μ) :
    outerExpectation μ h = ∫ ω, h ω ∂μ :=
  le_antisymm
    (csInf_le (bddBelow_outerExpectationSet hint fun _ ↦ le_rfl) ⟨h, hm, hint, fun _ ↦ le_rfl, rfl⟩)
    (le_csInf ⟨∫ ω, h ω ∂μ, h, hm, hint, fun _ ↦ le_rfl, rfl⟩
      fun _ ⟨_, _, hgi, hlg, hr⟩ ↦ hr ▸ integral_mono hint hgi hlg)

/-- For a measurable integrable function `h`, `innerExpectation μ h = ∫ ω, h ω ∂μ`. -/
theorem innerExpectation_eq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h : Ω → ℝ} (hm : Measurable h) (hint : Integrable h μ) :
    innerExpectation μ h = ∫ ω, h ω ∂μ := by
  rw [innerExpectation_def, show (fun ω ↦ -h ω) = -h from rfl,
    outerExpectation_eq_integral hm.neg hint.neg]
  simp only [Pi.neg_apply, integral_neg, neg_neg]

/-- **Product Fubini invariance of `outerExpectation`**: under probability measures `μ` and `ν`,
`outerExpectation (μ.prod ν) (h ∘ Prod.fst) = outerExpectation μ h` for every bounded function
`h : Ω → ℝ`. -/
theorem outerExpectation_prod_fst {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (μ : Measure Ω) (ν : Measure Θ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h : Ω → ℝ} {B : ℝ} (hB : ∀ ω, |h ω| ≤ B) :
    outerExpectation (μ.prod ν) (h ∘ Prod.fst) = outerExpectation μ h := by
  classical
  have hB_prod : ∀ p : Ω × Θ, |(h ∘ Prod.fst) p| ≤ B := fun p ↦ hB p.1
  refine le_antisymm ?_ ?_
  · refine le_outerExpectation_of_abs_le hB fun g hgm hgi hlg ↦ ?_
    have hcomp : outerExpectation (μ.prod ν) (h ∘ Prod.fst) ≤ ∫ p : Ω × Θ, g p.1 ∂(μ.prod ν) :=
      outerExpectation_le_integral_of_abs_le hB_prod (hgm.comp measurable_fst) (hgi.comp_fst ν)
        fun p ↦ hlg p.1
    rw [integral_prod (fun p : Ω × Θ ↦ g p.1) (hgi.comp_fst ν)] at hcomp
    simpa only [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_mul] using hcomp
  · refine le_outerExpectation_of_abs_le hB_prod fun G hGm hGi hlG ↦ ?_
    have hae_int : ∀ᵐ ω ∂μ, Integrable (fun θ ↦ G (ω, θ)) ν :=
      (integrable_prod_iff hGi.aestronglyMeasurable).mp hGi |>.1
    have hnull : μ {ω | Integrable (fun θ ↦ G (ω, θ)) ν}ᶜ = 0 := ae_iff.mp hae_int
    obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull
    let g₀ (ω : Ω) : ℝ := ∫ θ, G (ω, θ) ∂ν
    let g (ω : Ω) : ℝ := if ω ∈ N then B else g₀ ω
    have hg₀_meas : Measurable g₀ :=
      (StronglyMeasurable.integral_prod_right' hGm.stronglyMeasurable).measurable
    have hg_meas : Measurable g := measurable_const.ite hN_meas hg₀_meas
    have hg_ae : g =ᵐ[μ] g₀ := by
      have hN_ae : ∀ᵐ ω ∂μ, ω ∉ N := ae_iff.mpr (by simpa using hN_zero)
      filter_upwards [hN_ae] with ω hω
      exact ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hω
    have hg₀_int : Integrable g₀ μ := hGi.integral_prod_left
    have hg_int : Integrable g μ := hg₀_int.congr hg_ae.symm
    have h_le_g (ω : Ω) : h ω ≤ g ω := by
      by_cases hω : ω ∈ N
      · change h ω ≤ if ω ∈ N then B else g₀ ω
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hω hnot]
        exact (abs_le.mp (hB ω)).2
      · have hint_ω : Integrable (fun θ ↦ G (ω, θ)) ν := by
          by_contra hnot
          exact hω (hN_sub hnot)
        change h ω ≤ if ω ∈ N then B else g₀ ω
        rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hω]
        have hconst : h ω = ∫ _ : Θ, h ω ∂ν := by
          simp only [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
            one_mul]
        rw [hconst]
        exact integral_mono (integrable_const (h ω)) hint_ω fun θ ↦ hlG (ω, θ)
    calc outerExpectation μ h ≤ ∫ ω, g ω ∂μ :=
          outerExpectation_le_integral_of_abs_le hB hg_meas hg_int h_le_g
      _ = ∫ ω, g₀ ω ∂μ := integral_congr_ae hg_ae
      _ = ∫ p, G p ∂(μ.prod ν) := (integral_prod G hGi).symm

/-- **Product Fubini invariance of `innerExpectation`**: under probability measures `μ` and `ν`,
`innerExpectation (μ.prod ν) (h ∘ Prod.fst) = innerExpectation μ h` for every bounded function
`h : Ω → ℝ`. -/
theorem innerExpectation_prod_fst {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (μ : Measure Ω) (ν : Measure Θ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h : Ω → ℝ} {B : ℝ} (hB : ∀ ω, |h ω| ≤ B) :
    innerExpectation (μ.prod ν) (h ∘ Prod.fst) = innerExpectation μ h := by
  have hB' : ∀ ω, |-h ω| ≤ B := fun ω ↦ by simpa [abs_neg] using hB ω
  simpa only [innerExpectation_def, Function.comp_def] using
    congrArg Neg.neg (outerExpectation_prod_fst μ ν hB')

end LInfAndOuterExpectation

/-! ### 4. Hoffmann–Jørgensen Weak Convergence in `ℓ^∞(Cube01 l)` -/

section WeakConvergenceLInf

/-- **Hoffmann–Jørgensen outer/inner expectation weak convergence in `ℓ^∞(Cube01 l)`**:
for every `F : lp (fun _ : Cube01 l ↦ ℝ) ⊤ →ᵇ ℝ`, both `E^*[F (G n)]` and `E_*[F (G n)]`
converge to `∫ f, F (cubeContinuousToLInf l f) ∂W`. -/
def TendstoWeaklyLInf {l : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (G : (n : ℕ) → Ω n → lp (fun _ : Cube01 l ↦ ℝ) ⊤)
    (P : (n : ℕ) → Measure (Ω n))
    (W : ProbabilityMeasure C(Cube01 l, ℝ)) : Prop :=
  ∀ F : lp (fun _ : Cube01 l ↦ ℝ) ⊤ →ᵇ ℝ,
    Tendsto (fun n ↦ outerExpectation (P n) (fun ω ↦ F (G n ω))) atTop
      (𝓝 (∫ f : C(Cube01 l, ℝ), F (cubeContinuousToLInf l f) ∂(W : Measure C(Cube01 l, ℝ)))) ∧
    Tendsto (fun n ↦ innerExpectation (P n) (fun ω ↦ F (G n ω))) atTop
      (𝓝 (∫ f : C(Cube01 l, ℝ), F (cubeContinuousToLInf l f) ∂(W : Measure C(Cube01 l, ℝ))))

theorem tendstoWeaklyLInf_def {l : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (G : (n : ℕ) → Ω n → lp (fun _ : Cube01 l ↦ ℝ) ⊤)
    (P : (n : ℕ) → Measure (Ω n))
    (W : ProbabilityMeasure C(Cube01 l, ℝ)) :
    TendstoWeaklyLInf G P W =
      (∀ F : lp (fun _ : Cube01 l ↦ ℝ) ⊤ →ᵇ ℝ,
        Tendsto (fun n ↦ outerExpectation (P n) (fun ω ↦ F (G n ω))) atTop
          (𝓝 (∫ f : C(Cube01 l, ℝ),
            F (cubeContinuousToLInf l f) ∂(W : Measure C(Cube01 l, ℝ)))) ∧
        Tendsto (fun n ↦ innerExpectation (P n) (fun ω ↦ F (G n ω))) atTop
          (𝓝 (∫ f : C(Cube01 l, ℝ),
            F (cubeContinuousToLInf l f) ∂(W : Measure C(Cube01 l, ℝ))))) := by rfl

/-- **Continuous mapping theorem for Hoffmann–Jørgensen weak convergence**: if `G n →ʷ W` in
`ℓ^∞(Cube01 l)` and `Φ : lp (fun _ : Cube01 l ↦ ℝ) ⊤ → D` is continuous with `Φ ∘ G n`
measurable, then `Φ ∘ G n` converges in distribution to `Φ ∘ cubeContinuousToLInf l` under `W`. -/
theorem TendstoWeaklyLInf.continuous_comp {l : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {G : (n : ℕ) → Ω n → lp (fun _ : Cube01 l ↦ ℝ) ⊤} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {W : ProbabilityMeasure C(Cube01 l, ℝ)}
    (hG : TendstoWeaklyLInf G P W) {D : Type*} [TopologicalSpace D] [MeasurableSpace D]
    [BorelSpace D] {Φ : lp (fun _ : Cube01 l ↦ ℝ) ⊤ → D} (hΦ : Continuous Φ)
    (hmeas : ∀ n, Measurable (fun ω ↦ Φ (G n ω))) :
    TendstoInDistribution (fun n ω ↦ Φ (G n ω)) atTop (Φ ∘ cubeContinuousToLInf l) P
      (W : Measure C(Cube01 l, ℝ)) := by
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ (hmeas n).aemeasurable)
    (hΦ.comp (continuous_cubeContinuousToLInf l)).measurable.aemeasurable).mpr fun g ↦ ?_
  let F : lp (fun _ : Cube01 l ↦ ℝ) ⊤ →ᵇ ℝ := g.compContinuous ⟨Φ, hΦ⟩
  have hF_lim := (hG F).1
  refine hF_lim.congr fun n ↦ ?_
  have hm_g : Measurable (fun ω ↦ F (G n ω)) := g.continuous.measurable.comp (hmeas n)
  have hint_g : Integrable (fun ω ↦ F (G n ω)) (P n) :=
    Integrable.of_mem_Icc (-‖g‖) ‖g‖ hm_g.aemeasurable <|
      Eventually.of_forall fun ω ↦ abs_le.mp (g.norm_coe_le_norm (Φ (G n ω)))
  exact outerExpectation_eq_integral hm_g hint_g

private lemma exists_delta_uniform_on_compact {l : ℕ} (F : lp (fun _ : Cube01 l ↦ ℝ) ⊤ →ᵇ ℝ)
    {K : Set (lp (fun _ : Cube01 l ↦ ℝ) ⊤)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ K, ∀ z : lp (fun _ : Cube01 l ↦ ℝ) ⊤,
      dist y z < δ → |F y - F z| ≤ ε := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ h ↦ h.elim⟩
  · let r (y : lp (fun _ : Cube01 l ↦ ℝ) ⊤) : ℝ :=
      Classical.choose ((Metric.continuous_iff.mp F.continuous) y (ε / 2) (half_pos hε))
    have hr_pos (y : _) : 0 < r y := (Classical.choose_spec
      ((Metric.continuous_iff.mp F.continuous) y (ε / 2) (half_pos hε))).1
    have hr_ball (y z : _) (hz : dist z y < r y) : |F z - F y| < ε / 2 :=
      (Classical.choose_spec
        ((Metric.continuous_iff.mp F.continuous) y (ε / 2) (half_pos hε))).2 z hz
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun y ↦ Metric.ball y (r y / 2))
      (fun _ ↦ Metric.isOpen_ball)
      (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self (half_pos (hr_pos y))⟩)
    have hs_ne : s.Nonempty := by
      rcases s.eq_empty_or_nonempty with rfl | hne
      · obtain ⟨y, hy⟩ := hKne
        have hmem := hs hy; simp at hmem
      · exact hne
    obtain ⟨y₀, _, hmin⟩ := Finset.exists_min_image s (fun y ↦ r y / 2) hs_ne
    refine ⟨r y₀ / 2, half_pos (hr_pos y₀), fun y hy z hyz ↦ ?_⟩
    obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.mp (hs hy)
    have hdyc : dist y c < r c :=
      (Metric.mem_ball.mp hyc).trans (half_lt_self (hr_pos c))
    have hdzc : dist z c < r c :=
      (dist_triangle z y c).trans_lt
        (by linarith [hmin c hc, dist_comm y z, Metric.mem_ball.mp hyc])
    have h1 : |F y - F c| < ε / 2 := hr_ball c y hdyc
    have h2 : |F z - F c| < ε / 2 := hr_ball c z hdzc
    have htri : |F y - F z| ≤ |F y - F c| + |F z - F c| := by
      simpa [Real.dist_eq, dist_comm] using dist_triangle (F y) (F c) (F z)
    linarith

private lemma coupled_approx_step {l : ℕ} {Γ : Type*} [MeasurableSpace Γ] (μ : Measure Γ)
    [IsProbabilityMeasure μ] (F : lp (fun _ : Cube01 l ↦ ℝ) ⊤ →ᵇ ℝ)
    (G : Γ → lp (fun _ : Cube01 l ↦ ℝ) ⊤) (W_hat : Γ → C(Cube01 l, ℝ)) (hW_meas : Measurable W_hat)
    {K : Set C(Cube01 l, ℝ)} (hK_meas : MeasurableSet Kᶜ) {E : Set Γ} (hE_meas : MeasurableSet E)
    {ε δ η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hK_real : μ.real (W_hat ⁻¹' Kᶜ) ≤ η) (hE_real : μ.real E < η)
    (hδ_unif : ∀ y ∈ cubeContinuousToLInf l '' K, ∀ z : lp (fun _ : Cube01 l ↦ ℝ) ⊤,
      dist y z < δ → |F y - F z| ≤ ε / 4)
    (hE_cov : ∀ p, δ ≤ dist (G p) (cubeContinuousToLInf l (W_hat p)) → p ∈ E)
    (h4M : 2 * η * (2 * ‖F‖ + 1) = ε / 2) :
    outerExpectation μ (fun p ↦ F (G p)) ≤
      ∫ p, F (cubeContinuousToLInf l (W_hat p)) ∂μ + ε * 3 / 4 ∧
    ∫ p, F (cubeContinuousToLInf l (W_hat p)) ∂μ - ε * 3 / 4 ≤
      innerExpectation μ (fun p ↦ F (G p)) := by
  classical
  let M : ℝ := 2 * ‖F‖ + 1
  let Bad : Set Γ := (W_hat ⁻¹' Kᶜ) ∪ E
  have hBad_meas : MeasurableSet Bad := (hK_meas.preimage hW_meas).union hE_meas
  have hBad_real : μ.real Bad ≤ 2 * η :=
    (measureReal_union_le (μ := μ) (W_hat ⁻¹' Kᶜ) E).trans (by linarith)
  let err (p : Γ) : ℝ := if p ∈ Bad then M else ε / 4
  have herr_meas : Measurable err := measurable_const.ite hBad_meas measurable_const
  have herr_int : Integrable err μ :=
    Integrable.of_mem_Icc 0 (max M (ε / 4)) herr_meas.aemeasurable <|
      Eventually.of_forall fun p ↦ by
        by_cases hp : p ∈ Bad
        · change (if p ∈ Bad then M else ε / 4) ∈ Set.Icc 0 (max M (ε / 4))
          rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hp hnot]
          exact ⟨by positivity, le_max_left _ _⟩
        · change (if p ∈ Bad then M else ε / 4) ∈ Set.Icc 0 (max M (ε / 4))
          rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hp]
          exact ⟨by positivity, le_max_right _ _⟩
  have hFC_meas : Measurable (fun p ↦ F (cubeContinuousToLInf l (W_hat p))) :=
    (F.continuous.comp (continuous_cubeContinuousToLInf l)).measurable.comp hW_meas
  have hFC_int : Integrable (fun p ↦ F (cubeContinuousToLInf l (W_hat p))) μ :=
    Integrable.of_mem_Icc (-‖F‖) ‖F‖ hFC_meas.aemeasurable <|
      Eventually.of_forall fun p ↦ abs_le.mp (F.norm_coe_le_norm _)
  have herr_bound : ∫ p, err p ∂μ ≤ ε * 3 / 4 := by
    have heq : err = fun p ↦ (ε / 4) + Bad.indicator (fun _ ↦ M - ε / 4) p := by
      ext p
      by_cases hp : p ∈ Bad
      · simp [err, hp]
      · simp [err, hp]
    rw [heq, integral_add (integrable_const _) (IntegrableOn.integrable_indicator
        ((integrable_const _).integrableOn) hBad_meas),
      integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
      integral_indicator hBad_meas, setIntegral_const, smul_eq_mul]
    have hle_ind : μ.real Bad * (M - ε / 4) ≤ (2 * η) * M := by
      by_cases hsign : 0 ≤ M - ε / 4
      · exact mul_le_mul hBad_real (by linarith) hsign (by positivity)
      · have : μ.real Bad * (M - ε / 4) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg (le_of_not_ge hsign)
        exact this.trans (by positivity)
    have hM_eq : (2 * η) * M = ε / 2 := h4M
    linarith
  have hp_abs (p : Γ) : |F (G p) - F (cubeContinuousToLInf l (W_hat p))| ≤ err p := by
    by_cases hp : p ∈ Bad
    · change |F (G p) - F (cubeContinuousToLInf l (W_hat p))| ≤ if p ∈ Bad then M else ε / 4
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hp hnot]
      have h1 := abs_sub (F (G p)) (F (cubeContinuousToLInf l (W_hat p)))
      have h2 : |F (G p)| ≤ ‖F‖ := F.norm_coe_le_norm (G p)
      have h3 : |F (cubeContinuousToLInf l (W_hat p))| ≤ ‖F‖ :=
        F.norm_coe_le_norm (cubeContinuousToLInf l (W_hat p))
      dsimp only [M]
      linarith
    · change |F (G p) - F (cubeContinuousToLInf l (W_hat p))| ≤ if p ∈ Bad then M else ε / 4
      rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hp]
      have hpK : W_hat p ∈ K := by
        by_contra hnot
        exact hp (Or.inl hnot)
      have hpE : dist (cubeContinuousToLInf l (W_hat p)) (G p) < δ := by
        rw [dist_comm]
        by_contra hnot
        exact hp (Or.inr (hE_cov p (not_lt.mp hnot)))
      simpa [abs_sub_comm] using
        hδ_unif (cubeContinuousToLInf l (W_hat p)) ⟨W_hat p, hpK, rfl⟩ (G p) hpE
  have hB (p : Γ) : |F (G p)| ≤ ‖F‖ := F.norm_coe_le_norm (G p)
  constructor
  · have hup : outerExpectation μ (fun p ↦ F (G p)) ≤
        ∫ p, F (cubeContinuousToLInf l (W_hat p)) ∂μ + ∫ p, err p ∂μ := by
      rw [← integral_add hFC_int herr_int]
      refine outerExpectation_le_integral_of_abs_le hB (hFC_meas.add herr_meas)
        (hFC_int.add herr_int) fun p ↦ ?_
      linarith [(abs_le.mp (hp_abs p)).2]
    linarith
  · have hlo : ∫ p, F (cubeContinuousToLInf l (W_hat p)) ∂μ - ∫ p, err p ∂μ ≤
        innerExpectation μ (fun p ↦ F (G p)) := by
      rw [← integral_sub hFC_int herr_int]
      refine integral_le_innerExpectation_of_abs_le hB (hFC_meas.sub herr_meas)
        (hFC_int.sub herr_int) fun p ↦ ?_
      linarith [(abs_le.mp (hp_abs p)).1]
    linarith

private lemma coupled_approx_hdiff {l : ℕ} {Ω Θ : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Θ n)]
    {G : (n : ℕ) → Ω n → lp (fun _ : Cube01 l ↦ ℝ) ⊤}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Q : (n : ℕ) → Measure (Θ n)} [∀ n, IsProbabilityMeasure (Q n)]
    {W_hat : (n : ℕ) → Ω n × Θ n → C(Cube01 l, ℝ)}
    (hW_meas : ∀ n, Measurable (W_hat n))
    (F : lp (fun _ : Cube01 l ↦ ℝ) ⊤ →ᵇ ℝ) (I_lim : ℝ)
    (hFC_lim : Tendsto (fun n ↦ ∫ p, F (cubeContinuousToLInf l (W_hat n p))
      ∂((P n).prod (Q n))) atTop (𝓝 I_lim))
    (hTight : IsTightMeasureSet (Set.range fun n ↦ ((P n).prod (Q n)).map (W_hat n)))
    (hclose : ∀ δ : ℝ, 0 < δ → ∃ E : (n : ℕ) → Set (Ω n × Θ n),
      (∀ n, MeasurableSet (E n)) ∧
      (∀ n p, δ ≤ dist (G n p.1) (cubeContinuousToLInf l (W_hat n p)) → p ∈ E n) ∧
      Tendsto (fun n ↦ ((P n).prod (Q n)).real (E n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      outerExpectation (P n) (fun ω ↦ F (G n ω)) ≤ I_lim + ε ∧
      I_lim - ε ≤ innerExpectation (P n) (fun ω ↦ F (G n ω)) := by
  let M : ℝ := 2 * ‖F‖ + 1
  have hM : 0 < M := by positivity
  let η : ℝ := ε / (4 * M)
  have hη : 0 < η := by positivity
  obtain ⟨K, hK_comp, hK_meas⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight (ENNReal.ofReal η)
      (ENNReal.ofReal_pos.mpr hη)
  obtain ⟨δ, hδ, hδ_unif⟩ := exists_delta_uniform_on_compact F
    (hK_comp.image (continuous_cubeContinuousToLInf l)) (ε := ε / 4) (by positivity)
  obtain ⟨E, hE_meas, hE_cov, hE_tend⟩ := hclose δ hδ
  have hlim_ev := Metric.tendsto_nhds.mp hFC_lim (ε / 4) (by positivity)
  have hE_ev := Metric.tendsto_nhds.mp hE_tend η hη
  filter_upwards [hlim_ev, hE_ev] with n hn_lim hn_E
  have hK_real : ((P n).prod (Q n)).real (W_hat n ⁻¹' Kᶜ) ≤ η := by
    rw [← map_measureReal_apply (hW_meas n) hK_comp.isClosed.isOpen_compl.measurableSet,
      measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hη.le (hK_meas _ ⟨n, rfl⟩)
  have hE_real : ((P n).prod (Q n)).real (E n) < η := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hn_E
  have h4M : 2 * η * M = ε / 2 := by dsimp [η]; field_simp [hM.ne']; ring
  obtain ⟨hup, hlo⟩ := coupled_approx_step ((P n).prod (Q n)) F (fun p ↦ G n p.1) (W_hat n)
    (hW_meas n) hK_comp.isClosed.isOpen_compl.measurableSet (hE_meas n) hε hη hK_real hE_real
    hδ_unif (hE_cov n) h4M
  have hB : ∀ ω, |F (G n ω)| ≤ ‖F‖ := fun ω ↦ F.norm_coe_le_norm (G n ω)
  have h_out : outerExpectation ((P n).prod (Q n)) (fun p ↦ F (G n p.1)) =
      outerExpectation (P n) (fun ω ↦ F (G n ω)) := by
    simpa [Function.comp_def] using outerExpectation_prod_fst (P n) (Q n) hB
  have h_in : innerExpectation ((P n).prod (Q n)) (fun p ↦ F (G n p.1)) =
      innerExpectation (P n) (fun ω ↦ F (G n ω)) := by
    simpa [Function.comp_def] using innerExpectation_prod_fst (P n) (Q n) hB
  rw [h_out] at hup; rw [h_in] at hlo
  have hn_abs : |∫ p, F (cubeContinuousToLInf l (W_hat n p)) ∂((P n).prod (Q n)) -
      I_lim| < ε / 4 := by
    simpa [Real.dist_eq] using hn_lim
  have hn_abs' := abs_lt.mp hn_abs
  exact ⟨by linarith only [hup, hn_abs'.2], by linarith only [hlo, hn_abs'.1]⟩

private lemma coupled_approx_fc_lim {l : ℕ} {Γ : ℕ → Type*} [∀ n, MeasurableSpace (Γ n)]
    {μ : (n : ℕ) → Measure (Γ n)} [∀ n, IsProbabilityMeasure (μ n)]
    {W_hat : (n : ℕ) → Γ n → C(Cube01 l, ℝ)}
    (hW_meas : ∀ n, Measurable (W_hat n)) {W : ProbabilityMeasure C(Cube01 l, ℝ)}
    (hW_dist : TendstoInDistribution W_hat atTop id μ (W : Measure C(Cube01 l, ℝ)))
    (F : lp (fun _ : Cube01 l ↦ ℝ) ⊤ →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ p, F (cubeContinuousToLInf l (W_hat n p)) ∂(μ n)) atTop
      (𝓝 (∫ f : C(Cube01 l, ℝ), F (cubeContinuousToLInf l f)
        ∂(W : Measure C(Cube01 l, ℝ)))) := by
  let g : C(Cube01 l, ℝ) →ᵇ ℝ :=
    F.compContinuous ⟨cubeContinuousToLInf l, continuous_cubeContinuousToLInf l⟩
  have h0 := ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ (hW_meas n).aemeasurable) aemeasurable_id).mp hW_dist) g
  have heq₁ (n : ℕ) : (∫ p, g (W_hat n p) ∂(μ n)) =
      ∫ p, F (cubeContinuousToLInf l (W_hat n p)) ∂(μ n) :=
    integral_congr_ae (Eventually.of_forall fun p ↦
      BoundedContinuousFunction.compContinuous_apply F
        ⟨cubeContinuousToLInf l, continuous_cubeContinuousToLInf l⟩ (W_hat n p))
  have heq₂ : (∫ f : C(Cube01 l, ℝ), g (id f) ∂(W : Measure C(Cube01 l, ℝ))) =
      ∫ f : C(Cube01 l, ℝ), F (cubeContinuousToLInf l f) ∂(W : Measure C(Cube01 l, ℝ)) :=
    integral_congr_ae (Eventually.of_forall fun f ↦
      BoundedContinuousFunction.compContinuous_apply F
        ⟨cubeContinuousToLInf l, continuous_cubeContinuousToLInf l⟩ f)
  rw [heq₂] at h0
  exact h0.congr heq₁

/-- **Coupling transfer theorem**: if `W_hat n` on `(P n).prod (Q n)` converges in distribution
to `W : ProbabilityMeasure C(Cube01 l, ℝ)` while uniformly approximating `G n ∘ Prod.fst` inside
`lp (fun _ : Cube01 l ↦ ℝ) ⊤` via measurable sets `E δ n` of vanishing probability, then
`TendstoWeaklyLInf G P W`. -/
theorem tendstoWeaklyLInf_of_coupled_continuous_approx {l : ℕ} {Ω Θ : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Θ n)]
    {G : (n : ℕ) → Ω n → lp (fun _ : Cube01 l ↦ ℝ) ⊤}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Q : (n : ℕ) → Measure (Θ n)} [∀ n, IsProbabilityMeasure (Q n)]
    {W_hat : (n : ℕ) → Ω n × Θ n → C(Cube01 l, ℝ)}
    (hW_meas : ∀ n, Measurable (W_hat n))
    {W : ProbabilityMeasure C(Cube01 l, ℝ)}
    (hW_dist : TendstoInDistribution W_hat atTop id (fun n ↦ (P n).prod (Q n))
      (W : Measure C(Cube01 l, ℝ)))
    (hclose : ∀ δ : ℝ, 0 < δ → ∃ E : (n : ℕ) → Set (Ω n × Θ n),
      (∀ n, MeasurableSet (E n)) ∧
      (∀ n p, δ ≤ dist (G n p.1) (cubeContinuousToLInf l (W_hat n p)) → p ∈ E n) ∧
      Tendsto (fun n ↦ ((P n).prod (Q n)).real (E n)) atTop (𝓝 0)) :
    TendstoWeaklyLInf G P W := by
  intro F
  let I_lim : ℝ := ∫ f : C(Cube01 l, ℝ), F (cubeContinuousToLInf l f)
    ∂(W : Measure C(Cube01 l, ℝ))
  have hFC_lim : Tendsto (fun n ↦ ∫ p, F (cubeContinuousToLInf l (W_hat n p))
      ∂((P n).prod (Q n))) atTop (𝓝 I_lim) :=
    coupled_approx_fc_lim hW_meas hW_dist F
  have hTight : IsTightMeasureSet (Set.range fun n ↦ ((P n).prod (Q n)).map (W_hat n)) :=
    (tendstoInDistribution_continuousMap_iff_isTightMeasureSet_and_forall_finset.mp hW_dist).1
  have hB (n : ℕ) (ω : Ω n) : |F (G n ω)| ≤ ‖F‖ := F.norm_coe_le_norm (G n ω)
  have h_ev (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      dist (outerExpectation (P n) (fun ω ↦ F (G n ω))) I_lim < ε ∧
      dist (innerExpectation (P n) (fun ω ↦ F (G n ω))) I_lim < ε := by
    filter_upwards [coupled_approx_hdiff hW_meas F I_lim hFC_lim hTight hclose (half_pos hε)]
      with n ⟨hu, hl⟩
    have hle := innerExpectation_le_outerExpectation (μ := P n) (hB n)
    rw [Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    exact ⟨⟨by linarith only [hl, hle, hε], by linarith only [hu, hε]⟩,
      ⟨by linarith only [hl, hε], by linarith only [hu, hle, hε]⟩⟩
  exact ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ (h_ev ε hε).mono fun _ h ↦ h.1,
    Metric.tendsto_nhds.mpr fun ε hε ↦ (h_ev ε hε).mono fun _ h ↦ h.2⟩

/-- **Hoffmann–Jørgensen Slutsky perturbation in `ℓ^∞(Cube01 l)`**: if `G n →ʷ W` and
`dist (G' n ω) (G n ω) ≤ r n ω` for measurable `r n` with `(P n).real {ω | ε ≤ r n ω} → 0` for
every `ε > 0`, then `G' n →ʷ W`. -/
theorem TendstoWeaklyLInf.of_dist_le_measurable {l : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)]
    {G G' : (n : ℕ) → Ω n → lp (fun _ : Cube01 l ↦ ℝ) ⊤}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {W : ProbabilityMeasure C(Cube01 l, ℝ)} (hG : TendstoWeaklyLInf G P W)
    {r : (n : ℕ) → Ω n → ℝ} (hr_meas : ∀ n, Measurable (r n))
    (hdist : ∀ n ω, dist (G' n ω) (G n ω) ≤ r n ω)
    (hr_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ r n ω}) atTop (𝓝 0)) :
    TendstoWeaklyLInf G' P W := by
  intro F
  let I_lim : ℝ := ∫ f : C(Cube01 l, ℝ), F (cubeContinuousToLInf l f)
    ∂(W : Measure C(Cube01 l, ℝ))
  have hB' (n : ℕ) (ω : Ω n) : |F (G' n ω)| ≤ ‖F‖ := F.norm_coe_le_norm (G' n ω)
  have hB (n : ℕ) (ω : Ω n) : |F (G n ω)| ≤ ‖F‖ := F.norm_coe_le_norm (G n ω)
  have hdiff : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      outerExpectation (P n) (fun ω ↦ F (G' n ω)) ≤ I_lim + ε ∧
      I_lim - ε ≤ innerExpectation (P n) (fun ω ↦ F (G' n ω)) := by
    intro ε hε
    let M : ℝ := 2 * ‖F‖ + 1
    have hM : 0 < M := by positivity
    let η : ℝ := min (ε / (12 * M)) (1 / 2)
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    have hW_tight : IsTightMeasureSet {(W : Measure C(Cube01 l, ℝ))} := isTightMeasureSet_singleton
    obtain ⟨KC, hKC_comp, hKC_meas⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hW_tight (ENNReal.ofReal η)
        (ENNReal.ofReal_pos.mpr hη)
    have hKC_ne : KC.Nonempty := by
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty.mp h_empty, Set.compl_empty] at hKC_meas
      have h1 : (W : Measure C(Cube01 l, ℝ)) Set.univ ≤ ENNReal.ofReal η := hKC_meas _ rfl
      rw [measure_univ] at h1
      have h2 : (1 : ℝ) ≤ η := by simpa using ENNReal.toReal_le_of_le_ofReal hη.le h1
      linarith [min_le_right (ε / (12 * M)) (1 / 2)]
    let K : Set (lp (fun _ : Cube01 l ↦ ℝ) ⊤) := cubeContinuousToLInf l '' KC
    have hK_comp : IsCompact K := hKC_comp.image (continuous_cubeContinuousToLInf l)
    have hK_ne : K.Nonempty := hKC_ne.image _
    obtain ⟨δ, hδ, hδ_unif⟩ :=
      exists_delta_uniform_on_compact F hK_comp (ε := ε / 6) (by positivity)
    let χ_fun (z : lp (fun _ : Cube01 l ↦ ℝ) ⊤) : ℝ := max 0 (1 - Metric.infDist z K / (δ / 2))
    have hχ_cont : Continuous χ_fun :=
      continuous_const.max (continuous_const.sub ((Metric.continuous_infDist_pt K).div_const _))
    have hχ_bdd (z : _) : ‖χ_fun z‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
      exact max_le zero_le_one (sub_le_self 1 (div_nonneg Metric.infDist_nonneg (by positivity)))
    let φ : lp (fun _ : Cube01 l ↦ ℝ) ⊤ →ᵇ ℝ :=
      { toContinuousMap := ⟨fun z ↦ 1 - χ_fun z, continuous_const.sub hχ_cont⟩
        map_bounded' := ⟨2, fun x y ↦ by
          change dist (1 - χ_fun x) (1 - χ_fun y) ≤ 2
          rw [Real.dist_eq, show (1 - χ_fun x) - (1 - χ_fun y) = χ_fun y - χ_fun x by ring]
          have hx : |χ_fun x| ≤ 1 := by simpa [Real.norm_eq_abs] using hχ_bdd x
          have hy : |χ_fun y| ≤ 1 := by simpa [Real.norm_eq_abs] using hχ_bdd y
          exact (abs_sub _ _).trans (by linarith)⟩ }
    have hφ_apply (z : _) : φ z = 1 - χ_fun z := rfl
    have hφ_nonneg (z : _) : 0 ≤ φ z := by
      rw [hφ_apply]; have : χ_fun z ≤ 1 := by simpa [Real.norm_eq_abs] using (abs_le.mp
        (by simpa [Real.norm_eq_abs] using hχ_bdd z)).2
      linarith
    have hφ_le_one (z : _) : φ z ≤ 1 := by
      rw [hφ_apply]; have : 0 ≤ χ_fun z := le_max_left _ _; linarith
    have hφ_zero {f : C(Cube01 l, ℝ)} (hf : f ∈ KC) : φ (cubeContinuousToLInf l f) = 0 := by
      rw [hφ_apply]; dsimp only [χ_fun]
      rw [Metric.infDist_zero_of_mem (⟨f, hf, rfl⟩ : cubeContinuousToLInf l f ∈ K)]; simp
    have hφ_int_le :
        ∫ f : C(Cube01 l, ℝ), φ (cubeContinuousToLInf l f) ∂(W : Measure C(Cube01 l, ℝ)) ≤ η := by
      have hm_phi : Integrable (fun f : C(Cube01 l, ℝ) ↦ φ (cubeContinuousToLInf l f))
          (W : Measure C(Cube01 l, ℝ)) := Integrable.of_mem_Icc (0 : ℝ) (1 : ℝ)
        (φ.continuous.comp (continuous_cubeContinuousToLInf l)).measurable.aemeasurable
        (Eventually.of_forall fun f ↦ ⟨hφ_nonneg _, hφ_le_one _⟩)
      have hm_ind : Integrable (KCᶜ.indicator (fun _ ↦ (1 : ℝ)))
          (W : Measure C(Cube01 l, ℝ)) := IntegrableOn.integrable_indicator
        (integrable_const 1).integrableOn hKC_comp.isClosed.isOpen_compl.measurableSet
      have h1 := integral_mono hm_phi hm_ind fun f ↦ by
        by_cases hf : f ∈ KC <;> simp [hf, hφ_zero, hφ_le_one]
      rw [integral_indicator hKC_comp.isClosed.isOpen_compl.measurableSet, setIntegral_const,
        smul_eq_mul, mul_one, measureReal_def] at h1
      exact h1.trans (ENNReal.toReal_le_of_le_ofReal hη.le (hKC_meas _ rfl))
    have hG_phi := Metric.tendsto_nhds.mp (hG φ).1 η hη
    have hG_F_out := Metric.tendsto_nhds.mp (hG F).1 (ε / 6) (by positivity)
    have hG_F_in := Metric.tendsto_nhds.mp (hG F).2 (ε / 6) (by positivity)
    have hr_ev := Metric.tendsto_nhds.mp (hr_prob (δ / 2) (half_pos hδ)) η hη
    filter_upwards [hG_phi, hG_F_out, hG_F_in, hr_ev] with n hn_phi hn_out hn_in hn_r
    have hphi_lt : outerExpectation (P n) (fun ω ↦ φ (G n ω)) < 2 * η := by
      have hdist_lt : |outerExpectation (P n) (fun ω ↦ φ (G n ω)) -
          ∫ f, φ (cubeContinuousToLInf l f) ∂(W : Measure C(Cube01 l, ℝ))| < η := by
        simpa [Real.dist_eq] using hn_phi
      linarith [(abs_lt.mp hdist_lt).2]
    have h_exists_maj : ∃ h : Ω n → ℝ, Measurable h ∧ Integrable h (P n) ∧
        (∀ ω, φ (G n ω) ≤ h ω) ∧ ∫ ω, h ω ∂(P n) < 2 * η := by
      by_contra hnot; push Not at hnot
      have hB_phi : ∀ ω, |φ (G n ω)| ≤ 1 := fun ω ↦
        abs_le.mpr ⟨by linarith [hφ_nonneg (G n ω)], hφ_le_one (G n ω)⟩
      linarith [le_outerExpectation_of_abs_le hB_phi hnot]
    obtain ⟨h, hh_meas, hh_int, hh_maj, hh_lt⟩ := h_exists_maj
    let H : Set (Ω n) := {ω | 1 ≤ h ω}
    have hH_meas : MeasurableSet H := measurableSet_le measurable_const hh_meas
    have hH_real : (P n).real H < 2 * η := by
      have hind_le : H.indicator (fun _ ↦ (1 : ℝ)) ≤ h := fun ω ↦ by
        by_cases hω : ω ∈ H
        · rw [Set.indicator_of_mem hω]; exact hω
        · rw [Set.indicator_of_notMem hω]; exact (hφ_nonneg (G n ω)).trans (hh_maj ω)
      have h1' := integral_mono
        (IntegrableOn.integrable_indicator (integrable_const 1).integrableOn hH_meas)
        hh_int hind_le
      simpa [integral_indicator hH_meas, setIntegral_const, smul_eq_mul, mul_one] using
        h1'.trans_lt hh_lt
    let E : Set (Ω n) := {ω | δ / 2 ≤ r n ω}
    have hE_meas : MeasurableSet E := measurableSet_le measurable_const (hr_meas n)
    have hE_real : (P n).real E < η := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hn_r
    let Bad : Set (Ω n) := H ∪ E
    have hBad_meas : MeasurableSet Bad := hH_meas.union hE_meas
    have hBad_real : (P n).real Bad < 3 * η :=
      (measureReal_union_le (μ := P n) H E).trans_lt (by linarith)
    let err (ω : Ω n) : ℝ := if ω ∈ Bad then M else ε / 3
    have herr_meas : Measurable err := measurable_const.ite hBad_meas measurable_const
    have herr_int : Integrable err (P n) :=
      Integrable.of_mem_Icc 0 (max M (ε / 3)) herr_meas.aemeasurable <|
        Eventually.of_forall fun ω ↦ by
          by_cases hω : ω ∈ Bad
          · change (if ω ∈ Bad then M else ε / 3) ∈ Set.Icc 0 (max M (ε / 3))
            rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hω hnot]
            exact ⟨by positivity, le_max_left _ _⟩
          · change (if ω ∈ Bad then M else ε / 3) ∈ Set.Icc 0 (max M (ε / 3))
            rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hω]
            exact ⟨by positivity, le_max_right _ _⟩
    have herr_bound : ∫ ω, err ω ∂(P n) ≤ ε * 7 / 12 := by
      have heq : err = fun ω ↦ (ε / 3) + Bad.indicator (fun _ ↦ M - ε / 3) ω := by
        ext ω; by_cases hω : ω ∈ Bad
        · simp only [err, hω, ↓reduceIte, Set.indicator_of_mem]; ring
        · simp only [err, hω, ↓reduceIte, Set.indicator_of_notMem, not_false_eq_true, add_zero]
      rw [heq, integral_add (integrable_const _) (IntegrableOn.integrable_indicator
          ((integrable_const _).integrableOn) hBad_meas),
        integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
        integral_indicator hBad_meas, setIntegral_const, smul_eq_mul]
      have hle_ind : (P n).real Bad * (M - ε / 3) ≤ (3 * η) * M := by
        by_cases hsign : 0 ≤ M - ε / 3
        · exact mul_le_mul hBad_real.le (by linarith) hsign (by positivity)
        · have : (P n).real Bad * (M - ε / 3) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg (le_of_not_ge hsign)
          exact this.trans (by positivity)
      have h3M : 3 * η * M ≤ ε / 4 := by
        have hη_le : η ≤ ε / (12 * M) := min_le_left _ _
        calc 3 * η * M ≤ 3 * (ε / (12 * M)) * M :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le (by positivity)) hM.le
          _ = ε / 4 := by field_simp [hM.ne']; ring
      linarith
    have hω_abs (ω : Ω n) : |F (G' n ω) - F (G n ω)| ≤ err ω := by
      by_cases hω : ω ∈ Bad
      · change |F (G' n ω) - F (G n ω)| ≤ if ω ∈ Bad then M else ε / 3
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hω hnot]
        dsimp only [M]; linarith [abs_sub (F (G' n ω)) (F (G n ω)), hB' n ω, hB n ω]
      · change |F (G' n ω) - F (G n ω)| ≤ if ω ∈ Bad then M else ε / 3
        rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hω]
        have hωH : h ω < 1 := lt_of_not_ge fun h1 ↦ hω (Or.inl h1)
        have hωE : r n ω < δ / 2 := lt_of_not_ge fun h1 ↦ hω (Or.inr h1)
        have hinf : Metric.infDist (G n ω) K < δ / 2 := by
          have hφ_lt1 : φ (G n ω) < 1 := (hh_maj ω).trans_lt hωH
          have hφ_eq : φ (G n ω) = 1 - χ_fun (G n ω) := rfl
          have hχ_pos : 0 < χ_fun (G n ω) := by linarith
          have h1 : 0 < 1 - Metric.infDist (G n ω) K / (δ / 2) := by
            by_contra hle1
            have : χ_fun (G n ω) = 0 := max_eq_left (not_lt.mp hle1)
            linarith
          exact (div_lt_one (half_pos hδ)).mp (by linarith)
        obtain ⟨y, hyK, hy_dist⟩ := (Metric.infDist_lt_iff hK_ne).mp hinf
        have hy_comm : dist y (G n ω) < δ / 2 := by rwa [dist_comm]
        have hy_lt : dist y (G n ω) < δ := hy_comm.trans (half_lt_self hδ)
        have hy_lt' : dist y (G' n ω) < δ := by
          have hd := dist_triangle y (G n ω) (G' n ω)
          rw [dist_comm (G n ω) (G' n ω)] at hd
          linarith [hdist n ω]
        have h1 := hδ_unif y hyK (G n ω) hy_lt
        have h2 := hδ_unif y hyK (G' n ω) hy_lt'
        calc |F (G' n ω) - F (G n ω)| ≤ |F (G' n ω) - F y| + |F y - F (G n ω)| :=
              abs_sub_le _ _ _
          _ = |F y - F (G' n ω)| + |F y - F (G n ω)| := by rw [abs_sub_comm (F (G' n ω)) (F y)]
          _ ≤ ε / 6 + ε / 6 := add_le_add h2 h1
          _ = ε / 3 := by ring
    have h_out_lt : outerExpectation (P n) (fun ω ↦ F (G n ω)) < I_lim + ε / 6 := by
      have : |outerExpectation (P n) (fun ω ↦ F (G n ω)) - I_lim| < ε / 6 := by
        simpa [Real.dist_eq, I_lim] using hn_out
      linarith [(abs_lt.mp this).2]
    have h_in_gt : I_lim - ε / 6 < innerExpectation (P n) (fun ω ↦ F (G n ω)) := by
      have : |innerExpectation (P n) (fun ω ↦ F (G n ω)) - I_lim| < ε / 6 := by
        simpa [Real.dist_eq, I_lim] using hn_in
      linarith [(abs_lt.mp this).1]
    constructor
    · refine le_trans ?_ (by linarith : I_lim + ε / 6 + ε * 7 / 12 ≤ I_lim + ε)
      refine le_trans ?_ (add_le_add h_out_lt.le herr_bound)
      rw [← sub_le_iff_le_add]
      refine le_outerExpectation_of_abs_le (hB n) fun g hgm hgi hlg ↦ ?_
      have h1 : outerExpectation (P n) (fun ω ↦ F (G' n ω)) ≤
          ∫ ω, (g ω + err ω) ∂(P n) := by
        refine outerExpectation_le_integral_of_abs_le (hB' n) (hgm.add herr_meas)
          (hgi.add herr_int) fun ω ↦ ?_
        linarith [(abs_le.mp (hω_abs ω)).2, hlg ω]
      rw [integral_add hgi herr_int] at h1
      linarith
    · refine le_trans (by linarith : I_lim - ε ≤ I_lim - ε / 6 - ε * 7 / 12) ?_
      refine le_trans (sub_le_sub h_in_gt.le herr_bound) ?_
      rw [sub_le_iff_le_add]
      have h_neg : outerExpectation (P n) (fun ω ↦ -(F (G' n ω))) ≤
          outerExpectation (P n) (fun ω ↦ -(F (G n ω))) + ∫ ω, err ω ∂(P n) := by
        have hB'_neg (ω : Ω n) : |-(F (G' n ω))| ≤ ‖F‖ := by simpa [abs_neg] using hB' n ω
        have hB_neg (ω : Ω n) : |-(F (G n ω))| ≤ ‖F‖ := by simpa [abs_neg] using hB n ω
        rw [← sub_le_iff_le_add]
        refine le_outerExpectation_of_abs_le hB_neg fun g hgm hgi hlg ↦ ?_
        have h1 : outerExpectation (P n) (fun ω ↦ -(F (G' n ω))) ≤
            ∫ ω, (g ω + err ω) ∂(P n) := by
          refine outerExpectation_le_integral_of_abs_le hB'_neg (hgm.add herr_meas)
            (hgi.add herr_int) fun ω ↦ ?_
          linarith [(abs_le.mp (hω_abs ω)).1, hlg ω]
        rw [integral_add hgi herr_int] at h1
        linarith
      rw [innerExpectation_def, innerExpectation_def] at *; linarith
  have h_ev (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      dist (outerExpectation (P n) (fun ω ↦ F (G' n ω))) I_lim < ε ∧
      dist (innerExpectation (P n) (fun ω ↦ F (G' n ω))) I_lim < ε := by
    filter_upwards [hdiff (ε / 2) (half_pos hε)] with n ⟨hu, hl⟩
    have hle := innerExpectation_le_outerExpectation (μ := P n) (hB' n)
    rw [Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    exact ⟨⟨by linarith only [hl, hle, hε], by linarith only [hu, hε]⟩,
      ⟨by linarith only [hl, hε], by linarith only [hu, hle, hε]⟩⟩
  exact ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ (h_ev ε hε).mono fun _ h ↦ h.1,
    Metric.tendsto_nhds.mpr fun ε hε ↦ (h_ev ε hε).mono fun _ h ↦ h.2⟩

/-- **Empirical functional CLT in `ℓ^∞(Cube01 l)` (Hoffmann–Jørgensen)**: for any triangular array
of row-wise i.i.d. random vectors `Y n i : Ω n → Cube01 l` with `k n → ∞` and row CDFs
converging uniformly to a continuous CDF `cubeCdf μ`, the empirical process
`cubeEmpiricalProcessLInf (k n) (Y n) (cubeCdf ((P n).map (Y n 0)))` converges weakly in
`lp (fun _ : Cube01 l ↦ ℝ) ⊤` to `pinnedBridgeLaw μ hcont`. -/
theorem tendstoWeaklyLInf_cubeEmpiricalProcess {l : ℕ} {Ω : ℕ → Type u}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {Y : (n : ℕ) → ℕ → Ω n → Cube01 l}
    (hY_meas : ∀ n, ∀ i < k n, Measurable (Y n i))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (Y n)) (P n))
    (hiid : ∀ n, ∀ i < k n, (P n).map (Y n i) = (P n).map (Y n 0))
    {μ : Measure (Cube01 l)} [IsProbabilityMeasure μ] (hcont : Continuous (cubeCdf μ))
    (hJ : TendstoUniformly (fun n ↦ cubeCdf ((P n).map (Y n 0))) (cubeCdf μ) atTop)
    (hB_cdf : ∀ n x, |cubeCdf ((P n).map (Y n 0)) x| ≤ 1) :
    TendstoWeaklyLInf
      (fun n ω ↦ cubeEmpiricalProcessLInf (k n) (Y n) (cubeCdf ((P n).map (Y n 0)))
        (hB_cdf n) ω) P (pinnedBridgeLaw μ hcont) := by
  obtain ⟨Θ, _, Q, _, W_hat, hW_meas, hW_dist, hdisc⟩ :=
    exists_coupled_continuous_approx_cube hk hY_meas hindep hiid hcont hJ
  refine tendstoWeaklyLInf_of_coupled_continuous_approx hW_meas hW_dist fun δ hδ ↦
    ⟨fun n ↦ {p : Ω n × Θ n | δ ≤ sSup (Set.range fun x : Cube01 l ↦
      |cubeEmpiricalProcess (k n) (Y n) (cubeCdf ((P n).map (Y n 0))) p.1 x - W_hat n p x|)},
    fun n ↦ measurableSet_le measurable_const
      (measurable_sSup_abs_cubeEmpiricalProcess_sub_continuous (k n)
        (fun i hi ↦ (hY_meas n i hi).comp measurable_fst) ((P n).map (Y n 0)) (hW_meas n)),
    fun n p hp ↦ ?_, hdisc δ hδ⟩
  dsimp only [Set.mem_ofPred_eq]
  have hbdd := bddAbove_range_abs_cubeEmpiricalProcess_sub (k n) (Y n)
    ((P n).map (Y n 0)) p.1 (W_hat n p) (ContinuousMap.norm_coe_le_norm (W_hat n p))
  refine hp.trans (by
    rw [dist_eq_norm]
    refine lp.norm_le_of_forall_le (le_csSup_of_le hbdd ⟨0, rfl⟩ (abs_nonneg _)) fun x ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, cubeEmpiricalProcessLInf_apply,
      cubeContinuousToLInf_apply]
    exact le_csSup hbdd ⟨x, rfl⟩)

/-- **Non-vacuity witness**: an i.i.d. uniform sequence on `Cube01 1` satisfies
`TendstoWeaklyLInf` toward `pinnedBridgeLaw volume continuous_cubeCdf_volume`. -/
theorem exists_tendstoWeaklyLInf_uniform_cubeOne :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : (n : ℕ) → Measure (Ω n))
      (_ : ∀ n, IsProbabilityMeasure (P n)) (Y : (n : ℕ) → ℕ → Ω n → Cube01 1)
      (hB : ∀ n x, |cubeCdf ((P n).map (Y n 0)) x| ≤ 1),
      (∀ n i, Measurable (Y n i)) ∧
      TendstoWeaklyLInf (fun n ω ↦ cubeEmpiricalProcessLInf (n + 1) (Y n)
        (cubeCdf ((P n).map (Y n 0))) (hB n) ω) P
        (pinnedBridgeLaw (volume : Measure (Cube01 1)) continuous_cubeCdf_volume) := by
  let Ω₀ := ℕ → Cube01 1
  let P₀ : Measure Ω₀ := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure (Cube01 1))
  let Y₀ : ℕ → Ω₀ → Cube01 1 := fun i ω ↦ ω i
  have hY_meas (i : ℕ) : Measurable (Y₀ i) := measurable_pi_apply i
  have hY_ind : iIndepFun Y₀ P₀ :=
    TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ (volume : Measure (Cube01 1))
  have hY_map (i : ℕ) : P₀.map (Y₀ i) = (volume : Measure (Cube01 1)) :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ (volume : Measure (Cube01 1))) i
  have hB (n : ℕ) (x : Cube01 1) : |cubeCdf (P₀.map (Y₀ 0)) x| ≤ 1 := by
    rw [hY_map 0, abs_of_nonneg (cubeCdf_nonneg _ _)]; exact cubeCdf_le_one _ _
  refine ⟨fun _ ↦ Ω₀, fun _ ↦ inferInstance, fun _ ↦ P₀, fun _ ↦ inferInstance,
    fun _ ↦ Y₀, hB, fun _ ↦ hY_meas, tendstoWeaklyLInf_cubeEmpiricalProcess (k := fun n ↦ n + 1)
    (tendsto_add_atTop_nat 1) (fun _ i _ ↦ hY_meas i)
    (fun n ↦ hY_ind.precomp (g := ((↑) : Finset.range (n + 1) → ℕ)) Subtype.coe_injective)
    (fun n i _ ↦ by rw [hY_map i, hY_map 0]) continuous_cubeCdf_volume
    (Metric.tendstoUniformly_iff.mpr fun ε hε ↦ Filter.Eventually.of_forall fun _ x ↦ by
      rw [hY_map 0, dist_self]; exact hε) hB⟩

end WeakConvergenceLInf

end ProbabilityTheory
