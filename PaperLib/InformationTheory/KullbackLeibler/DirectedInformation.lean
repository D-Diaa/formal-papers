module

public import PaperLib.InformationTheory.Entropy.DirectedInformation
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation

import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Directed Information on Standard Borel Spaces

Extended-nonnegative directed information $I_P(X^n \to Z^n) \in [0, \infty]$ for stochastic
processes taking values in general standard Borel measurable spaces (covering both discrete
alphabets and continuous Euclidean spaces), its information-matrix decomposition into diagonal and
strictly upper-triangular conditional mutual information entries, Massey's conservation law
$I_P(X^n; Z^n) = I_P(X^n \to Z^n) + \sum_{j=0}^{n-1} I_P(Z^j; X_j \mid X^j)$, the causal data
processing inequality, and the discrete-alphabet bridge to `directedInfoRVReal`.

## Main declarations

- `directedInfoRV`, `directedInfoRV_def`, `directedInfoRV_zero`, `directedInfoRV_succ`,
  `directedInfoRV_ne_top_of_fintype`, `directedInfoRV_eq_ofReal_directedInfoRVReal`,
  `toReal_directedInfoRV_eq`.
- `infoMatrixEntryENN`, `infoMatrixEntryENN_def`, `directedInfoRV_eq_diag_add_upper`,
  `sum_diag_infoMatrixENN_le_directedInfoRV`.
- `mutualInfoRV_prefix_eq_directedInfo_add_reverse`, `directedInfoRV_le_mutualInfoRV`.
- `directedInfoRV_dataProcessing_le`, `exists_real_directedInfo_strict_lt_mutualInfo`,
  `exists_real_diag_strict_lt_directedInfo`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

section GeneralDirectedInfoDefs

variable {Ω α β : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]

/-- Extended-nonnegative directed information $I_P(X^n \to Z^n) \in [0, \infty]$ over horizon `n`
for processes taking values in standard Borel spaces:
$\sum_{k=0}^{n-1} I_P(X^{k+1}; Z_k \mid Z^k)$. -/
@[expose] def directedInfoRV (X : ℕ → Ω → α) (Z : ℕ → Ω → β) (n : ℕ) (P : Measure Ω)
    [IsFiniteMeasure P] : ℝ≥0∞ :=
  ∑ k ∈ Finset.range n, condMutualInfoRV (prefixTuple X (k + 1)) (Z k) (prefixTuple Z k) P

/-- Definitional unfolding of `directedInfoRV`. -/
lemma directedInfoRV_def (X : ℕ → Ω → α) (Z : ℕ → Ω → β) (n : ℕ) (P : Measure Ω)
    [IsFiniteMeasure P] :
    directedInfoRV X Z n P =
      ∑ k ∈ Finset.range n,
        condMutualInfoRV (prefixTuple X (k + 1)) (Z k) (prefixTuple Z k) P := rfl

/-- Directed information over horizon `0` vanishes. -/
@[simp, grind =] theorem directedInfoRV_zero (X : ℕ → Ω → α) (Z : ℕ → Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] :
    directedInfoRV X Z 0 P = 0 := by
  simp [directedInfoRV_def]

/-- Inductive recurrence for `directedInfoRV` at horizon `n + 1`. -/
theorem directedInfoRV_succ (X : ℕ → Ω → α) (Z : ℕ → Ω → β) (n : ℕ) (P : Measure Ω)
    [IsFiniteMeasure P] :
    directedInfoRV X Z (n + 1) P =
      directedInfoRV X Z n P +
        condMutualInfoRV (prefixTuple X (n + 1)) (Z n) (prefixTuple Z n) P := by
  simp [directedInfoRV_def, Finset.sum_range_succ]

/-- The `(j, k)`-entry $I_{j,k}^{X,Z} = I_P(X_j; Z_k \mid X^j, Z^k) \in [0, \infty]$ of the
information matrix between processes `X` and `Z` on standard Borel spaces. -/
@[expose] def infoMatrixEntryENN (X : ℕ → Ω → α) (Z : ℕ → Ω → β) (j k : ℕ) (P : Measure Ω)
    [IsFiniteMeasure P] : ℝ≥0∞ :=
  condMutualInfoRV (X j) (Z k) (fun ω ↦ (prefixTuple X j ω, prefixTuple Z k ω)) P

/-- Definitional unfolding of `infoMatrixEntryENN`. -/
lemma infoMatrixEntryENN_def (X : ℕ → Ω → α) (Z : ℕ → Ω → β) (j k : ℕ) (P : Measure Ω)
    [IsFiniteMeasure P] :
    infoMatrixEntryENN X Z j k P =
      condMutualInfoRV (X j) (Z k) (fun ω ↦ (prefixTuple X j ω, prefixTuple Z k ω)) P := rfl

end GeneralDirectedInfoDefs

section DiscreteBridge

private lemma condMutualInfoRV_eq_ofReal_condMutualInfoRVReal
    {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [Fintype Y] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [Fintype Z] [MeasurableSpace Z] [StandardBorelSpace Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRV U V W P = ENNReal.ofReal (condMutualInfoRVReal U V W P) := by
  let ρ := P.map fun ω ↦ (W ω, (U ω, V ω))
  let μ := P.map fun ω ↦ ((U ω, V ω), W ω)
  have hm_ρ : AEMeasurable (fun ω ↦ (W ω, (U ω, V ω))) P := hW.prodMk (hU.prodMk hV)
  have hm_μ : AEMeasurable (fun ω ↦ ((U ω, V ω), W ω)) P := (hU.prodMk hV).prodMk hW
  have : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hm_ρ MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hm_μ MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hfst_eq : ρ.fst = P.map W := Measure.fst_map_prodMk₀ hW (hU.prodMk hV)
  have hsnd_eq : μ.snd = P.map W := Measure.snd_map_prodMk₀ (hU.prodMk hV) hW
  have hdisj : ρ = ρ.fst ⊗ₘ ρ.condKernel := (ρ.disintegrate ρ.condKernel).symm
  have hfib_real : ∀ w : Z, ρ.fst {w} ≠ 0 → ∀ (x : X) (y : Y),
      (ρ.condKernel w).real {(x, y)} = μ.real {((x, y), w)} / μ.snd.real {w} := by
    intro w hw x y
    have hcomp := congrArg (fun m : Measure (Z × (X × Y)) ↦ m ({w} ×ˢ {(x, y)})) hdisj
    rw [Measure.compProd_apply_prod (measurableSet_singleton w) (measurableSet_singleton (x, y)),
      lintegral_singleton (fun a : Z ↦ ρ.condKernel a {(x, y)}) w] at hcomp
    have hρ_sing : ρ ({w} ×ˢ {(x, y)}) = μ {((x, y), w)} := by
      have hmap : ρ = μ.map Prod.swap := by
        rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable hm_μ]
        rfl
      rw [hmap, Measure.map_apply measurable_swap
        ((measurableSet_singleton w).prod (measurableSet_singleton (x, y)))]
      congr 1; ext ⟨⟨x', y'⟩, w'⟩; simp [and_comm]
    rw [hρ_sing, hfst_eq, ← hsnd_eq] at hcomp
    have hw_μ : μ.snd {w} ≠ 0 := by rwa [hsnd_eq, ← hfst_eq]
    have hcond_eq : ρ.condKernel w {(x, y)} = μ {((x, y), w)} / μ.snd {w} := by
      rw [ENNReal.eq_div_iff hw_μ (measure_ne_top _ _), mul_comm]
      exact hcomp.symm
    rw [Measure.real, hcond_eq, ENNReal.toReal_div, Measure.real, Measure.real]
  rw [condMutualInfoRV_def, lintegral_fintype]
  have hfin_sum : ∀ w : Z,
      mutualInfo (ρ.condKernel w) * ρ.fst {w} =
        ENNReal.ofReal
          (if hw : μ.snd {w} ≠ 0 then
            μ.snd.real {w} * (mutualInfo (ρ.condKernel w)).toReal
          else 0) := fun w ↦ by
    by_cases hw : ρ.fst {w} = 0
    · have hw' : ¬ μ.snd {w} ≠ 0 := by rw [hsnd_eq, ← hfst_eq]; exact not_not.2 hw
      simp [hw, hw']
    · have hw' : μ.snd {w} ≠ 0 := by rwa [hsnd_eq, ← hfst_eq]
      split_ifs
      have hmi_ne : mutualInfo (ρ.condKernel w) ≠ ∞ := mutualInfo_ne_top_of_fintype _
      rw [ENNReal.ofReal_mul measureReal_nonneg, ENNReal.ofReal_toReal hmi_ne,
        Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _), hsnd_eq, ← hfst_eq, mul_comm]
  rw [Finset.sum_congr rfl fun w _ ↦ hfin_sum w]
  have hnn : ∀ w ∈ (Finset.univ : Finset Z),
      0 ≤ (if hw : μ.snd {w} ≠ 0 then
        μ.snd.real {w} * (mutualInfo (ρ.condKernel w)).toReal else 0) := fun w _ ↦ by
    split_ifs with hw
    · exact mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg
    · exact le_rfl
  rw [← ENNReal.ofReal_sum_of_nonneg hnn]
  congr 1
  have hchain : condMutualInfoRVReal U V W P =
      condEntropyRVReal U W P + condEntropyRVReal V W P -
        condEntropyRVReal (fun ω ↦ (U ω, V ω)) W P := by
    rw [condMutualInfoRVReal_eq_cond_sub hU hV hW, condEntropyRVReal_prod_left hU hV hW]
    ring
  rw [hchain, condEntropyRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def]
  have hUW_snd : (P.map fun ω ↦ (U ω, W ω)).snd = μ.snd := by
    rw [Measure.snd_map_prodMk₀ hU hW, hsnd_eq]
  have hVW_snd : (P.map fun ω ↦ (V ω, W ω)).snd = μ.snd := by
    rw [Measure.snd_map_prodMk₀ hV hW, hsnd_eq]
  rw [condEntropyReal_def, condEntropyReal_def, condEntropyReal_def, hUW_snd, hVW_snd]
  change _ =
    (∑ w : Z, ∑ x : X, (P.map fun ω ↦ (U ω, W ω)).real {(x, w)} *
      Real.log (μ.snd.real {w} / (P.map fun ω ↦ (U ω, W ω)).real {(x, w)})) +
    (∑ w : Z, ∑ y : Y, (P.map fun ω ↦ (V ω, W ω)).real {(y, w)} *
      Real.log (μ.snd.real {w} / (P.map fun ω ↦ (V ω, W ω)).real {(y, w)})) -
    (∑ w : Z, ∑ p : X × Y, μ.real {(p, w)} *
      Real.log (μ.snd.real {w} / μ.real {(p, w)}))
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : μ.snd {w} = 0
  · simp only [hw]
    have hw_real : μ.snd.real {w} = 0 := by simp [Measure.real, hw]
    have hUW0 : ∀ x : X, (P.map fun ω ↦ (U ω, W ω)).real {(x, w)} = 0 := fun x ↦ by
      refine le_antisymm ?_ measureReal_nonneg
      have hle : (P.map fun ω ↦ (U ω, W ω)) {(x, w)} ≤ (P.map fun ω ↦ (U ω, W ω)).snd {w} := by
        rw [Measure.snd_apply (measurableSet_singleton w)]
        exact measure_mono fun p hp ↦ by simp at hp; simp [hp]
      rw [hUW_snd] at hle
      have h0 : (P.map fun ω ↦ (U ω, W ω)) {(x, w)} = 0 := le_antisymm (hle.trans hw.le) bot_le
      simp [Measure.real, h0]
    have hVW0 : ∀ y : Y, (P.map fun ω ↦ (V ω, W ω)).real {(y, w)} = 0 := fun y ↦ by
      refine le_antisymm ?_ measureReal_nonneg
      have hle : (P.map fun ω ↦ (V ω, W ω)) {(y, w)} ≤ (P.map fun ω ↦ (V ω, W ω)).snd {w} := by
        rw [Measure.snd_apply (measurableSet_singleton w)]
        exact measure_mono fun p hp ↦ by simp at hp; simp [hp]
      rw [hVW_snd] at hle
      have h0 : (P.map fun ω ↦ (V ω, W ω)) {(y, w)} = 0 := le_antisymm (hle.trans hw.le) bot_le
      simp [Measure.real, h0]
    have hUVW0 : ∀ p : X × Y, μ.real {(p, w)} = 0 := fun p ↦ by
      refine le_antisymm ?_ measureReal_nonneg
      have hle : μ {(p, w)} ≤ μ.snd {w} := by
        rw [Measure.snd_apply (measurableSet_singleton w)]
        exact measure_mono fun q hq ↦ by simp at hq; simp [hq]
      have h0 : μ {(p, w)} = 0 := le_antisymm (hle.trans hw.le) bot_le
      simp [Measure.real, h0]
    simp [hw_real, hUW0, hVW0, hUVW0]
  · rw [dite_eq_left hw]
    have hw_pos : 0 < μ.snd.real {w} := ENNReal.toReal_pos hw (measure_ne_top _ _)
    have hw_ρ : ρ.fst {w} ≠ 0 := by rwa [hfst_eq, ← hsnd_eq]
    set q := ρ.condKernel w
    have hq_fst : ∀ x : X, q.fst.real {x} = (P.map fun ω ↦ (U ω, W ω)).real {(x, w)} /
        μ.snd.real {w} := fun x ↦ by
      have hsum : q.fst.real {x} = ∑ y : Y, q.real {(x, y)} := by
        rw [Measure.real, Measure.fst_apply (measurableSet_singleton x),
          show Prod.fst ⁻¹' ({x} : Set X) =
            ((({x} : Finset X) ×ˢ Finset.univ : Finset (X × Y)) : Set (X × Y)) by
            ext ⟨x', y'⟩; simp [eq_comm],
          ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top q _,
          Finset.sum_product, Finset.sum_singleton]
        rfl
      have hmarg : (P.map fun ω ↦ (U ω, W ω)).real {(x, w)} =
          ∑ y : Y, μ.real {((x, y), w)} := by
        have hmap : P.map (fun ω ↦ (U ω, W ω)) = μ.map (fun p ↦ (p.1.1, p.2)) := by
          rw [AEMeasurable.map_map_of_aemeasurable
            (measurable_fst.fst.prodMk measurable_snd).aemeasurable hm_μ]
          rfl
        rw [hmap, Measure.real, Measure.map_apply (measurable_fst.fst.prodMk measurable_snd)
          (measurableSet_singleton (x, w)),
          show (fun p : (X × Y) × Z ↦ (p.1.1, p.2)) ⁻¹' ({(x, w)} : Set (X × Z)) =
            ((Finset.univ.map ⟨fun y : Y ↦ ((x, y), w), fun y₁ y₂ h ↦ by
              injection h with h1 _; injection h1⟩ : Finset ((X × Y) × Z)) : Set ((X × Y) × Z)) by
            ext ⟨⟨x', y'⟩, w'⟩
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Finset.mem_coe,
              Finset.mem_map, Finset.mem_univ, true_and]
            exact ⟨fun ⟨hx, hw'⟩ ↦ ⟨y', by subst hx; subst hw'; rfl⟩,
              fun ⟨y, hy⟩ ↦ by cases hy; exact ⟨rfl, rfl⟩⟩,
          ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _,
          Finset.sum_map]
        rfl
      rw [hsum, hmarg, Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ ↦ hfib_real w hw_ρ x y
    have hq_snd : ∀ y : Y, q.snd.real {y} = (P.map fun ω ↦ (V ω, W ω)).real {(y, w)} /
        μ.snd.real {w} := fun y ↦ by
      have hsum : q.snd.real {y} = ∑ x : X, q.real {(x, y)} := by
        rw [Measure.real, Measure.snd_apply (measurableSet_singleton y),
          show Prod.snd ⁻¹' ({y} : Set Y) =
            ((Finset.univ ×ˢ ({y} : Finset Y) : Finset (X × Y)) : Set (X × Y)) by
            ext ⟨x', y'⟩; simp [eq_comm],
          ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top q _,
          Finset.sum_product_right, Finset.sum_singleton]
        rfl
      have hmarg : (P.map fun ω ↦ (V ω, W ω)).real {(y, w)} =
          ∑ x : X, μ.real {((x, y), w)} := by
        have hmap : P.map (fun ω ↦ (V ω, W ω)) = μ.map (fun p ↦ (p.1.2, p.2)) := by
          rw [AEMeasurable.map_map_of_aemeasurable
            (measurable_fst.snd.prodMk measurable_snd).aemeasurable hm_μ]
          rfl
        rw [hmap, Measure.real, Measure.map_apply (measurable_fst.snd.prodMk measurable_snd)
          (measurableSet_singleton (y, w)),
          show (fun p : (X × Y) × Z ↦ (p.1.2, p.2)) ⁻¹' ({(y, w)} : Set (Y × Z)) =
            ((Finset.univ.map ⟨fun x : X ↦ ((x, y), w), fun x₁ x₂ h ↦ by
              injection h with h1 _; injection h1⟩ : Finset ((X × Y) × Z)) : Set ((X × Y) × Z)) by
            ext ⟨⟨x', y'⟩, w'⟩
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Finset.mem_coe,
              Finset.mem_map, Finset.mem_univ, true_and]
            exact ⟨fun ⟨hy, hw'⟩ ↦ ⟨x', by subst hy; subst hw'; rfl⟩,
              fun ⟨x, hx⟩ ↦ by cases hx; exact ⟨rfl, rfl⟩⟩,
          ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _,
          Finset.sum_map]
        rfl
      rw [hsum, hmarg, Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ ↦ hfib_real w hw_ρ x y
    rw [toReal_mutualInfo_eq q, shannonEntropyReal_def, shannonEntropyReal_def,
      shannonEntropyReal_def, Fintype.sum_prod_type, mul_sub, mul_add]
    have h1 : μ.snd.real {w} * ∑ x : X, Real.negMulLog (q.fst.real {x}) =
        ∑ x : X, (P.map fun ω ↦ (U ω, W ω)).real {(x, w)} *
          Real.log (μ.snd.real {w} / (P.map fun ω ↦ (U ω, W ω)).real {(x, w)}) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hq_fst x, Real.negMulLog]
      by_cases hx : (P.map fun ω ↦ (U ω, W ω)).real {(x, w)} = 0
      · simp [hx]
      · have hx_pos : 0 < (P.map fun ω ↦ (U ω, W ω)).real {(x, w)} :=
          lt_of_le_of_ne measureReal_nonneg (Ne.symm hx)
        rw [Real.log_div hx hw_pos.ne', Real.log_div hw_pos.ne' hx]
        field_simp [hw_pos.ne']
        ring
    have h2 : μ.snd.real {w} * ∑ y : Y, Real.negMulLog (q.snd.real {y}) =
        ∑ y : Y, (P.map fun ω ↦ (V ω, W ω)).real {(y, w)} *
          Real.log (μ.snd.real {w} / (P.map fun ω ↦ (V ω, W ω)).real {(y, w)}) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hq_snd y, Real.negMulLog]
      by_cases hy : (P.map fun ω ↦ (V ω, W ω)).real {(y, w)} = 0
      · simp [hy]
      · have hy_pos : 0 < (P.map fun ω ↦ (V ω, W ω)).real {(y, w)} :=
          lt_of_le_of_ne measureReal_nonneg (Ne.symm hy)
        rw [Real.log_div hy hw_pos.ne', Real.log_div hw_pos.ne' hy]
        field_simp [hw_pos.ne']
        ring
    have h3 : μ.snd.real {w} * ∑ x : X, ∑ y : Y, Real.negMulLog (q.real {(x, y)}) =
        ∑ p : X × Y, μ.real {(p, w)} * Real.log (μ.snd.real {w} / μ.real {(p, w)}) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hfib_real w hw_ρ x y, Real.negMulLog]
      by_cases hxy : μ.real {((x, y), w)} = 0
      · simp [hxy]
      · have hxy_pos : 0 < μ.real {((x, y), w)} :=
          lt_of_le_of_ne measureReal_nonneg (Ne.symm hxy)
        rw [Real.log_div hxy hw_pos.ne', Real.log_div hw_pos.ne' hxy]
        field_simp [hw_pos.ne']
        ring
    rw [h1, h2, h3]

/-- On finite-alphabet spaces, `directedInfoRV` equals `ENNReal.ofReal` of `directedInfoRVReal`. -/
theorem directedInfoRV_eq_ofReal_directedInfoRVReal {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [Fintype β] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {X : ℕ → Ω → α} {Z : ℕ → Ω → β} {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i < n, AEMeasurable (X i) P) (hZ : ∀ i < n, AEMeasurable (Z i) P) :
    directedInfoRV X Z n P = ENNReal.ofReal (directedInfoRVReal X Z n P) := by
  rw [directedInfoRV_def, directedInfoRVReal_def]
  have hterm : ∀ k ∈ Finset.range n,
      condMutualInfoRV (prefixTuple X (k + 1)) (Z k) (prefixTuple Z k) P =
        ENNReal.ofReal
          (condMutualInfoRVReal (prefixTuple X (k + 1)) (Z k) (prefixTuple Z k) P) := by
    intro k hk
    rw [Finset.mem_range] at hk
    exact condMutualInfoRV_eq_ofReal_condMutualInfoRVReal
      (aemeasurable_prefixTuple (k := k + 1) fun i hi ↦ hX i (by omega))
      (hZ k hk)
      (aemeasurable_prefixTuple (k := k) fun i hi ↦ hZ i (by omega))
  refine (Finset.sum_congr rfl hterm).trans ?_
  refine (ENNReal.ofReal_sum_of_nonneg fun k hk ↦ ?_).symm
  rw [Finset.mem_range] at hk
  exact condMutualInfoRVReal_nonneg
    (aemeasurable_prefixTuple (k := k + 1) fun i hi ↦ hX i (by omega))
    (hZ k hk)
    (aemeasurable_prefixTuple (k := k) fun i hi ↦ hZ i (by omega))

/-- On finite-alphabet spaces, `directedInfoRV` is finite. -/
theorem directedInfoRV_ne_top_of_fintype {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [Finite β] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {X : ℕ → Ω → α} {Z : ℕ → Ω → β} {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i < n, AEMeasurable (X i) P) (hZ : ∀ i < n, AEMeasurable (Z i) P) :
    directedInfoRV X Z n P ≠ ∞ := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [directedInfoRV_eq_ofReal_directedInfoRVReal hX hZ]
  exact ENNReal.ofReal_ne_top

/-- On finite-alphabet spaces, `(directedInfoRV X Z n P).toReal = directedInfoRVReal X Z n P`. -/
theorem toReal_directedInfoRV_eq {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [Fintype β] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {X : ℕ → Ω → α} {Z : ℕ → Ω → β} {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i < n, AEMeasurable (X i) P) (hZ : ∀ i < n, AEMeasurable (Z i) P) :
    (directedInfoRV X Z n P).toReal = directedInfoRVReal X Z n P := by
  rw [directedInfoRV_eq_ofReal_directedInfoRVReal hX hZ,
    ENNReal.toReal_ofReal (directedInfoRVReal_nonneg hX hZ)]

end DiscreteBridge

section GeneralMatrixAndMassey

variable {Ω α β γ γ' : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ] [StandardBorelSpace γ]
  [MeasurableSpace γ'] [StandardBorelSpace γ']

omit [StandardBorelSpace γ] in
private lemma condMutualInfoRV_comp_left_equiv {α' : Type*} [MeasurableSpace α']
    [StandardBorelSpace α'] [Nonempty α'] (e : α ≃ᵐ α')
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRV (e ∘ U) V W P = condMutualInfoRV U V W P := by
  refine le_antisymm ?_ ?_
  · have h1 : e ∘ U = (fun p : α × γ ↦ e p.1) ∘ (fun ω ↦ (U ω, W ω)) := rfl
    conv_lhs => rw [h1]
    exact condMutualInfoRV_comp_left_le hU hV hW (e.measurable.comp measurable_fst)
  · have h1 : U = (fun p : α' × γ ↦ e.symm p.1) ∘ (fun ω ↦ ((e ∘ U) ω, W ω)) := by
      ext ω; simp
    conv_lhs => rw [h1]
    exact condMutualInfoRV_comp_left_le (e.measurable.aemeasurable.comp_aemeasurable hU) hV hW
      (e.symm.measurable.comp measurable_fst)

omit [StandardBorelSpace γ] in
private lemma condMutualInfoRV_comp_right_equiv {β' : Type*} [MeasurableSpace β']
    [StandardBorelSpace β'] [Nonempty β'] (e : β ≃ᵐ β')
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRV U (e ∘ V) W P = condMutualInfoRV U V W P := by
  rw [condMutualInfoRV_comm hU (e.measurable.aemeasurable.comp_aemeasurable hV) hW,
    condMutualInfoRV_comm hU hV hW]
  exact condMutualInfoRV_comp_left_equiv e hV hU hW

omit [StandardBorelSpace γ] [Nonempty α] [Nonempty β] in
private lemma measurable_mutualInfo_kernel_enn {κ : Kernel γ (α × β)} [IsFiniteKernel κ] :
    Measurable fun z ↦ mutualInfo (κ z) := by
  have heq : (fun z ↦ mutualInfo (κ z)) =
      fun z ↦ klDiv (κ z) (Kernel.prod (Kernel.fst κ) (Kernel.snd κ) z) := by
    ext z
    rw [mutualInfo_def, Kernel.prod_apply, Kernel.fst_apply, Kernel.snd_apply]
    rfl
  rw [heq]
  exact Kernel.measurable_klDiv κ (Kernel.prod (Kernel.fst κ) (Kernel.snd κ))

omit [StandardBorelSpace γ] [StandardBorelSpace γ'] in
private lemma condMutualInfoRV_comp_equiv_cond (e : γ ≃ᵐ γ')
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRV U V (e ∘ W) P = condMutualInfoRV U V W P := by
  let ρ₁ := P.map fun ω ↦ (W ω, (U ω, V ω))
  let ρ₂ := P.map fun ω ↦ ((e ∘ W) ω, (U ω, V ω))
  have : IsFiniteMeasure ρ₁ := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure ρ₂ := Measure.isFiniteMeasure_map _ _
  have hρ₂ : ρ₂ = ρ₁.map (Prod.map e id) := by
    rw [AEMeasurable.map_map_of_aemeasurable
      (e.measurable.prodMap measurable_id).aemeasurable (hW.prodMk (hU.prodMk hV))]
    rfl
  have hfst : ρ₂.fst = ρ₁.fst.map e := by
    rw [hρ₂, Measure.fst, Measure.map_map measurable_fst (e.measurable.prodMap measurable_id),
      Measure.fst, Measure.map_map e.measurable measurable_fst]
    rfl
  let κ' : Kernel γ' (α × β) := ρ₁.condKernel.comap e.symm e.symm.measurable
  have hcomp : ρ₂ = ρ₂.fst ⊗ₘ κ' := by
    rw [hfst, hρ₂]
    conv_lhs => rw [← ρ₁.disintegrate ρ₁.condKernel]
    ext s hs
    rw [Measure.map_apply (e.measurable.prodMap measurable_id) hs,
      Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) e.measurable,
      Measure.compProd_apply ((e.measurable.prodMap measurable_id) hs)]
    refine lintegral_congr fun z ↦ ?_
    simp only [κ', Kernel.comap_apply, e.symm_apply_apply]
    rfl
  have hae := eq_condKernel_of_measure_eq_compProd κ' hcomp
  have h1 : condMutualInfoRV U V (e ∘ W) P = ∫⁻ z : γ', mutualInfo (ρ₂.condKernel z) ∂ρ₂.fst :=
    condMutualInfoRV_def U V (e ∘ W) P
  have h2 : condMutualInfoRV U V W P = ∫⁻ z : γ, mutualInfo (ρ₁.condKernel z) ∂ρ₁.fst :=
    condMutualInfoRV_def U V W P
  rw [h1, h2, hfst, lintegral_map measurable_mutualInfo_kernel_enn e.measurable]
  refine lintegral_congr_ae ?_
  have hae' : ∀ᵐ z ∂ρ₁.fst, κ' (e z) = ρ₂.condKernel (e z) :=
    ae_of_ae_map e.measurable.aemeasurable (hfst ▸ hae)
  filter_upwards [hae'] with z hz
  rw [← hz]
  simp only [κ', Kernel.comap_apply, e.symm_apply_apply]

omit [StandardBorelSpace γ] in
private lemma condMutualInfoRV_prefix_right_eq_sum {U : Ω → α} {Z : ℕ → Ω → β} {W : Ω → γ}
    {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hZ : ∀ i < n, AEMeasurable (Z i) P) (hW : AEMeasurable W P) :
    condMutualInfoRV U (prefixTuple Z n) W P =
      ∑ k ∈ Finset.range n,
        condMutualInfoRV U (Z k) (fun ω ↦ (prefixTuple Z k ω, W ω)) P := by
  induction n with
  | zero =>
    have hconst : prefixTuple Z 0 = fun _ : Ω ↦ (fun i : Fin 0 ↦ (Fin.elim0 i : β)) := by
      ext ω i; exact Fin.elim0 i
    rw [hconst, condMutualInfoRV_comm hU aemeasurable_const hW,
      condMutualInfoRV_eq_zero_of_indepFun aemeasurable_const hU hW
        (indepFun_const_left _ _), Finset.sum_range_zero]
  | succ m ih =>
    have hZ_m : ∀ i < m, AEMeasurable (Z i) P := fun i hi ↦ hZ i (by omega)
    have hZm_meas : AEMeasurable (prefixTuple Z m) P := aemeasurable_prefixTuple (k := m) hZ_m
    have hcomp : prefixTuple Z (m + 1) =
        (MeasurableEquiv.prodComm.trans (prefixTupleSuccEquiv β m).symm) ∘
          fun ω ↦ (prefixTuple Z m ω, Z m ω) := by
      ext ω j
      have hswap :
          MeasurableEquiv.prodComm (prefixTuple Z m ω, Z m ω) = (Z m ω, prefixTuple Z m ω) :=
        rfl
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [MeasurableEquiv.trans_apply, hswap, prefixTuple_apply]
      · simp [MeasurableEquiv.trans_apply, hswap, prefixTuple_apply]
    rw [Finset.sum_range_succ, ← ih hZ_m, hcomp,
      condMutualInfoRV_comp_right_equiv
        (MeasurableEquiv.prodComm.trans (prefixTupleSuccEquiv β m).symm) hU
        (hZm_meas.prodMk (hZ m (Nat.lt_succ_self m))) hW,
      condMutualInfoRV_prod_right_eq_add hU hZm_meas (hZ m (Nat.lt_succ_self m)) hW]

private lemma condMutualInfoRV_prefix_succ_eq_sum_infoMatrixENN {X : ℕ → Ω → α} {Z : ℕ → Ω → β}
    {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i ≤ k, AEMeasurable (X i) P)
    (hZ : ∀ i ≤ k, AEMeasurable (Z i) P) :
    condMutualInfoRV (prefixTuple X (k + 1)) (Z k) (prefixTuple Z k) P =
      ∑ j ∈ Finset.range (k + 1), infoMatrixEntryENN X Z j k P := by
  have hXk1 : AEMeasurable (prefixTuple X (k + 1)) P :=
    aemeasurable_prefixTuple (k := k + 1) fun i hi ↦ hX i (by omega)
  have hZk : AEMeasurable (prefixTuple Z k) P :=
    aemeasurable_prefixTuple (k := k) fun i hi ↦ hZ i (by omega)
  rw [condMutualInfoRV_comm hXk1 (hZ k le_rfl) hZk,
    condMutualInfoRV_prefix_right_eq_sum (hZ k le_rfl)
      (fun i hi ↦ hX i (by omega)) hZk]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [infoMatrixEntryENN_def]
  exact condMutualInfoRV_comm (hZ k le_rfl) (hX j (by omega))
    ((aemeasurable_prefixTuple (k := j) fun i hi ↦ hX i (by omega)).prodMk hZk)

/-- **Information matrix decomposition of directed information** on standard Borel spaces:
$I_P(X^n \to Z^n) =
  \sum_{j=0}^{n-1} I_{j,j}^{X,Z} + \sum_{k=0}^{n-1} \sum_{j=0}^{k-1} I_{j,k}^{X,Z}$. -/
theorem directedInfoRV_eq_diag_add_upper {X : ℕ → Ω → α} {Z : ℕ → Ω → β} {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i < n, AEMeasurable (X i) P)
    (hZ : ∀ i < n, AEMeasurable (Z i) P) :
    directedInfoRV X Z n P =
      (∑ j ∈ Finset.range n, infoMatrixEntryENN X Z j j P) +
        ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range k, infoMatrixEntryENN X Z j k P := by
  rw [directedInfoRV_def]
  have hsum : ∀ k ∈ Finset.range n,
      condMutualInfoRV (prefixTuple X (k + 1)) (Z k) (prefixTuple Z k) P =
        infoMatrixEntryENN X Z k k P + ∑ j ∈ Finset.range k, infoMatrixEntryENN X Z j k P := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [condMutualInfoRV_prefix_succ_eq_sum_infoMatrixENN
      (fun i hi ↦ hX i (by omega)) (fun i hi ↦ hZ i (by omega)),
      Finset.sum_range_succ, add_comm]
  rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib]

/-- Instantaneous conditional mutual information lower-bounds directed information on standard
Borel spaces:
$\sum_{j=0}^{n-1} I_P(X_j; Z_j \mid X^j, Z^j) \le I_P(X^n \to Z^n)$. -/
theorem sum_diag_infoMatrixENN_le_directedInfoRV {X : ℕ → Ω → α} {Z : ℕ → Ω → β} {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i < n, AEMeasurable (X i) P)
    (hZ : ∀ i < n, AEMeasurable (Z i) P) :
    (∑ j ∈ Finset.range n, infoMatrixEntryENN X Z j j P) ≤ directedInfoRV X Z n P := by
  rw [directedInfoRV_eq_diag_add_upper hX hZ]
  exact le_add_of_nonneg_right bot_le

omit [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β] in
private lemma mutualInfoRV_comp_left_equiv {α' : Type*} [MeasurableSpace α']
    (e : α ≃ᵐ α')
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoRV (e ∘ U) V P = mutualInfoRV U V P := by
  refine le_antisymm ?_ ?_
  · exact mutualInfoRV_comp_le hU hV e.measurable measurable_id
  · have h1 : U = e.symm ∘ (e ∘ U) := by ext ω; simp
    conv_lhs => rw [h1]
    exact mutualInfoRV_comp_le (e.measurable.aemeasurable.comp_aemeasurable hU) hV
      e.symm.measurable measurable_id

omit [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β] in
private lemma mutualInfoRV_comp_right_equiv {β' : Type*} [MeasurableSpace β']
    (e : β ≃ᵐ β')
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoRV U (e ∘ V) P = mutualInfoRV U V P := by
  rw [mutualInfoRV_comm hU (e.measurable.aemeasurable.comp_aemeasurable hV),
    mutualInfoRV_comm hU hV]
  exact mutualInfoRV_comp_left_equiv e hV hU

/-- **Massey's conservation identity for directed information** on standard Borel spaces:
$I_P(X^n; Z^n) = I_P(X^n \to Z^n) + \sum_{j=0}^{n-1} I_P(Z^j; X_j \mid X^j)$. -/
theorem mutualInfoRV_prefix_eq_directedInfo_add_reverse {X : ℕ → Ω → α} {Z : ℕ → Ω → β}
    {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i < n, AEMeasurable (X i) P)
    (hZ : ∀ i < n, AEMeasurable (Z i) P) :
    mutualInfoRV (prefixTuple X n) (prefixTuple Z n) P =
      directedInfoRV X Z n P +
        ∑ j ∈ Finset.range n, condMutualInfoRV (prefixTuple Z j) (X j) (prefixTuple X j) P := by
  induction n with
  | zero =>
    have hconst : prefixTuple X 0 = fun _ : Ω ↦ (fun i : Fin 0 ↦ (Fin.elim0 i : α)) := by
      ext ω i; exact Fin.elim0 i
    rw [hconst, (mutualInfoRV_eq_zero_iff_indepFun aemeasurable_const
      (aemeasurable_prefixTuple (k := 0) fun i hi ↦ by omega)).2 (indepFun_const_left _ _),
      directedInfoRV_zero, Finset.sum_range_zero, add_zero]
  | succ m ih =>
    have hX_m : ∀ i < m, AEMeasurable (X i) P := fun i hi ↦ hX i (by omega)
    have hZ_m : ∀ i < m, AEMeasurable (Z i) P := fun i hi ↦ hZ i (by omega)
    have hXm : AEMeasurable (prefixTuple X m) P := aemeasurable_prefixTuple (k := m) hX_m
    have hZm : AEMeasurable (prefixTuple Z m) P := aemeasurable_prefixTuple (k := m) hZ_m
    have hXm1_meas : AEMeasurable (prefixTuple X (m + 1)) P :=
      aemeasurable_prefixTuple (k := m + 1) hX
    have hZm1_meas : AEMeasurable (prefixTuple Z (m + 1)) P :=
      aemeasurable_prefixTuple (k := m + 1) hZ
    have hXm_val : AEMeasurable (X m) P := hX m (Nat.lt_succ_self m)
    have hZm_val : AEMeasurable (Z m) P := hZ m (Nat.lt_succ_self m)
    have hcompX : prefixTuple X (m + 1) =
        (prefixTupleSuccEquiv α m).symm ∘ fun ω ↦ (X m ω, prefixTuple X m ω) := by
      ext ω j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [prefixTuple_apply]
      · simp [prefixTuple_apply]
    have hcompZ : prefixTuple Z (m + 1) =
        (prefixTupleSuccEquiv β m).symm ∘ fun ω ↦ (Z m ω, prefixTuple Z m ω) := by
      ext ω j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [prefixTuple_apply]
      · simp [prefixTuple_apply]
    have hcompZ_swap : prefixTuple Z (m + 1) =
        (MeasurableEquiv.prodComm.trans (prefixTupleSuccEquiv β m).symm) ∘
          fun ω ↦ (prefixTuple Z m ω, Z m ω) := by
      ext ω j
      have hswap :
          MeasurableEquiv.prodComm (prefixTuple Z m ω, Z m ω) = (Z m ω, prefixTuple Z m ω) :=
        rfl
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [MeasurableEquiv.trans_apply, hswap, prefixTuple_apply]
      · simp [MeasurableEquiv.trans_apply, hswap, prefixTuple_apply]
    have hcompX_swap : prefixTuple X (m + 1) =
        (MeasurableEquiv.prodComm.trans (prefixTupleSuccEquiv α m).symm) ∘
          fun ω ↦ (prefixTuple X m ω, X m ω) := by
      ext ω j
      have hswap :
          MeasurableEquiv.prodComm (prefixTuple X m ω, X m ω) = (X m ω, prefixTuple X m ω) :=
        rfl
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [MeasurableEquiv.trans_apply, hswap, prefixTuple_apply]
      · simp [MeasurableEquiv.trans_apply, hswap, prefixTuple_apply]
    have hMI : mutualInfoRV (prefixTuple X (m + 1)) (prefixTuple Z (m + 1)) P =
        mutualInfoRV (prefixTuple X m) (prefixTuple Z m) P +
          condMutualInfoRV (prefixTuple X m) (Z m) (prefixTuple Z m) P +
          condMutualInfoRV (X m) (prefixTuple Z m) (prefixTuple X m) P +
          condMutualInfoRV (X m) (Z m) (fun ω ↦ (prefixTuple Z m ω, prefixTuple X m ω)) P := by
      rw [hcompX, mutualInfoRV_comp_left_equiv (prefixTupleSuccEquiv α m).symm
        (hXm_val.prodMk hXm) hZm1_meas,
        mutualInfoRV_prod_left_eq_add hXm_val hZm1_meas hXm,
        hcompZ, mutualInfoRV_comp_right_equiv (prefixTupleSuccEquiv β m).symm
          hXm (hZm_val.prodMk hZm),
        mutualInfoRV_prod_right_eq_add hXm hZm_val hZm,
        ← hcompZ, hcompZ_swap, condMutualInfoRV_comp_right_equiv
          (MeasurableEquiv.prodComm.trans (prefixTupleSuccEquiv β m).symm)
          hXm_val (hZm.prodMk hZm_val) hXm,
        condMutualInfoRV_prod_right_eq_add hXm_val hZm hZm_val hXm]
      ac_rfl
    have hDI_step : condMutualInfoRV (prefixTuple X (m + 1)) (Z m) (prefixTuple Z m) P =
        condMutualInfoRV (prefixTuple X m) (Z m) (prefixTuple Z m) P +
          condMutualInfoRV (X m) (Z m) (fun ω ↦ (prefixTuple Z m ω, prefixTuple X m ω)) P := by
      rw [condMutualInfoRV_comm hXm1_meas hZm_val hZm,
        hcompX_swap, condMutualInfoRV_comp_right_equiv
          (MeasurableEquiv.prodComm.trans (prefixTupleSuccEquiv α m).symm)
          hZm_val (hXm.prodMk hXm_val) hZm,
        condMutualInfoRV_prod_right_eq_add hZm_val hXm hXm_val hZm,
        condMutualInfoRV_comm hZm_val hXm hZm,
        condMutualInfoRV_comm hZm_val hXm_val (hXm.prodMk hZm)]
      congr 1
      exact condMutualInfoRV_comp_equiv_cond MeasurableEquiv.prodComm hXm_val hZm_val
        (hZm.prodMk hXm)
    rw [hMI, ih hX_m hZ_m, directedInfoRV_succ, Finset.sum_range_succ, hDI_step,
      condMutualInfoRV_comm hXm_val hZm hXm]
    ac_rfl

/-- Directed information never exceeds block mutual information on standard Borel spaces:
$I_P(X^n \to Z^n) \le I_P(X^n; Z^n)$. -/
theorem directedInfoRV_le_mutualInfoRV {X : ℕ → Ω → α} {Z : ℕ → Ω → β} {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i < n, AEMeasurable (X i) P)
    (hZ : ∀ i < n, AEMeasurable (Z i) P) :
    directedInfoRV X Z n P ≤ mutualInfoRV (prefixTuple X n) (prefixTuple Z n) P := by
  rw [mutualInfoRV_prefix_eq_directedInfo_add_reverse hX hZ]
  exact le_add_of_nonneg_right bot_le

/-- **Causal data processing inequality for directed information** on standard Borel spaces:
if $U^{k+1}$ is conditionally independent of $Z_k$ given $(X^{k+1}, Z^k)$ at every step
$k < n$, then $I_P(U^n \to Z^n) \le I_P(X^n \to Z^n)$. -/
theorem directedInfoRV_dataProcessing_le [Nonempty γ]
    {U : ℕ → Ω → γ} {X : ℕ → Ω → α} {Z : ℕ → Ω → β} {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : ∀ i < n, AEMeasurable (U i) P) (hX : ∀ i < n, AEMeasurable (X i) P)
    (hZ : ∀ i < n, AEMeasurable (Z i) P)
    (hmarkov : ∀ k < n,
      condMutualInfoRV (prefixTuple U (k + 1)) (Z k)
        (fun ω ↦ (prefixTuple X (k + 1) ω, prefixTuple Z k ω)) P = 0) :
    directedInfoRV U Z n P ≤ directedInfoRV X Z n P := by
  rw [directedInfoRV_def, directedInfoRV_def]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hUk1 : AEMeasurable (prefixTuple U (k + 1)) P :=
    aemeasurable_prefixTuple (k := k + 1) fun i hi ↦ hU i (by omega)
  have hXk1 : AEMeasurable (prefixTuple X (k + 1)) P :=
    aemeasurable_prefixTuple (k := k + 1) fun i hi ↦ hX i (by omega)
  have hZk : AEMeasurable (Z k) P := hZ k hk
  have hZpref : AEMeasurable (prefixTuple Z k) P :=
    aemeasurable_prefixTuple (k := k) fun i hi ↦ hZ i (by omega)
  rw [condMutualInfoRV_comm hUk1 hZk hZpref, condMutualInfoRV_comm hXk1 hZk hZpref]
  exact condMutualInfoRV_le_of_condMutualInfoRV_eq_zero hZk hXk1 hUk1 hZpref
    ((condMutualInfoRV_comm hUk1 hZk (hXk1.prodMk hZpref)).symm.trans (hmarkov k hk))

end GeneralMatrixAndMassey

section GaussianWitnesses

private def stdGaussian4 : Measure (Fin 4 → ℝ) :=
  Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 1

private instance instIsProbabilityMeasureStdGaussian4 : IsProbabilityMeasure stdGaussian4 :=
  Measure.pi.instIsProbabilityMeasure _

private lemma stdGaussian4_map_eval (i : Fin 4) :
    stdGaussian4.map (fun ω : Fin 4 → ℝ ↦ ω i) = gaussianReal 0 1 := by
  change (Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 1).map (Function.eval i) = gaussianReal 0 1
  rw [Measure.pi_map_eval]
  simp [measure_univ]

private lemma iIndepFun_eval_stdGaussian4 :
    iIndepFun (fun i (ω : Fin 4 → ℝ) ↦ ω i) stdGaussian4 := by
  rw [← multiInfo_map_eq_zero_iff_iIndepFun fun i ↦ (measurable_pi_apply i).aemeasurable]
  have hmap : (stdGaussian4.map fun ω i ↦ ω i) = stdGaussian4 := Measure.map_id
  rw [hmap]
  exact multiInfo_pi _

private lemma integral_coord_stdGaussian4 (i : Fin 4) :
    ∫ ω : Fin 4 → ℝ, ω i ∂stdGaussian4 = 0 := by
  have hm : Integrable (fun x : ℝ ↦ x) (stdGaussian4.map (fun ω : Fin 4 → ℝ ↦ ω i)) := by
    rw [stdGaussian4_map_eval]
    exact (memLp_id_gaussianReal (2 : ℝ≥0)).integrable one_le_two
  rw [← integral_id_gaussianReal (μ := 0) (v := 1), ← stdGaussian4_map_eval i,
    integral_map (measurable_pi_apply i).aemeasurable hm.aestronglyMeasurable]

private lemma integral_coord_sq_stdGaussian4 (i : Fin 4) :
    ∫ ω : Fin 4 → ℝ, (ω i) ^ 2 ∂stdGaussian4 = 1 := by
  have hmem : MemLp id (2 : ℝ≥0) (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hsq : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have h0 := integral_sub_sq_eq_variance_add_sq hmem 0
    simp only [sub_zero, variance_id_gaussianReal, integral_id_gaussianReal,
      NNReal.coe_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h0
    exact h0
  have hint : Integrable (fun x : ℝ ↦ x ^ 2) (stdGaussian4.map (fun ω : Fin 4 → ℝ ↦ ω i)) := by
    rw [stdGaussian4_map_eval]
    exact hmem.integrable_sq
  rw [← hsq, ← stdGaussian4_map_eval i,
    integral_map (measurable_pi_apply i).aemeasurable hint.aestronglyMeasurable]

private lemma mutualInfoRV_coord_self_ne_zero (i : Fin 4) :
    mutualInfoRV (fun ω : Fin 4 → ℝ ↦ ω i) (fun ω ↦ ω i) stdGaussian4 ≠ 0 := by
  intro hzero
  have hi_meas : Measurable (fun ω : Fin 4 → ℝ ↦ ω i) := measurable_pi_apply i
  have hind : ProbabilityTheory.IndepFun
      (fun ω : Fin 4 → ℝ ↦ ω i) (fun ω : Fin 4 → ℝ ↦ ω i) stdGaussian4 :=
    (mutualInfoRV_eq_zero_iff_indepFun hi_meas.aemeasurable hi_meas.aemeasurable).1 hzero
  have hsq_eq : ∫ ω : Fin 4 → ℝ, (ω i) ^ 2 ∂stdGaussian4 = 0 := by
    have hmul : ∫ ω : Fin 4 → ℝ, (ω i) * (ω i) ∂stdGaussian4 =
        (∫ ω : Fin 4 → ℝ, ω i ∂stdGaussian4) * (∫ ω : Fin 4 → ℝ, ω i ∂stdGaussian4) := by
      have hmap : stdGaussian4.map (fun ω : Fin 4 → ℝ ↦ (ω i, ω i)) =
          (stdGaussian4.map (fun ω : Fin 4 → ℝ ↦ ω i)).prod
            (stdGaussian4.map (fun ω : Fin 4 → ℝ ↦ ω i)) :=
        (indepFun_iff_map_prod_eq_prod_map_map hi_meas.aemeasurable hi_meas.aemeasurable).1 hind
      have hint_id : Integrable (fun x : ℝ ↦ x)
          (stdGaussian4.map (fun ω : Fin 4 → ℝ ↦ ω i)) := by
        rw [stdGaussian4_map_eval]
        exact (memLp_id_gaussianReal (2 : ℝ≥0)).integrable one_le_two
      have hint_prod : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2)
          ((stdGaussian4.map (fun ω : Fin 4 → ℝ ↦ ω i)).prod
            (stdGaussian4.map (fun ω : Fin 4 → ℝ ↦ ω i))) :=
        hint_id.mul_prod hint_id
      have hint_prod' : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2)
          (stdGaussian4.map (fun ω : Fin 4 → ℝ ↦ (ω i, ω i))) := by
        rwa [hmap]
      calc ∫ ω : Fin 4 → ℝ, (ω i) * (ω i) ∂stdGaussian4
          = ∫ p : ℝ × ℝ, p.1 * p.2 ∂(stdGaussian4.map (fun ω : Fin 4 → ℝ ↦ (ω i, ω i))) :=
            (integral_map (hi_meas.prodMk hi_meas).aemeasurable
              hint_prod'.aestronglyMeasurable).symm
        _ = ∫ p : ℝ × ℝ, p.1 * p.2 ∂((stdGaussian4.map (fun ω : Fin 4 → ℝ ↦ ω i)).prod
              (stdGaussian4.map (fun ω : Fin 4 → ℝ ↦ ω i))) := by rw [hmap]
        _ = (∫ x : ℝ, x ∂(stdGaussian4.map (fun ω : Fin 4 → ℝ ↦ ω i))) *
              (∫ y : ℝ, y ∂(stdGaussian4.map (fun ω : Fin 4 → ℝ ↦ ω i))) :=
            integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y)
        _ = (∫ ω : Fin 4 → ℝ, ω i ∂stdGaussian4) * (∫ ω : Fin 4 → ℝ, ω i ∂stdGaussian4) := by
            rw [integral_map hi_meas.aemeasurable hint_id.aestronglyMeasurable]
    calc ∫ ω : Fin 4 → ℝ, (ω i) ^ 2 ∂stdGaussian4
        = ∫ ω : Fin 4 → ℝ, (ω i) * (ω i) ∂stdGaussian4 := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ sq (ω i))
      _ = (∫ ω : Fin 4 → ℝ, ω i ∂stdGaussian4) * (∫ ω : Fin 4 → ℝ, ω i ∂stdGaussian4) := hmul
      _ = 0 := by rw [integral_coord_stdGaussian4 i, zero_mul]
  linarith [integral_coord_sq_stdGaussian4 i]

/-- Non-vacuity witness on continuous `ℝ`-valued Gaussian processes showing that directed
information can be strictly smaller than block mutual information:
$I_P(X^2 \to Z^2) = 0 < I_P(X^2; Z^2)$. -/
theorem exists_real_directedInfo_strict_lt_mutualInfo :
    ∃ (P : Measure (Fin 4 → ℝ)) (_ : IsProbabilityMeasure P)
      (X Z : ℕ → (Fin 4 → ℝ) → ℝ),
      (∀ i < 2, Measurable (X i)) ∧ (∀ i < 2, Measurable (Z i)) ∧
      directedInfoRV X Z 2 P = 0 ∧
      0 < mutualInfoRV (prefixTuple X 2) (prefixTuple Z 2) P := by
  let X : ℕ → (Fin 4 → ℝ) → ℝ := fun k ω ↦ if k = 0 then ω 0 else ω 1
  let Z : ℕ → (Fin 4 → ℝ) → ℝ := fun k ω ↦ if k = 0 then ω 1 else ω 2
  have hX0 : X 0 = fun ω ↦ ω 0 := rfl
  have hX1 : X 1 = fun ω ↦ ω 1 := rfl
  have hZ0 : Z 0 = fun ω ↦ ω 1 := rfl
  have hZ1 : Z 1 = fun ω ↦ ω 2 := rfl
  have hX : ∀ i < 2, Measurable (X i) := fun i hi ↦ by
    interval_cases i <;> [exact measurable_pi_apply 0; exact measurable_pi_apply 1]
  have hZ : ∀ i < 2, Measurable (Z i) := fun i hi ↦ by
    interval_cases i <;> [exact measurable_pi_apply 1; exact measurable_pi_apply 2]
  have hind0 : (prefixTuple X 1) ⟂ᵢ[stdGaussian4]
      fun ω ↦ (Z 0 ω, prefixTuple Z 0 ω) := by
    have hpi := iIndepFun_eval_stdGaussian4.indepFun_finset
      ({0} : Finset (Fin 4)) ({1} : Finset (Fin 4)) (by decide)
      (fun i ↦ measurable_pi_apply i)
    let f : ((i : ({0} : Finset (Fin 4))) → ℝ) → (Fin 1 → ℝ) := fun a _ ↦ a ⟨0, by simp⟩
    let g : ((i : ({1} : Finset (Fin 4))) → ℝ) → ℝ × (Fin 0 → ℝ) :=
      fun b ↦ (b ⟨1, by simp⟩, fun i ↦ Fin.elim0 i)
    have hf : Measurable f :=
      measurable_pi_iff.2 fun _ ↦ measurable_pi_apply (⟨0, by simp⟩ : ({0} : Finset (Fin 4)))
    have hg : Measurable g :=
      (measurable_pi_apply (⟨1, by simp⟩ : ({1} : Finset (Fin 4)))).prodMk
        (measurable_pi_iff.2 fun i ↦ Fin.elim0 i)
    have hcomp := hpi.comp hf hg
    convert hcomp using 1
    · funext ω; ext i; fin_cases i; simp [f, prefixTuple_apply, hX0]
    · funext ω
      refine Prod.ext ?_ ?_
      · simp [g, hZ0]
      · ext i; exact Fin.elim0 i
  have hind1 : Z 1 ⟂ᵢ[stdGaussian4]
      fun ω ↦ (prefixTuple X 2 ω, prefixTuple Z 1 ω) := by
    have hpi := iIndepFun_eval_stdGaussian4.indepFun_finset
      ({2} : Finset (Fin 4)) ({0, 1} : Finset (Fin 4)) (by decide)
      (fun i ↦ measurable_pi_apply i)
    let f : ((i : ({2} : Finset (Fin 4))) → ℝ) → ℝ := fun a ↦ a ⟨2, by simp⟩
    let g : ((i : ({0, 1} : Finset (Fin 4))) → ℝ) → (Fin 2 → ℝ) × (Fin 1 → ℝ) :=
      fun b ↦
        (fun i ↦ if (i : ℕ) = 0 then b ⟨0, by simp⟩ else b ⟨1, by simp⟩,
         fun _ ↦ b ⟨1, by simp⟩)
    have hf : Measurable f := measurable_pi_apply (⟨2, by simp⟩ : ({2} : Finset (Fin 4)))
    have hg : Measurable g :=
      (measurable_pi_iff.2 fun i : Fin 2 ↦ by
        fin_cases i
        · exact measurable_pi_apply (⟨0, by simp⟩ : ({0, 1} : Finset (Fin 4)))
        · exact measurable_pi_apply (⟨1, by simp⟩ : ({0, 1} : Finset (Fin 4)))).prodMk
        (measurable_pi_iff.2 fun _ : Fin 1 ↦
          measurable_pi_apply (⟨1, by simp⟩ : ({0, 1} : Finset (Fin 4))))
    have hcomp := hpi.comp hf hg
    convert hcomp using 1
    · funext ω; simp [f, hZ1]
    · funext ω
      refine Prod.ext ?_ ?_
      · ext i; fin_cases i <;> simp [g, prefixTuple_apply, hX0, hX1]
      · ext i; fin_cases i; simp [g, prefixTuple_apply, hZ0]
  have hDI0 : directedInfoRV X Z 2 stdGaussian4 = 0 := by
    rw [directedInfoRV_def, Finset.sum_range_succ, Finset.sum_range_one]
    have ht0 : condMutualInfoRV (prefixTuple X 1) (Z 0) (prefixTuple Z 0) stdGaussian4 = 0 :=
      condMutualInfoRV_eq_zero_of_indepFun
        (measurable_prefixTuple (k := 1) fun i hi ↦ hX i (by omega)).aemeasurable
        (hZ 0 (by omega)).aemeasurable
        (measurable_prefixTuple (k := 0) fun i hi ↦ hZ i (by omega)).aemeasurable
        hind0
    have ht1 : condMutualInfoRV (prefixTuple X 2) (Z 1) (prefixTuple Z 1) stdGaussian4 = 0 := by
      rw [condMutualInfoRV_comm
        (measurable_prefixTuple (k := 2) hX).aemeasurable
        (hZ 1 (by omega)).aemeasurable
        (measurable_prefixTuple (k := 1) fun i hi ↦ hZ i (by omega)).aemeasurable]
      exact condMutualInfoRV_eq_zero_of_indepFun
        (hZ 1 (by omega)).aemeasurable
        (measurable_prefixTuple (k := 2) hX).aemeasurable
        (measurable_prefixTuple (k := 1) fun i hi ↦ hZ i (by omega)).aemeasurable
        hind1
    rw [ht0, ht1, add_zero]
  have hMI_pos : 0 < mutualInfoRV (prefixTuple X 2) (prefixTuple Z 2) stdGaussian4 := by
    have hle : mutualInfoRV ((fun f : Fin 2 → ℝ ↦ f (⟨1, by omega⟩ : Fin 2)) ∘ prefixTuple X 2)
        ((fun g : Fin 2 → ℝ ↦ g (⟨0, by omega⟩ : Fin 2)) ∘ prefixTuple Z 2) stdGaussian4 ≤
        mutualInfoRV (prefixTuple X 2) (prefixTuple Z 2) stdGaussian4 :=
      mutualInfoRV_comp_le
        (measurable_prefixTuple (k := 2) hX).aemeasurable
        (measurable_prefixTuple (k := 2) hZ).aemeasurable
        (measurable_pi_apply (⟨1, by omega⟩ : Fin 2))
        (measurable_pi_apply (⟨0, by omega⟩ : Fin 2))
    have hcompX1 :
        ((fun f : Fin 2 → ℝ ↦ f (⟨1, by omega⟩ : Fin 2)) ∘ prefixTuple X 2) = X 1 := rfl
    have hcompZ0 :
        ((fun g : Fin 2 → ℝ ↦ g (⟨0, by omega⟩ : Fin 2)) ∘ prefixTuple Z 2) = Z 0 := rfl
    rw [hcompX1, hcompZ0] at hle
    have hne : mutualInfoRV (X 1) (Z 0) stdGaussian4 ≠ 0 := mutualInfoRV_coord_self_ne_zero 1
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hne) hle
  exact ⟨stdGaussian4, inferInstance, X, Z, hX, hZ, hDI0, hMI_pos⟩

/-- Non-vacuity witness on continuous `ℝ`-valued Gaussian processes showing that the diagonal
instantaneous conditional mutual information sum can be strictly smaller than directed information:
$\sum_{j=0}^1 I_{j,j}^{X,Z} = 0 < I_P(X^2 \to Z^2)$. -/
theorem exists_real_diag_strict_lt_directedInfo :
    ∃ (P : Measure (Fin 4 → ℝ)) (_ : IsProbabilityMeasure P)
      (X Z : ℕ → (Fin 4 → ℝ) → ℝ),
      (∀ i < 2, Measurable (X i)) ∧ (∀ i < 2, Measurable (Z i)) ∧
      (∑ j ∈ Finset.range 2, infoMatrixEntryENN X Z j j P) = 0 ∧
      0 < directedInfoRV X Z 2 P := by
  let X : ℕ → (Fin 4 → ℝ) → ℝ := fun k ω ↦ if k = 0 then ω 0 else ω 1
  let Z : ℕ → (Fin 4 → ℝ) → ℝ := fun k ω ↦ if k = 0 then ω 2 else ω 0
  have hX0 : X 0 = fun ω ↦ ω 0 := rfl
  have hX1 : X 1 = fun ω ↦ ω 1 := rfl
  have hZ0 : Z 0 = fun ω ↦ ω 2 := rfl
  have hZ1 : Z 1 = fun ω ↦ ω 0 := rfl
  have hX : ∀ i < 2, Measurable (X i) := fun i hi ↦ by
    interval_cases i <;> [exact measurable_pi_apply 0; exact measurable_pi_apply 1]
  have hZ : ∀ i < 2, Measurable (Z i) := fun i hi ↦ by
    interval_cases i <;> [exact measurable_pi_apply 2; exact measurable_pi_apply 0]
  have hind0 : X 0 ⟂ᵢ[stdGaussian4] fun ω ↦ (Z 0 ω, (prefixTuple X 0 ω, prefixTuple Z 0 ω)) := by
    have hpi := iIndepFun_eval_stdGaussian4.indepFun_finset
      ({0} : Finset (Fin 4)) ({2} : Finset (Fin 4)) (by decide)
      (fun i ↦ measurable_pi_apply i)
    let f : ((i : ({0} : Finset (Fin 4))) → ℝ) → ℝ := fun a ↦ a ⟨0, by simp⟩
    let g : ((i : ({2} : Finset (Fin 4))) → ℝ) → ℝ × ((Fin 0 → ℝ) × (Fin 0 → ℝ)) :=
      fun b ↦ (b ⟨2, by simp⟩, (fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i))
    have hf : Measurable f := measurable_pi_apply (⟨0, by simp⟩ : ({0} : Finset (Fin 4)))
    have hg : Measurable g :=
      (measurable_pi_apply (⟨2, by simp⟩ : ({2} : Finset (Fin 4)))).prodMk
        ((measurable_pi_iff.2 fun i : Fin 0 ↦ Fin.elim0 i).prodMk
          (measurable_pi_iff.2 fun i : Fin 0 ↦ Fin.elim0 i))
    have hcomp := hpi.comp hf hg
    convert hcomp using 1
    · funext ω; simp [f, hX0]
    · funext ω
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [g, hZ0]
      · ext i; exact Fin.elim0 i
      · ext i; exact Fin.elim0 i
  have hind1 : X 1 ⟂ᵢ[stdGaussian4] fun ω ↦ (Z 1 ω, (prefixTuple X 1 ω, prefixTuple Z 1 ω)) := by
    have hpi := iIndepFun_eval_stdGaussian4.indepFun_finset
      ({1} : Finset (Fin 4)) ({0, 2} : Finset (Fin 4)) (by decide)
      (fun i ↦ measurable_pi_apply i)
    let f : ((i : ({1} : Finset (Fin 4))) → ℝ) → ℝ := fun a ↦ a ⟨1, by simp⟩
    let g : ((i : ({0, 2} : Finset (Fin 4))) → ℝ) → ℝ × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
      fun b ↦ (b ⟨0, by simp⟩,
        (fun _ ↦ b ⟨0, by simp⟩, fun _ ↦ b ⟨2, by simp⟩))
    have hf : Measurable f := measurable_pi_apply (⟨1, by simp⟩ : ({1} : Finset (Fin 4)))
    have hg : Measurable g :=
      (measurable_pi_apply (⟨0, by simp⟩ : ({0, 2} : Finset (Fin 4)))).prodMk
        ((measurable_pi_iff.2 fun _ : Fin 1 ↦
          measurable_pi_apply (⟨0, by simp⟩ : ({0, 2} : Finset (Fin 4)))).prodMk
          (measurable_pi_iff.2 fun _ : Fin 1 ↦
            measurable_pi_apply (⟨2, by simp⟩ : ({0, 2} : Finset (Fin 4)))))
    have hcomp := hpi.comp hf hg
    convert hcomp using 1
    · funext ω; simp [f, hX1]
    · funext ω
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [g, hZ1]
      · ext i; fin_cases i; simp [g, prefixTuple_apply, hX0]
      · ext i; fin_cases i; simp [g, prefixTuple_apply, hZ0]
  have hdiag0 : (∑ j ∈ Finset.range 2, infoMatrixEntryENN X Z j j stdGaussian4) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, infoMatrixEntryENN_def, infoMatrixEntryENN_def]
    have hd0 : condMutualInfoRV (X 0) (Z 0)
        (fun ω ↦ (prefixTuple X 0 ω, prefixTuple Z 0 ω)) stdGaussian4 = 0 :=
      condMutualInfoRV_eq_zero_of_indepFun
        (hX 0 (by omega)).aemeasurable (hZ 0 (by omega)).aemeasurable
        ((measurable_prefixTuple (k := 0) fun i hi ↦ hX i (by omega)).prodMk
          (measurable_prefixTuple (k := 0) fun i hi ↦ hZ i (by omega))).aemeasurable
        hind0
    have hd1 : condMutualInfoRV (X 1) (Z 1)
        (fun ω ↦ (prefixTuple X 1 ω, prefixTuple Z 1 ω)) stdGaussian4 = 0 :=
      condMutualInfoRV_eq_zero_of_indepFun
        (hX 1 (by omega)).aemeasurable (hZ 1 (by omega)).aemeasurable
        ((measurable_prefixTuple (k := 1) fun i hi ↦ hX i (by omega)).prodMk
          (measurable_prefixTuple (k := 1) fun i hi ↦ hZ i (by omega))).aemeasurable
        hind1
    rw [hd0, hd1, add_zero]
  have hDI_pos : 0 < directedInfoRV X Z 2 stdGaussian4 := by
    have hle1 : condMutualInfoRV (X 0) (Z 1) (prefixTuple Z 1) stdGaussian4 ≤
        condMutualInfoRV (prefixTuple X 2) (Z 1) (prefixTuple Z 1) stdGaussian4 := by
      have hcomp : X 0 = (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ p.1 ⟨0, by omega⟩) ∘
          fun ω ↦ (prefixTuple X 2 ω, prefixTuple Z 1 ω) := rfl
      rw [hcomp]
      exact condMutualInfoRV_comp_left_le (P := stdGaussian4)
        (measurable_prefixTuple (k := 2) hX).aemeasurable
        (hZ 1 (by omega)).aemeasurable
        (measurable_prefixTuple (k := 1) fun i hi ↦ hZ i (by omega)).aemeasurable
        ((measurable_pi_apply ⟨0, by omega⟩).comp measurable_fst)
    have hind_X0_Z1 : (X 0) ⟂ᵢ[stdGaussian4] (prefixTuple Z 1) := by
      have hpi := iIndepFun_eval_stdGaussian4.indepFun_finset
        ({0} : Finset (Fin 4)) ({2} : Finset (Fin 4)) (by decide)
        (fun i ↦ measurable_pi_apply i)
      let f : ((i : ({0} : Finset (Fin 4))) → ℝ) → ℝ := fun a ↦ a ⟨0, by simp⟩
      let g : ((i : ({2} : Finset (Fin 4))) → ℝ) → (Fin 1 → ℝ) :=
        fun b _ ↦ b ⟨2, by simp⟩
      have hcomp := hpi.comp (measurable_pi_apply (⟨0, by simp⟩ : ({0} : Finset (Fin 4))))
        (measurable_pi_iff.2 fun _ : Fin 1 ↦
          measurable_pi_apply (⟨2, by simp⟩ : ({2} : Finset (Fin 4))))
      convert hcomp using 1
      · funext ω; simp [hX0]
      · funext ω; ext i; fin_cases i; simp [prefixTuple_apply, hZ0]
    have hle0 : mutualInfoRV (X 0) (Z 1) stdGaussian4 ≤
        condMutualInfoRV (X 0) (Z 1) (prefixTuple Z 1) stdGaussian4 :=
      mutualInfoRV_le_condMutualInfoRV_of_indepFun
        (hX 0 (by omega)).aemeasurable
        (hZ 1 (by omega)).aemeasurable
        (measurable_prefixTuple (k := 1) fun i hi ↦ hZ i (by omega)).aemeasurable
        hind_X0_Z1
    have hne : mutualInfoRV (X 0) (Z 1) stdGaussian4 ≠ 0 := mutualInfoRV_coord_self_ne_zero 0
    have hterm_pos : 0 < condMutualInfoRV (prefixTuple X 2) (Z 1) (prefixTuple Z 1) stdGaussian4 :=
      lt_of_lt_of_le ((pos_iff_ne_zero.mpr hne).trans_le hle0) hle1
    rw [directedInfoRV_def, Finset.sum_range_succ]
    exact lt_of_lt_of_le hterm_pos le_add_self
  exact ⟨stdGaussian4, inferInstance, X, Z, hX, hZ, hdiag0, hDI_pos⟩

end GaussianWitnesses

end InformationTheory
end
