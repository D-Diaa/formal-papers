module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.AnchoredVariation
public import PaperLib.NumberTheory.BracketingCover.Discrepancy

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Koksma–Hlawka Inequalities and Boundary Sharpness on the Unit Cube

This module establishes the Hlawka–Zaremba / Koksma–Hlawka quadrature error bound for anchored
integral extensions `QMC.anchoredExtension` and for mixed `C^1` functions (`QMC.IsMixedSmooth 1`)
over point sets in the half-open unit cube `[0, 1)^s` (`PaperLib.MeasureTheory.unitCube s`),
together with a
concrete two-dimensional counterexample proving that the `[0, 1)^s` hypothesis cannot be relaxed to
the closed cube `[0, 1]^s` (`QMC.unitCube s`), under standard Lean axioms.

## Main declarations

- `QMC.abs_cubeIntegral_sub_qmcEstimator_anchoredExtension_le`: Koksma–Hlawka bound for
  `anchoredExtension g₀ c f` on `P : Fin n → Fin s → ℝ` in `PaperLib.MeasureTheory.unitCube s`.
- `QMC.abs_cubeIntegral_sub_qmcEstimator_le`: classical Koksma–Hlawka bound for mixed `C^1`
  functions `IsMixedSmooth 1 g` on `PaperLib.MeasureTheory.unitCube s`.
- `QMC.exists_koksmaHlawka_counterexample_of_mem_Icc`: sharpness counterexample on `[0, 1]^2` when
  a quadrature node lies on the upper boundary `x_1 = 1`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators Topology

namespace QMC

private lemma isProb_restrict_Icc :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

private lemma integrable_mul_of_abs_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {k g : α → ℝ} (hk_meas : Measurable k) (hk_le : ∀ x, |k x| ≤ 1) (hg : Integrable g μ) :
    Integrable (fun x ↦ k x * g x) μ := by
  refine hg.norm.mono' (hk_meas.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hk_le x)

private lemma measurable_prod_le {s : ℕ} (S : Finset (Fin s)) (c : Fin s → ℝ) :
    Measurable (fun z : Fin s → ℝ ↦ ∏ j ∈ S, if c j ≤ z j then (1 : ℝ) else 0) :=
  Finset.measurable_prod S fun j _ ↦
    Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply j))
      measurable_const measurable_const

private lemma abs_prod_le_le_one {s : ℕ} (S : Finset (Fin s)) (c z : Fin s → ℝ) :
    |∏ j ∈ S, if c j ≤ z j then (1 : ℝ) else 0| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ by split_ifs <;> norm_num

private lemma abs_prod_lt_le_one {s : ℕ} (S : Finset (Fin s)) (t z : Fin s → ℝ) :
    |∏ j ∈ S, if t j < z j then (1 : ℝ) else 0| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ by split_ifs <;> norm_num

private lemma sum_finset_subset_comm {s : ℕ} {M : Type*} [AddCommMonoid M]
    (F : Finset (Fin s) → Finset (Fin s) → M) :
    ∑ v ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
      ∑ u ∈ Finset.univ.filter (fun u ↦ v ⊆ u), F v u =
    ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
      ∑ v ∈ u.powerset.erase ∅, F v u := by
  classical
  have rewrite_lhs :
      (∑ v ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
        ∑ u ∈ Finset.univ.filter (fun u ↦ v ⊆ u), F v u) =
      ∑ v ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
        ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
          if v ⊆ u then F v u else 0 := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [← Finset.sum_filter]; congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun hvu ↦ ⟨fun hemp ↦ (Finset.mem_erase.mp hv).1
      (Finset.subset_empty.mp (hemp ▸ hvu)), hvu⟩, fun ⟨_, hvu⟩ ↦ hvu⟩
  have rewrite_rhs :
      (∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
        ∑ v ∈ u.powerset.erase ∅, F v u) =
      ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
        ∑ v ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
          if v ⊆ u then F v u else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter]; congr 1; ext v
    simp [Finset.mem_erase, Finset.mem_powerset]
  rw [rewrite_lhs, rewrite_rhs, Finset.sum_comm]

private lemma integral_prod_lt_uniformCubeMeasure {s : ℕ} (v : Finset (Fin s))
    {x : Fin s → ℝ} (hx : x ∈ Set.Icc (0 : Fin s → ℝ) 1) :
    ∫ t, (∏ j ∈ v, if t j < x j then (1 : ℝ) else 0) ∂ProbabilityTheory.uniformCubeMeasure s =
      ∏ j ∈ v, x j := by
  classical
  have := isProb_restrict_Icc
  have h1d : ∀ a ∈ Set.Icc (0 : ℝ) 1,
      ∫ r in Set.Icc (0 : ℝ) 1, (if r < a then (1 : ℝ) else 0) = a := fun a ha ↦ by
    have heq : (fun r : ℝ ↦ if r < a then (1 : ℝ) else 0) =
        Set.indicator (Set.Iio a) (fun _ ↦ (1 : ℝ)) := funext fun r ↦ by simp [Set.indicator]
    have hinter : Set.Iio a ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 a := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans ha.2⟩⟩
    rw [heq, setIntegral_indicator measurableSet_Iio, Set.inter_comm, hinter, setIntegral_const,
      smul_eq_mul, mul_one, measureReal_def, Real.volume_Ico,
      ENNReal.toReal_ofReal (by linarith [ha.1]), sub_zero]
  have hprod_eq : (fun t : Fin s → ℝ ↦ ∏ j ∈ v, if t j < x j then (1 : ℝ) else 0) =
      fun t ↦ ∏ j : Fin s, (if j ∈ v then (if t j < x j then (1 : ℝ) else 0) else 1) := by
    ext t; rw [← Finset.prod_filter]; congr 1; ext j; simp
  rw [hprod_eq, ProbabilityTheory.uniformCubeMeasure_def,
    MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun j (r : ℝ) ↦ if j ∈ v then (if r < x j then (1 : ℝ) else 0) else 1)]
  calc ∏ i : Fin s, ∫ r, (if i ∈ v then if r < x i then (1 : ℝ) else 0 else 1)
          ∂(volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
      = ∏ i : Fin s, if i ∈ v then x i else 1 := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hiv : i ∈ v
        · simp only [hiv, ↓reduceIte]; exact h1d (x i) ⟨hx.1 i, hx.2 i⟩
        · simp [hiv]
    _ = ∏ j ∈ v, x j := by rw [← Finset.prod_filter]; congr 1; ext j; simp

private lemma integrable_coordGlue_slice_prod {s : ℕ} (u v : Finset (Fin s)) (c : Fin s → ℝ)
    {h : (Fin s → ℝ) → ℝ}
    (hh : Integrable (fun z ↦ h (coordGlue u z c)) (ProbabilityTheory.uniformCubeMeasure s)) :
    Integrable (fun x ↦ ∫ w, (∏ j ∈ u \ v, if c j ≤ w j then (1 : ℝ) else 0) *
        h (coordGlue u (coordGlue v x w) c) ∂ProbabilityTheory.uniformCubeMeasure s)
      (ProbabilityTheory.uniformCubeMeasure s) := by
  have hbase := integrable_mul_of_abs_le_one (measurable_prod_le (u \ v) c)
    (abs_prod_le_le_one (u \ v) c) hh
  have hcomp := (measurePreserving_coordGlue_prod v).integrable_comp_of_integrable hbase
  have hcongr : (fun p : (Fin s → ℝ) × (Fin s → ℝ) ↦
      (∏ j ∈ u \ v, if c j ≤ (coordGlue v p.1 p.2) j then (1 : ℝ) else 0) *
        h (coordGlue u (coordGlue v p.1 p.2) c)) =
      fun p ↦ (∏ j ∈ u \ v, if c j ≤ p.2 j then (1 : ℝ) else 0) *
        h (coordGlue u (coordGlue v p.1 p.2) c) := by
    ext p; congr 1; exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]
  exact (hcomp.congr (Filter.Eventually.of_forall (congrFun hcongr))).integral_prod_left

/-- **Hlawka–Zaremba / Koksma–Hlawka Inequality for Anchored Extensions**: for any anchor
`c ∈ QMC.unitCube s`, integrable candidate mixed-derivative family `f`, `0 < n`, and point set
`P : Fin n → Fin s → ℝ` in `[0, 1)^s` (`PaperLib.MeasureTheory.unitCube s`), the quadrature error of
`anchoredExtension g₀ c f` is bounded by its Hardy–Krause variation times
`NumberTheory.BracketingCover.starDiscrepancy P`. -/
theorem abs_cubeIntegral_sub_qmcEstimator_anchoredExtension_le {s n : ℕ} (hn : 0 < n)
    {P : Fin n → Fin s → ℝ} (hP : ∀ i, P i ∈ PaperLib.MeasureTheory.unitCube s)
    (g₀ : ℝ) {c : Fin s → ℝ} (hc : c ∈ unitCube s)
    {f : Finset (Fin s) → (Fin s → ℝ) → ℝ}
    (hf : ∀ u ∈ Finset.univ.erase ∅,
      Integrable (fun z ↦ f u (coordGlue u z c)) (ProbabilityTheory.uniformCubeMeasure s)) :
    |cubeIntegral (anchoredExtension g₀ c f) - qmcEstimator P (anchoredExtension g₀ c f)| ≤
      hardyKrauseVariation (anchoredExtension g₀ c f) *
        NumberTheory.BracketingCover.starDiscrepancy P := by
  classical
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnr_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hB_meas : ∀ (S : Finset (Fin s)) (t : Fin s → ℝ), Measurable (fun z : Fin s → ℝ ↦
      ∏ j ∈ S, if t j < z j then (1 : ℝ) else 0) := fun S t ↦
    Finset.measurable_prod S fun j _ ↦
      Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply j))
        measurable_const measurable_const
  have hterm_int : ∀ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
      ∀ (v : Finset (Fin s)) (t : Fin s → ℝ),
        Integrable (fun z ↦ (-1 : ℝ) ^ v.card *
          (∏ j ∈ u \ v, if c j ≤ z j then (1 : ℝ) else 0) *
          (∏ j ∈ v, if t j < z j then (1 : ℝ) else 0) * f u (coordGlue u z c))
          (ProbabilityTheory.uniformCubeMeasure s) := fun u hu v t ↦ by
    have h1 := integrable_mul_of_abs_le_one (measurable_prod_le (u \ v) c)
      (abs_prod_le_le_one (u \ v) c)
      (integrable_mul_of_abs_le_one (hB_meas v t) (abs_prod_lt_le_one v t) (hf u hu))
    simpa only [mul_assoc] using h1.const_mul ((-1 : ℝ) ^ v.card)
  let c₀ : ℝ := g₀ + ∑ u ∈ Finset.univ.erase ∅,
    ∫ z, (∏ j ∈ u, if c j ≤ z j then (1 : ℝ) else 0) * f u (coordGlue u z c)
      ∂ProbabilityTheory.uniformCubeMeasure s
  let Dv : Finset (Fin s) → (Fin s → ℝ) → ℝ := fun v x ↦
    ∑ u ∈ Finset.univ.filter (fun u ↦ v ⊆ u),
      ∫ w, (∏ j ∈ u \ v, if c j ≤ w j then (1 : ℝ) else 0) *
        f u (coordGlue u (coordGlue v x w) c) ∂ProbabilityTheory.uniformCubeMeasure s
  have hDv_int : ∀ v ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
      Integrable (Dv v) (ProbabilityTheory.uniformCubeMeasure s) := fun v hv ↦ by
    refine integrable_finsetSum _ fun u hu ↦ ?_
    have hu_ne : u ≠ ∅ := fun hemp ↦
      (Finset.mem_erase.mp hv).1 (Finset.subset_empty.mp (hemp ▸ (Finset.mem_filter.mp hu).2))
    exact integrable_coordGlue_slice_prod u v c
      (hf u (Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_univ _⟩))
  have hexp_t : ∀ t : Fin s → ℝ,
      anchoredExtension g₀ c f t =
        c₀ + ∑ v ∈ Finset.univ.erase ∅, (-1 : ℝ) ^ v.card *
          ∫ x, (∏ j ∈ v, if t j < x j then (1 : ℝ) else 0) * Dv v x
            ∂ProbabilityTheory.uniformCubeMeasure s := fun t ↦ by
    rw [anchoredExtension_apply]
    have hu_exp : ∀ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
        orientedBoxIntegral u c t (f u) =
          (∫ z, (∏ j ∈ u, if c j ≤ z j then (1 : ℝ) else 0) * f u (coordGlue u z c)
            ∂ProbabilityTheory.uniformCubeMeasure s) +
          ∑ v ∈ u.powerset.erase ∅,
            ∫ z, (-1 : ℝ) ^ v.card * (∏ j ∈ u \ v, if c j ≤ z j then (1 : ℝ) else 0) *
              (∏ j ∈ v, if t j < z j then (1 : ℝ) else 0) * f u (coordGlue u z c)
              ∂ProbabilityTheory.uniformCubeMeasure s := fun u hu ↦ by
      rw [orientedBoxIntegral_def]
      have hfn : (fun z : Fin s → ℝ ↦
          (∏ j ∈ u, ((if c j ≤ z j then (1 : ℝ) else 0) - (if t j < z j then (1 : ℝ) else 0))) *
            f u (coordGlue u z c)) =
          fun z ↦ ∑ v ∈ u.powerset, (-1 : ℝ) ^ v.card *
            (∏ j ∈ u \ v, if c j ≤ z j then (1 : ℝ) else 0) *
            (∏ j ∈ v, if t j < z j then (1 : ℝ) else 0) * f u (coordGlue u z c) := by
        ext z; rw [Finset.prod_sub, Finset.sum_mul]
      rw [hfn, integral_finsetSum _ (fun v _ ↦ hterm_int u hu v t),
        ← Finset.add_sum_erase u.powerset _ (Finset.empty_mem_powerset u)]
      simp
    rw [Finset.sum_congr rfl hu_exp, Finset.sum_add_distrib, ← add_assoc]
    congr 1; rw [← sum_finset_subset_comm]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv_ne : v ≠ ∅ := (Finset.mem_erase.mp hv).1
    have hsplit_v : ∀ u ∈ Finset.univ.filter (fun u : Finset (Fin s) ↦ v ⊆ u),
        (∫ z, (-1 : ℝ) ^ v.card * (∏ j ∈ u \ v, if c j ≤ z j then (1 : ℝ) else 0) *
          (∏ j ∈ v, if t j < z j then (1 : ℝ) else 0) * f u (coordGlue u z c)
          ∂ProbabilityTheory.uniformCubeMeasure s) =
        (-1 : ℝ) ^ v.card * ∫ x, (∏ j ∈ v, if t j < x j then (1 : ℝ) else 0) *
          (∫ w, (∏ j ∈ u \ v, if c j ≤ w j then (1 : ℝ) else 0) *
            f u (coordGlue u (coordGlue v x w) c) ∂ProbabilityTheory.uniformCubeMeasure s)
          ∂ProbabilityTheory.uniformCubeMeasure s := fun u hu ↦ by
      have hu_ne : u ≠ ∅ := fun hemp ↦
        hv_ne (Finset.subset_empty.mp (hemp ▸ (Finset.mem_filter.mp hu).2))
      rw [integral_uniformCubeMeasure_coordGlue v
          (hterm_int u (Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_univ _⟩) v t),
        ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      have hpull : ∀ w : Fin s → ℝ,
          (-1 : ℝ) ^ v.card * (∏ j ∈ u \ v, if c j ≤ (coordGlue v x w) j then (1 : ℝ) else 0) *
            (∏ j ∈ v, if t j < (coordGlue v x w) j then (1 : ℝ) else 0) *
            f u (coordGlue u (coordGlue v x w) c) =
          ((-1 : ℝ) ^ v.card * ∏ j ∈ v, if t j < x j then (1 : ℝ) else 0) *
            ((∏ j ∈ u \ v, if c j ≤ w j then (1 : ℝ) else 0) *
              f u (coordGlue u (coordGlue v x w) c)) := fun w ↦ by
        have hp1 : (∏ j ∈ u \ v, if c j ≤ (coordGlue v x w) j then (1 : ℝ) else 0) =
            ∏ j ∈ u \ v, if c j ≤ w j then (1 : ℝ) else 0 :=
          Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]
        have hp2 : (∏ j ∈ v, if t j < (coordGlue v x w) j then (1 : ℝ) else 0) =
            ∏ j ∈ v, if t j < x j then (1 : ℝ) else 0 :=
          Finset.prod_congr rfl fun j hj ↦ by simp [hj]
        rw [hp1, hp2]; ring
      simp_rw [hpull]; rw [integral_const_mul]; ring
    rw [Finset.sum_congr rfl hsplit_v, ← Finset.mul_sum]; congr 1
    have hint_xu : ∀ u ∈ Finset.univ.filter (fun u : Finset (Fin s) ↦ v ⊆ u),
        Integrable (fun x ↦ (∏ j ∈ v, if t j < x j then (1 : ℝ) else 0) *
          (∫ w, (∏ j ∈ u \ v, if c j ≤ w j then (1 : ℝ) else 0) *
            f u (coordGlue u (coordGlue v x w) c) ∂ProbabilityTheory.uniformCubeMeasure s))
          (ProbabilityTheory.uniformCubeMeasure s) := fun u hu ↦ by
      have hu_ne : u ≠ ∅ := fun hemp ↦
        hv_ne (Finset.subset_empty.mp (hemp ▸ (Finset.mem_filter.mp hu).2))
      exact integrable_mul_of_abs_le_one (hB_meas v t) (abs_prod_lt_le_one v t)
        (integrable_coordGlue_slice_prod u v c
          (hf u (Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_univ _⟩)))
    rw [← integral_finsetSum _ hint_xu]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (Finset.mul_sum _ _ _).symm)
  have htx_int : ∀ v ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
      Integrable (fun tx : (Fin s → ℝ) × (Fin s → ℝ) ↦
        (∏ j ∈ v, if tx.1 j < tx.2 j then (1 : ℝ) else 0) * Dv v tx.2)
        ((ProbabilityTheory.uniformCubeMeasure s).prod (ProbabilityTheory.uniformCubeMeasure s)) :=
    fun v hv ↦ integrable_mul_of_abs_le_one
      (Finset.measurable_prod v fun j _ ↦ Measurable.ite
        (measurableSet_lt ((measurable_pi_apply j).comp measurable_fst)
          ((measurable_pi_apply j).comp measurable_snd)) measurable_const measurable_const)
      (fun tx ↦ abs_prod_lt_le_one v tx.1 tx.2)
      ((hDv_int v hv).comp_snd _)
  have hcube_eq : cubeIntegral (anchoredExtension g₀ c f) =
      c₀ + ∑ v ∈ Finset.univ.erase ∅, (-1 : ℝ) ^ v.card *
        ∫ x, (∫ t, (∏ j ∈ v, if t j < x j then (1 : ℝ) else 0)
            ∂ProbabilityTheory.uniformCubeMeasure s) * Dv v x
          ∂ProbabilityTheory.uniformCubeMeasure s := by
    rw [cubeIntegral_def]; simp_rw [hexp_t]
    have hv_t_int : ∀ v ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
        Integrable (fun t ↦ (-1 : ℝ) ^ v.card *
          ∫ x, (∏ j ∈ v, if t j < x j then (1 : ℝ) else 0) * Dv v x
            ∂ProbabilityTheory.uniformCubeMeasure s)
          (ProbabilityTheory.uniformCubeMeasure s) := fun v hv ↦
      ((htx_int v hv).integral_prod_left).const_mul _
    rw [integral_add (integrable_const c₀) (integrable_finsetSum _ hv_t_int),
      integral_const, probReal_univ, one_smul, integral_finsetSum _ hv_t_int]
    congr 1; refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [integral_const_mul]; congr 1
    rw [← integral_prod _ (htx_int v hv), ← integral_prod_swap,
      integral_prod (fun z : (Fin s → ℝ) × (Fin s → ℝ) ↦
        (∏ j ∈ v, if z.swap.1 j < z.swap.2 j then (1 : ℝ) else 0) * Dv v z.swap.2)
        (htx_int v hv).swap]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Prod.swap]; simp_rw [mul_comm _ (Dv v x)]
    exact integral_smul (Dv v x) (fun y : Fin s → ℝ ↦ ∏ j ∈ v, if y j < x j then (1 : ℝ) else 0)
  have hqmc_eq : qmcEstimator P (anchoredExtension g₀ c f) =
      c₀ + ∑ v ∈ Finset.univ.erase ∅, (-1 : ℝ) ^ v.card *
        ∫ x, ((n : ℝ)⁻¹ * ∑ i : Fin n, ∏ j ∈ v, if P i j < x j then (1 : ℝ) else 0) * Dv v x
          ∂ProbabilityTheory.uniformCubeMeasure s := by
    rw [qmcEstimator_def]; simp_rw [hexp_t]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hnr]
    congr 1; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    simp_rw [← Finset.mul_sum]; rw [← mul_assoc, mul_comm (n : ℝ)⁻¹, mul_assoc]; congr 1
    rw [← integral_finsetSum _ fun i _ ↦
      integrable_mul_of_abs_le_one (hB_meas v (P i)) (abs_prod_lt_le_one v (P i)) (hDv_int v hv),
      ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [← Finset.sum_mul, mul_assoc])
  rw [hcube_eq, hqmc_eq, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hv_bound : ∀ v ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
      |(-1 : ℝ) ^ v.card *
          (∫ x, (∫ t, (∏ j ∈ v, if t j < x j then (1 : ℝ) else 0)
              ∂ProbabilityTheory.uniformCubeMeasure s) * Dv v x
            ∂ProbabilityTheory.uniformCubeMeasure s) -
        (-1 : ℝ) ^ v.card *
          (∫ x, ((n : ℝ)⁻¹ * ∑ i : Fin n, ∏ j ∈ v, if P i j < x j then (1 : ℝ) else 0) * Dv v x
            ∂ProbabilityTheory.uniformCubeMeasure s)| ≤
      subcubeIntegral v (fun t ↦ |mixedPartialDeriv (firstOrderMultiIndex v)
        (anchoredExtension g₀ c f) t|) * NumberTheory.BracketingCover.starDiscrepancy P :=
    fun v hv ↦ by
      rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hi_lhs : Integrable (fun x ↦
          (∫ t, (∏ j ∈ v, if t j < x j then (1 : ℝ) else 0)
            ∂ProbabilityTheory.uniformCubeMeasure s) * Dv v x)
          (ProbabilityTheory.uniformCubeMeasure s) :=
        ((htx_int v hv).swap).integral_prod_left.congr (Filter.Eventually.of_forall fun x ↦ by
          dsimp only [Function.comp_def, Prod.swap]; simp_rw [mul_comm _ (Dv v x)]
          exact integral_smul (Dv v x)
            (fun y : Fin s → ℝ ↦ ∏ j ∈ v, if y j < x j then (1 : ℝ) else 0))
      have hi_rhs : Integrable (fun x ↦
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ∏ j ∈ v, if P i j < x j then (1 : ℝ) else 0) * Dv v x)
          (ProbabilityTheory.uniformCubeMeasure s) :=
        integrable_mul_of_abs_le_one
          (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hB_meas v (P i)))
          (fun x ↦ by
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hnr_pos.le)]
            have hsum_le : |∑ i : Fin n, ∏ j ∈ v, if P i j < x j then (1 : ℝ) else 0| ≤ n :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                ((Finset.sum_le_sum fun i _ ↦ abs_prod_lt_le_one v (P i) x).trans_eq (by simp))
            calc (n : ℝ)⁻¹ * |∑ i : Fin n, ∏ j ∈ v, if P i j < x j then (1 : ℝ) else 0|
                ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hnr_pos.le)
              _ = 1 := inv_mul_cancel₀ hnr)
          (hDv_int v hv)
      rw [← integral_sub hi_lhs hi_rhs, ← Real.norm_eq_abs]
      have hae_Dv : Dv v =ᵐ[ProbabilityTheory.uniformCubeMeasure s] fun z ↦
          mixedPartialDeriv (firstOrderMultiIndex v) (anchoredExtension g₀ c f)
            (coordGlue v z 1) :=
        (ae_mixedPartialDeriv_anchoredExtension g₀ hc hf hv).mono fun _ h ↦ h.symm
      refine (norm_integral_le_of_norm_le
        ((((hDv_int v hv).congr hae_Dv).abs).mul_const _) ?_).trans_eq
        (by rw [integral_mul_const, subcubeIntegral_def])
      filter_upwards [ProbabilityTheory.ae_mem_Icc_uniformCubeMeasure s, hae_Dv] with x hx hDv_eq
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul, hDv_eq, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      let y : Fin s → ℝ := coordGlue v x 1
      have hy_Icc : y ∈ Set.Icc (0 : Fin s → ℝ) 1 :=
        ⟨fun j ↦ by simp only [y, coordGlue_apply]; split_ifs <;> [exact hx.1 j; exact zero_le_one],
         fun j ↦ by simp only [y, coordGlue_apply]; split_ifs <;> [exact hx.2 j; exact le_rfl]⟩
      have hvol_eq : (∫ t, (∏ j ∈ v, if t j < x j then (1 : ℝ) else 0)
          ∂ProbabilityTheory.uniformCubeMeasure s) =
          volume.real (NumberTheory.Discrepancy.axisBox 0 y) := by
        rw [integral_prod_lt_uniformCubeMeasure v hx,
          NumberTheory.Discrepancy.volume_real_axisBox_zero hy_Icc.1]
        symm
        calc ∏ j : Fin s, y j = ∏ j : Fin s, if j ∈ v then x j else 1 :=
              Finset.prod_congr rfl fun j _ ↦ by simp [y]
          _ = ∏ j ∈ v, x j := by rw [← Finset.prod_filter]; congr 1; ext j; simp
      have hcnt_eq : (∑ i : Fin n, ∏ j ∈ v, if P i j < x j then (1 : ℝ) else 0) =
          (NumberTheory.Discrepancy.pointCount P (NumberTheory.Discrepancy.axisBox 0 y) : ℝ) := by
        rw [NumberTheory.Discrepancy.cast_pointCount_eq_sum_indicator]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hPi := PaperLib.MeasureTheory.mem_unitCube.mp (hP i)
        by_cases hmem : P i ∈ NumberTheory.Discrepancy.axisBox 0 y
        · rw [Set.indicator_of_mem hmem, Pi.one_apply]
          refine Finset.prod_eq_one fun j hj ↦ ?_
          have hj_box := (NumberTheory.Discrepancy.mem_axisBox.mp hmem j).2
          simp [y, hj] at hj_box; simp [hj_box]
        · rw [Set.indicator_of_notMem hmem]
          have hnot_all : ¬ ∀ j ∈ v, P i j < x j := by
            intro hall; apply hmem; rw [NumberTheory.Discrepancy.mem_axisBox]
            intro k; refine ⟨(hPi k).1, ?_⟩
            simp only [y, coordGlue_apply]; split_ifs with hkv
            · exact hall k hkv
            · exact (hPi k).2
          simp only [not_forall] at hnot_all
          obtain ⟨j₀, hj₀v, hj₀n⟩ := hnot_all
          exact Finset.prod_eq_zero hj₀v (by simp [hj₀n])
      rw [hvol_eq, hcnt_eq]
      have hdiff_eq : volume.real (NumberTheory.Discrepancy.axisBox 0 y) -
          (n : ℝ)⁻¹ * (NumberTheory.Discrepancy.pointCount P
            (NumberTheory.Discrepancy.axisBox 0 y) : ℝ) =
          -(NumberTheory.Discrepancy.localDiscrepancy P
            (NumberTheory.Discrepancy.axisBox 0 y)) / (n : ℝ) := by
        rw [NumberTheory.Discrepancy.localDiscrepancy_def]; field_simp [hnr]; ring
      rw [hdiff_eq, abs_div, abs_neg, abs_of_pos hnr_pos,
        NumberTheory.BracketingCover.starDiscrepancy_eq_linfStarDiscrepancy_div]
      exact div_le_div_of_nonneg_right
        (NumberTheory.Discrepancy.abs_localDiscrepancy_le_linfStarDiscrepancy P hy_Icc)
        hnr_pos.le
  calc ∑ x ∈ Finset.univ.erase ∅, _
      ≤ ∑ v ∈ Finset.univ.erase ∅,
          subcubeIntegral v (fun t ↦ |mixedPartialDeriv (firstOrderMultiIndex v)
            (anchoredExtension g₀ c f) t|) * NumberTheory.BracketingCover.starDiscrepancy P :=
        Finset.sum_le_sum hv_bound
    _ = hardyKrauseVariation (anchoredExtension g₀ c f) *
          NumberTheory.BracketingCover.starDiscrepancy P := by
        rw [← Finset.sum_mul, hardyKrauseVariation_def]

/-- **Classical Koksma–Hlawka Inequality**: for any `g` satisfying `IsMixedSmooth 1 g` on
`[0, 1]^s`, `0 < n`, and point set `P : Fin n → Fin s → ℝ` in `[0, 1)^s`
(`PaperLib.MeasureTheory.unitCube s`),
`|cubeIntegral g - qmcEstimator P g| ≤ hardyKrauseVariation g * starDiscrepancy P`. -/
theorem abs_cubeIntegral_sub_qmcEstimator_le {s n : ℕ} (hn : 0 < n)
    {P : Fin n → Fin s → ℝ} (hP : ∀ i, P i ∈ PaperLib.MeasureTheory.unitCube s)
    {g : (Fin s → ℝ) → ℝ} (hg : IsMixedSmooth 1 g) :
    |cubeIntegral g - qmcEstimator P g| ≤
      hardyKrauseVariation g * NumberTheory.BracketingCover.starDiscrepancy P := by
  classical
  have hone_mem : (1 : Fin s → ℝ) ∈ unitCube s := fun _ _ ↦ ⟨zero_le_one, le_rfl⟩
  let f : Finset (Fin s) → (Fin s → ℝ) → ℝ :=
    fun u z ↦ mixedPartialDeriv (firstOrderMultiIndex u) g z
  have hf_int : ∀ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
      Integrable (fun z ↦ f u (coordGlue u z 1)) (ProbabilityTheory.uniformCubeMeasure s) :=
    fun u _ ↦ by
      cases s with
      | zero => exact .of_finite
      | succ s =>
        rw [uniformCubeMeasure_eq_restrict_unitCube]
        exact integrableOn_unitCube_of_continuousOn
          ((hg.1 _ (firstOrderMultiIndex_le_one u)).comp (continuous_coordGlue u 1).continuousOn
            fun z hz ↦ coordGlue_mem_unitCube hz hone_mem)
  have hcube : cubeIntegral g = cubeIntegral (anchoredExtension (g 1) 1 f) := by
    rw [cubeIntegral_def, cubeIntegral_def]
    refine integral_congr_ae ?_
    filter_upwards [ProbabilityTheory.ae_mem_Icc_uniformCubeMeasure s] with t ht
    exact eq_anchoredExtension_of_isMixedSmooth hg hone_mem (by rwa [unitCube_eq_Icc])
  have hqmc : qmcEstimator P g = qmcEstimator P (anchoredExtension (g 1) 1 f) := by
    rw [qmcEstimator_def, qmcEstimator_def]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact eq_anchoredExtension_of_isMixedSmooth hg hone_mem
      fun j _ ↦ Set.Ico_subset_Icc_self (PaperLib.MeasureTheory.mem_unitCube.mp (hP i) j)
  have hvar_le : hardyKrauseVariation (anchoredExtension (g 1) 1 f) ≤ hardyKrauseVariation g := by
    refine (hardyKrauseVariation_anchoredExtension_le (g 1) hone_mem hf_int).trans ?_
    rw [hardyKrauseVariation_def]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    have hu_mem_ps : u ∈ u.powerset.erase ∅ :=
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1, Finset.mem_powerset_self u⟩
    rw [← Finset.add_sum_erase _ _ hu_mem_ps]
    have hrest_zero : ∑ v ∈ (u.powerset.erase ∅).erase u,
        (∫ z, (∏ j ∈ u \ v, if (1 : Fin s → ℝ) j ≤ z j then (1 : ℝ) else 0) *
          |f u (coordGlue u z 1)| ∂ProbabilityTheory.uniformCubeMeasure s) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hv_ne_u : v ≠ u := (Finset.mem_erase.mp hv).1
      have hvu : v ⊆ u := Finset.mem_powerset.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
      obtain ⟨j₀, hj₀⟩ := Finset.sdiff_nonempty.mpr fun huv ↦
        hv_ne_u (Finset.Subset.antisymm hvu huv)
      have hae_zero : (fun z : Fin s → ℝ ↦
          (∏ j ∈ u \ v, if (1 : Fin s → ℝ) j ≤ z j then (1 : ℝ) else 0) *
            |f u (coordGlue u z 1)|) =ᵐ[ProbabilityTheory.uniformCubeMeasure s]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [ProbabilityTheory.ae_mem_Icc_uniformCubeMeasure s,
          ae_coord_ne_uniformCubeMeasure j₀ 1] with z hz hzj1
        have hlt1 : z j₀ < 1 := lt_of_le_of_ne (hz.2 j₀) hzj1
        have hp0 : (∏ j ∈ u \ v, if (1 : Fin s → ℝ) j ≤ z j then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero hj₀ (by simp [not_le.mpr hlt1])
        rw [hp0, zero_mul]
      rw [integral_congr_ae hae_zero, integral_zero]
    rw [hrest_zero, add_zero, subcubeIntegral_def]
    exact le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      simp [f]))
  rw [hcube, hqmc]
  exact (abs_cubeIntegral_sub_qmcEstimator_anchoredExtension_le hn hP (g 1) hone_mem hf_int).trans
    (mul_le_mul_of_nonneg_right hvar_le (NumberTheory.BracketingCover.starDiscrepancy_nonneg P))

/-- **Boundary Sharpness of `[0, 1)^s` in Koksma–Hlawka**: there exist a `2`-point configuration
`P : Fin 2 → Fin 2 → ℝ` in the closed square `[0, 1]^2` (`P 0 = ![0, 1/2]`, `P 1 = ![0, 1]`) and a
polynomial `g : (Fin 2 → ℝ) → ℝ` (`g x = (1 - x 0) ^ 2`) satisfying `IsMixedSmooth 1 g` for which
`|cubeIntegral g - qmcEstimator P g| > hardyKrauseVariation g * starDiscrepancy P`. -/
theorem exists_koksmaHlawka_counterexample_of_mem_Icc :
    ∃ (P : Fin 2 → Fin 2 → ℝ) (g : (Fin 2 → ℝ) → ℝ),
      (∀ i, P i ∈ unitCube 2) ∧ IsMixedSmooth 1 g ∧
        hardyKrauseVariation g * NumberTheory.BracketingCover.starDiscrepancy P <
          |cubeIntegral g - qmcEstimator P g| := by
  let P : Fin 2 → Fin 2 → ℝ := fun i j ↦
    if i = 0 then (if j = 0 then 0 else 1 / 2) else (if j = 0 then 0 else 1)
  let g : (Fin 2 → ℝ) → ℝ := fun x ↦ (1 - x 0) ^ 2
  refine ⟨P, g, ?_, ?_, ?_⟩
  · intro i j _
    fin_cases i <;> fin_cases j <;> simp [P]; norm_num
  · refine isMixedSmooth_of_contDiff 1 ?_
    exact (contDiff_const.sub
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff)).pow 2
  · have hcube : cubeIntegral g = 1 / 3 := by
      have hg_cont : ContinuousOn g (unitCube 2) :=
        ((continuous_const.sub (continuous_apply 0)).pow 2).continuousOn
      rw [cubeIntegral_eq_setIntegral,
        setIntegral_unitCube_succ (integrableOn_unitCube_of_continuousOn hg_cont)]
      have hin : ∀ t : ℝ, ∫ y in unitCube 1, g (Fin.cons t y) = (1 - t) ^ 2 := fun t ↦ by
        simp only [g, Fin.cons_zero, setIntegral_const, smul_eq_mul]
        rw [measureReal_def, volume_unitCube 1, ENNReal.toReal_one, one_mul]
      simp_rw [hin]
      have hderiv_cub : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ ↦ -((1 - x) ^ 3 / 3)) ((1 - x) ^ 2) x := fun x _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) x :=
          (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
        have h2 : HasDerivAt (fun x : ℝ ↦ -((1 - x) ^ 3 / 3))
            (-(3 * (1 - x) ^ (3 - 1) * (0 - 1) / 3)) x :=
          ((h1.pow 3).div_const 3).neg
        exact h2.congr_deriv (by ring)
      have hftc : ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 =
          (-((1 - 1) ^ 3 / 3)) - (-((1 - (0 : ℝ)) ^ 3 / 3)) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_cub
          (((continuous_const.sub continuous_id).pow 2).intervalIntegrable 0 1)
      rw [hftc]; norm_num
    have hqmc : qmcEstimator P g = 1 := by
      rw [qmcEstimator_def, Fin.sum_univ_two]; simp [P, g]; norm_num
    have hvar : hardyKrauseVariation g = 1 := by
      rw [hardyKrauseVariation_def]
      have hd10 : ∀ z : Fin 2 → ℝ, mixedPartialDeriv ![1, 0] g z = -2 * (1 - z 0) := fun z ↦ by
        rw [mixedPartialDeriv_succ]; simp only [Matrix.cons_val_zero, iteratedDeriv_one]
        have h1 : HasDerivAt (fun a : ℝ ↦ (1 - a) ^ 2)
            (2 * (1 - z 0) ^ (2 - 1) * (0 - 1)) (z 0) :=
          ((hasDerivAt_const (z 0) (1 : ℝ)).sub (hasDerivAt_id (z 0))).pow 2
        exact (h1.congr_deriv (by ring)).deriv
      have hd_other : ∀ (u : Finset (Fin 2)), (1 : Fin 2) ∈ u → ∀ z : Fin 2 → ℝ,
          mixedPartialDeriv (firstOrderMultiIndex u) g z = 0 := fun u h1u z ↦ by
        rw [mixedPartialDeriv_succ]
        have htail1 : Fin.tail (firstOrderMultiIndex u) = ![1] := by
          ext j; fin_cases j; simp [Fin.tail, h1u]
        have hin0 : ∀ a : ℝ, mixedPartialDeriv (Fin.tail (firstOrderMultiIndex u))
            (fun y : Fin 1 → ℝ ↦ g (Fin.cons a y)) (Fin.tail z) = 0 := fun a ↦ by
          rw [htail1, mixedPartialDeriv_succ]; simp [g, iteratedDeriv_one]
        simp_rw [hin0]; by_cases h0u : (0 : Fin 2) ∈ u <;> simp [h0u]
      rw [← Finset.add_sum_erase _ _ (by simp : ({0} : Finset (Fin 2)) ∈
        (Finset.univ : Finset (Finset (Fin 2))).erase ∅)]
      have hrest0 : ∑ u ∈ ((Finset.univ : Finset (Finset (Fin 2))).erase ∅).erase {0},
          subcubeIntegral u (fun t ↦ |mixedPartialDeriv (firstOrderMultiIndex u) g t|) = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        have h1u : (1 : Fin 2) ∈ u := by
          by_contra h1not
          have hsub : u ⊆ {0} := fun j hj ↦ by
            fin_cases j
            · simp
            · exact absurd hj h1not
          rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl <;> simp at hu
        simp [hd_other u h1u]
      rw [hrest0, add_zero, subcubeIntegral_def]
      have hν0 : firstOrderMultiIndex ({0} : Finset (Fin 2)) = ![1, 0] := by
        ext j; fin_cases j <;> simp
      simp_rw [hν0, hd10]
      have hfn0 : (fun z : Fin 2 → ℝ ↦ |-2 * (1 - (coordGlue {0} z 1) 0)|) =
          fun z ↦ 2 * |1 - z 0| := by ext z; simp [abs_mul]
      rw [hfn0, uniformCubeMeasure_eq_restrict_unitCube]
      have hint0 : IntegrableOn (fun z : Fin 2 → ℝ ↦ 2 * |1 - z 0|) (unitCube 2) volume :=
        integrableOn_unitCube_of_continuousOn
          ((continuous_const.mul (continuous_const.sub (continuous_apply 0)).abs).continuousOn)
      rw [setIntegral_unitCube_succ hint0]
      have hin1 : Set.EqOn (fun t : ℝ ↦ ∫ y in unitCube 1, 2 * |1 - (Fin.cons t y : Fin 2 → ℝ) 0|)
          (fun t : ℝ ↦ 2 * (1 - t)) (Set.Icc (0 : ℝ) 1) := fun t ht ↦ by
        simp only [Fin.cons_zero, setIntegral_const, smul_eq_mul,
          abs_of_nonneg (sub_nonneg.mpr ht.2)]
        rw [measureReal_def, volume_unitCube 1, ENNReal.toReal_one, one_mul]
      rw [intervalIntegral.integral_congr (by rwa [Set.uIcc_of_le zero_le_one])]
      have hderiv_sq : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ ↦ -(1 - x) ^ 2) (2 * (1 - x)) x := fun x _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ -(1 - x) ^ 2)
            (-(2 * (1 - x) ^ (2 - 1) * (0 - 1))) x :=
          (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 2).neg
        exact h1.congr_deriv (by ring)
      have hftc0 : ∫ t in (0 : ℝ)..1, 2 * (1 - t) = (-(1 - 1) ^ 2) - (-(1 - (0 : ℝ)) ^ 2) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_sq
          ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 1)
      rw [hftc0]; norm_num
    have hdisc : NumberTheory.BracketingCover.starDiscrepancy P ≤ 1 / 2 := by
      rw [NumberTheory.BracketingCover.starDiscrepancy_eq_linfStarDiscrepancy_div]
      have hlinf : NumberTheory.Discrepancy.linfStarDiscrepancy P ≤ 1 := by
        rw [NumberTheory.Discrepancy.linfStarDiscrepancy_def]
        refine csSup_le ⟨|NumberTheory.Discrepancy.localDiscrepancy P
            (NumberTheory.Discrepancy.axisBox 0 0)|, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
        rintro _ ⟨t, ht, rfl⟩
        have ht0 : 0 ≤ t 0 ∧ t 0 ≤ 1 := ⟨ht.1 0, ht.2 0⟩
        have ht1 : 0 ≤ t 1 ∧ t 1 ≤ 1 := ⟨ht.1 1, ht.2 1⟩
        have hP1_not : P 1 ∉ NumberTheory.Discrepancy.axisBox 0 t := by
          intro hm; have h1 := (NumberTheory.Discrepancy.mem_axisBox.mp hm 1).2
          simp [P] at h1; linarith [ht1.2]
        dsimp only
        rw [NumberTheory.Discrepancy.localDiscrepancy_def,
          NumberTheory.Discrepancy.cast_pointCount_eq_sum_indicator, Fin.sum_univ_two,
          Set.indicator_of_notMem hP1_not, add_zero,
          NumberTheory.Discrepancy.volume_real_axisBox_zero ht.1, Fin.prod_univ_two,
          Nat.cast_ofNat]
        by_cases hP0 : P 0 ∈ NumberTheory.Discrepancy.axisBox 0 t
        · rw [Set.indicator_of_mem hP0, Pi.one_apply, abs_le]
          have hprod_nonneg : 0 ≤ t 0 * t 1 := mul_nonneg ht0.1 ht1.1
          have hprod_le : t 0 * t 1 ≤ 1 := by
            simpa using mul_le_mul ht0.2 ht1.2 ht1.1 zero_le_one
          exact ⟨by linarith, by linarith⟩
        · rw [Set.indicator_of_notMem hP0, zero_sub, abs_neg,
            abs_of_nonneg (mul_nonneg zero_le_two (mul_nonneg ht0.1 ht1.1))]
          have hcase : t 0 ≤ 0 ∨ t 1 ≤ 1 / 2 := by
            by_contra! hboth; apply hP0; rw [NumberTheory.Discrepancy.mem_axisBox]
            intro j; fin_cases j <;> simp [P] <;> linarith [hboth.1, hboth.2]
          rcases hcase with hc0 | hc1
          · simp [le_antisymm hc0 ht0.1]
          · have hprod_half : t 0 * t 1 ≤ 1 * (1 / 2) :=
              mul_le_mul ht0.2 hc1 ht1.1 zero_le_one
            linarith
      linarith
    rw [hcube, hqmc, hvar, one_mul]
    have hdiff : |(1 : ℝ) / 3 - 1| = 2 / 3 := by norm_num
    linarith

end QMC

end
