/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.PolyhedralFEM.CellProjection

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply

/-!
# Ball-Averaged Taylor Polynomials on Polyhedral Cells

Defines the ball-averaged Taylor polynomial $P_k(u)$ of degree at most $k$ on an inscribed ball
$B(x_K, r_B) \subseteq K$ and establishes its polynomial membership, integral remainder
representation, derivative shift identity, affine change-of-variables bounds on convex cells, and
integer-order $L^2(K)$ approximation estimate under standard Lean axioms.

## Main declarations

* `NumericalAnalysis.PolyhedralFEM.ballAvgTaylorPoly`,
  `NumericalAnalysis.PolyhedralFEM.ballAvgTaylorPoly_def`: ball-averaged Taylor polynomial
  $P_k(u)$ on $B(x_K, r_B)$.
* `NumericalAnalysis.PolyhedralFEM.ballAvgTaylorPoly_mem_polyFunSubmodule`: $P_k(u)$ belongs to
  `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k`.
* `NumericalAnalysis.PolyhedralFEM.sub_ballAvgTaylorPoly_eq_integral`: integral Taylor remainder
  formula for $u(x) - P_k(u)(x)$.
* `NumericalAnalysis.PolyhedralFEM.fderiv_ballAvgTaylorPoly_zero`,
  `NumericalAnalysis.PolyhedralFEM.fderiv_ballAvgTaylorPoly_succ`: Fréchet derivative shift
  identities for $P_k(u)$.
* `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh.setIntegral_ball_comp_affine_le`,
  `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh.setIntegral_cell_comp_affine_le`: change of
  variables along convex interpolants $y + \tau (x - y) \in K$.
* `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh.ballAvgTaylorPoly_rem_l2_le_of_kernel_bound`,
  `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh.exists_ballAvgTaylorPoly_l2_le`: $L^2(K)$
  remainder bounds for $u - P_k(u)$.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace NumericalAnalysis.PolyhedralFEM

section AveragedTaylor

private lemma integrableOn_ball_of_continuous {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    IntegrableOn f (Metric.ball x₀ r) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
    ball_subset_closedBall

private lemma integrable_prod_restrict_of_compact {α β : Type*}
    [MeasurableSpace α] [TopologicalSpace α] [T2Space α]
    [MeasurableSpace β] [TopologicalSpace β] [T2Space β]
    [OpensMeasurableSpace (α × β)]
    {μ : Measure α} {ν : Measure β} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    [SFinite μ] [SFinite ν]
    {A KA : Set α} {B KB : Set β} (hKA : IsCompact KA) (hKB : IsCompact KB)
    (hA : A ⊆ KA) (hB : B ⊆ KB) {g : α × β → ℝ} (hg : Continuous g) :
    Integrable g ((μ.restrict A).prod (ν.restrict B)) := by
  rw [Measure.prod_restrict]
  exact (hg.continuousOn.integrableOn_compact (hKA.prod hKB)).mono_set (Set.prod_mono hA hB)

private lemma sq_integral_le_measureReal_mul_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hf1 : Integrable f μ) (hf2 : Integrable (fun x ↦ (f x) ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ x, (f x) ^ 2 ∂μ := by
  by_cases hμ : μ.real Set.univ = 0
  · have hμ0 : μ Set.univ = 0 := by
      rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at hμ
      exact hμ.resolve_right (measure_ne_top μ Set.univ)
    simp [Measure.measure_univ_eq_zero.mp hμ0]
  · have hμ_pos : 0 < μ.real Set.univ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμ)
    let c : ℝ := (μ.real Set.univ)⁻¹ * ∫ x, f x ∂μ
    have hnonneg : 0 ≤ ∫ x, (f x - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (f x - c) ^ 2) = fun x ↦ (f x) ^ 2 - (2 * c) * f x + c ^ 2 := by
      ext x; ring
    have hsub_int : Integrable (fun x ↦ (f x) ^ 2 - (2 * c) * f x) μ :=
      hf2.sub (hf1.const_mul (2 * c))
    rw [hexp, integral_add hsub_int (integrable_const (c ^ 2)),
      integral_sub hf2 (hf1.const_mul (2 * c)), integral_const_mul, integral_const,
      smul_eq_mul] at hnonneg
    have hmul := mul_le_mul_of_nonneg_left hnonneg hμ_pos.le
    have hc_mul : μ.real Set.univ * c = ∫ x, f x ∂μ := by dsimp [c]; field_simp [hμ_pos.ne']
    nlinarith

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (MeasureTheory.integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma continuous_iteratedFDeriv_apply {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {j : ℕ} (hu : ContDiff ℝ j u) {α : Type*} [TopologicalSpace α]
    {f : α → EuclideanSpace ℝ (Fin d)} (hf : Continuous f)
    {g : α → Fin j → EuclideanSpace ℝ (Fin d)} (hg : Continuous g) :
    Continuous fun a ↦ iteratedFDeriv ℝ j u (f a) (g a) := by
  classical
  have hun : Continuous fun fx :
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin d)) ℝ ×
        (Fin j → EuclideanSpace ℝ (Fin d)) ↦ fx.1 fx.2 :=
    continuous_iff_continuousAt.mpr fun fa ↦
      (ContinuousMultilinearMap.hasStrictFDerivAt_uncurry fa).continuousAt
  exact hun.comp (((hu.continuous_iteratedFDeriv le_rfl).comp hf).prodMk hg)

private lemma finset_prod_sub_eq_sum_powerset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℝ) :
    ∏ m ∈ s, (a m - b m) =
      ∑ S ∈ s.powerset, (∏ m ∈ S, a m) * (∏ m ∈ s \ S, (-b m)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, ih, Finset.powerset_insert,
      Finset.sum_union (Finset.disjoint_left.mpr fun S hS1 hS2 ↦ by
        rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
        exact hx (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self x T)))]
    rw [Finset.sum_image (fun T₁ hT₁ T₂ hT₂ h ↦ by
      have h1 : (insert x T₁).erase x = (insert x T₂).erase x := congrArg (fun U ↦ U.erase x) h
      rwa [Finset.erase_insert (fun hx1 ↦ hx (Finset.mem_powerset.mp hT₁ hx1)),
        Finset.erase_insert (fun hx2 ↦ hx (Finset.mem_powerset.mp hT₂ hx2))] at h1)]
    have hleft : ∑ S ∈ s.powerset,
        (∏ m ∈ S, a m) * (∏ m ∈ insert x s \ S, (-b m)) =
        (-b x) * ∑ S ∈ s.powerset, (∏ m ∈ S, a m) * (∏ m ∈ s \ S, (-b m)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hxS : x ∉ S := fun h ↦ hx (Finset.mem_powerset.mp hS h)
      rw [Finset.insert_sdiff_of_notMem _ hxS, Finset.prod_insert (by simp [hx])]
      ring
    have hright : ∑ T ∈ s.powerset,
        (∏ m ∈ insert x T, a m) * (∏ m ∈ insert x s \ insert x T, (-b m)) =
        a x * ∑ T ∈ s.powerset, (∏ m ∈ T, a m) * (∏ m ∈ s \ T, (-b m)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hxT : x ∉ T := fun h ↦ hx (Finset.mem_powerset.mp hT h)
      have hdiff : insert x s \ insert x T = s \ T := by
        ext m; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hm, h2⟩
          · exact False.elim (h2 (Or.inl rfl))
          · exact ⟨hm, fun h ↦ h2 (Or.inr h)⟩
        · rintro ⟨hm, h2⟩
          refine ⟨Or.inr hm, ?_⟩
          rintro (rfl | h)
          · exact hx hm
          · exact h2 h
      rw [Finset.prod_insert hxT, hdiff]; ring
    rw [hleft, hright]; ring

/-- Ball-averaged Taylor polynomial `P_k(u)` of degree at most `k` on `Metric.ball xK rB`. -/
@[expose] def ballAvgTaylorPoly {d : ℕ} (k : ℕ)
    (xK : EuclideanSpace ℝ (Fin d)) (rB : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (volume.real (Metric.ball xK rB))⁻¹ *
    ∫ y in Metric.ball xK rB,
      ∑ j ∈ Finset.range (k + 1),
        (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j u y (fun _ : Fin j ↦ x - y)

/-- Definitional unfolding of `ballAvgTaylorPoly`. -/
theorem ballAvgTaylorPoly_def {d : ℕ} (k : ℕ)
    (xK : EuclideanSpace ℝ (Fin d)) (rB : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ballAvgTaylorPoly k xK rB u x =
      (volume.real (Metric.ball xK rB))⁻¹ *
        ∫ y in Metric.ball xK rB,
          ∑ j ∈ Finset.range (k + 1),
            (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j u y (fun _ : Fin j ↦ x - y) := rfl

/-- The ball-averaged Taylor polynomial `ballAvgTaylorPoly k xK rB u` belongs to
`Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k`. -/
theorem ballAvgTaylorPoly_mem_polyFunSubmodule {d : ℕ} (k : ℕ)
    (xK : EuclideanSpace ℝ (Fin d)) (rB : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ k u) :
    ballAvgTaylorPoly k xK rB u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k := by
  classical
  refine Module.mem_polyFunSubmodule_euclidean_iff.mpr ?_
  let B := Metric.ball xK rB
  let e : Fin d → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm (Pi.single i (1 : ℝ))
  let c : (j : ℕ) → (Fin j → Fin d) → Finset (Fin j) → ℝ := fun j α S ↦
    (volume.real B)⁻¹ * (j.factorial : ℝ)⁻¹ *
      ∫ y in B,
        iteratedFDeriv ℝ j u y (fun m : Fin j ↦ e (α m)) *
          ∏ m ∈ Finset.univ \ S, (-y.ofLp (α m))
  let p : MvPolynomial (Fin d) ℝ :=
    ∑ j ∈ Finset.range (k + 1), ∑ α : Fin j → Fin d,
      ∑ S ∈ (Finset.univ : Finset (Fin j)).powerset,
        MvPolynomial.C (c j α S) * ∏ m ∈ S, MvPolynomial.X (α m)
  refine ⟨p, ?_, fun x ↦ ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree]
    refine MvPolynomial.totalDegree_finsetSum_le (R := ℝ) fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine MvPolynomial.totalDegree_finsetSum_le (R := ℝ) fun α _ ↦ ?_
    refine MvPolynomial.totalDegree_finsetSum_le (R := ℝ) fun S _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    have hprod_le :
        (∏ m ∈ S, (MvPolynomial.X (α m) : MvPolynomial (Fin d) ℝ)).totalDegree ≤ S.card := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_comm]
        exact (MvPolynomial.totalDegree_mul _ _).trans
          (Nat.add_le_add (MvPolynomial.totalDegree_X (α a)).le
            (ih (Finset.mem_powerset.mpr (Finset.subset_univ s))))
    exact hprod_le.trans ((Finset.card_le_univ S).trans_eq (Fintype.card_fin j) |>.trans hjk)
  · have hterm_int : ∀ j ∈ Finset.range (k + 1), ∀ α : Fin j → Fin d,
        ∀ S ∈ (Finset.univ : Finset (Fin j)).powerset,
          IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦
            (j.factorial : ℝ)⁻¹ * (∏ m ∈ S, x.ofLp (α m)) *
              (iteratedFDeriv ℝ j u y (fun m : Fin j ↦ e (α m)) *
                ∏ m ∈ Finset.univ \ S, (-y.ofLp (α m)))) B := by
      intro j hj α S _
      have huj : ContDiff ℝ j u := hu.of_le (by
        exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      exact integrableOn_ball_of_continuous xK rB
        (continuous_const.mul ((continuous_iteratedFDeriv_apply huj continuous_id continuous_const
          (g := fun _ : EuclideanSpace ℝ (Fin d) ↦ fun m : Fin j ↦ e (α m))).mul
          (by fun_prop)))
    have hexp_pt : ∀ y : EuclideanSpace ℝ (Fin d),
        ∑ j ∈ Finset.range (k + 1),
          (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j u y (fun _ : Fin j ↦ x - y) =
        ∑ j ∈ Finset.range (k + 1), ∑ α : Fin j → Fin d,
          ∑ S ∈ (Finset.univ : Finset (Fin j)).powerset,
            (j.factorial : ℝ)⁻¹ * (∏ m ∈ S, x.ofLp (α m)) *
              (iteratedFDeriv ℝ j u y (fun m : Fin j ↦ e (α m)) *
                ∏ m ∈ Finset.univ \ S, (-y.ofLp (α m))) := by
      intro y
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hxy : (fun _ : Fin j ↦ x - y) =
          fun _ : Fin j ↦ ∑ i : Fin d, (x.ofLp i - y.ofLp i) • e i := by
        ext _ i; simp [e, Finset.sum_apply, Pi.single_apply]
      rw [hxy, ContinuousMultilinearMap.map_sum_finset, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul,
        finset_prod_sub_eq_sum_powerset (Finset.univ : Finset (Fin j))
          (fun m ↦ x.ofLp (α m)) (fun m ↦ y.ofLp (α m)),
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      ring
    unfold ballAvgTaylorPoly
    dsimp only [p, c]
    simp_rw [hexp_pt]
    rw [integral_finset_sum_real _ _ fun j hj ↦
      MeasureTheory.integrable_finsetSum _ fun α _ ↦
        MeasureTheory.integrable_finsetSum _ fun S hS ↦ hterm_int j hj α S hS]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_prod, MvPolynomial.eval_X,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_finset_sum_real _ _ fun α _ ↦
      MeasureTheory.integrable_finsetSum _ fun S hS ↦ hterm_int j hj α S hS]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [integral_finset_sum_real _ _ fun S hS ↦ hterm_int j hj α S hS]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [integral_const_mul]; ring

/-- Integral Taylor remainder representation for `u x - ballAvgTaylorPoly k xK rB u x` when
`u ∈ C^{k + 1}(ℝ^d)` and `rB > 0`. -/
theorem sub_ballAvgTaylorPoly_eq_integral {d : ℕ} {k : ℕ}
    {xK : EuclideanSpace ℝ (Fin d)} {rB : ℝ} (hrB : 0 < rB)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (k + 1) u)
    (x : EuclideanSpace ℝ (Fin d)) :
    u x - ballAvgTaylorPoly k xK rB u x =
      (k.factorial : ℝ)⁻¹ * (volume.real (Metric.ball xK rB))⁻¹ *
        ∫ y in Metric.ball xK rB, ∫ τ in (0 : ℝ)..1,
          (1 - τ) ^ k *
            iteratedFDeriv ℝ (k + 1) u (y + τ • (x - y)) (fun _ : Fin (k + 1) ↦ x - y) := by
  let B := Metric.ball xK rB
  have hB_pos : 0 < volume.real B := by
    rw [Measure.real_def, ENNReal.toReal_pos_iff]
    exact ⟨Metric.measure_ball_pos volume xK hrB, measure_ball_lt_top (x := xK) (r := rB)⟩
  have hpt : ∀ y : EuclideanSpace ℝ (Fin d),
      u x =
        (∑ j ∈ Finset.range (k + 1),
          (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j u y (fun _ : Fin j ↦ x - y)) +
        (k.factorial : ℝ)⁻¹ * ∫ τ in (0 : ℝ)..1,
          (1 - τ) ^ k *
            iteratedFDeriv ℝ (k + 1) u (y + τ • (x - y)) (fun _ : Fin (k + 1) ↦ x - y) := by
    intro y
    have hrem := map_add_eq_sum_add_integral_iteratedFDeriv (f := u) (x := y) (y := x - y) (n := k)
      fun _ _ ↦ hu.contDiffAt
    rw [add_sub_cancel] at hrem
    simpa only [smul_eq_mul] using hrem
  have hint_taylor : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ j ∈ Finset.range (k + 1),
        (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j u y (fun _ : Fin j ↦ x - y)) B := by
    refine MeasureTheory.integrable_finsetSum _ fun j hj ↦ ?_
    have huj : ContDiff ℝ j u := hu.of_le (by
      exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans (Nat.le_succ k))
    exact integrableOn_ball_of_continuous xK rB
      (continuous_const.mul (continuous_iteratedFDeriv_apply huj continuous_id
        (continuous_pi fun _ ↦ continuous_const.sub continuous_id)))
  have hint_rem : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (k.factorial : ℝ)⁻¹ * ∫ τ in (0 : ℝ)..1,
        (1 - τ) ^ k *
          iteratedFDeriv ℝ (k + 1) u (y + τ • (x - y)) (fun _ : Fin (k + 1) ↦ x - y)) B := by
    let f_un : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun y τ ↦
      (1 - τ) ^ k *
        iteratedFDeriv ℝ (k + 1) u (y + τ • (x - y)) (fun _ : Fin (k + 1) ↦ x - y)
    have hf_un : Continuous (Function.uncurry f_un) :=
      (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (1 - p.2) ^ k).mul
        (continuous_iteratedFDeriv_apply hu (by fun_prop)
          (continuous_pi fun _ ↦ continuous_const.sub continuous_fst))
    exact integrableOn_ball_of_continuous xK rB
      (continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf_un 0 1))
  have hint_eq : ∫ y in B, u x =
      (∫ y in B, ∑ j ∈ Finset.range (k + 1),
        (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j u y (fun _ : Fin j ↦ x - y)) +
      (∫ y in B, (k.factorial : ℝ)⁻¹ * ∫ τ in (0 : ℝ)..1,
        (1 - τ) ^ k *
          iteratedFDeriv ℝ (k + 1) u (y + τ • (x - y)) (fun _ : Fin (k + 1) ↦ x - y)) :=
    (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans (integral_add hint_taylor hint_rem)
  rw [setIntegral_const, smul_eq_mul, integral_const_mul] at hint_eq
  unfold ballAvgTaylorPoly
  have hmul := congrArg (fun t ↦ (volume.real B)⁻¹ * t) hint_eq
  have hcancel : (volume.real B)⁻¹ * (volume.real B * u x) = u x := by field_simp [hB_pos.ne']
  rw [hcancel, mul_add] at hmul
  linarith

private lemma iteratedFDeriv_update_const {d : ℕ} (l : ℕ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (l + 1) u)
    (i : Fin (l + 1)) (y z v : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ (l + 1) u y (Function.update (fun _ : Fin (l + 1) ↦ z) i v) =
      iteratedFDeriv ℝ l (fun w ↦ fderiv ℝ u w v) y (fun _ : Fin l ↦ z) := by
  induction l generalizing u with
  | zero =>
    fin_cases i
    have hupd : Function.update (fun _ : Fin 1 ↦ z) (0 : Fin 1) v = fun _ : Fin 1 ↦ v := by
      ext j; fin_cases j; rfl
    change iteratedFDeriv ℝ 1 u y (Function.update (fun _ : Fin 1 ↦ z) (0 : Fin 1) v) = _
    rw [hupd, iteratedFDeriv_one_apply, iteratedFDeriv_zero_apply]
  | succ l ih =>
    have hmin : minSmoothness ℝ (l + 1 + 1) ≤ (l + 1 + 1 : ℕ) := by
      simp [minSmoothness_of_isRCLikeNormedField]
    refine Fin.cases ?_ ?_ i
    · have hupd : Function.update (fun _ : Fin (l + 2) ↦ z) 0 v =
          Fin.cons v (fun _ : Fin (l + 1) ↦ z) := by
        ext j; refine Fin.cases ?_ ?_ j <;> simp
      rw [hupd, iteratedFDeriv_succ_apply_left]
      simp only [Fin.cons_zero, Fin.tail_cons]
      rw [hu.iteratedFDeriv_fderiv_apply hmin v y]
    · intro j
      have hupd : Function.update (fun _ : Fin (l + 2) ↦ z) j.succ v =
          Fin.cons z (Function.update (fun _ : Fin (l + 1) ↦ z) j v) := by
        ext m; refine Fin.cases ?_ ?_ m
        · have h0 : (0 : Fin (l + 2)) ≠ j.succ := (Fin.succ_ne_zero j).symm
          simp [h0]
        · intro k; simp [Function.update_apply]
      have hu_z : ContDiff ℝ (l + 1) (fun w ↦ fderiv ℝ u w z) :=
        (hu.fderiv_right le_rfl).clm_apply contDiff_const
      rw [hupd, iteratedFDeriv_succ_apply_left]
      simp only [Fin.cons_zero, Fin.tail_cons]
      rw [← hu.iteratedFDeriv_fderiv_apply hmin z y, ih hu_z j]
      have hcomm : (fun w ↦ fderiv ℝ (fun w' ↦ fderiv ℝ u w' z) w v) =
          fun w ↦ fderiv ℝ (fun w' ↦ fderiv ℝ u w' v) w z := by
        ext w
        have hu2 : ContDiff ℝ 2 u := hu.of_le (by exact_mod_cast Nat.le_add_left 2 l)
        have hsymm := ((hu2.contDiffAt (x := w)).isSymmSndFDerivAt
          (by simp [minSmoothness_of_isRCLikeNormedField])).eq z v
        have hd : DifferentiableAt ℝ (fderiv ℝ u) w :=
          (hu2.fderiv_right (n := 2) (m := 1) le_rfl).differentiable one_ne_zero w
        have hfd1 : fderiv ℝ (fun w' ↦ fderiv ℝ u w' z) w =
            (ContinuousLinearMap.apply ℝ ℝ z).comp (fderiv ℝ (fderiv ℝ u) w) :=
          (((ContinuousLinearMap.apply ℝ ℝ z).hasFDerivAt).comp w hd.hasFDerivAt).fderiv
        have hfd2 : fderiv ℝ (fun w' ↦ fderiv ℝ u w' v) w =
            (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ u) w) :=
          (((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt).comp w hd.hasFDerivAt).fderiv
        rw [hfd1, hfd2]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
        exact hsymm.symm
      have hu_v : ContDiff ℝ (l + 1) (fun w ↦ fderiv ℝ u w v) :=
        (hu.fderiv_right le_rfl).clm_apply contDiff_const
      have hmin' : minSmoothness ℝ (l + 1) ≤ (l + 1 : ℕ) := by
        simp [minSmoothness_of_isRCLikeNormedField]
      rw [hcomm, hu_v.iteratedFDeriv_fderiv_apply hmin' z y]
      exact (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := fun w ↦ fderiv ℝ u w v) (n := l)
        (x := y) (fun _ : Fin (l + 1) ↦ z)).symm

private lemma continuous_finset_sum_aux {α ι M : Type*} [TopologicalSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) {f : ι → α → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Derivative shift for `ballAvgTaylorPoly` at order `0`. -/
theorem fderiv_ballAvgTaylorPoly_zero {d : ℕ}
    (xK : EuclideanSpace ℝ (Fin d)) (rB : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (ballAvgTaylorPoly 0 xK rB u) x = 0 := by
  have hconst : ballAvgTaylorPoly 0 xK rB u =
      fun _ ↦ (volume.real (Metric.ball xK rB))⁻¹ * ∫ y in Metric.ball xK rB, u y := by
    ext z; simp [ballAvgTaylorPoly]
  rw [hconst]
  exact fderiv_const_apply _

/-- Derivative shift for `ballAvgTaylorPoly` at order `m + 1`:
`fderiv ℝ (ballAvgTaylorPoly (m + 1) xK rB u) x v` equals
`ballAvgTaylorPoly m xK rB (fun z ↦ fderiv ℝ u z v) x`. -/
theorem fderiv_ballAvgTaylorPoly_succ {d : ℕ} (m : ℕ)
    (xK : EuclideanSpace ℝ (Fin d)) (rB : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (m + 1) u)
    (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (ballAvgTaylorPoly (m + 1) xK rB u) x v =
      ballAvgTaylorPoly m xK rB (fun z ↦ fderiv ℝ u z v) x := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let B := Metric.ball xK rB
  let F : E → E → ℝ := fun z y ↦
    ∑ j ∈ Finset.range (m + 2),
      (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j u y (fun _ : Fin j ↦ z - y)
  let F' : E → E → E →L[ℝ] ℝ := fun z y ↦
    ∑ l ∈ Finset.range (m + 1),
      ((l + 1).factorial : ℝ)⁻¹ •
        ∑ i : Fin (l + 1),
          (iteratedFDeriv ℝ (l + 1) u y).toContinuousLinearMap (fun _ : Fin (l + 1) ↦ z - y) i
  have hF_deriv : ∀ (z y : E), HasFDerivAt (fun w ↦ F w y) (F' z y) z := by
    intro z y
    dsimp [F, F']
    have h0 : HasFDerivAt
        (fun _ : E ↦ (Nat.factorial 0 : ℝ)⁻¹ * iteratedFDeriv ℝ 0 u y (fun _ : Fin 0 ↦ (0 : E)))
        (0 : E →L[ℝ] ℝ) z := hasFDerivAt_const _ z
    have hsum : HasFDerivAt
        (fun w : E ↦ ∑ l ∈ Finset.range (m + 1),
          ((l + 1).factorial : ℝ)⁻¹ *
            iteratedFDeriv ℝ (l + 1) u y (fun _ : Fin (l + 1) ↦ w - y))
        (∑ l ∈ Finset.range (m + 1), ((l + 1).factorial : ℝ)⁻¹ •
          ∑ i : Fin (l + 1),
            (iteratedFDeriv ℝ (l + 1) u y).toContinuousLinearMap
              (fun _ : Fin (l + 1) ↦ z - y) i) z := by
      refine HasFDerivAt.fun_sum fun l _ ↦ ?_
      have hcm := (HasStrictFDerivAt.continuousMultilinearMap_apply
        (hf := hasStrictFDerivAt_const (iteratedFDeriv ℝ (l + 1) u y) z)
        (hg := fun _ : Fin (l + 1) ↦ (hasStrictFDerivAt_id z).sub_const y)).hasFDerivAt
      have hcm' : HasFDerivAt
          (fun w : E ↦ iteratedFDeriv ℝ (l + 1) u y (fun _ : Fin (l + 1) ↦ w - y))
          (∑ i : Fin (l + 1),
            (iteratedFDeriv ℝ (l + 1) u y).toContinuousLinearMap
              (fun _ : Fin (l + 1) ↦ z - y) i) z := by
        simpa only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.comp_id,
          id_eq] using hcm
      exact hcm'.const_mul (((l + 1).factorial : ℝ)⁻¹)
    convert hsum.fun_add h0 using 1
    · ext w; simp [Finset.sum_range_succ']
    · simp
  have hF_cont : Continuous (Function.uncurry F) := by
    change Continuous fun p : E × E ↦ ∑ j ∈ Finset.range (m + 2),
      (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j u p.2 (fun _ : Fin j ↦ p.1 - p.2)
    refine continuous_finset_sum_aux (Finset.range (m + 2)) fun j hj ↦ continuous_const.mul ?_
    have huj : ContDiff ℝ j u := hu.of_le (by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    exact continuous_iteratedFDeriv_apply huj continuous_snd
      (continuous_pi fun _ ↦ continuous_fst.sub continuous_snd)
  have hF'_cont : Continuous (Function.uncurry F') := by
    change Continuous fun p : E × E ↦ ∑ l ∈ Finset.range (m + 1),
      ((l + 1).factorial : ℝ)⁻¹ • ∑ i : Fin (l + 1),
        (iteratedFDeriv ℝ (l + 1) u p.2).toContinuousLinearMap
          (fun _ : Fin (l + 1) ↦ p.1 - p.2) i
    refine continuous_finset_sum_aux (M := E →L[ℝ] ℝ) (Finset.range (m + 1)) fun l hl ↦
      Continuous.const_smul
        (g := fun p : E × E ↦ ∑ i : Fin (l + 1),
          (iteratedFDeriv ℝ (l + 1) u p.2).toContinuousLinearMap
            (fun _ : Fin (l + 1) ↦ p.1 - p.2) i)
        (continuous_finset_sum_aux (M := E →L[ℝ] ℝ) Finset.univ fun i _ ↦ ?_)
          (((l + 1).factorial : ℝ)⁻¹)
    have hul : ContDiff ℝ (l + 1) u := hu.of_le (by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hl))
    have hcont_eval : ∀ w : E, Continuous fun p : E × E ↦
        ((iteratedFDeriv ℝ (l + 1) u p.2).toContinuousLinearMap
          (fun _ : Fin (l + 1) ↦ p.1 - p.2) i) w := by
      intro w
      simp only [ContinuousMultilinearMap.toContinuousLinearMap_apply]
      refine continuous_iteratedFDeriv_apply hul continuous_snd (continuous_pi fun k ↦ ?_)
      by_cases hk : k = i
      · subst hk; exact (continuous_const (y := w)).congr fun p ↦
          (Function.update_self k w (fun _ : Fin (l + 1) ↦ p.1 - p.2)).symm
      · simp only [Function.update_of_ne hk]; exact continuous_fst.sub continuous_snd
    let b := stdOrthonormalBasis ℝ E
    have hdecomp : (fun p : E × E ↦
        (iteratedFDeriv ℝ (l + 1) u p.2).toContinuousLinearMap
          (fun _ : Fin (l + 1) ↦ p.1 - p.2) i) =
        fun p ↦ (∑ k, ((iteratedFDeriv ℝ (l + 1) u p.2).toContinuousLinearMap
          (fun _ : Fin (l + 1) ↦ p.1 - p.2) i (b k)) • innerSL ℝ (b k) : E →L[ℝ] ℝ) := by
      ext p w
      simp only [sum_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
      conv_lhs => rw [← b.sum_repr' w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [hdecomp]
    exact continuous_finset_sum_aux (M := E →L[ℝ] ℝ)
      (Finset.univ : Finset (Fin (Module.finrank ℝ E))) fun k _ ↦
        (hcont_eval (b k)).smul (continuous_const (y := innerSL ℝ (b k)))
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall x 1).prod (isCompact_closedBall xK rB)).exists_bound_of_continuousOn
      hF'_cont.norm.continuousOn
  have hdiff_int : HasFDerivAt (fun z : E ↦ ∫ y in B, F z y) (∫ y in B, F' x y) x := by
    have hF_meas : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (F z) (volume.restrict B) :=
      Filter.Eventually.of_forall fun z ↦
        (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hF_int : Integrable (F x) (volume.restrict B) :=
      integrableOn_ball_of_continuous xK rB (hF_cont.comp (continuous_const.prodMk continuous_id))
    have hF'_meas : AEStronglyMeasurable (F' x) (volume.restrict B) :=
      (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have h_bound : ∀ᵐ y ∂(volume.restrict B), ∀ z ∈ Metric.ball x 1, ‖F' z y‖ ≤ max C 0 := by
      refine (ae_restrict_mem measurableSet_ball).mono fun y hy z hz ↦ ?_
      have h1 := hC (z, y) ⟨ball_subset_closedBall hz, ball_subset_closedBall hy⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left C 0)
    have h_diff : ∀ᵐ y ∂(volume.restrict B), ∀ z ∈ Metric.ball x 1,
        HasFDerivAt (fun w ↦ F w y) (F' z y) z :=
      Filter.Eventually.of_forall fun y z _ ↦ hF_deriv z y
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x zero_lt_one)
      hF_meas hF_int hF'_meas h_bound
      (integrableOn_const (hs := (measure_ball_lt_top (x := xK) (r := rB)).ne)) h_diff
  have hdiff_tot := hdiff_int.const_smul ((volume.real B)⁻¹)
  have hint_F' : Integrable (F' x) (volume.restrict B) :=
    (((hF'_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (isCompact_closedBall xK rB)).mono_set ball_subset_closedBall)
  have hfn_eq : ballAvgTaylorPoly (m + 1) xK rB u =
      (volume.real B)⁻¹ • fun z : E ↦ ∫ y in B, F z y := rfl
  rw [hfn_eq, hdiff_tot.fderiv, smul_apply, smul_eq_mul,
    ContinuousLinearMap.integral_apply hint_F']
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp [F']
  simp only [sum_apply, smul_apply, smul_eq_mul,
    ContinuousMultilinearMap.toContinuousLinearMap_apply]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlk : ContDiff ℝ (l + 1) u := hu.of_le (by
    exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hl))
  simp_rw [iteratedFDeriv_update_const l hlk _ y (x - y) v, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hfac : ((l + 1).factorial : ℝ) = ((l + 1 : ℕ) : ℝ) * (l.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ l
  rw [hfac]
  have hl1 : (((l + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l)
  have hlf : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  field_simp [hl1, hlf]

namespace PolyhedralMesh

private lemma setIntegral_comp_affine_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (M : PolyhedralMesh d Ω) {K : M.Cell} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_meas : MeasurableSet S) {a : ℝ} (ha : 0 < a) (b : EuclideanSpace ℝ (Fin d))
    (himg : (fun z ↦ a • z + b) '' S ⊆ M.cell K) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_nn : ∀ z, 0 ≤ g z) (hg_int : IntegrableOn g (M.cell K)) :
    ∫ z in S, g (a • z + b) ≤ a⁻¹ ^ d * ∫ z in M.cell K, g z := by
  let E := EuclideanSpace ℝ (Fin d)
  let φ : E → E := fun z ↦ a • z + b
  have hφ_inj : Set.InjOn φ S := fun z₁ _ z₂ _ h ↦
    smul_right_injective E ha.ne' (add_right_cancel h)
  have hφ_deriv : ∀ z ∈ S,
      HasFDerivWithinAt φ (a • ContinuousLinearMap.id ℝ E) S z := fun z _ ↦
    (((hasFDerivAt_id z).const_smul a).add_const b).hasFDerivWithinAt
  have hjac := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) hS_meas hφ_deriv hφ_inj g
  have hdet : |LinearMap.det ((a • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E)| =
      a ^ d := by
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, ContinuousLinearMap.coe_id,
      LinearMap.det_id, mul_one, finrank_euclideanSpace_fin, abs_of_pos (pow_pos ha d)]
  simp_rw [hdet, smul_eq_mul] at hjac
  have h_img_le : ∫ z in φ '' S, g z ≤ ∫ z in M.cell K, g z :=
    setIntegral_mono_set hg_int
      (Filter.Eventually.of_forall hg_nn) (Filter.Eventually.of_forall himg)
  rw [hjac, integral_const_mul] at h_img_le
  have hmul := mul_le_mul_of_nonneg_left h_img_le (pow_nonneg (inv_nonneg.mpr ha.le) d)
  have hcancel : a⁻¹ ^ d * (a ^ d * ∫ z in S, g (a • z + b)) = ∫ z in S, g (a • z + b) := by
    rw [inv_pow]; field_simp [ha.ne']
  linarith

/-- Affine change-of-variables integral bound over `Metric.ball xK rB ⊆ M.cell K` for
`y ↦ y + τ • (x - y)` with `0 < τ < 1 / 2`. -/
theorem setIntegral_ball_comp_affine_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (M : PolyhedralMesh d Ω) {K : M.Cell} {xK : EuclideanSpace ℝ (Fin d)} {rB : ℝ}
    (hball : Metric.ball xK rB ⊆ M.cell K) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ M.cell K)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_nn : ∀ z, 0 ≤ g z) (hg_int : IntegrableOn g (M.cell K)) :
    ∫ y in Metric.ball xK rB, g (y + τ • (x - y)) ≤ (2 : ℝ) ^ d * ∫ z in M.cell K, g z := by
  have h1m : 0 < 1 - τ := by linarith
  have heq : (fun y ↦ g (y + τ • (x - y))) = fun y ↦ g ((1 - τ) • y + τ • x) := by
    ext y; congr 1; module
  rw [heq]
  have h1 := M.setIntegral_comp_affine_le measurableSet_ball h1m (τ • x)
    (by
      rintro _ ⟨y, hy, rfl⟩
      dsimp only
      have hvec : (1 - τ) • y + τ • x = y + τ • (x - y) := by module
      rw [hvec]; exact (M.convex_cell K).add_smul_sub_mem (hball hy) hx ⟨hτ0.le, by linarith⟩)
    hg_nn hg_int
  have hpow : (1 - τ)⁻¹ ^ d ≤ (2 : ℝ) ^ d :=
    pow_le_pow_left₀ (inv_nonneg.mpr h1m.le)
      ((inv_le_comm₀ h1m zero_lt_two).mpr (by linarith)) d
  exact h1.trans (mul_le_mul_of_nonneg_right hpow (setIntegral_nonneg (M.measurableSet_cell K)
    fun _ _ ↦ hg_nn _))

/-- Affine change-of-variables integral bound over `M.cell K` for `x ↦ y + τ • (x - y)` with
`y ∈ Metric.ball xK rB ⊆ M.cell K` and `0 < τ < 1`. -/
theorem setIntegral_cell_comp_affine_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (M : PolyhedralMesh d Ω) {K : M.Cell} {xK : EuclideanSpace ℝ (Fin d)} {rB : ℝ}
    (hball : Metric.ball xK rB ⊆ M.cell K) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ Metric.ball xK rB) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_nn : ∀ z, 0 ≤ g z)
    (hg_int : IntegrableOn g (M.cell K)) :
    ∫ x in M.cell K, g (y + τ • (x - y)) ≤ τ⁻¹ ^ d * ∫ z in M.cell K, g z := by
  have heq : (fun x ↦ g (y + τ • (x - y))) = fun x ↦ g (τ • x + (1 - τ) • y) := by
    ext x; congr 1; module
  rw [heq]
  exact M.setIntegral_comp_affine_le (M.measurableSet_cell K) hτ0 ((1 - τ) • y)
    (by
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      have hvec : τ • x + (1 - τ) • y = y + τ • (x - y) := by module
      rw [hvec]; exact (M.convex_cell K).add_smul_sub_mem (hball hy) hx ⟨hτ0.le, hτ1.le⟩)
    hg_nn hg_int

private def taylorRemKernel {d : ℕ} (k : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (τ : ℝ) : ℝ :=
  iteratedFDeriv ℝ (k + 1) u (y + τ • (x - y)) (fun _ : Fin (k + 1) ↦ x - y)

attribute [local irreducible] taylorRemKernel

private lemma integral_pair_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α → β → ℝ} (hf : Integrable (fun p : α × β ↦ f p.1 p.2) (μ.prod ν)) :
    (∫ x, ∫ y, f x y ∂ν ∂μ) = ∫ y, ∫ x, f x y ∂μ ∂ν :=
  MeasureTheory.integral_integral_swap (f := f) hf

/-- General $L^2(K)$ remainder reduction from an integral representation with kernel `R` and a
pointwise-in-`τ` integrated kernel bound `g τ`. -/
theorem ballAvgTaylorPoly_rem_l2_le_of_kernel_bound {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolyhedralMesh d Ω) (deg k : ℕ)
    (K : M.Cell) (xK : EuclideanSpace ℝ (Fin d)) {rB : ℝ} (hrB : 0 < rB)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (deg + 1) u)
    (R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hR_cont : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ ↦
      R p.1 p.2.1 p.2.2)
    (hrep : ∀ x : EuclideanSpace ℝ (Fin d),
      u x - ballAvgTaylorPoly deg xK rB u x =
        (k.factorial : ℝ)⁻¹ * (volume.real (Metric.ball xK rB))⁻¹ *
          ∫ y in Metric.ball xK rB, ∫ τ in (0 : ℝ)..1, (1 - τ) ^ k * R x y τ)
    {g : ℝ → ℝ} (hg_int : IntegrableOn g (Set.Ioo (0 : ℝ) 1))
    (hR_pt : ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      ∫ x in M.cell K, ∫ y in Metric.ball xK rB, (R x y τ) ^ 2 ≤ g τ) :
    ∫ x in M.cell K, (u x - ballAvgTaylorPoly deg xK rB u x) ^ 2 ≤
      ((k.factorial : ℝ)⁻¹) ^ 2 * (volume.real (Metric.ball xK rB))⁻¹ *
        ∫ τ in Set.Ioo (0 : ℝ) 1, g τ := by
  let E := EuclideanSpace ℝ (Fin d)
  let B := Metric.ball xK rB
  have hB_pos : 0 < volume.real B := by
    rw [Measure.real_def, ENNReal.toReal_pos_iff]
    exact ⟨Metric.measure_ball_pos volume xK hrB, measure_ball_lt_top (x := xK) (r := rB)⟩
  have hrem_pt : ∀ x : E,
      (u x - ballAvgTaylorPoly deg xK rB u x) ^ 2 ≤
        ((k.factorial : ℝ)⁻¹) ^ 2 * (volume.real B)⁻¹ *
          ∫ y in B, ∫ τ in Set.Ioo (0 : ℝ) 1, (R x y τ) ^ 2 := by
    intro x
    rw [hrep x]
    have hsq : ((k.factorial : ℝ)⁻¹ * (volume.real B)⁻¹ *
        ∫ y in B, ∫ τ in (0 : ℝ)..1, (1 - τ) ^ k * R x y τ) ^ 2 =
        ((k.factorial : ℝ)⁻¹) ^ 2 * ((volume.real B)⁻¹) ^ 2 *
          (∫ y in B, ∫ τ in (0 : ℝ)..1, (1 - τ) ^ k * R x y τ) ^ 2 := by ring
    rw [hsq]
    let μ_prod : Measure (E × ℝ) := (volume.restrict B).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))
    have hμ_eq : μ_prod = volume.restrict (B ×ˢ Set.Ioo (0 : ℝ) 1) :=
      Measure.prod_restrict B (Set.Ioo (0 : ℝ) 1)
    have hfin1 : IsFiniteMeasure (volume.restrict B) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hfin2 : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
    have hμ_real : μ_prod.real Set.univ = volume.real B := by
      rw [Measure.real_def, Measure.prod_apply MeasurableSet.univ]; simp [Measure.real_def]
    have hRx : Continuous fun q : E × ℝ ↦ R x q.1 q.2 :=
      hR_cont.comp (continuous_const.prodMk continuous_id)
    have hf_cont : Continuous fun q : E × ℝ ↦ (1 - q.2) ^ k * R x q.1 q.2 :=
      (by fun_prop : Continuous fun q : E × ℝ ↦ (1 - q.2) ^ k).mul hRx
    have hf_int1 := integrable_prod_restrict_of_compact (μ := volume) (ν := volume)
      (isCompact_closedBall xK rB) (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      ball_subset_closedBall (Set.Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1)) hf_cont
    have hf_int2 := integrable_prod_restrict_of_compact (μ := volume) (ν := volume)
      (isCompact_closedBall xK rB) (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      ball_subset_closedBall (Set.Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1)) (hf_cont.pow 2)
    have hR_int2 := integrable_prod_restrict_of_compact (μ := volume) (ν := volume)
      (isCompact_closedBall xK rB) (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      ball_subset_closedBall (Set.Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1)) (hRx.pow 2)
    have hfub1 : ∫ y in B, ∫ τ in (0 : ℝ)..1, (1 - τ) ^ k * R x y τ =
        ∫ q : E × ℝ, (1 - q.2) ^ k * R x q.1 q.2 ∂μ_prod := by
      have h_int_eq : ∀ y : E,
          ∫ τ in (0 : ℝ)..1, (1 - τ) ^ k * R x y τ =
            ∫ τ in Set.Ioo (0 : ℝ) 1, (1 - τ) ^ k * R x y τ := fun y ↦ by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      simp_rw [h_int_eq]; exact (MeasureTheory.integral_prod _ hf_int1).symm
    have hcs := sq_integral_le_measureReal_mul_integral_sq hf_int1 hf_int2
    rw [← hfub1, hμ_real] at hcs
    have hdom : ∫ q : E × ℝ, ((1 - q.2) ^ k * R x q.1 q.2) ^ 2 ∂μ_prod ≤
        ∫ q : E × ℝ, (R x q.1 q.2) ^ 2 ∂μ_prod := by
      refine integral_mono_ae hf_int2 hR_int2 ?_
      rw [hμ_eq]
      refine (ae_restrict_mem (measurableSet_ball.prod measurableSet_Ioo)).mono fun q hq ↦ ?_
      have h01 : 0 ≤ 1 - q.2 ∧ 1 - q.2 ≤ 1 := ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
      have hpow : ((1 - q.2) ^ k) ^ 2 ≤ 1 :=
        pow_le_one₀ (pow_nonneg h01.1 k) (pow_le_one₀ h01.1 h01.2)
      calc ((1 - q.2) ^ k * R x q.1 q.2) ^ 2
          = ((1 - q.2) ^ k) ^ 2 * (R x q.1 q.2) ^ 2 := by ring
        _ ≤ 1 * (R x q.1 q.2) ^ 2 := mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
        _ = (R x q.1 q.2) ^ 2 := one_mul _
    rw [MeasureTheory.integral_prod (fun q : E × ℝ ↦ (R x q.1 q.2) ^ 2) hR_int2] at hdom
    have hcs' : (∫ y in B, ∫ τ in (0 : ℝ)..1, (1 - τ) ^ k * R x y τ) ^ 2 ≤
        volume.real B * ∫ y in B, ∫ τ in Set.Ioo (0 : ℝ) 1, (R x y τ) ^ 2 :=
      hcs.trans (mul_le_mul_of_nonneg_left hdom ENNReal.toReal_nonneg)
    have hmul := mul_le_mul_of_nonneg_left hcs'
      (mul_nonneg (sq_nonneg ((k.factorial : ℝ)⁻¹)) (sq_nonneg ((volume.real B)⁻¹)))
    have hcancel : ((k.factorial : ℝ)⁻¹) ^ 2 * ((volume.real B)⁻¹) ^ 2 *
        (volume.real B * ∫ y in B, ∫ τ in Set.Ioo (0 : ℝ) 1, (R x y τ) ^ 2) =
        ((k.factorial : ℝ)⁻¹) ^ 2 * (volume.real B)⁻¹ *
          ∫ y in B, ∫ τ in Set.Ioo (0 : ℝ) 1, (R x y τ) ^ 2 := by
      field_simp [hB_pos.ne']
    linarith
  have hR2_left : Integrable (fun p : (E × E) × ℝ ↦ (R p.1.1 p.1.2 p.2) ^ 2)
      (((volume.restrict (M.cell K)).prod (volume.restrict B)).prod
        (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, Measure.prod_restrict]
    have hcont_l : Continuous fun p : (E × E) × ℝ ↦ (R p.1.1 p.1.2 p.2) ^ 2 :=
      ((hR_cont.comp (continuous_fst.comp continuous_fst |>.prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).pow 2)
    exact (hcont_l.continuousOn.integrableOn_compact
      (((M.isCompact_closure_cell K).prod (isCompact_closedBall xK rB)).prod
        isCompact_Icc)).mono_set
      (Set.prod_mono (Set.prod_mono subset_closure ball_subset_closedBall)
        Set.Ioo_subset_Icc_self)
  have hrem_int_K : IntegrableOn
      (fun x : E ↦ (u x - ballAvgTaylorPoly deg xK rB u x) ^ 2) (M.cell K) := by
    have hcont_P : Continuous (ballAvgTaylorPoly deg xK rB u) :=
      (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (ballAvgTaylorPoly_mem_polyFunSubmodule deg xK rB
          (hu.of_le (by exact_mod_cast Nat.le_succ deg)))).1.continuous
    exact M.integrableOn_cell_of_continuous K ((hu.continuous.sub hcont_P).pow 2)
  have hR2_tau : Integrable (fun τ : ℝ ↦ ∫ x in M.cell K, ∫ y in B, (R x y τ) ^ 2)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    refine hR2_left.integral_prod_right.congr (Filter.Eventually.of_forall fun τ ↦ ?_)
    have hint_xy := integrable_prod_restrict_of_compact (μ := volume) (ν := volume)
      (M.isCompact_closure_cell K) (isCompact_closedBall xK rB)
      subset_closure ball_subset_closedBall
      ((hR_cont.comp (continuous_fst.prodMk
        (continuous_snd.prodMk (continuous_const (y := τ))))).pow 2)
    exact MeasureTheory.integral_prod (fun q : E × E ↦ (R q.1 q.2 τ) ^ 2) hint_xy
  calc ∫ x in M.cell K, (u x - ballAvgTaylorPoly deg xK rB u x) ^ 2
      ≤ ∫ x in M.cell K, ((k.factorial : ℝ)⁻¹) ^ 2 * (volume.real B)⁻¹ *
          ∫ y in B, ∫ τ in Set.Ioo (0 : ℝ) 1, (R x y τ) ^ 2 :=
        setIntegral_mono_on hrem_int_K (hR2_left.integral_prod_left.integral_prod_left.const_mul _)
          (M.measurableSet_cell K) fun x _ ↦ hrem_pt x
    _ = ((k.factorial : ℝ)⁻¹) ^ 2 * (volume.real B)⁻¹ *
          ∫ τ in Set.Ioo (0 : ℝ) 1, ∫ x in M.cell K, ∫ y in B, (R x y τ) ^ 2 := by
        rw [integral_const_mul,
          ← MeasureTheory.integral_prod
            (fun q : E × E ↦ ∫ τ in Set.Ioo (0 : ℝ) 1, (R q.1 q.2 τ) ^ 2)
            hR2_left.integral_prod_left,
          integral_pair_swap (f := fun (q : E × E) (τ : ℝ) ↦ (R q.1 q.2 τ) ^ 2) hR2_left]
        congr 1
        refine integral_congr_ae (hR2_left.prod_left_ae.mono fun τ hτ ↦ ?_)
        exact MeasureTheory.integral_prod (fun q : E × E ↦ (R q.1 q.2 τ) ^ 2) hτ
    _ ≤ ((k.factorial : ℝ)⁻¹) ^ 2 * (volume.real B)⁻¹ * ∫ τ in Set.Ioo (0 : ℝ) 1, g τ :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_on hR2_tau hg_int measurableSet_Ioo hR_pt) (by positivity)

/-- Integer-order $L^2(K)$ error estimate for the ball-averaged Taylor polynomial `P_k(u)`. -/
theorem exists_ballAvgTaylorPoly_l2_le {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (M : PolyhedralMesh d Ω) {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    ∃ C_rem > 0, ∀ (K : M.Cell) (xK : EuclideanSpace ℝ (Fin d)),
      Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K →
      ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (k + 1) u →
        ∫ x in M.cell K,
          (u x - ballAvgTaylorPoly k xK (ρ * M.cellDiam K) u x) ^ 2 ≤
        C_rem * M.cellDiam K ^ (2 * (k + 1)) *
          ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k + 1) u z‖ ^ 2 := by
  refine ⟨((k.factorial : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ d * (ρ⁻¹ ^ d + 1), by positivity,
    fun K xK hball u hu ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin d)
  let hK := M.cellDiam K
  have hhK : 0 < hK := M.cellDiam_pos K
  let rB := ρ * hK
  have hrB : 0 < rB := mul_pos hρ hhK
  let B := Metric.ball xK rB
  have hB_pos : 0 < volume.real B := by
    rw [Measure.real_def, ENNReal.toReal_pos_iff]
    exact ⟨Metric.measure_ball_pos volume xK hrB, measure_ball_lt_top (x := xK) (r := rB)⟩
  let G : E → E → ℝ → ℝ := taylorRemKernel k u
  have hG_cont : Continuous fun p : E × E × ℝ ↦ G p.1 p.2.1 p.2.2 := by
    unfold G taylorRemKernel
    exact continuous_iteratedFDeriv_apply hu (by fun_prop)
      (continuous_pi fun _ ↦ continuous_fst.sub (continuous_fst.comp continuous_snd))
  have hK_meas : MeasurableSet (M.cell K) := M.measurableSet_cell K
  have hJ_nn : 0 ≤ ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k + 1) u z‖ ^ 2 :=
    setIntegral_nonneg hK_meas fun _ _ ↦ sq_nonneg _
  have hJ_int : IntegrableOn (fun z : E ↦ ‖iteratedFDeriv ℝ (k + 1) u z‖ ^ 2) (M.cell K) :=
    M.integrableOn_cell_of_continuous K ((hu.continuous_iteratedFDeriv le_rfl).norm.pow 2)
  let I_τ : ℝ → ℝ := fun τ ↦
    ∫ x in M.cell K, ∫ y in B, ‖iteratedFDeriv ℝ (k + 1) u (y + τ • (x - y))‖ ^ 2
  have hI_bound : ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      ∫ x in M.cell K, ∫ y in B, (G x y τ) ^ 2 ≤ hK ^ (2 * (k + 1)) * I_τ τ := by
    intro τ _
    have hcont_xy : Continuous fun q : E × E ↦ (G q.1 q.2 τ) ^ 2 :=
      ((hG_cont.comp (continuous_fst.prodMk
        (continuous_snd.prodMk (continuous_const (y := τ))))).pow 2)
    have hcont_D : Continuous fun q : E × E ↦
        ‖iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2))‖ ^ 2 :=
      (((hu.continuous_iteratedFDeriv le_rfl).comp (by fun_prop)).norm.pow 2)
    have hcomp_KB := (M.isCompact_closure_cell K).prod (isCompact_closedBall xK rB)
    have hsub_KB : M.cell K ×ˢ B ⊆ closure (M.cell K) ×ˢ Metric.closedBall xK rB :=
      Set.prod_mono subset_closure ball_subset_closedBall
    have hint1 : Integrable (fun q : E × E ↦ (G q.1 q.2 τ) ^ 2)
        ((volume.restrict (M.cell K)).prod (volume.restrict B)) := by
      rw [Measure.prod_restrict]
      exact (hcont_xy.continuousOn.integrableOn_compact hcomp_KB).mono_set hsub_KB
    have hint2 : Integrable
        (fun q : E × E ↦
          hK ^ (2 * (k + 1)) * ‖iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2))‖ ^ 2)
        ((volume.restrict (M.cell K)).prod (volume.restrict B)) := by
      rw [Measure.prod_restrict]
      exact ((continuous_const.mul hcont_D).continuousOn.integrableOn_compact hcomp_KB).mono_set
        hsub_KB
    rw [← MeasureTheory.integral_prod _ hint1]
    have hmono := integral_mono_ae hint1 hint2 ?_
    · rw [MeasureTheory.integral_prod _ hint2] at hmono
      calc ∫ q : E × E, (G q.1 q.2 τ) ^ 2 ∂(volume.restrict (M.cell K)).prod (volume.restrict B)
          ≤ ∫ x in M.cell K, ∫ y in B,
              hK ^ (2 * (k + 1)) * ‖iteratedFDeriv ℝ (k + 1) u (y + τ • (x - y))‖ ^ 2 := hmono
        _ = hK ^ (2 * (k + 1)) * I_τ τ := by
            have hinner : ∀ x : E,
                (∫ y in B,
                  hK ^ (2 * (k + 1)) * ‖iteratedFDeriv ℝ (k + 1) u (y + τ • (x - y))‖ ^ 2) =
                hK ^ (2 * (k + 1)) *
                  ∫ y in B, ‖iteratedFDeriv ℝ (k + 1) u (y + τ • (x - y))‖ ^ 2 := fun _ ↦
              integral_const_mul _ _
            simp_rw [hinner]
            exact integral_const_mul _ _
    · rw [Measure.prod_restrict]
      refine (ae_restrict_mem (hK_meas.prod measurableSet_ball)).mono fun q hq ↦ ?_
      have hdist : ‖q.1 - q.2‖ ≤ hK := by
        simpa [dist_eq_norm] using
          M.dist_le_cellDiam_of_mem_closure (subset_closure hq.1) (subset_closure (hball hq.2))
      have hnorm : |G q.1 q.2 τ| ≤
          ‖iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2))‖ * hK ^ (k + 1) := by
        calc |G q.1 q.2 τ|
            ≤ ‖iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2))‖ *
                ∏ _ : Fin (k + 1), ‖q.1 - q.2‖ := by
              simpa only [G, taylorRemKernel, Real.norm_eq_abs] using
                ContinuousMultilinearMap.le_opNorm
                  (iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2)))
                  (fun _ : Fin (k + 1) ↦ q.1 - q.2)
          _ = ‖iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2))‖ *
                ‖q.1 - q.2‖ ^ (k + 1) := by
              simp [Finset.prod_const, Fintype.card_fin]
          _ ≤ ‖iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2))‖ * hK ^ (k + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist _) (norm_nonneg _)
      calc (G q.1 q.2 τ) ^ 2 = |G q.1 q.2 τ| ^ 2 := (sq_abs _).symm
        _ ≤ (‖iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2))‖ * hK ^ (k + 1)) ^ 2 := by
            gcongr
        _ = hK ^ (2 * (k + 1)) *
              ‖iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2))‖ ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm (k + 1) 2]; ring
  have hI_int : IntegrableOn I_τ (Set.Ioo (0 : ℝ) 1) := by
    have hcont_tri : Continuous fun p : ℝ × E × E ↦
        ‖iteratedFDeriv ℝ (k + 1) u (p.2.2 + p.1 • (p.2.1 - p.2.2))‖ ^ 2 :=
      (((hu.continuous_iteratedFDeriv le_rfl).comp (by fun_prop)).norm.pow 2)
    have h3 : Integrable (fun p : ℝ × E × E ↦
        ‖iteratedFDeriv ℝ (k + 1) u (p.2.2 + p.1 • (p.2.1 - p.2.2))‖ ^ 2)
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
          ((volume.restrict (M.cell K)).prod (volume.restrict B))) := by
      rw [Measure.prod_restrict, Measure.prod_restrict]
      exact (hcont_tri.continuousOn.integrableOn_compact
        (isCompact_Icc.prod
          ((M.isCompact_closure_cell K).prod (isCompact_closedBall xK rB)))).mono_set
        (Set.prod_mono Set.Ioo_subset_Icc_self
          (Set.prod_mono subset_closure ball_subset_closedBall))
    have hswap_I : I_τ = fun τ : ℝ ↦
        ∫ q : E × E, ‖iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2))‖ ^ 2
          ∂(volume.restrict (M.cell K)).prod (volume.restrict B) := by
      ext τ
      have hcont_xy : Continuous fun q : E × E ↦
          ‖iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2))‖ ^ 2 :=
        (((hu.continuous_iteratedFDeriv le_rfl).comp (by fun_prop)).norm.pow 2)
      have hint_xy : Integrable (fun q : E × E ↦
          ‖iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2))‖ ^ 2)
          ((volume.restrict (M.cell K)).prod (volume.restrict B)) := by
        rw [Measure.prod_restrict]
        exact (hcont_xy.continuousOn.integrableOn_compact
          ((M.isCompact_closure_cell K).prod (isCompact_closedBall xK rB))).mono_set
          (Set.prod_mono subset_closure ball_subset_closedBall)
      exact (MeasureTheory.integral_prod _ hint_xy).symm
    change Integrable I_τ (volume.restrict (Set.Ioo (0 : ℝ) 1))
    rw [hswap_I]
    exact h3.integral_prod_left
  have h_half1 : ∀ τ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      I_τ τ ≤ (2 : ℝ) ^ d * volume.real (M.cell K) *
        ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k + 1) u z‖ ^ 2 := by
    intro τ hτ
    have hcont_xy : Continuous fun q : E × E ↦
        ‖iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2))‖ ^ 2 :=
      (((hu.continuous_iteratedFDeriv le_rfl).comp (by fun_prop)).norm.pow 2)
    have hprod_xy : Integrable (fun q : E × E ↦
        ‖iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2))‖ ^ 2)
        ((volume.restrict (M.cell K)).prod (volume.restrict B)) := by
      rw [Measure.prod_restrict]
      exact (hcont_xy.continuousOn.integrableOn_compact
        ((M.isCompact_closure_cell K).prod (isCompact_closedBall xK rB))).mono_set
        (Set.prod_mono subset_closure ball_subset_closedBall)
    have hK_ne_top : volume (M.cell K) ≠ ⊤ :=
      ((measure_mono subset_closure).trans_lt (M.isCompact_closure_cell K).measure_lt_top).ne
    calc I_τ τ
        ≤ ∫ _x in M.cell K,
            ((2 : ℝ) ^ d * ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k + 1) u z‖ ^ 2) :=
          setIntegral_mono_on hprod_xy.integral_prod_left (integrableOn_const (hs := hK_ne_top))
            hK_meas fun x hx ↦
              M.setIntegral_ball_comp_affine_le hball hx hτ.1 hτ.2 (fun _ ↦ sq_nonneg _) hJ_int
      _ = (2 : ℝ) ^ d * volume.real (M.cell K) *
            ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k + 1) u z‖ ^ 2 := by
          rw [setIntegral_const, smul_eq_mul]; ring
  have h_half2 : ∀ τ ∈ Set.Ioo (1 / 2 : ℝ) 1,
      I_τ τ ≤ (2 : ℝ) ^ d * volume.real B *
        ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k + 1) u z‖ ^ 2 := by
    intro τ hτ
    have hcont_xy : Continuous fun q : E × E ↦
        ‖iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2))‖ ^ 2 :=
      (((hu.continuous_iteratedFDeriv le_rfl).comp (by fun_prop)).norm.pow 2)
    have hint_xy : Integrable (fun q : E × E ↦
        ‖iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2))‖ ^ 2)
        ((volume.restrict (M.cell K)).prod (volume.restrict B)) := by
      rw [Measure.prod_restrict]
      exact (hcont_xy.continuousOn.integrableOn_compact
        ((M.isCompact_closure_cell K).prod (isCompact_closedBall xK rB))).mono_set
        (Set.prod_mono subset_closure ball_subset_closedBall)
    dsimp only [I_τ]
    rw [integral_pair_swap
      (f := fun (x y : E) ↦ ‖iteratedFDeriv ℝ (k + 1) u (y + τ • (x - y))‖ ^ 2) hint_xy]
    have hpow_le : τ⁻¹ ^ d ≤ (2 : ℝ) ^ d :=
      pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [hτ.1]))
        ((inv_le_comm₀ (by linarith [hτ.1]) zero_lt_two).mpr (by linarith [hτ.1])) d
    calc ∫ y in B, ∫ x in M.cell K, ‖iteratedFDeriv ℝ (k + 1) u (y + τ • (x - y))‖ ^ 2
        ≤ ∫ _y in B, ((2 : ℝ) ^ d * ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k + 1) u z‖ ^ 2) :=
          setIntegral_mono_on hint_xy.integral_prod_right
            (integrableOn_const (hs := (measure_ball_lt_top (x := xK) (r := rB)).ne))
            measurableSet_ball fun y hy ↦
              (M.setIntegral_cell_comp_affine_le hball hy (by linarith [hτ.1]) hτ.2
                (fun _ ↦ sq_nonneg _) hJ_int).trans
                (mul_le_mul_of_nonneg_right hpow_le hJ_nn)
      _ = (2 : ℝ) ^ d * volume.real B *
            ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k + 1) u z‖ ^ 2 := by
          rw [setIntegral_const, smul_eq_mul]; ring
  have hsplit_tau : ∫ τ in Set.Ioo (0 : ℝ) 1, I_τ τ =
      (∫ τ in Set.Ioo (0 : ℝ) (1 / 2), I_τ τ) + (∫ τ in Set.Ioo (1 / 2 : ℝ) 1, I_τ τ) := by
    have h1 : Set.Ioo (0 : ℝ) 1 =ᵐ[volume] Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2 : ℝ) 1 := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun x hx ↦ ?_) (measure_singleton (1 / 2 : ℝ)),
        measure_mono_null (fun x hx ↦ ?_) measure_empty⟩
      · simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union] at hx
        rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
        · exact False.elim (hx.2 (Or.inl ⟨hx.1.1, hlt⟩))
        · rfl
        · exact False.elim (hx.2 (Or.inr ⟨hgt, hx.1.2⟩))
      · simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Ioo] at hx
        rcases hx.1 with h | h
        · exact False.elim (hx.2 ⟨h.1, by linarith [h.2]⟩)
        · exact False.elim (hx.2 ⟨by linarith [h.1], h.2⟩)
    have hI_int1 : IntegrableOn I_τ (Set.Ioo (0 : ℝ) (1 / 2)) :=
      hI_int.mono_set (Set.Ioo_subset_Ioo_right (by norm_num))
    have hI_int2 : IntegrableOn I_τ (Set.Ioo (1 / 2 : ℝ) 1) :=
      hI_int.mono_set (Set.Ioo_subset_Ioo_left (by norm_num))
    rw [setIntegral_congr_set h1]
    exact setIntegral_union (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1])
      measurableSet_Ioo hI_int1 hI_int2
  have hint_half1 : ∫ τ in Set.Ioo (0 : ℝ) (1 / 2), I_τ τ ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ d * volume.real (M.cell K) *
        ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k + 1) u z‖ ^ 2) := by
    have hI_int1 : IntegrableOn I_τ (Set.Ioo (0 : ℝ) (1 / 2)) :=
      hI_int.mono_set (Set.Ioo_subset_Ioo_right (by norm_num))
    calc ∫ τ in Set.Ioo (0 : ℝ) (1 / 2), I_τ τ
        ≤ ∫ _τ in Set.Ioo (0 : ℝ) (1 / 2),
            ((2 : ℝ) ^ d * volume.real (M.cell K) *
              ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k + 1) u z‖ ^ 2) :=
          setIntegral_mono_on hI_int1 (integrableOn_const (hs := by simp))
            measurableSet_Ioo h_half1
      _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ d * volume.real (M.cell K) *
            ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k + 1) u z‖ ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo]; norm_num
  have hint_half2 : ∫ τ in Set.Ioo (1 / 2 : ℝ) 1, I_τ τ ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ d * volume.real B *
        ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k + 1) u z‖ ^ 2) := by
    have hI_int2 : IntegrableOn I_τ (Set.Ioo (1 / 2 : ℝ) 1) :=
      hI_int.mono_set (Set.Ioo_subset_Ioo_left (by norm_num))
    calc ∫ τ in Set.Ioo (1 / 2 : ℝ) 1, I_τ τ
        ≤ ∫ _τ in Set.Ioo (1 / 2 : ℝ) 1,
            ((2 : ℝ) ^ d * volume.real B *
              ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k + 1) u z‖ ^ 2) :=
          setIntegral_mono_on hI_int2 (integrableOn_const (hs := by simp))
            measurableSet_Ioo h_half2
      _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ d * volume.real B *
            ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k + 1) u z‖ ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo]; norm_num
  have hmain := M.ballAvgTaylorPoly_rem_l2_le_of_kernel_bound k k K xK hrB hu G hG_cont
    (fun x ↦ by
      have h := sub_ballAvgTaylorPoly_eq_integral (xK := xK) hrB hu x
      simpa only [G, taylorRemKernel] using h)
    (hI_int.const_mul _) hI_bound
  rw [integral_const_mul] at hmain
  have hvol_ratio : (volume.real B)⁻¹ * volume.real (M.cell K) ≤ ρ⁻¹ ^ d := by
    have hK_le := M.cell_volume_real_le hρ hball
    have hB_eq : volume.real B =
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * rB ^ d := by
      dsimp only [B]
      rw [Measure.real_def, Measure.addHaar_ball volume xK hrB.le, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin,
        ← Measure.real_def, mul_comm]
    have hω_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
    calc (volume.real B)⁻¹ * volume.real (M.cell K)
        ≤ (volume.real B)⁻¹ *
            (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * hK ^ d) := by gcongr
      _ = ρ⁻¹ ^ d := by
          rw [hB_eq]; dsimp [rB]; rw [mul_pow, inv_pow]
          field_simp [hω_pos.ne', hρ.ne', hhK.ne']
  have h1 : ((k.factorial : ℝ)⁻¹) ^ 2 * (volume.real B)⁻¹ *
      (hK ^ (2 * (k + 1)) *
        ((1 / 2 : ℝ) * ((2 : ℝ) ^ d * volume.real (M.cell K) *
            ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k + 1) u z‖ ^ 2) +
          (1 / 2 : ℝ) * ((2 : ℝ) ^ d * volume.real B *
            ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k + 1) u z‖ ^ 2))) =
      ((k.factorial : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ d *
        ((1 / 2 : ℝ) * ((volume.real B)⁻¹ * volume.real (M.cell K)) + (1 / 2 : ℝ)) *
        hK ^ (2 * (k + 1)) * ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k + 1) u z‖ ^ 2 := by
    field_simp [hB_pos.ne']
  have h2 : (1 / 2 : ℝ) * ((volume.real B)⁻¹ * volume.real (M.cell K)) + (1 / 2 : ℝ) ≤
      ρ⁻¹ ^ d + 1 := by
    nlinarith [hvol_ratio, pow_nonneg (inv_nonneg.mpr hρ.le) d]
  have hI_tot : ∫ τ in Set.Ioo (0 : ℝ) 1, I_τ τ ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ d * volume.real (M.cell K) *
          ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k + 1) u z‖ ^ 2) +
        (1 / 2 : ℝ) * ((2 : ℝ) ^ d * volume.real B *
          ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k + 1) u z‖ ^ 2) := by
    rw [hsplit_tau]; exact add_le_add hint_half1 hint_half2
  exact hmain.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hI_tot (pow_nonneg hhK.le _)) (by positivity)).trans
    (by rw [h1]; gcongr))

end PolyhedralMesh

end AveragedTaylor

end NumericalAnalysis.PolyhedralFEM

end
