/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.Homogenization.DifferenceOperators
public import PaperLib.Dynamics.Ergodic.TempelmanErgodic.Basic

import PaperLib.Dynamics.Ergodic.TempelmanErgodic.RegularLattice
import Mathlib.Data.Rat.Cast.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Continuous-Scale Ergodic Mesh Averaging and Weak $L^2$ Convergence

Continuous-scale ($\varepsilon \to 0^+$) ergodic mesh-averaging bounds and weak $L^2(Q)$
convergence of piecewise-constant mesh extensions $P_\varepsilon(f \circ T_\cdot \omega)$ for
ergodic measure-preserving $\mathbb{Z}^d$-actions, proved via the Tempelman--Krengel regular
lattice ergodic theorem under standard Lean axioms.

## Main results

* `PaperLib.EllipticHomogenization.isMeasurePreservingAddAction_of_zdAction`: bridges a
  coordinatewise measurable, measure-preserving $\mathbb{Z}^d$-action to
  `PaperLib.MeasureTheory.IsMeasurePreservingAddAction`.
* `PaperLib.EllipticHomogenization.isErgodicAddAction_of_zdAction`: bridges a.e.-invariant-set
  ergodicity for a $\mathbb{Z}^d$-action to `PaperLib.MeasureTheory.IsErgodicAddAction`.
* `PaperLib.EllipticHomogenization.ae_eventually_meshSum_le_of_ergodic`: almost-sure eventual
  continuous-scale $L^1$ bound for $\varepsilon^d \sum_{k \in \overline{Q}_\varepsilon} f(T_k
  \omega)$ as $\varepsilon \to 0^+$.
* `PaperLib.EllipticHomogenization.ae_tendsto_setIntegral_meshExtend_ergodic`: almost-sure
  continuous-scale weak $L^2(Q)$ convergence of $P_\varepsilon(f \circ T_\cdot \omega)$ to
  $\mathbb{E}[f]$ as $\varepsilon \to 0^+$.

## References

* U. Krengel, *Ergodic Theorems*, de Gruyter Studies in Mathematics 6, Walter de Gruyter, 1985.
* A. Piatnitski and E. Remy, *Homogenization of elliptic difference operators*, SIAM J. Math.
  Anal. 33(1), 53--83, 2001.
* A. A. Tempelman, *Ergodic theorems for general dynamical systems*, Trudy Moskov. Mat. Obšč.
  26, 95--132, 1972.
-/

public section

open EllipticHomogenization
open Filter Function MeasureTheory PaperLib.MeasureTheory Set TauCeti TopologicalSpace
open scoped BigOperators Distributions ENNReal InnerProductSpace Pointwise symmDiff Topology

namespace PaperLib.EllipticHomogenization

noncomputable section

section Bridges

/-- A measurable, measure-preserving $\mathbb{Z}^d$-action satisfies
`PaperLib.MeasureTheory.IsMeasurePreservingAddAction`. -/
theorem isMeasurePreservingAddAction_of_zdAction
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {T : (Fin d → ℤ) → Ω → Ω} {μ : Measure Ω}
    (hT_meas : ∀ k, Measurable (T k)) (hT0 : ∀ ω, T 0 ω = ω)
    (hTadd : ∀ x y ω, T (x + y) ω = T x (T y ω))
    (hmp : ∀ k, MeasurePreserving (T k) μ μ) :
    PaperLib.MeasureTheory.IsMeasurePreservingAddAction T μ := by
  refine isMeasurePreservingAddAction_iff.mpr ⟨hT0, hTadd, ?_, hmp⟩
  intro s hs
  have hpre : uncurry T ⁻¹' s = ⋃ k : Fin d → ℤ, ({k} : Set (Fin d → ℤ)) ×ˢ (T k ⁻¹' s) := by
    ext ⟨k, ω⟩
    simp [uncurry]
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦ (MeasurableSet.singleton k).prod (hT_meas k hs)

/-- An a.e.-invariant-set ergodic $\mathbb{Z}^d$-action satisfies
`PaperLib.MeasureTheory.IsErgodicAddAction`. -/
theorem isErgodicAddAction_of_zdAction
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {T : (Fin d → ℤ) → Ω → Ω} {μ : Measure Ω}
    (herg : ∀ s : Set Ω, MeasurableSet s → (∀ k, T k ⁻¹' s =ᵐ[μ] s) → μ s = 0 ∨ μ sᶜ = 0) :
    PaperLib.MeasureTheory.IsErgodicAddAction T μ :=
  isErgodicAddAction_iff.mpr fun s hs hinv ↦
    herg s hs fun k ↦ (measure_symmDiff_eq_zero_iff.mp (hinv k)).symm

private lemma ae_tendsto_finset_avg_of_ergodic.{u}
    {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    {T : (Fin d → ℤ) → Ω → Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT_meas : ∀ k, Measurable (T k)) (hT0 : ∀ ω, T 0 ω = ω)
    (hTadd : ∀ x y ω, T (x + y) ω = T x (T y ω))
    (hmp : ∀ k, MeasurePreserving (T k) μ μ)
    (herg : ∀ s : Set Ω, MeasurableSet s → (∀ k, T k ⁻¹' s =ᵐ[μ] s) → μ s = 0 ∨ μ sᶜ = 0)
    {D : ℕ → Finset (Fin d → ℤ)}
    (hD : IsPointwiseAveragingSetSeq.{u, 0} Measure.count (fun n ↦ (D n : Set (Fin d → ℤ))))
    {f : Ω → ℝ} (hf : Integrable f μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ((D n).card : ℝ)⁻¹ * ∑ k ∈ D n, f (T k ω))
      atTop (𝓝 (∫ ω', f ω' ∂μ)) := by
  have hact := isMeasurePreservingAddAction_of_zdAction hT_meas hT0 hTadd hmp
  have herg' := isErgodicAddAction_of_zdAction herg
  have hpt := (isPointwiseAveragingSetSeq_iff.mp hD).2 μ T hact f hf
  have hce := herg'.condExp_ae_eq_integral hf
  filter_upwards [hpt, hce] with ω hω hω_eq
  rw [hω_eq] at hω
  exact hω.congr fun n ↦ addActionSetAvg_count_finset (D n) T f ω

end Bridges

section MeshSumBound

private lemma card_symmBox (d n : ℕ) : (symmBox d n).card = (2 * n + 1) ^ d := by
  have hcard1 : (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1 := by
    rw [Int.card_Icc]; omega
  rw [symmBox_def, Pi.card_Icc, Finset.prod_const, Finset.card_fin, hcard1]

/-- Almost-sure eventual continuous-scale $L^1$ mesh-sum bound on `discreteClosureFinset` for an
ergodic measure-preserving $\mathbb{Z}^d$-action. -/
theorem ae_eventually_meshSum_le_of_ergodic
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {T : (Fin d → ℤ) → Ω → Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT_meas : ∀ k, Measurable (T k)) (hT0 : ∀ ω, T 0 ω = ω)
    (hTadd : ∀ x y ω, T (x + y) ω = T x (T y ω))
    (hmp : ∀ k, MeasurePreserving (T k) μ μ)
    (herg : ∀ s : Set Ω, MeasurableSet s → (∀ k, T k ⁻¹' s =ᵐ[μ] s) → μ s = 0 ∨ μ sᶜ = 0)
    {Q : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ} (hR : 0 < R) (hQ_ball : Q ⊆ Metric.ball 0 R)
    (hQ_bdd : Bornology.IsBounded Q) (Λ : Finset (Fin d → ℤ))
    {f : Ω → ℝ} (hf_int : Integrable f μ) (hf_nn : ∀ ω, 0 ≤ f ω)
    {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ω ∂μ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hε : 0 < ε),
      ε ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQ_bdd hε, f (T k ω) ≤
        (2 * R + 4) ^ d * (∫ ω', f ω' ∂μ + η) := by
  let M : ℕ := Λ.sup fun z ↦ Finset.univ.sup fun r : Fin d ↦ (z r).natAbs
  have hM : ∀ z ∈ Λ, ∀ r : Fin d, |(z r : ℝ)| ≤ (M : ℝ) := fun z hz r ↦ by
    have h1 : (z r).natAbs ≤ M :=
      (Finset.le_sup (f := fun r : Fin d ↦ (z r).natAbs) (Finset.mem_univ r)).trans
        (Finset.le_sup (f := fun z ↦ Finset.univ.sup fun r : Fin d ↦ (z r).natAbs) hz)
    have h2 : |(z r : ℝ)| = ((z r).natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact h2.trans_le (Nat.cast_le.mpr h1)
  let N : ℝ → ℕ := fun ε ↦ ⌊(R + 1) / ε⌋₊ + 1
  have hN_tend : Tendsto N (𝓝[>] (0 : ℝ)) atTop := by
    rw [tendsto_atTop]
    intro m
    filter_upwards [Ioo_mem_nhdsGT (div_pos (by linarith : (0 : ℝ) < R + 1)
      (Nat.cast_add_one_pos m))] with ε ⟨hε_pos, hε_lt⟩
    have hm_le : (m : ℝ) < (R + 1) / ε := by
      rw [lt_div_iff₀ hε_pos]
      calc (m : ℝ) * ε < (m + 1 : ℝ) * ε := by nlinarith
        _ < (m + 1 : ℝ) * ((R + 1) / (m + 1 : ℝ)) :=
            mul_lt_mul_of_pos_left hε_lt (Nat.cast_add_one_pos m)
        _ = R + 1 := mul_div_cancel₀ _ (Nat.cast_add_one_pos m).ne'
    have hle : m ≤ ⌊(R + 1) / ε⌋₊ := Nat.le_floor hm_le.le
    dsimp only [N]
    omega
  have hsub : ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ 1 / ((M : ℝ) + 1) →
      discreteClosureFinset Q Λ hQ_bdd hε ⊆ symmBox d (N ε) := by
    intro ε hε hεM k hk
    have hMε : (M : ℝ) ≤ 1 / ε := by
      rw [le_div_iff₀ hε]
      calc (M : ℝ) * ε ≤ ((M : ℝ) + 1) * ε := by nlinarith
        _ ≤ ((M : ℝ) + 1) * (1 / ((M : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hεM (by positivity)
        _ = 1 := mul_one_div_cancel (by positivity)
    have hgrid_bound : ∀ x ∈ discreteGrid Q ε, ∀ r : Fin d, |(x r : ℝ)| < R / ε := fun x hx r ↦ by
      have hnorm : ‖gridPoint ε x‖ < R := by simpa [Metric.mem_ball] using hQ_ball hx
      have hcoord : ε * |(x r : ℝ)| < R := by
        rw [← abs_of_pos hε, ← abs_mul]
        simpa only [Real.norm_eq_abs, gridPoint_apply] using
          (PiLp.norm_apply_le (gridPoint ε x) r).trans_lt hnorm
      rwa [lt_div_iff₀' hε]
    rw [mem_symmBox_iff]
    intro r
    have hkr_abs : |(k r : ℝ)| ≤ (N ε : ℝ) := by
      rcases mem_discreteClosure.mp (mem_discreteClosureFinset.mp hk) with
        hk_grid | ⟨⟨x, hx, z, hz, rfl⟩, _⟩
      · calc |(k r : ℝ)| ≤ R / ε := (hgrid_bound k hk_grid r).le
          _ ≤ (R + 1) / ε := div_le_div_of_nonneg_right (by linarith) hε.le
          _ ≤ (N ε : ℝ) := by
              dsimp only [N]; push_cast; exact (Nat.lt_floor_add_one _).le
      · calc |(((x + z) r : ℤ) : ℝ)| = |(x r : ℝ) + (z r : ℝ)| := by
              simp only [Pi.add_apply, Int.cast_add]
          _ ≤ |(x r : ℝ)| + |(z r : ℝ)| := abs_add_le _ _
          _ ≤ R / ε + (M : ℝ) := add_le_add (hgrid_bound x hx r).le (hM z hz r)
          _ ≤ R / ε + 1 / ε := add_le_add le_rfl hMε
          _ = (R + 1) / ε := by ring
          _ ≤ (N ε : ℝ) := by
              dsimp only [N]; push_cast; exact (Nat.lt_floor_add_one _).le
    have habs := abs_le.mp hkr_abs
    exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
  have hvol_le : ∀ {ε : ℝ}, 0 < ε → ε ≤ 2 / 3 →
      ε ^ d * ((symmBox d (N ε)).card : ℝ) ≤ (2 * R + 4) ^ d := by
    intro ε hε hε23
    rw [card_symmBox, Nat.cast_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have hfl : (⌊(R + 1) / ε⌋₊ : ℝ) ≤ (R + 1) / ε := Nat.floor_le (by positivity)
    have h1 : ε * (2 * (N ε : ℝ) + 1) ≤ ε * (2 * ((R + 1) / ε + 1) + 1) := by
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      dsimp only [N]; push_cast; linarith
    have h2 : ε * (2 * ((R + 1) / ε + 1) + 1) = 2 * R + 2 + 3 * ε := by
      field_simp [hε.ne']; ring
    push_cast
    linarith
  have havg := ae_tendsto_finset_avg_of_ergodic hT_meas hT0 hTadd hmp herg
    (isPointwiseAveragingSetSeq_symmBox d) hf_int
  have hint_nn : 0 ≤ ∫ ω', f ω' ∂μ := integral_nonneg hf_nn
  filter_upwards [havg] with ω hω
  have hev_avg : ∀ᶠ n in atTop,
      ((symmBox d n).card : ℝ)⁻¹ * ∑ k ∈ symmBox d n, f (T k ω) ≤ ∫ ω', f ω' ∂μ + η :=
    ((tendsto_order.mp hω).2 (∫ ω', f ω' ∂μ + η) (by linarith)).mono fun _ h ↦ h.le
  have hev_ε := hN_tend.eventually hev_avg
  have hδ_pos : (0 : ℝ) < min (1 / ((M : ℝ) + 1)) (2 / 3) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hδ_pos, hev_ε] with ε ⟨_, hε_lt⟩ hε_avg hε
  have hεM : ε ≤ 1 / ((M : ℝ) + 1) := (hε_lt.trans_le (min_le_left _ _)).le
  have hε23 : ε ≤ 2 / 3 := (hε_lt.trans_le (min_le_right _ _)).le
  have hcard_pos : (0 : ℝ) < ((symmBox d (N ε)).card : ℝ) := by
    rw [card_symmBox]; positivity
  have hsum_box : ∑ k ∈ symmBox d (N ε), f (T k ω) ≤
      ((symmBox d (N ε)).card : ℝ) * (∫ ω', f ω' ∂μ + η) := by
    rwa [inv_mul_le_iff₀ hcard_pos] at hε_avg
  calc ε ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQ_bdd hε, f (T k ω)
      ≤ ε ^ d * ∑ k ∈ symmBox d (N ε), f (T k ω) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (hsub hε hεM) fun _ _ _ ↦ hf_nn _)
          (pow_nonneg hε.le d)
    _ ≤ ε ^ d * (((symmBox d (N ε)).card : ℝ) * (∫ ω', f ω' ∂μ + η)) :=
        mul_le_mul_of_nonneg_left hsum_box (pow_nonneg hε.le d)
    _ = (ε ^ d * ((symmBox d (N ε)).card : ℝ)) * (∫ ω', f ω' ∂μ + η) := by ring
    _ ≤ (2 * R + 4) ^ d * (∫ ω', f ω' ∂μ + η) :=
        mul_le_mul_of_nonneg_right (hvol_le hε hε23) (by linarith)

end MeshSumBound

section WeakL2Ergodic

private lemma card_Icc_vadd_single_symmDiff_le {d : ℕ} (u v : Fin d → ℤ) (l : Fin d) :
    (Finset.Icc u v ∆ ((Pi.single l 1 : Fin d → ℤ) +ᵥ Finset.Icc u v)).card ≤
      2 * ∏ i ∈ Finset.univ.erase l, (Finset.Icc (u i) (v i)).card := by
  classical
  let e : Fin d → ℤ := (Pi.single l 1 : Fin d → ℤ)
  let B : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun i ↦ if i = l then ({u l, v l + 1} : Finset ℤ) else Finset.Icc (u i) (v i)
  have hsub : Finset.Icc u v ∆ (e +ᵥ Finset.Icc u v) ⊆ B := by
    intro x hx; rw [Finset.mem_symmDiff] at hx; simp only [B, Fintype.mem_piFinset]
    rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · have hlo : ∀ j, u j ≤ x j := (Finset.mem_Icc.mp hx1).1
      have hhi : ∀ j, x j ≤ v j := (Finset.mem_Icc.mp hx1).2
      have hxl : x l = u l := by
        by_contra hne; apply hx2
        refine Finset.mem_vadd_finset.mpr ⟨x - e, Finset.mem_Icc.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩,
          add_sub_cancel _ _⟩ <;> by_cases hj : j = l
        · subst hj; have := hlo j; simp only [e, Pi.sub_apply, Pi.single_eq_same]; omega
        · simp only [e, Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero]; exact hlo j
        · subst hj; have := hhi j; simp only [e, Pi.sub_apply, Pi.single_eq_same]; omega
        · simp only [e, Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero]; exact hhi j
      intro i; split_ifs with hil
      · subst hil; simp [hxl]
      · exact Finset.mem_Icc.mpr ⟨hlo i, hhi i⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_vadd_finset.mp hx1
      have hlo : ∀ j, u j ≤ y j := (Finset.mem_Icc.mp hy).1
      have hhi : ∀ j, y j ≤ v j := (Finset.mem_Icc.mp hy).2
      have hyl : (e +ᵥ y) l = v l + 1 := by
        simp only [e, vadd_eq_add, Pi.add_apply, Pi.single_eq_same]
        by_contra hne; apply hx2
        refine Finset.mem_Icc.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> by_cases hj : j = l
        · subst hj; have := hlo j
          simp only [e, vadd_eq_add, Pi.add_apply, Pi.single_eq_same]; omega
        · simp only [e, vadd_eq_add, Pi.add_apply, Pi.single_eq_of_ne hj, zero_add]; exact hlo j
        · subst hj; have := hhi j
          simp only [e, vadd_eq_add, Pi.add_apply, Pi.single_eq_same]; omega
        · simp only [e, vadd_eq_add, Pi.add_apply, Pi.single_eq_of_ne hj, zero_add]; exact hhi j
      intro i; split_ifs with hil
      · subst hil; simp [hyl]
      · simp only [e, vadd_eq_add, Pi.add_apply, Pi.single_eq_of_ne hil, zero_add, Finset.mem_Icc]
        exact ⟨hlo i, hhi i⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
  simp only [↓reduceIte]
  have hprod : ∏ i ∈ Finset.univ.erase l,
      (if i = l then ({u l, v l + 1} : Finset ℤ) else Finset.Icc (u i) (v i)).card =
      ∏ i ∈ Finset.univ.erase l, (Finset.Icc (u i) (v i)).card :=
    Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
  rw [hprod]; exact Nat.mul_le_mul_right _ Finset.card_le_two

private def ratBox {d : ℕ} (a b : Fin d → ℚ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ r : Fin d, (a r : ℝ) ≤ x r ∧ x r < (b r : ℝ)}

private lemma measurableSet_ratBox {d : ℕ} (a b : Fin d → ℚ) : MeasurableSet (ratBox a b) := by
  rw [show ratBox a b = ⋂ r : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x r) ⁻¹'
      Set.Ico (a r : ℝ) (b r : ℝ) by ext x; simp [ratBox]]
  exact MeasurableSet.iInter fun r ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r).measurable measurableSet_Ico

private lemma volume_ratBox {d : ℕ} {a b : Fin d → ℚ} (hab : ∀ r, a r < b r) :
    volume (ratBox a b) = ENNReal.ofReal (∏ r : Fin d, ((b r : ℝ) - (a r : ℝ))) := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      (measurableSet_ratBox a b).nullMeasurableSet,
    show (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' ratBox a b = Set.univ.pi fun r : Fin d ↦
      Set.Ico (a r : ℝ) (b r : ℝ) by ext y; simp [ratBox],
    Real.volume_pi_Ico]
  rw [ENNReal.ofReal_prod_of_nonneg fun r _ ↦ sub_nonneg.mpr (by exact_mod_cast (hab r).le)]

private lemma volume_real_ratBox {d : ℕ} {a b : Fin d → ℚ} (hab : ∀ r, a r < b r) :
    volume.real (ratBox a b) = ∏ r : Fin d, ((b r : ℝ) - (a r : ℝ)) := by
  rw [Measure.real, volume_ratBox hab, ENNReal.toReal_ofReal
    (Finset.prod_nonneg fun r _ ↦ sub_nonneg.mpr (by exact_mod_cast (hab r).le))]

private def scaledBoxLo {d : ℕ} (a : Fin d → ℚ) (s : ℤ) (N : ℕ) : Fin d → ℤ :=
  fun r ↦ ⌈(N : ℝ) * (a r : ℝ)⌉ + s

private def scaledBoxHi {d : ℕ} (b : Fin d → ℚ) (s : ℤ) (N : ℕ) : Fin d → ℤ :=
  fun r ↦ ⌊(N : ℝ) * (b r : ℝ)⌋ - s

private def scaledBox {d : ℕ} (a b : Fin d → ℚ) (s : ℤ) (N : ℕ) : Finset (Fin d → ℤ) :=
  Finset.Icc (scaledBoxLo a s N) (scaledBoxHi b s N)

private lemma eventually_scaledBoxLo_le_hi {d : ℕ} {a b : Fin d → ℚ} (hab : ∀ r, a r < b r)
    (s : ℤ) : ∀ᶠ N in atTop, scaledBoxLo a s N ≤ scaledBoxHi b s N := by
  have hcoord : ∀ r : Fin d, ∀ᶠ N in atTop, scaledBoxLo a s N r ≤ scaledBoxHi b s N r := fun r ↦ by
    have hpos : (0 : ℝ) < (b r : ℝ) - (a r : ℝ) := sub_pos.mpr (by exact_mod_cast hab r)
    filter_upwards [eventually_ge_atTop (⌈(2 * (s.natAbs : ℝ) + 3) / ((b r : ℝ) - (a r : ℝ))⌉₊)]
      with N hN
    have hN' : (2 * (s.natAbs : ℝ) + 3) / ((b r : ℝ) - (a r : ℝ)) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
    have hmul : 2 * (s.natAbs : ℝ) + 3 ≤ (N : ℝ) * ((b r : ℝ) - (a r : ℝ)) :=
      (div_le_iff₀ hpos).mp hN'
    have hs_le : (s : ℝ) ≤ (s.natAbs : ℝ) := by
      rw [← Int.cast_natCast (R := ℝ)]; exact Int.cast_le.mpr Int.le_natAbs
    have h1 : (⌈(N : ℝ) * (a r : ℝ)⌉ : ℝ) < (N : ℝ) * (a r : ℝ) + 1 := Int.ceil_lt_add_one _
    have h2 : (N : ℝ) * (b r : ℝ) - 1 < (⌊(N : ℝ) * (b r : ℝ)⌋ : ℝ) := Int.sub_one_lt_floor _
    have hreal : (scaledBoxLo a s N r : ℝ) ≤ (scaledBoxHi b s N r : ℝ) := by
      simp only [scaledBoxLo, scaledBoxHi, Int.cast_add, Int.cast_sub]
      linarith
    exact_mod_cast hreal
  simp_rw [Pi.le_def]
  exact eventually_all.mpr hcoord

private lemma tendsto_scaledBox_coord_div {d : ℕ} {a b : Fin d → ℚ} (hab : ∀ r, a r < b r)
    (s : ℤ) (r : Fin d) :
    Tendsto (fun N : ℕ ↦ ((Finset.Icc (scaledBoxLo a s N r) (scaledBoxHi b s N r)).card : ℝ) /
      (N : ℝ)) atTop (𝓝 ((b r : ℝ) - (a r : ℝ))) := by
  have hev := (eventually_scaledBoxLo_le_hi hab s).and (eventually_ge_atTop 1)
  let c : ℝ := 2 * (s.natAbs : ℝ) + 3
  have hlo : Tendsto (fun N : ℕ ↦ ((b r : ℝ) - (a r : ℝ)) - c / (N : ℝ)) atTop
      (𝓝 ((b r : ℝ) - (a r : ℝ))) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.sub
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul c)
  have hhi : Tendsto (fun N : ℕ ↦ ((b r : ℝ) - (a r : ℝ)) + c / (N : ℝ)) atTop
      (𝓝 ((b r : ℝ) - (a r : ℝ))) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hev] with N ⟨hle, hN1⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcard : ((Finset.Icc (scaledBoxLo a s N r) (scaledBoxHi b s N r)).card : ℝ) =
        (scaledBoxHi b s N r : ℝ) - (scaledBoxLo a s N r : ℝ) + 1 := by
      have hlr : scaledBoxLo a s N r ≤ scaledBoxHi b s N r := hle r
      rw [Int.card_Icc]
      have hnn : 0 ≤ scaledBoxHi b s N r + 1 - scaledBoxLo a s N r := by omega
      have hcast : ((scaledBoxHi b s N r + 1 - scaledBoxLo a s N r).toNat : ℤ) =
          scaledBoxHi b s N r + 1 - scaledBoxLo a s N r := Int.toNat_of_nonneg hnn
      have hreal : (((scaledBoxHi b s N r + 1 - scaledBoxLo a s N r).toNat : ℕ) : ℝ) =
          ((scaledBoxHi b s N r + 1 - scaledBoxLo a s N r : ℤ) : ℝ) := by
        exact_mod_cast hcast
      rw [hreal]; push_cast; ring
    have hs_abs : |(s : ℝ)| = (s.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have h1 : (⌈(N : ℝ) * (a r : ℝ)⌉ : ℝ) < (N : ℝ) * (a r : ℝ) + 1 := Int.ceil_lt_add_one _
    have h2 : (N : ℝ) * (b r : ℝ) - 1 < (⌊(N : ℝ) * (b r : ℝ)⌋ : ℝ) := Int.sub_one_lt_floor _
    rw [hcard, le_div_iff₀ hNpos, sub_mul, div_mul_cancel₀ _ hNpos.ne']
    simp only [scaledBoxLo, scaledBoxHi, Int.cast_add, Int.cast_sub]
    have hs_ub : (s : ℝ) ≤ (s.natAbs : ℝ) := (le_abs_self _).trans_eq hs_abs
    linarith
  · filter_upwards [hev] with N ⟨hle, hN1⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcard : ((Finset.Icc (scaledBoxLo a s N r) (scaledBoxHi b s N r)).card : ℝ) =
        (scaledBoxHi b s N r : ℝ) - (scaledBoxLo a s N r : ℝ) + 1 := by
      have hlr : scaledBoxLo a s N r ≤ scaledBoxHi b s N r := hle r
      rw [Int.card_Icc]
      have hnn : 0 ≤ scaledBoxHi b s N r + 1 - scaledBoxLo a s N r := by omega
      have hcast : ((scaledBoxHi b s N r + 1 - scaledBoxLo a s N r).toNat : ℤ) =
          scaledBoxHi b s N r + 1 - scaledBoxLo a s N r := Int.toNat_of_nonneg hnn
      have hreal : (((scaledBoxHi b s N r + 1 - scaledBoxLo a s N r).toNat : ℕ) : ℝ) =
          ((scaledBoxHi b s N r + 1 - scaledBoxLo a s N r : ℤ) : ℝ) := by
        exact_mod_cast hcast
      rw [hreal]; push_cast; ring
    have hs_abs : |(s : ℝ)| = (s.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have h1 : (N : ℝ) * (a r : ℝ) ≤ (⌈(N : ℝ) * (a r : ℝ)⌉ : ℝ) := Int.le_ceil _
    have h2 : (⌊(N : ℝ) * (b r : ℝ)⌋ : ℝ) ≤ (N : ℝ) * (b r : ℝ) := Int.floor_le _
    rw [hcard, div_le_iff₀ hNpos, add_mul, div_mul_cancel₀ _ hNpos.ne']
    simp only [scaledBoxLo, scaledBoxHi, Int.cast_add, Int.cast_sub]
    have hs_lb : -(s.natAbs : ℝ) ≤ (s : ℝ) := by
      rw [← hs_abs]; exact neg_abs_le _
    linarith

private lemma tendsto_card_scaledBox_div {d : ℕ} {a b : Fin d → ℚ} (hab : ∀ r, a r < b r)
    (s : ℤ) :
    Tendsto (fun N : ℕ ↦ ((scaledBox a b s N).card : ℝ) / (N : ℝ) ^ d)
      atTop (𝓝 (∏ r : Fin d, ((b r : ℝ) - (a r : ℝ)))) := by
  have hprod := tendsto_finsetProd Finset.univ fun r _ ↦ tendsto_scaledBox_coord_div hab s r
  refine hprod.congr fun N ↦ ?_
  rw [scaledBox, Pi.card_Icc, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_fin]

private lemma isAddFoelner_scaledBox {d : ℕ} {a b : Fin d → ℚ} (hab : ∀ r, a r < b r) (s : ℤ) :
    IsAddFoelner (Fin d → ℤ) Measure.count atTop (fun N ↦ (scaledBox a b s N : Set (Fin d →
      ℤ))) := by
  refine isAddFoelner_fin_int_of_tendsto_single_finset (scaledBox a b s)
    ((eventually_scaledBoxLo_le_hi hab s).mono fun N hN ↦ Finset.nonempty_Icc.mpr hN) fun l ↦ ?_
  have hlim_l : Tendsto (fun N : ℕ ↦
      2 / ((Finset.Icc (scaledBoxLo a s N l) (scaledBoxHi b s N l)).card : ℝ)) atTop (𝓝 0) := by
    have hpos : (0 : ℝ) < (b l : ℝ) - (a l : ℝ) := sub_pos.mpr (by exact_mod_cast hab l)
    have h2N : Tendsto (fun N : ℕ ↦ 2 / (N : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 : ℝ)
    have hinv : Tendsto (fun N : ℕ ↦ (2 / (N : ℝ)) /
        (((Finset.Icc (scaledBoxLo a s N l) (scaledBoxHi b s N l)).card : ℝ) / (N : ℝ)))
        atTop (𝓝 (0 / ((b l : ℝ) - (a l : ℝ)))) :=
      h2N.div (tendsto_scaledBox_coord_div hab s l) hpos.ne'
    rw [zero_div] at hinv
    refine hinv.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    field_simp [hNne]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim_l
  filter_upwards [eventually_scaledBoxLo_le_hi hab s] with N hle
  have hnum : ((scaledBox a b s N ∆ ((Pi.single l 1 : Fin d → ℤ) +ᵥ scaledBox a b s N)).card : ℝ) ≤
      2 * ∏ i ∈ Finset.univ.erase l,
        ((Finset.Icc (scaledBoxLo a s N i) (scaledBoxHi b s N i)).card : ℝ) := by
    exact_mod_cast card_Icc_vadd_single_symmDiff_le (scaledBoxLo a s N) (scaledBoxHi b s N) l
  have hden : ((scaledBox a b s N).card : ℝ) =
      ((Finset.Icc (scaledBoxLo a s N l) (scaledBoxHi b s N l)).card : ℝ) *
      ∏ i ∈ Finset.univ.erase l,
        ((Finset.Icc (scaledBoxLo a s N i) (scaledBoxHi b s N i)).card : ℝ) := by
    rw [scaledBox, Pi.card_Icc, Nat.cast_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
  have hprod_pos : 0 < ∏ i ∈ Finset.univ.erase l,
      ((Finset.Icc (scaledBoxLo a s N i) (scaledBoxHi b s N i)).card : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Finset.nonempty_Icc.mpr (hle i)).card_pos
  calc ((scaledBox a b s N ∆ ((Pi.single l 1 : Fin d → ℤ) +ᵥ scaledBox a b s N)).card : ℝ) /
        ((scaledBox a b s N).card : ℝ)
      ≤ (2 * ∏ i ∈ Finset.univ.erase l,
          ((Finset.Icc (scaledBoxLo a s N i) (scaledBoxHi b s N i)).card : ℝ)) /
        (((Finset.Icc (scaledBoxLo a s N l) (scaledBoxHi b s N l)).card : ℝ) *
          ∏ i ∈ Finset.univ.erase l,
            ((Finset.Icc (scaledBoxLo a s N i) (scaledBoxHi b s N i)).card : ℝ)) := by
        rw [hden]
        exact div_le_div_of_nonneg_right hnum (mul_nonneg (Nat.cast_nonneg _) hprod_pos.le)
    _ = 2 / ((Finset.Icc (scaledBoxLo a s N l) (scaledBoxHi b s N l)).card : ℝ) :=
        mul_div_mul_right _ _ hprod_pos.ne'

private lemma isPointwiseAveragingSetSeq_scaledBox.{u} {d : ℕ} {a b : Fin d → ℚ}
    (hab : ∀ r, a r < b r) (s : ℤ) :
    IsPointwiseAveragingSetSeq.{u, 0} Measure.count
      (fun N ↦ (scaledBox a b s N : Set (Fin d → ℤ))) := by
  let M : ℕ := ∑ r : Fin d, (⌈|(a r : ℝ)|⌉₊ + ⌈|(b r : ℝ)|⌉₊) + 1
  have hMa : ∀ r : Fin d, |(a r : ℝ)| ≤ (M : ℝ) := fun r ↦ by
    have h1 : ⌈|(a r : ℝ)|⌉₊ ≤ M := by
      have := Finset.single_le_sum (f := fun r : Fin d ↦ ⌈|(a r : ℝ)|⌉₊ + ⌈|(b r : ℝ)|⌉₊)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
      omega
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  have hMb : ∀ r : Fin d, |(b r : ℝ)| ≤ (M : ℝ) := fun r ↦ by
    have h1 : ⌈|(b r : ℝ)|⌉₊ ≤ M := by
      have := Finset.single_le_sum (f := fun r : Fin d ↦ ⌈|(a r : ℝ)|⌉₊ + ⌈|(b r : ℝ)|⌉₊)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
      omega
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  let Rseq : ℕ → ℕ := fun N ↦ M * N + s.natAbs + 2
  let V : ℝ := ∏ r : Fin d, ((b r : ℝ) - (a r : ℝ))
  have hV_pos : 0 < V := Finset.prod_pos fun r _ ↦ sub_pos.mpr (by exact_mod_cast hab r)
  let c : ℝ := ((2 * (M : ℝ) + 1) ^ d + 1) / (V / 2)
  refine isPointwiseAveragingSetSeq_of_eventually_regular_isAddFoelner (scaledBox a b s)
    (a := fun N _ ↦ -(Rseq N : ℤ)) (b := fun N _ ↦ (Rseq N : ℤ)) (c := c)
    (Eventually.of_forall fun N _ ↦ by dsimp; omega)
    (Eventually.of_forall fun m n hmn x hx ↦ by
      simp only [Finset.mem_Icc, Pi.le_def] at hx ⊢
      have hRle : Rseq m ≤ Rseq n := by dsimp [Rseq]; gcongr
      exact ⟨fun i ↦ by linarith [hx.1 i, Int.ofNat_le.mpr hRle],
        fun i ↦ by linarith [hx.2 i, Int.ofNat_le.mpr hRle]⟩)
    (Eventually.of_forall fun N k hk ↦ by
      rw [scaledBox, Finset.mem_Icc, Pi.le_def, Pi.le_def] at hk
      rw [Finset.mem_Icc, Pi.le_def, Pi.le_def]
      refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
      · have hlo : -(Rseq N : ℝ) ≤ (scaledBoxLo a s N r : ℝ) := by
          have ha : -(M : ℝ) * (N : ℝ) ≤ (N : ℝ) * (a r : ℝ) := by
            have := (abs_le.mp (hMa r)).1; nlinarith [Nat.cast_nonneg (α := ℝ) N]
          have hs_lb : -(s.natAbs : ℝ) ≤ (s : ℝ) := by
            have := neg_abs_le (s : ℝ)
            rwa [show |(s : ℝ)| = (s.natAbs : ℝ) by
              rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]] at this
          have hceil : (N : ℝ) * (a r : ℝ) ≤ (⌈(N : ℝ) * (a r : ℝ)⌉ : ℝ) := Int.le_ceil _
          dsimp only [scaledBoxLo, Rseq]; push_cast; linarith
        exact (by exact_mod_cast hlo : -(Rseq N : ℤ) ≤ scaledBoxLo a s N r).trans (hk.1 r)
      · have hhi : (scaledBoxHi b s N r : ℝ) ≤ (Rseq N : ℝ) := by
          have hb : (N : ℝ) * (b r : ℝ) ≤ (M : ℝ) * (N : ℝ) := by
            have := (abs_le.mp (hMb r)).2; nlinarith [Nat.cast_nonneg (α := ℝ) N]
          have hs_lb : -(s.natAbs : ℝ) ≤ (s : ℝ) := by
            have := neg_abs_le (s : ℝ)
            rwa [show |(s : ℝ)| = (s.natAbs : ℝ) by
              rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]] at this
          have hfl : (⌊(N : ℝ) * (b r : ℝ)⌋ : ℝ) ≤ (N : ℝ) * (b r : ℝ) := Int.floor_le _
          dsimp only [scaledBoxHi, Rseq]; push_cast; linarith
        exact (hk.2 r).trans (by exact_mod_cast hhi))
    ?_ (isAddFoelner_scaledBox hab s)
  have hnum_lim : Tendsto (fun N : ℕ ↦ ((symmBox d (Rseq N)).card : ℝ) / (N : ℝ) ^ d)
      atTop (𝓝 ((2 * (M : ℝ)) ^ d)) := by
    have hbase : Tendsto (fun N : ℕ ↦ (2 * (Rseq N : ℝ) +
      1) / (N : ℝ)) atTop (𝓝 (2 * (M : ℝ))) := by
      have hlim : Tendsto (fun N : ℕ ↦ 2 * (M : ℝ) + (2 * (s.natAbs : ℝ) + 5) * (N : ℝ)⁻¹)
          atTop (𝓝 (2 * (M : ℝ) + (2 * (s.natAbs : ℝ) + 5) * 0)) :=
        tendsto_const_nhds.add
          ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul _)
      rw [mul_zero, add_zero] at hlim
      refine hlim.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
      have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
      dsimp only [Rseq]; push_cast; field_simp [hNne]; ring
    exact (hbase.pow d).congr fun N ↦ by
      rw [card_symmBox, Nat.cast_pow, div_pow]; push_cast; rfl
  have h1 := (tendsto_order.mp hnum_lim).2 ((2 * (M : ℝ) + 1) ^ d + 1) (by
    have : (2 * (M : ℝ)) ^ d ≤ (2 * (M : ℝ) + 1) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith) d
    linarith)
  have h2 := (tendsto_order.mp (tendsto_card_scaledBox_div hab s)).1 (V / 2) (by linarith)
  filter_upwards [h1, h2, eventually_ge_atTop 1] with N hN1 hN2 hNge
  have hNd_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by omega)) d
  have hbox_eq : (Finset.Icc (fun _ : Fin d ↦ -(Rseq N : ℤ)) (fun _ ↦ (Rseq N : ℤ))).card =
      (symmBox d (Rseq N)).card := rfl
  rw [hbox_eq]
  have hA : ((symmBox d (Rseq N)).card : ℝ) ≤ ((2 * (M : ℝ) + 1) ^ d + 1) * (N : ℝ) ^ d :=
    (div_lt_iff₀ hNd_pos).mp hN1 |>.le
  have hB : (V / 2) * (N : ℝ) ^ d ≤ ((scaledBox a b s N).card : ℝ) :=
    (lt_div_iff₀ hNd_pos).mp hN2 |>.le
  have hc_eq : c * (V / 2) = (2 * (M : ℝ) + 1) ^ d + 1 :=
    div_mul_cancel₀ _ (by positivity)
  calc ((symmBox d (Rseq N)).card : ℝ)
      ≤ ((2 * (M : ℝ) + 1) ^ d + 1) * (N : ℝ) ^ d := hA
    _ = c * ((V / 2) * (N : ℝ) ^ d) := by rw [← mul_assoc, hc_eq]
    _ ≤ c * ((scaledBox a b s N).card : ℝ) :=
        mul_le_mul_of_nonneg_left hB (by dsimp [c]; positivity)

private lemma ae_tendsto_scaledBox_sum
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {T : (Fin d → ℤ) → Ω → Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT_meas : ∀ k, Measurable (T k)) (hT0 : ∀ ω, T 0 ω = ω)
    (hTadd : ∀ x y ω, T (x + y) ω = T x (T y ω))
    (hmp : ∀ k, MeasurePreserving (T k) μ μ)
    (herg : ∀ s : Set Ω, MeasurableSet s → (∀ k, T k ⁻¹' s =ᵐ[μ] s) → μ s = 0 ∨ μ sᶜ = 0)
    {a b : Fin d → ℚ} (hab : ∀ r, a r < b r) (s : ℤ)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ d)⁻¹ * ∑ k ∈ scaledBox a b s N, f (T k ω))
      atTop (𝓝 ((∏ r : Fin d, ((b r : ℝ) - (a r : ℝ))) * ∫ ω', f ω' ∂μ)) := by
  have havg := ae_tendsto_finset_avg_of_ergodic hT_meas hT0 hTadd hmp herg
    (isPointwiseAveragingSetSeq_scaledBox hab s) hf
  filter_upwards [havg] with ω hω
  have hmul := (tendsto_card_scaledBox_div hab s).mul hω
  refine hmul.congr' ((eventually_scaledBoxLo_le_hi hab s).mono fun N hle ↦ ?_)
  have hcard_ne : ((scaledBox a b s N).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Finset.nonempty_Icc.mpr hle).card_pos).ne'
  dsimp only
  field_simp [hcard_ne]

private lemma ae_tendsto_setIntegral_ratBox
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {T : (Fin d → ℤ) → Ω → Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT_meas : ∀ k, Measurable (T k)) (hT0 : ∀ ω, T 0 ω = ω)
    (hTadd : ∀ x y ω, T (x + y) ω = T x (T y ω))
    (hmp : ∀ k, MeasurePreserving (T k) μ μ)
    (herg : ∀ s : Set Ω, MeasurableSet s → (∀ k, T k ⁻¹' s =ᵐ[μ] s) → μ s = 0 ∨ μ sᶜ = 0)
    {a b : Fin d → ℚ} (hab : ∀ r, a r < b r)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun ε ↦ ∫ x in ratBox a b, meshExtend ε (fun k ↦ f (T k ω)) x)
      (𝓝[>] 0) (𝓝 ((∫ ω', f ω' ∂μ) * volume.real (ratBox a b))) := by
  let M₀ : ℕ := ∑ r : Fin d, (⌈|(a r : ℝ)|⌉₊ + ⌈|(b r : ℝ)|⌉₊) + 2
  have hMa : ∀ r : Fin d, |(a r : ℝ)| ≤ (M₀ : ℝ) := fun r ↦ by
    have h1 : ⌈|(a r : ℝ)|⌉₊ ≤ M₀ := by
      have := Finset.single_le_sum (f := fun r : Fin d ↦ ⌈|(a r : ℝ)|⌉₊ + ⌈|(b r : ℝ)|⌉₊)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
      omega
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  have hMb : ∀ r : Fin d, |(b r : ℝ)| ≤ (M₀ : ℝ) := fun r ↦ by
    have h1 : ⌈|(b r : ℝ)|⌉₊ ≤ M₀ := by
      have := Finset.single_le_sum (f := fun r : Fin d ↦ ⌈|(a r : ℝ)|⌉₊ + ⌈|(b r : ℝ)|⌉₊)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
      omega
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  let K : ℕ := M₀ + 2
  let N : ℝ → ℕ := fun ε ↦ ⌊1 / ε⌋₊
  have hN_tend : Tendsto N (𝓝[>] (0 : ℝ)) atTop := by
    rw [tendsto_atTop]
    intro m
    filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr (Nat.cast_add_one_pos m))] with ε ⟨hε_pos,
      hε_lt⟩
    have hm_le : (m : ℝ) ≤ 1 / ε := by
      rw [le_div_iff₀ hε_pos]
      calc (m : ℝ) * ε ≤ (m + 1 : ℝ) * ε := by nlinarith
        _ ≤ (m + 1 : ℝ) * (1 / (m + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hε_lt.le (Nat.cast_add_one_pos m).le
        _ = 1 := mul_one_div_cancel (Nat.cast_add_one_pos m).ne'
    exact Nat.le_floor hm_le
  have hεN_tend : Tendsto (fun ε : ℝ ↦ ε * (N ε : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h1sub : Tendsto (fun ε : ℝ ↦ 1 - ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : Continuous (fun ε : ℝ ↦ 1 - ε) := continuous_const.sub continuous_id
      simpa only [sub_zero] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1sub tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have h1 : 1 / ε - 1 < (N ε : ℝ) := Nat.sub_one_lt_floor (1 / ε)
      have h2 : ε * (1 / ε - 1) < ε * (N ε : ℝ) := mul_lt_mul_of_pos_left h1 hε
      have h3 : ε * (1 / ε - 1) = 1 - ε := by field_simp [hε.ne']
      linarith
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have h1 : (N ε : ℝ) ≤ 1 / ε := Nat.floor_le (by positivity)
      exact (mul_le_mul_of_nonneg_left h1 hε.le).trans_eq (mul_one_div_cancel hε.ne')
  have hεNd_tend : Tendsto (fun ε : ℝ ↦ ε ^ d * (N ε : ℝ) ^ d) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [mul_pow, one_pow] using hεN_tend.pow d
  have hinner_sub_outer : ∀ n : ℕ, scaledBox a b (K : ℤ) n ⊆ scaledBox a b (-(K : ℤ)) n := by
    intro n k hk
    rw [scaledBox, Finset.mem_Icc, Pi.le_def, Pi.le_def] at hk ⊢
    exact ⟨fun r ↦ by have := hk.1 r; dsimp [scaledBoxLo] at this ⊢; omega,
      fun r ↦ by have := hk.2 r; dsimp [scaledBoxHi] at this ⊢; omega⟩
  have houter_cov : ∀ {ε : ℝ}, 0 < ε → ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ ratBox a b →
      meshIndex ε x ∈ scaledBox a b (-(K : ℤ)) (N ε) := by
    intro ε hε x hx
    have hθ0 : 0 ≤ 1 / ε - (N ε : ℝ) := sub_nonneg.mpr (Nat.floor_le (by positivity))
    have hθ1 : 1 / ε - (N ε : ℝ) < 1 := by linarith [Nat.lt_floor_add_one (1 / ε)]
    rw [scaledBox, Finset.mem_Icc, Pi.le_def, Pi.le_def]
    refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
    · have hxcell := (mem_gridCell_iff_meshIndex_eq hε x _).mpr rfl
      have hxr := (mem_gridCell.mp hxcell r).2
      have ha_le : (a r : ℝ) ≤ x r := (hx r).1
      have hkr_gt : (a r : ℝ) / ε - 1 / 2 < (meshIndex ε x r : ℝ) := by
        have : (a r : ℝ) < ε * (meshIndex ε x r : ℝ) + ε / 2 := ha_le.trans_lt hxr
        have hmul : ε * ((a r : ℝ) / ε - 1 / 2) = (a r : ℝ) - ε / 2 := by
          field_simp [hε.ne']
        nlinarith [mul_lt_mul_of_pos_left (a := (a r : ℝ) / ε - 1 / 2)
          (b := (meshIndex ε x r : ℝ)) (c := ε)]
      have ha_split : (N ε : ℝ) * (a r : ℝ) - (M₀ : ℝ) ≤ (a r : ℝ) / ε := by
        have h1 : (a r : ℝ) / ε = (N ε : ℝ) * (a r : ℝ) + (1 / ε - (N ε : ℝ)) * (a r : ℝ) := by
          ring
        have h2 : -(M₀ : ℝ) ≤ (1 / ε - (N ε : ℝ)) * (a r : ℝ) := by
          have haM := (abs_le.mp (hMa r)).1
          nlinarith
        linarith
      have hceil : (⌈(N ε : ℝ) * (a r : ℝ)⌉ : ℝ) < (N ε : ℝ) * (a r : ℝ) + 1 :=
        Int.ceil_lt_add_one _
      have hreal : (scaledBoxLo a (-(K : ℤ)) (N ε) r : ℝ) ≤ (meshIndex ε x r : ℝ) := by
        dsimp only [scaledBoxLo, K]; push_cast; linarith
      exact_mod_cast hreal
    · have hxcell := (mem_gridCell_iff_meshIndex_eq hε x _).mpr rfl
      have hxr := (mem_gridCell.mp hxcell r).1
      have hlt_b : x r < (b r : ℝ) := (hx r).2
      have hkr_lt : (meshIndex ε x r : ℝ) < (b r : ℝ) / ε + 1 / 2 := by
        have : ε * (meshIndex ε x r : ℝ) - ε / 2 < (b r : ℝ) := hxr.trans_lt hlt_b
        have hmul : ε * ((b r : ℝ) / ε + 1 / 2) = (b r : ℝ) + ε / 2 := by
          field_simp [hε.ne']
        nlinarith
      have hb_split : (b r : ℝ) / ε ≤ (N ε : ℝ) * (b r : ℝ) + (M₀ : ℝ) := by
        have h1 : (b r : ℝ) / ε = (N ε : ℝ) * (b r : ℝ) + (1 / ε - (N ε : ℝ)) * (b r : ℝ) := by
          ring
        have h2 : (1 / ε - (N ε : ℝ)) * (b r : ℝ) ≤ (M₀ : ℝ) := by
          have hbM := (abs_le.mp (hMb r)).2
          nlinarith
        linarith
      have hfl : (N ε : ℝ) * (b r : ℝ) - 1 < (⌊(N ε : ℝ) * (b r : ℝ)⌋ : ℝ) :=
        Int.sub_one_lt_floor _
      have hreal : (meshIndex ε x r : ℝ) ≤ (scaledBoxHi b (-(K : ℤ)) (N ε) r : ℝ) := by
        dsimp only [scaledBoxHi, K]; push_cast; linarith
      exact_mod_cast hreal
  have hinner_sub : ∀ {ε : ℝ}, 0 < ε → ∀ {k : Fin d → ℤ},
      k ∈ scaledBox a b (K : ℤ) (N ε) → gridCell ε k ⊆ ratBox a b := by
    intro ε hε k hk x hx
    have hθ0 : 0 ≤ 1 / ε - (N ε : ℝ) := sub_nonneg.mpr (Nat.floor_le (by positivity))
    have hθ1 : 1 / ε - (N ε : ℝ) < 1 := by linarith [Nat.lt_floor_add_one (1 / ε)]
    rw [scaledBox, Finset.mem_Icc, Pi.le_def, Pi.le_def] at hk
    intro r
    have hxr := mem_gridCell.mp hx r
    have hlo_r : (scaledBoxLo a (K : ℤ) (N ε) r : ℝ) ≤ (k r : ℝ) := by exact_mod_cast hk.1 r
    have hhi_r : (k r : ℝ) ≤ (scaledBoxHi b (K : ℤ) (N ε) r : ℝ) := by exact_mod_cast hk.2 r
    constructor
    · have ha_split : (a r : ℝ) / ε ≤ (N ε : ℝ) * (a r : ℝ) + (M₀ : ℝ) := by
        have h1 : (a r : ℝ) / ε = (N ε : ℝ) * (a r : ℝ) + (1 / ε - (N ε : ℝ)) * (a r : ℝ) := by
          ring
        have h2 : (1 / ε - (N ε : ℝ)) * (a r : ℝ) ≤ (M₀ : ℝ) := by
          have haM := (abs_le.mp (hMa r)).2; nlinarith
        linarith
      have hceil : (N ε : ℝ) * (a r : ℝ) ≤ (⌈(N ε : ℝ) * (a r : ℝ)⌉ : ℝ) := Int.le_ceil _
      have hkr_ge : (a r : ℝ) / ε + 1 / 2 ≤ (k r : ℝ) := by
        dsimp only [scaledBoxLo, K] at hlo_r; push_cast at hlo_r; linarith
      have hmul := mul_le_mul_of_nonneg_left hkr_ge hε.le
      have hsimp : ε * ((a r : ℝ) / ε + 1 / 2) = (a r : ℝ) + ε / 2 := by field_simp [hε.ne']
      linarith
    · have hb_split : (N ε : ℝ) * (b r : ℝ) - (M₀ : ℝ) ≤ (b r : ℝ) / ε := by
        have h1 : (b r : ℝ) / ε = (N ε : ℝ) * (b r : ℝ) + (1 / ε - (N ε : ℝ)) * (b r : ℝ) := by
          ring
        have h2 : -(M₀ : ℝ) ≤ (1 / ε - (N ε : ℝ)) * (b r : ℝ) := by
          have hbM := (abs_le.mp (hMb r)).1; nlinarith
        linarith
      have hfl : (⌊(N ε : ℝ) * (b r : ℝ)⌋ : ℝ) ≤ (N ε : ℝ) * (b r : ℝ) := Int.floor_le _
      have hkr_le : (k r : ℝ) + 1 / 2 < (b r : ℝ) / ε := by
        dsimp only [scaledBoxHi, K] at hhi_r; push_cast at hhi_r; linarith
      have hmul := mul_lt_mul_of_pos_left hkr_le hε
      have hsimp : ε * ((b r : ℝ) / ε) = (b r : ℝ) := mul_div_cancel₀ _ hε.ne'
      linarith
  have hcell_meas : ∀ (ε : ℝ) (k : Fin d → ℤ), MeasurableSet (gridCell ε k) := fun ε k ↦ by
    rw [show gridCell ε k = ⋂ r : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x r) ⁻¹'
        Set.Ico (ε * (k r : ℝ) - ε / 2) (ε * (k r : ℝ) + ε / 2) by
      ext x; simp only [mem_gridCell, Set.mem_iInter, Set.mem_preimage, Set.mem_Ico]]
    exact MeasurableSet.iInter fun r ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r).measurable measurableSet_Ico
  have h1 := ae_tendsto_scaledBox_sum hT_meas hT0 hTadd hmp herg hab (K : ℤ) hf
  have h2 := ae_tendsto_scaledBox_sum hT_meas hT0 hTadd hmp herg hab (K : ℤ) hf.abs
  have h3 := ae_tendsto_scaledBox_sum hT_meas hT0 hTadd hmp herg hab (-(K : ℤ)) hf.abs
  filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
  let h : (Fin d → ℤ) → ℝ := fun k ↦ f (T k ω)
  have hinner_lim : Tendsto (fun ε : ℝ ↦ ε ^ d * ∑ k ∈ scaledBox a b (K : ℤ) (N ε), h k)
      (𝓝[>] (0 : ℝ)) (𝓝 ((∫ ω', f ω' ∂μ) * volume.real (ratBox a b))) := by
    have hcomp := hεNd_tend.mul (hω1.comp hN_tend)
    rw [one_mul, mul_comm, ← volume_real_ratBox hab] at hcomp
    refine hcomp.congr' ((hN_tend.eventually (eventually_ge_atTop 1)).mono fun ε hN1 ↦ ?_)
    have hNd_ne : (N ε : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_pos.mpr (by omega)).ne'
    dsimp only [Function.comp_def, h]
    field_simp [hNd_ne]
  have herr_lim : Tendsto (fun ε : ℝ ↦
      ε ^ d * ∑ k ∈ scaledBox a b (-(K : ℤ)) (N ε), |h k| -
      ε ^ d * ∑ k ∈ scaledBox a b (K : ℤ) (N ε), |h k|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have houter_abs : Tendsto (fun ε : ℝ ↦ ε ^ d * ∑ k ∈ scaledBox a b (-(K : ℤ)) (N ε), |h k|)
        (𝓝[>] (0 : ℝ)) (𝓝 ((∏ r : Fin d, ((b r : ℝ) - (a r : ℝ))) * ∫ ω', |f ω'| ∂μ)) := by
      have hcomp := hεNd_tend.mul (hω3.comp hN_tend)
      rw [one_mul] at hcomp
      refine hcomp.congr' ((hN_tend.eventually (eventually_ge_atTop 1)).mono fun ε hN1 ↦ ?_)
      have hNd_ne : (N ε : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_pos.mpr (by omega)).ne'
      dsimp only [Function.comp_def, h]
      field_simp [hNd_ne]
    have hinner_abs : Tendsto (fun ε : ℝ ↦ ε ^ d * ∑ k ∈ scaledBox a b (K : ℤ) (N ε), |h k|)
        (𝓝[>] (0 : ℝ)) (𝓝 ((∏ r : Fin d, ((b r : ℝ) - (a r : ℝ))) * ∫ ω', |f ω'| ∂μ)) := by
      have hcomp := hεNd_tend.mul (hω2.comp hN_tend)
      rw [one_mul] at hcomp
      refine hcomp.congr' ((hN_tend.eventually (eventually_ge_atTop 1)).mono fun ε hN1 ↦ ?_)
      have hNd_ne : (N ε : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_pos.mpr (by omega)).ne'
      dsimp only [Function.comp_def, h]
      field_simp [hNd_ne]
    simpa only [sub_self] using houter_abs.sub hinner_abs
  have hdiff_zero : Tendsto (fun ε : ℝ ↦
      (∫ x in ratBox a b, meshExtend ε h x) - ε ^ d * ∑ k ∈ scaledBox a b (K : ℤ) (N ε), h k)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr_lim
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    let outer := scaledBox a b (-(K : ℤ)) (N ε)
    let inner := scaledBox a b (K : ℤ) (N ε)
    have hind : (ratBox a b).indicator (meshExtend ε h) =
        fun x ↦ ∑ k ∈ outer, (ratBox a b ∩ gridCell ε k).indicator (fun _ ↦ h k) x := by
      ext x
      by_cases hx : x ∈ ratBox a b
      · rw [Set.indicator_of_mem hx, meshExtend_def]
        have hm : meshIndex ε x ∈ outer := houter_cov hε hx
        rw [Finset.sum_eq_single (meshIndex ε x)]
        · have hmem : x ∈ ratBox a b ∩ gridCell ε (meshIndex ε x) :=
            ⟨hx, (mem_gridCell_iff_meshIndex_eq hε x _).mpr rfl⟩
          rw [Set.indicator_of_mem hmem]
        · intro k _ hkm
          have hnot : x ∉ ratBox a b ∩ gridCell ε k := fun hxk ↦
            hkm ((mem_gridCell_iff_meshIndex_eq hε x k).mp hxk.2).symm
          rw [Set.indicator_of_notMem hnot]
        · intro hnot; exact absurd hm hnot
      · rw [Set.indicator_of_notMem hx, Finset.sum_eq_zero]
        intro k _
        have hnot : x ∉ ratBox a b ∩ gridCell ε k := fun hxk ↦ hx hxk.1
        rw [Set.indicator_of_notMem hnot]
    have hcell_int : ∀ k : Fin d → ℤ,
        Integrable ((ratBox a b ∩ gridCell ε k).indicator fun _ ↦ h k) volume := fun k ↦
      (integrable_indicator_iff ((measurableSet_ratBox a b).inter (hcell_meas ε k))).mpr <|
        integrableOn_const (hs := ((measure_mono Set.inter_subset_right).trans_lt (by
          rw [volume_gridCell hε k]; exact ENNReal.ofReal_lt_top)).ne)
    have hint_eq : ∫ x in ratBox a b, meshExtend ε h x =
        ∑ k ∈ outer, volume.real (ratBox a b ∩ gridCell ε k) * h k := by
      rw [← integral_indicator (measurableSet_ratBox a b), hind,
        integral_finsetSum outer fun k _ ↦ hcell_int k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_indicator ((measurableSet_ratBox a b).inter (hcell_meas ε k)),
        setIntegral_const, smul_eq_mul]
    have hsplit : ∑ k ∈ outer, volume.real (ratBox a b ∩ gridCell ε k) * h k =
        (ε ^ d * ∑ k ∈ inner, h k) +
        ∑ k ∈ outer \ inner, volume.real (ratBox a b ∩ gridCell ε k) * h k := by
      rw [← Finset.sum_sdiff (hinner_sub_outer (N ε)), add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Set.inter_eq_right.mpr (hinner_sub hε hk), Measure.real, volume_gridCell hε k,
        ENNReal.toReal_ofReal (pow_nonneg hε.le d)]
    rw [Real.norm_eq_abs, hint_eq, hsplit, add_sub_cancel_left]
    calc |∑ k ∈ outer \ inner, volume.real (ratBox a b ∩ gridCell ε k) * h k|
        ≤ ∑ k ∈ outer \ inner, |volume.real (ratBox a b ∩ gridCell ε k) * h k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ outer \ inner, ε ^ d * |h k| := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, abs_of_nonneg measureReal_nonneg]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          calc volume.real (ratBox a b ∩ gridCell ε k)
              ≤ volume.real (gridCell ε k) :=
                measureReal_mono Set.inter_subset_right
                  (by rw [volume_gridCell hε k]; exact ENNReal.ofReal_ne_top)
            _ = ε ^ d := by
                rw [Measure.real, volume_gridCell hε k,
                  ENNReal.toReal_ofReal (pow_nonneg hε.le d)]
      _ = ε ^ d * ∑ k ∈ outer \ inner, |h k| := (Finset.mul_sum _ _ _).symm
      _ = ε ^ d * ∑ k ∈ outer, |h k| - ε ^ d * ∑ k ∈ inner, |h k| := by
          rw [Finset.sum_sdiff_eq_sub (hinner_sub_outer (N ε)), mul_sub]
  simpa only [zero_add] using (hdiff_zero.add hinner_lim).congr fun ε ↦ by ring

private lemma ae_eventually_eLpNorm_meshExtend_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {T : (Fin d → ℤ) → Ω → Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT_meas : ∀ k, Measurable (T k)) (hT0 : ∀ ω, T 0 ω = ω)
    (hTadd : ∀ x y ω, T (x + y) ω = T x (T y ω))
    (hmp : ∀ k, MeasurePreserving (T k) μ μ)
    (herg : ∀ s : Set Ω, MeasurableSet s → (∀ k, T k ⁻¹' s =ᵐ[μ] s) → μ s = 0 ∨ μ sᶜ = 0)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ_meas : MeasurableSet Q)
    (hQ_bdd : Bornology.IsBounded Q) {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∃ B ≥ (0 : ℝ), ∀ᵐ ω ∂μ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      eLpNorm (meshExtend ε (fun k ↦ f (T k ω))) 2 (volume.restrict Q) ≤ ENNReal.ofReal B := by
  obtain ⟨R₀, hR₀⟩ := hQ_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := by positivity
  have hQ_ball : Q ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
  let Q' : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (R + 1)
  have hQ'_bdd : Bornology.IsBounded Q' := Metric.isBounded_ball
  let B : ℝ := Real.sqrt ((2 * (R + 1) + 4) ^ d * (∫ ω', (f ω') ^ 2 ∂μ + 1))
  refine ⟨B, Real.sqrt_nonneg _, ?_⟩
  have hsum := ae_eventually_meshSum_le_of_ergodic hT_meas hT0 hTadd hmp herg
    (Q := Q') (R := R + 1) (by linarith) Subset.rfl hQ'_bdd ∅
    hf.integrable_sq (fun _ ↦ sq_nonneg _) one_pos
  filter_upwards [hsum] with ω hω
  filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr (Nat.cast_add_one_pos d)), hω] with
    ε ⟨hε_pos, hε_lt⟩ hε_sum
  let S := discreteClosureFinset Q' ∅ hQ'_bdd hε_pos
  let u_trunc : (Fin d → ℤ) → ℝ := fun k ↦ if k ∈ S then f (T k ω) else 0
  have hmem_S : ∀ x ∈ Q, meshIndex ε x ∈ S := fun x hx ↦ by
    rw [mem_discreteClosureFinset, mem_discreteClosure]
    left
    rw [mem_discreteGrid]
    have hx_ball : ‖x‖ < R := by simpa [Metric.mem_ball] using hQ_ball hx
    have hdiff_norm : ‖gridPoint ε (meshIndex ε x) - x‖ < 1 := by
      have hsq : ‖gridPoint ε (meshIndex ε x) - x‖ ^ 2 ≤ (d : ℝ) * (ε / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ r : Fin d, ‖(gridPoint ε (meshIndex ε x) - x) r‖ ^ 2
            ≤ ∑ _r : Fin d, (ε / 2) ^ 2 := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              have hcell := mem_gridCell.mp ((mem_gridCell_iff_meshIndex_eq hε_pos x _).mpr rfl) r
              rw [PiLp.sub_apply, gridPoint_apply, Real.norm_eq_abs, sq_abs]
              have habs : |ε * (meshIndex ε x r : ℝ) - x r| ≤ ε / 2 := abs_le.mpr
                ⟨by linarith [hcell.2], by linarith [hcell.1]⟩
              nlinarith [habs, abs_nonneg (ε * (meshIndex ε x r : ℝ) - x r)]
          _ = (d : ℝ) * (ε / 2) ^ 2 := by simp
      have hlt1 : (d : ℝ) * (ε / 2) ^ 2 < 1 ^ 2 := by
        have hε_le : ε < 1 / (d + 1 : ℝ) := hε_lt
        have hε_bound : (d + 1 : ℝ) * ε < 1 := (lt_div_iff₀' (Nat.cast_add_one_pos d)).mp hε_le
        have hε1 : ε < 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
        nlinarith [Nat.cast_nonneg (α := ℝ) d]
      nlinarith [norm_nonneg (gridPoint ε (meshIndex ε x) - x)]
    change gridPoint ε (meshIndex ε x) ∈ Metric.ball 0 (R + 1)
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖gridPoint ε (meshIndex ε x)‖ = ‖(gridPoint ε (meshIndex ε x) - x) + x‖ := by
          congr 1; abel
      _ ≤ ‖gridPoint ε (meshIndex ε x) - x‖ + ‖x‖ := norm_add_le _ _
      _ < 1 + R := add_lt_add hdiff_norm hx_ball
      _ = R + 1 := add_comm 1 R
  have hae_eq : meshExtend ε (fun k ↦ f (T k ω)) =ᵐ[volume.restrict Q] meshExtend ε u_trunc :=
    ae_restrict_of_forall_mem hQ_meas fun x hx ↦ by
      simp [meshExtend_def, u_trunc, hmem_S x hx]
  have hu_supp : ∀ k ∉ S, u_trunc k = 0 := fun k hk ↦ by simp [u_trunc, hk]
  have hmem_trunc : MemLp (meshExtend ε u_trunc) 2 volume := by
    have hcell_meas : ∀ k : Fin d → ℤ, MeasurableSet (gridCell ε k) := fun k ↦ by
      rw [show gridCell ε k = ⋂ r : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x r) ⁻¹'
          Set.Ico (ε * (k r : ℝ) - ε / 2) (ε * (k r : ℝ) + ε / 2) by
        ext x; simp only [mem_gridCell, Set.mem_iInter, Set.mem_preimage, Set.mem_Ico]]
      exact MeasurableSet.iInter fun r ↦
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r).measurable measurableSet_Ico
    have hsq_eq : (fun x ↦ (meshExtend ε u_trunc x) ^ 2) =
        fun x ↦ ∑ k ∈ S, (gridCell ε k).indicator (fun _ ↦ (u_trunc k) ^ 2) x := by
      ext x
      by_cases hm : meshIndex ε x ∈ S
      · rw [Finset.sum_eq_single (meshIndex ε x),
          Set.indicator_of_mem ((mem_gridCell_iff_meshIndex_eq hε_pos x _).mpr rfl), meshExtend_def]
        · exact fun k _ hkm ↦ Set.indicator_of_notMem (fun hxk ↦
            hkm ((mem_gridCell_iff_meshIndex_eq hε_pos x k).mp hxk).symm) _
        · exact fun hnot ↦ absurd hm hnot
      · rw [meshExtend_def, hu_supp _ hm, zero_pow two_ne_zero, Finset.sum_eq_zero]
        exact fun k hk ↦ Set.indicator_of_notMem (fun hxk ↦
          hm (((mem_gridCell_iff_meshIndex_eq hε_pos x k).mp hxk) ▸ hk)) _
    refine (memLp_two_iff_integrable_sq
      (measurable_meshExtend ε u_trunc).aestronglyMeasurable).mpr ?_
    rw [hsq_eq]
    exact integrable_finsetSum S fun k _ ↦
      (integrable_indicator_iff (hcell_meas k)).mpr <|
        integrableOn_const (hs := by rw [volume_gridCell hε_pos k]; exact ENNReal.ofReal_ne_top)
  have hnorm_sq : (eLpNorm (meshExtend ε u_trunc) 2 volume).toReal ^ 2 =
      ∫ x, (meshExtend ε u_trunc x) ^ 2 := by
    rw [← Lp.norm_toLp (meshExtend ε u_trunc) hmem_trunc, ← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (hmem_trunc.coeFn_toLp.mono fun x hx ↦ by
      simp [hx, Real.norm_eq_abs, sq_abs])
  have hint_sq : ∫ x, (meshExtend ε u_trunc x) ^ 2 ≤ B ^ 2 := by
    have hsq : ∫ x, (meshExtend ε u_trunc x) ^ 2 = ε ^ d * ∑ k ∈ S, (f (T k ω)) ^ 2 := by
      simp_rw [sq]
      rw [integral_meshExtend_mul hε_pos hu_supp]
      congr 1
      exact Finset.sum_congr rfl fun k hk ↦ by simp [u_trunc, hk]
    rw [hsq, Real.sq_sqrt (mul_nonneg (pow_nonneg (by linarith) d)
      (by linarith [integral_nonneg (μ := μ) fun ω' ↦ sq_nonneg (f ω')]))]
    exact hε_sum hε_pos
  calc eLpNorm (meshExtend ε (fun k ↦ f (T k ω))) 2 (volume.restrict Q)
      = eLpNorm (meshExtend ε u_trunc) 2 (volume.restrict Q) := eLpNorm_congr_ae hae_eq
    _ ≤ eLpNorm (meshExtend ε u_trunc) 2 volume := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = ENNReal.ofReal (eLpNorm (meshExtend ε u_trunc) 2 volume).toReal :=
        (ENNReal.ofReal_toReal hmem_trunc.eLpNorm_lt_top.ne).symm
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal <| by
        rw [← Real.sqrt_sq ENNReal.toReal_nonneg, hnorm_sq]
        exact (Real.sqrt_le_sqrt hint_sq).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _))

private lemma exists_ratBox_step_approx_testFunction
    {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ_open : IsOpen Q)
    (φ : 𝓓(⟨Q, hQ_open⟩, ℝ)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (I : Finset (Fin d → ℤ)) (a b : (Fin d → ℤ) → Fin d → ℚ) (c : (Fin d → ℤ) → ℝ),
      (∀ k ∈ I, ∀ r, a k r < b k r) ∧
      (∀ k ∈ I, ratBox (a k) (b k) ⊆ Q) ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        |φ x - ∑ k ∈ I, c k * (ratBox (a k) (b k)).indicator (fun _ ↦ (1 : ℝ)) x| ≤ τ := by
  classical
  let K : Set (EuclideanSpace ℝ (Fin d)) := tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ)
  have hK_cpt : IsCompact K := φ.hasCompactSupport.isCompact
  obtain ⟨δ₁, hδ₁_pos, hK_thick⟩ := hK_cpt.exists_cthickening_subset_open hQ_open φ.tsupport_subset
  have hφ_uc : UniformContinuous (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    φ.hasCompactSupport.uniformContinuous_of_continuous φ.continuous
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuous_iff.mp hφ_uc τ hτ
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  let m : ℕ := ⌈((d : ℝ) + 1) / δ⌉₊ + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdm : ((d : ℝ) + 1) / (m : ℝ) < δ := by
    rw [div_lt_iff₀ hm_pos]
    have h1 : ((d : ℝ) + 1) / δ < (m : ℝ) := by
      dsimp only [m]; push_cast; linarith [Nat.le_ceil (((d : ℝ) + 1) / δ)]
    have := (div_lt_iff₀ hδ_pos).mp h1
    linarith
  let q : ℚ := 1 / (m : ℚ)
  have hq_real : (q : ℝ) = 1 / (m : ℝ) := by push_cast [q]; rfl
  let a : (Fin d → ℤ) → Fin d → ℚ := fun k r ↦ (k r : ℚ) * q
  let b : (Fin d → ℤ) → Fin d → ℚ := fun k r ↦ ((k r : ℚ) + 1) * q
  have hab : ∀ k r, a k r < b k r := fun k r ↦ by
    dsimp only [a, b, q]
    have hmq : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
    exact mul_lt_mul_of_pos_right (by linarith) (one_div_pos.mpr hmq)
  have hcell_of : ∀ x : EuclideanSpace ℝ (Fin d),
      x ∈ ratBox (a (fun r ↦ ⌊x r * (m : ℝ)⌋)) (b (fun r ↦ ⌊x r * (m : ℝ)⌋)) := fun x r ↦ by
    simp only [a, b, Rat.cast_mul, Rat.cast_intCast, Rat.cast_add, Rat.cast_one, hq_real,
      mul_one_div]
    exact ⟨(div_le_iff₀ hm_pos).mpr (Int.floor_le _),
      (lt_div_iff₀ hm_pos).mpr (Int.lt_floor_add_one _)⟩
  have hcell_uniq : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      x ∈ ratBox (a k) (b k) → k = fun r ↦ ⌊x r * (m : ℝ)⌋ := fun x k hx ↦ by
    ext r
    have hxr := hx r
    simp only [a, b, Rat.cast_mul, Rat.cast_intCast, Rat.cast_add, Rat.cast_one, hq_real,
      mul_one_div] at hxr
    exact (Int.floor_eq_iff.mpr ⟨(div_le_iff₀ hm_pos).mp hxr.1,
      (lt_div_iff₀ hm_pos).mp hxr.2⟩).symm
  have hdiam : ∀ (k : Fin d → ℤ) {x y : EuclideanSpace ℝ (Fin d)},
      x ∈ ratBox (a k) (b k) → y ∈ ratBox (a k) (b k) → dist x y < δ := by
    intro k x y hx hy
    have hsq : dist x y ^ 2 ≤ (d : ℝ) * (1 / (m : ℝ)) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
      calc ∑ r : Fin d, ‖(x - y) r‖ ^ 2
          ≤ ∑ _r : Fin d, (1 / (m : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have hxr := hx r; have hyr := hy r
            simp only [a, b, Rat.cast_mul, Rat.cast_intCast, Rat.cast_add, Rat.cast_one, hq_real,
              mul_one_div] at hxr hyr
            rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
            have habs : |x r - y r| ≤ 1 / (m : ℝ) := abs_le.mpr
              ⟨by linarith [add_div (k r : ℝ) 1 (m : ℝ)], by linarith [add_div (k r : ℝ) 1 (m : ℝ)]⟩
            exact (sq_abs (x r - y r)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) habs 2)
        _ = (d : ℝ) * (1 / (m : ℝ)) ^ 2 := by simp
    have hbound : (d : ℝ) * (1 / (m : ℝ)) ^ 2 < δ ^ 2 := by
      have h1 : (d : ℝ) * (1 / (m : ℝ)) ^ 2 ≤ (((d : ℝ) + 1) / (m : ℝ)) ^ 2 := by
        rw [div_pow, div_pow, one_pow, mul_div_assoc', mul_one]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        nlinarith [Nat.cast_nonneg (α := ℝ) d]
      exact h1.trans_lt (sq_lt_sq'
        (by linarith [div_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1) hm_pos.le]) hdm)
    nlinarith [dist_nonneg (x := x) (y := y)]
  obtain ⟨R, hR⟩ := hK_cpt.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let B : ℕ := ⌈max R 0 * (m : ℝ)⌉₊ + 2
  let I : Finset (Fin d → ℤ) :=
    (symmBox d B).filter fun k ↦ (ratBox (a k) (b k) ∩ K).Nonempty
  have hK_in_I : ∀ x ∈ K, (fun r ↦ ⌊x r * (m : ℝ)⌋) ∈ I := fun x hx ↦ by
    rw [Finset.mem_filter]
    refine ⟨mem_symmBox_iff.mpr fun r ↦ ?_, ⟨x, hcell_of x, hx⟩⟩
    have hxr : |x r| ≤ max R 0 := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x r).trans
        ((mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0))
    have hmul : |x r * (m : ℝ)| ≤ max R 0 * (m : ℝ) := by
      rw [abs_mul, abs_of_pos hm_pos]
      exact mul_le_mul_of_nonneg_right hxr hm_pos.le
    have hB_ge : max R 0 * (m : ℝ) ≤ (B : ℝ) - 2 := by
      dsimp only [B]; push_cast; linarith [Nat.le_ceil (max R 0 * (m : ℝ))]
    have hlow : -(B : ℝ) ≤ (⌊x r * (m : ℝ)⌋ : ℝ) := by
      linarith [(abs_le.mp hmul).1, Int.sub_one_lt_floor (x r * (m : ℝ))]
    have hhi : (⌊x r * (m : ℝ)⌋ : ℝ) ≤ (B : ℝ) := by
      linarith [(abs_le.mp hmul).2, Int.floor_le (x r * (m : ℝ))]
    exact ⟨by exact_mod_cast hlow, by exact_mod_cast hhi⟩
  let c : (Fin d → ℤ) → ℝ := fun k ↦
    if hne : (ratBox (a k) (b k) ∩ K).Nonempty then φ hne.choose else 0
  refine ⟨I, a, b, c, fun k _ r ↦ hab k r, ?_, ?_⟩
  · intro k hk x hx
    have hne : (ratBox (a k) (b k) ∩ K).Nonempty := (Finset.mem_filter.mp hk).2
    obtain ⟨y, hyB, hyK⟩ := hne
    exact hK_thick (Metric.closedBall_subset_cthickening hyK δ₁
      ((hdiam k hx hyB).trans_le (min_le_left _ _)).le)
  · intro x
    let k₀ : Fin d → ℤ := fun r ↦ ⌊x r * (m : ℝ)⌋
    have hx₀ : x ∈ ratBox (a k₀) (b k₀) := hcell_of x
    by_cases hk₀ : k₀ ∈ I
    · have hsum_eq : ∑ k ∈ I, c k * (ratBox (a k) (b k)).indicator (fun _ ↦ (1 : ℝ)) x = c k₀ := by
        rw [Finset.sum_eq_single k₀]
        · rw [Set.indicator_of_mem hx₀, mul_one]
        · intro k _ hkk₀
          rw [Set.indicator_of_notMem fun hxk ↦ hkk₀ (hcell_uniq x k hxk), mul_zero]
        · intro hnot; exact absurd hk₀ hnot
      rw [hsum_eq]
      have hne : (ratBox (a k₀) (b k₀) ∩ K).Nonempty := (Finset.mem_filter.mp hk₀).2
      simp only [c, hne, ↓reduceDIte]
      have hy : hne.choose ∈ ratBox (a k₀) (b k₀) := hne.choose_spec.1
      have hdist : dist x hne.choose < δ₂ := (hdiam k₀ hx₀ hy).trans_le (min_le_right _ _)
      exact (Real.dist_eq _ _ ▸ hδ₂ hdist).le
    · have hsum_zero : ∑ k ∈ I, c k * (ratBox (a k) (b k)).indicator (fun _ ↦ (1 : ℝ)) x = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hnot : x ∉ ratBox (a k) (b k) := fun hxk ↦ by
            have hkeq : k = k₀ := hcell_uniq x k hxk
            exact hk₀ (hkeq ▸ hk)
          rw [Set.indicator_of_notMem hnot, mul_zero]
      have hxK : x ∉ K := fun hmem ↦ hk₀ (hK_in_I x hmem)
      rw [hsum_zero, image_eq_zero_of_notMem_tsupport hxK, sub_zero, abs_zero]
      exact hτ.le

/-- Almost-sure continuous-scale weak $L^2(Q)$ ergodic convergence of piecewise-constant mesh
extensions $P_\varepsilon(f \circ T_\cdot \omega)$ to the spatial expectation $\mathbb{E}[f]$. -/
theorem ae_tendsto_setIntegral_meshExtend_ergodic
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {T : (Fin d → ℤ) → Ω → Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT_meas : ∀ k, Measurable (T k)) (hT0 : ∀ ω, T 0 ω = ω)
    (hTadd : ∀ x y ω, T (x + y) ω = T x (T y ω))
    (hmp : ∀ k, MeasurePreserving (T k) μ μ)
    (herg : ∀ s : Set Ω, MeasurableSet s → (∀ k, T k ⁻¹' s =ᵐ[μ] s) → μ s = 0 ∨ μ sᶜ = 0)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ_open : IsOpen Q)
    (hQ_bdd : Bornology.IsBounded Q)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∀ᵐ ω ∂μ, ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, MemLp g 2 (volume.restrict Q) →
      Tendsto (fun ε ↦ ∫ x in Q, meshExtend ε (fun k ↦ f (T k ω)) x * g x)
        (𝓝[>] 0) (𝓝 ((∫ ω', f ω' ∂μ) * ∫ x in Q, g x)) := by
  have hf_int : Integrable f μ := hf.integrable one_le_two
  have hboxes : ∀ᵐ ω ∂μ, ∀ p : (Fin d → ℚ) × (Fin d → ℚ),
      (∀ r, p.1 r < p.2 r) →
      Tendsto (fun ε ↦ ∫ x in ratBox p.1 p.2, meshExtend ε (fun k ↦ f (T k ω)) x)
        (𝓝[>] 0) (𝓝 ((∫ ω', f ω' ∂μ) * volume.real (ratBox p.1 p.2))) := by
    rw [ae_all_iff]
    intro p
    by_cases hp : ∀ r, p.1 r < p.2 r
    · filter_upwards [ae_tendsto_setIntegral_ratBox hT_meas hT0 hTadd hmp herg hp hf_int] with ω hω
      exact fun _ ↦ hω
    · exact Eventually.of_forall fun _ h ↦ absurd h hp
  obtain ⟨B, hB_nn, hB_ae⟩ :=
    ae_eventually_eLpNorm_meshExtend_le hT_meas hT0 hTadd hmp herg hQ_open.measurableSet hQ_bdd hf
  have hfinQ : IsFiniteMeasure (volume.restrict Q) := ⟨by simp [hQ_bdd.measure_lt_top]⟩
  let ΩQ : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Q, hQ_open⟩
  have hdense : DenseRange (testFunctionLp (mu := volume) (Omega := ΩQ) 2) := by
    have hdense_ι : DenseRange (fun φ : 𝓓(ΩQ, ℝ) ↦
        (⟨W1p.ofTestFunctionₗ volume ΩQ 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ :
          W1p0 volume ΩQ 2)) :=
      Metric.denseRange_iff.mpr fun v η hη ↦ by
        have hv_cl : (v : W1p volume ΩQ 2) ∈ closure (Set.range (W1p.ofTestFunctionₗ volume ΩQ 2))
          :=
          by rw [← coe_w1p0Submodule]; exact v.2
        obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hv_cl η hη; exact ⟨φ, hdist⟩
    convert (W1p0.denseRange_valueL_two (mu := volume) (Omega := ΩQ)).comp hdense_ι
      W1p0.valueL.continuous using 1
    ext φ; simp
  let c₀ : ℝ := ∫ ω', f ω' ∂μ
  have hconst_mem : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ c₀) 2 (volume.restrict Q) :=
    memLp_const c₀
  let C₀ : Lp ℝ 2 (volume.restrict Q) := hconst_mem.toLp _
  filter_upwards [hboxes, hB_ae] with ω hω_box hω_bdd g hg
  have hstep_lim : ∀ (I : Finset (Fin d → ℤ)) (a b : (Fin d → ℤ) → Fin d → ℚ)
      (c : (Fin d → ℤ) → ℝ), (∀ k ∈ I, ∀ r, a k r < b k r) →
      (∀ k ∈ I, ratBox (a k) (b k) ⊆ Q) →
      Tendsto (fun ε ↦ ∫ x in Q, meshExtend ε (fun k ↦ f (T k ω)) x *
          ∑ k ∈ I, c k * (ratBox (a k) (b k)).indicator (fun _ ↦ (1 : ℝ)) x)
        (𝓝[>] 0) (𝓝 (c₀ * ∫ x in Q,
          ∑ k ∈ I, c k * (ratBox (a k) (b k)).indicator (fun _ ↦ (1 : ℝ)) x)) := by
    intro I a b c hab hsubQ
    have hterm : ∀ k ∈ I, Tendsto (fun ε ↦ c k * ∫ x in ratBox (a k) (b k),
        meshExtend ε (fun j ↦ f (T j ω)) x)
        (𝓝[>] 0) (𝓝 (c k * (c₀ * volume.real (ratBox (a k) (b k))))) := fun k hk ↦
      (hω_box (a k, b k) (hab k hk)).const_mul (c k)
    have hsum_tend : Tendsto (fun ε ↦ ∑ k ∈ I, c k * ∫ x in ratBox (a k) (b k),
        meshExtend ε (fun j ↦ f (T j ω)) x)
        (𝓝[>] 0) (𝓝 (∑ k ∈ I, c k * (c₀ * volume.real (ratBox (a k) (b k))))) :=
      tendsto_finsetSum I hterm
    have hrhs : ∑ k ∈ I, c k * (c₀ * volume.real (ratBox (a k) (b k))) =
        c₀ * ∫ x in Q, ∑ k ∈ I, c k * (ratBox (a k) (b k)).indicator (fun _ ↦ (1 : ℝ)) x := by
      have hint_term : ∀ k ∈ I, Integrable
          (fun x ↦ c k * (ratBox (a k) (b k)).indicator (fun _ ↦ (1 : ℝ)) x)
          (volume.restrict Q) := fun k _ ↦
        ((integrable_indicator_iff (measurableSet_ratBox (a k) (b k))).mpr
          (integrableOn_const (hs := measure_ne_top _ _))).const_mul (c k)
      rw [integral_finsetSum I hint_term, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [integral_const_mul, integral_indicator (measurableSet_ratBox (a k) (b k)),
        Measure.restrict_restrict (measurableSet_ratBox (a k) (b k)),
        Set.inter_eq_left.mpr (hsubQ k hk), setIntegral_const, smul_eq_mul, mul_one]
      ring
    rw [hrhs] at hsum_tend
    refine hsum_tend.congr' (hω_bdd.mono fun ε hε_B ↦ ?_)
    have hU_mem : MemLp (meshExtend ε (fun j ↦ f (T j ω))) 2 (volume.restrict Q) :=
      memLp_iff.mpr (hε_B.trans_lt ENNReal.ofReal_lt_top)
    have hint_prod : ∀ k ∈ I, Integrable (fun x ↦ meshExtend ε (fun j ↦ f (T j ω)) x *
        (c k * (ratBox (a k) (b k)).indicator (fun _ ↦ (1 : ℝ)) x)) (volume.restrict Q) :=
      fun k _ ↦ hU_mem.integrable_mul <|
        (MemLp.of_bound (p := 2) ((measurable_const.indicator
          (measurableSet_ratBox (a k) (b k))).aestronglyMeasurable)
          1 (Eventually.of_forall fun x ↦ by
            by_cases hx : x ∈ ratBox (a k) (b k) <;> simp [hx])).const_mul (c k)
    dsimp only
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum I hint_prod]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hmul_eq : (fun x ↦ meshExtend ε (fun j ↦ f (T j ω)) x *
        (c k * (ratBox (a k) (b k)).indicator (fun _ ↦ (1 : ℝ)) x)) =
        fun x ↦ c k * (ratBox (a k) (b k)).indicator
          (meshExtend ε (fun j ↦ f (T j ω))) x := by
      ext x
      by_cases hx : x ∈ ratBox (a k) (b k) <;> simp [hx, mul_comm]
    rw [hmul_eq, integral_const_mul, integral_indicator (measurableSet_ratBox (a k) (b k)),
      Measure.restrict_restrict (measurableSet_ratBox (a k) (b k)),
      Set.inter_eq_left.mpr (hsubQ k hk)]
  have hinner : ∀ {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemLp u 2 (volume.restrict Q))
      {V : Lp ℝ 2 (volume.restrict Q)},
      (V : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Q] v →
      ∫ x in Q, u x * v x = ⟪hu.toLp u, V⟫_ℝ := by
    intro u v hu V hV
    rw [L2.inner_def]
    exact integral_congr_ae ((hu.coeFn_toLp.and hV).mono fun x ⟨hux, hvx⟩ ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, hux, hvx, mul_comm])
  rw [Metric.tendsto_nhds]
  intro η hη
  let B' : ℝ := B + ‖C₀‖ + 1
  have hB'_pos : 0 < B' := by positivity
  let G : Lp ℝ 2 (volume.restrict Q) := hg.toLp g
  obtain ⟨φ, hφ_dist⟩ := Metric.denseRange_iff.mp hdense G (η / (4 * B')) (by positivity)
  let VQ : ℝ := Real.sqrt (volume.real Q)
  let τ : ℝ := η / (4 * B' * (VQ + 1))
  obtain ⟨I, a, b, c, hab, hsubQ, hφ_approx⟩ :=
    exists_ratBox_step_approx_testFunction hQ_open φ (by positivity : 0 < τ)
  let s : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ∑ k ∈ I, c k * (ratBox (a k) (b k)).indicator (fun _ ↦ (1 : ℝ)) x
  have hs_mem : MemLp s 2 (volume.restrict Q) :=
    memLp_finsetSum I fun k _ ↦
      (MemLp.of_bound ((measurable_const.indicator
        (measurableSet_ratBox (a k) (b k))).aestronglyMeasurable)
        1 (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ ratBox (a k) (b k) <;> simp [hx])).const_mul (c k)
  let S : Lp ℝ 2 (volume.restrict Q) := hs_mem.toLp s
  have hφS_norm : ‖testFunctionLp (mu := volume) (Omega := ΩQ) 2 φ - S‖ ≤ τ * VQ := by
    refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
    have hsq_int : ‖testFunctionLp (mu := volume) (Omega := ΩQ) 2 φ - S‖ ^ 2 =
        ∫ x in Q, ‖(φ : EuclideanSpace ℝ (Fin d) → ℝ) x - s x‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae (((Lp.coeFn_sub (testFunctionLp 2 φ) S).and
        ((testFunctionLp_apply_ae 2 φ).and hs_mem.coeFn_toLp)).mono fun x ⟨hsub, hφx, hsx⟩ ↦ by
          dsimp only; rw [hsub, Pi.sub_apply, hφx, hsx])
    have hint_le : ∫ x in Q, ‖(φ : EuclideanSpace ℝ (Fin d) → ℝ) x - s x‖ ^ 2 ≤ (τ * VQ) ^ 2 := by
      dsimp only [VQ]
      rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
      exact (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (integrable_const (τ ^ 2)) (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_approx x) 2)).trans_eq
        (by simp [Measure.real, Measure.restrict_apply, mul_comm])
    simpa only [sq] using hsq_int.trans_le hint_le
  have hGS_norm : ‖G - S‖ < η / (2 * B') := by
    have h1 : ‖G - testFunctionLp (mu := volume) (Omega := ΩQ) 2 φ‖ < η / (4 * B') := by
      simpa only [dist_eq_norm, norm_sub_rev] using hφ_dist
    have h2 : τ * VQ < η / (4 * B') := by
      have hVQ_nn : 0 ≤ VQ := Real.sqrt_nonneg _
      have hden : 0 < 4 * B' * (VQ + 1) := by positivity
      calc τ * VQ = η * VQ / (4 * B' * (VQ + 1)) := by dsimp [τ]; ring
        _ < η * (VQ + 1) / (4 * B' * (VQ + 1)) := by gcongr; linarith
        _ = η / (4 * B') := by field_simp [hden.ne', hB'_pos.ne']
    calc ‖G - S‖ = ‖(G - testFunctionLp 2 φ) + (testFunctionLp 2 φ - S)‖ := by
          congr 1; abel
      _ ≤ ‖G - testFunctionLp 2 φ‖ + ‖testFunctionLp 2 φ - S‖ := norm_add_le _ _
      _ < η / (4 * B') + η / (4 * B') := add_lt_add h1 (hφS_norm.trans_lt h2)
      _ = η / (2 * B') := by ring_nf
  have hs_tend := Metric.tendsto_nhds.mp (hstep_lim I a b c hab hsubQ) (η / 2) (half_pos hη)
  filter_upwards [hω_bdd, hs_tend] with ε hε_B hε_s
  let Uε_raw := meshExtend ε (fun k ↦ f (T k ω))
  have hU_mem : MemLp Uε_raw 2 (volume.restrict Q) :=
    memLp_iff.mpr (hε_B.trans_lt ENNReal.ofReal_lt_top)
  let Uε : Lp ℝ 2 (volume.restrict Q) := hU_mem.toLp Uε_raw
  have hU_norm : ‖Uε‖ ≤ B := (Lp.norm_toLp _ _).trans_le <|
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hε_B).trans_eq (ENNReal.toReal_ofReal hB_nn)
  have hpair : ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ) (V : Lp ℝ 2 (volume.restrict Q)),
      (V : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Q] v →
      (∫ x in Q, Uε_raw x * v x) - c₀ * ∫ x in Q, v x = ⟪Uε - C₀, V⟫_ℝ := by
    intro v V hV
    rw [inner_sub_left, ← hinner hU_mem hV, ← hinner hconst_mem hV, integral_const_mul]
  rw [Real.dist_eq, show (∫ x in Q, Uε_raw x * g x) - c₀ * ∫ x in Q, g x =
      ⟪Uε - C₀, G - S⟫_ℝ + ((∫ x in Q, Uε_raw x * s x) - c₀ * ∫ x in Q, s x) by
    rw [hpair g G hg.coeFn_toLp, hpair s S hs_mem.coeFn_toLp, ← inner_add_right, sub_add_cancel]]
  have hdiff_norm : ‖Uε - C₀‖ ≤ B + ‖C₀‖ := (norm_sub_le Uε C₀).trans (by linarith)
  have hterm1 : |⟪Uε - C₀, G - S⟫_ℝ| < η / 2 :=
    calc |⟪Uε - C₀, G - S⟫_ℝ|
        ≤ (B + ‖C₀‖) * (η / (2 * B')) := (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hdiff_norm hGS_norm.le (norm_nonneg _) (by positivity))
      _ < B' * (η / (2 * B')) := mul_lt_mul_of_pos_right (by dsimp [B']; linarith) (by positivity)
      _ = η / 2 := by field_simp [hB'_pos.ne']
  exact (abs_add_le _ _).trans_lt (by linarith [Real.dist_eq _ _ ▸ hε_s])

end WeakL2Ergodic

end

end PaperLib.EllipticHomogenization
