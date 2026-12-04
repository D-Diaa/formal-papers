/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.LocalizedBlock
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Order.IntermediateValue

/-!
# Leibniz Covariance Rule for Wall-Localized Block Expectations

Proves convexity of `extWeylChamber` and `extRigidEvent` along linear exterior interpolations
`extInterp y y' s = (1 - s) • y + s • y'`, defines the exterior force `extForce`, proves its
continuity and `L¹`-integrability against `wallBlockWeight`, proves uniform Lipschitz continuity
of the weight in `s`, and derives the exact Leibniz covariance rule `hasDerivAt_wallBlockExpect`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Interpolated exterior path, `extForce`, and Leibniz differentiation rule -/

/-- Linear interpolation `s ↦ (1 - s) • y + s • y'` of exterior configurations. -/
def extInterp {N a K : ℕ} (y y' : BlockExt N a K → ℝ) (s : ℝ) : BlockExt N a K → ℝ :=
  fun r ↦ (1 - s) * y r + s * y' r

/-- Definitional expansion of `ProbabilityTheory.extInterp`. -/
theorem extInterp_def {N a K : ℕ} (y y' : BlockExt N a K → ℝ) (s : ℝ) (r : BlockExt N a K) :
    extInterp y y' s r = (1 - s) * y r + s * y' r := (rfl)

@[simp] theorem extInterp_zero {N a K : ℕ} (y y' : BlockExt N a K → ℝ) :
    extInterp y y' 0 = y := by
  funext r; simp [extInterp_def]

@[simp] theorem extInterp_one {N a K : ℕ} (y y' : BlockExt N a K → ℝ) :
    extInterp y y' 1 = y' := by
  funext r; simp [extInterp_def]

/-- Convexity of `extWeylChamber`: `extInterp y y' s ∈ extWeylChamber` for `s ∈ [0, 1]`. -/
theorem extInterp_mem_extWeylChamber {N a K : ℕ} {y y' : BlockExt N a K → ℝ}
    (hy : y ∈ extWeylChamber N a K) (hy' : y' ∈ extWeylChamber N a K)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : extInterp y y' s ∈ extWeylChamber N a K := by
  rw [extWeylChamber_def] at hy hy' ⊢
  intro p q hpq
  simp only [extInterp_def]
  have h1 := hy p q hpq
  have h2 := hy' p q hpq
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · simpa using h1
  · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · simpa using h2
    · exact add_lt_add (mul_lt_mul_of_pos_left h1 (sub_pos.mpr hs_lt))
        (mul_lt_mul_of_pos_left h2 hs_pos)

/-- Convexity of `extRigidEvent`: `extInterp y y' s ∈ extRigidEvent` for `s ∈ [0, 1]`. -/
theorem extInterp_mem_extRigidEvent {N a K : ℕ} {τ : ℝ} {y y' : BlockExt N a K → ℝ}
    (hy : y ∈ extRigidEvent N a K τ) (hy' : y' ∈ extRigidEvent N a K τ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : extInterp y y' s ∈ extRigidEvent N a K τ := by
  rw [extRigidEvent_def] at hy hy' ⊢
  refine ⟨extInterp_mem_extWeylChamber hy.1 hy'.1 hs, fun r ↦ ?_⟩
  rw [extInterp_def]
  set γ := classicalIncLoc N r.1
  have hrew : (1 - s) * y r + s * y' r - γ = (1 - s) * (y r - γ) + s * (y' r - γ) := by ring
  rw [hrew]
  calc |(1 - s) * (y r - γ) + s * (y' r - γ)|
      ≤ |(1 - s) * (y r - γ)| + |s * (y' r - γ)| := abs_add_le _ _
    _ = (1 - s) * |y r - γ| + s * |y' r - γ| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg hs.1]
    _ ≤ (1 - s) * rigidityTol N τ r.1 + s * rigidityTol N τ r.1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hy.2 r) (sub_nonneg.mpr hs.2))
          (mul_le_mul_of_nonneg_left (hy'.2 r) hs.1)
    _ = rigidityTol N τ r.1 := by ring

/-- Open thickening of `[0, 1]` along `extInterp y y'` inside `extWeylChamber`. -/
theorem exists_delta_extInterp_mem_extWeylChamber {N a K : ℕ} {y y' : BlockExt N a K → ℝ}
    (hy : y ∈ extWeylChamber N a K) (hy' : y' ∈ extWeylChamber N a K) :
    ∃ δ > (0 : ℝ), ∀ s ∈ Icc (-δ) (1 + δ),
      extInterp y y' s ∈ extWeylChamber N a K := by
  have hcont : Continuous (fun s : ℝ ↦ extInterp y y' s) :=
    continuous_pi fun r ↦
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
  have hopen : IsOpen ((fun s : ℝ ↦ extInterp y y' s) ⁻¹' extWeylChamber N a K) :=
    (isOpen_extWeylChamber N a K).preimage hcont
  have hsub : Icc (0 : ℝ) 1 ⊆ (fun s : ℝ ↦ extInterp y y' s) ⁻¹' extWeylChamber N a K :=
    fun s hs ↦ extInterp_mem_extWeylChamber hy hy' hs
  obtain ⟨r, hr_pos, hr⟩ := isCompact_Icc.exists_thickening_subset_open hopen hsub
  refine ⟨r / 2, by linarith, fun s hs ↦ hr ?_⟩
  rw [Metric.mem_thickening_iff]
  refine ⟨max 0 (min 1 s), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
  rw [Real.dist_eq]
  rcases le_total s 0 with h0 | h0
  · rw [min_eq_right (le_trans h0 zero_le_one), max_eq_left h0, sub_zero, abs_of_nonpos h0]
    linarith [hs.1]
  · rcases le_total s 1 with h1 | h1
    · rw [min_eq_right h1, max_eq_right h0, sub_self, abs_zero]; linarith
    · rw [min_eq_left h1, max_eq_right zero_le_one, abs_of_nonneg (sub_nonneg.mpr h1)]
      linarith [hs.2]

/-- Logarithmic `s`-derivative of the conditional block weight along `extInterp y y'`:
`extForce y y' s u = -∑ j, ∑ r, (y' r - y r) / (u j - extInterp y y' s r)`. -/
def extForce {N a K : ℕ} (y y' : BlockExt N a K → ℝ) (s : ℝ) (u : Fin K → ℝ) : ℝ :=
  -∑ j : Fin K, ∑ r : BlockExt N a K, (y' r - y r) / (u j - extInterp y y' s r)

/-- Definitional expansion of `ProbabilityTheory.extForce`. -/
theorem extForce_def {N a K : ℕ} (y y' : BlockExt N a K → ℝ) (s : ℝ) (u : Fin K → ℝ) :
    extForce y y' s u =
      -∑ j : Fin K, ∑ r : BlockExt N a K, (y' r - y r) / (u j - extInterp y y' s r) := (rfl)

/-- `extForce` is continuous on `blockChamber K (y_s L) (y_s R)` when `y_s ∈ extWeylChamber`. -/
theorem continuousOn_extForce {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y y' : BlockExt N a K → ℝ} {s : ℝ} (hs : extInterp y y' s ∈ extWeylChamber N a K) :
    ContinuousOn (extForce y y' s)
      (blockChamber K (extInterp y y' s (blockLeftIdx ha hN))
        (extInterp y y' s (blockRightIdx hN))) := by
  have heq : extForce y y' s =
      fun u ↦ -∑ j : Fin K, ∑ r : BlockExt N a K, (y' r - y r) / (u j - extInterp y y' s r) :=
    funext fun u ↦ extForce_def y y' s u
  rw [heq]
  refine (continuousOn_finsetSum _ fun j _ ↦ continuousOn_finsetSum _ fun r _ ↦ ?_).neg
  refine continuousOn_const.div ((continuous_apply j).sub continuous_const).continuousOn
    fun u hu ↦ ?_
  have hch := blockChamber_def K (extInterp y y' s (blockLeftIdx ha hN))
    (extInterp y y' s (blockRightIdx hN)) ▸ hu
  have hext := extWeylChamber_def N a K ▸ hs
  by_cases hr : r.1.val < a
  · have hle : extInterp y y' s r ≤ extInterp y y' s (blockLeftIdx ha hN) := by
      rcases eq_or_lt_of_le (show r.1.val ≤ a - 1 by omega) with h | h
      · have : r = blockLeftIdx ha hN := by ext; rw [blockLeftIdx_def]; exact h
        rw [this]
      · exact (hext r (blockLeftIdx ha hN) (by rw [Fin.lt_def, blockLeftIdx_def]; exact h)).le
    linarith [(hch.2 j).1]
  · have hge : a + K ≤ r.1.val := r.2.resolve_left hr
    have hle : extInterp y y' s (blockRightIdx hN) ≤ extInterp y y' s r := by
      rcases eq_or_lt_of_le hge with h | h
      · have : blockRightIdx hN = r := by ext; rw [blockRightIdx_def]; exact h
        rw [this]
      · exact (hext (blockRightIdx hN) r (by rw [Fin.lt_def, blockRightIdx_def]; exact h)).le
    linarith [(hch.2 j).2]

private def extFactor {N a K : ℕ} (y : BlockExt N a K → ℝ) (u : Fin K → ℝ)
    (p : Fin K × BlockExt N a K) : ℝ :=
  if p.2.1.val < a then u p.1 - y p.2 else y p.2 - u p.1

private def extFactorDeriv {N a K : ℕ} (y y' : BlockExt N a K → ℝ)
    (p : Fin K × BlockExt N a K) : ℝ :=
  if p.2.1.val < a then -(y' p.2 - y p.2) else y' p.2 - y p.2

private def condBlockPolyRaw {N a K : ℕ} (y : BlockExt N a K → ℝ) (u : Fin K → ℝ) : ℝ :=
  Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (u j) ^ 2) *
    (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (u p.1.2 - u p.1.1)) *
    ∏ p : Fin K × BlockExt N a K, extFactor y u p

private def condBlockPolyDerivS {N a K : ℕ} (y y' : BlockExt N a K → ℝ) (s : ℝ)
    (u : Fin K → ℝ) : ℝ :=
  Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (u j) ^ 2) *
    (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (u p.1.2 - u p.1.1)) *
    ∑ p : Fin K × BlockExt N a K,
      (∏ q ∈ Finset.univ.erase p, extFactor (extInterp y y' s) u q) * extFactorDeriv y y' p

private lemma condBlockWeightReal_eq_polyRaw {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (y : BlockExt N a K → ℝ) (u : Fin K → ℝ) :
    condBlockWeightReal ha hN y u =
      (blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))).indicator
        (condBlockPolyRaw y) u := by
  rw [condBlockWeightReal_def]
  by_cases hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
    dsimp only [condBlockPolyRaw, extFactor]
    congr 1
    rw [Fintype.prod_prod_type]
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]

private lemma hasDerivAt_condBlockPolyRaw {N a K : ℕ} (y y' : BlockExt N a K → ℝ)
    (u : Fin K → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ condBlockPolyRaw (extInterp y y' t) u)
      (condBlockPolyDerivS y y' s u) s := by
  have hfac : ∀ p ∈ (Finset.univ : Finset (Fin K × BlockExt N a K)),
      HasDerivAt (fun t : ℝ ↦ extFactor (extInterp y y' t) u p)
        (extFactorDeriv y y' p) s := fun p _ ↦ by
    dsimp only [extFactor, extFactorDeriv]
    have hlin : HasDerivAt (fun t : ℝ ↦ extInterp y y' t p.2) (y' p.2 - y p.2) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * y p.2) (-y p.2) s := by
        simpa using ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const (y p.2)
      have h2 : HasDerivAt (fun t : ℝ ↦ t * y' p.2) (y' p.2) s := by
        simpa using (hasDerivAt_id s).mul_const (y' p.2)
      exact (h1.add h2).congr_deriv (by ring)
    split_ifs
    · exact ((hasDerivAt_const s (u p.1)).sub hlin).congr_deriv (by ring)
    · exact (hlin.sub_const (u p.1)).congr_deriv (by ring)
  have hprod := HasDerivAt.fun_finsetProd hfac
  simpa only [condBlockPolyRaw, condBlockPolyDerivS, smul_eq_mul] using
    hprod.const_mul (Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (u j) ^ 2) *
      ∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (u p.1.2 - u p.1.1))

private lemma continuous_finset_prod_real {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    have hfun : (fun x ↦ ∏ j ∈ insert i s, f j x) =
        fun x ↦ f i x * ∏ j ∈ s, f j x :=
      funext fun x ↦ Finset.prod_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_condBlockPolyDerivS {N a K : ℕ} (y y' : BlockExt N a K → ℝ) :
    Continuous (fun p : ℝ × (Fin K → ℝ) ↦ condBlockPolyDerivS y y' p.1 p.2) := by
  have h1 : Continuous (fun p : ℝ × (Fin K → ℝ) ↦
      Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (p.2 j) ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun j _ ↦ ((continuous_apply j).comp continuous_snd).pow 2))
  have h2 : Continuous (fun p : ℝ × (Fin K → ℝ) ↦
      ∏ q : {ij : Fin K × Fin K // ij.1 < ij.2}, (p.2 q.1.2 - p.2 q.1.1)) :=
    continuous_finset_prod_real _ fun q _ ↦
      ((continuous_apply q.1.2).comp continuous_snd).sub
        ((continuous_apply q.1.1).comp continuous_snd)
  have hf : ∀ q : Fin K × BlockExt N a K,
      Continuous (fun p : ℝ × (Fin K → ℝ) ↦ extFactor (extInterp y y' p.1) p.2 q) :=
    fun q ↦ by
    dsimp only [extFactor]
    have hyc : Continuous (fun p : ℝ × (Fin K → ℝ) ↦ extInterp y y' p.1 q.2) :=
      (((continuous_const.sub continuous_fst).mul continuous_const).add
        (continuous_fst.mul continuous_const))
    split_ifs
    · exact ((continuous_apply q.1).comp continuous_snd).sub hyc
    · exact hyc.sub ((continuous_apply q.1).comp continuous_snd)
  have h3 : Continuous (fun p : ℝ × (Fin K → ℝ) ↦
      ∑ q : Fin K × BlockExt N a K,
        (∏ r ∈ Finset.univ.erase q, extFactor (extInterp y y' p.1) p.2 r) *
          extFactorDeriv y y' q) :=
    continuous_finsetSum _ fun q _ ↦
      (continuous_finset_prod_real _ fun r _ ↦ hf r).mul continuous_const
  exact (h1.mul h2).mul h3

private lemma condBlockPolyDerivS_eq_extForce_mul {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y y' : BlockExt N a K → ℝ} {s : ℝ} (hs : extInterp y y' s ∈ extWeylChamber N a K)
    {u : Fin K → ℝ}
    (hu : u ∈ blockChamber K (extInterp y y' s (blockLeftIdx ha hN))
      (extInterp y y' s (blockRightIdx hN))) :
    condBlockPolyDerivS y y' s u =
      extForce y y' s u * condBlockWeightReal ha hN (extInterp y y' s) u := by
  rw [condBlockWeightReal_eq_polyRaw ha hN, Set.indicator_of_mem hu]
  dsimp only [condBlockPolyDerivS, condBlockPolyRaw]
  set P : ℝ := Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (u j) ^ 2) *
    ∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (u p.1.2 - u p.1.1)
  set Q : ℝ := ∏ q : Fin K × BlockExt N a K, extFactor (extInterp y y' s) u q
  have hne : ∀ p : Fin K × BlockExt N a K, extFactor (extInterp y y' s) u p ≠ 0 := fun p ↦ by
    dsimp only [extFactor]
    have hch := blockChamber_def K (extInterp y y' s (blockLeftIdx ha hN))
      (extInterp y y' s (blockRightIdx hN)) ▸ hu
    have hext := extWeylChamber_def N a K ▸ hs
    split_ifs with hr
    · have hle : extInterp y y' s p.2 ≤ extInterp y y' s (blockLeftIdx ha hN) := by
        rcases eq_or_lt_of_le (show p.2.1.val ≤ a - 1 by omega) with h | h
        · have : p.2 = blockLeftIdx ha hN := by ext; rw [blockLeftIdx_def]; exact h
          rw [this]
        · exact (hext p.2 (blockLeftIdx ha hN)
            (by rw [Fin.lt_def, blockLeftIdx_def]; exact h)).le
      linarith [(hch.2 p.1).1]
    · have hge : a + K ≤ p.2.1.val := p.2.2.resolve_left hr
      have hle : extInterp y y' s (blockRightIdx hN) ≤ extInterp y y' s p.2 := by
        rcases eq_or_lt_of_le hge with h | h
        · have : blockRightIdx hN = p.2 := by ext; rw [blockRightIdx_def]; exact h
          rw [this]
        · exact (hext (blockRightIdx hN) p.2
            (by rw [Fin.lt_def, blockRightIdx_def]; exact h)).le
      linarith [(hch.2 p.1).2]
  have hterm : ∀ p : Fin K × BlockExt N a K,
      (∏ q ∈ Finset.univ.erase p, extFactor (extInterp y y' s) u q) * extFactorDeriv y y' p =
        Q * (-(y' p.2 - y p.2) / (u p.1 - extInterp y y' s p.2)) := fun p ↦ by
    have hQ : extFactor (extInterp y y' s) u p *
        ∏ q ∈ Finset.univ.erase p, extFactor (extInterp y y' s) u q = Q :=
      Finset.mul_prod_erase _ _ (Finset.mem_univ p)
    have hrat : extFactorDeriv y y' p / extFactor (extInterp y y' s) u p =
        -(y' p.2 - y p.2) / (u p.1 - extInterp y y' s p.2) := by
      have hpne := hne p
      dsimp only [extFactor, extFactorDeriv] at hpne ⊢
      split_ifs at hpne ⊢ with hr
      · rfl
      · have hne2 : u p.1 - extInterp y y' s p.2 ≠ 0 := fun h ↦ hpne (by linarith)
        field_simp [hpne, hne2]; ring
    have hq_eq : ∏ q ∈ Finset.univ.erase p, extFactor (extInterp y y' s) u q =
        Q / extFactor (extInterp y y' s) u p := by
      rw [eq_div_iff (hne p), mul_comm]; exact hQ
    rw [hq_eq, div_mul_eq_mul_div, mul_div_assoc, hrat]
  have hsum : ∑ p : Fin K × BlockExt N a K,
      (∏ q ∈ Finset.univ.erase p, extFactor (extInterp y y' s) u q) * extFactorDeriv y y' p =
      extForce y y' s u * Q := by
    simp_rw [hterm, ← Finset.mul_sum]
    rw [mul_comm, extForce_def]
    congr 1
    rw [Fintype.sum_prod_type]
    simp only [neg_div, Finset.sum_neg_distrib]
  rw [hsum]; ring

/-- `extForce * wallBlockWeight` is integrable on `closedBox K y_L y_R` (even though `extForce`
blows up at the boundary of `blockChamber`, every pole cancels against the Vandermonde exterior
factors in `condBlockWeightReal`). -/
theorem integrableOn_extForce_mul_wallBlockWeight {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {Δ₀ : ℝ} (_hΔ : 0 < Δ₀) {y y' : BlockExt N a K → ℝ} {s : ℝ}
    (hs : extInterp y y' s ∈ extWeylChamber N a K) {A B : ℝ}
    (_hA : A ≤ extInterp y y' s (blockLeftIdx ha hN))
    (_hB : extInterp y y' s (blockRightIdx hN) ≤ B) :
    IntegrableOn (fun u ↦ extForce y y' s u * wallBlockWeight ha hN Δ₀ (extInterp y y' s) u)
      (closedBox K A B) := by
  set y_s := extInterp y y' s
  set Ω := blockChamber K (y_s (blockLeftIdx ha hN)) (y_s (blockRightIdx hN))
  have hcont : Continuous (fun u : Fin K → ℝ ↦
      condBlockPolyDerivS y y' s u * wallFactor (le_of_lt hN) Δ₀ u) :=
    ((continuous_condBlockPolyDerivS y y').comp (continuous_const.prodMk continuous_id)).mul
      (continuous_wallFactor (le_of_lt hN) Δ₀)
  have hint : IntegrableOn
      (Ω.indicator fun u ↦ condBlockPolyDerivS y y' s u * wallFactor (le_of_lt hN) Δ₀ u)
      (closedBox K A B) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBox K A B)).indicator
      (isOpen_blockChamber K _ _).measurableSet
  refine hint.congr_fun (fun u _ ↦ ?_) (measurableSet_closedBox K A B)
  by_cases hu : u ∈ Ω
  · rw [Set.indicator_of_mem hu, condBlockPolyDerivS_eq_extForce_mul ha hN hs hu,
      wallBlockWeight_def]
    ring
  · rw [Set.indicator_of_notMem hu, wallBlockWeight_def, condBlockWeightReal_of_not_mem ha hN hu,
      zero_mul, mul_zero]

private lemma measure_restrict_closedBox_hyperplane {K : ℕ} {A B : ℝ} (j : Fin K) (c : ℝ) :
    (volume.restrict (closedBox K A B)) {u : Fin K → ℝ | u j = c} = 0 := by
  have hmeas : MeasurableSet {u : Fin K → ℝ | u j = c} :=
    isClosed_eq (continuous_apply j) continuous_const |>.measurableSet
  rw [Measure.restrict_apply hmeas]
  have heq : {u : Fin K → ℝ | u j = c} ∩ closedBox K A B =
      Set.univ.pi (fun k : Fin K ↦ if k = j then {c} ∩ Icc A B else Icc A B) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, closedBox_def, Set.mem_univ_pi]
    constructor
    · rintro ⟨huj, hbox⟩ k
      split_ifs with hkj
      · subst hkj; exact ⟨huj, hbox k⟩
      · exact hbox k
    · intro h
      refine ⟨?_, fun k ↦ ?_⟩
      · have hj := h j; simp only [↓reduceIte, Set.mem_inter_iff, Set.mem_singleton_iff] at hj
        exact hj.1
      · have hk := h k
        by_cases hkj : k = j
        · subst hkj; simp only [↓reduceIte, Set.mem_inter_iff] at hk; exact hk.2
        · simpa [hkj] using hk
  rw [heq, volume_pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simp only [↓reduceIte]
  exact le_antisymm
    ((measure_mono Set.inter_subset_left).trans (by simp))
    zero_le

private lemma lipschitz_condBlockWeightReal_interp {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (y y' : BlockExt N a K → ℝ) {t_lo t_hi : ℝ} (_ht : t_lo ≤ t_hi)
    {A B M : ℝ} (hM : 0 ≤ M)
    (hderiv_bd : ∀ t ∈ Icc t_lo t_hi, ∀ u ∈ closedBox K A B,
      |condBlockPolyDerivS y y' t u| ≤ M)
    {u : Fin K → ℝ} (hu : u ∈ closedBox K A B) :
    LipschitzOnWith (Real.nnabs M)
      (fun t : ℝ ↦ condBlockWeightReal ha hN (extInterp y y' t) u) (Icc t_lo t_hi) := by
  have hmvt : ∀ t₁ ∈ Icc t_lo t_hi, ∀ t₂ ∈ Icc t_lo t_hi,
      |condBlockPolyRaw (extInterp y y' t₁) u - condBlockPolyRaw (extInterp y y' t₂) u| ≤
        M * |t₁ - t₂| := fun t₁ ht₁ t₂ ht₂ ↦ by
    have hbound := (convex_Icc t_lo t_hi).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hasDerivAt_condBlockPolyRaw y y' u t).hasDerivWithinAt)
      (fun t ht' ↦ by simpa [Real.norm_eq_abs] using hderiv_bd t ht' u hu) ht₂ ht₁
    simpa [Real.norm_eq_abs] using hbound
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro t₁ ht₁ t₂ ht₂
  rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, abs_of_nonneg hM]
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [abs_sub_comm (condBlockWeightReal _ _ _ _), abs_sub_comm t₁ t₂]
    exact this t₂ ht₂ t₁ ht₁ (le_of_not_ge hle)
  by_cases hK0 : K = 0
  · subst hK0
    have hmem : ∀ t : ℝ,
        u ∈ blockChamber 0 (extInterp y y' t (blockLeftIdx ha hN))
          (extInterp y y' t (blockRightIdx hN)) := fun t ↦ by
      rw [blockChamber_def]; exact ⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
    rw [condBlockWeightReal_eq_polyRaw ha hN, condBlockWeightReal_eq_polyRaw ha hN,
      Set.indicator_of_mem (hmem t₁), Set.indicator_of_mem (hmem t₂)]
    exact hmvt t₁ ht₁ t₂ ht₂
  have hKpos : 0 < K := Nat.pos_of_ne_zero hK0
  let j0 : Fin K := ⟨0, hKpos⟩
  let jL : Fin K := ⟨K - 1, Nat.sub_lt hKpos Nat.one_pos⟩
  by_cases hsm : StrictMono u
  · have hmem_iff : ∀ t : ℝ,
        u ∈ blockChamber K (extInterp y y' t (blockLeftIdx ha hN))
          (extInterp y y' t (blockRightIdx hN)) ↔
        extInterp y y' t (blockLeftIdx ha hN) < u j0 ∧
          u jL < extInterp y y' t (blockRightIdx hN) := fun t ↦ by
      rw [blockChamber_def]
      constructor
      · intro hc; exact ⟨(hc.2 j0).1, (hc.2 jL).2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨hsm, fun j ↦ ⟨?_, ?_⟩⟩
        · exact lt_of_lt_of_le h1 (hsm.monotone (show j0 ≤ j by exact Nat.zero_le _))
        · exact lt_of_le_of_lt (hsm.monotone (show j ≤ jL by
            change j.val ≤ K - 1; omega)) h2
    have hpoly_zero_of_min : ∀ t : ℝ,
        min (u j0 - extInterp y y' t (blockLeftIdx ha hN))
            (extInterp y y' t (blockRightIdx hN) - u jL) = 0 →
        condBlockPolyRaw (extInterp y y' t) u = 0 := fun t hz ↦ by
      rcases min_choice (u j0 - extInterp y y' t (blockLeftIdx ha hN))
          (extInterp y y' t (blockRightIdx hN) - u jL) with hL | hR
      · rw [hL] at hz
        have hlt : (blockLeftIdx ha hN).1.val < a := by rw [blockLeftIdx_def]; dsimp; omega
        have hf0 : extFactor (extInterp y y' t) u (j0, blockLeftIdx ha hN) = 0 := by
          dsimp only [extFactor]; simp only [hlt, ↓reduceIte]; linarith
        dsimp only [condBlockPolyRaw]
        rw [Finset.prod_eq_zero (Finset.mem_univ (j0, blockLeftIdx ha hN)) hf0, mul_zero]
      · rw [hR] at hz
        have hge : ¬(blockRightIdx hN).1.val < a := by rw [blockRightIdx_def]; dsimp; omega
        have hf0 : extFactor (extInterp y y' t) u (jL, blockRightIdx hN) = 0 := by
          dsimp only [extFactor]; simp only [hge, ↓reduceIte]; linarith
        dsimp only [condBlockPolyRaw]
        rw [Finset.prod_eq_zero (Finset.mem_univ (jL, blockRightIdx hN)) hf0, mul_zero]
    let g : ℝ → ℝ := fun t ↦
      min (u j0 - extInterp y y' t (blockLeftIdx ha hN))
          (extInterp y y' t (blockRightIdx hN) - u jL)
    have hg_cont : Continuous g := by
      have hcL : Continuous (fun t : ℝ ↦ extInterp y y' t (blockLeftIdx ha hN)) :=
        ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)
      have hcR : Continuous (fun t : ℝ ↦ extInterp y y' t (blockRightIdx hN)) :=
        ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)
      exact (continuous_const.sub hcL).min (hcR.sub continuous_const)
    by_cases h1 : u ∈ blockChamber K (extInterp y y' t₁ (blockLeftIdx ha hN))
        (extInterp y y' t₁ (blockRightIdx hN))
    · by_cases h2 : u ∈ blockChamber K (extInterp y y' t₂ (blockLeftIdx ha hN))
          (extInterp y y' t₂ (blockRightIdx hN))
      · rw [condBlockWeightReal_eq_polyRaw ha hN, condBlockWeightReal_eq_polyRaw ha hN,
          Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        exact hmvt t₁ ht₁ t₂ ht₂
      · have hg1 : 0 < g t₁ := lt_min (sub_pos.mpr ((hmem_iff t₁).mp h1).1)
          (sub_pos.mpr ((hmem_iff t₁).mp h1).2)
        have hg2 : g t₂ ≤ 0 := by
          have hnot := mt (hmem_iff t₂).mpr h2
          rw [not_and_or, not_lt, not_lt] at hnot
          rcases hnot with h | h
          · exact le_trans (min_le_left _ _) (sub_nonpos.mpr h)
          · exact le_trans (min_le_right _ _) (sub_nonpos.mpr h)
        obtain ⟨t₀, ht₀, hgt₀⟩ := intermediate_value_Icc' hle hg_cont.continuousOn
          (show (0 : ℝ) ∈ Icc (g t₂) (g t₁) from ⟨hg2, hg1.le⟩)
        have ht₀_I : t₀ ∈ Icc t_lo t_hi :=
          ⟨le_trans ht₁.1 ht₀.1, le_trans ht₀.2 ht₂.2⟩
        rw [condBlockWeightReal_eq_polyRaw ha hN, condBlockWeightReal_eq_polyRaw ha hN,
          Set.indicator_of_mem h1, Set.indicator_of_notMem h2, sub_zero,
          ← sub_zero (condBlockPolyRaw (extInterp y y' t₁) u),
          ← hpoly_zero_of_min t₀ hgt₀]
        calc |condBlockPolyRaw (extInterp y y' t₁) u - condBlockPolyRaw (extInterp y y' t₀) u|
            ≤ M * |t₁ - t₀| := hmvt t₁ ht₁ t₀ ht₀_I
          _ ≤ M * |t₁ - t₂| := by
              refine mul_le_mul_of_nonneg_left ?_ hM
              rw [abs_of_nonpos (sub_nonpos.mpr ht₀.1), abs_of_nonpos (sub_nonpos.mpr hle)]
              linarith [ht₀.2]
    · by_cases h2 : u ∈ blockChamber K (extInterp y y' t₂ (blockLeftIdx ha hN))
          (extInterp y y' t₂ (blockRightIdx hN))
      · have hg2 : 0 < g t₂ := lt_min (sub_pos.mpr ((hmem_iff t₂).mp h2).1)
          (sub_pos.mpr ((hmem_iff t₂).mp h2).2)
        have hg1 : g t₁ ≤ 0 := by
          have hnot := mt (hmem_iff t₁).mpr h1
          rw [not_and_or, not_lt, not_lt] at hnot
          rcases hnot with h | h
          · exact le_trans (min_le_left _ _) (sub_nonpos.mpr h)
          · exact le_trans (min_le_right _ _) (sub_nonpos.mpr h)
        obtain ⟨t₀, ht₀, hgt₀⟩ := intermediate_value_Icc hle hg_cont.continuousOn
          (show (0 : ℝ) ∈ Icc (g t₁) (g t₂) from ⟨hg1, hg2.le⟩)
        have ht₀_I : t₀ ∈ Icc t_lo t_hi :=
          ⟨le_trans ht₁.1 ht₀.1, le_trans ht₀.2 ht₂.2⟩
        rw [condBlockWeightReal_eq_polyRaw ha hN, condBlockWeightReal_eq_polyRaw ha hN,
          Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_sub, abs_neg,
          ← sub_zero (condBlockPolyRaw (extInterp y y' t₂) u),
          ← hpoly_zero_of_min t₀ hgt₀]
        calc |condBlockPolyRaw (extInterp y y' t₂) u - condBlockPolyRaw (extInterp y y' t₀) u|
            ≤ M * |t₂ - t₀| := hmvt t₂ ht₂ t₀ ht₀_I
          _ ≤ M * |t₁ - t₂| := by
              refine mul_le_mul_of_nonneg_left ?_ hM
              rw [abs_of_nonneg (sub_nonneg.mpr ht₀.2), abs_of_nonpos (sub_nonpos.mpr hle)]
              linarith [ht₀.1]
      · rw [condBlockWeightReal_of_not_mem ha hN h1, condBlockWeightReal_of_not_mem ha hN h2,
          sub_self, abs_zero]
        exact mul_nonneg hM (abs_nonneg _)
  · have hnot : ∀ t : ℝ, u ∉ blockChamber K (extInterp y y' t (blockLeftIdx ha hN))
        (extInterp y y' t (blockRightIdx hN)) := fun t hc ↦ by
      rw [blockChamber_def] at hc; exact hsm hc.1
    rw [condBlockWeightReal_of_not_mem ha hN (hnot t₁),
      condBlockWeightReal_of_not_mem ha hN (hnot t₂), sub_self, abs_zero]
    exact mul_nonneg hM (abs_nonneg _)

/-- **Leibniz differentiation rule for unnormalized wall-localized integrals**:
for any bounded measurable `F`, `s ∈ [0, 1]`, and `y, y' ∈ extWeylChamber`,
`d/ds ∫ F(u) w_s(u) du = ∫ F(u) * extForce y y' s u * w_s(u) du`. -/
theorem hasDerivAt_setIntegral_mul_wallBlockWeight {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {Δ₀ : ℝ} (hΔ : 0 < Δ₀) {y y' : BlockExt N a K → ℝ}
    (hy : y ∈ extWeylChamber N a K) (hy' : y' ∈ extWeylChamber N a K)
    {F : (Fin K → ℝ) → ℝ} (hF_meas : Measurable F) {M_F : ℝ} (hMF : 0 ≤ M_F)
    (hF_bd : ∀ u, |F u| ≤ M_F)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ u in closedBox K (extInterp y y' t (blockLeftIdx ha hN))
        (extInterp y y' t (blockRightIdx hN)),
        F u * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u)
      (∫ u in closedBox K (extInterp y y' s (blockLeftIdx ha hN))
        (extInterp y y' s (blockRightIdx hN)),
        F u * extForce y y' s u * wallBlockWeight ha hN Δ₀ (extInterp y y' s) u) s := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_extInterp_mem_extWeylChamber hy hy'
  set t_lo := -δ
  set t_hi := 1 + δ
  have ht_le : t_lo ≤ t_hi := by linarith
  have hs_nhds : Icc t_lo t_hi ∈ 𝓝 s :=
    Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])
  have hcL : Continuous (fun t : ℝ ↦ extInterp y y' t (blockLeftIdx ha hN)) :=
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hcR : Continuous (fun t : ℝ ↦ extInterp y y' t (blockRightIdx hN)) :=
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  obtain ⟨BL, hBL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcL.continuousOn (s := Icc t_lo t_hi))
  obtain ⟨BR, hBR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcR.continuousOn (s := Icc t_lo t_hi))
  set A : ℝ := -max (max BL BR) 1
  set B : ℝ := max (max BL BR) 1
  have hA_le : ∀ t ∈ Icc t_lo t_hi, A ≤ extInterp y y' t (blockLeftIdx ha hN) :=
    fun t ht ↦ by
    have h := (abs_le.mp (by simpa [Real.norm_eq_abs] using hBL t ht)).1
    have : BL ≤ B := le_trans (le_max_left BL BR) (le_max_left _ 1)
    dsimp only [A, B] at *; linarith
  have hB_ge : ∀ t ∈ Icc t_lo t_hi, extInterp y y' t (blockRightIdx hN) ≤ B := fun t ht ↦ by
    have h := (abs_le.mp (by simpa [Real.norm_eq_abs] using hBR t ht)).2
    have : BR ≤ B := le_trans (le_max_right BL BR) (le_max_left _ 1)
    dsimp only [B] at *; linarith
  have hs_mem : s ∈ Icc t_lo t_hi := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hev_eq :
      (fun t : ℝ ↦ ∫ u in closedBox K (extInterp y y' t (blockLeftIdx ha hN))
        (extInterp y y' t (blockRightIdx hN)),
        F u * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u) =ᶠ[𝓝 s]
      (fun t : ℝ ↦ ∫ u in closedBox K A B,
        F u * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u) := by
    filter_upwards [hs_nhds] with t ht
    exact (setIntegral_mul_wallBlockWeight_eq_box ha hN Δ₀ (extInterp y y' t)
      (hA_le t ht) (hB_ge t ht) F).symm
  have htarget_eq :
      (∫ u in closedBox K (extInterp y y' s (blockLeftIdx ha hN))
        (extInterp y y' s (blockRightIdx hN)),
        F u * extForce y y' s u * wallBlockWeight ha hN Δ₀ (extInterp y y' s) u) =
      ∫ u in closedBox K A B,
        F u * extForce y y' s u * wallBlockWeight ha hN Δ₀ (extInterp y y' s) u := by
    have h := setIntegral_mul_wallBlockWeight_eq_box ha hN Δ₀ (extInterp y y' s)
      (hA_le s hs_mem) (hB_ge s hs_mem) (fun u ↦ F u * extForce y y' s u)
    exact h.symm
  rw [htarget_eq]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev_eq
  -- Compact uniform bound on |condBlockPolyDerivS| over [t_lo, t_hi] × closedBox K A B
  have hcpt : IsCompact (Icc t_lo t_hi ×ˢ closedBox K A B) :=
    isCompact_Icc.prod (isCompact_closedBox K A B)
  obtain ⟨M₀, hM₀⟩ := hcpt.exists_bound_of_continuousOn
    (continuous_condBlockPolyDerivS y y').continuousOn
  set M_lip : ℝ := max M₀ 0
  have hMlip_nn : 0 ≤ M_lip := le_max_right _ _
  have hderiv_bd : ∀ t ∈ Icc t_lo t_hi, ∀ u ∈ closedBox K A B,
      |condBlockPolyDerivS y y' t u| ≤ M_lip := fun t ht u hu ↦ by
    have h := hM₀ (t, u) ⟨ht, hu⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  set μ := volume.restrict (closedBox K A B)
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, closedBox_def, volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  -- Apply dominated parametric differentiation
  set Ω_s := blockChamber K (extInterp y y' s (blockLeftIdx ha hN))
    (extInterp y y' s (blockRightIdx hN))
  have hbad_null : μ (⋃ j : Fin K,
      ({u : Fin K → ℝ | u j = extInterp y y' s (blockLeftIdx ha hN)} ∪
       {u : Fin K → ℝ | u j = extInterp y y' s (blockRightIdx hN)})) = 0 := by
    refine le_antisymm ?_ zero_le
    calc μ (⋃ j : Fin K, _)
        ≤ ∑ j : Fin K, μ ({u | u j = extInterp y y' s (blockLeftIdx ha hN)} ∪
            {u | u j = extInterp y y' s (blockRightIdx hN)}) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ j : Fin K, (μ {u | u j = extInterp y y' s (blockLeftIdx ha hN)} +
            μ {u | u j = extInterp y y' s (blockRightIdx hN)}) :=
          Finset.sum_le_sum fun j _ ↦ measure_union_le _ _
      _ = 0 := by
          simp only [μ, measure_restrict_closedBox_hyperplane, add_zero, Finset.sum_const_zero]
  have hdiff_ae : ∀ᵐ u ∂μ, HasDerivAt
      (fun t : ℝ ↦ F u * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u)
      (F u * extForce y y' s u * wallBlockWeight ha hN Δ₀ (extInterp y y' s) u) s := by
    have hgood : ∀ᵐ u ∂μ, u ∉ ⋃ j : Fin K,
        ({u : Fin K → ℝ | u j = extInterp y y' s (blockLeftIdx ha hN)} ∪
         {u : Fin K → ℝ | u j = extInterp y y' s (blockRightIdx hN)}) := by
      rw [ae_iff]; simp only [not_not]; exact hbad_null
    filter_upwards [hgood] with u hu
    have hne : ∀ j : Fin K,
        u j ≠ extInterp y y' s (blockLeftIdx ha hN) ∧
          u j ≠ extInterp y y' s (blockRightIdx hN) := fun j ↦ by
      constructor <;> intro heq <;> apply hu <;> exact Set.mem_iUnion.mpr ⟨j, by simp [heq]⟩
    by_cases hsm : StrictMono u
    · by_cases hmem : u ∈ Ω_s
      · have hopen_t : IsOpen {t : ℝ | ∀ j : Fin K,
            extInterp y y' t (blockLeftIdx ha hN) < u j ∧
              u j < extInterp y y' t (blockRightIdx hN)} := by
          have heq : {t : ℝ | ∀ j : Fin K,
              extInterp y y' t (blockLeftIdx ha hN) < u j ∧
                u j < extInterp y y' t (blockRightIdx hN)} =
              ⋂ j : Fin K, ({t : ℝ | extInterp y y' t (blockLeftIdx ha hN) < u j} ∩
                {t : ℝ | u j < extInterp y y' t (blockRightIdx hN)}) := by
            ext t; simp
          rw [heq]
          exact isOpen_iInter_of_finite fun j ↦
            (isOpen_lt hcL continuous_const).inter (isOpen_lt continuous_const hcR)
        have hch_s : StrictMono u ∧ ∀ j : Fin K,
            extInterp y y' s (blockLeftIdx ha hN) < u j ∧
              u j < extInterp y y' s (blockRightIdx hN) := by
          dsimp only [Ω_s] at hmem
          rwa [blockChamber_def] at hmem
        have hev :
            (fun t : ℝ ↦ F u * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u) =ᶠ[𝓝 s]
            (fun t : ℝ ↦ F u * wallFactor (le_of_lt hN) Δ₀ u *
              condBlockPolyRaw (extInterp y y' t) u) := by
          filter_upwards [hopen_t.mem_nhds hch_s.2] with t ht
          have hmt : u ∈ blockChamber K (extInterp y y' t (blockLeftIdx ha hN))
              (extInterp y y' t (blockRightIdx hN)) := by
            rw [blockChamber_def]; exact ⟨hsm, ht⟩
          rw [wallBlockWeight_def, condBlockWeightReal_eq_polyRaw ha hN,
            Set.indicator_of_mem hmt]
          ring
        have hd := ((hasDerivAt_condBlockPolyRaw y y' u s).const_mul
          (F u * wallFactor (le_of_lt hN) Δ₀ u)).congr_of_eventuallyEq hev
        refine hd.congr_deriv ?_
        rw [condBlockPolyDerivS_eq_extForce_mul ha hN (hδ s hs_mem) hmem, wallBlockWeight_def]
        ring
      · have hex : ∃ j : Fin K,
            u j < extInterp y y' s (blockLeftIdx ha hN) ∨
              extInterp y y' s (blockRightIdx hN) < u j := by
          by_contra h
          push Not at h
          apply hmem
          dsimp only [Ω_s]
          rw [blockChamber_def]
          refine ⟨hsm, fun j ↦ ⟨?_, ?_⟩⟩
          · exact lt_of_le_of_ne (h j).1 (hne j).1.symm
          · exact lt_of_le_of_ne (h j).2 (hne j).2
        obtain ⟨j, hj | hj⟩ := hex
        · have hev :
              (fun t : ℝ ↦ F u * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u) =ᶠ[𝓝 s]
              fun _ ↦ (0 : ℝ) := by
            filter_upwards [(isOpen_lt continuous_const hcL).mem_nhds hj] with t ht
            have hnt : u ∉ blockChamber K (extInterp y y' t (blockLeftIdx ha hN))
                (extInterp y y' t (blockRightIdx hN)) := fun hc ↦ by
              rw [blockChamber_def] at hc; linarith [(hc.2 j).1, ht]
            rw [wallBlockWeight_def, condBlockWeightReal_of_not_mem ha hN hnt, zero_mul, mul_zero]
          have hval : F u * extForce y y' s u * wallBlockWeight ha hN Δ₀ (extInterp y y' s) u =
              0 := by
            rw [wallBlockWeight_def, condBlockWeightReal_of_not_mem ha hN hmem, zero_mul, mul_zero]
          rw [hval]
          exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
        · have hev :
              (fun t : ℝ ↦ F u * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u) =ᶠ[𝓝 s]
              fun _ ↦ (0 : ℝ) := by
            filter_upwards [(isOpen_lt hcR continuous_const).mem_nhds hj] with t ht
            have hnt : u ∉ blockChamber K (extInterp y y' t (blockLeftIdx ha hN))
                (extInterp y y' t (blockRightIdx hN)) := fun hc ↦ by
              rw [blockChamber_def] at hc; linarith [(hc.2 j).2, ht]
            rw [wallBlockWeight_def, condBlockWeightReal_of_not_mem ha hN hnt, zero_mul, mul_zero]
          have hval : F u * extForce y y' s u * wallBlockWeight ha hN Δ₀ (extInterp y y' s) u =
              0 := by
            rw [wallBlockWeight_def, condBlockWeightReal_of_not_mem ha hN hmem, zero_mul, mul_zero]
          rw [hval]
          exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    · have hev : ∀ t : ℝ,
          F u * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u = 0 := fun t ↦ by
        have hnt : u ∉ blockChamber K (extInterp y y' t (blockLeftIdx ha hN))
            (extInterp y y' t (blockRightIdx hN)) := fun hc ↦ by
          rw [blockChamber_def] at hc; exact hsm hc.1
        rw [wallBlockWeight_def, condBlockWeightReal_of_not_mem ha hN hnt, zero_mul, mul_zero]
      have hnt_s : u ∉ Ω_s := fun hc ↦ by
        dsimp only [Ω_s] at hc; rw [blockChamber_def] at hc; exact hsm hc.1
      rw [wallBlockWeight_def, condBlockWeightReal_of_not_mem ha hN hnt_s, zero_mul, mul_zero]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall hev)
  have hF_meas_all : ∀ t : ℝ, AEStronglyMeasurable
      (fun u ↦ F u * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u) μ := fun t ↦
    (hF_meas.mul
      (continuous_wallBlockWeight ha hN Δ₀ (extInterp y y' t)).measurable).aestronglyMeasurable
  have hF_int :
      Integrable (fun u ↦ F u * wallBlockWeight ha hN Δ₀ (extInterp y y' s) u) μ := by
    have hint_w : Integrable (wallBlockWeight ha hN Δ₀ (extInterp y y' s)) μ :=
      (continuous_wallBlockWeight ha hN Δ₀ (extInterp y y' s)).continuousOn.integrableOn_compact
        (isCompact_closedBox K A B)
    refine Integrable.mono' (hint_w.const_mul M_F) (hF_meas_all s) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (wallBlockWeight_nonneg ha hN Δ₀ (hδ s hs_mem) u)]
    exact mul_le_mul_of_nonneg_right (hF_bd u)
      (wallBlockWeight_nonneg ha hN Δ₀ (hδ s hs_mem) u)
  have hF'_int : IntegrableOn
      (fun u ↦ F u * extForce y y' s u * wallBlockWeight ha hN Δ₀ (extInterp y y' s) u)
      (closedBox K A B) := by
    have hbase := integrableOn_extForce_mul_wallBlockWeight ha hN hΔ (hδ s hs_mem)
      (hA_le s hs_mem) (hB_ge s hs_mem)
    refine Integrable.mono' (hbase.norm.const_mul M_F) ?_ (ae_of_all _ fun u ↦ ?_)
    · have hmeas_eq : (fun u ↦ F u * extForce y y' s u *
          wallBlockWeight ha hN Δ₀ (extInterp y y' s) u) =
          fun u ↦ F u * (extForce y y' s u *
            wallBlockWeight ha hN Δ₀ (extInterp y y' s) u) := by
        funext u; ring
      rw [hmeas_eq]
      exact hF_meas.aestronglyMeasurable.mul hbase.aestronglyMeasurable
    · rw [Real.norm_eq_abs, mul_assoc, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hF_bd u) (abs_nonneg _)
  have h_lip : ∀ᵐ u ∂μ, LipschitzOnWith (Real.nnabs (M_F * M_lip))
      (fun t : ℝ ↦ F u * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u) (Icc t_lo t_hi) := by
    filter_upwards [ae_restrict_mem (measurableSet_closedBox K A B)] with u hu
    have hbase := lipschitz_condBlockWeightReal_interp ha hN y y' ht_le hMlip_nn hderiv_bd hu
    rw [lipschitzOnWith_iff_dist_le_mul] at hbase ⊢
    intro t₁ ht₁ t₂ ht₂
    rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, abs_of_nonneg (mul_nonneg hMF hMlip_nn)]
    have hstep := hbase t₁ ht₁ t₂ ht₂
    rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, abs_of_nonneg hMlip_nn] at hstep
    have hrew : F u * wallBlockWeight ha hN Δ₀ (extInterp y y' t₁) u -
        F u * wallBlockWeight ha hN Δ₀ (extInterp y y' t₂) u =
        (F u * wallFactor (le_of_lt hN) Δ₀ u) *
          (condBlockWeightReal ha hN (extInterp y y' t₁) u -
            condBlockWeightReal ha hN (extInterp y y' t₂) u) := by
      rw [wallBlockWeight_def, wallBlockWeight_def]; ring
    rw [hrew, abs_mul, abs_mul, abs_of_nonneg (wallFactor_nonneg (le_of_lt hN) Δ₀ u)]
    have hfac_le : |F u| * wallFactor (le_of_lt hN) Δ₀ u ≤ M_F := by
      calc |F u| * wallFactor (le_of_lt hN) Δ₀ u
          ≤ M_F * 1 := mul_le_mul (hF_bd u) (wallFactor_le_one _ _ u)
            (wallFactor_nonneg _ _ u) hMF
        _ = M_F := mul_one M_F
    calc |F u| * wallFactor (le_of_lt hN) Δ₀ u *
            |condBlockWeightReal ha hN (extInterp y y' t₁) u -
              condBlockWeightReal ha hN (extInterp y y' t₂) u|
        ≤ M_F * (M_lip * |t₁ - t₂|) :=
          mul_le_mul hfac_le hstep (abs_nonneg _) hMF
      _ = M_F * M_lip * |t₁ - t₂| := by ring
  exact (hasDerivAt_integral_of_dominated_loc_of_lip
    (μ := μ) (F := fun t u ↦ F u * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u)
    (F' := fun u ↦ F u * extForce y y' s u * wallBlockWeight ha hN Δ₀ (extInterp y y' s) u)
    (bound := fun _ ↦ M_F * M_lip) hs_nhds (Eventually.of_forall hF_meas_all) hF_int
    hF'_int.aestronglyMeasurable h_lip (integrable_const _) hdiff_ae).2

/-- **Leibniz covariance rule for `wallBlockExpect`**:
along `extInterp y y'`, for any `s ∈ [0, 1]` with `0 < wallBlockZ ha hN Δ₀ (extInterp y y' s)`
and any bounded measurable `F`,
`d/ds 𝔼_{σ_s^{rig}}[F] = Cov_{σ_s^{rig}}(F, extForce y y' s)`. -/
theorem hasDerivAt_wallBlockExpect {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {Δ₀ : ℝ} (hΔ : 0 < Δ₀) {y y' : BlockExt N a K → ℝ}
    (hy : y ∈ extWeylChamber N a K) (hy' : y' ∈ extWeylChamber N a K)
    {F : (Fin K → ℝ) → ℝ} (hF_meas : Measurable F) {M_F : ℝ} (hMF : 0 ≤ M_F)
    (hF_bd : ∀ u, |F u| ≤ M_F)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hZ_pos : 0 < wallBlockZ ha hN Δ₀ (extInterp y y' s)) :
    HasDerivAt
      (fun t : ℝ ↦ wallBlockExpect ha hN Δ₀ (extInterp y y' t) F)
      (((∫ u in closedBox K (extInterp y y' s (blockLeftIdx ha hN))
            (extInterp y y' s (blockRightIdx hN)),
            F u * extForce y y' s u * wallBlockWeight ha hN Δ₀ (extInterp y y' s) u) *
          wallBlockZ ha hN Δ₀ (extInterp y y' s) -
        (∫ u in closedBox K (extInterp y y' s (blockLeftIdx ha hN))
            (extInterp y y' s (blockRightIdx hN)),
            F u * wallBlockWeight ha hN Δ₀ (extInterp y y' s) u) *
          (∫ u in closedBox K (extInterp y y' s (blockLeftIdx ha hN))
            (extInterp y y' s (blockRightIdx hN)),
            extForce y y' s u * wallBlockWeight ha hN Δ₀ (extInterp y y' s) u)) /
        (wallBlockZ ha hN Δ₀ (extInterp y y' s)) ^ 2) s := by
  have hnum := hasDerivAt_setIntegral_mul_wallBlockWeight ha hN hΔ hy hy' hF_meas hMF hF_bd hs
  have hden := hasDerivAt_setIntegral_mul_wallBlockWeight ha hN hΔ hy hy'
    (F := fun _ ↦ (1 : ℝ)) measurable_const zero_le_one (fun _ ↦ by norm_num) hs
  simp only [one_mul] at hden
  rw [wallBlockZ_def] at hZ_pos
  have hquot := hnum.div hden hZ_pos.ne'
  refine (hquot.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [wallBlockExpect_def, wallBlockZ_def]; rfl
  · rw [wallBlockZ_def]

end ProbabilityTheory
