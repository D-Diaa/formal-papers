module

public import PaperLib.Analysis.SpecialFunctions.Smoothstep
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cubic Hermite Partition of Unity and Tensor-Product Grid Interpolation

Built on top of the canonical $C^1$ cubic Hermite smoothstep function `Real.smoothstep`
(`PaperLib.Analysis.SpecialFunctions.Smoothstep`), this module constructs:
1. The centered `C^1` cubic Hermite hat partition of unity `centeredGridHat` on `[-L, L]` with
   localization, slab/outer structure, derivative bounds, and exact cell integral `2 * L / N`.
2. The tensor-product `C^1` grid interpolation `smoothGridInterp` on `EuclideanSpace ℝ (Fin m)`
   along with its partial derivatives `smoothGridPartial`, gradient formula, and uniform bounds.
-/

public section

noncomputable section

open scoped BigOperators Topology RealInnerProductSpace
open Filter MeasureTheory

namespace MeasureTheory

/-! ### Auxiliary Finset Helpers -/

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma finset_prod_le_one_real {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma hasFDerivAt_finset_prod_real {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] (s : Finset ι) {g : ι → E → ℝ} {g' : ι → E →L[ℝ] ℝ} {x : E}
    (hg : ∀ i ∈ s, HasFDerivAt (g i) (g' i) x) :
    HasFDerivAt (fun y ↦ ∏ i ∈ s, g i y)
      (∑ i ∈ s, (∏ j ∈ s.erase i, g j x) • g' i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (1 : ℝ) x
  | insert a s ha ih =>
    have hga := hg a (Finset.mem_insert_self a s)
    have hgs := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hmul := hga.mul hgs
    have hfun : (fun y ↦ ∏ i ∈ insert a s, g i y) = fun y ↦ g a y * ∏ i ∈ s, g i y := by
      ext y; exact Finset.prod_insert ha
    rw [hfun]
    convert hmul using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.smul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha]), mul_smul]

private lemma intervalIntegral_smoothstep : ∫ t in (0 : ℝ)..1, Real.smoothstep t = 1 / 2 := by
  have hcongr : Set.EqOn Real.smoothstep (fun t ↦ 3 * t ^ 2 - 2 * t ^ 3) (Set.uIcc 0 1) := by
    intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
    exact Real.smoothstep_of_mem_Icc ht.1 ht.2
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ s ^ 3 - s ^ 4 / 2)
    (fun t _ ↦ ((hasDerivAt_pow 3 t).sub ((hasDerivAt_pow 4 t).div_const 2)).congr_deriv (by ring))
    ((by fun_prop : Continuous fun t : ℝ ↦ 3 * t ^ 2 - 2 * t ^ 3).intervalIntegrable 0 1)]
  norm_num

/-! ### 1. Centered Grid Hat Functions -/

private def gridStep (L : ℝ) (N r : ℕ) (s : ℝ) : ℝ :=
  if r = 0 then 1
  else if N ≤ r then 0
  else Real.smoothstep ((s - (-L + ((r : ℝ) - 1 / 2) * (2 * L / (N : ℝ)))) / (2 * L / (N : ℝ)))

private lemma hasDerivAt_gridStep (L : ℝ) (N r : ℕ) (s : ℝ) :
    HasDerivAt (gridStep L N r)
      (if r = 0 ∨ N ≤ r then 0
       else Real.smoothstepDeriv ((s - (-L + ((r : ℝ) - 1 / 2) * (2 * L / (N : ℝ)))) /
         (2 * L / (N : ℝ))) * (1 / (2 * L / (N : ℝ)))) s := by
  by_cases hr0 : r = 0
  · simp only [hr0, true_or, ↓reduceIte]
    rw [show gridStep L N 0 = fun _ ↦ (1 : ℝ) by ext u; simp [gridStep]]
    exact hasDerivAt_const s (1 : ℝ)
  · by_cases hrN : N ≤ r
    · simp only [hrN, or_true, ↓reduceIte]
      rw [show gridStep L N r = fun _ ↦ (0 : ℝ) by ext u; simp [gridStep, hr0, hrN]]
      exact hasDerivAt_const s (0 : ℝ)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hr0, hrN⟩)]
      set δ : ℝ := 2 * L / (N : ℝ)
      set c : ℝ := -L + ((r : ℝ) - 1 / 2) * δ
      rw [show gridStep L N r = fun u ↦ Real.smoothstep ((u - c) / δ) by
        ext u; simp [gridStep, hr0, hrN, c, δ]]
      exact (Real.hasDerivAt_smoothstep ((s - c) / δ)).comp s
        (((hasDerivAt_id s).sub_const c).div_const δ)

private lemma differentiable_gridStep (L : ℝ) (N r : ℕ) : Differentiable ℝ (gridStep L N r) :=
  fun s ↦ (hasDerivAt_gridStep L N r s).differentiableAt

private lemma continuous_deriv_gridStep (L : ℝ) (N r : ℕ) :
    Continuous (deriv (gridStep L N r)) := by
  rw [show deriv (gridStep L N r) = fun s ↦ if r = 0 ∨ N ≤ r then 0
      else Real.smoothstepDeriv ((s - (-L + ((r : ℝ) - 1 / 2) * (2 * L / (N : ℝ)))) /
        (2 * L / (N : ℝ))) * (1 / (2 * L / (N : ℝ))) from
    funext fun s ↦ (hasDerivAt_gridStep L N r s).deriv]
  split_ifs
  · exact continuous_const
  · exact (Real.continuous_smoothstepDeriv.comp
      ((continuous_id.sub continuous_const).div_const _)).mul continuous_const

private lemma abs_deriv_gridStep_le (L : ℝ) (N r : ℕ) (s : ℝ) :
    |deriv (gridStep L N r) s| ≤ (3 / 2 : ℝ) * |1 / (2 * L / (N : ℝ))| := by
  rw [(hasDerivAt_gridStep L N r s).deriv]; split_ifs
  · rw [abs_zero]; positivity
  · rw [abs_mul, abs_of_nonneg (Real.smoothstepDeriv_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.smoothstepDeriv_le_three_div_two _) (abs_nonneg _)

private lemma gridStep_antitone {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (s : ℝ) : gridStep L N r₂ s ≤ gridStep L N r₁ s := by
  unfold gridStep; split_ifs with h20 h2N h10 h1N h10' h1N'
  · exact le_rfl
  · omega
  · omega
  · exact zero_le_one
  · exact le_rfl
  · exact Real.smoothstep_nonneg _
  · exact Real.smoothstep_le_one _
  · omega
  · have hδ : 0 < 2 * L / (N : ℝ) := div_pos (by linarith) (Nat.cast_pos.mpr hN)
    refine Real.monotone_smoothstep (div_le_div_of_nonneg_right ?_ hδ.le)
    have : (r₁ : ℝ) ≤ (r₂ : ℝ) := Nat.cast_le.mpr hr; nlinarith

private lemma intervalIntegral_gridStep {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    {r : ℕ} (hr : r ≤ N) :
    ∫ s in (-L)..L, gridStep L N r s = ((N : ℝ) - (r : ℝ)) * (2 * L / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set δ : ℝ := 2 * L / (N : ℝ)
  have hδ : 0 < δ := div_pos (by linarith) hN_pos
  have hNδ : (N : ℝ) * δ = 2 * L := mul_div_cancel₀ (2 * L) hN_pos.ne'
  unfold gridStep
  by_cases hr0 : r = 0
  · subst hr0; simp only [↓reduceIte, intervalIntegral.integral_const, smul_eq_mul,
      Nat.cast_zero, sub_zero]; nlinarith
  · by_cases hrN : N ≤ r
    · have : r = N := le_antisymm hr hrN; subst this; simp [hr0]
    · simp only [hr0, ↓reduceIte, hrN]
      have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hr_lt : r < N := not_le.mp hrN
      set a : ℝ := -L + ((r : ℝ) - 1 / 2) * δ
      set b : ℝ := -L + ((r : ℝ) + 1 / 2) * δ
      have hab : b - a = δ := by simp only [a, b]; ring
      have hLa : -L ≤ a := by
        have : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1; simp only [a]; nlinarith
      have hbL : b ≤ L := by
        have hle : (r : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hr_lt
        simp only [b]; nlinarith
      have hcont : Continuous (fun s ↦ Real.smoothstep ((s - a) / δ)) :=
        Real.continuous_smoothstep.comp ((continuous_id.sub continuous_const).div_const δ)
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (-L) a) (hcont.intervalIntegrable a L),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable a b) (hcont.intervalIntegrable b L)]
      have hI1 : ∫ s in (-L)..a, Real.smoothstep ((s - a) / δ) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
          rw [Set.uIcc_of_le hLa] at hs
          exact Real.smoothstep_of_le_zero
            (div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) hδ.le)]
        simp
      have hI3 : ∫ s in b..L, Real.smoothstep ((s - a) / δ) = L - b := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun s hs ↦ by
          rw [Set.uIcc_of_le hbL] at hs
          exact Real.smoothstep_of_one_le (by rw [le_div_iff₀ hδ]; linarith [hs.1, hab])]
        simp
      have hI2 : ∫ s in a..b, Real.smoothstep ((s - a) / δ) = δ / 2 := by
        have hsub : ∫ s in a..b, Real.smoothstep (δ⁻¹ * s + (-a / δ)) =
            δ * ∫ t in (δ⁻¹ * a + (-a / δ))..(δ⁻¹ * b + (-a / δ)), Real.smoothstep t := by
          simpa [smul_eq_mul, inv_inv] using
            intervalIntegral.integral_comp_mul_add (f := Real.smoothstep)
              (a := a) (b := b) (c := δ⁻¹) (inv_ne_zero hδ.ne') (-a / δ)
        have hfun : (fun s ↦ Real.smoothstep ((s - a) / δ)) =
            fun s ↦ Real.smoothstep (δ⁻¹ * s + (-a / δ)) := by
          ext s; congr 1; ring
        rw [hfun, hsub, show δ⁻¹ * a + (-a / δ) = 0 by field_simp [hδ.ne']; ring,
          show δ⁻¹ * b + (-a / δ) = 1 by
            rw [show δ⁻¹ * b + (-a / δ) = (b - a) / δ by ring, hab, div_self hδ.ne'],
          intervalIntegral_smoothstep]; ring
      rw [hI1, hI2, hI3]; simp only [b]; nlinarith

private lemma gridStep_eq_zero_of_ge {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    {r k : ℕ} (hrk : r + 2 ≤ k) {s : ℝ}
    (hs : s ≤ -L + (((r + 1 : ℕ) : ℝ) + 1 / 2) * (2 * L / (N : ℝ))) :
    gridStep L N k s = 0 := by
  unfold gridStep; split_ifs with hk0 hkN
  · omega
  · rfl
  · have hδ : 0 < 2 * L / (N : ℝ) := div_pos (by linarith) (Nat.cast_pos.mpr hN)
    refine Real.smoothstep_of_le_zero (div_nonpos_of_nonpos_of_nonneg ?_ hδ.le)
    have : ((r + 2 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hrk
    push_cast at this hs; nlinarith

private lemma deriv_gridStep_eq_zero_of_le_or_ge {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (k : ℕ) {s : ℝ}
    (h : s ≤ -L + ((k : ℝ) - 1 / 2) * (2 * L / (N : ℝ)) ∨
      -L + ((k : ℝ) + 1 / 2) * (2 * L / (N : ℝ)) ≤ s) :
    deriv (gridStep L N k) s = 0 := by
  rw [(hasDerivAt_gridStep L N k s).deriv]; split_ifs
  · rfl
  · have hδ : 0 < 2 * L / (N : ℝ) := div_pos (by linarith) (Nat.cast_pos.mpr hN)
    rcases h with hle | hge
    · rw [Real.smoothstepDeriv_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le),
        zero_mul]
    · rw [Real.smoothstepDeriv_of_one_le (by rw [le_div_iff₀ hδ]; linarith), zero_mul]

/-- Centered `C^1` cubic Hermite hat function associated with cell `j : Fin N` on `[-L, L]`,
defined as the telescoping difference of two shifted `Real.smoothstep` transitions. -/
def centeredGridHat (L : ℝ) (N : ℕ) (j : Fin N) (s : ℝ) : ℝ :=
  (if (j : ℕ) = 0 then 1
   else Real.smoothstep ((s - (-L + (((j : ℕ) : ℝ) - 1 / 2) * (2 * L / (N : ℝ)))) /
     (2 * L / (N : ℝ)))) -
  (if (j : ℕ) + 1 = N then 0
   else Real.smoothstep ((s - (-L + (((j : ℕ) : ℝ) + 1 / 2) * (2 * L / (N : ℝ)))) /
     (2 * L / (N : ℝ))))

/-- Definitional equation for `centeredGridHat`. -/
theorem centeredGridHat_def (L : ℝ) (N : ℕ) (j : Fin N) (s : ℝ) :
    centeredGridHat L N j s =
      (if (j : ℕ) = 0 then 1
       else Real.smoothstep ((s - (-L + (((j : ℕ) : ℝ) - 1 / 2) * (2 * L / (N : ℝ)))) /
         (2 * L / (N : ℝ)))) -
      (if (j : ℕ) + 1 = N then 0
       else Real.smoothstep ((s - (-L + (((j : ℕ) : ℝ) + 1 / 2) * (2 * L / (N : ℝ)))) /
         (2 * L / (N : ℝ)))) := by rfl

private lemma centeredGridHat_eq_sub_gridStep (L : ℝ) (N : ℕ) (j : Fin N) (s : ℝ) :
    centeredGridHat L N j s = gridStep L N j s - gridStep L N ((j : ℕ) + 1) s := by
  rw [centeredGridHat_def, gridStep, gridStep]
  have h1 : ¬N ≤ (j : ℕ) := not_le.mpr j.isLt
  have h2 : (j : ℕ) + 1 ≠ 0 := Nat.succ_ne_zero _
  have h3 : (N ≤ (j : ℕ) + 1) ↔ ((j : ℕ) + 1 = N) := by omega
  simp only [h1, h2, h3, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  congr 2; congr 1; ring_nf

/-- The centered grid hat functions form a partition of unity on `ℝ`. -/
theorem sum_centeredGridHat_eq_one (L : ℝ) {N : ℕ} (hN : 0 < N) (s : ℝ) :
    ∑ j : Fin N, centeredGridHat L N j s = 1 := by
  simp_rw [centeredGridHat_eq_sub_gridStep]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ gridStep L N r s - gridStep L N (r + 1) s),
    Finset.sum_range_sub' (fun r ↦ gridStep L N r s) N]
  simp [gridStep, Nat.ne_of_gt hN]

/-- Each centered grid hat function is nonnegative. -/
theorem centeredGridHat_nonneg {L : ℝ} (hL : 0 < L) {N : ℕ} (j : Fin N) (s : ℝ) :
    0 ≤ centeredGridHat L N j s := by
  rw [centeredGridHat_eq_sub_gridStep]
  exact sub_nonneg.mpr (gridStep_antitone hL (Fin.pos j) (Nat.le_succ _) s)

/-- Each centered grid hat function is bounded above by `1`. -/
theorem centeredGridHat_le_one {L : ℝ} (hL : 0 < L) {N : ℕ} (j : Fin N) (s : ℝ) :
    centeredGridHat L N j s ≤ 1 := by
  calc centeredGridHat L N j s
      ≤ ∑ i : Fin N, centeredGridHat L N i s :=
        Finset.single_le_sum (fun i _ ↦ centeredGridHat_nonneg hL i s) (Finset.mem_univ j)
    _ = 1 := sum_centeredGridHat_eq_one L (Fin.pos j) s

/-- Each centered grid hat function has absolute value at most `1` for any `L : ℝ`. -/
theorem abs_centeredGridHat_le_one (L : ℝ) (N : ℕ) (j : Fin N) (s : ℝ) :
    |centeredGridHat L N j s| ≤ 1 := by
  rw [centeredGridHat_eq_sub_gridStep]
  have hb : ∀ r, 0 ≤ gridStep L N r s ∧ gridStep L N r s ≤ 1 := fun r ↦ by
    unfold gridStep; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨Real.smoothstep_nonneg _, Real.smoothstep_le_one _⟩
  rw [abs_le]
  exact ⟨by linarith [(hb j).1, (hb ((j : ℕ) + 1)).2],
    by linarith [(hb j).2, (hb ((j : ℕ) + 1)).1]⟩

/-- Every centered grid hat function is differentiable on `ℝ`. -/
theorem differentiable_centeredGridHat (L : ℝ) (N : ℕ) (j : Fin N) :
    Differentiable ℝ (centeredGridHat L N j) := by
  rw [show centeredGridHat L N j = fun s ↦ gridStep L N j s - gridStep L N ((j : ℕ) + 1) s from
    funext (centeredGridHat_eq_sub_gridStep L N j)]
  exact (differentiable_gridStep L N j).sub (differentiable_gridStep L N ((j : ℕ) + 1))

/-- The derivative of `centeredGridHat L N j` is continuous on `ℝ`. -/
theorem continuous_deriv_centeredGridHat (L : ℝ) (N : ℕ) (j : Fin N) :
    Continuous (deriv (centeredGridHat L N j)) := by
  have hderiv : deriv (centeredGridHat L N j) =
      fun s ↦ deriv (gridStep L N j) s - deriv (gridStep L N ((j : ℕ) + 1)) s := by
    ext s
    rw [show centeredGridHat L N j = fun u ↦ gridStep L N j u - gridStep L N ((j : ℕ) + 1) u from
      funext (centeredGridHat_eq_sub_gridStep L N j)]
    exact deriv_fun_sub ((differentiable_gridStep L N j) s)
      ((differentiable_gridStep L N ((j : ℕ) + 1)) s)
  rw [hderiv]
  exact (continuous_deriv_gridStep L N j).sub (continuous_deriv_gridStep L N ((j : ℕ) + 1))

/-- Uniform derivative bound `|deriv (centeredGridHat L N j) s| ≤ (3 / 2) * (1 / (2 * L / N))`. -/
theorem abs_deriv_centeredGridHat_le {L : ℝ} (hL : 0 < L) {N : ℕ} (j : Fin N) (s : ℝ) :
    |deriv (centeredGridHat L N j) s| ≤ (3 / 2 : ℝ) * (1 / (2 * L / (N : ℝ))) := by
  have hN : 0 < N := Fin.pos j
  set δ : ℝ := 2 * L / (N : ℝ)
  have hδ : 0 < δ := div_pos (by linarith) (Nat.cast_pos.mpr hN)
  have habs_inv : |1 / δ| = 1 / δ := abs_of_pos (one_div_pos.mpr hδ)
  rw [show centeredGridHat L N j = fun u ↦ gridStep L N j u - gridStep L N ((j : ℕ) + 1) u from
      funext (centeredGridHat_eq_sub_gridStep L N j),
    deriv_fun_sub ((differentiable_gridStep L N j) s)
      ((differentiable_gridStep L N ((j : ℕ) + 1)) s)]
  by_cases hs : s ≤ -L + ((j : ℝ) + 1 / 2) * δ
  · have hz : deriv (gridStep L N ((j : ℕ) + 1)) s = 0 :=
      deriv_gridStep_eq_zero_of_le_or_ge hL hN ((j : ℕ) + 1) (Or.inl (by push_cast; linarith))
    rw [hz, sub_zero]
    have h := abs_deriv_gridStep_le L N j s
    rwa [show |1 / (2 * L / (N : ℝ))| = 1 / (2 * L / (N : ℝ)) from habs_inv] at h
  · push Not at hs
    have hz : deriv (gridStep L N j) s = 0 :=
      deriv_gridStep_eq_zero_of_le_or_ge hL hN j (Or.inr hs.le)
    rw [hz, zero_sub, abs_neg]
    have h := abs_deriv_gridStep_le L N ((j : ℕ) + 1) s
    rwa [show |1 / (2 * L / (N : ℝ))| = 1 / (2 * L / (N : ℝ)) from habs_inv] at h

/-- Support localization: if `centeredGridHat L N j s ≠ 0` and `s ∈ [-L, L]`, then `s` lies within
one grid spacing `δ = 2 * L / N` of the cell center `-L + (j + 1/2) * δ`. -/
theorem abs_sub_center_le_of_centeredGridHat_ne_zero {L : ℝ} (hL : 0 < L) {N : ℕ}
    (j : Fin N) {s : ℝ} (hs : s ∈ Set.Icc (-L) L) (hne : centeredGridHat L N j s ≠ 0) :
    |s - (-L + ((j : ℝ) + 1 / 2) * (2 * L / (N : ℝ)))| ≤ 2 * L / (N : ℝ) := by
  have hN : 0 < N := Fin.pos j
  set δ : ℝ := 2 * L / (N : ℝ)
  have hδ : 0 < δ := div_pos (by linarith) (Nat.cast_pos.mpr hN)
  have hNδ : (N : ℝ) * δ = 2 * L := mul_div_cancel₀ (2 * L) (Nat.cast_ne_zero.mpr hN.ne')
  rw [abs_le]; constructor
  · by_cases hj0 : (j : ℕ) = 0
    · rw [hj0]; simp only [Nat.cast_zero, zero_add]; linarith [hs.1]
    · by_contra hlt; push Not at hlt; apply hne
      rw [centeredGridHat_def]
      simp only [hj0, ↓reduceIte]
      rw [Real.smoothstep_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)]
      split_ifs
      · ring
      · rw [Real.smoothstep_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)]
        ring
  · by_cases hjN : (j : ℕ) + 1 = N
    · have hjr : (j : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hjN
      nlinarith [hs.2]
    · by_contra hgt; push Not at hgt; apply hne
      rw [centeredGridHat_def]
      simp only [hjN, ↓reduceIte]
      have hs2 : Real.smoothstep ((s - (-L + (((j : ℕ) : ℝ) + 1 / 2) * δ)) / δ) = 1 :=
        Real.smoothstep_of_one_le (by rw [le_div_iff₀ hδ]; linarith)
      split_ifs with hj0
      · rw [hs2]; ring
      · have hs1 : Real.smoothstep ((s - (-L + (((j : ℕ) : ℝ) - 1 / 2) * δ)) / δ) = 1 :=
          Real.smoothstep_of_one_le (by rw [le_div_iff₀ hδ]; linarith)
        rw [hs1, hs2]; ring

/-- Every centered grid hat function integrates to the exact grid spacing `2 * L / N` over
`[-L, L]`. -/
theorem intervalIntegral_centeredGridHat {L : ℝ} (hL : 0 < L) {N : ℕ} (j : Fin N) :
    ∫ s in (-L)..L, centeredGridHat L N j s = 2 * L / (N : ℝ) := by
  have hN : 0 < N := Fin.pos j
  simp_rw [centeredGridHat_eq_sub_gridStep]
  rw [intervalIntegral.integral_sub
    ((differentiable_gridStep L N j).continuous.intervalIntegrable (-L) L)
    ((differentiable_gridStep L N ((j : ℕ) + 1)).continuous.intervalIntegrable (-L) L),
    intervalIntegral_gridStep hL hN j.isLt.le, intervalIntegral_gridStep hL hN j.isLt]
  push_cast; ring

/-- On the interior slab between consecutive cell centers `a_r` and `a_{r+1}`, only the `r`-th and
`(r + 1)`-th centered hat functions are nonzero and they sum to `1`. -/
theorem centeredGridHat_on_slab {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    {r : ℕ} (hr : r + 1 < N) {s : ℝ}
    (hs1 : -L + ((r : ℝ) + 1 / 2) * (2 * L / (N : ℝ)) ≤ s)
    (hs2 : s ≤ -L + (((r + 1 : ℕ) : ℝ) + 1 / 2) * (2 * L / (N : ℝ))) (j : Fin N) :
    centeredGridHat L N j s =
      if (j : ℕ) = r then 1 - centeredGridHat L N ⟨r + 1, hr⟩ s
      else if (j : ℕ) = r + 1 then centeredGridHat L N ⟨r + 1, hr⟩ s
      else 0 := by
  have hr1 : centeredGridHat L N ⟨r + 1, hr⟩ s = gridStep L N (r + 1) s := by
    rw [centeredGridHat_eq_sub_gridStep]
    simp only [gridStep_eq_zero_of_ge hL hN le_rfl hs2, sub_zero]
  rw [hr1, centeredGridHat_eq_sub_gridStep]
  have hδ : 0 < 2 * L / (N : ℝ) := div_pos (by linarith) (Nat.cast_pos.mpr hN)
  have hone : ∀ k : ℕ, k ≤ r → gridStep L N k s = 1 := fun k hk ↦ by
    unfold gridStep; split_ifs with h0 hge
    · rfl
    · omega
    · refine Real.smoothstep_of_one_le ?_
      rw [le_div_iff₀ hδ]; have : (k : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hk; nlinarith
  by_cases hjr : (j : ℕ) = r
  · simp [hjr, hone r le_rfl]
  · by_cases hjr1 : (j : ℕ) = r + 1
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjr),
        ite_eq_left_iff.mpr (fun h ↦ absurd hjr1 h), hjr1,
        gridStep_eq_zero_of_ge hL hN le_rfl hs2, sub_zero]
    · simp only [hjr, hjr1, ↓reduceIte]
      by_cases hlt : (j : ℕ) < r
      · rw [hone _ hlt.le, hone _ hlt, sub_self]
      · rw [gridStep_eq_zero_of_ge hL hN (by omega) hs2,
          gridStep_eq_zero_of_ge hL hN (by omega) hs2, sub_self]

/-- On the interior slab between consecutive cell centers `a_r` and `a_{r+1}`, only the `r`-th and
`(r + 1)`-th centered hat functions have nonzero derivatives, which are negatives of each other. -/
theorem deriv_centeredGridHat_on_slab {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    {r : ℕ} (hr : r + 1 < N) {s : ℝ}
    (hs1 : -L + ((r : ℝ) + 1 / 2) * (2 * L / (N : ℝ)) ≤ s)
    (hs2 : s ≤ -L + (((r + 1 : ℕ) : ℝ) + 1 / 2) * (2 * L / (N : ℝ))) (j : Fin N) :
    deriv (centeredGridHat L N j) s =
      if (j : ℕ) = r then -deriv (centeredGridHat L N ⟨r + 1, hr⟩) s
      else if (j : ℕ) = r + 1 then deriv (centeredGridHat L N ⟨r + 1, hr⟩) s
      else 0 := by
  have hδ : 0 < 2 * L / (N : ℝ) := div_pos (by linarith) (Nat.cast_pos.mpr hN)
  have hz_le : ∀ k : ℕ, k ≤ r → deriv (gridStep L N k) s = 0 := fun k hk ↦
    deriv_gridStep_eq_zero_of_le_or_ge hL hN k (Or.inr (by
      have : (k : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hk; nlinarith))
  have hz_ge : ∀ k : ℕ, r + 2 ≤ k → deriv (gridStep L N k) s = 0 := fun k hk ↦
    deriv_gridStep_eq_zero_of_le_or_ge hL hN k (Or.inl (by
      have : ((r + 2 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      push_cast at this hs2; nlinarith))
  have hderiv_sub : ∀ i : Fin N, deriv (centeredGridHat L N i) s =
      deriv (gridStep L N i) s - deriv (gridStep L N ((i : ℕ) + 1)) s := fun i ↦ by
    rw [show centeredGridHat L N i = fun u ↦ gridStep L N i u - gridStep L N ((i : ℕ) + 1) u from
      funext (centeredGridHat_eq_sub_gridStep L N i)]
    exact deriv_fun_sub ((differentiable_gridStep L N i) s)
      ((differentiable_gridStep L N ((i : ℕ) + 1)) s)
  have hr1 : deriv (centeredGridHat L N ⟨r + 1, hr⟩) s = deriv (gridStep L N (r + 1)) s := by
    rw [hderiv_sub]; simp only [hz_ge (r + 2) le_rfl, sub_zero]
  rw [hr1, hderiv_sub]
  by_cases hjr : (j : ℕ) = r
  · simp [hjr, hz_le r le_rfl]
  · by_cases hjr1 : (j : ℕ) = r + 1
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjr),
        ite_eq_left_iff.mpr (fun h ↦ absurd hjr1 h), hjr1,
        hz_ge (r + 2) le_rfl, sub_zero]
    · simp only [hjr, hjr1, ↓reduceIte]
      by_cases hlt : (j : ℕ) < r
      · rw [hz_le _ hlt.le, hz_le _ hlt, sub_self]
      · rw [hz_ge _ (by omega), hz_ge _ (by omega), sub_self]

/-- Outside the open interval `(a_0, a_{N-1})` between the extreme cell centers, the derivative of
every centered grid hat function vanishes. -/
theorem deriv_centeredGridHat_eq_zero_outer {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    {s : ℝ}
    (h : s ≤ -L + (1 / 2 : ℝ) * (2 * L / (N : ℝ)) ∨
      -L + (((N - 1 : ℕ) : ℝ) + 1 / 2) * (2 * L / (N : ℝ)) ≤ s) (j : Fin N) :
    deriv (centeredGridHat L N j) s = 0 := by
  rw [show centeredGridHat L N j = fun u ↦ gridStep L N j u - gridStep L N ((j : ℕ) + 1) u from
      funext (centeredGridHat_eq_sub_gridStep L N j),
    deriv_fun_sub ((differentiable_gridStep L N j) s)
      ((differentiable_gridStep L N ((j : ℕ) + 1)) s)]
  have hδ : 0 < 2 * L / (N : ℝ) := div_pos (by linarith) (Nat.cast_pos.mpr hN)
  rcases h with hle | hge
  · have hz : ∀ k : ℕ, deriv (gridStep L N k) s = 0 := fun k ↦ by
      by_cases hk0 : k = 0
      · subst hk0; rw [(hasDerivAt_gridStep L N 0 s).deriv]; simp
      · refine deriv_gridStep_eq_zero_of_le_or_ge hL hN k (Or.inl ?_)
        have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk0); nlinarith
    rw [hz _, hz _, sub_self]
  · have hz : ∀ k : ℕ, deriv (gridStep L N k) s = 0 := fun k ↦ by
      by_cases hkN : N ≤ k
      · rw [(hasDerivAt_gridStep L N k s).deriv]; simp [hkN]
      · refine deriv_gridStep_eq_zero_of_le_or_ge hL hN k (Or.inr ?_)
        have : (k : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega); nlinarith
    rw [hz _, hz _, sub_self]

/-- On the outer regions `s ≤ a_0` and `a_{N-1} ≤ s`, the centered grid hat functions collapse to
the indicator of the boundary cell `0` or `N - 1`. -/
theorem centeredGridHat_outer_eq_ite {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) {s : ℝ} :
    (s ≤ -L + (1 / 2 : ℝ) * (2 * L / (N : ℝ)) →
      ∀ j : Fin N, centeredGridHat L N j s = if (j : ℕ) = 0 then 1 else 0) ∧
    (-L + (((N - 1 : ℕ) : ℝ) + 1 / 2) * (2 * L / (N : ℝ)) ≤ s →
      ∀ j : Fin N, centeredGridHat L N j s = if (j : ℕ) + 1 = N then 1 else 0) := by
  have hδ : 0 < 2 * L / (N : ℝ) := div_pos (by linarith) (Nat.cast_pos.mpr hN)
  constructor
  · intro hle j
    rw [centeredGridHat_eq_sub_gridStep]
    have hzero : ∀ k : ℕ, 1 ≤ k → gridStep L N k s = 0 := fun k hk ↦ by
      unfold gridStep; split_ifs with h0 hN'
      · omega
      · rfl
      · refine Real.smoothstep_of_le_zero (div_nonpos_of_nonpos_of_nonneg ?_ hδ.le)
        have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; nlinarith
    by_cases hj0 : (j : ℕ) = 0
    · rw [hj0, hzero 1 le_rfl]; simp [gridStep]
    · rw [hzero (j : ℕ) (Nat.pos_of_ne_zero hj0), hzero ((j : ℕ) + 1) (by omega), sub_self]
      simp [hj0]
  · intro hge j
    rw [centeredGridHat_eq_sub_gridStep]
    have hone : ∀ k : ℕ, k < N → gridStep L N k s = 1 := fun k hk ↦ by
      unfold gridStep; split_ifs with h0 hN'
      · rfl
      · omega
      · refine Real.smoothstep_of_one_le ?_
        rw [le_div_iff₀ hδ]
        have : (k : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega); nlinarith
    by_cases hjN : (j : ℕ) + 1 = N
    · rw [hone (j : ℕ) j.isLt, hjN]; simp [gridStep, hN.ne']
    · rw [hone (j : ℕ) j.isLt, hone ((j : ℕ) + 1) (by omega), sub_self]; simp [hjN]

/-! ### 2. Tensor-Product `C^1` Grid Interpolation -/

/-- Tensor-product `C^1` interpolation of a grid function `f : (Fin m → Fin N) → ℝ` on
`EuclideanSpace ℝ (Fin m)` using the centered cubic Hermite hat functions. -/
def smoothGridInterp {m N : ℕ} (L : ℝ) (f : (Fin m → Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ k : Fin m → Fin N, (∏ i : Fin m, centeredGridHat L N (k i) (x i)) * f k

/-- Definitional equation for `smoothGridInterp`. -/
theorem smoothGridInterp_def {m N : ℕ} (L : ℝ) (f : (Fin m → Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    smoothGridInterp L f x =
      ∑ k : Fin m → Fin N, (∏ i : Fin m, centeredGridHat L N (k i) (x i)) * f k := by rfl

/-- The `i`-th partial derivative of the tensor-product `C^1` grid interpolation
`smoothGridInterp L f`. -/
def smoothGridPartial {m N : ℕ} (L : ℝ) (f : (Fin m → Fin N) → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ k : Fin m → Fin N,
    (deriv (centeredGridHat L N (k i)) (x i) *
      ∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) * f k

/-- Definitional equation for `smoothGridPartial`. -/
theorem smoothGridPartial_def {m N : ℕ} (L : ℝ) (f : (Fin m → Fin N) → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    smoothGridPartial L f i x =
      ∑ k : Fin m → Fin N,
        (deriv (centeredGridHat L N (k i)) (x i) *
          ∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) * f k := by rfl

/-- Exact gradient of `smoothGridInterp L f` at every point `x`. -/
theorem hasGradientAt_smoothGridInterp {m N : ℕ} (L : ℝ) (f : (Fin m → Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (smoothGridInterp L f)
      (WithLp.toLp 2 fun i ↦ smoothGridPartial L f i x) x := by
  have hterm : ∀ k : Fin m → Fin N,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦
          (∏ i : Fin m, centeredGridHat L N (k i) (y i)) * f k)
        (f k • ∑ i : Fin m,
          (∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) •
            (deriv (centeredGridHat L N (k i)) (x i) •
              (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ))) x := fun k ↦ by
    have hprod := hasFDerivAt_finset_prod_real Finset.univ
      (g := fun i (y : EuclideanSpace ℝ (Fin m)) ↦ centeredGridHat L N (k i) (y i))
      (g' := fun i ↦ deriv (centeredGridHat L N (k i)) (x i) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)) fun i _ ↦ by
        exact ((differentiable_centeredGridHat L N (k i) (x i)).hasDerivAt).comp_hasFDerivAt
          x (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).hasFDerivAt
    simpa [mul_comm] using hprod.const_mul (f k)
  have hsum : HasFDerivAt (smoothGridInterp L f)
      (∑ k : Fin m → Fin N, f k • ∑ i : Fin m,
        (∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) •
          (deriv (centeredGridHat L N (k i)) (x i) •
            (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ))) x := by
    rw [show smoothGridInterp L f = fun y ↦
        ∑ k : Fin m → Fin N, (∏ i : Fin m, centeredGridHat L N (k i) (y i)) * f k from
      funext (smoothGridInterp_def L f)]
    simpa using HasFDerivAt.fun_sum fun k _ ↦ hterm k
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hsum using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smoothGridPartial_def]
  change ∑ i : Fin m, v i * ∑ k : Fin m → Fin N,
      (deriv (centeredGridHat L N (k i)) (x i) *
        ∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) * f k =
    ∑ k : Fin m → Fin N, f k * ∑ i : Fin m,
      (∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) *
        (deriv (centeredGridHat L N (k i)) (x i) * v i)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Formula expressing `gradient (smoothGridInterp L f) x` in terms of `smoothGridPartial`. -/
@[simp]
theorem gradient_smoothGridInterp {m N : ℕ} (L : ℝ) (f : (Fin m → Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    gradient (smoothGridInterp L f) x =
      WithLp.toLp 2 fun i ↦ smoothGridPartial L f i x :=
  (hasGradientAt_smoothGridInterp L f x).gradient

/-- `smoothGridInterp L f` is differentiable everywhere on `EuclideanSpace ℝ (Fin m)`. -/
theorem differentiable_smoothGridInterp {m N : ℕ} (L : ℝ) (f : (Fin m → Fin N) → ℝ) :
    Differentiable ℝ (smoothGridInterp L f) :=
  fun x ↦ (hasGradientAt_smoothGridInterp L f x).differentiableAt

/-- Each partial derivative `smoothGridPartial L f i` is continuous on
`EuclideanSpace ℝ (Fin m)`. -/
theorem continuous_smoothGridPartial {m N : ℕ} (L : ℝ) (f : (Fin m → Fin N) → ℝ)
    (i : Fin m) : Continuous (smoothGridPartial L f i) :=
  continuous_sum_finset Finset.univ fun k _ ↦
    (((continuous_deriv_centeredGridHat L N (k i)).comp (EuclideanSpace.proj i).continuous).mul
      (continuous_prod_finset _ fun j _ ↦
        (differentiable_centeredGridHat L N (k j)).continuous.comp
          (EuclideanSpace.proj j).continuous)).mul continuous_const

/-- The gradient of `smoothGridInterp L f` is continuous on `EuclideanSpace ℝ (Fin m)`. -/
theorem continuous_gradient_smoothGridInterp {m N : ℕ} (L : ℝ) (f : (Fin m → Fin N) → ℝ) :
    Continuous (gradient (smoothGridInterp L f)) := by
  have heq : gradient (smoothGridInterp L f) =
      fun x ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm (fun i ↦ smoothGridPartial L f i x) := by
    ext x i; rw [gradient_smoothGridInterp]; rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ continuous_smoothGridPartial L f i)

/-- `smoothGridInterp L f` is uniformly bounded on `EuclideanSpace ℝ (Fin m)`. -/
theorem exists_bound_smoothGridInterp {m N : ℕ} (L : ℝ) (f : (Fin m → Fin N) → ℝ) :
    ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin m), |smoothGridInterp L f x| ≤ M := by
  refine ⟨∑ k : Fin m → Fin N, |f k|, fun x ↦ ?_⟩
  rw [smoothGridInterp_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, Finset.abs_prod]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (finset_prod_le_one_real Finset.univ (fun _ _ ↦ abs_nonneg _)
      fun i _ ↦ abs_centeredGridHat_le_one L N (k i) (x i))

/-- The gradient norm of `smoothGridInterp L f` is uniformly bounded on
`EuclideanSpace ℝ (Fin m)`. -/
theorem exists_bound_gradient_smoothGridInterp {m N : ℕ} (L : ℝ) (f : (Fin m → Fin N) → ℝ) :
    ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin m), ‖gradient (smoothGridInterp L f) x‖ ≤ M := by
  set B : ℝ := 3 * |1 / (2 * L / (N : ℝ))| * ∑ k : Fin m → Fin N, |f k|
  have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine ⟨Real.sqrt (m : ℝ) * B, fun x ↦ ?_⟩
  have hpartial : ∀ i : Fin m, |smoothGridPartial L f i x| ≤ B := fun i ↦ by
    rw [smoothGridPartial_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum : ∑ k : Fin m → Fin N,
        |(deriv (centeredGridHat L N (k i)) (x i) *
          ∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) * f k| ≤
        ∑ k : Fin m → Fin N, 3 * |1 / (2 * L / (N : ℝ))| * |f k| := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [abs_mul, abs_mul, Finset.abs_prod]
      have hderiv : |deriv (centeredGridHat L N (k i)) (x i)| ≤ 3 * |1 / (2 * L / (N : ℝ))| := by
        rw [show centeredGridHat L N (k i) =
            fun s ↦ gridStep L N (k i) s - gridStep L N ((k i : ℕ) + 1) s from
          funext (centeredGridHat_eq_sub_gridStep L N (k i)),
          deriv_fun_sub ((differentiable_gridStep L N (k i)) (x i))
            ((differentiable_gridStep L N ((k i : ℕ) + 1)) (x i))]
        have h1 := abs_deriv_gridStep_le L N (k i) (x i)
        have h2 := abs_deriv_gridStep_le L N ((k i : ℕ) + 1) (x i)
        exact (abs_sub _ _).trans (by linarith)
      have hprod := finset_prod_le_one_real (Finset.univ.erase i) (fun _ _ ↦ abs_nonneg _)
        fun j _ ↦ abs_centeredGridHat_le_one L N (k j) (x j)
      calc |deriv (centeredGridHat L N (k i)) (x i)| *
            (∏ j ∈ Finset.univ.erase i, |centeredGridHat L N (k j) (x j)|) * |f k|
          ≤ |deriv (centeredGridHat L N (k i)) (x i)| * 1 * |f k| := by gcongr
        _ ≤ 3 * |1 / (2 * L / (N : ℝ))| * |f k| := by rw [mul_one]; gcongr
    simpa [B, Finset.mul_sum] using hsum
  have hsq : ‖gradient (smoothGridInterp L f) x‖ ^ 2 ≤ (Real.sqrt (m : ℝ) * B) ^ 2 := by
    rw [gradient_smoothGridInterp, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs]
    calc ∑ i : Fin m, |smoothGridPartial L f i x| ^ 2
        ≤ ∑ _i : Fin m, B ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hpartial i) 2
      _ = (m : ℝ) * B ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (Real.sqrt (m : ℝ) * B) ^ 2 := by symm; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hB_nn)

end MeasureTheory
