module

public import PaperLib.Analysis.SpecialFunctions.FoxH.Basic
public import PaperLib.Analysis.SpecialFunctions.FoxH.MeijerGContour
public import PaperLib.Analysis.SpecialFunctions.MultivariateFoxH

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FoxH
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Multivariate Fox $H$-Function Integrals, Contour Shifting, and Laplace Uniqueness

Contour-shift invariance, power-weighted interval integration, damped Laplace integrals, product
concatenation, and Weierstrass Laplace uniqueness on `[0, ∞)` for
`PaperLib.Complex.multivariateFoxHLine`, `PaperLib.Complex.multivariateFoxH`,
`Complex.meijerGLine`, and `Complex.meijerG`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Complex
open scoped Topology Interval

namespace PaperLib.Complex

/-! ### 1. Bridges between `meijerG`, `meijerGLine`, and `multivariateFoxHLine` -/

section Bridges

private lemma prod_list_map_ofFn {p : ℕ} (a : Fin p → ℂ) (g : ℂ → ℂ) :
    ((List.ofFn a).map g).prod = ∏ i : Fin p, g (a i) := by
  induction p with
  | zero => simp
  | succ p ih => rw [List.ofFn_succ, List.map_cons, List.prod_cons, Fin.prod_univ_succ, ih]

private lemma prod_list_map_take_ofFn {p : ℕ} (a : Fin p → ℂ) (g : ℂ → ℂ) (n : ℕ) :
    (((List.ofFn a).take n).map g).prod =
      ∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ (i : ℕ) < n), g (a i) := by
  induction p generalizing n with
  | zero => simp
  | succ p ih => cases n with
    | zero => simp
    | succ k =>
      rw [List.ofFn_succ, List.take_succ_cons, List.map_cons, List.prod_cons,
        Finset.prod_filter, Fin.prod_univ_succ]
      simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Fin.val_succ,
        Nat.succ_lt_succ_iff, ← Finset.prod_filter]
      exact congrArg (g (a 0) * ·) (ih (fun j ↦ a j.succ) k)

private lemma prod_list_map_drop_ofFn {p : ℕ} (a : Fin p → ℂ) (g : ℂ → ℂ) (n : ℕ) :
    (((List.ofFn a).drop n).map g).prod =
      ∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ n ≤ (i : ℕ)), g (a i) := by
  induction p generalizing n with
  | zero => simp
  | succ p ih => cases n with
    | zero => simp only [List.drop_zero, zero_le, Finset.filter_true]; exact prod_list_map_ofFn a g
    | succ k =>
      rw [List.ofFn_succ, List.drop_succ_cons, Finset.prod_filter, Fin.prod_univ_succ,
        ite_eq_right_iff.mpr fun h ↦ by simp at h, one_mul]
      simp only [Fin.val_succ, Nat.succ_le_succ_iff, ← Finset.prod_filter]
      exact ih (fun j ↦ a j.succ) k

/-- Equivalence between `Fin`-indexed `Complex.meijerG` and list-indexed `Complex.meijerGLine`.
-/
theorem meijerG_eq_meijerGLine (p q m n : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ) (c : ℝ) (z : ℂ) :
    meijerG p q m n a b c z =
      meijerGLine ((List.ofFn a).take n) ((List.ofFn a).drop n)
        ((List.ofFn b).take m) ((List.ofFn b).drop m) c z := by
  rw [meijerG_eq_integral, meijerGLine_def]; congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_); dsimp only
  rw [meijerGIntegrand_def, meijerGLineKernel_def, mellinBarnesKernel_def]; congr 1
  simp only [ofReal_one, one_mul]
  rw [← prod_list_map_take_ofFn b (fun w ↦ Gamma (w - ((c : ℂ) + (t : ℂ) * I))) m,
    ← prod_list_map_take_ofFn a (fun w ↦ Gamma (1 - w + ((c : ℂ) + (t : ℂ) * I))) n,
    ← prod_list_map_drop_ofFn b (fun w ↦ Gamma (1 - w + ((c : ℂ) + (t : ℂ) * I))) m,
    ← prod_list_map_drop_ofFn a (fun w ↦ Gamma (w - ((c : ℂ) + (t : ℂ) * I))) n,
    mul_comm (((List.ofFn b).take m).map _).prod,
    mul_comm (((List.ofFn b).drop m).map _).prod]

private lemma list_ofFn_addCases (l₁ l₂ : List ℂ) :
    List.ofFn (Fin.addCases (fun i : Fin l₁.length ↦ l₁[i])
      (fun j : Fin l₂.length ↦ l₂[j])) = l₁ ++ l₂ := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_; rw [List.getElem_ofFn]
  have hi : i < l₁.length + l₂.length := by simpa using hi₁
  by_cases h : i < l₁.length
  · rw [show (⟨i, hi⟩ : Fin (l₁.length + l₂.length)) = Fin.castAdd l₂.length ⟨i, h⟩ from rfl,
      Fin.addCases_left, List.getElem_append_left h]; rfl
  · have hge : l₁.length ≤ i := Nat.le_of_not_lt h
    have hs : i - l₁.length < l₂.length := by rw [List.length_append] at hi₂; omega
    rw [show (⟨i, hi⟩ : Fin (l₁.length + l₂.length)) =
        Fin.natAdd l₁.length ⟨i - l₁.length, hs⟩ from Fin.ext (by simp [Nat.add_sub_of_le hge]),
      Fin.addCases_right, List.getElem_append_right hge]; rfl

/-- Equivalence expressing list-indexed `Complex.meijerGLine` via `Fin`-indexed `Complex.meijerG`
using concatenated parameter arrays. -/
theorem meijerGLine_eq_meijerG (an ap bm bq : List ℂ) (σ : ℝ) (z : ℂ) :
    meijerGLine an ap bm bq σ z =
      meijerG (an.length + ap.length) (bm.length + bq.length) bm.length an.length
        (Fin.addCases (fun i : Fin an.length ↦ an[i]) (fun j : Fin ap.length ↦ ap[j]))
        (Fin.addCases (fun i : Fin bm.length ↦ bm[i]) (fun j : Fin bq.length ↦ bq[j]))
        σ z := by
  rw [meijerG_eq_meijerGLine, list_ofFn_addCases, list_ofFn_addCases,
    List.take_left, List.drop_left, List.take_left, List.drop_left]

private lemma foxHMarginalKernel_map_one (cn cp dm dq : List ℂ) (s : ℂ) :
    foxHMarginalKernel (cn.map (·, 1)) (cp.map (·, 1)) (dm.map (·, 1)) (dq.map (·, 1)) s =
      meijerGLineKernel cn cp dm dq s := by
  rw [foxHMarginalKernel_def, meijerGLineKernel_def]
  simp only [List.map_map, Function.comp_def, ofReal_one, one_mul]

/-- Equivalence between `r = 1` unit-weight `PaperLib.Complex.FoxHSeparates` and
`Complex.MeijerGSeparates`. -/
theorem foxHSeparates_one_iff_meijerGSeparates (an bm : List ℂ) (σ : ℝ) :
    FoxHSeparates (r := 1) [] (fun _ ↦ an.map (·, 1)) (fun _ ↦ bm.map (·, 1)) (fun _ ↦ σ) ↔
      MeijerGSeparates an bm σ := by
  simp only [foxHSeparates_iff, List.not_mem_nil, false_implies, implies_true, true_and,
    meijerGSeparates_iff, Fin.forall_fin_one, List.mem_map, forall_exists_index, and_imp]
  refine ⟨fun ⟨han, hbm⟩ ↦ ⟨fun a ha ↦ by simpa using (han (a, 1) a ha rfl).2,
      fun b hb ↦ by simpa using (hbm (b, 1) b hb rfl).2⟩, fun ⟨han, hbm⟩ ↦ ⟨fun _ a ha h ↦ ?_,
      fun _ b hb h ↦ ?_⟩⟩
  · cases h; exact ⟨zero_lt_one, by simpa using han a ha⟩
  · cases h; exact ⟨zero_lt_one, by simpa using hbm b hb⟩

/-- Identification of univariate `Complex.meijerGLine` with the `r = 1` unit-weight
`PaperLib.Complex.multivariateFoxHLine`. -/
theorem meijerGLine_eq_multivariateFoxHLine (an ap bm bq : List ℂ) (σ : ℝ) (z : ℂ) :
    meijerGLine an ap bm bq σ z =
      multivariateFoxHLine (r := 1) [] [] []
        (fun _ ↦ an.map (·, 1)) (fun _ ↦ ap.map (·, 1))
        (fun _ ↦ bm.map (·, 1)) (fun _ ↦ bq.map (·, 1))
        (fun _ ↦ σ) (fun _ ↦ z) := by
  rw [multivariateFoxHLine_nil_eq_prod, Fin.prod_univ_one, meijerGLine_def]; congr 1
  exact integral_congr_ae (.of_forall fun t ↦ by
    dsimp only; rw [meijerGIntegrand_def, foxHMarginalKernel_map_one])

/-- Mellin--Barnes representation of $\log(1 + x)$ for `0 < x` and `0 < σ < 1`:
`meijerGLine [1, 1] [] [1] [0] σ (x : ℂ) = (Real.log (1 + x) : ℂ)`. -/
theorem meijerGLine_log_one_add {σ x : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hx : 0 < x) :
    meijerGLine [1, 1] [] [1] [0] σ (x : ℂ) = (Real.log (1 + x) : ℂ) := by
  have hfox := Hypergeometric.foxH_two_two_one_two_eq_log_one_add (c := -σ) hx
    (by linarith) (by linarith)
  rw [Hypergeometric.foxHReal_def, Hypergeometric.foxH_def] at hfox
  rw [meijerGLine_def, ← hfox]; congr 1; rw [← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun t ↦ ?_); dsimp only
  rw [meijerGIntegrand_def, meijerGLineKernel_def, Hypergeometric.foxHKernel_def]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul,
    sub_zero, Finset.prod_filter, Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, ofReal_one, Fin.val_zero, Fin.val_one]; norm_num
  rw [show (1 : ℂ) + (-(σ : ℂ) + (t : ℂ) * I) = 1 - ((σ : ℂ) + -((t : ℂ) * I)) by ring,
    show -((t : ℂ) * I) + (σ : ℂ) = (σ : ℂ) + -((t : ℂ) * I) by ring,
    show (1 : ℂ) - (-(σ : ℂ) + (t : ℂ) * I) = 1 + ((σ : ℂ) + -((t : ℂ) * I)) by ring]; ring

end Bridges

/-! ### 2. Multivariate Contour-Shift Invariance -/

section ContourShift

/-- Bridge between canonical `PaperLib.Complex.multivariateFoxH` and
`PaperLib.Complex.multivariateFoxHLine` at any abscissa `σ` whenever `FoxHSeparates an cn dm` holds
on the box between `multivariateFoxHAbscissa cn dm` and `σ`, every coordinate has positive decay
margin, and `∀ ℓ, 0 < x ℓ`. -/
theorem multivariateFoxH_eq_multivariateFoxHLine_of_box {r : ℕ}
    (an ap bq : List (ℂ × (Fin r → ℝ))) (cn cp dm dq : Fin r → List (ℂ × ℝ))
    {σ x : Fin r → ℝ}
    (hsep : ∀ τ : Fin r → ℝ,
      (∀ ℓ, τ ℓ ∈ [[multivariateFoxHAbscissa cn dm ℓ, σ ℓ]]) → FoxHSeparates an cn dm τ)
    (hdec : ∀ ℓ : Fin r, 0 < foxHDecayMargin ap bq cn cp dm dq ℓ)
    (hx : ∀ ℓ : Fin r, 0 < x ℓ) :
    multivariateFoxH an ap bq cn cp dm dq (fun ℓ ↦ (x ℓ : ℂ)) =
      multivariateFoxHLine an ap bq cn cp dm dq σ (fun ℓ ↦ (x ℓ : ℂ)) :=
  multivariateFoxH_eq_multivariateFoxHLine an ap bq cn cp dm dq
    (hsep σ fun _ ↦ right_mem_uIcc) hdec hx

end ContourShift

/-! ### 3. Power-Weighted Interval Integration -/

section IntervalIntegration

private lemma continuous_foxHKernel_line {r : ℕ}
    (an ap bq : List (ℂ × (Fin r → ℝ))) (cn cp dm dq : Fin r → List (ℂ × ℝ))
    {σ : Fin r → ℝ} (hsep : FoxHSeparates an cn dm σ) :
    Continuous fun t : Fin r → ℝ ↦
      foxHJointKernel an ap bq (fun ℓ ↦ (σ ℓ : ℂ) + (t ℓ : ℂ) * I) *
        ∏ ℓ : Fin r, foxHMarginalKernel (cn ℓ) (cp ℓ) (dm ℓ) (dq ℓ)
          ((σ ℓ : ℂ) + (t ℓ : ℂ) * I) := by
  refine (continuous_foxHIntegrand_line an ap bq cn cp dm dq hsep fun _ ↦ one_ne_zero).congr
    fun t ↦ ?_; rw [foxHIntegrand_def]; simp only [one_cpow, mul_one]

private lemma continuousAt_finset_prod' {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℂ) {x : α} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun a ↦ ∏ i ∈ s, f i a) x := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuousAt_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma aesm_mul_foxHIntegrand_Ioi_left {r : ℕ}
    (an ap bq : List (ℂ × (Fin r → ℝ))) (cn cp dm dq : Fin r → List (ℂ × ℝ))
    {σ w : Fin r → ℝ} {α : ℝ} {g : ℝ → ℂ} {s : Set ℝ}
    (hs : s ⊆ Ioi 0) (hg : ContinuousOn g (Ioi 0))
    (hsep : FoxHSeparates an cn dm σ) (hw : ∀ ℓ : Fin r, 0 < w ℓ) :
    AEStronglyMeasurable (Function.uncurry fun (d : ℝ) (t : Fin r → ℝ) ↦
        g d * foxHIntegrand an ap bq cn cp dm dq (fun ℓ ↦ ((w ℓ * d ^ α : ℝ) : ℂ))
          (fun ℓ ↦ (σ ℓ : ℂ) + (t ℓ : ℂ) * I)) ((volume.restrict s).prod volume) := by
  have heq : Function.uncurry (fun (d : ℝ) (t : Fin r → ℝ) ↦ g d *
      foxHIntegrand an ap bq cn cp dm dq (fun ℓ ↦ ((w ℓ * d ^ α : ℝ) : ℂ))
        (fun ℓ ↦ (σ ℓ : ℂ) + (t ℓ : ℂ) * I)) = fun q : ℝ × (Fin r → ℝ) ↦
      (g q.1 * (foxHJointKernel an ap bq (fun ℓ ↦ (σ ℓ : ℂ) + (q.2 ℓ : ℂ) * I) *
        ∏ ℓ : Fin r, foxHMarginalKernel (cn ℓ) (cp ℓ) (dm ℓ) (dq ℓ)
          ((σ ℓ : ℂ) + (q.2 ℓ : ℂ) * I))) *
        ∏ ℓ : Fin r, ((w ℓ * q.1 ^ α : ℝ) : ℂ) ^ ((σ ℓ : ℂ) + (q.2 ℓ : ℂ) * I) := by
    ext ⟨d, t⟩; dsimp only [Function.uncurry]; rw [foxHIntegrand_def, Finset.prod_mul_distrib]; ring
  have hcont : ContinuousOn (Function.uncurry fun (d : ℝ) (t : Fin r → ℝ) ↦ g d *
      foxHIntegrand an ap bq cn cp dm dq (fun ℓ ↦ ((w ℓ * d ^ α : ℝ) : ℂ))
        (fun ℓ ↦ (σ ℓ : ℂ) + (t ℓ : ℂ) * I)) (Ioi 0 ×ˢ univ) := by
    rw [heq]; intro p hp
    have hg_at : ContinuousWithinAt (fun q : ℝ × (Fin r → ℝ) ↦ g q.1) (Ioi 0 ×ˢ univ) p :=
      (hg p.1 hp.1).comp continuous_fst.continuousWithinAt fun _ hq ↦ hq.1
    refine (hg_at.mul ((continuous_foxHKernel_line an ap bq cn cp dm dq hsep).continuousAt.comp
        continuousAt_snd).continuousWithinAt).mul
      (continuousAt_finset_prod' Finset.univ _ fun ℓ _ ↦
        (continuous_ofReal.continuousAt.comp (continuousAt_const.mul
          (continuous_fst.continuousAt.rpow_const (Or.inl hp.1.ne')))).cpow
          (continuousAt_const.add ((continuous_ofReal.continuousAt.comp
            ((continuous_apply ℓ).continuousAt.comp continuousAt_snd)).mul continuousAt_const))
          (ofReal_mem_slitPlane.mpr (mul_pos (hw ℓ) (Real.rpow_pos_of_pos hp.1 α)))
        ).continuousWithinAt
  have h1 : (volume.restrict s).prod (volume.restrict (univ : Set (Fin r → ℝ))) =
      ((volume : Measure ℝ).prod volume).restrict (s ×ˢ univ) := Measure.prod_restrict s univ
  rw [Measure.restrict_univ] at h1
  exact (hcont.aestronglyMeasurable (μ := volume.prod volume)
    (measurableSet_Ioi.prod MeasurableSet.univ)).mono_measure
    (h1 ▸ Measure.restrict_mono (Set.prod_mono hs Subset.rfl) le_rfl)

private lemma foxHIntegrand_scale_rpow {r : ℕ}
    (an ap bq : List (ℂ × (Fin r → ℝ))) (cn cp dm dq : Fin r → List (ℂ × ℝ))
    {d α β : ℝ} (hd : 0 < d) {w : Fin r → ℝ} (hw : ∀ ℓ, 0 < w ℓ) (ζ : Fin r → ℂ) :
    ((d ^ (β - 1) : ℝ) : ℂ) *
      foxHIntegrand an ap bq cn cp dm dq (fun ℓ ↦ ((w ℓ * d ^ α : ℝ) : ℂ)) ζ =
      (d : ℂ) ^ ((β : ℂ) + (α : ℂ) * ∑ ℓ : Fin r, ζ ℓ - 1) *
        foxHIntegrand an ap bq cn cp dm dq (fun ℓ ↦ (w ℓ : ℂ)) ζ := by
  have hprod : (∏ ℓ : Fin r, (foxHMarginalKernel (cn ℓ) (cp ℓ) (dm ℓ) (dq ℓ) (ζ ℓ) *
      ((w ℓ * d ^ α : ℝ) : ℂ) ^ (ζ ℓ))) = (d : ℂ) ^ ((α : ℂ) * ∑ ℓ : Fin r, ζ ℓ) *
      ∏ ℓ : Fin r, (foxHMarginalKernel (cn ℓ) (cp ℓ) (dm ℓ) (dq ℓ) (ζ ℓ) * (w ℓ : ℂ) ^ (ζ ℓ)) := by
    simp_rw [fun ℓ ↦ show foxHMarginalKernel (cn ℓ) (cp ℓ) (dm ℓ) (dq ℓ) (ζ ℓ) *
        ((w ℓ * d ^ α : ℝ) : ℂ) ^ (ζ ℓ) = (d : ℂ) ^ ((α : ℂ) * ζ ℓ) *
          (foxHMarginalKernel (cn ℓ) (cp ℓ) (dm ℓ) (dq ℓ) (ζ ℓ) * (w ℓ : ℂ) ^ (ζ ℓ)) by
        rw [ofReal_mul_rpow_cpow (hw ℓ) hd α (ζ ℓ)]; ring,
      Finset.prod_mul_distrib, Finset.mul_sum, TauCeti.cpow_sum (ofReal_ne_zero.mpr hd.ne')]
  have hd_pow : ((d ^ (β - 1) : ℝ) : ℂ) * (d : ℂ) ^ ((α : ℂ) * ∑ ℓ : Fin r, ζ ℓ) =
      (d : ℂ) ^ ((β : ℂ) + (α : ℂ) * ∑ ℓ : Fin r, ζ ℓ - 1) := by
    rw [ofReal_cpow hd.le, ← cpow_add _ _ (ofReal_ne_zero.mpr hd.ne')]; congr 1; push_cast; ring
  rw [foxHIntegrand_def, foxHIntegrand_def, hprod,
    mul_left_comm (foxHJointKernel an ap bq ζ), ← mul_assoc, hd_pow]

private lemma foxHJointKernel_cons_rpow_ratio {r : ℕ}
    (an ap bq : List (ℂ × (Fin r → ℝ))) {α β : ℝ} (hα : 0 < α)
    {ζ : Fin r → ℂ} (hre : 0 < β + α * ∑ ℓ : Fin r, (ζ ℓ).re) :
    ((β : ℂ) + (α : ℂ) * ∑ ℓ : Fin r, ζ ℓ)⁻¹ * foxHJointKernel an ap bq ζ = (α : ℂ)⁻¹ *
      foxHJointKernel ((1 - ((β / α : ℝ) : ℂ), fun _ ↦ 1) :: an) ap
        (((-((β / α : ℝ) : ℂ)), fun _ ↦ 1) :: bq) ζ := by
  set z : ℂ := ((β / α : ℝ) : ℂ) + ∑ ℓ : Fin r, ζ ℓ
  have hz_re : 0 < z.re := by
    simp only [z, add_re, ofReal_re, Complex.re_sum]
    rw [div_add' _ _ _ hα.ne', mul_comm (∑ ℓ, (ζ ℓ).re) α]; exact div_pos hre hα
  have hrec : z⁻¹ = Gamma z / Gamma (z + 1) := by
    rw [Gamma_add_one z (fun h ↦ hz_re.ne' (by simp [h]))]
    field_simp [Gamma_ne_zero_of_re_pos hz_re]
  have hlin : (β : ℂ) + (α : ℂ) * ∑ ℓ : Fin r, ζ ℓ = (α : ℂ) * z := by
    dsimp only [z]; have hαc : (α : ℂ) ≠ 0 := ofReal_ne_zero.mpr hα.ne'; push_cast; field_simp [hαc]
  rw [hlin, mul_inv, mul_assoc, hrec, foxHJointKernel_cons_an, foxHJointKernel_cons_bq,
    show (1 : ℂ) - (1 - ((β / α : ℝ) : ℂ)) + ∑ ℓ : Fin r, ((1 : ℝ) : ℂ) * ζ ℓ = z by
      dsimp only [z]; simp,
    show (1 : ℂ) - (-((β / α : ℝ) : ℂ)) + ∑ ℓ : Fin r, ((1 : ℝ) : ℂ) * ζ ℓ = z + 1 by
      dsimp only [z]; simp; ring]; ring

private lemma integrable_rpow_mul_foxHIntegrand_Ioc {r : ℕ}
    (an ap bq : List (ℂ × (Fin r → ℝ))) (cn cp dm dq : Fin r → List (ℂ × ℝ))
    {u α β : ℝ} {σ w : Fin r → ℝ}
    (hu : 0 < u) (hsep : FoxHSeparates an cn dm σ)
    (hdec : ∀ ℓ : Fin r, 0 < foxHDecayMargin ap bq cn cp dm dq ℓ)
    (hβ : 0 < β + α * ∑ ℓ : Fin r, σ ℓ) (hw : ∀ ℓ : Fin r, 0 < w ℓ) :
    Integrable (Function.uncurry fun (d : ℝ) (t : Fin r → ℝ) ↦ ((d ^ (β - 1) : ℝ) : ℂ) *
        foxHIntegrand an ap bq cn cp dm dq (fun ℓ ↦ ((w ℓ * d ^ α : ℝ) : ℂ))
          (fun ℓ ↦ (σ ℓ : ℂ) + (t ℓ : ℂ) * I)) ((volume.restrict (uIoc 0 u)).prod volume) := by
  rw [uIoc_of_le hu.le]
  have hF_meas := aesm_mul_foxHIntegrand_Ioi_left an ap bq cn cp dm dq (α := α)
    (g := fun d ↦ ((d ^ (β - 1) : ℝ) : ℂ)) (s := Ioc 0 u) (Ioc_subset_Ioi_self : Ioc 0 u ⊆ Ioi 0)
    (continuous_ofReal.comp_continuousOn
      (continuousOn_id.rpow_const fun _ hd ↦ Or.inl (ne_of_gt (Set.mem_Ioi.mp hd)))) hsep hw
  have hp_int : Integrable (fun d : ℝ ↦ d ^ (β - 1 + α * ∑ ℓ : Fin r, σ ℓ))
      (volume.restrict (Ioc 0 u)) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := u)
      (by linarith : -1 < β - 1 + α * ∑ ℓ : Fin r, σ ℓ)).1
  have hq_int : Integrable (fun t : Fin r → ℝ ↦ ‖foxHIntegrand an ap bq cn cp dm dq
      (fun ℓ ↦ (w ℓ : ℂ)) (fun ℓ ↦ (σ ℓ : ℂ) + (t ℓ : ℂ) * I)‖) volume :=
    (integrable_foxHIntegrand_of_decayMargin an ap bq cn cp dm dq hsep hdec hw).norm
  refine (hp_int.smul_prod hq_int).mono' hF_meas ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioc 0 u))
    (ν := volume)).ae (ae_restrict_mem measurableSet_Ioc)] with p hp
  dsimp only [Function.uncurry, smul_eq_mul]
  rw [foxHIntegrand_scale_rpow an ap bq cn cp dm dq hp.1 hw, norm_mul,
    norm_cpow_eq_rpow_re_of_pos hp.1,
    show ((β : ℂ) + (α : ℂ) * ∑ ℓ : Fin r, ((σ ℓ : ℂ) + (p.2 ℓ : ℂ) * I) - 1).re =
      β - 1 + α * ∑ ℓ : Fin r, σ ℓ by simp [Complex.mul_re, Complex.re_sum]; ring]

/-- Power-weighted interval integration of `PaperLib.Complex.multivariateFoxHLine` from `0` to `u`
(`0 < u`) for `0 < α`, `0 < β + α * ∑ ℓ, σ ℓ`, and `∀ ℓ, 0 < w ℓ`. -/
theorem intervalIntegral_zero_rpow_mul_multivariateFoxHLine {r : ℕ}
    (an ap bq : List (ℂ × (Fin r → ℝ))) (cn cp dm dq : Fin r → List (ℂ × ℝ))
    {u α β : ℝ} {σ w : Fin r → ℝ}
    (hu : 0 < u) (hα : 0 < α) (hsep : FoxHSeparates an cn dm σ)
    (hdec : ∀ ℓ : Fin r, 0 < foxHDecayMargin ap bq cn cp dm dq ℓ)
    (hβ : 0 < β + α * ∑ ℓ : Fin r, σ ℓ) (hw : ∀ ℓ : Fin r, 0 < w ℓ) :
    (∫ d in (0 : ℝ)..u,
      ((d ^ (β - 1) : ℝ) : ℂ) *
        multivariateFoxHLine an ap bq cn cp dm dq σ (fun ℓ ↦ ((w ℓ * d ^ α : ℝ) : ℂ))) =
      (α : ℂ)⁻¹ * (((u ^ β : ℝ) : ℂ) *
        multivariateFoxHLine
          ((1 - ((β / α : ℝ) : ℂ), fun _ ↦ 1) :: an) ap
          (((-((β / α : ℝ) : ℂ)), fun _ ↦ 1) :: bq) cn cp dm dq σ
          (fun ℓ ↦ ((w ℓ * u ^ α : ℝ) : ℂ))) := by
  let F : ℝ → (Fin r → ℝ) → ℂ := fun d t ↦ ((d ^ (β - 1) : ℝ) : ℂ) *
    foxHIntegrand an ap bq cn cp dm dq (fun ℓ ↦ ((w ℓ * d ^ α : ℝ) : ℂ))
      (fun ℓ ↦ (σ ℓ : ℂ) + (t ℓ : ℂ) * I)
  have hpull : (∫ d in (0 : ℝ)..u, ((d ^ (β - 1) : ℝ) : ℂ) *
        multivariateFoxHLine an ap bq cn cp dm dq σ (fun ℓ ↦ ((w ℓ * d ^ α : ℝ) : ℂ))) =
      ((2 * Real.pi : ℂ) ^ r)⁻¹ * ∫ d in (0 : ℝ)..u, ∫ t : Fin r → ℝ, F d t := by
    rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr_ae
      (.of_forall fun d _ ↦ by dsimp only [F]; rw [multivariateFoxHLine_def, mul_left_comm,
        ← integral_const_mul])
  rw [hpull, MeasureTheory.intervalIntegral_integral_swap
      (integrable_rpow_mul_foxHIntegrand_Ioc an ap bq cn cp dm dq hu hsep hdec hβ hw),
    multivariateFoxHLine_def, mul_left_comm ((u ^ β : ℝ) : ℂ) ((2 * Real.pi : ℂ) ^ r)⁻¹,
    mul_left_comm (α : ℂ)⁻¹ ((2 * Real.pi : ℂ) ^ r)⁻¹]
  congr 1; rw [← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_); dsimp only [F]
  let ζ : Fin r → ℂ := fun ℓ ↦ (σ ℓ : ℂ) + (t ℓ : ℂ) * I
  let S : ℂ := ∑ ℓ : Fin r, ζ ℓ
  let q : ℂ := (β : ℂ) + (α : ℂ) * S - 1
  have hq_re : -1 < q.re := by
    have hS : S.re = ∑ ℓ : Fin r, σ ℓ := by simp [S, ζ, Complex.re_sum]
    simp only [q, sub_re, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, one_re, hS]
    linarith
  have hq1_ne : q + 1 ≠ 0 := fun h ↦ by
    have hre : 0 < (q + 1).re := by linarith [show (q + 1).re = q.re + 1 by simp]
    rw [h, zero_re] at hre; exact lt_irrefl 0 hre
  have hd_congr : (∫ d in (0 : ℝ)..u, ((d ^ (β - 1) : ℝ) : ℂ) *
      foxHIntegrand an ap bq cn cp dm dq (fun ℓ ↦ ((w ℓ * d ^ α : ℝ) : ℂ)) ζ) =
      (∫ d in (0 : ℝ)..u, (d : ℂ) ^ q) *
        foxHIntegrand an ap bq cn cp dm dq (fun ℓ ↦ (w ℓ : ℂ)) ζ := by
    rw [← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le hu.le,
      intervalIntegral.integral_of_le hu.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun d hd ↦
      foxHIntegrand_scale_rpow an ap bq cn cp dm dq hd.1 hw ζ
  rw [hd_congr, integral_cpow (Or.inl hq_re), ofReal_zero, zero_cpow hq1_ne, sub_zero,
    show q + 1 = (β : ℂ) + (α : ℂ) * S by dsimp only [q]; ring, div_eq_mul_inv]
  let an' := (1 - ((β / α : ℝ) : ℂ), fun _ : Fin r ↦ (1 : ℝ)) :: an
  let bq' := (-((β / α : ℝ) : ℂ), fun _ : Fin r ↦ (1 : ℝ)) :: bq
  have hcomb : ((β : ℂ) + (α : ℂ) * S)⁻¹ *
      foxHIntegrand an ap bq cn cp dm dq (fun ℓ ↦ (w ℓ : ℂ)) ζ =
      (α : ℂ)⁻¹ * foxHIntegrand an' ap bq' cn cp dm dq (fun ℓ ↦ (w ℓ : ℂ)) ζ := by
    rw [foxHIntegrand_def, foxHIntegrand_def, ← mul_assoc, foxHJointKernel_cons_rpow_ratio an ap bq
      hα (show 0 < β + α * ∑ ℓ : Fin r, (ζ ℓ).re by simpa [ζ] using hβ)]; ring
  have hscale_u := foxHIntegrand_scale_rpow an' ap bq' cn cp dm dq
    (α := α) (β := β + 1) hu hw ζ
  rw [show ((β + 1 : ℝ) : ℂ) + (α : ℂ) * S - 1 = (β : ℂ) + (α : ℂ) * S by push_cast; ring,
    show ((u ^ (β + 1 - 1) : ℝ) : ℂ) = ((u ^ β : ℝ) : ℂ) by ring_nf] at hscale_u
  rw [mul_assoc, hcomb, mul_left_comm, ← hscale_u]; ring

/-- Power-weighted interval integration of `PaperLib.Complex.multivariateFoxHLine` over `[r₀, r₂]`
(`0 < r₀ ≤ r₂`) for `0 < α`, `0 < β + α * ∑ ℓ, σ ℓ`, and `∀ ℓ, 0 < w ℓ`. -/
theorem intervalIntegral_rpow_mul_multivariateFoxHLine {r : ℕ}
    (an ap bq : List (ℂ × (Fin r → ℝ))) (cn cp dm dq : Fin r → List (ℂ × ℝ))
    {r₀ r₂ α β : ℝ} {σ w : Fin r → ℝ}
    (hr₀ : 0 < r₀) (hr₀₂ : r₀ ≤ r₂) (hα : 0 < α) (hsep : FoxHSeparates an cn dm σ)
    (hdec : ∀ ℓ : Fin r, 0 < foxHDecayMargin ap bq cn cp dm dq ℓ)
    (hβ : 0 < β + α * ∑ ℓ : Fin r, σ ℓ) (hw : ∀ ℓ : Fin r, 0 < w ℓ) :
    (∫ d in r₀..r₂,
      ((d ^ (β - 1) : ℝ) : ℂ) *
        multivariateFoxHLine an ap bq cn cp dm dq σ (fun ℓ ↦ ((w ℓ * d ^ α : ℝ) : ℂ))) =
      (α : ℂ)⁻¹ *
        (((r₂ ^ β : ℝ) : ℂ) *
          multivariateFoxHLine
            ((1 - ((β / α : ℝ) : ℂ), fun _ ↦ 1) :: an) ap
            (((-((β / α : ℝ) : ℂ)), fun _ ↦ 1) :: bq) cn cp dm dq σ
            (fun ℓ ↦ ((w ℓ * r₂ ^ α : ℝ) : ℂ)) -
        ((r₀ ^ β : ℝ) : ℂ) *
          multivariateFoxHLine
            ((1 - ((β / α : ℝ) : ℂ), fun _ ↦ 1) :: an) ap
            (((-((β / α : ℝ) : ℂ)), fun _ ↦ 1) :: bq) cn cp dm dq σ
            (fun ℓ ↦ ((w ℓ * r₀ ^ α : ℝ) : ℂ))) := by
  have hint_zero : ∀ u > 0, IntervalIntegrable (fun d : ℝ ↦ ((d ^ (β - 1) : ℝ) : ℂ) *
      multivariateFoxHLine an ap bq cn cp dm dq σ (fun ℓ ↦ ((w ℓ * d ^ α : ℝ) : ℂ))) volume 0 u :=
    fun u hu ↦ by
      have hleft := (integrable_rpow_mul_foxHIntegrand_Ioc an ap bq cn cp dm dq
        hu hsep hdec hβ hw).integral_prod_left.const_mul ((2 * Real.pi : ℂ) ^ r)⁻¹
      rw [uIoc_of_le hu.le] at hleft; rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le]
      exact hleft.congr (.of_forall fun d ↦ by
        dsimp only [Function.uncurry]; rw [multivariateFoxHLine_def]
        simp_rw [integral_const_mul]; ring)
  have hi₀ := hint_zero r₀ hr₀
  rw [mul_sub, ← intervalIntegral_zero_rpow_mul_multivariateFoxHLine an ap bq cn cp dm dq
      (hr₀.trans_le hr₀₂) hα hsep hdec hβ hw,
    ← intervalIntegral_zero_rpow_mul_multivariateFoxHLine an ap bq cn cp dm dq
      hr₀ hα hsep hdec hβ hw,
    ← intervalIntegral.integral_add_adjacent_intervals hi₀
      (hi₀.symm.trans (hint_zero r₂ (hr₀.trans_le hr₀₂)))]; ring

end IntervalIntegration

/-! ### 4. Damped Laplace Gamma, Concatenation, and Log-Plus-Power Integrals -/

section LaplaceAndConcatenation

private lemma integral_Ioi_cpow_mul_exp_neg_ofReal {e : ℝ} (he : 0 < e) {u : ℂ}
    (hu : 0 < u.re) :
    (∫ z in Ioi (0 : ℝ), (z : ℂ) ^ (u - 1) * Complex.exp (-(e : ℂ) * (z : ℂ))) =
      (e : ℂ) ^ (-u) * Gamma u := by
  have he_ne : (e : ℂ) ≠ 0 := ofReal_ne_zero.mpr he.ne'
  have hcongr : EqOn (fun z : ℝ ↦ (z : ℂ) ^ (u - 1) * Complex.exp (-(e : ℂ) * (z : ℂ)))
      (fun z : ℝ ↦ (e : ℂ) ^ (-(u - 1)) * (((e * z : ℝ) : ℂ) ^ (u - 1) *
        Complex.exp (-((e * z : ℝ) : ℂ)))) (Ioi 0) := fun z (hz : 0 < z) ↦ by
    dsimp only; rw [ofReal_mul, mul_cpow_ofReal_nonneg he.le hz.le, ← mul_assoc,
      ← mul_assoc ((e : ℂ) ^ (-(u - 1))), ← cpow_add _ _ he_ne, neg_add_cancel, cpow_zero,
      one_mul]; congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_comp_mul_left_Ioi (fun v : ℝ ↦ (v : ℂ) ^ (u - 1) * Complex.exp (-(v : ℂ))) 0 he,
    mul_zero, Complex.real_smul, Gamma_eq_integral hu, GammaIntegral,
    setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ by rw [← ofReal_neg, ← ofReal_exp,
      mul_comm]), ← mul_assoc, ofReal_inv, ← cpow_neg_one, ← cpow_add _ _ he_ne]; congr 2; ring

private lemma integrable_exp_neg_rpow_mul_foxHIntegrand_Ioi {r : ℕ}
    (an ap bq : List (ℂ × (Fin r → ℝ))) (cn cp dm dq : Fin r → List (ℂ × ℝ))
    {e a : ℝ} {σ c : Fin r → ℝ}
    (he : 0 < e) (ha : 0 < a + ∑ ℓ : Fin r, σ ℓ) (hc : ∀ ℓ : Fin r, 0 < c ℓ)
    (hsep : FoxHSeparates an cn dm σ)
    (hdec : ∀ ℓ : Fin r, 0 < foxHDecayMargin ap bq cn cp dm dq ℓ) :
    Integrable (Function.uncurry fun (z : ℝ) (t : Fin r → ℝ) ↦
        ((Real.exp (-e * z) * z ^ (a - 1) : ℝ) : ℂ) *
          foxHIntegrand an ap bq cn cp dm dq (fun ℓ ↦ ((c ℓ * z : ℝ) : ℂ))
            (fun ℓ ↦ (σ ℓ : ℂ) + (t ℓ : ℂ) * I)) ((volume.restrict (Ioi 0)).prod volume) := by
  have hF_meas : AEStronglyMeasurable (Function.uncurry fun (z : ℝ) (t : Fin r → ℝ) ↦
        ((Real.exp (-e * z) * z ^ (a - 1) : ℝ) : ℂ) *
          foxHIntegrand an ap bq cn cp dm dq (fun ℓ ↦ ((c ℓ * z : ℝ) : ℂ))
            (fun ℓ ↦ (σ ℓ : ℂ) + (t ℓ : ℂ) * I)) ((volume.restrict (Ioi 0)).prod volume) :=
    (aesm_mul_foxHIntegrand_Ioi_left an ap bq cn cp dm dq (α := 1)
      (g := fun z ↦ ((Real.exp (-e * z) * z ^ (a - 1) : ℝ) : ℂ)) Subset.rfl
      (continuous_ofReal.comp_continuousOn ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousOn.mul
        (continuousOn_id.rpow_const fun _ hz ↦ Or.inl (ne_of_gt (Set.mem_Ioi.mp hz)))))
      hsep hc).congr (.of_forall fun p ↦ by
        dsimp only [Function.uncurry]; simp only [Real.rpow_one])
  let s_eff : ℝ := a + ∑ ℓ : Fin r, σ ℓ
  have hp_int : Integrable (fun z : ℝ ↦ Real.exp (-e * z) * z ^ (s_eff - 1))
      (volume.restrict (Ioi 0)) := by
    refine IntegrableOn.congr_fun (((integrableOn_Ioi_comp_mul_left_iff
        (fun v : ℝ ↦ Real.exp (-v) * v ^ (s_eff - 1)) 0 he).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent (s := s_eff) ha)).const_mul
        (e ^ (-(s_eff - 1)))) (fun z (hz : 0 < z) ↦ ?_) measurableSet_Ioi
    rw [Real.mul_rpow he.le hz.le, mul_left_comm (e ^ (-(s_eff - 1))),
      ← mul_assoc (e ^ (-(s_eff - 1))), ← Real.rpow_add he, neg_add_cancel, Real.rpow_zero,
      one_mul, neg_mul]
  have hq_int : Integrable (fun t : Fin r → ℝ ↦ ‖foxHIntegrand an ap bq cn cp dm dq
      (fun ℓ ↦ (c ℓ : ℂ)) (fun ℓ ↦ (σ ℓ : ℂ) + (t ℓ : ℂ) * I)‖) volume :=
    (integrable_foxHIntegrand_of_decayMargin an ap bq cn cp dm dq hsep hdec hc).norm
  refine (hp_int.smul_prod hq_int).mono' hF_meas ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioi 0))
    (ν := volume)).ae (ae_restrict_mem measurableSet_Ioi)] with p (hz : 0 < p.1)
  dsimp only [Function.uncurry, smul_eq_mul]
  have hpow := foxHIntegrand_scale_rpow an ap bq cn cp dm dq (α := 1) (β := a) hz hc
    (fun ℓ ↦ (σ ℓ : ℂ) + (p.2 ℓ : ℂ) * I)
  simp only [Real.rpow_one, ofReal_one, one_mul] at hpow
  rw [ofReal_mul, mul_assoc, hpow, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, norm_cpow_eq_rpow_re_of_pos hz,
    show ((a : ℂ) + ∑ ℓ : Fin r, ((σ ℓ : ℂ) + (p.2 ℓ : ℂ) * I) - 1).re = s_eff - 1 by
      simp [s_eff, Complex.re_sum], mul_assoc]

/-- Damped Laplace Gamma integral of `PaperLib.Complex.multivariateFoxHLine` on `(0, ∞)`: for
`0 < e`, `0 < a + ∑ ℓ, σ ℓ`, `∀ ℓ, 0 < c ℓ`, `FoxHSeparates an cn dm σ`, and strictly positive decay
margins `foxHDecayMargin ap bq cn cp dm dq ℓ`,
`∫ z in Ioi 0, exp (-e * z) * z ^ (a - 1) * H[c₁ z, ..., c_r z]` equals `e ^ (-a)` times the
augmented multivariate Fox $H$-function at `(c₁ / e, ..., c_r / e)` with new joint numerator pair
`(1 - a, fun _ ↦ 1)` prepended to `an`. -/
theorem integral_Ioi_exp_neg_mul_rpow_mul_multivariateFoxHLine {r : ℕ}
    (an ap bq : List (ℂ × (Fin r → ℝ))) (cn cp dm dq : Fin r → List (ℂ × ℝ))
    {e a : ℝ} {σ c : Fin r → ℝ}
    (he : 0 < e) (ha : 0 < a + ∑ ℓ : Fin r, σ ℓ) (hc : ∀ ℓ : Fin r, 0 < c ℓ)
    (hsep : FoxHSeparates an cn dm σ)
    (hdec : ∀ ℓ : Fin r, 0 < foxHDecayMargin ap bq cn cp dm dq ℓ) :
    (∫ z in Ioi (0 : ℝ),
      ((Real.exp (-e * z) * z ^ (a - 1) : ℝ) : ℂ) *
        multivariateFoxHLine an ap bq cn cp dm dq σ (fun ℓ ↦ ((c ℓ * z : ℝ) : ℂ))) =
      ((e ^ (-a) : ℝ) : ℂ) *
        multivariateFoxHLine ((1 - (a : ℂ), fun _ ↦ 1) :: an) ap bq cn cp dm dq σ
          (fun ℓ ↦ ((c ℓ / e : ℝ) : ℂ)) := by
  let F : ℝ → (Fin r → ℝ) → ℂ := fun z t ↦ ((Real.exp (-e * z) * z ^ (a - 1) : ℝ) : ℂ) *
    foxHIntegrand an ap bq cn cp dm dq (fun ℓ ↦ ((c ℓ * z : ℝ) : ℂ))
      (fun ℓ ↦ (σ ℓ : ℂ) + (t ℓ : ℂ) * I)
  have hpull : (∫ z in Ioi (0 : ℝ), ((Real.exp (-e * z) * z ^ (a - 1) : ℝ) : ℂ) *
        multivariateFoxHLine an ap bq cn cp dm dq σ (fun ℓ ↦ ((c ℓ * z : ℝ) : ℂ))) =
      ((2 * Real.pi : ℂ) ^ r)⁻¹ * ∫ z in Ioi (0 : ℝ), ∫ t : Fin r → ℝ, F z t := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
      dsimp only [F]; rw [multivariateFoxHLine_def, mul_left_comm, ← integral_const_mul]
  rw [hpull, integral_integral_swap (integrable_exp_neg_rpow_mul_foxHIntegrand_Ioi
      an ap bq cn cp dm dq he ha hc hsep hdec), multivariateFoxHLine_def, mul_left_comm]
  congr 1; rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_); dsimp only [F]
  let ζ : Fin r → ℂ := fun ℓ ↦ (σ ℓ : ℂ) + (t ℓ : ℂ) * I
  let S : ℂ := ∑ ℓ : Fin r, ζ ℓ
  let u : ℂ := (a : ℂ) + S
  have hu_re : 0 < u.re := by simpa [u, S, ζ, Complex.re_sum] using ha
  have hz_congr : EqOn (fun z : ℝ ↦ ((Real.exp (-e * z) * z ^ (a - 1) : ℝ) : ℂ) *
      foxHIntegrand an ap bq cn cp dm dq (fun ℓ ↦ ((c ℓ * z : ℝ) : ℂ)) ζ)
      (fun z : ℝ ↦ ((z : ℂ) ^ (u - 1) * Complex.exp (-(e : ℂ) * (z : ℂ))) *
        foxHIntegrand an ap bq cn cp dm dq (fun ℓ ↦ (c ℓ : ℂ)) ζ) (Ioi 0) := fun z (hz : 0 < z) ↦ by
    dsimp only; have hpow := foxHIntegrand_scale_rpow an ap bq cn cp dm dq (α := 1) (β := a) hz hc ζ
    simp only [Real.rpow_one, ofReal_one, one_mul] at hpow
    rw [ofReal_mul, mul_assoc, hpow, ofReal_exp, ofReal_mul, ofReal_neg]; dsimp only [u, S]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hz_congr, integral_mul_const,
    integral_Ioi_cpow_mul_exp_neg_ofReal he hu_re]
  have he_pow : (e : ℂ) ^ (-u) = ((e ^ (-a) : ℝ) : ℂ) * (e : ℂ) ^ (-S) := by
    dsimp only [u]; rw [neg_add, cpow_add _ _ (ofReal_ne_zero.mpr he.ne'), ofReal_cpow he.le,
      ofReal_neg]
  have hdiv_prod : (e : ℂ) ^ (-S) *
      ∏ ℓ : Fin r, (foxHMarginalKernel (cn ℓ) (cp ℓ) (dm ℓ) (dq ℓ) (ζ ℓ) * (c ℓ : ℂ) ^ (ζ ℓ)) =
      ∏ ℓ : Fin r, (foxHMarginalKernel (cn ℓ) (cp ℓ) (dm ℓ) (dq ℓ) (ζ ℓ) *
        ((c ℓ / e : ℝ) : ℂ) ^ (ζ ℓ)) := by
    rw [show (e : ℂ) ^ (-S) = ∏ ℓ : Fin r, (e : ℂ) ^ (-ζ ℓ) by
        dsimp only [S]; rw [← Finset.sum_neg_distrib, TauCeti.cpow_sum (ofReal_ne_zero.mpr he.ne')],
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    rw [div_eq_mul_inv, ofReal_mul, mul_cpow_ofReal_nonneg (hc ℓ).le (inv_nonneg.mpr he.le),
      ofReal_inv, inv_cpow_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h
        (by rw [arg_ofReal_of_nonneg he.le]; exact Real.pi_ne_zero.symm), ← cpow_neg]; ring
  have hker_aug : Gamma u * foxHJointKernel an ap bq ζ =
      foxHJointKernel ((1 - (a : ℂ), fun _ ↦ 1) :: an) ap bq ζ := by
    rw [foxHJointKernel_cons_an]; congr 2; dsimp only [u, S]; simp only [ofReal_one, one_mul]; ring
  rw [he_pow, mul_assoc ((e ^ (-a) : ℝ) : ℂ), mul_assoc ((e ^ (-a) : ℝ) : ℂ),
    foxHIntegrand_def, foxHIntegrand_def]; congr 1
  rw [mul_comm ((e : ℂ) ^ (-S)) (Gamma u), mul_mul_mul_comm, hker_aug, hdiv_prod]

private lemma foxHJointKernel_cons_zero {r : ℕ} (an ap bq : List (ℂ × (Fin r → ℝ)))
    (s₀ : ℂ) (ζ : Fin r → ℂ) :
    foxHJointKernel (an.map fun p ↦ (p.1, Fin.cons 0 p.2))
      (ap.map fun p ↦ (p.1, Fin.cons 0 p.2))
      (bq.map fun p ↦ (p.1, Fin.cons 0 p.2)) (Fin.cons s₀ ζ) =
      foxHJointKernel an ap bq ζ := by
  rw [foxHJointKernel_def, foxHJointKernel_def]
  simp only [List.map_map, Function.comp_def, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    ofReal_zero, zero_mul, zero_add]

/-- Product concatenation of an `r`-variate `PaperLib.Complex.multivariateFoxHLine` and a
univariate `Complex.meijerGLine` into an `(r + 1)`-variate `PaperLib.Complex.multivariateFoxHLine`
via `Fin.cons` (placing `meijerGLine` at coordinate `0`). -/
theorem multivariateFoxHLine_mul_meijerGLine {r : ℕ}
    (an ap bq : List (ℂ × (Fin r → ℝ))) (cn cp dm dq : Fin r → List (ℂ × ℝ))
    (σ : Fin r → ℝ) (z : Fin r → ℂ)
    (an' ap' bm' bq' : List ℂ) (σ' : ℝ) (z' : ℂ) :
    multivariateFoxHLine an ap bq cn cp dm dq σ z * meijerGLine an' ap' bm' bq' σ' z' =
      multivariateFoxHLine
        (an.map fun p ↦ (p.1, Fin.cons 0 p.2))
        (ap.map fun p ↦ (p.1, Fin.cons 0 p.2))
        (bq.map fun p ↦ (p.1, Fin.cons 0 p.2))
        (Fin.cons (an'.map (·, 1)) cn) (Fin.cons (ap'.map (·, 1)) cp)
        (Fin.cons (bm'.map (·, 1)) dm) (Fin.cons (bq'.map (·, 1)) dq)
        (Fin.cons σ' σ) (Fin.cons z' z) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ) 0
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ) 0
  let an₀ : List (ℂ × (Fin (r + 1) → ℝ)) := an.map fun q ↦ (q.1, Fin.cons 0 q.2)
  let ap₀ : List (ℂ × (Fin (r + 1) → ℝ)) := ap.map fun q ↦ (q.1, Fin.cons 0 q.2)
  let bq₀ : List (ℂ × (Fin (r + 1) → ℝ)) := bq.map fun q ↦ (q.1, Fin.cons 0 q.2)
  rw [multivariateFoxHLine_def, multivariateFoxHLine_def, meijerGLine_def,
    ← hmp.symm.integral_comp']
  have hcongr : (fun p : ℝ × (Fin r → ℝ) ↦
      foxHIntegrand an₀ ap₀ bq₀ (Fin.cons (an'.map (·, 1)) cn) (Fin.cons (ap'.map (·, 1)) cp)
        (Fin.cons (bm'.map (·, 1)) dm) (Fin.cons (bq'.map (·, 1)) dq) (Fin.cons z' z)
        (fun ℓ : Fin (r + 1) ↦ ((Fin.cons σ' σ : Fin (r + 1) → ℝ) ℓ : ℂ) +
          (e.symm p ℓ : ℂ) * I)) =
      fun p : ℝ × (Fin r → ℝ) ↦
        meijerGIntegrand an' ap' bm' bq' z' ((σ' : ℂ) + (p.1 : ℂ) * I) *
          foxHIntegrand an ap bq cn cp dm dq z (fun ℓ ↦ (σ ℓ : ℂ) + (p.2 ℓ : ℂ) * I) := by
    ext ⟨u, t⟩
    rw [show (fun ℓ : Fin (r + 1) ↦ ((Fin.cons σ' σ : Fin (r + 1) → ℝ) ℓ : ℂ) +
        (e.symm (u, t) ℓ : ℂ) * I) =
        Fin.cons ((σ' : ℂ) + (u : ℂ) * I) (fun ℓ ↦ (σ ℓ : ℂ) + (t ℓ : ℂ) * I) by
        ext ℓ; induction ℓ using Fin.cases <;> simp [e],
      foxHIntegrand_def, foxHJointKernel_cons_zero, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [foxHMarginalKernel_map_one, ← meijerGIntegrand_def, foxHIntegrand_def]; ring
  rw [hcongr, Measure.volume_eq_prod, mul_mul_mul_comm, ← mul_inv, ← pow_succ,
    mul_comm (∫ t : Fin r → ℝ, _), ← integral_prod_mul]

private lemma foxHSeparates_cons_log_one_add {r : ℕ}
    (an : List (ℂ × (Fin r → ℝ))) (cn dm : Fin r → List (ℂ × ℝ))
    {σ : Fin r → ℝ} {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : σ₀ < 1)
    (hsep : FoxHSeparates an cn dm σ) :
    FoxHSeparates (an.map fun p ↦ (p.1, Fin.cons 0 p.2))
      (Fin.cons [(1, 1), (1, 1)] cn) (Fin.cons [(1, 1)] dm) (Fin.cons σ₀ σ) := by
  rw [foxHSeparates_iff] at hsep ⊢
  refine ⟨fun p hp ↦ ?_, fun ℓ p hp ↦ ?_, fun ℓ q hq ↦ ?_⟩
  · obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp; simpa [Fin.sum_univ_succ] using hsep.1 p₀ hp₀
  · refine Fin.cases (fun hp ↦ ?_) (fun j hp ↦ hsep.2.1 j p (by simpa using hp)) ℓ hp
    simp only [Fin.cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simpa using hσ₀
  · refine Fin.cases (fun hq ↦ ?_) (fun j hq ↦ hsep.2.2 j q (by simpa using hq)) ℓ hq
    simp only [Fin.cons_zero, List.mem_singleton] at hq; subst hq; simpa using hσ₁

private lemma foxHDecayMargin_cons_log_one_add {r : ℕ}
    (ap bq : List (ℂ × (Fin r → ℝ))) (cn cp dm dq : Fin r → List (ℂ × ℝ))
    (hdec : ∀ ℓ : Fin r, 0 < foxHDecayMargin ap bq cn cp dm dq ℓ) :
    ∀ ℓ : Fin (r + 1), 0 < foxHDecayMargin
      (ap.map fun p ↦ (p.1, Fin.cons 0 p.2)) (bq.map fun p ↦ (p.1, Fin.cons 0 p.2))
      (Fin.cons [(1, 1), (1, 1)] cn) (Fin.cons [] cp)
      (Fin.cons [(1, 1)] dm) (Fin.cons [(0, 1)] dq) ℓ := fun ℓ ↦ by
  rw [foxHDecayMargin_def]
  refine Fin.cases ?_ (fun j ↦ by
    have hj := hdec j; rw [foxHDecayMargin_def] at hj; simpa [Function.comp_def] using hj) ℓ
  have hz : ∀ l : List (ℂ × (Fin r → ℝ)), ((l.map fun p ↦ (p.1,
      (Fin.cons (0 : ℝ) p.2 : Fin (r + 1) → ℝ))).map fun q ↦ |q.2 0|).sum = 0 := fun l ↦ by
    induction l with | nil => simp | cons _ _ ih => simpa using ih
  rw [hz ap, hz bq]; norm_num

/-- Damped Laplace log-plus-power integral of `PaperLib.Complex.multivariateFoxHLine`: for `0 < e`,
`0 < σ₀ < 1`, `0 < a + σ₀ + ∑ ℓ, σ ℓ`, `∀ ℓ, 0 < c ℓ`, `FoxHSeparates an cn dm σ`, and strictly
positive decay margins,
`∫ z in Ioi 0, exp (-e * z) * z ^ (a - 1) * log (1 + z) * H[c₁ z, ..., c_r z]` equals `e ^ (-a)`
times the concatenated `(r + 1)`-variate `multivariateFoxHLine` at `(1 / e, c₁ / e, ..., c_r / e)`.
-/
theorem integral_Ioi_exp_neg_mul_rpow_mul_log_one_add_mul_multivariateFoxHLine {r : ℕ}
    (an ap bq : List (ℂ × (Fin r → ℝ))) (cn cp dm dq : Fin r → List (ℂ × ℝ))
    {e a σ₀ : ℝ} {σ c : Fin r → ℝ}
    (he : 0 < e) (hσ₀ : 0 < σ₀) (hσ₁ : σ₀ < 1)
    (ha : 0 < a + σ₀ + ∑ ℓ : Fin r, σ ℓ) (hc : ∀ ℓ : Fin r, 0 < c ℓ)
    (hsep : FoxHSeparates an cn dm σ)
    (hdec : ∀ ℓ : Fin r, 0 < foxHDecayMargin ap bq cn cp dm dq ℓ) :
    (∫ z in Ioi (0 : ℝ),
      ((Real.exp (-e * z) * z ^ (a - 1) * Real.log (1 + z) : ℝ) : ℂ) *
        multivariateFoxHLine an ap bq cn cp dm dq σ (fun ℓ ↦ ((c ℓ * z : ℝ) : ℂ))) =
      ((e ^ (-a) : ℝ) : ℂ) *
        multivariateFoxHLine
          ((1 - (a : ℂ), fun _ : Fin (r + 1) ↦ 1) ::
            an.map fun p ↦ (p.1, Fin.cons 0 p.2))
          (ap.map fun p ↦ (p.1, Fin.cons 0 p.2))
          (bq.map fun p ↦ (p.1, Fin.cons 0 p.2))
          (Fin.cons [(1, 1), (1, 1)] cn) (Fin.cons [] cp)
          (Fin.cons [(1, 1)] dm) (Fin.cons [(0, 1)] dq)
          (Fin.cons σ₀ σ)
          (fun ℓ : Fin (r + 1) ↦ (((Fin.cons (1 : ℝ) c : Fin (r + 1) → ℝ) ℓ / e : ℝ) : ℂ)) := by
  let an₀ : List (ℂ × (Fin (r + 1) → ℝ)) := an.map fun p ↦ (p.1, Fin.cons 0 p.2)
  let ap₀ : List (ℂ × (Fin (r + 1) → ℝ)) := ap.map fun p ↦ (p.1, Fin.cons 0 p.2)
  let bq₀ : List (ℂ × (Fin (r + 1) → ℝ)) := bq.map fun p ↦ (p.1, Fin.cons 0 p.2)
  have hcongr : EqOn
      (fun z : ℝ ↦ ((Real.exp (-e * z) * z ^ (a - 1) * Real.log (1 + z) : ℝ) : ℂ) *
        multivariateFoxHLine an ap bq cn cp dm dq σ (fun ℓ ↦ ((c ℓ * z : ℝ) : ℂ)))
      (fun z : ℝ ↦ ((Real.exp (-e * z) * z ^ (a - 1) : ℝ) : ℂ) *
        multivariateFoxHLine an₀ ap₀ bq₀ (Fin.cons [(1, 1), (1, 1)] cn) (Fin.cons [] cp)
          (Fin.cons [(1, 1)] dm) (Fin.cons [(0, 1)] dq) (Fin.cons σ₀ σ)
          (fun ℓ : Fin (r + 1) ↦ (((Fin.cons (1 : ℝ) c : Fin (r + 1) → ℝ) ℓ * z : ℝ) : ℂ)))
      (Ioi 0) := fun z (hz : 0 < z) ↦ by
    dsimp only; rw [ofReal_mul, mul_assoc, mul_comm (Real.log (1 + z) : ℂ),
      ← meijerGLine_log_one_add hσ₀ hσ₁ hz,
      multivariateFoxHLine_mul_meijerGLine an ap bq cn cp dm dq σ
        (fun ℓ ↦ ((c ℓ * z : ℝ) : ℂ)) [1, 1] [] [1] [0] σ₀ (z : ℂ),
      show Fin.cons (z : ℂ) (fun ℓ ↦ ((c ℓ * z : ℝ) : ℂ)) = fun ℓ : Fin (r + 1) ↦
        (((Fin.cons (1 : ℝ) c : Fin (r + 1) → ℝ) ℓ * z : ℝ) : ℂ) by
        ext ℓ; induction ℓ using Fin.cases <;> simp]; rfl
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  exact integral_Ioi_exp_neg_mul_rpow_mul_multivariateFoxHLine an₀ ap₀ bq₀
    (Fin.cons [(1, 1), (1, 1)] cn) (Fin.cons [] cp) (Fin.cons [(1, 1)] dm)
    (Fin.cons [(0, 1)] dq) (c := Fin.cons (1 : ℝ) c) he
    (by simpa [Fin.sum_univ_succ, add_assoc] using ha) (Fin.cases zero_lt_one hc)
    (foxHSeparates_cons_log_one_add an cn dm hσ₀ hσ₁ hsep)
    (foxHDecayMargin_cons_log_one_add ap bq cn cp dm dq hdec)

end LaplaceAndConcatenation

end PaperLib.Complex

namespace PaperLib.MeasureTheory

/-! ### 5. Laplace Uniqueness on `[0, ∞)` via Weierstrass Approximation -/

section LaplaceUniqueness

private lemma integrableOn_exp_neg_mul_Ioi {f : ℝ → ℝ} {C M v : ℝ}
    (hf_cont : ContinuousOn f (Ici 0))
    (hf_bd : ∀ x ∈ Ici (0 : ℝ), ‖f x‖ ≤ C * Real.exp (M * x)) (hv : M < v) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-v * x) * f x) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (a := -(v - M)) (by linarith) 0).const_mul |C|).mono'
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hf_cont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_mul_of_nonneg_left ((hf_bd x hx.le).trans (mul_le_mul_of_nonneg_right
    (le_abs_self C) (Real.exp_pos _).le)) (Real.exp_pos _).le).trans_eq (by
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)

private lemma continuousOn_laplace_pullback {h : ℝ → ℝ} {K M u₀ : ℝ}
    (hh_cont : ContinuousOn h (Ici 0))
    (hh_bd : ∀ x ∈ Ici (0 : ℝ), |h x| ≤ K * Real.exp (M * x)) (hu₀ : M < u₀) :
    ContinuousOn (fun t : ℝ ↦ if 0 < t then t ^ (u₀ + 1) * h (-Real.log t) else 0)
      (Icc 0 1) := by
  let φ : ℝ → ℝ := fun t ↦ if 0 < t then t ^ (u₀ + 1) * h (-Real.log t) else 0
  intro t ht; change ContinuousWithinAt φ (Icc 0 1) t
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [ContinuousWithinAt, show φ 0 = 0 by simp [φ] ]
    have hpos : 0 < u₀ + 1 - M := by linarith
    refine squeeze_zero_norm' (a := fun s : ℝ ↦ K * s ^ (u₀ + 1 - M)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [Real.norm_eq_abs]; rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simp [φ, Real.zero_rpow hpos.ne']
      · dsimp only [φ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs_pos h, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg hs_pos.le _)]
        refine (mul_le_mul_of_nonneg_left (hh_bd _ (neg_nonneg.mpr (Real.log_nonpos hs_pos.le
          hs.2))) (Real.rpow_nonneg hs_pos.le _)).trans_eq ?_
        rw [show M * (-Real.log s) = Real.log s * (-M) by ring, ← Real.rpow_def_of_pos hs_pos,
          mul_left_comm, ← Real.rpow_add hs_pos, sub_eq_add_neg]
    · have hc : ContinuousAt (fun s : ℝ ↦ K * s ^ (u₀ + 1 - M)) 0 :=
        continuousAt_const.mul (Real.continuousAt_rpow_const 0 (u₀ + 1 - M) (Or.inr hpos.le))
      simpa [ContinuousWithinAt, Real.zero_rpow hpos.ne'] using hc.continuousWithinAt (s := Icc 0 1)
  · have hev : φ =ᶠ[𝓝[Icc (0 : ℝ) 1] t] fun s : ℝ ↦ s ^ (u₀ + 1) * h (-Real.log s) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht_pos)] with s hs
      dsimp only [φ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Ioi.mp hs) h]
    have h2 : ContinuousWithinAt (fun s : ℝ ↦ h (-Real.log s)) (Icc (0 : ℝ) 1) t :=
      (hh_cont (-Real.log t) (neg_nonneg.mpr (Real.log_nonpos ht_pos.le ht.2))).comp
        (f := fun s : ℝ ↦ -Real.log s)
        (Real.continuousAt_log ht_pos.ne').neg.continuousWithinAt fun s hs ↦ by
          rcases eq_or_lt_of_le hs.1 with rfl | hs₀
          · simp
          · exact neg_nonneg.mpr (Real.log_nonpos hs₀.le hs.2)
    exact ((Real.continuousAt_rpow_const t (u₀ + 1)
        (Or.inl ht_pos.ne')).continuousWithinAt.mul h2).congr_of_eventuallyEq hev
      (by dsimp only [φ, Pi.mul_apply]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht_pos h])

private lemma eqOn_Icc_zero_of_integral_Icc_pow_mul_eq_zero {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Icc 0 1))
    (hmom : ∀ m : ℕ, (∫ t in Icc (0 : ℝ) 1, t ^ m * φ t) = 0) :
    EqOn φ 0 (Icc 0 1) := by
  have hpoly : ∀ P : Polynomial ℝ, (∫ t in Icc (0 : ℝ) 1, P.eval t * φ t) = 0 := fun P ↦ by
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      simp_rw [Polynomial.eval_add, add_mul]
      have hi := integral_add
        ((p.continuous.continuousOn.mul hφ_cont).integrableOn_Icc (μ := volume))
        ((q.continuous.continuousOn.mul hφ_cont).integrableOn_Icc (μ := volume))
      dsimp only [Pi.add_apply, Pi.mul_apply] at hi; rw [hi, hp, hq, add_zero]
    | monomial n a =>
      simp_rw [Polynomial.eval_monomial, mul_assoc]; rw [integral_const_mul, hmom n, mul_zero]
  have hsq_le : ∀ ε > 0, (∫ t in Icc (0 : ℝ) 1, (φ t) ^ 2) ≤ ε := fun ε hε ↦ by
    let M : ℝ := ∫ t in Icc (0 : ℝ) 1, |φ t|
    have hM_nn : 0 ≤ M := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _
    let δ : ℝ := ε / (M + 1)
    obtain ⟨P, hP⟩ :=
      exists_polynomial_near_of_continuousOn 0 1 φ hφ_cont δ (div_pos hε (by linarith))
    have hi := integral_sub ((hφ_cont.pow 2).integrableOn_Icc (μ := volume))
      ((P.continuous.continuousOn.mul hφ_cont).integrableOn_Icc (μ := volume))
    dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply] at hi
    rw [show (∫ t in Icc (0 : ℝ) 1, (φ t) ^ 2) =
        ∫ t in Icc (0 : ℝ) 1, (φ t - P.eval t) * φ t by
      rw [show (fun t : ℝ ↦ (φ t - P.eval t) * φ t) = fun t : ℝ ↦ (φ t) ^ 2 - P.eval t * φ t by
        ext t; ring, hi, hpoly P, sub_zero] ]
    calc (∫ t in Icc (0 : ℝ) 1, (φ t - P.eval t) * φ t)
        ≤ ∫ t in Icc (0 : ℝ) 1, δ * |φ t| :=
          setIntegral_mono_on ((hφ_cont.sub P.continuous.continuousOn).mul hφ_cont).integrableOn_Icc
            (hφ_cont.abs.integrableOn_Icc.const_mul δ) measurableSet_Icc fun t ht ↦
              ((le_abs_self _).trans_eq (abs_mul _ _)).trans (mul_le_mul_of_nonneg_right
                (by rw [abs_sub_comm]; exact (hP t ht).le) (abs_nonneg _))
      _ = δ * M := integral_const_mul _ _
      _ ≤ ε := by dsimp only [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  have hsq_zero : (∫ t in Icc (0 : ℝ) 1, (φ t) ^ 2) = 0 := le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ by simpa using hsq_le ε hε)
    (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
  exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one
    (((setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun t ↦ sq_nonneg (φ t))
      (hφ_cont.pow 2).integrableOn_Icc).mp hsq_zero).mono fun _ ht ↦ sq_eq_zero_iff.mp ht)
    hφ_cont continuousOn_const

/-- **Laplace uniqueness on `[0, ∞)`**: if `f, g : ℝ → ℝ` are continuous on `Ici 0`, satisfy
`‖f x‖ ≤ C * Real.exp (M * x)` and `‖g x‖ ≤ C * Real.exp (M * x)` on `Ici 0`, and their damped
integrals at `u₀ + n` (`n : ℕ`) agree for some `u₀ > M`, then `f` and `g` agree everywhere on
`Ici 0`. -/
theorem eqOn_Ici_of_integral_exp_neg_mul_eq {f g : ℝ → ℝ} {C M u₀ : ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hg_cont : ContinuousOn g (Ici 0))
    (hf_bd : ∀ x ∈ Ici (0 : ℝ), ‖f x‖ ≤ C * Real.exp (M * x))
    (hg_bd : ∀ x ∈ Ici (0 : ℝ), ‖g x‖ ≤ C * Real.exp (M * x))
    (hu₀ : M < u₀)
    (heq : ∀ n : ℕ,
      (∫ x in Ioi (0 : ℝ), Real.exp (-(u₀ + (n : ℝ)) * x) * f x) =
        ∫ x in Ioi (0 : ℝ), Real.exp (-(u₀ + (n : ℝ)) * x) * g x) :
    EqOn f g (Ici 0) := by
  let h : ℝ → ℝ := fun x ↦ f x - g x
  have hh_cont : ContinuousOn h (Ici 0) := hf_cont.sub hg_cont
  have hh_bd : ∀ x ∈ Ici (0 : ℝ), |h x| ≤ (2 * |C|) * Real.exp (M * x) := fun x hx ↦ by
    have hf1 := (hf_bd x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    have hg1 := (hg_bd x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    rw [Real.norm_eq_abs] at hf1 hg1; exact (abs_sub _ _).trans (by linarith)
  have hzero_int : ∀ n : ℕ, (∫ x in Ioi (0 : ℝ), Real.exp (-(u₀ + (n : ℝ)) * x) * h x) = 0 :=
    fun n ↦ by
      have hv : M < u₀ + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [show (fun x : ℝ ↦ Real.exp (-(u₀ + (n : ℝ)) * x) * h x) =
          fun x : ℝ ↦ Real.exp (-(u₀ + (n : ℝ)) * x) * f x -
            Real.exp (-(u₀ + (n : ℝ)) * x) * g x by ext x; dsimp only [h]; ring,
        integral_sub (integrableOn_exp_neg_mul_Ioi hf_cont hf_bd hv)
          (integrableOn_exp_neg_mul_Ioi hg_cont hg_bd hv), heq n, sub_self]
  let φ : ℝ → ℝ := fun t ↦ if 0 < t then t ^ (u₀ + 1) * h (-Real.log t) else 0
  have hφ_zero : EqOn φ 0 (Icc 0 1) := by
    refine eqOn_Icc_zero_of_integral_Icc_pow_mul_eq_zero
      (continuousOn_laplace_pullback hh_cont hh_bd hu₀) fun m ↦ ?_
    have himg : (-Real.log) '' Ioo (0 : ℝ) 1 = Ioi 0 := by
      ext x; simp only [mem_image, mem_Ioo, mem_Ioi]
      exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ neg_pos.mpr (Real.log_neg ht.1 ht.2), fun hx ↦
        ⟨Real.exp (-x), ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)⟩, by simp⟩⟩
    have hinj : InjOn (-Real.log) (Ioo (0 : ℝ) 1) := fun t₁ ht₁ t₂ ht₂ h_eq ↦
      Real.log_injOn_pos ht₁.1 ht₂.1 (neg_inj.mp h_eq)
    have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t ht ↦ ((Real.hasDerivAt_log ht.1.ne').neg).hasDerivWithinAt) hinj
      (fun x : ℝ ↦ Real.exp (-(u₀ + ((m + 2 : ℕ) : ℝ)) * x) * h x)
    rw [himg, hzero_int (m + 2)] at hjac
    have hcongr_Ioo : Set.EqOn
        (fun t : ℝ ↦ |-t⁻¹| • (Real.exp (-(u₀ + ((m + 2 : ℕ) : ℝ)) * ((-Real.log) t)) *
          h ((-Real.log) t))) (fun t : ℝ ↦ t ^ m * φ t) (Ioo 0 1) := fun t ht ↦ by
      have ht0 : 0 < t := ht.1; dsimp only [φ]; simp only [ht0, ↓reduceIte, Pi.neg_apply]
      rw [abs_neg, abs_of_pos (inv_pos.mpr ht0), smul_eq_mul,
        show -(u₀ + ((m + 2 : ℕ) : ℝ)) * (-Real.log t) =
          Real.log t * (u₀ + 1 + 1 + (m : ℝ)) by push_cast; ring,
        ← Real.rpow_def_of_pos ht0, Real.rpow_add ht0, Real.rpow_add ht0, Real.rpow_one,
        Real.rpow_natCast, show t⁻¹ * (t ^ (u₀ + 1) * t * t ^ m * h (-Real.log t)) =
          (t⁻¹ * t) * (t ^ m * (t ^ (u₀ + 1) * h (-Real.log t))) by ring,
        inv_mul_cancel₀ ht0.ne', one_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr_Ioo, setIntegral_congr_set Ioo_ae_eq_Icc]
      at hjac; exact hjac.symm
  have hh_Ioi : EqOn h 0 (Ioi 0) := fun x (hx : 0 < x) ↦ by
    let t : ℝ := Real.exp (-x); have ht_pos : 0 < t := Real.exp_pos _
    have h0 := hφ_zero ⟨ht_pos.le, Real.exp_le_one_iff.mpr (by linarith)⟩
    dsimp only [φ] at h0; simp only [ht_pos, ↓reduceIte] at h0
    rw [show -Real.log t = x by simp [t], Pi.zero_apply, mul_eq_zero] at h0
    exact h0.resolve_left (Real.rpow_pos_of_pos ht_pos _).ne'
  intro x hx; rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact sub_eq_zero.mp (tendsto_nhds_unique
      ((hh_cont 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
      (tendsto_const_nhds.congr'
        (Eventually.mono self_mem_nhdsWithin fun _ hy ↦ (hh_Ioi hy).symm)))
  · exact sub_eq_zero.mp (hh_Ioi hx_pos)

/-- Laplace uniqueness on `[0, ∞)` when the damped integrals agree for all integer shifts
`u₀ + n` with `N₀ ≤ n` and `M < u₀ + N₀`. -/
theorem eqOn_Ici_of_integral_exp_neg_mul_eq_of_ge {f g : ℝ → ℝ} {C M u₀ : ℝ} (N₀ : ℕ)
    (hf_cont : ContinuousOn f (Ici 0)) (hg_cont : ContinuousOn g (Ici 0))
    (hf_bd : ∀ x ∈ Ici (0 : ℝ), ‖f x‖ ≤ C * Real.exp (M * x))
    (hg_bd : ∀ x ∈ Ici (0 : ℝ), ‖g x‖ ≤ C * Real.exp (M * x))
    (hu₀ : M < u₀ + (N₀ : ℝ))
    (heq : ∀ n : ℕ, N₀ ≤ n →
      (∫ x in Ioi (0 : ℝ), Real.exp (-(u₀ + (n : ℝ)) * x) * f x) =
        ∫ x in Ioi (0 : ℝ), Real.exp (-(u₀ + (n : ℝ)) * x) * g x) :
    EqOn f g (Ici 0) :=
  eqOn_Ici_of_integral_exp_neg_mul_eq hf_cont hg_cont hf_bd hg_bd hu₀ fun n ↦ by
    simpa [Nat.cast_add, add_assoc] using heq (N₀ + n) (Nat.le_add_right N₀ n)

/-- Laplace uniqueness on `[0, ∞)` when the damped integrals agree for all real `u > u₀`
(with `M ≤ u₀`). -/
theorem eqOn_Ici_of_integral_exp_neg_mul_eq_of_gt {f g : ℝ → ℝ} {C M u₀ : ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hg_cont : ContinuousOn g (Ici 0))
    (hf_bd : ∀ x ∈ Ici (0 : ℝ), ‖f x‖ ≤ C * Real.exp (M * x))
    (hg_bd : ∀ x ∈ Ici (0 : ℝ), ‖g x‖ ≤ C * Real.exp (M * x))
    (hu₀ : M ≤ u₀)
    (heq : ∀ u : ℝ, u₀ < u →
      (∫ x in Ioi (0 : ℝ), Real.exp (-u * x) * f x) =
        ∫ x in Ioi (0 : ℝ), Real.exp (-u * x) * g x) :
    EqOn f g (Ici 0) :=
  eqOn_Ici_of_integral_exp_neg_mul_eq hf_cont hg_cont hf_bd hg_bd (by linarith : M < u₀ + 1)
    fun n ↦ heq (u₀ + 1 + (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])

end LaplaceUniqueness

end PaperLib.MeasureTheory

/-! ### 6. Benchmark Evaluations and Sharpness Witnesses -/

section Witnesses

namespace PaperLib.Complex

/-- Benchmark evaluation of `Complex.meijerGLine_log_one_add` at `x = 1`, `σ = 1 / 2`:
`meijerGLine [1, 1] [] [1] [0] (1 / 2) 1 = (Real.log 2 : ℂ)` with strictly positive real part. -/
theorem meijerGLine_log_one_add_one :
    meijerGLine [1, 1] [] [1] [0] (1 / 2) 1 = (Real.log 2 : ℂ) ∧
      0 < (meijerGLine [1, 1] [] [1] [0] (1 / 2) 1).re := by
  have heq : meijerGLine [1, 1] [] [1] [0] (1 / 2) 1 = (Real.log 2 : ℂ) := by
    simpa [one_add_one_eq_two] using
      meijerGLine_log_one_add (σ := 1 / 2) (x := 1) (by norm_num) (by norm_num) one_pos
  exact ⟨heq, by rw [heq, ofReal_re]; exact Real.log_pos one_lt_two⟩

/-- Contour-strip sharpness witness for `Complex.meijerGLine_log_one_add`: on the pole line
`σ = 0`, the Mellin--Barnes integrand fails to be integrable on `ℝ` and the Bochner integral
evaluates to `0 ≠ (Real.log 2 : ℂ)`, showing `0 < σ` cannot be omitted. -/
theorem meijerGLine_log_one_add_boundary_pole :
    meijerGLine [1, 1] [] [1] [0] 0 1 = 0 ∧
      meijerGLine [1, 1] [] [1] [0] 0 1 ≠ (Real.log 2 : ℂ) := by
  have hzero : meijerGLine [1, 1] [] [1] [0] 0 1 = 0 := by
    rw [meijerGLine_def]
    have hnot : ¬ Integrable (fun t : ℝ ↦
        meijerGIntegrand [1, 1] [] [1] [0] 1 ((0 : ℝ) + (t : ℂ) * I)) := by
      intro hint
      have hdg : ∀ c : ℝ, Continuous fun t : ℝ ↦ ‖Gamma (1 + c * ((t : ℂ) * I))‖ := fun c ↦
        continuous_norm.comp <| continuous_iff_continuousAt.2 fun t ↦ (differentiableAt_Gamma _
          fun m hm ↦ by have hre := congrArg re hm; simp at hre
                        linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp (by fun_prop)
      obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 zero_le_one⟩
        ((hdg 1).mul (hdg (-1))).continuousOn
      let m₀ : ℝ := ‖Gamma (1 + 1 * ((t₀ : ℂ) * I))‖ * ‖Gamma (1 + (-1 : ℝ) * ((t₀ : ℂ) * I))‖
      have hm₀ : 0 < m₀ := mul_pos (norm_pos_iff.2 (Gamma_ne_zero_of_re_pos (by simp)))
        (norm_pos_iff.2 (Gamma_ne_zero_of_re_pos (by simp)))
      have hsc : IntegrableOn (fun t : ℝ ↦ m₀ * t⁻¹) (Ioo 0 1) := (hint.integrableOn).norm.mono'
        ((continuousOn_inv₀.mono fun _ ht ↦ ne_of_gt (Set.mem_Ioo.mp ht).1).const_mul m₀
          |>.aestronglyMeasurable measurableSet_Ioo)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [Real.norm_of_nonneg (mul_nonneg hm₀.le (inv_nonneg.2 ht.1.le)),
            meijerGIntegrand_def, meijerGLineKernel_def]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            one_mul, ofReal_zero, zero_add, sub_self, sub_zero, one_cpow]
          have ht0 : (t : ℂ) * I ≠ 0 := by simp [ht.1.ne']
          have hG0 : Gamma ((t : ℂ) * I) ≠ 0 := Gamma_ne_zero fun m hm ↦ by
            have him := congrArg im hm; simp [ht.1.ne'] at him
          rw [show Gamma ((t : ℂ) * I) * Gamma ((t : ℂ) * I) * Gamma (1 - (t : ℂ) * I) /
              Gamma (1 + (t : ℂ) * I) =
              (Gamma (1 + (t : ℂ) * I) * Gamma (1 - (t : ℂ) * I)) / ((t : ℂ) * I) ^ 2 by
            rw [add_comm (1 : ℂ) ((t : ℂ) * I), Gamma_add_one _ ht0]; field_simp [ht0, hG0],
            norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ht.1.le, Complex.norm_I, mul_one]
          have hm_le : m₀ ≤ ‖Gamma (1 + (t : ℂ) * I)‖ * ‖Gamma (1 - (t : ℂ) * I)‖ := by
            simpa [m₀, hdg, one_mul, ← sub_eq_add_neg] using ht₀ ⟨ht.1.le, ht.2.le⟩
          exact (mul_le_mul_of_nonneg_right hm_le (inv_nonneg.2 ht.1.le)).trans
            ((mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos ht.1)
              (by nlinarith [ht.1, ht.2]))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (div_eq_mul_inv _ _).symm))
      have hinv : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioo 0 1) :=
        IntegrableOn.congr_fun (hsc.const_mul m₀⁻¹) (fun t _ ↦ by
          rw [← mul_assoc, inv_mul_cancel₀ hm₀.ne', one_mul, ← Real.rpow_neg_one])
          measurableSet_Ioo
      exact (by rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]; norm_num :
        ¬ IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioo 0 1)) hinv
    rw [integral_undef hnot, mul_zero]
  refine ⟨hzero, fun h ↦ ?_⟩
  have hre := congrArg re h; rw [hzero, zero_re, ofReal_re] at hre
  linarith [Real.log_pos one_lt_two]

-- Positive benchmark witness for
-- `PaperLib.Complex.integral_Ioi_exp_neg_mul_rpow_mul_multivariateFoxHLine`: specializing to
-- `r = 1`, `an = ap = bq = []`, `cn = cp = dq = ![]`, `dm = ![[(0, 1)]]`, `σ = ![-1 / 2]`,
-- `e = 1`, `a = 1`, and `c = ![1]` evaluates the augmented `1`-variate `multivariateFoxHLine` on
-- the right-hand side to `(1 / 2 : ℂ)` with strictly positive real part.
private example :
    multivariateFoxHLine (r := 1) [(0, fun _ ↦ 1)] [] []
        (fun _ ↦ []) (fun _ ↦ []) (fun _ ↦ [(0, 1)]) (fun _ ↦ [])
        (fun _ ↦ (-1 / 2 : ℝ)) (fun _ ↦ 1) = (1 / 2 : ℂ) ∧
      0 < (multivariateFoxHLine (r := 1) [(0, fun _ ↦ 1)] [] []
        (fun _ ↦ []) (fun _ ↦ []) (fun _ ↦ [(0, 1)]) (fun _ ↦ [])
        (fun _ ↦ (-1 / 2 : ℝ)) (fun _ ↦ 1)).re := by
  have hsep : FoxHSeparates (r := 1) [] (fun _ ↦ []) (fun _ ↦ [(0, 1)])
      (fun _ ↦ (-1 / 2 : ℝ)) :=
    (foxHSeparates_iff _ _ _ _).mpr ⟨by simp, by simp, fun _ q hq ↦ by
      rcases List.mem_singleton.mp hq with rfl; norm_num⟩
  have hdec : ∀ ℓ : Fin 1, 0 < foxHDecayMargin (r := 1) [] [] (fun _ ↦ []) (fun _ ↦ [])
      (fun _ ↦ [(0, 1)]) (fun _ ↦ []) ℓ := fun _ ↦ by rw [foxHDecayMargin_def]; norm_num
  have hint := integral_Ioi_exp_neg_mul_rpow_mul_multivariateFoxHLine
    (r := 1) [] [] [] (fun _ ↦ []) (fun _ ↦ []) (fun _ ↦ [(0, 1)]) (fun _ ↦ [])
    (e := 1) (a := 1) (σ := fun _ ↦ -1 / 2) (c := fun _ ↦ 1)
    one_pos (by norm_num) (fun _ ↦ one_pos) hsep hdec
  have hcongr : EqOn
      (fun z : ℝ ↦ ((Real.exp (-1 * z) * z ^ (1 - 1 : ℝ) : ℝ) : ℂ) *
        multivariateFoxHLine (r := 1) [] [] [] (fun _ ↦ []) (fun _ ↦ [])
          (fun _ ↦ [(0, 1)]) (fun _ ↦ []) (fun _ ↦ (-1 / 2 : ℝ)) (fun _ ↦ ((1 * z : ℝ) : ℂ)))
      (fun z : ℝ ↦ Complex.exp (-(2 : ℂ) * (z : ℂ))) (Ioi 0) := fun z (hz : 0 < z) ↦ by
    dsimp only
    have hm1 : multivariateFoxHLine (r := 1) [] [] [] (fun _ ↦ []) (fun _ ↦ [])
        (fun _ ↦ [(0, 1)]) (fun _ ↦ []) (fun _ ↦ (-1 / 2 : ℝ)) (fun _ ↦ ((1 * z : ℝ) : ℂ)) =
        (Real.exp (-z) : ℂ) := by
      have hm_eq := meijerGLine_eq_multivariateFoxHLine [] [] [0] [] (-1 / 2) ((1 * z : ℝ) : ℂ)
      simp only [List.map_nil, List.map_cons] at hm_eq
      rw [← hm_eq, one_mul, meijerGLine_eq_meijerG]
      simp only [List.length_nil, List.length_singleton]
      rw [show (Fin.addCases (m := 0) (n := 0) (fun i ↦ ([] : List ℂ)[i])
            (fun j ↦ ([] : List ℂ)[j])) = ![] from funext fun i ↦ Fin.elim0 i,
        show (Fin.addCases (m := 1) (n := 0) (fun i ↦ ([0] : List ℂ)[i])
            (fun j ↦ ([] : List ℂ)[j])) = ![0] from by ext i; fin_cases i; rfl,
        meijerG_zero_one_one_zero (x := z) (c := -1 / 2) hz (by norm_num)]
    rw [hm1, sub_self, Real.rpow_zero, mul_one, neg_one_mul, ← ofReal_mul, ← Real.exp_add,
      ofReal_exp]; congr 1; push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_exp_mul_complex_Ioi (by norm_num : (-(2 : ℂ)).re < 0) 0] at hint
  have hval : multivariateFoxHLine (r := 1) [(0, fun _ ↦ 1)] [] [] (fun _ ↦ [])
      (fun _ ↦ []) (fun _ ↦ [(0, 1)]) (fun _ ↦ []) (fun _ ↦ (-1 / 2 : ℝ)) (fun _ ↦ 1) =
      (1 / 2 : ℂ) := by simpa [sub_self (1 : ℂ)] using hint.symm
  exact ⟨hval, by rw [hval]; norm_num⟩

end PaperLib.Complex

namespace PaperLib.MeasureTheory

/-- Sharpness witness for `PaperLib.MeasureTheory.eqOn_Ici_of_integral_exp_neg_mul_eq`:
continuity on `Ici 0` cannot be omitted, as `Set.indicator {(0 : ℝ)} 1` and `0` satisfy the
exponential growth bound and have identical Laplace integrals on `Ioi 0`, yet disagree at `0`. -/
theorem not_eqOn_Ici_indicator_zero :
    (∀ u : ℝ,
      (∫ x in Ioi (0 : ℝ), Real.exp (-u * x) * Set.indicator {(0 : ℝ)} (fun _ ↦ (1 : ℝ)) x) =
        ∫ x in Ioi (0 : ℝ), Real.exp (-u * x) * 0) ∧
      (∀ x ∈ Ici (0 : ℝ),
        ‖Set.indicator {(0 : ℝ)} (fun _ ↦ (1 : ℝ)) x‖ ≤ 1 * Real.exp (0 * x)) ∧
      ¬ EqOn (Set.indicator {(0 : ℝ)} (fun _ ↦ (1 : ℝ))) 0 (Ici (0 : ℝ)) := by
  refine ⟨fun u ↦ setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by simp [hx.ne'],
    fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx], fun heq ↦ by
      have h0 := heq Set.self_mem_Ici; simp at h0⟩

end PaperLib.MeasureTheory

end Witnesses

end
