module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Jacobi Weighted Poincaré Inequality

This module establishes an elementary, (under standard Lean axioms) weighted Poincaré inequality for
the
one-dimensional Jacobi Sturm–Liouville weight `w_{a,b}(t) = t ^ (a - 1) * (1 - t) ^ (b - 1)` on
`(0, 1)` for `1 < a` and `1 < b`. Using a weighted Hardy inequality on `(0, 1/2]` and `[1/2, 1)`
together with boundary-vanishing integration by parts, it produces an explicit positive constant
`TauCeti.jacobiPoincareConst a b > 0` without compact-operator or Fredholm theory.

## Main declarations

* `TauCeti.jacobiWeight`, `TauCeti.jacobiWeight_def`, `TauCeti.jacobiWeight_pos`:
  the Beta/Jacobi weight `t ^ (a - 1) * (1 - t) ^ (b - 1)` on `(0, 1)`.
* `TauCeti.jacobiPoincareConst`, `TauCeti.jacobiPoincareConst_pos`, `TauCeti.jacobi_poincare`:
  explicit first-eigenvalue weighted Jacobi Poincaré inequality for `1 < a`, `1 < b`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology

namespace TauCeti

/-! ### 1. Jacobi weights and elementary integral Cauchy–Schwarz -/

section JacobiHelpers

/-- The one-dimensional Jacobi weight `w_{a,b}(t) = t ^ (a - 1) * (1 - t) ^ (b - 1)`. -/
def jacobiWeight (a b t : ℝ) : ℝ := t ^ (a - 1) * (1 - t) ^ (b - 1)

/-- Definitional unfolding of `jacobiWeight`. -/
theorem jacobiWeight_def (a b t : ℝ) :
    jacobiWeight a b t = t ^ (a - 1) * (1 - t) ^ (b - 1) := rfl

/-- Symmetry `jacobiWeight a b (1 - t) = jacobiWeight b a t`. -/
@[simp] theorem jacobiWeight_one_sub (a b t : ℝ) :
    jacobiWeight a b (1 - t) = jacobiWeight b a t := by
  simp [jacobiWeight_def, mul_comm]

/-- Strict positivity of `jacobiWeight a b t` on `(0, 1)`. -/
theorem jacobiWeight_pos (a b : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < jacobiWeight a b t :=
  mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)

/-- Nonnegativity of `jacobiWeight a b t` on `(0, 1)`. -/
theorem jacobiWeight_nonneg (a b : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 ≤ jacobiWeight a b t := (jacobiWeight_pos a b ht).le

/-- Continuity of `jacobiWeight a b` on `(0, 1)`. -/
theorem continuousOn_jacobiWeight (a b : ℝ) : ContinuousOn (jacobiWeight a b) (Ioo 0 1) :=
  (continuousOn_id.rpow_const fun (_ : ℝ) (ht : _ ∈ Ioo (0 : ℝ) 1) ↦ Or.inl ht.1.ne').mul
    ((continuousOn_const.sub continuousOn_id).rpow_const fun (_ : ℝ) (ht : _ ∈ Ioo (0 : ℝ) 1) ↦
      Or.inl (sub_pos.mpr ht.2).ne')

/-- Derivative of `t ↦ jacobiWeight (a + 1) (b + 1) t = t ^ a * (1 - t) ^ b` on `(0, 1)`. -/
theorem hasDerivAt_jacobiWeight_shifted (a b : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ jacobiWeight (a + 1) (b + 1) s)
      ((a - (a + b) * t) * jacobiWeight a b t) t := by
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ a) (a * t ^ (a - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ b) (-(b * (1 - t) ^ (b - 1))) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hcomp := (Real.hasDerivAt_rpow_const (p := b) (x := 1 - t) (Or.inl ht1.ne')).comp t hsub
    exact hcomp.congr_deriv (by ring)
  have heq : (fun s : ℝ ↦ jacobiWeight (a + 1) (b + 1) s) = fun s : ℝ ↦ s ^ a * (1 - s) ^ b := by
    funext s; simp [jacobiWeight_def]
  rw [heq]
  refine (h1.mul h2).congr_deriv ?_
  have hta : t ^ a = t * t ^ (a - 1) := by
    rw [mul_comm, ← Real.rpow_add_one ht0.ne']; congr 1; ring
  have htb : (1 - t) ^ b = (1 - t) * (1 - t) ^ (b - 1) := by
    rw [mul_comm, ← Real.rpow_add_one ht1.ne']; congr 1; ring
  rw [jacobiWeight_def, hta, htb]; ring

/-- Relation `jacobiWeight (a + 1) (b + 1) t = t * (1 - t) * jacobiWeight a b t` on `(0, 1)`. -/
theorem jacobiWeight_add_one (a b : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    jacobiWeight (a + 1) (b + 1) t = t * (1 - t) * jacobiWeight a b t := by
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  rw [jacobiWeight_def, jacobiWeight_def, add_sub_cancel_right, add_sub_cancel_right]
  have h1 : t ^ a = t * t ^ (a - 1) := by
    rw [mul_comm, ← Real.rpow_add_one ht0.ne']; congr 1; ring
  have h2 : (1 - t) ^ b = (1 - t) * (1 - t) ^ (b - 1) := by
    rw [mul_comm, ← Real.rpow_add_one ht1.ne']; congr 1; ring
  rw [h1, h2]; ring

/-- Elementary integral Cauchy–Schwarz inequality on a set `s` for real-valued functions:
`(∫ x in s, f x * g x) ^ 2 ≤ (∫ x in s, f x ^ 2) * (∫ x in s, g x ^ 2)`. -/
private lemma sq_setIntegral_mul_le {s : Set ℝ} {f g : ℝ → ℝ}
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) s) (hg2 : IntegrableOn (fun x ↦ g x ^ 2) s)
    (hfg : IntegrableOn (fun x ↦ f x * g x) s) :
    (∫ x in s, f x * g x) ^ 2 ≤ (∫ x in s, f x ^ 2) * (∫ x in s, g x ^ 2) := by
  have hquad : ∀ t : ℝ, 0 ≤ (∫ x in s, f x ^ 2) * t ^ 2 +
      2 * (∫ x in s, f x * g x) * t + ∫ x in s, g x ^ 2 := fun t ↦ by
    have hnn : 0 ≤ ∫ x in s, (t * f x + g x) ^ 2 :=
      setIntegral_nonneg_of_ae (ae_of_all _ fun x ↦ sq_nonneg _)
    have hcalc : ∫ x in s, (t * f x + g x) ^ 2 =
        t ^ 2 * (∫ x in s, f x ^ 2) + 2 * t * (∫ x in s, f x * g x) + ∫ x in s, g x ^ 2 := by
      have hexp : ∀ x, (t * f x + g x) ^ 2 =
          (t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) + g x ^ 2 := fun x ↦ by ring
      have h1 := integral_add (μ := volume.restrict s)
        ((hf2.const_mul (t ^ 2)).add (hfg.const_mul (2 * t))) hg2
      have h2 := integral_add (μ := volume.restrict s)
        (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t))
      simp only [Pi.add_apply] at h1 h2
      simp_rw [hexp]
      rw [h1, h2, integral_const_mul, integral_const_mul]
    linarith
  set A := ∫ x in s, f x ^ 2
  set B := ∫ x in s, f x * g x
  set C := ∫ x in s, g x ^ 2
  have hA : 0 ≤ A := setIntegral_nonneg_of_ae (ae_of_all _ fun x ↦ sq_nonneg _)
  have hC : 0 ≤ C := setIntegral_nonneg_of_ae (ae_of_all _ fun x ↦ sq_nonneg _)
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * B * t + C := fun t ↦ by
      have := hquad t; rw [← hA0, zero_mul, zero_add] at this; exact this
    have hB0 : B = 0 := by
      by_contra hB
      have := hlin (-(C + 1) / (2 * B))
      have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hB
      have hcalc : 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by field_simp; ring
      linarith
    rw [hB0, ← hA0]; norm_num
  · have := hquad (-B / A)
    have hcalc : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [hcalc, div_nonneg_iff] at this
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

/-- Weighted Cauchy–Schwarz on `s`: for `w ≥ 0` on `s`,
`(∫ x in s, w x * f x * g x) ^ 2 ≤ (∫ x in s, w x * f x ^ 2) * (∫ x in s, w x * g x ^ 2)`. -/
theorem sq_setIntegral_weighted_le {s : Set ℝ} (hs : MeasurableSet s) {w f g : ℝ → ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x)
    (hf2 : IntegrableOn (fun x ↦ w x * f x ^ 2) s)
    (hg2 : IntegrableOn (fun x ↦ w x * g x ^ 2) s)
    (hfg : IntegrableOn (fun x ↦ w x * f x * g x) s) :
    (∫ x in s, w x * f x * g x) ^ 2 ≤
      (∫ x in s, w x * f x ^ 2) * (∫ x in s, w x * g x ^ 2) := by
  let F : ℝ → ℝ := fun x ↦ Real.sqrt (w x) * f x
  let G : ℝ → ℝ := fun x ↦ Real.sqrt (w x) * g x
  have hF2 : EqOn (fun x ↦ F x ^ 2) (fun x ↦ w x * f x ^ 2) s := fun x hx ↦ by
    dsimp [F]; rw [mul_pow, Real.sq_sqrt (hw x hx)]
  have hG2 : EqOn (fun x ↦ G x ^ 2) (fun x ↦ w x * g x ^ 2) s := fun x hx ↦ by
    dsimp [G]; rw [mul_pow, Real.sq_sqrt (hw x hx)]
  have hFG : EqOn (fun x ↦ F x * G x) (fun x ↦ w x * f x * g x) s := fun x hx ↦ by
    dsimp [F, G]
    calc Real.sqrt (w x) * f x * (Real.sqrt (w x) * g x)
        = (Real.sqrt (w x) * Real.sqrt (w x)) * f x * g x := by ring
      _ = w x * f x * g x := by rw [Real.mul_self_sqrt (hw x hx)]
  rw [← setIntegral_congr_fun hs hFG, ← setIntegral_congr_fun hs hF2,
    ← setIntegral_congr_fun hs hG2]
  exact sq_setIntegral_mul_le (hf2.congr_fun hF2.symm hs) (hg2.congr_fun hG2.symm hs)
    (hfg.congr_fun hFG.symm hs)

/-- Change of variable `t ↦ 1 - t` preserves `IntegrableOn` on `Ioo c d` ↔ `Ioo (1 - d) (1 - c)`. -/
theorem integrableOn_comp_one_sub_Ioo {f : ℝ → ℝ} {c d : ℝ} :
    IntegrableOn (fun t ↦ f (1 - t)) (Ioo c d) ↔ IntegrableOn f (Ioo (1 - d) (1 - c)) := by
  have him : (fun t : ℝ ↦ 1 - t) '' Ioo c d = Ioo (1 - d) (1 - c) := by
    ext y; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩; constructor <;> linarith
    · intro ⟨hy1, hy2⟩; exact ⟨1 - y, ⟨by linarith, by linarith⟩, by ring⟩
  have hinj : InjOn (fun t : ℝ ↦ 1 - t) (Ioo c d) := fun _ _ _ _ h ↦ by linarith
  have hderiv : ∀ t ∈ Ioo c d, HasDerivWithinAt (fun s : ℝ ↦ 1 - s) (-1) (Ioo c d) t :=
    fun t _ ↦ by simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).hasDerivWithinAt
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul (f := fun t : ℝ ↦ 1 - t)
    (f' := fun _ ↦ (-1 : ℝ)) (g := f) measurableSet_Ioo hderiv hinj
  rw [him] at h
  simpa using h.symm

/-- Change of variable `t ↦ 1 - t` for `setIntegral` on `Ioo c d`. -/
theorem setIntegral_comp_one_sub_Ioo (f : ℝ → ℝ) (c d : ℝ) :
    ∫ t in Ioo c d, f (1 - t) = ∫ u in Ioo (1 - d) (1 - c), f u := by
  have him : (fun t : ℝ ↦ 1 - t) '' Ioo c d = Ioo (1 - d) (1 - c) := by
    ext y; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩; constructor <;> linarith
    · intro ⟨hy1, hy2⟩; exact ⟨1 - y, ⟨by linarith, by linarith⟩, by ring⟩
  have hinj : InjOn (fun t : ℝ ↦ 1 - t) (Ioo c d) := fun _ _ _ _ h ↦ by linarith
  have hderiv : ∀ t ∈ Ioo c d, HasDerivWithinAt (fun s : ℝ ↦ 1 - s) (-1) (Ioo c d) t :=
    fun t _ ↦ by simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).hasDerivWithinAt
  have h := integral_image_eq_integral_abs_deriv_smul (f := fun t : ℝ ↦ 1 - t)
    (f' := fun _ ↦ (-1 : ℝ)) measurableSet_Ioo hderiv hinj f
  rw [him] at h
  simpa using h.symm

/-- Splitting an integral over `Ioo 0 1` at `1 / 2`. -/
private lemma setIntegral_Ioo_zero_one_split {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 1)) :
    ∫ t in Ioo (0 : ℝ) 1, f t =
      (∫ t in Ioo (0 : ℝ) (1 / 2), f t) + ∫ t in Ioo (1 / 2 : ℝ) 1, f t := by
  have h1 : Ioo (0 : ℝ) 1 = Ioo 0 (1 / 2) ∪ Ico (1 / 2) 1 :=
    (Ioo_union_Ico_eq_Ioo (by norm_num) (by norm_num)).symm
  have hdisj : Disjoint (Ioo (0 : ℝ) (1 / 2)) (Ico (1 / 2) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
  rw [h1, setIntegral_union hdisj measurableSet_Ico
    (hf.mono_set (Ioo_subset_Ioo_right (by norm_num)))
    (hf.mono_set (fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩)),
    integral_Ico_eq_integral_Ioo]

/-- Integrability of `jacobiWeight a b` on `(0, 1)` when `0 < a` and `0 < b`. -/
theorem integrableOn_jacobiWeight {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (jacobiWeight a b) (Ioo 0 1) := by
  have hhalf : ∀ {α β : ℝ}, 0 < α → 0 < β → IntegrableOn (jacobiWeight α β) (Ioo 0 (1 / 2)) :=
    fun {α β} hα _ ↦ by
      have hpow : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1)) (Ioo 0 (1 / 2)) := by
        rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
        exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).1
      set C : ℝ := max 1 ((1 / 2 : ℝ) ^ (β - 1))
      have hmeas : AEStronglyMeasurable (jacobiWeight α β) (volume.restrict (Ioo 0 (1 / 2))) :=
        ((continuousOn_jacobiWeight α β).mono
          (Ioo_subset_Ioo_right (by norm_num))).aestronglyMeasurable measurableSet_Ioo
      refine (hpow.const_mul C).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht0 : 0 < t := ht.1
      have h1t_lo : (1 / 2 : ℝ) ≤ 1 - t := by linarith [ht.2]
      have h1t_hi : 1 - t ≤ 1 := by linarith [ht.1]
      have hbd : (1 - t) ^ (β - 1) ≤ C := by
        rcases le_total 0 (β - 1) with hβ1 | hβ1
        · exact (Real.rpow_le_one (by linarith) h1t_hi hβ1).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) h1t_lo hβ1).trans (le_max_right _ _)
      rw [Real.norm_of_nonneg (jacobiWeight_nonneg α β ⟨ht0, by linarith [ht.2]⟩), jacobiWeight_def]
      calc t ^ (α - 1) * (1 - t) ^ (β - 1) ≤ t ^ (α - 1) * C :=
            mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg ht0.le _)
        _ = C * t ^ (α - 1) := mul_comm _ _
  have hleft : IntegrableOn (jacobiWeight a b) (Ioo 0 (1 / 2)) := hhalf ha hb
  have hright : IntegrableOn (jacobiWeight a b) (Ioo (1 / 2) 1) := by
    have h1 : IntegrableOn (fun t ↦ jacobiWeight b a (1 - t)) (Ioo (1 / 2) 1) := by
      rw [integrableOn_comp_one_sub_Ioo]
      convert hhalf hb ha using 1; norm_num
    exact h1.congr_fun (fun t _ ↦ by simp) measurableSet_Ioo
  have hIco : IntegrableOn (jacobiWeight a b) (Ico (1 / 2) 1) :=
    (integrableOn_Ico_iff_integrableOn_Ioo).mpr hright
  have hun : Ioo (0 : ℝ) 1 = Ioo 0 (1 / 2) ∪ Ico (1 / 2) 1 :=
    (Ioo_union_Ico_eq_Ioo (by norm_num) (by norm_num)).symm
  rw [hun]; exact hleft.union hIco

/-- Integrability of `w * |G|` on `(0, 1)` from `w ∈ L¹(0,1)` and `w * G² ∈ L¹(0,1)`. -/
theorem integrableOn_jacobiWeight_mul_abs {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {G : ℝ → ℝ} (hG_cont : ContinuousOn G (Ioo 0 1))
    (hG2 : IntegrableOn (fun t ↦ jacobiWeight a b t * G t ^ 2) (Ioo 0 1)) :
    IntegrableOn (fun t ↦ jacobiWeight a b t * |G t|) (Ioo 0 1) := by
  have hw := integrableOn_jacobiWeight ha hb
  refine (hw.add hG2).mono'
    (((continuousOn_jacobiWeight a b).mul hG_cont.abs).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hwt : 0 ≤ jacobiWeight a b t := jacobiWeight_nonneg a b ht
  rw [Real.norm_of_nonneg (mul_nonneg hwt (abs_nonneg _))]
  change jacobiWeight a b t * |G t| ≤ jacobiWeight a b t + jacobiWeight a b t * G t ^ 2
  have hsq : |G t| ≤ 1 + G t ^ 2 := by nlinarith [sq_nonneg (|G t| - 1), sq_abs (G t)]
  nlinarith

/-- Product `w * G` is integrable on `(0, 1)` whenever `w * G²` is integrable (`a, b > 0`). -/
theorem integrableOn_jacobiWeight_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {G : ℝ → ℝ} (hG_cont : ContinuousOn G (Ioo 0 1))
    (hG2 : IntegrableOn (fun t ↦ jacobiWeight a b t * G t ^ 2) (Ioo 0 1)) :
    IntegrableOn (fun t ↦ jacobiWeight a b t * G t) (Ioo 0 1) := by
  refine (integrableOn_jacobiWeight_mul_abs ha hb hG_cont hG2).mono'
    (((continuousOn_jacobiWeight a b).mul hG_cont).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (jacobiWeight_nonneg a b ht)]

end JacobiHelpers

/-! ### 2. Weighted Hardy inequality and first-eigenvalue Jacobi Poincaré inequality -/

section JacobiPoincare

/-- Pointwise left-tail Cauchy–Schwarz bound for the cumulative integral `K(t) = ∫_{(0,t)} w |G|`
on `(0, 1/2]`: `K(t)^2 ≤ (M_b / a) * t^a * ∫_{(0,t)} w G^2`. -/
theorem sq_cumul_le_of_mem_Ioc {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {G : ℝ → ℝ}
    (hG_cont : ContinuousOn G (Ioo 0 1))
    (hG2 : IntegrableOn (fun t ↦ jacobiWeight a b t * G t ^ 2) (Ioo 0 1))
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) :
    (∫ u in Ioo 0 t, jacobiWeight a b u * |G u|) ^ 2 ≤
      (max 1 ((1 / 2 : ℝ) ^ (b - 1)) / a) * t ^ a *
        ∫ u in Ioo 0 t, jacobiWeight a b u * G u ^ 2 := by
  set M_b : ℝ := max 1 ((1 / 2 : ℝ) ^ (b - 1))
  have ht_sub : Ioo (0 : ℝ) t ⊆ Ioo 0 1 := Ioo_subset_Ioo_right (by linarith [ht.2])
  have hw_t : IntegrableOn (jacobiWeight a b) (Ioo 0 t) :=
    (integrableOn_jacobiWeight ha hb).mono_set ht_sub
  have hG2_t : IntegrableOn (fun u ↦ jacobiWeight a b u * G u ^ 2) (Ioo 0 t) :=
    hG2.mono_set ht_sub
  have hint_abs := (integrableOn_jacobiWeight_mul_abs ha hb hG_cont hG2).mono_set ht_sub
  have hcs := sq_setIntegral_weighted_le measurableSet_Ioo (w := jacobiWeight a b)
    (f := fun _ ↦ (1 : ℝ)) (g := fun u ↦ |G u|)
    (fun u hu ↦ jacobiWeight_nonneg a b (ht_sub hu))
    (by simpa using hw_t) (by simpa [sq_abs] using hG2_t) (by simpa [mul_one] using hint_abs)
  simp only [mul_one, one_pow, sq_abs] at hcs
  have hMb_bd : ∀ u ∈ Ioo (0 : ℝ) t, (1 - u) ^ (b - 1) ≤ M_b := fun u hu ↦ by
    rcases le_total 0 (b - 1) with hb1 | hb1
    · exact (Real.rpow_le_one (by linarith [hu.2, ht.2]) (by linarith [hu.1]) hb1).trans
        (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hu.2, ht.2]) hb1).trans
        (le_max_right _ _)
  have hw_int_le : ∫ u in Ioo 0 t, jacobiWeight a b u ≤ (M_b / a) * t ^ a := by
    have hpow_int : ∫ u in Ioo 0 t, u ^ (a - 1) = t ^ a / a := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < a - 1)), sub_add_cancel,
        Real.zero_rpow ha.ne', sub_zero]
    have hpow_i : IntegrableOn (fun u : ℝ ↦ u ^ (a - 1)) (Ioo 0 t) := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1)).1
    calc ∫ u in Ioo 0 t, jacobiWeight a b u
        ≤ ∫ u in Ioo 0 t, M_b * u ^ (a - 1) :=
          setIntegral_mono_on hw_t (hpow_i.const_mul M_b) measurableSet_Ioo fun u hu ↦ by
            rw [jacobiWeight_def, mul_comm M_b]
            exact mul_le_mul_of_nonneg_left (hMb_bd u hu) (Real.rpow_nonneg hu.1.le _)
      _ = M_b * (t ^ a / a) := by rw [integral_const_mul, hpow_int]
      _ = (M_b / a) * t ^ a := by ring
  exact hcs.trans (mul_le_mul_of_nonneg_right hw_int_le
    (setIntegral_nonneg measurableSet_Ioo fun u hu ↦
      mul_nonneg (jacobiWeight_nonneg a b (ht_sub hu)) (sq_nonneg _)))

/-- Derivative of the left cumulative integral `t ↦ ∫_{(0,t)} f` for continuous `f ∈ L¹(0,1)`. -/
theorem hasDerivAt_setIntegral_Ioo_zero {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ioo 0 1)) (hf_int : IntegrableOn f (Ioo 0 1))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ ∫ u in Ioo 0 s, f u) (f t) t := by
  have hsplit : ∀ s ∈ Ioo (0 : ℝ) 1,
      (∫ u in Ioo 0 s, f u) = (∫ u in Ioo 0 (1 / 2), f u) + ∫ u in (1 / 2 : ℝ)..s, f u :=
    fun s hs ↦ by
      have h1 := hf_int.mono_set (Ioo_subset_Ioo_right (by norm_num : (1 / 2 : ℝ) ≤ 1))
      have h2 := hf_int.mono_set (Ioo_subset_Ioo_right hs.2.le)
      rcases le_total (1 / 2) s with hle | hle
      · rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
        have hun : Ioo (0 : ℝ) s = Ioo 0 (1 / 2) ∪ Ico (1 / 2) s :=
          (Ioo_union_Ico_eq_Ioo (by norm_num) hle).symm
        have hdisj : Disjoint (Ioo (0 : ℝ) (1 / 2)) (Ico (1 / 2) s) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
        rw [hun, setIntegral_union hdisj measurableSet_Ico h1
          (hf_int.mono_set fun x hx ↦ ⟨by linarith [hx.1], hx.2.trans hs.2⟩),
          integral_Ico_eq_integral_Ioo]
      · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hle,
          integral_Ioc_eq_integral_Ioo]
        have hun : Ioo (0 : ℝ) (1 / 2) = Ioo 0 s ∪ Ico s (1 / 2) :=
          (Ioo_union_Ico_eq_Ioo hs.1 hle).symm
        have hdisj : Disjoint (Ioo (0 : ℝ) s) (Ico s (1 / 2)) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
        rw [hun, setIntegral_union hdisj measurableSet_Ico h2
          (hf_int.mono_set fun x hx ↦ ⟨hs.1.trans_le hx.1, by linarith [hx.2]⟩),
          integral_Ico_eq_integral_Ioo]
        ring
  have hint_iv : IntervalIntegrable f volume (1 / 2) t := by
    rcases le_total (1 / 2) t with hle | hle
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mpr
        (hf_int.mono_set (Ioo_subset_Ioo (by norm_num) ht.2.le))
    · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mpr
        (hf_int.mono_set (Ioo_subset_Ioo ht.1.le (by norm_num)))).symm
  have hcont_at : ContinuousAt f t := hf_cont.continuousAt (isOpen_Ioo.mem_nhds ht)
  have hmeas : StronglyMeasurableAtFilter f (𝓝 t) volume :=
    ⟨Ioo 0 1, isOpen_Ioo.mem_nhds ht, hf_cont.aestronglyMeasurable measurableSet_Ioo⟩
  have hftc : HasDerivAt (fun s ↦ (∫ u in Ioo 0 (1 / 2), f u) + ∫ u in (1 / 2 : ℝ)..s, f u)
      (f t) t := by
    simpa using (intervalIntegral.integral_hasDerivAt_right hint_iv hmeas hcont_at).const_add
      (∫ u in Ioo 0 (1 / 2), f u)
  exact hftc.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hsplit)

/-- Left-half weighted Hardy inequality for `1 < a`, `0 < b`: for `K(t) = ∫_{(0,t)} w_{a,b} |G|`,
`K(t)^2 * t^(-a)` is integrable on `(0, 1/2)` and satisfies
`∫_{(0, 1/2)} K^2 t^(-a) ≤ (4 / (a - 1)^2) * max 1 ((1/2)^(b - 1)) * ∫_{(0, 1/2)} w_{a,b} G^2`. -/
private lemma hardy_left_half {a b : ℝ} (ha : 1 < a) (hb : 0 < b) {G : ℝ → ℝ}
    (hG_cont : ContinuousOn G (Ioo 0 1))
    (hG2 : IntegrableOn (fun t ↦ jacobiWeight a b t * G t ^ 2) (Ioo 0 1)) :
    let K : ℝ → ℝ := fun t ↦ ∫ u in Ioo 0 t, jacobiWeight a b u * |G u|
    IntegrableOn (fun t ↦ K t ^ 2 * t ^ (-a)) (Ioo 0 (1 / 2)) ∧
    ∫ t in Ioo (0 : ℝ) (1 / 2), K t ^ 2 * t ^ (-a) ≤
      (4 / (a - 1) ^ 2) * max 1 ((1 / 2 : ℝ) ^ (b - 1)) *
        ∫ t in Ioo (0 : ℝ) (1 / 2), jacobiWeight a b t * G t ^ 2 := by
  intro K
  have ha0 : 0 < a := zero_lt_one.trans ha
  have ha1 : 0 < a - 1 := sub_pos.mpr ha
  have hint_abs := integrableOn_jacobiWeight_mul_abs ha0 hb hG_cont hG2
  set M_b : ℝ := max 1 ((1 / 2 : ℝ) ^ (b - 1))
  have hMb_pos : 0 < M_b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMb_bd : ∀ u ∈ Ioo (0 : ℝ) (1 / 2), (1 - u) ^ (b - 1) ≤ M_b := fun u hu ↦ by
    rcases le_total 0 (b - 1) with hb1 | hb1
    · exact (Real.rpow_le_one (by linarith [hu.2]) (by linarith [hu.1]) hb1).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hu.2]) hb1).trans
        (le_max_right _ _)
  set E_L : ℝ := ∫ t in Ioo (0 : ℝ) (1 / 2), jacobiWeight a b t * G t ^ 2
  have hEL_nn : 0 ≤ E_L := setIntegral_nonneg measurableSet_Ioo fun u hu ↦
    mul_nonneg (jacobiWeight_nonneg a b ⟨hu.1, by linarith [hu.2]⟩) (sq_nonneg _)
  have hK_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt K (jacobiWeight a b t * |G t|) t := fun t ht ↦
    hasDerivAt_setIntegral_Ioo_zero ((continuousOn_jacobiWeight a b).mul hG_cont.abs) hint_abs ht
  have hK_cont : ContinuousOn K (Ioo 0 1) := fun t ht ↦
    (hK_deriv t ht).continuousAt.continuousWithinAt
  have hε_bound : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2),
      ∫ t in Ioo ε (1 / 2), K t ^ 2 * t ^ (-a) ≤
        (ε ^ (1 - a) / (a - 1)) * K ε ^ 2 +
          (2 / (a - 1)) * Real.sqrt (∫ t in Ioo ε (1 / 2), K t ^ 2 * t ^ (-a)) *
            Real.sqrt (M_b * E_L) := by
    intro ε hε
    have hε_le : ε ≤ 1 / 2 := hε.2.le
    have hIcc_sub : Icc ε (1 / 2) ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦
      ⟨hε.1.trans_le ht.1, ht.2.trans_lt (by norm_num)⟩
    have hderiv_phi : ∀ t ∈ Icc ε (1 / 2),
        HasDerivAt (fun s : ℝ ↦ -(s ^ (1 - a) / (a - 1)) * K s ^ 2)
          (K t ^ 2 * t ^ (-a) - (2 / (a - 1)) * t ^ (1 - a) * K t * (jacobiWeight a b t * |G t|))
          t := fun t ht ↦ by
      have ht0 : 0 < t := (hIcc_sub ht).1
      have h1 : HasDerivAt (fun s : ℝ ↦ -(s ^ (1 - a) / (a - 1))) (t ^ (-a)) t := by
        have hp : HasDerivAt (fun s : ℝ ↦ s ^ (1 - a)) ((1 - a) * t ^ ((1 - a) - 1)) t :=
          Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
        refine ((hp.div_const (a - 1)).neg).congr_deriv ?_
        rw [show (1 - a) - 1 = -a by ring]
        field_simp [ha1.ne']; ring
      have h2 : HasDerivAt (fun s : ℝ ↦ K s ^ 2) (2 * K t * (jacobiWeight a b t * |G t|)) t :=
        (((hK_deriv t (hIcc_sub ht)).mul (hK_deriv t (hIcc_sub ht))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ sq (K s))).congr_deriv (by ring)
      refine (h1.mul h2).congr_deriv ?_
      ring
    have hcont_t1 : ContinuousOn (fun t : ℝ ↦ K t ^ 2 * t ^ (-a)) (Icc ε (1 / 2)) :=
      ((hK_cont.mono hIcc_sub).pow 2).mul
        (continuousOn_id.rpow_const fun t ht ↦ Or.inl (hIcc_sub ht).1.ne')
    have hcont_t2 : ContinuousOn
        (fun t : ℝ ↦ (2 / (a - 1)) * t ^ (1 - a) * K t * (jacobiWeight a b t * |G t|))
        (Icc ε (1 / 2)) :=
      (((continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦
          Or.inl (hIcc_sub ht).1.ne')).mul (hK_cont.mono hIcc_sub)).mul
        (((continuousOn_jacobiWeight a b).mono hIcc_sub).mul (hG_cont.mono hIcc_sub).abs))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε_le
      (((continuousOn_id.rpow_const fun t ht ↦
        Or.inl (hIcc_sub ht).1.ne').div_const (a - 1)).neg.mul ((hK_cont.mono hIcc_sub).pow 2))
      (fun t ht ↦ hderiv_phi t ⟨ht.1.le, ht.2.le⟩)
      ((hcont_t1.sub hcont_t2).intervalIntegrable_of_Icc hε_le)
    rw [intervalIntegral.integral_sub (hcont_t1.intervalIntegrable_of_Icc hε_le)
      (hcont_t2.intervalIntegrable_of_Icc hε_le),
      intervalIntegral.integral_of_le hε_le, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hε_le, integral_Ioc_eq_integral_Ioo] at hftc
    simp only [Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, id_eq] at hftc
    have hbd_top : -((1 / 2 : ℝ) ^ (1 - a) / (a - 1)) * K (1 / 2) ^ 2 ≤ 0 := by
      have : 0 ≤ ((1 / 2 : ℝ) ^ (1 - a) / (a - 1)) * K (1 / 2) ^ 2 := by positivity
      linarith
    have hJ_le_R : ∫ t in Ioo ε (1 / 2), K t ^ 2 * t ^ (-a) ≤
        (ε ^ (1 - a) / (a - 1)) * K ε ^ 2 +
          (2 / (a - 1)) * ∫ t in Ioo ε (1 / 2),
            t ^ (1 - a) * K t * (jacobiWeight a b t * |G t|) := by
      have hpull : ∫ t in Ioo ε (1 / 2),
          (2 / (a - 1)) * t ^ (1 - a) * K t * (jacobiWeight a b t * |G t|) =
          (2 / (a - 1)) * ∫ t in Ioo ε (1 / 2),
            t ^ (1 - a) * K t * (jacobiWeight a b t * |G t|) := by
        rw [← integral_const_mul]; congr 1; funext t; ring
      linarith
    set f₁ : ℝ → ℝ := fun t ↦ K t * t ^ (-a / 2)
    set f₂ : ℝ → ℝ := fun t ↦ t ^ (1 - a / 2) * jacobiWeight a b t * |G t|
    have hIoo_sub : Ioo ε (1 / 2) ⊆ Icc ε (1 / 2) := Ioo_subset_Icc_self
    have hf1_sq : EqOn (fun t ↦ f₁ t ^ 2) (fun t ↦ K t ^ 2 * t ^ (-a)) (Ioo ε (1 / 2)) :=
      fun t ht ↦ by
        have ht0 : 0 < t := hε.1.trans ht.1
        dsimp [f₁]; rw [mul_pow, ← Real.rpow_natCast (t ^ (-a / 2)) 2, ← Real.rpow_mul ht0.le]
        congr 2; push_cast; ring
    have hprod : EqOn (fun t ↦ f₁ t * f₂ t)
        (fun t ↦ t ^ (1 - a) * K t * (jacobiWeight a b t * |G t|)) (Ioo ε (1 / 2)) :=
      fun t ht ↦ by
        have ht0 : 0 < t := hε.1.trans ht.1
        dsimp [f₁, f₂]
        have hpow : t ^ (-a / 2) * t ^ (1 - a / 2) = t ^ (1 - a) := by
          rw [← Real.rpow_add ht0]; congr 1; ring
        linear_combination K t * jacobiWeight a b t * |G t| * hpow
    have hf1_int : IntegrableOn (fun t ↦ f₁ t ^ 2) (Ioo ε (1 / 2)) :=
      ((hcont_t1.integrableOn_Icc).mono_set hIoo_sub).congr_fun hf1_sq.symm measurableSet_Ioo
    have hf2_cont : ContinuousOn (fun t ↦ f₂ t ^ 2) (Icc ε (1 / 2)) :=
      (((continuousOn_id.rpow_const fun t ht ↦ Or.inl (hIcc_sub ht).1.ne').mul
        ((continuousOn_jacobiWeight a b).mono hIcc_sub)).mul (hG_cont.mono hIcc_sub).abs).pow 2
    have hf2_int : IntegrableOn (fun t ↦ f₂ t ^ 2) (Ioo ε (1 / 2)) :=
      hf2_cont.integrableOn_Icc.mono_set hIoo_sub
    have hprod_int : IntegrableOn (fun t ↦ f₁ t * f₂ t) (Ioo ε (1 / 2)) := by
      have hcont_p : ContinuousOn (fun t ↦ t ^ (1 - a) * K t * (jacobiWeight a b t * |G t|))
          (Icc ε (1 / 2)) :=
        (((continuousOn_id.rpow_const fun t ht ↦ Or.inl (hIcc_sub ht).1.ne').mul
          (hK_cont.mono hIcc_sub)).mul
          (((continuousOn_jacobiWeight a b).mono hIcc_sub).mul (hG_cont.mono hIcc_sub).abs))
      exact (hcont_p.integrableOn_Icc.mono_set hIoo_sub).congr_fun hprod.symm measurableSet_Ioo
    have hcs := sq_setIntegral_mul_le hf1_int hf2_int hprod_int
    rw [setIntegral_congr_fun measurableSet_Ioo hprod,
      setIntegral_congr_fun measurableSet_Ioo hf1_sq] at hcs
    have hf2_le : ∫ t in Ioo ε (1 / 2), f₂ t ^ 2 ≤ M_b * E_L := by
      have hpt : ∀ t ∈ Ioo ε (1 / 2),
          f₂ t ^ 2 ≤ M_b * (jacobiWeight a b t * G t ^ 2) := fun t ht ↦ by
        have ht0 : 0 < t := hε.1.trans ht.1
        have ht1 : t < 1 / 2 := ht.2
        have hwt_pos : 0 ≤ jacobiWeight a b t := jacobiWeight_nonneg a b ⟨ht0, by linarith⟩
        dsimp [f₂]
        have hpow : (t ^ (1 - a / 2)) ^ 2 = t ^ (2 - a) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring
        have hw_sq : t ^ (2 - a) * jacobiWeight a b t ^ 2 =
            t * (1 - t) ^ (b - 1) * jacobiWeight a b t := by
          rw [jacobiWeight_def, mul_pow, ← Real.rpow_natCast (t ^ (a - 1)) 2,
            ← Real.rpow_mul ht0.le, ← Real.rpow_natCast ((1 - t) ^ (b - 1)) 2,
            ← Real.rpow_mul (by linarith : 0 ≤ 1 - t)]
          have ht_comb : t ^ (2 - a) * t ^ ((a - 1) * (2 : ℕ)) = t * t ^ (a - 1) := by
            rw [← Real.rpow_add ht0, mul_comm t, ← Real.rpow_add_one ht0.ne']
            congr 1; push_cast; ring
          have h1t_comb : (1 - t) ^ ((b - 1) * (2 : ℕ)) =
              (1 - t) ^ (b - 1) * (1 - t) ^ (b - 1) := by
            rw [← Real.rpow_add (by linarith : 0 < 1 - t)]; congr 1; push_cast; ring
          calc t ^ (2 - a) * (t ^ ((a - 1) * (2 : ℕ)) * (1 - t) ^ ((b - 1) * (2 : ℕ)))
              = (t ^ (2 - a) * t ^ ((a - 1) * (2 : ℕ))) * (1 - t) ^ ((b - 1) * (2 : ℕ)) := by ring
            _ = (t * t ^ (a - 1)) * ((1 - t) ^ (b - 1) * (1 - t) ^ (b - 1)) := by
                rw [ht_comb, h1t_comb]
            _ = t * (1 - t) ^ (b - 1) * (t ^ (a - 1) * (1 - t) ^ (b - 1)) := by ring
        have hcoeff : t * (1 - t) ^ (b - 1) ≤ M_b := by
          have h1 : t ≤ 1 := by linarith
          have h2 : (1 - t) ^ (b - 1) ≤ M_b := hMb_bd t ⟨ht0, ht1⟩
          nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ 1 - t) (b - 1)]
        calc (t ^ (1 - a / 2) * jacobiWeight a b t * |G t|) ^ 2
            = (t ^ (1 - a / 2)) ^ 2 * jacobiWeight a b t ^ 2 * |G t| ^ 2 := by ring
          _ = t * (1 - t) ^ (b - 1) * jacobiWeight a b t * G t ^ 2 := by
              rw [hpow, hw_sq, sq_abs]
          _ ≤ M_b * (jacobiWeight a b t * G t ^ 2) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hwt_pos (sq_nonneg _))
      have hG2_sub : IntegrableOn (fun t ↦ M_b * (jacobiWeight a b t * G t ^ 2)) (Ioo ε (1 / 2)) :=
        (hG2.mono_set (Ioo_subset_Ioo hε.1.le (by norm_num))).const_mul M_b
      have hG2_half : IntegrableOn (fun t ↦ jacobiWeight a b t * G t ^ 2) (Ioo 0 (1 / 2)) :=
        hG2.mono_set (Ioo_subset_Ioo_right (by norm_num))
      calc ∫ t in Ioo ε (1 / 2), f₂ t ^ 2
          ≤ ∫ t in Ioo ε (1 / 2), M_b * (jacobiWeight a b t * G t ^ 2) :=
            setIntegral_mono_on hf2_int hG2_sub measurableSet_Ioo hpt
        _ = M_b * ∫ t in Ioo ε (1 / 2), jacobiWeight a b t * G t ^ 2 := integral_const_mul _ _
        _ ≤ M_b * E_L := by
            refine mul_le_mul_of_nonneg_left ?_ hMb_pos.le
            exact setIntegral_mono_set hG2_half
              (by
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
                exact mul_nonneg (jacobiWeight_nonneg a b ⟨ht.1, by linarith [ht.2]⟩) (sq_nonneg _))
              (Eventually.of_forall (Ioo_subset_Ioo_left hε.1.le))
    have hJ_nn : 0 ≤ ∫ t in Ioo ε (1 / 2), K t ^ 2 * t ^ (-a) :=
      setIntegral_nonneg measurableSet_Ioo fun t ht ↦
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hε.1.trans ht.1).le _)
    have hprod_le : ∫ t in Ioo ε (1 / 2), t ^ (1 - a) * K t * (jacobiWeight a b t * |G t|) ≤
        Real.sqrt (∫ t in Ioo ε (1 / 2), K t ^ 2 * t ^ (-a)) * Real.sqrt (M_b * E_L) := by
      have hsq_le : (∫ t in Ioo ε (1 / 2), t ^ (1 - a) * K t * (jacobiWeight a b t * |G t|)) ^ 2 ≤
          (∫ t in Ioo ε (1 / 2), K t ^ 2 * t ^ (-a)) * (M_b * E_L) :=
        hcs.trans (mul_le_mul_of_nonneg_left hf2_le hJ_nn)
      have := Real.le_sqrt_of_sq_le hsq_le
      rwa [Real.sqrt_mul hJ_nn] at this
    nlinarith [div_pos zero_lt_two ha1]
  have hbd_ε_tail : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2),
      (ε ^ (1 - a) / (a - 1)) * K ε ^ 2 ≤ (M_b / (a * (a - 1))) * ε * E_L := fun ε hε ↦ by
    have hε_pos : 0 < ε := hε.1
    have hcs := sq_cumul_le_of_mem_Ioc ha0 hb hG_cont hG2 ⟨hε_pos, hε.2.le⟩
    have hpow : ε ^ (1 - a) * ε ^ a = ε := by
      rw [← Real.rpow_add hε_pos, show (1 - a) + a = 1 by ring, Real.rpow_one]
    have hE_le : ∫ u in Ioo 0 ε, jacobiWeight a b u * G u ^ 2 ≤ E_L := by
      refine setIntegral_mono_set (hG2.mono_set (Ioo_subset_Ioo_right (by norm_num))) ?_
        (Eventually.of_forall (Ioo_subset_Ioo_right hε.2.le))
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact mul_nonneg (jacobiWeight_nonneg a b ⟨hu.1, by linarith [hu.2]⟩) (sq_nonneg _)
    have h1 : (ε ^ (1 - a) / (a - 1)) * K ε ^ 2 ≤
        (ε ^ (1 - a) / (a - 1)) * ((M_b / a) * ε ^ a * E_L) := by
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Real.rpow_nonneg hε_pos.le _) ha1.le)
      exact hcs.trans (mul_le_mul_of_nonneg_left hE_le
        (mul_nonneg (div_nonneg hMb_pos.le ha0.le) (Real.rpow_nonneg hε_pos.le _)))
    calc (ε ^ (1 - a) / (a - 1)) * K ε ^ 2
        ≤ (ε ^ (1 - a) / (a - 1)) * ((M_b / a) * ε ^ a * E_L) := h1
      _ = (M_b / (a * (a - 1))) * (ε ^ (1 - a) * ε ^ a) * E_L := by field_simp [ha0.ne', ha1.ne']
      _ = (M_b / (a * (a - 1))) * ε * E_L := by rw [hpow]
  have hJ_unif : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2),
      ∫ t in Ioo ε (1 / 2), K t ^ 2 * t ^ (-a) ≤
        2 * ((M_b / (a * (a - 1))) * (1 / 2) * E_L) + (8 / (a - 1) ^ 2) * M_b * E_L := by
    intro ε hε
    set J := ∫ t in Ioo ε (1 / 2), K t ^ 2 * t ^ (-a)
    have hJ_nn : 0 ≤ J := setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hε.1.trans ht.1).le _)
    have h1 := hε_bound ε hε
    have h2 := hbd_ε_tail ε hε
    have h3 : (M_b / (a * (a - 1))) * ε * E_L ≤ (M_b / (a * (a - 1))) * (1 / 2) * E_L := by
      have hc : 0 ≤ M_b / (a * (a - 1)) := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε.2.le hc) hEL_nn
    have hamgm : (2 / (a - 1)) * Real.sqrt J * Real.sqrt (M_b * E_L) ≤
        J / 2 + (2 / (a - 1) ^ 2) * (M_b * E_L) := by
      have hsq : 0 ≤ (Real.sqrt J / Real.sqrt 2 -
          (Real.sqrt 2 * (2 / (a - 1))) * Real.sqrt (M_b * E_L) / 2) ^ 2 := sq_nonneg _
      have hsqrtJ : Real.sqrt J ^ 2 = J := Real.sq_sqrt hJ_nn
      have hsqrtME : Real.sqrt (M_b * E_L) ^ 2 = M_b * E_L :=
        Real.sq_sqrt (mul_nonneg hMb_pos.le hEL_nn)
      have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hlin : (Real.sqrt J / Real.sqrt 2 -
            (Real.sqrt 2 * (2 / (a - 1))) * Real.sqrt (M_b * E_L) / 2) ^ 2 =
          J / 2 - (2 / (a - 1)) * Real.sqrt J * Real.sqrt (M_b * E_L) +
            (2 / (a - 1) ^ 2) * (M_b * E_L) := by
        have h1 : (Real.sqrt J / Real.sqrt 2) ^ 2 = J / 2 := by rw [div_pow, hsqrtJ, hsqrt2]
        have h2 : ((Real.sqrt 2 * (2 / (a - 1))) * Real.sqrt (M_b * E_L) / 2) ^ 2 =
            (2 / (a - 1) ^ 2) * (M_b * E_L) := by
          rw [div_pow, mul_pow, mul_pow, hsqrt2, hsqrtME]; field_simp [ha1.ne']
        have h3 : 2 * (Real.sqrt J / Real.sqrt 2) *
            ((Real.sqrt 2 * (2 / (a - 1))) * Real.sqrt (M_b * E_L) / 2) =
            (2 / (a - 1)) * Real.sqrt J * Real.sqrt (M_b * E_L) := by
          field_simp [h2ne]
        linear_combination h1 - h3 + h2
      linarith
    have h8 : 2 * ((2 / (a - 1) ^ 2) * (M_b * E_L)) ≤ (8 / (a - 1) ^ 2) * M_b * E_L := by
      have : 0 ≤ M_b * E_L / (a - 1) ^ 2 := by positivity
      linarith [show 2 * ((2 / (a - 1) ^ 2) * (M_b * E_L)) = 4 * (M_b * E_L / (a - 1) ^ 2) by ring,
        show (8 / (a - 1) ^ 2) * M_b * E_L = 8 * (M_b * E_L / (a - 1) ^ 2) by ring]
    linarith
  -- Step 4: Conclude IntegrableOn on Ioo 0 (1/2) via sequence ε_n = 1 / (n + 3) → 0+!
  let seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Ioo (0 : ℝ) (1 / 2) := fun n ↦ by
    dsimp [seq]; constructor
    · positivity
    · rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hseq_tend : Tendsto seq atTop (𝓝 0) := by
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    exact h1.comp (tendsto_add_atTop_nat 2) |> fun h ↦ by
      refine h.congr fun n ↦ ?_; dsimp [seq, Function.comp_def]; push_cast; ring_nf
  have hint_half : IntegrableOn (fun t ↦ K t ^ 2 * t ^ (-a)) (Ioo 0 (1 / 2)) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    set B : ℝ := 2 * ((M_b / (a * (a - 1))) * (1 / 2) * E_L) + (8 / (a - 1) ^ 2) * M_b * E_L
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := B)
      (a₀ := 0) (b := 1 / 2) (l := atTop) (a := seq) (f := fun t ↦ K t ^ 2 * t ^ (-a))
      (fun n ↦ ?_) hseq_tend ?_
    · have hn := hseq_mem n
      have hIcc_sub : Icc (seq n) (1 / 2) ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦
        ⟨hn.1.trans_le ht.1, ht.2.trans_lt (by norm_num)⟩
      exact (((hK_cont.mono hIcc_sub).pow 2).mul
        (continuousOn_id.rpow_const fun t ht ↦
          Or.inl (hIcc_sub ht).1.ne')).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · refine Eventually.of_forall fun n ↦ ?_
      have hn := hseq_mem n
      rw [integral_Ioc_eq_integral_Ioo]
      have heq : ∫ t in Ioo (seq n) (1 / 2), ‖K t ^ 2 * t ^ (-a)‖ =
          ∫ t in Ioo (seq n) (1 / 2), K t ^ 2 * t ^ (-a) :=
        setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
          Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hn.1.trans ht.1).le _))
      rw [heq]; exact hJ_unif (seq n) hn
  -- Step 5: Send n → ∞ in hε_bound (seq n) using AECover!
  refine ⟨hint_half, ?_⟩
  set J₀ := ∫ t in Ioo (0 : ℝ) (1 / 2), K t ^ 2 * t ^ (-a)
  have hJ₀_nn : 0 ≤ J₀ := setIntegral_nonneg measurableSet_Ioo fun t ht ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht.1.le _)
  have htend_J : Tendsto (fun n : ℕ ↦ ∫ t in Ioo (seq n) (1 / 2), K t ^ 2 * t ^ (-a))
      atTop (𝓝 J₀) := by
    have hcov : AECover (volume.restrict (Ioc (0 : ℝ) (1 / 2))) atTop
        (fun n : ℕ ↦ Ioc (seq n) (1 / 2)) :=
      aecover_Ioc_of_Ioc hseq_tend tendsto_const_nhds
    have h1 := hcov.integral_tendsto_of_countably_generated
      ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hint_half)
    rw [integral_Ioc_eq_integral_Ioo] at h1
    refine h1.congr fun n ↦ ?_
    rw [Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_left (hseq_mem n).1.le), integral_Ioc_eq_integral_Ioo]
  have htend_rhs : Tendsto (fun n : ℕ ↦ (M_b / (a * (a - 1))) * seq n * E_L +
      (2 / (a - 1)) * Real.sqrt (∫ t in Ioo (seq n) (1 / 2), K t ^ 2 * t ^ (-a)) *
        Real.sqrt (M_b * E_L))
      atTop (𝓝 (0 + (2 / (a - 1)) * Real.sqrt J₀ * Real.sqrt (M_b * E_L))) := by
    refine Tendsto.add ?_ ?_
    · simpa using ((hseq_tend.const_mul (M_b / (a * (a - 1)))).mul_const E_L)
    · exact ((htend_J.sqrt.const_mul (2 / (a - 1))).mul_const _)
  have hle_lim : J₀ ≤ (2 / (a - 1)) * Real.sqrt J₀ * Real.sqrt (M_b * E_L) := by
    have h := le_of_tendsto_of_tendsto' htend_J htend_rhs fun n ↦
      by linarith [hε_bound (seq n) (hseq_mem n), hbd_ε_tail (seq n) (hseq_mem n)]
    linarith
  rcases eq_or_lt_of_le hJ₀_nn with h0 | hpos
  · rw [← h0]; positivity
  · have hsqrt_pos : 0 < Real.sqrt J₀ := Real.sqrt_pos.mpr hpos
    have hdiv : Real.sqrt J₀ ≤ (2 / (a - 1)) * Real.sqrt (M_b * E_L) := by
      have hJ_eq : J₀ = Real.sqrt J₀ * Real.sqrt J₀ := (Real.mul_self_sqrt hJ₀_nn).symm
      nlinarith
    have hsq2 := pow_le_pow_left₀ hsqrt_pos.le hdiv 2
    rw [Real.sq_sqrt hJ₀_nn, mul_pow, Real.sq_sqrt (mul_nonneg hMb_pos.le hEL_nn)] at hsq2
    have hcalc : (2 / (a - 1)) ^ 2 * (M_b * E_L) = (4 / (a - 1) ^ 2) * M_b * E_L := by
      field_simp [ha1.ne']; ring
    linarith

/-- Explicit positive constant for the first-eigenvalue Jacobi Poincaré inequality (`1 < a`,
`1 < b`). -/
def jacobiPoincareConst (a b : ℝ) : ℝ :=
  (max ((2 : ℝ) ^ b * (4 / (a - 1) ^ 2) * max 1 ((1 / 2 : ℝ) ^ (b - 1)))
       ((2 : ℝ) ^ a * (4 / (b - 1) ^ 2) * max 1 ((1 / 2 : ℝ) ^ (a - 1))))⁻¹

/-- Definitional unfolding of `jacobiPoincareConst`. -/
theorem jacobiPoincareConst_def (a b : ℝ) :
    jacobiPoincareConst a b =
      (max ((2 : ℝ) ^ b * (4 / (a - 1) ^ 2) * max 1 ((1 / 2 : ℝ) ^ (b - 1)))
           ((2 : ℝ) ^ a * (4 / (b - 1) ^ 2) * max 1 ((1 / 2 : ℝ) ^ (a - 1))))⁻¹ := rfl

/-- Strict positivity of `jacobiPoincareConst a b` for `1 < a`, `1 < b`. -/
theorem jacobiPoincareConst_pos {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    0 < jacobiPoincareConst a b := by
  have ha1 : 0 < a - 1 := sub_pos.mpr ha
  have hb1 : 0 < b - 1 := sub_pos.mpr hb
  have h1 : 0 < (2 : ℝ) ^ b * (4 / (a - 1) ^ 2) * max 1 ((1 / 2 : ℝ) ^ (b - 1)) := by
    have : 0 < max 1 ((1 / 2 : ℝ) ^ (b - 1)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  rw [jacobiPoincareConst_def]
  exact inv_pos.mpr (lt_of_lt_of_le h1 (le_max_left _ _))

/-- **First-eigenvalue Jacobi Hardy bound on the antiderivative `H(t) = ∫_{(0,t)} w_{a,b} G`**:
when `1 < a`, `1 < b`, `∫_{(0,1)} w_{a,b} G = 0`, we have
`∫_{(0,1)} H(t)^2 / w_{a+1,b+1}(t) dt ≤ (jacobiPoincareConst a b)⁻¹ * ∫_{(0,1)} w_{a,b} G^2`. -/
private lemma jacobi_antideriv_hardy {a b : ℝ} (ha : 1 < a) (hb : 1 < b) {G : ℝ → ℝ}
    (hG_cont : ContinuousOn G (Ioo 0 1))
    (hG2 : IntegrableOn (fun t ↦ jacobiWeight a b t * G t ^ 2) (Ioo 0 1))
    (horth : ∫ t in Ioo (0 : ℝ) 1, jacobiWeight a b t * G t = 0) :
    let H : ℝ → ℝ := fun t ↦ ∫ u in Ioo 0 t, jacobiWeight a b u * G u
    IntegrableOn (fun t ↦ H t ^ 2 / jacobiWeight (a + 1) (b + 1) t) (Ioo 0 1) ∧
    ∫ t in Ioo (0 : ℝ) 1, H t ^ 2 / jacobiWeight (a + 1) (b + 1) t ≤
      (jacobiPoincareConst a b)⁻¹ * ∫ t in Ioo (0 : ℝ) 1, jacobiWeight a b t * G t ^ 2 := by
  intro H
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hint_wG := integrableOn_jacobiWeight_mul ha0 hb0 hG_cont hG2
  have hH_cont : ContinuousOn H (Ioo 0 1) := fun t ht ↦
    (hasDerivAt_setIntegral_Ioo_zero ((continuousOn_jacobiWeight a b).mul hG_cont)
      hint_wG ht).continuousAt.continuousWithinAt
  let K_L : ℝ → ℝ := fun t ↦ ∫ u in Ioo 0 t, jacobiWeight a b u * |G u|
  obtain ⟨hKL_int, hKL_le⟩ := hardy_left_half ha hb0 hG_cont hG2
  have hH_le_KL : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), |H t| ≤ K_L t := fun t ht ↦ by
    dsimp [H, K_L]
    calc |∫ u in Ioo 0 t, jacobiWeight a b u * G u|
        ≤ ∫ u in Ioo 0 t, |jacobiWeight a b u * G u| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun u ↦ jacobiWeight a b u * G u)
      _ = ∫ u in Ioo 0 t, jacobiWeight a b u * |G u| :=
          setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
            rw [abs_mul, abs_of_nonneg (jacobiWeight_nonneg a b ⟨hu.1, by linarith [hu.2, ht.2]⟩)]
  have hpt_L : ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
      H t ^ 2 / jacobiWeight (a + 1) (b + 1) t ≤
        (2 : ℝ) ^ b * (K_L t ^ 2 * t ^ (-a)) := fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    have h1t : (1 / 2 : ℝ) ≤ 1 - t := by linarith [ht.2]
    have hsq : H t ^ 2 ≤ K_L t ^ 2 := by
      have := hH_le_KL t ht
      nlinarith [sq_abs (H t), abs_nonneg (H t)]
    have h1tb : (2 : ℝ) ^ (-b) ≤ (1 - t) ^ b := by
      have hhalf : (1 / 2 : ℝ) ^ b = (2 : ℝ) ^ (-b) := by
        rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
      rw [← hhalf]
      exact Real.rpow_le_rpow (by norm_num) h1t hb0.le
    have hw_eq : jacobiWeight (a + 1) (b + 1) t = t ^ a * (1 - t) ^ b := by
      simp [jacobiWeight_def]
    rw [hw_eq, div_eq_mul_inv, mul_inv, ← Real.rpow_neg ht0.le]
    have hinv_le : ((1 - t) ^ b)⁻¹ ≤ (2 : ℝ) ^ b := by
      rw [inv_le_comm₀ (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos zero_lt_two _),
        ← Real.rpow_neg zero_le_two]
      exact h1tb
    calc H t ^ 2 * (t ^ (-a) * ((1 - t) ^ b)⁻¹)
        ≤ K_L t ^ 2 * (t ^ (-a) * (2 : ℝ) ^ b) :=
          mul_le_mul hsq (mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg ht0.le _))
            (by positivity) (sq_nonneg _)
      _ = (2 : ℝ) ^ b * (K_L t ^ 2 * t ^ (-a)) := by ring
  have hint_L : IntegrableOn (fun t ↦ H t ^ 2 / jacobiWeight (a + 1) (b + 1) t)
      (Ioo 0 (1 / 2)) := by
    have hmeas : AEStronglyMeasurable (fun t ↦ H t ^ 2 / jacobiWeight (a + 1) (b + 1) t)
        (volume.restrict (Ioo 0 (1 / 2))) :=
      (((hH_cont.mono (Ioo_subset_Ioo_right (by norm_num))).pow 2).div
        ((continuousOn_jacobiWeight (a + 1) (b + 1)).mono (Ioo_subset_Ioo_right (by norm_num)))
        fun t ht ↦ (jacobiWeight_pos _ _ ⟨ht.1, by linarith [ht.2]⟩).ne').aestronglyMeasurable
          measurableSet_Ioo
    refine (hKL_int.const_mul ((2 : ℝ) ^ b)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _)
      (jacobiWeight_nonneg _ _ ⟨ht.1, by linarith [ht.2]⟩))]
    exact hpt_L t ht
  have hle_L : ∫ t in Ioo (0 : ℝ) (1 / 2), H t ^ 2 / jacobiWeight (a + 1) (b + 1) t ≤
      ((2 : ℝ) ^ b * (4 / (a - 1) ^ 2) * max 1 ((1 / 2 : ℝ) ^ (b - 1))) *
        ∫ t in Ioo (0 : ℝ) (1 / 2), jacobiWeight a b t * G t ^ 2 := by
    calc ∫ t in Ioo (0 : ℝ) (1 / 2), H t ^ 2 / jacobiWeight (a + 1) (b + 1) t
        ≤ ∫ t in Ioo (0 : ℝ) (1 / 2), (2 : ℝ) ^ b * (K_L t ^ 2 * t ^ (-a)) :=
          setIntegral_mono_on hint_L (hKL_int.const_mul _) measurableSet_Ioo hpt_L
      _ = (2 : ℝ) ^ b * ∫ t in Ioo (0 : ℝ) (1 / 2), K_L t ^ 2 * t ^ (-a) := integral_const_mul _ _
      _ ≤ (2 : ℝ) ^ b * ((4 / (a - 1) ^ 2) * max 1 ((1 / 2 : ℝ) ^ (b - 1)) *
            ∫ t in Ioo (0 : ℝ) (1 / 2), jacobiWeight a b t * G t ^ 2) :=
          mul_le_mul_of_nonneg_left hKL_le (by positivity)
      _ = _ := by ring
  let G_rev : ℝ → ℝ := fun s ↦ G (1 - s)
  have hGrev_cont : ContinuousOn G_rev (Ioo 0 1) :=
    hG_cont.comp (continuousOn_const.sub continuousOn_id) fun s hs ↦
      ⟨sub_pos.mpr hs.2, by linarith [hs.1]⟩
  have hGrev2 : IntegrableOn (fun s ↦ jacobiWeight b a s * G_rev s ^ 2) (Ioo 0 1) := by
    have h := (integrableOn_comp_one_sub_Ioo (f := fun t ↦ jacobiWeight a b t * G t ^ 2)
      (c := 0) (d := 1)).mpr (by simpa using hG2)
    exact h.congr_fun (fun s _ ↦ by simp [G_rev]) measurableSet_Ioo
  let K_R : ℝ → ℝ := fun s ↦ ∫ u in Ioo 0 s, jacobiWeight b a u * |G_rev u|
  obtain ⟨hKR_int, hKR_le⟩ := hardy_left_half hb ha0 hGrev_cont hGrev2
  have hH_rev_eq : ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
      H (1 - s) = -∫ u in Ioo 0 s, jacobiWeight b a u * G_rev u := fun s hs ↦ by
    have h1s : 1 - s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hun : Ioo (0 : ℝ) 1 = Ioo 0 (1 - s) ∪ Ico (1 - s) 1 :=
      (Ioo_union_Ico_eq_Ioo h1s.1 h1s.2.le).symm
    have hdisj : Disjoint (Ioo (0 : ℝ) (1 - s)) (Ico (1 - s) 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
    have hsplit : ∫ u in Ioo (0 : ℝ) 1, jacobiWeight a b u * G u =
        (∫ u in Ioo 0 (1 - s), jacobiWeight a b u * G u) +
        ∫ u in Ioo (1 - s) 1, jacobiWeight a b u * G u := by
      rw [hun, setIntegral_union hdisj measurableSet_Ico
        (hint_wG.mono_set (Ioo_subset_Ioo_right h1s.2.le))
        (hint_wG.mono_set fun x hx ↦ ⟨h1s.1.trans_le hx.1, hx.2⟩),
        integral_Ico_eq_integral_Ioo]
    have hsub := setIntegral_comp_one_sub_Ioo (fun u ↦ jacobiWeight a b u * G u) 0 s
    simp only [sub_zero] at hsub
    have hconv : ∫ u in Ioo 0 s, jacobiWeight b a u * G_rev u =
        ∫ u in Ioo (1 - s) 1, jacobiWeight a b u * G u := by
      rw [← hsub]; refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by simp [G_rev]
    dsimp [H]; linarith
  have hH_rev_le : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), |H (1 - s)| ≤ K_R s := fun s hs ↦ by
    rw [hH_rev_eq s hs, abs_neg]
    calc |∫ u in Ioo 0 s, jacobiWeight b a u * G_rev u|
        ≤ ∫ u in Ioo 0 s, |jacobiWeight b a u * G_rev u| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun u ↦ jacobiWeight b a u * G_rev u)
      _ = K_R s := setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
          rw [abs_mul, abs_of_nonneg (jacobiWeight_nonneg b a ⟨hu.1, by linarith [hu.2, hs.2]⟩)]
  have hpt_R_rev : ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
      H (1 - s) ^ 2 / jacobiWeight (b + 1) (a + 1) s ≤ (2 : ℝ) ^ a * (K_R s ^ 2 * s ^ (-b)) :=
    fun s hs ↦ by
      have hs0 : 0 < s := hs.1
      have h1s : (1 / 2 : ℝ) ≤ 1 - s := by linarith [hs.2]
      have hsq : H (1 - s) ^ 2 ≤ K_R s ^ 2 := by
        have := hH_rev_le s hs; nlinarith [sq_abs (H (1 - s)), abs_nonneg (H (1 - s))]
      have hinv_le : ((1 - s) ^ a)⁻¹ ≤ (2 : ℝ) ^ a := by
        rw [inv_le_comm₀ (Real.rpow_pos_of_pos (by linarith) _)
          (Real.rpow_pos_of_pos zero_lt_two _), ← Real.rpow_neg zero_le_two]
        have hhalf : (1 / 2 : ℝ) ^ a = (2 : ℝ) ^ (-a) := by
          rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
        rw [← hhalf]; exact Real.rpow_le_rpow (by norm_num) h1s ha0.le
      have hw_eq : jacobiWeight (b + 1) (a + 1) s = s ^ b * (1 - s) ^ a := by
        simp [jacobiWeight_def]
      rw [hw_eq, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hs0.le]
      calc H (1 - s) ^ 2 * (s ^ (-b) * ((1 - s) ^ a)⁻¹)
          ≤ K_R s ^ 2 * (s ^ (-b) * (2 : ℝ) ^ a) :=
            mul_le_mul hsq (mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg hs0.le _))
              (by positivity) (sq_nonneg _)
        _ = (2 : ℝ) ^ a * (K_R s ^ 2 * s ^ (-b)) := by ring
  have hint_R_rev : IntegrableOn (fun s ↦ H (1 - s) ^ 2 / jacobiWeight (b + 1) (a + 1) s)
      (Ioo 0 (1 / 2)) := by
    have hHrev_cont : ContinuousOn (fun s ↦ H (1 - s)) (Ioo 0 (1 / 2)) :=
      hH_cont.comp (continuousOn_const.sub continuousOn_id) fun s hs ↦
        ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hmeas : AEStronglyMeasurable (fun s ↦ H (1 - s) ^ 2 / jacobiWeight (b + 1) (a + 1) s)
        (volume.restrict (Ioo 0 (1 / 2))) :=
      ((hHrev_cont.pow 2).div
        ((continuousOn_jacobiWeight (b + 1) (a + 1)).mono (Ioo_subset_Ioo_right (by norm_num)))
        fun s hs ↦ (jacobiWeight_pos _ _ ⟨hs.1, by linarith [hs.2]⟩).ne').aestronglyMeasurable
          measurableSet_Ioo
    refine (hKR_int.const_mul ((2 : ℝ) ^ a)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _)
      (jacobiWeight_nonneg _ _ ⟨hs.1, by linarith [hs.2]⟩))]
    exact hpt_R_rev s hs
  have hint_R : IntegrableOn (fun t ↦ H t ^ 2 / jacobiWeight (a + 1) (b + 1) t)
      (Ioo (1 / 2) 1) := by
    have h := (integrableOn_comp_one_sub_Ioo
      (f := fun t ↦ H t ^ 2 / jacobiWeight (a + 1) (b + 1) t) (c := 0) (d := 1 / 2)).mp
      (hint_R_rev.congr_fun (fun s _ ↦ by simp) measurableSet_Ioo)
    convert h using 1; norm_num
  have hle_R : ∫ t in Ioo (1 / 2 : ℝ) 1, H t ^ 2 / jacobiWeight (a + 1) (b + 1) t ≤
      ((2 : ℝ) ^ a * (4 / (b - 1) ^ 2) * max 1 ((1 / 2 : ℝ) ^ (a - 1))) *
        ∫ t in Ioo (1 / 2 : ℝ) 1, jacobiWeight a b t * G t ^ 2 := by
    have hch1 : ∫ t in Ioo (1 / 2 : ℝ) 1, H t ^ 2 / jacobiWeight (a + 1) (b + 1) t =
        ∫ s in Ioo (0 : ℝ) (1 / 2), H (1 - s) ^ 2 / jacobiWeight (b + 1) (a + 1) s := by
      have h := setIntegral_comp_one_sub_Ioo
        (fun t ↦ H t ^ 2 / jacobiWeight (a + 1) (b + 1) t) 0 (1 / 2)
      norm_num at h
      exact h.symm.trans (setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by simp)
    have hch2 : ∫ s in Ioo (0 : ℝ) (1 / 2), jacobiWeight b a s * G_rev s ^ 2 =
        ∫ t in Ioo (1 / 2 : ℝ) 1, jacobiWeight a b t * G t ^ 2 := by
      have h := setIntegral_comp_one_sub_Ioo (fun t ↦ jacobiWeight a b t * G t ^ 2) 0 (1 / 2)
      norm_num at h
      exact (setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by simp [G_rev]).trans h
    rw [hch1, ← hch2]
    calc ∫ s in Ioo (0 : ℝ) (1 / 2), H (1 - s) ^ 2 / jacobiWeight (b + 1) (a + 1) s
        ≤ ∫ s in Ioo (0 : ℝ) (1 / 2), (2 : ℝ) ^ a * (K_R s ^ 2 * s ^ (-b)) :=
          setIntegral_mono_on hint_R_rev (hKR_int.const_mul _) measurableSet_Ioo hpt_R_rev
      _ = (2 : ℝ) ^ a * ∫ s in Ioo (0 : ℝ) (1 / 2), K_R s ^ 2 * s ^ (-b) := integral_const_mul _ _
      _ ≤ (2 : ℝ) ^ a * ((4 / (b - 1) ^ 2) * max 1 ((1 / 2 : ℝ) ^ (a - 1)) *
            ∫ s in Ioo (0 : ℝ) (1 / 2), jacobiWeight b a s * G_rev s ^ 2) :=
          mul_le_mul_of_nonneg_left hKR_le (by positivity)
      _ = _ := by ring
  have hint_all : IntegrableOn (fun t ↦ H t ^ 2 / jacobiWeight (a + 1) (b + 1) t) (Ioo 0 1) := by
    have hun : Ioo (0 : ℝ) 1 = Ioo 0 (1 / 2) ∪ Ico (1 / 2) 1 :=
      (Ioo_union_Ico_eq_Ioo (by norm_num) (by norm_num)).symm
    rw [hun]; exact hint_L.union ((integrableOn_Ico_iff_integrableOn_Ioo).mpr hint_R)
  refine ⟨hint_all, ?_⟩
  rw [setIntegral_Ioo_zero_one_split hint_all, setIntegral_Ioo_zero_one_split hG2,
    jacobiPoincareConst_def, inv_inv]
  set C_L := (2 : ℝ) ^ b * (4 / (a - 1) ^ 2) * max 1 ((1 / 2 : ℝ) ^ (b - 1))
  set C_R := (2 : ℝ) ^ a * (4 / (b - 1) ^ 2) * max 1 ((1 / 2 : ℝ) ^ (a - 1))
  have hEL_nn : 0 ≤ ∫ t in Ioo (0 : ℝ) (1 / 2), jacobiWeight a b t * G t ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      mul_nonneg (jacobiWeight_nonneg a b ⟨ht.1, by linarith [ht.2]⟩) (sq_nonneg _)
  have hER_nn : 0 ≤ ∫ t in Ioo (1 / 2 : ℝ) 1, jacobiWeight a b t * G t ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      mul_nonneg (jacobiWeight_nonneg a b ⟨by linarith [ht.1], ht.2⟩) (sq_nonneg _)
  calc (∫ t in Ioo (0 : ℝ) (1 / 2), H t ^ 2 / jacobiWeight (a + 1) (b + 1) t) +
        (∫ t in Ioo (1 / 2 : ℝ) 1, H t ^ 2 / jacobiWeight (a + 1) (b + 1) t)
      ≤ C_L * (∫ t in Ioo (0 : ℝ) (1 / 2), jacobiWeight a b t * G t ^ 2) +
        C_R * (∫ t in Ioo (1 / 2 : ℝ) 1, jacobiWeight a b t * G t ^ 2) := add_le_add hle_L hle_R
    _ ≤ max C_L C_R * (∫ t in Ioo (0 : ℝ) (1 / 2), jacobiWeight a b t * G t ^ 2) +
        max C_L C_R * (∫ t in Ioo (1 / 2 : ℝ) 1, jacobiWeight a b t * G t ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hEL_nn)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hER_nn)
    _ = max C_L C_R * ((∫ t in Ioo (0 : ℝ) (1 / 2), jacobiWeight a b t * G t ^ 2) +
        (∫ t in Ioo (1 / 2 : ℝ) 1, jacobiWeight a b t * G t ^ 2)) := by ring

/-- Left-endpoint vanishing sequence for `H(t) * G(t)` (`a > 0, b > 0`): if `w_{a,b} G^2 ∈ L¹(0,1)`
and `H(t) = ∫_{(0,t)} w_{a,b} G`, then `liminf_{t → 0+} |H(t) G(t)| = 0`. -/
private lemma exists_small_antideriv_mul_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {G : ℝ → ℝ}
    (hG_cont : ContinuousOn G (Ioo 0 1))
    (hG2 : IntegrableOn (fun t ↦ jacobiWeight a b t * G t ^ 2) (Ioo 0 1))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ α ∈ Ioo (0 : ℝ) (min δ (1 / 2)),
      |(∫ u in Ioo 0 α, jacobiWeight a b u * G u) * G α| < ε := by
  let H : ℝ → ℝ := fun t ↦ ∫ u in Ioo 0 t, jacobiWeight a b u * G u
  by_contra hno
  push Not at hno
  set r := min δ (1 / 2)
  have hr_pos : 0 < r := lt_min hδ (by norm_num)
  have hr_half : r ≤ 1 / 2 := min_le_right _ _
  set M_b : ℝ := max 1 ((1 / 2 : ℝ) ^ (b - 1))
  set E := ∫ u in Ioo (0 : ℝ) 1, jacobiWeight a b u * G u ^ 2
  have hE_nn : 0 ≤ E := setIntegral_nonneg measurableSet_Ioo fun u hu ↦
    mul_nonneg (jacobiWeight_nonneg a b hu) (sq_nonneg _)
  set m_b : ℝ := min 1 ((1 / 2 : ℝ) ^ (b - 1))
  have hmb_pos : 0 < m_b := lt_min zero_lt_one (by positivity)
  have hMb_pos : 0 < M_b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set c₀ : ℝ := m_b * a * ε ^ 2 / (M_b * (E + 1))
  have hc₀_pos : 0 < c₀ := by positivity
  have hlow : ∀ t ∈ Ioo (0 : ℝ) r, c₀ * t⁻¹ ≤ jacobiWeight a b t * G t ^ 2 := fun t ht ↦ by
    have ht_pos : 0 < t := ht.1
    have ht_half : t ∈ Ioc (0 : ℝ) (1 / 2) := ⟨ht_pos, ht.2.le.trans hr_half⟩
    have hH_le : |H t| ≤ ∫ u in Ioo 0 t, jacobiWeight a b u * |G u| := by
      dsimp [H]
      calc |∫ u in Ioo 0 t, jacobiWeight a b u * G u|
          ≤ ∫ u in Ioo 0 t, |jacobiWeight a b u * G u| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun u ↦ jacobiWeight a b u * G u)
        _ = ∫ u in Ioo 0 t, jacobiWeight a b u * |G u| :=
            setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
              rw [abs_mul, abs_of_nonneg
                (jacobiWeight_nonneg a b ⟨hu.1, by linarith [hu.2, ht_half.2]⟩)]
    have hH_sq_le : H t ^ 2 ≤ (M_b / a) * t ^ a * (E + 1) := by
      have hcs := sq_cumul_le_of_mem_Ioc ha hb hG_cont hG2 ht_half
      have hE_sub : ∫ u in Ioo 0 t, jacobiWeight a b u * G u ^ 2 ≤ E := by
        refine setIntegral_mono_set hG2 ?_
          (Eventually.of_forall (Ioo_subset_Ioo_right (by linarith [ht_half.2])))
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact mul_nonneg (jacobiWeight_nonneg a b hu) (sq_nonneg _)
      have hsq1 : H t ^ 2 ≤ (∫ u in Ioo 0 t, jacobiWeight a b u * |G u|) ^ 2 := by
        nlinarith [sq_abs (H t), abs_nonneg (H t)]
      exact hsq1.trans (hcs.trans (mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (div_nonneg hMb_pos.le ha.le) (Real.rpow_nonneg ht_pos.le _))))
    have hε_sq : ε ^ 2 ≤ H t ^ 2 * G t ^ 2 := by
      have h1 := pow_le_pow_left₀ hε.le (hno t ht) 2
      rw [sq_abs, mul_pow] at h1; exact h1
    have hdenom_pos : 0 < (M_b / a) * t ^ a * (E + 1) :=
      mul_pos (mul_pos (div_pos hMb_pos ha) (Real.rpow_pos_of_pos ht_pos _)) (by linarith)
    have hG2_ge : ε ^ 2 / ((M_b / a) * t ^ a * (E + 1)) ≤ G t ^ 2 := by
      rw [div_le_iff₀ hdenom_pos]
      exact hε_sq.trans
        ((mul_le_mul_of_nonneg_right hH_sq_le (sq_nonneg (G t))).trans_eq (mul_comm _ _))
    have hw_ge : m_b * t ^ (a - 1) ≤ jacobiWeight a b t := by
      rw [jacobiWeight_def, mul_comm m_b]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht_pos.le _)
      rcases le_total 0 (b - 1) with hb1 | hb1
      · exact (min_le_right _ _).trans
          (Real.rpow_le_rpow (by norm_num) (by linarith [ht_half.2]) hb1)
      · exact (min_le_left _ _).trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
          (by linarith [ht_half.2]) (by linarith [ht_pos]) hb1)
    have hpow : t ^ (a - 1) / t ^ a = t⁻¹ := by
      rw [div_eq_mul_inv, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos,
        show (a - 1) + -a = -1 by ring, Real.rpow_neg_one]
    calc c₀ * t⁻¹
        = m_b * t ^ (a - 1) * (ε ^ 2 / ((M_b / a) * t ^ a * (E + 1))) := by
          dsimp [c₀]; rw [← hpow]; field_simp [ha.ne', hMb_pos.ne', (by linarith : E + 1 ≠ 0),
            (Real.rpow_pos_of_pos ht_pos a).ne']
      _ ≤ jacobiWeight a b t * G t ^ 2 :=
          mul_le_mul hw_ge hG2_ge (div_nonneg (sq_nonneg _) hdenom_pos.le)
            (jacobiWeight_nonneg a b ⟨ht_pos, by linarith [ht_half.2]⟩)
  have hlog_le : ∀ s ∈ Ioo (0 : ℝ) r, c₀ * Real.log (r / s) ≤ E := fun s hs ↦ by
    have hint_inv : IntegrableOn (fun t : ℝ ↦ c₀ * t⁻¹) (Ioo s r) :=
      ((continuousOn_id.inv₀ fun (t : ℝ) (ht : t ∈ Icc s r) ↦
        (hs.1.trans_le ht.1).ne').const_mul c₀).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have h1 : ∫ t in Ioo s r, c₀ * t⁻¹ ≤ ∫ t in Ioo s r, jacobiWeight a b t * G t ^ 2 :=
      setIntegral_mono_on hint_inv
        (hG2.mono_set (Ioo_subset_Ioo hs.1.le (hr_half.trans (by norm_num))))
        measurableSet_Ioo fun t ht ↦ hlow t ⟨hs.1.trans ht.1, ht.2⟩
    have h2 : ∫ t in Ioo s r, jacobiWeight a b t * G t ^ 2 ≤ E := by
      refine setIntegral_mono_set hG2 ?_
        (Eventually.of_forall (Ioo_subset_Ioo hs.1.le (hr_half.trans (by norm_num))))
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact mul_nonneg (jacobiWeight_nonneg a b ht) (sq_nonneg _)
    have hcalc : ∫ t in Ioo s r, c₀ * t⁻¹ = c₀ * Real.log (r / s) := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hs.2.le, integral_inv_of_pos hs.1 hr_pos]
    linarith
  set s₀ : ℝ := r * Real.exp (-(E / c₀ + 1))
  have hs₀_mem : s₀ ∈ Ioo (0 : ℝ) r := by
    refine ⟨by positivity, ?_⟩
    have hneg : -(E / c₀ + 1) < 0 := by
      have : 0 ≤ E / c₀ := div_nonneg hE_nn hc₀_pos.le; linarith
    nlinarith [Real.exp_lt_one_iff.mpr hneg]
  have hcontra := hlog_le s₀ hs₀_mem
  have hdiv : r / s₀ = Real.exp (E / c₀ + 1) := by
    dsimp [s₀]; rw [div_mul_eq_div_div, div_self hr_pos.ne', one_div, ← Real.exp_neg, neg_neg]
  rw [hdiv, Real.log_exp] at hcontra
  have hmul : c₀ * (E / c₀ + 1) = E + c₀ := by field_simp [hc₀_pos.ne']
  linarith

/-- Boundary-vanishing integration by parts `∫_{(0,1)} w_{a,b} G^2 = -∫_{(0,1)} H G'` when
`H(t) = ∫_{(0,t)} w_{a,b} G`, `∫_{(0,1)} w_{a,b} G = 0`, `w_{a,b} G^2 ∈ L¹`,
`w_{a+1,b+1} G'^2 ∈ L¹`, and `H^2 / w_{a+1,b+1} ∈ L¹` (`0 < a`, `0 < b`). -/
theorem integral_jacobiWeight_sq_eq_neg_antideriv_mul_deriv {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {G G' : ℝ → ℝ}
    (hG : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt G (G' t) t)
    (hG'_cont : ContinuousOn G' (Ioo 0 1))
    (hG2 : IntegrableOn (fun t ↦ jacobiWeight a b t * G t ^ 2) (Ioo 0 1))
    (hG'2 : IntegrableOn (fun t ↦ jacobiWeight (a + 1) (b + 1) t * G' t ^ 2) (Ioo 0 1))
    (horth : ∫ t in Ioo (0 : ℝ) 1, jacobiWeight a b t * G t = 0)
    (hH_hardy : IntegrableOn (fun t ↦
      (∫ u in Ioo 0 t, jacobiWeight a b u * G u) ^ 2 / jacobiWeight (a + 1) (b + 1) t)
      (Ioo 0 1)) :
    let H : ℝ → ℝ := fun t ↦ ∫ u in Ioo 0 t, jacobiWeight a b u * G u
    IntegrableOn (fun t ↦ H t * G' t) (Ioo 0 1) ∧
    ∫ t in Ioo (0 : ℝ) 1, jacobiWeight a b t * G t ^ 2 = -∫ t in Ioo (0 : ℝ) 1, H t * G' t := by
  intro H
  have hG_cont : ContinuousOn G (Ioo 0 1) := fun t ht ↦ (hG t ht).continuousAt.continuousWithinAt
  have hint_wG := integrableOn_jacobiWeight_mul ha hb hG_cont hG2
  have hH_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt H (jacobiWeight a b t * G t) t := fun t ht ↦
    hasDerivAt_setIntegral_Ioo_zero ((continuousOn_jacobiWeight a b).mul hG_cont) hint_wG ht
  have hH_cont : ContinuousOn H (Ioo 0 1) := fun t ht ↦
    (hH_deriv t ht).continuousAt.continuousWithinAt
  have hHG'_int : IntegrableOn (fun t ↦ H t * G' t) (Ioo 0 1) := by
    refine (hH_hardy.add hG'2).mono'
      ((hH_cont.mul hG'_cont).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hw1_pos : 0 < jacobiWeight (a + 1) (b + 1) t := jacobiWeight_pos _ _ ht
    rw [Real.norm_eq_abs]
    change |H t * G' t| ≤
      H t ^ 2 / jacobiWeight (a + 1) (b + 1) t + jacobiWeight (a + 1) (b + 1) t * G' t ^ 2
    have hsq : 0 ≤ (|H t| / Real.sqrt (jacobiWeight (a + 1) (b + 1) t) -
        Real.sqrt (jacobiWeight (a + 1) (b + 1) t) * |G' t|) ^ 2 := sq_nonneg _
    have hsq_eq : (|H t| / Real.sqrt (jacobiWeight (a + 1) (b + 1) t) -
          Real.sqrt (jacobiWeight (a + 1) (b + 1) t) * |G' t|) ^ 2 =
        H t ^ 2 / jacobiWeight (a + 1) (b + 1) t - 2 * |H t * G' t| +
          jacobiWeight (a + 1) (b + 1) t * G' t ^ 2 := by
      have hrt : Real.sqrt (jacobiWeight (a + 1) (b + 1) t) ^ 2 =
          jacobiWeight (a + 1) (b + 1) t := Real.sq_sqrt hw1_pos.le
      have hrt_ne : Real.sqrt (jacobiWeight (a + 1) (b + 1) t) ≠ 0 :=
        (Real.sqrt_pos.mpr hw1_pos).ne'
      rw [sub_sq, div_pow, mul_pow, hrt, sq_abs, sq_abs, abs_mul]
      have hmid : 2 * (|H t| / Real.sqrt (jacobiWeight (a + 1) (b + 1) t)) *
          (Real.sqrt (jacobiWeight (a + 1) (b + 1) t) * |G' t|) = 2 * (|H t| * |G' t|) := by
        field_simp [hrt_ne]
      linarith
    linarith [abs_nonneg (H t * G' t)]
  refine ⟨hHG'_int, ?_⟩
  have hlim_one : ∀ ε > 0, ∀ δ > 0, ∃ β ∈ Ioo (max (1 - δ) (1 / 2)) (1 : ℝ), |H β * G β| < ε := by
    intro ε hε δ hδ
    let G_rev : ℝ → ℝ := fun s ↦ G (1 - s)
    have hGrev_cont : ContinuousOn G_rev (Ioo 0 1) :=
      hG_cont.comp (continuousOn_const.sub continuousOn_id) fun s hs ↦
        ⟨sub_pos.mpr hs.2, by linarith [hs.1]⟩
    have hGrev2 : IntegrableOn (fun s ↦ jacobiWeight b a s * G_rev s ^ 2) (Ioo 0 1) := by
      have h := (integrableOn_comp_one_sub_Ioo (f := fun t ↦ jacobiWeight a b t * G t ^ 2)
        (c := 0) (d := 1)).mpr (by simpa using hG2)
      exact h.congr_fun (fun s _ ↦ by simp [G_rev]) measurableSet_Ioo
    obtain ⟨s, hs, hsmall⟩ := exists_small_antideriv_mul_left hb ha hGrev_cont hGrev2 hε hδ
    refine ⟨1 - s, ⟨max_lt (by linarith [hs.2.trans_le (min_le_left δ (1 / 2))])
      (by linarith [hs.2.trans_le (min_le_right δ (1 / 2))]), by linarith [hs.1]⟩, ?_⟩
    have h1s : 1 - s ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hs.2.trans_le (min_le_right δ (1 / 2))], by linarith [hs.1]⟩
    have hH_rev : H (1 - s) = -∫ u in Ioo 0 s, jacobiWeight b a u * G_rev u := by
      have hun : Ioo (0 : ℝ) 1 = Ioo 0 (1 - s) ∪ Ico (1 - s) 1 :=
        (Ioo_union_Ico_eq_Ioo h1s.1 h1s.2.le).symm
      have hdisj : Disjoint (Ioo (0 : ℝ) (1 - s)) (Ico (1 - s) 1) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
      have hsplit : ∫ u in Ioo (0 : ℝ) 1, jacobiWeight a b u * G u =
          (∫ u in Ioo 0 (1 - s), jacobiWeight a b u * G u) +
          ∫ u in Ioo (1 - s) 1, jacobiWeight a b u * G u := by
        rw [hun, setIntegral_union hdisj measurableSet_Ico
          (hint_wG.mono_set (Ioo_subset_Ioo_right h1s.2.le))
          (hint_wG.mono_set fun x hx ↦ ⟨h1s.1.trans_le hx.1, hx.2⟩),
          integral_Ico_eq_integral_Ioo]
      have hsub := setIntegral_comp_one_sub_Ioo (fun u ↦ jacobiWeight a b u * G u) 0 s
      simp only [sub_zero] at hsub
      have hconv : ∫ u in Ioo 0 s, jacobiWeight b a u * G_rev u =
          ∫ u in Ioo (1 - s) 1, jacobiWeight a b u * G u := by
        rw [← hsub]; refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by simp [G_rev]
      dsimp [H]; linarith
    rw [hH_rev, neg_mul, abs_neg]
    exact hsmall
  choose α hα_mem hα_small using fun n : ℕ ↦
    exists_small_antideriv_mul_left ha hb hG_cont hG2
      (ε := 1 / ((n : ℝ) + 1)) (by positivity) (δ := 1 / ((n : ℝ) + 3)) (by positivity)
  choose β hβ_mem hβ_small using fun n : ℕ ↦
    hlim_one (1 / ((n : ℝ) + 1)) (by positivity) (1 / ((n : ℝ) + 3)) (by positivity)
  have hα_tend : Tendsto α atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ (hα_mem n).1.le)
      (fun n ↦ (hα_mem n).2.le.trans (min_le_left _ _)) ?_
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
      |>.congr fun n ↦ by dsimp [Function.comp_def]; push_cast; ring_nf
  have hβ_tend : Tendsto β atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 3)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub <|
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 2)).congr fun n ↦ by
          dsimp [Function.comp_def]; push_cast; ring_nf
    rw [sub_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
      (fun n ↦ (le_max_left _ _).trans (hβ_mem n).1.le) (fun n ↦ (hβ_mem n).2.le)
  have hftc_n : ∀ n : ℕ,
      (∫ t in Ioo (α n) (β n), jacobiWeight a b t * G t ^ 2) +
        (∫ t in Ioo (α n) (β n), H t * G' t) = H (β n) * G (β n) - H (α n) * G (α n) := fun n ↦ by
    have hα_lt : α n < 1 / 2 := (hα_mem n).2.trans_le (min_le_right _ _)
    have hβ_gt : 1 / 2 < β n := (le_max_right _ _).trans_lt (hβ_mem n).1
    have hle : α n ≤ β n := (hα_lt.trans hβ_gt).le
    have hsub : Icc (α n) (β n) ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦
      ⟨(hα_mem n).1.trans_le ht.1, ht.2.trans_lt (hβ_mem n).2⟩
    have hd : ∀ t ∈ Icc (α n) (β n),
        HasDerivAt (fun s ↦ H s * G s) (jacobiWeight a b t * G t ^ 2 + H t * G' t) t :=
      fun t ht ↦ ((hH_deriv t (hsub ht)).mul (hG t (hsub ht))).congr_deriv (by ring)
    have hc1 : ContinuousOn (fun t ↦ jacobiWeight a b t * G t ^ 2) (Icc (α n) (β n)) :=
      ((continuousOn_jacobiWeight a b).mono hsub).mul ((hG_cont.mono hsub).pow 2)
    have hc2 : ContinuousOn (fun t ↦ H t * G' t) (Icc (α n) (β n)) :=
      (hH_cont.mono hsub).mul (hG'_cont.mono hsub)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
      ((hH_cont.mono hsub).mul (hG_cont.mono hsub))
      (fun t ht ↦ hd t ⟨ht.1.le, ht.2.le⟩)
      ((hc1.add hc2).intervalIntegrable_of_Icc hle)
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable_of_Icc hle)
      (hc2.intervalIntegrable_of_Icc hle), intervalIntegral.integral_of_le hle,
      integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hle,
      integral_Ioc_eq_integral_Ioo] at h
    simpa [Pi.mul_apply] using h
  have hcov : AECover (volume.restrict (Ioc (0 : ℝ) 1)) atTop (fun n : ℕ ↦ Ioc (α n) (β n)) :=
    aecover_Ioc_of_Ioc hα_tend hβ_tend
  have htend1 : Tendsto (fun n : ℕ ↦ ∫ t in Ioo (α n) (β n), jacobiWeight a b t * G t ^ 2)
      atTop (𝓝 (∫ t in Ioo (0 : ℝ) 1, jacobiWeight a b t * G t ^ 2)) := by
    have h := hcov.integral_tendsto_of_countably_generated
      ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hG2)
    rw [integral_Ioc_eq_integral_Ioo] at h
    refine h.congr fun n ↦ ?_
    rw [Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc (hα_mem n).1.le (hβ_mem n).2.le),
      integral_Ioc_eq_integral_Ioo]
  have htend2 : Tendsto (fun n : ℕ ↦ ∫ t in Ioo (α n) (β n), H t * G' t)
      atTop (𝓝 (∫ t in Ioo (0 : ℝ) 1, H t * G' t)) := by
    have h := hcov.integral_tendsto_of_countably_generated
      ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hHG'_int)
    rw [integral_Ioc_eq_integral_Ioo] at h
    refine h.congr fun n ↦ ?_
    rw [Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc (hα_mem n).1.le (hβ_mem n).2.le),
      integral_Ioc_eq_integral_Ioo]
  have htend_bd : Tendsto (fun n : ℕ ↦ H (β n) * G (β n) - H (α n) * G (α n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ ↦ 2 * ((n : ℝ) + 1)⁻¹) (fun n ↦ ?_) ?_
    · rw [Real.norm_eq_abs]
      have h1 := abs_sub (H (β n) * G (β n)) (H (α n) * G (α n))
      have hαs : |H (α n) * G (α n)| < 1 / ((n : ℝ) + 1) := hα_small n
      have hβs : |H (β n) * G (β n)| < 1 / ((n : ℝ) + 1) := hβ_small n
      linarith [show (1 : ℝ) / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) = 2 * ((n : ℝ) + 1)⁻¹ by ring]
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
  have heq_zero : (∫ t in Ioo (0 : ℝ) 1, jacobiWeight a b t * G t ^ 2) +
      (∫ t in Ioo (0 : ℝ) 1, H t * G' t) = 0 :=
    tendsto_nhds_unique (htend1.add htend2) (htend_bd.congr fun n ↦ (hftc_n n).symm)
  linarith

/-- **First-eigenvalue weighted Jacobi Poincaré inequality (`1 < a`, `1 < b`)**:
if `G` is `C¹` on `(0, 1)` with `∫ w_{a,b} G^2 < ∞`, `∫ w_{a+1,b+1} G'^2 < ∞`, and
`∫ w_{a,b} G = 0`, then
`jacobiPoincareConst a b * ∫ w_{a,b} G^2 ≤ ∫ w_{a+1,b+1} G'^2`. -/
theorem jacobi_poincare {a b : ℝ} (ha : 1 < a) (hb : 1 < b) {G G' : ℝ → ℝ}
    (hG : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt G (G' t) t)
    (hG'_cont : ContinuousOn G' (Ioo 0 1))
    (hG2 : IntegrableOn (fun t ↦ jacobiWeight a b t * G t ^ 2) (Ioo 0 1))
    (hG'2 : IntegrableOn (fun t ↦ jacobiWeight (a + 1) (b + 1) t * G' t ^ 2) (Ioo 0 1))
    (horth : ∫ t in Ioo (0 : ℝ) 1, jacobiWeight a b t * G t = 0) :
    jacobiPoincareConst a b * (∫ t in Ioo (0 : ℝ) 1, jacobiWeight a b t * G t ^ 2) ≤
      ∫ t in Ioo (0 : ℝ) 1, jacobiWeight (a + 1) (b + 1) t * G' t ^ 2 := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hG_cont : ContinuousOn G (Ioo 0 1) := fun t ht ↦ (hG t ht).continuousAt.continuousWithinAt
  let H : ℝ → ℝ := fun t ↦ ∫ u in Ioo 0 t, jacobiWeight a b u * G u
  obtain ⟨hH_int, hH_le⟩ := jacobi_antideriv_hardy ha hb hG_cont hG2 horth
  obtain ⟨hHG'_int, hibp⟩ :=
    integral_jacobiWeight_sq_eq_neg_antideriv_mul_deriv ha0 hb0 hG hG'_cont hG2 hG'2 horth hH_int
  have hcs := sq_setIntegral_weighted_le measurableSet_Ioo
    (w := jacobiWeight (a + 1) (b + 1))
    (f := fun t ↦ H t / jacobiWeight (a + 1) (b + 1) t) (g := G')
    (fun t ht ↦ jacobiWeight_nonneg _ _ ht)
    (hH_int.congr_fun (fun t ht ↦ by
      have hw : jacobiWeight (a + 1) (b + 1) t ≠ 0 := (jacobiWeight_pos _ _ ht).ne'
      dsimp only [H]; field_simp [hw]) measurableSet_Ioo)
    hG'2
    (hHG'_int.congr_fun (fun t ht ↦ by
      have hw : jacobiWeight (a + 1) (b + 1) t ≠ 0 := (jacobiWeight_pos _ _ ht).ne'
      dsimp only [H]; field_simp [hw]) measurableSet_Ioo)
  have hL_eq : ∫ t in Ioo (0 : ℝ) 1,
      jacobiWeight (a + 1) (b + 1) t * (H t / jacobiWeight (a + 1) (b + 1) t) * G' t =
      ∫ t in Ioo (0 : ℝ) 1, H t * G' t :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      have hw : jacobiWeight (a + 1) (b + 1) t ≠ 0 := (jacobiWeight_pos _ _ ht).ne'
      field_simp [hw]
  have hR_eq : ∫ t in Ioo (0 : ℝ) 1,
      jacobiWeight (a + 1) (b + 1) t * (H t / jacobiWeight (a + 1) (b + 1) t) ^ 2 =
      ∫ t in Ioo (0 : ℝ) 1, H t ^ 2 / jacobiWeight (a + 1) (b + 1) t :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      have hw : jacobiWeight (a + 1) (b + 1) t ≠ 0 := (jacobiWeight_pos _ _ ht).ne'
      field_simp [hw]
  rw [hL_eq, hR_eq] at hcs
  set A := ∫ t in Ioo (0 : ℝ) 1, jacobiWeight a b t * G t ^ 2
  set D := ∫ t in Ioo (0 : ℝ) 1, jacobiWeight (a + 1) (b + 1) t * G' t ^ 2
  have hA_nn : 0 ≤ A := setIntegral_nonneg measurableSet_Ioo fun t ht ↦
    mul_nonneg (jacobiWeight_nonneg a b ht) (sq_nonneg _)
  have hD_nn : 0 ≤ D := setIntegral_nonneg measurableSet_Ioo fun t ht ↦
    mul_nonneg (jacobiWeight_nonneg _ _ ht) (sq_nonneg _)
  have hA_sq : A ^ 2 ≤ (jacobiPoincareConst a b)⁻¹ * A * D := by
    have h1 : A ^ 2 = (∫ t in Ioo (0 : ℝ) 1, H t * G' t) ^ 2 := by rw [hibp, neg_sq]
    rw [h1]
    exact hcs.trans (mul_le_mul_of_nonneg_right hH_le hD_nn)
  rcases eq_or_lt_of_le hA_nn with h0 | hA_pos
  · rw [← h0, mul_zero]; exact hD_nn
  · have hc_pos := jacobiPoincareConst_pos ha hb
    have h1 : A ≤ (jacobiPoincareConst a b)⁻¹ * D := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 hc_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at h2

end JacobiPoincare

end TauCeti

