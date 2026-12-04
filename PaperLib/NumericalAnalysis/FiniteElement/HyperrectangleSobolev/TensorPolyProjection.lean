module

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.PolyProjection

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic

/-!
# Tensor-Product Polynomial Projections and Directional Error Bounds

Proves 1D polynomial Taylor–Poincaré approximation and $L^2((0, 1))$ / $H^1((0, 1))$ /
$H^2((0, 1))$ error bounds for `FiniteElement.intervalPolyProjCont`, constructs the 1D
coordinatewise fiber projection `FiniteElement.coordSliceProj` and iterated directional derivative
`FiniteElement.iteratedCoordDeriv` on $\mathbb{R}^2$, proves tensor-product factorization of the
2D projection `FiniteElement.coordPolyProj` onto $\mathcal{Q}_k$, and deduces anisotropic
directional $L^2((0, 1)^2)$ error bounds for function values, first partial derivatives, mixed
second derivatives, and pure second derivatives.

## Main declarations
- `FiniteElement.exists_intervalPoly_iteratedDeriv_sub_sq_le`,
  `FiniteElement.exists_iteratedDeriv_sub_intervalPolyProj_unit_sq_le`,
  `FiniteElement.exists_sub_intervalPolyProj_unit_sq_le`,
  `FiniteElement.exists_deriv_sub_intervalPolyProj_unit_sq_le`,
  `FiniteElement.exists_iteratedDeriv_two_sub_intervalPolyProj_unit_sq_le`,
  `FiniteElement.exists_iteratedDeriv_two_intervalPolyProj_unit_sq_le`
- `FiniteElement.coordUpdate`, `FiniteElement.iteratedCoordDeriv`,
  `FiniteElement.coordSliceProj`, `FiniteElement.coordPolyProj_unitSquare_eq_coordSliceProj`
- `FiniteElement.exists_unitSquare_sub_coordPolyProj_sq_le`,
  `FiniteElement.exists_unitSquare_partialDeriv_sub_coordPolyProj_sq_le`,
  `FiniteElement.exists_unitSquare_mixedDeriv_sub_coordPolyProj_sq_le`,
  `FiniteElement.exists_unitSquare_secondDeriv_sub_coordPolyProj_sq_le`
-/

public section

noncomputable section

open MeasureTheory PaperLib.Analysis.PDE Set TopologicalSpace
open scoped ENNReal ContDiff InnerProductSpace

namespace FiniteElement

/-! ### 1D Interval Polynomial Projection Error Bounds on `(0, 1)` -/

section IntervalErrorBounds

private theorem intUnitIoo_of_cont {g : ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn g (Ioo (0 : ℝ) 1) volume :=
  hg.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self

private theorem contDiff_iterDeriv (r : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv r f) := by
  rw [iteratedDeriv_eq_iterate]; exact hf.iterate_deriv r

private theorem const_mem_intervalPolySubmodule (c : ℝ) (k : ℕ) :
    (fun _ : ℝ ↦ c) ∈ intervalPolySubmodule k := by
  rw [show (fun _ : ℝ ↦ c) = c • (fun t : ℝ ↦ t ^ 0) from funext fun _ ↦ by simp]
  exact Submodule.smul_mem _ c (monomial_mem_intervalPolySubmodule (Nat.zero_le k))

private theorem antideriv_mem_intervalPolySubmodule {k : ℕ} {q : ℝ → ℝ}
    (hq : q ∈ intervalPolySubmodule k) :
    (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, q t) ∈ intervalPolySubmodule (k + 1) := by
  rw [intervalPolySubmodule_def] at hq
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨j, hjk, rfl⟩
    rw [show (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, t ^ j) = ((j + 1 : ℝ)⁻¹) • fun x : ℝ ↦ x ^ (j + 1)
      from funext fun x ↦ by simp [integral_pow, zero_pow (Nat.succ_ne_zero j), div_eq_inv_mul]]
    exact Submodule.smul_mem _ _ (monomial_mem_intervalPolySubmodule (Nat.succ_le_succ hjk))
  · simp only [Pi.zero_apply, intervalIntegral.integral_zero]; exact Submodule.zero_mem _
  · intro f g hf hg ihf ihg
    have hc (u) (hu : u ∈ Submodule.span ℝ _) :=
      (contDiff_of_mem_intervalPolySubmodule (intervalPolySubmodule_def k ▸ hu)).continuous
    rw [show (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, (f + g) t) =
        (fun x ↦ ∫ t in (0 : ℝ)..x, f t) + fun x ↦ ∫ t in (0 : ℝ)..x, g t from funext fun x ↦
      intervalIntegral.integral_add ((hc f hf).intervalIntegrable 0 x)
        ((hc g hg).intervalIntegrable 0 x)]
    exact Submodule.add_mem _ ihf ihg
  · intro c f _ ihf
    rw [show (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, (c • f) t) = c • fun x ↦ ∫ t in (0 : ℝ)..x, f t
      from funext fun _ ↦ by simpa only [Pi.smul_apply] using intervalIntegral.integral_smul c f]
    exact Submodule.smul_mem _ c ihf

private theorem setIntegral_add_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) {g₁ g₂ : α → ℝ}
    (h₁ : IntegrableOn (fun x ↦ (g₁ x) ^ 2) s μ) (h₂ : IntegrableOn (fun x ↦ (g₂ x) ^ 2) s μ)
    (h₁₂ : IntegrableOn (fun x ↦ (g₁ x + g₂ x) ^ 2) s μ)
    {A B : ℝ} (hA : ∫ x in s, (g₁ x) ^ 2 ∂μ ≤ A) (hB : ∫ x in s, (g₂ x) ^ 2 ∂μ ≤ B) :
    ∫ x in s, (g₁ x + g₂ x) ^ 2 ∂μ ≤ 2 * A + 2 * B := by
  have hm := setIntegral_mono_on h₁₂ ((h₁.const_mul 2).add (h₂.const_mul 2)) hs fun x _ ↦ by
    change (g₁ x + g₂ x) ^ 2 ≤ 2 * (g₁ x) ^ 2 + 2 * (g₂ x) ^ 2
    nlinarith [sq_nonneg (g₁ x - g₂ x)]
  have ha := integral_add (h₁.const_mul 2) (h₂.const_mul 2)
  change ∫ x in s, (g₁ x + g₂ x) ^ 2 ∂μ ≤ ∫ x in s, (2 * (g₁ x) ^ 2 + 2 * (g₂ x) ^ 2) ∂μ at hm
  change ∫ x in s, (2 * (g₁ x) ^ 2 + 2 * (g₂ x) ^ 2) ∂μ =
    (∫ x in s, 2 * (g₁ x) ^ 2 ∂μ) + (∫ x in s, 2 * (g₂ x) ^ 2 ∂μ) at ha
  rw [ha, integral_const_mul, integral_const_mul] at hm; linarith

private theorem setIntegral_sub_setAverage_sq_le_unit :
    ∃ C > 0, ∀ (g : ℝ → ℝ), ContDiff ℝ 1 g →
      ∫ t in Ioo (0 : ℝ) 1, (g t - ⨍ s in Ioo (0 : ℝ) 1, g s) ^ 2 ≤
        C * ∫ t in Ioo (0 : ℝ) 1, (deriv g t) ^ 2 := by
  let Cpw : ℝ := (volume.real (Metric.ball (0 : ℝ) 1) *
      Metric.diam (Ioo (0 : ℝ) 1) ^ (Module.finrank ℝ ℝ + 1) / volume.real (Ioo (0 : ℝ) 1)) ^ 2
  refine ⟨Cpw + 1, by positivity, fun g hg ↦ ?_⟩
  have hpw := TauCeti.setIntegral_norm_sub_setAverage_sq_le_of_convex (μ := volume)
    (convex_Ioo 0 1) (Metric.isBounded_Ioo 0 1) hg subset_rfl
    (by simp [Real.volume_Ioo])
  simp_rw [Real.norm_eq_abs, sq_abs] at hpw
  exact (hpw.trans_eq (congrArg (Cpw * ·) (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
    by dsimp only; rw [← toSpanSingleton_deriv, ContinuousLinearMap.norm_toSpanSingleton,
      Real.norm_eq_abs, sq_abs])))).trans
    (mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _))

/-- Polynomial Taylor–Poincaré approximation on `(0, 1)` for smooth `f : ℝ → ℝ` up to order
  `m : ℕ` (`p = 0` when `m = 0`). -/
theorem exists_intervalPoly_iteratedDeriv_sub_sq_le :
    ∀ m : ℕ, ∃ C > 0, ∀ (f : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
      ∃ p : intervalPolySubmodule (m - 1),
        (m = 0 → p = 0) ∧
        ∀ r ≤ m,
          ∫ t in Ioo (0 : ℝ) 1, (iteratedDeriv r f t - iteratedDeriv r p.1 t) ^ 2 ≤
            C * ∫ t in Ioo (0 : ℝ) 1, (iteratedDeriv m f t) ^ 2
  | 0 => ⟨1, zero_lt_one, fun _ _ ↦ ⟨0, fun _ ↦ rfl, fun r hr ↦ by
      obtain rfl := Nat.le_zero.mp hr; simp⟩⟩
  | 1 => by
    obtain ⟨Cpw, _, hpw⟩ := setIntegral_sub_setAverage_sq_le_unit
    refine ⟨Cpw + 1, by positivity, fun f hf ↦
      ⟨⟨fun _ ↦ ⨍ s in Ioo (0 : ℝ) 1, f s, const_mem_intervalPolySubmodule _ 0⟩,
        fun h ↦ absurd h one_ne_zero, fun r hr ↦ ?_⟩⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
    · simpa only [iteratedDeriv_zero, iteratedDeriv_one] using (hpw f (hf.of_le (by simp))).trans
        (mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _))
    · simp only [iteratedDeriv_one, deriv_const, sub_zero]
      exact (le_of_eq (one_mul _).symm).trans
        (mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _))
  | m + 2 => by
    obtain ⟨Cm, _, ihm⟩ := exists_intervalPoly_iteratedDeriv_sub_sq_le (m + 1)
    obtain ⟨Cpw, hCpw, hpw⟩ := setIntegral_sub_setAverage_sq_le_unit
    refine ⟨(Cpw + 1) * Cm, by positivity, fun f hf ↦ ?_⟩
    obtain ⟨q, -, hq⟩ :=
      ihm (deriv f) (by simpa only [iteratedDeriv_one] using contDiff_iterDeriv 1 hf)
    let Q : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, q.1 t
    have hQ_mem : Q ∈ intervalPolySubmodule (m + 1) := antideriv_mem_intervalPolySubmodule q.2
    have hQ_cd : ContDiff ℝ (⊤ : ℕ∞) Q := contDiff_of_mem_intervalPolySubmodule hQ_mem
    have hQ_deriv : deriv Q = q.1 := funext fun x ↦
      (contDiff_of_mem_intervalPolySubmodule q.2).continuous.deriv_integral q.1 0 x
    let p_fun : ℝ → ℝ := fun x ↦ Q x + ⨍ s in Ioo (0 : ℝ) 1, (f s - Q s)
    have hp_deriv : deriv p_fun = q.1 := funext fun x ↦ by
      change deriv (fun y ↦ Q y + _) x = q.1 x; rw [deriv_add_const, hQ_deriv]
    refine ⟨⟨p_fun, Submodule.add_mem _ hQ_mem (const_mem_intervalPolySubmodule _ (m + 1))⟩,
      fun h ↦ by omega, fun r hr ↦ ?_⟩
    have hrhs : ∫ t in Ioo (0 : ℝ) 1, (iteratedDeriv (m + 1) (deriv f) t) ^ 2 =
        ∫ t in Ioo (0 : ℝ) 1, (iteratedDeriv (m + 2) f t) ^ 2 := by
      simp_rw [← iteratedDeriv_succ']
    have hint_nn : 0 ≤ ∫ t in Ioo (0 : ℝ) 1, (iteratedDeriv (m + 2) f t) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    cases r with
    | zero =>
      have h0 := hpw (fun x ↦ f x - Q x) ((hf.sub hQ_cd).of_le (by simp))
      rw [show (fun t ↦ (f t - Q t - ⨍ s in Ioo (0 : ℝ) 1, (f s - Q s)) ^ 2) =
          fun t ↦ (f t - p_fun t) ^ 2 from funext fun _ ↦ by dsimp only [p_fun]; ring_nf,
        show (fun t ↦ (deriv (fun x ↦ f x - Q x) t) ^ 2) = fun t ↦ (deriv f t - q.1 t) ^ 2 from
          funext fun t ↦ by
            change (deriv (f - Q) t) ^ 2 = _
            rw [deriv_sub (hf.differentiable (by simp)).differentiableAt
              (hQ_cd.differentiable (by simp)).differentiableAt, hQ_deriv]] at h0
      have hq0 := hq 0 (Nat.zero_le _); simp only [iteratedDeriv_zero] at hq0 ⊢; rw [hrhs] at hq0
      exact (h0.trans (mul_le_mul_of_nonneg_left hq0 hCpw.le)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith) hint_nn)
    | succ s =>
      have hqs := hq s (Nat.le_of_succ_le_succ hr); rw [hrhs] at hqs
      simp_rw [show ∀ t, iteratedDeriv (s + 1) f t - iteratedDeriv (s + 1) p_fun t =
          iteratedDeriv s (deriv f) t - iteratedDeriv s q.1 t from fun t ↦ by
        rw [iteratedDeriv_succ', iteratedDeriv_succ', hp_deriv]]
      exact hqs.trans (mul_le_mul_of_nonneg_right (by nlinarith) hint_nn)

/-- General `r`-th derivative `L^2((0, 1))` error bound for `intervalPolyProjCont zero_lt_one k`
  when `r ≤ m` and `m ≤ k + 1`. -/
theorem exists_iteratedDeriv_sub_intervalPolyProj_unit_sq_le (k r m : ℕ) (hrm : r ≤ m)
    (hmk : m ≤ k + 1) :
    ∃ C > 0, ∀ (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f),
      ∫ t in Ioo (0 : ℝ) 1,
          (iteratedDeriv r f t -
            iteratedDeriv r
              (intervalPolyProjCont zero_lt_one k f hf.continuous.continuousOn).1 t) ^ 2 ≤
        C * ∫ t in Ioo (0 : ℝ) 1, (iteratedDeriv m f t) ^ 2 := by
  obtain ⟨C₀, _, happrox⟩ := exists_intervalPoly_iteratedDeriv_sub_sq_le m
  obtain ⟨Cinv, hCinv, hinv⟩ := exists_iteratedDeriv_intervalPoly_unit_le k r
  refine ⟨2 * C₀ * (1 + Cinv), by positivity, fun f hf ↦ ?_⟩
  obtain ⟨p, -, hp⟩ := happrox f hf
  let pk : intervalPolySubmodule k := ⟨p.1, intervalPolySubmodule_mono (by omega) p.2⟩
  have hpk_cd := contDiff_of_mem_intervalPolySubmodule pk.2
  have hg_cont : ContinuousOn (f - pk.1) (Icc 0 1) :=
    hf.continuous.continuousOn.sub hpk_cd.continuous.continuousOn
  let qf := intervalPolyProjCont zero_lt_one k f hf.continuous.continuousOn
  let qg := intervalPolyProjCont zero_lt_one k (f - pk.1) hg_cont
  have hqg_eq : qg.1 = qf.1 - pk.1 := congrArg Subtype.val <|
    (intervalPolyProjCont_sub zero_lt_one k hf.continuous.continuousOn
      hpk_cd.continuous.continuousOn).trans
      (congrArg (qf - ·) (Subtype.ext (intervalPolyProjCont_of_mem zero_lt_one le_rfl pk)))
  have hqf_cd := contDiff_of_mem_intervalPolySubmodule qf.2
  have hqg_cd := contDiff_of_mem_intervalPolySubmodule qg.2
  have hB3 := hp 0 (Nat.zero_le m); simp only [iteratedDeriv_zero] at hB3
  have hB : ∫ t in Ioo (0 : ℝ) 1, (-iteratedDeriv r qg.1 t) ^ 2 ≤
      Cinv * C₀ * ∫ t in Ioo (0 : ℝ) 1, (iteratedDeriv m f t) ^ 2 := by
    simp only [neg_sq]
    exact (hinv qg).trans ((mul_le_mul_of_nonneg_left
      ((setIntegral_sq_intervalPolyProjCont_le zero_lt_one k hg_cont).trans hB3)
      hCinv.le).trans_eq (mul_assoc _ _ _).symm)
  have ha_cont :=
    (contDiff_iterDeriv r hf).continuous.sub (contDiff_iterDeriv r hpk_cd).continuous
  have hb_cont := (contDiff_iterDeriv r hqg_cd).continuous.neg
  rw [show (fun t ↦ (iteratedDeriv r f t - iteratedDeriv r qf.1 t) ^ 2) =
      fun t ↦ ((iteratedDeriv r f t - iteratedDeriv r p.1 t) + (-iteratedDeriv r qg.1 t)) ^ 2
    from funext fun t ↦ by
      have hd : iteratedDeriv r qg.1 t = iteratedDeriv r qf.1 t - iteratedDeriv r pk.1 t := by
        rw [hqg_eq]; exact iteratedDeriv_sub (hqf_cd.of_le (by simp)).contDiffAt
          (hpk_cd.of_le (by simp)).contDiffAt
      rw [hd]; change (_ : ℝ) = (iteratedDeriv r f t - iteratedDeriv r pk.1 t +
        -(iteratedDeriv r qf.1 t - iteratedDeriv r pk.1 t)) ^ 2; ring_nf]
  exact (setIntegral_add_sq_le measurableSet_Ioo (intUnitIoo_of_cont (ha_cont.pow 2))
    (intUnitIoo_of_cont (hb_cont.pow 2)) (intUnitIoo_of_cont ((ha_cont.add hb_cont).pow 2))
    (hp r hrm) hB).trans_eq (by ring)

/-- `L^2((0, 1))` error bound for `intervalPolyProjCont zero_lt_one k` (`m ≤ k + 1`). -/
theorem exists_sub_intervalPolyProj_unit_sq_le (k m : ℕ) (hmk : m ≤ k + 1) :
    ∃ C > 0, ∀ (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f),
      ∫ t in Ioo (0 : ℝ) 1,
          (f t - (intervalPolyProjCont zero_lt_one k f hf.continuous.continuousOn).1 t) ^ 2 ≤
        C * ∫ t in Ioo (0 : ℝ) 1, (iteratedDeriv m f t) ^ 2 :=
  let ⟨C, hC, h⟩ := exists_iteratedDeriv_sub_intervalPolyProj_unit_sq_le k 0 m (Nat.zero_le m) hmk
  ⟨C, hC, fun f hf ↦ by simpa only [iteratedDeriv_zero] using h f hf⟩

/-- First-derivative `L^2((0, 1))` error bound for `intervalPolyProjCont zero_lt_one k`
  (`1 ≤ m ≤ k + 1`). -/
theorem exists_deriv_sub_intervalPolyProj_unit_sq_le (k m : ℕ) (hm1 : 1 ≤ m)
    (hmk : m ≤ k + 1) :
    ∃ C > 0, ∀ (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f),
      ∫ t in Ioo (0 : ℝ) 1,
          (deriv f t -
            deriv (intervalPolyProjCont zero_lt_one k f hf.continuous.continuousOn).1 t) ^ 2 ≤
        C * ∫ t in Ioo (0 : ℝ) 1, (iteratedDeriv m f t) ^ 2 :=
  let ⟨C, hC, h⟩ := exists_iteratedDeriv_sub_intervalPolyProj_unit_sq_le k 1 m hm1 hmk
  ⟨C, hC, fun f hf ↦ by simpa only [iteratedDeriv_one] using h f hf⟩

/-- Second-derivative `L^2((0, 1))` error bound for `intervalPolyProjCont zero_lt_one k`
  (`2 ≤ m ≤ k + 1`). -/
theorem exists_iteratedDeriv_two_sub_intervalPolyProj_unit_sq_le (k m : ℕ) (hm2 : 2 ≤ m)
    (hmk : m ≤ k + 1) :
    ∃ C > 0, ∀ (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f),
      ∫ t in Ioo (0 : ℝ) 1,
          (iteratedDeriv 2 f t -
            iteratedDeriv 2
              (intervalPolyProjCont zero_lt_one k f hf.continuous.continuousOn).1 t) ^ 2 ≤
        C * ∫ t in Ioo (0 : ℝ) 1, (iteratedDeriv m f t) ^ 2 :=
  exists_iteratedDeriv_sub_intervalPolyProj_unit_sq_le k 2 m hm2 hmk

/-- Inverse-stability bound controlling `‖(π_k f)''‖_{L^2((0, 1))}^2` by
  `‖f'‖_{L^2((0, 1))}^2`. -/
theorem exists_iteratedDeriv_two_intervalPolyProj_unit_sq_le (k : ℕ) :
    ∃ C > 0, ∀ (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f),
      ∫ t in Ioo (0 : ℝ) 1,
          (iteratedDeriv 2
            (intervalPolyProjCont zero_lt_one k f hf.continuous.continuousOn).1 t) ^ 2 ≤
        C * ∫ t in Ioo (0 : ℝ) 1, (deriv f t) ^ 2 := by
  obtain ⟨C₁, hC₁, hinv⟩ := exists_iteratedDeriv_intervalPoly_unit_le k 1
  obtain ⟨C₂, _, hstab⟩ := exists_deriv_intervalPolyProj_unit_le k
  refine ⟨C₁ * C₂, by positivity, fun f hf ↦ ?_⟩
  let q := intervalPolyProjCont zero_lt_one k f hf.continuous.continuousOn
  let dq : intervalPolySubmodule k := ⟨deriv q.1,
    by simpa only [iteratedDeriv_one] using iteratedDeriv_mem_intervalPolySubmodule 1 q.2⟩
  rw [show (fun t ↦ (iteratedDeriv 2 q.1 t) ^ 2) = fun t ↦ (iteratedDeriv 1 dq.1 t) ^ 2 from
    funext fun t ↦ by change (iteratedDeriv (1 + 1) q.1 t) ^ 2 = _; rw [iteratedDeriv_succ']]
  exact (hinv dq).trans ((mul_le_mul_of_nonneg_left (hstab f (hf.of_le (by simp)))
    hC₁.le).trans_eq (mul_assoc _ _ _).symm)

end IntervalErrorBounds

/-! ### 2D Coordinatewise Slice Projections, Tensor Factorization & Directional Bounds -/

section TensorSliceProjection

/-- Coordinate-replacement map updating entry `dir` of `x : EuclideanSpace ℝ (Fin d)` to `t`. -/
def coordUpdate {d : ℕ} (dir : Fin d) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Function.update (WithLp.ofLp x) dir t)

/-- Explicit definition of `coordUpdate`. -/
theorem coordUpdate_def {d : ℕ} (dir : Fin d) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    coordUpdate dir x t = WithLp.toLp 2 (Function.update (WithLp.ofLp x) dir t) := by rfl

@[simp, grind =]
theorem coordUpdate_apply_same {d : ℕ} (dir : Fin d) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    coordUpdate dir x t dir = t := by rw [coordUpdate_def]; simp

@[simp, grind =]
theorem coordUpdate_apply_of_ne {d : ℕ} {dir j : Fin d} (h : j ≠ dir)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : coordUpdate dir x t j = x j := by
  rw [coordUpdate_def]; simp [h]

@[simp, grind =]
theorem coordUpdate_self {d : ℕ} (dir : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordUpdate dir x (x dir) = x := by ext j; by_cases hj : j = dir <;> simp [hj]

@[simp, grind =]
theorem coordUpdate_idem {d : ℕ} (dir : Fin d) (x : EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    coordUpdate dir (coordUpdate dir x s) t = coordUpdate dir x t := by
  ext j; by_cases hj : j = dir <;> simp [hj]

private theorem coordUpdate_eq_add_single {d : ℕ} (dir : Fin d) (x : EuclideanSpace ℝ (Fin d))
    (t : ℝ) : coordUpdate dir x t = x + (t - x dir) • EuclideanSpace.single dir 1 := by
  ext j; by_cases hj : j = dir <;> simp [hj]

/-- Joint smoothness of `(x, t) ↦ coordUpdate dir x t`. -/
theorem contDiff_coordUpdate {d : ℕ} (dir : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ coordUpdate dir p.1 p.2) := by
  rw [show (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ coordUpdate dir p.1 p.2) = fun p ↦ p.1 +
      (p.2 - EuclideanSpace.proj (𝕜 := ℝ) dir p.1) • EuclideanSpace.single dir (1 : ℝ) from
    funext fun p ↦ coordUpdate_eq_add_single dir p.1 p.2]
  exact contDiff_fst.add
    ((contDiff_snd.sub ((EuclideanSpace.proj (𝕜 := ℝ) dir).contDiff.comp contDiff_fst)).smul
      contDiff_const)

private theorem deriv_slice_eq_partialDeriv {d : ℕ} (dir : Fin d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Differentiable ℝ g)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    deriv (fun s ↦ g (coordUpdate dir x s)) t =
      PaperLib.Analysis.PDE.partialDeriv dir g (coordUpdate dir x t) := by
  have hupd : HasDerivAt (fun s ↦ coordUpdate dir x s) (EuclideanSpace.single dir 1) t := by
    rw [show (fun s ↦ coordUpdate dir x s) = fun s ↦ x + (s - x dir) •
      EuclideanSpace.single dir (1 : ℝ) from funext (coordUpdate_eq_add_single dir x)]
    simpa using ((hasDerivAt_id t).sub_const (x dir)).smul_const
      (EuclideanSpace.single dir (1 : ℝ)) |>.const_add x
  rw [PaperLib.Analysis.PDE.partialDeriv_apply]
  exact ((hg (coordUpdate dir x t)).hasFDerivAt.comp_hasDerivAt t hupd).deriv

private theorem partialDeriv_comp_coordUpdate_of_ne {d : ℕ} {dir other : Fin d}
    (h_ne : other ≠ dir) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Differentiable ℝ g)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    PaperLib.Analysis.PDE.partialDeriv other (fun y ↦ g (coordUpdate dir y t)) x =
      PaperLib.Analysis.PDE.partialDeriv other g (coordUpdate dir x t) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.id ℝ _ -
      (EuclideanSpace.proj (𝕜 := ℝ) dir).smulRight (EuclideanSpace.single dir (1 : ℝ))
  have hφ : ∀ y, coordUpdate dir y t = L y + t • EuclideanSpace.single dir (1 : ℝ) := fun y ↦ by
    rw [coordUpdate_eq_add_single]
    simp only [L, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.coe_proj, sub_smul]; abel
  have hcomp : HasFDerivAt (fun y ↦ g (coordUpdate dir y t))
      ((fderiv ℝ g (coordUpdate dir x t)).comp L) x :=
    (hg (coordUpdate dir x t)).hasFDerivAt.comp x ((funext hφ).symm ▸ L.hasFDerivAt.add_const _)
  change (fderiv ℝ (fun y ↦ g (coordUpdate dir y t)) x) (EuclideanSpace.single other 1) = _
  rw [PaperLib.Analysis.PDE.partialDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    show L (EuclideanSpace.single other 1) = EuclideanSpace.single other 1 by simp [L, h_ne]]

/-- Iterated partial derivative `∂_{dir}^r g` along coordinate `dir : Fin 2` on
  `EuclideanSpace ℝ (Fin 2)`. -/
def iteratedCoordDeriv (dir : Fin 2) :
    ℕ → (EuclideanSpace ℝ (Fin 2) → ℝ) → (EuclideanSpace ℝ (Fin 2) → ℝ)
  | 0, g => g
  | r + 1, g => PaperLib.Analysis.PDE.partialDeriv dir (iteratedCoordDeriv dir r g)

@[simp, grind =]
theorem iteratedCoordDeriv_zero (dir : Fin 2) (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    iteratedCoordDeriv dir 0 g = g := by rfl

@[simp, grind =]
theorem iteratedCoordDeriv_succ (dir : Fin 2) (r : ℕ) (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    iteratedCoordDeriv dir (r + 1) g =
      PaperLib.Analysis.PDE.partialDeriv dir (iteratedCoordDeriv dir r g) := by rfl

/-- Preservation of `C^∞` smoothness under `iteratedCoordDeriv`. -/
theorem contDiff_iteratedCoordDeriv (dir : Fin 2) :
    ∀ (r : ℕ) {g : EuclideanSpace ℝ (Fin 2) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g →
      ContDiff ℝ (⊤ : ℕ∞) (iteratedCoordDeriv dir r g)
  | 0, _, hg => by simpa only [iteratedCoordDeriv_zero] using hg
  | r + 1, _, hg => by
    rw [iteratedCoordDeriv_succ]
    exact ContDiff.partialDeriv (contDiff_iteratedCoordDeriv dir r hg) (by simp) dir

private theorem iteratedDeriv_slice_eq_iteratedCoordDeriv (dir : Fin 2) :
    ∀ (r : ℕ) {g : EuclideanSpace ℝ (Fin 2) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g →
      ∀ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
        iteratedDeriv r (fun s ↦ g (coordUpdate dir x s)) t =
          iteratedCoordDeriv dir r g (coordUpdate dir x t)
  | 0, _, _, _, _ => by simp
  | r + 1, g, hg, x, t => by
    rw [iteratedDeriv_succ,
      show iteratedDeriv r (fun s ↦ g (coordUpdate dir x s)) =
          fun s ↦ iteratedCoordDeriv dir r g (coordUpdate dir x s) from
        funext (iteratedDeriv_slice_eq_iteratedCoordDeriv dir r hg x),
      deriv_slice_eq_partialDeriv dir ((contDiff_iteratedCoordDeriv dir r hg).differentiable
        (by simp)) x t, iteratedCoordDeriv_succ]

/-- Fiberwise identification of `iteratedCoordDeriv dir r g x` with the 1D `r`-th derivative
  along `t ↦ g (coordUpdate dir x t)` evaluated at `x dir`. -/
theorem iteratedCoordDeriv_eq_iteratedDeriv_coordUpdate (dir : Fin 2) (r : ℕ)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (x : EuclideanSpace ℝ (Fin 2)) :
    iteratedCoordDeriv dir r g x =
      iteratedDeriv r (fun t ↦ g (coordUpdate dir x t)) (x dir) := by
  have h := iteratedDeriv_slice_eq_iteratedCoordDeriv dir r hg x (x dir)
  rw [coordUpdate_self] at h; exact h.symm

private theorem contDiff_partialDeriv_top {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (dir : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (PaperLib.Analysis.PDE.partialDeriv dir g) :=
  ContDiff.partialDeriv hg (by simp) dir

private theorem partialDeriv_add_top {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h₁ : ContDiff ℝ (⊤ : ℕ∞) g₁) (h₂ : ContDiff ℝ (⊤ : ℕ∞) g₂) (dir : Fin 2) :
    PaperLib.Analysis.PDE.partialDeriv dir (fun y ↦ g₁ y + g₂ y) =
      fun y ↦ PaperLib.Analysis.PDE.partialDeriv dir g₁ y +
        PaperLib.Analysis.PDE.partialDeriv dir g₂ y :=
  funext fun _ ↦ PaperLib.Analysis.PDE.partialDeriv_add dir
    (h₁.differentiable (by simp)).differentiableAt (h₂.differentiable (by simp)).differentiableAt

private theorem partialDeriv_sub_top {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h₁ : ContDiff ℝ (⊤ : ℕ∞) g₁) (h₂ : ContDiff ℝ (⊤ : ℕ∞) g₂) (dir : Fin 2) :
    PaperLib.Analysis.PDE.partialDeriv dir (fun y ↦ g₁ y - g₂ y) =
      fun y ↦ PaperLib.Analysis.PDE.partialDeriv dir g₁ y -
        PaperLib.Analysis.PDE.partialDeriv dir g₂ y :=
  funext fun _ ↦ PaperLib.Analysis.PDE.partialDeriv_sub dir
    (h₁.differentiable (by simp)).differentiableAt (h₂.differentiable (by simp)).differentiableAt

/-- 1D coordinatewise `L^2((0, 1))`-orthogonal polynomial projection along coordinate `dir` on
  `EuclideanSpace ℝ (Fin 2)`. -/
def coordSliceProj (dir : Fin 2) (k : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (_hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ (intervalPolyLpSubmodule 0 1 k)),
    (∫ t in Ioo (0 : ℝ) 1,
        f (coordUpdate dir x t) * (intervalPolyBasis zero_lt_one k i).1 t) *
      (intervalPolyBasis zero_lt_one k i).1 (x dir)

/-- Unapplied definition of `coordSliceProj`. -/
theorem coordSliceProj_def (dir : Fin 2) (k : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    coordSliceProj dir k f hf = fun x ↦
      ∑ i : Fin (Module.finrank ℝ (intervalPolyLpSubmodule 0 1 k)),
        (∫ t in Ioo (0 : ℝ) 1,
            f (coordUpdate dir x t) * (intervalPolyBasis zero_lt_one k i).1 t) *
          (intervalPolyBasis zero_lt_one k i).1 (x dir) := by ext x; rfl

@[simp, grind =]
theorem coordSliceProj_apply (dir : Fin 2) (k : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : EuclideanSpace ℝ (Fin 2)) :
    coordSliceProj dir k f hf x =
      ∑ i : Fin (Module.finrank ℝ (intervalPolyLpSubmodule 0 1 k)),
        (∫ t in Ioo (0 : ℝ) 1,
            f (coordUpdate dir x t) * (intervalPolyBasis zero_lt_one k i).1 t) *
          (intervalPolyBasis zero_lt_one k i).1 (x dir) := by rfl

private theorem contDiff_sliceKernel (dir : Fin 2) (k : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin (Module.finrank ℝ (intervalPolyLpSubmodule 0 1 k))) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      f (coordUpdate dir p.1 p.2) * (intervalPolyBasis zero_lt_one k i).1 p.2) :=
  (hf.comp (contDiff_coordUpdate dir)).mul
    ((contDiff_of_mem_intervalPolySubmodule (intervalPolyBasis zero_lt_one k i).2).comp
      contDiff_snd)

private theorem contDiff_sliceIntegral {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : H → ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∫ t in Ioo (0 : ℝ) 1, F x t) :=
  contDiffOn_univ.mp (hF.contDiffOn.parametric_integral isOpen_univ isCompact_Icc
    Ioo_subset_Icc_self (by simp [Real.volume_Ioo]))

/-- `C^∞` smoothness of `coordSliceProj dir k f hf`. -/
theorem contDiff_coordSliceProj (dir : Fin 2) (k : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (coordSliceProj dir k f hf) := by
  rw [coordSliceProj_def]
  refine ContDiff.sum fun i _ ↦ ?_
  exact (contDiff_sliceIntegral (F := fun y t ↦ f (coordUpdate dir y t) *
      (intervalPolyBasis zero_lt_one k i).1 t) (contDiff_sliceKernel dir k f hf i)).mul
    ((contDiff_of_mem_intervalPolySubmodule (intervalPolyBasis zero_lt_one k i).2).comp
      (EuclideanSpace.proj (𝕜 := ℝ) dir).contDiff)

/-- Slice agreement: restricting `coordSliceProj dir k f hf` to the `dir`-fiber through `x`
  recovers the 1D orthogonal polynomial projection `intervalPolyProjCont zero_lt_one k`. -/
theorem coordSliceProj_coordUpdate (dir : Fin 2) (k : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    coordSliceProj dir k f hf (coordUpdate dir x s) =
      (intervalPolyProjCont zero_lt_one k (fun t ↦ f (coordUpdate dir x t))
        ((hf.comp ((contDiff_coordUpdate dir).comp
          (contDiff_const.prodMk contDiff_id))).continuous.continuousOn)).1 s := by
  rw [coordSliceProj_apply, intervalPolyProjCont_eq_sum_basis]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [coordUpdate_idem, coordUpdate_apply_same]

/-- Subtraction linearity of `coordSliceProj`. -/
theorem coordSliceProj_sub (dir : Fin 2) (k : ℕ) {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    coordSliceProj dir k (fun x ↦ f x - g x) (hf.sub hg) =
      fun x ↦ coordSliceProj dir k f hf x - coordSliceProj dir k g hg x := by
  ext x; simp only [coordSliceProj_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb :=
    (contDiff_of_mem_intervalPolySubmodule (intervalPolyBasis zero_lt_one k i).2).continuous
  have hux : Continuous (fun t : ℝ ↦ coordUpdate dir x t) :=
    (contDiff_coordUpdate dir).continuous.comp (continuous_const.prodMk continuous_id)
  have hf_int : IntegrableOn
      (fun t ↦ f (coordUpdate dir x t) * (intervalPolyBasis zero_lt_one k i).1 t)
      (Ioo (0 : ℝ) 1) volume := intUnitIoo_of_cont ((hf.continuous.comp hux).mul hb)
  have hg_int : IntegrableOn
      (fun t ↦ g (coordUpdate dir x t) * (intervalPolyBasis zero_lt_one k i).1 t)
      (Ioo (0 : ℝ) 1) volume := intUnitIoo_of_cont ((hg.continuous.comp hux).mul hb)
  rw [show (fun t ↦ (f (coordUpdate dir x t) - g (coordUpdate dir x t)) *
      (intervalPolyBasis zero_lt_one k i).1 t) = fun t ↦
        f (coordUpdate dir x t) * (intervalPolyBasis zero_lt_one k i).1 t -
          g (coordUpdate dir x t) * (intervalPolyBasis zero_lt_one k i).1 t from
    funext fun _ ↦ sub_mul _ _ _, integral_sub hf_int hg_int, sub_mul]

/-- Commutation of `coordSliceProj dir k` with transverse partial differentiation along
  `other ≠ dir`. -/
theorem partialDeriv_coordSliceProj_of_ne {dir other : Fin 2} (h_ne : other ≠ dir) (k : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    PaperLib.Analysis.PDE.partialDeriv other (coordSliceProj dir k f hf) =
      coordSliceProj dir k (PaperLib.Analysis.PDE.partialDeriv other f)
        (ContDiff.partialDeriv hf (by simp) other) := by
  ext x; rw [coordSliceProj_def, coordSliceProj_apply]
  have hI_cd : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun y ↦
      ∫ t in Ioo (0 : ℝ) 1, f (coordUpdate dir y t) * (intervalPolyBasis zero_lt_one k i).1 t) :=
    fun i ↦ contDiff_sliceIntegral
      (F := fun y t ↦ f (coordUpdate dir y t) * (intervalPolyBasis zero_lt_one k i).1 t)
      (contDiff_sliceKernel dir k f hf i)
  have hB_cd : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (intervalPolyBasis zero_lt_one k i).1 (y dir)) := fun i ↦
    (contDiff_of_mem_intervalPolySubmodule (intervalPolyBasis zero_lt_one k i).2).comp
      (EuclideanSpace.proj (𝕜 := ℝ) dir).contDiff
  change PaperLib.Analysis.PDE.partialDeriv other (fun y ↦ ∑ i, _) x = _
  rw [PaperLib.Analysis.PDE.partialDeriv_sum Finset.univ other fun i _ ↦
    (((hI_cd i).mul (hB_cd i)).differentiable (by simp)).differentiableAt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let F : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
    fun y t ↦ f (coordUpdate dir y t) * (intervalPolyBasis zero_lt_one k i).1 t
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F.uncurry := contDiff_sliceKernel dir k f hf i
  let I : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ∫ t in Ioo (0 : ℝ) 1, F y t
  let B : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (intervalPolyBasis zero_lt_one k i).1 (y dir)
  change PaperLib.Analysis.PDE.partialDeriv other (fun y ↦ I y * B y) x = _
  rw [PaperLib.Analysis.PDE.partialDeriv_fun_mul other
    ((hI_cd i).differentiable (by simp)).differentiableAt
    ((hB_cd i).differentiable (by simp)).differentiableAt]
  have hB_zero : PaperLib.Analysis.PDE.partialDeriv other B x = 0 := by
    have hb := contDiff_of_mem_intervalPolySubmodule (intervalPolyBasis zero_lt_one k i).2
    have hcomp : HasFDerivAt B
        ((fderiv ℝ (intervalPolyBasis zero_lt_one k i).1 (x dir)).comp
          (EuclideanSpace.proj (𝕜 := ℝ) dir)) x :=
      ((hb.differentiable (by simp)) (x dir)).hasFDerivAt.comp x
        (EuclideanSpace.proj (𝕜 := ℝ) dir).hasFDerivAt
    change (fderiv ℝ B x) (EuclideanSpace.single other 1) = 0
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
      show EuclideanSpace.proj (𝕜 := ℝ) dir (EuclideanSpace.single other (1 : ℝ)) = 0 by
        simp [h_ne.symm], map_zero]
  rw [hB_zero, mul_zero, add_zero]; congr 1
  have hI_fderiv : HasFDerivAt I (∫ t in Ioo (0 : ℝ) 1, fderiv ℝ (fun y ↦ F y t) x) x :=
    hasFDerivAt_integral_of_contDiffOn Filter.univ_mem isCompact_Icc
      (by simp [Real.volume_Ioo]) Ioo_subset_Icc_self (hF_cd.of_le (by simp)).contDiffOn
  have hF'_cont : Continuous (fun t : ℝ ↦ fderiv ℝ (fun y ↦ F y t) x) := by
    have hfd_eq : (fun t : ℝ ↦ fderiv ℝ (fun y ↦ F y t) x) = fun t ↦
        (fderiv ℝ F.uncurry (x, t)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) := by
      ext t v
      have hinl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y, t))
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) x := by
        rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y, t)) = fun y ↦
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ y) + (0, t) from
          funext fun _ ↦ by ext <;> simp]
        exact (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt.add_const _
      exact DFunLike.congr_fun
        (((hF_cd.differentiable (by simp)).differentiableAt).hasFDerivAt.comp x hinl).fderiv v
    rw [hfd_eq]
    exact ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2) × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)).continuous.comp
      ((hF_cd.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id))
  rw [PaperLib.Analysis.PDE.partialDeriv_apply, hI_fderiv.fderiv, ContinuousLinearMap.integral_apply
    (hF'_cont.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self)]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  change PaperLib.Analysis.PDE.partialDeriv other (fun y ↦ f (coordUpdate dir y t) *
      (intervalPolyBasis zero_lt_one k i).1 t) x = _
  have hg_diff : Differentiable ℝ (fun y ↦ f (coordUpdate dir y t)) :=
    (hf.comp ((contDiff_coordUpdate dir).comp (contDiff_id.prodMk contDiff_const))).differentiable
      (by simp)
  rw [PaperLib.Analysis.PDE.partialDeriv_fun_mul other hg_diff.differentiableAt
    (differentiableAt_const _),
    PaperLib.Analysis.PDE.partialDeriv_const, mul_zero, add_zero,
    partialDeriv_comp_coordUpdate_of_ne h_ne (hf.differentiable (by simp))]

/-! #### Fubini & Slice Infrastructure on `Q₀ = (0, 1)²` -/

private abbrev unitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set (EuclideanSpace ℝ (Fin 2)))

private def pairToEuclid2 (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p.1, p.2]

private theorem contDiff_pairToEuclid2 : ContDiff ℝ (⊤ : ℕ∞) pairToEuclid2 := by
  rw [show pairToEuclid2 = fun p : ℝ × ℝ ↦ p.1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      p.2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from funext fun p ↦ by
    ext i; fin_cases i <;> simp [pairToEuclid2]]
  exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)

private theorem intUnitSq_of_cont {G : EuclideanSpace ℝ (Fin 2) → ℝ} (hG : Continuous G) :
    IntegrableOn G unitSquare volume :=
  hG.continuousOn.integrableOn_compact (PaperLib.Analysis.PDE.isCompact_euclideanBox 0
    (WithLp.toLp 2 (1 : Fin 2 → ℝ))) |>.mono_set fun _ hx i ↦
      ⟨((mem_openBox_iff.mp hx) i).1.le, ((mem_openBox_iff.mp hx) i).2.le⟩

private theorem intUnitProd_of_cont {H : ℝ × ℝ → ℝ} (hH : Continuous H) :
    IntegrableOn H (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (volume.prod volume) :=
  hH.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) |>.mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

private theorem setIntegral_unitSquare_eq_iterated {G : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hG : Continuous G) :
    ∫ x in unitSquare, G x =
      ∫ s in Ioo (0 : ℝ) 1, ∫ t in Ioo (0 : ℝ) 1, G (WithLp.toLp 2 ![s, t]) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.toMeasurableEquiv).trans
      MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e.symm volume volume :=
    ((PiLp.volume_preserving_ofLp (Fin 2)).trans (volume_preserving_finTwoArrow ℝ)).symm e
  have hpre : e.symm ⁻¹' unitSquare = Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    ext ⟨s, t⟩; simp [unitSquare, mem_openBox_iff, Fin.forall_fin_two]; rfl
  rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding G, hpre]
  exact setIntegral_prod (fun p : ℝ × ℝ ↦ G (pairToEuclid2 p))
    (intUnitProd_of_cont (hG.comp contDiff_pairToEuclid2.continuous))

private def dirSliceBase (dir : Fin 2) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if dir = 0 then WithLp.toLp 2 ![0, s] else WithLp.toLp 2 ![s, 0]

private theorem setIntegral_unitSquare_eq_dir_slice (dir : Fin 2)
    {G : EuclideanSpace ℝ (Fin 2) → ℝ} (hG : Continuous G) :
    ∫ x in unitSquare, G x =
      ∫ s in Ioo (0 : ℝ) 1, ∫ t in Ioo (0 : ℝ) 1, G (coordUpdate dir (dirSliceBase dir s) t) := by
  have hFub := setIntegral_unitSquare_eq_iterated hG
  fin_cases dir
  · rw [(hFub.trans (setIntegral_prod _
        (intUnitProd_of_cont (hG.comp contDiff_pairToEuclid2.continuous))).symm).trans
      ((setIntegral_prod_swap (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1)
        (fun p : ℝ × ℝ ↦ G (pairToEuclid2 p)) (μ := volume) (ν := volume)).symm.trans
        (setIntegral_prod (fun p : ℝ × ℝ ↦ G (pairToEuclid2 p.swap))
          (intUnitProd_of_cont
            (hG.comp (contDiff_pairToEuclid2.continuous.comp continuous_swap)))))]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦
      setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
        congr 1; ext j; fin_cases j <;> simp [dirSliceBase, coordUpdate, pairToEuclid2]
  · rw [hFub]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦
      setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
        congr 1; ext j; fin_cases j <;> simp [dirSliceBase, coordUpdate]

private theorem tensor_prod_mem_coordPolySubmodule {dir other : Fin 2} (h_ne : other ≠ dir)
    {k : ℕ} {p₁ p₂ : ℝ → ℝ} (hp₁ : p₁ ∈ intervalPolySubmodule k)
    (hp₂ : p₂ ∈ intervalPolySubmodule k) :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ p₁ (x dir) * p₂ (x other)) ∈
      coordPolySubmodule (fun _ : Fin 2 ↦ k) := by
  rw [intervalPolySubmodule_def] at hp₁ hp₂
  have hz : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) ∈
      coordPolySubmodule (fun _ : Fin 2 ↦ k) := (coordPolySubmodule (fun _ : Fin 2 ↦ k)).zero_mem
  refine Submodule.span_induction ?_ (by simpa only [Pi.zero_apply, zero_mul] using hz) ?_ ?_ hp₁
  · rintro _ ⟨j₁, hj₁, rfl⟩
    refine Submodule.span_induction ?_ (by simpa only [Pi.zero_apply, mul_zero] using hz) ?_ ?_
      hp₂
    · rintro _ ⟨j₂, hj₂, rfl⟩
      let α : Fin 2 → ℕ := fun l ↦ if l = dir then j₁ else j₂
      rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x dir) ^ j₁ * (x other) ^ j₂) = monomialFun α
        from funext fun x ↦ by
          rw [monomialFun_def, Fin.prod_univ_two]
          fin_cases dir <;> fin_cases other <;> simp_all [α, mul_comm]]
      exact monomialFun_mem_coordPolySubmodule (fun l ↦ by dsimp [α]; split_ifs <;> assumption)
    · intro g₁ g₂ _ _ ih₁ ih₂
      convert Submodule.add_mem _ ih₁ ih₂ using 1; ext _; simp [mul_add]
    · intro c g _ ih
      convert Submodule.smul_mem _ c ih using 1
      ext _; simp [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  · intro f₁ f₂ _ _ ih₁ ih₂
    convert Submodule.add_mem _ ih₁ ih₂ using 1; ext _; simp [add_mul]
  · intro c f _ ih
    convert Submodule.smul_mem _ c ih using 1
    ext _; simp [Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem comp_coordSliceProj_mem_coordPolySubmodule {dir other : Fin 2}
    (h_ne : other ≠ dir) (k : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    coordSliceProj dir k (coordSliceProj other k f hf)
        (contDiff_coordSliceProj other k f hf) ∈
      coordPolySubmodule (fun _ : Fin 2 ↦ k) := by
  have heq : coordSliceProj dir k (coordSliceProj other k f hf)
        (contDiff_coordSliceProj other k f hf) =
      ∑ i, ∑ j, (∫ s in Ioo (0 : ℝ) 1,
          (∫ t in Ioo (0 : ℝ) 1, f (coordUpdate other (coordUpdate dir 0 s) t) *
            (intervalPolyBasis zero_lt_one k j).1 t) * (intervalPolyBasis zero_lt_one k i).1 s) •
        fun x : EuclideanSpace ℝ (Fin 2) ↦
          (intervalPolyBasis zero_lt_one k i).1 (x dir) *
            (intervalPolyBasis zero_lt_one k j).1 (x other) := by
    ext x; simp only [coordSliceProj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi :=
      (contDiff_of_mem_intervalPolySubmodule (intervalPolyBasis zero_lt_one k i).2).continuous
    have hcc : ∀ y s t,
        coordUpdate other (coordUpdate dir y s) t = coordUpdate other (coordUpdate dir 0 s) t :=
      fun y s t ↦ by
        ext l; fin_cases dir <;> fin_cases other <;> fin_cases l <;> simp_all [coordUpdate]
    simp_rw [show ∀ s, (∑ j, (∫ t in Ioo (0 : ℝ) 1,
          f (coordUpdate other (coordUpdate dir x s) t) *
            (intervalPolyBasis zero_lt_one k j).1 t) *
          (intervalPolyBasis zero_lt_one k j).1 ((coordUpdate dir x s) other)) *
          (intervalPolyBasis zero_lt_one k i).1 s =
        ∑ j, ((∫ t in Ioo (0 : ℝ) 1, f (coordUpdate other (coordUpdate dir 0 s) t) *
          (intervalPolyBasis zero_lt_one k j).1 t) * (intervalPolyBasis zero_lt_one k i).1 s) *
          (intervalPolyBasis zero_lt_one k j).1 (x other) from fun s ↦ by
      rw [coordUpdate_apply_of_ne h_ne, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [hcc x s]; ring]
    have hint_j : ∀ j ∈ Finset.univ, Integrable (fun s ↦
        ((∫ t in Ioo (0 : ℝ) 1, f (coordUpdate other (coordUpdate dir 0 s) t) *
              (intervalPolyBasis zero_lt_one k j).1 t) *
            (intervalPolyBasis zero_lt_one k i).1 s) *
          (intervalPolyBasis zero_lt_one k j).1 (x other)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      fun j _ ↦ (intUnitIoo_of_cont (((contDiff_sliceIntegral
        (F := fun s t ↦ f (coordUpdate other (coordUpdate dir 0 s) t) *
          (intervalPolyBasis zero_lt_one k j).1 t)
        ((hf.comp ((contDiff_coordUpdate other).comp
          (((contDiff_coordUpdate dir).comp (contDiff_const.prodMk contDiff_fst)).prodMk
            contDiff_snd))).mul
          ((contDiff_of_mem_intervalPolySubmodule (intervalPolyBasis zero_lt_one k j).2).comp
            contDiff_snd))).continuous.mul hbi).mul continuous_const)).integrable
    rw [integral_finsetSum Finset.univ hint_j, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_mul_const]; ring
  rw [heq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (tensor_prod_mem_coordPolySubmodule h_ne
      (intervalPolyBasis zero_lt_one k i).2 (intervalPolyBasis zero_lt_one k j).2)

private theorem integral_coordSliceProj_mul_monomial (dir : Fin 2) (k : ℕ)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (α : Fin 2 → ℕ)
    (hα : α dir ≤ k) :
    ∫ x in unitSquare, coordSliceProj dir k g hg x * monomialFun α x =
      ∫ x in unitSquare, g x * monomialFun α x := by
  change ∫ x in unitSquare, ((coordSliceProj dir k g hg) * (monomialFun α)) x =
    ∫ x in unitSquare, (g * (monomialFun α)) x
  rw [setIntegral_unitSquare_eq_dir_slice dir
      ((contDiff_coordSliceProj dir k g hg).continuous.mul (contDiff_monomialFun α).continuous),
    setIntegral_unitSquare_eq_dir_slice dir
      (hg.continuous.mul (contDiff_monomialFun α).continuous)]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  let other : Fin 2 := if dir = 0 then 1 else 0
  have hmon : ∀ t : ℝ, monomialFun α (coordUpdate dir (dirSliceBase dir s) t) =
      s ^ (α other) * t ^ (α dir) := fun t ↦ by
    rw [monomialFun_def, Fin.prod_univ_two]
    fin_cases dir <;> simp [other, dirSliceBase, mul_comm]
  simp_rw [show ∀ t : ℝ, ((coordSliceProj dir k g hg) * monomialFun α)
        (coordUpdate dir (dirSliceBase dir s) t) =
      s ^ (α other) * ((intervalPolyProjCont zero_lt_one k
        (fun τ ↦ g (coordUpdate dir (dirSliceBase dir s) τ))
        ((hg.comp ((contDiff_coordUpdate dir).comp
          (contDiff_const.prodMk contDiff_id))).continuous.continuousOn)).1 t * t ^ (α dir))
    from fun t ↦ by
      change coordSliceProj dir k g hg (coordUpdate dir (dirSliceBase dir s) t) *
        monomialFun α (coordUpdate dir (dirSliceBase dir s) t) = _
      rw [coordSliceProj_coordUpdate, hmon t]; ring,
    show ∀ t : ℝ, (g * monomialFun α) (coordUpdate dir (dirSliceBase dir s) t) =
      s ^ (α other) * (g (coordUpdate dir (dirSliceBase dir s) t) * t ^ (α dir)) from fun t ↦ by
      change g (coordUpdate dir (dirSliceBase dir s) t) *
        monomialFun α (coordUpdate dir (dirSliceBase dir s) t) = _; rw [hmon t]; ring,
    integral_const_mul]
  exact congrArg (s ^ (α other) * ·)
    (integral_intervalPolyProjCont_mul zero_lt_one k _ (monomial_mem_intervalPolySubmodule hα))

/-- Tensor-product factorization of the 2D `L^2((0, 1)^2)`-orthogonal polynomial projection onto
  `coordPolySubmodule (fun _ ↦ k)` as the composition of 1D slice projections along `dir` and
  `other` (`other ≠ dir`). -/
theorem coordPolyProj_unitSquare_eq_coordSliceProj {dir other : Fin 2} (h_ne : other ≠ dir)
    (k : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    (coordPolyProj (a := (0 : Fin 2 → ℝ)) (b := (1 : Fin 2 → ℝ)) (fun _ ↦ zero_lt_one)
      (fun _ ↦ k)
      (TauCeti.Wkp.value 0
        (smoothToWkp (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ))
          (isBounded_openBox 0 1) 0 f hf))).1 =
      coordSliceProj dir k (coordSliceProj other k f hf)
        (contDiff_coordSliceProj other k f hf) := by
  let Q₀ := openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)
  let u := TauCeti.Wkp.value 0 (smoothToWkp Q₀ (isBounded_openBox 0 1) 0 f hf)
  let r : coordPolySubmodule (fun _ : Fin 2 ↦ k) :=
    ⟨coordSliceProj dir k (coordSliceProj other k f hf) (contDiff_coordSliceProj other k f hf),
      comp_coordSliceProj_mem_coordPolySubmodule h_ne k f hf⟩
  suffices hr : r = coordPolyProj (fun _ ↦ zero_lt_one) (fun _ ↦ k) u from
    (congrArg Subtype.val hr).symm
  refine eq_coordPolyProj_of_integral_eq (fun _ ↦ zero_lt_one) (fun _ ↦ k) u r fun q hq ↦ ?_
  have hu_eq : ∫ x in unitSquare, u x * q x = ∫ x in unitSquare, f x * q x := by
    refine integral_congr_ae ?_
    filter_upwards [value_smoothToWkp_ae Q₀ (isBounded_openBox 0 1) 0 f hf] with x hx; rw [hx]
  change ∫ x in unitSquare, r.1 x * q x = ∫ x in unitSquare, u x * q x; rw [hu_eq]
  have hr_cont := (contDiff_of_mem_coordPolySubmodule r.2).continuous
  rw [coordPolySubmodule_def] at hq
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hq
  · rintro _ ⟨α, hα, rfl⟩
    exact (integral_coordSliceProj_mul_monomial dir k (coordSliceProj other k f hf)
      (contDiff_coordSliceProj other k f hf) α (hα dir)).trans
      (integral_coordSliceProj_mul_monomial other k f hf α (hα other))
  · intro q₁ q₂ hq₁ hq₂ ih₁ ih₂
    have hc (w) (hw : w ∈ Submodule.span ℝ _) :=
      (contDiff_of_mem_coordPolySubmodule
        (coordPolySubmodule_def (fun _ : Fin 2 ↦ k) ▸ hw)).continuous
    change ∫ x in unitSquare, r.1 x * (q₁ + q₂) x = ∫ x in unitSquare, f x * (q₁ + q₂) x
    rw [show (fun x ↦ r.1 x * (q₁ + q₂) x) = (fun x ↦ r.1 x * q₁ x) + fun x ↦ r.1 x * q₂ x from
        funext fun _ ↦ by simp [mul_add],
      show (fun x ↦ f x * (q₁ + q₂) x) = (fun x ↦ f x * q₁ x) + fun x ↦ f x * q₂ x from
        funext fun _ ↦ by simp [mul_add]]
    exact (integral_add (intUnitSq_of_cont (hr_cont.mul (hc q₁ hq₁)))
      (intUnitSq_of_cont (hr_cont.mul (hc q₂ hq₂)))).trans (by
      change (∫ x in unitSquare, r.1 x * q₁ x) + (∫ x in unitSquare, r.1 x * q₂ x) =
        ∫ x in unitSquare, ((fun y ↦ f y * q₁ y) + fun y ↦ f y * q₂ y) x
      rw [ih₁, ih₂]
      exact (integral_add (intUnitSq_of_cont (hf.continuous.mul (hc q₁ hq₁)))
        (intUnitSq_of_cont (hf.continuous.mul (hc q₂ hq₂)))).symm)
  · intro c q₁ _ ih; simp only [Pi.smul_apply, smul_eq_mul]
    rw [show (fun x ↦ r.1 x * (c * q₁ x)) = fun x ↦ c * (r.1 x * q₁ x) from funext fun _ ↦
        by ring,
      show (fun x ↦ f x * (c * q₁ x)) = fun x ↦ c * (f x * q₁ x) from funext fun _ ↦ by ring,
      integral_const_mul, integral_const_mul, ih]

/-- Tensor-product factorization `Π_k f = P_0 (P_1 f)` on `(0, 1)^2`. -/
theorem coordPolyProj_unitSquare_eq_coordSliceProj_zero_one (k : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    (coordPolyProj (a := (0 : Fin 2 → ℝ)) (b := (1 : Fin 2 → ℝ)) (fun _ ↦ zero_lt_one)
      (fun _ ↦ k)
      (TauCeti.Wkp.value 0
        (smoothToWkp (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ))
          (isBounded_openBox 0 1) 0 f hf))).1 =
      coordSliceProj 0 k (coordSliceProj 1 k f hf) (contDiff_coordSliceProj 1 k f hf) :=
  coordPolyProj_unitSquare_eq_coordSliceProj (by decide) k f hf

/-- Tensor-product factorization `Π_k f = P_1 (P_0 f)` on `(0, 1)^2`. -/
theorem coordPolyProj_unitSquare_eq_coordSliceProj_one_zero (k : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    (coordPolyProj (a := (0 : Fin 2 → ℝ)) (b := (1 : Fin 2 → ℝ)) (fun _ ↦ zero_lt_one)
      (fun _ ↦ k)
      (TauCeti.Wkp.value 0
        (smoothToWkp (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ))
          (isBounded_openBox 0 1) 0 f hf))).1 =
      coordSliceProj 1 k (coordSliceProj 0 k f hf) (contDiff_coordSliceProj 0 k f hf) :=
  coordPolyProj_unitSquare_eq_coordSliceProj (by decide) k f hf

/-! #### Lifted 2D Slice Inequalities & Directional `L^2((0, 1)^2)` Error Bounds -/

private abbrev sqProj (k : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  (coordPolyProj (a := (0 : Fin 2 → ℝ)) (b := (1 : Fin 2 → ℝ)) (fun _ ↦ zero_lt_one)
    (fun _ ↦ k)
    (TauCeti.Wkp.value 0
      (smoothToWkp (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ))
        (isBounded_openBox 0 1) 0 f hf))).1

private theorem combine_unitSquare_sq_bounds {g₁ g₂ r₁ r₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hA : ∫ x in unitSquare, (g₁ x) ^ 2 ≤ C₁ * ∫ x in unitSquare, (r₁ x) ^ 2)
    (hB : ∫ x in unitSquare, (g₂ x) ^ 2 ≤ C₂ * ∫ x in unitSquare, (r₂ x) ^ 2) :
    ∫ x in unitSquare, (g₁ x + g₂ x) ^ 2 ≤
      2 * (C₁ + C₂) * ((∫ x in unitSquare, (r₁ x) ^ 2) + (∫ x in unitSquare, (r₂ x) ^ 2)) := by
  have h := setIntegral_add_sq_le (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)).isOpen.measurableSet
    (intUnitSq_of_cont (hg₁.pow 2)) (intUnitSq_of_cont (hg₂.pow 2))
    (intUnitSq_of_cont ((hg₁.add hg₂).pow 2)) hA hB
  have h1 : C₁ * ∫ x in unitSquare, (r₁ x) ^ 2 ≤ (C₁ + C₂) * ∫ x in unitSquare, (r₁ x) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _)
  have h2 : C₂ * ∫ x in unitSquare, (r₂ x) ^ 2 ≤ (C₁ + C₂) * ∫ x in unitSquare, (r₂ x) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _)
  change ∫ x in unitSquare, (g₁ x + g₂ x) ^ 2 ≤
    2 * (C₁ + C₂) * ((∫ x in unitSquare, (r₁ x) ^ 2) + (∫ x in unitSquare, (r₂ x) ^ 2))
  change ∫ x in unitSquare, (g₁ x + g₂ x) ^ 2 ≤ _ at h; linarith

private theorem setIntegral_unitSquare_le_of_slice_le (dir : Fin 2) {C : ℝ}
    {L R : EuclideanSpace ℝ (Fin 2) → ℝ} (hL_cd : ContDiff ℝ (⊤ : ℕ∞) L)
    (hR_cd : ContDiff ℝ (⊤ : ℕ∞) R)
    (hslice : ∀ s ∈ Ioo (0 : ℝ) 1,
      ∫ t in Ioo (0 : ℝ) 1, (L (coordUpdate dir (dirSliceBase dir s) t)) ^ 2 ≤
        C * ∫ t in Ioo (0 : ℝ) 1, (R (coordUpdate dir (dirSliceBase dir s) t)) ^ 2) :
    ∫ x in unitSquare, (L x) ^ 2 ≤ C * ∫ x in unitSquare, (R x) ^ 2 := by
  have hL := setIntegral_unitSquare_eq_dir_slice dir (hL_cd.continuous.pow 2)
  have hR := setIntegral_unitSquare_eq_dir_slice dir (hR_cd.continuous.pow 2)
  change ∫ x in unitSquare, (L x) ^ 2 = _ at hL; change ∫ x in unitSquare, (R x) ^ 2 = _ at hR
  rw [hL, hR, ← integral_const_mul]
  have hbase : ContDiff ℝ (⊤ : ℕ∞) (dirSliceBase dir) := by
    fin_cases dir
    · exact contDiff_pairToEuclid2.comp (contDiff_const.prodMk contDiff_id)
    · exact contDiff_pairToEuclid2.comp (contDiff_id.prodMk contDiff_const)
  have hint : ∀ (H : EuclideanSpace ℝ (Fin 2) → ℝ), ContDiff ℝ (⊤ : ℕ∞) H →
      IntegrableOn (fun s ↦ ∫ t in Ioo (0 : ℝ) 1,
        (H (coordUpdate dir (dirSliceBase dir s) t)) ^ 2) (Ioo (0 : ℝ) 1) volume := fun H hH ↦
    intUnitIoo_of_cont (contDiff_sliceIntegral
      (F := fun s t ↦ (H (coordUpdate dir (dirSliceBase dir s) t)) ^ 2)
      ((hH.comp ((contDiff_coordUpdate dir).comp
        ((hbase.comp contDiff_fst).prodMk contDiff_snd))).pow 2)).continuous
  exact setIntegral_mono_on (hint L hL_cd) ((hint R hR_cd).const_mul C) measurableSet_Ioo hslice

private theorem contDiff_sliceFun (dir : Fin 2) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ g (coordUpdate dir x t)) :=
  hg.comp ((contDiff_coordUpdate dir).comp (contDiff_const.prodMk contDiff_id))

private theorem setIntegral_sq_coordSliceProj_le (dir : Fin 2) (k : ℕ)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∫ x in unitSquare, (coordSliceProj dir k g hg x) ^ 2 ≤ ∫ x in unitSquare, (g x) ^ 2 := by
  simpa only [one_mul] using setIntegral_unitSquare_le_of_slice_le dir (C := 1)
    (contDiff_coordSliceProj dir k g hg) hg fun s _ ↦ by
      rw [one_mul]; simp_rw [coordSliceProj_coordUpdate]
      exact setIntegral_sq_intervalPolyProjCont_le zero_lt_one k _

private theorem exists_slice_iteratedCoordDeriv_sub_sq_le (dir : Fin 2) (k r m : ℕ)
    (hrm : r ≤ m) (hmk : m ≤ k + 1) :
    ∃ C > 0, ∀ (g : EuclideanSpace ℝ (Fin 2) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g),
      ∫ x in unitSquare, (iteratedCoordDeriv dir r g x -
          iteratedCoordDeriv dir r (coordSliceProj dir k g hg) x) ^ 2 ≤
        C * ∫ x in unitSquare, (iteratedCoordDeriv dir m g x) ^ 2 := by
  obtain ⟨C, hC, h1d⟩ := exists_iteratedDeriv_sub_intervalPolyProj_unit_sq_le k r m hrm hmk
  refine ⟨C, hC, fun g hg ↦ setIntegral_unitSquare_le_of_slice_le dir
    ((contDiff_iteratedCoordDeriv dir r hg).sub
      (contDiff_iteratedCoordDeriv dir r (contDiff_coordSliceProj dir k g hg)))
    (contDiff_iteratedCoordDeriv dir m hg) fun s _ ↦ ?_⟩
  have hgs := contDiff_sliceFun dir hg (dirSliceBase dir s)
  have hP := contDiff_coordSliceProj dir k g hg
  simp_rw [show ∀ t, iteratedCoordDeriv dir r g (coordUpdate dir (dirSliceBase dir s) t) -
      iteratedCoordDeriv dir r (coordSliceProj dir k g hg)
        (coordUpdate dir (dirSliceBase dir s) t) =
      iteratedDeriv r (fun t ↦ g (coordUpdate dir (dirSliceBase dir s) t)) t -
        iteratedDeriv r (intervalPolyProjCont zero_lt_one k _ hgs.continuous.continuousOn).1 t
    from fun t ↦ by
      rw [← iteratedDeriv_slice_eq_iteratedCoordDeriv dir r hg (dirSliceBase dir s) t,
        ← iteratedDeriv_slice_eq_iteratedCoordDeriv dir r hP (dirSliceBase dir s) t,
        funext (coordSliceProj_coordUpdate dir k g hg (dirSliceBase dir s))],
    ← iteratedDeriv_slice_eq_iteratedCoordDeriv dir m hg (dirSliceBase dir s)]
  exact h1d _ hgs

private theorem exists_slice_deriv_coordSliceProj_sq_le (dir : Fin 2) (k r : ℕ)
    {C : ℝ} (hC : 0 < C)
    (h1d : ∀ (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ),
      ∫ t in Ioo (0 : ℝ) 1,
          (iteratedDeriv r
            (intervalPolyProjCont zero_lt_one k φ hφ.continuous.continuousOn).1 t) ^ 2 ≤
        C * ∫ t in Ioo (0 : ℝ) 1, (deriv φ t) ^ 2) :
    ∃ C' > 0, ∀ (g : EuclideanSpace ℝ (Fin 2) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g),
      ∫ x in unitSquare, (iteratedCoordDeriv dir r (coordSliceProj dir k g hg) x) ^ 2 ≤
        C' * ∫ x in unitSquare, (PaperLib.Analysis.PDE.partialDeriv dir g x) ^ 2 := by
  refine ⟨C, hC, fun g hg ↦ setIntegral_unitSquare_le_of_slice_le dir
    (contDiff_iteratedCoordDeriv dir r (contDiff_coordSliceProj dir k g hg))
    (contDiff_partialDeriv_top hg dir) fun s _ ↦ ?_⟩
  have hgs := contDiff_sliceFun dir hg (dirSliceBase dir s)
  have hP := contDiff_coordSliceProj dir k g hg
  simp_rw [show ∀ t, iteratedCoordDeriv dir r (coordSliceProj dir k g hg)
        (coordUpdate dir (dirSliceBase dir s) t) =
      iteratedDeriv r (intervalPolyProjCont zero_lt_one k _ hgs.continuous.continuousOn).1 t
    from fun t ↦ by
      rw [← iteratedDeriv_slice_eq_iteratedCoordDeriv dir r hP (dirSliceBase dir s) t,
        funext (coordSliceProj_coordUpdate dir k g hg (dirSliceBase dir s))],
    ← deriv_slice_eq_partialDeriv dir (hg.differentiable (by simp))]
  exact h1d _ hgs

private theorem exists_slice_partialDeriv_coordSliceProj_sq_le (dir : Fin 2) (k : ℕ) :
    ∃ C > 0, ∀ (g : EuclideanSpace ℝ (Fin 2) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g),
      ∫ x in unitSquare,
        (PaperLib.Analysis.PDE.partialDeriv dir (coordSliceProj dir k g hg) x) ^ 2 ≤
        C * ∫ x in unitSquare, (PaperLib.Analysis.PDE.partialDeriv dir g x) ^ 2 :=
  let ⟨_, hC, h1d⟩ := exists_deriv_intervalPolyProj_unit_le k
  exists_slice_deriv_coordSliceProj_sq_le dir k 1 hC fun φ hφ ↦ by
    simpa only [iteratedDeriv_one] using h1d φ (hφ.of_le (by simp))

private theorem exists_slice_secondDeriv_coordSliceProj_sq_le (dir : Fin 2) (k : ℕ) :
    ∃ C > 0, ∀ (g : EuclideanSpace ℝ (Fin 2) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g),
      ∫ x in unitSquare, (iteratedCoordDeriv dir 2 (coordSliceProj dir k g hg) x) ^ 2 ≤
        C * ∫ x in unitSquare, (PaperLib.Analysis.PDE.partialDeriv dir g x) ^ 2 :=
  let ⟨_, hC, h1d⟩ := exists_iteratedDeriv_two_intervalPolyProj_unit_sq_le k
  exists_slice_deriv_coordSliceProj_sq_le dir k 2 hC h1d

private theorem err_eq_split_slice {dir other : Fin 2} (h_ne : other ≠ dir) (k : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    (fun y ↦ f y - sqProj k f hf y) =
      fun y ↦ (f y - coordSliceProj dir k f hf y) +
        coordSliceProj dir k (fun z ↦ f z - coordSliceProj other k f hf z)
          (hf.sub (contDiff_coordSliceProj other k f hf)) y := by
  ext y; dsimp only [sqProj]
  rw [coordPolyProj_unitSquare_eq_coordSliceProj h_ne k f hf,
    coordSliceProj_sub dir k hf (contDiff_coordSliceProj other k f hf)]; ring

private theorem partialDeriv_sub_slice_of_ne {dir other : Fin 2} (h_ne : other ≠ dir) (k : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    PaperLib.Analysis.PDE.partialDeriv other (fun z ↦ f z - coordSliceProj dir k f hf z) =
      fun z ↦ PaperLib.Analysis.PDE.partialDeriv other f z -
        coordSliceProj dir k (PaperLib.Analysis.PDE.partialDeriv other f)
          (contDiff_partialDeriv_top hf other) z := by
  rw [partialDeriv_sub_top hf (contDiff_coordSliceProj dir k f hf) other,
    partialDeriv_coordSliceProj_of_ne h_ne k f hf]

private theorem partialDeriv_err_eq {dir other : Fin 2} (h_ne : other ≠ dir) (k : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    PaperLib.Analysis.PDE.partialDeriv other (fun y ↦ f y - sqProj k f hf y) =
      fun y ↦ (PaperLib.Analysis.PDE.partialDeriv other f y -
          coordSliceProj dir k (PaperLib.Analysis.PDE.partialDeriv other f)
            (contDiff_partialDeriv_top hf other) y) +
        coordSliceProj dir k
          (PaperLib.Analysis.PDE.partialDeriv other (fun z ↦ f z - coordSliceProj other k f hf z))
          (contDiff_partialDeriv_top
            (hf.sub (contDiff_coordSliceProj other k f hf)) other) y := by
  have hPo := contDiff_coordSliceProj other k f hf
  rw [err_eq_split_slice h_ne k f hf,
    partialDeriv_add_top (hf.sub (contDiff_coordSliceProj dir k f hf))
      (contDiff_coordSliceProj dir k _ (hf.sub hPo)) other,
    partialDeriv_sub_slice_of_ne h_ne k f hf,
    partialDeriv_coordSliceProj_of_ne h_ne k _ (hf.sub hPo)]

/-- Anisotropic `L^2((0, 1)^2)` error bound for `coordPolyProj` controlled by `∂_0^m f` and
  `∂_1^m f`. -/
theorem exists_unitSquare_sub_coordPolyProj_sq_le (k m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k + 1) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f),
      ∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _),
          (f x - (coordPolyProj (a := (0 : Fin 2 → ℝ)) (b := (1 : Fin 2 → ℝ))
            (fun _ ↦ zero_lt_one) (fun _ ↦ k) (TauCeti.Wkp.value 0 (smoothToWkp
              (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ))
              (isBounded_openBox 0 1) 0 f hf))).1 x) ^ 2 ≤
        C * ((∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _),
            (iteratedCoordDeriv 0 m f x) ^ 2) +
          (∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _),
            (iteratedCoordDeriv 1 m f x) ^ 2)) := by
  obtain ⟨C₀, hC₀, hs0⟩ := exists_slice_iteratedCoordDeriv_sub_sq_le 0 k 0 m (by omega) hmk
  obtain ⟨C₁, hC₁, hs1⟩ := exists_slice_iteratedCoordDeriv_sub_sq_le 1 k 0 m (by omega) hmk
  refine ⟨2 * (C₀ + C₁), by positivity, fun f hf ↦ ?_⟩
  have hP1 := contDiff_coordSliceProj 1 k f hf
  change ∫ x in unitSquare, (f x - sqProj k f hf x) ^ 2 ≤ _
  simp_rw [congrFun (err_eq_split_slice (by decide : (1 : Fin 2) ≠ 0) k f hf)]
  have hb0 := hs0 f hf; have hb1 := hs1 f hf; simp only [iteratedCoordDeriv_zero] at hb0 hb1
  exact combine_unitSquare_sq_bounds (hf.sub (contDiff_coordSliceProj 0 k f hf)).continuous
    (contDiff_coordSliceProj 0 k _ (hf.sub hP1)).continuous hC₀.le hC₁.le hb0
    ((setIntegral_sq_coordSliceProj_le 0 k _ (hf.sub hP1)).trans hb1)

/-- Directional first-derivative `L^2((0, 1)^2)` error bound for `coordPolyProj` along
  `other ≠ dir`. -/
theorem exists_unitSquare_partialDeriv_sub_coordPolyProj_sq_le (k m : ℕ) (hm1 : 1 ≤ m)
    (hmk : m ≤ k + 1) {dir other : Fin 2} (h_ne : other ≠ dir) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f),
      ∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _),
          (PaperLib.Analysis.PDE.partialDeriv other (fun y ↦ f y - (coordPolyProj (a :=
            (0 : Fin 2 → ℝ))
            (b := (1 : Fin 2 → ℝ)) (fun _ ↦ zero_lt_one) (fun _ ↦ k) (TauCeti.Wkp.value 0
              (smoothToWkp (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ))
                (isBounded_openBox 0 1) 0 f hf))).1 y) x) ^ 2 ≤
        C * ((∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _),
            (iteratedCoordDeriv other m f x) ^ 2) +
          (∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _),
            (iteratedCoordDeriv dir (m -
              1) (PaperLib.Analysis.PDE.partialDeriv other f) x) ^ 2)) := by
  obtain ⟨C₁, hC₁, hs_o⟩ := exists_slice_iteratedCoordDeriv_sub_sq_le other k 1 m hm1 hmk
  obtain ⟨C₂, hC₂, hs_d⟩ := exists_slice_iteratedCoordDeriv_sub_sq_le dir k 0 (m - 1)
    (Nat.zero_le _) (by omega)
  refine ⟨2 * (C₁ + C₂), by positivity, fun f hf ↦ ?_⟩
  let df := PaperLib.Analysis.PDE.partialDeriv other f; have hdf :=
    contDiff_partialDeriv_top hf other
  have hPo := contDiff_coordSliceProj other k f hf
  let drem := PaperLib.Analysis.PDE.partialDeriv other (fun y ↦ f y - coordSliceProj other k f hf y)
  have hdrem := contDiff_partialDeriv_top (hf.sub hPo) other
  change ∫ x in unitSquare,
    (PaperLib.Analysis.PDE.partialDeriv other (fun y ↦ f y - sqProj k f hf y) x) ^ 2 ≤ _
  rw [partialDeriv_err_eq h_ne k f hf, show (fun x ↦ ((df x - coordSliceProj dir k df hdf x) +
      coordSliceProj dir k drem hdrem x) ^ 2) = fun x ↦
      (coordSliceProj dir k drem hdrem x + (df x - coordSliceProj dir k df hdf x)) ^ 2 from
    funext fun _ ↦ by ring]
  have hb_d := hs_d df hdf; simp only [iteratedCoordDeriv_zero] at hb_d
  have hb_c := setIntegral_sq_coordSliceProj_le dir k drem hdrem
  rw [show (fun y ↦ (drem y) ^ 2) = fun y ↦ (iteratedCoordDeriv other 1 f y -
      iteratedCoordDeriv other 1 (coordSliceProj other k f hf) y) ^ 2 from by
    rw [show drem = fun y ↦ iteratedCoordDeriv other 1 f y -
        iteratedCoordDeriv other 1 (coordSliceProj other k f hf) y from
      partialDeriv_sub_top hf hPo other]] at hb_c
  exact combine_unitSquare_sq_bounds (contDiff_coordSliceProj dir k drem hdrem).continuous
    (hdf.sub (contDiff_coordSliceProj dir k df hdf)).continuous hC₁.le hC₂.le
    (hb_c.trans (hs_o f hf)) hb_d

/-- Mixed second-derivative `L^2((0, 1)^2)` error bound for `coordPolyProj` along `other ≠ dir`
  when `2 ≤ m` and `m ≤ k + 1`. -/
theorem exists_unitSquare_mixedDeriv_sub_coordPolyProj_sq_le (k m : ℕ) (hm2 : 2 ≤ m)
    (hmk : m ≤ k + 1) {dir other : Fin 2} (h_ne : other ≠ dir) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f),
      ∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _),
          (PaperLib.Analysis.PDE.partialDeriv other (PaperLib.Analysis.PDE.partialDeriv dir
            (fun y ↦ f y - (coordPolyProj (a := (0 : Fin 2 → ℝ)) (b := (1 : Fin 2 → ℝ))
              (fun _ ↦ zero_lt_one) (fun _ ↦ k) (TauCeti.Wkp.value 0 (smoothToWkp
                (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ))
                (isBounded_openBox 0 1) 0 f hf))).1 y)) x) ^ 2 ≤
        C * ((∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _),
            (iteratedCoordDeriv dir (m - 1) (PaperLib.Analysis.PDE.partialDeriv other f) x) ^ 2) +
          (∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _),
            (iteratedCoordDeriv other (m -
              1) (PaperLib.Analysis.PDE.partialDeriv dir f) x) ^ 2)) := by
  obtain ⟨C₁, hC₁, hs_d⟩ := exists_slice_iteratedCoordDeriv_sub_sq_le dir k 1 (m - 1)
    (by omega) (by omega)
  obtain ⟨C₂, hC₂, hs_o⟩ := exists_slice_iteratedCoordDeriv_sub_sq_le other k 1 (m - 1)
    (by omega) (by omega)
  obtain ⟨Cs, hCs, hstab⟩ := exists_slice_partialDeriv_coordSliceProj_sq_le dir k
  refine ⟨2 * (C₁ + Cs * C₂), by positivity, fun f hf ↦ ?_⟩
  let dof := PaperLib.Analysis.PDE.partialDeriv other f; let ddf :=
    PaperLib.Analysis.PDE.partialDeriv dir f
  have hdof := contDiff_partialDeriv_top hf other; have hddf := contDiff_partialDeriv_top hf dir
  let rem := fun z ↦ f z - coordSliceProj other k f hf z
  have hrem := hf.sub (contDiff_coordSliceProj other k f hf)
  let dorem := PaperLib.Analysis.PDE.partialDeriv other rem
  have hdorem := contDiff_partialDeriv_top hrem other
  change ∫ x in unitSquare, (PaperLib.Analysis.PDE.partialDeriv other
    (PaperLib.Analysis.PDE.partialDeriv dir (fun y ↦ f y - sqProj k f hf y)) x) ^ 2 ≤ _
  have he_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ f y - sqProj k f hf y) := by
    rw [err_eq_split_slice h_ne k f hf]
    exact (hf.sub (contDiff_coordSliceProj dir k f hf)).add (contDiff_coordSliceProj dir k _ hrem)
  rw [show (fun x ↦ (PaperLib.Analysis.PDE.partialDeriv other
      (PaperLib.Analysis.PDE.partialDeriv dir (fun y ↦ f y - sqProj k f hf y)) x) ^ 2) = fun x ↦
      ((iteratedCoordDeriv dir 1 dof x -
          iteratedCoordDeriv dir 1 (coordSliceProj dir k dof hdof) x) +
        PaperLib.Analysis.PDE.partialDeriv dir (coordSliceProj dir k dorem hdorem) x) ^ 2 from
    funext fun x ↦ congrArg (· ^ 2) <| by
      rw [PaperLib.Analysis.PDE.partialDeriv_comm (he_cd.of_le (by simp)).contDiffAt other dir,
        partialDeriv_err_eq h_ne k f hf,
        partialDeriv_add_top (hdof.sub (contDiff_coordSliceProj dir k dof hdof))
          (contDiff_coordSliceProj dir k dorem hdorem) dir,
        partialDeriv_sub_top hdof (contDiff_coordSliceProj dir k dof hdof) dir]; rfl]
  have hb2 := hstab dorem hdorem
  rw [show (fun y ↦ (PaperLib.Analysis.PDE.partialDeriv dir dorem y) ^ 2) = fun y ↦
      (iteratedCoordDeriv other 1 ddf y -
        iteratedCoordDeriv other 1 (coordSliceProj other k ddf hddf) y) ^ 2 from
    funext fun y ↦ congrArg (· ^ 2) <| by
      dsimp only [dorem]
      rw [PaperLib.Analysis.PDE.partialDeriv_comm (hrem.of_le (by simp)).contDiffAt dir other,
        show PaperLib.Analysis.PDE.partialDeriv dir rem =
            fun z ↦ ddf z - coordSliceProj other k ddf hddf z
          from partialDeriv_sub_slice_of_ne h_ne.symm k f hf,
        partialDeriv_sub_top hddf (contDiff_coordSliceProj other k ddf hddf) other]
      rfl] at hb2
  exact combine_unitSquare_sq_bounds
    ((contDiff_iteratedCoordDeriv dir 1 hdof).sub
      (contDiff_iteratedCoordDeriv dir 1 (contDiff_coordSliceProj dir k dof hdof))).continuous
    (contDiff_partialDeriv_top (contDiff_coordSliceProj dir k dorem hdorem) dir).continuous
    hC₁.le (mul_nonneg hCs.le hC₂.le) (hs_d dof hdof)
    ((hb2.trans (mul_le_mul_of_nonneg_left (hs_o ddf hddf) hCs.le)).trans_eq
      (mul_assoc _ _ _).symm)

/-- Pure second-derivative `L^2((0, 1)^2)` error bound for `coordPolyProj` along `other ≠ dir`
  when `2 ≤ m` and `m ≤ k + 1`. -/
theorem exists_unitSquare_secondDeriv_sub_coordPolyProj_sq_le (k m : ℕ) (hm2 : 2 ≤ m)
    (hmk : m ≤ k + 1) {dir other : Fin 2} (h_ne : other ≠ dir) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f),
      ∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _),
          (PaperLib.Analysis.PDE.partialDeriv other (PaperLib.Analysis.PDE.partialDeriv other
            (fun y ↦ f y - (coordPolyProj (a := (0 : Fin 2 → ℝ)) (b := (1 : Fin 2 → ℝ))
              (fun _ ↦ zero_lt_one) (fun _ ↦ k) (TauCeti.Wkp.value 0 (smoothToWkp
                (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ))
                (isBounded_openBox 0 1) 0 f hf))).1 y)) x) ^ 2 ≤
        C * ((∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _),
            (iteratedCoordDeriv other m f x) ^ 2) +
          (∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _),
            (iteratedCoordDeriv dir (m -
              1) (PaperLib.Analysis.PDE.partialDeriv other f) x) ^ 2)) := by
  obtain ⟨C₁, hC₁, hs_o2⟩ := exists_slice_iteratedCoordDeriv_sub_sq_le other k 2 m hm2 hmk
  obtain ⟨Cs, hCs, hinv⟩ := exists_slice_secondDeriv_coordSliceProj_sq_le other k
  obtain ⟨C₂, hC₂, hs_d0⟩ := exists_slice_iteratedCoordDeriv_sub_sq_le dir k 0 (m - 1)
    (Nat.zero_le _) (by omega)
  refine ⟨2 * (C₁ + Cs * C₂), by positivity, fun f hf ↦ ?_⟩
  let dof := PaperLib.Analysis.PDE.partialDeriv other f; have hdof :=
    contDiff_partialDeriv_top hf other
  have hPo := contDiff_coordSliceProj other k f hf
  let rem := fun z ↦ f z - coordSliceProj dir k f hf z
  have hrem := hf.sub (contDiff_coordSliceProj dir k f hf)
  have hPrem := contDiff_coordSliceProj other k rem hrem
  change ∫ x in unitSquare, (PaperLib.Analysis.PDE.partialDeriv other
    (PaperLib.Analysis.PDE.partialDeriv other (fun y ↦ f y - sqProj k f hf y)) x) ^ 2 ≤ _
  rw [err_eq_split_slice h_ne.symm k f hf,
    partialDeriv_add_top (hf.sub hPo) hPrem other, partialDeriv_sub_top hf hPo other,
    partialDeriv_add_top (hdof.sub (contDiff_partialDeriv_top hPo other))
      (contDiff_partialDeriv_top hPrem other) other,
    partialDeriv_sub_top hdof (contDiff_partialDeriv_top hPo other) other]
  have hb2_inv := hinv rem hrem
  rw [show (fun y ↦ (PaperLib.Analysis.PDE.partialDeriv other rem y) ^ 2) =
      fun y ↦ (dof y - coordSliceProj dir k dof hdof y) ^ 2 from by
    rw [partialDeriv_sub_slice_of_ne h_ne k f hf]] at hb2_inv
  have hb2 := hs_d0 dof hdof; simp only [iteratedCoordDeriv_zero] at hb2
  exact combine_unitSquare_sq_bounds
    ((contDiff_iteratedCoordDeriv other 2 hf).sub
      (contDiff_iteratedCoordDeriv other 2 hPo)).continuous
    (contDiff_iteratedCoordDeriv other 2 hPrem).continuous hC₁.le (mul_nonneg hCs.le hC₂.le)
    (hs_o2 f hf)
    ((hb2_inv.trans (mul_le_mul_of_nonneg_left hb2 hCs.le)).trans_eq (mul_assoc _ _ _).symm)

end TensorSliceProjection

end FiniteElement

end
