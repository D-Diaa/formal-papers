module

public import PaperLib.NumberTheory.MultipleZeta.DoubleZeta
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Komori's Unified Double Zeta Function and the $\mathcal{Z}[\pi i]$ Quotient Equivalence

Constructs Komori's entire unified double zeta function $\zeta_U(s_1, s_2)$ on $\mathbb{C}^2$ via
desingularized Mellin--Barnes strip pieces using `dslope` and Mathlib's entire factor
`riemannZeta₁`, proves joint complex differentiability on all of $\mathbb{C}^2$, establishes the
bridge
$\zeta_U(s_1, s_2) = e^{\pi i(s_1 + s_2)} \zeta_2(s_2, s_1) + e^{\pi i s_2} \zeta(s_1)\zeta(s_2) +
\zeta_2(s_1, s_2)$ away from the Euler--Zagier singular locus, and builds the polynomial extension
$\mathcal{Z}[\pi i] \subseteq \mathbb{C}$, its unique $\mathcal{Z}$-basis decomposition, and the
$\mathbb{Q}$-algebra isomorphism
$\mathcal{Z}[\pi i] / (\pi i)\mathcal{Z}[\pi i] \simeq_{\mathbb{Q}} \mathcal{Z} / \pi^2\mathcal{Z}$.

## Main declarations

* `MultipleZeta.unifiedExp`, `MultipleZeta.unifiedF₁`, `MultipleZeta.unifiedG₁`,
  `MultipleZeta.unifiedH₀`, `MultipleZeta.unifiedHOdd`: entire building blocks for the unified
  double zeta Mellin--Barnes continuation.
* `MultipleZeta.unifiedDoubleZetaMB`, `MultipleZeta.unifiedDoubleZetaMB_def`,
  `MultipleZeta.unifiedDoubleZeta`, `MultipleZeta.unifiedDoubleZeta_def`: Mellin--Barnes strip
  pieces and the global entire unified double zeta function $\zeta_U : \mathbb{C} \to \mathbb{C} \to
  \mathbb{C}$.
* `MultipleZeta.differentiable_unifiedDoubleZeta`: joint holomorphy of
  $(s_1, s_2) \mapsto \zeta_U(s_1, s_2)$ on all of $\mathbb{C}^2$.
* `MultipleZeta.unifiedDoubleZeta_eq_eulerZagierDoubleZeta`: analytic bridge expressing
  $\zeta_U(s_1, s_2)$ in terms of `eulerZagierDoubleZeta` and `riemannZeta`.
* `MultipleZeta.mzvPiISubalgebra`, `MultipleZeta.mzvToMzvPiI`, `MultipleZeta.piIInMzvPiI`,
  `MultipleZeta.piIMzvIdeal`, `MultipleZeta.UnifiedMZVQuot`, `MultipleZeta.mkUnifiedMZV`,
  `MultipleZeta.mkUnifiedMZVₐ`: the $\mathbb{Q}$-subalgebra $\mathcal{Z}[\pi i] \subseteq
  \mathbb{C}$ and its quotient $\mathcal{Z}[\pi i] / (\pi i)\mathcal{Z}[\pi i]$.
* `MultipleZeta.existsUnique_decomp_mzvPiISubalgebra`, `MultipleZeta.unifiedMZVQuotAlgEquiv`:
  unique $\mathcal{Z}$-decomposition $z = a + b \pi i$ ($a, b \in \mathcal{Z}$) and canonical
  $\mathbb{Q}$-algebra isomorphism $\mathcal{Z}[\pi i] / (\pi i) \simeq_{\mathbb{Q}} \mathcal{Z} /
  \pi^2 \mathcal{Z}$.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace MultipleZeta

/-! ### Joint Holomorphy of `dslope` for Entire Functions -/

section DSlopeJointHolomorphy

private lemma dslope_comm_complex (f : ℂ → ℂ) (a b : ℂ) : dslope f a b = dslope f b a := by
  rcases eq_or_ne b a with rfl | hne
  · rfl
  · rw [dslope_of_ne f hne, dslope_of_ne f hne.symm, slope_def_field, slope_def_field]
    have h1 : b - a ≠ 0 := sub_ne_zero.mpr hne
    have h2 : a - b ≠ 0 := sub_ne_zero.mpr hne.symm
    field_simp [h1, h2]
    ring

private lemma dslope_eq_intervalIntegral {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a b : ℂ) :
    dslope f a b = ∫ t in (0 : ℝ)..1, deriv f (a + (t : ℂ) * (b - a)) := by
  have hf_an : AnalyticOnNhd ℂ f univ :=
    hf.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ
  have hf'_cont : Continuous (deriv f) :=
    continuousOn_univ.mp (hf_an.deriv.differentiableOn.continuousOn)
  rcases eq_or_ne b a with rfl | hne
  · simp [dslope_same]
  · let γ : ℝ → ℂ := fun t ↦ a + (t : ℂ) * (b - a)
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (b - a) t := fun t ↦ by
      have hof : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) t :=
        Complex.ofRealCLM.hasDerivAt
      have hmul : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * (b - a)) (1 * (b - a)) t :=
        hof.mul_const (b - a)
      simpa only [γ, one_mul] using hmul.const_add a
    have hcomp_deriv : ∀ t : ℝ, HasDerivAt (f ∘ γ) (deriv f (γ t) * (b - a)) t := fun t ↦ by
      have hdf := (hf (γ t)).hasDerivAt.scomp t (hγ_deriv t)
      simpa only [smul_eq_mul, mul_comm] using hdf
    have hint : IntervalIntegrable (fun t : ℝ ↦ deriv f (γ t) * (b - a)) volume 0 1 :=
      ((hf'_cont.comp (by fun_prop : Continuous γ)).mul continuous_const).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hcomp_deriv t) hint
    have hmul_int : (∫ t in (0 : ℝ)..1, deriv f (γ t)) * (b - a) = f b - f a := by
      have hsub : (f ∘ γ) 1 - (f ∘ γ) 0 = f b - f a := by simp [γ]
      rw [← intervalIntegral.integral_mul_const, hftc, hsub]
    dsimp only [γ] at hmul_int
    rw [dslope_of_ne f hne, slope_def_field, div_eq_iff (sub_ne_zero.mpr hne)]
    exact hmul_int.symm

private lemma continuous_dslope_prod {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Continuous (fun s : ℂ × ℂ ↦ dslope f s.1 s.2) := by
  have hf_an : AnalyticOnNhd ℂ f univ :=
    hf.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ
  have hf'_cont : Continuous (deriv f) :=
    continuousOn_univ.mp (hf_an.deriv.differentiableOn.continuousOn)
  have heq : (fun s : ℂ × ℂ ↦ dslope f s.1 s.2) =
      fun s ↦ ∫ t in (0 : ℝ)..1, deriv f (s.1 + (t : ℂ) * (s.2 - s.1)) :=
    funext fun s ↦ dslope_eq_intervalIntegral hf s.1 s.2
  rw [heq]
  have hcont_uncurry : Continuous (Function.uncurry fun (s : ℂ × ℂ) (t : ℝ) ↦
      deriv f (s.1 + (t : ℂ) * (s.2 - s.1))) :=
    hf'_cont.comp (by fun_prop :
      Continuous fun st : (ℂ × ℂ) × ℝ ↦ st.1.1 + (st.2 : ℂ) * (st.1.2 - st.1.1))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_uncurry 0 1

private lemma differentiable_dslope_prod {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (fun s : ℂ × ℂ ↦ dslope f s.1 s.2) := by
  let F : (Fin 2 → ℂ) → ℂ := fun y ↦ dslope f (y 0) (y 1)
  have hF_cont : Continuous F :=
    (continuous_dslope_prod hf).comp (by fun_prop : Continuous fun y : Fin 2 → ℂ ↦ (y 0, y 1))
  have hF_an : AnalyticOnNhd ℂ F univ := by
    refine ContinuousOn.analyticOnNhd_of_differentiableAt_update hF_cont.continuousOn isOpen_univ
      fun y _ i ↦ ?_
    fin_cases i
    · dsimp only
      have heq : (fun x : ℂ ↦ F (Function.update y ⟨0, by decide⟩ x)) =
          fun x ↦ dslope f (y 1) x := by
        ext x
        simp only [F]
        change dslope f (Function.update y 0 x 0) (Function.update y 0 x 1) = dslope f (y 1) x
        simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        exact dslope_comm_complex f x (y 1)
      rw [heq]
      exact ((hf.analyticAt (y 0)).dslope (y 1)).differentiableAt
    · dsimp only
      have heq : (fun x : ℂ ↦ F (Function.update y ⟨1, by decide⟩ x)) =
          fun x ↦ dslope f (y 0) x := by
        ext x
        simp only [F]
        change dslope f (Function.update y 1 x 0) (Function.update y 1 x 1) = dslope f (y 0) x
        simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      rw [heq]
      exact ((hf.analyticAt (y 1)).dslope (y 0)).differentiableAt
  have hF_diff : Differentiable ℂ F :=
    differentiableOn_univ.mp hF_an.differentiableOn
  have hpair_diff : Differentiable ℂ (fun s : ℂ × ℂ ↦ (![s.1, s.2] : Fin 2 → ℂ)) := by
    rw [differentiable_pi]
    intro i
    fin_cases i
    · simp
    · simp
  have hcomp : (fun s : ℂ × ℂ ↦ dslope f s.1 s.2) = F ∘ (fun s : ℂ × ℂ ↦ ![s.1, s.2]) := rfl
  rw [hcomp]
  exact hF_diff.comp hpair_diff

end DSlopeJointHolomorphy

/-! ### Entire Building Blocks for $\zeta_U$ -/

section BuildingBlocks

/-- Exponential phase factor $u \mapsto e^{\pi i u}$. -/
@[expose] noncomputable def unifiedExp (z : ℂ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * z)

/-- Definitional unfolding of `MultipleZeta.unifiedExp`. -/
theorem unifiedExp_def :
    unifiedExp = fun z : ℂ ↦ Complex.exp ((Real.pi : ℂ) * Complex.I * z) := rfl

/-- Pointwise evaluation of `MultipleZeta.unifiedExp`. -/
theorem unifiedExp_apply (z : ℂ) :
    unifiedExp z = Complex.exp ((Real.pi : ℂ) * Complex.I * z) := rfl

/-- Global complex differentiability of `MultipleZeta.unifiedExp`. -/
theorem differentiable_unifiedExp : Differentiable ℂ unifiedExp := by
  rw [unifiedExp_def]
  fun_prop

/-- Derivative of `MultipleZeta.unifiedExp`. -/
theorem deriv_unifiedExp (z : ℂ) :
    deriv unifiedExp z = (Real.pi : ℂ) * Complex.I * unifiedExp z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ (Real.pi : ℂ) * Complex.I * w)
      ((Real.pi : ℂ) * Complex.I) z := by
    have h0 := (hasDerivAt_id z).const_mul ((Real.pi : ℂ) * Complex.I)
    simpa only [id_eq, mul_one] using h0
  have hcexp : HasDerivAt unifiedExp (unifiedExp z * ((Real.pi : ℂ) * Complex.I)) z := by
    simpa only [unifiedExp_def] using hlin.cexp
  simpa only [mul_comm] using hcexp.deriv

/-- At $z = 0$, `unifiedExp 0 = 1`. -/
@[simp]
theorem unifiedExp_zero : unifiedExp 0 = 1 := by
  simp [unifiedExp_apply]

/-- At $z = 1$, `unifiedExp 1 = -1`. -/
@[simp]
theorem unifiedExp_one : unifiedExp 1 = -1 := by
  simp [unifiedExp_apply, Complex.exp_pi_mul_I]

/-- At $z = 2$, `unifiedExp 2 = 1`. -/
@[simp]
theorem unifiedExp_two : unifiedExp 2 = 1 := by
  rw [unifiedExp_apply,
    show (Real.pi : ℂ) * Complex.I * 2 = 2 * (Real.pi : ℂ) * Complex.I by ring,
    Complex.exp_two_pi_mul_I]

/-- Additivity property of `MultipleZeta.unifiedExp`. -/
theorem unifiedExp_add (z w : ℂ) : unifiedExp (z + w) = unifiedExp z * unifiedExp w := by
  simp only [unifiedExp_apply, mul_add, Complex.exp_add]

/-- Value of `MultipleZeta.unifiedExp` at a natural number. -/
@[simp]
theorem unifiedExp_natCast (n : ℕ) : unifiedExp (n : ℂ) = (-1 : ℂ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, unifiedExp_add, ih, unifiedExp_one, pow_succ]

/-- Value of `MultipleZeta.unifiedExp` at a negated natural number. -/
@[simp]
theorem unifiedExp_neg_natCast (n : ℕ) : unifiedExp (-(n : ℂ)) = (-1 : ℂ) ^ n := by
  have h : unifiedExp (-(n : ℂ)) * unifiedExp (n : ℂ) = 1 := by
    rw [← unifiedExp_add, neg_add_cancel, unifiedExp_zero]
  rw [unifiedExp_natCast] at h
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  exact mul_right_cancel₀ (pow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0)) (h.trans hsq.symm)

/-- Value of `MultipleZeta.unifiedExp` at an integer. -/
@[simp]
theorem unifiedExp_intCast (n : ℤ) : unifiedExp (n : ℂ) = (-1 : ℂ) ^ n := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, Int.cast_natCast, unifiedExp_natCast, zpow_natCast]
  | negSucc k =>
    rw [Int.cast_negSucc, zpow_negSucc, unifiedExp_neg_natCast]
    have hsq : (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (k + 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    exact eq_inv_of_mul_eq_one_left hsq

/-- Shift identity `unifiedExp (z - (n : ℂ)) = (-1 : ℂ) ^ n * unifiedExp z`. -/
theorem unifiedExp_sub_natCast (z : ℂ) (n : ℕ) :
    unifiedExp (z - (n : ℂ)) = (-1 : ℂ) ^ n * unifiedExp z := by
  rw [sub_eq_add_neg, unifiedExp_add, unifiedExp_neg_natCast, mul_comm]

/-- For odd $k \in \mathbb{N}$, `unifiedExp (1 - (k : ℂ)) = 1`. -/
theorem unifiedExp_one_sub_odd {k : ℕ} (hk : Odd k) :
    unifiedExp (1 - (k : ℂ)) = 1 := by
  rw [unifiedExp_sub_natCast, unifiedExp_one, hk.neg_one_pow]
  ring

/-- Entire pole-regularized factor $f_1(u) = (1 - e^{\pi i u})\,\zeta(u - 1)$. -/
@[expose] noncomputable def unifiedF₁ (u : ℂ) : ℂ :=
  (-dslope unifiedExp 2 u) * riemannZeta₁ (u - 1)

/-- Definitional unfolding of `MultipleZeta.unifiedF₁`. -/
theorem unifiedF₁_def :
    unifiedF₁ = fun u : ℂ ↦ (-dslope unifiedExp 2 u) * riemannZeta₁ (u - 1) := rfl

/-- Pointwise evaluation of `MultipleZeta.unifiedF₁`. -/
theorem unifiedF₁_apply (u : ℂ) :
    unifiedF₁ u = (-dslope unifiedExp 2 u) * riemannZeta₁ (u - 1) := rfl

/-- Global complex differentiability of `MultipleZeta.unifiedF₁`. -/
theorem differentiable_unifiedF₁ : Differentiable ℂ unifiedF₁ := by
  have hd : Differentiable ℂ (dslope unifiedExp 2) := fun u ↦
    ((differentiable_unifiedExp.analyticAt u).dslope 2).differentiableAt
  have hz : Differentiable ℂ (fun u : ℂ ↦ riemannZeta₁ (u - 1)) :=
    differentiable_riemannZeta₁.comp (differentiable_id.sub (differentiable_const 1))
  rw [unifiedF₁_def]
  exact hd.neg.fun_mul hz

/-- Evaluation of `MultipleZeta.unifiedF₁` away from $u = 2$. -/
theorem unifiedF₁_of_ne {u : ℂ} (hu : u ≠ 2) :
    unifiedF₁ u = (1 - unifiedExp u) * riemannZeta (u - 1) := by
  have hu1 : u - 1 ≠ 1 := fun h ↦ hu (by linear_combination h)
  have hu2 : u - 2 ≠ 0 := sub_ne_zero.mpr hu
  have hz : riemannZeta₁ (u - 1) = (u - 2) * riemannZeta (u - 1) := by
    rw [riemannZeta_eq_inv_sub_mul hu1]
    have heq : (u - 1) - 1 = u - 2 := by ring
    rw [heq, ← mul_assoc, mul_inv_cancel₀ hu2, one_mul]
  rw [unifiedF₁_apply, dslope_of_ne _ hu, slope_def_field, unifiedExp_two, hz]
  field_simp [hu2]
  ring

/-- Value of `MultipleZeta.unifiedF₁` at $u = 2$. -/
@[simp]
theorem unifiedF₁_two : unifiedF₁ 2 = -((Real.pi : ℂ) * Complex.I) := by
  rw [unifiedF₁_apply, dslope_same, deriv_unifiedExp, unifiedExp_two, mul_one,
    show (2 : ℂ) - 1 = 1 by norm_num, riemannZeta₁_one, mul_one]

/-- Entire pole-regularized factor $g_1(w) = e^{\pi i w}(w - 1)\zeta(w)$. -/
@[expose] noncomputable def unifiedG₁ (w : ℂ) : ℂ :=
  unifiedExp w * riemannZeta₁ w

/-- Definitional unfolding of `MultipleZeta.unifiedG₁`. -/
theorem unifiedG₁_def :
    unifiedG₁ = fun w : ℂ ↦ unifiedExp w * riemannZeta₁ w := rfl

/-- Pointwise evaluation of `MultipleZeta.unifiedG₁`. -/
theorem unifiedG₁_apply (w : ℂ) :
    unifiedG₁ w = unifiedExp w * riemannZeta₁ w := rfl

/-- Global complex differentiability of `MultipleZeta.unifiedG₁`. -/
theorem differentiable_unifiedG₁ : Differentiable ℂ unifiedG₁ := by
  rw [unifiedG₁_def]
  exact differentiable_unifiedExp.fun_mul differentiable_riemannZeta₁

/-- Evaluation of `MultipleZeta.unifiedG₁` away from $w = 1$. -/
theorem unifiedG₁_of_ne {w : ℂ} (hw : w ≠ 1) :
    unifiedG₁ w = unifiedExp w * ((w - 1) * riemannZeta w) := by
  rw [unifiedG₁_apply, riemannZeta_eq_inv_sub_mul hw, ← mul_assoc (w - 1),
    mul_inv_cancel₀ (sub_ne_zero.mpr hw), one_mul]

/-- Value of `MultipleZeta.unifiedG₁` at $w = 1$. -/
@[simp]
theorem unifiedG₁_one : unifiedG₁ 1 = -1 := by
  simp [unifiedG₁_apply]

/-- Entire pole-regularized factor $h_0(u) = (1 + e^{\pi i u})\zeta(u)$. -/
@[expose] noncomputable def unifiedH₀ (u : ℂ) : ℂ :=
  dslope unifiedExp 1 u * riemannZeta₁ u

/-- Definitional unfolding of `MultipleZeta.unifiedH₀`. -/
theorem unifiedH₀_def :
    unifiedH₀ = fun u : ℂ ↦ dslope unifiedExp 1 u * riemannZeta₁ u := rfl

/-- Pointwise evaluation of `MultipleZeta.unifiedH₀`. -/
theorem unifiedH₀_apply (u : ℂ) :
    unifiedH₀ u = dslope unifiedExp 1 u * riemannZeta₁ u := rfl

/-- Global complex differentiability of `MultipleZeta.unifiedH₀`. -/
theorem differentiable_unifiedH₀ : Differentiable ℂ unifiedH₀ := by
  have hd : Differentiable ℂ (dslope unifiedExp 1) := fun u ↦
    ((differentiable_unifiedExp.analyticAt u).dslope 1).differentiableAt
  rw [unifiedH₀_def]
  exact hd.fun_mul differentiable_riemannZeta₁

/-- Evaluation of `MultipleZeta.unifiedH₀` away from $u = 1$. -/
theorem unifiedH₀_of_ne {u : ℂ} (hu : u ≠ 1) :
    unifiedH₀ u = (1 + unifiedExp u) * riemannZeta u := by
  have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu
  have hz : riemannZeta₁ u = (u - 1) * riemannZeta u := by
    rw [riemannZeta_eq_inv_sub_mul hu, ← mul_assoc, mul_inv_cancel₀ hu1, one_mul]
  rw [unifiedH₀_apply, dslope_of_ne _ hu, slope_def_field, unifiedExp_one, hz]
  field_simp [hu1]
  ring

/-- Value of `MultipleZeta.unifiedH₀` at $u = 1$. -/
@[simp]
theorem unifiedH₀_one : unifiedH₀ 1 = -((Real.pi : ℂ) * Complex.I) := by
  simp [unifiedH₀_apply, dslope_same, deriv_unifiedExp]

/-- Entire pole-regularized factor $h_k(u) = (1 - e^{\pi i u})\zeta(u + k)$ for odd $k \in
\mathbb{N}$. -/
@[expose] noncomputable def unifiedHOdd (k : ℕ) (u : ℂ) : ℂ :=
  (-dslope unifiedExp (1 - (k : ℂ)) u) * riemannZeta₁ (u + (k : ℂ))

/-- Definitional unfolding of `MultipleZeta.unifiedHOdd`. -/
theorem unifiedHOdd_def (k : ℕ) :
    unifiedHOdd k =
      fun u : ℂ ↦ (-dslope unifiedExp (1 - (k : ℂ)) u) *
        riemannZeta₁ (u + (k : ℂ)) := rfl

/-- Pointwise evaluation of `MultipleZeta.unifiedHOdd`. -/
theorem unifiedHOdd_apply (k : ℕ) (u : ℂ) :
    unifiedHOdd k u =
      (-dslope unifiedExp (1 - (k : ℂ)) u) * riemannZeta₁ (u + (k : ℂ)) := rfl

/-- Global complex differentiability of `MultipleZeta.unifiedHOdd k`. -/
theorem differentiable_unifiedHOdd (k : ℕ) : Differentiable ℂ (unifiedHOdd k) := by
  have hd : Differentiable ℂ (dslope unifiedExp (1 - (k : ℂ))) := fun u ↦
    ((differentiable_unifiedExp.analyticAt u).dslope (1 - (k : ℂ))).differentiableAt
  have hz : Differentiable ℂ (fun u : ℂ ↦ riemannZeta₁ (u + (k : ℂ))) :=
    differentiable_riemannZeta₁.comp (differentiable_id.add (differentiable_const _))
  rw [unifiedHOdd_def]
  exact hd.neg.fun_mul hz

/-- Evaluation of `MultipleZeta.unifiedHOdd k u` for odd $k$ away from $u = 1 - k$. -/
theorem unifiedHOdd_of_ne {k : ℕ} (hk : Odd k) {u : ℂ} (hu : u ≠ 1 - (k : ℂ)) :
    unifiedHOdd k u = (1 - unifiedExp u) * riemannZeta (u + (k : ℂ)) := by
  have huk1 : u + (k : ℂ) ≠ 1 := fun h ↦ hu (by linear_combination h)
  have hu1k : u - (1 - (k : ℂ)) ≠ 0 := sub_ne_zero.mpr hu
  have hz : riemannZeta₁ (u + (k : ℂ)) =
      (u - (1 - (k : ℂ))) * riemannZeta (u + (k : ℂ)) := by
    rw [riemannZeta_eq_inv_sub_mul huk1, ← mul_assoc]
    have heq : (u + (k : ℂ)) - 1 = u - (1 - (k : ℂ)) := by ring
    rw [heq, mul_inv_cancel₀ hu1k, one_mul]
  rw [unifiedHOdd_apply, dslope_of_ne _ hu, slope_def_field, unifiedExp_one_sub_odd hk, hz]
  field_simp [hu1k]
  ring

/-- Value of `MultipleZeta.unifiedHOdd k` at $u = 1 - k$ for odd $k$. -/
@[simp]
theorem unifiedHOdd_at_one_sub {k : ℕ} (hk : Odd k) :
    unifiedHOdd k (1 - (k : ℂ)) = -((Real.pi : ℂ) * Complex.I) := by
  rw [unifiedHOdd_apply, dslope_same, deriv_unifiedExp, unifiedExp_one_sub_odd hk, mul_one,
    sub_add_cancel, riemannZeta₁_one, mul_one]

end BuildingBlocks

/-! ### Entire Mellin--Barnes Continuation of $\zeta_U(s_1, s_2)$ -/

section UnifiedDoubleZetaContinuation

/-- Mellin--Barnes strip formula for Komori's unified double zeta function on
`eulerZagierMBDomain M (1 / 2)`. -/
@[expose] noncomputable def unifiedDoubleZetaMB (M : ℕ) (s₁ s₂ : ℂ) : ℂ :=
  dslope unifiedF₁ (s₁ + 1) (s₁ + s₂) +
    dslope unifiedG₁ 1 s₂ * unifiedF₁ (s₁ + 1) -
    (1 / 2 : ℂ) * unifiedH₀ (s₁ + s₂) +
    (∑ k ∈ (Finset.range M).filter Odd,
      Ring.choose (-s₂) k * unifiedHOdd k (s₁ + s₂) * riemannZeta (-k)) +
    (1 - unifiedExp (s₁ + s₂)) * (Complex.Gamma s₂)⁻¹ *
      mordellTornheimMBIntegral s₁ 0 s₂ ((M : ℝ) - 1 / 2)

/-- Definitional unfolding of `MultipleZeta.unifiedDoubleZetaMB`. -/
theorem unifiedDoubleZetaMB_def (M : ℕ) (s₁ s₂ : ℂ) :
    unifiedDoubleZetaMB M s₁ s₂ =
      dslope unifiedF₁ (s₁ + 1) (s₁ + s₂) +
        dslope unifiedG₁ 1 s₂ * unifiedF₁ (s₁ + 1) -
        (1 / 2 : ℂ) * unifiedH₀ (s₁ + s₂) +
        (∑ k ∈ (Finset.range M).filter Odd,
          Ring.choose (-s₂) k * unifiedHOdd k (s₁ + s₂) * riemannZeta (-k)) +
        (1 - unifiedExp (s₁ + s₂)) * (Complex.Gamma s₂)⁻¹ *
          mordellTornheimMBIntegral s₁ 0 s₂ ((M : ℝ) - 1 / 2) := rfl

private lemma mem_mtMBDomain_zero_mid_half {M : ℕ} (hM : 1 ≤ M) {s : ℂ × ℂ}
    (hs : s ∈ eulerZagierMBDomain M (1 / 2)) :
    (s.1, (0 : ℂ), s.2) ∈ mordellTornheimMBDomain M (1 / 2) := by
  rw [mem_eulerZagierMBDomain_iff] at hs
  rw [mem_mordellTornheimMBDomain_iff]
  have hM_ge : (1 : ℝ) ≤ M := by exact_mod_cast hM
  refine ⟨hs.1, hs.2, ?_⟩
  simp only [zero_re]
  linarith

private lemma differentiable_ringChoose_neg_unified (k : ℕ) :
    Differentiable ℂ (fun s : ℂ ↦ Ring.choose (-s) k) := by
  have heq : (fun s : ℂ ↦ Ring.choose (-s) k) =
      fun s ↦ (k.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ k * ∏ j ∈ Finset.range k, (s + (j : ℂ))) := by
    ext s
    have hdesc : ∀ m : ℕ, (descPochhammer ℤ m).smeval (-s) =
        (-1 : ℂ) ^ m * ∏ j ∈ Finset.range m, (s + (j : ℂ)) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ, pow_succ,
          Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
        simp only [npow_one, npow_zero, nsmul_one]
        ring
    rw [Ring.choose_eq_smul, hdesc k, smul_eq_mul]
  rw [heq]
  have hprod_diff : ∀ t : Finset ℕ, Differentiable ℂ (fun s : ℂ ↦ ∏ j ∈ t, (s + (j : ℂ))) := by
    intro t
    induction t using Finset.induction with
    | empty => simp [differentiable_const]
    | @insert a t ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (differentiable_id.add (differentiable_const _)).fun_mul ih
  exact ((hprod_diff (Finset.range k)).const_mul _).const_mul _

private lemma differentiableOn_unifiedDoubleZetaMB {M : ℕ} (hM : 1 ≤ M) :
    DifferentiableOn ℂ (fun s : ℂ × ℂ ↦ unifiedDoubleZetaMB M s.1 s.2)
      (eulerZagierMBDomain M (1 / 2)) := by
  intro s₀ hs₀
  have hd1 : DifferentiableAt ℂ (fun s : ℂ × ℂ ↦ dslope unifiedF₁ (s.1 + 1) (s.1 + s.2)) s₀ :=
    ((differentiable_dslope_prod differentiable_unifiedF₁).comp
      (by fun_prop : Differentiable ℂ fun s : ℂ × ℂ ↦ (s.1 + 1, s.1 + s.2))).differentiableAt
  have hd2 : DifferentiableAt ℂ
      (fun s : ℂ × ℂ ↦ dslope unifiedG₁ 1 s.2 * unifiedF₁ (s.1 + 1)) s₀ := by
    have hg1 : Differentiable ℂ (dslope unifiedG₁ 1) := fun w ↦
      ((differentiable_unifiedG₁.analyticAt w).dslope 1).differentiableAt
    exact (hg1.comp differentiable_snd).differentiableAt.fun_mul
      ((differentiable_unifiedF₁.comp
        (differentiable_fst.add (differentiable_const 1))).differentiableAt)
  have hd3 : DifferentiableAt ℂ (fun s : ℂ × ℂ ↦ (1 / 2 : ℂ) * unifiedH₀ (s.1 + s.2)) s₀ :=
    ((differentiable_unifiedH₀.comp (differentiable_fst.add differentiable_snd)).const_mul
      (1 / 2 : ℂ)).differentiableAt
  have hsum : DifferentiableAt ℂ (fun s : ℂ × ℂ ↦ ∑ k ∈ (Finset.range M).filter Odd,
      Ring.choose (-s.2) k * unifiedHOdd k (s.1 + s.2) * riemannZeta (-k)) s₀ :=
    DifferentiableAt.fun_sum fun k _ ↦ by
      have hc : DifferentiableAt ℂ (fun s : ℂ × ℂ ↦ Ring.choose (-s.2) k) s₀ :=
        ((differentiable_ringChoose_neg_unified k).comp differentiable_snd).differentiableAt
      have hh : DifferentiableAt ℂ (fun s : ℂ × ℂ ↦ unifiedHOdd k (s.1 + s.2)) s₀ :=
        ((differentiable_unifiedHOdd k).comp
          (differentiable_fst.add differentiable_snd)).differentiableAt
      exact (hc.fun_mul hh).fun_mul (differentiableAt_const _)
  have hmt_dom : (s₀.1, (0 : ℂ), s₀.2) ∈ mordellTornheimMBDomain M (1 / 2) :=
    mem_mtMBDomain_zero_mid_half hM hs₀
  have hmt_at : DifferentiableAt ℂ
      (fun u : ℂ × ℂ × ℂ ↦ mordellTornheimMBIntegral u.1 u.2.1 u.2.2 ((M : ℝ) - 1 / 2))
      (s₀.1, 0, s₀.2) :=
    (differentiableOn_mordellTornheimMBIntegral hM (by norm_num) (by norm_num) _
      hmt_dom).differentiableAt ((isOpen_mordellTornheimMBDomain M (1 / 2)).mem_nhds hmt_dom)
  have hI : DifferentiableAt ℂ
      (fun s : ℂ × ℂ ↦ mordellTornheimMBIntegral s.1 0 s.2 ((M : ℝ) - 1 / 2)) s₀ := by
    change DifferentiableAt ℂ
      ((fun u : ℂ × ℂ × ℂ ↦ mordellTornheimMBIntegral u.1 u.2.1 u.2.2 ((M : ℝ) - 1 / 2)) ∘
        (fun s : ℂ × ℂ ↦ (s.1, (0 : ℂ), s.2))) s₀
    exact hmt_at.comp s₀ (by fun_prop)
  have hexp : DifferentiableAt ℂ (fun s : ℂ × ℂ ↦ 1 - unifiedExp (s.1 + s.2)) s₀ :=
    ((differentiable_const (1 : ℂ)).sub
      (differentiable_unifiedExp.comp (differentiable_fst.add differentiable_snd))).differentiableAt
  have hgam : DifferentiableAt ℂ (fun s : ℂ × ℂ ↦ (Complex.Gamma s.2)⁻¹) s₀ :=
    ((Complex.differentiable_one_div_Gamma).comp differentiable_snd).differentiableAt
  have htot : DifferentiableAt ℂ (fun s : ℂ × ℂ ↦ unifiedDoubleZetaMB M s.1 s.2) s₀ := by
    simpa only [unifiedDoubleZetaMB_def] using
      (((hd1.fun_add hd2).fun_sub hd3).fun_add hsum).fun_add ((hexp.fun_mul hgam).fun_mul hI)
  exact htot.differentiableWithinAt

private lemma analyticOnNhd_unifiedDoubleZetaMB {M N : ℕ} (hM : 1 ≤ M)
    (hsub : eulerZagierMBDomain N (1 / 2) ⊆ eulerZagierMBDomain M (1 / 2)) :
    AnalyticOnNhd ℂ (fun s : ℂ × ℂ ↦ unifiedDoubleZetaMB M s.1 s.2)
      (eulerZagierMBDomain N (1 / 2)) :=
  ((differentiableOn_unifiedDoubleZetaMB hM).mono hsub).analyticOnNhd_of_finiteDimensional
    (isOpen_eulerZagierMBDomain N (1 / 2))

private lemma riemannZeta_neg_even_of_pos {k : ℕ} (hk0 : k ≠ 0) (hk : Even k) :
    riemannZeta (-(k : ℂ)) = 0 := by
  rw [riemannZeta_neg_nat_eq_bernoulli]
  have hodd : Odd (k + 1) := hk.add_one
  have hgt : 1 < k + 1 := by
    rcases hk with ⟨m, hm⟩
    omega
  rw [bernoulli_eq_zero_of_odd hodd hgt]
  simp

private lemma unifiedDoubleZetaMB_eq_eulerZagierMB {M : ℕ} (hM : 1 ≤ M) {s₁ s₂ : ℂ}
    (hs₁ : s₁ ≠ 1) (hs_ns : (s₁, s₂) ∉ eulerZagierSingularSet) :
    unifiedDoubleZetaMB M s₁ s₂ =
      (1 - unifiedExp (s₁ + s₂)) * eulerZagierMB M (1 / 2) s₁ s₂ +
        unifiedExp s₂ * (1 + unifiedExp s₁) * riemannZeta s₁ * riemannZeta s₂ -
        unifiedExp (s₁ + s₂) * riemannZeta (s₁ + s₂) := by
  rw [mem_eulerZagierSingularSet_iff] at hs_ns
  push Not at hs_ns
  have hs₂ : s₂ ≠ 1 := hs_ns.1
  have hs₁₂_2 : s₁ + s₂ ≠ 2 := by simpa using hs_ns.2 0
  have hs₁₂_1 : s₁ + s₂ ≠ 1 := fun h ↦ hs_ns.2 1 (by norm_num; exact h)
  have hs₁_add : s₁ + 1 ≠ 2 := fun h ↦ hs₁ (by linear_combination h)
  have hs_diff : s₁ + s₂ ≠ s₁ + 1 := fun h ↦ hs₂ (by linear_combination h)
  have hs₂_sub : s₂ - 1 ≠ 0 := sub_ne_zero.mpr hs₂
  have hf1_main : unifiedF₁ (s₁ + s₂) = (1 - unifiedExp (s₁ + s₂)) * riemannZeta (s₁ + s₂ - 1) :=
    unifiedF₁_of_ne hs₁₂_2
  have hf1_base : unifiedF₁ (s₁ + 1) = (1 + unifiedExp s₁) * riemannZeta s₁ := by
    rw [unifiedF₁_of_ne hs₁_add, add_sub_cancel_right, unifiedExp_add, unifiedExp_one]
    ring
  have hd_f1 : dslope unifiedF₁ (s₁ + 1) (s₁ + s₂) =
      (s₂ - 1)⁻¹ * (unifiedF₁ (s₁ + s₂) - unifiedF₁ (s₁ + 1)) := by
    rw [dslope_of_ne _ hs_diff, slope_def_field,
      show (s₁ + s₂) - (s₁ + 1) = s₂ - 1 by ring, div_eq_inv_mul]
  have hd_g1 : dslope unifiedG₁ 1 s₂ = unifiedExp s₂ * riemannZeta s₂ + (s₂ - 1)⁻¹ := by
    rw [dslope_of_ne _ hs₂, slope_def_field, unifiedG₁_of_ne hs₂, unifiedG₁_one, div_eq_inv_mul]
    field_simp [hs₂_sub]
    ring
  have hhead : dslope unifiedF₁ (s₁ + 1) (s₁ + s₂) + dslope unifiedG₁ 1 s₂ * unifiedF₁ (s₁ + 1) =
      (1 - unifiedExp (s₁ + s₂)) * ((1 / (s₂ - 1)) * riemannZeta (s₁ + s₂ - 1)) +
        unifiedExp s₂ * (1 + unifiedExp s₁) * riemannZeta s₁ * riemannZeta s₂ := by
    rw [hd_f1, hd_g1, hf1_main, hf1_base]
    field_simp [hs₂_sub]
    ring
  have hh0 : -(1 / 2 : ℂ) * unifiedH₀ (s₁ + s₂) =
      (1 - unifiedExp (s₁ + s₂)) *
          (Ring.choose (-s₂) 0 * riemannZeta (s₁ + s₂ + (0 : ℕ)) * riemannZeta (-(0 : ℕ))) -
        unifiedExp (s₁ + s₂) * riemannZeta (s₁ + s₂) := by
    rw [unifiedH₀_of_ne hs₁₂_1]
    simp only [Ring.choose_zero_right, Nat.cast_zero, add_zero, neg_zero, riemannZeta_zero]
    ring
  have hsum_eq :
      (∑ k ∈ (Finset.range M).filter Odd,
        Ring.choose (-s₂) k * unifiedHOdd k (s₁ + s₂) * riemannZeta (-k)) =
      (1 - unifiedExp (s₁ + s₂)) *
        (∑ k ∈ (Finset.range M).erase 0,
          Ring.choose (-s₂) k * riemannZeta (s₁ + s₂ + k) * riemannZeta (-k)) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    have hsplit : (∑ k ∈ Finset.range M,
        if Odd k then Ring.choose (-s₂) k * unifiedHOdd k (s₁ + s₂) * riemannZeta (-k) else 0) =
        ∑ k ∈ (Finset.range M).erase 0,
          if Odd k then Ring.choose (-s₂) k * unifiedHOdd k (s₁ + s₂) * riemannZeta (-k)
          else 0 := by
      have h0_mem : 0 ∈ Finset.range M := Finset.mem_range.mpr hM
      rw [← Finset.add_sum_erase (Finset.range M) _ h0_mem]
      simp
    rw [hsplit]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    by_cases hodd : Odd k
    · rw [ite_eq_left hodd]
      have huk : s₁ + s₂ ≠ 1 - (k : ℂ) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have hm := hs_ns.2 (m + 2)
        intro h
        apply hm
        push_cast at h ⊢
        linear_combination h
      rw [unifiedHOdd_of_ne hodd huk]
      ring
    · rw [ite_eq_right hodd, riemannZeta_neg_even_of_pos hk0 (Nat.not_odd_iff_even.mp hodd)]
      ring
  have h0_mem : 0 ∈ Finset.range M := Finset.mem_range.mpr hM
  rw [unifiedDoubleZetaMB_def, eulerZagierMB_def]
  rw [← Finset.add_sum_erase (Finset.range M) _ h0_mem]
  rw [hhead, hsum_eq]
  linear_combination hh0

private lemma ball_mem_unifiedCheck {M : ℕ} (hM : 1 ≤ M) {s : ℂ × ℂ}
    (hs : s ∈ Metric.ball ((0 : ℂ), 3 + Complex.I) (1 / 4)) :
    s ∈ eulerZagierMBDomain M (1 / 2) ∧ s.1 ≠ 1 ∧ s ∉ eulerZagierSingularSet := by
  rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hs
  have h1 : ‖s.1 - 0‖ < 1 / 4 := lt_of_le_of_lt (le_max_left _ _) hs
  have h2 : ‖s.2 - (3 + Complex.I)‖ < 1 / 4 := lt_of_le_of_lt (le_max_right _ _) hs
  have h1_re : |s.1.re| < 1 / 4 := by
    simpa using (Complex.abs_re_le_norm (s.1 - 0)).trans_lt h1
  have h2_re : |s.2.re - 3| < 1 / 4 := by
    simpa using (Complex.abs_re_le_norm (s.2 - (3 + Complex.I))).trans_lt h2
  have hs1_lo : -1 / 4 < s.1.re := by linarith [(abs_lt.mp h1_re).1]
  have hs1_hi : s.1.re < 1 / 4 := by linarith [(abs_lt.mp h1_re).2]
  have hs2_lo : 11 / 4 < s.2.re := by linarith [(abs_lt.mp h2_re).1]
  have hs12_lo : 5 / 2 < (s.1 + s.2).re := by rw [Complex.add_re]; linarith
  have hM_ge : (1 : ℝ) ≤ M := by exact_mod_cast hM
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_eulerZagierMBDomain_iff]
    exact ⟨by linarith, by linarith⟩
  · intro h
    have hre := congrArg Complex.re h
    rw [one_re] at hre
    linarith
  · rw [mem_eulerZagierSingularSet_iff]
    push Not
    refine ⟨fun h ↦ ?_, fun l hl ↦ ?_⟩
    · have hre := congrArg Complex.re h
      rw [one_re] at hre
      linarith
    · have hre := congrArg Complex.re hl
      simp only [add_re, sub_re, natCast_re] at hre
      have h2re : ((2 : ℂ)).re = 2 := rfl
      linarith [Nat.cast_nonneg (α := ℝ) l]

private lemma unifiedDoubleZetaMB_eqOn_ball {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {s : ℂ × ℂ} (hs : s ∈ Metric.ball ((0 : ℂ), 3 + Complex.I) (1 / 4)) :
    unifiedDoubleZetaMB M₁ s.1 s.2 = unifiedDoubleZetaMB M₂ s.1 s.2 := by
  obtain ⟨hdom₁, hs1, hns⟩ := ball_mem_unifiedCheck hM₁ hs
  obtain ⟨hdom₂, _, _⟩ := ball_mem_unifiedCheck hM₂ hs
  rw [unifiedDoubleZetaMB_eq_eulerZagierMB hM₁ hs1 hns,
    unifiedDoubleZetaMB_eq_eulerZagierMB hM₂ hs1 hns,
    ← eulerZagierDoubleZeta_eq_mb hM₁ hdom₁ hns,
    ← eulerZagierDoubleZeta_eq_mb hM₂ hdom₂ hns]

private lemma unifiedDoubleZetaMB_congr {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {s₁ s₂ : ℂ} (hs₁ : (s₁, s₂) ∈ eulerZagierMBDomain M₁ (1 / 2))
    (hs₂ : (s₁, s₂) ∈ eulerZagierMBDomain M₂ (1 / 2)) :
    unifiedDoubleZetaMB M₁ s₁ s₂ = unifiedDoubleZetaMB M₂ s₁ s₂ := by
  let M : ℕ := min M₁ M₂
  have hM : 1 ≤ M := le_min hM₁ hM₂
  have hle₁ : (M : ℝ) ≤ M₁ := by exact_mod_cast min_le_left M₁ M₂
  have hle₂ : (M : ℝ) ≤ M₂ := by exact_mod_cast min_le_right M₁ M₂
  have hsub₁ : eulerZagierMBDomain M (1 / 2) ⊆ eulerZagierMBDomain M₁ (1 / 2) := fun s hs ↦ by
    rw [mem_eulerZagierMBDomain_iff] at hs ⊢
    exact ⟨by linarith, by linarith⟩
  have hsub₂ : eulerZagierMBDomain M (1 / 2) ⊆ eulerZagierMBDomain M₂ (1 / 2) := fun s hs ↦ by
    rw [mem_eulerZagierMBDomain_iff] at hs ⊢
    exact ⟨by linarith, by linarith⟩
  let z₀ : ℂ × ℂ := (0, 3 + Complex.I)
  have hz₀ : z₀ ∈ eulerZagierMBDomain M (1 / 2) :=
    (ball_mem_unifiedCheck hM (mem_ball_self (by norm_num))).1
  have hsW : (s₁, s₂) ∈ eulerZagierMBDomain M (1 / 2) := by
    rw [mem_eulerZagierMBDomain_iff] at hs₁ hs₂ ⊢
    rcases le_total M₁ M₂ with hle | hle
    · have hMeq : (M : ℝ) = M₁ := by exact_mod_cast min_eq_left hle
      exact ⟨by linarith, by linarith⟩
    · have hMeq : (M : ℝ) = M₂ := by exact_mod_cast min_eq_right hle
      exact ⟨by linarith, by linarith⟩
  let line : ℂ → ℂ × ℂ := fun w ↦ (z₀.1 + w * (s₁ - z₀.1), z₀.2 + w * (s₂ - z₀.2))
  have hline_cont : Continuous line :=
    (continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.mul continuous_const))
  have hline_diff : Differentiable ℂ line :=
    (differentiable_id.mul_const _).const_add _ |>.prodMk
      ((differentiable_id.mul_const _).const_add _)
  let U : Set ℂ := line ⁻¹' eulerZagierMBDomain M (1 / 2)
  have hU_open : IsOpen U := (isOpen_eulerZagierMBDomain M (1 / 2)).preimage hline_cont
  have hU_conv : Convex ℝ U := fun x hx y hy a b ha hb hab ↦ by
    simp only [U, mem_preimage, line] at hx hy ⊢
    have hcomb :
        (z₀.1 + ((a : ℂ) * x + (b : ℂ) * y) * (s₁ - z₀.1),
         z₀.2 + ((a : ℂ) * x + (b : ℂ) * y) * (s₂ - z₀.2)) =
        a • (z₀.1 + x * (s₁ - z₀.1), z₀.2 + x * (s₂ - z₀.2)) +
          b • (z₀.1 + y * (s₁ - z₀.1), z₀.2 + y * (s₂ - z₀.2)) := by
      have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, Complex.real_smul]
        linear_combination z₀.1 * habC
      · simp only [Prod.snd_add, Prod.smul_snd, Complex.real_smul]
        calc z₀.2 + ((a : ℂ) * x + (b : ℂ) * y) * (s₂ - z₀.2)
          _ = ((a : ℂ) + (b : ℂ)) * z₀.2 +
                ((a : ℂ) * x + (b : ℂ) * y) * (s₂ - z₀.2) := by rw [habC, one_mul]
          _ = (a : ℂ) * (z₀.2 + x * (s₂ - z₀.2)) + (b : ℂ) * (z₀.2 + y * (s₂ - z₀.2)) := by
                ring
    simpa only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul] using
      hcomb ▸ convex_eulerZagierMBDomain M (1 / 2) hx hy ha hb hab
  have h0U : (0 : ℂ) ∈ U := by simpa [U, line] using hz₀
  have h1U : (1 : ℂ) ∈ U := by simpa [U, line] using hsW
  have hg1 : DifferentiableOn ℂ (fun w : ℂ ↦ unifiedDoubleZetaMB M₁ (line w).1 (line w).2) U :=
    ((differentiableOn_unifiedDoubleZetaMB hM₁).mono hsub₁).comp hline_diff.differentiableOn
      fun _ hw ↦ hw
  have hg2 : DifferentiableOn ℂ (fun w : ℂ ↦ unifiedDoubleZetaMB M₂ (line w).1 (line w).2) U :=
    ((differentiableOn_unifiedDoubleZetaMB hM₂).mono hsub₂).comp hline_diff.differentiableOn
      fun _ hw ↦ hw
  have han1 : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ unifiedDoubleZetaMB M₁ (line w).1 (line w).2) U :=
    hg1.analyticOnNhd_of_finiteDimensional hU_open
  have han2 : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ unifiedDoubleZetaMB M₂ (line w).1 (line w).2) U :=
    hg2.analyticOnNhd_of_finiteDimensional hU_open
  have hev :
      (fun w : ℂ ↦ unifiedDoubleZetaMB M₁ (line w).1 (line w).2) =ᶠ[𝓝 0]
      fun w : ℂ ↦ unifiedDoubleZetaMB M₂ (line w).1 (line w).2 := by
    have hmem : ∀ᶠ w : ℂ in 𝓝 0, line w ∈ Metric.ball z₀ (1 / 4) := by
      have h0 : line 0 = z₀ := by simp [line]
      exact (hline_cont.tendsto 0).eventually
        (by rw [h0]; exact Metric.ball_mem_nhds z₀ (by norm_num))
    filter_upwards [hmem] with w hw
    exact unifiedDoubleZetaMB_eqOn_ball hM₁ hM₂ hw
  have hres := han1.eqOn_of_preconnected_of_eventuallyEq han2 hU_conv.isPreconnected h0U hev h1U
  simpa [line] using hres

/-- Komori's entire unified double zeta function $\zeta_U(s_1, s_2)$, defined on all of
$\mathbb{C}^2$ via Mellin--Barnes strip representations. -/
@[expose] noncomputable def unifiedDoubleZeta (s₁ s₂ : ℂ) : ℂ :=
  let M : ℕ := max 1 (Nat.ceil (max (-s₂.re) (1 - (s₁ + s₂).re)) + 2)
  unifiedDoubleZetaMB M s₁ s₂

/-- Definitional unfolding of `MultipleZeta.unifiedDoubleZeta`. -/
theorem unifiedDoubleZeta_def (s₁ s₂ : ℂ) :
    unifiedDoubleZeta s₁ s₂ =
      let M : ℕ := max 1 (Nat.ceil (max (-s₂.re) (1 - (s₁ + s₂).re)) + 2)
      unifiedDoubleZetaMB M s₁ s₂ := rfl

/-- Agreement of `MultipleZeta.unifiedDoubleZeta` with `unifiedDoubleZetaMB M` on every strip
`eulerZagierMBDomain M (1 / 2)` for $M \ge 1$. -/
theorem unifiedDoubleZeta_eq_mb {M : ℕ} (hM : 1 ≤ M) {s₁ s₂ : ℂ}
    (hs : (s₁, s₂) ∈ eulerZagierMBDomain M (1 / 2)) :
    unifiedDoubleZeta s₁ s₂ = unifiedDoubleZetaMB M s₁ s₂ := by
  obtain ⟨hM₀, hs₀⟩ := mem_eulerZagierMBDomain_half (s₁, s₂)
  rw [unifiedDoubleZeta_def]
  exact unifiedDoubleZetaMB_congr hM₀ hM hs₀ hs

/-- Global joint complex differentiability (entirety) of `MultipleZeta.unifiedDoubleZeta` on
$\mathbb{C}^2$. -/
theorem differentiable_unifiedDoubleZeta :
    Differentiable ℂ (fun s : ℂ × ℂ ↦ unifiedDoubleZeta s.1 s.2) := by
  intro s₀
  let M : ℕ := max 1 (Nat.ceil (max (-s₀.2.re) (1 - (s₀.1 + s₀.2).re)) + 2)
  obtain ⟨hM, hs₀_dom⟩ := mem_eulerZagierMBDomain_half s₀
  have hdiff : DifferentiableAt ℂ (fun s : ℂ × ℂ ↦ unifiedDoubleZetaMB M s.1 s.2) s₀ :=
    (differentiableOn_unifiedDoubleZetaMB hM s₀ hs₀_dom).differentiableAt
      ((isOpen_eulerZagierMBDomain M (1 / 2)).mem_nhds hs₀_dom)
  have heq : (fun s : ℂ × ℂ ↦ unifiedDoubleZetaMB M s.1 s.2) =ᶠ[𝓝 s₀]
      fun s ↦ unifiedDoubleZeta s.1 s.2 := by
    filter_upwards [(isOpen_eulerZagierMBDomain M (1 / 2)).mem_nhds hs₀_dom] with s hs
    exact (unifiedDoubleZeta_eq_mb hM hs).symm
  exact hdiff.congr_of_eventuallyEq heq.symm

/-- Analytic bridge expressing `MultipleZeta.unifiedDoubleZeta` in terms of
`MultipleZeta.eulerZagierDoubleZeta` and `riemannZeta` away from $s_1 = 1$ and the Euler--Zagier
singular hyperplanes. -/
theorem unifiedDoubleZeta_eq_eulerZagierDoubleZeta {s₁ s₂ : ℂ} (hs₁ : s₁ ≠ 1)
    (h₁ : (s₁, s₂) ∉ eulerZagierSingularSet)
    (h₂ : (s₂, s₁) ∉ eulerZagierSingularSet) :
    unifiedDoubleZeta s₁ s₂ =
      Complex.exp ((Real.pi : ℂ) * Complex.I * (s₁ + s₂)) * eulerZagierDoubleZeta s₂ s₁ +
        Complex.exp ((Real.pi : ℂ) * Complex.I * s₂) * riemannZeta s₁ * riemannZeta s₂ +
        eulerZagierDoubleZeta s₁ s₂ := by
  obtain ⟨hM, hs_dom⟩ := mem_eulerZagierMBDomain_half (s₁, s₂)
  have hsum : s₁ + s₂ ≠ 1 := by
    rw [mem_eulerZagierSingularSet_iff] at h₁
    push Not at h₁
    intro h
    exact h₁.2 1 (by norm_num; exact h)
  have hst := eulerZagierDoubleZeta_stuffle h₁ h₂ hsum
  rw [unifiedDoubleZeta_eq_mb hM hs_dom, unifiedDoubleZetaMB_eq_eulerZagierMB hM hs₁ h₁,
    ← eulerZagierDoubleZeta_eq_mb hM hs_dom h₁, ← unifiedExp_apply (s₁ + s₂),
    ← unifiedExp_apply s₂, unifiedExp_add]
  linear_combination -(unifiedExp s₁ * unifiedExp s₂) * hst

end UnifiedDoubleZetaContinuation

/-! ### Polynomial Extension $\mathcal{Z}[\pi i]$ and Quotient Equivalence -/

section UnifiedMZVQuotient

/-- The $\mathbb{Q}$-subalgebra $\mathcal{Z}[\pi i] \subseteq \mathbb{C}$ generated by
$\mathcal{Z} \subseteq \mathbb{R} \subseteq \mathbb{C}$ and $\pi i$. -/
@[expose] noncomputable def mzvPiISubalgebra : Subalgebra ℚ ℂ :=
  Algebra.adjoin ℚ ((Complex.ofReal '' (mzvSubalgebra : Set ℝ)) ∪ {Real.pi * Complex.I})

/-- Definitional unfolding of `MultipleZeta.mzvPiISubalgebra`. -/
theorem mzvPiISubalgebra_def :
    mzvPiISubalgebra =
      Algebra.adjoin ℚ ((Complex.ofReal '' (mzvSubalgebra : Set ℝ)) ∪ {Real.pi * Complex.I}) := rfl

/-- Every element of `mzvSubalgebra` casts to an element of `mzvPiISubalgebra`. -/
theorem ofReal_mem_mzvPiISubalgebra {x : ℝ} (hx : x ∈ mzvSubalgebra) :
    (x : ℂ) ∈ mzvPiISubalgebra :=
  Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)

/-- The element $\pi i$ belongs to `mzvPiISubalgebra`. -/
theorem pi_mul_I_mem_mzvPiISubalgebra : (Real.pi : ℂ) * Complex.I ∈ mzvPiISubalgebra :=
  Algebra.subset_adjoin (Or.inr rfl)

/-- Canonical $\mathbb{Q}$-algebra inclusion $\mathcal{Z} \to_{\mathbb{Q}} \mathcal{Z}[\pi i]$. -/
@[expose] noncomputable def mzvToMzvPiI : mzvSubalgebra →ₐ[ℚ] mzvPiISubalgebra where
  toFun x := ⟨(x.1 : ℂ), ofReal_mem_mzvPiISubalgebra x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)
  commutes' _ := Subtype.ext (by simp)

/-- Pointwise coercion of `MultipleZeta.mzvToMzvPiI`. -/
@[simp]
theorem mzvToMzvPiI_apply (x : mzvSubalgebra) :
    ((mzvToMzvPiI x : mzvPiISubalgebra) : ℂ) = (x.1 : ℂ) := rfl

/-- Injectivity of `MultipleZeta.mzvToMzvPiI`. -/
theorem mzvToMzvPiI_injective : Function.Injective mzvToMzvPiI := fun x y h ↦ by
  apply Subtype.ext
  exact Complex.ofReal_injective (congrArg (Subalgebra.val mzvPiISubalgebra) h)

/-- The distinguished generator $\pi i \in \mathcal{Z}[\pi i]$. -/
@[expose] noncomputable def piIInMzvPiI : mzvPiISubalgebra :=
  ⟨(Real.pi : ℂ) * Complex.I, pi_mul_I_mem_mzvPiISubalgebra⟩

/-- Definitional unfolding of `MultipleZeta.piIInMzvPiI`. -/
theorem piIInMzvPiI_def :
    piIInMzvPiI = ⟨(Real.pi : ℂ) * Complex.I, pi_mul_I_mem_mzvPiISubalgebra⟩ := rfl

/-- Underlying complex value of `MultipleZeta.piIInMzvPiI`. -/
@[simp]
theorem coe_piIInMzvPiI : ((piIInMzvPiI : mzvPiISubalgebra) : ℂ) = (Real.pi : ℂ) * Complex.I := rfl

/-- Relation $(\pi i)^2 = -\pi^2$ inside `mzvPiISubalgebra`. -/
theorem mzvToMzvPiI_piSq :
    mzvToMzvPiI piSqInMzvSubalgebra = -(piIInMzvPiI * piIInMzvPiI) := by
  apply Subtype.ext
  simp only [mzvToMzvPiI_apply, coe_piSqInMzvSubalgebra, NegMemClass.coe_neg,
    MulMemClass.coe_mul, coe_piIInMzvPiI]
  rw [show ((Real.pi : ℂ) * Complex.I) * ((Real.pi : ℂ) * Complex.I) =
      (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 by ring, Complex.I_sq]
  push_cast
  ring

/-- The principal ideal $(\pi i)\mathcal{Z}[\pi i] \subseteq \mathcal{Z}[\pi i]$. -/
@[expose] noncomputable def piIMzvIdeal : Ideal mzvPiISubalgebra :=
  Ideal.span {piIInMzvPiI}

/-- Definitional unfolding of `MultipleZeta.piIMzvIdeal`. -/
theorem piIMzvIdeal_def : piIMzvIdeal = Ideal.span {piIInMzvPiI} := rfl

/-- Membership characterization for `MultipleZeta.piIMzvIdeal`. -/
@[simp]
theorem mem_piIMzvIdeal_iff {z : mzvPiISubalgebra} :
    z ∈ piIMzvIdeal ↔ ∃ w : mzvPiISubalgebra, z = piIInMzvPiI * w := by
  rw [piIMzvIdeal_def, Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right]

/-- The generator $\pi i$ belongs to `piIMzvIdeal`. -/
theorem piIInMzvPiI_mem_piIMzvIdeal : piIInMzvPiI ∈ piIMzvIdeal :=
  mem_piIMzvIdeal_iff.mpr ⟨1, (mul_one _).symm⟩

/-- Non-vacuity witness: `piIMzvIdeal` contains the nonzero element `piIInMzvPiI`. -/
theorem exists_ne_zero_mem_piIMzvIdeal :
    ∃ z : mzvPiISubalgebra, z ≠ 0 ∧ z ∈ piIMzvIdeal :=
  ⟨piIInMzvPiI, fun h ↦ by
    have hc := congrArg (Subalgebra.val mzvPiISubalgebra) h
    simp only [coe_piIInMzvPiI, Subalgebra.coe_val, ZeroMemClass.coe_zero, mul_eq_zero,
      ofReal_eq_zero, Complex.I_ne_zero, or_false] at hc
    exact Real.pi_ne_zero hc, piIInMzvPiI_mem_piIMzvIdeal⟩

/-- The quotient $\mathbb{Q}$-algebra $\mathcal{Z}[\pi i] / (\pi i)\mathcal{Z}[\pi i]$. -/
abbrev UnifiedMZVQuot : Type := mzvPiISubalgebra ⧸ piIMzvIdeal

/-- Canonical quotient ring homomorphism $\mathcal{Z}[\pi i] \to \mathcal{Z}[\pi i] / (\pi i)$. -/
@[expose] noncomputable def mkUnifiedMZV : mzvPiISubalgebra →+* UnifiedMZVQuot :=
  Ideal.Quotient.mk piIMzvIdeal

/-- Canonical quotient $\mathbb{Q}$-algebra homomorphism
$\mathcal{Z}[\pi i] \to_{\mathbb{Q}} \mathcal{Z}[\pi i] / (\pi i)$. -/
@[expose] noncomputable def mkUnifiedMZVₐ : mzvPiISubalgebra →ₐ[ℚ] UnifiedMZVQuot :=
  Ideal.Quotient.mkₐ ℚ piIMzvIdeal

/-- Definitional unfolding of `MultipleZeta.mkUnifiedMZV`. -/
theorem mkUnifiedMZV_def : mkUnifiedMZV = Ideal.Quotient.mk piIMzvIdeal := rfl

/-- Definitional unfolding of `MultipleZeta.mkUnifiedMZVₐ`. -/
theorem mkUnifiedMZVₐ_def : mkUnifiedMZVₐ = Ideal.Quotient.mkₐ ℚ piIMzvIdeal := rfl

/-- Agreement of `mkUnifiedMZVₐ` and `mkUnifiedMZV` on elements. -/
@[simp]
theorem mkUnifiedMZVₐ_apply (z : mzvPiISubalgebra) : mkUnifiedMZVₐ z = mkUnifiedMZV z := rfl

/-- Surjectivity of `MultipleZeta.mkUnifiedMZV`. -/
theorem mkUnifiedMZV_surjective : Function.Surjective mkUnifiedMZV :=
  Ideal.Quotient.mk_surjective

/-- Kernel membership characterization for `MultipleZeta.mkUnifiedMZV`. -/
@[simp]
theorem mkUnifiedMZV_eq_zero_iff {z : mzvPiISubalgebra} :
    mkUnifiedMZV z = 0 ↔ z ∈ piIMzvIdeal :=
  Ideal.Quotient.eq_zero_iff_mem

/-- Equality characterization in `MultipleZeta.UnifiedMZVQuot`. -/
@[simp]
theorem mkUnifiedMZV_eq_iff {z w : mzvPiISubalgebra} :
    mkUnifiedMZV z = mkUnifiedMZV w ↔ z - w ∈ piIMzvIdeal :=
  Ideal.Quotient.eq

/-- Vanishing of `mkUnifiedMZV piIInMzvPiI` in `MultipleZeta.UnifiedMZVQuot`. -/
@[simp]
theorem mkUnifiedMZV_piI : mkUnifiedMZV piIInMzvPiI = 0 :=
  mkUnifiedMZV_eq_zero_iff.mpr piIInMzvPiI_mem_piIMzvIdeal

private noncomputable def mzvPiISubalgebraModel : Subalgebra ℚ ℂ where
  carrier := {z : ℂ | ∃ a b : mzvSubalgebra,
    z = (a.1 : ℂ) + (b.1 : ℂ) * ((Real.pi : ℂ) * Complex.I)}
  mul_mem' := by
    rintro z₁ z₂ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ * a₂ - piSqInMzvSubalgebra * (b₁ * b₂), a₁ * b₂ + b₁ * a₂, ?_⟩
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_add, coe_piSqInMzvSubalgebra]
    push_cast
    calc ((a₁.1 : ℂ) + (b₁.1 : ℂ) * ((Real.pi : ℂ) * Complex.I)) *
          ((a₂.1 : ℂ) + (b₂.1 : ℂ) * ((Real.pi : ℂ) * Complex.I))
      _ = (a₁.1 : ℂ) * (a₂.1 : ℂ) +
            ((b₁.1 : ℂ) * (b₂.1 : ℂ) * (Real.pi : ℂ) ^ 2) * Complex.I ^ 2 +
            ((a₁.1 : ℂ) * (b₂.1 : ℂ) + (b₁.1 : ℂ) * (a₂.1 : ℂ)) *
              ((Real.pi : ℂ) * Complex.I) := by ring
      _ = ((a₁.1 : ℂ) * (a₂.1 : ℂ) - (Real.pi : ℂ) ^ 2 * ((b₁.1 : ℂ) * (b₂.1 : ℂ))) +
            ((a₁.1 : ℂ) * (b₂.1 : ℂ) + (b₁.1 : ℂ) * (a₂.1 : ℂ)) *
              ((Real.pi : ℂ) * Complex.I) := by rw [Complex.I_sq]; ring
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro z₁ z₂ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    simp only [Subalgebra.coe_add, ofReal_add]
    ring
  zero_mem' := ⟨0, 0, by simp⟩
  algebraMap_mem' q := ⟨algebraMap ℚ mzvSubalgebra q, 0, by
    have hq : ((algebraMap ℚ mzvSubalgebra q : mzvSubalgebra) : ℝ) = (q : ℝ) := by
      simp [Algebra.algebraMap_eq_smul_one, Rat.smul_def]
    simp [hq]⟩

private lemma mzvPiISubalgebra_le_model : mzvPiISubalgebra ≤ mzvPiISubalgebraModel := by
  refine Algebra.adjoin_le fun z hz ↦ ?_
  rcases hz with ⟨x, hx, rfl⟩ | rfl
  · exact ⟨⟨x, hx⟩, 0, by simp⟩
  · exact ⟨0, 1, by simp⟩

/-- For every $z \in \mathcal{Z}[\pi i]$, the real part $\mathrm{Re}(z)$ lies in `mzvSubalgebra`. -/
theorem re_mem_mzvSubalgebra_of_mem_mzvPiISubalgebra {z : ℂ} (hz : z ∈ mzvPiISubalgebra) :
    z.re ∈ mzvSubalgebra := by
  obtain ⟨a, b, rfl⟩ := mzvPiISubalgebra_le_model hz
  simp [Complex.add_re, Complex.mul_re]

/-- For every $z \in \mathcal{Z}[\pi i]$, $\mathrm{Im}(z) / \pi$ lies in `mzvSubalgebra`. -/
theorem im_div_pi_mem_mzvSubalgebra_of_mem_mzvPiISubalgebra {z : ℂ} (hz : z ∈ mzvPiISubalgebra) :
    z.im / Real.pi ∈ mzvSubalgebra := by
  obtain ⟨a, b, rfl⟩ := mzvPiISubalgebra_le_model hz
  have him : (((a.1 : ℂ) + (b.1 : ℂ) * ((Real.pi : ℂ) * Complex.I)).im) / Real.pi = b.1 := by
    simp [Complex.add_im, Complex.mul_im, mul_div_cancel_right₀ _ Real.pi_ne_zero]
  rw [him]
  exact b.2

/-- **Unique decomposition in $\mathcal{Z}[\pi i]$**: every $z \in \mathcal{Z}[\pi i]$ has a
unique representation $z = a + b \pi i$ with $a, b \in \mathcal{Z}$. -/
theorem existsUnique_decomp_mzvPiISubalgebra (z : mzvPiISubalgebra) :
    ∃! ab : mzvSubalgebra × mzvSubalgebra,
      (z : ℂ) = (ab.1.1 : ℂ) + (ab.2.1 : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
  refine ⟨(⟨(z : ℂ).re, re_mem_mzvSubalgebra_of_mem_mzvPiISubalgebra z.2⟩,
      ⟨(z : ℂ).im / Real.pi, im_div_pi_mem_mzvSubalgebra_of_mem_mzvPiISubalgebra z.2⟩), ?_, ?_⟩
  · apply Complex.ext
    · simp [Complex.add_re, Complex.mul_re]
    · simp [Complex.add_im, Complex.mul_im, div_mul_cancel₀ _ Real.pi_ne_zero]
  · rintro ⟨a, b⟩ hab
    have hre := congrArg Complex.re hab
    have him := congrArg Complex.im hab
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, zero_mul, add_zero] at hre
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_mul, zero_add] at him
    ext
    · exact hre.symm
    · exact (eq_div_iff Real.pi_ne_zero).mpr him.symm

/-- Canonical internal decomposition of an element $z : \mathcal{Z}[\pi i]$ as
`mzvToMzvPiI a + mzvToMzvPiI b * piIInMzvPiI`. -/
theorem eq_add_mul_piI_mzvPiISubalgebra (z : mzvPiISubalgebra) :
    z = mzvToMzvPiI ⟨(z : ℂ).re, re_mem_mzvSubalgebra_of_mem_mzvPiISubalgebra z.2⟩ +
      mzvToMzvPiI ⟨(z : ℂ).im / Real.pi,
        im_div_pi_mem_mzvSubalgebra_of_mem_mzvPiISubalgebra z.2⟩ * piIInMzvPiI := by
  apply Subtype.ext
  apply Complex.ext
  · simp [Complex.add_re, Complex.mul_re]
  · simp [Complex.add_im, Complex.mul_im, div_mul_cancel₀ _ Real.pi_ne_zero]

private noncomputable def mzvPiIToSymmetricMZVHom : mzvPiISubalgebra →ₐ[ℚ] SymmetricMZVQuot where
  toFun z := mkSymmetricMZV ⟨(z : ℂ).re, re_mem_mzvSubalgebra_of_mem_mzvPiISubalgebra z.2⟩
  map_one' := by
    change mkSymmetricMZV (1 : mzvSubalgebra) = 1
    exact map_one mkSymmetricMZV
  map_mul' z₁ z₂ := by
    rw [← map_mul mkSymmetricMZV, mkSymmetricMZV_eq_iff, mem_piSqIdeal_iff]
    let b₁ : mzvSubalgebra := ⟨(z₁ : ℂ).im / Real.pi,
      im_div_pi_mem_mzvSubalgebra_of_mem_mzvPiISubalgebra z₁.2⟩
    let b₂ : mzvSubalgebra := ⟨(z₂ : ℂ).im / Real.pi,
      im_div_pi_mem_mzvSubalgebra_of_mem_mzvPiISubalgebra z₂.2⟩
    refine ⟨-(b₁ * b₂), Subtype.ext ?_⟩
    simp only [Subalgebra.coe_sub, NegMemClass.coe_neg,
      coe_piSqInMzvSubalgebra, MulMemClass.coe_mul, Complex.mul_re]
    have him₁ : (z₁ : ℂ).im = b₁.1 * Real.pi := by
      dsimp [b₁]
      rw [div_mul_cancel₀ _ Real.pi_ne_zero]
    have him₂ : (z₂ : ℂ).im = b₂.1 * Real.pi := by
      dsimp [b₂]
      rw [div_mul_cancel₀ _ Real.pi_ne_zero]
    rw [him₁, him₂]
    ring
  map_zero' := by
    change mkSymmetricMZV (0 : mzvSubalgebra) = 0
    exact map_zero mkSymmetricMZV
  map_add' z₁ z₂ := by
    rw [← map_add mkSymmetricMZV]
    congr 1
  commutes' q := by
    have hq : ((algebraMap ℚ mzvSubalgebra q : mzvSubalgebra) : ℝ) = (q : ℝ) := by
      simp [Algebra.algebraMap_eq_smul_one, Rat.smul_def]
    have hre : ((algebraMap ℚ mzvPiISubalgebra q : mzvPiISubalgebra) : ℂ).re = (q : ℝ) := by
      simp [Algebra.algebraMap_eq_smul_one, Rat.smul_def]
    have hmem : ((algebraMap ℚ mzvPiISubalgebra q : mzvPiISubalgebra) : ℂ).re ∈ mzvSubalgebra :=
      re_mem_mzvSubalgebra_of_mem_mzvPiISubalgebra (algebraMap ℚ mzvPiISubalgebra q).2
    have hsub : (⟨((algebraMap ℚ mzvPiISubalgebra q : mzvPiISubalgebra) : ℂ).re, hmem⟩ :
        mzvSubalgebra) = algebraMap ℚ mzvSubalgebra q := Subtype.ext (hre.trans hq.symm)
    change mkSymmetricMZV ⟨((algebraMap ℚ mzvPiISubalgebra q : mzvPiISubalgebra) : ℂ).re, hmem⟩ =
      algebraMap ℚ SymmetricMZVQuot q
    rw [hsub]
    exact mkSymmetricMZVₐ.commutes q

private noncomputable def unifiedToSymmetricHom : UnifiedMZVQuot →ₐ[ℚ] SymmetricMZVQuot :=
  Ideal.Quotient.liftₐ piIMzvIdeal mzvPiIToSymmetricMZVHom fun z hz ↦ by
    obtain ⟨w, rfl⟩ := mem_piIMzvIdeal_iff.mp hz
    rw [map_mul]
    have hpi : mzvPiIToSymmetricMZVHom piIInMzvPiI = 0 := by
      have hre : ((Real.pi : ℂ) * Complex.I).re = 0 := by simp
      have hmem : ((Real.pi : ℂ) * Complex.I).re ∈ mzvSubalgebra :=
        re_mem_mzvSubalgebra_of_mem_mzvPiISubalgebra piIInMzvPiI.2
      have h0 : (⟨((Real.pi : ℂ) * Complex.I).re, hmem⟩ : mzvSubalgebra) = 0 :=
        Subtype.ext hre
      change mkSymmetricMZV ⟨((Real.pi : ℂ) * Complex.I).re, hmem⟩ = 0
      rw [h0, map_zero]
    rw [hpi, zero_mul]

private noncomputable def symmetricToUnifiedHom : SymmetricMZVQuot →ₐ[ℚ] UnifiedMZVQuot :=
  Ideal.Quotient.liftₐ piSqIdeal (mkUnifiedMZVₐ.comp mzvToMzvPiI) fun x hx ↦ by
    obtain ⟨y, rfl⟩ := mem_piSqIdeal_iff.mp hx
    rw [AlgHom.comp_apply, mkUnifiedMZVₐ_apply, _root_.map_mul, _root_.map_mul, mzvToMzvPiI_piSq,
      _root_.map_neg, _root_.map_mul, mkUnifiedMZV_piI, mul_zero, neg_zero, zero_mul]

/-- Canonical $\mathbb{Q}$-algebra isomorphism
$\mathcal{Z}[\pi i] / (\pi i)\mathcal{Z}[\pi i] \simeq_{\mathbb{Q}} \mathcal{Z} / \pi^2\mathcal{Z}$
sending $x \mapsto \pi_{\mathcal{S}}(x)$ for $x \in \mathcal{Z}$ and $\pi i \mapsto 0$. -/
noncomputable def unifiedMZVQuotAlgEquiv : UnifiedMZVQuot ≃ₐ[ℚ] SymmetricMZVQuot :=
  AlgEquiv.ofAlgHom unifiedToSymmetricHom symmetricToUnifiedHom
    (AlgHom.ext fun q ↦ by
      obtain ⟨x, rfl⟩ := mkSymmetricMZV_surjective q
      change unifiedToSymmetricHom (symmetricToUnifiedHom (mkSymmetricMZV x)) = mkSymmetricMZV x
      have h1 : symmetricToUnifiedHom (mkSymmetricMZV x) = mkUnifiedMZV (mzvToMzvPiI x) :=
        Ideal.Quotient.liftₐ_apply _ _ _ _
      have h2 : unifiedToSymmetricHom (mkUnifiedMZV (mzvToMzvPiI x)) =
          mzvPiIToSymmetricMZVHom (mzvToMzvPiI x) :=
        Ideal.Quotient.liftₐ_apply _ _ _ _
      rw [h1, h2]
      change mkSymmetricMZV ⟨(x.1 : ℂ).re, _⟩ = mkSymmetricMZV x
      congr 1)
    (AlgHom.ext fun q ↦ by
      obtain ⟨z, rfl⟩ := mkUnifiedMZV_surjective q
      change symmetricToUnifiedHom (unifiedToSymmetricHom (mkUnifiedMZV z)) = mkUnifiedMZV z
      have h1 : unifiedToSymmetricHom (mkUnifiedMZV z) = mzvPiIToSymmetricMZVHom z :=
        Ideal.Quotient.liftₐ_apply _ _ _ _
      rw [h1]
      change symmetricToUnifiedHom
        (mkSymmetricMZV ⟨(z : ℂ).re, re_mem_mzvSubalgebra_of_mem_mzvPiISubalgebra z.2⟩) =
        mkUnifiedMZV z
      have h2 : symmetricToUnifiedHom
          (mkSymmetricMZV ⟨(z : ℂ).re, re_mem_mzvSubalgebra_of_mem_mzvPiISubalgebra z.2⟩) =
          mkUnifiedMZV (mzvToMzvPiI
            ⟨(z : ℂ).re, re_mem_mzvSubalgebra_of_mem_mzvPiISubalgebra z.2⟩) :=
        Ideal.Quotient.liftₐ_apply _ _ _ _
      rw [h2]
      conv_rhs => rw [eq_add_mul_piI_mzvPiISubalgebra z]
      rw [map_add, map_mul, mkUnifiedMZV_piI, mul_zero, add_zero])

/-- Action of `MultipleZeta.unifiedMZVQuotAlgEquiv` on the image of `mzvToMzvPiI x`. -/
@[simp]
theorem unifiedMZVQuotAlgEquiv_mk_mzvToMzvPiI (x : mzvSubalgebra) :
    unifiedMZVQuotAlgEquiv (mkUnifiedMZV (mzvToMzvPiI x)) = mkSymmetricMZV x := by
  change unifiedToSymmetricHom (mkUnifiedMZV (mzvToMzvPiI x)) = mkSymmetricMZV x
  rw [unifiedToSymmetricHom, Ideal.Quotient.liftₐ_apply]
  change mkSymmetricMZV ⟨(x.1 : ℂ).re, _⟩ = mkSymmetricMZV x
  congr 1

/-- Action of `MultipleZeta.unifiedMZVQuotAlgEquiv` on the image of `piIInMzvPiI`. -/
theorem unifiedMZVQuotAlgEquiv_mk_piI :
    unifiedMZVQuotAlgEquiv (mkUnifiedMZV piIInMzvPiI) = 0 := by
  rw [mkUnifiedMZV_piI, map_zero]

/-- Action of `MultipleZeta.unifiedMZVQuotAlgEquiv.symm` on `mkSymmetricMZV x`. -/
@[simp]
theorem unifiedMZVQuotAlgEquiv_symm_mk (x : mzvSubalgebra) :
    unifiedMZVQuotAlgEquiv.symm (mkSymmetricMZV x) = mkUnifiedMZV (mzvToMzvPiI x) := by
  apply unifiedMZVQuotAlgEquiv.injective
  rw [AlgEquiv.apply_symm_apply, unifiedMZVQuotAlgEquiv_mk_mzvToMzvPiI]

end UnifiedMZVQuotient

end MultipleZeta
