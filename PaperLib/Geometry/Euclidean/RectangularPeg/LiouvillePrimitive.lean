/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Manifold.Instances.AddCircle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Liouville Pullback Primitives on the Additive Circle

Pullback primitives of the standard Liouville one-form $\lambda = y\,dx$ along periodic planar
curves $c : \mathbb{R}/\mathbb{Z} \to \mathbb{R}^2$ lifted to the universal cover $\mathbb{R}$,
together with uniqueness up to global constants, integer-shift quasi-periodicity, the canonical
smooth integral primitive, and an oscillatory counterexample showing that uniform convergence of
smooth periodic loops does not force locally uniform convergence of their Liouville primitives.
All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.EuclideanGeometry.IsLiouvillePrimitive`: predicate that `F : ℝ → ℝ` is an
  antiderivative of `t ↦ c t 1 * deriv (fun s : ℝ ↦ c s 0) t`.
* `PaperLib.EuclideanGeometry.smoothLiouvillePrimitive`: canonical primitive normalized at `0` by
  `∫ s in (0 : ℝ)..t, c s 1 * deriv (fun u : ℝ ↦ c u 0) s`.

## Main results

* `PaperLib.EuclideanGeometry.isLiouvillePrimitive_def`,
  `PaperLib.EuclideanGeometry.smoothLiouvillePrimitive_def`,
  `PaperLib.EuclideanGeometry.smoothLiouvillePrimitive_zero`.
* `PaperLib.EuclideanGeometry.IsLiouvillePrimitive.sub_eq_const`: any two Liouville pullback
  primitives of the same curve differ by a global constant.
* `PaperLib.EuclideanGeometry.IsLiouvillePrimitive.add_int_eq`: integer-shift quasi-periodicity
  `F (k + s) = k * (F 1 - F 0) + F s` for `k : ℤ` and `s : ℝ`.
* `PaperLib.EuclideanGeometry.isLiouvillePrimitive_smoothLiouvillePrimitive`,
  `PaperLib.EuclideanGeometry.smoothLiouvillePrimitive_int_add`: existence and quasi-periodicity
  of the canonical primitive for smooth curves `c : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin 2)`.
* `PaperLib.EuclideanGeometry.exists_tendstoUniformly_not_tendsto_liouvillePrimitive`: oscillatory
  sequence of smooth loops converging uniformly to `0` whose Liouville pullback primitives have
  unit-period increment `-π` and admit no locally uniformly convergent subsequence/choice to a
  primitive of `0`.

## Implementation notes

On arbitrary maps `c : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin 2)`, `IsLiouvillePrimitive` and
`smoothLiouvillePrimitive` use Lean's totalized `deriv` and `intervalIntegral` outside points of
differentiability or integrability; for smooth loops (`ContMDiff ... ∞ c`), the derivative is
everywhere classical and the integrand is continuous. Geometrically, `(c ∘ π, F)` is a Legendrian
lift for the contact form `dz - y dx` on `ℝ³`, and `F 1 - F 0` equals `∫ c^* (y dx)` (minus the
signed enclosed area when `c` is a positively oriented simple closed curve).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, New York, 2012, DOI `10.1007/978-1-4419-9982-5`.
-/

public section

open Filter Metric Set
open scoped ContDiff Manifold Topology

namespace PaperLib.EuclideanGeometry

/-- A real function `F : ℝ → ℝ` is a **Liouville pullback primitive** of a periodic planar curve
`c : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin 2)` if
`F'(t) = c(t)₁ * (d/dt)(s ↦ c(s)₀)(t)` for every `t ∈ ℝ`. -/
def IsLiouvillePrimitive (c : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin 2)) (F : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt F (c t 1 * deriv (fun s : ℝ ↦ c s 0) t) t

/-- Definitional unfolding of `IsLiouvillePrimitive`. -/
theorem isLiouvillePrimitive_def (c : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin 2)) (F : ℝ → ℝ) :
    IsLiouvillePrimitive c F ↔
      ∀ t : ℝ, HasDerivAt F (c t 1 * deriv (fun s : ℝ ↦ c s 0) t) t := Iff.rfl

/-- Any two Liouville pullback primitives of the same curve `c` differ by a global constant. -/
theorem IsLiouvillePrimitive.sub_eq_const {c : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin 2)}
    {F G : ℝ → ℝ} (hF : IsLiouvillePrimitive c F) (hG : IsLiouvillePrimitive c G) (t : ℝ) :
    F t - G t = F 0 - G 0 := by
  have hd (s : ℝ) : HasDerivAt (F - G) 0 s := by simpa only [sub_self] using (hF s).sub (hG s)
  exact is_const_of_deriv_eq_zero (f := F - G)
    (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- **Integer-shift quasi-periodicity of Liouville primitives.** Every Liouville pullback primitive
`F` of `c : AddCircle (1 : ℝ) → ℝ²` satisfies `F(k + s) = k * (F 1 - F 0) + F s` for all `k ∈ ℤ`
and `s ∈ ℝ`. -/
theorem IsLiouvillePrimitive.add_int_eq {c : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin 2)}
    {F : ℝ → ℝ} (hF : IsLiouvillePrimitive c F) (k : ℤ) (s : ℝ) :
    F (k + s) = k * (F 1 - F 0) + F s := by
  have hc1 (u : ℝ) : c ((u + 1 : ℝ) : AddCircle (1 : ℝ)) = c u :=
    congrArg c (AddCircle.coe_add_period (1 : ℝ) u)
  have hper : Function.Periodic (fun r : ℝ ↦ c r 1 * deriv (fun u : ℝ ↦ c u 0) r) 1 := fun r ↦ by
    have hderiv : deriv (fun u : ℝ ↦ c u 0) (r + 1) = deriv (fun u : ℝ ↦ c u 0) r := by
      rw [← deriv_comp_add_const (f := fun u : ℝ ↦ c u 0) (a := 1) (x := r),
        show (fun u : ℝ ↦ c ((u + 1 : ℝ) : AddCircle (1 : ℝ)) 0) = fun u : ℝ ↦ c u 0 from
          funext fun u ↦ congrArg (· 0) (hc1 u)]
    dsimp only; rw [hc1 r, hderiv]
  have hshift (m : ℤ) (u : ℝ) : F (m + u) - F u = F m - F 0 := by
    let φ : ℝ → ℝ := (F ∘ ((m : ℝ) + ·)) - F
    have hd (r : ℝ) : HasDerivAt φ 0 r := by
      have h1 : HasDerivAt ((m : ℝ) + ·) 1 r := by simpa using (hasDerivAt_id r).const_add (m : ℝ)
      have hg := hper.int_mul m r; dsimp only at hg; rw [mul_one, add_comm r (m : ℝ)] at hg
      simpa only [φ, hg, mul_one, sub_self] using ((hF (m + r)).comp r h1).sub (hF r)
    simpa [φ] using is_const_of_deriv_eq_zero (f := φ)
      (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) u 0
  have hint (m : ℤ) : F m - F 0 = m * (F 1 - F 0) := by
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih => have hstep := hshift n 1; push_cast at ih hstep ⊢; linarith
    | pred n ih =>
      have hstep := hshift (-(n : ℤ) - 1) 1; push_cast at ih hstep ⊢
      rw [sub_add_cancel] at hstep; linarith
  linarith [hshift k s, hint k]

/-- The **canonical smooth Liouville pullback primitive** of `c : AddCircle (1 : ℝ) → ℝ²`,
normalized at `0` by `F(t) = ∫ s in 0..t, c(s)₁ * (d/du)(u ↦ c(u)₀)(s)`. -/
noncomputable def smoothLiouvillePrimitive
    (c : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, c s 1 * deriv (fun u : ℝ ↦ c u 0) s

/-- Definitional unfolding of `smoothLiouvillePrimitive`. -/
theorem smoothLiouvillePrimitive_def
    (c : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    smoothLiouvillePrimitive c t =
      ∫ s in (0 : ℝ)..t, c s 1 * deriv (fun u : ℝ ↦ c u 0) s := by
  unfold smoothLiouvillePrimitive; rfl

/-- The canonical Liouville pullback primitive vanishes at `0`. -/
@[simp, grind =]
theorem smoothLiouvillePrimitive_zero (c : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin 2)) :
    smoothLiouvillePrimitive c 0 = 0 := by
  unfold smoothLiouvillePrimitive; exact intervalIntegral.integral_same

/-- For every smooth map `c : AddCircle (1 : ℝ) → ℝ²`, `F(t) = ∫ s in 0..t, c(s)₁ * (c₀)'(s)`
satisfies `IsLiouvillePrimitive c F`. -/
theorem isLiouvillePrimitive_smoothLiouvillePrimitive
    {c : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin 2)}
    (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ c) :
    IsLiouvillePrimitive c (smoothLiouvillePrimitive c) := by
  have hlift : ContDiff ℝ ∞ (fun u : ℝ ↦ c u) :=
    contMDiff_iff_contDiff.mp (hc.comp (AddCircle.contMDiff_coe (1 : ℝ) ∞))
  have hx := (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp hlift
  have hy := (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp hlift
  have hg : Continuous (fun s : ℝ ↦ c s 1 * deriv (fun u : ℝ ↦ c u 0) s) :=
    hy.continuous.mul (hx.continuous_deriv (by simp))
  intro t; unfold smoothLiouvillePrimitive
  exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

/-- For every smooth map `c : AddCircle (1 : ℝ) → ℝ²`, its canonical Liouville primitive `F`
satisfies `F(k + s) = k * F 1 + F s` for all `k ∈ ℤ` and `s ∈ ℝ`. -/
theorem smoothLiouvillePrimitive_int_add {c : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin 2)}
    (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ c) (k : ℤ) (s : ℝ) :
    smoothLiouvillePrimitive c (k + s) =
      k * smoothLiouvillePrimitive c 1 + smoothLiouvillePrimitive c s := by
  simpa only [smoothLiouvillePrimitive_zero, sub_zero] using
    (isLiouvillePrimitive_smoothLiouvillePrimitive hc).add_int_eq k s

private noncomputable def oscRaw (n : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (2 * Real.pi * (n + 1) * t) / Real.sqrt (n + 1),
    Real.sin (2 * Real.pi * (n + 1) * t) / Real.sqrt (n + 1)]

private theorem periodic_oscRaw (n : ℕ) : Function.Periodic (oscRaw n) 1 := fun t ↦ by
  have harg : 2 * Real.pi * (n + 1) * (t + 1) =
      2 * Real.pi * (n + 1) * t + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  ext i; fin_cases i <;>
    simp only [oscRaw, harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

private noncomputable def oscLoop (n : ℕ) : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin 2) :=
  (periodic_oscRaw n).lift

private noncomputable def oscPrim (n : ℕ) (t : ℝ) : ℝ :=
  -Real.pi * t + Real.sin (4 * Real.pi * (n + 1) * t) / (4 * (n + 1))

private theorem isLiouvillePrimitive_oscPrim (n : ℕ) :
    IsLiouvillePrimitive (oscLoop n) (oscPrim n) := fun t ↦ by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hx_eq : (fun s : ℝ ↦ oscLoop n s 0) =
      fun s : ℝ ↦ Real.cos (2 * Real.pi * (n + 1) * s) / Real.sqrt (n + 1) :=
    funext fun s ↦ by simp [oscLoop, (periodic_oscRaw n).lift_coe, oscRaw]
  have hlin (k : ℝ) : HasDerivAt (fun s : ℝ ↦ k * s) k t := by
    simpa using (hasDerivAt_id t).const_mul k
  have hx_deriv : deriv (fun s : ℝ ↦ oscLoop n s 0) t =
      (-Real.sin (2 * Real.pi * (n + 1) * t) * (2 * Real.pi * (n + 1))) / Real.sqrt (n + 1) := by
    rw [hx_eq]; exact (((Real.hasDerivAt_cos _).comp t (hlin _)).div_const _).deriv
  have hy_val : oscLoop n t 1 = Real.sin (2 * Real.pi * (n + 1) * t) / Real.sqrt (n + 1) := by
    simp [oscLoop, (periodic_oscRaw n).lift_coe, oscRaw]
  have hprim_deriv : HasDerivAt (oscPrim n) (-Real.pi + Real.cos (4 * Real.pi * (n + 1) * t) *
      (4 * Real.pi * (n + 1)) / (4 * (n + 1))) t := by
    unfold oscPrim; exact (hlin (-Real.pi)).add
      (((Real.hasDerivAt_sin _).comp t (hlin _)).div_const (4 * ((n : ℝ) + 1)))
  convert hprim_deriv using 1; set α := 2 * Real.pi * ((n : ℝ) + 1) * t
  have hdiv1 : (Real.sin α / Real.sqrt ((n : ℝ) + 1)) *
      ((-Real.sin α * (2 * Real.pi * ((n : ℝ) + 1))) / Real.sqrt ((n : ℝ) + 1)) =
      -2 * Real.pi * Real.sin α ^ 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt hn_pos.le]; field_simp [hn_pos.ne']
  have hdiv2 : Real.cos (4 * Real.pi * ((n : ℝ) + 1) * t) * (4 * Real.pi * ((n : ℝ) + 1)) /
      (4 * ((n : ℝ) + 1)) = Real.pi * Real.cos (2 * α) := by
    rw [show 4 * Real.pi * ((n : ℝ) + 1) * t = 2 * α by dsimp [α]; ring]; field_simp [hn_pos.ne']
  rw [hy_val, hx_deriv, hdiv1, hdiv2, Real.cos_two_mul]
  linear_combination -2 * Real.pi * Real.cos_sq_add_sin_sq α

/-- Smooth periodic loops `c_n : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin 2)` converging uniformly
to `0` exist whose canonical Liouville pullback primitives satisfy `F_n 0 = 0` and `F_n 1 = -π`,
and for which no choice of Liouville pullback primitives `G_n` of `c_n` converges locally uniformly
on `ℝ` to any Liouville pullback primitive `G` of `0`. -/
theorem exists_tendstoUniformly_not_tendsto_liouvillePrimitive :
    ∃ (c_n : ℕ → AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin 2)) (F_n : ℕ → ℝ → ℝ),
      (∀ n : ℕ, ContMDiff 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (c_n n)) ∧
      TendstoUniformly c_n 0 atTop ∧ (∀ n : ℕ, F_n n = smoothLiouvillePrimitive (c_n n)) ∧
      (∀ n : ℕ, IsLiouvillePrimitive (c_n n) (F_n n)) ∧
      (∀ n : ℕ, F_n n 0 = 0) ∧ (∀ n : ℕ, F_n n 1 = -Real.pi) ∧
      ¬ ∃ (G_n : ℕ → ℝ → ℝ) (G : ℝ → ℝ), (∀ n : ℕ, IsLiouvillePrimitive (c_n n) (G_n n)) ∧
          IsLiouvillePrimitive 0 G ∧ TendstoLocallyUniformly G_n G atTop := by
  have hsmooth (n : ℕ) : ContMDiff 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (oscLoop n) := by
    rw [← (AddCircle.isLocalDiffeomorph_coe (1 : ℝ) ∞).contMDiff_comp_iff
      QuotientAddGroup.mk_surjective le_rfl, show oscLoop n ∘ ((↑) : ℝ → AddCircle (1 : ℝ)) =
      oscRaw n from funext (periodic_oscRaw n).lift_coe]
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    rw [show oscRaw n = fun t : ℝ ↦
      (Real.cos (2 * Real.pi * (n + 1) * t) / Real.sqrt (n + 1)) • e0 +
      (Real.sin (2 * Real.pi * (n + 1) * t) / Real.sqrt (n + 1)) • e1 from
      funext fun t ↦ by ext i; fin_cases i <;> simp [oscRaw, e0, e1]]
    exact ((((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const _).smul
      contDiff_const).add (((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const
      _).smul contDiff_const)).contMDiff
  have hunif : TendstoUniformly oscLoop 0 atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε ^ 2)
    refine Filter.eventually_atTop.2 ⟨N, fun n hn x ↦ ?_⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hnorm_sq : ‖oscRaw n t‖ ^ 2 = 1 / ((n : ℝ) + 1) := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [oscRaw, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
        conj_trivial]
      rw [div_mul_div_comm, div_mul_div_comm, Real.mul_self_sqrt hn_pos.le, ← add_div, ← sq, ← sq,
        Real.cos_sq_add_sin_sq]
    have hlt_sq : ‖oscRaw n t‖ ^ 2 < ε ^ 2 := by
      rw [hnorm_sq, div_lt_iff₀ hn_pos]
      have h1 : 1 < (N : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN
      have h2 : (N : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hn
      nlinarith [sq_pos_of_pos hε]
    simpa [oscLoop, (periodic_oscRaw n).lift_coe, dist_zero_left] using
      (by nlinarith [norm_nonneg (oscRaw n t)] : ‖oscRaw n t‖ < ε)
  have hF0 (n : ℕ) : oscPrim n 0 = 0 := by simp [oscPrim]
  have hF1 (n : ℕ) : oscPrim n 1 = -Real.pi := by
    unfold oscPrim; have hp := Real.sin_periodic.nat_mul (2 * (n + 1)) 0
    rw [zero_add, Real.sin_zero] at hp
    rw [show 4 * Real.pi * ((n : ℝ) + 1) * 1 = ((2 * (n + 1) : ℕ) : ℝ) * (2 * Real.pi) by
      push_cast; ring, hp]; ring
  have heq_smooth (n : ℕ) : oscPrim n = smoothLiouvillePrimitive (oscLoop n) := funext fun t ↦ by
    have hdiff := (isLiouvillePrimitive_oscPrim n).sub_eq_const
      (isLiouvillePrimitive_smoothLiouvillePrimitive (hsmooth n)) t
    rw [hF0 n, smoothLiouvillePrimitive_zero, sub_self] at hdiff; exact sub_eq_zero.mp hdiff
  refine ⟨oscLoop, oscPrim, hsmooth, hunif, heq_smooth, isLiouvillePrimitive_oscPrim, hF0, hF1, ?_⟩
  rintro ⟨G_n, G, hG_n, hG, hloc⟩
  have hpt (x : ℝ) : Tendsto (fun n ↦ G_n n x) atTop (𝓝 (G x)) :=
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_singleton).mp
      hloc.tendstoLocallyUniformlyOn).tendsto_at (mem_singleton x)
  have hdiff_lim := (hpt 1).sub (hpt 0)
  have hz : IsLiouvillePrimitive 0 (fun _ : ℝ ↦ (0 : ℝ)) := fun t ↦ by
    simpa using hasDerivAt_const t (0 : ℝ)
  have hG_const : G 1 - G 0 = 0 := sub_eq_zero.mpr (by simpa using hG.sub_eq_const hz 1)
  have hGn_const (n : ℕ) : G_n n 1 - G_n n 0 = -Real.pi := by
    have hdiff_n := (hG_n n).sub_eq_const (isLiouvillePrimitive_oscPrim n) 1
    linarith [hF0 n, hF1 n]
  simp_rw [hGn_const, hG_const] at hdiff_lim
  exact Real.pi_ne_zero (neg_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hdiff_lim))

end PaperLib.EuclideanGeometry

end
