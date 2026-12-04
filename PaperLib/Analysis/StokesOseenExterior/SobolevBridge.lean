module

public import PaperLib.Analysis.StokesOseenExterior.ResolventSpaces
public import TauCeti.Analysis.Sobolev.D1p0.Basic
public import TauCeti.Analysis.Sobolev.Poincare.W1p0

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Sobolev Bridges, Smooth Radial Cutoffs, and Uniform $L^6$ Embedding

This module develops weak-derivative bridges, smooth radial cutoffs, $H_0^1$ approximation
characterizations, and the domain-uniform $L^6$ Sobolev embedding on bounded open subsets of
$\mathbb{R}^3$:

1. **Weak derivative and $H_0^1$ bridges**: equivalence between `HasMultiIndexWeakDeriv` /
   `HasWeakSpatialGradVec` / `HasZeroDirichletTraceOn` and `TauCeti.HasWeakLineDerivOn` /
   `TauCeti.W1p` / `TauCeti.W1p0` on bounded open sets in $\mathbb{R}^3$.
2. **Smooth radial cutoffs**: explicit radial $C_c^\infty$ cutoffs via `Real.smoothTransition`
   composed with the squared Euclidean norm.
3. **Uniform $L^6$ Sobolev embedding and Poincaré bound**: an absolute constant
   `uniformSobolevConst > 0`, independent of the bounded open set $D \subset \mathbb{R}^3$,
   such that every zero-trace pair `(w, Dw)` with `HasZeroDirichletTraceOn D 2 w Dw` satisfies
   `MemLp w (ENNReal.ofReal 6) (volume.restrict D)` and
   `lpNorm w (ENNReal.ofReal 6) (volume.restrict D) ≤ uniformSobolevConst * lpNorm Dw 2 _`.

## Main declarations

* `TauCeti.PDE.hasMultiIndexWeakDeriv_unit_iff_hasWeakLineDerivOn`
* `TauCeti.PDE.hasWeakFDerivOn_of_hasMultiIndexWeakDeriv₁`
* `TauCeti.PDE.exists_w1p_of_hasMultiIndexWeakDeriv`
* `TauCeti.PDE.hasMultiIndexWeakDeriv_of_w1p`
* `TauCeti.PDE.exists_radial_smooth_cutoff`
* `TauCeti.PDE.exists_smoothCompact_approx_of_hasZeroDirichletTraceOn`
* `TauCeti.PDE.hasZeroDirichletTraceOn_of_smoothCompact_approx`
* `TauCeti.PDE.hasWeakSpatialGradVec_of_hasZeroDirichletTraceOn`
* `TauCeti.PDE.exists_w1p0_of_hasZeroDirichletTraceOn`
* `TauCeti.PDE.hasZeroDirichletTraceOn_of_w1p0`
* `TauCeti.PDE.uniformSobolevConst`, `TauCeti.PDE.uniformSobolevConst_pos`
* `TauCeti.PDE.memLp_six_and_lpNorm_le_of_w1p0`
* `TauCeti.PDE.memLp_six_and_lpNorm_le_of_hasZeroDirichletTraceOn`
* `TauCeti.PDE.lpNorm_le_mul_lpNorm_grad_of_hasZeroDirichletTraceOn`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Part 1: Smooth Radial Cutoffs and Weak Derivative Bridges -/

section WeakDerivBridge

private lemma lineDeriv_eq_partialDerivReal (k : Fin 3) {φ : Euclid3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (x : Euclid3) :
    lineDeriv ℝ φ x (EuclideanSpace.single k 1) = partialDerivReal k φ x := by
  rw [partialDerivReal_apply, (hφ.differentiable (by simp) x).lineDeriv_eq_fderiv]

private lemma setIntegral_mul_eq_integral_of_tsupport_subset {D : Set Euclid3} {u φ : Euclid3 → ℝ}
    (hφ : tsupport φ ⊆ D) :
    (∫ x in D, u x * φ x) = ∫ x, φ x * u x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    simp [image_eq_zero_of_notMem_tsupport (f := φ) fun hm ↦ hx (hφ hm)]]
  congr 1; ext x; ring

/-- On an open set $D \subseteq \mathbb{R}^3$, first-order `HasMultiIndexWeakDeriv` in coordinate
$k$ coincides with `TauCeti.HasWeakLineDerivOn` along the $k$-th standard basis vector. -/
theorem hasMultiIndexWeakDeriv_unit_iff_hasWeakLineDerivOn {D : Opens Euclid3} {k : Fin 3}
    {u w : Euclid3 → ℝ} :
    HasMultiIndexWeakDeriv (D : Set Euclid3) (unitMultiIndex k) u w ↔
      TauCeti.HasWeakLineDerivOn volume D u w (EuclideanSpace.single k 1) := by
  rw [hasMultiIndexWeakDeriv_iff]
  constructor
  · rintro ⟨hu, hw, hpair⟩
    rw [TauCeti.hasWeakLineDerivOn_iff hu hw]
    intro φ hφ_cd hφ_cs hφ_sub
    have hφ : IsSmoothCompactSupportedOn (D : Set Euclid3) φ := ⟨hφ_cs, hφ_cd, hφ_sub⟩
    have h1 := hpair φ hφ
    rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
      setIntegral_mul_eq_integral_of_tsupport_subset ((tsupport_partialDerivReal_subset k φ).trans
        hφ_sub),
      setIntegral_mul_eq_integral_of_tsupport_subset hφ_sub] at h1
    have hcongr : (fun x ↦ lineDeriv ℝ φ x (EuclideanSpace.single k 1) • u x) =
        fun x ↦ partialDerivReal k φ x * u x := by
      ext x; rw [smul_eq_mul, lineDeriv_eq_partialDerivReal k hφ_cd x]
    rw [hcongr]
    simpa [smul_eq_mul, neg_one_mul] using h1
  · intro h
    refine ⟨h.locallyIntegrableOn, h.locallyIntegrableOn_deriv, fun φ hφ ↦ ?_⟩
    have hpair := (TauCeti.hasWeakLineDerivOn_iff h.locallyIntegrableOn
      h.locallyIntegrableOn_deriv).mp h φ hφ.2.1 hφ.1 hφ.2.2
    rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
      setIntegral_mul_eq_integral_of_tsupport_subset ((tsupport_partialDerivReal_subset k φ).trans
        hφ.2.2),
      setIntegral_mul_eq_integral_of_tsupport_subset hφ.2.2]
    have hcongr : (fun x ↦ partialDerivReal k φ x * u x) =
        fun x ↦ lineDeriv ℝ φ x (EuclideanSpace.single k 1) • u x := by
      ext x; rw [smul_eq_mul, lineDeriv_eq_partialDerivReal k hφ.2.1 x]
    rw [hcongr]
    simpa [smul_eq_mul, neg_one_mul] using hpair

/-- If a real function $u$ on an open set $D \subseteq \mathbb{R}^3$ has coordinate weak partial
derivatives $g_k$ for all $k \in \mathrm{Fin}\,3$, then `innerSL ℝ ∘ g` is its weak Fréchet
derivative on $D$. -/
theorem hasWeakFDerivOn_of_hasMultiIndexWeakDeriv₁ {D : Opens Euclid3} {u : Euclid3 → ℝ}
    {g : Euclid3 → Euclid3}
    (h : ∀ k : Fin 3,
      HasMultiIndexWeakDeriv (D : Set Euclid3) (unitMultiIndex k) u (fun x ↦ g x k)) :
    TauCeti.HasWeakFDerivOn volume D u (fun x ↦ innerSL ℝ (g x)) := by
  rw [TauCeti.hasWeakFDerivOn_iff]
  intro v
  have hv : v = ∑ k : Fin 3, v k • EuclideanSpace.single k (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hsum : TauCeti.HasWeakLineDerivOn volume D u
      (fun x ↦ ∑ k : Fin 3, v k • g x k)
      (∑ k : Fin 3, v k • EuclideanSpace.single k (1 : ℝ)) := by
    have hterm : ∀ k : Fin 3, TauCeti.HasWeakLineDerivOn volume D u
        (fun x ↦ v k • g x k) (v k • EuclideanSpace.single k (1 : ℝ)) := fun k ↦
      ((hasMultiIndexWeakDeriv_unit_iff_hasWeakLineDerivOn).mp (h k)).smul_direction (v k)
    have hfun : (((fun x ↦ v 0 • g x 0) + fun x ↦ v 1 • g x 1) + fun x ↦ v 2 • g x 2) =
        fun x ↦ ∑ k : Fin 3, v k • g x k := by
      ext x; simp [Fin.sum_univ_three]
    have hdir : v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) +
        v 2 • EuclideanSpace.single 2 (1 : ℝ) =
        ∑ k : Fin 3, v k • EuclideanSpace.single k (1 : ℝ) := by
      rw [Fin.sum_univ_three]
    rw [← hfun, ← hdir]
    exact ((hterm 0).add_direction (hterm 1)).add_direction (hterm 2)
  rw [← hv] at hsum
  have hinner : (fun x ↦ ∑ k : Fin 3, v k • g x k) = fun x ↦ innerSL ℝ (g x) v := by
    ext x
    rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp [smul_eq_mul]
  rwa [hinner] at hsum

/-- Assemble a `TauCeti.W1p volume D 2` element from $L^2(D)$ membership and coordinate weak
partial derivatives. -/
theorem exists_w1p_of_hasMultiIndexWeakDeriv {D : Opens Euclid3} {u : Euclid3 → ℝ}
    {g : Euclid3 → Euclid3} (hu : MemLp u 2 (volume.restrict (D : Set Euclid3)))
    (hg : MemLp g 2 (volume.restrict (D : Set Euclid3)))
    (h : ∀ k : Fin 3,
      HasMultiIndexWeakDeriv (D : Set Euclid3) (unitMultiIndex k) u (fun x ↦ g x k)) :
    ∃ U : TauCeti.W1p volume D 2,
      TauCeti.W1p.value U =ᵐ[volume.restrict (D : Set Euclid3)] u ∧
      TauCeti.W1p.gradient U =ᵐ[volume.restrict (D : Set Euclid3)] g := by
  have hwf := hasWeakFDerivOn_of_hasMultiIndexWeakDeriv₁ h
  have hwf' : TauCeti.HasWeakFDerivOn volume D (hu.toLp u)
      (fun x ↦ innerSL ℝ (hg.toLp g x)) :=
    (hwf.congr_ae hu.coeFn_toLp.symm).congr_ae_deriv
      (hg.coeFn_toLp.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  exact ⟨TauCeti.W1p.mk (hu.toLp u) (hg.toLp g) hwf',
    by rw [TauCeti.W1p.value_mk]; exact hu.coeFn_toLp,
    by rw [TauCeti.W1p.gradient_mk]; exact hg.coeFn_toLp⟩

/-- Extract coordinate weak partial derivatives from an element of `TauCeti.W1p volume D 2`. -/
theorem hasMultiIndexWeakDeriv_of_w1p {D : Opens Euclid3} (U : TauCeti.W1p volume D 2) (k : Fin 3) :
    HasMultiIndexWeakDeriv (D : Set Euclid3) (unitMultiIndex k)
      (TauCeti.W1p.value U) (fun x ↦ TauCeti.W1p.gradient U x k) := by
  rw [hasMultiIndexWeakDeriv_unit_iff_hasWeakLineDerivOn]
  have hline := (TauCeti.W1p.hasWeakFDerivOn U).hasWeakLineDerivOn (EuclideanSpace.single k 1)
  have heq : (fun x ↦ innerSL ℝ (TauCeti.W1p.gradient U x) (EuclideanSpace.single k 1)) =
      fun x ↦ TauCeti.W1p.gradient U x k := by
    ext x
    simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
  rwa [heq] at hline

private lemma gradient_eq_classical_real {φ : Euclid3 → ℝ} (_hφ : ContDiff ℝ ∞ φ) (x : Euclid3) :
    ∇ φ x = WithLp.toLp 2 (fun k : Fin 3 ↦ partialDerivReal k φ x) := by
  ext k
  have h1 : (∇ φ x) k = ⟪∇ φ x, EuclideanSpace.single k (1 : ℝ)⟫_ℝ := by
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [h1, inner_gradient_left, ← partialDerivReal_apply]

/-- Smooth radial cutoff $\chi \in C_c^\infty(\mathbb{R}^3)$ with $0 \le \chi \le 1$,
$\chi \equiv 1$ on $\overline{B}(0, r_1)$, $\chi \equiv 0$ outside $B(0, r_2)$, and radial
invariance. -/
theorem exists_radial_smooth_cutoff {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    ∃ χ : Euclid3 → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ ball 0 r₂ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, ‖x‖ ≤ r₁ → χ x = 1) ∧
      (∀ x, r₂ ≤ ‖x‖ → χ x = 0) ∧
      (∀ x y : Euclid3, ‖x‖ = ‖y‖ → χ x = χ y) := by
  let r₃ : ℝ := (r₁ + r₂) / 2
  have hr₁₃ : r₁ < r₃ := by dsimp [r₃]; linarith
  have hr₃₂ : r₃ < r₂ := by dsimp [r₃]; linarith
  have hden : 0 < r₃ ^ 2 - r₁ ^ 2 := by nlinarith
  let χ : Euclid3 → ℝ := fun x ↦ Real.smoothTransition ((r₃ ^ 2 - ‖x‖ ^ 2) / (r₃ ^ 2 - r₁ ^ 2))
  have hcd : ContDiff ℝ ∞ χ := by
    refine Real.smoothTransition.contDiff.comp ?_
    exact (contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _
  have hzero_ge : ∀ x : Euclid3, r₃ ≤ ‖x‖ → χ x = 0 := fun x hx ↦ by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden.le
  have htsupp : tsupport χ ⊆ closedBall 0 r₃ := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
    rw [Function.mem_support] at hx
    rw [mem_closedBall_zero_iff]
    by_contra hnot
    exact hx (hzero_ge x (lt_of_not_ge hnot).le)
  refine ⟨χ, hcd, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r₃)
      ((subset_tsupport χ).trans htsupp),
    htsupp.trans (closedBall_subset_ball hr₃₂),
    fun x ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun x hx ↦ Real.smoothTransition.one_of_one_le
      ((one_le_div hden).mpr (by nlinarith [norm_nonneg x])),
    fun x hx ↦ hzero_ge x (hr₃₂.le.trans hx),
    fun x y hxy ↦ by simp only [χ, hxy]⟩

/-- On a bounded open set $D \subseteq B(0, R)$, `HasZeroDirichletTraceOn D 2 v Dv` yields a global
sequence $\Phi_n \in C_c^\infty(D; \mathbb{C}^3)$ converging to $(v, Dv)$ in $H^1(D)$. -/
theorem exists_smoothCompact_approx_of_hasZeroDirichletTraceOn {D : Set Euclid3} {R : ℝ}
    (hD : IsOpen D) (hR : 0 < R) (hDR : D ⊆ ball 0 R) {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (htr : HasZeroDirichletTraceOn D 2 v Dv) :
    MemLp v 2 (volume.restrict D) ∧ MemLp Dv 2 (volume.restrict D) ∧
    ∃ Φseq : ℕ → Euclid3 → Vec3C,
      (∀ n, IsSmoothCompactVec3TestOn D (Φseq n)) ∧
      Tendsto (fun n ↦ sobolevW1qNormOn 2 D (v - Φseq n) (Dv - classicalGradVec3C (Φseq n)))
        atTop (𝓝 0) := by
  have hR1 : 0 < R + 1 := by linarith
  have htrunc : truncatedDomain D (R + 1) = D := by
    rw [truncatedDomain_def]
    exact inter_eq_left.mpr (hDR.trans (ball_subset_ball (by linarith)))
  obtain ⟨hv_mem, hDv_mem, happrox⟩ := htr (R + 1) hR1
  rw [htrunc, show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at hv_mem hDv_mem
  obtain ⟨ψ, hψ_cd, hψ_cs, hψ_sub, _, hψ_one, _, _⟩ :=
    exists_radial_smooth_cutoff hR (by linarith : R < R + 1)
  obtain ⟨Φseq, hΦ_supp, htend⟩ := happrox ψ ⟨hψ_cs, hψ_cd, hψ_sub⟩
  rw [htrunc] at hΦ_supp
  refine ⟨hv_mem, hDv_mem, Φseq, hΦ_supp, ?_⟩
  refine htend.congr fun n ↦ ?_
  rw [htrunc, sobolevW1qNormOn_def, sobolevW1qNormOn_def]
  have hψ_eq : ∀ x ∈ D, ψ x = 1 := fun x hx ↦ hψ_one x (mem_ball_zero_iff.mp (hDR hx)).le
  have hdψ_eq : ∀ x ∈ D, ∀ k : Fin 3, partialDerivReal k ψ x = 0 := by
    intro x hx k
    have hnb : ψ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds (hDR hx)] with y hy
      exact hψ_one y (mem_ball_zero_iff.mp hy).le
    rw [partialDerivReal_apply, hnb.fderiv_eq, fderiv_const_apply]
    rfl
  have h1 : (fun x ↦ (ψ x : ℂ) • v x - Φseq n x) =ᵐ[volume.restrict D] (v - Φseq n) := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    simp [hψ_eq x hx]
  have h2 : (fun x ↦ WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
        v x p.1 * (partialDerivReal p.2 ψ x : ℂ) + (ψ x : ℂ) * Dv x p -
          classicalGradVec3C (Φseq n) x p)) =ᵐ[volume.restrict D]
      (Dv - classicalGradVec3C (Φseq n)) := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    ext p
    simp only [Pi.sub_apply, PiLp.sub_apply]
    rw [hψ_eq x hx, hdψ_eq x hx p.2]
    simp
  rw [lpNorm, lpNorm, lpNorm, lpNorm, eLpNorm_congr_ae h1, eLpNorm_congr_ae h2]

private lemma lpNorm_le_sum6 {D : Set Euclid3} {p : ℝ≥0∞} (hp1 : 1 ≤ p) {E : Type*}
    [NormedAddCommGroup E] (f : Euclid3 → E) (a b : Fin 3 → Euclid3 → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict D))
    (ha : ∀ j, MemLp (a j) p (volume.restrict D)) (hb : ∀ j, MemLp (b j) p (volume.restrict D))
    (hpt : ∀ x, ‖f x‖ ≤ ∑ j : Fin 3, (‖a j x‖ + ‖b j x‖)) :
    lpNorm f p (volume.restrict D) ≤
      ∑ j : Fin 3, (lpNorm (a j) p (volume.restrict D) + lpNorm (b j) p (volume.restrict D)) := by
  set μD := volume.restrict D
  have he1 : eLpNorm f p μD ≤ eLpNorm (fun x ↦ ∑ j : Fin 3, (‖a j x‖ + ‖b j x‖)) p μD :=
    eLpNorm_mono_real hf hpt
  have he2 : eLpNorm (fun x ↦ ∑ j : Fin 3, (‖a j x‖ + ‖b j x‖)) p μD ≤
      ∑ j : Fin 3, (eLpNorm (a j) p μD + eLpNorm (b j) p μD) := by
    have h3 : (fun x ↦ ∑ j : Fin 3, (‖a j x‖ + ‖b j x‖)) =
        ((fun x ↦ ‖a 0 x‖ + ‖b 0 x‖) + (fun x ↦ ‖a 1 x‖ + ‖b 1 x‖)) +
          (fun x ↦ ‖a 2 x‖ + ‖b 2 x‖) := by
      ext x; simp [Fin.sum_univ_three]
    rw [h3, Fin.sum_univ_three]
    have hstep1 := eLpNorm_add_le (f := (fun x ↦ ‖a 0 x‖ + ‖b 0 x‖) + fun x ↦ ‖a 1 x‖ + ‖b 1 x‖)
      (g := fun x ↦ ‖a 2 x‖ + ‖b 2 x‖) (μ := μD) hp1
    have hstep2 := eLpNorm_add_le (f := fun x ↦ ‖a 0 x‖ + ‖b 0 x‖)
      (g := fun x ↦ ‖a 1 x‖ + ‖b 1 x‖) (μ := μD) hp1
    have hpair : ∀ j : Fin 3, eLpNorm (fun x ↦ ‖a j x‖ + ‖b j x‖) p μD ≤
        eLpNorm (a j) p μD + eLpNorm (b j) p μD := fun j ↦ by
      have hadd : (fun x ↦ ‖a j x‖ + ‖b j x‖) = (fun x ↦ ‖a j x‖) + fun x ↦ ‖b j x‖ := rfl
      rw [hadd]
      exact (eLpNorm_add_le (f := fun x ↦ ‖a j x‖) (g := fun x ↦ ‖b j x‖) (μ := μD) hp1).trans_eq
        (by rw [eLpNorm_norm (a j) (ha j).aestronglyMeasurable,
          eLpNorm_norm (b j) (hb j).aestronglyMeasurable])
    exact hstep1.trans (add_le_add (hstep2.trans (add_le_add (hpair 0) (hpair 1))) (hpair 2))
  have hfin : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      eLpNorm (a j) p μD + eLpNorm (b j) p μD ≠ ⊤ := fun j _ ↦
    ENNReal.add_ne_top.mpr ⟨(ha j).eLpNorm_ne_top, (hb j).eLpNorm_ne_top⟩
  have hrhs_ne : (∑ j : Fin 3, (eLpNorm (a j) p μD + eLpNorm (b j) p μD)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr hfin
  calc lpNorm f p μD
      ≤ (∑ j : Fin 3, (eLpNorm (a j) p μD + eLpNorm (b j) p μD)).toReal :=
        ENNReal.toReal_mono hrhs_ne (he1.trans he2)
    _ = ∑ j : Fin 3, (lpNorm (a j) p μD + lpNorm (b j) p μD) := by
        rw [ENNReal.toReal_sum hfin]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ENNReal.toReal_add (ha j).eLpNorm_ne_top (hb j).eLpNorm_ne_top, lpNorm, lpNorm]

/-- Conversely, if $(v, Dv) \in L^2(D)$ is the $H^1(D)$-limit of a sequence in
$C_c^\infty(D; \mathbb{C}^3)$, then `HasZeroDirichletTraceOn D 2 v Dv` holds. -/
theorem hasZeroDirichletTraceOn_of_smoothCompact_approx {D : Set Euclid3}
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (hv : MemLp v 2 (volume.restrict D)) (hDv : MemLp Dv 2 (volume.restrict D))
    {Φseq : ℕ → Euclid3 → Vec3C} (hΦ : ∀ n, IsSmoothCompactVec3TestOn D (Φseq n))
    (htend : Tendsto (fun n ↦ sobolevW1qNormOn 2 D (v - Φseq n) (Dv - classicalGradVec3C (Φseq n)))
      atTop (𝓝 0)) :
    HasZeroDirichletTraceOn D 2 v Dv := by
  set μD := volume.restrict D
  have h2eq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  have ht_v : Tendsto (fun n ↦ lpNorm (v - Φseq n) 2 μD) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ by
      rw [sobolevW1qNormOn_def, h2eq]
      exact le_add_of_nonneg_right lpNorm_nonneg) htend
  have ht_Dv : Tendsto (fun n ↦ lpNorm (Dv - classicalGradVec3C (Φseq n)) 2 μD) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ by
      rw [sobolevW1qNormOn_def, h2eq]
      exact le_add_of_nonneg_left lpNorm_nonneg) htend
  intro R _
  rw [h2eq]
  set μR := volume.restrict (truncatedDomain D R)
  have hμ_le : μR ≤ μD := Measure.restrict_mono (truncatedDomain_subset D R) le_rfl
  refine ⟨hv.mono_measure hμ_le, hDv.mono_measure hμ_le, fun ψ hψ ↦ ?_⟩
  refine ⟨fun n x ↦ (ψ x : ℂ) • Φseq n x, fun n j ↦ ?_, ?_⟩
  · rw [isSmoothCompactComplexTestOn_iff,
      show (fun x ↦ (((ψ x : ℂ) • Φseq n x) j).re) = fun x ↦ ψ x * (Φseq n x j).re by ext; simp,
      show (fun x ↦ (((ψ x : ℂ) • Φseq n x) j).im) = fun x ↦ ψ x * (Φseq n x j).im by ext; simp]
    refine ⟨⟨hψ.1.mul_right, hψ.2.1.mul (hΦ n j).1.2.1, ?_⟩,
      ⟨hψ.1.mul_right, hψ.2.1.mul (hΦ n j).2.2.1, ?_⟩⟩ <;> rw [truncatedDomain_def]
    · exact subset_inter (tsupport_mul_subset_right.trans (hΦ n j).1.2.2)
        (tsupport_mul_subset_left.trans hψ.2.2)
    · exact subset_inter (tsupport_mul_subset_right.trans (hΦ n j).2.2.2)
        (tsupport_mul_subset_left.trans hψ.2.2)
  · obtain ⟨M₀, hM₀⟩ := hψ.2.1.continuous.bounded_above_of_compact_support hψ.1
    have hM₁_ex : ∀ k : Fin 3, ∃ M, ∀ x, |partialDerivReal k ψ x| ≤ M := fun k ↦
      (hψ.partialDerivReal k).2.1.continuous.bounded_above_of_compact_support
        (hψ.partialDerivReal k).1
    choose M₁ hM₁ using hM₁_ex
    set C : ℝ := max (max M₀ 0) (3 * (max (M₁ 0) 0 + max (M₁ 1) 0 + max (M₁ 2) 0)) + 1
    have hC_pos : 0 < C := by
      have h1 : 0 ≤ max M₀ 0 := le_max_right _ _
      have h2 : max M₀ 0 ≤ max (max M₀ 0)
          (3 * (max (M₁ 0) 0 + max (M₁ 1) 0 + max (M₁ 2) 0)) := le_max_left _ _
      linarith
    have hψ_le_C : ∀ x, |ψ x| ≤ C := fun x ↦ by
      have h0 : |ψ x| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ x
      have h1 : M₀ ≤ max M₀ 0 := le_max_left _ _
      have h2 : max M₀ 0 ≤ max (max M₀ 0)
          (3 * (max (M₁ 0) 0 + max (M₁ 1) 0 + max (M₁ 2) 0)) := le_max_left _ _
      linarith
    have hbd : ∀ n, sobolevW1qNormOn 2 (truncatedDomain D R)
        (fun x ↦ (ψ x : ℂ) • v x - (ψ x : ℂ) • Φseq n x)
        (fun x ↦ WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
          v x p.1 * (partialDerivReal p.2 ψ x : ℂ) + (ψ x : ℂ) * Dv x p -
            classicalGradVec3C (fun y ↦ (ψ y : ℂ) • Φseq n y) x p)) ≤
        (2 * C) * (lpNorm (v - Φseq n) 2 μD +
          lpNorm (Dv - classicalGradVec3C (Φseq n)) 2 μD) := by
      intro n
      rw [sobolevW1qNormOn_def, h2eq]
      have hmem_v : MemLp (v - Φseq n) 2 μD :=
        hv.sub (memLp_of_isSmoothCompactVec3TestOn (hΦ n))
      have hmem_Dv : MemLp (Dv - classicalGradVec3C (Φseq n)) 2 μD :=
        hDv.sub (memLp_of_isSmoothCompactVec3TestOn_lp (hΦ n) 2).2.1
      have hterm1 : lpNorm (fun x ↦ (ψ x : ℂ) • v x - (ψ x : ℂ) • Φseq n x) 2 μR ≤
          C * lpNorm (v - Φseq n) 2 μD := by
        have hpt (x : Euclid3) :
            ‖(ψ x : ℂ) • v x - (ψ x : ℂ) • Φseq n x‖ ≤ C * ‖(v - Φseq n) x‖ := by
          rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs, Pi.sub_apply]
          exact mul_le_mul_of_nonneg_right (hψ_le_C x) (norm_nonneg _)
        have hmeas : AEStronglyMeasurable (fun x ↦ (ψ x : ℂ) • v x - (ψ x : ℂ) • Φseq n x) μR :=
          ((Complex.continuous_ofReal.comp hψ.2.1.continuous).aestronglyMeasurable.smul
            (hmem_v.mono_measure hμ_le).aestronglyMeasurable).congr
            (Eventually.of_forall fun x ↦ by simp [smul_sub])
        have he1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas (Eventually.of_forall hpt) 2
        have he2 := he1.trans (mul_le_mul_of_nonneg_left (eLpNorm_mono_measure _ hμ_le) zero_le)
        rw [lpNorm, lpNorm, ← ENNReal.toReal_ofReal hC_pos.le, ← ENNReal.toReal_mul]
        exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmem_v.eLpNorm_ne_top)
          he2
      have hterm2 : lpNorm (fun x ↦ WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
            v x p.1 * (partialDerivReal p.2 ψ x : ℂ) + (ψ x : ℂ) * Dv x p -
              classicalGradVec3C (fun y ↦ (ψ y : ℂ) • Φseq n y) x p)) 2 μR ≤
          C * lpNorm (v - Φseq n) 2 μD + C * lpNorm (Dv - classicalGradVec3C (Φseq n)) 2 μD := by
        have hprod (x : Euclid3) (p : Fin 3 × Fin 3) :
            classicalGradVec3C (fun y ↦ (ψ y : ℂ) • Φseq n y) x p =
              Φseq n x p.1 * (partialDerivReal p.2 ψ x : ℂ) +
                (ψ x : ℂ) * classicalGradVec3C (Φseq n) x p := by
          have hd (g : Euclid3 → ℝ) (hg : ContDiff ℝ ∞ g) :
              partialDerivReal p.2 (fun y ↦ ψ y * g y) x =
                g x * partialDerivReal p.2 ψ x + ψ x * partialDerivReal p.2 g x := by
            rw [partialDerivReal_apply, partialDerivReal_apply, partialDerivReal_apply,
              fderiv_fun_mul (hψ.2.1.differentiable (by simp) x) (hg.differentiable (by simp) x)]
            simp; ring
          simp only [classicalGradVec3C_apply,
            show (fun y ↦ (((ψ y : ℂ) • Φseq n y) p.1).re) = fun y ↦ ψ y * (Φseq n y p.1).re by
              ext; simp,
            show (fun y ↦ (((ψ y : ℂ) • Φseq n y) p.1).im) = fun y ↦ ψ y * (Φseq n y p.1).im by
              ext; simp,
            hd _ (hΦ n p.1).1.2.1, hd _ (hΦ n p.1).2.2.1]
          rw [← Complex.re_add_im (Φseq n x p.1)]
          simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
            sub_zero, add_zero, zero_add]
          push_cast; ring
        have hsplit (x : Euclid3) :
            WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
              v x p.1 * (partialDerivReal p.2 ψ x : ℂ) + (ψ x : ℂ) * Dv x p -
                classicalGradVec3C (fun y ↦ (ψ y : ℂ) • Φseq n y) x p) =
            WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
              (v - Φseq n) x p.1 * (partialDerivReal p.2 ψ x : ℂ)) +
            (ψ x : ℂ) • (Dv - classicalGradVec3C (Φseq n)) x := by
          ext p
          simp only [PiLp.add_apply, PiLp.smul_apply, Pi.sub_apply,
            PiLp.sub_apply, hprod x p, smul_eq_mul]
          ring
        have hptA (x : Euclid3) :
            ‖(WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
                (v - Φseq n) x p.1 * (partialDerivReal p.2 ψ x : ℂ)) : Mat3C)‖ ≤
              C * ‖(v - Φseq n) x‖ := by
          rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_pos.le (norm_nonneg _)),
            EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, mul_pow, EuclideanSpace.norm_sq_eq,
            Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hk_le (k : Fin 3) : |partialDerivReal k ψ x| ≤ max (M₁ k) 0 :=
            (hM₁ k x).trans (le_max_left _ _)
          have hsum_d : ∑ k : Fin 3, |partialDerivReal k ψ x| ^ 2 ≤ C ^ 2 := by
            have hS_le : 3 * (max (M₁ 0) 0 + max (M₁ 1) 0 + max (M₁ 2) 0) ≤ C := by
              have := le_max_right (max M₀ 0)
                (3 * (max (M₁ 0) 0 + max (M₁ 1) 0 + max (M₁ 2) 0))
              linarith
            rw [Fin.sum_univ_three]
            have h0 := (sq_le_sq₀ (abs_nonneg _) (le_max_right (M₁ 0) 0)).mpr (hk_le 0)
            have h1 := (sq_le_sq₀ (abs_nonneg _) (le_max_right (M₁ 1) 0)).mpr (hk_le 1)
            have h2 := (sq_le_sq₀ (abs_nonneg _) (le_max_right (M₁ 2) 0)).mpr (hk_le 2)
            nlinarith [le_max_right (M₁ 0) 0, le_max_right (M₁ 1) 0, le_max_right (M₁ 2) 0]
          calc ∑ k : Fin 3, ‖(v - Φseq n) x j * (partialDerivReal k ψ x : ℂ)‖ ^ 2
              = (∑ k : Fin 3, |partialDerivReal k ψ x| ^ 2) * ‖(v - Φseq n) x j‖ ^ 2 := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_comm]
            _ ≤ C ^ 2 * ‖(v - Φseq n) x j‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hsum_d (sq_nonneg _)
        have hptB (x : Euclid3) :
            ‖(ψ x : ℂ) • (Dv - classicalGradVec3C (Φseq n)) x‖ ≤
              C * ‖(Dv - classicalGradVec3C (Φseq n)) x‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hψ_le_C x) (norm_nonneg _)
        set fA : Euclid3 → Mat3C := fun x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
          (v - Φseq n) x p.1 * (partialDerivReal p.2 ψ x : ℂ)
        set fB : Euclid3 → Mat3C := fun x ↦ (ψ x : ℂ) • (Dv - classicalGradVec3C (Φseq n)) x
        have hmeasA : AEStronglyMeasurable fA μR := by
          have hsum : fA = ∑ p : Fin 3 × Fin 3, fun x ↦
              ((v - Φseq n) x p.1 * (partialDerivReal p.2 ψ x : ℂ)) •
                EuclideanSpace.single p (1 : ℂ) := by
            ext x q
            change (v - Φseq n) x q.1 * (partialDerivReal q.2 ψ x : ℂ) =
              ((∑ p : Fin 3 × Fin 3, fun y ↦
                ((v - Φseq n) y p.1 * (partialDerivReal p.2 ψ y : ℂ)) •
                  EuclideanSpace.single p (1 : ℂ)) x) q
            rw [Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single q]
            · simp
            · intro b _ hb; simp [hb.symm]
            · intro h; exact absurd (Finset.mem_univ q) h
          rw [hsum]
          refine Finset.aestronglyMeasurable_sum Finset.univ fun p _ ↦ ?_
          have hcoord : AEStronglyMeasurable (fun x ↦ (v - Φseq n) x p.1) μR :=
            (PiLp.continuous_apply 2 _ p.1).comp_aestronglyMeasurable
              (hmem_v.mono_measure hμ_le).aestronglyMeasurable
          have hdψ : AEStronglyMeasurable (fun x ↦ (partialDerivReal p.2 ψ x : ℂ)) μR :=
            (Complex.continuous_ofReal.comp
              (hψ.partialDerivReal p.2).2.1.continuous).aestronglyMeasurable
          exact (hcoord.mul hdψ).smul aestronglyMeasurable_const
        have hmeasB : AEStronglyMeasurable fB μR :=
          (Complex.continuous_ofReal.comp hψ.2.1.continuous).aestronglyMeasurable.smul
            (hmem_Dv.mono_measure hμ_le).aestronglyMeasurable
        have hA_le : lpNorm fA 2 μR ≤ C * lpNorm (v - Φseq n) 2 μD := by
          have he :=
            (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeasA (Eventually.of_forall hptA) 2).trans
              (mul_le_mul_of_nonneg_left (eLpNorm_mono_measure _ hμ_le) zero_le)
          rw [lpNorm, lpNorm, ← ENNReal.toReal_ofReal hC_pos.le, ← ENNReal.toReal_mul]
          exact ENNReal.toReal_mono
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmem_v.eLpNorm_ne_top) he
        have hB_le : lpNorm fB 2 μR ≤ C * lpNorm (Dv - classicalGradVec3C (Φseq n)) 2 μD := by
          have he :=
            (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeasB (Eventually.of_forall hptB) 2).trans
              (mul_le_mul_of_nonneg_left (eLpNorm_mono_measure _ hμ_le) zero_le)
          rw [lpNorm, lpNorm, ← ENNReal.toReal_ofReal hC_pos.le, ← ENNReal.toReal_mul]
          exact ENNReal.toReal_mono
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmem_Dv.eLpNorm_ne_top) he
        have hA_fin : eLpNorm fA 2 μR ≠ ⊤ :=
          ((eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeasA (Eventually.of_forall hptA) 2).trans_lt
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (hmem_v.mono_measure hμ_le).eLpNorm_lt_top)).ne
        have hB_fin : eLpNorm fB 2 μR ≠ ⊤ :=
          ((eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeasB (Eventually.of_forall hptB) 2).trans_lt
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (hmem_Dv.mono_measure hμ_le).eLpNorm_lt_top)).ne
        have htri : lpNorm (fA + fB) 2 μR ≤ lpNorm fA 2 μR + lpNorm fB 2 μR := by
          rw [lpNorm, lpNorm, lpNorm, ← ENNReal.toReal_add hA_fin hB_fin]
          exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA_fin, hB_fin⟩)
            (eLpNorm_add_le (f := fA) (g := fB) (μ := μR) one_le_two)
        have hfn_eq : (fun x ↦ WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
              v x p.1 * (partialDerivReal p.2 ψ x : ℂ) + (ψ x : ℂ) * Dv x p -
                classicalGradVec3C (fun y ↦ (ψ y : ℂ) • Φseq n y) x p)) = fA + fB :=
          funext hsplit
        rw [hfn_eq]
        linarith
      nlinarith [lpNorm_nonneg (f := Dv - classicalGradVec3C (Φseq n)) (p := 2) (μ := μD)]
    have hlim : Tendsto (fun n ↦ (2 * C) * (lpNorm (v - Φseq n) 2 μD +
        lpNorm (Dv - classicalGradVec3C (Φseq n)) 2 μD)) atTop (𝓝 0) := by
      simpa using (ht_v.add ht_Dv).const_mul (2 * C)
    exact squeeze_zero (fun _ ↦ sobolevW1qNormOn_nonneg _ _ _ _) hbd hlim

private lemma exists_w1p0_of_seq_tendsto {Ωo : Opens Euclid3} {f : Euclid3 → ℝ}
    {g : Euclid3 → Euclid3} {fseq : ℕ → Euclid3 → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ωo : Set Euclid3)))
    (hg : MemLp g 2 (volume.restrict (Ωo : Set Euclid3)))
    (hfseq : ∀ n, IsSmoothCompactSupportedOn (Ωo : Set Euclid3) (fseq n))
    (htf : Tendsto (fun n ↦ eLpNorm (f - fseq n) 2 (volume.restrict (Ωo : Set Euclid3)))
      atTop (𝓝 0))
    (htg : Tendsto
      (fun n ↦ eLpNorm (g - fun x ↦ WithLp.toLp 2 fun k ↦ partialDerivReal k (fseq n) x)
        2 (volume.restrict (Ωo : Set Euclid3))) atTop (𝓝 0)) :
    ∃ U : TauCeti.W1p0 volume Ωo 2,
      TauCeti.W1p.value (U : TauCeti.W1p volume Ωo 2) =ᵐ[volume.restrict (Ωo : Set Euclid3)] f ∧
      TauCeti.W1p.gradient (U : TauCeti.W1p volume Ωo 2) =ᵐ[volume.restrict (Ωo : Set Euclid3)]
        g := by
  let φ : ℕ → 𝓓(Ωo, ℝ) := fun n ↦ ⟨fseq n, (hfseq n).2.1, (hfseq n).1, (hfseq n).2.2⟩
  let Un : ℕ → TauCeti.W1p volume Ωo 2 := fun n ↦ TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 (φ n)
  have hval_tend : Tendsto (fun n ↦ TauCeti.W1p.value (Un n)) atTop (𝓝 (hf.toLp f)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm _ _ hf]
    have heq : ∀ n, eLpNorm (⇑(TauCeti.W1p.value (Un n)) - f) 2
        (volume.restrict (Ωo : Set Euclid3)) =
        eLpNorm (f - fseq n) 2 (volume.restrict (Ωo : Set Euclid3)) := fun n ↦ by
      rw [← eLpNorm_neg]
      refine eLpNorm_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ωo) (p := 2)
        (φ n)] with x hx
      change -(TauCeti.W1p.value (Un n) x - f x) = f x - fseq n x
      rw [hx]
      change -(fseq n x - f x) = f x - fseq n x
      ring
    simpa only [heq] using htf
  have hgrad_tend : Tendsto (fun n ↦ TauCeti.W1p.gradient (Un n)) atTop (𝓝 (hg.toLp g)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm _ _ hg]
    have heq : ∀ n, eLpNorm (⇑(TauCeti.W1p.gradient (Un n)) - g) 2
        (volume.restrict (Ωo : Set Euclid3)) =
        eLpNorm (g - fun x ↦ WithLp.toLp 2 fun k ↦ partialDerivReal k (fseq n) x) 2
          (volume.restrict (Ωo : Set Euclid3)) := fun n ↦ by
      rw [← eLpNorm_neg]
      refine eLpNorm_congr_ae ?_
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ωo) 2
        (φ n)] with x hx
      change -(TauCeti.W1p.gradient (Un n) x - g x) =
        g x - WithLp.toLp 2 fun k ↦ partialDerivReal k (fseq n) x
      rw [show TauCeti.W1p.gradient (Un n) = TauCeti.gradientTestFunctionLp 2 (φ n) from
        TauCeti.W1p.gradient_ofTestFunctionₗ (φ n), hx]
      change -(∇ (fseq n) x - g x) = g x - WithLp.toLp 2 fun k ↦ partialDerivReal k (fseq n) x
      rw [gradient_eq_classical_real (hfseq n).2.1 x]
      abel
    simpa only [heq] using htg
  have hcauchy_val : CauchySeq (fun n ↦ TauCeti.W1p.value (Un n)) := hval_tend.cauchySeq
  have hcauchy_grad : CauchySeq (fun n ↦ TauCeti.W1p.gradient (Un n)) := hgrad_tend.cauchySeq
  have hcauchy : CauchySeq Un := by
    rw [Metric.cauchySeq_iff] at hcauchy_val hcauchy_grad ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hcauchy_val (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hcauchy_grad (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have h1 := hN₁ m (le_of_max_le_left hm) n (le_of_max_le_left hn)
    have h2 := hN₂ m (le_of_max_le_right hm) n (le_of_max_le_right hn)
    rw [dist_eq_norm] at h1 h2 ⊢
    have hsq : ‖Un m - Un n‖ ^ 2 =
        ‖TauCeti.W1p.value (Un m) - TauCeti.W1p.value (Un n)‖ ^ 2 +
        ‖TauCeti.W1p.gradient (Un m) - TauCeti.W1p.gradient (Un n)‖ ^ 2 := by
      have hns := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
        (mu := volume) (Omega := Ωo) (Un m - Un n)
      have hv_sub : TauCeti.W1p.value (Un m - Un n) =
          TauCeti.W1p.value (Un m) - TauCeti.W1p.value (Un n) := by
        rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply,
          TauCeti.W1p.valueL_apply]
      have hg_sub : TauCeti.W1p.gradient (Un m - Un n) =
          TauCeti.W1p.gradient (Un m) - TauCeti.W1p.gradient (Un n) := by
        rw [← TauCeti.W1p.gradientL_apply, map_sub, TauCeti.W1p.gradientL_apply,
          TauCeti.W1p.gradientL_apply]
      rw [hv_sub, hg_sub] at hns
      exact hns
    have hle : ‖Un m - Un n‖ ≤
        ‖TauCeti.W1p.value (Un m) - TauCeti.W1p.value (Un n)‖ +
        ‖TauCeti.W1p.gradient (Un m) - TauCeti.W1p.gradient (Un n)‖ := by
      nlinarith [norm_nonneg (Un m - Un n),
        norm_nonneg (TauCeti.W1p.value (Un m) - TauCeti.W1p.value (Un n)),
        norm_nonneg (TauCeti.W1p.gradient (Un m) - TauCeti.W1p.gradient (Un n))]
    linarith
  obtain ⟨U, hU_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hU_mem : U ∈ TauCeti.w1p0Submodule volume Ωo 2 :=
    (TauCeti.w1p0Submodule volume Ωo 2).isClosed.mem_of_tendsto hU_tend
      (Eventually.of_forall fun n ↦ TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ n))
  have hU_val_t : Tendsto (fun n ↦ TauCeti.W1p.value (Un n)) atTop (𝓝 (TauCeti.W1p.value U)) := by
    simpa only [Function.comp_def, TauCeti.W1p.valueL_apply] using
      ((TauCeti.W1p.valueL (mu := volume) (Omega := Ωo) (p := 2)).continuous.tendsto U).comp hU_tend
  have hU_grad_t : Tendsto (fun n ↦ TauCeti.W1p.gradient (Un n)) atTop
      (𝓝 (TauCeti.W1p.gradient U)) := by
    simpa only [Function.comp_def, TauCeti.W1p.gradientL_apply] using
      ((TauCeti.W1p.gradientL (mu := volume) (Omega := Ωo) (p := 2)).continuous.tendsto U).comp
        hU_tend
  have hU_val : TauCeti.W1p.value U = hf.toLp f := tendsto_nhds_unique hU_val_t hval_tend
  have hU_grad : TauCeti.W1p.gradient U = hg.toLp g := tendsto_nhds_unique hU_grad_t hgrad_tend
  exact ⟨⟨U, hU_mem⟩, by rw [hU_val]; exact hf.coeFn_toLp, by rw [hU_grad]; exact hg.coeFn_toLp⟩

private lemma exists_w1p0_proj_of_seq {Ωo : Opens Euclid3} {v : Euclid3 → Vec3C}
    {Dv : Euclid3 → Mat3C} {Φseq : ℕ → Euclid3 → Vec3C}
    (hv_mem : MemLp v 2 (volume.restrict (Ωo : Set Euclid3)))
    (hDv_mem : MemLp Dv 2 (volume.restrict (Ωo : Set Euclid3)))
    (ht_v : Tendsto (fun n ↦ eLpNorm (v - Φseq n) 2 (volume.restrict (Ωo : Set Euclid3)))
      atTop (𝓝 0))
    (ht_Dv : Tendsto
      (fun n ↦ eLpNorm (Dv - classicalGradVec3C (Φseq n)) 2 (volume.restrict (Ωo : Set Euclid3)))
      atTop (𝓝 0))
    (L : ℂ →L[ℝ] ℝ) (hL : ∀ z : ℂ, |L z| ≤ ‖z‖)
    (hL_test : ∀ n j, IsSmoothCompactSupportedOn (Ωo : Set Euclid3) (fun x ↦ L (Φseq n x j)))
    (hL_grad : ∀ n x j k,
      L (classicalGradVec3C (Φseq n) x (j, k)) = partialDerivReal k (fun y ↦ L (Φseq n y j)) x)
    (j : Fin 3) :
    ∃ U : TauCeti.W1p0 volume Ωo 2,
      TauCeti.W1p.value (U : TauCeti.W1p volume Ωo 2) =ᵐ[volume.restrict (Ωo : Set Euclid3)]
        (fun x ↦ L (v x j)) ∧
      TauCeti.W1p.gradient (U : TauCeti.W1p volume Ωo 2) =ᵐ[volume.restrict (Ωo : Set Euclid3)]
        (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ L (Dv x (j, k))) := by
  let μD := volume.restrict (Ωo : Set Euclid3)
  have hmem_f : MemLp (fun x ↦ L (v x j)) 2 μD :=
    hv_mem.continuousLinearMap_comp
      (L.comp ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ))
  have hmem_g : MemLp (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ L (Dv x (j, k))) 2 μD := by
    have hsum : (fun x ↦ (WithLp.toLp 2 fun k : Fin 3 ↦ L (Dv x (j, k)) : Euclid3)) =
        fun x ↦ ∑ k : Fin 3, L (Dv x (j, k)) • EuclideanSpace.single k (1 : ℝ) := by
      ext x i
      change L (Dv x (j, i)) = (∑ k : Fin 3, L (Dv x (j, k)) • EuclideanSpace.single k (1 : ℝ)) i
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum]
    refine memLp_finsetSum Finset.univ fun k _ ↦ ?_
    have hk : MemLp (fun x ↦ L (Dv x (j, k))) 2 μD :=
      hDv_mem.continuousLinearMap_comp
        (L.comp ((EuclideanSpace.proj (j, k) : Mat3C →L[ℂ] ℂ).restrictScalars ℝ))
    exact hk.continuousLinearMap_comp
      (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ)))
  refine exists_w1p0_of_seq_tendsto (Ωo := Ωo) hmem_f hmem_g (fun n ↦ hL_test n j) ?_ ?_
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_v (fun _ ↦ zero_le)
      fun n ↦ eLpNorm_mono (hmem_f.aestronglyMeasurable.sub
        (hL_test n j).2.1.continuous.aestronglyMeasurable) fun x ↦ ?_
    change ‖L (v x j) - L (Φseq n x j)‖ ≤ ‖(v - Φseq n) x‖
    rw [← map_sub, Real.norm_eq_abs]
    exact (hL ((v - Φseq n) x j)).trans (PiLp.norm_apply_le _ j)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_Dv (fun _ ↦ zero_le)
      fun n ↦ ?_
    have hmeas_dφ : AEStronglyMeasurable
        (fun x ↦ (WithLp.toLp 2 fun k : Fin 3 ↦ partialDerivReal k (fun y ↦ L (Φseq n y j)) x :
          Euclid3)) μD := by
      have hcont : Continuous (fun x ↦ ∑ k : Fin 3,
          partialDerivReal k (fun y ↦ L (Φseq n y j)) x • EuclideanSpace.single k (1 : ℝ)) :=
        continuous_finsetSum Finset.univ fun k _ ↦
          ((hL_test n j).partialDerivReal k).2.1.continuous.smul continuous_const
      refine hcont.aestronglyMeasurable.congr (Eventually.of_forall fun x ↦ ?_)
      ext i
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    refine eLpNorm_mono (hmem_g.aestronglyMeasurable.sub hmeas_dφ) fun x ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
      (Finset.single_le_sum
        (f := fun i : Fin 3 ↦ ∑ k : Fin 3, ‖(Dv - classicalGradVec3C (Φseq n)) x (i, k)‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
    have hdiff : L (Dv x (j, k)) - partialDerivReal k (fun y ↦ L (Φseq n y j)) x =
        L ((Dv - classicalGradVec3C (Φseq n)) x (j, k)) := by
      rw [← hL_grad n x j k, ← map_sub]; rfl
    simpa only [Pi.sub_apply, PiLp.sub_apply, PiLp.toLp_apply, hdiff, Real.norm_eq_abs] using
      (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr
        (hL ((Dv - classicalGradVec3C (Φseq n)) x (j, k)))

private lemma exists_w1p0_of_hasZeroDirichletTraceOn_aux {Ωo : Opens Euclid3}
    (hbdd : Bornology.IsBounded (Ωo : Set Euclid3)) {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (htr : HasZeroDirichletTraceOn (Ωo : Set Euclid3) 2 v Dv) :
    ∃ (uRe uIm : Fin 3 → TauCeti.W1p0 volume Ωo 2),
      ∀ j : Fin 3,
        (TauCeti.W1p.value (uRe j : TauCeti.W1p volume Ωo 2) =ᵐ[volume.restrict (Ωo : Set Euclid3)]
          fun x ↦ (v x j).re) ∧
        (TauCeti.W1p.value (uIm j : TauCeti.W1p volume Ωo 2) =ᵐ[volume.restrict (Ωo : Set Euclid3)]
          fun x ↦ (v x j).im) ∧
        (TauCeti.W1p.gradient (uRe j : TauCeti.W1p volume Ωo 2) =ᵐ[
            volume.restrict (Ωo : Set Euclid3)]
          fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dv x (j, k)).re) ∧
        (TauCeti.W1p.gradient (uIm j : TauCeti.W1p volume Ωo 2) =ᵐ[
            volume.restrict (Ωo : Set Euclid3)]
          fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dv x (j, k)).im) := by
  let μD := volume.restrict (Ωo : Set Euclid3)
  obtain ⟨R, hDR⟩ := hbdd.subset_ball 0
  have hR : 0 < max R 1 := by positivity
  have hDR' : (Ωo : Set Euclid3) ⊆ ball 0 (max R 1) :=
    hDR.trans (ball_subset_ball (le_max_left _ _))
  obtain ⟨hv_mem, hDv_mem, Φseq, hΦ, htend⟩ :=
    exists_smoothCompact_approx_of_hasZeroDirichletTraceOn Ωo.isOpen hR hDR' htr
  have h2eq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  have ht_v : Tendsto (fun n ↦ eLpNorm (v - Φseq n) 2 μD) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ lpNorm (v - Φseq n) 2 μD) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ by
        rw [sobolevW1qNormOn_def, h2eq]; exact le_add_of_nonneg_right lpNorm_nonneg) htend
    have hfin : ∀ n, eLpNorm (v - Φseq n) 2 μD ≠ ⊤ := fun n ↦
      (hv_mem.sub (memLp_of_isSmoothCompactVec3TestOn (hΦ n))).eLpNorm_ne_top
    exact (ENNReal.tendsto_toReal_iff hfin ENNReal.zero_ne_top).mp (by simpa [lpNorm] using h1)
  have ht_Dv : Tendsto (fun n ↦ eLpNorm (Dv - classicalGradVec3C (Φseq n)) 2 μD) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ lpNorm (Dv - classicalGradVec3C (Φseq n)) 2 μD) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ by
        rw [sobolevW1qNormOn_def, h2eq]; exact le_add_of_nonneg_left lpNorm_nonneg) htend
    have hfin : ∀ n, eLpNorm (Dv - classicalGradVec3C (Φseq n)) 2 μD ≠ ⊤ := fun n ↦
      (hDv_mem.sub (memLp_of_isSmoothCompactVec3TestOn_lp (hΦ n) 2).2.1).eLpNorm_ne_top
    exact (ENNReal.tendsto_toReal_iff hfin ENNReal.zero_ne_top).mp (by simpa [lpNorm] using h1)
  have hre_ex := fun j ↦ exists_w1p0_proj_of_seq (Ωo := Ωo) hv_mem hDv_mem ht_v ht_Dv
    Complex.reCLM Complex.abs_re_le_norm (fun n k ↦ (hΦ n k).1)
    (fun n x i k ↦ by simp [classicalGradVec3C_apply]) j
  have him_ex := fun j ↦ exists_w1p0_proj_of_seq (Ωo := Ωo) hv_mem hDv_mem ht_v ht_Dv
    Complex.imCLM Complex.abs_im_le_norm (fun n k ↦ (hΦ n k).2)
    (fun n x i k ↦ by simp [classicalGradVec3C_apply]) j
  choose uRe huRe using hre_ex
  choose uIm huIm using him_ex
  exact ⟨uRe, uIm, fun j ↦ ⟨(huRe j).1, (huIm j).1, (huRe j).2, (huIm j).2⟩⟩

/-- Bridge from `HasZeroDirichletTraceOn D 2 v Dv` on a bounded open set $D$ to real/imaginary
coordinate elements in `TauCeti.W1p0 volume ⟨D, hD⟩ 2`. -/
theorem exists_w1p0_of_hasZeroDirichletTraceOn {D : Set Euclid3} (hD : IsOpen D)
    (hbdd : Bornology.IsBounded D) {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (htr : HasZeroDirichletTraceOn D 2 v Dv) :
    ∃ (uRe uIm : Fin 3 → TauCeti.W1p0 volume ⟨D, hD⟩ 2),
      ∀ j : Fin 3,
        (TauCeti.W1p.value (uRe j : TauCeti.W1p volume ⟨D, hD⟩ 2) =ᵐ[volume.restrict D]
          fun x ↦ (v x j).re) ∧
        (TauCeti.W1p.value (uIm j : TauCeti.W1p volume ⟨D, hD⟩ 2) =ᵐ[volume.restrict D]
          fun x ↦ (v x j).im) ∧
        (TauCeti.W1p.gradient (uRe j : TauCeti.W1p volume ⟨D, hD⟩ 2) =ᵐ[volume.restrict D]
          fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dv x (j, k)).re) ∧
        (TauCeti.W1p.gradient (uIm j : TauCeti.W1p volume ⟨D, hD⟩ 2) =ᵐ[volume.restrict D]
          fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dv x (j, k)).im) :=
  exists_w1p0_of_hasZeroDirichletTraceOn_aux (Ωo := ⟨D, hD⟩) hbdd htr

/-- Every zero-Dirichlet-trace pair `(v, Dv)` on a bounded open set $D$ has
`HasWeakSpatialGradVec D v Dv`. -/
theorem hasWeakSpatialGradVec_of_hasZeroDirichletTraceOn {D : Set Euclid3} (hD : IsOpen D)
    (hbdd : Bornology.IsBounded D) {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (htr : HasZeroDirichletTraceOn D 2 v Dv) : HasWeakSpatialGradVec D v Dv := by
  obtain ⟨uRe, uIm, hu⟩ := exists_w1p0_of_hasZeroDirichletTraceOn hD hbdd htr
  intro j k
  obtain ⟨hvRe, hvIm, hDvRe, hDvIm⟩ := hu j
  refine ⟨(hasMultiIndexWeakDeriv_of_w1p (uRe j : TauCeti.W1p volume ⟨D, hD⟩ 2) k).congr_ae hvRe
      (hDvRe.mono fun x hx ↦ congrArg (fun w : Euclid3 ↦ w k) hx),
    (hasMultiIndexWeakDeriv_of_w1p (uIm j : TauCeti.W1p volume ⟨D, hD⟩ 2) k).congr_ae hvIm
      (hDvIm.mono fun x hx ↦ congrArg (fun w : Euclid3 ↦ w k) hx)⟩

private lemma exists_testSeq_tendsto_w1p0 {Ωo : Opens Euclid3} (U : TauCeti.W1p0 volume Ωo 2) :
    ∃ φ : ℕ → 𝓓(Ωo, ℝ),
      Tendsto (fun n ↦ TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 (φ n)) atTop
        (𝓝 (U : TauCeti.W1p volume Ωo 2)) := by
  have hmem : (U : TauCeti.W1p volume Ωo 2) ∈
      closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume Ωo 2)) := by
    rw [← TauCeti.coe_w1p0Submodule]; exact U.2
  rw [Metric.mem_closure_range_iff] at hmem
  choose φ hφ using fun n : ℕ ↦ hmem (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨φ, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_comm]
  refine (hφ n).trans ?_
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hN' : 1 / ε < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
  have h1 := (div_lt_iff₀ hε).mp hN'
  linarith

private lemma tendsto_lpNorm_value_of_w1p0 {Ωo : Opens Euclid3} (U : TauCeti.W1p0 volume Ωo 2)
    (φ : ℕ → 𝓓(Ωo, ℝ)) (f : Euclid3 → ℝ)
    (hφ : Tendsto (fun n ↦ TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 (φ n)) atTop
      (𝓝 (U : TauCeti.W1p volume Ωo 2)))
    (hf : f =ᵐ[volume.restrict (Ωo : Set Euclid3)]
      TauCeti.W1p.value (U : TauCeti.W1p volume Ωo 2)) :
    Tendsto (fun n ↦ lpNorm (fun x ↦ f x - (φ n : Euclid3 → ℝ) x) 2
      (volume.restrict (Ωo : Set Euclid3))) atTop (𝓝 0) := by
  have htL := ((TauCeti.W1p.valueL (mu := volume) (Omega := Ωo) (p := 2)).continuous.tendsto
    (U : TauCeti.W1p volume Ωo 2)).comp hφ
  have hdist := tendsto_iff_dist_tendsto_zero.mp htL
  have h2 : Tendsto (fun n ↦ ‖TauCeti.W1p.value (U : TauCeti.W1p volume Ωo 2) -
      TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 (φ n))‖) atTop (𝓝 0) :=
    hdist.congr fun n ↦ by
      rw [dist_eq_norm, norm_sub_rev, Function.comp_apply, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply]
  refine h2.congr fun n ↦ ?_
  rw [Lp.norm_def, lpNorm]
  congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value (U : TauCeti.W1p volume Ωo 2))
      (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 (φ n))),
    hf, TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ωo) (p := 2) (φ n)] with
    x hsub hfx hφx
  rw [hsub, Pi.sub_apply, ← hfx, hφx]

private lemma tendsto_lpNorm_grad_of_w1p0 {Ωo : Opens Euclid3} (U : TauCeti.W1p0 volume Ωo 2)
    (φ : ℕ → 𝓓(Ωo, ℝ)) (g : Euclid3 → Euclid3)
    (hφ : Tendsto (fun n ↦ TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 (φ n)) atTop
      (𝓝 (U : TauCeti.W1p volume Ωo 2)))
    (hg : g =ᵐ[volume.restrict (Ωo : Set Euclid3)]
      TauCeti.W1p.gradient (U : TauCeti.W1p volume Ωo 2)) :
    Tendsto (fun n ↦ lpNorm (fun x ↦ g x -
        WithLp.toLp 2 fun k ↦ partialDerivReal k (φ n : Euclid3 → ℝ) x) 2
      (volume.restrict (Ωo : Set Euclid3))) atTop (𝓝 0) := by
  have htL := ((TauCeti.W1p.gradientL (mu := volume) (Omega := Ωo) (p := 2)).continuous.tendsto
    (U : TauCeti.W1p volume Ωo 2)).comp hφ
  have hdist := tendsto_iff_dist_tendsto_zero.mp htL
  have h2 : Tendsto (fun n ↦ ‖TauCeti.W1p.gradient (U : TauCeti.W1p volume Ωo 2) -
      TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 (φ n))‖) atTop (𝓝 0) :=
    hdist.congr fun n ↦ by
      rw [dist_eq_norm, norm_sub_rev, Function.comp_apply, TauCeti.W1p.gradientL_apply,
        TauCeti.W1p.gradientL_apply]
  refine h2.congr fun n ↦ ?_
  rw [Lp.norm_def, lpNorm]
  congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (U : TauCeti.W1p volume Ωo 2))
      (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 (φ n))),
    hg, TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ωo) 2 (φ n)] with
    x hsub hgx hφx
  rw [hsub, Pi.sub_apply, ← hgx, TauCeti.W1p.gradient_ofTestFunctionₗ, hφx,
    gradient_eq_classical_real (φ n).contDiff x]

/-- Conversely, real and imaginary `W1p0` components assemble into
`HasZeroDirichletTraceOn D 2 v Dv`. -/
theorem hasZeroDirichletTraceOn_of_w1p0 {D : Set Euclid3} (hD : IsOpen D)
    (uRe uIm : Fin 3 → TauCeti.W1p0 volume ⟨D, hD⟩ 2)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (hv : ∀ j : Fin 3,
      (fun x ↦ (v x j).re) =ᵐ[volume.restrict D]
        TauCeti.W1p.value (uRe j : TauCeti.W1p volume ⟨D, hD⟩ 2) ∧
      (fun x ↦ (v x j).im) =ᵐ[volume.restrict D]
        TauCeti.W1p.value (uIm j : TauCeti.W1p volume ⟨D, hD⟩ 2))
    (hDv : ∀ j : Fin 3,
      (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dv x (j, k)).re) =ᵐ[volume.restrict D]
        TauCeti.W1p.gradient (uRe j : TauCeti.W1p volume ⟨D, hD⟩ 2) ∧
      (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dv x (j, k)).im) =ᵐ[volume.restrict D]
        TauCeti.W1p.gradient (uIm j : TauCeti.W1p volume ⟨D, hD⟩ 2)) :
    HasZeroDirichletTraceOn D 2 v Dv := by
  let Ωo : Opens Euclid3 := ⟨D, hD⟩
  let μD := volume.restrict (Ωo : Set Euclid3)
  choose φRe hφRe using fun j ↦ exists_testSeq_tendsto_w1p0 (Ωo := Ωo) (uRe j)
  choose φIm hφIm using fun j ↦ exists_testSeq_tendsto_w1p0 (Ωo := Ωo) (uIm j)
  let Φseq : ℕ → Euclid3 → Vec3C := fun n x ↦
    WithLp.toLp 2 fun j : Fin 3 ↦ ((φRe j n : Euclid3 → ℝ) x : ℂ) +
      Complex.I * ((φIm j n : Euclid3 → ℝ) x : ℂ)
  have hΦ_test : ∀ n, IsSmoothCompactVec3TestOn D (Φseq n) := fun n j ↦ by
    rw [isSmoothCompactComplexTestOn_iff]
    have hre : (fun x ↦ (Φseq n x j).re) = (φRe j n : Euclid3 → ℝ) := by ext x; simp [Φseq]
    have him : (fun x ↦ (Φseq n x j).im) = (φIm j n : Euclid3 → ℝ) := by ext x; simp [Φseq]
    rw [hre, him]
    exact ⟨⟨(φRe j n).hasCompactSupport, (φRe j n).contDiff, (φRe j n).tsupport_subset⟩,
      ⟨(φIm j n).hasCompactSupport, (φIm j n).contDiff, (φIm j n).tsupport_subset⟩⟩
  have hv_mem : MemLp v 2 μD := by
    let gsum : Fin 3 → Euclid3 → Vec3C := fun j x ↦
      (((TauCeti.W1p.value (uRe j : TauCeti.W1p volume Ωo 2) x : ℝ) : ℂ) +
        Complex.I * ((TauCeti.W1p.value (uIm j : TauCeti.W1p volume Ωo 2) x : ℝ) : ℂ)) •
          EuclideanSpace.single j (1 : ℂ)
    have hv_eq : v =ᵐ[μD] fun x ↦ ∑ j : Fin 3, gsum j x := by
      filter_upwards [ae_all_iff.mpr fun j ↦ (hv j).1, ae_all_iff.mpr fun j ↦ (hv j).2] with
        x hr hi
      ext i
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · apply Complex.ext <;> simp [gsum, hr i, hi i]
      · intro b _ hb; simp [gsum, hb.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hsum_mem : MemLp (fun x ↦ ∑ j : Fin 3, gsum j x) 2 μD := by
      refine memLp_finsetSum Finset.univ fun j _ ↦ ?_
      have hre_lp := (Lp.memLp (TauCeti.W1p.value
        (uRe j : TauCeti.W1p volume Ωo 2))).continuousLinearMap_comp Complex.ofRealCLM
      have him_lp := ((Lp.memLp (TauCeti.W1p.value
        (uIm j : TauCeti.W1p volume Ωo 2))).continuousLinearMap_comp
          Complex.ofRealCLM).const_smul Complex.I
      exact (hre_lp.add him_lp).continuousLinearMap_comp
        ((ContinuousLinearMap.toSpanSingleton ℂ
          (EuclideanSpace.single j (1 : ℂ))).restrictScalars ℝ)
    exact hsum_mem.ae_eq hv_eq.symm
  have hDv_mem : MemLp Dv 2 μD := by
    let gsum : Fin 3 × Fin 3 → Euclid3 → Mat3C := fun p x ↦
      (((TauCeti.W1p.gradient (uRe p.1 : TauCeti.W1p volume Ωo 2) x p.2 : ℝ) : ℂ) +
        Complex.I *
          ((TauCeti.W1p.gradient (uIm p.1 : TauCeti.W1p volume Ωo 2) x p.2 : ℝ) : ℂ)) •
            EuclideanSpace.single p (1 : ℂ)
    have hDv_eq : Dv =ᵐ[μD] fun x ↦ ∑ p : Fin 3 × Fin 3, gsum p x := by
      filter_upwards [ae_all_iff.mpr fun j ↦ (hDv j).1, ae_all_iff.mpr fun j ↦ (hDv j).2] with
        x hr hi
      ext ⟨j, k⟩
      have hrk : (Dv x (j, k)).re = TauCeti.W1p.gradient (uRe j : TauCeti.W1p volume Ωo 2) x k := by
        simpa only [PiLp.toLp_apply] using congrArg (fun w : Euclid3 ↦ w k) (hr j)
      have hik : (Dv x (j, k)).im = TauCeti.W1p.gradient (uIm j : TauCeti.W1p volume Ωo 2) x k := by
        simpa only [PiLp.toLp_apply] using congrArg (fun w : Euclid3 ↦ w k) (hi j)
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single (j, k)]
      · apply Complex.ext <;> simp [gsum, hrk, hik]
      · intro b _ hb; simp [gsum, hb.symm]
      · intro h; exact absurd (Finset.mem_univ (j, k)) h
    have hsum_mem : MemLp (fun x ↦ ∑ p : Fin 3 × Fin 3, gsum p x) 2 μD := by
      refine memLp_finsetSum Finset.univ fun p _ ↦ ?_
      have hre_lp := ((Lp.memLp (TauCeti.W1p.gradient
        (uRe p.1 : TauCeti.W1p volume Ωo 2))).continuousLinearMap_comp
          (EuclideanSpace.proj p.2 : Euclid3 →L[ℝ] ℝ)).continuousLinearMap_comp Complex.ofRealCLM
      have him_lp := (((Lp.memLp (TauCeti.W1p.gradient
        (uIm p.1 : TauCeti.W1p volume Ωo 2))).continuousLinearMap_comp
          (EuclideanSpace.proj p.2 : Euclid3 →L[ℝ] ℝ)).continuousLinearMap_comp
            Complex.ofRealCLM).const_smul Complex.I
      exact (hre_lp.add him_lp).continuousLinearMap_comp
        ((ContinuousLinearMap.toSpanSingleton ℂ
          (EuclideanSpace.single p (1 : ℂ))).restrictScalars ℝ)
    exact hsum_mem.ae_eq hDv_eq.symm
  refine hasZeroDirichletTraceOn_of_smoothCompact_approx hv_mem hDv_mem hΦ_test ?_
  have h2eq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  have hval_tend_one := fun (U : TauCeti.W1p0 volume Ωo 2) (φ : ℕ → 𝓓(Ωo, ℝ)) (f : Euclid3 → ℝ)
      hφ hf ↦ tendsto_lpNorm_value_of_w1p0 (Ωo := Ωo) U φ f hφ hf
  have hgrad_tend_one := fun (U : TauCeti.W1p0 volume Ωo 2) (φ : ℕ → 𝓓(Ωo, ℝ))
      (g : Euclid3 → Euclid3) hφ hg ↦ tendsto_lpNorm_grad_of_w1p0 (Ωo := Ωo) U φ g hφ hg
  have hsum_bd : ∀ n, sobolevW1qNormOn 2 D (v - Φseq n) (Dv - classicalGradVec3C (Φseq n)) ≤
      ∑ j : Fin 3,
        (lpNorm (fun x ↦ (v x j).re - (φRe j n : Euclid3 → ℝ) x) 2 μD +
         lpNorm (fun x ↦ (v x j).im - (φIm j n : Euclid3 → ℝ) x) 2 μD) +
      ∑ j : Fin 3,
        (lpNorm (fun x ↦ ‖(WithLp.toLp 2 fun k ↦ (Dv x (j, k)).re : Euclid3) -
            WithLp.toLp 2 fun k ↦ partialDerivReal k (φRe j n : Euclid3 → ℝ) x‖) 2 μD +
         lpNorm (fun x ↦ ‖(WithLp.toLp 2 fun k ↦ (Dv x (j, k)).im : Euclid3) -
            WithLp.toLp 2 fun k ↦ partialDerivReal k (φIm j n : Euclid3 → ℝ) x‖) 2 μD) := by
    intro n
    rw [sobolevW1qNormOn_def, h2eq]
    have h1 : lpNorm (v - Φseq n) 2 μD ≤
        ∑ j : Fin 3,
          (lpNorm (fun x ↦ (v x j).re - (φRe j n : Euclid3 → ℝ) x) 2 μD +
           lpNorm (fun x ↦ (v x j).im - (φIm j n : Euclid3 → ℝ) x) 2 μD) := by
      refine lpNorm_le_sum6 one_le_two (v - Φseq n)
        (fun j x ↦ (v x j).re - (φRe j n : Euclid3 → ℝ) x)
        (fun j x ↦ (v x j).im - (φIm j n : Euclid3 → ℝ) x)
        (hv_mem.sub (memLp_of_isSmoothCompactVec3TestOn (hΦ_test n))).aestronglyMeasurable
        (fun j ↦ ((Lp.memLp (TauCeti.W1p.value (uRe j : TauCeti.W1p volume Ωo 2))).ae_eq
          (hv j).1.symm).sub
          ((φRe j n).contDiff.continuous.memLp_of_hasCompactSupport (φRe j n).hasCompactSupport))
        (fun j ↦ ((Lp.memLp (TauCeti.W1p.value (uIm j : TauCeti.W1p volume Ωo 2))).ae_eq
          (hv j).2.symm).sub
          ((φIm j n).contDiff.continuous.memLp_of_hasCompactSupport (φIm j n).hasCompactSupport))
        fun x ↦ ?_
      have hsq : ‖(v - Φseq n) x‖ ^ 2 ≤ (∑ j : Fin 3,
          (‖(v x j).re - (φRe j n : Euclid3 → ℝ) x‖ +
            ‖(v x j).im - (φIm j n : Euclid3 → ℝ) x‖)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
          (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
            (f := fun j : Fin 3 ↦ ‖(v x j).re - (φRe j n : Euclid3 → ℝ) x‖ +
              ‖(v x j).im - (φIm j n : Euclid3 → ℝ) x‖)
            (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)))
        have hre : ((v - Φseq n) x j).re = (v x j).re - (φRe j n : Euclid3 → ℝ) x := by simp [Φseq]
        have him : ((v - Φseq n) x j).im = (v x j).im - (φIm j n : Euclid3 → ℝ) x := by simp [Φseq]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, Real.norm_eq_abs,
          Real.norm_eq_abs]
        nlinarith [abs_nonneg ((v x j).re - (φRe j n : Euclid3 → ℝ) x),
          abs_nonneg ((v x j).im - (φIm j n : Euclid3 → ℝ) x),
          sq_abs ((v x j).re - (φRe j n : Euclid3 → ℝ) x),
          sq_abs ((v x j).im - (φIm j n : Euclid3 → ℝ) x)]
      exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦
        add_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq
    have h2 : lpNorm (Dv - classicalGradVec3C (Φseq n)) 2 μD ≤
        ∑ j : Fin 3,
          (lpNorm (fun x ↦ ‖(WithLp.toLp 2 fun k ↦ (Dv x (j, k)).re : Euclid3) -
              WithLp.toLp 2 fun k ↦ partialDerivReal k (φRe j n : Euclid3 → ℝ) x‖) 2 μD +
           lpNorm (fun x ↦ ‖(WithLp.toLp 2 fun k ↦ (Dv x (j, k)).im : Euclid3) -
              WithLp.toLp 2 fun k ↦ partialDerivReal k (φIm j n : Euclid3 → ℝ) x‖) 2 μD) := by
      have hgrad_mem : ∀ (U : TauCeti.W1p0 volume Ωo 2) (φ : 𝓓(Ωo, ℝ)) (g : Euclid3 → Euclid3),
          g =ᵐ[μD] TauCeti.W1p.gradient (U : TauCeti.W1p volume Ωo 2) →
          MemLp (fun x ↦ ‖g x -
            WithLp.toLp 2 fun k ↦ partialDerivReal k (φ : Euclid3 → ℝ) x‖) 2 μD := by
        intro U φ g hg
        have hmem_φ : MemLp (fun x ↦ WithLp.toLp 2 fun k ↦ partialDerivReal k (φ : Euclid3 → ℝ) x)
            2 μD :=
          (Lp.memLp (TauCeti.gradientTestFunctionLp (mu := volume) (Omega := Ωo) 2 φ)).ae_eq (by
            filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ωo) 2
              φ] with x hx
            rw [hx, gradient_eq_classical_real φ.contDiff x])
        exact (((Lp.memLp (TauCeti.W1p.gradient (U : TauCeti.W1p volume Ωo 2))).ae_eq
          hg.symm).sub hmem_φ).norm
      refine lpNorm_le_sum6 one_le_two (Dv - classicalGradVec3C (Φseq n))
        (fun j x ↦ ‖(WithLp.toLp 2 fun k ↦ (Dv x (j, k)).re : Euclid3) -
            WithLp.toLp 2 fun k ↦ partialDerivReal k (φRe j n : Euclid3 → ℝ) x‖)
        (fun j x ↦ ‖(WithLp.toLp 2 fun k ↦ (Dv x (j, k)).im : Euclid3) -
            WithLp.toLp 2 fun k ↦ partialDerivReal k (φIm j n : Euclid3 → ℝ) x‖)
        (hDv_mem.sub (memLp_of_isSmoothCompactVec3TestOn_lp (hΦ_test n) 2).2.1).aestronglyMeasurable
        (fun j ↦ hgrad_mem (uRe j) (φRe j n) _ (hDv j).1)
        (fun j ↦ hgrad_mem (uIm j) (φIm j n) _ (hDv j).2)
        fun x ↦ ?_
      have hsq : ‖(Dv - classicalGradVec3C (Φseq n)) x‖ ^ 2 ≤ (∑ j : Fin 3,
          (‖‖(WithLp.toLp 2 fun k ↦ (Dv x (j, k)).re : Euclid3) -
              WithLp.toLp 2 fun k ↦ partialDerivReal k (φRe j n : Euclid3 → ℝ) x‖‖ +
           ‖‖(WithLp.toLp 2 fun k ↦ (Dv x (j, k)).im : Euclid3) -
              WithLp.toLp 2 fun k ↦ partialDerivReal k (φIm j n : Euclid3 → ℝ) x‖‖)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
          (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
            (f := fun j : Fin 3 ↦
              ‖‖(WithLp.toLp 2 fun k ↦ (Dv x (j, k)).re : Euclid3) -
                  WithLp.toLp 2 fun k ↦ partialDerivReal k (φRe j n : Euclid3 → ℝ) x‖‖ +
              ‖‖(WithLp.toLp 2 fun k ↦ (Dv x (j, k)).im : Euclid3) -
                  WithLp.toLp 2 fun k ↦ partialDerivReal k (φIm j n : Euclid3 → ℝ) x‖‖)
            (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)))
        have hre_fn : (fun y ↦ (Φseq n y j).re) = (φRe j n : Euclid3 → ℝ) := by ext y; simp [Φseq]
        have him_fn : (fun y ↦ (Φseq n y j).im) = (φIm j n : Euclid3 → ℝ) := by ext y; simp [Φseq]
        have hsplit : ∑ k : Fin 3, ‖(Dv - classicalGradVec3C (Φseq n)) x (j, k)‖ ^ 2 =
            ‖(WithLp.toLp 2 fun k ↦ (Dv x (j, k)).re : Euclid3) -
                WithLp.toLp 2 fun k ↦ partialDerivReal k (φRe j n : Euclid3 → ℝ) x‖ ^ 2 +
            ‖(WithLp.toLp 2 fun k ↦ (Dv x (j, k)).im : Euclid3) -
                WithLp.toLp 2 fun k ↦ partialDerivReal k (φIm j n : Euclid3 → ℝ) x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hre_c : ((Dv - classicalGradVec3C (Φseq n)) x (j, k)).re =
              (Dv x (j, k)).re - partialDerivReal k (φRe j n : Euclid3 → ℝ) x := by
            simp [classicalGradVec3C_apply, hre_fn, him_fn]
          have him_c : ((Dv - classicalGradVec3C (Φseq n)) x (j, k)).im =
              (Dv x (j, k)).im - partialDerivReal k (φIm j n : Euclid3 → ℝ) x := by
            simp [classicalGradVec3C_apply, hre_fn, him_fn]
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre_c, him_c]
          simp [Real.norm_eq_abs, pow_two]
        rw [hsplit, norm_norm, norm_norm]
        nlinarith [norm_nonneg ((WithLp.toLp 2 fun k ↦ (Dv x (j, k)).re : Euclid3) -
            WithLp.toLp 2 fun k ↦ partialDerivReal k (φRe j n : Euclid3 → ℝ) x),
          norm_nonneg ((WithLp.toLp 2 fun k ↦ (Dv x (j, k)).im : Euclid3) -
            WithLp.toLp 2 fun k ↦ partialDerivReal k (φIm j n : Euclid3 → ℝ) x)]
      exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦
        add_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq
    exact add_le_add h1 h2
  have hrhs_tend : Tendsto (fun n ↦
      ∑ j : Fin 3,
        (lpNorm (fun x ↦ (v x j).re - (φRe j n : Euclid3 → ℝ) x) 2 μD +
         lpNorm (fun x ↦ (v x j).im - (φIm j n : Euclid3 → ℝ) x) 2 μD) +
      ∑ j : Fin 3,
        (lpNorm (fun x ↦ ‖(WithLp.toLp 2 fun k ↦ (Dv x (j, k)).re : Euclid3) -
            WithLp.toLp 2 fun k ↦ partialDerivReal k (φRe j n : Euclid3 → ℝ) x‖) 2 μD +
         lpNorm (fun x ↦ ‖(WithLp.toLp 2 fun k ↦ (Dv x (j, k)).im : Euclid3) -
            WithLp.toLp 2 fun k ↦ partialDerivReal k (φIm j n : Euclid3 → ℝ) x‖) 2 μD))
      atTop (𝓝 0) := by
    have hterm1 : ∀ j : Fin 3, Tendsto (fun n ↦
        lpNorm (fun x ↦ (v x j).re - (φRe j n : Euclid3 → ℝ) x) 2 μD +
        lpNorm (fun x ↦ (v x j).im - (φIm j n : Euclid3 → ℝ) x) 2 μD) atTop (𝓝 0) := fun j ↦ by
      simpa using (hval_tend_one (uRe j) (φRe j) (fun x ↦ (v x j).re) (hφRe j) (hv j).1).add
        (hval_tend_one (uIm j) (φIm j) (fun x ↦ (v x j).im) (hφIm j) (hv j).2)
    have h0_sum1 : Tendsto (fun n ↦ ∑ j : Fin 3,
        (lpNorm (fun x ↦ (v x j).re - (φRe j n : Euclid3 → ℝ) x) 2 μD +
         lpNorm (fun x ↦ (v x j).im - (φIm j n : Euclid3 → ℝ) x) 2 μD))
        atTop (𝓝 0) := by
      simpa [Fin.sum_univ_three] using ((hterm1 0).add (hterm1 1)).add (hterm1 2)
    have hgrad_norm_eq : ∀ (U : TauCeti.W1p0 volume Ωo 2) (φ : ℕ → 𝓓(Ωo, ℝ))
        (g : Euclid3 → Euclid3) (hg : g =ᵐ[μD] TauCeti.W1p.gradient (U : TauCeti.W1p volume Ωo 2))
        (n : ℕ),
        lpNorm (fun x ↦ ‖g x - WithLp.toLp 2 fun k ↦ partialDerivReal k (φ n : Euclid3 → ℝ) x‖)
          2 μD =
        lpNorm (fun x ↦ g x - WithLp.toLp 2 fun k ↦ partialDerivReal k (φ n : Euclid3 → ℝ) x)
          2 μD := by
      intro U φ g hg n
      have hmeas_g : AEStronglyMeasurable g μD :=
        (Lp.memLp (TauCeti.W1p.gradient (U : TauCeti.W1p volume Ωo 2))).aestronglyMeasurable.congr
          hg.symm
      have hmeas_φ : AEStronglyMeasurable
          (fun x ↦ WithLp.toLp 2 fun k ↦ partialDerivReal k (φ n : Euclid3 → ℝ) x) μD :=
        (Lp.memLp (TauCeti.gradientTestFunctionLp (mu := volume) (Omega := Ωo) 2
          (φ n))).aestronglyMeasurable.congr (by
            filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ωo) 2
              (φ n)] with x hx
            rw [hx, gradient_eq_classical_real (φ n).contDiff x])
      exact congrArg ENNReal.toReal (eLpNorm_norm
        (fun x ↦ g x - WithLp.toLp 2 fun k ↦ partialDerivReal k (φ n : Euclid3 → ℝ) x)
        (hmeas_g.sub hmeas_φ))
    have hterm2 : ∀ j : Fin 3, Tendsto (fun n ↦
        lpNorm (fun x ↦ ‖(WithLp.toLp 2 fun k ↦ (Dv x (j, k)).re : Euclid3) -
            WithLp.toLp 2 fun k ↦ partialDerivReal k (φRe j n : Euclid3 → ℝ) x‖) 2 μD +
        lpNorm (fun x ↦ ‖(WithLp.toLp 2 fun k ↦ (Dv x (j, k)).im : Euclid3) -
            WithLp.toLp 2 fun k ↦ partialDerivReal k (φIm j n : Euclid3 → ℝ) x‖) 2 μD)
        atTop (𝓝 0) := fun j ↦ by
      have ht := (hgrad_tend_one (uRe j) (φRe j)
          (fun x ↦ WithLp.toLp 2 fun k ↦ (Dv x (j, k)).re) (hφRe j) (hDv j).1).add
        (hgrad_tend_one (uIm j) (φIm j)
          (fun x ↦ WithLp.toLp 2 fun k ↦ (Dv x (j, k)).im) (hφIm j) (hDv j).2)
      rw [add_zero] at ht
      refine ht.congr fun n ↦ ?_
      rw [hgrad_norm_eq (uRe j) (φRe j) _ (hDv j).1 n,
        hgrad_norm_eq (uIm j) (φIm j) _ (hDv j).2 n]
    have h0_sum2 : Tendsto (fun n ↦ ∑ j : Fin 3,
        (lpNorm (fun x ↦ ‖(WithLp.toLp 2 fun k ↦ (Dv x (j, k)).re : Euclid3) -
            WithLp.toLp 2 fun k ↦ partialDerivReal k (φRe j n : Euclid3 → ℝ) x‖) 2 μD +
         lpNorm (fun x ↦ ‖(WithLp.toLp 2 fun k ↦ (Dv x (j, k)).im : Euclid3) -
            WithLp.toLp 2 fun k ↦ partialDerivReal k (φIm j n : Euclid3 → ℝ) x‖) 2 μD))
        atTop (𝓝 0) := by
      simpa [Fin.sum_univ_three] using ((hterm2 0).add (hterm2 1)).add (hterm2 2)
    simpa using h0_sum1.add h0_sum2
  exact squeeze_zero (fun _ ↦ sobolevW1qNormOn_nonneg _ _ _ _) hsum_bd hrhs_tend

end WeakDerivBridge

/-! ### Part 2: Uniform $L^6$ Sobolev Embedding and Poincaré Bound -/

section UniformSobolevEmbedding

private instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Domain-independent Sobolev embedding constant $C_{\mathrm{Sob}} > 0$ for
$H_0^1(D; \mathbb{C}^3) \hookrightarrow L^6(D; \mathbb{C}^3)$ on bounded open sets
$D \subset \mathbb{R}^3$. -/
def uniformSobolevConst : ℝ :=
  6 * (max ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure Euclid3) 2 : ℝ≥0) : ℝ) 0 + 1)

/-- Strict positivity of `uniformSobolevConst`. -/
theorem uniformSobolevConst_pos : 0 < uniformSobolevConst := by
  unfold uniformSobolevConst
  positivity

private lemma hexp_two_six_euclid3 :
    (6 : ℝ≥0∞)⁻¹ + (Module.finrank ℝ Euclid3 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  have hdim : Module.finrank ℝ Euclid3 = 3 := by
    simp [Euclid3]
  rw [hdim]
  norm_num
  have hmul : (6 : ℝ≥0∞) = 3 * 2 := by norm_num
  have h6inv : (6 : ℝ≥0∞)⁻¹ = (3 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
    rw [hmul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  have h3inv : (3 : ℝ≥0∞)⁻¹ = 2 * (6 : ℝ≥0∞)⁻¹ := by
    rw [h6inv, ← mul_assoc, mul_comm (2 : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  calc (6 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹
      = (6 : ℝ≥0∞)⁻¹ + 2 * (6 : ℝ≥0∞)⁻¹ := by rw [h3inv]
    _ = (1 + 2) * (6 : ℝ≥0∞)⁻¹ := by ring
    _ = 3 * ((3 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) := by rw [← h6inv]; norm_num
    _ = (2 : ℝ≥0∞)⁻¹ := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private lemma tendsto_eLpNorm_sub_zero_of_tendsto_Lp {Ωo : Opens Euclid3} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {f : ℕ → Lp ℝ p (volume.restrict (Ωo : Set Euclid3))}
    {g : Lp ℝ p (volume.restrict (Ωo : Set Euclid3))}
    (h : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n ↦ eLpNorm (⇑(f n) - ⇑g) p (volume.restrict (Ωo : Set Euclid3))) atTop (𝓝 0) := by
  have hd := tendsto_iff_dist_tendsto_zero.mp h
  have hfin : ∀ n, eLpNorm (⇑(f n) - ⇑g) p (volume.restrict (Ωo : Set Euclid3)) ≠ ⊤ :=
    fun n ↦ ((Lp.memLp (f n)).sub (Lp.memLp g)).eLpNorm_ne_top
  refine (ENNReal.tendsto_toReal_iff hfin ENNReal.zero_ne_top).mp ?_
  refine hd.congr fun n ↦ ?_
  rw [dist_eq_norm, Lp.norm_def]
  congr 1
  exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)

private lemma ae_eq_of_tendsto_eLpNorm_sub_zero {μ : Measure Euclid3} {f e : Euclid3 → ℝ}
    {φ : ℕ → Euclid3 → ℝ}
    (hf : Tendsto (fun n ↦ eLpNorm (φ n - f) 2 μ) atTop (𝓝 0))
    (he : Tendsto (fun n ↦ eLpNorm (φ n - e) 2 μ) atTop (𝓝 0)) :
    f =ᵐ[μ] e := by
  have htri : ∀ n, eLpNorm (f - e) 2 μ ≤ eLpNorm (φ n - f) 2 μ + eLpNorm (φ n - e) 2 μ :=
    fun n ↦ by
      have hsplit : f - e = -(φ n - f) + (φ n - e) := by ext x; simp
      rw [hsplit]
      exact (eLpNorm_add_le one_le_two).trans (by rw [eLpNorm_neg])
  have hdiff0 : eLpNorm (f - e) 2 μ = 0 :=
    le_antisymm (ge_of_tendsto (by simpa using hf.add he) (Eventually.of_forall htri)) zero_le
  have hsub0 : f - e =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hdiff0
  exact hsub0.mono fun x hx ↦ sub_eq_zero.mp hx

private lemma memLp_six_and_lpNorm_le_of_w1p0_aux {Ωo : Opens Euclid3}
    (hbdd : Bornology.IsBounded (Ωo : Set Euclid3)) (U : TauCeti.W1p0 volume Ωo 2) :
    MemLp (TauCeti.W1p.value (U : TauCeti.W1p volume Ωo 2)) 6
      (volume.restrict (Ωo : Set Euclid3)) ∧
    lpNorm (TauCeti.W1p.value (U : TauCeti.W1p volume Ωo 2)) 6
      (volume.restrict (Ωo : Set Euclid3)) ≤
      ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure Euclid3) 2 : ℝ≥0) : ℝ) *
        lpNorm (TauCeti.W1p.gradient (U : TauCeti.W1p volume Ωo 2)) 2
          (volume.restrict (Ωo : Set Euclid3)) := by
  let μD := volume.restrict (Ωo : Set Euclid3)
  obtain ⟨φ, hφ_tend⟩ := exists_testSeq_tendsto_w1p0 (Ωo := Ωo) U
  have hval_tend : Tendsto (fun n ↦ TauCeti.testFunctionLp (mu := volume) (Omega := Ωo) 2 (φ n))
      atTop (𝓝 (TauCeti.W1p.value (U : TauCeti.W1p volume Ωo 2))) := by
    simpa only [Function.comp_def, TauCeti.W1p.valueL_apply, TauCeti.W1p.value_ofTestFunctionₗ]
      using ((TauCeti.W1p.valueL (mu := volume) (Omega := Ωo) (p := 2)).continuous.tendsto
        (U : TauCeti.W1p volume Ωo 2)).comp hφ_tend
  have hgrad_tend : Tendsto
      (fun n ↦ TauCeti.gradientTestFunctionLp (mu := volume) (Omega := Ωo) 2 (φ n))
      atTop (𝓝 (TauCeti.W1p.gradient (U : TauCeti.W1p volume Ωo 2))) := by
    simpa only [Function.comp_def, TauCeti.W1p.gradientL_apply,
        TauCeti.W1p.gradient_ofTestFunctionₗ] using
      ((TauCeti.W1p.gradientL (mu := volume) (Omega := Ωo) (p := 2)).continuous.tendsto
        (U : TauCeti.W1p volume Ωo 2)).comp hφ_tend
  have huD_mem : TauCeti.W1p.gradient (U : TauCeti.W1p volume Ωo 2) ∈
      (TauCeti.d1p0Submodule volume Ωo 2 : Set _) := by
    rw [TauCeti.coe_d1p0Submodule]
    exact isClosed_closure.mem_of_tendsto hgrad_tend
      (Eventually.of_forall fun n ↦ subset_closure ⟨φ n, rfl⟩)
  let uD : TauCeti.D1p0 volume Ωo 2 := ⟨TauCeti.W1p.gradient (U : TauCeti.W1p volume Ωo 2), huD_mem⟩
  have huD_tend : Tendsto (fun n ↦ TauCeti.D1p0.ofTestFunctionₗ volume Ωo 2 (φ n))
      atTop (𝓝 uD) := by
    apply tendsto_subtype_rng.mpr
    simpa only [TauCeti.D1p0.coe_ofTestFunctionₗ] using hgrad_tend
  have hemb_tend6 : Tendsto (fun n ↦ TauCeti.testFunctionLp (mu := volume) (Omega := Ωo) 6 (φ n))
      atTop (𝓝 (TauCeti.D1p0.sobolevEmbeddingL (mu := volume) (Omega := Ωo) (p := 2) (pstar := 6)
        hexp_two_six_euclid3 uD)) := by
    have h1 := ((TauCeti.D1p0.sobolevEmbeddingL (mu := volume) (Omega := Ωo) (p := 2) (pstar := 6)
      hexp_two_six_euclid3).continuous.tendsto uD).comp huD_tend
    exact h1.congr fun n ↦
      TauCeti.D1p0.sobolevEmbeddingL_ofTestFunctionₗ (by norm_num : (6 : ℝ≥0∞) ≠ ⊤)
        hexp_two_six_euclid3 (φ n)
  let emb := TauCeti.D1p0.sobolevEmbeddingL (mu := volume) (Omega := Ωo) (p := 2) (pstar := 6)
    hexp_two_six_euclid3 uD
  have hfin_D : μD Set.univ < ⊤ := by
    simpa [μD, Measure.restrict_apply_univ] using hbdd.measure_lt_top
  have hemb_tend2 : Tendsto
      (fun n ↦ eLpNorm ((φ n : Euclid3 → ℝ) - (emb : Euclid3 → ℝ)) 2 μD) atTop (𝓝 0) := by
    have ht6 : Tendsto (fun n ↦ eLpNorm ((φ n : Euclid3 → ℝ) - (emb : Euclid3 → ℝ)) 6 μD)
        atTop (𝓝 0) := by
      refine (tendsto_eLpNorm_sub_zero_of_tendsto_Lp hemb_tend6).congr fun n ↦ eLpNorm_congr_ae ?_
      filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := Ωo) 6 (φ n)] with
        x hx
      simp [hx, emb]
    have hle : ∀ n, eLpNorm ((φ n : Euclid3 → ℝ) - (emb : Euclid3 → ℝ)) 2 μD ≤
        eLpNorm ((φ n : Euclid3 → ℝ) - (emb : Euclid3 → ℝ)) 6 μD *
          (μD Set.univ) ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) := fun n ↦
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (2 : ℝ≥0∞) ≤ 6)
        ((φ n).contDiff.continuous.aestronglyMeasurable.sub (Lp.memLp emb).aestronglyMeasurable)
    have hrpow_ne : (μD Set.univ) ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin_D.ne
    have hlim : Tendsto (fun n ↦ eLpNorm ((φ n : Euclid3 → ℝ) - (emb : Euclid3 → ℝ)) 6 μD *
        (μD Set.univ) ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const ht6 (Or.inr hrpow_ne)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) hle
  have hval_tend2 : Tendsto
      (fun n ↦ eLpNorm ((φ n : Euclid3 → ℝ) -
        (TauCeti.W1p.value (U : TauCeti.W1p volume Ωo 2) : Euclid3 → ℝ)) 2 μD) atTop (𝓝 0) := by
    refine (tendsto_eLpNorm_sub_zero_of_tendsto_Lp hval_tend).congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := Ωo) 2 (φ n)] with x hx
    simp [hx]
  have hae : (TauCeti.W1p.value (U : TauCeti.W1p volume Ωo 2) : Euclid3 → ℝ) =ᵐ[μD]
      (emb : Euclid3 → ℝ) :=
    ae_eq_of_tendsto_eLpNorm_sub_zero hval_tend2 hemb_tend2
  have hnorm_le := TauCeti.D1p0.norm_sobolevEmbeddingL_le (mu := volume) (Omega := Ωo)
    (p := 2) (pstar := 6) (by norm_num) hexp_two_six_euclid3 uD
  have h2real : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2real] at hnorm_le
  refine ⟨(Lp.memLp emb).ae_eq hae.symm, ?_⟩
  rw [lpNorm, eLpNorm_congr_ae hae, ← Lp.norm_def, lpNorm, ← Lp.norm_def]
  exact hnorm_le

/-- Scalar domain-uniform $L^6$ Sobolev embedding for any `U : TauCeti.W1p0 volume ⟨D, hD⟩ 2` on a
bounded open set $D \subset \mathbb{R}^3$. -/
theorem memLp_six_and_lpNorm_le_of_w1p0 {D : Set Euclid3} (hD : IsOpen D)
    (hbdd : Bornology.IsBounded D) (U : TauCeti.W1p0 volume ⟨D, hD⟩ 2) :
    MemLp (TauCeti.W1p.value (U : TauCeti.W1p volume ⟨D, hD⟩ 2)) 6 (volume.restrict D) ∧
    lpNorm (TauCeti.W1p.value (U : TauCeti.W1p volume ⟨D, hD⟩ 2)) 6 (volume.restrict D) ≤
      ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure Euclid3) 2 : ℝ≥0) : ℝ) *
        lpNorm (TauCeti.W1p.gradient (U : TauCeti.W1p volume ⟨D, hD⟩ 2)) 2 (volume.restrict D) :=
  memLp_six_and_lpNorm_le_of_w1p0_aux (Ωo := ⟨D, hD⟩) hbdd U

private lemma norm_vec3C_le_sum6 (w : Vec3C) :
    ‖w‖ ≤ ∑ j : Fin 3, (‖(w j).re‖ + ‖(w j).im‖) := by
  have hsq : ‖w‖ ^ 2 ≤ (∑ j : Fin 3, (‖(w j).re‖ + ‖(w j).im‖)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun j : Fin 3 ↦ ‖(w j).re‖ + ‖(w j).im‖)
        (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)))
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg (w j).re, abs_nonneg (w j).im, sq_abs (w j).re, sq_abs (w j).im]
  exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦
    add_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

private lemma norm_mat3C_proj_le (L : ℂ →L[ℝ] ℝ) (hL : ∀ z : ℂ, |L z| ≤ ‖z‖)
    (A : Mat3C) (j : Fin 3) :
    ‖(WithLp.toLp 2 fun k : Fin 3 ↦ L (A (j, k)) : Euclid3)‖ ≤ ‖A‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
    (Finset.single_le_sum (f := fun i : Fin 3 ↦ ∑ k : Fin 3, ‖A (i, k)‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
  simpa [Real.norm_eq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (hL (A (j, k)))

/-- **Domain-uniform $L^6$ Sobolev embedding**: on any bounded open set $D \subset \mathbb{R}^3$,
every zero-Dirichlet-trace pair `(w, Dw)` with `HasZeroDirichletTraceOn D 2 w Dw` satisfies
`MemLp w (ENNReal.ofReal 6) (volume.restrict D)` and
`lpNorm w (ENNReal.ofReal 6) (volume.restrict D) ≤ uniformSobolevConst * lpNorm Dw 2 _`. -/
theorem memLp_six_and_lpNorm_le_of_hasZeroDirichletTraceOn {D : Set Euclid3} (hD : IsOpen D)
    (hbdd : Bornology.IsBounded D) {w : Euclid3 → Vec3C} {Dw : Euclid3 → Mat3C}
    (htr : HasZeroDirichletTraceOn D 2 w Dw) (hDw : MemLp Dw 2 (volume.restrict D)) :
    MemLp w (ENNReal.ofReal 6) (volume.restrict D) ∧
    lpNorm w (ENNReal.ofReal 6) (volume.restrict D) ≤
      uniformSobolevConst * lpNorm Dw 2 (volume.restrict D) := by
  set μD := volume.restrict D
  have h6eq : ENNReal.ofReal 6 = (6 : ℝ≥0∞) := by norm_num
  rw [h6eq]
  obtain ⟨uRe, uIm, hu⟩ := exists_w1p0_of_hasZeroDirichletTraceOn hD hbdd htr
  set C₀ : ℝ := ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure Euclid3) 2 : ℝ≥0) : ℝ)
  have hC₁_ge : C₀ ≤ max C₀ 0 + 1 := by linarith [le_max_left C₀ 0]
  have hC₁_pos : 0 < max C₀ 0 + 1 := by positivity
  have hone : ∀ (U : TauCeti.W1p0 volume ⟨D, hD⟩ 2) (f : Euclid3 → ℝ) (g : Euclid3 → Euclid3),
      TauCeti.W1p.value (U : TauCeti.W1p volume ⟨D, hD⟩ 2) =ᵐ[μD] f →
      TauCeti.W1p.gradient (U : TauCeti.W1p volume ⟨D, hD⟩ 2) =ᵐ[μD] g →
      (∀ x, ‖g x‖ ≤ ‖Dw x‖) →
      MemLp f 6 μD ∧ lpNorm f 6 μD ≤ (max C₀ 0 + 1) * lpNorm Dw 2 μD := by
    intro U f g hf hg hgle
    obtain ⟨hmem, hle⟩ := memLp_six_and_lpNorm_le_of_w1p0 hD hbdd U
    refine ⟨hmem.ae_eq hf, ?_⟩
    rw [lpNorm, eLpNorm_congr_ae hf.symm]
    have hg_meas : AEStronglyMeasurable g μD :=
      (Lp.memLp
        (TauCeti.W1p.gradient (U : TauCeti.W1p volume ⟨D, hD⟩ 2))).aestronglyMeasurable.congr hg
    have hg_le : lpNorm (TauCeti.W1p.gradient (U : TauCeti.W1p volume ⟨D, hD⟩ 2)) 2 μD ≤
        lpNorm Dw 2 μD := by
      rw [lpNorm, lpNorm, eLpNorm_congr_ae hg]
      exact ENNReal.toReal_mono hDw.eLpNorm_ne_top (eLpNorm_mono hg_meas hgle)
    calc lpNorm (TauCeti.W1p.value (U : TauCeti.W1p volume ⟨D, hD⟩ 2)) 6 μD
        ≤ C₀ * lpNorm (TauCeti.W1p.gradient (U : TauCeti.W1p volume ⟨D, hD⟩ 2)) 2 μD := hle
      _ ≤ (max C₀ 0 + 1) *
            lpNorm (TauCeti.W1p.gradient (U : TauCeti.W1p volume ⟨D, hD⟩ 2)) 2 μD :=
          mul_le_mul_of_nonneg_right hC₁_ge lpNorm_nonneg
      _ ≤ (max C₀ 0 + 1) * lpNorm Dw 2 μD := mul_le_mul_of_nonneg_left hg_le hC₁_pos.le
  have hre : ∀ j : Fin 3, MemLp (fun x ↦ (w x j).re) 6 μD ∧
      lpNorm (fun x ↦ (w x j).re) 6 μD ≤ (max C₀ 0 + 1) * lpNorm Dw 2 μD := fun j ↦
    hone (uRe j) _ _ (hu j).1 (hu j).2.2.1 fun x ↦
      norm_mat3C_proj_le Complex.reCLM Complex.abs_re_le_norm (Dw x) j
  have him : ∀ j : Fin 3, MemLp (fun x ↦ (w x j).im) 6 μD ∧
      lpNorm (fun x ↦ (w x j).im) 6 μD ≤ (max C₀ 0 + 1) * lpNorm Dw 2 μD := fun j ↦
    hone (uIm j) _ _ (hu j).2.1 (hu j).2.2.2 fun x ↦
      norm_mat3C_proj_le Complex.imCLM Complex.abs_im_le_norm (Dw x) j
  have hw_mem6 : MemLp w 6 μD := by
    have hsum : w = fun x ↦ ∑ j : Fin 3,
        (((w x j).re : ℂ) + Complex.I * ((w x j).im : ℂ)) • EuclideanSpace.single j (1 : ℂ) := by
      ext x i
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · apply Complex.ext <;> simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum]
    refine memLp_finsetSum Finset.univ fun j _ ↦ ?_
    have hre' := (hre j).1.continuousLinearMap_comp Complex.ofRealCLM
    have him' := ((him j).1.continuousLinearMap_comp Complex.ofRealCLM).const_smul Complex.I
    exact (hre'.add him').continuousLinearMap_comp
      ((ContinuousLinearMap.toSpanSingleton ℂ
        (EuclideanSpace.single j (1 : ℂ))).restrictScalars ℝ)
  refine ⟨hw_mem6, ?_⟩
  calc lpNorm w 6 μD
      ≤ ∑ j : Fin 3, (lpNorm (fun x ↦ (w x j).re) 6 μD + lpNorm (fun x ↦ (w x j).im) 6 μD) :=
        lpNorm_le_sum6 (by norm_num) w (fun j x ↦ (w x j).re) (fun j x ↦ (w x j).im)
          hw_mem6.aestronglyMeasurable
          (fun j ↦ (hre j).1) (fun j ↦ (him j).1) (fun x ↦ norm_vec3C_le_sum6 (w x))
    _ ≤ ∑ _j : Fin 3, ((max C₀ 0 + 1) * lpNorm Dw 2 μD + (max C₀ 0 + 1) * lpNorm Dw 2 μD) :=
        Finset.sum_le_sum fun j _ ↦ add_le_add (hre j).2 (him j).2
    _ = uniformSobolevConst * lpNorm Dw 2 μD := by
        unfold uniformSobolevConst
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C₀]
        ring

/-- Poincaré inequality on any bounded open set $D \subseteq B(0, R)$ for zero-Dirichlet-trace
vector fields `(w, Dw)` in $H_0^1(D; \mathbb{C}^3)$. -/
theorem lpNorm_le_mul_lpNorm_grad_of_hasZeroDirichletTraceOn {D : Set Euclid3} {R : ℝ}
    (hD : IsOpen D) (hR : 0 < R) (hDR : D ⊆ ball 0 R)
    {w : Euclid3 → Vec3C} {Dw : Euclid3 → Mat3C}
    (htr : HasZeroDirichletTraceOn D 2 w Dw) (hDw : MemLp Dw 2 (volume.restrict D)) :
    lpNorm w 2 (volume.restrict D) ≤ 12 * R * lpNorm Dw 2 (volume.restrict D) := by
  set μD := volume.restrict D
  have hbdd : Bornology.IsBounded D := isBounded_ball.subset hDR
  obtain ⟨hw_mem, _, _, _, _⟩ :=
    exists_smoothCompact_approx_of_hasZeroDirichletTraceOn hD hR hDR htr
  obtain ⟨uRe, uIm, hu⟩ := exists_w1p0_of_hasZeroDirichletTraceOn hD hbdd htr
  have hone : ∀ (U : TauCeti.W1p0 volume ⟨D, hD⟩ 2) (f : Euclid3 → ℝ) (g : Euclid3 → Euclid3),
      TauCeti.W1p.value (U : TauCeti.W1p volume ⟨D, hD⟩ 2) =ᵐ[μD] f →
      TauCeti.W1p.gradient (U : TauCeti.W1p volume ⟨D, hD⟩ 2) =ᵐ[μD] g →
      (∀ x, ‖g x‖ ≤ ‖Dw x‖) →
      MemLp f 2 μD ∧ lpNorm f 2 μD ≤ 2 * R * lpNorm Dw 2 μD := by
    intro U f g hf hg hgle
    have hpoinc := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball
      (Omega := (⟨D, hD⟩ : Opens Euclid3)) (p := 2) hDR U.2
    have hf_mem : MemLp f 2 μD :=
      (Lp.memLp (TauCeti.W1p.value (U : TauCeti.W1p volume ⟨D, hD⟩ 2))).ae_eq hf
    have hg_meas : AEStronglyMeasurable g μD :=
      (Lp.memLp
        (TauCeti.W1p.gradient (U : TauCeti.W1p volume ⟨D, hD⟩ 2))).aestronglyMeasurable.congr hg
    refine ⟨hf_mem, ?_⟩
    have hv_eq : lpNorm f 2 μD = ‖TauCeti.W1p.value (U : TauCeti.W1p volume ⟨D, hD⟩ 2)‖ := by
      rw [Lp.norm_def, lpNorm]
      change (eLpNorm f 2 μD).toReal = (eLpNorm _ 2 μD).toReal
      rw [eLpNorm_congr_ae hf.symm]
    have hg_le : ‖TauCeti.W1p.gradient (U : TauCeti.W1p volume ⟨D, hD⟩ 2)‖ ≤ lpNorm Dw 2 μD := by
      rw [Lp.norm_def, lpNorm]
      change (eLpNorm _ 2 μD).toReal ≤ (eLpNorm Dw 2 μD).toReal
      rw [eLpNorm_congr_ae hg]
      exact ENNReal.toReal_mono hDw.eLpNorm_ne_top (eLpNorm_mono hg_meas hgle)
    rw [hv_eq]
    exact hpoinc.trans (mul_le_mul_of_nonneg_left hg_le (by positivity))
  have hre : ∀ j : Fin 3, MemLp (fun x ↦ (w x j).re) 2 μD ∧
      lpNorm (fun x ↦ (w x j).re) 2 μD ≤ 2 * R * lpNorm Dw 2 μD := fun j ↦
    hone (uRe j) _ _ (hu j).1 (hu j).2.2.1 fun x ↦
      norm_mat3C_proj_le Complex.reCLM Complex.abs_re_le_norm (Dw x) j
  have him : ∀ j : Fin 3, MemLp (fun x ↦ (w x j).im) 2 μD ∧
      lpNorm (fun x ↦ (w x j).im) 2 μD ≤ 2 * R * lpNorm Dw 2 μD := fun j ↦
    hone (uIm j) _ _ (hu j).2.1 (hu j).2.2.2 fun x ↦
      norm_mat3C_proj_le Complex.imCLM Complex.abs_im_le_norm (Dw x) j
  calc lpNorm w 2 μD
      ≤ ∑ j : Fin 3, (lpNorm (fun x ↦ (w x j).re) 2 μD + lpNorm (fun x ↦ (w x j).im) 2 μD) :=
        lpNorm_le_sum6 one_le_two w (fun j x ↦ (w x j).re) (fun j x ↦ (w x j).im)
          hw_mem.aestronglyMeasurable
          (fun j ↦ (hre j).1) (fun j ↦ (him j).1) (fun x ↦ norm_vec3C_le_sum6 (w x))
    _ ≤ ∑ _j : Fin 3, (2 * R * lpNorm Dw 2 μD + 2 * R * lpNorm Dw 2 μD) :=
        Finset.sum_le_sum fun j _ ↦ add_le_add (hre j).2 (him j).2
    _ = 12 * R * lpNorm Dw 2 μD := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end UniformSobolevEmbedding

end TauCeti.PDE
