module

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Analysis.ODE.Wronskian

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.ODE.Gronwall

/-!
# Uniform Exponential Decay for Uniformly Hurwitz Matrix Families and Fast Propagators

This module proves uniform-in-parameter operator-norm exponential decay for autonomous exponentials
of uniformly Hurwitz-stable matrices and for singularly perturbed (fast-timescale) two-parameter
linear propagators $\Phi_{D / \varepsilon}(t, s)$ of bounded Lipschitz uniformly Hurwitz matrix
families $D : \mathbb{R} \to M_\iota(\mathbb{R})$ (Coppel, *Dichotomies in Stability Theory*,
Chapter 6; Kokotović, Khalil, and O'Reilly, *Singular Perturbation Methods in Control: Analysis
and Design*, SIAM, 1999, Chapter 5):

1. **Continuous integral Grönwall inequality (`ODE.le_mul_exp_of_le_add_intervalIntegral`)**:
   any function $\varphi$ continuous on $[s, u]$ obeying
   $\varphi(t) \le a + b \int_s^t \varphi(\tau)\,d\tau$ ($b \ge 0$) satisfies
   $\varphi(t) \le a e^{b(t - s)}$.
2. **Compactness-based uniform exponential decay
   (`ODE.exists_uniform_exp_decay_of_uniformHurwitz`)**:
   for fixed spectral gap $c_1 > 0$ and entrywise bound $M_0 \ge 0$, there exists a uniform constant
   $K_1 \ge 1$ such that every matrix $Q$ with $|Q_{ij}| \le M_0$ and $\mathrm{Re}\,z \le -c_1$ for
   all characteristic roots $z$ obeys
   $\|\exp(r \, Q_{\mathrm{clm}})\| \le K_1 e^{-(c_1 / 2) r}$ for all $r \ge 0$.
3. **Frozen-coefficient fast-propagator decay (`ODE.exists_uniform_fast_propagator_decay`)**:
   if $D$ is continuous, bounded in $\ell^2$ operator norm, globally Lipschitz, and uniformly
   Hurwitz with gap $c_1 > 0$, then for sufficiently small $\varepsilon > 0$ the two-parameter
   propagator $\Phi_{\varepsilon^{-1} D}(t, s)$ satisfies
   $\|\Phi_{\varepsilon^{-1} D}(t, s)\| \le K_1 e^{-(\alpha_1 / \varepsilon)(t - s)}$ for $t \ge s$.
4. **Half-line clamped fast-propagator decay (`ODE.exists_uniform_fast_propagator_decay_on_Ici`)**:
   specialization to bounded Lipschitz uniformly Hurwitz families on $[t_0, \infty)$ extended
   constantly by $r \mapsto D(\max r\, t_0)$, plus a concrete $2 \times 2$ time-varying witness
   (`ODE.exists_fast_propagator_decay_diag_fin_two`).

## Main declarations

* `ODE.le_mul_exp_of_le_add_intervalIntegral`
* `ODE.exists_uniform_exp_decay_of_uniformHurwitz`
* `ODE.exists_uniform_fast_propagator_decay`
* `ODE.exists_uniform_fast_propagator_decay_on_Ici`
* `ODE.exists_fast_propagator_decay_diag_fin_two`
-/

public section

open Filter MeasureTheory NormedSpace Polynomial Set Topology
open scoped Matrix

namespace ODE

section IntegralGronwall

/-- **Continuous integral Grönwall inequality on a closed interval `[s, u]`.** If `φ` is continuous
on `Icc s u`, `0 ≤ b`, and `φ t ≤ a + b * ∫ τ in s..t, φ τ` holds for all `t ∈ Icc s u`, then
`φ t ≤ a * Real.exp (b * (t - s))` for all `t ∈ Icc s u`. -/
theorem le_mul_exp_of_le_add_intervalIntegral {φ : ℝ → ℝ} {s u a b : ℝ}
    (hsu : s ≤ u) (hcont : ContinuousOn φ (Icc s u)) (hb : 0 ≤ b)
    (hle : ∀ t ∈ Icc s u, φ t ≤ a + b * ∫ τ in s..t, φ τ)
    {t : ℝ} (ht : t ∈ Icc s u) :
    φ t ≤ a * Real.exp (b * (t - s)) := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · have h1 := hle t ht
    simpa only [zero_mul, add_zero, Real.exp_zero, mul_one] using h1
  rcases eq_or_lt_of_le hsu with rfl | hsu_lt
  · have hts : t = s := le_antisymm ht.2 ht.1
    subst hts
    have h1 := hle t ht
    simpa only [intervalIntegral.integral_same, mul_zero, add_zero, sub_self, Real.exp_zero,
      mul_one] using h1
  let W : ℝ → ℝ := fun τ ↦ ∫ r in s..τ, φ r
  let G : ℝ → ℝ := fun τ ↦ Real.exp (-b * (τ - s)) * (a + b * W τ)
  have hφ_int : IntegrableOn φ (Icc s u) volume := hcont.integrableOn_Icc
  have hW_cont : ContinuousOn W (Icc s u) := by
    have h1 : ContinuousOn W (Set.uIcc s u) :=
      intervalIntegral.continuousOn_primitive_interval (by rwa [Set.uIcc_of_le hsu_lt.le])
    rwa [Set.uIcc_of_le hsu_lt.le] at h1
  have hG_cont : ContinuousOn G (Icc s u) := by
    have hexp : ContinuousOn (fun τ : ℝ ↦ Real.exp (-b * (τ - s))) (Icc s u) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    exact hexp.mul (continuousOn_const.add (continuousOn_const.mul hW_cont))
  have hG_deriv : ∀ τ ∈ interior (Icc s u),
      HasDerivWithinAt G (b * Real.exp (-b * (τ - s)) * (φ τ - (a + b * W τ)))
        (interior (Icc s u)) τ := by
    intro τ hτ
    rw [interior_Icc] at hτ
    have hW_int : IntervalIntegrable φ volume s τ := by
      refine (hφ_int.mono_set ?_).intervalIntegrable
      rw [Set.uIcc_of_le hτ.1.le]
      exact Set.Icc_subset_Icc_right hτ.2.le
    have hτ_nhds : Icc s u ∈ 𝓝 τ := Icc_mem_nhds hτ.1 hτ.2
    have hφ_at : ContinuousAt φ τ := hcont.continuousAt hτ_nhds
    have hφ_meas : StronglyMeasurableAtFilter φ (𝓝 τ) volume :=
      (hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ hτ
    have hW_deriv : HasDerivAt W (φ τ) τ :=
      intervalIntegral.integral_hasDerivAt_right hW_int hφ_meas hφ_at
    have hexp_deriv : HasDerivAt (fun r : ℝ ↦ Real.exp (-b * (r - s)))
        (-b * Real.exp (-b * (τ - s))) τ := by
      have hlin : HasDerivAt (fun r : ℝ ↦ -b * (r - s)) (-b) τ := by
        simpa using ((hasDerivAt_id τ).sub_const s).const_mul (-b)
      have hcomp := (Real.hasDerivAt_exp (-b * (τ - s))).scomp τ hlin
      refine hcomp.congr_deriv ?_
      ring
    have hfac_deriv : HasDerivAt (fun r : ℝ ↦ a + b * W r) (b * φ τ) τ :=
      (hW_deriv.const_mul b).const_add a
    refine (hexp_deriv.mul hfac_deriv).hasDerivWithinAt.congr_deriv ?_
    ring
  have hG_nonpos : ∀ τ ∈ interior (Icc s u),
      b * Real.exp (-b * (τ - s)) * (φ τ - (a + b * W τ)) ≤ 0 := by
    intro τ hτ
    rw [interior_Icc] at hτ
    have hdiff : φ τ - (a + b * W τ) ≤ 0 := sub_nonpos.mpr (hle τ (Ioo_subset_Icc_self hτ))
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb_pos.le (Real.exp_pos _).le) hdiff
  have hG_anti : AntitoneOn G (Icc s u) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s u) hG_cont hG_deriv hG_nonpos
  have hGt_le : G t ≤ G s := hG_anti ⟨le_rfl, hsu⟩ ht ht.1
  have hGs : G s = a := by
    simp [G, W]
  rw [hGs] at hGt_le
  have hprod : a + b * W t ≤ a * Real.exp (b * (t - s)) := by
    have hpos : 0 < Real.exp (b * (t - s)) := Real.exp_pos _
    have h1 := mul_le_mul_of_nonneg_left hGt_le hpos.le
    have hexp_id : Real.exp (b * (t - s)) * Real.exp (-b * (t - s)) = 1 := by
      rw [← Real.exp_add, show b * (t - s) + -b * (t - s) = 0 by ring, Real.exp_zero]
    calc a + b * W t
        = Real.exp (b * (t - s)) * G t := by
            dsimp [G]
            rw [← mul_assoc, hexp_id, one_mul]
      _ ≤ Real.exp (b * (t - s)) * a := h1
      _ = a * Real.exp (b * (t - s)) := mul_comm _ _
  exact (hle t ht).trans hprod

end IntegralGronwall

section UniformExpDecay

private lemma continuous_det_scalar_sub_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ℂ) :
    Continuous (fun Q : Matrix ι ι ℝ ↦ ‖(Matrix.scalar ι z - Q.map (algebraMap ℝ ℂ)).det‖) := by
  have hmat : Continuous (fun Q : Matrix ι ι ℝ ↦ Matrix.scalar ι z - Q.map (algebraMap ℝ ℂ)) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hq : Continuous (fun Q : Matrix ι ι ℝ ↦ Q i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact continuous_const.sub (Complex.continuous_ofReal.comp hq)
  exact (Continuous.matrix_det hmat).norm

private lemma norm_multiset_prod_complex (m : Multiset ℂ) :
    ‖m.prod‖ = (m.map norm).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma charpoly_re_le_iff_det_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c₁ : ℝ} (Q : Matrix ι ι ℝ) :
    (∀ z : ℂ, aeval z Q.charpoly = 0 → z.re ≤ -c₁) ↔
      ∀ z : ℂ, -c₁ < z.re →
        (z.re + c₁) ^ Fintype.card ι ≤ ‖(Matrix.scalar ι z - Q.map (algebraMap ℝ ℂ)).det‖ := by
  let P : ℂ[X] := (Q.map (algebraMap ℝ ℂ)).charpoly
  have hP_monic : P.Monic := Matrix.charpoly_monic _
  have hP_splits : P.Splits := IsAlgClosed.splits P
  have hP_card : P.roots.card = Fintype.card ι := by
    rw [hP_splits.natDegree_eq_card_roots.symm]
    exact Matrix.charpoly_natDegree_eq_dim _
  have hP_eval (z : ℂ) : P.eval z = (Matrix.scalar ι z - Q.map (algebraMap ℝ ℂ)).det :=
    Matrix.eval_charpoly _ z
  have haeval_iff (z : ℂ) : aeval z Q.charpoly = 0 ↔ P.eval z = 0 := by
    dsimp only [P]
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  constructor
  · intro hgap z hz
    have hP_eq : P.eval z = (P.roots.map (z - ·)).prod :=
      hP_splits.eval_eq_prod_roots_of_monic hP_monic z
    rw [← hP_eval z, hP_eq, norm_multiset_prod_complex]
    have hterm : ∀ w ∈ P.roots, z.re + c₁ ≤ ‖z - w‖ := fun w hw ↦ by
      have hw_eval : P.eval w = 0 := Polynomial.isRoot_of_mem_roots hw
      have hw_re : w.re ≤ -c₁ := hgap w ((haeval_iff w).2 hw_eval)
      have hre : z.re + c₁ ≤ (z - w).re := by
        rw [Complex.sub_re]
        linarith
      exact hre.trans (Complex.re_le_norm (z - w))
    have hprod_le : ∀ m : Multiset ℂ, (∀ w ∈ m, z.re + c₁ ≤ ‖z - w‖) →
        (z.re + c₁) ^ m.card ≤ (m.map (fun w ↦ ‖z - w‖)).prod := by
      intro m
      induction m using Multiset.induction_on with
      | empty => simp
      | cons w s ih =>
        intro hmem
        simp only [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
        have hw := hmem w (Multiset.mem_cons_self _ _)
        have hs := ih fun u hu ↦ hmem u (Multiset.mem_cons_of_mem hu)
        have hnn : 0 ≤ z.re + c₁ := by linarith
        exact mul_le_mul hw hs (pow_nonneg hnn _) (norm_nonneg _)
    calc (z.re + c₁) ^ Fintype.card ι
        = (z.re + c₁) ^ P.roots.card := by rw [hP_card]
      _ ≤ (P.roots.map (fun w ↦ ‖z - w‖)).prod := hprod_le P.roots hterm
      _ = ((P.roots.map (z - ·)).map norm).prod := by rw [Multiset.map_map]; rfl
  · intro hdet z hz
    by_contra hlt
    push Not at hlt
    have hz0 : (Matrix.scalar ι z - Q.map (algebraMap ℝ ℂ)).det = 0 := by
      rw [← hP_eval z]
      exact (haeval_iff z).1 hz
    have hle := hdet z hlt
    rw [hz0, norm_zero] at hle
    have hpos : 0 < (z.re + c₁) ^ Fintype.card ι := pow_pos (by linarith) _
    linarith

private lemma charpoly_shift_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (c : ℝ) (w : ℂ) :
    aeval w (Q + c • (1 : Matrix ι ι ℝ)).charpoly = aeval (w - (c : ℂ)) Q.charpoly := by
  rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly]
  rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly]
  congr 1
  ext i j
  have hmapC : ∀ r : ℝ, algebraMap ℝ ℂ r = (r : ℂ) := fun _ ↦ rfl
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.map_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hmapC,
      Complex.ofReal_add]
    ring
  · simp [hij]

private lemma norm_exp_smul_add_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (c r : ℝ) :
    ‖NormedSpace.exp (r • Matrix.toEuclideanCLM (𝕜 := ℝ) (Q + c • (1 : Matrix ι ι ℝ)))‖ =
      Real.exp (c * r) * ‖NormedSpace.exp (r • Matrix.toEuclideanCLM (𝕜 := ℝ) Q)‖ := by
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    .restrictScalars ℚ ℝ _
  let A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) Q
  have hA_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) (Q + c • (1 : Matrix ι ι ℝ)) =
      A + c • (1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) := by
    simp [A, map_add, map_smul, map_one]
  rw [hA_eq, smul_add, smul_smul, mul_comm r c]
  have hcomm : Commute (r • A) ((c * r) • (1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) :=
    ((Commute.one_right A).smul_left r).smul_right (c * r)
  rw [NormedSpace.exp_add_of_commute hcomm, ContinuousLinearMap.mul_def]
  have hexp1 : NormedSpace.exp ((c * r) • (1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) =
      Real.exp (c * r) • (1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    NormedSpace.exp_real_smul_one (c * r)
  rw [hexp1]
  have hcomp :
      (NormedSpace.exp (r • A)).comp
          (Real.exp (c * r) • (1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) =
        Real.exp (c * r) • NormedSpace.exp (r • A) := by
    ext x
    simp
  rw [hcomp, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- **Uniform exponential operator-norm decay for uniformly Hurwitz matrices.**
Given spectral gap `c₁ > 0` and entrywise bound `M₀ ≥ 0`, there exists `K₁ ≥ 1` depending only on
`ι`, `c₁`, and `M₀` such that every real matrix `Q` with `|Q i j| ≤ M₀` and all characteristic
roots satisfying `z.re ≤ -c₁` obeys
`‖NormedSpace.exp (r • Matrix.toEuclideanCLM (𝕜 := ℝ) Q)‖ ≤ K₁ * Real.exp (-(c₁ / 2) * r)` for
all `r ≥ 0`. -/
theorem exists_uniform_exp_decay_of_uniformHurwitz {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c₁ M₀ : ℝ} (hc₁ : 0 < c₁) :
    ∃ K₁ : ℝ, 1 ≤ K₁ ∧ ∀ Q : Matrix ι ι ℝ,
      (∀ i j, |Q i j| ≤ M₀) → (∀ z : ℂ, aeval z Q.charpoly = 0 → z.re ≤ -c₁) →
      ∀ r : ℝ, 0 ≤ r →
        ‖NormedSpace.exp (r • Matrix.toEuclideanCLM (𝕜 := ℝ) Q)‖ ≤
          K₁ * Real.exp (-(c₁ / 2) * r) := by
  by_cases hι : IsEmpty ι
  · refine ⟨1, le_rfl, fun Q _ _ r _ ↦ ?_⟩
    have : Subsingleton (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) := inferInstance
    rw [Subsingleton.elim (NormedSpace.exp (r • Matrix.toEuclideanCLM (𝕜 := ℝ) Q)) 0, norm_zero]
    positivity
  rw [not_isEmpty_iff] at hι
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    .restrictScalars ℚ ℝ _
  let box : Set (Matrix ι ι ℝ) := Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Icc (-M₀) M₀
  have hbox_compact : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  let S : Set (Matrix ι ι ℝ) :=
    {Q | (∀ i j, |Q i j| ≤ M₀) ∧ ∀ z : ℂ, aeval z Q.charpoly = 0 → z.re ≤ -c₁}
  have hS_sub_box : S ⊆ box := fun Q hQ i _ j _ ↦ abs_le.1 (hQ.1 i j)
  have hclosed_bnd : IsClosed {Q : Matrix ι ι ℝ | ∀ i j, |Q i j| ≤ M₀} := by
    have heq : {Q : Matrix ι ι ℝ | ∀ i j, |Q i j| ≤ M₀} =
        ⋂ i : ι, ⋂ j : ι, {Q : Matrix ι ι ℝ | |Q i j| ≤ M₀} := by
      ext Q
      simp
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
    exact isClosed_le ((continuous_apply j).comp (continuous_apply i)).abs continuous_const
  have hclosed_gap :
      IsClosed {Q : Matrix ι ι ℝ | ∀ z : ℂ, aeval z Q.charpoly = 0 → z.re ≤ -c₁} := by
    have heq : {Q : Matrix ι ι ℝ | ∀ z : ℂ, aeval z Q.charpoly = 0 → z.re ≤ -c₁} =
        ⋂ (z : ℂ) (_ : -c₁ < z.re),
          {Q : Matrix ι ι ℝ |
            (z.re + c₁) ^ Fintype.card ι ≤
              ‖(Matrix.scalar ι z - Q.map (algebraMap ℝ ℂ)).det‖} := by
      ext Q
      simp [charpoly_re_le_iff_det_ge Q]
    rw [heq]
    refine isClosed_iInter fun z ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_le continuous_const (continuous_det_scalar_sub_map z)
  have hS_closed : IsClosed S := hclosed_bnd.inter hclosed_gap
  have hS_compact : IsCompact S := hbox_compact.of_isClosed_subset hS_closed hS_sub_box
  by_cases hS_ne : S.Nonempty
  swap
  · refine ⟨1, le_rfl, fun Q hQb hQg _ _ ↦ ?_⟩
    exact False.elim (hS_ne ⟨Q, hQb, hQg⟩)
  have hcont_shift : Continuous (fun Q : Matrix ι ι ℝ ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Q + (c₁ / 2) • (1 : Matrix ι ι ℝ))) :=
    Matrix.continuous_toEuclideanCLM.comp (continuous_id.add continuous_const)
  obtain ⟨M_op, hM_op⟩ :=
    hS_compact.exists_bound_of_continuousOn hcont_shift.continuousOn
  have hM_op_nonneg : 0 ≤ M_op := by
    obtain ⟨Q₀, hQ₀⟩ := hS_ne
    exact (norm_nonneg _).trans (hM_op Q₀ hQ₀)
  have hU_exists : ∀ Q : Matrix ι ι ℝ, Q ∈ S →
      ∃ T : ℝ, 0 < T ∧ ∃ U : Set (Matrix ι ι ℝ), IsOpen U ∧ Q ∈ U ∧
        ∀ R ∈ U,
          ‖NormedSpace.exp (T • Matrix.toEuclideanCLM (𝕜 := ℝ)
            (R + (c₁ / 2) • (1 : Matrix ι ι ℝ)))‖ < 1 / 2 := by
    intro Q hQ
    let Q_shift := Q + (c₁ / 2) • (1 : Matrix ι ι ℝ)
    have hQ_hurwitz : (Matrix.toEuclideanCLM (𝕜 := ℝ) Q_shift).IsHurwitzStable := by
      rw [Matrix.isHurwitzStable_toEuclideanCLM_iff, Matrix.isHurwitzStable_iff]
      intro z hz
      rw [charpoly_shift_eval] at hz
      have hz' : aeval (z - ((c₁ / 2 : ℝ) : ℂ)) Q.charpoly = 0 := by
        simpa [Complex.ofReal_div] using hz
      have hre := hQ.2 (z - ((c₁ / 2 : ℝ) : ℂ)) hz'
      rw [Complex.sub_re, Complex.ofReal_re] at hre
      linarith
    obtain ⟨KQ, αQ, hKQ, hαQ, hdecayQ⟩ := hQ_hurwitz.exists_exp_decay
    let T : ℝ := max 1 ((Real.log (4 * KQ) + 1) / αQ)
    have hT_pos : 0 < T := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hQ_lt :
        ‖NormedSpace.exp (T • Matrix.toEuclideanCLM (𝕜 := ℝ) Q_shift)‖ < 1 / 4 := by
      have h1 := hdecayQ T hT_pos.le
      have hT_ge : (Real.log (4 * KQ) + 1) / αQ ≤ T := le_max_right _ _
      have hlog : Real.log (4 * KQ) < αQ * T := by
        have hmul := (div_le_iff₀ hαQ).1 hT_ge
        linarith
      have hexp_gt : 4 * KQ < Real.exp (αQ * T) := by
        rw [← Real.exp_log (by positivity : 0 < 4 * KQ)]
        exact Real.exp_lt_exp.2 hlog
      have hexp_neg : KQ * Real.exp (-αQ * T) < 1 / 4 := by
        have hpos_exp : 0 < Real.exp (αQ * T) := Real.exp_pos _
        have hinv : Real.exp (-αQ * T) = (Real.exp (αQ * T))⁻¹ := by
          rw [neg_mul, Real.exp_neg]
        rw [hinv, ← div_eq_mul_inv, div_lt_iff₀ hpos_exp]
        linarith
      exact h1.trans_lt hexp_neg
    let φ : Matrix ι ι ℝ → ℝ := fun R ↦
      ‖NormedSpace.exp (T • Matrix.toEuclideanCLM (𝕜 := ℝ)
        (R + (c₁ / 2) • (1 : Matrix ι ι ℝ)))‖
    have hφ_cont : Continuous φ :=
      (NormedSpace.exp_continuous.comp (hcont_shift.const_smul T)).norm
    let U : Set (Matrix ι ι ℝ) := φ ⁻¹' Iio (1 / 2)
    have hU_open : IsOpen U := isOpen_Iio.preimage hφ_cont
    have hQU : Q ∈ U := hQ_lt.trans (by norm_num)
    exact ⟨T, hT_pos, U, hU_open, hQU, fun R hR ↦ hR⟩
  choose T_fn hT_pos U_fn hU_open hQU hU_lt using fun Q : {Q // Q ∈ S} ↦ hU_exists Q.1 Q.2
  have hcover : S ⊆ ⋃ Q : {Q // Q ∈ S}, U_fn Q := fun Q hQ ↦
    Set.mem_iUnion.2 ⟨⟨Q, hQ⟩, hQU ⟨Q, hQ⟩⟩
  obtain ⟨F, hF_cover⟩ := hS_compact.elim_finite_subcover U_fn hU_open hcover
  let T_max : ℝ := 1 + ∑ Q ∈ F, max (T_fn Q) 0
  have hT_max_pos : 0 < T_max := by
    have hsum_nonneg : 0 ≤ ∑ Q ∈ F, max (T_fn Q) 0 :=
      Finset.sum_nonneg fun Q _ ↦ le_max_right _ _
    linarith
  let K₁ : ℝ := max 1 (Real.exp (T_max * M_op))
  refine ⟨K₁, le_max_left _ _, fun R hRb hRg r hr ↦ ?_⟩
  have hR_mem : R ∈ S := ⟨hRb, hRg⟩
  have hR_F := hF_cover hR_mem
  simp only [Set.mem_iUnion, exists_prop] at hR_F
  obtain ⟨Q₀, hQ₀_mem, hRU⟩ := hR_F
  let T : ℝ := T_fn Q₀
  have hT_pos' : 0 < T := hT_pos Q₀
  have hT_le : T ≤ T_max := by
    have hle_sum : max T 0 ≤ ∑ Q ∈ F, max (T_fn Q) 0 :=
      Finset.single_le_sum (fun Q _ ↦ le_max_right (T_fn Q) 0) hQ₀_mem
    have hle_max : T ≤ max T 0 := le_max_left T 0
    linarith
  let A_shift := Matrix.toEuclideanCLM (𝕜 := ℝ) (R + (c₁ / 2) • (1 : Matrix ι ι ℝ))
  have hA_norm : ‖A_shift‖ ≤ M_op := hM_op R hR_mem
  have hstep_norm : ‖NormedSpace.exp (T • A_shift)‖ ≤ 1 / 2 := (hU_lt Q₀ R hRU).le
  let k : ℕ := Nat.floor (r / T)
  let u : ℝ := r - (k : ℝ) * T
  have hu_nonneg : 0 ≤ u := by
    have hfk : (k : ℝ) ≤ r / T := Nat.floor_le (div_nonneg hr hT_pos'.le)
    have hfk' : (k : ℝ) * T ≤ r := (le_div_iff₀ hT_pos').1 hfk
    linarith
  have hu_lt : u < T := by
    have hfk : r / T < (k : ℝ) + 1 := Nat.lt_floor_add_one (r / T)
    have hfk' : r < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT_pos').1 hfk
    linarith
  have hu_le_max : u ≤ T_max := hu_lt.le.trans hT_le
  have hr_eq : r = (k : ℝ) * T + u := by ring
  have hcomm_split : Commute (((k : ℝ) * T) • A_shift) (u • A_shift) :=
    ((Commute.refl A_shift).smul_left _).smul_right _
  have hshift_split :
      NormedSpace.exp (r • A_shift) =
        NormedSpace.exp (((k : ℝ) * T) • A_shift) * NormedSpace.exp (u • A_shift) := by
    rw [hr_eq, add_smul, NormedSpace.exp_add_of_commute hcomm_split]
  have hpow_eq :
      NormedSpace.exp (((k : ℝ) * T) • A_shift) = (NormedSpace.exp (T • A_shift)) ^ k := by
    rw [mul_smul, Nat.cast_smul_eq_nsmul ℝ k (T • A_shift), NormedSpace.exp_nsmul]
  have hpow_norm : ‖NormedSpace.exp (((k : ℝ) * T) • A_shift)‖ ≤ 1 := by
    rw [hpow_eq]
    rcases eq_or_ne k 0 with hk0 | hk
    · rw [hk0, pow_zero]
      exact ContinuousLinearMap.norm_id_le
    · have hle1 : ‖NormedSpace.exp (T • A_shift)‖ ≤ 1 := hstep_norm.trans (by norm_num)
      calc ‖(NormedSpace.exp (T • A_shift)) ^ k‖
          ≤ ‖NormedSpace.exp (T • A_shift)‖ ^ k := norm_pow_le' _ (Nat.pos_of_ne_zero hk)
        _ ≤ (1 : ℝ) ^ k := pow_le_pow_left₀ (norm_nonneg _) hle1 k
        _ = 1 := one_pow k
  have hu_norm : ‖NormedSpace.exp (u • A_shift)‖ ≤ K₁ := by
    have h1 : ‖NormedSpace.exp (u • A_shift)‖ ≤ Real.exp ‖u • A_shift‖ :=
      TauCeti.norm_exp_le_exp_norm ContinuousLinearMap.norm_id_le (u • A_shift)
    have h2 : ‖u • A_shift‖ ≤ T_max * M_op := by
      rw [norm_smul, Real.norm_of_nonneg hu_nonneg]
      exact mul_le_mul hu_le_max hA_norm (norm_nonneg _) hT_max_pos.le
    exact h1.trans ((Real.exp_le_exp.2 h2).trans (le_max_right _ _))
  have hshift_le : ‖NormedSpace.exp (r • A_shift)‖ ≤ K₁ := by
    calc ‖NormedSpace.exp (r • A_shift)‖
        = ‖NormedSpace.exp (((k : ℝ) * T) • A_shift) * NormedSpace.exp (u • A_shift)‖ := by
          rw [hshift_split]
      _ ≤ ‖NormedSpace.exp (((k : ℝ) * T) • A_shift)‖ * ‖NormedSpace.exp (u • A_shift)‖ :=
          norm_mul_le _ _
      _ ≤ 1 * K₁ := mul_le_mul hpow_norm hu_norm (norm_nonneg _) zero_le_one
      _ = K₁ := one_mul _
  rw [norm_exp_smul_add_smul_one] at hshift_le
  have hexp_pos : 0 < Real.exp ((c₁ / 2) * r) := Real.exp_pos _
  have hinv_le :
      ‖NormedSpace.exp (r • Matrix.toEuclideanCLM (𝕜 := ℝ) R)‖ ≤
        K₁ * (Real.exp ((c₁ / 2) * r))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hexp_pos, mul_comm]
    exact hshift_le
  refine hinv_le.trans_eq ?_
  rw [← Real.exp_neg, neg_mul]

end UniformExpDecay

section FastPropagator

private lemma abs_entry_le_norm_toEuclideanCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (i j : ι) :
    |Q i j| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖ := by
  let ej : EuclideanSpace ℝ ι := EuclideanSpace.single j (1 : ℝ)
  have hej_norm : ‖ej‖ = 1 := by
    simp [ej, PiLp.norm_single]
  have hcoord : (Matrix.toEuclideanCLM (𝕜 := ℝ) Q ej).ofLp i = Q i j := by
    rw [Matrix.ofLp_toEuclideanCLM]
    simp [ej, PiLp.ofLp_single, Matrix.mulVec_single]
  calc |Q i j|
      = ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) Q ej).ofLp i‖ := by rw [hcoord, Real.norm_eq_abs]
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q ej‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖ej‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖ := by rw [hej_norm, mul_one]

private lemma short_interval_fast_propagator_decay {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℝ → Matrix ι ι ℝ} {K₁ lam L_D δ ε : ℝ}
    (hD_cont : Continuous fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D r))
    (hK₁ : 1 ≤ K₁) (hlam : 0 < lam) (hLD : 0 ≤ L_D) (hε : 0 < ε)
    (hδ_pos : 0 < δ) (hδ_small : K₁ * L_D * δ ≤ lam / 2)
    (h_unif : ∀ t r : ℝ, 0 ≤ r →
      ‖NormedSpace.exp (r • Matrix.toEuclideanCLM (𝕜 := ℝ) (D t))‖ ≤
        K₁ * Real.exp (-lam * r))
    (hD_lip : ∀ t s : ℝ, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D t - D s)‖ ≤ L_D * |t - s|)
    {u s : ℝ} (hsu : s ≤ u) (huδ : u - s ≤ δ) :
    ‖TauCeti.linearPropagator (fun r ↦ ε⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (D r)) u s‖ ≤
      K₁ * Real.exp (-(lam / (2 * ε)) * (u - s)) := by
  let D_clm : ℝ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D r)
  let A_eps : ℝ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := fun r ↦ ε⁻¹ • D_clm r
  have hA_eps_cont : Continuous A_eps := hD_cont.const_smul ε⁻¹
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let z : ℝ → EuclideanSpace ℝ ι := fun τ ↦ TauCeti.linearPropagator A_eps τ s v
  have hz_cont : Continuous z := by
    have hprod : Continuous (fun τ : ℝ ↦ (τ, s)) := continuous_id.prodMk continuous_const
    exact ((TauCeti.continuous_linearPropagator hA_eps_cont).comp hprod).clm_apply continuous_const
  have hz_deriv : ∀ τ : ℝ, HasDerivAt z (A_eps τ (z τ)) τ :=
    fun τ ↦ TauCeti.hasDerivAt_linearPropagator_apply hA_eps_cont s v τ
  have hz_init : z s = v := by
    simp [z, TauCeti.linearPropagator_self hA_eps_cont s]
  let φ : ℝ → ℝ := fun τ ↦ Real.exp ((lam / ε) * (τ - s)) * ‖z τ‖
  have hφ_cont : ContinuousOn φ (Icc s u) :=
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).mul hz_cont.norm).continuousOn
  have hφ_gronwall :
      ∀ t ∈ Icc s u, φ t ≤ K₁ * ‖v‖ + (K₁ * L_D * δ / ε) * ∫ τ in s..t, φ τ := by
    intro t ht
    have hts : s ≤ t := ht.1
    have htu : t ≤ u := ht.2
    have ht_diff : t - s ≤ δ := by linarith
    let gt : ℝ → EuclideanSpace ℝ ι :=
      fun τ ↦ NormedSpace.exp (((t - τ) / ε) • D_clm t) (z τ)
    have hgt_deriv : ∀ τ : ℝ,
        HasDerivAt gt
          (NormedSpace.exp (((t - τ) / ε) • D_clm t) (ε⁻¹ • (D_clm τ - D_clm t) (z τ))) τ := by
      intro τ
      have hlin : HasDerivAt (fun r : ℝ ↦ (t - r) / ε) (-(ε⁻¹)) τ := by
        simpa [div_eq_mul_inv, neg_div] using ((hasDerivAt_id τ).const_sub t).div_const ε
      have hexp_t := (hasDerivAt_exp_smul_const (D_clm t) ((t - τ) / ε)).scomp τ hlin
      refine (hexp_t.clm_apply (hz_deriv τ)).congr_deriv ?_
      have hcomm_t :
          (NormedSpace.exp (((t - τ) / ε) • D_clm t) * D_clm t) (z τ) =
            NormedSpace.exp (((t - τ) / ε) • D_clm t) (D_clm t (z τ)) := by
        rw [mul_apply_eq_comp]
      change (-(ε⁻¹) • (NormedSpace.exp (((t - τ) / ε) • D_clm t) * D_clm t)) (z τ) +
          NormedSpace.exp (((t - τ) / ε) • D_clm t) (A_eps τ (z τ)) =
        NormedSpace.exp (((t - τ) / ε) • D_clm t) (ε⁻¹ • (D_clm τ - D_clm t) (z τ))
      rw [neg_smul, neg_apply, smul_apply, hcomm_t]
      simp only [A_eps, sub_apply, smul_apply, map_sub, map_smul, smul_sub]
      abel
    have hgt_cont :
        Continuous fun τ ↦
          NormedSpace.exp (((t - τ) / ε) • D_clm t) (ε⁻¹ • (D_clm τ - D_clm t) (z τ)) := by
      let +nondep : NormedAlgebra ℚ (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
        .restrictScalars ℚ ℝ _
      have harg : Continuous fun τ : ℝ ↦ ((t - τ) / ε) • D_clm t :=
        ((continuous_const.sub continuous_id).div_const ε).smul continuous_const
      exact (NormedSpace.exp_continuous.comp harg).clm_apply
        (Continuous.const_smul ((hD_cont.sub continuous_const).clm_apply hz_cont) ε⁻¹)
    have hint_t :
        z t - NormedSpace.exp (((t - s) / ε) • D_clm t) v =
          ∫ τ in s..t,
            NormedSpace.exp (((t - τ) / ε) • D_clm t) (ε⁻¹ • (D_clm τ - D_clm t) (z τ)) := by
      have heq_t := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hgt_deriv τ)
        (hgt_cont.intervalIntegrable s t)).symm
      have hgt_t : gt t = z t := by simp [gt, sub_self]
      have hgt_s : gt s = NormedSpace.exp (((t - s) / ε) • D_clm t) v := by simp [gt, hz_init]
      rwa [hgt_t, hgt_s] at heq_t
    have hz_eq : z t = NormedSpace.exp (((t - s) / ε) • D_clm t) v +
        ∫ τ in s..t,
          NormedSpace.exp (((t - τ) / ε) • D_clm t) (ε⁻¹ • (D_clm τ - D_clm t) (z τ)) :=
      eq_add_of_sub_eq' hint_t
    have hterm1 : ‖NormedSpace.exp (((t - s) / ε) • D_clm t) v‖ ≤
        K₁ * Real.exp (-lam * ((t - s) / ε)) * ‖v‖ := by
      calc ‖NormedSpace.exp (((t - s) / ε) • D_clm t) v‖
          ≤ ‖NormedSpace.exp (((t - s) / ε) • D_clm t)‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K₁ * Real.exp (-lam * ((t - s) / ε))) * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (h_unif t ((t - s) / ε) (div_nonneg (sub_nonneg.mpr hts) hε.le)) (norm_nonneg _)
    have hint_norm_le :
        ‖∫ τ in s..t,
            NormedSpace.exp (((t - τ) / ε) • D_clm t) (ε⁻¹ • (D_clm τ - D_clm t) (z τ))‖ ≤
          ∫ τ in s..t,
            (K₁ * L_D * δ / ε) * Real.exp (-lam * ((t - τ) / ε)) * ‖z τ‖ := by
      have hpoint : ∀ τ ∈ Icc s t,
          ‖NormedSpace.exp (((t - τ) / ε) • D_clm t) (ε⁻¹ • (D_clm τ - D_clm t) (z τ))‖ ≤
            (K₁ * L_D * δ / ε) * Real.exp (-lam * ((t - τ) / ε)) * ‖z τ‖ := by
        intro τ hτ
        have hτs : s ≤ τ := hτ.1
        have hτt : τ ≤ t := hτ.2
        have h_exp : ‖NormedSpace.exp (((t - τ) / ε) • D_clm t)‖ ≤
            K₁ * Real.exp (-lam * ((t - τ) / ε)) :=
          h_unif t ((t - τ) / ε) (div_nonneg (sub_nonneg.mpr hτt) hε.le)
        have h_diff : ‖D_clm τ - D_clm t‖ ≤ L_D * δ := by
          have hsub : D_clm τ - D_clm t = Matrix.toEuclideanCLM (𝕜 := ℝ) (D τ - D t) := by
            simp [D_clm, map_sub]
          rw [hsub]
          have hlip := hD_lip τ t
          have habs : |τ - t| ≤ δ := by
            rw [abs_of_nonpos (sub_nonpos.mpr hτt)]
            linarith
          exact hlip.trans (mul_le_mul_of_nonneg_left habs hLD)
        calc ‖NormedSpace.exp (((t - τ) / ε) • D_clm t) (ε⁻¹ • (D_clm τ - D_clm t) (z τ))‖
            ≤ ‖NormedSpace.exp (((t - τ) / ε) • D_clm t)‖ *
                ‖ε⁻¹ • (D_clm τ - D_clm t) (z τ)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (K₁ * Real.exp (-lam * ((t - τ) / ε))) *
                (ε⁻¹ * (‖D_clm τ - D_clm t‖ * ‖z τ‖)) := by
              refine mul_le_mul h_exp ?_ (norm_nonneg _) (by positivity)
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
              exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
                (inv_nonneg.mpr hε.le)
          _ ≤ (K₁ * Real.exp (-lam * ((t - τ) / ε))) * (ε⁻¹ * ((L_D * δ) * ‖z τ‖)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h_diff (norm_nonneg _)) (inv_nonneg.mpr hε.le)
          _ = (K₁ * L_D * δ / ε) * Real.exp (-lam * ((t - τ) / ε)) * ‖z τ‖ := by
              rw [div_eq_mul_inv]; ring
      have hrhs_cont : Continuous fun τ ↦
          (K₁ * L_D * δ / ε) * Real.exp (-lam * ((t - τ) / ε)) * ‖z τ‖ :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul ((continuous_const.sub continuous_id).div_const ε)))).mul
          hz_cont.norm
      exact (intervalIntegral.norm_integral_le_integral_norm hts).trans
        (intervalIntegral.integral_mono_on hts
          (hgt_cont.norm.intervalIntegrable s t) (hrhs_cont.intervalIntegrable s t) hpoint)
    have hzt_norm : ‖z t‖ ≤ K₁ * Real.exp (-lam * ((t - s) / ε)) * ‖v‖ +
        ∫ τ in s..t, (K₁ * L_D * δ / ε) * Real.exp (-lam * ((t - τ) / ε)) * ‖z τ‖ := by
      calc ‖z t‖
          = ‖NormedSpace.exp (((t - s) / ε) • D_clm t) v +
              ∫ τ in s..t,
                NormedSpace.exp (((t - τ) / ε) • D_clm t) (ε⁻¹ • (D_clm τ - D_clm t) (z τ))‖ := by
            rw [hz_eq]
        _ ≤ ‖NormedSpace.exp (((t - s) / ε) • D_clm t) v‖ +
            ‖∫ τ in s..t,
              NormedSpace.exp (((t - τ) / ε) • D_clm t) (ε⁻¹ • (D_clm τ - D_clm t) (z τ))‖ :=
            norm_add_le _ _
        _ ≤ K₁ * Real.exp (-lam * ((t - s) / ε)) * ‖v‖ +
            ∫ τ in s..t, (K₁ * L_D * δ / ε) * Real.exp (-lam * ((t - τ) / ε)) * ‖z τ‖ :=
            add_le_add hterm1 hint_norm_le
    let E_ts : ℝ := Real.exp ((lam / ε) * (t - s))
    have hE_pos : 0 < E_ts := Real.exp_pos _
    have hmul_le := mul_le_mul_of_nonneg_left hzt_norm hE_pos.le
    rw [mul_add, ← intervalIntegral.integral_const_mul] at hmul_le
    have h1_eq : E_ts * (K₁ * Real.exp (-lam * ((t - s) / ε)) * ‖v‖) = K₁ * ‖v‖ := by
      have hexp_cancel : E_ts * Real.exp (-lam * ((t - s) / ε)) = 1 := by
        dsimp [E_ts]
        rw [← Real.exp_add, show (lam / ε) * (t - s) + -lam * ((t - s) / ε) = 0 by ring,
          Real.exp_zero]
      calc E_ts * (K₁ * Real.exp (-lam * ((t - s) / ε)) * ‖v‖)
          = K₁ * (E_ts * Real.exp (-lam * ((t - s) / ε))) * ‖v‖ := by ring
        _ = K₁ * 1 * ‖v‖ := by rw [hexp_cancel]
        _ = K₁ * ‖v‖ := by ring
    have h2_eq :
        (∫ τ in s..t, E_ts * ((K₁ * L_D * δ / ε) * Real.exp (-lam * ((t - τ) / ε)) * ‖z τ‖)) =
          (K₁ * L_D * δ / ε) * ∫ τ in s..t, φ τ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      have hexp_shift : E_ts * Real.exp (-lam * ((t - τ) / ε)) =
          Real.exp ((lam / ε) * (τ - s)) := by
        dsimp [E_ts]
        rw [← Real.exp_add]
        congr 1
        ring
      calc E_ts * ((K₁ * L_D * δ / ε) * Real.exp (-lam * ((t - τ) / ε)) * ‖z τ‖)
          = (K₁ * L_D * δ / ε) * ((E_ts * Real.exp (-lam * ((t - τ) / ε))) * ‖z τ‖) := by ring
        _ = (K₁ * L_D * δ / ε) * φ τ := by rw [hexp_shift]
    rwa [h1_eq, h2_eq] at hmul_le
  have hgr := le_mul_exp_of_le_add_intervalIntegral hsu hφ_cont (by positivity) hφ_gronwall
    ⟨hsu, le_rfl⟩
  have hrate : (K₁ * L_D * δ / ε) * (u - s) ≤ (lam / (2 * ε)) * (u - s) := by
    have hdiv : K₁ * L_D * δ / ε ≤ lam / (2 * ε) := by
      calc K₁ * L_D * δ / ε ≤ (lam / 2) / ε := div_le_div_of_nonneg_right hδ_small hε.le
        _ = lam / (2 * ε) := div_div lam 2 ε
    exact mul_le_mul_of_nonneg_right hdiv (sub_nonneg.mpr hsu)
  have hexp_ub :
      Real.exp ((lam / ε) * (u - s)) * ‖z u‖ ≤
        (K₁ * ‖v‖) * Real.exp ((lam / (2 * ε)) * (u - s)) :=
    hgr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate) (by positivity))
  have hpos_left : 0 < Real.exp ((lam / ε) * (u - s)) := Real.exp_pos _
  have hzu_le : ‖z u‖ ≤ K₁ * Real.exp (-(lam / (2 * ε)) * (u - s)) * ‖v‖ := by
    have hmul := mul_le_mul_of_nonneg_left hexp_ub (Real.exp_pos (-(lam / ε) * (u - s))).le
    have hcancel_l : Real.exp (-(lam / ε) * (u - s)) * Real.exp ((lam / ε) * (u - s)) = 1 := by
      rw [← Real.exp_add, show -(lam / ε) * (u - s) + (lam / ε) * (u - s) = 0 by ring,
        Real.exp_zero]
    have hcombine_r : Real.exp (-(lam / ε) * (u - s)) * Real.exp ((lam / (2 * ε)) * (u - s)) =
        Real.exp (-(lam / (2 * ε)) * (u - s)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hε.ne']
      ring
    calc ‖z u‖
        = (Real.exp (-(lam / ε) * (u - s)) * Real.exp ((lam / ε) * (u - s))) * ‖z u‖ := by
          rw [hcancel_l, one_mul]
      _ = Real.exp (-(lam / ε) * (u - s)) * (Real.exp ((lam / ε) * (u - s)) * ‖z u‖) := by ring
      _ ≤ Real.exp (-(lam / ε) * (u - s)) *
            ((K₁ * ‖v‖) * Real.exp ((lam / (2 * ε)) * (u - s))) := hmul
      _ = K₁ * (Real.exp (-(lam / ε) * (u - s)) *
            Real.exp ((lam / (2 * ε)) * (u - s))) * ‖v‖ := by ring
      _ = K₁ * Real.exp (-(lam / (2 * ε)) * (u - s)) * ‖v‖ := by rw [hcombine_r]
  simpa only [z, A_eps, D_clm] using hzu_le

/-- **Uniform exponential decay of singularly perturbed fast propagators.**
Let `D : ℝ → Matrix ι ι ℝ` be bounded (`‖toEuclideanCLM (D t)‖ ≤ M_D`), globally Lipschitz
(`‖toEuclideanCLM (D t - D s)‖ ≤ L_D * |t - s|`), continuous in `toEuclideanCLM`, and uniformly
Hurwitz (`z.re ≤ -c₁` for `c₁ > 0`). Then there exist `εStar > 0`, `K₁ ≥ 1`, and `α₁ > 0`
such that for every `0 < ε < εStar` and all `s ≤ t`,
`‖TauCeti.linearPropagator (fun r ↦ ε⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (D r)) t s‖ ≤ K₁ *
Real.exp (-(α₁ / ε) * (t - s))`. -/
theorem exists_uniform_fast_propagator_decay {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℝ → Matrix ι ι ℝ} {M_D L_D c₁ : ℝ}
    (hD_cont : Continuous fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D r))
    (hLD : 0 ≤ L_D) (hc₁ : 0 < c₁)
    (hD_ub : ∀ t : ℝ, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D t)‖ ≤ M_D)
    (hD_lip : ∀ t s : ℝ, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D t - D s)‖ ≤ L_D * |t - s|)
    (hD_gap : ∀ t : ℝ, ∀ z : ℂ, aeval z (D t).charpoly = 0 → z.re ≤ -c₁) :
    ∃ εStar K₁ α₁ : ℝ, 0 < εStar ∧ 1 ≤ K₁ ∧ 0 < α₁ ∧
      ∀ ε : ℝ, 0 < ε → ε < εStar → ∀ s t : ℝ, s ≤ t →
        ‖TauCeti.linearPropagator (fun r ↦ ε⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (D r)) t s‖ ≤
          K₁ * Real.exp (-(α₁ / ε) * (t - s)) := by
  obtain ⟨K₁, hK₁, h_auto⟩ := exists_uniform_exp_decay_of_uniformHurwitz (ι := ι) hc₁
  let lam : ℝ := c₁ / 2
  have hlam : 0 < lam := half_pos hc₁
  let δ : ℝ := lam / (2 * K₁ * (L_D + 1))
  have hδ_pos : 0 < δ := by positivity
  have hδ_small : K₁ * L_D * δ ≤ lam / 2 := by
    have hK₁_ne : K₁ ≠ 0 := by linarith
    have hLD_lt : L_D ≤ L_D + 1 := le_add_of_nonneg_right zero_le_one
    have hpos_den : 0 < L_D + 1 := by linarith
    calc K₁ * L_D * δ
        ≤ K₁ * (L_D + 1) * δ := by gcongr
      _ = lam / 2 := by
          dsimp [δ]
          field_simp [hK₁_ne, hpos_den.ne']
  let α₁ : ℝ := lam / 4
  have hα₁_pos : 0 < α₁ := by positivity
  have hlog_nonneg : 0 ≤ Real.log K₁ := Real.log_nonneg hK₁
  let εStar : ℝ := lam * δ / (4 * (Real.log K₁ + 1))
  have hεStar_pos : 0 < εStar := by positivity
  have h_unif : ∀ t r : ℝ, 0 ≤ r →
      ‖NormedSpace.exp (r • Matrix.toEuclideanCLM (𝕜 := ℝ) (D t))‖ ≤
        K₁ * Real.exp (-lam * r) := by
    intro t r hr
    refine h_auto (D t) (fun i j ↦ ?_) (hD_gap t) r hr
    exact (abs_entry_le_norm_toEuclideanCLM (D t) i j).trans (hD_ub t)
  refine ⟨εStar, K₁, α₁, hεStar_pos, hK₁, hα₁_pos, fun ε hε hε_lt s t hst ↦ ?_⟩
  let A_eps : ℝ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    fun r ↦ ε⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (D r)
  have hA_eps_cont : Continuous A_eps := hD_cont.const_smul ε⁻¹
  have hstep_full :
      K₁ * Real.exp (-(lam / (2 * ε)) * δ) ≤ Real.exp (-(α₁ / ε) * δ) := by
    have hε_le : ε ≤ lam * δ / (4 * (Real.log K₁ + 1)) := hε_lt.le
    have hmul : ε * (4 * (Real.log K₁ + 1)) ≤ lam * δ := (le_div_iff₀ (by positivity)).mp hε_le
    have hlog_le : Real.log K₁ ≤ (lam / (4 * ε)) * δ := by
      have h1 : 4 * ε * Real.log K₁ ≤ lam * δ := by nlinarith
      rw [mul_comm (lam / (4 * ε)) δ, mul_div_assoc', le_div_iff₀ (by positivity)]
      linarith
    have hK₁_le_exp : K₁ ≤ Real.exp ((lam / (4 * ε)) * δ) := by
      rw [← Real.exp_log (by linarith : 0 < K₁)]
      exact Real.exp_le_exp.mpr hlog_le
    have hexp_eq : Real.exp ((lam / (4 * ε)) * δ) * Real.exp (-(lam / (2 * ε)) * δ) =
        Real.exp (-(α₁ / ε) * δ) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [α₁]
      field_simp [hε.ne']
      ring
    calc K₁ * Real.exp (-(lam / (2 * ε)) * δ)
        ≤ Real.exp ((lam / (4 * ε)) * δ) * Real.exp (-(lam / (2 * ε)) * δ) :=
          mul_le_mul_of_nonneg_right hK₁_le_exp (Real.exp_pos _).le
      _ = Real.exp (-(α₁ / ε) * δ) := hexp_eq
  have hgrid : ∀ m : ℕ, ∀ s₀ : ℝ,
      ‖TauCeti.linearPropagator A_eps (s₀ + (m : ℝ) * δ) s₀‖ ≤
        Real.exp (-(α₁ / ε) * ((m : ℝ) * δ)) := by
    intro m s₀
    induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero, mul_zero, Real.exp_zero,
        TauCeti.linearPropagator_self hA_eps_cont s₀]
      exact ContinuousLinearMap.norm_id_le
    | succ m ih =>
      let r_m : ℝ := s₀ + (m : ℝ) * δ
      have hsplit : TauCeti.linearPropagator A_eps (s₀ + ((m + 1 : ℕ) : ℝ) * δ) s₀ =
          TauCeti.linearPropagator A_eps (r_m + δ) r_m *
            TauCeti.linearPropagator A_eps r_m s₀ := by
        have heq : s₀ + ((m + 1 : ℕ) : ℝ) * δ = r_m + δ := by
          dsimp [r_m]
          push_cast
          ring
        rw [heq, TauCeti.linearPropagator_mul_linearPropagator hA_eps_cont]
      have hshort := short_interval_fast_propagator_decay hD_cont hK₁ hlam hLD hε hδ_pos
        hδ_small h_unif hD_lip (u := r_m + δ) (s := r_m) (by linarith) (by linarith)
      have hshort' : ‖TauCeti.linearPropagator A_eps (r_m + δ) r_m‖ ≤
          Real.exp (-(α₁ / ε) * δ) := by
        have hstep1 : ‖TauCeti.linearPropagator A_eps (r_m + δ) r_m‖ ≤
            K₁ * Real.exp (-(lam / (2 * ε)) * δ) := by
          simpa [A_eps, add_sub_cancel_left] using hshort
        exact hstep1.trans hstep_full
      calc ‖TauCeti.linearPropagator A_eps (s₀ + ((m + 1 : ℕ) : ℝ) * δ) s₀‖
          = ‖TauCeti.linearPropagator A_eps (r_m + δ) r_m *
              TauCeti.linearPropagator A_eps r_m s₀‖ := by rw [hsplit]
        _ ≤ ‖TauCeti.linearPropagator A_eps (r_m + δ) r_m‖ *
              ‖TauCeti.linearPropagator A_eps r_m s₀‖ := norm_mul_le _ _
        _ ≤ Real.exp (-(α₁ / ε) * δ) * Real.exp (-(α₁ / ε) * ((m : ℝ) * δ)) :=
            mul_le_mul hshort' ih (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (-(α₁ / ε) * (((m + 1 : ℕ) : ℝ) * δ)) := by
            rw [← Real.exp_add]
            congr 1
            push_cast
            ring
  let k : ℕ := Nat.floor ((t - s) / δ)
  let r : ℝ := s + (k : ℝ) * δ
  have hdiv_nn : 0 ≤ (t - s) / δ := div_nonneg (sub_nonneg.mpr hst) hδ_pos.le
  have hk_le : (k : ℝ) * δ ≤ t - s := (le_div_iff₀ hδ_pos).mp (Nat.floor_le hdiv_nn)
  have hlt_k1 : t - s < ((k : ℝ) + 1) * δ :=
    (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one ((t - s) / δ))
  have hrt : r ≤ t := by dsimp [r]; linarith
  have htr_le : t - r ≤ δ := by dsimp [r]; linarith
  have hrem := short_interval_fast_propagator_decay hD_cont hK₁ hlam hLD hε hδ_pos
    hδ_small h_unif hD_lip hrt htr_le
  have hrem_eps :
      ‖TauCeti.linearPropagator A_eps t r‖ ≤ K₁ * Real.exp (-(lam / (2 * ε)) * (t - r)) :=
    hrem
  have hrem' : ‖TauCeti.linearPropagator A_eps t r‖ ≤ K₁ * Real.exp (-(α₁ / ε) * (t - r)) := by
    refine hrem_eps.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have h1 : α₁ / ε ≤ lam / (2 * ε) := by
      calc α₁ / ε = (lam / 4) / ε := rfl
        _ ≤ (lam / 2) / ε := div_le_div_of_nonneg_right (by linarith) hε.le
        _ = lam / (2 * ε) := div_div lam 2 ε
    nlinarith [sub_nonneg.mpr hrt]
  have hsplit_all : TauCeti.linearPropagator A_eps t s =
      TauCeti.linearPropagator A_eps t r * TauCeti.linearPropagator A_eps r s :=
    (TauCeti.linearPropagator_mul_linearPropagator hA_eps_cont t r s).symm
  calc ‖TauCeti.linearPropagator A_eps t s‖
      = ‖TauCeti.linearPropagator A_eps t r * TauCeti.linearPropagator A_eps r s‖ := by
        rw [hsplit_all]
    _ ≤ ‖TauCeti.linearPropagator A_eps t r‖ * ‖TauCeti.linearPropagator A_eps r s‖ :=
        norm_mul_le _ _
    _ ≤ (K₁ * Real.exp (-(α₁ / ε) * (t - r))) * Real.exp (-(α₁ / ε) * ((k : ℝ) * δ)) :=
        mul_le_mul hrem' (hgrid k s) (norm_nonneg _) (by positivity)
    _ = K₁ * Real.exp (-(α₁ / ε) * (t - s)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        dsimp [r]
        ring

/-- **Half-line clamped fast-propagator exponential decay.**
If `D : ℝ → Matrix ι ι ℝ` is continuous in `toEuclideanCLM` on `Ici t₀`, uniformly bounded (`M_D`),
Lipschitz (`L_D`) on `Ici t₀`, and uniformly Hurwitz (`z.re ≤ -c₁`, `c₁ > 0`) on `Ici t₀`, then
the clamped generator `r ↦ D (max r t₀)` defines a continuous family on `ℝ` whose fast propagator
obeys `‖Φ_{ε⁻¹ D_clamp}(t, s)‖ ≤ K₁ * Real.exp (-(α₁ / ε) * (t - s))` for all `0 < ε < εStar`
and all `s ≤ t`. -/
theorem exists_uniform_fast_propagator_decay_on_Ici {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℝ → Matrix ι ι ℝ} {t₀ M_D L_D c₁ : ℝ}
    (hD_cont : ContinuousOn (fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D r)) (Ici t₀))
    (hLD : 0 ≤ L_D) (hc₁ : 0 < c₁)
    (hD_ub : ∀ t ∈ Ici t₀, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D t)‖ ≤ M_D)
    (hD_lip : ∀ t ∈ Ici t₀, ∀ s ∈ Ici t₀,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D t - D s)‖ ≤ L_D * |t - s|)
    (hD_gap : ∀ t ∈ Ici t₀, ∀ z : ℂ, aeval z (D t).charpoly = 0 → z.re ≤ -c₁) :
    ∃ εStar K₁ α₁ : ℝ, 0 < εStar ∧ 1 ≤ K₁ ∧ 0 < α₁ ∧
      ∀ ε : ℝ, 0 < ε → ε < εStar → ∀ s t : ℝ, s ≤ t →
        ‖TauCeti.linearPropagator
            (fun r ↦ ε⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀))) t s‖ ≤
          K₁ * Real.exp (-(α₁ / ε) * (t - s)) := by
  let D_clamp : ℝ → Matrix ι ι ℝ := fun r ↦ D (max r t₀)
  have hclamp_cont : Continuous fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D_clamp r) :=
    hD_cont.comp_continuous (continuous_id.max continuous_const) fun r ↦ le_max_right r t₀
  have hclamp_ub : ∀ t : ℝ, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D_clamp t)‖ ≤ M_D := fun t ↦
    hD_ub (max t t₀) (le_max_right t t₀)
  have hclamp_lip : ∀ t s : ℝ,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D_clamp t - D_clamp s)‖ ≤ L_D * |t - s| := by
    intro t s
    have h1 := hD_lip (max t t₀) (le_max_right t t₀) (max s t₀) (le_max_right s t₀)
    have hmax : |max t t₀ - max s t₀| ≤ |t - s| := by
      have hl : LipschitzWith (max 1 0) (fun r : ℝ ↦ max r t₀) :=
        LipschitzWith.id.max (LipschitzWith.const t₀)
      simpa [Real.dist_eq] using hl.dist_le_mul t s
    exact h1.trans (mul_le_mul_of_nonneg_left hmax hLD)
  have hclamp_gap : ∀ t : ℝ, ∀ z : ℂ, aeval z (D_clamp t).charpoly = 0 → z.re ≤ -c₁ :=
    fun t ↦ hD_gap (max t t₀) (le_max_right t t₀)
  exact exists_uniform_fast_propagator_decay hclamp_cont hLD hc₁ hclamp_ub hclamp_lip
    hclamp_gap

/-- **Concrete $2 \times 2$ time-varying witness** (standard Lean axioms): the diagonal family
`D t = diag(-1 - (Real.cos t) ^ 2, -2)` satisfies all hypotheses of
`ODE.exists_uniform_fast_propagator_decay` (`M_D = 2`, `L_D = 2`, `c₁ = 1`) and therefore exhibits
uniform fast-propagator exponential decay for small `ε > 0`. -/
theorem exists_fast_propagator_decay_diag_fin_two :
    let D : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.diagonal ![-1 - (Real.cos t) ^ 2, -2]
    ∃ εStar K₁ α₁ : ℝ, 0 < εStar ∧ 1 ≤ K₁ ∧ 0 < α₁ ∧
      ∀ ε : ℝ, 0 < ε → ε < εStar → ∀ s t : ℝ, s ≤ t →
        ‖TauCeti.linearPropagator (fun r ↦ ε⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (D r)) t s‖ ≤
          K₁ * Real.exp (-(α₁ / ε) * (t - s)) := by
  intro D
  have hD_cont : Continuous fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D r) := by
    refine Matrix.continuous_toEuclideanCLM.comp (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    have h00 : Continuous fun r ↦ D r 0 0 := by
      simp only [D, Matrix.diagonal_apply_eq]
      exact continuous_const.sub (Real.continuous_cos.pow 2)
    have h01 : Continuous fun r ↦ D r 0 1 := by
      rw [show (fun r ↦ D r 0 1) = fun _ ↦ 0 by ext r; simp [D]]
      exact continuous_const
    have h10 : Continuous fun r ↦ D r 1 0 := by
      rw [show (fun r ↦ D r 1 0) = fun _ ↦ 0 by ext r; simp [D]]
      exact continuous_const
    have h11 : Continuous fun r ↦ D r 1 1 := by
      simp only [D, Matrix.diagonal_apply_eq]
      exact continuous_const
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  have hdiag_norm : ∀ d : Fin 2 → ℝ, ∀ C : ℝ, 0 ≤ C → (∀ i, |d i| ≤ C) →
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)‖ ≤ C := by
    intro d C hC hd
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have happly :
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d) v).ofLp i = d i * v.ofLp i := by
      rw [Matrix.ofLp_toEuclideanCLM]
      simp [Matrix.mulVec_diagonal]
    simp only [Real.norm_eq_abs, sq_abs, happly, mul_pow]
    have hsq : d i ^ 2 ≤ C ^ 2 := by
      calc d i ^ 2 = |d i| ^ 2 := (sq_abs _).symm
        _ ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hD_ub : ∀ t : ℝ, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D t)‖ ≤ 2 := fun t ↦ by
    refine hdiag_norm _ 2 (by norm_num) ?_
    rw [Fin.forall_fin_two]
    have hc : 0 ≤ Real.cos t ^ 2 := sq_nonneg _
    have hcle : Real.cos t ^ 2 ≤ 1 := by
      simpa using Real.cos_sq_le_one t
    refine ⟨?_, by simp⟩
    simp only [Matrix.cons_val_zero]
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hD_lip : ∀ t s : ℝ, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D t - D s)‖ ≤ 2 * |t - s| := by
    intro t s
    have hsub : D t - D s = Matrix.diagonal ![-Real.cos t ^ 2 + Real.cos s ^ 2, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [D]; ring
    rw [hsub]
    refine hdiag_norm _ (2 * |t - s|) (by positivity) ?_
    rw [Fin.forall_fin_two]
    refine ⟨?_, by simp⟩
    simp only [Matrix.cons_val_zero]
    have hfac : -Real.cos t ^ 2 + Real.cos s ^ 2 =
        (Real.cos s - Real.cos t) * (Real.cos s + Real.cos t) := by ring
    rw [hfac, abs_mul]
    have hsum : |Real.cos s + Real.cos t| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith [Real.abs_cos_le_one s, Real.abs_cos_le_one t])
    have hlip : |Real.cos s - Real.cos t| ≤ |t - s| := by
      simpa [Real.dist_eq, abs_sub_comm] using Real.lipschitzWith_cos.dist_le_mul s t
    calc |Real.cos s - Real.cos t| * |Real.cos s + Real.cos t|
        ≤ |t - s| * 2 := mul_le_mul hlip hsum (abs_nonneg _) (abs_nonneg _)
      _ = 2 * |t - s| := mul_comm _ _
  have hD_gap : ∀ t : ℝ, ∀ z : ℂ, aeval z (D t).charpoly = 0 → z.re ≤ -1 := by
    intro t z hz
    have hdiag_char : (D t).charpoly =
        ∏ i : Fin 2, (Polynomial.X - Polynomial.C (D t i i)) :=
      Matrix.charpoly_diagonal _
    rw [hdiag_char, map_prod, Finset.prod_eq_zero_iff] at hz
    obtain ⟨i, _, hi⟩ := hz
    simp only [map_sub, aeval_X, aeval_C, sub_eq_zero] at hi
    rw [hi, Complex.coe_algebraMap, Complex.ofReal_re]
    have hc : 0 ≤ Real.cos t ^ 2 := sq_nonneg _
    fin_cases i
    · simp [D]; linarith
    · simp [D]
  exact exists_uniform_fast_propagator_decay hD_cont (by norm_num) one_pos
    hD_ub hD_lip hD_gap

end FastPropagator

end ODE
