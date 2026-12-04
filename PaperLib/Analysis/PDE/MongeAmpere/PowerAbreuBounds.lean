module

public import PaperLib.Analysis.PDE.MongeAmpere.LinearizedOperator

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Sobolev
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Power-Abreu Two-Sided Bounds and Monge–Ampère Unit-Ball Witness

standard Lean axioms Layer-3 analytical bounds for power-Abreu equations (`0 ≤ θ < 1 / n`) on
bounded domains
`Ω ⊆ ℝⁿ` (`n ≥ 1`), together with an explicit radial unit-ball witness:

1. **Strong `W^{2,n}` and classical two-sided bounds for power-Abreu equations**: uniform upper
   and lower bounds on `w = (det D²u)^{θ - 1}` derived via the strong Aleksandrov–Bakelman–Pucci
   maximum principle (`TauCeti.PDE.le_add_mul_eLpNorm_negPart_div_det_rpow_of_wkp`) and the
   classical maximum principle.
2. **Concrete unit-ball witness**: explicit verification on `ball 0 1 ⊆ ℝⁿ` via the radial
   Monge–Ampère bowl.

## Main declarations

* `TauCeti.PDE.powerAbreu_w_upper_bound_of_wkp`
* `TauCeti.PDE.powerAbreu_w_lower_bound_of_wkp`
* `TauCeti.PDE.powerAbreu_w_lower_bound_of_c2`
* `TauCeti.PDE.mongeAmpere_dirichlet_unitBall_witness`
-/

public section

noncomputable section

open PaperLib.PDE (IsUniformlyConvexDomainOfClass det_mongeAmpereCofactor det_mongeAmpereHessian
  isUniformlyConvexDomainOfClass_ball mongeAmpereCofactor mongeAmpereCofactor_isSymm
  mongeAmpereCofactor_mongeAmpereBowl mongeAmpereCofactor_mul_hessian mongeAmpereCofactor_posDef
  mongeAmpereDet mongeAmpereDet_mongeAmpereBowl mongeAmpereHessian mongeAmpereHessian_apply
  mongeAmpereHessian_isSymm mongeAmpereHessian_mongeAmpereBowl
  mongeAmpereHessian_posSemidef_of_convexOn)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Section 1: Private (under standard Lean axioms) analytic helpers -/

section Helpers

private lemma pos_of_fact_one_le_natCast {n : ℕ} [Fact (1 ≤ (n : ℝ≥0∞))] : 0 < n := by
  have h1 : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) := Fact.out
  exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h1

private lemma mongeAmpereCofactor_posDef_of_convexOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hu_conv : ConvexOn ℝ Ω u) (hu_cd : ContDiffOn ℝ 2 u Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hdet : 0 < mongeAmpereDet u x) :
    (mongeAmpereCofactor u x).PosDef := by
  have hpsd := mongeAmpereHessian_posSemidef_of_convexOn hΩ hu_conv hu_cd hx
  have hpd : (mongeAmpereHessian u x).PosDef :=
    hpsd.posDef_iff_det_ne_zero.mpr (by rw [det_mongeAmpereHessian]; exact hdet.ne')
  exact mongeAmpereCofactor_posDef hpd

private lemma strongNonDivergenceOp_add_ae' {n : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u v : Wkp mu Omega p 2) :
    strongNonDivergenceOp a 0 0 (u + v) =ᵐ[mu.restrict Omega]
      fun x ↦ strongNonDivergenceOp a 0 0 u x + strongNonDivergenceOp a 0 0 v x := by
  have hh : Wkp.iteratedGradient 1 (u + v) =
      Wkp.iteratedGradient 1 u + Wkp.iteratedGradient 1 v := by
    rw [← Wkp.iteratedGradientL_apply, map_add,
      Wkp.iteratedGradientL_apply, Wkp.iteratedGradientL_apply]
  filter_upwards [Lp.coeFn_add (Wkp.iteratedGradient 1 u) (Wkp.iteratedGradient 1 v)] with x hxh
  rw [strongNonDivergenceOp_apply, strongNonDivergenceOp_apply, strongNonDivergenceOp_apply,
    hh, hxh]
  simp only [Pi.zero_apply, inner_zero_left, zero_mul, add_zero, Pi.add_apply,
    add_apply, inner_add_left, mul_add, Finset.sum_add_distrib]

private lemma strongNonDivergenceOp_sub_ae' {n : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u v : Wkp mu Omega p 2) :
    strongNonDivergenceOp a 0 0 (u - v) =ᵐ[mu.restrict Omega]
      fun x ↦ strongNonDivergenceOp a 0 0 u x - strongNonDivergenceOp a 0 0 v x := by
  have hh : Wkp.iteratedGradient 1 (u - v) =
      Wkp.iteratedGradient 1 u - Wkp.iteratedGradient 1 v := by
    rw [← Wkp.iteratedGradientL_apply, map_sub,
      Wkp.iteratedGradientL_apply, Wkp.iteratedGradientL_apply]
  filter_upwards [Lp.coeFn_sub (Wkp.iteratedGradient 1 u) (Wkp.iteratedGradient 1 v)] with x hxh
  rw [strongNonDivergenceOp_apply, strongNonDivergenceOp_apply, strongNonDivergenceOp_apply,
    hh, hxh]
  simp only [Pi.zero_apply, inner_zero_left, zero_mul, add_zero, Pi.sub_apply,
    sub_apply, inner_sub_left, mul_sub, Finset.sum_sub_distrib]

private lemma strongNonDivergenceOp_smul_ae' {n : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (u : Wkp mu Omega p 2) :
    strongNonDivergenceOp a 0 0 (c • u) =ᵐ[mu.restrict Omega]
      fun x ↦ c * strongNonDivergenceOp a 0 0 u x := by
  have hh : Wkp.iteratedGradient 1 (c • u) = c • Wkp.iteratedGradient 1 u := by
    rw [← Wkp.iteratedGradientL_apply, map_smul, Wkp.iteratedGradientL_apply]
  filter_upwards [Lp.coeFn_smul c (Wkp.iteratedGradient 1 u)] with x hxh
  rw [strongNonDivergenceOp_apply, strongNonDivergenceOp_apply, hh, hxh]
  simp only [Pi.zero_apply, inner_zero_left, zero_mul, add_zero, Pi.smul_apply,
    smul_apply, real_inner_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma strongNonDivergenceOp_eq_sum_iteratedGradient_of_isSymm {n : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (u : Wkp mu Omega p 2) {x : EuclideanSpace ℝ (Fin n)} (hsym : (a x).IsSymm) :
    strongNonDivergenceOp a 0 0 u x =
      ∑ i, ∑ j, a x i j * Wkp.iteratedGradient 1 u x (EuclideanSpace.single j 1) i := by
  rw [strongNonDivergenceOp_apply]
  simp only [Pi.zero_apply, inner_zero_left, zero_mul, add_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : a x j i = a x i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsym.eq i) j
  rw [hij, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]

private lemma nonDivergenceOp_half_norm_sub_sq {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    nonDivergenceOp a 0 0 (fun y ↦ (1 / 2 : ℝ) * ‖y - x₀‖ ^ 2) x = (a x).trace := by
  have hf1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y - x₀‖ ^ 2) =
      fun y ↦ innerSL ℝ (y - x₀) := by
    ext y v
    have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z - x₀)
        (ContinuousLinearMap.id ℝ _) y := (hasFDerivAt_id y).sub_const x₀
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z - x₀, z - x₀⟫_ℝ)
        ((2 : ℝ) • innerSL ℝ (y - x₀)) y := by
      have hin := hsub.inner ℝ hsub
      refine hin.congr_fderiv ?_
      ext w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply, innerSL_apply_apply,
        smul_eq_mul]
      rw [real_inner_comm w (y - x₀), two_mul]
    have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z - x₀‖ ^ 2)
        ((1 / 2 : ℝ) • ((2 : ℝ) • innerSL ℝ (y - x₀))) y := by
      simpa only [real_inner_self_eq_norm_sq] using h1.const_mul (1 / 2 : ℝ)
    rw [h2.fderiv]; simp
  have hf2 : fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y - x₀‖ ^ 2) x =
      (innerSL ℝ).toContinuousLinearMap := by
    rw [hf1]
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ innerSL ℝ (y - x₀))
        ((innerSL ℝ).toContinuousLinearMap.comp (ContinuousLinearMap.id ℝ _)) x :=
      (innerSL ℝ).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)
    simpa [ContinuousLinearMap.comp_id] using hlin.fderiv
  rw [nonDivergenceOp_apply, hf2, Matrix.trace]
  simp only [Pi.zero_apply, map_zero, add_zero, zero_mul, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : ∀ j : Fin n,
      (innerSL ℝ).toContinuousLinearMap (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) = if j = i then 1 else 0 := fun j ↦ by
    change ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = _
    rw [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
    simp [EuclideanSpace.single]
  simp only [hinner, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma nonDivergenceOp_exp_mul_ge {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : ℝ} (hΩ : IsOpen Ω) (hu_conv : ConvexOn ℝ Ω u) (hu_cd : ContDiffOn ℝ 2 u Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hdet : 0 < mongeAmpereDet u x) :
    A * (n : ℝ) * Real.exp (A * u x) * mongeAmpereDet u x ≤
      nonDivergenceOp (mongeAmpereCofactor u) 0 0 (fun y ↦ Real.exp (A * u y)) x := by
  have hx_at : ContDiffAt ℝ 2 u x := hu_cd.contDiffAt (hΩ.mem_nhds hx)
  have hU_pd : (mongeAmpereCofactor u x).PosDef :=
    mongeAmpereCofactor_posDef_of_convexOn hΩ hu_conv hu_cd hx hdet
  have hf1 : fderiv ℝ (fun y ↦ Real.exp (A * u y)) =ᶠ[𝓝 x]
      fun y ↦ (A * Real.exp (A * u y)) • fderiv ℝ u y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    have hdy : DifferentiableAt ℝ u y :=
      (hu_cd.contDiffAt (hΩ.mem_nhds hy)).differentiableAt two_ne_zero
    have hcomp : HasFDerivAt (Real.exp ∘ fun z ↦ A * u z)
        (Real.exp (A * u y) • A • fderiv ℝ u y) y :=
      (Real.hasDerivAt_exp (A * u y)).comp_hasFDerivAt y (hdy.hasFDerivAt.const_mul A)
    rw [show (fun z ↦ Real.exp (A * u z)) = Real.exp ∘ fun z ↦ A * u z from rfl, hcomp.fderiv]
    ext v; simp [smul_eq_mul]; ring
  have hf2 : fderiv ℝ (fderiv ℝ (fun y ↦ Real.exp (A * u y))) x =
      (A * Real.exp (A * u x)) • fderiv ℝ (fderiv ℝ u) x +
        ((A ^ 2 * Real.exp (A * u x)) • fderiv ℝ u x).smulRight (fderiv ℝ u x) := by
    rw [hf1.fderiv_eq]
    have hdu : HasFDerivAt u (fderiv ℝ u x) x := (hx_at.differentiableAt two_ne_zero).hasFDerivAt
    have hd2u : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
      ((hx_at.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
    have hsc : HasFDerivAt (fun y ↦ A * Real.exp (A * u y))
        ((A ^ 2 * Real.exp (A * u x)) • fderiv ℝ u x) x := by
      have h1 := ((Real.hasDerivAt_exp (A * u x)).comp_hasFDerivAt x
        (hdu.const_mul A)).const_mul A
      refine (show HasFDerivAt (fun y ↦ A * Real.exp (A * u y)) _ x from h1).congr_fderiv ?_
      ext v; simp [sq, smul_eq_mul]; ring
    exact (hsc.smul hd2u).fderiv
  rw [nonDivergenceOp_apply, hf2]
  simp only [Pi.zero_apply, map_zero, add_zero, zero_mul, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  have hquad : 0 ≤ ∑ i, ∑ j, mongeAmpereCofactor u x i j *
      (A ^ 2 * Real.exp (A * u x) * fderiv ℝ u x (EuclideanSpace.single i 1) *
        fderiv ℝ u x (EuclideanSpace.single j 1)) := by
    let g : Fin n → ℝ := fun i ↦ fderiv ℝ u x (EuclideanSpace.single i 1)
    have hrew : ∑ i, ∑ j, mongeAmpereCofactor u x i j *
        (A ^ 2 * Real.exp (A * u x) * g i * g j) =
        A ^ 2 * Real.exp (A * u x) * (g ⬝ᵥ (mongeAmpereCofactor u x *ᵥ g)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew]
    refine mul_nonneg (by positivity) ?_
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hU_pd.posSemidef).2 g
  have htr : ∑ i, ∑ j, mongeAmpereCofactor u x i j *
      (A * Real.exp (A * u x) *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      A * (n : ℝ) * Real.exp (A * u x) * mongeAmpereDet u x := by
    have h1 : ∑ i, ∑ j, mongeAmpereCofactor u x i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        (n : ℝ) * mongeAmpereDet u x := by
      have hsym := (mongeAmpereHessian_isSymm hx_at).eq
      have hmul := congrArg Matrix.trace (mongeAmpereCofactor_mul_hessian u x)
      rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm] at hmul
      rw [← hmul, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : mongeAmpereHessian u x j i = mongeAmpereHessian u x i j := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hsym i) j
      rw [hij, mongeAmpereHessian_apply]
    calc ∑ i, ∑ j, mongeAmpereCofactor u x i j *
            (A * Real.exp (A * u x) *
              fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        = A * Real.exp (A * u x) *
            ∑ i, ∑ j, mongeAmpereCofactor u x i j *
              fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = A * Real.exp (A * u x) * ((n : ℝ) * mongeAmpereDet u x) := by rw [h1]
      _ = A * (n : ℝ) * Real.exp (A * u x) * mongeAmpereDet u x := by ring
  linarith

end Helpers

/-! ### Section 2: Under standard Lean axioms, strong `W^{2,n}` and classical two-sided
power-Abreu bounds -/

section PowerAbreuBounds

/-- **Under standard Lean axioms, strong `W^{2,n}` upper bound for power-Abreu equations (`θ < 1 /
n`).**
Let `Ω ⊆ ℝⁿ` (`n ≥ 1`) be bounded open with `diam Ω ≤ D` and `volume Ω ≤ V`, let `θ < 1 / n`
(in particular `0 ≤ θ < 1 / n`), and let `u ∈ C(closure Ω) ∩ C²(Ω)` be convex with `0 < det D²u`
on `Ω`. If `w = (det D²u)^{θ - 1} ∈ C(closure Ω)` satisfies `w ≤ M_bdr` on `frontier Ω` and is
represented by `wW ∈ W^{2,n}(Ω)` with `L_u wW + A · tr(cof D²u) ≥ -M_f` a.e. on `Ω` (`A, M_f ≥ 0`),
then `w ≤ M_w` on `Ω` for `M_w > 0` depending only on `n, θ, D, V, M_bdr, A, M_f`. -/
theorem powerAbreu_w_upper_bound_of_wkp
    {n : ℕ} [Fact (1 ≤ (n : ℝ≥0∞))]
    {θ D V M_bdr A M_f : ℝ} (hθ1 : θ < 1 / (n : ℝ))
    (hD : 0 ≤ D) (hV : 0 ≤ V) (hA : 0 ≤ A) (hMf : 0 ≤ M_f) :
    ∃ M_w : ℝ, 0 < M_w ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω),
        Bornology.IsBounded Ω → Metric.diam Ω ≤ D → volume Ω ≤ ENNReal.ofReal V →
        ∀ {u w : EuclideanSpace ℝ (Fin n) → ℝ} (wW : Wkp volume ⟨Ω, hΩ⟩ n 2),
          ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
          (∀ x ∈ Ω, 0 < mongeAmpereDet u x) →
          ContinuousOn w (closure Ω) →
          (∀ x ∈ Ω, w x = (mongeAmpereDet u x) ^ (θ - 1)) →
          (∀ z ∈ frontier Ω, w z ≤ M_bdr) →
          (Wkp.value 2 wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] w →
          (∀ᵐ x ∂volume.restrict Ω,
            -M_f ≤ strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW x +
              A * (mongeAmpereCofactor u x).trace) →
          ∀ x ∈ Ω, w x ≤ M_w := by
  have hn : 0 < n := pos_of_fact_one_le_natCast
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1θ_pos : 0 < 1 - θ := by
    have hinv : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) hn_pos.le
    linarith
  set γ : ℝ := ((n - 1 : ℕ) : ℝ) / ((n : ℝ) * (1 - θ))
  have hγ_nn : 0 ≤ γ := by positivity
  have hγ_lt1 : γ < 1 := by
    rw [div_lt_one (mul_pos hn_pos h1θ_pos)]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    have hnt : (n : ℝ) * θ < 1 := by
      have := mul_lt_mul_of_pos_left hθ1 hn_pos
      rwa [mul_one_div_cancel hn_pos.ne'] at this
    linarith
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt1
  set ω_n : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hω_pos : 0 < ω_n := ENNReal.toReal_pos
    (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne'
    measure_ball_lt_top.ne
  set C_abp : ℝ := D / ((n : ℝ) * ω_n ^ (n : ℝ)⁻¹)
  have hCabp_nn : 0 ≤ C_abp := by positivity
  set B₀ : ℝ := max M_bdr 0 + A * D ^ 2 / 2
  have hB₀_nn : 0 ≤ B₀ := by positivity
  set B₁ : ℝ := C_abp * M_f * V ^ (n : ℝ)⁻¹
  have hB₁_nn : 0 ≤ B₁ := by positivity
  set M_w : ℝ := 1 + 2 * B₀ + (2 * B₁) ^ (1 - γ)⁻¹
  refine ⟨M_w, by positivity, fun {Ω} hΩ hΩb hdiam hvol {u w} wW _hu_c hu_cd hu_conv
      hdet hw_c hw_eq hw_bdr hwW_val hwW_pde x₀ hx₀ ↦ ?_⟩
  let Omega : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩ⟩
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y - x₀‖ ^ 2
  have hq_cd : ContDiff ℝ 2 q :=
    contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  obtain ⟨qW, hqW⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := Omega) (p := (n : ℝ≥0∞)) 2 isOpen_univ hq_cd.contDiffOn
    hΩb.isCompact_closure subset_closure (subset_univ _)
  let z : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ w y + A * q y
  let zW : Wkp volume Omega n 2 := wW + A • qW
  have hz_cont : ContinuousOn z (closure Ω) :=
    hw_c.add (continuousOn_const.mul hq_cd.continuous.continuousOn)
  have hzW_val : (Wkp.value 2 zW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] z := by
    have hv : Wkp.value 2 zW = Wkp.value 2 wW + A • Wkp.value 2 qW := by
      rw [← Wkp.valueL_apply, map_add, map_smul, Wkp.valueL_apply, Wkp.valueL_apply]
    filter_upwards [hv ▸ Lp.coeFn_add (Wkp.value 2 wW) (A • Wkp.value 2 qW),
      Lp.coeFn_smul A (Wkp.value 2 qW), hwW_val, hqW] with y hadd hsmul hw_y hq_y
    simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsmul ⊢
    rw [hadd, hsmul, hw_y, hq_y]
  have hq_pde : strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 qW =ᵐ[volume.restrict Ω]
      fun y ↦ (mongeAmpereCofactor u y).trace := by
    filter_upwards [strongNonDivergenceOp_ae_eq_nonDivergenceOp_of_contDiffOn
      (mongeAmpereCofactor u) 0 0 qW hq_cd.contDiffOn hqW] with y hy
    rw [hy, nonDivergenceOp_half_norm_sub_sq]
  have hzW_pde : ∀ᵐ y ∂volume.restrict Ω,
      -M_f ≤ strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 zW y := by
    filter_upwards [strongNonDivergenceOp_add_ae' (mongeAmpereCofactor u) wW (A • qW),
      strongNonDivergenceOp_smul_ae' (mongeAmpereCofactor u) A qW, hq_pde, hwW_pde] with y
      hadd hsmul hq_y hw_y
    rw [hadd, hsmul, hq_y]; exact hw_y
  have hz_bdr : ∀ y ∈ frontier Ω, z y ≤ B₀ := fun y hy ↦ by
    have hdist : ‖y - x₀‖ ≤ D := by
      have hd := Metric.dist_le_diam_of_mem hΩb.closure (frontier_subset_closure hy)
        (subset_closure hx₀)
      rw [Metric.diam_closure, dist_eq_norm] at hd
      exact hd.trans hdiam
    have hq_le : A * q y ≤ A * D ^ 2 / 2 := by
      dsimp only [q]
      have hsq : ‖y - x₀‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
      nlinarith
    dsimp only [z, B₀]; linarith [hw_bdr y hy, le_max_left M_bdr 0]
  obtain ⟨y_max, hy_max_cl, hy_max⟩ := hΩb.isCompact_closure.exists_isMaxOn
    ⟨x₀, subset_closure hx₀⟩ hw_c
  set S : ℝ := w y_max
  have hS_pos : 0 < S := by
    have hw_x₀ : 0 < w x₀ := by
      rw [hw_eq x₀ hx₀]; exact Real.rpow_pos_of_pos (hdet x₀ hx₀) _
    exact hw_x₀.trans_le (hy_max (subset_closure hx₀))
  have hS_ge : ∀ y ∈ Ω, w y ≤ S := fun y hy ↦ hy_max (subset_closure hy)
  have hinv_det : ∀ y ∈ Ω,
      M_f / ((mongeAmpereCofactor u y).det) ^ (Fintype.card (Fin n) : ℝ)⁻¹ =
        M_f * (w y) ^ γ := fun y hy ↦ by
    have hd_pos : 0 < mongeAmpereDet u y := hdet y hy
    rw [det_mongeAmpereCofactor, Fintype.card_fin, ← Real.rpow_natCast,
      ← Real.rpow_mul hd_pos.le, hw_eq y hy, ← Real.rpow_mul hd_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hd_pos.le]
    congr 2
    have h1 : (θ - 1) * γ = -(((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹) := by
      dsimp only [γ]; field_simp [h1θ_pos.ne', hn_pos.ne']; ring
    exact h1.symm
  have hΓ_sub : upperContactSet z Ω ⊆ Ω := fun _ hy ↦ upperContactSet_subset hy
  have hΓ_meas : volume.restrict (upperContactSet z Ω) ≤ volume.restrict Ω :=
    Measure.restrict_mono hΓ_sub le_rfl
  set g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ (-M_f)⁻ / (mongeAmpereCofactor u y).det ^ (Fintype.card (Fin n) : ℝ)⁻¹
  have hg_eq : ∀ y ∈ Ω, g y = M_f * (w y) ^ γ := fun y hy ↦ by
    dsimp only [g]
    have hneg : (-M_f)⁻ = M_f := by simp [negPart_def, max_eq_left hMf]
    rw [hneg, hinv_det y hy]
  have hg_le : ∀ y ∈ Ω, ‖g y‖ ≤ M_f * S ^ γ := fun y hy ↦ by
    rw [hg_eq y hy, Real.norm_of_nonneg (mul_nonneg hMf (Real.rpow_nonneg
      (by rw [hw_eq y hy]; exact Real.rpow_nonneg (hdet y hy).le _) _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by rw [hw_eq y hy]; exact Real.rpow_nonneg (hdet y hy).le _)
        (hS_ge y hy) hγ_nn) hMf
  have hg_mem_Ω : MemLp g n (volume.restrict Ω) := by
    have hfin : IsFiniteMeasure (volume.restrict Ω) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
    have hg_cont : ContinuousOn g Ω := by
      have hg_congr : Set.EqOn g (fun y ↦ M_f * (w y) ^ γ) Ω := hg_eq
      exact (continuousOn_const.mul ((hw_c.mono subset_closure).rpow_const fun y hy ↦
        Or.inr hγ_nn)).congr hg_congr
    exact MemLp.of_bound (hg_cont.aestronglyMeasurable hΩ.measurableSet) (M_f * S ^ γ)
      ((ae_restrict_mem hΩ.measurableSet).mono fun y hy ↦ hg_le y hy)
  have hg_norm : (eLpNorm g n (volume.restrict (upperContactSet z Ω))).toReal ≤
      M_f * S ^ γ * V ^ (n : ℝ)⁻¹ := by
    have h1 : eLpNorm g n (volume.restrict (upperContactSet z Ω)) ≤
        eLpNorm g n (volume.restrict Ω) := eLpNorm_mono_measure g hΓ_meas
    have h2 : eLpNorm g n (volume.restrict Ω) ≤
        ENNReal.ofReal (M_f * S ^ γ) * (volume Ω) ^ (n : ℝ)⁻¹ := by
      have hbound := eLpNorm_le_of_ae_bound (μ := volume.restrict Ω) (p := (n : ℝ≥0∞))
        (C := M_f * S ^ γ) hg_mem_Ω.aestronglyMeasurable
        ((ae_restrict_mem hΩ.measurableSet).mono fun y hy ↦ hg_le y hy)
      rw [mul_comm]
      simpa [Measure.restrict_apply_univ, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Real.eNorm_eq_ofReal (by positivity : 0 ≤ M_f * S ^ γ)] using hbound
    have h3 : ENNReal.ofReal (M_f * S ^ γ) * (volume Ω) ^ (n : ℝ)⁻¹ ≤
        ENNReal.ofReal (M_f * S ^ γ * V ^ (n : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hMf (Real.rpow_nonneg hS_pos.le _)),
        ← ENNReal.ofReal_rpow_of_nonneg hV (by positivity)]
      exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hvol (by positivity)) zero_le
    have htot := h1.trans (h2.trans h3)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htot).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hw_bound : ∀ y ∈ Ω, w y ≤ B₀ + B₁ * S ^ γ := fun y hy ↦ by
    have habp := le_add_mul_eLpNorm_negPart_div_det_rpow_of_wkp (Ω := Omega)
      (a := mongeAmpereCofactor u) (f := fun _ ↦ -M_f) (m := B₀) (p := (n : ℝ≥0∞))
      hΩb (by rw [Fintype.card_fin]) zW hz_cont hzW_val
      (ae_mono hΓ_meas ((ae_restrict_mem hΩ.measurableSet).mono fun p hp ↦
        mongeAmpereCofactor_posDef_of_convexOn hΩ hu_conv hu_cd hp (hdet p hp)))
      (ae_mono hΓ_meas (by
        filter_upwards [ae_restrict_mem hΩ.measurableSet, hzW_pde] with p hp hpde
        rwa [← strongNonDivergenceOp_eq_sum_iteratedGradient_of_isSymm zW
          (mongeAmpereCofactor_isSymm (hu_cd.contDiffAt (hΩ.mem_nhds hp)))]))
      (by simpa only [g, Omega, Opens.coe_mk, Fintype.card_fin] using
        hg_mem_Ω.mono_measure hΓ_meas) hz_bdr hy
    have hwy : w y ≤ z y := by
      dsimp only [z, q]; nlinarith [sq_nonneg ‖y - x₀‖]
    have hdiam_le : Metric.diam Ω / ((n : ℝ) * ω_n ^ (n : ℝ)⁻¹) ≤ C_abp :=
      div_le_div_of_nonneg_right hdiam (by positivity)
    have hF_le : Metric.diam Ω / ((n : ℝ) * ω_n ^ (n : ℝ)⁻¹) *
        (eLpNorm g n (volume.restrict (upperContactSet z Ω))).toReal ≤ B₁ * S ^ γ := by
      calc Metric.diam Ω / ((n : ℝ) * ω_n ^ (n : ℝ)⁻¹) *
              (eLpNorm g n (volume.restrict (upperContactSet z Ω))).toReal
          ≤ C_abp * (M_f * S ^ γ * V ^ (n : ℝ)⁻¹) :=
            mul_le_mul hdiam_le hg_norm ENNReal.toReal_nonneg hCabp_nn
        _ = B₁ * S ^ γ := by dsimp only [B₁]; ring
    have habp' : z y ≤ B₀ + Metric.diam Ω / ((n : ℝ) * ω_n ^ (n : ℝ)⁻¹) *
        (eLpNorm g n (volume.restrict (upperContactSet z Ω))).toReal := by
      change z y ≤ B₀ + Metric.diam (Omega : Set (EuclideanSpace ℝ (Fin n))) /
        ((n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal ^ (n : ℝ)⁻¹) *
        (eLpNorm (fun y ↦ (-M_f)⁻ /
          (mongeAmpereCofactor u y).det ^ (Fintype.card (Fin n) : ℝ)⁻¹) n
          (volume.restrict (upperContactSet z Omega))).toReal
      simpa only [Fintype.card_fin] using habp
    exact hwy.trans (habp'.trans (by linarith))
  have hS_le : S ≤ B₀ + B₁ * S ^ γ := by
    have hne : (nhdsWithin y_max Ω).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy_max_cl
    exact le_of_tendsto ((hw_c y_max hy_max_cl).mono_left (nhdsWithin_mono y_max subset_closure))
      (eventually_nhdsWithin_of_forall hw_bound)
  have hS_Mw : S ≤ M_w := by
    by_cases hbig : (2 * B₁) ^ (1 - γ)⁻¹ ≤ S
    · have hpow : 2 * B₁ ≤ S ^ (1 - γ) := by
        have := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hbig h1γ_pos.le
        rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h1γ_pos.ne', Real.rpow_one] at this
      have hmul : 2 * B₁ * S ^ γ ≤ S := by
        calc 2 * B₁ * S ^ γ ≤ S ^ (1 - γ) * S ^ γ :=
              mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hS_pos.le _)
          _ = S := by rw [← Real.rpow_add hS_pos, sub_add_cancel, Real.rpow_one]
      have hS2 : S ≤ 2 * B₀ := by linarith
      dsimp only [M_w]; linarith [Real.rpow_nonneg (show 0 ≤ 2 * B₁ by positivity) (1 - γ)⁻¹]
    · push Not at hbig
      dsimp only [M_w]; linarith
  exact (hS_ge x₀ hx₀).trans hS_Mw

private lemma powerAbreu_lower_pde_bound
    {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {θ M_w M_plus c : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / (n : ℝ)) (hc_pos : 0 < c)
    {u w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_conv : ConvexOn ℝ Ω u) (hu_cd : ContDiffOn ℝ 2 u Ω)
    {y : EuclideanSpace ℝ (Fin n)} (hyΩ : y ∈ Ω)
    (hd_pos : 0 < mongeAmpereDet u y) (hw_eq : w y = (mongeAmpereDet u y) ^ (θ - 1))
    (hw_up : w y ≤ M_w)
    (hexp_gt : w y < c * Real.exp
      (((max M_plus 0 + 1) / (n : ℝ) * (max 1 M_w) ^ (θ / (1 - θ))) * u y)) :
    max M_plus 0 + 1 ≤
      nonDivergenceOp (mongeAmpereCofactor u) 0 0
        (fun z ↦ c * Real.exp
          (((max M_plus 0 + 1) / (n : ℝ) * (max 1 M_w) ^ (θ / (1 - θ))) * u z)) y := by
  set A : ℝ := (max M_plus 0 + 1) / (n : ℝ) * (max 1 M_w) ^ (θ / (1 - θ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1θ_pos : 0 < 1 - θ := by
    linarith [div_le_one_of_le₀ (show (1 : ℝ) ≤ n by exact_mod_cast hn) hn_pos.le]
  have hw_pos : 0 < w y := by rw [hw_eq]; exact Real.rpow_pos_of_pos hd_pos _
  have hLu_exp : c * (A * (n : ℝ) * Real.exp (A * u y) * mongeAmpereDet u y) ≤
      nonDivergenceOp (mongeAmpereCofactor u) 0 0 (fun z ↦ c * Real.exp (A * u z)) y := by
    rw [show (fun z ↦ c * Real.exp (A * u z)) = c • fun z ↦ Real.exp (A * u z) from rfl,
      nonDivergenceOp_smul]
    exact mul_le_mul_of_nonneg_left
      (nonDivergenceOp_exp_mul_ge hΩ hu_conv hu_cd hyΩ hd_pos) hc_pos.le
  have hpow_ge : (max 1 M_w) ^ (-(θ / (1 - θ))) ≤ w y * mongeAmpereDet u y := by
    have hwd : w y * mongeAmpereDet u y = (w y) ^ (-(θ / (1 - θ))) := by
      rw [hw_eq, ← Real.rpow_mul hd_pos.le]
      conv_lhs => rhs; rw [← Real.rpow_one (mongeAmpereDet u y)]
      rw [← Real.rpow_add hd_pos]; congr 1; field_simp [h1θ_pos.ne']; ring
    rw [hwd, Real.rpow_neg hw_pos.le, Real.rpow_neg (by linarith [le_max_left 1 M_w])]
    exact inv_anti₀ (Real.rpow_pos_of_pos hw_pos _)
      (Real.rpow_le_rpow hw_pos.le (hw_up.trans (le_max_right 1 M_w)) (by positivity))
  have hAn_prod : max M_plus 0 + 1 ≤ A * (n : ℝ) * (w y * mongeAmpereDet u y) := by
    rw [show A * (n : ℝ) = (max M_plus 0 + 1) * (max 1 M_w) ^ (θ / (1 - θ)) by
      dsimp only [A]; field_simp [hn_pos.ne'], mul_assoc]
    have h2 : (1 : ℝ) ≤ (max 1 M_w) ^ (θ / (1 - θ)) * (w y * mongeAmpereDet u y) :=
      calc (1 : ℝ) = (max 1 M_w) ^ (θ / (1 - θ)) * (max 1 M_w) ^ (-(θ / (1 - θ))) := by
            rw [← Real.rpow_add (by linarith [le_max_left 1 M_w]), add_neg_cancel, Real.rpow_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow_ge
            (Real.rpow_nonneg (by linarith [le_max_left 1 M_w]) _)
    nlinarith [le_max_right M_plus 0]
  have hterm : A * (n : ℝ) * (w y * mongeAmpereDet u y) ≤
      c * (A * (n : ℝ) * Real.exp (A * u y) * mongeAmpereDet u y) := by
    rw [show c * (A * (n : ℝ) * Real.exp (A * u y) * mongeAmpereDet u y) =
      A * (n : ℝ) * (c * Real.exp (A * u y) * mongeAmpereDet u y) by ring]
    have hAn_nn : 0 ≤ A * (n : ℝ) := by
      dsimp only [A]
      exact mul_nonneg (mul_nonneg (div_nonneg (by linarith [le_max_right M_plus 0]) hn_pos.le)
        (Real.rpow_nonneg (by linarith [le_max_left 1 M_w]) _)) hn_pos.le
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_gt.le hd_pos.le) hAn_nn
  exact hAn_prod.trans (hterm.trans hLu_exp)

private lemma barrier_frontier_nonpos
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {u w : EuclideanSpace ℝ (Fin n) → ℝ}
    {A M_u c_bdr : ℝ} (hA_pos : 0 < A) (hc_bdr : 0 < c_bdr)
    (hu_c : ContinuousOn u (closure Ω)) (hu_bdd : ∀ x ∈ Ω, |u x| ≤ M_u)
    (hw_bdr : ∀ z ∈ frontier Ω, c_bdr ≤ w z) :
    ∀ z ∈ frontier Ω, c_bdr * Real.exp (-A * M_u) * Real.exp (A * u z) - w z ≤ 0 := fun z hz ↦ by
  have hne : (nhdsWithin z Ω).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hz)
  have huz : u z ≤ M_u := (abs_le.mp (le_of_tendsto
    ((hu_c z (frontier_subset_closure hz)).abs.mono_left (nhdsWithin_mono z subset_closure))
    (eventually_nhdsWithin_of_forall hu_bdd))).2
  have hexp : c_bdr * Real.exp (-A * M_u) * Real.exp (A * u z) ≤ c_bdr := by
    rw [mul_assoc, ← Real.exp_add]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith))
      hc_bdr.le).trans_eq (mul_one _)
  linarith [hw_bdr z hz]

/-- **Under standard Lean axioms, strong `W^{2,n}` lower bound for power-Abreu equations (`0 ≤ θ <
1 / n`).**
Let `Ω ⊆ ℝⁿ` (`n ≥ 1`) be bounded open, `0 ≤ θ < 1 / n`, `u ∈ C(closure Ω) ∩ C²(Ω)` convex with
`|u| ≤ M_u` and `0 < det D²u` on `Ω`, and `w = (det D²u)^{θ - 1}` continuous on `closure Ω` with
`0 < c_bdr ≤ w` on `frontier Ω` and `w ≤ M_w` on `Ω`. If `wW ∈ W^{2,n}(Ω)` represents `w` with
`L_u wW ≤ M_plus` a.e. on `Ω`, then setting
`A = (max M_plus 0 + 1) / n * (max 1 M_w) ^ (θ / (1 - θ))` yields
`c_bdr * exp (-2 * A * M_u) ≤ w x` for all `x ∈ Ω`. -/
theorem powerAbreu_w_lower_bound_of_wkp
    {n : ℕ} [Fact (1 ≤ (n : ℝ≥0∞))]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {θ M_u c_bdr M_w M_plus : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / (n : ℝ)) (hc_bdr : 0 < c_bdr)
    {u w : EuclideanSpace ℝ (Fin n) → ℝ} (wW : Wkp volume ⟨Ω, hΩ⟩ n 2)
    (hu_c : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hu_bdd : ∀ x ∈ Ω, |u x| ≤ M_u) (hdet : ∀ x ∈ Ω, 0 < mongeAmpereDet u x)
    (hw_c : ContinuousOn w (closure Ω)) (hw_eq : ∀ x ∈ Ω, w x = (mongeAmpereDet u x) ^ (θ - 1))
    (hw_bdr : ∀ z ∈ frontier Ω, c_bdr ≤ w z) (hw_up : ∀ x ∈ Ω, w x ≤ M_w)
    (hwW_val : (Wkp.value 2 wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] w)
    (hwW_pde : ∀ᵐ x ∂volume.restrict Ω,
      strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW x ≤ M_plus) :
    let A : ℝ := (max M_plus 0 + 1) / (n : ℝ) * (max 1 M_w) ^ (θ / (1 - θ))
    ∀ x ∈ Ω, c_bdr * Real.exp (-2 * A * M_u) ≤ w x := by
  intro A
  have hn : 0 < n := pos_of_fact_one_le_natCast
  have hA_pos : 0 < A := mul_pos
    (div_pos (by linarith [le_max_right M_plus 0]) (Nat.cast_pos.mpr hn))
    (Real.rpow_pos_of_pos (by linarith [le_max_left 1 M_w]) _)
  set c : ℝ := c_bdr * Real.exp (-A * M_u)
  have hc_pos : 0 < c := mul_pos hc_bdr (Real.exp_pos _)
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ c * Real.exp (A * u y) - w y
  have hv_cont : ContinuousOn v (closure Ω) :=
    (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hu_c))).sub hw_c
  have hv_bdr : ∀ z ∈ frontier Ω, v z ≤ 0 :=
    barrier_frontier_nonpos hA_pos hc_bdr hu_c hu_bdd hw_bdr
  have hv_nonpos : ∀ x ∈ Ω, v x ≤ 0 := fun x₀ hx₀ ↦ by
    by_contra hgt; push Not at hgt
    set η : ℝ := v x₀ / 2
    let G : Set (EuclideanSpace ℝ (Fin n)) := Ω ∩ v ⁻¹' Ioi η
    have hG_open : IsOpen G := (hv_cont.mono subset_closure).isOpen_inter_preimage hΩ isOpen_Ioi
    have hG_sub : G ⊆ Ω := inter_subset_left
    have hx₀_G : x₀ ∈ G := ⟨hx₀, by change η < v x₀; dsimp only [η]; linarith⟩
    have hG_cl_sub : closure G ⊆ Ω := fun z hz ↦ by
      have hz_clΩ : z ∈ closure Ω := closure_mono hG_sub hz
      have hne : (nhdsWithin z G).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
      have hvz_ge : η ≤ v z := ge_of_tendsto
        ((hv_cont z hz_clΩ).mono_left (nhdsWithin_mono z (hG_sub.trans subset_closure)))
        (eventually_nhdsWithin_of_forall fun _ (hy : _ ∈ G) ↦ hy.2.le)
      by_contra hzΩ
      have hη_pos : 0 < η := half_pos hgt
      linarith [hv_bdr z ⟨hz_clΩ, by rwa [hΩ.interior_eq]⟩]
    have hG_fr_le : ∀ z ∈ frontier G, v z ≤ η := fun z hz ↦ by
      by_contra hlt; push Not at hlt
      exact (by have := hz.2; rwa [hG_open.interior_eq] at this : z ∉ G) ⟨hG_cl_sub hz.1, hlt⟩
    let OmegaG : Opens (EuclideanSpace ℝ (Fin n)) := ⟨G, hG_open⟩
    have hexp_cd : ContDiffOn ℝ 2 (fun y ↦ c * Real.exp (A * u y)) Ω :=
      contDiffOn_const.mul
        ((Real.contDiff_exp (n := 2)).comp_contDiffOn (contDiffOn_const.mul hu_cd))
    obtain ⟨eW, heW⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
      (Omega := OmegaG) (p := (n : ℝ≥0∞)) 2 hΩ hexp_cd
      (hΩb.isCompact_closure.of_isClosed_subset isClosed_closure (closure_mono hG_sub))
      subset_closure hG_cl_sub
    let wWG : Wkp volume OmegaG n 2 := Wkp.restrictL (U := OmegaG) (Omega := ⟨Ω, hΩ⟩) hG_sub 2 wW
    let vW : Wkp volume OmegaG n 2 := eW - wWG
    have hvW_val : (Wkp.value 2 vW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict G] v := by
      have hsub : Wkp.value 2 vW = Wkp.value 2 eW - Wkp.value 2 wWG := by
        rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
      filter_upwards [hsub ▸ Lp.coeFn_sub (Wkp.value 2 eW) (Wkp.value 2 wWG), heW,
        (Wkp.value_restrictL_ae (U := OmegaG) (Omega := ⟨Ω, hΩ⟩) hG_sub 2 wW).trans
          (ae_restrict_of_ae_restrict_of_subset hG_sub hwW_val)] with y hs he hw_y
      simp only [v, Pi.sub_apply] at hs ⊢; rw [hs, he, hw_y]
    have hwG_pde : ∀ᵐ y ∂volume.restrict G,
        strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wWG y ≤ M_plus := by
      filter_upwards
        [Wkp.iteratedGradient_restrictL_ae (U := OmegaG) (Omega := ⟨Ω, hΩ⟩) hG_sub 1 wW,
        ae_restrict_of_ae_restrict_of_subset hG_sub hwW_pde] with y hgrad hpde
      rwa [show strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wWG y =
        strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW y by
          simp only [strongNonDivergenceOp_apply, Pi.zero_apply, inner_zero_left, zero_mul,
            add_zero]; dsimp only [wWG]; rw [hgrad]]
    have hvW_pde : ∀ᵐ y ∂volume.restrict G,
        (0 : ℝ) ≤ strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 vW y := by
      filter_upwards [ae_restrict_mem hG_open.measurableSet,
        strongNonDivergenceOp_sub_ae' (mongeAmpereCofactor u) eW wWG,
        strongNonDivergenceOp_ae_eq_nonDivergenceOp_of_contDiffOn (mongeAmpereCofactor u) 0 0
          eW (hexp_cd.mono hG_sub) heW, hwG_pde] with y hyG hsub he_op hw_op
      rw [hsub, he_op]
      have hgt_y : w y < c * Real.exp (A * u y) := by
        have h1 : η < c * Real.exp (A * u y) - w y := hyG.2
        have h2 : 0 < η := half_pos hgt
        linarith
      linarith [le_max_left M_plus 0,
        powerAbreu_lower_pde_bound hn hΩ (M_plus := M_plus) hθ0 hθ1 hc_pos hu_conv hu_cd
          (hG_sub hyG) (hdet y (hG_sub hyG)) (hw_eq y (hG_sub hyG)) (hw_up y (hG_sub hyG)) hgt_y]
    have hΓG_meas : volume.restrict (upperContactSet v G) ≤ volume.restrict G :=
      Measure.restrict_mono (fun _ hy ↦ upperContactSet_subset hy) le_rfl
    have habp := le_add_mul_eLpNorm_negPart_div_det_rpow_of_wkp (Ω := OmegaG)
      (a := mongeAmpereCofactor u) (f := 0) (m := η) (p := (n : ℝ≥0∞))
      (hΩb.subset hG_sub) (by rw [Fintype.card_fin]) vW
      (hv_cont.mono (closure_mono hG_sub)) hvW_val
      (ae_mono hΓG_meas ((ae_restrict_mem hG_open.measurableSet).mono fun p hp ↦
        mongeAmpereCofactor_posDef_of_convexOn hΩ hu_conv hu_cd (hG_sub hp) (hdet p (hG_sub hp))))
      (ae_mono hΓG_meas (by
        filter_upwards [ae_restrict_mem hG_open.measurableSet, hvW_pde] with p hp hpde
        rw [Pi.zero_apply, ← strongNonDivergenceOp_eq_sum_iteratedGradient_of_isSymm vW
          (mongeAmpereCofactor_isSymm (hu_cd.contDiffAt (hΩ.mem_nhds (hG_sub hp))))]
        exact hpde))
      (by simp) hG_fr_le hx₀_G
    simp only [Pi.zero_apply, negPart_zero, zero_div] at habp
    rw [show (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) = 0 from rfl, eLpNorm_zero,
      ENNReal.toReal_zero, mul_zero, add_zero] at habp
    dsimp only [η] at habp; linarith
  intro x hx
  have hux : -M_u ≤ u x := (abs_le.mp (hu_bdd x hx)).1
  refine (?_ : c_bdr * Real.exp (-2 * A * M_u) ≤ c * Real.exp (A * u x)).trans
    (by have := hv_nonpos x hx; dsimp only [v] at this; linarith)
  dsimp only [c]; rw [mul_assoc c_bdr, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hc_bdr.le

/-- **Under standard Lean axioms, classical `C²` lower bound for power-Abreu equations (`0 ≤ θ < 1
/ n`).**
Direct classical counterpart of `powerAbreu_w_lower_bound_of_wkp` for `w ∈ C(closure Ω) ∩ C²(Ω)`
satisfying `L_u w ≤ M_plus` pointwise on `Ω`, requiring no Sobolev hypothesis. -/
theorem powerAbreu_w_lower_bound_of_c2
    {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {θ M_u c_bdr M_w M_plus : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / (n : ℝ)) (hc_bdr : 0 < c_bdr)
    {u w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_c : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hu_bdd : ∀ x ∈ Ω, |u x| ≤ M_u) (hdet : ∀ x ∈ Ω, 0 < mongeAmpereDet u x)
    (hw_c : ContinuousOn w (closure Ω)) (hw_cd : ContDiffOn ℝ 2 w Ω)
    (hw_eq : ∀ x ∈ Ω, w x = (mongeAmpereDet u x) ^ (θ - 1))
    (hw_bdr : ∀ z ∈ frontier Ω, c_bdr ≤ w z) (hw_up : ∀ x ∈ Ω, w x ≤ M_w)
    (hw_pde : ∀ x ∈ Ω, nonDivergenceOp (mongeAmpereCofactor u) 0 0 w x ≤ M_plus) :
    let A : ℝ := (max M_plus 0 + 1) / (n : ℝ) * (max 1 M_w) ^ (θ / (1 - θ))
    ∀ x ∈ Ω, c_bdr * Real.exp (-2 * A * M_u) ≤ w x := by
  intro A
  have hA_pos : 0 < A := mul_pos
    (div_pos (by linarith [le_max_right M_plus 0]) (Nat.cast_pos.mpr hn))
    (Real.rpow_pos_of_pos (by linarith [le_max_left 1 M_w]) _)
  set c : ℝ := c_bdr * Real.exp (-A * M_u)
  have hc_pos : 0 < c := mul_pos hc_bdr (Real.exp_pos _)
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ c * Real.exp (A * u y) - w y
  have hv_cont : ContinuousOn v (closure Ω) :=
    (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hu_c))).sub hw_c
  have hv_bdr : ∀ z ∈ frontier Ω, v z ≤ 0 :=
    barrier_frontier_nonpos hA_pos hc_bdr hu_c hu_bdd hw_bdr
  intro x hx
  obtain ⟨yStar, hyStar_cl, hyStar_max⟩ :=
    hΩb.isCompact_closure.exists_isMaxOn ⟨x, subset_closure hx⟩ hv_cont
  have hv_max_nonpos : v yStar ≤ 0 := by
    by_cases hyΩ : yStar ∈ Ω
    · by_contra hpos; push Not at hpos
      have hd_pos : 0 < mongeAmpereDet u yStar := hdet yStar hyΩ
      have hU_pd := mongeAmpereCofactor_posDef_of_convexOn hΩ hu_conv hu_cd hyΩ hd_pos
      have hexp_at : ContDiffAt ℝ 2 (fun y ↦ c * Real.exp (A * u y)) yStar :=
        contDiffAt_const.mul ((Real.contDiff_exp (n := 2)).contDiffAt.comp yStar
          (contDiffAt_const.mul (hu_cd.contDiffAt (hΩ.mem_nhds hyΩ))))
      have hv_at : ContDiffAt ℝ 2 v yStar := hexp_at.sub (hw_cd.contDiffAt (hΩ.mem_nhds hyΩ))
      have hLv_pos : 0 < nonDivergenceOp (mongeAmpereCofactor u) 0 0 v yStar := by
        rw [show v = (fun z ↦ c * Real.exp (A * u z)) - w from rfl,
          nonDivergenceOp_sub (mongeAmpereCofactor u) 0 0 hexp_at
            (hw_cd.contDiffAt (hΩ.mem_nhds hyΩ))]
        linarith [hw_pde yStar hyΩ, le_max_left M_plus 0,
          powerAbreu_lower_pde_bound hn hΩ (M_plus := M_plus) hθ0 hθ1 hc_pos hu_conv hu_cd hyΩ
            hd_pos (hw_eq yStar hyΩ) (hw_up yStar hyΩ) (by dsimp only [v] at hpos; linarith)]
      refine (not_isLocalMax_of_sum_mul_fderiv_fderiv_add_fderiv_pos (v := 0)
        (fun ξ ↦ by simpa [Matrix.toQuadraticForm'_apply, star_trivial] using
          (Matrix.posSemidef_iff_dotProduct_mulVec.mp hU_pd.posSemidef).2 (WithLp.ofLp ξ))
        hv_at (by simpa [nonDivergenceOp_apply] using hLv_pos)
        (hyStar_max.isLocalMax (Filter.mem_of_superset (hΩ.mem_nhds hyΩ) subset_closure))).elim
    · exact hv_bdr yStar ⟨hyStar_cl, by rwa [hΩ.interior_eq]⟩
  have hux : -M_u ≤ u x := (abs_le.mp (hu_bdd x hx)).1
  refine (?_ : c_bdr * Real.exp (-2 * A * M_u) ≤ c * Real.exp (A * u x)).trans
    (by have := (hyStar_max (subset_closure hx)).trans hv_max_nonpos; dsimp only [v] at this
        linarith)
  dsimp only [c]; rw [mul_assoc c_bdr, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hc_bdr.le

end PowerAbreuBounds

/-! ### Section 5: Concrete (under standard Lean axioms) unit-ball witness -/

section Witness

/-- **Under standard Lean axioms, unit-ball witness**: on `Ω = ball 0 1 ⊆ ℝⁿ` (`n ≥ 1`), the
radial Monge–Ampère bowl
`u = mongeAmpereBowl 1 0 1` satisfies `IsUniformlyConvexDomainOfClass ⊤ Ω`, `mongeAmpereDet u = 1`,
`mongeAmpereCofactor u = 1`, `u = 0` on `frontier Ω`, constant `w = 1` in `W^{2,n}(Ω)` satisfies
`L_u w = 0` with `w = (det D²u)^{θ - 1}`, and `u` itself represents a `W^{2,s}(Ω)` strong solution
of `L_u u = n` with `u = 0` on `frontier Ω`. -/
theorem mongeAmpere_dirichlet_unitBall_witness {n : ℕ} (hn : 0 < n) (θ : ℝ)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] :
    let Ω : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1
    let u : EuclideanSpace ℝ (Fin n) → ℝ := mongeAmpereBowl 1 0 1
    IsUniformlyConvexDomainOfClass ⊤ Ω ∧
      ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧ ConvexOn ℝ Ω u ∧
      (∀ z ∈ frontier Ω, u z = 0) ∧
      (∀ x ∈ Ω, mongeAmpereDet u x = 1) ∧
      (∀ x ∈ Ω, mongeAmpereCofactor u x = 1) ∧
      (∀ x ∈ Ω, (mongeAmpereDet u x) ^ (θ - 1) = 1) ∧
      (∀ x ∈ Ω, linearizedMongeAmpereDriftOp u 0 u x = (n : ℝ)) ∧
      (∃ uW : Wkp volume ⟨Ω, isOpen_ball⟩ s 2,
        (Wkp.value 2 uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u ∧
        strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 uW =ᵐ[volume.restrict Ω]
          fun _ ↦ (n : ℝ)) := by
  intro Ω u
  have hu_eq : u = mongeAmpereParaboloid 1 0 0 (-(1 / 2 : ℝ)) := by
    simpa using mongeAmpereBowl_eq_mongeAmpereParaboloid (1 : ℝ) (0 : EuclideanSpace ℝ (Fin n)) 1
  have hu_cd : ContDiff ℝ ⊤ u := hu_eq ▸ contDiff_mongeAmpereParaboloid 1 0 0 _
  have hu_conv : ConvexOn ℝ Ω u := hu_eq ▸
    (convexOn_mongeAmpereParaboloid zero_le_one 0 0 _).subset (subset_univ Ω) (convex_ball 0 1)
  have hu_det : ∀ x ∈ Ω, mongeAmpereDet u x = 1 := fun x _ ↦ by
    simpa only [u, one_pow] using mongeAmpereDet_mongeAmpereBowl (1 : ℝ)
      (0 : EuclideanSpace ℝ (Fin n)) 1 x
  have hu_cof : ∀ x ∈ Ω, mongeAmpereCofactor u x = 1 := fun x _ ↦ by
    simpa only [u, one_pow, one_smul] using mongeAmpereCofactor_mongeAmpereBowl (1 : ℝ)
      (0 : EuclideanSpace ℝ (Fin n)) 1 x
  have hu_lin : ∀ x ∈ Ω, linearizedMongeAmpereDriftOp u 0 u x = (n : ℝ) := fun x hx ↦ by
    rw [linearizedMongeAmpereDriftOp_eq_trace_add_inner u 0 (hu_cd.contDiffAt.of_le le_top),
      Pi.zero_apply, inner_zero_left, add_zero, hu_cof x hx, one_mul,
      mongeAmpereHessian_mongeAmpereBowl, one_smul, Matrix.trace_one, Fintype.card_fin]
  obtain ⟨uW, huW⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := ⟨Ω, isOpen_ball⟩) (p := s) 2 isOpen_univ (hu_cd.of_le le_top).contDiffOn
    (isBounded_ball.isCompact_closure) subset_closure (subset_univ _)
  refine ⟨isUniformlyConvexDomainOfClass_ball hn ⊤ 0 zero_lt_one, hu_cd.continuous.continuousOn,
    (hu_cd.of_le le_top).contDiffOn, hu_conv,
    fun z hz ↦ mongeAmpereBowl_eq_zero_of_mem_sphere
      (frontier_ball (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero ▸ hz),
    hu_det, hu_cof, fun x hx ↦ by rw [hu_det x hx, Real.one_rpow], hu_lin, uW, huW, ?_⟩
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
    strongNonDivergenceOp_ae_eq_nonDivergenceOp_of_contDiffOn (mongeAmpereCofactor u) 0 0 uW
      (hu_cd.of_le le_top).contDiffOn huW] with x hx heq
  rw [heq]; exact (linearizedMongeAmpereDriftOp_apply u 0 u x).symm.trans (hu_lin x hx)

end Witness

end TauCeti.PDE
