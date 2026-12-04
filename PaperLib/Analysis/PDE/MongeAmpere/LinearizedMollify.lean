module

public import PaperLib.Analysis.PDE.MongeAmpere.LinearizedBarrier

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.FDeriv.Hessian.Piola
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.MaximumPrinciple.Weak
import TauCeti.Analysis.PDE.Regularity.Smooth
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Smooth Mollification, Piola Integration by Parts, and Classical Dirichlet Solver

Under standard Lean axioms, analytical infrastructure for smooth approximation and divergence-form
PDE methods on
linearized Monge–Ampère operators `L_{u, 0} v = tr(cof(D²u) D²v)`:

* **Section 1 (Classical comparison principle)**: any `C²(D) ∩ C(closure D)` supersolution
  (`L_{u, 0} v ≤ 0` on `D`, `0 ≤ v` on `frontier D`) is nonnegative on `closure D`.
* **Section 2 (Piola identity and integration by parts)**: for `u ∈ C³(U)` and `v ∈ C²(U)`, the
  rows of `mongeAmpereCofactor u` are divergence-free and for every compactly supported
  `η ∈ C¹_c(U)`,
  `∫_U ⟨∇η, cof(D²u) ∇v⟩ = -∫_U η * L_{u, 0} v`.
* **Section 3 (Smooth `C²` approximation of convex Monge–Ampère potentials)**: on any compact
  subset `K ⊆ Ω` of an open domain, a convex `C²` potential `u` with `lam ≤ det D²u ≤ Lam` admits
  smooth approximants `u_k ∈ C^∞(ℝⁿ)` converging uniformly on a compact neighborhood of `K` in
  `u`, `∇u`, `D²u`, `det D²u`, and `cof D²u`, with strictly positive-definite Hessian.
* **Section 4 (Classical zero-boundary Dirichlet solver with linear barrier decay)**: on any
  bounded open `D` admitting a `C²` strict subsolution barrier `ρ` (`ρ < 0` on `D`, `ρ = 0` on
  `frontier D`, `L_{u, 0} ρ ≥ c_D > 0`), for smooth `u` and `F` on a neighborhood of `closure D`,
  there exists a unique `w ∈ C^∞(D) ∩ C(closure D)` solving `L_{u, 0} w = F` on `D`, `w = 0` on
  `frontier D`, with `|w x| ≤ (M_F / c_D) * (-ρ x)` on `D`.
-/

public section

noncomputable section

open PaperLib.PDE (det_mongeAmpereHessian dotProduct_mongeAmpereHessian_mulVec mongeAmpereCofactor
  mongeAmpereCofactor_apply mongeAmpereCofactor_isSymm mongeAmpereCofactor_posDef mongeAmpereDet
  mongeAmpereHessian mongeAmpereHessian_apply mongeAmpereHessian_isSymm
  mongeAmpereHessian_posSemidef_of_convexOn uniformlyEllipticOn_hessian_and_cofactor_of_bounds)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix _root_.MeasureTheory Metric Module Set
open TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Section 1: Classical maximum and comparison principles -/

/-- If `A` and `B` are real symmetric positive-semidefinite matrices, then `tr(A B) ≥ 0`. -/
private lemma trace_mul_nonneg_of_posSemidef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  have hAh : A.IsHermitian := hA.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hAh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hspec : A = U * Matrix.diagonal hAh.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hAh.spectral_theorem
  have htr : (A * B).trace =
      ∑ i : Fin n, hAh.eigenvalues i * (star U * B * U) i i := by
    calc (A * B).trace
        = (U * Matrix.diagonal hAh.eigenvalues * star U * B).trace :=
          congrArg (fun M ↦ (M * B).trace) hspec
      _ = ((U * Matrix.diagonal hAh.eigenvalues) * (star U * B)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((star U * B) * (U * Matrix.diagonal hAh.eigenvalues)).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((star U * B * U) * Matrix.diagonal hAh.eigenvalues).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal hAh.eigenvalues * (star U * B * U)).trace :=
          Matrix.trace_mul_comm _ _
      _ = ∑ i : Fin n, hAh.eigenvalues i * (star U * B * U) i i := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [htr]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hA.eigenvalues_nonneg i) ?_
  have hdiag : (star U * B * U) i i = star (Uᵀ i) ⬝ᵥ (B *ᵥ Uᵀ i) := by
    simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.star_apply,
      Matrix.transpose_apply, star_trivial, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdiag]
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 (Uᵀ i)

/-- A `C²` function at a local interior minimum has positive-semidefinite Euclidean Hessian. -/
private lemma mongeAmpereHessian_posSemidef_of_isMinOn {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hDo : IsOpen D)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiffOn ℝ 2 w D)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ D) (hmin : IsMinOn w D x₀) :
    (mongeAmpereHessian w x₀).PosSemidef := by
  have hx₀_at : ContDiffAt ℝ 2 w x₀ := hw.contDiffAt (hDo.mem_nhds hx₀)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (mongeAmpereHessian_isSymm hx₀_at).eq, fun ξ ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ξ
  have hv_eq : star ξ ⬝ᵥ (mongeAmpereHessian w x₀ *ᵥ ξ) =
      fderiv ℝ (fderiv ℝ w) x₀ v v := by
    simpa [v, star_trivial] using dotProduct_mongeAmpereHessian_mulVec w x₀ v v
  rw [hv_eq]
  -- Consider `g(t) = w(x₀ + t v)`, which has a local minimum at `t = 0`.
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₀ + t • v
  let g : ℝ → ℝ := w ∘ γ
  have hγ_cd : ContDiff ℝ 2 γ :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ_deriv : ∀ t, HasDerivAt γ v t := fun t ↦ by
    simpa [γ] using (hasDerivAt_const t x₀).fun_add ((hasDerivAt_id t).smul_const v)
  have hg_deriv1 : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt g (fderiv ℝ w (γ t) v) t := by
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ D :=
      (hγ_cd.continuous.continuousAt.tendsto.eventually (by
        simpa [γ] using hDo.mem_nhds hx₀))
    filter_upwards [hmem] with t ht
    have hda : DifferentiableAt ℝ w (γ t) :=
      (hw.contDiffAt (hDo.mem_nhds ht)).differentiableAt two_ne_zero
    exact hda.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hg_d1 : deriv g =ᶠ[𝓝 (0 : ℝ)] fun t ↦ fderiv ℝ w (γ t) v :=
    hg_deriv1.mono fun t ht ↦ ht.deriv
  have hg_d2 : HasDerivAt (fun t ↦ fderiv ℝ w (γ t) v) (fderiv ℝ (fderiv ℝ w) x₀ v v) 0 := by
    have hfd_at : DifferentiableAt ℝ (fderiv ℝ w) x₀ :=
      (hx₀_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have h0 : γ 0 = x₀ := by simp [γ]
    have hcomp := (h0 ▸ hfd_at).hasFDerivAt.comp_hasDerivAt 0 (hγ_deriv 0)
    have heval := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 hcomp
    simpa [Function.comp_def, h0] using heval
  have hg_d2' : HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ w) x₀ v v) 0 :=
    hg_d2.congr_of_eventuallyEq hg_d1
  have hloc_min : IsLocalMin g 0 := by
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ D :=
      hγ_cd.continuous.continuousAt.tendsto.eventually (by simpa [γ] using hDo.mem_nhds hx₀)
    filter_upwards [hmem] with t ht
    simpa [g, γ] using hmin ht
  have hg'_zero : deriv g 0 = 0 := hloc_min.deriv_eq_zero
  -- If `g''(0) < 0`, then `g(t) < g(0)` for small `t > 0`, contradicting `IsLocalMin g 0`.
  by_contra hlt
  push Not at hlt
  have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), deriv g t < 0 := by
    have hslope := hg_d2'.tendsto_slope_zero_right
    have hneg_sl : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (deriv g t - deriv g 0) < 0 := by
      simpa only [zero_add] using hslope.eventually (Iio_mem_nhds hlt)
    filter_upwards [hneg_sl, self_mem_nhdsWithin] with t ht (htpos : 0 < t)
    rw [hg'_zero, sub_zero, smul_eq_mul] at ht
    by_contra hge
    push Not at hge
    have : 0 ≤ t⁻¹ * deriv g t := mul_nonneg (inv_nonneg.mpr htpos.le) hge
    linarith
  obtain ⟨δ, hδ, hδ_neg⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hneg)
  obtain ⟨δ₁, hδ₁, hδ₁_min⟩ := Metric.eventually_nhds_iff.mp hloc_min
  obtain ⟨δ₂, hδ₂, hδ₂_d1⟩ := Metric.eventually_nhds_iff.mp hg_deriv1
  set r : ℝ := min (min δ δ₁) δ₂ / 2
  have hr_pos : 0 < r := by positivity
  have hcont_g : ContinuousOn g (Icc 0 r) := fun t ht ↦ by
    have htd : dist t 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 (by simp only [r]; linarith [min_le_right (min δ δ₁) δ₂])
    exact (hδ₂_d1 htd).continuousAt.continuousWithinAt
  have hdiff_g : DifferentiableOn ℝ g (Ioo 0 r) := fun t ht ↦ by
    have htd : dist t 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]
      exact lt_trans ht.2 (by simp only [r]; linarith [min_le_right (min δ δ₁) δ₂])
    exact (hδ₂_d1 htd).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope g hr_pos hcont_g hdiff_g
  have hc_lt_δ : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hc.1.le]
    exact lt_trans hc.2 (by
      simp only [r]
      have := min_le_left (min δ δ₁) δ₂
      have := min_le_left δ δ₁
      linarith)
  have hdc_neg : deriv g c < 0 := hδ_neg hc_lt_δ hc.1
  have hr_lt_δ₁ : dist r 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr_pos.le]
    simp only [r]
    have := min_le_left (min δ δ₁) δ₂
    have := min_le_right δ δ₁
    linarith
  have hgr_ge : g 0 ≤ g r := hδ₁_min hr_lt_δ₁
  have hslope_nn : 0 ≤ (g r - g 0) / (r - 0) := div_nonneg (sub_nonneg.mpr hgr_ge) (by linarith)
  linarith

/-- **Classical maximum principle for `L_{u, 0}`.**
On a bounded open set `D ⊆ ℝⁿ` (`n ≥ 1`), if `u ∈ C²(D)` has positive-definite Hessian on `D`,
and `v ∈ C(closure D) ∩ C²(D)` satisfies `0 ≤ v` on `frontier D` and `L_{u, 0} v ≤ 0` on `D`,
then `0 ≤ v` on `closure D`. -/
theorem nonneg_of_linearizedMongeAmpereDriftOp_nonpos {n : ℕ} (hn : 1 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_pd : ∀ x ∈ D, (mongeAmpereHessian u x).PosDef)
    (hv_cont : ContinuousOn v (closure D)) (hv_cd : ContDiffOn ℝ 2 v D)
    (hv_fr : ∀ z ∈ frontier D, 0 ≤ v z)
    (hv_op : ∀ x ∈ D, linearizedMongeAmpereDriftOp u 0 v x ≤ 0) :
    ∀ x ∈ closure D, 0 ≤ v x := by
  obtain ⟨R, hR_pos, hD_ball⟩ := hDb.subset_ball_lt 0 0
  have hcl_ball : closure D ⊆ closedBall 0 R :=
    closure_minimal (hD_ball.trans ball_subset_closedBall) isClosed_closedBall
  intro x hx
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := ε / (R ^ 2 + 1)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  let q : EuclideanSpace ℝ (Fin n) → ℝ := TauCeti.mongeAmpereParaboloid 2 0 0 0
  have hq_val : ∀ z, q z = ‖z‖ ^ 2 := fun z ↦ by
    simp only [q, TauCeti.mongeAmpereParaboloid_apply, sub_zero, zero_apply, add_zero]
    ring
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ v z - δ * q z
  have hq_cd : ContDiff ℝ 2 q := (TauCeti.contDiff_mongeAmpereParaboloid 2 0 0 0).of_le le_top
  have hw_cont : ContinuousOn w (closure D) :=
    hv_cont.sub (continuousOn_const.mul hq_cd.continuous.continuousOn)
  obtain ⟨x₀, hx₀_cl, hx₀_min⟩ :=
    hDb.isCompact_closure.exists_isMinOn ⟨x, hx⟩ hw_cont
  have hx₀_notD : x₀ ∉ D := fun hx₀_D ↦ by
    have hw_cd : ContDiffOn ℝ 2 w D := hv_cd.sub (contDiffOn_const.mul hq_cd.contDiffOn)
    have hHw_psd : (mongeAmpereHessian w x₀).PosSemidef :=
      mongeAmpereHessian_posSemidef_of_isMinOn hDo hw_cd hx₀_D
        (fun z hz ↦ hx₀_min (subset_closure hz))
    have hCof_pd : (mongeAmpereCofactor u x₀).PosDef :=
      mongeAmpereCofactor_posDef (hu_pd x₀ hx₀_D)
    have hLw_nn : 0 ≤ linearizedMongeAmpereDriftOp u 0 w x₀ := by
      rw [linearizedMongeAmpereDriftOp_eq_trace_add_inner u 0
        (hw_cd.contDiffAt (hDo.mem_nhds hx₀_D)), Pi.zero_apply, inner_zero_left, add_zero]
      exact trace_mul_nonneg_of_posSemidef hCof_pd.posSemidef hHw_psd
    have hLw_eq : linearizedMongeAmpereDriftOp u 0 w x₀ =
        linearizedMongeAmpereDriftOp u 0 v x₀ - δ * linearizedMongeAmpereDriftOp u 0 q x₀ := by
      have hv_at := hv_cd.contDiffAt (hDo.mem_nhds hx₀_D)
      have hq_at := hq_cd.contDiffAt (x := x₀)
      have hδq_at : ContDiffAt ℝ 2 (δ • q) x₀ := hq_at.const_smul δ
      have hw_eq : w = v - δ • q := by ext z; simp [w, smul_eq_mul]
      rw [hw_eq, linearizedMongeAmpereDriftOp_sub u 0 hv_at hδq_at,
        linearizedMongeAmpereDriftOp_smul u 0 δ q x₀]
    have hLq : linearizedMongeAmpereDriftOp u 0 q x₀ =
        2 * (mongeAmpereCofactor u x₀).trace :=
      linearizedMongeAmpereDriftOp_paraboloid u 0 x₀
    have htr_pos : 0 < (mongeAmpereCofactor u x₀).trace := by
      rw [Matrix.trace]
      refine Finset.sum_pos (fun i _ ↦ ?_) (Finset.univ_nonempty_iff.mpr
        (Fin.pos_iff_nonempty.mp (by omega)))
      have hne : (Pi.single i (1 : ℝ) : Fin n → ℝ) ≠ 0 := by
        intro h0
        have := congr_fun h0 i
        simp at this
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hCof_pd).2 hne
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply, star_trivial] using hpos
    have hv_le0 := hv_op x₀ hx₀_D
    have hmul_pos : 0 < δ * (2 * (mongeAmpereCofactor u x₀).trace) := by positivity
    rw [hLq] at hLw_eq
    linarith
  have hx₀_fr : x₀ ∈ frontier D := hDo.frontier_eq.symm ▸ ⟨hx₀_cl, hx₀_notD⟩
  have hwx₀_le : w x₀ ≤ w x := hx₀_min hx
  have hnorm_x₀ : ‖x₀‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hcl_ball hx₀_cl
  have hq_x₀ : q x₀ ≤ R ^ 2 := by rw [hq_val]; gcongr
  have hq_x_nn : 0 ≤ q x := by rw [hq_val]; positivity
  have hv_x₀ : 0 ≤ v x₀ := hv_fr x₀ hx₀_fr
  have hδR : δ * R ^ 2 < ε := by
    simp only [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have h1 : R ^ 2 < R ^ 2 + 1 := by linarith
    exact mul_lt_mul_of_pos_left h1 hε
  have h1 : δ * q x₀ ≤ δ * R ^ 2 := mul_le_mul_of_nonneg_left hq_x₀ hδ_pos.le
  have h2 : 0 ≤ δ * q x := mul_nonneg hδ_pos.le hq_x_nn
  simp only [w] at hwx₀_le
  linarith

/-- **Classical comparison principle for `L_{u, 0}`**: if `L_{u, 0} v₁ ≥ L_{u, 0} v₂` on `D` and
`v₁ ≤ v₂` on `frontier D`, then `v₁ ≤ v₂` on `closure D`. -/
theorem le_of_linearizedMongeAmpereDriftOp_ge {n : ℕ} (hn : 1 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    {u v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_pd : ∀ x ∈ D, (mongeAmpereHessian u x).PosDef)
    (hv₁_cont : ContinuousOn v₁ (closure D)) (hv₁_cd : ContDiffOn ℝ 2 v₁ D)
    (hv₂_cont : ContinuousOn v₂ (closure D)) (hv₂_cd : ContDiffOn ℝ 2 v₂ D)
    (hfr : ∀ z ∈ frontier D, v₁ z ≤ v₂ z)
    (hop : ∀ x ∈ D, linearizedMongeAmpereDriftOp u 0 v₂ x ≤ linearizedMongeAmpereDriftOp u 0 v₁ x) :
    ∀ x ∈ closure D, v₁ x ≤ v₂ x := fun x hx ↦ by
  have hnn := nonneg_of_linearizedMongeAmpereDriftOp_nonpos hn hDo hDb hu_pd
    (hv₂_cont.sub hv₁_cont) (hv₂_cd.sub hv₁_cd)
    (fun z hz ↦ sub_nonneg.mpr (hfr z hz))
    (fun y hy ↦ by
      rw [linearizedMongeAmpereDriftOp_sub u 0
        (hv₂_cd.contDiffAt (hDo.mem_nhds hy)) (hv₁_cd.contDiffAt (hDo.mem_nhds hy))]
      exact sub_nonpos.mpr (hop y hy))
    x hx
  simp only [Pi.sub_apply] at hnn
  linarith

/-! ### Section 2: Smoothness of the cofactor field and Piola integration by parts -/

/-- Entrywise smoothness of the Monge–Ampère Hessian matrix on an open set. -/
theorem contDiffOn_mongeAmpereHessian_entry {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {m : WithTop ℕ∞}
    (hu : ContDiffOn ℝ (m + 2) u U) (i j : Fin n) :
    ContDiffOn ℝ m (fun x ↦ mongeAmpereHessian u x i j) U := by
  have h1 : ContDiffOn ℝ (m + 1) (fderiv ℝ u) U :=
    hu.fderiv_of_isOpen hUo (by rw [add_assoc]; exact le_rfl)
  have h2 : ContDiffOn ℝ m (fderiv ℝ (fderiv ℝ u)) U :=
    h1.fderiv_of_isOpen hUo le_rfl
  have heq : (fun x ↦ mongeAmpereHessian u x i j) =
      fun x ↦ fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    ext x; exact mongeAmpereHessian_apply u x i j
  rw [heq]
  exact (h2.clm_apply contDiffOn_const).clm_apply contDiffOn_const

/-- Entrywise smoothness of the Monge–Ampère cofactor matrix on an open set. -/
theorem contDiffOn_mongeAmpereCofactor_entry {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {m : WithTop ℕ∞}
    (hu : ContDiffOn ℝ (m + 2) u U) (i j : Fin n) :
    ContDiffOn ℝ m (fun x ↦ mongeAmpereCofactor u x i j) U := by
  have hH := fun a b ↦ contDiffOn_mongeAmpereHessian_entry hUo hu a b
  have heq : (fun x ↦ mongeAmpereCofactor u x i j) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin n,
          (if σ k = j then ((Pi.single i (1 : ℝ) : Fin n → ℝ) k)
            else mongeAmpereHessian u x (σ k) k) := by
    ext x
    rw [mongeAmpereCofactor_apply, Matrix.adjugate_apply, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    by_cases hk : σ k = j
    · simp [hk, Matrix.updateRow_self]
    · simp [hk, Matrix.updateRow_ne]
  rw [heq]
  refine ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul (contDiffOn_prod fun k _ ↦ ?_)
  by_cases hk : σ k = j
  · simpa [hk] using contDiffOn_const
  · simpa [hk] using hH (σ k) k

/-- Matrix-valued continuity of `mongeAmpereCofactor u` on an open set where `u ∈ C²`. -/
private theorem continuousOn_mongeAmpereCofactor {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u U) :
    ContinuousOn (mongeAmpereCofactor u) U := by
  change ContinuousOn (fun x i j ↦ mongeAmpereCofactor u x i j) U
  rw [continuousOn_pi]
  intro i
  rw [continuousOn_pi]
  intro j
  have hu0 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 2) u U := by simpa using hu
  exact (contDiffOn_mongeAmpereCofactor_entry (m := 0) hUo hu0 i j).continuousOn

/-- At every `C³` point of `u`, the rows of `mongeAmpereCofactor u` are divergence-free. -/
theorem sum_fderiv_mongeAmpereCofactor_eq_zero {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 3 u x) (i : Fin n) :
    ∑ j : Fin n, fderiv ℝ (fun y ↦ mongeAmpereCofactor u y i j) x (EuclideanSpace.single j 1) =
      0 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hpiola := b.sum_fderiv_adjugate_hessianOperator_eq_zero hu i
  have hmat : ∀ᶠ y in 𝓝 x,
      LinearMap.toMatrix b.toBasis b.toBasis (TauCeti.hessianOperator u y).toLinearMap =
        mongeAmpereHessian u y := by
    filter_upwards [hu.eventually (by norm_num)] with y hy
    ext k l
    rw [b.toMatrix_hessianOperator_apply, mongeAmpereHessian_apply]
    simp only [b, EuclideanSpace.basisFun_apply]
    exact hy.isSymmSndFDerivAt (by norm_num) _ _
  have hcongr : ∀ j : Fin n,
      fderiv ℝ (fun y ↦ mongeAmpereCofactor u y i j) x (EuclideanSpace.single j 1) =
      fderiv ℝ (fun y ↦ (LinearMap.toMatrix b.toBasis b.toBasis
        (TauCeti.hessianOperator u y).toLinearMap).adjugate i j) x (b j) := fun j ↦ by
    have hev : (fun y ↦ mongeAmpereCofactor u y i j) =ᶠ[𝓝 x]
        fun y ↦ (LinearMap.toMatrix b.toBasis b.toBasis
          (TauCeti.hessianOperator u y).toLinearMap).adjugate i j := by
      filter_upwards [hmat] with y hy
      rw [mongeAmpereCofactor_apply, hy]
    rw [hev.fderiv_eq]
    simp [b, EuclideanSpace.basisFun_apply]
  calc ∑ j : Fin n, fderiv ℝ (fun y ↦ mongeAmpereCofactor u y i j) x (EuclideanSpace.single j 1)
      = ∑ j : Fin n, fderiv ℝ (fun y ↦ (LinearMap.toMatrix b.toBasis b.toBasis
          (TauCeti.hessianOperator u y).toLinearMap).adjugate i j) x (b j) :=
        Finset.sum_congr rfl fun j _ ↦ hcongr j
    _ = 0 := hpiola

/-- **Piola integration by parts on an open set `U`.**
For `u ∈ C³(U)`, `v ∈ C²(U)`, and any compactly supported `η ∈ C¹_c(U)`,
`∫_U ⟨∇η, cof(D²u) ∇v⟩ = -∫_U η * L_{u, 0} v`. -/
theorem setIntegral_matrixBilinearForm_cofactor_eq_neg {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u v η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 3 u U) (hv : ContDiffOn ℝ 2 v U)
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηU : tsupport η ⊆ U) :
    ∫ x in U, matrixBilinearForm (mongeAmpereCofactor u x) (∇ η x) (∇ v x) =
      -∫ x in U, η x * linearizedMongeAmpereDriftOp u 0 v x := by
  classical
  have hu12 : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 2) u U :=
    (show (1 : WithTop ℕ∞) + 2 = 3 by norm_num).symm ▸ hu
  let flux : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦
    η x * ∑ j : Fin n, mongeAmpereCofactor u x i j * fderiv ℝ v x (EuclideanSpace.single j 1)
  have hflux_supp : ∀ i, HasCompactSupport (flux i) := fun i ↦
    hηc.mul_right
  have hflux_tsupp : ∀ i, tsupport (flux i) ⊆ U := fun i ↦
    (tsupport_mul_subset_left (f := η)).trans hηU
  have hflux_cd : ∀ i, ContDiff ℝ 1 (flux i) := fun i ↦ by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · have hη_at : ContDiffAt ℝ 1 η x := hη.contDiffAt
      have hsum_at : ContDiffAt ℝ 1
          (fun y ↦ ∑ j : Fin n,
            mongeAmpereCofactor u y i j * fderiv ℝ v y (EuclideanSpace.single j 1)) x := by
        refine ContDiffAt.sum fun j _ ↦ ?_
        have hcof_at : ContDiffAt ℝ 1 (fun y ↦ mongeAmpereCofactor u y i j) x :=
          (contDiffOn_mongeAmpereCofactor_entry (m := 1) hUo hu12 i j).contDiffAt (hUo.mem_nhds hx)
        have hdv_at : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ v y (EuclideanSpace.single j 1)) x :=
          ((hv.fderiv_of_isOpen hUo (by norm_num)).clm_apply contDiffOn_const).contDiffAt
            (hUo.mem_nhds hx)
        exact hcof_at.mul hdv_at
      exact hη_at.mul hsum_at
    · have hx_not : x ∉ tsupport η := fun h ↦ hx (hηU h)
      have hev : flux i =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hx_not] with y hy
        simp [flux, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  -- Pointwise divergence expansion on `U`.
  have hdiv_pt : ∀ x ∈ U,
      ∑ i : Fin n, fderiv ℝ (flux i) x (EuclideanSpace.single i 1) =
        matrixBilinearForm (mongeAmpereCofactor u x) (∇ η x) (∇ v x) +
        η x * linearizedMongeAmpereDriftOp u 0 v x := fun x hx ↦ by
    have hu_at : ContDiffAt ℝ 3 u x := hu.contDiffAt (hUo.mem_nhds hx)
    have hv_at : ContDiffAt ℝ 2 v x := hv.contDiffAt (hUo.mem_nhds hx)
    have hη_da : DifferentiableAt ℝ η x := (hη.differentiable one_ne_zero).differentiableAt
    have hcof_da : ∀ i j, DifferentiableAt ℝ (fun y ↦ mongeAmpereCofactor u y i j) x := fun i j ↦
      ((contDiffOn_mongeAmpereCofactor_entry (m := 1) hUo hu12 i j).contDiffAt
        (hUo.mem_nhds hx)).differentiableAt one_ne_zero
    have hdv_da : ∀ j, DifferentiableAt ℝ (fun y ↦ fderiv ℝ v y (EuclideanSpace.single j 1)) x :=
      fun j ↦ (((hv.fderiv_of_isOpen hUo (by norm_num)).clm_apply contDiffOn_const).contDiffAt
        (hUo.mem_nhds hx)).differentiableAt one_ne_zero
    have hfd_flux : ∀ i, fderiv ℝ (flux i) x (EuclideanSpace.single i 1) =
        fderiv ℝ η x (EuclideanSpace.single i 1) *
          (∑ j : Fin n, mongeAmpereCofactor u x i j * fderiv ℝ v x (EuclideanSpace.single j 1)) +
        η x * ∑ j : Fin n,
          (fderiv ℝ (fun y ↦ mongeAmpereCofactor u y i j) x (EuclideanSpace.single i 1) *
            fderiv ℝ v x (EuclideanSpace.single j 1) +
           mongeAmpereCofactor u x i j *
            fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
      intro i
      let S_i : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
        ∑ j : Fin n, mongeAmpereCofactor u y i j * fderiv ℝ v y (EuclideanSpace.single j 1)
      have hSi_da : DifferentiableAt ℝ S_i x :=
        DifferentiableAt.fun_sum fun j _ ↦ (hcof_da i j).fun_mul (hdv_da j)
      have hmul := fderiv_fun_mul hη_da hSi_da
      have h1 : fderiv ℝ (flux i) x (EuclideanSpace.single i 1) =
          η x * fderiv ℝ S_i x (EuclideanSpace.single i 1) +
          S_i x * fderiv ℝ η x (EuclideanSpace.single i 1) := by
        simpa [flux, S_i, smul_eq_mul] using
          congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) hmul
      have h2 : fderiv ℝ S_i x (EuclideanSpace.single i 1) =
          ∑ j : Fin n,
            (fderiv ℝ (fun y ↦ mongeAmpereCofactor u y i j) x (EuclideanSpace.single i 1) *
              fderiv ℝ v x (EuclideanSpace.single j 1) +
             mongeAmpereCofactor u x i j *
              fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
        have hsum := fderiv_fun_sum (u := Finset.univ)
          (fun j _ ↦ (hcof_da i j).fun_mul (hdv_da j))
        have hsum_ap := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
          L (EuclideanSpace.single i 1)) hsum
        rw [sum_apply] at hsum_ap
        refine hsum_ap.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
        have hm := fderiv_fun_mul (hcof_da i j) (hdv_da j)
        have hdv_d2 : fderiv ℝ (fun y ↦ fderiv ℝ v y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single i 1) =
            fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
          have hv1 := (hv_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
          rw [fderiv_clm_apply hv1 (differentiableAt_const _)]
          simp
        have hterm := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
          L (EuclideanSpace.single i 1)) hm
        simp only [add_apply, _root_.smul_apply, smul_eq_mul, hdv_d2] at hterm
        rw [hterm]; ring
      rw [h1, h2]
      simp only [S_i]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ hfd_flux i, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hterm1 : ∑ i : Fin n, fderiv ℝ η x (EuclideanSpace.single i 1) *
        (∑ j : Fin n, mongeAmpereCofactor u x i j * fderiv ℝ v x (EuclideanSpace.single j 1)) =
        matrixBilinearForm (mongeAmpereCofactor u x) (∇ η x) (∇ v x) := by
      rw [matrixBilinearForm_apply]
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hηi : (∇ η x) i = fderiv ℝ η x (EuclideanSpace.single i 1) := by
        have h : ⟪∇ η x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
            fderiv ℝ η x (EuclideanSpace.single i 1) := by
          simp only [gradient]; exact InnerProductSpace.toDual_symm_apply
        rw [EuclideanSpace.inner_single_right] at h
        simpa using h
      rw [hηi]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hvj : (∇ v x) j = fderiv ℝ v x (EuclideanSpace.single j 1) := by
        have h : ⟪∇ v x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
            fderiv ℝ v x (EuclideanSpace.single j 1) := by
          simp only [gradient]; exact InnerProductSpace.toDual_symm_apply
        rw [EuclideanSpace.inner_single_right] at h
        simpa using h
      rw [hvj]
    have hpiola_zero : ∑ i : Fin n, ∑ j : Fin n,
        fderiv ℝ (fun y ↦ mongeAmpereCofactor u y i j) x (EuclideanSpace.single i 1) *
          fderiv ℝ v x (EuclideanSpace.single j 1) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← Finset.sum_mul]
      have hsym : ∀ i : Fin n,
          fderiv ℝ (fun y ↦ mongeAmpereCofactor u y i j) x (EuclideanSpace.single i 1) =
          fderiv ℝ (fun y ↦ mongeAmpereCofactor u y j i) x (EuclideanSpace.single i 1) := fun i ↦ by
        have hev : (fun y ↦ mongeAmpereCofactor u y i j) =ᶠ[𝓝 x]
            fun y ↦ mongeAmpereCofactor u y j i := by
          filter_upwards [hu_at.eventually (by norm_num)] with y hy
          exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j)
            (mongeAmpereCofactor_isSymm (hy.of_le (by norm_num))).eq.symm
        exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
          L (EuclideanSpace.single i 1)) hev.fderiv_eq
      rw [Finset.sum_congr rfl fun i _ ↦ hsym i, sum_fderiv_mongeAmpereCofactor_eq_zero hu_at j,
        zero_mul]
    have hterm2 : ∑ i : Fin n, ∑ j : Fin n,
        (fderiv ℝ (fun y ↦ mongeAmpereCofactor u y i j) x (EuclideanSpace.single i 1) *
          fderiv ℝ v x (EuclideanSpace.single j 1) +
         mongeAmpereCofactor u x i j *
          fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
        linearizedMongeAmpereDriftOp u 0 v x := by
      simp_rw [Finset.sum_add_distrib]
      rw [hpiola_zero, zero_add, linearizedMongeAmpereDriftOp_eq_sum_add_inner, Pi.zero_apply,
        inner_zero_left, add_zero]
    rw [hterm1, hterm2]
  -- Integrate `∑ i, ∂_i (flux i)` over `U`, which equals `0` by compact-support divergence theorem.
  have hint_flux : ∀ i, IntegrableOn (fun x ↦ fderiv ℝ (flux i) x (EuclideanSpace.single i 1))
      U volume := fun i ↦
    (TauCeti.integrable_fderiv_apply_of_hasCompactSupport
      (hflux_cd i) (hflux_supp i) _).integrableOn
  have hzero_sum : ∫ x in U, ∑ i : Fin n, fderiv ℝ (flux i) x (EuclideanSpace.single i 1) = 0 := by
    rw [integral_finsetSum _ fun i _ ↦ hint_flux i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_]
    · exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
        (hflux_cd i) (hflux_supp i) _
    · rw [fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hflux_tsupp i h), zero_apply]
  have hint_A : IntegrableOn
      (fun x ↦ matrixBilinearForm (mongeAmpereCofactor u x) (∇ η x) (∇ v x)) U volume := by
    have hcont : Continuous fun x ↦
        if x ∈ U then matrixBilinearForm (mongeAmpereCofactor u x) (∇ η x) (∇ v x) else 0 := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ U
      · have hbil : ContinuousOn
            (fun y ↦ matrixBilinearForm (mongeAmpereCofactor u y) (∇ η y) (∇ v y)) U := by
          have heq : (fun y ↦ matrixBilinearForm (mongeAmpereCofactor u y) (∇ η y) (∇ v y)) =
              fun y ↦ ∑ i : Fin n, ∑ j : Fin n,
                (∇ η y) i * (mongeAmpereCofactor u y i j * (∇ v y) j) := by
            ext y; simp [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
          rw [heq]
          refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
          have h1 : ContinuousOn (fun y ↦ (∇ η y) i) U :=
            (EuclideanSpace.proj i).continuous.comp_continuousOn
              ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
                (hη.continuous_fderiv one_ne_zero)).continuousOn
          have h2 : ContinuousOn (fun y ↦ mongeAmpereCofactor u y i j) U :=
            (contDiffOn_mongeAmpereCofactor_entry (m := 1) hUo hu12 i j).continuousOn
          have h3 : ContinuousOn (fun y ↦ (∇ v y) j) U :=
            (EuclideanSpace.proj j).continuous.comp_continuousOn
              ((InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
                (hv.continuousOn_fderiv_of_isOpen hUo (by norm_num)))
          exact h1.mul (h2.mul h3)
        exact (hbil.continuousAt (hUo.mem_nhds hx)).congr
          (eventually_of_mem (hUo.mem_nhds hx) fun y hy ↦ by simp [hy])
      · have hx_not : x ∉ tsupport η := fun h ↦ hx (hηU h)
        refine (continuousAt_const :
          ContinuousAt (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) x).congr ?_
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hx_not] with y hy
        have hgrad0 : ∇ η y = 0 := by
          simp [gradient, fderiv_of_notMem_tsupport ℝ hy]
        split_ifs <;> simp [hgrad0]
    have hcs : HasCompactSupport (fun x ↦
        if x ∈ U then matrixBilinearForm (mongeAmpereCofactor u x) (∇ η x) (∇ v x) else 0) :=
      HasCompactSupport.of_support_subset_isCompact hηc fun x hx ↦ by
        by_contra hmem
        have hgrad0 : ∇ η x = 0 := by
          simp [gradient, fderiv_of_notMem_tsupport ℝ hmem]
        apply hx
        dsimp only
        split_ifs <;> simp [hgrad0]
    exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn.congr_fun
      (fun x hx ↦ by simp [hx]) hUo.measurableSet
  have hint_B : IntegrableOn (fun x ↦ η x * linearizedMongeAmpereDriftOp u 0 v x) U volume := by
    have hcont : Continuous fun x ↦
        if x ∈ U then η x * linearizedMongeAmpereDriftOp u 0 v x else 0 := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ U
      · have hop_cont : ContinuousOn (linearizedMongeAmpereDriftOp u 0 v) U := by
          have heq : linearizedMongeAmpereDriftOp u 0 v =
              fun y ↦ ∑ i : Fin n, ∑ j : Fin n, mongeAmpereCofactor u y i j *
                mongeAmpereHessian v y i j := by
            ext y
            rw [linearizedMongeAmpereDriftOp_eq_sum_add_inner, Pi.zero_apply, inner_zero_left,
              add_zero]
            simp only [mongeAmpereHessian_apply]
          rw [heq]
          refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
          have hv0 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 2) v U := by simpa using hv
          exact (contDiffOn_mongeAmpereCofactor_entry (m := 1) hUo hu12 i j).continuousOn.mul
            (contDiffOn_mongeAmpereHessian_entry (m := 0) hUo hv0 i j).continuousOn
        exact ((hη.continuous.continuousOn.mul hop_cont).continuousAt (hUo.mem_nhds hx)).congr
          (eventually_of_mem (hUo.mem_nhds hx) fun y hy ↦ by simp [hy])
      · have hx_not : x ∉ tsupport η := fun h ↦ hx (hηU h)
        refine (continuousAt_const :
          ContinuousAt (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) x).congr ?_
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hx_not] with y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
    have hcs : HasCompactSupport (fun x ↦
        if x ∈ U then η x * linearizedMongeAmpereDriftOp u 0 v x else 0) :=
      hηc.mono fun x hx ↦ by
        simp only [Function.mem_support] at hx ⊢
        contrapose hx
        split_ifs <;> simp [hx]
    exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn.congr_fun
      (fun x hx ↦ by simp [hx]) hUo.measurableSet
  have hcongr : ∫ x in U, ∑ i : Fin n, fderiv ℝ (flux i) x (EuclideanSpace.single i 1) =
      ∫ x in U, (matrixBilinearForm (mongeAmpereCofactor u x) (∇ η x) (∇ v x) +
        η x * linearizedMongeAmpereDriftOp u 0 v x) :=
    setIntegral_congr_fun hUo.measurableSet hdiv_pt
  rw [hcongr, integral_add hint_A hint_B] at hzero_sum
  linarith

/-! ### Section 3: Smooth uniform `C²` approximation of convex Monge–Ampère potentials -/

/-- Continuity of `iteratedFDeriv ℝ 2 u` on an open set where `u` is `C²`. -/
private lemma continuousOn_iteratedFDeriv_two_of_isOpen {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u U) :
    ContinuousOn (iteratedFDeriv ℝ 2 u) U :=
  (hu.continuousOn_iteratedFDerivWithin le_rfl hUo.uniqueDiffOn).congr fun _ hx ↦
    (iteratedFDerivWithin_of_isOpen 2 hUo hx).symm

/-- Uniform convergence of `iteratedFDeriv ℝ 2` on a compact set implies uniform convergence of
`mongeAmpereDet` and every entry of `mongeAmpereCofactor`. -/
private lemma tendstoUniformlyOn_det_and_cofactor_of_iteratedFDeriv {n : ℕ}
    {Ω L : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hLc : IsCompact L) (hLΩ : L ⊆ Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {u_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hlim2 : TendstoUniformlyOn (fun k ↦ iteratedFDeriv ℝ 2 (u_seq k))
      (iteratedFDeriv ℝ 2 u) atTop L) :
    TendstoUniformlyOn (fun k ↦ mongeAmpereDet (u_seq k)) (mongeAmpereDet u) atTop L ∧
    ∀ i j, TendstoUniformlyOn (fun k x ↦ mongeAmpereCofactor (u_seq k) x i j)
      (fun x ↦ mongeAmpereCofactor u x i j) atTop L := by
  let H_fn : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → (Fin n → Fin n → ℝ) :=
    fun f x i j ↦ mongeAmpereHessian f x i j
  have hlimH : TendstoUniformlyOn (fun k ↦ H_fn (u_seq k)) (H_fn u) atTop L := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h2 := Metric.tendstoUniformlyOn_iff.mp hlim2 ε hε
    filter_upwards [h2] with k hk x hx
    rw [dist_eq_norm, pi_norm_lt_iff hε]
    intro i
    rw [pi_norm_lt_iff hε]
    intro j
    have heq : mongeAmpereHessian u x i j - mongeAmpereHessian (u_seq k) x i j =
        (iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 (u_seq k) x)
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
      simp [mongeAmpereHessian_apply, iteratedFDeriv_two_apply]
    have hle : ‖(H_fn u x - H_fn (u_seq k) x) i j‖ ≤
        ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 (u_seq k) x‖ := by
      change ‖mongeAmpereHessian u x i j - mongeAmpereHessian (u_seq k) x i j‖ ≤ _
      rw [heq]
      calc ‖(iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 (u_seq k) x)
              ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]‖
          ≤ ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 (u_seq k) x‖ *
              ∏ m : Fin 2, ‖(![EuclideanSpace.single i (1 : ℝ),
                EuclideanSpace.single j 1] : Fin 2 → _) m‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 (u_seq k) x‖ := by
            simp [Fin.prod_univ_two]
    exact lt_of_le_of_lt hle (by simpa [dist_eq_norm] using hk x hx)
  have hu0 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 2) u Ω := by simpa using hu_cd
  have hH_cont : ContinuousOn (H_fn u) L := by
    rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
    exact (contDiffOn_mongeAmpereHessian_entry (m := 0) hΩo hu0 i j).continuousOn.mono hLΩ
  obtain ⟨MH, hMH⟩ := hLc.exists_bound_of_continuousOn hH_cont
  let B_mat : Set (Fin n → Fin n → ℝ) := closedBall 0 (max MH 0 + 1)
  have hB_comp : IsCompact B_mat := isCompact_closedBall _ _
  have hdet_cont : Continuous (fun M : Fin n → Fin n → ℝ ↦ (Matrix.of M).det) := by
    have heq : (fun M : Fin n → Fin n → ℝ ↦ (Matrix.of M).det) =
        fun M ↦ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin n, M (σ k) k := by
      ext M; exact Matrix.det_apply' (Matrix.of M)
    rw [heq]
    refine continuous_finsetSum _ fun σ _ ↦ continuous_const.mul (continuous_finsetProd _ fun k _ ↦
      (continuous_apply k).comp (continuous_apply (σ k)))
  have hdet_uc : UniformContinuousOn (fun M : Fin n → Fin n → ℝ ↦ (Matrix.of M).det) B_mat :=
    hB_comp.uniformContinuousOn_of_continuous hdet_cont.continuousOn
  have hlimDet : TendstoUniformlyOn (fun k ↦ mongeAmpereDet (u_seq k))
      (mongeAmpereDet u) atTop L := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.mp hdet_uc ε hε
    have hH_ev := Metric.tendstoUniformlyOn_iff.mp hlimH (min δ₁ 1) (lt_min hδ₁ one_pos)
    filter_upwards [hH_ev] with k hk x hx
    rw [← det_mongeAmpereHessian, ← det_mongeAmpereHessian]
    have hxB : H_fn u x ∈ B_mat := by
      simp only [B_mat, mem_closedBall_zero_iff]
      linarith [hMH x hx, le_max_left MH 0]
    have hkxB : H_fn (u_seq k) x ∈ B_mat := by
      simp only [B_mat, mem_closedBall_zero_iff]
      have hd := lt_of_lt_of_le (hk x hx) (min_le_right _ _)
      rw [dist_eq_norm, norm_sub_rev] at hd
      have htri := norm_sub_norm_le (H_fn (u_seq k) x) (H_fn u x)
      linarith [hMH x hx, le_max_left MH 0]
    exact huc _ hxB _ hkxB (lt_of_lt_of_le (hk x hx) (min_le_left _ _))
  have hlimCof : ∀ i j, TendstoUniformlyOn (fun k x ↦ mongeAmpereCofactor (u_seq k) x i j)
      (fun x ↦ mongeAmpereCofactor u x i j) atTop L := fun i j ↦ by
    have hcof_cont : Continuous (fun M : Fin n → Fin n → ℝ ↦ (Matrix.of M).adjugate i j) := by
      have heq : (fun M : Fin n → Fin n → ℝ ↦ (Matrix.of M).adjugate i j) =
          fun M ↦ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ m : Fin n,
            (if σ m = j then ((Pi.single i (1 : ℝ) : Fin n → ℝ) m) else M (σ m) m) := by
        ext M; rw [Matrix.adjugate_apply, Matrix.det_apply']
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        congr 1
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        by_cases hm : σ m = j
        · simp [hm, Matrix.updateRow_self]
        · simp [hm, Matrix.updateRow_ne]
      rw [heq]
      refine continuous_finsetSum _ fun σ _ ↦
        continuous_const.mul (continuous_finsetProd _ fun m _ ↦ ?_)
      by_cases hm : σ m = j
      · simpa [hm] using continuous_const
      · simp only [hm, ite_false]
        exact (continuous_apply m).comp (continuous_apply (σ m))
    have hcof_uc := hB_comp.uniformContinuousOn_of_continuous hcof_cont.continuousOn
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.mp hcof_uc ε hε
    have hH_ev := Metric.tendstoUniformlyOn_iff.mp hlimH (min δ₁ 1) (lt_min hδ₁ one_pos)
    filter_upwards [hH_ev] with k hk x hx
    rw [mongeAmpereCofactor_apply, mongeAmpereCofactor_apply]
    have hxB : H_fn u x ∈ B_mat := by
      simp only [B_mat, mem_closedBall_zero_iff]
      linarith [hMH x hx, le_max_left MH 0]
    have hkxB : H_fn (u_seq k) x ∈ B_mat := by
      simp only [B_mat, mem_closedBall_zero_iff]
      have hd := lt_of_lt_of_le (hk x hx) (min_le_right _ _)
      rw [dist_eq_norm, norm_sub_rev] at hd
      have htri := norm_sub_norm_le (H_fn (u_seq k) x) (H_fn u x)
      linarith [hMH x hx, le_max_left MH 0]
    exact huc _ hxB _ hkxB (lt_of_lt_of_le (hk x hx) (min_le_left _ _))
  exact ⟨hlimDet, hlimCof⟩

/-- A `C²` function whose second derivative is within `c_L / 2` of a uniformly elliptic Hessian
`mongeAmpereHessian u x` (lower bound `c_L > 0`) has positive-definite Hessian at `x`. -/
private lemma mongeAmpereHessian_posDef_of_near_iteratedFDeriv {n : ℕ}
    {u g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {c_L : ℝ}
    (hcL_pos : 0 < c_L) (hcd_g : ContDiffAt ℝ 2 g x)
    (hlow_u : ∀ v : EuclideanSpace ℝ (Fin n), c_L * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ u) x v v)
    (hdist : ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 g x‖ < c_L / 2) :
    (mongeAmpereHessian g x).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (mongeAmpereHessian_isSymm hcd_g).eq, fun ξ hξ ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ξ
  have hv_ne : v ≠ 0 := fun h0 ↦ hξ (congrArg WithLp.ofLp h0)
  have hv_pos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv_ne) 2
  have hdiff : |fderiv ℝ (fderiv ℝ g) x v v - fderiv ℝ (fderiv ℝ u) x v v| ≤
      (c_L / 2) * ‖v‖ ^ 2 := by
    have heval : fderiv ℝ (fderiv ℝ g) x v v - fderiv ℝ (fderiv ℝ u) x v v =
        -(iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 g x) ![v, v] := by
      simp [iteratedFDeriv_two_apply]
    rw [heval, abs_neg, ← Real.norm_eq_abs]
    calc ‖(iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 g x) ![v, v]‖
        ≤ ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 g x‖ *
            ∏ i : Fin 2, ‖(![v, v] : Fin 2 → _) i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 g x‖ * ‖v‖ ^ 2 := by
          simp [Fin.prod_univ_two, sq]
      _ ≤ (c_L / 2) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hdist.le (sq_nonneg _)
  have hsub_ge : (c_L / 2) * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ g) x v v := by
    linarith [hlow_u v, (abs_le.mp hdiff).1]
  have hquad_eq : star ξ ⬝ᵥ (mongeAmpereHessian g x *ᵥ ξ) =
      fderiv ℝ (fderiv ℝ g) x v v := by
    simpa [v, star_trivial] using dotProduct_mongeAmpereHessian_mulVec g x v v
  rw [hquad_eq]
  linarith [mul_pos (half_pos hcL_pos) hv_pos]

/-- Convert uniform convergence of `iteratedFDeriv ℝ 0` and `iteratedFDeriv ℝ 1` into uniform
convergence of values and `fderiv`. -/
private lemma tendstoUniformlyOn_val_and_fderiv_of_iteratedFDeriv {n : ℕ}
    {L : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {u_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (h0 : TendstoUniformlyOn (fun k ↦ iteratedFDeriv ℝ 0 (u_seq k))
      (iteratedFDeriv ℝ 0 u) atTop L)
    (h1 : TendstoUniformlyOn (fun k ↦ iteratedFDeriv ℝ 1 (u_seq k))
      (iteratedFDeriv ℝ 1 u) atTop L) :
    TendstoUniformlyOn u_seq u atTop L ∧
    TendstoUniformlyOn (fun k ↦ fderiv ℝ (u_seq k)) (fderiv ℝ u) atTop L := by
  refine ⟨?_, ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h0 ε hε] with k hk x hx
    have h0x := hk x hx
    rw [dist_eq_norm] at h0x ⊢
    have heq : u x - u_seq k x =
        (iteratedFDeriv ℝ 0 u x - iteratedFDeriv ℝ 0 (u_seq k) x) ![] := by
      simp [iteratedFDeriv_zero_apply]
    have hle : ‖u x - u_seq k x‖ ≤
        ‖iteratedFDeriv ℝ 0 u x - iteratedFDeriv ℝ 0 (u_seq k) x‖ := by
      rw [heq]
      simpa using ContinuousMultilinearMap.le_opNorm
        (iteratedFDeriv ℝ 0 u x - iteratedFDeriv ℝ 0 (u_seq k) x) ![]
    exact lt_of_le_of_lt hle h0x
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h1 ε hε] with k hk x hx
    have h1x := hk x hx
    rw [dist_eq_norm] at h1x ⊢
    have heq : fderiv ℝ u x - fderiv ℝ (u_seq k) x =
        (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
          (iteratedFDeriv ℝ 1 u x - iteratedFDeriv ℝ 1 (u_seq k) x) := by
      ext v; simp [iteratedFDeriv_one_apply]
    rw [heq, LinearIsometryEquiv.norm_map]
    exact h1x

/-- **Smooth uniform `C²` approximation on compact subsets.**
Given an open set `Ω ⊆ ℝⁿ` (`n ≥ 1`), a convex `C²` potential `u` on `Ω` with
`lam ≤ mongeAmpereDet u x ≤ Lam` (`0 < lam`), and a compact subset `K ⊆ Ω`, there exists a compact
neighborhood `L` of `K` (`K ⊆ interior L`, `L ⊆ Ω`) and a sequence `u_k ∈ C^∞(ℝⁿ)` such that:
1. `u_k`, `fderiv u_k`, and `iteratedFDeriv ℝ 2 u_k` converge uniformly on `L` to those of `u`;
2. for every `k` and every `x ∈ L`, `mongeAmpereHessian (u_k k) x` is positive definite (hence
   `u_k k` is convex on every open convex subset of `L`);
3. `mongeAmpereDet (u_k k)` and `mongeAmpereCofactor (u_k k)` converge uniformly on `L` to
   `mongeAmpereDet u` and `mongeAmpereCofactor u`. -/
theorem exists_smooth_mongeAmpere_approx_on_compact {n : ℕ} (hn : 1 ≤ n)
    {Ω K : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hKc : IsCompact K) (hKΩ : K ⊆ Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_conv : ConvexOn ℝ Ω u) (hu_cd : ContDiffOn ℝ 2 u Ω)
    {lam : ℝ} (hlam : 0 < lam) (hdet_lo : ∀ x ∈ Ω, lam ≤ mongeAmpereDet u x) :
    ∃ (U L : Set (EuclideanSpace ℝ (Fin n))) (u_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen U ∧ IsCompact L ∧ K ⊆ U ∧ U ⊆ L ∧ L ⊆ Ω ∧
      (∀ k, ContDiff ℝ ∞ (u_seq k)) ∧
      (∀ k, ∀ x ∈ L, (mongeAmpereHessian (u_seq k) x).PosDef) ∧
      TendstoUniformlyOn u_seq u atTop L ∧
      TendstoUniformlyOn (fun k ↦ fderiv ℝ (u_seq k)) (fderiv ℝ u) atTop L ∧
      TendstoUniformlyOn (fun k ↦ iteratedFDeriv ℝ 2 (u_seq k)) (iteratedFDeriv ℝ 2 u) atTop L ∧
      TendstoUniformlyOn (fun k ↦ mongeAmpereDet (u_seq k)) (mongeAmpereDet u) atTop L ∧
      (∀ i j, TendstoUniformlyOn (fun k x ↦ mongeAmpereCofactor (u_seq k) x i j)
        (fun x ↦ mongeAmpereCofactor u x i j) atTop L) := by
  obtain ⟨δ, hδ, hcth⟩ := hKc.exists_cthickening_subset_open hΩo hKΩ
  let U : Set (EuclideanSpace ℝ (Fin n)) := thickening (δ / 2) K
  let L : Set (EuclideanSpace ℝ (Fin n)) := cthickening δ K
  have hUo : IsOpen U := isOpen_thickening
  have hLc : IsCompact L :=
    Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hKc.isBounded.cthickening
  have hKU : K ⊆ U := self_subset_thickening (half_pos hδ) K
  have hUL : U ⊆ L := (thickening_subset_cthickening (δ / 2) K).trans
    (cthickening_mono (half_le_self hδ.le) K)
  have hLΩ : L ⊆ Ω := hcth
  obtain ⟨g, L', -, -, hg_cd, hg_lim⟩ :=
    hu_cd.exists_contDiff_hasCompactSupport_tendstoUniformlyOn_iteratedFDeriv hΩo hLc hLΩ
  have hd2_cont : ContinuousOn (iteratedFDeriv ℝ 2 u) L :=
    (continuousOn_iteratedFDeriv_two_of_isOpen hΩo hu_cd).mono hLΩ
  obtain ⟨M₀, hM₀⟩ := hLc.exists_bound_of_continuousOn hd2_cont
  set M : ℝ := max (max M₀ 1) (lam ^ ((n : ℝ)⁻¹))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one ((le_max_right M₀ 1).trans (le_max_left _ _))
  have hlam_le_Mn : lam ≤ M ^ n := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h2 := pow_le_pow_left₀ (by positivity) (le_max_right (max M₀ 1) (lam ^ ((n : ℝ)⁻¹))) n
    rwa [← Real.rpow_natCast (lam ^ ((n : ℝ)⁻¹)) n, ← Real.rpow_mul hlam.le,
      inv_mul_cancel₀ hn_pos.ne', Real.rpow_one] at h2
  have hell_u := (uniformlyEllipticOn_hessian_and_cofactor_of_bounds (by omega) hlam hM_pos
    hlam_le_Mn
    (fun x hx ↦ mongeAmpereHessian_posSemidef_of_convexOn hΩo hu_conv hu_cd (hLΩ hx))
    (fun x hx ↦ hdet_lo x (hLΩ hx))
    (fun x hx ↦ (hM₀ x hx).trans ((le_max_left M₀ 1).trans (le_max_left _ _)))).1
  set c_L : ℝ := lam / M ^ (n - 1)
  have hcL_pos : 0 < c_L := div_pos hlam (pow_pos hM_pos _)
  have hlim2 := hg_lim 2 le_rfl
  rw [Metric.tendstoUniformlyOn_iff] at hlim2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim2 (c_L / 2) (half_pos hcL_pos))
  let u_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k ↦ g (k + N₀)
  have hpd_seq : ∀ k, ∀ x ∈ L, (mongeAmpereHessian (u_seq k) x).PosDef := fun k x hx ↦
    mongeAmpereHessian_posDef_of_near_iteratedFDeriv hcL_pos
      (((hg_cd (k + N₀)).1.of_le (by simp)).contDiffAt)
      (fun v ↦ by
        have h1 := hell_u.lower_bound hx v
        rwa [Matrix.toQuadraticForm'_apply, dotProduct_mongeAmpereHessian_mulVec] at h1)
      (by simpa [dist_eq_norm, u_seq] using hN₀ (k + N₀) (Nat.le_add_left N₀ k) x hx)
  have hshift : Tendsto (fun k : ℕ ↦ k + N₀) atTop atTop := Filter.tendsto_add_atTop_nat N₀
  have hlim0_d : TendstoUniformlyOn (fun k ↦ iteratedFDeriv ℝ 0 (u_seq k))
      (iteratedFDeriv ℝ 0 u) atTop L :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      hshift.eventually (Metric.tendstoUniformlyOn_iff.mp (hg_lim 0 (by simp)) ε hε)
  have hlim1_d : TendstoUniformlyOn (fun k ↦ iteratedFDeriv ℝ 1 (u_seq k))
      (iteratedFDeriv ℝ 1 u) atTop L :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      hshift.eventually (Metric.tendstoUniformlyOn_iff.mp (hg_lim 1 (by simp)) ε hε)
  obtain ⟨hlim0, hlim1⟩ := tendstoUniformlyOn_val_and_fderiv_of_iteratedFDeriv hlim0_d hlim1_d
  have hlim2' : TendstoUniformlyOn (fun k ↦ iteratedFDeriv ℝ 2 (u_seq k))
      (iteratedFDeriv ℝ 2 u) atTop L :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      hshift.eventually (Metric.tendstoUniformlyOn_iff.mp (hg_lim 2 le_rfl) ε hε)
  obtain ⟨hlimDet, hlimCof⟩ :=
    tendstoUniformlyOn_det_and_cofactor_of_iteratedFDeriv hΩo hLc hLΩ hu_cd hlim2'
  exact ⟨U, L, u_seq, hUo, hLc, hKU, hUL, hLΩ, fun k ↦ (hg_cd (k + N₀)).1, hpd_seq,
    hlim0, hlim1, hlim2', hlimDet, hlimCof⟩

/-- A `C²` function whose Euclidean Hessian is positive definite on an open convex set `D` is
convex on `D`. -/
theorem convexOn_of_mongeAmpereHessian_posDef {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hDo : IsOpen D) (hDc : Convex ℝ D)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u D)
    (hpd : ∀ x ∈ D, (mongeAmpereHessian u x).PosDef) : ConvexOn ℝ D u := by
  refine TauCeti.convexOn_of_hasFDerivAt_gradient hDc hDo
    (fun x hx ↦ (hu.contDiffAt (hDo.mem_nhds hx)).differentiableAt two_ne_zero)
    (fun x hx ↦ ((hu.contDiffAt (hDo.mem_nhds hx)).eventually_differentiableAt_gradient
      le_rfl).self_of_nhds.hasFDerivAt)
    (fun x hx v ↦ ?_)
  rw [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left,
    ← dotProduct_mongeAmpereHessian_mulVec u x v v]
  simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpd x hx).posSemidef).2
    (WithLp.ofLp v)

/-! ### Section 4: Classical zero-boundary Dirichlet solver with linear barrier decay -/

/-- Auxiliary lemma: if `g ≤ h` a.e. on an open set `D` and both are continuous on `D`, then
`g x ≤ h x` for every `x ∈ D`. -/
private lemma le_on_open_of_ae_le {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hDo : IsOpen D) {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContinuousOn g D) (hh : ContinuousOn h D)
    (hae : ∀ᵐ x ∂volume.restrict D, g x ≤ h x) : ∀ x ∈ D, g x ≤ h x := by
  intro x hx
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen (D ∩ {y | h y < g y}) :=
    (hh.sub hg).isOpen_inter_preimage hDo (isOpen_Iio (a := (0 : ℝ))) |> fun ho ↦ by
      convert ho using 1; ext y; simp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x ⟨hx, hlt⟩
  have hpos : 0 < volume (ball x r) := measure_ball_pos volume x hr
  have hsub : ball x r ⊆ D := hball.trans inter_subset_left
  have hbad : ball x r ⊆ {y ∈ D | ¬ g y ≤ h y} := fun y hy ↦ ⟨hsub hy, not_le.mpr (hball hy).2⟩
  have hnull : volume {y ∈ D | ¬ g y ≤ h y} = 0 := by
    have h1 := (ae_restrict_iff' hDo.measurableSet).mp hae
    rw [ae_iff] at h1
    simpa [not_imp] using h1
  have : volume (ball x r) ≤ 0 := (measure_mono hbad).trans hnull.le
  exact not_lt.mpr this hpos

/-- Helper for `exists_classical_dirichlet_zero_of_smooth`: elliptic interior smoothness upgrades a
weak `H¹₀` solution of `-div(cof(D²u) ∇w) = -F` to a classical `C^∞(D)` solution of
`L_{u, 0} g = F`. -/
private lemma weak_solution_smooth_classical_pde {m : ℕ}
    {D U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    (hUo : IsOpen U) (hDU : closure D ⊆ U)
    {u F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu_cd3 : ContDiffOn ℝ 3 u U) (hF_cd : ContDiffOn ℝ ∞ F U)
    {lam_e Lam_e : ℝ}
    (ha_ell : UniformlyEllipticOn D (mongeAmpereCofactor u) lam_e Lam_e)
    (ha_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ mongeAmpereCofactor u x i j) D)
    (w_weak : W1p0 volume (⟨D, hDo⟩ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) 2)
    (hw_eq : ∀ v : W1p0 volume (⟨D, hDo⟩ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) 2,
      energyFormH1 (mongeAmpereCofactor u) 0 0 (w_weak : W1p volume ⟨D, hDo⟩ 2)
        (v : W1p volume ⟨D, hDo⟩ 2) =
        ∫ x in D, (-F x) * W1p.value (v : W1p volume ⟨D, hDo⟩ 2) x) :
    ∃ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ContDiffOn ℝ ∞ g D ∧
      W1p.value (w_weak : W1p volume (⟨D, hDo⟩ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) 2) =ᵐ[
        volume.restrict D] g ∧
      ∀ x ∈ D, linearizedMongeAmpereDriftOp u 0 g x = F x := by
  let Omega : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨D, hDo⟩
  let a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    mongeAmpereCofactor u
  have hcl_comp : IsCompact (closure D) := hDb.isCompact_closure
  have hD_sub_U : D ⊆ U := subset_closure.trans hDU
  have hF_wkp : ∀ x ∈ Omega, ∃ V : Opens (EuclideanSpace ℝ (Fin (m + 1))), x ∈ V ∧
      ∀ k, ∃ Fk : Wkp volume V 2 k,
        (Wkp.value k Fk : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict (V : Set _)]
          (-F) := fun x hx ↦ ⟨Omega, hx, fun k ↦
    Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact k hUo (hF_cd.neg.of_le (by simp))
      hcl_comp subset_closure hDU⟩
  obtain ⟨g, hg_cd, hwg_ae⟩ := ha_ell.exists_contDiffOn_ae_eq_of_contDiffOn (Omega := Omega)
    ha_smooth contDiffOn_const contDiffOn_const hF_wkp hw_eq
  have hwg_grad : W1p.gradient (w_weak : W1p volume Omega 2) =ᵐ[volume.restrict D] ∇ g := by
    have hweak := (W1p.hasWeakFDerivOn (w_weak : W1p volume Omega 2)).congr_ae hwg_ae
    have hderiv := hweak.ae_eq (hasWeakFDerivOn_gradient_of_contDiffOn
      (μ := volume) (hg_cd.of_le (by simp)))
    exact hderiv.mono fun x hx ↦ innerSL_inj.mp hx
  have hg_pde : ∀ x ∈ D, linearizedMongeAmpereDriftOp u 0 g x = F x := by
    have hLg_cont : ContinuousOn (linearizedMongeAmpereDriftOp u 0 g) D := by
      have heq : linearizedMongeAmpereDriftOp u 0 g =
          fun y ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), a y i j *
            mongeAmpereHessian g y i j := by
        ext y
        rw [linearizedMongeAmpereDriftOp_eq_sum_add_inner, Pi.zero_apply, inner_zero_left,
          add_zero]
        simp only [a, mongeAmpereHessian_apply]
      rw [heq]
      refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
      have hg0 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 2) g D := hg_cd.of_le (by simp)
      exact (ha_smooth i j).continuousOn.mul
        (contDiffOn_mongeAmpereHessian_entry (m := 0) hDo hg0 i j).continuousOn
    have hFloc : LocallyIntegrableOn F D volume :=
      (hF_cd.continuousOn.mono hD_sub_U).locallyIntegrableOn hDo.measurableSet
    have hLloc : LocallyIntegrableOn (linearizedMongeAmpereDriftOp u 0 g) D volume :=
      hLg_cont.locallyIntegrableOn hDo.measurableSet
    have hzero_ae : ∀ᵐ x ∂volume, x ∈ D → linearizedMongeAmpereDriftOp u 0 g x - F x = 0 := by
      refine hDo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hLloc.sub hFloc)
        fun φ hφ hφc hφD ↦ ?_
      let ψ : 𝓓(Omega, ℝ) := ⟨φ, hφ, hφc, hφD⟩
      have htest := hw_eq ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
      have hval_ae : W1p.value (W1p.ofTestFunctionₗ volume Omega 2 ψ) =ᵐ[volume.restrict D] φ :=
        W1p.value_ofTestFunctionₗ_ae (p := 2) ψ
      have hgrad_ae := gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 ψ
      have hLHS : energyFormH1 a 0 0 (w_weak : W1p volume Omega 2)
          (W1p.ofTestFunctionₗ volume Omega 2 ψ) =
          -∫ x in D, φ x * linearizedMongeAmpereDriftOp u 0 g x := by
        rw [energyFormH1_zero_zero_eq_setIntegral]
        have h1 : ∫ x in D, matrixBilinearForm (a x)
            (W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 ψ) x)
            (W1p.gradient (w_weak : W1p volume Omega 2) x) =
            ∫ x in D, matrixBilinearForm (a x) (∇ φ x) (∇ g x) := by
          refine integral_congr_ae ?_
          filter_upwards [hwg_grad, hgrad_ae] with x hxg hxφ
          rw [W1p.gradient_ofTestFunctionₗ, hxφ, hxg]
          rfl
        change ∫ x in D, _ = _
        rw [h1]
        exact setIntegral_matrixBilinearForm_cofactor_eq_neg hDo
          (hu_cd3.mono hD_sub_U) (hg_cd.of_le (by simp))
          (hφ.of_le (by simp)) hφc hφD
      have hRHS : ∫ x in D, (-F x) * W1p.value (W1p.ofTestFunctionₗ volume Omega 2 ψ) x =
          -∫ x in D, φ x * F x := by
        rw [← integral_neg]
        refine integral_congr_ae ?_
        filter_upwards [hval_ae] with x hx
        rw [hx]; ring
      rw [hLHS, hRHS] at htest
      have hintL : Integrable (fun x ↦ φ x * linearizedMongeAmpereDriftOp u 0 g x) volume := by
        simpa [ψ, smul_eq_mul] using ψ.integrable_smul hLloc
      have hintF : Integrable (fun x ↦ φ x * F x) volume := by
        simpa [ψ, smul_eq_mul] using ψ.integrable_smul hFloc
      have hsetL : ∫ x in D, φ x * linearizedMongeAmpereDriftOp u 0 g x =
          ∫ x, φ x * linearizedMongeAmpereDriftOp u 0 g x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφD h)]
      have hsetF : ∫ x in D, φ x * F x = ∫ x, φ x * F x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφD h)]
      rw [hsetL, hsetF] at htest
      have hsub_int : ∫ x, φ x • (linearizedMongeAmpereDriftOp u 0 g x - F x) =
          (∫ x, φ x * linearizedMongeAmpereDriftOp u 0 g x) - ∫ x, φ x * F x := by
        simp only [smul_eq_mul, mul_sub]
        exact integral_sub hintL hintF
      rw [hsub_int]; linarith
    have hae : (fun x ↦ linearizedMongeAmpereDriftOp u 0 g x - F x) =ᵐ[volume.restrict D] 0 :=
      (ae_restrict_iff' hDo.measurableSet).2 hzero_ae
    have hpt := Measure.eqOn_open_of_ae_eq hae hDo
      (hLg_cont.sub (hF_cd.continuousOn.mono hD_sub_U)) continuousOn_const
    intro x hx
    exact sub_eq_zero.mp (hpt hx)
  exact ⟨g, hg_cd, hwg_ae, hg_pde⟩

/-- Step 5a1: builds the `W^{1,2}_0(Omega)` barrier `B_w` with `M_F ≤ fB` and `fB ∈ L²`. -/
private lemma barrier_w1p_data {m : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin (m + 1))))
    (hDb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hUo : IsOpen U)
    (hDU : closure (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ U)
    {u ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {M_F c_D : ℝ}
    (hMF : 0 ≤ M_F) (hcD : 0 < c_D) (hu_cd2 : ContDiffOn ℝ 2 u U)
    (hρ_cd : ContDiffOn ℝ 2 ρ U)
    (hρ_zero : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))), ρ x = 0)
    (hρ_op : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      c_D ≤ linearizedMongeAmpereDriftOp u 0 ρ x) :
    ∃ B_w : W1p volume Omega 2,
      B_w ∈ w1p0Submodule volume Omega 2 ∧
      W1p.value B_w =ᵐ[volume.restrict (Omega : Set _)] (fun x ↦ (M_F / c_D) * (-ρ x)) ∧
      W1p.gradient B_w =ᵐ[volume.restrict (Omega : Set _)]
        (∇ (fun x ↦ (M_F / c_D) * (-ρ x))) ∧
      MemLp (-linearizedMongeAmpereDriftOp u 0 (fun x ↦ (M_F / c_D) * (-ρ x))) 2
        (volume.restrict (Omega : Set _)) ∧
      (∀ x ∈ (Omega : Set _),
        M_F ≤ (-linearizedMongeAmpereDriftOp u 0 (fun x ↦ (M_F / c_D) * (-ρ x))) x) := by
  let D : Set (EuclideanSpace ℝ (Fin (m + 1))) := Omega
  have hcl_comp : IsCompact (closure D) := hDb.isCompact_closure
  let B : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ (M_F / c_D) * (-ρ x)
  have hB_cd2 : ContDiffOn ℝ 2 B U := contDiffOn_const.mul hρ_cd.neg
  obtain ⟨B_w, hBv_ae, hBg_ae⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Omega)
      (p := 2) hUo (hB_cd2.of_le one_le_two) hcl_comp subset_closure hDU
  have hBw_zero : B_w ∈ w1p0Submodule volume Omega 2 :=
    W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top hDb
      (hB_cd2.continuousOn.mono hDU) (fun x hx ↦ by simp [B, hρ_zero x hx]) hBv_ae
  have hLB_le : ∀ x ∈ D, linearizedMongeAmpereDriftOp u 0 B x ≤ -M_F := fun x hx ↦ by
    have heq : B = (-(M_F / c_D)) • ρ := by ext y; simp [B, smul_eq_mul]
    rw [heq, linearizedMongeAmpereDriftOp_smul u 0 (-(M_F / c_D)) ρ x]
    have hmul : (M_F / c_D) * c_D ≤ (M_F / c_D) * linearizedMongeAmpereDriftOp u 0 ρ x :=
      mul_le_mul_of_nonneg_left (hρ_op x hx) (div_nonneg hMF hcD.le)
    have hcancel : (M_F / c_D) * c_D = M_F := div_mul_cancel₀ M_F hcD.ne'
    linarith
  have hLB_cont : ContinuousOn (linearizedMongeAmpereDriftOp u 0 B) (closure D) := by
    have heq : linearizedMongeAmpereDriftOp u 0 B =
        fun y ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), mongeAmpereCofactor u y i j *
          mongeAmpereHessian B y i j := by
      ext y
      rw [linearizedMongeAmpereDriftOp_eq_sum_add_inner, Pi.zero_apply, inner_zero_left,
        add_zero]
      simp only [mongeAmpereHessian_apply]
    rw [heq]
    refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
    have hu0 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 2) u U := by simpa using hu_cd2
    have hB0 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 2) B U := by simpa using hB_cd2
    exact ((contDiffOn_mongeAmpereCofactor_entry (m := 0) hUo hu0 i j).continuousOn.mono
        hDU).mul
      ((contDiffOn_mongeAmpereHessian_entry (m := 0) hUo hB0 i j).continuousOn.mono hDU)
  have hLB_memLp : MemLp (-linearizedMongeAmpereDriftOp u 0 B) 2 (volume.restrict D) :=
    hLB_cont.neg.memLp_restrict_of_subset_isCompact hcl_comp Omega.isOpen.measurableSet
      subset_closure 2
  exact ⟨B_w, hBw_zero, hBv_ae, hBg_ae, hLB_memLp,
    fun x hx ↦ by simp only [Pi.neg_apply]; linarith [hLB_le x hx]⟩

/-- Step 5a2: verifies the weak energy identity for the `W^{1,2}_0(Omega)` barrier `B_w`. -/
private lemma barrier_w1p_energy {m : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin (m + 1))))
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hDU : closure (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ U)
    {u B : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu_cd3 : ContDiffOn ℝ 3 u U) (hB_cd2 : ContDiffOn ℝ 2 B U)
    (hcoeff : MemLp (fun x ↦ energyIntegrand (mongeAmpereCofactor u x)
        ((0 : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) x)
        ((0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    (B_w : W1p volume Omega 2)
    (hBg_ae : W1p.gradient B_w =ᵐ[volume.restrict (Omega : Set _)] ∇ B)
    (hLB_memLp : MemLp (-linearizedMongeAmpereDriftOp u 0 B) 2 (volume.restrict (Omega : Set _))) :
    ∀ v : W1p0 volume Omega 2,
      energyFormH1 (mongeAmpereCofactor u) 0 0 B_w (v : W1p volume Omega 2) =
        ∫ x in (Omega : Set _),
          (-linearizedMongeAmpereDriftOp u 0 B) x * W1p.value (v : W1p volume Omega 2) x := by
  let fB : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := -linearizedMongeAmpereDriftOp u 0 B
  let fB_Lp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    hLB_memLp.toLp fB
  have hfB_ae : (fB_Lp : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict (Omega : Set _)]
      fB := hLB_memLp.coeFn_toLp
  have hD_sub_U : (Omega : Set _) ⊆ U := subset_closure.trans hDU
  have hB_test : ∀ φ : 𝓓(Omega, ℝ),
      energyFormH1 (mongeAmpereCofactor u) 0 0 B_w (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        ∫ x in (Omega : Set _), fB_Lp x * φ x := fun φ ↦ by
    rw [energyFormH1_zero_zero_eq_setIntegral]
    have h1 : ∫ x in (Omega : Set _), matrixBilinearForm (mongeAmpereCofactor u x)
        (W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 φ) x) (W1p.gradient B_w x) =
        ∫ x in (Omega : Set _), matrixBilinearForm (mongeAmpereCofactor u x)
          (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (∇ B x) := by
      refine integral_congr_ae ?_
      filter_upwards [hBg_ae, gradientTestFunctionLp_apply_ae (mu := volume)
        (Omega := Omega) 2 φ] with x hxg hxφ
      rw [W1p.gradient_ofTestFunctionₗ, hxφ, hxg]
    change ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))), _ = _
    rw [h1, setIntegral_matrixBilinearForm_cofactor_eq_neg Omega.isOpen
      (hu_cd3.mono hD_sub_U) (hB_cd2.mono hD_sub_U) (φ.contDiff.of_le (by simp))
      φ.hasCompactSupport φ.tsupport_subset, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hfB_ae] with x hx
    rw [hx]; simp only [fB, Pi.neg_apply]; ring
  intro v
  have hiff := (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction
    (mu := volume) (Omega := Omega) (b := 0) (c := 0) hcoeff fB_Lp B_w).2 hB_test v
  refine hiff.trans (integral_congr_ae ?_)
  filter_upwards [hfB_ae] with x hx
  rw [hx]

/-- Step 5b helper: one-sided weak comparison `g ≤ B` a.e. on `Omega`. -/
private lemma weak_solution_le_barrier_ae {m : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin (m + 1))))
    {u rhs fB g B : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {c_coer : ℝ}
    (hc_coer_pos : 0 < c_coer)
    (hcoeff : MemLp (fun x ↦ energyIntegrand (mongeAmpereCofactor u x)
        ((0 : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) x)
        ((0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)) ⊤
      (volume.restrict (Omega : Set _)))
    (u_w B_w : W1p volume Omega 2)
    (hu_zero : u_w ∈ w1p0Submodule volume Omega 2)
    (hBw_zero : B_w ∈ w1p0Submodule volume Omega 2)
    (hug_ae : W1p.value u_w =ᵐ[volume.restrict (Omega : Set _)] g)
    (hBv_ae : W1p.value B_w =ᵐ[volume.restrict (Omega : Set _)] B)
    (hrhs_memLp : MemLp rhs 2 (volume.restrict (Omega : Set _)))
    (hfB_memLp : MemLp fB 2 (volume.restrict (Omega : Set _)))
    (hle_pt : ∀ x ∈ (Omega : Set _), rhs x ≤ fB x)
    (hu_eq : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (mongeAmpereCofactor u) 0 0 u_w (v : W1p volume Omega 2) =
        ∫ x in (Omega : Set _), rhs x * W1p.value (v : W1p volume Omega 2) x)
    (hB_eq : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (mongeAmpereCofactor u) 0 0 B_w (v : W1p volume Omega 2) =
        ∫ x in (Omega : Set _), fB x * W1p.value (v : W1p volume Omega 2) x)
    (hlower : ∀ v : W1p0 volume Omega 2,
      c_coer * ‖v‖ ^ 2 ≤
        energyFormH1 (mongeAmpereCofactor u) 0 0 (v : W1p volume Omega 2)
          (v : W1p volume Omega 2)) :
    ∀ᵐ x ∂volume.restrict (Omega : Set _), g x ≤ B x := by
  have hcmp := value_le_of_energyFormH1_le (mu := volume) (Omega := Omega)
    (b := 0) (c := 0) (u := u_w) (v := B_w) hcoeff
    (W1p.posPart_mem_w1p0Submodule ENNReal.ofNat_ne_top
      ((w1p0Submodule volume Omega 2).toSubmodule.sub_mem hu_zero hBw_zero))
    hc_coer_pos hlower (fun v hv ↦ by
      rw [hu_eq v, hB_eq v]
      refine integral_mono_ae
        (hrhs_memLp.integrable_mul (Lp.memLp (W1p.value (v : W1p volume Omega 2))))
        (hfB_memLp.integrable_mul (Lp.memLp (W1p.value (v : W1p volume Omega 2)))) ?_
      filter_upwards [hv, ae_restrict_mem Omega.isOpen.measurableSet] with x hxv hxD
      exact mul_le_mul_of_nonneg_right (hle_pt x hxD) hxv)
  filter_upwards [hcmp, hug_ae, hBv_ae] with x hx hxg hxB
  rwa [hxg, hxB] at hx

/-- Step 5 helper: weak comparison against `B = (M_F / c_D) * (-ρ)` yields `|g x| ≤ B x` on `D`. -/
private lemma weak_solution_abs_le_barrier {m : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin (m + 1))))
    (hDb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hUo : IsOpen U)
    (hDU : closure (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ U)
    {u F ρ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {c_coer M_F c_D : ℝ}
    (hMF : 0 ≤ M_F) (hcD : 0 < c_D) (hc_coer_pos : 0 < c_coer)
    (hu_cd3 : ContDiffOn ℝ 3 u U)
    (hF_memLp : MemLp (-F) 2 (volume.restrict (Omega : Set _)))
    (hF_bd : ∀ x ∈ (Omega : Set _), |F x| ≤ M_F)
    (hρ_cd : ContDiffOn ℝ 2 ρ U) (hρ_zero : ∀ x ∈ frontier (Omega : Set _), ρ x = 0)
    (hρ_op : ∀ x ∈ (Omega : Set _), c_D ≤ linearizedMongeAmpereDriftOp u 0 ρ x)
    (hcoeff : MemLp (fun x ↦ energyIntegrand (mongeAmpereCofactor u x)
        ((0 : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) x)
        ((0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)) ⊤
      (volume.restrict (Omega : Set _)))
    (w_weak : W1p0 volume Omega 2)
    (hg_cont : ContinuousOn g (Omega : Set _))
    (hwg_ae : W1p.value (w_weak : W1p volume Omega 2) =ᵐ[volume.restrict (Omega : Set _)] g)
    (hw_eq : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (mongeAmpereCofactor u) 0 0 (w_weak : W1p volume Omega 2)
        (v : W1p volume Omega 2) =
        ∫ x in (Omega : Set _), (-F x) * W1p.value (v : W1p volume Omega 2) x)
    (hlower : ∀ v : W1p0 volume Omega 2,
      c_coer * ‖v‖ ^ 2 ≤
        energyFormH1 (mongeAmpereCofactor u) 0 0 (v : W1p volume Omega 2)
          (v : W1p volume Omega 2)) :
    ∀ x ∈ (Omega : Set _), |g x| ≤ (M_F / c_D) * (-ρ x) := by
  let B : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ (M_F / c_D) * (-ρ x)
  have hB_cd2 : ContDiffOn ℝ 2 B U := contDiffOn_const.mul hρ_cd.neg
  have hB_cont : ContinuousOn B (Omega : Set _) :=
    hB_cd2.continuousOn.mono (subset_closure.trans hDU)
  obtain ⟨B_w, hBw_zero, hBv_ae, hBg_ae, hLB_memLp, hfB_ge⟩ :=
    barrier_w1p_data Omega hDb hUo hDU hMF hcD (hu_cd3.of_le (by norm_num)) hρ_cd hρ_zero hρ_op
  have hB_energy := barrier_w1p_energy Omega hDU hu_cd3 hB_cd2 hcoeff B_w hBg_ae hLB_memLp
  have hupper_ae : ∀ᵐ x ∂volume.restrict (Omega : Set _), g x ≤ B x :=
    weak_solution_le_barrier_ae Omega hc_coer_pos hcoeff (w_weak : W1p volume Omega 2) B_w
      w_weak.property hBw_zero hwg_ae hBv_ae hF_memLp hLB_memLp
      (fun x hxD ↦ by
        have hFx : -F x ≤ M_F := by linarith [(abs_le.mp (hF_bd x hxD)).1]
        exact hFx.trans (hfB_ge x hxD))
      hw_eq hB_energy hlower
  have hneg_ae : W1p.value (-(w_weak : W1p volume Omega 2)) =ᵐ[volume.restrict (Omega : Set _)]
      -g := by
    filter_upwards [W1p.value_neg_ae (w_weak : W1p volume Omega 2), hwg_ae] with x h1 h2
    simp only [h1, h2, Pi.neg_apply]
  have hneg_eq : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (mongeAmpereCofactor u) 0 0 (-(w_weak : W1p volume Omega 2))
        (v : W1p volume Omega 2) =
        ∫ x in (Omega : Set _), F x * W1p.value (v : W1p volume Omega 2) x := fun v ↦ by
    rw [energyFormH1_neg_left, hw_eq v, ← integral_neg]
    refine integral_congr_ae (.of_forall fun x ↦ by ring)
  have hlower_ae : ∀ᵐ x ∂volume.restrict (Omega : Set _), -g x ≤ B x :=
    weak_solution_le_barrier_ae Omega hc_coer_pos hcoeff (-(w_weak : W1p volume Omega 2)) B_w
      ((w1p0Submodule volume Omega 2).toSubmodule.neg_mem w_weak.property)
      hBw_zero hneg_ae hBv_ae (by simpa using hF_memLp.neg) hLB_memLp
      (fun x hxD ↦ ((abs_le.mp (hF_bd x hxD)).2).trans (hfB_ge x hxD))
      hneg_eq hB_energy hlower
  intro x hx
  exact abs_le.mpr ⟨by
    have h1 := le_on_open_of_ae_le Omega.isOpen hg_cont.neg hB_cont hlower_ae x hx
    dsimp only [B, Pi.neg_apply] at h1
    linarith,
    le_on_open_of_ae_le Omega.isOpen hg_cont hB_cont hupper_ae x hx⟩

/-- Step 1 helper: uniform ellipticity, smoothness, and measurability of `cof(D²u)`. -/
private lemma cofactor_elliptic_smooth_data {m : ℕ}
    {D U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    (hUo : IsOpen U) (hDU : closure D ⊆ U)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hu_cd : ContDiffOn ℝ ∞ u U)
    (hu_psd : ∀ x ∈ U, (mongeAmpereHessian u x).PosSemidef)
    (hu_det : ∀ x ∈ U, lam ≤ mongeAmpereDet u x) :
    ∃ M : ℝ, 0 < M ∧
      UniformlyEllipticOn D (mongeAmpereCofactor u) (lam / M) (M ^ m) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun x ↦ mongeAmpereCofactor u x i j) D) ∧
      AEStronglyMeasurable (mongeAmpereCofactor u) (volume.restrict D) := by
  have hcl_comp : IsCompact (closure D) := hDb.isCompact_closure
  have hD_sub_U : D ⊆ U := subset_closure.trans hDU
  have hu_cd2 : ContDiffOn ℝ 2 u U := hu_cd.of_le (by simp)
  have hd2_cont : ContinuousOn (iteratedFDeriv ℝ 2 u) (closure D) :=
    (continuousOn_iteratedFDeriv_two_of_isOpen hUo hu_cd2).mono hDU
  obtain ⟨M₀, hM₀⟩ := hcl_comp.exists_bound_of_continuousOn hd2_cont
  set M : ℝ := max (max M₀ 1) (lam ^ (((m + 1 : ℕ) : ℝ)⁻¹))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one ((le_max_right M₀ 1).trans (le_max_left _ _))
  have hlam_le_Mn : lam ≤ M ^ (m + 1) := by
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have h1 : lam ^ (((m + 1 : ℕ) : ℝ)⁻¹) ≤ M := le_max_right _ _
    have h2 := pow_le_pow_left₀ (by positivity) h1 (m + 1)
    rwa [← Real.rpow_natCast (lam ^ (((m + 1 : ℕ) : ℝ)⁻¹)) (m + 1),
      ← Real.rpow_mul hlam.le, inv_mul_cancel₀ hm_pos.ne', Real.rpow_one] at h2
  have ha_ell : UniformlyEllipticOn D (mongeAmpereCofactor u) (lam / M) (M ^ m) :=
    (uniformlyEllipticOn_hessian_and_cofactor_of_bounds (Nat.succ_pos m) hlam hM_pos
      hlam_le_Mn (fun x hx ↦ hu_psd x (hD_sub_U hx)) (fun x hx ↦ hu_det x (hD_sub_U hx))
      (fun x hx ↦ (hM₀ x (subset_closure hx)).trans
        ((le_max_left M₀ 1).trans (le_max_left _ _)))).2
  have hu_inf2 : ContDiffOn ℝ ((∞ : WithTop ℕ∞) + 2) u U :=
    (show (∞ : WithTop ℕ∞) + 2 = (∞ : WithTop ℕ∞) by
      change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((2 : ℕ∞) : WithTop ℕ∞) = ((⊤ : ℕ∞) : WithTop ℕ∞)
      rw [← WithTop.coe_add, top_add]).symm ▸ hu_cd
  have ha_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ mongeAmpereCofactor u x i j) D := fun i j ↦
    (contDiffOn_mongeAmpereCofactor_entry (m := ∞) hUo hu_inf2 i j).mono hD_sub_U
  have ha_meas : AEStronglyMeasurable (mongeAmpereCofactor u) (volume.restrict D) := by
    have _ : TopologicalSpace.PseudoMetrizableSpace
        (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace
        (Fin (m + 1) → Fin (m + 1) → ℝ))
    exact ((continuousOn_mongeAmpereCofactor hUo hu_cd2).mono hD_sub_U).aestronglyMeasurable
      hDo.measurableSet
  exact ⟨M, hM_pos, ha_ell, ha_smooth, ha_meas⟩

/-- Step 2a helper: Lax–Milgram weak Dirichlet solution on `W^{1,2}_0(Omega)`. -/
private lemma exists_weak_dirichlet_zero {m : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin (m + 1))))
    {u F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {c_coer : ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (mongeAmpereCofactor u x)
      ((0 : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) x)
      ((0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    (hc_coer_pos : 0 < c_coer)
    (hlower : ∀ v : W1p0 volume Omega 2,
      c_coer * ‖v‖ ^ 2 ≤
        energyFormH1 (mongeAmpereCofactor u) 0 0 (v : W1p volume Omega 2)
          (v : W1p volume Omega 2))
    (hF_memLp : MemLp (-F) 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))))) :
    ∃ w_weak : W1p0 volume Omega 2,
      ∀ v : W1p0 volume Omega 2,
        energyFormH1 (mongeAmpereCofactor u) 0 0 (w_weak : W1p volume Omega 2)
          (v : W1p volume Omega 2) =
          ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))),
            (-F x) * W1p.value (v : W1p volume Omega 2) x := by
  let fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    hF_memLp.toLp (-F)
  let hcoer : IsCoercive (energyFormH1L0 (mu := volume) (Omega := Omega)
      (a := mongeAmpereCofactor u) (b := 0) (c := 0) hcoeff) :=
    isCoercive_energyFormH1L0 (mu := volume) (Omega := Omega)
      (a := mongeAmpereCofactor u) (b := 0) (c := 0) hcoeff hc_coer_pos hlower
  let w_weak : W1p0 volume Omega 2 := weakSolutionDirichlet hcoeff hcoer fLp
  have hw_sol : IsWeakSolutionDirichlet (mongeAmpereCofactor u) 0 0 fLp w_weak :=
    isWeakSolutionDirichlet_weakSolutionDirichlet hcoeff hcoer fLp
  refine ⟨w_weak, fun v ↦ ?_⟩
  have h1 : energyFormH1 (mongeAmpereCofactor u) 0 0 (w_weak : W1p volume Omega 2)
      (v : W1p volume Omega 2) =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        fLp x * W1p.value (v : W1p volume Omega 2) x :=
    (isWeakSolutionDirichlet_iff (a := mongeAmpereCofactor u) (b := 0) (c := 0) fLp w_weak).1
      hw_sol v
  refine h1.trans (integral_congr_ae ?_)
  filter_upwards [hF_memLp.coeFn_toLp] with x hx
  rw [hx, Pi.neg_apply]

/-- Step 2b helper: `H¹₀(Omega)` coercivity bound for `energyFormH1 (mongeAmpereCofactor u) 0 0`. -/
private lemma weak_dirichlet_coercive {m : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin (m + 1)))) {R : ℝ}
    (hD_ball : (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ ball 0 R)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {lam M : ℝ}
    (ha_ell : UniformlyEllipticOn (Omega : Set _) (mongeAmpereCofactor u) (lam / M) (M ^ m))
    (ha_meas : AEStronglyMeasurable (mongeAmpereCofactor u) (volume.restrict (Omega : Set _))) :
    ∀ v : W1p0 volume Omega 2,
      (lam / M) ^ 2 / (2 * (lam / M) * ((2 * R) ^ 2 + 1)) * ‖v‖ ^ 2 ≤
        energyFormH1 (mongeAmpereCofactor u) 0 0 (v : W1p volume Omega 2)
          (v : W1p volume Omega 2) := fun v ↦ by
  have h1 := ha_ell.mul_norm_sq_le_energyFormH1_self_of_subset_ball (Omega := Omega)
    (b := 0) (c := 0) ha_meas aestronglyMeasurable_const aestronglyMeasurable_const
    (beta := 0) (fun _ _ ↦ by simp) (gamma := 0) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
    hD_ball v.property
  simpa using h1

/-- Step 6 helper: extending `g` by zero outside `D` preserves `C^∞(D)`, PDE, and continuity. -/
private lemma extend_by_zero_classical_dirichlet {m : ℕ}
    {D U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hDo : IsOpen D)
    (hUo : IsOpen U) (hDU : closure D ⊆ U)
    {u F ρ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {M_F c_D : ℝ}
    (hg_cd : ContDiffOn ℝ ∞ g D)
    (hg_pde : ∀ x ∈ D, linearizedMongeAmpereDriftOp u 0 g x = F x)
    (hg_abs : ∀ x ∈ D, |g x| ≤ (M_F / c_D) * (-ρ x))
    (hρ_cd : ContDiffOn ℝ 2 ρ U) (hρ_zero : ∀ x ∈ frontier D, ρ x = 0) :
    ∃ w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ContDiffOn ℝ ∞ w D ∧
      ContinuousOn w (closure D) ∧
      (∀ x ∈ frontier D, w x = 0) ∧
      (∀ x ∈ D, linearizedMongeAmpereDriftOp u 0 w x = F x) ∧
      (∀ x ∈ D, |w x| ≤ (M_F / c_D) * (-ρ x)) := by
  classical
  let B : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ (M_F / c_D) * (-ρ x)
  have hB_cd2 : ContDiffOn ℝ 2 B U := contDiffOn_const.mul hρ_cd.neg
  let w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ if x ∈ D then g x else 0
  have hw_eq_g : EqOn w g D := fun x hx ↦ by simp [w, hx]
  have hw_cd : ContDiffOn ℝ ∞ w D := hg_cd.congr hw_eq_g
  have hw_fr : ∀ x ∈ frontier D, w x = 0 := fun x hx ↦ by
    have hnot : x ∉ D := (hDo.frontier_eq ▸ hx).2
    simp [w, hnot]
  have hw_pde : ∀ x ∈ D, linearizedMongeAmpereDriftOp u 0 w x = F x := fun x hx ↦ by
    have hev : w =ᶠ[𝓝 x] g := eventually_of_mem (hDo.mem_nhds hx) fun y hy ↦ by simp [w, hy]
    have hfd1 : fderiv ℝ w =ᶠ[𝓝 x] fderiv ℝ g := hev.fderiv
    have hfd2 : fderiv ℝ (fderiv ℝ w) x = fderiv ℝ (fderiv ℝ g) x := hfd1.fderiv_eq
    have heq : linearizedMongeAmpereDriftOp u 0 w x = linearizedMongeAmpereDriftOp u 0 g x := by
      rw [linearizedMongeAmpereDriftOp_eq_sum_add_inner,
        linearizedMongeAmpereDriftOp_eq_sum_add_inner, Pi.zero_apply,
        inner_zero_left, inner_zero_left, add_zero, add_zero, hfd2]
    exact heq.trans (hg_pde x hx)
  have hw_cont : ContinuousOn w (closure D) := fun x hx ↦ by
    by_cases hxD : x ∈ D
    · exact (hw_cd.continuousOn.continuousAt (hDo.mem_nhds hxD)).continuousWithinAt
    · have hx_fr : x ∈ frontier D := hDo.frontier_eq.symm ▸ ⟨hx, hxD⟩
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hB_cont_x : ContinuousAt B x :=
        hB_cd2.continuousOn.continuousAt (hUo.mem_nhds (hDU hx))
      have hB_x0 : B x = 0 := by simp [B, hρ_zero x hx_fr]
      obtain ⟨δ, hδ, hδB⟩ := Metric.continuousAt_iff.mp hB_cont_x ε hε
      refine ⟨δ, hδ, fun y _ hy ↦ ?_⟩
      rw [hw_fr x hx_fr, Real.dist_eq, sub_zero]
      by_cases hyD : y ∈ D
      · have hwy : w y = g y := by simp [w, hyD]
        rw [hwy]
        have h1 := hg_abs y hyD
        have h2 : |B y| < ε := by
          simpa [hB_x0, Real.dist_eq] using hδB hy
        have h3 : B y ≤ |B y| := le_abs_self _
        linarith
      · simp [w, hyD, hε]
  exact ⟨w, hw_cd, hw_cont, hw_fr, hw_pde, fun x hx ↦ by simpa [w, hx] using hg_abs x hx⟩

/-- **Classical zero-boundary Dirichlet solver for `L_{u, 0} w = F` with linear barrier decay.**
On a bounded open domain `D ⊆ ℝⁿ` (`n ≥ 1`) with an open neighborhood `U ⊇ closure D`, given:
* a smooth potential `u ∈ C^∞(U)` with `(mongeAmpereHessian u x).PosSemidef` and
  `lam ≤ mongeAmpereDet u x` (`lam > 0`) on `U`,
* a smooth right-hand side `F ∈ C^∞(U)` bounded by `|F| ≤ M_F` on `D`,
* a `C²` strict subsolution barrier `ρ ∈ C²(U)` with `ρ < 0` on `D`, `ρ = 0` on `frontier D`,
  and `c_D ≤ L_{u, 0} ρ` (`c_D > 0`) on `D`,

there exists a classical solution `w : ℝⁿ → ℝ` such that:
1. `ContDiffOn ℝ ∞ w D` and `ContinuousOn w (closure D)`;
2. `w = 0` on `frontier D` and `L_{u, 0} w = F` everywhere on `D`;
3. `|w x| ≤ (M_F / c_D) * (-ρ x)` for all `x ∈ D`. -/
theorem exists_classical_dirichlet_zero_of_smooth {n : ℕ} (hn : 1 ≤ n)
    {D U : Set (EuclideanSpace ℝ (Fin n))} (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    (hUo : IsOpen U) (hDU : closure D ⊆ U)
    {u F ρ : EuclideanSpace ℝ (Fin n) → ℝ} {lam M_F c_D : ℝ}
    (hlam : 0 < lam) (hMF : 0 ≤ M_F) (hcD : 0 < c_D)
    (hu_cd : ContDiffOn ℝ ∞ u U)
    (hu_psd : ∀ x ∈ U, (mongeAmpereHessian u x).PosSemidef)
    (hu_det : ∀ x ∈ U, lam ≤ mongeAmpereDet u x)
    (hF_cd : ContDiffOn ℝ ∞ F U) (hF_bd : ∀ x ∈ D, |F x| ≤ M_F)
    (hρ_cd : ContDiffOn ℝ 2 ρ U) (_hρ_neg : ∀ x ∈ D, ρ x < 0)
    (hρ_zero : ∀ x ∈ frontier D, ρ x = 0)
    (hρ_op : ∀ x ∈ D, c_D ≤ linearizedMongeAmpereDriftOp u 0 ρ x) :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ ∞ w D ∧
      ContinuousOn w (closure D) ∧
      (∀ x ∈ frontier D, w x = 0) ∧
      (∀ x ∈ D, linearizedMongeAmpereDriftOp u 0 w x = F x) ∧
      (∀ x ∈ D, |w x| ≤ (M_F / c_D) * (-ρ x)) := by
  cases n with
  | zero => omega
  | succ m =>
    let Omega : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨D, hDo⟩
    have hu_cd3 : ContDiffOn ℝ 3 u U := hu_cd.of_le (by simp)
    obtain ⟨M, hM_pos, ha_ell, ha_smooth, ha_meas⟩ :=
      cofactor_elliptic_smooth_data hDo hDb hUo hDU hlam hu_cd hu_psd hu_det
    obtain ⟨R, _hR_pos, hD_ball⟩ := hDb.subset_ball_lt 0 0
    have hF_memLp : MemLp (-F) 2 (volume.restrict D) :=
      (hF_cd.continuousOn.neg.mono hDU).memLp_restrict_of_subset_isCompact hDb.isCompact_closure
        hDo.measurableSet subset_closure 2
    have hcoeff := memLp_energyIntegrand_of_bounds (mu := volume) (Omega := Omega)
      (a := mongeAmpereCofactor u) (b := 0) (c := 0) (beta := 0) (gamma := 0)
      ha_ell.upper_nonneg ha_meas aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ hx η ξ ↦ ha_ell.upper_bound hx η ξ) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    have hlower := weak_dirichlet_coercive Omega hD_ball ha_ell ha_meas
    have hc_coer_pos : 0 < (lam / M) ^ 2 / (2 * (lam / M) * ((2 * R) ^ 2 + 1)) := by
      have hlamM : 0 < lam / M := div_pos hlam hM_pos
      positivity
    obtain ⟨w_weak, hw_eq⟩ :=
      exists_weak_dirichlet_zero Omega hcoeff hc_coer_pos hlower hF_memLp
    obtain ⟨g, hg_cd, hwg_ae, hg_pde⟩ :=
      weak_solution_smooth_classical_pde hDo hDb hUo hDU hu_cd3 hF_cd ha_ell ha_smooth
        w_weak hw_eq
    have hg_abs : ∀ x ∈ D, |g x| ≤ (M_F / c_D) * (-ρ x) :=
      weak_solution_abs_le_barrier Omega hDb hUo hDU hMF hcD hc_coer_pos hu_cd3 hF_memLp hF_bd
        hρ_cd hρ_zero hρ_op hcoeff w_weak hg_cd.continuousOn hwg_ae hw_eq hlower
    exact extend_by_zero_classical_dirichlet hDo hUo hDU hg_cd hg_pde hg_abs hρ_cd hρ_zero

end TauCeti.PDE
