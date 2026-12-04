module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.MongeAmpere.Basic
public import TauCeti.Analysis.Convex.MongeAmpere.Comparison
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Classical

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Global Monge–Ampère Barrier, Lipschitz, and Sobolev Bridge Estimates

Under standard Lean axioms, barrier, Lipschitz, Monge–Ampère measure, and `W^{2,q}` bridge lemmas
on bounded
uniformly convex `C³` domains `Ω ⊆ ℝⁿ` (`n ≥ 1`), used to reduce global `W^{2,1+ε}`
regularity to a uniform `L^q` estimate for the Euclidean Laplacian `Δ u`.
-/

public section

noncomputable section

namespace TauCeti.PDE.MongeAmpere

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient Matrix NNReal RealInnerProductSpace

/-- The `n × n` Euclidean Hessian matrix of `u : ℝⁿ → ℝ` at `x`. -/
private def hessMat {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

private lemma hessMat_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessMat u x i j =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl

private lemma hessMat_isSymm {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    (hessMat u x).IsSymm := by
  ext i j
  exact hu.isSymmSndFDerivAt (by norm_num) (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

private lemma dotProduct_hessMat_mulVec {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x η ξ : EuclideanSpace ℝ (Fin n)) :
    WithLp.ofLp η ⬝ᵥ (hessMat u x *ᵥ WithLp.ofLp ξ) =
      fderiv ℝ (fderiv ℝ u) x η ξ := by
  have hexp : ∀ v : EuclideanSpace ℝ (Fin n),
      v = ∑ i : Fin n, v i • EuclideanSpace.single i 1 :=
    fun v ↦ by ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hexp η, hexp ξ]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, dotProduct, Matrix.mulVec, hessMat_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma det_hessMat {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : (hessMat u x).det = (fderiv ℝ (∇ u) x).det := by
  rw [TauCeti.fderiv_gradient, (EuclideanSpace.basisFun (Fin n) ℝ).det_hessianOperator u x,
    ← Matrix.det_transpose]
  congr 1; ext i j; simp [hessMat_apply, EuclideanSpace.basisFun_apply]

private lemma trace_hessMat_eq_laplacian {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix.trace (hessMat u x) = Δ u x := by
  rw [Matrix.trace,
    laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, hessMat_apply, iteratedFDeriv_two_apply]
  simp [EuclideanSpace.basisFun_apply]

private lemma hessMat_posSemidef_of_convexOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hu_conv : ConvexOn ℝ Ω u) (hu_cd : ContDiffOn ℝ 2 u Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) : (hessMat u x).PosSemidef := by
  have hx_at : ContDiffAt ℝ 2 u x := hu_cd.contDiffAt (hΩ.mem_nhds hx)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (hessMat_isSymm hx_at).eq, fun v ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hq : 0 ≤ ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ :=
    (hu_conv.isPositive_of_hasFDerivAt_gradient (hΩ.mem_nhds hx)
      (eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦
        (hu_cd.contDiffAt (hΩ.mem_nhds hy)).differentiableAt two_ne_zero)
      ((hx_at.eventually_differentiableAt_gradient le_rfl).self_of_nhds).hasFDerivAt)
        |>.inner_nonneg_left w
  rw [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left] at hq
  simpa [w, star_trivial, ← dotProduct_hessMat_mulVec u x w w] using hq

/-- For a convex `C²` function `u` on an open set `Ω`, at every `x ∈ Ω`, `0 ≤ Δ u x` and
`‖iteratedFDeriv ℝ 2 u x‖ ≤ Δ u x`. -/
theorem norm_iteratedFDeriv_two_le_laplacian {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hu_conv : ConvexOn ℝ Ω u) (hu_cd : ContDiffOn ℝ 2 u Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    0 ≤ Δ u x ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ Δ u x := by
  have hpsd : (hessMat u x).PosSemidef := hessMat_posSemidef_of_convexOn hΩ hu_conv hu_cd hx
  set hA := hpsd.isHermitian
  set b := hA.eigenvectorBasis
  set μ := hA.eigenvalues
  have hμ_nn : ∀ i, 0 ≤ μ i := hpsd.eigenvalues_nonneg
  have htr : Δ u x = ∑ i : Fin n, μ i := by
    rw [← trace_hessMat_eq_laplacian, hA.trace_eq_sum_eigenvalues]
    simp [μ]
  have hΔ_nn : 0 ≤ Δ u x := htr ▸ Finset.sum_nonneg fun i _ ↦ hμ_nn i
  refine ⟨hΔ_nn, ?_⟩
  refine ContinuousMultilinearMap.opNorm_le_bound hΔ_nn fun m ↦ ?_
  have hrepr : ∀ η ξ : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fderiv ℝ u) x η ξ =
        ∑ i : Fin n, μ i * ⟪b i, η⟫_ℝ * ⟪b i, ξ⟫_ℝ :=
    fun η ξ ↦ by
      rw [← dotProduct_hessMat_mulVec]
      have h1 : WithLp.ofLp η ⬝ᵥ (hessMat u x *ᵥ WithLp.ofLp ξ) =
          ⟪η, (hessMat u x).toEuclideanLin ξ⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, dotProduct_comm]
      have hAeig : ∀ i, (hessMat u x).toEuclideanLin (b i) = μ i • b i :=
        hA.toEuclideanLin_eigenvectorBasis
      conv_lhs => rw [h1, ← b.sum_repr' η, ← b.sum_repr' ξ, map_sum]
      simp_rw [map_smul, hAeig, smul_smul]
      rw [b.orthonormal.inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [starRingEnd_apply, star_trivial]; ring
  have hparseval : ∀ v : EuclideanSpace ℝ (Fin n),
      ∑ i : Fin n, (⟪b i, v⟫_ℝ) ^ 2 = ‖v‖ ^ 2 :=
    fun v ↦ by
      have h := b.sum_sq_norm_inner_right v
      simpa only [Real.norm_eq_abs, sq_abs] using h
  have hμ_le : ∀ i, μ i ≤ Δ u x := fun i ↦ by
    rw [htr]
    exact Finset.single_le_sum (fun j _ ↦ hμ_nn j) (Finset.mem_univ i)
  rw [iteratedFDeriv_two_apply, Real.norm_eq_abs, hrepr (m 0) (m 1), Fin.prod_univ_two]
  calc |∑ i : Fin n, μ i * ⟪b i, m 0⟫_ℝ * ⟪b i, m 1⟫_ℝ|
      ≤ ∑ i : Fin n, |μ i * ⟪b i, m 0⟫_ℝ * ⟪b i, m 1⟫_ℝ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, Δ u x * (|⟪b i, m 0⟫_ℝ| * |⟪b i, m 1⟫_ℝ|) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (hμ_nn i), mul_assoc]
          exact mul_le_mul_of_nonneg_right (hμ_le i) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = Δ u x * ∑ i : Fin n, |⟪b i, m 0⟫_ℝ| * |⟪b i, m 1⟫_ℝ| :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Δ u x * (Real.sqrt (∑ i : Fin n, |⟪b i, m 0⟫_ℝ| ^ 2) *
          Real.sqrt (∑ i : Fin n, |⟪b i, m 1⟫_ℝ| ^ 2)) :=
        mul_le_mul_of_nonneg_left (by
          simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
            (fun i ↦ |⟪b i, m 0⟫_ℝ|) (fun i ↦ |⟪b i, m 1⟫_ℝ|)) hΔ_nn
    _ = Δ u x * (‖m 0‖ * ‖m 1‖) := by
        simp only [sq_abs, hparseval, Real.sqrt_sq (norm_nonneg _)]

/-- Two-sided Monge–Ampère measure bounds from pointwise determinant bounds on a convex `C²`
function on an open set `Ω`. -/
theorem mongeAmpereMeasure_ite_bounds_of_det {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam : ℝ}
    (hΩ : IsOpen Ω) (hu_conv : ConvexOn ℝ Ω u) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hlam : 0 ≤ lam) (hLam : 0 ≤ Lam)
    (hdet : ∀ x ∈ Ω, lam ≤ (fderiv ℝ (∇ u) x).det ∧
      (fderiv ℝ (∇ u) x).det ≤ Lam) :
    (lam.toNNReal : ℝ≥0∞) • volume.restrict Ω ≤
      mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ∧
    mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
      (Lam.toNNReal : ℝ≥0∞) • volume.restrict Ω := by
  have hd : DifferentiableOn ℝ u Ω := fun x hx ↦
    ((hu_cd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt two_ne_zero).differentiableWithinAt
  have hd₂ : DifferentiableOn ℝ (∇ u) Ω := fun x hx ↦
    (((hu_cd.contDiffAt (hΩ.mem_nhds hx)).eventually_differentiableAt_gradient
      le_rfl).self_of_nhds).differentiableWithinAt
  rw [mongeAmpereMeasure_ite_eq_withDensity_det volume hΩ hu_conv hd hd₂]
  constructor
  · refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [_root_.smul_apply, smul_eq_mul, withDensity_apply _ hs]
    calc (lam.toNNReal : ℝ≥0∞) * (volume.restrict Ω) s
        = ∫⁻ _ in s, (lam.toNNReal : ℝ≥0∞) ∂(volume.restrict Ω) := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ (∇ u) x).det ∂(volume.restrict Ω) := by
            refine setLIntegral_mono_ae' hs ?_
            filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx _
            rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal lam hlam]
            exact ENNReal.ofReal_le_ofReal (hdet x hx).1
  · refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [_root_.smul_apply, smul_eq_mul, withDensity_apply _ hs]
    calc ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ (∇ u) x).det ∂(volume.restrict Ω)
        ≤ ∫⁻ _ in s, (Lam.toNNReal : ℝ≥0∞) ∂(volume.restrict Ω) := by
            refine setLIntegral_mono_ae' hs ?_
            filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx _
            rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal Lam hLam]
            exact ENNReal.ofReal_le_ofReal (hdet x hx).2
      _ = (Lam.toNNReal : ℝ≥0∞) * (volume.restrict Ω) s := setLIntegral_const _ _

/-- A `C²` function on a convex open set whose Hessian quadratic form is everywhere nonnegative
is convex on `Ω`. -/
theorem convexOn_of_hessian_nonneg {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hw : ContDiffOn ℝ 2 w Ω)
    (hpos : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
      0 ≤ ⟪fderiv ℝ (∇ w) x v, v⟫_ℝ) :
    ConvexOn ℝ Ω w := by
  refine ⟨hΩc, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ w (x + t • (y - x))
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω := fun t ht ↦ by
    have hmem := hΩc hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hcomb : (1 - t) • x + t • y = x + t • (y - x) := by module
    rwa [← hcomb]
  have hg_cd : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 g t := fun t ht ↦
    (hw.contDiffAt (hΩo.mem_nhds (hseg t ht))).comp t
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hg_d1 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g ⟪∇ w (x + t • (y - x)), y - x⟫_ℝ t := fun t ht ↦ by
    have hpt : HasFDerivAt w (InnerProductSpace.toDual ℝ _ (∇ w (x + t • (y - x))))
        (x + t • (y - x)) :=
      hasGradientAt_iff_hasFDerivAt.mp
        ((hw.contDiffAt (hΩo.mem_nhds (hseg t ht))).differentiableAt two_ne_zero).hasGradientAt
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using (hasDerivAt_id t).smul_const (y - x) |>.const_add x
    change HasDerivAt (w ∘ fun s ↦ x + s • (y - x)) _ t
    exact (hpt.comp_hasDerivAt t hline).congr_deriv (by simp)
  have hg_d2 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ ⟪∇ w (x + s • (y - x)), y - x⟫_ℝ)
        ⟪fderiv ℝ (∇ w) (x + t • (y - x)) (y - x), y - x⟫_ℝ t := fun t ht ↦ by
    have hgd : HasFDerivAt (∇ w) (fderiv ℝ (∇ w) (x + t • (y - x))) (x + t • (y - x)) :=
      (((hw.contDiffAt (hΩo.mem_nhds (hseg t ht))).eventually_differentiableAt_gradient
        le_rfl).self_of_nhds).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using (hasDerivAt_id t).smul_const (y - x) |>.const_add x
    have hcomp := hgd.comp_hasDerivAt t hline
    simpa [Function.comp_def] using hcomp.inner ℝ (hasDerivAt_const t (y - x))
  have hg_conv : ConvexOn ℝ (Icc 0 1) g := by
    have hint : interior (Icc (0 : ℝ) 1) = Ioo 0 1 := interior_Icc
    refine convexOn_of_deriv2_nonneg (convex_Icc 0 1) ?_ ?_ ?_ ?_
    · exact fun t ht ↦ (hg_cd t ht).continuousAt.continuousWithinAt
    · rw [hint]
      exact fun t ht ↦ (hg_d1 t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · rw [hint]
      intro t ht
      have hsub : Ioo (0 : ℝ) 1 ⊆ Icc 0 1 := Ioo_subset_Icc_self
      have heq : deriv g =ᶠ[𝓝 t] fun s ↦ ⟪∇ w (x + s • (y - x)), y - x⟫_ℝ := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact (hg_d1 s (hsub hs)).deriv
      exact ((hg_d2 t (hsub ht)).congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
    · rw [hint]
      intro t ht
      have hsub : Ioo (0 : ℝ) 1 ⊆ Icc 0 1 := Ioo_subset_Icc_self
      have heq : deriv g =ᶠ[𝓝 t] fun s ↦ ⟪∇ w (x + s • (y - x)), y - x⟫_ℝ := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact (hg_d1 s (hsub hs)).deriv
      change 0 ≤ deriv (deriv g) t
      rw [heq.deriv_eq, (hg_d2 t (hsub ht)).deriv]
      exact hpos _ (hseg t (hsub ht)) (y - x)
  have hmid := hg_conv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  have hcomb : a • x + b • y = x + b • (y - x) := by
    have ha' : a = 1 - b := by linarith
    rw [ha', sub_smul, one_smul, smul_sub]; abel
  simpa [g, hcomb] using hmid

/-- A `C²` function with Hessian quadratic form bounded below by `μ ‖v‖²` (`μ ≥ 0`) has
`(fderiv ℝ (∇ w) x).det ≥ μ ^ n`. -/
theorem det_fderiv_gradient_ge_pow {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hw : ContDiffAt ℝ 2 w x) (hμ : 0 ≤ μ)
    (hlow : ∀ v : EuclideanSpace ℝ (Fin n),
      μ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ w) x v, v⟫_ℝ) :
    μ ^ n ≤ (fderiv ℝ (∇ w) x).det := by
  have hsymm : (hessMat w x).IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hessMat_isSymm hw).eq
  rw [← det_hessMat, hsymm.det_eq_prod_eigenvalues]
  have heig : ∀ i : Fin n, μ ≤ hsymm.eigenvalues i := fun i ↦ by
    let v : EuclideanSpace ℝ (Fin n) := hsymm.eigenvectorBasis i
    have hv : ‖v‖ = 1 := hsymm.eigenvectorBasis.orthonormal.1 i
    have hq : ⟪fderiv ℝ (∇ w) x v, v⟫_ℝ = hsymm.eigenvalues i := by
      rw [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left,
        ← dotProduct_hessMat_mulVec]
      have h1 : WithLp.ofLp v ⬝ᵥ (hessMat w x *ᵥ WithLp.ofLp v) =
          ⟪v, (hessMat w x).toEuclideanLin v⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, dotProduct_comm]
      rw [h1, hsymm.toEuclideanLin_eigenvectorBasis]
      change ⟪v, hsymm.eigenvalues i • v⟫_ℝ = hsymm.eigenvalues i
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hv]; ring
    simpa [hv, hq] using hlow v
  calc μ ^ n = ∏ _i : Fin n, μ := by simp
    _ ≤ ∏ i : Fin n, hsymm.eigenvalues i := by
        gcongr with i _
        exact heig i

/-- Every ray from an interior point `x ∈ Ω` in a nonzero direction `v` hits `frontier Ω` at
some positive time `t > 0`, with the open segment remaining in `Ω`. -/
theorem exists_ray_hit_frontier {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {x v : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) (hv : v ≠ 0) :
    ∃ t > 0, x + t • v ∈ frontier Ω ∧ ∀ s ∈ Ico (0 : ℝ) t, x + s • v ∈ Ω := by
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ x + t • v ∉ Ω}
  obtain ⟨R, hR⟩ := hΩb.subset_closedBall x
  have hS_ne : S.Nonempty := by
    refine ⟨(max R 0 + 1) / ‖v‖, div_nonneg (by positivity) (norm_nonneg v), ?_⟩
    intro hmem
    have hdist : ‖(x + ((max R 0 + 1) / ‖v‖) • v) - x‖ ≤ R := by
      simpa [mem_closedBall, dist_eq_norm] using hR hmem
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)] at hdist
    linarith [le_max_left R 0]
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
  let t₀ := sInf S
  have ht₀_nn : 0 ≤ t₀ := le_csInf hS_ne fun _ ht ↦ ht.1
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter (hΩo.isClosed_compl.preimage
      (continuous_const.add (continuous_id.smul continuous_const)))
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_pos : 0 < t₀ := by
    rcases ht₀_nn.eq_or_lt with h0 | hpos
    · exfalso; exact ht₀_mem.2 (by simpa [← h0] using hx)
    · exact hpos
  have hseg : ∀ s ∈ Ico (0 : ℝ) t₀, x + s • v ∈ Ω := fun s hs ↦ by
    by_contra hnot
    exact not_lt_of_ge (csInf_le hS_bdd ⟨hs.1, hnot⟩) hs.2
  refine ⟨t₀, ht₀_pos, ⟨?_, ?_⟩, hseg⟩
  · refine mem_closure_iff_seq_limit.mpr
      ⟨fun k ↦ x + ((1 - 1 / ((k : ℝ) + 2)) * t₀) • v, ?_, ?_⟩
    · intro k
      have hk1 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk2 : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one hk1]; linarith
      have hk3 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      exact hseg _ ⟨mul_nonneg (by linarith) ht₀_pos.le,
        mul_lt_of_lt_one_left ht₀_pos (by linarith)⟩
    · have htend : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) * t₀)
          atTop (𝓝 t₀) := by
        have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const t₀
      exact tendsto_const_nhds.add (htend.smul_const v)
  · intro hint
    exact ht₀_mem.2 (interior_subset hint)

/-- Maximum principle for a convex function on a bounded open convex domain that is continuous on
the closure and nonpositive on the frontier. -/
theorem nonpos_of_convexOn_of_frontier_nonpos {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hn : 0 < n) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hf_conv : ConvexOn ℝ Ω f) (hf_cont : ContinuousOn f (closure Ω))
    (hfr : ∀ z ∈ frontier Ω, f z ≤ 0) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    f x ≤ 0 := by
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have hv : v ≠ 0 := by
    intro h0
    have := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w ⟨0, hn⟩) h0
    simp [v] at this
  obtain ⟨t₁, ht₁, hfr₁, hseg₁⟩ := exists_ray_hit_frontier hΩo hΩb hx hv
  obtain ⟨t₂, ht₂, hfr₂, hseg₂⟩ :=
    exists_ray_hit_frontier hΩo hΩb hx (neg_ne_zero.mpr hv)
  have hlim : ∀ ε ∈ Ioo (0 : ℝ) 1,
      f x ≤ (t₂ / (t₁ + t₂)) * f (x + (ε * t₁) • v) +
        (t₁ / (t₁ + t₂)) * f (x + (ε * t₂) • (-v)) := fun ε hε ↦ by
    have ha : 0 ≤ t₂ / (t₁ + t₂) := by positivity
    have hb : 0 ≤ t₁ / (t₁ + t₂) := by positivity
    have hab : t₂ / (t₁ + t₂) + t₁ / (t₁ + t₂) = 1 := by field_simp; ring
    have h1 : x + (ε * t₁) • v ∈ Ω :=
      hseg₁ _ ⟨mul_nonneg hε.1.le ht₁.le, mul_lt_of_lt_one_left ht₁ hε.2⟩
    have h2 : x + (ε * t₂) • (-v) ∈ Ω :=
      hseg₂ _ ⟨mul_nonneg hε.1.le ht₂.le, mul_lt_of_lt_one_left ht₂ hε.2⟩
    have hcomb : (t₂ / (t₁ + t₂)) • (x + (ε * t₁) • v) +
        (t₁ / (t₁ + t₂)) • (x + (ε * t₂) • (-v)) = x := by
      have hsc :
          (t₂ / (t₁ + t₂)) * (ε * t₁) - (t₁ / (t₁ + t₂)) * (ε * t₂) = 0 := by
        field_simp; ring
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_neg, ← add_assoc,
        add_right_comm _ _ ((t₁ / (t₁ + t₂)) • x), ← add_smul, hab, one_smul,
        add_assoc, ← sub_eq_add_neg, ← sub_smul, hsc, zero_smul, add_zero]
    have hcv := hf_conv.2 h1 h2 ha hb hab
    rw [hcomb] at hcv
    simpa [smul_eq_mul] using hcv
  have ht1 : Tendsto (fun ε : ℝ ↦ x + (ε * t₁) • v) (𝓝[<] 1)
      (𝓝[closure Ω] (x + t₁ • v)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun ε : ℝ ↦ x + (ε * t₁) • v) := by fun_prop
      have : Tendsto (fun ε : ℝ ↦ x + (ε * t₁) • v) (𝓝 1) (𝓝 (x + t₁ • v)) := by
        simpa using hcont.continuousAt (x := (1 : ℝ)).tendsto
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ε hε
      exact subset_closure
        (hseg₁ _ ⟨mul_nonneg hε.1.le ht₁.le, mul_lt_of_lt_one_left ht₁ hε.2⟩)
  have ht2 : Tendsto (fun ε : ℝ ↦ x + (ε * t₂) • (-v)) (𝓝[<] 1)
      (𝓝[closure Ω] (x + t₂ • (-v))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun ε : ℝ ↦ x + (ε * t₂) • (-v)) := by fun_prop
      have : Tendsto (fun ε : ℝ ↦ x + (ε * t₂) • (-v)) (𝓝 1)
          (𝓝 (x + t₂ • (-v))) := by
        simpa using hcont.continuousAt (x := (1 : ℝ)).tendsto
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ε hε
      exact subset_closure
        (hseg₂ _ ⟨mul_nonneg hε.1.le ht₂.le, mul_lt_of_lt_one_left ht₂ hε.2⟩)
  have hflim : Tendsto (fun ε : ℝ ↦ (t₂ / (t₁ + t₂)) * f (x + (ε * t₁) • v) +
      (t₁ / (t₁ + t₂)) * f (x + (ε * t₂) • (-v))) (𝓝[<] 1)
      (𝓝 ((t₂ / (t₁ + t₂)) * f (x + t₁ • v) +
        (t₁ / (t₁ + t₂)) * f (x + t₂ • (-v)))) :=
    (((hf_cont _ (frontier_subset_closure hfr₁)).tendsto.comp ht1).const_mul _).add
      (((hf_cont _ (frontier_subset_closure hfr₂)).tendsto.comp ht2).const_mul _)
  have hle : f x ≤ (t₂ / (t₁ + t₂)) * f (x + t₁ • v) +
      (t₁ / (t₁ + t₂)) * f (x + t₂ • (-v)) :=
    ge_of_tendsto hflim (by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ε hε
      exact hlim ε hε)
  have h1 : f (x + t₁ • v) ≤ 0 := hfr _ hfr₁
  have h2 : f (x + t₂ • (-v)) ≤ 0 := hfr _ hfr₂
  have ha : 0 ≤ t₂ / (t₁ + t₂) := by positivity
  have hb : 0 ≤ t₁ / (t₁ + t₂) := by positivity
  nlinarith

/-- Global two-sided barrier, `L∞` bound, and gradient bound for convex `C²` Monge–Ampère
solutions with `C³` boundary datum on a bounded uniformly convex `C²` domain. -/
theorem exists_global_barrier_and_grad_bounds {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hn : 0 < n) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    (hWo : IsOpen W) (hclW : closure Ω ⊆ W) (hρ2 : ContDiffOn ℝ 2 ρ W) (hc : 0 < c)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) (hfrρ : ∀ x ∈ frontier Ω, ρ x = 0)
    (hhessρ : ∀ x ∈ W, ∀ v : EuclideanSpace ℝ (Fin n),
      c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    {Lam Mφ : ℝ} (hLam : 0 < Lam) (hMφ : 0 ≤ Mφ) :
    ∃ (A₀ B₀ M₀ L₀ : ℝ), 0 < A₀ ∧ 0 < B₀ ∧ 0 < M₀ ∧ 0 < L₀ ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, (fderiv ℝ (∇ u) x).det ≤ Lam) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        (∀ x ∈ closure Ω, φ x + A₀ * ρ x ≤ u x ∧ u x ≤ φ x - B₀ * ρ x) ∧
        (∀ x ∈ closure Ω, |u x| ≤ M₀) ∧
        (∀ x ∈ Ω, ‖∇ u x‖ ≤ L₀) := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hcomp : IsCompact (closure Ω) := hΩb.isCompact_closure
  obtain ⟨Mρ, hMρ⟩ := hcomp.exists_bound_of_continuousOn
    ((hρ2.continuousOn).mono hclW)
  have hgradρ_cont : ContinuousOn (∇ ρ) (closure Ω) := by
    refine ContinuousOn.mono ?_ hclW
    exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hρ2.continuousOn_fderiv_of_isOpen hWo (by norm_num))
  obtain ⟨Gρ, hGρ⟩ := hcomp.exists_bound_of_continuousOn hgradρ_cont
  let A₀ : ℝ := (Mφ + Lam ^ ((n : ℝ)⁻¹) + 1) / c
  let B₀ : ℝ := (Mφ + 1) / c
  have hA₀ : 0 < A₀ := by positivity
  have hB₀ : 0 < B₀ := by positivity
  let M₀ : ℝ := Mφ + (A₀ + B₀) * max Mρ 0 + 1
  let L₀ : ℝ := Mφ + A₀ * max Gρ 0 + 1
  have hM₀ : 0 < M₀ := by positivity
  have hL₀ : 0 < L₀ := by positivity
  refine ⟨A₀, B₀, M₀, L₀, hA₀, hB₀, hM₀, hL₀,
    fun {u φ} hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry ↦ ?_⟩
  have hφ2 : ContDiffOn ℝ 2 φ Ω := hφ_cd.of_le (by norm_num)
  have hρ2Ω : ContDiffOn ℝ 2 ρ Ω := hρ2.mono (subset_closure.trans hclW)
  have hφ_hess : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
      |⟪fderiv ℝ (∇ φ) x v, v⟫_ℝ| ≤ Mφ * ‖v‖ ^ 2 := fun x hx v ↦ by
    rw [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left,
      show fderiv ℝ (fderiv ℝ φ) x v v = iteratedFDeriv ℝ 2 φ x ![v, v] from
        (iteratedFDeriv_two_apply φ x ![v, v]).symm]
    calc |iteratedFDeriv ℝ 2 φ x ![v, v]|
        ≤ ‖iteratedFDeriv ℝ 2 φ x‖ * ∏ k : Fin 2, ‖(![v, v] : Fin 2 → _) k‖ :=
          (iteratedFDeriv ℝ 2 φ x).le_opNorm ![v, v]
      _ = ‖iteratedFDeriv ℝ 2 φ x‖ * ‖v‖ ^ 2 := by simp [Fin.prod_univ_two, sq]
      _ ≤ Mφ * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (hφ_b 2 (by omega) x hx) (sq_nonneg _)
  have hφ_grad : ∀ x ∈ Ω, ‖∇ φ x‖ ≤ Mφ := fun x hx ↦ by
    rw [norm_gradient_eq_norm_fderiv, ← norm_iteratedFDeriv_one]
    exact hφ_b 1 (by omega) x hx
  have hφ_val : ∀ x ∈ Ω, |φ x| ≤ Mφ := fun x hx ↦ by
    have := hφ_b 0 (by omega) x hx
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have hρ_nonpos : ∀ x ∈ closure Ω, ρ x ≤ 0 := fun x hx ↦ by
    by_cases hxΩ : x ∈ Ω
    · exact ((hsign x (hclW hx)).mp hxΩ).le
    · exact (hfrρ x ⟨hx, by rwa [hΩo.interior_eq]⟩).le
  -- Lower barrier `wLow = φ + A₀ * ρ`
  let wLow : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ φ x + A₀ * ρ x
  have hwLow_cd : ContDiffOn ℝ 2 wLow Ω := hφ2.add (contDiffOn_const.mul hρ2Ω)
  have hwLow_cont : ContinuousOn wLow (closure Ω) :=
    hφ_c.add (continuousOn_const.mul (hρ2.continuousOn.mono hclW))
  have hwLow_hess : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
      Lam ^ ((n : ℝ)⁻¹) * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ wLow) x v, v⟫_ℝ :=
    fun x hx v ↦ by
      have hgrad_eq : ∇ wLow =ᶠ[𝓝 x] fun y ↦ ∇ φ y + A₀ • ∇ ρ y := by
        filter_upwards [hΩo.mem_nhds hx] with y hy
        have hdφ := (hφ2.contDiffAt (hΩo.mem_nhds hy)).differentiableAt two_ne_zero
        have hdρ := (hρ2Ω.contDiffAt (hΩo.mem_nhds hy)).differentiableAt two_ne_zero
        have hfd : fderiv ℝ wLow y = fderiv ℝ φ y + A₀ • fderiv ℝ ρ y := by
          have h := (hdφ.hasFDerivAt.add (hdρ.hasFDerivAt.const_smul A₀)).fderiv
          have hfn : wLow = φ + A₀ • ρ := by ext z; simp [wLow, smul_eq_mul]
          rwa [hfn]
        simp only [gradient, hfd, map_add, map_smul]
      have hd1 : DifferentiableAt ℝ (∇ φ) x :=
        ((hφ2.contDiffAt (hΩo.mem_nhds hx)).eventually_differentiableAt_gradient
          le_rfl).self_of_nhds
      have hd2 : DifferentiableAt ℝ (∇ ρ) x :=
        ((hρ2Ω.contDiffAt (hΩo.mem_nhds hx)).eventually_differentiableAt_gradient
          le_rfl).self_of_nhds
      have hfd_eq : fderiv ℝ (∇ wLow) x = fderiv ℝ (∇ φ + A₀ • ∇ ρ) x :=
        hgrad_eq.fderiv_eq
      rw [hfd_eq, fderiv_add hd1 (hd2.const_smul A₀), fderiv_const_smul hd2]
      simp only [_root_.add_apply, _root_.smul_apply, inner_add_left, real_inner_smul_left]
      have h1 := (abs_le.mp (hφ_hess x hx v)).1
      have h2 := hhessρ x (hclW (subset_closure hx)) v
      have hAc : A₀ * c = Mφ + Lam ^ ((n : ℝ)⁻¹) + 1 := div_mul_cancel₀ _ hc.ne'
      nlinarith [sq_nonneg ‖v‖]
  have hwLow_conv : ConvexOn ℝ Ω wLow :=
    convexOn_of_hessian_nonneg hΩo hΩc hwLow_cd fun x hx v ↦
      le_trans (by positivity) (hwLow_hess x hx v)
  have hwLow_le : ∀ x ∈ closure Ω, wLow x ≤ u x := by
    have hΩ_le : ∀ x ∈ Ω, wLow x ≤ u x := fun x hx ↦ by
      classical
      have hMAu := (mongeAmpereMeasure_ite_bounds_of_det hΩo hu_conv hu_cd
        (le_refl 0) hLam.le fun y hy ↦
          ⟨by
            rw [← det_hessMat]
            exact (hessMat_posSemidef_of_convexOn hΩo hu_conv hu_cd hy).det_nonneg,
           hdet y hy⟩).2
      have hMA_le :
          mongeAmpereMeasure volume (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤) ≤
          mongeAmpereMeasure volume (fun y ↦ if y ∈ Ω then (wLow y : EReal) else ⊤) := by
        have hd_w : DifferentiableOn ℝ wLow Ω := fun y hy ↦
          ((hwLow_cd.contDiffAt (hΩo.mem_nhds hy)).differentiableAt
            two_ne_zero).differentiableWithinAt
        have hd₂_w : DifferentiableOn ℝ (∇ wLow) Ω := fun y hy ↦
          (((hwLow_cd.contDiffAt (hΩo.mem_nhds hy)).eventually_differentiableAt_gradient
            le_rfl).self_of_nhds).differentiableWithinAt
        refine hMAu.trans ?_
        rw [mongeAmpereMeasure_ite_eq_withDensity_det volume hΩo hwLow_conv hd_w hd₂_w]
        refine Measure.le_iff.2 fun s hs ↦ ?_
        rw [_root_.smul_apply, smul_eq_mul, withDensity_apply _ hs]
        calc (Lam.toNNReal : ℝ≥0∞) * (volume.restrict Ω) s
            = ∫⁻ _ in s, (Lam.toNNReal : ℝ≥0∞) ∂(volume.restrict Ω) := by
                rw [setLIntegral_const]
          _ ≤ ∫⁻ y in s,
                ENNReal.ofReal (fderiv ℝ (∇ wLow) y).det ∂(volume.restrict Ω) := by
              refine setLIntegral_mono_ae' hs ?_
              filter_upwards [ae_restrict_mem hΩo.measurableSet] with y hy _
              rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal Lam hLam.le]
              refine ENNReal.ofReal_le_ofReal ?_
              have hpow := det_fderiv_gradient_ge_pow (hwLow_cd.contDiffAt (hΩo.mem_nhds hy))
                (by positivity) (hwLow_hess y hy)
              rwa [Real.rpow_inv_natCast_pow hLam.le hn.ne'] at hpow
      exact le_of_mongeAmpereMeasure_le_of_le_frontier volume hΩo hΩb hu_conv hwLow_conv
        hu_c hwLow_cont hMA_le (fun z hz ↦ by simp [wLow, hfrρ z hz, hbdry hz]) hx
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · exact hΩ_le x hxΩ
    · have hfr : x ∈ frontier Ω := ⟨hx, by rwa [hΩo.interior_eq]⟩
      simp [wLow, hfrρ x hfr, hbdry hfr]
  -- Upper barrier `wHigh = φ - B₀ * ρ`
  let wHigh : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ φ x - B₀ * ρ x
  have hnegwHigh_conv : ConvexOn ℝ Ω (fun x ↦ -wHigh x) := by
    have hcd : ContDiffOn ℝ 2 (fun x ↦ -wHigh x) Ω :=
      (hφ2.sub (contDiffOn_const.mul hρ2Ω)).neg
    refine convexOn_of_hessian_nonneg hΩo hΩc hcd fun x hx v ↦ ?_
    have hgrad_eq :
        ∇ (fun y ↦ -wHigh y) =ᶠ[𝓝 x] fun y ↦ -(∇ φ y) + B₀ • ∇ ρ y := by
      filter_upwards [hΩo.mem_nhds hx] with y hy
      have hdφ := (hφ2.contDiffAt (hΩo.mem_nhds hy)).differentiableAt two_ne_zero
      have hdρ := (hρ2Ω.contDiffAt (hΩo.mem_nhds hy)).differentiableAt two_ne_zero
      have hfn : (fun z ↦ -wHigh z) = -φ + B₀ • ρ := by
        ext z; simp [wHigh, smul_eq_mul]; ring
      have hfd : fderiv ℝ (fun z ↦ -wHigh z) y =
          -(fderiv ℝ φ y) + B₀ • fderiv ℝ ρ y := by
        rw [hfn]
        exact (hdφ.hasFDerivAt.neg.add (hdρ.hasFDerivAt.const_smul B₀)).fderiv
      simp only [gradient, hfd, map_add, map_neg, map_smul]
    have hd1 : DifferentiableAt ℝ (∇ φ) x :=
      ((hφ2.contDiffAt (hΩo.mem_nhds hx)).eventually_differentiableAt_gradient
        le_rfl).self_of_nhds
    have hd2 : DifferentiableAt ℝ (∇ ρ) x :=
      ((hρ2Ω.contDiffAt (hΩo.mem_nhds hx)).eventually_differentiableAt_gradient
        le_rfl).self_of_nhds
    have hfd_eq : fderiv ℝ (∇ (fun y ↦ -wHigh y)) x =
        fderiv ℝ (-(∇ φ) + B₀ • ∇ ρ) x := hgrad_eq.fderiv_eq
    rw [hfd_eq, fderiv_add hd1.neg (hd2.const_smul B₀), fderiv_neg, fderiv_const_smul hd2]
    simp only [_root_.add_apply, _root_.neg_apply, _root_.smul_apply,
      inner_add_left, inner_neg_left, real_inner_smul_left]
    have h1 := (abs_le.mp (hφ_hess x hx v)).2
    have h2 := hhessρ x (hclW (subset_closure hx)) v
    have hBc : B₀ * c = Mφ + 1 := div_mul_cancel₀ _ hc.ne'
    nlinarith [sq_nonneg ‖v‖]
  have hu_le_wHigh : ∀ x ∈ closure Ω, u x ≤ wHigh x := fun x hx ↦ by
    by_cases hxΩ : x ∈ Ω
    · have hconv_sub : ConvexOn ℝ Ω (fun y ↦ u y - wHigh y) := by
        have hfn : (fun y ↦ u y - wHigh y) = fun y ↦ u y + (-wHigh y) := by ext y; ring
        rw [hfn]
        exact hu_conv.add hnegwHigh_conv
      have hcont_sub : ContinuousOn (fun y ↦ u y - wHigh y) (closure Ω) :=
        hu_c.sub (hφ_c.sub (continuousOn_const.mul (hρ2.continuousOn.mono hclW)))
      have hle := nonpos_of_convexOn_of_frontier_nonpos hn hΩo hΩb hconv_sub hcont_sub
        (fun z hz ↦ by simp [wHigh, hfrρ z hz, hbdry hz]) hxΩ
      linarith
    · have hfr : x ∈ frontier Ω := ⟨hx, by rwa [hΩo.interior_eq]⟩
      simp [wHigh, hfrρ x hfr, hbdry hfr]
  have hbar : ∀ x ∈ closure Ω, φ x + A₀ * ρ x ≤ u x ∧ u x ≤ φ x - B₀ * ρ x :=
    fun x hx ↦ ⟨hwLow_le x hx, hu_le_wHigh x hx⟩
  -- `L∞` bound on `closure Ω`
  have hφ_cl : ∀ x ∈ closure Ω, |φ x| ≤ Mφ := fun x hx ↦ by
    have hmem : x ∈ closure Ω := hx
    rw [mem_closure_iff_seq_limit] at hmem
    obtain ⟨s, hsΩ, hslim⟩ := hmem
    have hflim : Tendsto (fun k ↦ |φ (s k)|) atTop (𝓝 |φ x|) :=
      ((hφ_c x hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hslim
        (Eventually.of_forall fun k ↦ subset_closure (hsΩ k)))).abs
    exact le_of_tendsto hflim (Eventually.of_forall fun k ↦ hφ_val (s k) (hsΩ k))
  have hLinf : ∀ x ∈ closure Ω, |u x| ≤ M₀ := fun x hx ↦ by
    have h1 := hbar x hx
    have h2 := hφ_cl x hx
    have h3 : |ρ x| ≤ max Mρ 0 := by
      have := hMρ x hx; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
    rw [abs_le] at h2 h3 ⊢
    constructor <;> nlinarith [hA₀, hB₀]
  -- Gradient bound on `Ω`
  have hGrad : ∀ x ∈ Ω, ‖∇ u x‖ ≤ L₀ := fun x hx ↦ by
    by_cases h0 : ∇ u x = 0
    · rw [h0, norm_zero]; exact hL₀.le
    let v : EuclideanSpace ℝ (Fin n) := ‖∇ u x‖⁻¹ • ∇ u x
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
    have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv_norm]; exact one_ne_zero)
    obtain ⟨t, ht, hfr, hseg⟩ := exists_ray_hit_frontier hΩo hΩb hx hv_ne
    have hslope : ∀ ε ∈ Ioo (0 : ℝ) 1,
        ⟪∇ u x, (ε * t) • v⟫_ℝ ≤ u (x + (ε * t) • v) - u x := fun ε hε ↦ by
      have hmem : x + (ε * t) • v ∈ Ω :=
        hseg _ ⟨mul_nonneg hε.1.le ht.le, mul_lt_of_lt_one_left ht hε.2⟩
      have hd : HasDerivAt (fun s : ℝ ↦ u (x + s • ((ε * t) • v)))
          ⟪∇ u x, (ε * t) • v⟫_ℝ 0 := by
        have hpt := hasGradientAt_iff_hasFDerivAt.mp
          ((hu_cd.contDiffAt (hΩo.mem_nhds hx)).differentiableAt two_ne_zero).hasGradientAt
        have hpt0 : HasFDerivAt u (InnerProductSpace.toDual ℝ _ (∇ u x))
            (x + (0 : ℝ) • ((ε * t) • v)) := by
          simpa using hpt
        have hl : HasDerivAt (fun s : ℝ ↦ x + s • ((ε * t) • v)) ((ε * t) • v) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((ε * t) • v)).const_add x
        change HasDerivAt (u ∘ fun s : ℝ ↦ x + s • ((ε * t) • v)) _ 0
        exact (hpt0.comp_hasDerivAt 0 hl).congr_deriv (by simp)
      have hconv1 : ConvexOn ℝ (Icc 0 1) (fun s : ℝ ↦ u (x + s • ((ε * t) • v))) := by
        refine ⟨convex_Icc 0 1, fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ ?_⟩
        have hpt1 : x + s₁ • ((ε * t) • v) ∈ Ω := by
          have := hΩc hx hmem (sub_nonneg.mpr hs₁.2) hs₁.1 (by ring)
          have h1 : (1 - s₁) • x + s₁ • (x + (ε * t) • v) =
              x + s₁ • ((ε * t) • v) := by module
          rwa [← h1]
        have hpt2 : x + s₂ • ((ε * t) • v) ∈ Ω := by
          have := hΩc hx hmem (sub_nonneg.mpr hs₂.2) hs₂.1 (by ring)
          have h2 : (1 - s₂) • x + s₂ • (x + (ε * t) • v) =
              x + s₂ • ((ε * t) • v) := by module
          rwa [← h2]
        have hcomb : a • (x + s₁ • ((ε * t) • v)) + b • (x + s₂ • ((ε * t) • v)) =
            x + (a * s₁ + b * s₂) • ((ε * t) • v) := by
          have ha' : a = 1 - b := by linarith
          rw [ha']; module
        have hcv := hu_conv.2 hpt1 hpt2 ha hb hab
        rw [hcomb] at hcv
        simpa [smul_eq_mul] using hcv
      have hsec : ∀ s ∈ Ioo (0 : ℝ) 1,
          (u (x + s • ((ε * t) • v)) - u x) / s ≤
            u (x + (ε * t) • v) - u x := fun s hs ↦ by
        have hcv := hconv1.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
          (sub_nonneg.mpr hs.2.le) hs.1.le (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, mul_one, zero_smul, add_zero, one_smul] at hcv
        rw [div_le_iff₀ hs.1]; linarith
      have hlim := hd.tendsto_slope_zero_right
      have hlim' : Tendsto (fun s : ℝ ↦ (u (x + s • ((ε * t) • v)) - u x) / s)
          (𝓝[>] 0) (𝓝 ⟪∇ u x, (ε * t) • v⟫_ℝ) := by
        refine hlim.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s _
        simp [zero_add, zero_smul, add_zero, smul_eq_mul, div_eq_inv_mul]
      exact le_of_tendsto hlim' (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
        exact hsec s hs)
    have hlim_z : ⟪∇ u x, t • v⟫_ℝ ≤ u (x + t • v) - u x := by
      have ht_cl : Tendsto (fun ε : ℝ ↦ x + (ε * t) • v) (𝓝[<] 1)
          (𝓝[closure Ω] (x + t • v)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hcont : Continuous (fun ε : ℝ ↦ x + (ε * t) • v) := by fun_prop
          have : Tendsto (fun ε : ℝ ↦ x + (ε * t) • v) (𝓝 1) (𝓝 (x + t • v)) := by
            simpa using hcont.continuousAt (x := (1 : ℝ)).tendsto
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ε hε
          exact subset_closure
            (hseg _ ⟨mul_nonneg hε.1.le ht.le, mul_lt_of_lt_one_left ht hε.2⟩)
      have hlhs : Tendsto (fun ε : ℝ ↦ ⟪∇ u x, (ε * t) • v⟫_ℝ) (𝓝[<] 1)
          (𝓝 ⟪∇ u x, t • v⟫_ℝ) := by
        have hcont : Continuous (fun ε : ℝ ↦ ⟪∇ u x, (ε * t) • v⟫_ℝ) := by fun_prop
        have : Tendsto (fun ε : ℝ ↦ ⟪∇ u x, (ε * t) • v⟫_ℝ) (𝓝 1)
            (𝓝 ⟪∇ u x, t • v⟫_ℝ) := by
          simpa using hcont.continuousAt (x := (1 : ℝ)).tendsto
        exact this.mono_left nhdsWithin_le_nhds
      have hrhs : Tendsto (fun ε : ℝ ↦ u (x + (ε * t) • v) - u x) (𝓝[<] 1)
          (𝓝 (u (x + t • v) - u x)) :=
        ((hu_c _ (frontier_subset_closure hfr)).tendsto.comp ht_cl).sub_const _
      exact le_of_tendsto_of_tendsto hlhs hrhs (by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ε hε
        exact hslope ε hε)
    -- Bound `u (x + t • v) - u x` by `φ` and `A₀ * ρ` differences
    have hdiff_le : u (x + t • v) - u x ≤
        (φ (x + t • v) - φ x) + A₀ * (ρ (x + t • v) - ρ x) := by
      have h1 := hbdry hfr
      have h2 := (hbar x (subset_closure hx)).1
      have h3 := hfrρ _ hfr
      rw [h1, h3]
      linarith
    -- Bound `φ` and `ρ` ray differences by the mean value theorem
    have hmvt : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ),
        ContinuousOn f (closure Ω) →
        (∀ s ∈ Ioo (0 : ℝ) t,
          DifferentiableAt ℝ f (x + s • v) ∧ ‖∇ f (x + s • v)‖ ≤ K) →
        f (x + t • v) - f x ≤ K * t := fun f K hfc hfd ↦ by
      let g : ℝ → ℝ := fun s ↦ f (x + s • v)
      have hgc : ContinuousOn g (Icc 0 t) := fun s hs ↦ by
        refine (hfc _ ?_).comp (continuous_const.add
          (continuous_id.smul continuous_const)).continuousAt.continuousWithinAt ?_
        · rcases hs.2.eq_or_lt with rfl | hlt
          · exact frontier_subset_closure hfr
          · exact subset_closure (hseg s ⟨hs.1, hlt⟩)
        · intro r hr
          rcases hr.2.eq_or_lt with rfl | hlt
          · exact frontier_subset_closure hfr
          · exact subset_closure (hseg r ⟨hr.1, hlt⟩)
      have hgd : ∀ s ∈ Ioo (0 : ℝ) t,
          HasDerivAt g ⟪∇ f (x + s • v), v⟫_ℝ s := fun s hs ↦ by
        have hpt := hasGradientAt_iff_hasFDerivAt.mp (hfd s hs).1.hasGradientAt
        have hl : HasDerivAt (fun r : ℝ ↦ x + r • v) v s := by
          simpa using ((hasDerivAt_id s).smul_const v).const_add x
        change HasDerivAt (f ∘ fun r : ℝ ↦ x + r • v) _ s
        exact (hpt.comp_hasDerivAt s hl).congr_deriv (by simp)
      obtain ⟨c₀, hc₀, hmc⟩ :=
        exists_hasDerivAt_eq_slope g (fun s ↦ ⟪∇ f (x + s • v), v⟫_ℝ) ht hgc hgd
      have hbd : ⟪∇ f (x + c₀ • v), v⟫_ℝ ≤ K :=
        calc ⟪∇ f (x + c₀ • v), v⟫_ℝ
            ≤ ‖∇ f (x + c₀ • v)‖ * ‖v‖ := real_inner_le_norm _ _
          _ = ‖∇ f (x + c₀ • v)‖ := by rw [hv_norm, mul_one]
          _ ≤ K := (hfd c₀ hc₀).2
      have hgt : g t - g 0 = ⟪∇ f (x + c₀ • v), v⟫_ℝ * t := by
        rw [hmc, sub_zero, div_mul_cancel₀ _ ht.ne']
      simpa [g] using hgt.le.trans (mul_le_mul_of_nonneg_right hbd ht.le)
    have hφ_mvt : φ (x + t • v) - φ x ≤ Mφ * t :=
      hmvt φ Mφ hφ_c fun s hs ↦
        ⟨(hφ2.contDiffAt (hΩo.mem_nhds
            (hseg s ⟨hs.1.le, hs.2⟩))).differentiableAt two_ne_zero,
         hφ_grad _ (hseg s ⟨hs.1.le, hs.2⟩)⟩
    have hρ_mvt : ρ (x + t • v) - ρ x ≤ max Gρ 0 * t :=
      hmvt ρ (max Gρ 0) (hρ2.continuousOn.mono hclW) fun s hs ↦
        ⟨(hρ2.contDiffAt (hWo.mem_nhds (hclW (subset_closure
          (hseg s ⟨hs.1.le, hs.2⟩))))).differentiableAt two_ne_zero,
         (hGρ _ (subset_closure (hseg s ⟨hs.1.le, hs.2⟩))).trans (le_max_left _ _)⟩
    have hinner : ⟪∇ u x, t • v⟫_ℝ = t * ‖∇ u x‖ := by
      rw [real_inner_smul_right, show ⟪∇ u x, v⟫_ℝ = ‖∇ u x‖ by
        rw [show v = ‖∇ u x‖⁻¹ • ∇ u x from rfl, real_inner_smul_right,
          real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0), one_mul]]
    rw [hinner] at hlim_z
    have hmul : t * ‖∇ u x‖ ≤ t * L₀ := by nlinarith [hA₀, hL₀]
    exact le_of_mul_le_mul_left hmul ht
  exact ⟨hbar, hLinf, hGrad⟩

/-- Bridge from a uniform `L^q` estimate on `Δ u` (plus `L∞` and gradient bounds) to `MemLp` and
`eLpNorm` bounds on `iteratedFDeriv ℝ 2 u` and a strong `W^{2,q}(Ω)` representative. -/
theorem w2q_of_laplacian_eLpNorm_le {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    {M₀ L₀ CΔ : ℝ} (hM₀ : 0 ≤ M₀) (hL₀ : 0 ≤ L₀) (hCΔ : 0 ≤ CΔ)
    (hLinf : ∀ x ∈ Ω, |u x| ≤ M₀) (hGrad : ∀ x ∈ Ω, ‖∇ u x‖ ≤ L₀)
    (hΔ_mem : MemLp (Δ u) q (volume.restrict Ω))
    (hΔ_norm : eLpNorm (Δ u) q (volume.restrict Ω) ≤ ENNReal.ofReal CΔ) :
    MemLp (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω) ∧
    eLpNorm (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω) ≤ ENNReal.ofReal CΔ ∧
    ∃ uW : Wkp volume ⟨Ω, hΩo⟩ q 2,
      (Wkp.value 2 uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u ∧
      ‖uW‖ ≤ (M₀ + L₀) * ((volume Ω).toReal) ^ q.toReal⁻¹ + CΔ := by
  have hfin : volume Ω < ⊤ := hΩb.measure_lt_top
  let _ : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hmeasΩ : MeasurableSet Ω := hΩo.measurableSet
  have hD2_meas : AEStronglyMeasurable (iteratedFDeriv ℝ 2 u) (volume.restrict Ω) :=
    (ContinuousOn.continuousOn_iteratedFDeriv hu_cd hΩo le_rfl).aestronglyMeasurable hmeasΩ
  have hD2_le :
      ∀ᵐ x ∂(volume.restrict Ω), ‖iteratedFDeriv ℝ 2 u x‖ ≤ ‖Δ u x‖ := by
    filter_upwards [ae_restrict_mem hmeasΩ] with x hx
    have hpt := norm_iteratedFDeriv_two_le_laplacian hΩo hu_conv hu_cd hx
    rw [Real.norm_of_nonneg hpt.1]
    exact hpt.2
  have hD2_mem : MemLp (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω) :=
    hΔ_mem.mono hD2_meas hD2_le
  have hD2_norm : eLpNorm (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω) ≤ ENNReal.ofReal CΔ :=
    (eLpNorm_mono_ae hD2_meas hD2_le).trans hΔ_norm
  have hD0_meas : AEStronglyMeasurable (iteratedFDeriv ℝ 0 u) (volume.restrict Ω) :=
    (ContinuousOn.continuousOn_iteratedFDeriv hu_cd hΩo (by norm_num)).aestronglyMeasurable hmeasΩ
  have hD1_meas : AEStronglyMeasurable (iteratedFDeriv ℝ 1 u) (volume.restrict Ω) :=
    (ContinuousOn.continuousOn_iteratedFDeriv hu_cd hΩo (by norm_num)).aestronglyMeasurable hmeasΩ
  have hD0_mem : MemLp (iteratedFDeriv ℝ 0 u) q (volume.restrict Ω) := by
    refine MemLp.of_bound hD0_meas M₀ ?_
    filter_upwards [ae_restrict_mem hmeasΩ] with x hx
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact hLinf x hx
  have hD1_mem : MemLp (iteratedFDeriv ℝ 1 u) q (volume.restrict Ω) := by
    refine MemLp.of_bound hD1_meas L₀ ?_
    filter_upwards [ae_restrict_mem hmeasΩ] with x hx
    rw [norm_iteratedFDeriv_one, ← norm_gradient_eq_norm_fderiv]; exact hGrad x hx
  have hmem_all : ∀ i ≤ 2, MemLp (iteratedFDeriv ℝ i u) q (volume.restrict Ω) :=
    fun i hi ↦ by
      interval_cases i
      · exact hD0_mem
      · exact hD1_mem
      · exact hD2_mem
  obtain ⟨uW, huW⟩ :=
    Wkp.exists_value_ae_eq_of_contDiffOn (mu := volume) (Omega := ⟨Ω, hΩo⟩)
      (p := q) 2 hu_cd hmem_all
  have hnorm_sum := Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn (mu := volume)
    (Omega := ⟨Ω, hΩo⟩) (p := q) 2 uW hu_cd huW
  have hvol_rpow : ((volume.restrict Ω Set.univ) ^ q.toReal⁻¹).toReal =
      (volume Ω).toReal ^ q.toReal⁻¹ := by
    rw [Measure.restrict_apply_univ, ENNReal.toReal_rpow]
  have hlp0 : lpNorm (iteratedFDeriv ℝ 0 u) q (volume.restrict Ω) ≤
      M₀ * (volume Ω).toReal ^ q.toReal⁻¹ := by
    rw [lpNorm]
    have hle : eLpNorm (iteratedFDeriv ℝ 0 u) q (volume.restrict Ω) ≤
        (volume.restrict Ω Set.univ) ^ q.toReal⁻¹ * ENNReal.ofReal M₀ := by
      refine eLpNorm_le_of_ae_bound hD0_meas ?_
      filter_upwards [ae_restrict_mem hmeasΩ] with x hx
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact hLinf x hx
    have htop : (volume.restrict Ω Set.univ) ^ q.toReal⁻¹ * ENNReal.ofReal M₀ ≠ ⊤ := by
      refine ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top
      rw [Measure.restrict_apply_univ]
      exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin.ne
    calc (eLpNorm (iteratedFDeriv ℝ 0 u) q (volume.restrict Ω)).toReal
        ≤ ((volume.restrict Ω Set.univ) ^ q.toReal⁻¹ * ENNReal.ofReal M₀).toReal :=
          ENNReal.toReal_mono htop hle
      _ = M₀ * (volume Ω).toReal ^ q.toReal⁻¹ := by
          rw [ENNReal.toReal_mul, hvol_rpow, ENNReal.toReal_ofReal hM₀, mul_comm]
  have hlp1 : lpNorm (iteratedFDeriv ℝ 1 u) q (volume.restrict Ω) ≤
      L₀ * (volume Ω).toReal ^ q.toReal⁻¹ := by
    rw [lpNorm]
    have hle : eLpNorm (iteratedFDeriv ℝ 1 u) q (volume.restrict Ω) ≤
        (volume.restrict Ω Set.univ) ^ q.toReal⁻¹ * ENNReal.ofReal L₀ := by
      refine eLpNorm_le_of_ae_bound hD1_meas ?_
      filter_upwards [ae_restrict_mem hmeasΩ] with x hx
      rw [norm_iteratedFDeriv_one, ← norm_gradient_eq_norm_fderiv]; exact hGrad x hx
    have htop : (volume.restrict Ω Set.univ) ^ q.toReal⁻¹ * ENNReal.ofReal L₀ ≠ ⊤ := by
      refine ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top
      rw [Measure.restrict_apply_univ]
      exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin.ne
    calc (eLpNorm (iteratedFDeriv ℝ 1 u) q (volume.restrict Ω)).toReal
        ≤ ((volume.restrict Ω Set.univ) ^ q.toReal⁻¹ * ENNReal.ofReal L₀).toReal :=
          ENNReal.toReal_mono htop hle
      _ = L₀ * (volume Ω).toReal ^ q.toReal⁻¹ := by
          rw [ENNReal.toReal_mul, hvol_rpow, ENNReal.toReal_ofReal hL₀, mul_comm]
  have hlp2 : lpNorm (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω) ≤ CΔ := by
    rw [lpNorm]
    calc (eLpNorm (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω)).toReal
        ≤ (ENNReal.ofReal CΔ).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hD2_norm
      _ = CΔ := ENNReal.toReal_ofReal hCΔ
  refine ⟨hD2_mem, hD2_norm, uW, huW, ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hnorm_sum
  change ‖uW‖ ≤ lpNorm (iteratedFDeriv ℝ 0 u) q (volume.restrict Ω) +
      lpNorm (iteratedFDeriv ℝ 1 u) q (volume.restrict Ω) +
      lpNorm (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω) at hnorm_sum
  linarith

end TauCeti.PDE.MongeAmpere
