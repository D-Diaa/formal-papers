module

public import PaperLib.Analysis.PDE.MongeAmpere.LinearizedOperator

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.FDeriv.Hessian.Piola
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Mollified Piola Integration by Parts, Spectral Cofactor Bound, and Convex Poincaré Inequality

Under standard Lean axioms, variational and linear-algebraic tools for logarithmic Caccioppoli
estimates of
linearized Monge–Ampère equations with `C²` potentials `u`:

* `TauCeti.PDE.det_mul_norm_sq_le_trace_mul_adjugate`: for any positive definite real matrix `H`,
  `det H * ‖ξ‖² ≤ tr H * ⟪adj(H) ξ, ξ⟫`.
* `TauCeti.PDE.integral_mul_trace_mongeAmpereHessian_eq_neg_integral_inner`: classical Laplacian
  integration by parts `∫_{G₀} φ tr(D²u) = -∫_{G₀} ⟪∇φ, ∇u⟫` for `u ∈ C²(Ω)` and `φ ∈ C¹_c(G₀)`.
* `TauCeti.PDE.integral_mul_trace_mongeAmpereCofactor_eq_neg_integral_inner`: mollified Piola
  integration by parts `∫_{G₀} φ tr(cof(D²u) D²w) = -∫_{G₀} ⟪cof(D²u) ∇φ, ∇w⟫` for `u ∈ C²(Ω)`,
  `w ∈ C²(G₀)`, and `φ ∈ C¹_c(G₀)`, proved via smooth `C²`-mollification and the `C³` Piola
  identity (`OrthonormalBasis.trace_fderiv_adjugate_hessianOperator_gradient`).
* `TauCeti.PDE.lintegral_abs_sub_le_of_convex`: convex-set `W^{1,1}` Poincaré inequality
  `∬_{K × K} |w y - w x| ≤ 2ⁿ (diam K) |K| ∫_K ‖∇w‖`.
-/

public section

noncomputable section

open PaperLib.PDE (mongeAmpereCofactor mongeAmpereCofactor_apply mongeAmpereCofactor_def
  mongeAmpereHessian mongeAmpereHessian_apply)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

section SpectralBound

/-- For any positive definite real symmetric matrix `H` and vector `ξ ∈ ℝⁿ`,
`det H * ‖ξ‖² ≤ tr H * (ξ ⬝ᵥ (H.adjugate *ᵥ ξ))`. -/
theorem det_mul_norm_sq_le_trace_mul_adjugate {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (ξ : EuclideanSpace ℝ (Fin n)) :
    H.det * ‖ξ‖ ^ 2 ≤ H.trace * (WithLp.ofLp ξ ⬝ᵥ (H.adjugate *ᵥ WithLp.ofLp ξ)) := by
  have hH_herm : H.IsHermitian := hH.isHermitian
  set μ : Fin n → ℝ := hH_herm.eigenvalues
  set U : Matrix (Fin n) (Fin n) ℝ := (hH_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH_herm.eigenvectorUnitary
  have hU_mul' : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH_herm.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal μ * Uᵀ := by
    simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id] using
      hH_herm.spectral_theorem
  have hμ_pos : ∀ i, 0 < μ i := fun i ↦ hH.eigenvalues_pos i
  have htr : H.trace = ∑ i, μ i := by simpa [μ] using hH_herm.trace_eq_sum_eigenvalues
  have hdet_pos : 0 < H.det := hH.det_pos
  have hadj : H.adjugate = U * Matrix.diagonal (fun i ↦ H.det / μ i) * Uᵀ := by
    have hmul : H * (U * Matrix.diagonal (fun i ↦ H.det / μ i) * Uᵀ) = H.det • 1 := by
      calc H * (U * Matrix.diagonal (fun i ↦ H.det / μ i) * Uᵀ)
          = U * (Matrix.diagonal μ * (Uᵀ * U) * Matrix.diagonal (fun i ↦ H.det / μ i)) * Uᵀ := by
            rw [hspec]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ μ i * (H.det / μ i)) * Uᵀ := by
            rw [hU_mul', Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        _ = U * (H.det • (1 : Matrix (Fin n) (Fin n) ℝ)) * Uᵀ := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp [mul_div_cancel₀ _ (hμ_pos i).ne']
            · simp [hij]
        _ = H.det • (U * Uᵀ) := by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = H.det • 1 := by rw [hU_mul]
    have hinv_H : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.mpr hdet_pos.ne')
    have hadj_inv : H.adjugate = H.det • H⁻¹ := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hdet_pos.ne', one_smul]
    calc H.adjugate = H⁻¹ * (H.det • 1) := by rw [hadj_inv, Matrix.mul_smul, Matrix.mul_one]
      _ = H⁻¹ * (H * (U * Matrix.diagonal (fun i ↦ H.det / μ i) * Uᵀ)) := by rw [hmul]
      _ = (H⁻¹ * H) * (U * Matrix.diagonal (fun i ↦ H.det / μ i) * Uᵀ) := by
          rw [← Matrix.mul_assoc H⁻¹ H]
      _ = U * Matrix.diagonal (fun i ↦ H.det / μ i) * Uᵀ := by rw [hinv_H, Matrix.one_mul]
  set v : Fin n → ℝ := Uᵀ *ᵥ WithLp.ofLp ξ
  have hv_norm : ∑ i, v i ^ 2 = ‖ξ‖ ^ 2 := by
    have h1 : v ⬝ᵥ v = WithLp.ofLp ξ ⬝ᵥ WithLp.ofLp ξ := by
      calc v ⬝ᵥ v = WithLp.ofLp ξ ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ WithLp.ofLp ξ)) := by
            rw [show v ⬝ᵥ v = (Uᵀ *ᵥ WithLp.ofLp ξ) ⬝ᵥ (Uᵀ *ᵥ WithLp.ofLp ξ) from rfl,
              Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
        _ = WithLp.ofLp ξ ⬝ᵥ WithLp.ofLp ξ := by
            rw [Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]
    have h2 : WithLp.ofLp ξ ⬝ᵥ WithLp.ofLp ξ = ‖ξ‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct]
    rw [← h2, ← h1, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ sq (v i)
  have hquad : WithLp.ofLp ξ ⬝ᵥ (H.adjugate *ᵥ WithLp.ofLp ξ) = ∑ i, (H.det / μ i) * v i ^ 2 := by
    rw [hadj]
    have h1 : WithLp.ofLp ξ ⬝ᵥ ((U * Matrix.diagonal (fun i ↦ H.det / μ i) * Uᵀ) *ᵥ
        WithLp.ofLp ξ) = v ⬝ᵥ (Matrix.diagonal (fun i ↦ H.det / μ i) *ᵥ v) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [h1, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec_diagonal]; ring
  rw [← hv_norm, hquad, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hμ_le : μ i ≤ H.trace := by
    rw [htr]
    exact Finset.single_le_sum (fun j _ ↦ (hμ_pos j).le) (Finset.mem_univ i)
  have hcoeff : H.det ≤ H.trace * (H.det / μ i) := by
    have h1 : H.det = μ i * (H.det / μ i) := (mul_div_cancel₀ H.det (hμ_pos i).ne').symm
    have h2 : 0 ≤ H.det / μ i := div_nonneg hdet_pos.le (hμ_pos i).le
    calc H.det = μ i * (H.det / μ i) := h1
      _ ≤ H.trace * (H.det / μ i) := mul_le_mul_of_nonneg_right hμ_le h2
  nlinarith [sq_nonneg (v i)]

end SpectralBound

section MollifiedPiola

/-- Glue a `C¹` function on an open set `G₀` against a compactly supported `C¹` scalar factor `φ`
with `tsupport φ ⊆ G₀` to obtain a globally `C¹` compactly supported function. -/
private lemma contDiff_mul_of_tsupport_subset {n : ℕ}
    {G₀ : Set (EuclideanSpace ℝ (Fin n))} (hG₀ : IsOpen G₀)
    {φ g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ G₀)
    (hg : ContDiffOn ℝ 1 g G₀) :
    ContDiff ℝ 1 (fun x ↦ φ x * g x) ∧ HasCompactSupport (fun x ↦ φ x * g x) ∧
      tsupport (fun x ↦ φ x * g x) ⊆ tsupport φ := by
  have hts : tsupport (fun x ↦ φ x * g x) ⊆ tsupport φ :=
    closure_mono fun x hx ↦ by
      simp only [Function.mem_support] at hx ⊢
      exact fun h0 ↦ hx (by simp [h0])
  have hsupp : HasCompactSupport (fun x ↦ φ x * g x) :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact ((subset_tsupport _).trans hts)
  refine ⟨contDiff_iff_contDiffAt.mpr fun x ↦ ?_, hsupp, hts⟩
  by_cases hx : x ∈ G₀
  · exact hφ.contDiffAt.mul (hg.contDiffAt (hG₀.mem_nhds hx))
  · have hx_not : x ∉ tsupport φ := fun h ↦ hx (hφ_sub h)
    have hev : (fun y ↦ φ y * g y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx_not] with y hy
      have hφ0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [hφ0]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- A function that is continuous on an open set `G₀` and vanishes outside a compact subset `K ⊆ G₀`
is integrable on `G₀`. -/
private lemma integrableOn_of_continuousOn_zero_outside_compact {n : ℕ}
    {G₀ K : Set (EuclideanSpace ℝ (Fin n))} (hG₀ : IsOpen G₀) (hK : IsCompact K) (hKG : K ⊆ G₀)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContinuousOn F G₀)
    (hzero : ∀ x ∉ K, F x = 0) :
    IntegrableOn F G₀ := by
  have hcont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hx : x ∈ G₀
    · exact hF.continuousAt (hG₀.mem_nhds hx)
    · have hxK : x ∉ K := fun h ↦ hx (hKG h)
      have hev : F =ᶠ[𝓝 x] 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
        exact hzero y hy
      exact continuousAt_const.congr hev.symm
  have hsupp : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ by
      by_contra hxK; exact hx (hzero x hxK)
  exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn

private lemma gradient_eq_zero_of_notMem_tsupport {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ tsupport φ) :
    ∇ φ x = 0 := by
  rw [gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]

private lemma continuousOn_mongeAmpereHessian_entry {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u Ω) (i j : Fin n) :
    ContinuousOn (fun x ↦ mongeAmpereHessian u x i j) Ω := fun x hx ↦ by
  have hcd : ContDiffAt ℝ 2 u x := hu.contDiffAt (hΩ.mem_nhds hx)
  have hc2 : ContinuousAt (fderiv ℝ (fderiv ℝ u)) x :=
    (hcd.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero
  have hcomp : ContinuousAt (fun y ↦ fderiv ℝ (fderiv ℝ u) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) x :=
    (hc2.clm_apply continuousAt_const).clm_apply continuousAt_const
  simpa only [mongeAmpereHessian_apply] using hcomp.continuousWithinAt

private lemma continuousOn_mongeAmpereCofactor_entry {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u Ω) (i j : Fin n) :
    ContinuousOn (fun x ↦ mongeAmpereCofactor u x i j) Ω := by
  have hrew : (fun x ↦ mongeAmpereCofactor u x i j) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin n,
          (if σ k = j then (Pi.single i (1 : ℝ) k) else mongeAmpereHessian u x (σ k) k) := by
    funext x
    rw [mongeAmpereCofactor_apply, Matrix.adjugate_apply, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    by_cases hk : σ k = j
    · simp [Matrix.updateRow_apply, hk]
    · simp [Matrix.updateRow_apply, hk]
  rw [hrew]
  refine continuousOn_finsetSum _ fun σ _ ↦ continuousOn_const.mul (continuousOn_finsetProd _
    fun k _ ↦ ?_)
  by_cases hk : σ k = j
  · simpa [hk] using continuousOn_const
  · simpa [hk] using continuousOn_mongeAmpereHessian_entry hΩ hu (σ k) k

/-- Classical Laplacian integration by parts: for `u ∈ C²(Ω)` and `φ ∈ C¹_c(G₀)` (`G₀ ⊆ Ω` open),
`∫_{G₀} φ tr(D²u) = -∫_{G₀} ⟪∇φ, ∇u⟫`. -/
theorem integral_mul_trace_mongeAmpereHessian_eq_neg_integral_inner {n : ℕ}
    {Ω G₀ : Set (EuclideanSpace ℝ (Fin n))} (hG₀ : IsOpen G₀) (hG₀Ω : G₀ ⊆ Ω)
    {u φ : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ G₀) :
    ∫ x in G₀, φ x * (mongeAmpereHessian u x).trace =
      -∫ x in G₀, ⟪∇ φ x, ∇ u x⟫_ℝ := by
  have huG : ContDiffOn ℝ 2 u G₀ := hu.mono hG₀Ω
  have hgrad_u : ContDiffOn ℝ 1 (∇ u) G₀ := fun x hx ↦
    ((huG.contDiffAt (hG₀.mem_nhds hx)).gradient_right (m := 1) le_rfl).contDiffWithinAt
  have hcomp_cd : ∀ i : Fin n, ContDiffOn ℝ 1 (fun x ↦ (∇ u x) i) G₀ := fun i ↦ by
    change ContDiffOn ℝ 1 ((EuclideanSpace.proj i) ∘ ∇ u) G₀
    exact (EuclideanSpace.proj i).contDiff.comp_contDiffOn hgrad_u
  have hF : ∀ i : Fin n,
      ContDiff ℝ 1 (fun x ↦ φ x * (∇ u x) i) ∧
      HasCompactSupport (fun x ↦ φ x * (∇ u x) i) ∧
      tsupport (fun x ↦ φ x * (∇ u x) i) ⊆ tsupport φ := fun i ↦
    contDiff_mul_of_tsupport_subset hG₀ hφ hφ_supp hφ_sub (hcomp_cd i)
  have hsum_zero : ∫ x, ∑ i : Fin n,
      fderiv ℝ (fun y ↦ φ y * (∇ u y) i) x (EuclideanSpace.single i 1) = 0 := by
    rw [integral_finsetSum _ fun i _ ↦
      TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hF i).1 (hF i).2.1 _]
    exact Finset.sum_eq_zero fun i _ ↦
      TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hF i).1 (hF i).2.1 _
  have hsum_set : ∫ x in G₀, ∑ i : Fin n,
      fderiv ℝ (fun y ↦ φ y * (∇ u y) i) x (EuclideanSpace.single i 1) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_]
    · exact hsum_zero
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hnot : x ∉ tsupport (fun y ↦ φ y * (∇ u y) i) := fun h ↦ hx (hφ_sub ((hF i).2.2 h))
      simp [fderiv_of_notMem_tsupport ℝ hnot]
  have hpt : ∀ x ∈ G₀,
      ∑ i : Fin n, fderiv ℝ (fun y ↦ φ y * (∇ u y) i) x (EuclideanSpace.single i 1) =
        ⟪∇ φ x, ∇ u x⟫_ℝ + φ x * (mongeAmpereHessian u x).trace := fun x hx ↦ by
    have hgrad_cd : ContDiffAt ℝ 1 (∇ u) x :=
      (huG.contDiffAt (hG₀.mem_nhds hx)).gradient_right (m := 1) le_rfl
    have hterm : ∀ i : Fin n,
        fderiv ℝ (fun y ↦ φ y * (∇ u y) i) x (EuclideanSpace.single i 1) =
          (∇ φ x) i * (∇ u x) i + φ x * mongeAmpereHessian u x i i := fun i ↦ by
      have hd1 : DifferentiableAt ℝ φ x := hφ.differentiable one_ne_zero x
      have hd2 : DifferentiableAt ℝ (fun y ↦ (∇ u y) i) x := by
        change DifferentiableAt ℝ ((EuclideanSpace.proj i) ∘ ∇ u) x
        exact (EuclideanSpace.proj i).differentiableAt.comp x
          (hgrad_cd.differentiableAt one_ne_zero)
      rw [fderiv_fun_mul hd1 hd2]
      change φ x * fderiv ℝ (fun y ↦ (∇ u y) i) x (EuclideanSpace.single i 1) +
        (∇ u x) i * fderiv ℝ φ x (EuclideanSpace.single i 1) = _
      have h1 : fderiv ℝ φ x (EuclideanSpace.single i 1) = (∇ φ x) i := by
        rw [← inner_gradient_left (𝕜 := ℝ), EuclideanSpace.inner_single_right]; simp
      have h2 : fderiv ℝ (fun y ↦ (∇ u y) i) x (EuclideanSpace.single i 1) =
          mongeAmpereHessian u x i i := by
        have hc := ((EuclideanSpace.proj i).hasFDerivAt.comp x
          (hgrad_cd.differentiableAt one_ne_zero).hasFDerivAt).fderiv
        rw [show (fun y ↦ (∇ u y) i) = (EuclideanSpace.proj i) ∘ ∇ u from rfl, hc,
          ContinuousLinearMap.comp_apply]
        change (fderiv ℝ (∇ u) x (EuclideanSpace.single i 1)) i = _
        rw [TauCeti.fderiv_gradient,
          TauCeti.hessianOperator_single_apply (huG.contDiffAt (hG₀.mem_nhds hx)),
          mongeAmpereHessian_apply]
      rw [h1, h2]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.trace, Matrix.diag]
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  have hint_inner : IntegrableOn (fun x ↦ ⟪∇ φ x, ∇ u x⟫_ℝ) G₀ := by
    refine integrableOn_of_continuousOn_zero_outside_compact hG₀ hφ_supp.isCompact hφ_sub ?_
      fun x hx ↦ by rw [gradient_eq_zero_of_notMem_tsupport hx, inner_zero_left]
    have hgrad_φ : Continuous (∇ φ) :=
      (hφ.gradient_right (m := 0) (by norm_num)).continuous
    exact hgrad_φ.continuousOn.inner hgrad_u.continuousOn
  have hint_tr : IntegrableOn (fun x ↦ φ x * (mongeAmpereHessian u x).trace) G₀ := by
    refine integrableOn_of_continuousOn_zero_outside_compact hG₀ hφ_supp.isCompact hφ_sub ?_
      fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    exact hφ.continuous.continuousOn.mul (continuousOn_finsetSum _ fun i _ ↦
      continuousOn_mongeAmpereHessian_entry hG₀ huG i i)
  have heq_int : ∫ x in G₀, (⟪∇ φ x, ∇ u x⟫_ℝ + φ x * (mongeAmpereHessian u x).trace) = 0 := by
    rw [← hsum_set]
    exact setIntegral_congr_fun hG₀.measurableSet fun x hx ↦ (hpt x hx).symm
  rw [integral_add hint_inner hint_tr] at heq_int
  linarith

private lemma contDiff_of_smooth_le_three {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ 3 g :=
  hg.of_le (show ((3 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from
    WithTop.coe_le_coe.mpr le_top)

/-- Smooth (`g ∈ C^∞`) Piola integration by parts: for `g ∈ C^∞(ℝⁿ)`, `w ∈ C²(G₀)`, and
`φ ∈ C¹_c(G₀)`, `∫_{G₀} φ tr(cof(D²g) D²w) = -∫_{G₀} ∇φ ⬝ᵥ (cof(D²g) *ᵥ ∇w)`. -/
private lemma integral_mul_trace_mongeAmpereCofactor_eq_neg_integral_inner_smooth {n : ℕ}
    {G₀ : Set (EuclideanSpace ℝ (Fin n))} (hG₀ : IsOpen G₀)
    {g w φ : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g) (hw : ContDiffOn ℝ 2 w G₀)
    (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ G₀) :
    ∫ x in G₀, φ x * (mongeAmpereCofactor g x * mongeAmpereHessian w x).trace =
      -∫ x in G₀, WithLp.ofLp (∇ φ x) ⬝ᵥ (mongeAmpereCofactor g x *ᵥ WithLp.ofLp (∇ w x)) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hg3 : ContDiff ℝ 3 g := contDiff_of_smooth_le_three hg
  have hg2 : ContDiff ℝ 2 g := hg3.of_le (by norm_num)
  have hgrad_w : ContDiffOn ℝ 1 (∇ w) G₀ := fun x hx ↦
    ((hw.contDiffAt (hG₀.mem_nhds hx)).gradient_right (m := 1) le_rfl).contDiffWithinAt
  have hg_hess_cd : ∀ i j : Fin n, ContDiff ℝ 1 (fun x ↦ mongeAmpereHessian g x i j) := fun i j ↦ by
    have h2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ g)) :=
      (hg3.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
    have h1 := (h2.clm_apply (contDiff_const (c := EuclideanSpace.single i 1))).clm_apply
      (contDiff_const (c := EuclideanSpace.single j 1))
    simpa only [mongeAmpereHessian_apply] using h1
  have hg_cof_cd : ∀ i j : Fin n, ContDiff ℝ 1 (fun x ↦ mongeAmpereCofactor g x i j) := fun i j ↦ by
    have hrew : (fun x ↦ mongeAmpereCofactor g x i j) =
        fun x ↦ ∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin n,
            (if σ k = j then (Pi.single i (1 : ℝ) k) else mongeAmpereHessian g x (σ k) k) := by
      funext x
      rw [mongeAmpereCofactor_apply, Matrix.adjugate_apply, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      by_cases hk : σ k = j <;> simp [Matrix.updateRow_apply, hk]
    rw [hrew]
    refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun k _ ↦ ?_)
    by_cases hk : σ k = j
    · simpa [hk] using contDiff_const
    · simpa [hk] using hg_hess_cd (σ k) k
  let flux : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦
    WithLp.toLp 2 (mongeAmpereCofactor g y *ᵥ WithLp.ofLp (∇ w y))
  have hflux_comp : ∀ i : Fin n, ContDiffOn ℝ 1 (fun y ↦ flux y i) G₀ := fun i ↦ by
    have hrew : (fun y ↦ flux y i) =
        fun y ↦ ∑ j : Fin n, mongeAmpereCofactor g y i j * (∇ w y) j := by
      funext y; simp [flux, Matrix.mulVec, dotProduct]
    rw [hrew]
    refine ContDiffOn.sum fun j _ ↦ (hg_cof_cd i j).contDiffOn.mul ?_
    change ContDiffOn ℝ 1 ((EuclideanSpace.proj j) ∘ ∇ w) G₀
    exact (EuclideanSpace.proj j).contDiff.comp_contDiffOn hgrad_w
  have hF : ∀ i : Fin n,
      ContDiff ℝ 1 (fun x ↦ φ x * flux x i) ∧
      HasCompactSupport (fun x ↦ φ x * flux x i) ∧
      tsupport (fun x ↦ φ x * flux x i) ⊆ tsupport φ := fun i ↦
    contDiff_mul_of_tsupport_subset hG₀ hφ hφ_supp hφ_sub (hflux_comp i)
  have hsum_zero : ∫ x, ∑ i : Fin n,
      fderiv ℝ (fun y ↦ φ y * flux y i) x (EuclideanSpace.single i 1) = 0 := by
    rw [integral_finsetSum _ fun i _ ↦
      TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hF i).1 (hF i).2.1 _]
    exact Finset.sum_eq_zero fun i _ ↦
      TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hF i).1 (hF i).2.1 _
  have hsum_set : ∫ x in G₀, ∑ i : Fin n,
      fderiv ℝ (fun y ↦ φ y * flux y i) x (EuclideanSpace.single i 1) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_]
    · exact hsum_zero
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hnot : x ∉ tsupport (fun y ↦ φ y * flux y i) := fun h ↦ hx (hφ_sub ((hF i).2.2 h))
      simp [fderiv_of_notMem_tsupport ℝ hnot]
  have hHg_mat : ∀ y,
      LinearMap.toMatrix b.toBasis b.toBasis (TauCeti.hessianOperator g y).toLinearMap =
        mongeAmpereHessian g y := fun y ↦ by
    ext i j
    rw [b.toMatrix_hessianOperator_apply, mongeAmpereHessian_apply]
    simpa [b, EuclideanSpace.basisFun_apply] using
      hg2.contDiffAt.isSymmSndFDerivAt (by norm_num)
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  have hflux_eq : flux = fun y ↦
      Matrix.toLin b.toBasis b.toBasis
        (LinearMap.toMatrix b.toBasis b.toBasis
          (TauCeti.hessianOperator g y).toLinearMap).adjugate (∇ w y) := by
    funext y; ext i
    rw [hHg_mat y]
    simp only [flux, Matrix.toLin_apply, b, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, mongeAmpereCofactor_def]
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
  have hpt : ∀ x ∈ G₀,
      ∑ i : Fin n, fderiv ℝ (fun y ↦ φ y * flux y i) x (EuclideanSpace.single i 1) =
        WithLp.ofLp (∇ φ x) ⬝ᵥ (mongeAmpereCofactor g x *ᵥ WithLp.ofLp (∇ w x)) +
          φ x * (mongeAmpereCofactor g x * mongeAmpereHessian w x).trace := fun x hx ↦ by
    have hflux_diff : DifferentiableAt ℝ flux x := by
      have hcoord : ∀ i, DifferentiableAt ℝ (fun y ↦ flux y i) x := fun i ↦
        ((hflux_comp i).contDiffAt (hG₀.mem_nhds hx)).differentiableAt one_ne_zero
      exact (EuclideanSpace.equiv (Fin n) ℝ).symm.differentiableAt.comp x
        (differentiableAt_pi.mpr hcoord)
    have hterm : ∀ i : Fin n,
        fderiv ℝ (fun y ↦ φ y * flux y i) x (EuclideanSpace.single i 1) =
          (∇ φ x) i * (mongeAmpereCofactor g x *ᵥ WithLp.ofLp (∇ w x)) i +
            φ x * fderiv ℝ (fun y ↦ flux y i) x (EuclideanSpace.single i 1) := fun i ↦ by
      have hd1 : DifferentiableAt ℝ φ x := hφ.differentiable one_ne_zero x
      have hd2 : DifferentiableAt ℝ (fun y ↦ flux y i) x :=
        ((hflux_comp i).contDiffAt (hG₀.mem_nhds hx)).differentiableAt one_ne_zero
      rw [fderiv_fun_mul hd1 hd2]
      change φ x * fderiv ℝ (fun y ↦ flux y i) x (EuclideanSpace.single i 1) +
        flux x i * fderiv ℝ φ x (EuclideanSpace.single i 1) = _
      have h1 : fderiv ℝ φ x (EuclideanSpace.single i 1) = (∇ φ x) i := by
        rw [← inner_gradient_left (𝕜 := ℝ), EuclideanSpace.inner_single_right]; simp
      rw [h1]; simp only [flux]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    congr 1
    have htr_flux : ∑ i : Fin n, fderiv ℝ (fun y ↦ flux y i) x (EuclideanSpace.single i 1) =
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ flux x).toLinearMap := by
      rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc := ((EuclideanSpace.proj i).hasFDerivAt.comp x hflux_diff.hasFDerivAt).fderiv
      rw [show (fun y ↦ flux y i) = (EuclideanSpace.proj i) ∘ flux from rfl, hc]
      simp [Matrix.diag, LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr]
    rw [htr_flux, hflux_eq, b.trace_fderiv_adjugate_hessianOperator_gradient
      hg3.contDiffAt (hw.contDiffAt (hG₀.mem_nhds hx)),
      hHg_mat x, ← mongeAmpereCofactor_def]
    congr 2
    ext i j
    rw [b.toMatrix_hessianOperator_apply, mongeAmpereHessian_apply]
    simpa [b, EuclideanSpace.basisFun_apply] using
      (hw.contDiffAt (hG₀.mem_nhds hx)).isSymmSndFDerivAt (by norm_num)
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  have hint_inner : IntegrableOn (fun x ↦
      WithLp.ofLp (∇ φ x) ⬝ᵥ (mongeAmpereCofactor g x *ᵥ WithLp.ofLp (∇ w x))) G₀ := by
    refine integrableOn_of_continuousOn_zero_outside_compact hG₀ hφ_supp.isCompact hφ_sub ?_
      fun x hx ↦ by rw [gradient_eq_zero_of_notMem_tsupport hx]; simp
    have hgrad_φ : Continuous (∇ φ) := (hφ.gradient_right (m := 0) (by norm_num)).continuous
    have hrew : (fun x ↦ WithLp.ofLp (∇ φ x) ⬝ᵥ
        (mongeAmpereCofactor g x *ᵥ WithLp.ofLp (∇ w x))) =
        fun x ↦ ∑ i : Fin n, (∇ φ x) i * ∑ j : Fin n, mongeAmpereCofactor g x i j * (∇ w x) j := by
      funext x; simp [dotProduct, Matrix.mulVec]
    rw [hrew]
    refine continuousOn_finsetSum _ fun i _ ↦ ?_
    refine ((EuclideanSpace.proj i).continuous.comp hgrad_φ).continuousOn.mul
      (continuousOn_finsetSum _ fun j _ ↦ ?_)
    exact (hg_cof_cd i j).continuous.continuousOn.mul
      ((EuclideanSpace.proj j).continuous.comp_continuousOn hgrad_w.continuousOn)
  have hint_tr : IntegrableOn (fun x ↦
      φ x * (mongeAmpereCofactor g x * mongeAmpereHessian w x).trace) G₀ := by
    refine integrableOn_of_continuousOn_zero_outside_compact hG₀ hφ_supp.isCompact hφ_sub ?_
      fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    have hrew : (fun x ↦ φ x * (mongeAmpereCofactor g x * mongeAmpereHessian w x).trace) =
        fun x ↦ φ x * ∑ i : Fin n, ∑ j : Fin n,
          mongeAmpereCofactor g x i j * mongeAmpereHessian w x j i := by
      funext x; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [hrew]
    exact hφ.continuous.continuousOn.mul (continuousOn_finsetSum _ fun i _ ↦
      continuousOn_finsetSum _ fun j _ ↦ (hg_cof_cd i j).continuous.continuousOn.mul
        (continuousOn_mongeAmpereHessian_entry hG₀ hw j i))
  have heq_int : ∫ x in G₀,
      (WithLp.ofLp (∇ φ x) ⬝ᵥ (mongeAmpereCofactor g x *ᵥ WithLp.ofLp (∇ w x)) +
        φ x * (mongeAmpereCofactor g x * mongeAmpereHessian w x).trace) = 0 := by
    rw [← hsum_set]
    exact setIntegral_congr_fun hG₀.measurableSet fun x hx ↦ (hpt x hx).symm
  rw [integral_add hint_inner hint_tr] at heq_int
  linarith

/-- Smooth approximants `g' m ∈ C^∞` of `u ∈ C²(Ω)` on a compact set `K ⊆ Ω` with uniformly bounded
cofactor entries converging pointwise to `mongeAmpereCofactor u`. -/
private lemma exists_smooth_cofactor_approx_on_compact {n : ℕ}
    {Ω K : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u Ω) :
    ∃ (g' : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (B_cof : ℝ),
      0 ≤ B_cof ∧
      (∀ m, ContDiff ℝ ∞ (g' m)) ∧
      (∀ m, ∀ x ∈ K, ∀ i j : Fin n, |mongeAmpereCofactor (g' m) x i j| ≤ B_cof) ∧
      (∀ x ∈ K, ∀ i j : Fin n,
        Tendsto (fun m ↦ mongeAmpereCofactor (g' m) x i j) atTop
          (𝓝 (mongeAmpereCofactor u x i j))) := by
  obtain ⟨g, _, _, _, hg_cd, hg_lim⟩ :=
    ContDiffOn.exists_contDiff_hasCompactSupport_tendstoUniformlyOn_iteratedFDeriv
      (N := (2 : ℕ∞)) hu hΩ hK hKΩ
  have hlim2 : TendstoUniformlyOn (fun m ↦ iteratedFDeriv ℝ 2 (g m)) (iteratedFDeriv ℝ 2 u)
      atTop K := hg_lim 2 le_rfl
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hlim2 1 zero_lt_one)
  let g' : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun m ↦ g (m + M₀)
  have hg'_cd : ∀ m, ContDiff ℝ ∞ (g' m) := fun m ↦ (hg_cd (m + M₀)).1
  have hhess_tend : ∀ x ∈ K, ∀ i j : Fin n,
      Tendsto (fun m ↦ mongeAmpereHessian (g' m) x i j) atTop
        (𝓝 (mongeAmpereHessian u x i j)) := fun x hx i j ↦ by
    have ht : Tendsto (fun m ↦ iteratedFDeriv ℝ 2 (g' m) x) atTop (𝓝 (iteratedFDeriv ℝ 2 u x)) :=
      (hlim2.tendsto_at hx).comp (tendsto_add_atTop_nat M₀)
    have hval : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
        mongeAmpereHessian f x i j =
          iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
      intro f; rw [iteratedFDeriv_two_apply]; simp [mongeAmpereHessian_apply]
    rw [Metric.tendsto_atTop] at ht ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := ht ε hε
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [hval, hval, dist_eq_norm, ← sub_apply]
    have hle := (iteratedFDeriv ℝ 2 (g' m) x - iteratedFDeriv ℝ 2 u x).le_opNorm
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
    have hprod : ∏ k : Fin 2, ‖(![EuclideanSpace.single i (1 : ℝ),
        EuclideanSpace.single j (1 : ℝ)] : Fin 2 → EuclideanSpace ℝ (Fin n)) k‖ = 1 := by
      simp [Fin.prod_univ_two]
    rw [hprod, mul_one] at hle
    exact hle.trans_lt (by simpa [dist_eq_norm] using hN m hm)
  have hcof_tend : ∀ x ∈ K, ∀ i j : Fin n,
      Tendsto (fun m ↦ mongeAmpereCofactor (g' m) x i j) atTop
        (𝓝 (mongeAmpereCofactor u x i j)) := fun x hx i j ↦ by
    have hrew : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ),
        mongeAmpereCofactor f x i j =
          ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin n,
            (if σ k = j then (Pi.single i (1 : ℝ) k) else mongeAmpereHessian f x (σ k) k) := by
      intro f
      rw [mongeAmpereCofactor_apply, Matrix.adjugate_apply, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]; congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      by_cases hk : σ k = j <;> simp [Matrix.updateRow_apply, hk]
    simp_rw [hrew]
    refine tendsto_finsetSum _ fun σ _ ↦ tendsto_const_nhds.mul (tendsto_finsetProd _ fun k _ ↦ ?_)
    by_cases hk : σ k = j
    · simp [hk]
    · simpa [hk] using hhess_tend x hx (σ k) k
  have hcont_d2 : ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ 2 u x‖) K := by
    refine ContinuousOn.norm fun x hx ↦ ?_
    exact ((hu.contDiffAt (hΩ.mem_nhds (hKΩ hx))).continuousAt_iteratedFDeriv
      (k := 2) le_rfl).continuousWithinAt
  obtain ⟨B₀, hB₀_nn, hB₀⟩ : ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ 2 u x‖ ≤ B₀ := by
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · exact ⟨0, le_rfl, fun x hx ↦ by simp [hKe] at hx⟩
    · obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hKne hcont_d2
      exact ⟨‖iteratedFDeriv ℝ 2 u x₀‖, norm_nonneg _, fun x hx ↦ hmax hx⟩
  have hhess_bd : ∀ m, ∀ x ∈ K, ∀ i j : Fin n,
      |mongeAmpereHessian (g' m) x i j| ≤ B₀ + 1 := fun m x hx i j ↦ by
    have hdist : ‖iteratedFDeriv ℝ 2 (g' m) x - iteratedFDeriv ℝ 2 u x‖ < 1 := by
      simpa [g', dist_eq_norm, norm_sub_rev] using hM₀ (m + M₀) (Nat.le_add_left M₀ m) x hx
    have hnorm : ‖iteratedFDeriv ℝ 2 (g' m) x‖ ≤ B₀ + 1 := by
      have h1 := norm_le_insert' (iteratedFDeriv ℝ 2 (g' m) x) (iteratedFDeriv ℝ 2 u x)
      linarith [hB₀ x hx]
    have hval : mongeAmpereHessian (g' m) x i j =
        iteratedFDeriv ℝ 2 (g' m) x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
      rw [iteratedFDeriv_two_apply]; simp [mongeAmpereHessian_apply]
    rw [hval, ← Real.norm_eq_abs]
    have hle := (iteratedFDeriv ℝ 2 (g' m) x).le_opNorm
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
    have hprod : ∏ k : Fin 2, ‖(![EuclideanSpace.single i (1 : ℝ),
        EuclideanSpace.single j (1 : ℝ)] : Fin 2 → EuclideanSpace ℝ (Fin n)) k‖ = 1 := by
      simp [Fin.prod_univ_two]
    rw [hprod, mul_one] at hle
    exact hle.trans hnorm
  set B_cof : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (B₀ + 2) ^ n
  refine ⟨g', B_cof, by positivity, hg'_cd, fun m x hx i j ↦ ?_, hcof_tend⟩
  rw [mongeAmpereCofactor_apply, Matrix.adjugate_apply, Matrix.det_apply]
  have hrew : ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
      ∏ k : Fin n, ((mongeAmpereHessian (g' m) x).updateRow j (Pi.single i 1)) (σ k) k =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ k : Fin n, ((mongeAmpereHessian (g' m) x).updateRow j (Pi.single i 1)) (σ k) k := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hrew]
  calc |∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ k : Fin n, ((mongeAmpereHessian (g' m) x).updateRow j (Pi.single i 1)) (σ k) k|
      ≤ ∑ σ : Equiv.Perm (Fin n),
          |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin n,
            ((mongeAmpereHessian (g' m) x).updateRow j (Pi.single i 1)) (σ k) k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (B₀ + 2) ^ n := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [abs_mul, hsign, one_mul, Finset.abs_prod]
        calc ∏ k : Fin n, |((mongeAmpereHessian (g' m) x).updateRow j (Pi.single i 1)) (σ k) k|
            ≤ ∏ _k : Fin n, (B₀ + 2) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ ?_
              by_cases hk : σ k = j
              · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]
                by_cases hki : k = i
                · subst hki; simp; linarith
                · simp [Pi.single_eq_of_ne hki]; linarith
              · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]
                linarith [hhess_bd m x hx (σ k) k]
          _ = (B₀ + 2) ^ n := by simp
    _ = B_cof := by simp [B_cof]

/-- **Mollified Piola integration by parts.** For `u ∈ C²(Ω)`, `w ∈ C²(G₀)` (`G₀ ⊆ Ω` open), and
`φ ∈ C¹_c(G₀)` with `tsupport φ ⊆ G₀`,
`∫_{G₀} φ tr(cof(D²u) D²w) = -∫_{G₀} ∇φ ⬝ᵥ (cof(D²u) *ᵥ ∇w)`. -/
theorem integral_mul_trace_mongeAmpereCofactor_eq_neg_integral_inner {n : ℕ}
    {Ω G₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hG₀ : IsOpen G₀) (hG₀Ω : G₀ ⊆ Ω)
    {u w φ : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u Ω) (hw : ContDiffOn ℝ 2 w G₀)
    (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ G₀) :
    ∫ x in G₀, φ x * (mongeAmpereCofactor u x * mongeAmpereHessian w x).trace =
      -∫ x in G₀, WithLp.ofLp (∇ φ x) ⬝ᵥ (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (∇ w x)) := by
  set K := tsupport φ
  have hK : IsCompact K := hφ_supp.isCompact
  obtain ⟨g', B_cof, hB_cof_nn, hg'_cd, hcof_bd, hcof_tend⟩ :=
    exists_smooth_cofactor_approx_on_compact hΩ hK (hφ_sub.trans hG₀Ω) hu
  have hgrad_w : ContDiffOn ℝ 1 (∇ w) G₀ := fun x hx ↦
    ((hw.contDiffAt (hG₀.mem_nhds hx)).gradient_right (m := 1) le_rfl).contDiffWithinAt
  have hgrad_φ : Continuous (∇ φ) := (hφ.gradient_right (m := 0) (by norm_num)).continuous
  have hex_bd : ∀ {F : EuclideanSpace ℝ (Fin n) → ℝ}, ContinuousOn F K →
      ∃ C ≥ 0, ∀ x ∈ K, |F x| ≤ C := fun {F} hFc ↦ by
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · exact ⟨0, le_rfl, fun x hx ↦ by simp [hKe] at hx⟩
    · obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hKne hFc.abs
      exact ⟨|F x₀|, abs_nonneg _, fun x hx ↦ hmax hx⟩
  obtain ⟨C_φ, hC_φ_nn, hC_φ⟩ := hex_bd hφ.continuous.continuousOn
  obtain ⟨C_gφ, hC_gφ_nn, hC_gφ⟩ := hex_bd hgrad_φ.norm.continuousOn
  obtain ⟨C_gw, hC_gw_nn, hC_gw⟩ := hex_bd (hgrad_w.continuousOn.norm.mono hφ_sub)
  have hHw_cont : ContinuousOn (fun x ↦ ∑ i : Fin n, ∑ j : Fin n, |mongeAmpereHessian w x j i|) K :=
    (continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      (continuousOn_mongeAmpereHessian_entry hG₀ hw j i).abs).mono hφ_sub
  obtain ⟨C_Hw, hC_Hw_nn, hC_Hw⟩ := hex_bd hHw_cont
  have hset_eq : ∀ {F : EuclideanSpace ℝ (Fin n) → ℝ}, (∀ x ∉ K, F x = 0) →
      ∫ x in G₀, F x = ∫ x in K, F x := fun {F} hzero ↦ by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hzero x (fun h ↦ hx (hφ_sub h)),
      setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hsmooth_K : ∀ m,
      ∫ x in K, φ x * (mongeAmpereCofactor (g' m) x * mongeAmpereHessian w x).trace =
        -∫ x in K, WithLp.ofLp (∇ φ x) ⬝ᵥ
          (mongeAmpereCofactor (g' m) x *ᵥ WithLp.ofLp (∇ w x)) := fun m ↦ by
    rw [← hset_eq fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul],
      ← hset_eq fun x hx ↦ by rw [gradient_eq_zero_of_notMem_tsupport hx]; simp]
    exact integral_mul_trace_mongeAmpereCofactor_eq_neg_integral_inner_smooth hG₀ (hg'_cd m) hw
      hφ hφ_supp hφ_sub
  have hcof_cont : ∀ m i j, ContinuousOn (fun x ↦ mongeAmpereCofactor (g' m) x i j) G₀ :=
    fun m i j ↦ (continuousOn_mongeAmpereCofactor_entry isOpen_univ
      ((contDiff_of_smooth_le_three (hg'_cd m)).of_le (by norm_num)).contDiffOn i j).mono
      (subset_univ _)
  have hLHS_lim : Tendsto (fun m ↦
      ∫ x in K, φ x * (mongeAmpereCofactor (g' m) x * mongeAmpereHessian w x).trace)
      atTop (𝓝 (∫ x in K, φ x * (mongeAmpereCofactor u x * mongeAmpereHessian w x).trace)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C_φ * B_cof * C_Hw) ?_
      (integrableOn_const hK.measure_lt_top.ne) ?_ ?_
    · intro m
      have hrew : (fun x ↦ φ x * (mongeAmpereCofactor (g' m) x * mongeAmpereHessian w x).trace) =
          fun x ↦ φ x * ∑ i : Fin n, ∑ j : Fin n,
            mongeAmpereCofactor (g' m) x i j * mongeAmpereHessian w x j i := by
        funext x; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      have hcont : ContinuousOn (fun x ↦
          φ x * (mongeAmpereCofactor (g' m) x * mongeAmpereHessian w x).trace) K := by
        rw [hrew]
        exact (hφ.continuous.continuousOn.mul (continuousOn_finsetSum _ fun i _ ↦
          continuousOn_finsetSum _ fun j _ ↦
            (hcof_cont m i j).mul (continuousOn_mongeAmpereHessian_entry hG₀ hw j i))).mono hφ_sub
      exact hcont.aestronglyMeasurable hK.measurableSet
    · intro m
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      have htr_bd : |(mongeAmpereCofactor (g' m) x * mongeAmpereHessian w x).trace| ≤
          B_cof * C_Hw := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        calc |∑ i : Fin n, ∑ j : Fin n, mongeAmpereCofactor (g' m) x i j *
                mongeAmpereHessian w x j i|
            ≤ ∑ i : Fin n, ∑ j : Fin n,
                |mongeAmpereCofactor (g' m) x i j| * |mongeAmpereHessian w x j i| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
              exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
                (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, B_cof * |mongeAmpereHessian w x j i| :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_right (hcof_bd m x hx i j) (abs_nonneg _)
          _ = B_cof * ∑ i : Fin n, ∑ j : Fin n, |mongeAmpereHessian w x j i| := by
              simp only [← Finset.mul_sum]
          _ ≤ B_cof * C_Hw := by
              have hle := hC_Hw x hx
              rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
                abs_nonneg _)] at hle
              exact mul_le_mul_of_nonneg_left hle hB_cof_nn
      calc |φ x| * |(mongeAmpereCofactor (g' m) x * mongeAmpereHessian w x).trace|
          ≤ C_φ * (B_cof * C_Hw) := mul_le_mul (hC_φ x hx) htr_bd (abs_nonneg _) hC_φ_nn
        _ = C_φ * B_cof * C_Hw := by ring
    · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
        (hcof_tend x hx i j).mul tendsto_const_nhds)
  have hRHS_lim : Tendsto (fun m ↦
      ∫ x in K, WithLp.ofLp (∇ φ x) ⬝ᵥ
        (mongeAmpereCofactor (g' m) x *ᵥ WithLp.ofLp (∇ w x)))
      atTop (𝓝 (∫ x in K, WithLp.ofLp (∇ φ x) ⬝ᵥ
        (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (∇ w x)))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (n : ℝ) ^ 2 * C_gφ * B_cof * C_gw)
      ?_ (integrableOn_const hK.measure_lt_top.ne) ?_ ?_
    · intro m
      have hrew : (fun x ↦ WithLp.ofLp (∇ φ x) ⬝ᵥ
          (mongeAmpereCofactor (g' m) x *ᵥ WithLp.ofLp (∇ w x))) =
          fun x ↦ ∑ i : Fin n, (∇ φ x) i * ∑ j : Fin n,
            mongeAmpereCofactor (g' m) x i j * (∇ w x) j := by
        funext x; simp [dotProduct, Matrix.mulVec]
      have hcont : ContinuousOn (fun x ↦ WithLp.ofLp (∇ φ x) ⬝ᵥ
          (mongeAmpereCofactor (g' m) x *ᵥ WithLp.ofLp (∇ w x))) K := by
        rw [hrew]
        refine (continuousOn_finsetSum _ fun i _ ↦
          ((EuclideanSpace.proj i).continuous.comp hgrad_φ).continuousOn.mul
            (continuousOn_finsetSum _ fun j _ ↦
              (hcof_cont m i j).mul
                ((EuclideanSpace.proj j).continuous.comp_continuousOn hgrad_w.continuousOn))).mono
          hφ_sub
      exact hcont.aestronglyMeasurable hK.measurableSet
    · intro m
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      rw [Real.norm_eq_abs]
      have hcoord_le : ∀ (v : EuclideanSpace ℝ (Fin n)) (i : Fin n), |v i| ≤ ‖v‖ := fun v i ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
      have hgφ_bd : ‖∇ φ x‖ ≤ C_gφ := by simpa [abs_of_nonneg (norm_nonneg _)] using hC_gφ x hx
      have hgw_bd : ‖∇ w x‖ ≤ C_gw := by simpa [abs_of_nonneg (norm_nonneg _)] using hC_gw x hx
      calc |WithLp.ofLp (∇ φ x) ⬝ᵥ (mongeAmpereCofactor (g' m) x *ᵥ WithLp.ofLp (∇ w x))|
          ≤ ∑ i : Fin n, ∑ j : Fin n,
              |(∇ φ x) i| * |mongeAmpereCofactor (g' m) x i j| * |(∇ w x) j| := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [abs_mul, abs_mul, mul_assoc]
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, C_gφ * B_cof * C_gw := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have h1 : |(∇ φ x) i| ≤ C_gφ := (hcoord_le _ i).trans hgφ_bd
            have h2 : |mongeAmpereCofactor (g' m) x i j| ≤ B_cof := hcof_bd m x hx i j
            have h3 : |(∇ w x) j| ≤ C_gw := (hcoord_le _ j).trans hgw_bd
            exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hC_gφ_nn) h3 (abs_nonneg _)
              (mul_nonneg hC_gφ_nn hB_cof_nn)
        _ = (n : ℝ) ^ 2 * C_gφ * B_cof * C_gw := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      simp only [dotProduct, Matrix.mulVec]
      exact tendsto_finsetSum _ fun i _ ↦ tendsto_const_nhds.mul
        (tendsto_finsetSum _ fun j _ ↦ (hcof_tend x hx i j).mul tendsto_const_nhds)
  rw [hset_eq fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul],
    hset_eq fun x hx ↦ by rw [gradient_eq_zero_of_notMem_tsupport hx]; simp]
  exact tendsto_nhds_unique hLHS_lim ((hRHS_lim.neg).congr fun m ↦ (hsmooth_K m).symm)

end MollifiedPiola

section ConvexPoincare

/-- Indicator of a function continuous on an open set `K` is Borel measurable everywhere. -/
private lemma measurable_indicator_of_continuousOn_isOpen {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKo : IsOpen K)
    {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hg : ContinuousOn g K) :
    Measurable (K.indicator g) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hpre : K.indicator g ⁻¹' U = (K ∩ g ⁻¹' U) ∪ (if (0 : ℝ≥0∞) ∈ U then Kᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ K
    · simp [hx]
    · by_cases h0 : (0 : ℝ≥0∞) ∈ U <;> simp [hx, h0]
  rw [hpre]
  refine (hg.isOpen_inter_preimage hKo hU).measurableSet.union ?_
  split_ifs
  · exact hKo.measurableSet.compl
  · exact MeasurableSet.empty

/-- **Convex-set `W^{1,1}` Poincaré inequality** in `lintegral` form: for any convex open set `K`
with diameter bound `D ≥ 0` and any `w ∈ C¹(K)`,
`∫⁻ x in K, ∫⁻ y in K, ofReal |w y - w x| ≤ ofReal (2ⁿ D) * volume K * ∫⁻ z in K, ofReal ‖∇w z‖`.
-/
theorem lintegral_abs_sub_le_of_convex {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKo : IsOpen K) (hKconv : Convex ℝ K)
    {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ ≤ D)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiffOn ℝ 1 w K) :
    ∫⁻ x in K, ∫⁻ y in K, ENNReal.ofReal |w y - w x| ≤
      ENNReal.ofReal (2 ^ n * D) * volume K * ∫⁻ z in K, ENNReal.ofReal ‖∇ w z‖ := by
  have hgrad_cont : ContinuousOn (fun z ↦ ENNReal.ofReal ‖∇ w z‖) K := by
    have hg : ContinuousOn (∇ w) K := fun z hz ↦
      ((hw.contDiffAt (hKo.mem_nhds hz)).gradient_right (m := 0) (by norm_num)).continuousAt
        |>.continuousWithinAt
    exact ENNReal.continuous_ofReal.comp_continuousOn hg.norm
  let F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := K.indicator (fun z ↦ ENNReal.ofReal ‖∇ w z‖)
  have hF_meas : Measurable F := measurable_indicator_of_continuousOn_isOpen hKo hgrad_cont
  have hF_int : ∫⁻ z, F z = ∫⁻ z in K, ENNReal.ofReal ‖∇ w z‖ :=
    lintegral_indicator hKo.measurableSet _
  -- Pointwise FTC bound for every `x, y ∈ K`.
  have hpt_xy : ∀ x ∈ K, ∀ y ∈ K,
      ENNReal.ofReal |w y - w x| ≤
        ENNReal.ofReal D * ∫⁻ t in Ioo (0 : ℝ) 1, F (x + t • (y - x)) := fun x hx y hy ↦ by
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ K := fun t ht ↦ by
      have hpt : (1 - t) • x + t • y = x + t • (y - x) := by module
      rw [← hpt]
      exact hKconv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ w (x + s • (y - x))) ⟪∇ w (x + t • (y - x)), y - x⟫_ℝ t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hdw := ((hw.contDiffAt (hKo.mem_nhds (hseg t ht))).differentiableAt
        one_ne_zero).hasGradientAt
      have hpath : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
        simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hdw.hasFDerivAt.comp_hasDerivAt t hpath
    have hcont_g : ContinuousOn (fun t : ℝ ↦ ⟪∇ w (x + t • (y - x)), y - x⟫_ℝ) (Icc 0 1) := by
      have hpath : ContinuousOn (fun t : ℝ ↦ x + t • (y - x)) (Icc 0 1) :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      have hg : ContinuousOn (∇ w) K := fun z hz ↦
        ((hw.contDiffAt (hKo.mem_nhds hz)).gradient_right (m := 0) (by norm_num)).continuousAt
          |>.continuousWithinAt
      exact (hg.comp hpath hseg).inner continuousOn_const
    have hcont_n : ContinuousOn (fun t : ℝ ↦ ‖∇ w (x + t • (y - x))‖) (Icc 0 1) := by
      have hpath : ContinuousOn (fun t : ℝ ↦ x + t • (y - x)) (Icc 0 1) :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      have hg : ContinuousOn (∇ w) K := fun z hz ↦
        ((hw.contDiffAt (hKo.mem_nhds hz)).gradient_right (m := 0) (by norm_num)).continuousAt
          |>.continuousWithinAt
      exact (hg.comp hpath hseg).norm
    have hftc : ∫ t in (0 : ℝ)..1, ⟪∇ w (x + t • (y - x)), y - x⟫_ℝ = w y - w x := by
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont_g.intervalIntegrable_of_Icc zero_le_one)
    have habs_le : |w y - w x| ≤ D * ∫ t in (0 : ℝ)..1, ‖∇ w (x + t • (y - x))‖ := by
      rw [← hftc, ← intervalIntegral.integral_const_mul]
      calc |∫ t in (0 : ℝ)..1, ⟪∇ w (x + t • (y - x)), y - x⟫_ℝ|
          ≤ ∫ t in (0 : ℝ)..1, |⟪∇ w (x + t • (y - x)), y - x⟫_ℝ| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ t in (0 : ℝ)..1, D * ‖∇ w (x + t • (y - x))‖ := by
            refine intervalIntegral.integral_mono_on zero_le_one
              (hcont_g.abs.intervalIntegrable_of_Icc zero_le_one)
              ((continuousOn_const.mul hcont_n).intervalIntegrable_of_Icc zero_le_one) fun t _ ↦ ?_
            exact (abs_real_inner_le_norm _ _).trans (by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hdiam x hx y hy) (norm_nonneg _))
    calc ENNReal.ofReal |w y - w x|
        ≤ ENNReal.ofReal (D * ∫ t in (0 : ℝ)..1, ‖∇ w (x + t • (y - x))‖) :=
          ENNReal.ofReal_le_ofReal habs_le
      _ = ENNReal.ofReal D * ENNReal.ofReal (∫ t in Ioc (0 : ℝ) 1, ‖∇ w (x + t • (y - x))‖) := by
          rw [ENNReal.ofReal_mul hD, intervalIntegral.integral_of_le zero_le_one]
      _ = ENNReal.ofReal D * ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal ‖∇ w (x + t • (y - x))‖ := by
          congr 1
          exact ofReal_integral_eq_lintegral_ofReal
            ((hcont_n.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
            (ae_of_all _ fun _ ↦ norm_nonneg _)
      _ = ENNReal.ofReal D * ∫⁻ t in Ioo (0 : ℝ) 1, F (x + t • (y - x)) := by
          congr 1
          rw [restrict_Ioo_eq_restrict_Ioc]
          refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
          simp [F, hseg t (Ioc_subset_Icc_self ht)]
  -- Auxiliary affine change-of-variable estimate: for `t > 1/2` and any `a`,
  -- `∫⁻ z, F (a + t • z) ≤ ofReal (2 ^ n) * ∫⁻ z, F z`.
  have hshift_scale : ∀ (a : EuclideanSpace ℝ (Fin n)) (t : ℝ), 1 / 2 < t →
      ∫⁻ z, F (a + t • z) ≤ ENNReal.ofReal (2 ^ n) * ∫⁻ z, F z := fun a t ht ↦ by
    have ht_pos : 0 < t := by linarith
    have htr : ∫⁻ z, F (a + t • z) = ∫⁻ z, F (t • z) := by
      have hrew : (fun z ↦ F (a + t • z)) = fun z ↦ F (t • (t⁻¹ • a + z)) := by
        funext z; rw [smul_add, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
      rw [hrew]
      exact lintegral_add_left_eq_self (fun z ↦ F (t • z)) (t⁻¹ • a)
    rw [htr]
    have hmap : ∫⁻ z, F (t • z) = ∫⁻ z, F z ∂(Measure.map (t • ·) volume) :=
      (lintegral_map hF_meas (measurable_const_smul t)).symm
    rw [hmap, Measure.map_addHaar_smul volume ht_pos.ne', lintegral_smul_measure, smul_eq_mul,
      finrank_euclideanSpace, Fintype.card_fin]
    gcongr
    rw [abs_of_pos (inv_pos.mpr (pow_pos ht_pos n))]
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr ht_pos.le)
      ((inv_le_iff_one_le_mul₀' ht_pos).mpr (by linarith)) n
  -- Split `Ioo 0 1` at `1/2`: `Ioo 0 (1/2)` and `Ioo (1/2) 1` cover `Ioo 0 1` a.e.
  have hsplit : ∀ x y : EuclideanSpace ℝ (Fin n),
      ∫⁻ t in Ioo (0 : ℝ) 1, F (x + t • (y - x)) =
        (∫⁻ t in Ioo (0 : ℝ) (1 / 2), F (x + t • (y - x))) +
          ∫⁻ t in Ioo (1 / 2 : ℝ) 1, F (x + t • (y - x)) := fun x y ↦ by
    have hae : (Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2 : ℝ) 1 := by
      have hdiff : ((Ioo (0 : ℝ) 1) \ (Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2 : ℝ) 1)) ⊆ {1 / 2} := by
        intro t ⟨ht, hnot⟩
        simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt, mem_singleton_iff] at ht hnot ⊢
        rcases hnot.1 with h | h
        · linarith
        · rcases hnot.2 with h' | h'
          · exact le_antisymm h' h
          · linarith
      have hsub : Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2 : ℝ) 1 ⊆ Ioo (0 : ℝ) 1 :=
        union_subset (Ioo_subset_Ioo_right (by norm_num)) (Ioo_subset_Ioo_left (by norm_num))
      rw [ae_eq_set]
      refine ⟨measure_mono_null hdiff (measure_singleton _),
        measure_mono_null (sdiff_eq_empty.mpr hsub).subset measure_empty⟩
    rw [setLIntegral_congr hae, lintegral_union measurableSet_Ioo
      (Set.disjoint_left.mpr fun t h1 h2 ↦ by linarith [h1.2, h2.1])]
  -- Bound the upper-half integral (`t ∈ Ioo (1/2) 1`).
  have hmeas_F3 : Measurable (fun p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ ↦
      F (p.1.1 + p.2 • (p.1.2 - p.1.1))) :=
    hF_meas.comp (continuous_fst.fst.add
      (continuous_snd.smul (continuous_fst.snd.sub continuous_fst.fst))).measurable
  have hupper : ∫⁻ x in K, ∫⁻ y in K, ∫⁻ t in Ioo (1 / 2 : ℝ) 1, F (x + t • (y - x)) ≤
      ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 ^ n) * volume K * ∫⁻ z, F z := by
    have hstep1 : ∀ x : EuclideanSpace ℝ (Fin n),
        ∫⁻ y in K, ∫⁻ t in Ioo (1 / 2 : ℝ) 1, F (x + t • (y - x)) ≤
          ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 ^ n) * ∫⁻ z, F z := fun x ↦ by
      have hm : AEMeasurable (Function.uncurry fun y t ↦ F (x + t • (y - x)))
          ((volume.restrict K).prod (volume.restrict (Ioo (1 / 2 : ℝ) 1))) :=
        (hmeas_F3.comp
          ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable
      rw [lintegral_lintegral_swap hm]
      calc ∫⁻ t in Ioo (1 / 2 : ℝ) 1, ∫⁻ y in K, F (x + t • (y - x))
          ≤ ∫⁻ t in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (2 ^ n) * ∫⁻ z, F z := by
            refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
            calc ∫⁻ y in K, F (x + t • (y - x))
                ≤ ∫⁻ y, F (((1 - t) • x) + t • y) := by
                  have hrew : ∀ y, x + t • (y - x) = (1 - t) • x + t • y := fun y ↦ by module
                  simp_rw [hrew]
                  exact setLIntegral_le_lintegral K _
              _ ≤ ENNReal.ofReal (2 ^ n) * ∫⁻ z, F z := hshift_scale _ t ht.1
        _ = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 ^ n) * ∫⁻ z, F z := by
            rw [setLIntegral_const, Real.volume_Ioo]
            norm_num [mul_assoc]; ring
    calc ∫⁻ x in K, ∫⁻ y in K, ∫⁻ t in Ioo (1 / 2 : ℝ) 1, F (x + t • (y - x))
        ≤ ∫⁻ _x in K, ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 ^ n) * ∫⁻ z, F z :=
          setLIntegral_mono' hKo.measurableSet fun x _ ↦ hstep1 x
      _ = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 ^ n) * volume K * ∫⁻ z, F z := by
          rw [setLIntegral_const]; ring
  -- Bound the lower-half integral (`t ∈ Ioo 0 (1/2)`) by swapping `x` and `y`.
  have hlower : ∫⁻ x in K, ∫⁻ y in K, ∫⁻ t in Ioo (0 : ℝ) (1 / 2), F (x + t • (y - x)) ≤
      ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 ^ n) * volume K * ∫⁻ z, F z := by
    have hswap_meas : AEMeasurable (Function.uncurry fun x y ↦
        ∫⁻ t in Ioo (0 : ℝ) (1 / 2), F (x + t • (y - x)))
        ((volume.restrict K).prod (volume.restrict K)) :=
      (hmeas_F3.lintegral_prod_right').aemeasurable
    rw [lintegral_lintegral_swap hswap_meas]
    have hstep1 : ∀ y : EuclideanSpace ℝ (Fin n),
        ∫⁻ x in K, ∫⁻ t in Ioo (0 : ℝ) (1 / 2), F (x + t • (y - x)) ≤
          ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 ^ n) * ∫⁻ z, F z := fun y ↦ by
      have hm : AEMeasurable (Function.uncurry fun x t ↦ F (x + t • (y - x)))
          ((volume.restrict K).prod (volume.restrict (Ioo (0 : ℝ) (1 / 2)))) :=
        (hmeas_F3.comp
          ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable
      rw [lintegral_lintegral_swap hm]
      calc ∫⁻ t in Ioo (0 : ℝ) (1 / 2), ∫⁻ x in K, F (x + t • (y - x))
          ≤ ∫⁻ t in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (2 ^ n) * ∫⁻ z, F z := by
            refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
            calc ∫⁻ x in K, F (x + t • (y - x))
                ≤ ∫⁻ x, F ((t • y) + (1 - t) • x) := by
                  have hrew : ∀ x, x + t • (y - x) = t • y + (1 - t) • x := fun x ↦ by module
                  simp_rw [hrew]
                  exact setLIntegral_le_lintegral K _
              _ ≤ ENNReal.ofReal (2 ^ n) * ∫⁻ z, F z :=
                  hshift_scale _ (1 - t) (by linarith [ht.2])
        _ = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 ^ n) * ∫⁻ z, F z := by
            rw [setLIntegral_const, Real.volume_Ioo]
            norm_num [mul_assoc]; ring
    calc ∫⁻ y in K, ∫⁻ x in K, ∫⁻ t in Ioo (0 : ℝ) (1 / 2), F (x + t • (y - x))
        ≤ ∫⁻ _y in K, ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 ^ n) * ∫⁻ z, F z :=
          setLIntegral_mono' hKo.measurableSet fun y _ ↦ hstep1 y
      _ = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 ^ n) * volume K * ∫⁻ z, F z := by
          rw [setLIntegral_const]; ring
  -- Combine both halves!
  have hm1 : ∀ x, AEMeasurable (fun y ↦ ∫⁻ t in Ioo (0 : ℝ) (1 / 2), F (x + t • (y - x)))
      (volume.restrict K) := fun x ↦
    ((hmeas_F3.comp ((measurable_const.prodMk measurable_fst).prodMk
      measurable_snd)).lintegral_prod_right').aemeasurable
  have htot : ∫⁻ x in K, ∫⁻ y in K, ∫⁻ t in Ioo (0 : ℝ) 1, F (x + t • (y - x)) ≤
      ENNReal.ofReal (2 ^ n) * volume K * ∫⁻ z, F z := by
    simp_rw [hsplit]
    have hadd_y : ∀ x,
        ∫⁻ y in K, ((∫⁻ t in Ioo (0 : ℝ) (1 / 2), F (x + t • (y - x))) +
          ∫⁻ t in Ioo (1 / 2 : ℝ) 1, F (x + t • (y - x))) =
        (∫⁻ y in K, ∫⁻ t in Ioo (0 : ℝ) (1 / 2), F (x + t • (y - x))) +
          ∫⁻ y in K, ∫⁻ t in Ioo (1 / 2 : ℝ) 1, F (x + t • (y - x)) := fun x ↦
      lintegral_add_left' (hm1 x) _
    simp_rw [hadd_y]
    have hmx1 : AEMeasurable (fun x ↦ ∫⁻ y in K, ∫⁻ t in Ioo (0 : ℝ) (1 / 2),
        F (x + t • (y - x))) (volume.restrict K) :=
      ((hmeas_F3.lintegral_prod_right').lintegral_prod_right').aemeasurable
    rw [lintegral_add_left' hmx1]
    calc (∫⁻ x in K, ∫⁻ y in K, ∫⁻ t in Ioo (0 : ℝ) (1 / 2), F (x + t • (y - x))) +
            (∫⁻ x in K, ∫⁻ y in K, ∫⁻ t in Ioo (1 / 2 : ℝ) 1, F (x + t • (y - x)))
        ≤ (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 ^ n) * volume K * ∫⁻ z, F z) +
            (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 ^ n) * volume K * ∫⁻ z, F z) :=
          add_le_add hlower hupper
      _ = (ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2)) *
            (ENNReal.ofReal (2 ^ n) * volume K * ∫⁻ z, F z) := by ring
      _ = ENNReal.ofReal (2 ^ n) * volume K * ∫⁻ z, F z := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  calc ∫⁻ x in K, ∫⁻ y in K, ENNReal.ofReal |w y - w x|
      ≤ ∫⁻ x in K, ∫⁻ y in K, ENNReal.ofReal D * ∫⁻ t in Ioo (0 : ℝ) 1, F (x + t • (y - x)) := by
        refine setLIntegral_mono' hKo.measurableSet fun x hx ↦ ?_
        exact setLIntegral_mono' hKo.measurableSet fun y hy ↦ hpt_xy x hx y hy
    _ = ENNReal.ofReal D * ∫⁻ x in K, ∫⁻ y in K, ∫⁻ t in Ioo (0 : ℝ) 1, F (x + t • (y - x)) := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal D * (ENNReal.ofReal (2 ^ n) * volume K * ∫⁻ z, F z) := by gcongr
    _ = ENNReal.ofReal (2 ^ n * D) * volume K * ∫⁻ z in K, ENNReal.ofReal ‖∇ w z‖ := by
        rw [hF_int, ENNReal.ofReal_mul (by positivity)]; ring

end ConvexPoincare

end TauCeti.PDE
