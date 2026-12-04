module

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Dynamics.Lyapunov.Defs

import PaperLib.Analysis.ODE.BoundedLipschitzFlow
import PaperLib.Dynamics.Lyapunov.ConverseLyapunov
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Morse Lyapunov Functions for Hyperbolic Globally Asymptotically Stable Equilibria

This module proves the global existence of smooth Morse Lyapunov functions for $C^r$ ($r \ge 1$)
autonomous vector fields on `EuclideanSpace ℝ (Fin n)` admitting a hyperbolic globally
asymptotically stable equilibrium, together with the underlying spectral-stability and local
quadratic Lyapunov constructions:

1. **Hyperbolic Lyapunov-stable equilibria are Hurwitz stable
   (`ODE.isHurwitzStable_fderiv_of_isLyapunovStable`)**: if $f \in C^1(\mathbb{R}^n, \mathbb{R}^n)$
   has a Lyapunov-stable equilibrium $x_0$ with spectrally hyperbolic linearization $Df(x_0)$,
   then $Df(x_0)$ is Hurwitz stable (proved via real block-diagonalization and a Chetaev
   quadratic energy barrier on the unstable block).
2. **Local quadratic Lyapunov functions
   (`ODE.exists_local_quadratic_lyapunov_of_isHurwitzStable`)**:
   when $f(x_0) = 0$ and $Df(x_0)$ is Hurwitz stable, the continuous-time Lyapunov quadratic form
   $V_q(x) = Df(x_0).\mathrm{lyapunovQuadratic}(x - x_0)$ is $C^\infty$, positive definite with
   positive-definite Hessian at $x_0$, and strictly decreasing along $f$ on an open ball
   $B(x_0, r_0) \setminus \{x_0\}$.
3. **Global Morse Lyapunov gluing (`ODE.exists_isMorseLyapunovFor_of_isSmoothLyapunovFor`)**:
   combining a global smooth Lyapunov function $V_\infty$ with a local quadratic Lyapunov function
   $V_q$ via a monotone smooth step transition on a compact sublevel annulus yields a global
   $C^\infty$ Morse Lyapunov function $V_M$ satisfying $V_M(x) = \varepsilon V_q(x)$ near $x_0$
   and $V_M(x) = V_\infty(x)$ outside a compact neighborhood of $x_0$.

## Main declarations

- `ODE.isHurwitzStable_fderiv_of_isLyapunovStable`: spectral hyperbolicity plus Lyapunov stability
  implies Hurwitz stability of $Df(x_0)$.
- `ODE.exists_local_quadratic_lyapunov_of_isHurwitzStable`: local $C^\infty$ quadratic Lyapunov
  function with positive-definite Hessian at a Hurwitz-stable equilibrium.
- `ODE.exists_isMorseLyapunovFor_of_isSmoothLyapunovFor`: global smooth Morse Lyapunov function
  obtained by monotone annulus gluing of $V_q$ and $V_\infty$.
- `ODE.exists_isMorseLyapunovFor_of_isSpectrallyHyperbolic`: global smooth Morse Lyapunov function
  for any $C^r$ ($1 \le r$) forward-complete globally asymptotically stable vector field with
  spectrally hyperbolic linearization at $x_0$, combining Wilson's smooth converse Lyapunov theorem
  with `ODE.exists_isMorseLyapunovFor_of_isSmoothLyapunovFor`.
- `ODE.exists_isMorseLyapunovFor_neg_id_witness`,
  `ODE.not_isHurwitzStable_fderiv_negCube_witness`: base-case and non-hyperbolic sharpness
  witnesses.
-/

@[expose] public section

open Filter Function Matrix MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace Topology

namespace ODE

/-! ### 1. Hyperbolic Lyapunov-Stable Equilibria Are Hurwitz Stable -/

section HyperbolicHurwitz

private noncomputable def hurwitzLyapunovCLB {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {B : H →L[ℝ] H}
    (hB : B.IsHurwitzStable) : H →L[ℝ] H →L[ℝ] ℝ :=
  let c₂ : ℝ := Classical.choose hB.exists_abs_lyapunovBilinForm_le
  have hub : ∀ u v : H, |B.lyapunovBilinForm u v| ≤ c₂ * ‖u‖ * ‖v‖ :=
    (Classical.choose_spec hB.exists_abs_lyapunovBilinForm_le).2
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ B.lyapunovBilinForm u v
          map_add' := fun v₁ v₂ ↦ hB.lyapunovBilinForm_add_right u v₁ v₂
          map_smul' := fun a v ↦ by
            simp only [RingHom.id_apply, smul_eq_mul,
              ContinuousLinearMap.lyapunovBilinForm_smul_right] }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        exact hB.lyapunovBilinForm_add_left u₁ u₂ v
      map_smul' := fun a u ↦ by
        ext v
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          smul_eq_mul, ContinuousLinearMap.lyapunovBilinForm_smul_left] }
    c₂ fun u v ↦ hub u v

private lemma contDiff_lyapunovQuadratic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {B : H →L[ℝ] H}
    (hB : B.IsHurwitzStable) :
    ContDiff ℝ ∞ B.lyapunovQuadratic := by
  let Bilin := hurwitzLyapunovCLB hB
  have heq : B.lyapunovQuadratic = fun u : H ↦ Bilin u u := by
    ext u
    rfl
  rw [heq]
  exact Bilin.isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id)

private noncomputable def blockSplitCLE {n k : ℕ} (e : Fin n ≃ Fin k ⊕ Fin (n - k))
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) :=
  let en : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  let ek : (Fin k → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm
  let em : (Fin (n - k) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n - k)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n - k) ↦ ℝ)).symm
  { toFun := fun u ↦
      let w : Fin n → ℝ := B⁻¹ *ᵥ en.symm u
      (ek fun i ↦ w (e.symm (Sum.inl i)), em fun j ↦ w (e.symm (Sum.inr j)))
    invFun := fun p ↦
      let w : Fin n → ℝ := fun a ↦ match e a with
        | Sum.inl i => ek.symm p.1 i
        | Sum.inr j => em.symm p.2 j
      en (B *ᵥ w)
    left_inv := fun u ↦ by
      dsimp only
      have hw : (fun a : Fin n ↦ match e a with
          | Sum.inl i => ek.symm (ek fun i' ↦ (B⁻¹ *ᵥ en.symm u) (e.symm (Sum.inl i'))) i
          | Sum.inr j => em.symm (em fun j' ↦ (B⁻¹ *ᵥ en.symm u) (e.symm (Sum.inr j'))) j) =
          B⁻¹ *ᵥ en.symm u := by
        ext a
        cases h : e a with
        | inl i =>
          have ha : e.symm (Sum.inl i) = a := by rw [← h, e.symm_apply_apply]
          simp [ek.symm_apply_apply, ha]
        | inr j =>
          have ha : e.symm (Sum.inr j) = a := by rw [← h, e.symm_apply_apply]
          simp [em.symm_apply_apply, ha]
      rw [hw, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB), Matrix.one_mulVec,
        en.apply_symm_apply]
    right_inv := fun p ↦ by
      dsimp only
      rw [en.symm_apply_apply, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB), Matrix.one_mulVec]
      ext <;> simp [e.apply_symm_apply, ek.apply_symm_apply, em.apply_symm_apply]
    map_add' := fun u v ↦ by
      ext i
      · change (B⁻¹ *ᵥ en.symm (u + v)) (e.symm (Sum.inl i)) =
          (B⁻¹ *ᵥ en.symm u) (e.symm (Sum.inl i)) + (B⁻¹ *ᵥ en.symm v) (e.symm (Sum.inl i))
        simp [Matrix.mulVec_add]
      · change (B⁻¹ *ᵥ en.symm (u + v)) (e.symm (Sum.inr i)) =
          (B⁻¹ *ᵥ en.symm u) (e.symm (Sum.inr i)) + (B⁻¹ *ᵥ en.symm v) (e.symm (Sum.inr i))
        simp [Matrix.mulVec_add]
    map_smul' := fun c u ↦ by
      ext i
      · change (B⁻¹ *ᵥ en.symm (c • u)) (e.symm (Sum.inl i)) =
          c * (B⁻¹ *ᵥ en.symm u) (e.symm (Sum.inl i))
        simp [Matrix.mulVec_smul]
      · change (B⁻¹ *ᵥ en.symm (c • u)) (e.symm (Sum.inr i)) =
          c * (B⁻¹ *ᵥ en.symm u) (e.symm (Sum.inr i))
        simp [Matrix.mulVec_smul]
    continuous_toFun := by
      refine Continuous.prodMk ?_ ?_
      · refine ek.continuous.comp (continuous_pi fun i ↦ ?_)
        dsimp only [Matrix.mulVec, dotProduct]
        fun_prop
      · refine em.continuous.comp (continuous_pi fun j ↦ ?_)
        dsimp only [Matrix.mulVec, dotProduct]
        fun_prop
    continuous_invFun := by
      refine en.continuous.comp (continuous_pi fun a ↦ ?_)
      dsimp only [Matrix.mulVec, dotProduct]
      refine Finset.induction_on Finset.univ
        (by simp only [Finset.sum_empty]; exact continuous_const) fun b s hbs ih ↦ ?_
      simp_rw [Finset.sum_insert hbs]
      refine (continuous_const.mul ?_).add ih
      cases h : e b with
      | inl i =>
        exact ((continuous_apply i).comp ek.symm.continuous).comp continuous_fst
      | inr j =>
        exact ((continuous_apply j).comp em.symm.continuous).comp continuous_snd }

private lemma blockSplit_action_of_blockDiagonal {n k : ℕ}
    (e : Fin n ≃ Fin k ⊕ Fin (n - k)) {B : Matrix (Fin n) (Fin n) ℝ}
    {B₁ : Matrix (Fin k) (Fin k) ℝ} {B₂ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ}
    (hB_det : B.det ≠ 0) {M : Matrix (Fin n) (Fin n) ℝ}
    (hblock : B⁻¹ * M * B = (Matrix.fromBlocks B₁ 0 0 B₂).reindex e.symm e.symm)
    (u : EuclideanSpace ℝ (Fin n)) :
    blockSplitCLE e B hB_det (Matrix.toEuclideanCLM (𝕜 := ℝ) M u) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) B₁ (blockSplitCLE e B hB_det u).1,
        -(Matrix.toEuclideanCLM (𝕜 := ℝ) (-B₂) (blockSplitCLE e B hB_det u).2)) := by
  have hto : ∀ {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ)
      (v : EuclideanSpace ℝ (Fin m)) (j : Fin m),
      Matrix.toEuclideanCLM (𝕜 := ℝ) N v j = (N *ᵥ v.ofLp) j := fun {m} N v j ↦ by
    let bm := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    have h1 := LinearMap.toMatrix_mulVec_repr bm bm
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) N : _ →L[ℝ] _) : _ →ₗ[ℝ] _) v
    have h2 : LinearMap.toMatrix bm bm
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) N : _ →L[ℝ] _) : _ →ₗ[ℝ] _) = N := by
      simp [Matrix.toEuclideanCLM, bm]
    rw [h2] at h1
    exact congrFun h1 j
  let en : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  have hMu_vec : en.symm (Matrix.toEuclideanCLM (𝕜 := ℝ) M u) = M *ᵥ en.symm u := by
    ext a
    exact hto M u a
  have hBw : B⁻¹ *ᵥ en.symm (Matrix.toEuclideanCLM (𝕜 := ℝ) M u) =
      ((Matrix.fromBlocks B₁ 0 0 B₂).reindex e.symm e.symm) *ᵥ (B⁻¹ *ᵥ en.symm u) := by
    rw [hMu_vec, ← hblock, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc (B⁻¹ * M) B B⁻¹,
      Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB_det), Matrix.mul_one]
  ext i
  · change (B⁻¹ *ᵥ en.symm (Matrix.toEuclideanCLM (𝕜 := ℝ) M u)) (e.symm (Sum.inl i)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) B₁ (blockSplitCLE e B hB_det u).1 i
    rw [hto B₁ (blockSplitCLE e B hB_det u).1 i]
    have hrow := congrFun hBw (e.symm (Sum.inl i))
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Equiv.symm_symm] at hrow ⊢
    rw [hrow, ← e.symm.sum_comp, Fintype.sum_sum_type]
    simp [blockSplitCLE, en, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.mulVec, dotProduct]
  · change (B⁻¹ *ᵥ en.symm (Matrix.toEuclideanCLM (𝕜 := ℝ) M u)) (e.symm (Sum.inr i)) =
      -(Matrix.toEuclideanCLM (𝕜 := ℝ) (-B₂) (blockSplitCLE e B hB_det u).2 i)
    rw [hto (-B₂) (blockSplitCLE e B hB_det u).2 i]
    have hrow := congrFun hBw (e.symm (Sum.inr i))
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Equiv.symm_symm] at hrow ⊢
    rw [hrow, ← e.symm.sum_comp, Fintype.sum_sum_type]
    simp [blockSplitCLE, en, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]

private lemma chetaev_instability_of_unstable_block {n k : ℕ} (hnk_pos : 0 < n - k)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf1 : ContDiff ℝ 1 f) (hstab : IsLyapunovStable f x₀)
    (P : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)))
    {L₁ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    {L₂ : EuclideanSpace ℝ (Fin (n - k)) →L[ℝ] EuclideanSpace ℝ (Fin (n - k))}
    (hL₁ : L₁.IsHurwitzStable) (hL₂ : L₂.IsHurwitzStable)
    (hPA : ∀ u : EuclideanSpace ℝ (Fin n),
      P (fderiv ℝ f x₀ u) = (L₁ (P u).1, -L₂ (P u).2)) : False := by
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fderiv ℝ f x₀
  obtain ⟨c₁, c₂, hc₁, hc₂, hQ₂_bounds⟩ := hL₂.exists_lyapunovQuadratic_bounds
  obtain ⟨M₂, hM₂, hub₂⟩ := hL₂.exists_abs_lyapunovBilinForm_le
  obtain ⟨M₁, hM₁, hub₁⟩ := hL₁.exists_abs_lyapunovBilinForm_le
  let Q : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦
    L₂.lyapunovQuadratic (P u).2 - L₁.lyapunovQuadratic (P u).1
  let DQ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := fun u h ↦
    2 * L₂.lyapunovBilinForm (P u).2 (P h).2 - 2 * L₁.lyapunovBilinForm (P u).1 (P h).1
  have hQ_deriv : ∀ u : EuclideanSpace ℝ (Fin n),
      ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, HasFDerivAt Q L u ∧ ∀ h, L h = DQ u h := by
    intro u
    obtain ⟨L_2, hL_2, hL_2_eq⟩ := hL₂.exists_hasFDerivAt_lyapunovQuadratic (P u).2
    obtain ⟨L_1, hL_1, hL_1_eq⟩ := hL₁.exists_hasFDerivAt_lyapunovQuadratic (P u).1
    let P₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k))
        (EuclideanSpace ℝ (Fin (n - k)))).comp (P : _ →L[ℝ] _)
    let P₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - k)) :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k))
        (EuclideanSpace ℝ (Fin (n - k)))).comp (P : _ →L[ℝ] _)
    refine ⟨(L_2.comp P₂) - (L_1.comp P₁), ?_, fun h ↦ ?_⟩
    · exact (hL_2.comp u P₂.hasFDerivAt).sub (hL_1.comp u P₁.hasFDerivAt)
    · simp [DQ, hL_2_eq, hL_1_eq, P₁, P₂]
  have hDQ_A : ∀ u : EuclideanSpace ℝ (Fin n),
      DQ u (A u) = ‖(P u).1‖ ^ 2 + ‖(P u).2‖ ^ 2 := by
    intro u
    dsimp only [DQ]
    rw [hPA u]
    have h2_neg : L₂.lyapunovBilinForm (P u).2 (-L₂ (P u).2) =
        -L₂.lyapunovBilinForm (P u).2 (L₂ (P u).2) := by
      simpa using L₂.lyapunovBilinForm_smul_right (-1 : ℝ) (P u).2 (L₂ (P u).2)
    rw [h2_neg]
    linarith [hL₂.two_mul_lyapunovBilinForm_apply (P u).2,
      hL₁.two_mul_lyapunovBilinForm_apply (P u).1]
  let PCL : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) :=
    (P : EuclideanSpace ℝ (Fin n) →L[ℝ] _)
  let PCLinv : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) →L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    (P.symm : _ →L[ℝ] EuclideanSpace ℝ (Fin n))
  let CP : ℝ := ‖PCL‖ + 1
  let CPinv : ℝ := ‖PCLinv‖ + 1
  have hCP_le : ‖PCL‖ ≤ CP := by
    dsimp only [CP]
    linarith
  have hCPinv_le : ‖PCLinv‖ ≤ CPinv := by
    dsimp only [CPinv]
    linarith
  have hDQ_bound : ∀ u h : EuclideanSpace ℝ (Fin n),
      |DQ u h| ≤ 2 * (M₂ + M₁) * CP ^ 2 * ‖u‖ * ‖h‖ := by
    intro u h
    have hPu₁ : ‖(P u).1‖ ≤ CP * ‖u‖ :=
      (norm_fst_le (P u)).trans ((PCL.le_opNorm u).trans
        (mul_le_mul_of_nonneg_right hCP_le (norm_nonneg u)))
    have hPu₂ : ‖(P u).2‖ ≤ CP * ‖u‖ :=
      (norm_snd_le (P u)).trans ((PCL.le_opNorm u).trans
        (mul_le_mul_of_nonneg_right hCP_le (norm_nonneg u)))
    have hPh₁ : ‖(P h).1‖ ≤ CP * ‖h‖ :=
      (norm_fst_le (P h)).trans ((PCL.le_opNorm h).trans
        (mul_le_mul_of_nonneg_right hCP_le (norm_nonneg h)))
    have hPh₂ : ‖(P h).2‖ ≤ CP * ‖h‖ :=
      (norm_snd_le (P h)).trans ((PCL.le_opNorm h).trans
        (mul_le_mul_of_nonneg_right hCP_le (norm_nonneg h)))
    calc |DQ u h| ≤ |2 * L₂.lyapunovBilinForm (P u).2 (P h).2| +
          |2 * L₁.lyapunovBilinForm (P u).1 (P h).1| := abs_sub _ _
      _ = 2 * |L₂.lyapunovBilinForm (P u).2 (P h).2| +
          2 * |L₁.lyapunovBilinForm (P u).1 (P h).1| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * (M₂ * ‖(P u).2‖ * ‖(P h).2‖) + 2 * (M₁ * ‖(P u).1‖ * ‖(P h).1‖) := by
        gcongr
        · exact hub₂ _ _
        · exact hub₁ _ _
      _ ≤ 2 * (M₂ * (CP * ‖u‖) * (CP * ‖h‖)) +
          2 * (M₁ * (CP * ‖u‖) * (CP * ‖h‖)) := by gcongr
      _ = 2 * (M₂ + M₁) * CP ^ 2 * ‖u‖ * ‖h‖ := by ring
  have hu_norm_sq : ∀ u : EuclideanSpace ℝ (Fin n),
      ‖u‖ ^ 2 ≤ 4 * CPinv ^ 2 * (‖(P u).1‖ ^ 2 + ‖(P u).2‖ ^ 2) := by
    intro u
    have hu1 : ‖u‖ ≤ CPinv * ‖P u‖ := by
      have h1 : ‖PCLinv (P u)‖ ≤ CPinv * ‖P u‖ :=
        (PCLinv.le_opNorm (P u)).trans
          (mul_le_mul_of_nonneg_right hCPinv_le (norm_nonneg (P u)))
      simpa [PCLinv] using h1
    have hPu_norm : ‖P u‖ ≤ ‖(P u).1‖ + ‖(P u).2‖ := by
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))
    have hsq1 : (‖(P u).1‖ + ‖(P u).2‖) ^ 2 ≤ 2 * (‖(P u).1‖ ^ 2 + ‖(P u).2‖ ^ 2) := by
      nlinarith [sq_nonneg (‖(P u).1‖ - ‖(P u).2‖)]
    calc ‖u‖ ^ 2 ≤ (CPinv * (‖(P u).1‖ + ‖(P u).2‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg u) (hu1.trans (mul_le_mul_of_nonneg_left hPu_norm
            (by positivity))) 2
      _ = CPinv ^ 2 * (‖(P u).1‖ + ‖(P u).2‖) ^ 2 := by ring
      _ ≤ CPinv ^ 2 * (2 * (‖(P u).1‖ ^ 2 + ‖(P u).2‖ ^ 2)) := by gcongr
      _ ≤ 4 * CPinv ^ 2 * (‖(P u).1‖ ^ 2 + ‖(P u).2‖ ^ 2) := by nlinarith [sq_nonneg CPinv]
  let η : ℝ := 1 / (16 * (M₂ + M₁ + 1) * (CP ^ 2 + 1) * (CPinv ^ 2 + 1))
  have hη_pos : 0 < η := by positivity
  have hf0 : f x₀ = 0 := hstab.apply_eq_zero
  have hfderiv : HasFDerivAt f A x₀ :=
    ((hf1.differentiable one_ne_zero) x₀).hasFDerivAt
  obtain ⟨r, hr, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hfderiv.isLittleO hη_pos)
  obtain ⟨c₁', _, hc₁', _, hQ₁_bounds⟩ := hL₁.exists_lyapunovQuadratic_bounds
  have hDQ_f : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ < r →
      (1 / (2 * c₂)) * Q u ≤ DQ u (f (x₀ + u)) := by
    intro u hu
    have hdist : dist (x₀ + u) x₀ < r := by simpa [dist_eq_norm] using hu
    have hrem_u : ‖f (x₀ + u) - A u‖ ≤ η * ‖u‖ := by
      simpa [hf0, sub_zero] using hrem hdist
    have hlin_split : DQ u (f (x₀ + u)) =
        DQ u (A u) + DQ u (f (x₀ + u) - A u) := by
      dsimp only [DQ]
      conv_lhs => rw [show f (x₀ + u) = A u + (f (x₀ + u) - A u) by abel]
      rw [map_add, Prod.fst_add, Prod.snd_add,
        hL₂.lyapunovBilinForm_add_right, hL₁.lyapunovBilinForm_add_right]
      ring
    have herr : |DQ u (f (x₀ + u) - A u)| ≤ (1 / 2 : ℝ) * (‖(P u).1‖ ^ 2 + ‖(P u).2‖ ^ 2) := by
      calc |DQ u (f (x₀ + u) - A u)| ≤
            2 * (M₂ + M₁) * CP ^ 2 * ‖u‖ * ‖f (x₀ + u) - A u‖ := hDQ_bound u _
        _ ≤ 2 * (M₂ + M₁) * CP ^ 2 * ‖u‖ * (η * ‖u‖) := by gcongr
        _ = (2 * (M₂ + M₁) * CP ^ 2 * η) * ‖u‖ ^ 2 := by ring
        _ ≤ (2 * (M₂ + M₁) * CP ^ 2 * η) *
              (4 * CPinv ^ 2 * (‖(P u).1‖ ^ 2 + ‖(P u).2‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hu_norm_sq u) (by positivity)
        _ = (8 * (M₂ + M₁) * CP ^ 2 * CPinv ^ 2 * η) *
              (‖(P u).1‖ ^ 2 + ‖(P u).2‖ ^ 2) := by ring
        _ ≤ (1 / 2 : ℝ) * (‖(P u).1‖ ^ 2 + ‖(P u).2‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp only [η]
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          have hCP2 : 0 ≤ CP ^ 2 := sq_nonneg CP
          have hCPinv2 : 0 ≤ CPinv ^ 2 := sq_nonneg CPinv
          have hprod : 0 ≤ CP ^ 2 * CPinv ^ 2 := mul_nonneg hCP2 hCPinv2
          nlinarith
    have hQ_le : Q u ≤ c₂ * (‖(P u).1‖ ^ 2 + ‖(P u).2‖ ^ 2) := by
      have hQ₁_nn : 0 ≤ L₁.lyapunovQuadratic (P u).1 :=
        le_trans (mul_nonneg hc₁'.le (sq_nonneg _)) (hQ₁_bounds (P u).1).1
      have h1 : Q u ≤ L₂.lyapunovQuadratic (P u).2 := by
        dsimp only [Q]
        linarith
      have h2 := (hQ₂_bounds (P u).2).2
      nlinarith [sq_nonneg ‖(P u).1‖]
    have herr_lo : -(1 / 2 : ℝ) * (‖(P u).1‖ ^ 2 + ‖(P u).2‖ ^ 2) ≤
        DQ u (f (x₀ + u) - A u) := by
      linarith [(abs_le.mp herr).1]
    have hhalf : (1 / 2 : ℝ) * (‖(P u).1‖ ^ 2 + ‖(P u).2‖ ^ 2) ≤ DQ u (f (x₀ + u)) := by
      linarith [hlin_split, hDQ_A u, herr_lo]
    calc (1 / (2 * c₂)) * Q u ≤ (1 / (2 * c₂)) * (c₂ * (‖(P u).1‖ ^ 2 + ‖(P u).2‖ ^ 2)) := by
          gcongr
      _ = (1 / 2 : ℝ) * (‖(P u).1‖ ^ 2 + ‖(P u).2‖ ^ 2) := by field_simp [hc₂.ne']
      _ ≤ DQ u (f (x₀ + u)) := hhalf
  obtain ⟨δ, hδ_pos, hstab_eps⟩ := hstab.2 (r / 2) (half_pos hr)
  let v₂ : EuclideanSpace ℝ (Fin (n - k)) := EuclideanSpace.single ⟨0, hnk_pos⟩ 1
  have hv₂_norm : ‖v₂‖ = 1 := by simp [v₂]
  let s : ℝ := min (δ / (2 * CPinv)) (r / (4 * CPinv))
  have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
  let u₀ : EuclideanSpace ℝ (Fin n) := P.symm (0, s • v₂)
  have hu₀_le_CPs : ‖u₀‖ ≤ CPinv * s := by
    have h2 : ‖((0 : EuclideanSpace ℝ (Fin k)), s • v₂)‖ = s := by
      rw [Prod.norm_def, norm_zero, norm_smul, hv₂_norm, mul_one, Real.norm_of_nonneg hs_pos.le]
      exact max_eq_right hs_pos.le
    have h1 : ‖PCLinv (0, s • v₂)‖ ≤ CPinv * ‖((0 : EuclideanSpace ℝ (Fin k)), s • v₂)‖ :=
      (PCLinv.le_opNorm (0, s • v₂)).trans
        (mul_le_mul_of_nonneg_right hCPinv_le (norm_nonneg _))
    rw [h2] at h1
    exact h1
  have hCPinv_pos : 0 < CPinv := by
    dsimp only [CPinv]
    linarith [norm_nonneg PCLinv]
  have hu₀_norm : ‖u₀‖ < δ := by
    have h3 : CPinv * s ≤ δ / 2 := by
      calc CPinv * s ≤ CPinv * (δ / (2 * CPinv)) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hCPinv_pos.le
        _ = δ / 2 := by field_simp [hCPinv_pos.ne']
    linarith
  have hu₀_half_r : ‖u₀‖ < r / 2 := by
    have h3 : CPinv * s ≤ r / 4 := by
      calc CPinv * s ≤ CPinv * (r / (4 * CPinv)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hCPinv_pos.le
        _ = r / 4 := by field_simp [hCPinv_pos.ne']
    linarith
  have hQ₀_pos : 0 < Q u₀ := by
    have hP_u₀ : P u₀ = (0, s • v₂) := P.apply_symm_apply _
    dsimp only [Q]
    rw [hP_u₀]
    simp only [ContinuousLinearMap.lyapunovQuadratic_zero, sub_zero]
    have hlb := (hQ₂_bounds (s • v₂)).1
    rw [norm_smul, hv₂_norm, mul_one, Real.norm_of_nonneg hs_pos.le] at hlb
    have : 0 < c₁ * s ^ 2 := by positivity
    linarith
  let μ : ℝ := 1 / (2 * c₂)
  have hμ_pos : 0 < μ := by positivity
  let Bmax : ℝ := c₂ * CP ^ 2 * (r / 2) ^ 2 + 1
  have hBmax_pos : 0 < Bmax := by positivity
  let T : ℝ := (Real.log (Bmax / Q u₀) + 1) / μ + 1
  have hT_pos : 0 < T := by
    have hratio : 1 ≤ Bmax / Q u₀ := by
      rw [one_le_div hQ₀_pos]
      have hPu₀_norm : ‖(P u₀).2‖ ≤ CP * (r / 2) := by
        have h1 : ‖(P u₀).2‖ ≤ CP * ‖u₀‖ :=
          (norm_snd_le (P u₀)).trans ((PCL.le_opNorm u₀).trans
            (mul_le_mul_of_nonneg_right hCP_le (norm_nonneg u₀)))
        calc ‖(P u₀).2‖ ≤ CP * ‖u₀‖ := h1
          _ ≤ CP * (r / 2) := mul_le_mul_of_nonneg_left hu₀_half_r.le (by positivity)
      have hQ₀_le : Q u₀ ≤ c₂ * ‖(P u₀).2‖ ^ 2 := by
        have hQ₁_nn : 0 ≤ L₁.lyapunovQuadratic (P u₀).1 :=
          le_trans (mul_nonneg hc₁'.le (sq_nonneg _)) (hQ₁_bounds (P u₀).1).1
        dsimp only [Q]
        linarith [(hQ₂_bounds (P u₀).2).2]
      calc Q u₀ ≤ c₂ * ‖(P u₀).2‖ ^ 2 := hQ₀_le
        _ ≤ c₂ * (CP * (r / 2)) ^ 2 := by gcongr
        _ ≤ Bmax := by dsimp only [Bmax]; nlinarith [sq_nonneg CP]
    have hlog : 0 ≤ Real.log (Bmax / Q u₀) := Real.log_nonneg hratio
    positivity
  let bump : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    { rIn := r
      rOut := 2 * r
      rIn_pos := hr
      rIn_lt_rOut := by linarith }
  let fcut : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ bump (x - x₀) • f x
  have hfcut_cd : ContDiff ℝ 1 fcut :=
    ((bump.contDiff (n := 1)).comp
      (contDiff_id.sub contDiff_const)).smul hf1
  have hfcut_lip : ∀ x : EuclideanSpace ℝ (Fin n), ∃ R > 0, ∃ L : ℝ≥0,
      LipschitzOnWith L fcut (Metric.ball x R) := by
    intro x
    obtain ⟨C, hC⟩ :=
      (isCompact_closedBall x 1).exists_bound_of_continuousOn
        (hfcut_cd.continuous_fderiv one_ne_zero).continuousOn
    let L : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
    refine ⟨1, zero_lt_one, L, (Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y _ ↦ (hfcut_cd.differentiable one_ne_zero).differentiableAt)
      (fun y hy ↦ by
        have hle : ‖fderiv ℝ fcut y‖ ≤ (L : ℝ) := (hC y hy).trans (le_max_left C 0)
        exact_mod_cast hle)
      (convex_closedBall x 1)).mono Metric.ball_subset_closedBall⟩
  have hfcut_bdd : ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ x : EuclideanSpace ℝ (Fin n), ‖fcut x‖ ≤ Mf := by
    have hcomp : IsCompact (Metric.closedBall x₀ (2 * r)) :=
      isCompact_closedBall x₀ (2 * r)
    obtain ⟨Mf, hMf⟩ := (hcomp.image (hfcut_cd.continuous)).isBounded.subset_closedBall
      (0 : EuclideanSpace ℝ (Fin n))
    refine ⟨max Mf 1, le_trans zero_le_one (le_max_right _ _), fun x ↦ ?_⟩
    by_cases hx : x ∈ Metric.closedBall x₀ (2 * r)
    · have hx' := hMf (mem_image_of_mem fcut hx)
      rw [Metric.mem_closedBall, dist_zero_right] at hx'
      exact hx'.trans (le_max_left _ _)
    · have hsupp : x - x₀ ∉ Function.support bump := by
        rw [bump.support_eq, Metric.mem_ball, dist_zero_right]
        rw [Metric.mem_closedBall, dist_eq_norm] at hx
        linarith
      have hb0 : bump (x - x₀) = 0 := Function.notMem_support.mp hsupp
      simp [fcut, hb0]
  let γ : ℝ → EuclideanSpace ℝ (Fin n) :=
    boundedLipschitzFlow fcut hfcut_lip hfcut_bdd (x₀ + u₀)
  have hγ_cont : Continuous γ :=
    (continuous_boundedLipschitzFlow fcut hfcut_lip hfcut_bdd).comp
      (continuous_const.prodMk continuous_id)
  have hγ0 : γ 0 = x₀ + u₀ :=
    boundedLipschitzFlow_zero fcut hfcut_lip hfcut_bdd (x₀ + u₀)
  have hγ_stay : ∀ t ∈ Icc (0 : ℝ) T, ‖γ t - x₀‖ < r / 2 := by
    by_contra hnot_stay
    push Not at hnot_stay
    let S : Set ℝ := {t ∈ Icc (0 : ℝ) T | r / 2 ≤ ‖γ t - x₀‖}
    have hS_ne : S.Nonempty := hnot_stay
    have hS_comp : IsCompact S :=
      isCompact_Icc.inter_right (isClosed_le continuous_const
        (hγ_cont.sub continuous_const).norm)
    let tstar := sInf S
    have htstar_mem : tstar ∈ S := hS_comp.sInf_mem hS_ne
    have htstar_pos : 0 < tstar := by
      refine lt_of_le_of_ne htstar_mem.1.1 fun h0 ↦ ?_
      have hdist0 : ‖γ 0 - x₀‖ < r / 2 := by
        rw [hγ0, add_sub_cancel_left]
        exact hu₀_half_r
      have ht0 : γ tstar = γ 0 := by rw [← h0]
      have hge := htstar_mem.2
      rw [ht0] at hge
      linarith
    have hγ_lt_on : ∀ t ∈ Ico (0 : ℝ) tstar, ‖γ t - x₀‖ < r / 2 := by
      intro t ht
      by_contra hge
      push Not at hge
      have ht_in : t ∈ S := ⟨⟨ht.1, ht.2.le.trans htstar_mem.1.2⟩, hge⟩
      have hle_sInf : tstar ≤ t := csInf_le hS_comp.bddBelow ht_in
      linarith [ht.2]
    have hγ_le_on : ∀ t ∈ Icc (0 : ℝ) tstar, ‖γ t - x₀‖ ≤ r / 2 := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · let seq : ℕ → ℝ := fun m ↦ tstar - min (tstar / 2) (1 / ((m : ℝ) + 1))
        have hseq_mem : ∀ m : ℕ, seq m ∈ Ico (0 : ℝ) tstar := by
          intro m
          have hm_pos : 0 < min (tstar / 2) (1 / ((m : ℝ) + 1)) :=
            lt_min (half_pos htstar_pos) (by positivity)
          refine ⟨?_, by linarith⟩
          have hle_half : min (tstar / 2) (1 / ((m : ℝ) + 1)) ≤ tstar / 2 := min_le_left _ _
          dsimp only [seq]
          linarith
        have hseq_tend : Tendsto seq atTop (𝓝 tstar) := by
          have hmin_tend : Tendsto (fun m : ℕ ↦ min (tstar / 2) (1 / ((m : ℝ) + 1)))
              atTop (𝓝 0) := by
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              tendsto_one_div_add_atTop_nhds_zero_nat
              (fun m ↦ (lt_min (half_pos htstar_pos) (by positivity)).le)
              (fun m ↦ min_le_right _ _)
          simpa [seq] using tendsto_const_nhds.sub hmin_tend
        exact le_of_tendsto'
          ((hγ_cont.sub continuous_const).norm.continuousAt.tendsto.comp hseq_tend)
          (fun m ↦ (hγ_lt_on (seq m) (hseq_mem m)).le)
      · exact (hγ_lt_on t ⟨ht.1, hlt⟩).le
    have hγ_loc : IsLocalForwardODESol f univ (γ 0) tstar γ := by
      refine ⟨htstar_pos.le, rfl, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
      have hb1 : bump (γ t - x₀) = 1 := by
        refine bump.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith [hγ_le_on t ht]
      have hfeq : fcut (γ t) = f (γ t) := by simp [fcut, hb1]
      have hd := (hasDerivAt_boundedLipschitzFlow fcut hfcut_lip hfcut_bdd
        (x₀ + u₀) t).hasDerivWithinAt (s := Icc 0 tstar)
      rwa [hfeq] at hd
    have hγ0_dist : dist (γ 0) x₀ < δ := by
      rw [hγ0, dist_eq_norm, add_sub_cancel_left]
      exact hu₀_norm
    have hlt_eps := hstab_eps tstar htstar_pos.le γ hγ_loc hγ0_dist tstar
      ⟨htstar_pos.le, le_rfl⟩
    linarith [htstar_mem.2, hlt_eps]
  let q : ℝ → ℝ := fun t ↦ Q (γ t - x₀)
  have hq_deriv : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt q (DQ (γ t - x₀) (f (γ t))) t := by
    intro t ht
    have hb1 : bump (γ t - x₀) = 1 := by
      refine bump.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [hγ_stay t ht]
    have hd_γ : HasDerivAt (fun s : ℝ ↦ γ s - x₀) (f (γ t)) t := by
      have hd1 := hasDerivAt_boundedLipschitzFlow fcut hfcut_lip hfcut_bdd (x₀ + u₀) t
      have hfeq : fcut (γ t) = f (γ t) := by
        dsimp only [fcut]
        rw [hb1, one_smul]
      change HasDerivAt γ (fcut (γ t)) t at hd1
      rw [hfeq] at hd1
      exact hd1.sub_const x₀
    obtain ⟨L, hL, hL_eq⟩ := hQ_deriv (γ t - x₀)
    exact (hL.comp_hasDerivAt t hd_γ).congr_deriv (hL_eq _)
  let g : ℝ → ℝ := fun t ↦ -Real.exp (-μ * t) * q t
  have hg_anti : AntitoneOn g (Icc (0 : ℝ) T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (f' := fun t ↦ -Real.exp (-μ * t) * (DQ (γ t - x₀) (f (γ t)) - μ * q t))
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have hQ_cont : Continuous Q :=
        continuous_iff_continuousAt.mpr fun u ↦ by
          obtain ⟨L, hL, _⟩ := hQ_deriv u
          exact hL.continuousAt
      have hq_cont : Continuous q := hQ_cont.comp (hγ_cont.sub continuous_const)
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.mul
        hq_cont).continuousWithinAt
    · rw [interior_Icc] at ht
      have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
      have he : HasDerivAt (fun s : ℝ ↦ -Real.exp (-μ * s))
          (μ * Real.exp (-μ * t)) t := by
        have h1 := ((Real.hasDerivAt_exp (-μ * t)).comp t
          ((hasDerivAt_id t).const_mul (-μ))).neg
        refine h1.congr_deriv ?_
        simp only [mul_one]
        ring
      exact ((he.mul (hq_deriv t ht')).congr_deriv (by ring)).hasDerivWithinAt
    · rw [interior_Icc] at ht
      have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
      have hpos_ge : μ * q t ≤ DQ (γ t - x₀) (f (γ t)) := by
        have hlt_r : ‖γ t - x₀‖ < r := by linarith [hγ_stay t ht']
        have h1 := hDQ_f (γ t - x₀) hlt_r
        simpa [q, μ] using h1
      have hexp_pos : 0 ≤ Real.exp (-μ * t) := (Real.exp_pos _).le
      have hprod_nn : 0 ≤ Real.exp (-μ * t) * (DQ (γ t - x₀) (f (γ t)) - μ * q t) :=
        mul_nonneg hexp_pos (sub_nonneg.mpr hpos_ge)
      linarith
  have hT_mem : T ∈ Icc (0 : ℝ) T := ⟨hT_pos.le, le_rfl⟩
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT_pos.le⟩
  have hg_le : g T ≤ g 0 := hg_anti h0_mem hT_mem hT_pos.le
  have hqT_lb : Q u₀ * Real.exp (μ * T) ≤ q T := by
    have h1 : -Real.exp (-μ * T) * q T ≤ -q 0 := by
      have h0 : g 0 = -q 0 := by
        dsimp only [g]
        simp
      have hT : g T = -Real.exp (-μ * T) * q T := rfl
      linarith [hg_le]
    have hq0_eq : q 0 = Q u₀ := by
      dsimp only [q]
      rw [hγ0, add_sub_cancel_left]
    rw [hq0_eq] at h1
    have h2 : Q u₀ ≤ Real.exp (-μ * T) * q T := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (μ * T)).le
    have hexp_mul : Real.exp (μ * T) * Real.exp (-μ * T) = 1 := by
      rw [← Real.exp_add]
      have hzero : μ * T + -μ * T = 0 := by ring
      rw [hzero, Real.exp_zero]
    calc Q u₀ * Real.exp (μ * T) = Real.exp (μ * T) * Q u₀ := mul_comm _ _
      _ ≤ Real.exp (μ * T) * (Real.exp (-μ * T) * q T) := h3
      _ = (Real.exp (μ * T) * Real.exp (-μ * T)) * q T := (mul_assoc _ _ _).symm
      _ = q T := by rw [hexp_mul, one_mul]
  have hqT_gt_Bmax : Bmax < q T := by
    have hexp_eq : Real.exp (μ * T) = (Bmax / Q u₀) * Real.exp (1 + μ) := by
      have hμT : μ * T = Real.log (Bmax / Q u₀) + (1 + μ) := by
        dsimp only [T]
        field_simp [hμ_pos.ne']
        ring
      rw [hμT, Real.exp_add, Real.exp_log (div_pos hBmax_pos hQ₀_pos)]
    have hexp_gt_one : 1 < Real.exp (1 + μ) :=
      Real.one_lt_exp_iff.mpr (by linarith)
    have hprod : Bmax < Q u₀ * Real.exp (μ * T) := by
      rw [hexp_eq, ← mul_assoc, mul_div_cancel₀ _ hQ₀_pos.ne']
      nlinarith
    linarith
  have hqT_lt_Bmax : q T < Bmax := by
    have hPT_norm : ‖(P (γ T - x₀)).2‖ ≤ CP * (r / 2) := by
      have h1 : ‖(P (γ T - x₀)).2‖ ≤ CP * ‖γ T - x₀‖ :=
        (norm_snd_le _).trans ((PCL.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hCP_le (norm_nonneg _)))
      calc ‖(P (γ T - x₀)).2‖ ≤ CP * ‖γ T - x₀‖ := h1
        _ ≤ CP * (r / 2) := mul_le_mul_of_nonneg_left (hγ_stay T hT_mem).le (by positivity)
    have hqT_le : q T ≤ c₂ * ‖(P (γ T - x₀)).2‖ ^ 2 := by
      dsimp only [q, Q]
      have hQ₁_nn : 0 ≤ L₁.lyapunovQuadratic (P (γ T - x₀)).1 :=
        le_trans (mul_nonneg hc₁'.le (sq_nonneg _)) (hQ₁_bounds (P (γ T - x₀)).1).1
      linarith [(hQ₂_bounds (P (γ T - x₀)).2).2, hQ₁_nn]
    calc q T ≤ c₂ * ‖(P (γ T - x₀)).2‖ ^ 2 := hqT_le
      _ ≤ c₂ * (CP * (r / 2)) ^ 2 := by gcongr
      _ < Bmax := by
        dsimp only [Bmax]
        have heq : c₂ * (CP * (r / 2)) ^ 2 = c₂ * CP ^ 2 * (r / 2) ^ 2 := by ring
        linarith
  linarith

/-- **Hyperbolic Lyapunov-Stable Equilibria Are Hurwitz Stable**: if
`f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` is `C¹`, `x₀` is Lyapunov stable under
`f`, and `fderiv ℝ f x₀` is spectrally hyperbolic, then `fderiv ℝ f x₀` is Hurwitz stable. -/
theorem isHurwitzStable_fderiv_of_isLyapunovStable {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf1 : ContDiff ℝ 1 f) (hstab : IsLyapunovStable f x₀)
    (hhyp : (fderiv ℝ f x₀).IsSpectrallyHyperbolic) :
    (fderiv ℝ f x₀).IsHurwitzStable := by
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fderiv ℝ f x₀
  let b₀ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix b₀ b₀ (A : _ →ₗ[ℝ] _)
  have hAM : Matrix.toEuclideanCLM (𝕜 := ℝ) M = A := by
    ext u i
    have h1 := LinearMap.toMatrix_mulVec_repr b₀ b₀ (A : _ →ₗ[ℝ] _) u
    simp [M, b₀, Matrix.toEuclideanCLM]
  have hM_hyp : M.IsSpectrallyHyperbolic := by
    rw [← Matrix.isSpectrallyHyperbolic_toEuclideanCLM_iff, hAM]
    exact hhyp
  obtain ⟨k, e, B, B₁, B₂, hk_le, hB_det, hblock, hB₁, hB₂⟩ :=
    hM_hyp.exists_blockDiagonal_similarity
  change A.IsHurwitzStable
  rw [← hAM, Matrix.isHurwitzStable_toEuclideanCLM_iff, ← Matrix.isHurwitzStable_conj_iff hB_det,
    hblock, Matrix.isHurwitzStable_iff]
  intro z hz
  rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂, map_mul, mul_eq_zero] at hz
  rcases hz with hz₁ | hz₂
  · exact (Matrix.isHurwitzStable_iff.mp hB₁) z hz₁
  · rcases Nat.eq_zero_or_pos (n - k) with hnk0 | hnk_pos
    · exfalso
      have hchar0 : B₂.charpoly = 1 := by
        have hemp : IsEmpty (Fin (n - k)) := by
          rw [hnk0]
          exact Fin.isEmpty
        simp [Matrix.charpoly, Matrix.charmatrix]
      rw [hchar0, map_one] at hz₂
      exact one_ne_zero hz₂
    · exact False.elim (chetaev_instability_of_unstable_block hnk_pos hf1 hstab
        (blockSplitCLE e B hB_det)
        ((Matrix.isHurwitzStable_toEuclideanCLM_iff B₁).mpr hB₁)
        ((Matrix.isHurwitzStable_toEuclideanCLM_iff (-B₂)).mpr hB₂)
        fun u ↦ by
          have h1 := blockSplit_action_of_blockDiagonal e hB_det hblock u
          rwa [hAM] at h1)

end HyperbolicHurwitz

/-! ### 2. Local Quadratic Lyapunov Functions at Hurwitz-Stable Equilibria -/

section LocalQuadratic

/-- **Local Quadratic Lyapunov Function at a Hurwitz-Stable Equilibrium**: if
`f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` is `C¹`, `f x₀ = 0`, and `fderiv ℝ f x₀`
is Hurwitz stable, then `V_q(x) = (fderiv ℝ f x₀).lyapunovQuadratic (x - x₀)` is `C^∞`, vanishes
uniquely at `x₀`, has positive-definite Hessian at `x₀`, and satisfies `⟪gradient V_q x, f x⟫_ℝ < 0`
on `Metric.ball x₀ r₀ \ {x₀}` for some `r₀ > 0`. -/
theorem exists_local_quadratic_lyapunov_of_isHurwitzStable {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf1 : ContDiff ℝ 1 f) (hf0 : f x₀ = 0)
    (hA : (fderiv ℝ f x₀).IsHurwitzStable) :
    ∃ (V_q : EuclideanSpace ℝ (Fin n) → ℝ) (r₀ : ℝ),
      0 < r₀ ∧
      ContDiff ℝ ∞ V_q ∧
      V_q x₀ = 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin n), x ≠ x₀ → 0 < V_q x) ∧
      (∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V_q) x₀ u u) ∧
      (∀ x ∈ Metric.ball x₀ r₀, x ≠ x₀ → ⟪gradient V_q x, f x⟫_ℝ < 0) := by
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fderiv ℝ f x₀
  let V_q : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ A.lyapunovQuadratic (x - x₀)
  obtain ⟨c₁, c₂, hc₁, hc₂, hbounds⟩ := hA.exists_lyapunovQuadratic_bounds
  obtain ⟨M₂, hM₂, hub⟩ := hA.exists_abs_lyapunovBilinForm_le
  have hVq_cd : ContDiff ℝ ∞ V_q :=
    (contDiff_lyapunovQuadratic hA).comp (contDiff_id.sub contDiff_const)
  have hVq_0 : V_q x₀ = 0 := by simp [V_q]
  have hVq_pos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ x₀ → 0 < V_q x := by
    intro x hx
    have h1 := (hbounds (x - x₀)).1
    have hnorm : 0 < ‖x - x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
    have : 0 < c₁ * ‖x - x₀‖ ^ 2 := by positivity
    linarith
  have hVq_hess : ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V_q) x₀ u u := by
    intro u hu
    let Bilin := hurwitzLyapunovCLB hA
    have hfd_eq : fderiv ℝ V_q = fun x : EuclideanSpace ℝ (Fin n) ↦ (2 : ℝ) • Bilin (x - x₀) := by
      ext x v
      obtain ⟨L, hL, hL_eq⟩ := hA.exists_hasFDerivAt_lyapunovQuadratic (x - x₀)
      have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - x₀)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
        (hasFDerivAt_id x).sub_const x₀
      have hcomp : HasFDerivAt V_q L x := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hL.comp x hsub
      rw [hcomp.fderiv, hL_eq]
      rfl
    have hfd2 : HasFDerivAt (fderiv ℝ V_q)
        ((2 : ℝ) • (Bilin.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) x₀ := by
      rw [hfd_eq]
      exact (Bilin.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const x₀)).const_smul (2 : ℝ)
    rw [hfd2.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    have hlb : c₁ * ‖u‖ ^ 2 ≤ A.lyapunovBilinForm u u := (hbounds u).1
    have hnorm : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    change 0 < 2 * A.lyapunovBilinForm u u
    nlinarith
  have hfderiv : HasFDerivAt f A x₀ :=
    ((hf1.differentiable (by norm_num)) x₀).hasFDerivAt
  let η : ℝ := 1 / (4 * (M₂ + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨r₀, hr₀, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hfderiv.isLittleO hη_pos)
  refine ⟨V_q, r₀, hr₀, hVq_cd, hVq_0, hVq_pos, hVq_hess, fun x hx hx_ne ↦ ?_⟩
  rw [inner_gradient_left]
  obtain ⟨L, hL, hL_eq⟩ := hA.exists_hasFDerivAt_lyapunovQuadratic (x - x₀)
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - x₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_id x).sub_const x₀
  have hcomp : HasFDerivAt V_q L x := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hL.comp x hsub
  rw [hcomp.fderiv, hL_eq]
  have hrem_x : ‖f x - A (x - x₀)‖ ≤ η * ‖x - x₀‖ := by
    simpa [hf0, sub_zero] using hrem hx
  have hsplit : 2 * A.lyapunovBilinForm (x - x₀) (f x) =
      -(‖x - x₀‖ ^ 2) + 2 * A.lyapunovBilinForm (x - x₀) (f x - A (x - x₀)) := by
    conv_lhs => rw [show f x = A (x - x₀) + (f x - A (x - x₀)) by abel]
    rw [hA.lyapunovBilinForm_add_right, mul_add, hA.two_mul_lyapunovBilinForm_apply]
  have herr : 2 * A.lyapunovBilinForm (x - x₀) (f x - A (x - x₀)) ≤ (1 / 2 : ℝ) * ‖x - x₀‖ ^ 2 := by
    have h1 : A.lyapunovBilinForm (x - x₀) (f x - A (x - x₀)) ≤
        M₂ * ‖x - x₀‖ * ‖f x - A (x - x₀)‖ := (le_abs_self _).trans (hub _ _)
    calc 2 * A.lyapunovBilinForm (x - x₀) (f x - A (x - x₀))
        ≤ 2 * (M₂ * ‖x - x₀‖ * ‖f x - A (x - x₀)‖) := by linarith
      _ ≤ 2 * (M₂ * ‖x - x₀‖ * (η * ‖x - x₀‖)) := by gcongr
      _ = (2 * M₂ * η) * ‖x - x₀‖ ^ 2 := by ring
      _ ≤ (1 / 2 : ℝ) * ‖x - x₀‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        dsimp only [η]
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  have hnorm : 0 < ‖x - x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne))
  linarith

end LocalQuadratic

/-! ### 3. Global Morse Lyapunov Gluing on Sublevel Annuli -/

section MorseGluing

private noncomputable def unitIntervalBump : ContDiffBump (1 / 2 : ℝ) where
  rIn := 1 / 8
  rOut := 3 / 8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma unitIntervalBump_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    (unitIntervalBump : ℝ → ℝ) t = 0 := by
  refine Function.notMem_support.mp ?_
  rw [unitIntervalBump.support_eq, Metric.mem_ball, Real.dist_eq]
  intro h
  have := (abs_lt.mp h).1
  linarith [show unitIntervalBump.rOut = 3 / 8 from rfl]

private lemma unitIntervalBump_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    (unitIntervalBump : ℝ → ℝ) t = 0 := by
  refine Function.notMem_support.mp ?_
  rw [unitIntervalBump.support_eq, Metric.mem_ball, Real.dist_eq]
  intro h
  have := (abs_lt.mp h).2
  linarith [show unitIntervalBump.rOut = 3 / 8 from rfl]

private noncomputable def unitIntervalIntegralTotal : ℝ :=
  ∫ t in (0 : ℝ)..1, (unitIntervalBump : ℝ → ℝ) t

private lemma unitIntervalIntegralTotal_pos : 0 < unitIntervalIntegralTotal := by
  dsimp only [unitIntervalIntegralTotal]
  refine intervalIntegral.integral_pos zero_lt_one unitIntervalBump.continuous.continuousOn
    (fun t _ ↦ unitIntervalBump.nonneg) ⟨1 / 2, by norm_num, ?_⟩
  have hr : unitIntervalBump.rIn = 1 / 8 := rfl
  have h1 : (unitIntervalBump : ℝ → ℝ) (1 / 2 : ℝ) = 1 :=
    unitIntervalBump.one_of_mem_closedBall (Metric.mem_closedBall_self (by linarith))
  linarith

private noncomputable def monotoneSmoothStep (s : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..s, (unitIntervalBump : ℝ → ℝ) t) / unitIntervalIntegralTotal

private lemma contDiff_monotoneSmoothStep : ContDiff ℝ ∞ monotoneSmoothStep := by
  have hint : ContDiff ℝ ∞ (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, (unitIntervalBump : ℝ → ℝ) t) := by
    have heq : (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, (unitIntervalBump : ℝ → ℝ) t) =
        fun s : ℝ ↦ ∫ u in (0 : ℝ)..1, s * (unitIntervalBump : ℝ → ℝ) (s * u) := by
      ext s
      rcases eq_or_ne s 0 with rfl | hs
      · simp
      · rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_mul_left (fun t ↦ (unitIntervalBump : ℝ → ℝ) t) hs,
          mul_zero, mul_one, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
    rw [heq]
    have hF : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ q.1 * (unitIntervalBump : ℝ → ℝ) (q.1 * q.2)) :=
      contDiff_fst.mul (unitIntervalBump.contDiff.comp (contDiff_fst.mul contDiff_snd))
    exact hF.parametric_intervalIntegral (μ := MeasureTheory.volume) (a := 0) (b := 1)
  exact hint.div_const unitIntervalIntegralTotal

private lemma hasDerivAt_monotoneSmoothStep (s : ℝ) :
    HasDerivAt monotoneSmoothStep
      ((unitIntervalBump : ℝ → ℝ) s / unitIntervalIntegralTotal) s := by
  have hd := intervalIntegral.integral_hasDerivAt_right
    (unitIntervalBump.continuous.intervalIntegrable 0 s)
    (unitIntervalBump.continuous.stronglyMeasurableAtFilter _ _)
    unitIntervalBump.continuous.continuousAt
  exact hd.div_const unitIntervalIntegralTotal

private lemma deriv_monotoneSmoothStep_nonneg (s : ℝ) : 0 ≤ deriv monotoneSmoothStep s := by
  rw [(hasDerivAt_monotoneSmoothStep s).deriv]
  exact div_nonneg unitIntervalBump.nonneg unitIntervalIntegralTotal_pos.le

private lemma monotoneSmoothStep_of_nonpos {s : ℝ} (hs : s ≤ 0) : monotoneSmoothStep s = 0 := by
  dsimp only [monotoneSmoothStep]
  have hint : (∫ t in (0 : ℝ)..s, (unitIntervalBump : ℝ → ℝ) t) = 0 := by
    rw [intervalIntegral.integral_of_ge hs]
    have hzero : EqOn (unitIntervalBump : ℝ → ℝ) 0 (Ioc s 0) := fun t ht ↦
      unitIntervalBump_eq_zero_of_nonpos ht.2
    rw [setIntegral_congr_fun measurableSet_Ioc hzero]
    simp
  rw [hint, zero_div]

private lemma monotoneSmoothStep_of_one_le {s : ℝ} (hs : 1 ≤ s) : monotoneSmoothStep s = 1 := by
  dsimp only [monotoneSmoothStep]
  have hsplit : (∫ t in (0 : ℝ)..s, (unitIntervalBump : ℝ → ℝ) t) =
      (∫ t in (0 : ℝ)..1, (unitIntervalBump : ℝ → ℝ) t) +
        ∫ t in (1 : ℝ)..s, (unitIntervalBump : ℝ → ℝ) t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (unitIntervalBump.continuous.intervalIntegrable 0 1)
      (unitIntervalBump.continuous.intervalIntegrable 1 s)).symm
  have hint2 : (∫ t in (1 : ℝ)..s, (unitIntervalBump : ℝ → ℝ) t) = 0 := by
    rw [intervalIntegral.integral_of_le hs]
    have hzero : EqOn (unitIntervalBump : ℝ → ℝ) 0 (Ioc 1 s) := fun t ht ↦
      unitIntervalBump_eq_zero_of_one_le ht.1.le
    rw [setIntegral_congr_fun measurableSet_Ioc hzero]
    simp
  rw [hsplit, hint2, add_zero]
  exact div_self unitIntervalIntegralTotal_pos.ne'

private lemma monotoneSmoothStep_mem_Icc (s : ℝ) : monotoneSmoothStep s ∈ Icc (0 : ℝ) 1 := by
  rcases le_or_gt s 0 with hs0 | hs0
  · simp [monotoneSmoothStep_of_nonpos hs0]
  · rcases le_or_gt 1 s with hs1 | hs1
    · simp [monotoneSmoothStep_of_one_le hs1]
    · have hmono : Monotone monotoneSmoothStep :=
        monotone_of_deriv_nonneg (contDiff_monotoneSmoothStep.differentiable (by simp))
          deriv_monotoneSmoothStep_nonneg
      exact ⟨(monotoneSmoothStep_of_nonpos le_rfl) ▸ hmono hs0.le,
        (monotoneSmoothStep_of_one_le le_rfl) ▸ hmono hs1.le⟩

/-- **Global Morse Lyapunov Function from Smooth Lyapunov Function and Hyperbolicity**: if
`f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` is `C¹`, `x₀` is Lyapunov stable under
`f` with spectrally hyperbolic linearization `fderiv ℝ f x₀`, and `V_inf` is a smooth Lyapunov
function for `f` at `x₀`, then there exists a global `C^∞` Morse Lyapunov function `V_M` for `f`
at `x₀`. -/
theorem exists_isMorseLyapunovFor_of_isSmoothLyapunovFor {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf1 : ContDiff ℝ 1 f) (hstab : IsLyapunovStable f x₀)
    (hhyp : (fderiv ℝ f x₀).IsSpectrallyHyperbolic)
    {V_inf : EuclideanSpace ℝ (Fin n) → ℝ} (hV_inf : IsSmoothLyapunovFor f x₀ V_inf) :
    ∃ V_M : EuclideanSpace ℝ (Fin n) → ℝ, IsMorseLyapunovFor f x₀ V_M := by
  have hA : (fderiv ℝ f x₀).IsHurwitzStable :=
    isHurwitzStable_fderiv_of_isLyapunovStable hf1 hstab hhyp
  obtain ⟨V_q, r₀, hr₀, hVq_cd, hVq_0, hVq_pos, hVq_hess, hVq_dec⟩ :=
    exists_local_quadratic_lyapunov_of_isHurwitzStable hf1 hstab.apply_eq_zero hA
  have hVinf_cont : Continuous V_inf := hV_inf.contDiff.continuous
  let K₁ : Set (EuclideanSpace ℝ (Fin n)) := {x | V_inf x ≤ 1}
  have hK₁ : IsCompact K₁ := hV_inf.isCompact_sublevel zero_le_one
  let A_out : Set (EuclideanSpace ℝ (Fin n)) := K₁ \ Metric.ball x₀ r₀
  have hA_out_comp : IsCompact A_out := hK₁.diff Metric.isOpen_ball
  have hc_ex : ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin n),
      V_inf x ≤ c → x ∈ Metric.ball x₀ r₀ := by
    rcases A_out.eq_empty_or_nonempty with hemp | hne
    · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
      by_contra hball
      have hmem : x ∈ A_out := ⟨hx, hball⟩
      rw [hemp] at hmem
      exact hmem
    · obtain ⟨z_min, hz_mem, hz_min⟩ := hA_out_comp.exists_isMinOn hne hVinf_cont.continuousOn
      have hz_ne : z_min ≠ x₀ := by
        intro h
        subst h
        exact hz_mem.2 (Metric.mem_ball_self hr₀)
      have hm_pos : 0 < V_inf z_min := hV_inf.pos_of_ne hz_ne
      refine ⟨min 1 (V_inf z_min / 2), lt_min zero_lt_one (half_pos hm_pos), fun x hx ↦ ?_⟩
      by_contra hball
      have hx_in : x ∈ A_out := ⟨hx.trans (min_le_left _ _), hball⟩
      have hle_min : V_inf z_min ≤ V_inf x := hz_min hx_in
      linarith [hx.trans (min_le_right _ _)]
  obtain ⟨c, hc_pos, hc_ball⟩ := hc_ex
  let Kc : Set (EuclideanSpace ℝ (Fin n)) := {x | V_inf x ≤ c}
  have hKc : IsCompact Kc := hV_inf.isCompact_sublevel hc_pos.le
  obtain ⟨Mq, hMq⟩ := (hKc.image hVq_cd.continuous).isBounded.subset_closedBall (0 : ℝ)
  have hMq_nonneg : 0 ≤ Mq := by
    have h0_mem : V_q x₀ ∈ V_q '' Kc := ⟨x₀, by simp [Kc, hV_inf.apply_zero, hc_pos.le], rfl⟩
    have h1 := hMq h0_mem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, hVq_0, abs_zero] at h1
    exact h1
  let ε : ℝ := (c / 2) / (Mq + 1)
  have hε_pos : 0 < ε := by positivity
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (V_inf x - c / 2) / (c / 2)
  let β : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ monotoneSmoothStep (ψ x)
  let V_M : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (1 - β x) * (ε * V_q x) + β x * V_inf x
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    (hV_inf.contDiff.sub contDiff_const).div_const (c / 2)
  have hβ_cd : ContDiff ℝ ∞ β := contDiff_monotoneSmoothStep.comp hψ_cd
  have hVM_cd : ContDiff ℝ ∞ V_M :=
    ((contDiff_const.sub hβ_cd).mul (contDiff_const.mul hVq_cd)).add (hβ_cd.mul hV_inf.contDiff)
  have hVM_0 : V_M x₀ = 0 := by
    simp [V_M, hVq_0, hV_inf.apply_zero]
  have hVM_pos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ x₀ → 0 < V_M x := by
    intro x hx
    obtain ⟨hβ0, hβ1⟩ := monotoneSmoothStep_mem_Icc (ψ x)
    have hVq_x : 0 < V_q x := hVq_pos x hx
    have hVinf_x : 0 < V_inf x := hV_inf.pos_of_ne hx
    rcases eq_or_lt_of_le hβ0 with h0 | h0
    · dsimp only [V_M, β]
      rw [← h0]
      nlinarith
    · dsimp only [V_M]
      have h1 : 0 ≤ (1 - β x) * (ε * V_q x) := mul_nonneg (by linarith) (by positivity)
      have h2 : 0 < β x * V_inf x := mul_pos h0 hVinf_x
      linarith
  have hVM_coercive : ∀ C : ℝ, 0 ≤ C → IsCompact {x : EuclideanSpace ℝ (Fin n) | V_M x ≤ C} := by
    intro C hC
    have hsub : {x : EuclideanSpace ℝ (Fin n) | V_M x ≤ C} ⊆
        {x : EuclideanSpace ℝ (Fin n) | V_inf x ≤ max c C} := by
      intro x hx
      rcases le_or_gt (V_inf x) c with hle | hgt
      · exact hle.trans (le_max_left _ _)
      · have hψ_ge : 1 ≤ ψ x := by
          dsimp only [ψ]
          rw [le_div_iff₀ (half_pos hc_pos)]
          linarith
        have hβ1 : β x = 1 := monotoneSmoothStep_of_one_le hψ_ge
        change V_M x ≤ C at hx
        dsimp only [V_M] at hx
        rw [hβ1] at hx
        change V_inf x ≤ max c C
        linarith [le_max_right c C]
    have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin n) | V_M x ≤ C} :=
      isClosed_le hVM_cd.continuous continuous_const
    exact (hV_inf.isCompact_sublevel (le_trans hC (le_max_right c C))).of_isClosed_subset
      hclosed hsub
  have hVM_dec : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ x₀ → ⟪gradient V_M x, f x⟫_ℝ < 0 := by
    intro x hx
    rw [inner_gradient_left]
    have hVinf_diff : DifferentiableAt ℝ V_inf x :=
      (hV_inf.contDiff.differentiable (by simp)).differentiableAt
    have hVq_diff : DifferentiableAt ℝ V_q x :=
      (hVq_cd.differentiable (by simp)).differentiableAt
    have hψ_deriv : HasFDerivAt ψ ((2 / c) • fderiv ℝ V_inf x) x := by
      have h1 : HasFDerivAt (fun y ↦ (V_inf y - c / 2) * (c / 2)⁻¹)
          ((c / 2)⁻¹ • fderiv ℝ V_inf x) x :=
        (hVinf_diff.hasFDerivAt.sub_const (c / 2)).mul_const (c / 2)⁻¹
      have hψ_eq : ψ = fun y ↦ (V_inf y - c / 2) * (c / 2)⁻¹ := by
        ext y
        exact div_eq_mul_inv _ _
      rw [hψ_eq]
      refine h1.congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul]
      field_simp [hc_pos.ne']
    have hβ_deriv : HasFDerivAt β
        ((deriv monotoneSmoothStep (ψ x) * (2 / c)) • fderiv ℝ V_inf x) x := by
      have h1 := (hasDerivAt_monotoneSmoothStep (ψ x)).hasFDerivAt.comp x hψ_deriv
      refine h1.congr_fderiv ?_
      ext v
      rw [(hasDerivAt_monotoneSmoothStep (ψ x)).deriv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_apply, smul_eq_mul]
      ring
    have h1mβ_deriv : HasFDerivAt (fun y ↦ 1 - β y)
        (-((deriv monotoneSmoothStep (ψ x) * (2 / c)) • fderiv ℝ V_inf x)) x :=
      ((hasFDerivAt_const (1 : ℝ) x).sub hβ_deriv).congr_fderiv (zero_sub _)
    have hεVq_deriv : HasFDerivAt (fun y ↦ ε * V_q y) (ε • fderiv ℝ V_q x) x :=
      hVq_diff.hasFDerivAt.const_mul ε
    have hterm1 : HasFDerivAt (fun y ↦ (1 - β y) * (ε * V_q y))
        ((1 - β x) • (ε • fderiv ℝ V_q x) +
          (ε * V_q x) • (-((deriv monotoneSmoothStep (ψ x) * (2 / c)) • fderiv ℝ V_inf x))) x :=
      h1mβ_deriv.mul hεVq_deriv
    have hterm2 : HasFDerivAt (fun y ↦ β y * V_inf y)
        (β x • fderiv ℝ V_inf x +
          V_inf x • ((deriv monotoneSmoothStep (ψ x) * (2 / c)) • fderiv ℝ V_inf x)) x :=
      hβ_deriv.mul hVinf_diff.hasFDerivAt
    have hVM_deriv : HasFDerivAt V_M
        (((1 - β x) • (ε • fderiv ℝ V_q x) +
          (ε * V_q x) • (-((deriv monotoneSmoothStep (ψ x) * (2 / c)) • fderiv ℝ V_inf x))) +
          (β x • fderiv ℝ V_inf x +
          V_inf x • ((deriv monotoneSmoothStep (ψ x) * (2 / c)) • fderiv ℝ V_inf x))) x :=
      hterm1.add hterm2
    rw [hVM_deriv.fderiv]
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul]
    have hVinf_f_neg : fderiv ℝ V_inf x (f x) < 0 := hV_inf.fderiv_apply_neg hx
    obtain ⟨hβ0, hβ1⟩ := monotoneSmoothStep_mem_Icc (ψ x)
    rcases le_or_gt (V_inf x) c with hle_c | hgt_c
    · have hx_ball : x ∈ Metric.ball x₀ r₀ := hc_ball x hle_c
      have hVq_f_neg : fderiv ℝ V_q x (f x) < 0 := by
        rw [← inner_gradient_left]
        exact hVq_dec x hx_ball hx
      rcases le_or_gt (V_inf x) (c / 2) with hle_half | hgt_half
      · have hψ_nonpos : ψ x ≤ 0 := by
          dsimp only [ψ]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hc_pos).le
        have hβ_zero : β x = 0 := monotoneSmoothStep_of_nonpos hψ_nonpos
        have hd_zero : deriv monotoneSmoothStep (ψ x) = 0 := by
          rw [(hasDerivAt_monotoneSmoothStep (ψ x)).deriv,
            unitIntervalBump_eq_zero_of_nonpos hψ_nonpos, zero_div]
        rw [hβ_zero, hd_zero]
        ring_nf
        exact mul_neg_of_pos_of_neg hε_pos hVq_f_neg
      · have hx_Kc : x ∈ Kc := hle_c
        have hVq_le_Mq : V_q x ≤ Mq := by
          have h1 := hMq (mem_image_of_mem V_q hx_Kc)
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
          exact (le_abs_self _).trans h1
        have hdiff_pos : 0 < V_inf x - ε * V_q x := by
          have hεVq_lt : ε * V_q x < c / 2 := by
            calc ε * V_q x ≤ ε * Mq := mul_le_mul_of_nonneg_left hVq_le_Mq hε_pos.le
              _ = (c / 2) * (Mq / (Mq + 1)) := by dsimp only [ε]; ring
              _ < (c / 2) * 1 := mul_lt_mul_of_pos_left
                  ((div_lt_one (by linarith)).mpr (by linarith)) (half_pos hc_pos)
              _ = c / 2 := mul_one _
          linarith
        have hd_nn : 0 ≤ deriv monotoneSmoothStep (ψ x) * (2 / c) :=
          mul_nonneg (deriv_monotoneSmoothStep_nonneg (ψ x)) (by positivity)
        have hterm_combo :
            (1 - β x) * (ε * fderiv ℝ V_q x (f x)) + β x * fderiv ℝ V_inf x (f x) < 0 := by
          rcases eq_or_lt_of_le hβ0 with h0 | h0
          · dsimp only [β]
            rw [← h0]
            nlinarith
          · have h1 : (1 - β x) * (ε * fderiv ℝ V_q x (f x)) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by linarith)
                (mul_nonpos_of_nonneg_of_nonpos hε_pos.le hVq_f_neg.le)
            have h2 : β x * fderiv ℝ V_inf x (f x) < 0 := mul_neg_of_pos_of_neg h0 hVinf_f_neg
            linarith
        have hterm_annulus :
            (V_inf x - ε * V_q x) * (deriv monotoneSmoothStep (ψ x) * (2 / c)) *
              fderiv ℝ V_inf x (f x) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hdiff_pos.le hd_nn) hVinf_f_neg.le
        linarith
    · have hψ_ge : 1 ≤ ψ x := by
        dsimp only [ψ]
        rw [le_div_iff₀ (half_pos hc_pos)]
        linarith
      have hβ_one : β x = 1 := monotoneSmoothStep_of_one_le hψ_ge
      have hd_zero : deriv monotoneSmoothStep (ψ x) = 0 := by
        rw [(hasDerivAt_monotoneSmoothStep (ψ x)).deriv,
          unitIntervalBump_eq_zero_of_one_le hψ_ge, zero_div]
      rw [hβ_one, hd_zero]
      ring_nf
      exact hVinf_f_neg
  refine ⟨V_M, ⟨hVM_cd, hVM_0, hVM_pos, hVM_coercive, hVM_dec⟩, fun u hu ↦ ?_⟩
  have hev : V_M =ᶠ[𝓝 x₀] fun x ↦ ε * V_q x := by
    have hopen : IsOpen {x : EuclideanSpace ℝ (Fin n) | V_inf x < c / 2} :=
      isOpen_lt hVinf_cont continuous_const
    have hx₀_mem : x₀ ∈ {x : EuclideanSpace ℝ (Fin n) | V_inf x < c / 2} := by
      change V_inf x₀ < c / 2
      rw [hV_inf.apply_zero]
      exact half_pos hc_pos
    filter_upwards [hopen.mem_nhds hx₀_mem] with x hx
    have hψ_neg : ψ x ≤ 0 := by
      dsimp only [ψ]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hc_pos).le
    have hβ_zero : β x = 0 := monotoneSmoothStep_of_nonpos hψ_neg
    simp [V_M, hβ_zero]
  have hfd_ev : fderiv ℝ V_M =ᶠ[𝓝 x₀] fun x ↦ ε • fderiv ℝ V_q x := by
    filter_upwards [hev.eventuallyEq_nhds] with x hx
    rw [hx.fderiv_eq]
    have hq_diff : DifferentiableAt ℝ V_q x :=
      (hVq_cd.differentiable (by simp)).differentiableAt
    exact (hq_diff.hasFDerivAt.const_mul ε).fderiv
  have hfd2_eq : fderiv ℝ (fderiv ℝ V_M) x₀ = ε • fderiv ℝ (fderiv ℝ V_q) x₀ := by
    rw [hfd_ev.fderiv_eq]
    have hq2_diff : DifferentiableAt ℝ (fderiv ℝ V_q) x₀ :=
      ((hVq_cd.fderiv_right (by simp)).differentiable (n := (1 : ℕ∞))
        (by simp)).differentiableAt
    exact (hq2_diff.hasFDerivAt.const_smul ε).fderiv
  rw [hfd2_eq]
  simp only [smul_apply, smul_eq_mul]
  exact mul_pos hε_pos (hVq_hess u hu)

/-- **Global Morse Lyapunov Function for Hyperbolic GAS Equilibria**: if
`f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` of class `C^r` (`1 ≤ r`) is
forward-complete globally asymptotically stable (`ODE.IsForwardCompleteGAS`) at `x₀` and
`fderiv ℝ f x₀` is spectrally hyperbolic, then there exists a global `C^∞` Morse Lyapunov
function `V_M : EuclideanSpace ℝ (Fin n) → ℝ` for `f` at `x₀`. -/
theorem exists_isMorseLyapunovFor_of_isSpectrallyHyperbolic {n : ℕ} {r : ℕ∞} (hr : 1 ≤ r)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ r f) (hgas : IsForwardCompleteGAS f x₀)
    (hhyp : (fderiv ℝ f x₀).IsSpectrallyHyperbolic) :
    ∃ V_M : EuclideanSpace ℝ (Fin n) → ℝ, IsMorseLyapunovFor f x₀ V_M := by
  obtain ⟨V_inf, hV_inf⟩ := exists_isSmoothLyapunovFor_of_isForwardCompleteGAS hr hf hgas
  exact exists_isMorseLyapunovFor_of_isSmoothLyapunovFor
    (hf.of_le (WithTop.coe_le_coe.mpr hr)) hgas.isLyapunovStable hhyp hV_inf

end MorseGluing

/-! ### 4. Base-Case and Non-Hyperbolic Sharpness Witnesses -/

section Witnesses

/-- Base-case witness: applying `ODE.exists_isMorseLyapunovFor_of_isSmoothLyapunovFor` to the
linear sink `f(x) = -x` on `EuclideanSpace ℝ (Fin 1)` yields a global smooth Morse Lyapunov
function at `0`. -/
theorem exists_isMorseLyapunovFor_neg_id_witness :
    ∃ V_M : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsMorseLyapunovFor (fun x : EuclideanSpace ℝ (Fin 1) ↦ -x) 0 V_M := by
  have hV_inf : IsSmoothLyapunovFor (fun x : EuclideanSpace ℝ (Fin 1) ↦ -x) 0
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) := by
    refine ⟨contDiff_id.norm_sq ℝ, by simp, fun x hx ↦ sq_pos_of_pos (norm_pos_iff.mpr hx),
      fun c _ ↦ ?_, fun x hx ↦ ?_⟩
    · have hsub : {x : EuclideanSpace ℝ (Fin 1) | ‖x‖ ^ 2 ≤ c} ⊆
          Metric.closedBall 0 (Real.sqrt c + 1) := by
        intro x hx
        rw [Metric.mem_closedBall, dist_zero_right]
        have hle : ‖x‖ ≤ Real.sqrt c := by
          rw [← Real.sqrt_sq (norm_nonneg x)]
          exact Real.sqrt_le_sqrt hx
        linarith
      have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin 1) | ‖x‖ ^ 2 ≤ c} :=
        isClosed_le (continuous_norm.pow 2) continuous_const
      exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1))
        (Real.sqrt c + 1)).of_isClosed_subset hclosed hsub
    · rw [inner_gradient_left]
      have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2)
          ((2 : ℕ) • (innerSL ℝ x) ∘SL ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x :=
        (hasFDerivAt_id x).norm_sq
      rw [hd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
        innerSL_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq, nsmul_eq_mul,
        Nat.cast_ofNat]
      have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      linarith
  have hgas : IsForwardCompleteGAS (fun x : EuclideanSpace ℝ (Fin 1) ↦ -x) 0 :=
    IsForwardCompleteGAS.of_isSmoothLyapunovFor contDiff_id.neg hV_inf
  have hhyp : (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ -x) 0).IsSpectrallyHyperbolic := by
    have hd : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ -x) 0 =
        -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
      (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 1))).neg.fderiv
    have hM : Matrix.toEuclideanCLM (𝕜 := ℝ) (-1 : Matrix (Fin 1) (Fin 1) ℝ) =
        -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      ext u i
      simp [Matrix.toEuclideanCLM]
    rw [hd, ← hM, Matrix.isSpectrallyHyperbolic_toEuclideanCLM_iff,
      Matrix.isSpectrallyHyperbolic_iff]
    intro z hz
    have hchar : ((-1 : Matrix (Fin 1) (Fin 1) ℝ)).charpoly = (Polynomial.X + 1) ^ 1 := by
      have hdiag : Matrix.charmatrix (-1 : Matrix (Fin 1) (Fin 1) ℝ) =
          Matrix.diagonal fun _ : Fin 1 ↦ Polynomial.X + 1 := by
        ext i j
        by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
      change (Matrix.charmatrix (-1 : Matrix (Fin 1) (Fin 1) ℝ)).det = _
      rw [hdiag, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hchar, pow_one, map_add, Polynomial.aeval_X, map_one] at hz
    have hz1 : z = -1 := eq_neg_of_add_eq_zero_left hz
    rw [hz1]
    norm_num
  exact exists_isMorseLyapunovFor_of_isSmoothLyapunovFor contDiff_id.neg hgas.isLyapunovStable hhyp
    hV_inf

/-- Sharpness witness: the cubic sink `f(x) = -‖x‖^2 • x` on `EuclideanSpace ℝ (Fin 1)` has
`fderiv ℝ f 0 = 0`, which is neither spectrally hyperbolic nor Hurwitz stable. -/
theorem not_isHurwitzStable_fderiv_negCube_witness :
    ¬ (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ -(‖x‖ ^ 2) • x) 0).IsHurwitzStable := by
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ -(‖x‖ ^ 2) • x
  have hd : fderiv ℝ f 0 = 0 := by
    have h0 : HasFDerivAt f (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
        (0 : EuclideanSpace ℝ (Fin 1)) := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have h_eq : (fun h : EuclideanSpace ℝ (Fin 1) ↦ f (0 + h) - f 0 - (0 : _ →L[ℝ] _) h) =
          fun h ↦ -(‖h‖ ^ 2) • h := by
        ext h
        simp [f]
      rw [h_eq]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 1))
        (Real.sqrt_pos.mpr hc)] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      have hsq : ‖h‖ ^ 2 ≤ c := by
        have := pow_le_pow_left₀ (norm_nonneg h) hh.le 2
        rwa [Real.sq_sqrt hc.le] at this
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right hsq (norm_nonneg h)
    exact h0.fderiv
  have hM : Matrix.toEuclideanCLM (𝕜 := ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) =
      (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
    ext u i
    simp [Matrix.toEuclideanCLM]
  rw [hd, ← hM, Matrix.isHurwitzStable_toEuclideanCLM_iff, Matrix.isHurwitzStable_iff]
  push Not
  refine ⟨0, ?_, by simp⟩
  have hchar : (0 : Matrix (Fin 1) (Fin 1) ℝ).charpoly = Polynomial.X ^ 1 := by
    have hdiag : Matrix.charmatrix (0 : Matrix (Fin 1) (Fin 1) ℝ) =
        Matrix.diagonal fun _ : Fin 1 ↦ Polynomial.X := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
    change (Matrix.charmatrix (0 : Matrix (Fin 1) (Fin 1) ℝ)).det = _
    rw [hdiag, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hchar, pow_one, Polynomial.aeval_X]

end Witnesses

end ODE
