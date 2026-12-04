module

public import PaperLib.Optimization.Control.GeodesicEnergyVariation
public import PaperLib.Optimization.Control.MatrixGeodesicEnergy
public import PaperLib.Optimization.Control.PathIntegralFeedback

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Calculus.ContDiff.Matrix

/-!
# Virtual Control Contraction Metrics and Path-Integral Stabilization

Global exponential trajectory stabilization theorems for time-varying nonlinear control systems via
virtual control contraction metrics (VCCMs) and geodesic path-integral feedback synthesis on
`EuclideanSpace ℝ (Fin n)` under standard Lean axioms.

## Main declarations

- **VCCM path-integral exponential stabilization**:
  `Dynamics.vccm_exponential_stability_of_dualLMI`,
  `Dynamics.vccm_exponential_stability_of_dualLMI_chosen`,
  `Dynamics.vccm_exponential_stability_of_dualLMI_const_metric`.
- **Nonlinear trajectory witness**: `Dynamics.vccm_cubic_bernoulli_witness`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Matrix MatrixOrder Topology

namespace Dynamics

private lemma continuousOn_finsetSum {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E} {T : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) T) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a r ha ih =>
    exact ((hf a (Finset.mem_insert_self a r)).add (ih fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi))).congr fun x _ ↦ by simp [Finset.sum_insert ha]

private lemma dotProduct_mulVec_ofLp_eq_sum {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    v.ofLp ⬝ᵥ (M *ᵥ w.ofLp) = ∑ i : Fin n, ∑ j : Fin n, M i j * v i * w j := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_ofLp_self_eq_norm_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ (sq (v.ofLp i)).symm

private lemma intervalIntegrable_Icc {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) : IntervalIntegrable f volume a b :=
  hf.intervalIntegrable_of_Icc (μ := volume) hab

private lemma continuousOn_quad_form {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin n)} {S : Set ℝ}
    (hM : ∀ i j, ContinuousOn (fun s ↦ M s i j) S) (hv : ContinuousOn v S) :
    ContinuousOn (fun s ↦ (v s).ofLp ⬝ᵥ (M s *ᵥ (v s).ofLp)) S :=
  (continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
    ((hM i j).mul ((EuclideanSpace.proj i).continuous.comp_continuousOn hv)).mul
      ((EuclideanSpace.proj j).continuous.comp_continuousOn hv)).congr
    fun _ _ ↦ dotProduct_mulVec_ofLp_eq_sum _ _ _

private lemma contDiffOn_matrix_inv_entry_det_ne_zero {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ∞ω} {g : E → Matrix (Fin n) (Fin n) ℝ}
    (hg : ∀ i j, ContDiff ℝ m (fun x ↦ g x i j)) :
    IsOpen {x : E | (g x).det ≠ 0} ∧
      ∀ i j, ContDiffOn ℝ m (fun x ↦ (g x)⁻¹ i j) {x : E | (g x).det ≠ 0} := by
  have hdet := ContDiff.matrix_det hg
  refine ⟨isOpen_ne.preimage hdet.continuous, fun i j ↦ ?_⟩
  have hadj : ContDiff ℝ m (fun x ↦ (g x).adjugate i j) := by
    simpa [Matrix.adjugate_apply] using ContDiff.matrix_det fun k l ↦ by
      by_cases hk : k = j
      · subst hk; simpa [Matrix.updateRow_self] using contDiff_const
      · simpa [Matrix.updateRow_ne hk] using hg k l
  rw [show (fun x ↦ (g x)⁻¹ i j) = fun x ↦ ((g x).det)⁻¹ * (g x).adjugate i j from
    funext fun x ↦ by simp [Matrix.inv_def]]
  exact (hdet.contDiffOn.inv fun _ hx ↦ hx).mul hadj.contDiffOn

private lemma path_integral_variational_deriv {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hF_c1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      F p.1 p.2))
    {K : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ} (hK_cont : Continuous K)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : ContDiffOn ℝ 1 γ (Icc 0 1))
    (μStar : EuclideanSpace ℝ (Fin m)) :
    let ν := pathIntegralControlPath K γ μStar
    let v : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ F (γ s) (ν s)
    ContDiffOn ℝ 1 v (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      (derivWithin v (Icc 0 1) s).ofLp =
        (coordJacobian (fun x ↦ F x (ν s)) (γ s) +
          coordJacobian (fun u ↦ F (γ s) u) (ν s) * K (γ s)) *ᵥ
            (derivWithin γ (Icc 0 1) s).ofLp := by
  intro ν v
  have hv_c1 : ContDiffOn ℝ 1 v (Icc 0 1) :=
    hF_c1.comp_contDiffOn (hγ.prodMk (contDiffOn_pathIntegralControlPath hK_cont hγ μStar))
  refine ⟨hv_c1, fun s hs ↦ ?_⟩
  let f1 := fun x ↦ F x (ν s); let f2 := fun u ↦ F (γ s) u
  let Fp : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ F p.1 p.2
  have hfd : HasFDerivAt Fp (fderiv ℝ Fp (γ s, ν s)) (γ s, ν s) :=
    (hF_c1.differentiable one_ne_zero (γ s, ν s)).hasFDerivAt
  have h1 : fderiv ℝ f1 (γ s) = (fderiv ℝ Fp (γ s, ν s)).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))) :=
    ((HasFDerivAt.comp (f := fun x ↦ (x, ν s)) (γ s) hfd
      ((hasFDerivAt_id (γ s)).prodMk (hasFDerivAt_const (ν s) (γ s)))).congr_fderiv
      (ContinuousLinearMap.ext fun x ↦ rfl)).fderiv
  have h2 : fderiv ℝ f2 (ν s) = (fderiv ℝ Fp (γ s, ν s)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))) :=
    ((HasFDerivAt.comp (f := fun u ↦ (γ s, u)) (ν s) hfd
      ((hasFDerivAt_const (γ s) (ν s)).prodMk (hasFDerivAt_id (ν s)))).congr_fderiv
      (ContinuousLinearMap.ext fun u ↦ rfl)).fderiv
  have hF_fd : HasFDerivAt Fp ((fderiv ℝ f1 (γ s)).coprod (fderiv ℝ f2 (ν s))) (γ s, ν s) := by
    refine hfd.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    rw [h1, h2]; simp
  have hpair_d : HasDerivWithinAt (fun x ↦ (γ x, ν x))
      (derivWithin γ (Icc 0 1) s, WithLp.toLp 2 (K (γ s) *ᵥ (derivWithin γ (Icc 0 1) s).ofLp))
      (Icc 0 1) s :=
    (((hγ.differentiableOn one_ne_zero s hs).hasDerivWithinAt).hasFDerivWithinAt.prodMk
      (hasDerivWithinAt_pathIntegralControlPath hK_cont hγ μStar hs).hasFDerivWithinAt
      ).hasDerivWithinAt.congr_deriv (by simp)
  have hv_d := hF_fd.comp_hasDerivWithinAt (f := fun x ↦ (γ x, ν x)) s hpair_d
  change HasDerivWithinAt v _ (Icc 0 1) s at hv_d
  rw [hv_d.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
  simp only [ContinuousLinearMap.coprod_apply, WithLp.ofLp_add]
  rw [← coordJacobian_mulVec_ofLp f1 (γ s), ← coordJacobian_mulVec_ofLp f2 (ν s),
    Matrix.add_mulVec, ← Matrix.mulVec_mulVec]

private lemma vccm_integral_le_of_eventually_slope {n : ℕ}
    {M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {a₁ a₂ lam : ℝ}
    (ha₁ : 0 < a₁) (hle : a₁ ≤ a₂) (hlam : 0 < lam)
    (hM_smooth : ∀ t ≥ 0, ∀ i j, ContDiff ℝ ∞ (fun x ↦ M t x i j))
    (hM_cont : ∀ i j, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ M p.1 p.2 i j) (Ici 0 ×ˢ univ))
    (hM_bdd : ∀ t ≥ 0, IsUniformlyBoundedMatrixField (M t) Set.univ a₁ a₂)
    {χStar χ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hχStar : ContinuousOn χStar (Ici 0)) (hχ : ContinuousOn χ (Ici 0))
    (hslope : ∀ t₀ ∈ Ici (0 : ℝ), ∀ r : ℝ,
      -(2 * lam) * minGeodesicEnergy (M t₀) (χStar t₀) (χ t₀) < r →
        ∀ᶠ t in 𝓝[>] t₀,
          (t - t₀)⁻¹ *
            (minGeodesicEnergy (M t) (χStar t) (χ t) -
              minGeodesicEnergy (M t₀) (χStar t₀) (χ t₀)) < r) :
    IsGloballyExpStableAt χ χStar (Real.sqrt (a₂ / a₁)) lam := by
  have ha₂ := lt_of_lt_of_le ha₁ hle
  let E : ℝ → ℝ := fun t ↦ minGeodesicEnergy (M t) (χStar t) (χ t)
  have hE_cont := continuousOn_minGeodesicEnergy hM_smooth hM_cont hM_bdd hχStar hχ
  rw [isGloballyExpStableAt_iff]
  refine ⟨Real.sqrt_pos.mpr (div_pos ha₂ ha₁), hlam, fun t ht ↦ ?_⟩
  have hE0 : E 0 ≤ a₂ * ‖χ 0 - χStar 0‖ ^ 2 := by
    obtain ⟨_, hgeo, _, _, hhi⟩ :=
      exists_isMinimizingMatrixGeodesic (hM_smooth 0 le_rfl) (hM_bdd 0 le_rfl) (χStar 0) (χ 0)
    exact (hgeo.minGeodesicEnergy_eq).trans_le hhi
  have hEt : E t ≤ a₂ * ‖χ 0 - χStar 0‖ ^ 2 * Real.exp (-(2 * lam) * t) := by
    have hgron := le_gronwallBound_of_liminf_deriv_right_le
      (f := E) (f' := fun s ↦ -(2 * lam) * E s) (δ := a₂ * ‖χ 0 - χStar 0‖ ^ 2)
      (K := -(2 * lam)) (ε := 0) (a := 0) (b := t) (hE_cont.mono Icc_subset_Ici_self)
      (fun s hs r hr ↦ have := nhdsGT_neBot s; (hslope s hs.1 r hr).frequently) hE0
      (fun _ _ ↦ by simp) t ⟨ht.le, le_rfl⟩
    rwa [gronwallBound_ε0, sub_zero] at hgron
  have hE_lo : a₁ * ‖χ t - χStar t‖ ^ 2 ≤ E t := by
    obtain ⟨_, hgeo, _, hlo, _⟩ :=
      exists_isMinimizingMatrixGeodesic (hM_smooth t ht.le) (hM_bdd t ht.le) (χStar t) (χ t)
    exact hlo.trans_eq hgeo.minGeodesicEnergy_eq.symm
  have hsq : ‖χ t - χStar t‖ ^ 2 ≤
      (Real.sqrt (a₂ / a₁) * Real.exp (-lam * t) * ‖χ 0 - χStar 0‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos ha₂ ha₁).le,
      show Real.exp (-lam * t) ^ 2 = Real.exp (-(2 * lam) * t) from by
        rw [sq, ← Real.exp_add]; congr 1; ring]
    rw [show a₂ / a₁ * Real.exp (-(2 * lam) * t) * ‖χ 0 - χStar 0‖ ^ 2 =
        a₂ * ‖χ 0 - χStar 0‖ ^ 2 * Real.exp (-(2 * lam) * t) / a₁ from by ring,
      le_div_iff₀ ha₁]; linarith
  exact (Real.sqrt_sq (norm_nonneg (χ t - χStar t))).symm ▸ (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (by positivity))

private lemma vccm_pointwise_integrand_le {n m : ℕ}
    {W₀ W' A₀ : Matrix (Fin n) (Fin n) ℝ} (hW₀ : W₀.PosDef)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (Y₀ : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ)
    (hLMI : -W' + A₀ * W₀ + W₀ * A₀ᵀ + B₀ * Y₀ + Y₀ᵀ * B₀ᵀ + (2 * lam) • W₀ ≤ 0)
    (u : EuclideanSpace ℝ (Fin n)) :
    let M₀ := W₀⁻¹; let A_c := A₀ + B₀ * (Y₀ * M₀)
    2 * (u.ofLp ⬝ᵥ (M₀ *ᵥ (A_c *ᵥ u.ofLp))) + u.ofLp ⬝ᵥ ((-M₀ * W' * M₀) *ᵥ u.ofLp) ≤
      -(2 * lam) * (u.ofLp ⬝ᵥ (M₀ *ᵥ u.ofLp)) := by
  intro M₀ A_c
  have hprim := (dualContractionLMI_le_zero_iff hW₀ W' A₀ B₀ Y₀ lam).mp hLMI
  have hquad := Matrix.dotProduct_mulVec_nonpos_of_le_zero hprim u.ofLp
  have hsymM : M₀ᵀ = M₀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hW₀.inv.isHermitian.eq
  have hsym : u.ofLp ⬝ᵥ ((A_cᵀ * M₀) *ᵥ u.ofLp) = u.ofLp ⬝ᵥ (M₀ *ᵥ (A_c *ᵥ u.ofLp)) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      dotProduct_comm]
    conv_rhs => rw [Matrix.dotProduct_mulVec, ← hsymM, Matrix.vecMul_transpose]
  have hmul : u.ofLp ⬝ᵥ ((M₀ * A_c) *ᵥ u.ofLp) = u.ofLp ⬝ᵥ (M₀ *ᵥ (A_c *ᵥ u.ofLp)) := by
    rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at hquad
  linarith [hsym, hmul]

/-- **Virtual Control Contraction Metric (VCCM) Exponential Stability Theorem**:
under `C¹` time-varying nonlinear dynamics `F`, a smooth (`C^∞` in `χ`, `C¹` jointly in `(t, χ)`)
uniformly bounded dual metric `W` (`0 < b₁ ≤ W ≤ b₂`), continuous feedback multiplier `Y`, and
pointwise dual contraction LMI at rate `lam > 0`, any forward trajectory `(χ, μ)` realized by the
path-integral control law along a minimizing geodesic of `M = W⁻¹` satisfies
`IsGloballyExpStableAt χ χStar (Real.sqrt (b₂ / b₁)) lam`. -/
theorem vccm_exponential_stability_of_dualLMI {n m : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hF_c1 : ∀ t ≥ 0, ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ F t p.1 p.2))
    {W : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {b₁ b₂ : ℝ}
    (hW_smooth : ∀ t ≥ 0, ∀ i j, ContDiff ℝ ∞ (fun x ↦ W t x i j))
    (hW_c1 : ∀ i j, ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ W p.1 p.2 i j))
    (hW_bdd : ∀ t ≥ 0, IsUniformlyBoundedMatrixField (W t) Set.univ b₁ b₂)
    {Y : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    (hY_cont : ∀ t ≥ 0, Continuous (Y t))
    {lam : ℝ} (hlam : 0 < lam)
    (hLMI : ∀ t ≥ 0, ∀ z μ,
      -matrixTotalDeriv W t z (F t z μ) +
        coordJacobian (fun x ↦ F t x μ) z * W t z +
        W t z * (coordJacobian (fun x ↦ F t x μ) z)ᵀ +
        coordJacobian (fun u ↦ F t z u) μ * Y t z +
        (Y t z)ᵀ * (coordJacobian (fun u ↦ F t z u) μ)ᵀ + (2 * lam) • W t z ≤ 0)
    {χStar χ : ℝ → EuclideanSpace ℝ (Fin n)} {μStar μ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hχStar : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt χStar (F t (χStar t) (μStar t)) (Ici 0) t)
    (hχ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt χ (F t (χ t) (μ t)) (Ici 0) t)
    (hμ : ∀ t ∈ Ici (0 : ℝ), ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
      IsMinimizingMatrixGeodesic (fun z ↦ (W t z)⁻¹) (χStar t) (χ t) γ ∧
      μ t = pathIntegralControlPath (fun z ↦ Y t z * (W t z)⁻¹) γ (μStar t) 1) :
    IsGloballyExpStableAt χ χStar (Real.sqrt (b₂ / b₁)) lam := by
  let M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun t z ↦ (W t z)⁻¹
  have hM_bdd : ∀ t ≥ 0, IsUniformlyBoundedMatrixField (M t) Set.univ b₂⁻¹ b₁⁻¹ := fun t ht ↦
    (hW_bdd t ht).inv
  have hM_pos : ∀ t ≥ 0, ∀ x, (M t x).PosDef := fun t ht x ↦
    (hM_bdd t ht).posDef (mem_univ x)
  have hM_smooth : ∀ t ≥ 0, ∀ i j, ContDiff ℝ ∞ (fun x ↦ M t x i j) := fun t ht i j ↦
    TauCeti.Manifold.contDiff_matrix_inv_entry (hW_smooth t ht)
      (fun x ↦ ((hW_bdd t ht).posDef (mem_univ x)).det_pos.ne') i j
  obtain ⟨hΩ_open, hM_on⟩ := contDiffOn_matrix_inv_entry_det_ne_zero
    (g := fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ W p.1 p.2) hW_c1
  have hM_cont : ∀ i j, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ M p.1 p.2 i j) (Ici 0 ×ˢ univ) := fun i j ↦
    (hM_on i j).continuousOn.mono fun p hp ↦ ((hW_bdd p.1 (mem_Ici.mp hp.1)).posDef
      (mem_univ p.2)).det_pos.ne'
  have hχStar_c : ContinuousOn χStar (Ici 0) := fun t ht ↦ (hχStar t ht).continuousWithinAt
  have hχ_c : ContinuousOn χ (Ici 0) := fun t ht ↦ (hχ t ht).continuousWithinAt
  have hb1 : 0 < b₂⁻¹ := (hM_bdd 0 le_rfl).a₁_pos
  have hble : b₂⁻¹ ≤ b₁⁻¹ := (hM_bdd 0 le_rfl).le
  have hdiv : b₁⁻¹ / b₂⁻¹ = b₂ / b₁ := by
    have hb₁0 := (hW_bdd 0 le_rfl).a₁_pos.ne'; have hb₂0 := (hW_bdd 0 le_rfl).a₂_pos.ne'
    field_simp
  rw [← hdiv]
  refine vccm_integral_le_of_eventually_slope hb1 hble hlam hM_smooth hM_cont hM_bdd hχStar_c hχ_c
    fun t₀ ht₀ r hr ↦ ?_
  obtain ⟨γ₀, hγ₀, hμ_eq⟩ := hμ t₀ ht₀
  have hγ₀_data := isMinimizingMatrixGeodesic_iff.mp hγ₀
  have hγ₁ : ContDiffOn ℝ 1 γ₀ (Icc 0 1) := hγ₀_data.1.of_le one_le_two
  have hM_inv_cont : Continuous (M t₀) := continuous_matrix fun i j ↦
    ((hM_smooth t₀ ht₀ i j).continuous).comp (by fun_prop)
  have hK_cont : Continuous (fun z ↦ Y t₀ z * M t₀ z) :=
    (hY_cont t₀ ht₀).matrix_mul hM_inv_cont
  let ν₀ := pathIntegralControlPath (fun z ↦ Y t₀ z * M t₀ z) γ₀ (μStar t₀)
  let v₀ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ F t₀ (γ₀ s) (ν₀ s)
  obtain ⟨hv_c1, hdv⟩ := path_integral_variational_deriv (hF_c1 t₀ ht₀) hK_cont hγ₁ (μStar t₀)
  have hv0 : v₀ 0 = F t₀ (χStar t₀) (μStar t₀) := by simp [v₀, ν₀, hγ₀_data.2.1]
  have hv1 : v₀ 1 = F t₀ (χ t₀) (μ t₀) := by simp [v₀, ν₀, hγ₀_data.2.2.1, hμ_eq, M]
  have hE_le : ∫ s in (0 : ℝ)..1,
      (2 * ((derivWithin γ₀ (Icc 0 1) s).ofLp ⬝ᵥ
          (M t₀ (γ₀ s) *ᵥ (derivWithin v₀ (Icc 0 1) s).ofLp)) +
        (derivWithin γ₀ (Icc 0 1) s).ofLp ⬝ᵥ
          (matrixTotalDeriv M t₀ (γ₀ s) (v₀ s) *ᵥ (derivWithin γ₀ (Icc 0 1) s).ofLp)) ≤
      -(2 * lam) * minGeodesicEnergy (M t₀) (χStar t₀) (χ t₀) := by
    rw [hγ₀.minGeodesicEnergy_eq, matrixPathEnergy_def, ← intervalIntegral.integral_const_mul]
    have hdγ_c := hγ₁.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hdv_c := hv_c1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hM_c1_s : ∀ i j, ContinuousOn (fun s ↦ M t₀ (γ₀ s) i j) (Icc 0 1) := fun i j ↦
      (hM_smooth t₀ ht₀ i j).continuous.continuousOn.comp hγ₁.continuousOn (fun _ _ ↦ mem_univ _)
    have hdot_c : ContinuousOn (fun s ↦ (derivWithin γ₀ (Icc 0 1) s).ofLp ⬝ᵥ
        (M t₀ (γ₀ s) *ᵥ (derivWithin v₀ (Icc 0 1) s).ofLp)) (Icc 0 1) :=
      (continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
        ((hM_c1_s i j).mul ((EuclideanSpace.proj i).continuous.comp_continuousOn hdγ_c)).mul
          ((EuclideanSpace.proj j).continuous.comp_continuousOn hdv_c)).congr fun _ _ ↦
            dotProduct_mulVec_ofLp_eq_sum _ _ _
    have hMdot_c : ∀ i j, ContinuousOn
        (fun s ↦ matrixTotalDeriv M t₀ (γ₀ s) (v₀ s) i j) (Icc 0 1) :=
      continuousOn_matrixTotalDeriv_comp hΩ_open hM_on hγ₁.continuousOn hv_c1.continuousOn
        fun _ _ ↦ ((hW_bdd t₀ ht₀).posDef (mem_univ _)).det_pos.ne'
    have hint1 : IntervalIntegrable (fun s ↦
        2 * ((derivWithin γ₀ (Icc 0 1) s).ofLp ⬝ᵥ
            (M t₀ (γ₀ s) *ᵥ (derivWithin v₀ (Icc 0 1) s).ofLp)) +
          (derivWithin γ₀ (Icc 0 1) s).ofLp ⬝ᵥ
            (matrixTotalDeriv M t₀ (γ₀ s) (v₀ s) *ᵥ (derivWithin γ₀ (Icc 0 1) s).ofLp))
        volume 0 1 :=
      intervalIntegrable_Icc zero_le_one
        ((hdot_c.const_mul 2).add (continuousOn_quad_form hMdot_c hdγ_c))
    have hint2 : IntervalIntegrable (fun s ↦ -(2 * lam) * ((derivWithin γ₀ (Icc 0 1) s).ofLp ⬝ᵥ
        (M t₀ (γ₀ s) *ᵥ (derivWithin γ₀ (Icc 0 1) s).ofLp))) volume 0 1 :=
      (intervalIntegrable_Icc zero_le_one (continuousOn_quad_form hM_c1_s hdγ_c)).const_mul _
    refine intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun s hs ↦ ?_
    have hWpos_s := (hW_bdd t₀ ht₀).posDef (mem_univ (γ₀ s))
    rw [show matrixTotalDeriv M t₀ (γ₀ s) (v₀ s) =
        -(M t₀ (γ₀ s) * matrixTotalDeriv W t₀ (γ₀ s) (v₀ s) * M t₀ (γ₀ s)) from
      matrixTotalDeriv_inv hW_c1 hWpos_s (v₀ s)]
    have hdv_s : (derivWithin v₀ (Icc 0 1) s).ofLp =
        (coordJacobian (fun x ↦ F t₀ x (ν₀ s)) (γ₀ s) +
          coordJacobian (fun u ↦ F t₀ (γ₀ s) u) (ν₀ s) *
            (Y t₀ (γ₀ s) * (W t₀ (γ₀ s))⁻¹)) *ᵥ (derivWithin γ₀ (Icc 0 1) s).ofLp := hdv s hs
    have hle := vccm_pointwise_integrand_le hWpos_s (coordJacobian (fun u ↦ F t₀ (γ₀ s) u) (ν₀ s))
      (Y t₀ (γ₀ s)) lam (hLMI t₀ ht₀ (γ₀ s) (ν₀ s)) (derivWithin γ₀ (Icc 0 1) s)
    dsimp only at hle
    rw [show (M t₀ (γ₀ s) *ᵥ (derivWithin v₀ (Icc 0 1) s).ofLp) =
        ((W t₀ (γ₀ s))⁻¹ *ᵥ
          ((coordJacobian (fun x ↦ F t₀ x (ν₀ s)) (γ₀ s) +
            coordJacobian (fun u ↦ F t₀ (γ₀ s) u) (ν₀ s) *
              (Y t₀ (γ₀ s) * (W t₀ (γ₀ s))⁻¹)) *ᵥ (derivWithin γ₀ (Icc 0 1) s).ofLp)) by
      rw [hdv_s]]
    simpa only [M, Matrix.neg_mul] using hle
  exact eventually_slope_minGeodesicEnergy_lt hΩ_open hM_on hM_pos ht₀
    (fun x ↦ ((hW_bdd t₀ ht₀).posDef (mem_univ x)).det_pos.ne')
    (hχStar t₀ ht₀) (hχ t₀ ht₀) hγ₀ hv_c1 hv0 hv1 (hE_le.trans_lt hr)

/-- **VCCM Stability via Canonical Minimizing-Geodesic Selection**: instantiates the geodesic
family via `Classical.choose` of `exists_isMinimizingMatrixGeodesic`. -/
theorem vccm_exponential_stability_of_dualLMI_chosen {n m : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hF_c1 : ∀ t ≥ 0, ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ F t p.1 p.2))
    {W : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {b₁ b₂ : ℝ}
    (hW_smooth : ∀ t ≥ 0, ∀ i j, ContDiff ℝ ∞ (fun x ↦ W t x i j))
    (hW_c1 : ∀ i j, ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ W p.1 p.2 i j))
    (hW_bdd : ∀ t ≥ 0, IsUniformlyBoundedMatrixField (W t) Set.univ b₁ b₂)
    {Y : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    (hY_cont : ∀ t ≥ 0, Continuous (Y t))
    {lam : ℝ} (hlam : 0 < lam)
    (hLMI : ∀ t ≥ 0, ∀ z μ,
      -matrixTotalDeriv W t z (F t z μ) +
        coordJacobian (fun x ↦ F t x μ) z * W t z +
        W t z * (coordJacobian (fun x ↦ F t x μ) z)ᵀ +
        coordJacobian (fun u ↦ F t z u) μ * Y t z +
        (Y t z)ᵀ * (coordJacobian (fun u ↦ F t z u) μ)ᵀ + (2 * lam) • W t z ≤ 0)
    {χStar χ : ℝ → EuclideanSpace ℝ (Fin n)} {μStar μ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hχStar : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt χStar (F t (χStar t) (μStar t)) (Ici 0) t)
    (hχ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt χ (F t (χ t) (μ t)) (Ici 0) t)
    (hμ : ∀ t (ht : t ∈ Ici (0 : ℝ)),
      let M := fun z ↦ (W t z)⁻¹
      let hM_smooth := fun i j ↦ TauCeti.Manifold.contDiff_matrix_inv_entry (hW_smooth t ht)
        (fun x ↦ ((hW_bdd t ht).posDef (mem_univ x)).det_pos.ne') i j
      μ t = pathIntegralControlPath (fun z ↦ Y t z * M z)
        (Classical.choose (exists_isMinimizingMatrixGeodesic hM_smooth (hW_bdd t ht).inv
          (χStar t) (χ t))) (μStar t) 1) :
    IsGloballyExpStableAt χ χStar (Real.sqrt (b₂ / b₁)) lam :=
  vccm_exponential_stability_of_dualLMI hF_c1 hW_smooth hW_c1 hW_bdd hY_cont hlam hLMI hχStar hχ
    fun t ht ↦
      let hM_s := fun i j ↦ TauCeti.Manifold.contDiff_matrix_inv_entry (hW_smooth t ht)
        (fun x ↦ ((hW_bdd t ht).posDef (mem_univ x)).det_pos.ne') i j
      ⟨_, (Classical.choose_spec (exists_isMinimizingMatrixGeodesic hM_s (hW_bdd t ht).inv
        (χStar t) (χ t))).1, hμ t ht⟩

/-- **State-Independent Dual-Metric VCCM Exponential Stability**: when `W₀ : ℝ → Matrix (Fin n)
(Fin n) ℝ` depends only on time `t` (`C¹` in `t`, no `C^∞` assumption needed), straight-line
feedback `μ t = μStar t + straightLineFeedback (fun z ↦ Y t z * (W₀ t)⁻¹) (χStar t) (χ t)`
exponentially stabilizes `χ` to `χStar`. -/
theorem vccm_exponential_stability_of_dualLMI_const_metric {n m : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hF_c1 : ∀ t ≥ 0, ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ F t p.1 p.2))
    {W₀ : ℝ → Matrix (Fin n) (Fin n) ℝ} {b₁ b₂ : ℝ}
    (hW_c1 : ∀ i j, ContDiff ℝ 1 (fun t : ℝ ↦ W₀ t i j))
    (hW_bdd : ∀ t ≥ 0, IsUniformlyBoundedMatrixField (fun _ : EuclideanSpace ℝ (Fin n) ↦ W₀ t)
      Set.univ b₁ b₂)
    {Y : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    (hY_cont : ∀ t ≥ 0, Continuous (Y t))
    {lam : ℝ} (hlam : 0 < lam)
    (hLMI : ∀ t ≥ 0, ∀ z μ,
      -(Matrix.of fun i j ↦ deriv (fun s ↦ W₀ s i j) t) +
        coordJacobian (fun x ↦ F t x μ) z * W₀ t +
        W₀ t * (coordJacobian (fun x ↦ F t x μ) z)ᵀ +
        coordJacobian (fun u ↦ F t z u) μ * Y t z +
        (Y t z)ᵀ * (coordJacobian (fun u ↦ F t z u) μ)ᵀ + (2 * lam) • W₀ t ≤ 0)
    {χStar χ : ℝ → EuclideanSpace ℝ (Fin n)} {μStar μ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hχStar : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt χStar (F t (χStar t) (μStar t)) (Ici 0) t)
    (hχ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt χ (F t (χ t) (μ t)) (Ici 0) t)
    (hμ : ∀ t ∈ Ici (0 : ℝ),
      μ t = μStar t + straightLineFeedback (fun z ↦ Y t z * (W₀ t)⁻¹) (χStar t) (χ t)) :
    IsGloballyExpStableAt χ χStar (Real.sqrt (b₂ / b₁)) lam := by
  let W : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun t _ ↦ W₀ t
  have hW_smooth : ∀ t ≥ 0, ∀ i j, ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin n) ↦ W₀ t i j) :=
    fun _ _ _ _ ↦ contDiff_const
  have hW_joint : ∀ i j, ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ W₀ p.1 i j) :=
    fun i j ↦ (hW_c1 i j).comp contDiff_fst
  have hderiv_eq : ∀ t x v, matrixTotalDeriv W t x v =
      Matrix.of fun i j ↦ deriv (fun s ↦ W₀ s i j) t := fun t x v ↦ by
    ext i j; simp only [matrixTotalDeriv_def, Matrix.of_apply, W]
    have h1d : HasDerivAt (fun s ↦ W₀ s i j) (deriv (fun s ↦ W₀ s i j) t) t :=
      ((hW_c1 i j).differentiable one_ne_zero t).hasDerivAt
    have hfd := h1d.comp_hasFDerivAt (t, x)
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin n)))
    rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ W₀ p.1 i j) =
      (fun s ↦ W₀ s i j) ∘ Prod.fst from rfl, hfd.fderiv]; simp [smul_apply]
  refine vccm_exponential_stability_of_dualLMI hF_c1 hW_smooth hW_joint hW_bdd hY_cont hlam
    (fun t ht z μ ↦ by have h := hLMI t ht z μ; rwa [← hderiv_eq t z (F t z μ)] at h)
    hχStar hχ fun t ht ↦ ?_
  refine ⟨fun s ↦ χStar t + s • (χ t - χStar t),
    (isMinimizingMatrixGeodesic_lineMap_of_const ((hW_bdd t ht).posDef (mem_univ 0)).inv
      (χStar t) (χ t)).1, ?_⟩
  rw [hμ t ht, pathIntegralControlPath_lineMap_one ((hY_cont t ht).matrix_mul continuous_const)]

private lemma contDiff_cubic_fin1 :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦
      WithLp.toLp 2 (fun i : Fin 1 ↦ (x i) ^ 3)) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.contDiff).comp
    (contDiff_pi.mpr fun i ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) i).contDiff).pow 3)

private lemma hasFDerivAt_cubic_fin1 (z : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦
        WithLp.toLp 2 (fun i : Fin 1 ↦ (x i) ^ 3))
      ((3 * (z 0) ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) z := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hs : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      WithLp.toLp 2 (fun i : Fin 1 ↦ (x i) ^ 3)) = fun x ↦ ((x 0) ^ 3) • e₀ := by
    ext x i; fin_cases i; simp [e₀]
  rw [hs]
  have hscalar := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt (x := z)).pow 3
  refine (hscalar.smul_const e₀).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  ext i; fin_cases i; simp [e₀, smul_apply]

/-- Nonlinear 1D cubic VCCM stabilization witness (`x' = -x - x^3 + μ`) with `W = 1`, `Y = 0`,
showing global exponential convergence of `χ` to any trajectory `χStar` via
`vccm_exponential_stability_of_dualLMI_const_metric`. -/
theorem vccm_cubic_bernoulli_witness
    {χStar χ : ℝ → EuclideanSpace ℝ (Fin 1)} {μStar μ : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hχStar : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt χStar
      (-χStar t - WithLp.toLp 2 (fun i ↦ (χStar t i) ^ 3) + μStar t) (Ici 0) t)
    (hχ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt χ
      (-χ t - WithLp.toLp 2 (fun i ↦ (χ t i) ^ 3) + μ t) (Ici 0) t)
    (hμ : ∀ t ∈ Ici (0 : ℝ), μ t = μStar t) :
    IsGloballyExpStableAt χ χStar 1 1 := by
  let F : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ x u ↦ -x - WithLp.toLp 2 (fun i ↦ (x i) ^ 3) + u
  let W₀ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let Y : ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
  have hF_c1 : ∀ t ≥ 0, ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ F t p.1 p.2) :=
    fun _ _ ↦ (contDiff_fst.neg.sub (contDiff_cubic_fin1.comp contDiff_fst)).add contDiff_snd
  have hW_bdd : ∀ t ≥ 0, IsUniformlyBoundedMatrixField
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ W₀ t) Set.univ 1 1 := fun _ _ ↦ by
    rw [isUniformlyBoundedMatrixField_iff]
    exact ⟨zero_lt_one, le_rfl, fun _ _ ↦ ⟨Matrix.isSymm_one, fun v ↦ by
      simp only [W₀, Matrix.one_mulVec, one_mul, le_refl, and_self]⟩⟩
  have hLMI : ∀ t ≥ 0, ∀ z u,
      -(Matrix.of fun i j ↦ deriv (fun s ↦ W₀ s i j) t) +
        coordJacobian (fun x ↦ F t x u) z * W₀ t +
        W₀ t * (coordJacobian (fun x ↦ F t x u) z)ᵀ +
        coordJacobian (fun v ↦ F t z v) u * Y t z +
        (Y t z)ᵀ * (coordJacobian (fun v ↦ F t z v) u)ᵀ + (2 * (1 : ℝ)) • W₀ t ≤ 0 := by
    intro t _ z u
    have hder : (Matrix.of fun i j ↦ deriv (fun s ↦ W₀ s i j) t) = 0 := by ext i j; simp [W₀]
    have hf : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ F t x u) _ z :=
      (((hasFDerivAt_id z).neg.sub (hasFDerivAt_cubic_fin1 z)).add (hasFDerivAt_const u z))
    have hjac : coordJacobian (fun x ↦ F t x u) z =
        Matrix.of fun _ _ ↦ -(1 + 3 * (z 0) ^ 2) := by
      ext i j; fin_cases i; fin_cases j
      rw [coordJacobian_def, hf.fderiv]
      simp [sub_apply, neg_apply, smul_apply, PiLp.single_apply]
      ring
    rw [hder, hjac, Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext i j; fin_cases i; fin_cases j; simp [W₀, Y]
    · simp only [W₀, Y, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.transpose_zero, add_zero, neg_zero, zero_add, Matrix.smul_apply, smul_eq_mul,
        Matrix.add_apply, Matrix.one_apply_eq, Fin.sum_univ_one, Fin.isValue, Matrix.mulVec,
        dotProduct, Matrix.of_apply, Matrix.transpose_apply]
      nlinarith [sq_nonneg (z 0 * v 0)]
  have hμ' : ∀ t ∈ Ici (0 : ℝ),
      μ t = μStar t + straightLineFeedback (fun z ↦ Y t z * (W₀ t)⁻¹) (χStar t) (χ t) :=
    fun t ht ↦ by ext i; simp [Y, straightLineFeedback_def, hμ t ht, Matrix.mulVec]
  have hres := vccm_exponential_stability_of_dualLMI_const_metric (F := F) hF_c1
    (W₀ := W₀) (fun _ _ ↦ contDiff_const) hW_bdd (Y := Y) (fun _ _ ↦ continuous_const)
    zero_lt_one hLMI hχStar hχ hμ'
  rwa [div_self one_ne_zero, Real.sqrt_one] at hres

end Dynamics

end
