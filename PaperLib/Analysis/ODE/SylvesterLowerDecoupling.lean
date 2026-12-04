module

public import PaperLib.Analysis.ODE.KokotovicTransform
public import PaperLib.Analysis.ODE.UniformHurwitzPropagator
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Uniform $C^1$ Bounds, Fast Matrix Propagators, and Lower Differential Sylvester Decoupling

Contraction-mapping solution of the lower differential Sylvester equation
$$\varepsilon \dot L_\varepsilon(t) = D(t) L_\varepsilon(t) - C(t)
  - \varepsilon L_\varepsilon(t)\bigl(A(t) - B(t) L_\varepsilon(t)\bigr),
  \qquad t \in [t_0, +\infty),$$
for singularly perturbed linear time-varying systems under bounded $C^1$ coefficients and a uniform
Hurwitz spectral gap $\mathrm{Re}\,\lambda(D(t)) \le -c_1 < 0$ (Kokotović, Khalil, and O'Reilly,
*Singular Perturbation Methods in Control: Analysis and Design*, SIAM, 1999, Chapter 5, §5.3;
Chang, *SIAM J. Math. Anal.* 3 (1972), 520–526):

1. **Inverse norm bound and derivative estimates (`ODE.uniform_inv_bound_on_Ici`,
   `ODE.hasDerivWithinAt_matrix_inv_on_Ici`)**:
   using `PaperLib.Optimization.norm_rectToEuclideanCLM` for the $\ell^2$ matrix operator norm
   `‖Q‖`, compactness bound `‖D(t)⁻¹‖ ≤ M_inv` on $[t_0, +\infty)$, and differentiability of
   $t \mapsto D(t)^{-1}$ with derivative $-D(t)^{-1} D'(t) D(t)^{-1}$.
2. **Matrix-valued fast propagator (`ODE.fastMatrixPropagator`)**:
   lifting `TauCeti.linearPropagator` of the clamped fast generator
   $\varepsilon^{-1} D(\max(r, t_0))$ via `Matrix.toEuclideanCLM` to a matrix-valued
   two-parameter propagator satisfying the cocycle identities, left/right ODEs, and uniform decay
   $\|\Phi_\varepsilon(t, s)\| \le K_1 e^{-(\alpha_1/\varepsilon)(t - s)}$.
3. **Lower Sylvester Banach contraction (`ODE.exists_lower_sylvester_decoupling_on_Ici`)**:
   reforming $W_\varepsilon = L_\varepsilon - D^{-1} C$ as a fixed point of the
   variation-of-constants Volterra operator on the closed unit ball of bounded continuous matrix
   functions on $[t_0, +\infty)$, proving $O(\varepsilon)$ uniform approximation and $C^1$
   differential satisfaction, plus a concrete $1 \times 1$ coupled witness
   (`ODE.exists_lower_sylvester_decoupling_fin_one`).

## Main declarations

- `ODE.uniform_inv_bound_on_Ici`, `ODE.hasDerivWithinAt_matrix_inv_on_Ici`
- `ODE.fastMatrixPropagator`, `ODE.fastMatrixPropagator_self`, `ODE.fastMatrixPropagator_mul`,
  `ODE.continuous_fastMatrixPropagator`, `ODE.hasDerivAt_fastMatrixPropagator_left`,
  `ODE.hasDerivAt_fastMatrixPropagator_right`,
  `ODE.exists_uniform_fastMatrixPropagator_decay_on_Ici`
- `ODE.exists_lower_sylvester_decoupling_on_Ici`, `ODE.exists_lower_sylvester_decoupling_fin_one`
-/

public section

open Filter Matrix Polynomial Set
open scoped BoundedContinuousFunction Matrix.Norms.L2Operator NNReal Topology

namespace ODE

/-! ### 1. L2-Operator Norm, Uniform Matrix Inverse Bound, and Inverse Derivative -/

section MatrixCalculus

private noncomputable def rectMatMulBL (l m n : ℕ) :
    Matrix (Fin l) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin l) (Fin n) ℝ :=
  (LinearMap.mk₂ ℝ (· * ·) Matrix.add_mul Matrix.smul_mul Matrix.mul_add
      fun c A B ↦ Matrix.mul_smul A c B).mkContinuous₂ 1 fun A B ↦ by
    change ‖A * B‖ ≤ 1 * ‖A‖ * ‖B‖
    rw [one_mul]
    exact Matrix.l2_opNorm_mul A B

private lemma rectMatMulBL_apply {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    rectMatMulBL l m n A B = A * B :=
  rfl

private lemma continuous_rectMatMul {l m n : ℕ}
    {α : Type*} [TopologicalSpace α]
    {f : α → Matrix (Fin l) (Fin m) ℝ} {g : α → Matrix (Fin m) (Fin n) ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ f x * g x) :=
  hf.matrix_mul hg

private lemma continuousOn_rectMatMul {l m n : ℕ}
    {s : Set ℝ}
    {f : ℝ → Matrix (Fin l) (Fin m) ℝ} {g : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ f x * g x) s :=
  (rectMatMulBL l m n).continuous₂.comp_continuousOn (hf.prodMk hg)

private lemma abs_entry_le_l2OpNorm {m n : ℕ}
    (Q : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    |Q i j| ≤ ‖Q‖ := by
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  have hej_norm : ‖ej‖ = 1 := by simp [ej, PiLp.norm_single]
  have hcoord : (PaperLib.Optimization.rectToEuclideanCLM Q ej).ofLp i = Q i j := by
    simp [ej, PaperLib.Optimization.rectToEuclideanCLM_apply, Matrix.toLpLin_apply]
  calc |Q i j|
      = ‖(PaperLib.Optimization.rectToEuclideanCLM Q ej).ofLp i‖ := by
          rw [hcoord, Real.norm_eq_abs]
    _ ≤ ‖PaperLib.Optimization.rectToEuclideanCLM Q ej‖ :=
          PiLp.norm_apply_le (PaperLib.Optimization.rectToEuclideanCLM Q ej) i
    _ ≤ ‖PaperLib.Optimization.rectToEuclideanCLM Q‖ * ‖ej‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖Q‖ := by rw [hej_norm, mul_one, PaperLib.Optimization.norm_rectToEuclideanCLM]

private lemma continuous_matrix_entry {m n : ℕ} (i : Fin m) (j : Fin n) :
    Continuous (fun Q : Matrix (Fin m) (Fin n) ℝ ↦ Q i j) := by
  refine continuous_iff_continuousAt.mpr fun Q ↦
    Metric.continuousAt_iff.mpr fun δ hδ ↦ ⟨δ, hδ, fun {R} hdist ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hdist
  exact (abs_entry_le_l2OpNorm (R - Q) i j).trans_lt hdist

private lemma continuous_matrix_det {n : ℕ} :
    Continuous (fun Q : Matrix (Fin n) (Fin n) ℝ ↦ Q.det) := by
  simp only [Matrix.det_apply]
  refine continuous_finsetSum _ fun σ _ ↦ ?_
  refine Continuous.const_smul ?_ _
  exact continuous_finsetProd _ fun i _ ↦ continuous_matrix_entry (σ i) i

private lemma continuous_matrix_adjugate {n : ℕ} :
    Continuous (fun Q : Matrix (Fin n) (Fin n) ℝ ↦ Q.adjugate) := by
  have hentry : ∀ i j : Fin n, Continuous (fun Q : Matrix (Fin n) (Fin n) ℝ ↦ Q.adjugate i j) := by
    intro i j
    simp only [Matrix.adjugate_apply, Matrix.det_apply]
    refine continuous_finsetSum _ fun σ _ ↦ ?_
    refine Continuous.const_smul ?_ _
    refine continuous_finsetProd _ fun k _ ↦ ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact continuous_const
    · exact continuous_matrix_entry (σ k) k
  have hpi : Continuous (fun R : Matrix (Fin n) (Fin n) ℝ ↦ fun i j ↦ R.adjugate i j) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ hentry i j
  let ofCLM : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun f ↦ Matrix.of f
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  exact ofCLM.continuous.comp hpi

/-- **Uniform nonsingularity and $\ell^2$ inverse norm bound on $[t_0, +\infty)$**:
if $D : \mathbb{R} \to M_{n_f}(\mathbb{R})$ is uniformly bounded (`‖D t‖ ≤ M_D`) and uniformly
Hurwitz with spectral gap $c_1 > 0$ on $[t_0, +\infty)$, then `D t` has unit determinant for all
$t \ge t_0$ and admits a uniform inverse operator-norm bound `‖(D t)⁻¹‖ ≤ M_inv`. -/
theorem uniform_inv_bound_on_Ici {n_f : ℕ}
    {D : ℝ → Matrix (Fin n_f) (Fin n_f) ℝ} {t₀ M_D c₁ : ℝ}
    (hc₁ : 0 < c₁)
    (hD_ub : ∀ t ∈ Ici t₀, ‖D t‖ ≤ M_D)
    (hD_gap : ∀ t ∈ Ici t₀, ∀ z : ℂ, aeval z (D t).charpoly = 0 → z.re ≤ -c₁) :
    (∀ t ∈ Ici t₀, IsUnit (D t).det) ∧
      ∃ M_inv : ℝ, 0 ≤ M_inv ∧ ∀ t ∈ Ici t₀, ‖(D t)⁻¹‖ ≤ M_inv := by
  have hunit : ∀ t ∈ Ici t₀, IsUnit (D t).det := fun t ht ↦ by
    have hdet_ne : (D t).det ≠ 0 := by
      intro h0
      have hz0 : aeval (0 : ℂ) (D t).charpoly = 0 := by
        rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly]
        simp only [map_zero, zero_sub, Matrix.det_neg]
        have hmap_det : ((D t).map (algebraMap ℝ ℂ)).det = algebraMap ℝ ℂ (D t).det :=
          (RingHom.map_det (algebraMap ℝ ℂ) (D t)).symm
        rw [hmap_det, h0, map_zero, mul_zero]
      have hre := hD_gap t ht 0 hz0
      simp at hre
      linarith
    exact isUnit_iff_ne_zero.mpr hdet_ne
  refine ⟨hunit, ?_⟩
  have hdet_lb : ∀ t ∈ Ici t₀, c₁ ^ n_f ≤ |(D t).det| := fun t ht ↦ by
    let DC : Matrix (Fin n_f) (Fin n_f) ℂ := (D t).map (algebraMap ℝ ℂ)
    have hdet_eq : ‖DC.det‖ = |(D t).det| := by
      have hmap : DC.det = algebraMap ℝ ℂ (D t).det :=
        (RingHom.map_det (algebraMap ℝ ℂ) (D t)).symm
      rw [hmap]
      exact Complex.norm_real (D t).det
    rw [← hdet_eq, Matrix.det_eq_prod_roots_charpoly]
    have hsplits : DC.charpoly.Splits := IsAlgClosed.splits DC.charpoly
    have hcard : DC.charpoly.roots.card = n_f := by
      rw [← hsplits.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hroot_lb : ∀ z ∈ DC.charpoly.roots, c₁ ≤ ‖z‖ := fun z hz ↦ by
      have hne : DC.charpoly ≠ 0 := (Matrix.charpoly_monic DC).ne_zero
      have heval : DC.charpoly.eval z = 0 := (Polynomial.mem_roots hne).mp hz
      have haeval : aeval z (D t).charpoly = 0 := by
        rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map]
        exact heval
      have hre : z.re ≤ -c₁ := hD_gap t ht z haeval
      calc c₁ ≤ -z.re := by linarith
        _ ≤ |z.re| := le_abs_self (-z.re) |> fun h ↦ by simpa [abs_neg] using h
        _ ≤ ‖z‖ := Complex.abs_re_le_norm z
    have hnorm_prod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map norm).prod := fun s ↦
      Multiset.induction_on s (by simp) fun a r ih ↦ by simp [ih]
    rw [hnorm_prod]
    have hcard_map : (DC.charpoly.roots.map norm).card = n_f := by simp [hcard]
    have hpow_le : ∀ s : Multiset ℝ, (∀ r ∈ s, c₁ ≤ r) → c₁ ^ s.card ≤ s.prod := fun s ↦
      Multiset.induction_on s (by simp) fun a r ih hall ↦ by
        simp only [Multiset.card_cons, pow_succ', Multiset.prod_cons]
        have ha : c₁ ≤ a := hall a (Multiset.mem_cons_self a r)
        have hr : c₁ ^ r.card ≤ r.prod := ih fun x hx ↦ hall x (Multiset.mem_cons_of_mem hx)
        exact mul_le_mul ha hr (pow_nonneg hc₁.le _) (hc₁.le.trans ha)
    calc c₁ ^ n_f
        = c₁ ^ (DC.charpoly.roots.map norm).card := by rw [hcard_map]
      _ ≤ (DC.charpoly.roots.map norm).prod := hpow_le _ fun r hr ↦ by
          obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr
          exact hroot_lb z hz
  let ball : Set (Matrix (Fin n_f) (Fin n_f) ℝ) := Metric.closedBall 0 M_D
  let S : Set (Matrix (Fin n_f) (Fin n_f) ℝ) := ball ∩ {Q | c₁ ^ n_f ≤ |Q.det|}
  have hball_compact : IsCompact ball := isCompact_closedBall 0 M_D
  have hdet_closed : IsClosed {Q : Matrix (Fin n_f) (Fin n_f) ℝ | c₁ ^ n_f ≤ |Q.det|} :=
    isClosed_le continuous_const (continuous_abs.comp continuous_matrix_det)
  have hS_compact : IsCompact S :=
    hball_compact.of_isClosed_subset (hball_compact.isClosed.inter hdet_closed)
      Set.inter_subset_left
  let invNorm : Matrix (Fin n_f) (Fin n_f) ℝ → ℝ := fun Q ↦ ‖Q.det⁻¹ • Q.adjugate‖
  have hinv_cont : ContinuousOn invNorm S := by
    have hdet_ne : ∀ Q ∈ S, Q.det ≠ 0 := fun Q hQ h0 ↦ by
      have hpos : 0 < c₁ ^ n_f := pow_pos hc₁ n_f
      have hle : c₁ ^ n_f ≤ |Q.det| := hQ.2
      rw [h0, abs_zero] at hle
      linarith
    have hdet_inv : ContinuousOn (fun Q : Matrix (Fin n_f) (Fin n_f) ℝ ↦ Q.det⁻¹) S :=
      continuous_matrix_det.continuousOn.inv₀ hdet_ne
    exact (hdet_inv.smul continuous_matrix_adjugate.continuousOn).norm
  obtain ⟨C_ub, hC_ub⟩ := hS_compact.exists_bound_of_continuousOn hinv_cont
  refine ⟨max C_ub 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have hmem : D t ∈ S := ⟨mem_closedBall_zero_iff.mpr (hD_ub t ht), hdet_lb t ht⟩
  have hinv_eq : (D t)⁻¹ = (D t).det⁻¹ • (D t).adjugate := by
    rw [Matrix.inv_def, Ring.inverse_of_isUnit (hunit t ht)]
    ext i j
    simp [Units.val_inv_eq_inv_val, IsUnit.unit_spec]
  calc ‖(D t)⁻¹‖
      = invNorm (D t) := by dsimp [invNorm]; rw [hinv_eq]
    _ ≤ ‖invNorm (D t)‖ := le_abs_self _ |> fun h ↦ by rwa [Real.norm_eq_abs]
    _ ≤ C_ub := hC_ub (D t) hmem
    _ ≤ max C_ub 0 := le_max_left _ _

/-- **Continuity and within-derivative of the matrix inverse $t \mapsto D(t)^{-1}$ on
$[t_0, +\infty)$**:
under uniform inverse and derivative bounds on $[t_0, +\infty)$, $t \mapsto D(t)^{-1}$ is
continuous on $[t_0, +\infty)$ and satisfies
`HasDerivWithinAt (fun r ↦ (D r)⁻¹) (-(D t)⁻¹ * D' t * (D t)⁻¹) (Ici t₀) t` at every
$t \in [t_0, +\infty)$. -/
theorem hasDerivWithinAt_matrix_inv_on_Ici {n_f : ℕ}
    {D D' : ℝ → Matrix (Fin n_f) (Fin n_f) ℝ} {t₀ M_inv M_D' : ℝ}
    (hD_unit : ∀ t ∈ Ici t₀, IsUnit (D t).det)
    (hD_inv_ub : ∀ t ∈ Ici t₀, ‖(D t)⁻¹‖ ≤ M_inv)
    (hD'_ub : ∀ t ∈ Ici t₀, ‖D' t‖ ≤ M_D')
    (hD_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt D (D' t) (Ici t₀) t) :
    ContinuousOn (fun t ↦ (D t)⁻¹) (Ici t₀) ∧
      ∀ t ∈ Ici t₀, HasDerivWithinAt (fun r ↦ (D r)⁻¹) (-(D t)⁻¹ * D' t * (D t)⁻¹) (Ici t₀) t := by
  have hdiff_id : ∀ r ∈ Ici t₀, ∀ t ∈ Ici t₀,
      (D r)⁻¹ - (D t)⁻¹ = -(D r)⁻¹ * (D r - D t) * (D t)⁻¹ := fun r hr t ht ↦ by
    have hDr : (D r)⁻¹ * D r = 1 := Matrix.nonsing_inv_mul (D r) (hD_unit r hr)
    have hDt : D t * (D t)⁻¹ = 1 := Matrix.mul_nonsing_inv (D t) (hD_unit t ht)
    calc (D r)⁻¹ - (D t)⁻¹
        = (D r)⁻¹ * (D t * (D t)⁻¹) - ((D r)⁻¹ * D r) * (D t)⁻¹ := by
          rw [hDt, hDr, mul_one, one_mul]
      _ = -(D r)⁻¹ * (D r - D t) * (D t)⁻¹ := by
          simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
          abel
  have hinv_diff_le : ∀ r ∈ Ici t₀, ∀ t ∈ Ici t₀,
      ‖(D r)⁻¹ - (D t)⁻¹‖ ≤ (M_inv * M_inv) * ‖D r - D t‖ := fun r hr t ht ↦ by
    rw [hdiff_id r hr t ht]
    have hDr : ‖-(D r)⁻¹‖ ≤ M_inv := by simpa [norm_neg] using hD_inv_ub r hr
    have hDt : ‖(D t)⁻¹‖ ≤ M_inv := hD_inv_ub t ht
    have hnn : 0 ≤ M_inv := (norm_nonneg _).trans hDt
    calc ‖-(D r)⁻¹ * (D r - D t) * (D t)⁻¹‖
        ≤ ‖-(D r)⁻¹ * (D r - D t)‖ * ‖(D t)⁻¹‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖-(D r)⁻¹‖ * ‖D r - D t‖) * ‖(D t)⁻¹‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (M_inv * ‖D r - D t‖) * M_inv :=
          mul_le_mul (mul_le_mul_of_nonneg_right hDr (norm_nonneg _)) hDt
            (norm_nonneg _) (by positivity)
      _ = (M_inv * M_inv) * ‖D r - D t‖ := by ring
  have hinv_cont : ContinuousOn (fun t ↦ (D t)⁻¹) (Ici t₀) := by
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro δ hδ
    have hDt : 0 ≤ M_inv := (norm_nonneg _).trans (hD_inv_ub t ht)
    have hcont_t : ContinuousWithinAt D (Ici t₀) t := (hD_deriv t ht).continuousWithinAt
    rw [Metric.continuousWithinAt_iff] at hcont_t
    obtain ⟨η, hη, hD_close⟩ := hcont_t (δ / (M_inv * M_inv + 1)) (by positivity)
    refine ⟨η, hη, fun {r} hr hdist ↦ ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    have hD_lt : ‖D r - D t‖ < δ / (M_inv * M_inv + 1) := by
      simpa [dist_eq_norm] using hD_close hr hdist
    calc ‖(D r)⁻¹ - (D t)⁻¹‖
        ≤ (M_inv * M_inv) * ‖D r - D t‖ := hinv_diff_le r hr t ht
      _ ≤ (M_inv * M_inv) * (δ / (M_inv * M_inv + 1)) :=
          mul_le_mul_of_nonneg_left hD_lt.le (by positivity)
      _ < (M_inv * M_inv + 1) * (δ / (M_inv * M_inv + 1)) := by
          gcongr; linarith
      _ = δ := mul_div_cancel₀ _ (by positivity)
  refine ⟨hinv_cont, fun t ht ↦ ?_⟩
  rw [hasDerivWithinAt_iff_isLittleO]
  have hD_o : (fun r ↦ D r - D t - (r - t) • D' t) =o[𝓝[Ici t₀] t] fun r ↦ r - t :=
    hasDerivWithinAt_iff_isLittleO.mp (hD_deriv t ht)
  have hDt_nn : 0 ≤ M_inv := (norm_nonneg _).trans (hD_inv_ub t ht)
  have hD't_nn : 0 ≤ M_D' := (norm_nonneg _).trans (hD'_ub t ht)
  have hsplit : ∀ r ∈ Ici t₀,
      (D r)⁻¹ - (D t)⁻¹ - (r - t) • (-(D t)⁻¹ * D' t * (D t)⁻¹) =
        -(D r)⁻¹ * (D r - D t - (r - t) • D' t) * (D t)⁻¹ +
          (-((D r)⁻¹ - (D t)⁻¹) * ((r - t) • D' t) * (D t)⁻¹) := fun r hr ↦ by
    conv_lhs => rw [hdiff_id r hr t ht]
    simp only [sub_eq_add_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_add, smul_neg, neg_add, neg_neg]
    abel
  have ho1 :
      (fun r ↦ -(D r)⁻¹ * (D r - D t - (r - t) • D' t) * (D t)⁻¹) =o[𝓝[Ici t₀] t]
        fun r ↦ r - t := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hbound := (Asymptotics.isLittleO_iff.mp hD_o) (by positivity : 0 < c / (M_inv * M_inv + 1))
    filter_upwards [self_mem_nhdsWithin, hbound] with r hr_mem hr_o
    have hDr : ‖-(D r)⁻¹‖ ≤ M_inv := by simpa [norm_neg] using hD_inv_ub r hr_mem
    have hDt : ‖(D t)⁻¹‖ ≤ M_inv := hD_inv_ub t ht
    calc ‖-(D r)⁻¹ * (D r - D t - (r - t) • D' t) * (D t)⁻¹‖
        ≤ ‖-(D r)⁻¹‖ * ‖D r - D t - (r - t) • D' t‖ * ‖(D t)⁻¹‖ := by
          exact (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ M_inv * (c / (M_inv * M_inv + 1) * ‖r - t‖) * M_inv := by
          refine mul_le_mul (mul_le_mul hDr hr_o (norm_nonneg _) hDt_nn) hDt (norm_nonneg _)
            (by positivity)
      _ = (M_inv * M_inv / (M_inv * M_inv + 1)) * (c * ‖r - t‖) := by ring
      _ ≤ 1 * (c * ‖r - t‖) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_one (by positivity)]
          linarith
      _ = c * ‖r - t‖ := one_mul _
  have ho2 :
      (fun r ↦ -((D r)⁻¹ - (D t)⁻¹) * ((r - t) • D' t) * (D t)⁻¹) =o[𝓝[Ici t₀] t]
        fun r ↦ r - t := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hcont_t := Metric.continuousWithinAt_iff.mp (hinv_cont t ht)
    obtain ⟨η, hη, hclose⟩ := hcont_t (c / (M_D' * M_inv + 1)) (by positivity)
    filter_upwards [inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hη))] with r ⟨hr_mem, hr_ball⟩
    have hinv_lt : ‖(D r)⁻¹ - (D t)⁻¹‖ < c / (M_D' * M_inv + 1) := by
      simpa [dist_eq_norm] using hclose hr_mem (Metric.mem_ball.mp hr_ball)
    have hDt : ‖(D t)⁻¹‖ ≤ M_inv := hD_inv_ub t ht
    have hD't : ‖D' t‖ ≤ M_D' := hD'_ub t ht
    calc ‖-((D r)⁻¹ - (D t)⁻¹) * ((r - t) • D' t) * (D t)⁻¹‖
        ≤ ‖-((D r)⁻¹ - (D t)⁻¹)‖ * ‖(r - t) • D' t‖ * ‖(D t)⁻¹‖ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ = ‖(D r)⁻¹ - (D t)⁻¹‖ * (‖r - t‖ * ‖D' t‖) * ‖(D t)⁻¹‖ := by
          rw [norm_neg, norm_smul]
      _ ≤ (c / (M_D' * M_inv + 1)) * (‖r - t‖ * M_D') * M_inv := by
          refine mul_le_mul (mul_le_mul hinv_lt.le (mul_le_mul_of_nonneg_left hD't (norm_nonneg _))
            (by positivity) (by positivity)) hDt (norm_nonneg _) (by positivity)
      _ = (M_D' * M_inv / (M_D' * M_inv + 1)) * (c * ‖r - t‖) := by ring
      _ ≤ 1 * (c * ‖r - t‖) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_one (by positivity)]
          linarith
      _ = c * ‖r - t‖ := one_mul _
  refine (ho1.add ho2).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (hsplit r hr).symm

end MatrixCalculus

/-! ### 2. Fast Matrix Propagator on $[t_0, +\infty)$ -/

section FastMatrixPropagator

/-- Matrix-valued two-parameter fast propagator obtained by lifting `TauCeti.linearPropagator` of
the clamped fast generator `r ↦ ε⁻¹ • D (max r t₀)` through `Matrix.toEuclideanCLM`. -/
@[expose] noncomputable def fastMatrixPropagator {n : ℕ}
    (D : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ ε t s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
    (TauCeti.linearPropagator
      (fun r ↦ ε⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀))) t s)

theorem fastMatrixPropagator_def {n : ℕ}
    (D : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ ε t s : ℝ) :
    fastMatrixPropagator D t₀ ε t s =
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
        (TauCeti.linearPropagator
          (fun r ↦ ε⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀))) t s) :=
  rfl

private noncomputable def toEuclideanCLMSymmCLM (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T ↦ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm T
      map_add' := fun T₁ T₂ ↦ map_add _ T₁ T₂
      map_smul' := fun c T ↦ map_smul _ c T }

private lemma toEuclideanCLMSymmCLM_apply {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    toEuclideanCLMSymmCLM n T = (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm T :=
  rfl

private lemma continuous_clm_clamp_of_deriv {n : ℕ}
    {D D' : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ M_D' : ℝ}
    (hD'_ub : ∀ t ∈ Ici t₀, ‖D' t‖ ≤ M_D')
    (hD_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt D (D' t) (Ici t₀) t) :
    ContinuousOn (fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀))) univ ∧
      Continuous (fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀))) := by
  have hMD' : 0 ≤ M_D' := (norm_nonneg (D' t₀)).trans (hD'_ub t₀ le_rfl)
  have hD_lip : ∀ t ∈ Ici t₀, ∀ s ∈ Ici t₀, ‖D t - D s‖ ≤ M_D' * |t - s| := by
    intro t ht s hs
    simpa only [Real.norm_eq_abs] using
      (convex_Ici t₀).norm_image_sub_le_of_norm_hasDerivWithin_le hD_deriv hD'_ub hs ht
  have hclamp_lip : ∀ t s : ℝ,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max t t₀)) -
          Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max s t₀))‖ ≤ M_D' * |t - s| := by
    intro t s
    rw [← map_sub, Matrix.l2_opNorm_toEuclideanCLM]
    have hmax : |max t t₀ - max s t₀| ≤ |t - s| := by
      have hl : LipschitzWith (max 1 0) (fun r : ℝ ↦ max r t₀) :=
        LipschitzWith.id.max (LipschitzWith.const t₀)
      simpa [Real.dist_eq] using hl.dist_le_mul t s
    exact (hD_lip (max t t₀) (le_max_right _ _) (max s t₀) (le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_left hmax hMD')
  have hcont : Continuous (fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀))) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ Metric.continuousAt_iff.mpr fun δ hδ ↦ ?_
    refine ⟨δ / (M_D' + 1), by positivity, fun {r} hdist ↦ ?_⟩
    rw [dist_eq_norm]
    have habs : |r - t| < δ / (M_D' + 1) := by simpa [Real.dist_eq] using hdist
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀)) -
            Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max t t₀))‖
        ≤ M_D' * |r - t| := hclamp_lip r t
      _ ≤ M_D' * (δ / (M_D' + 1)) := mul_le_mul_of_nonneg_left habs.le hMD'
      _ < (M_D' + 1) * (δ / (M_D' + 1)) := by gcongr; linarith
      _ = δ := mul_div_cancel₀ _ (by positivity)
  exact ⟨hcont.continuousOn, hcont⟩

/-- Identity property `fastMatrixPropagator D t₀ ε t t = 1` when `r ↦ toEuclideanCLM (D (max r t₀))`
is continuous. -/
theorem fastMatrixPropagator_self {n : ℕ}
    {D : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ ε : ℝ}
    (hD_cont : Continuous fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀))) (t : ℝ) :
    fastMatrixPropagator D t₀ ε t t = 1 := by
  have hgen : Continuous (fun r ↦ ε⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀))) :=
    hD_cont.const_smul ε⁻¹
  rw [fastMatrixPropagator_def, TauCeti.linearPropagator_self hgen, map_one]

/-- Chapman–Kolmogorov cocycle identity for `ODE.fastMatrixPropagator`. -/
theorem fastMatrixPropagator_mul {n : ℕ}
    {D : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ ε : ℝ}
    (hD_cont : Continuous fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀))) (t u s : ℝ) :
    fastMatrixPropagator D t₀ ε t u * fastMatrixPropagator D t₀ ε u s =
      fastMatrixPropagator D t₀ ε t s := by
  have hgen : Continuous (fun r ↦ ε⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀))) :=
    hD_cont.const_smul ε⁻¹
  rw [fastMatrixPropagator_def, fastMatrixPropagator_def, fastMatrixPropagator_def, ← map_mul,
    TauCeti.linearPropagator_mul_linearPropagator hgen]

/-- Joint continuity of `ODE.fastMatrixPropagator`. -/
theorem continuous_fastMatrixPropagator {n : ℕ}
    {D : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ ε : ℝ}
    (hD_cont : Continuous fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀))) :
    Continuous (fun q : ℝ × ℝ ↦ fastMatrixPropagator D t₀ ε q.1 q.2) := by
  have hgen : Continuous (fun r ↦ ε⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀))) :=
    hD_cont.const_smul ε⁻¹
  change Continuous (fun q : ℝ × ℝ ↦ toEuclideanCLMSymmCLM n
    (TauCeti.linearPropagator (fun r ↦ ε⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀)))
      q.1 q.2))
  exact (toEuclideanCLMSymmCLM n).continuous.comp (TauCeti.continuous_linearPropagator hgen)

private lemma continuous_fastMatrixPropagator_left {n : ℕ}
    {D : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ : ℝ} (ε s : ℝ)
    (hD_cont : Continuous fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀))) :
    Continuous (fun t ↦ fastMatrixPropagator D t₀ ε t s) := by
  have hgen : Continuous (fun r ↦ ε⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀))) :=
    hD_cont.const_smul ε⁻¹
  change Continuous (fun t : ℝ ↦ toEuclideanCLMSymmCLM n
    (TauCeti.linearPropagator (fun r ↦ ε⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀)))
      t s))
  exact (toEuclideanCLMSymmCLM n).continuous.comp
    ((TauCeti.continuous_linearPropagator hgen).comp (continuous_id.prodMk continuous_const))

private lemma continuous_fastMatrixPropagator_right {n : ℕ}
    {D : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ : ℝ} (ε t : ℝ)
    (hD_cont : Continuous fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀))) :
    Continuous (fun s ↦ fastMatrixPropagator D t₀ ε t s) := by
  have hgen : Continuous (fun r ↦ ε⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀))) :=
    hD_cont.const_smul ε⁻¹
  change Continuous (fun s : ℝ ↦ toEuclideanCLMSymmCLM n
    (TauCeti.linearPropagator (fun r ↦ ε⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀)))
      t s))
  exact (toEuclideanCLMSymmCLM n).continuous.comp
    ((TauCeti.continuous_linearPropagator hgen).comp (continuous_const.prodMk continuous_id))

/-- Forward differential equation for `ODE.fastMatrixPropagator`. -/
theorem hasDerivAt_fastMatrixPropagator_left {n : ℕ}
    {D : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ ε : ℝ}
    (hD_cont : Continuous fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀))) (t s : ℝ) :
    HasDerivAt (fun τ ↦ fastMatrixPropagator D t₀ ε τ s)
      ((ε⁻¹ • D (max t t₀)) * fastMatrixPropagator D t₀ ε t s) t := by
  have hgen : Continuous (fun r ↦ ε⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀))) :=
    hD_cont.const_smul ε⁻¹
  have hleft := TauCeti.hasDerivAt_linearPropagator_left hgen t s
  refine ((toEuclideanCLMSymmCLM n).hasFDerivAt.comp_hasDerivAt t hleft).congr_deriv ?_
  rw [toEuclideanCLMSymmCLM_apply, map_mul, map_smul, StarAlgEquiv.symm_apply_apply]
  rfl

/-- Adjoint (second-argument) differential equation for `ODE.fastMatrixPropagator`. -/
theorem hasDerivAt_fastMatrixPropagator_right {n : ℕ}
    {D : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ ε : ℝ}
    (hD_cont : Continuous fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀))) (t s : ℝ) :
    HasDerivAt (fun σ ↦ fastMatrixPropagator D t₀ ε t σ)
      (-(fastMatrixPropagator D t₀ ε t s * (ε⁻¹ • D (max s t₀)))) s := by
  have hgen : Continuous (fun r ↦ ε⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀))) :=
    hD_cont.const_smul ε⁻¹
  have hright := TauCeti.hasDerivAt_linearPropagator_right hgen t s
  refine ((toEuclideanCLMSymmCLM n).hasFDerivAt.comp_hasDerivAt s hright).congr_deriv ?_
  rw [toEuclideanCLMSymmCLM_apply, map_neg, map_mul, map_smul, StarAlgEquiv.symm_apply_apply]
  rfl

/-- Uniform exponential decay `‖fastMatrixPropagator D t₀ ε t s‖ ≤ K₁ * exp (-(α₁ / ε) * (t - s))`
for all `0 < ε < εStar` and `s ≤ t`, derived from
`ODE.exists_uniform_fast_propagator_decay_on_Ici`. -/
theorem exists_uniform_fastMatrixPropagator_decay_on_Ici {n : ℕ}
    {D D' : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ M_D M_D' c₁ : ℝ}
    (hc₁ : 0 < c₁)
    (hD_ub : ∀ t ∈ Ici t₀, ‖D t‖ ≤ M_D)
    (hD'_ub : ∀ t ∈ Ici t₀, ‖D' t‖ ≤ M_D')
    (hD_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt D (D' t) (Ici t₀) t)
    (hD_gap : ∀ t ∈ Ici t₀, ∀ z : ℂ, aeval z (D t).charpoly = 0 → z.re ≤ -c₁) :
    ∃ εStar K₁ α₁ : ℝ, 0 < εStar ∧ 1 ≤ K₁ ∧ 0 < α₁ ∧
      (Continuous fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀))) ∧
      ∀ ε : ℝ, 0 < ε → ε < εStar → ∀ s t : ℝ, s ≤ t →
        ‖fastMatrixPropagator D t₀ ε t s‖ ≤ K₁ * Real.exp (-(α₁ / ε) * (t - s)) := by
  have hMD' : 0 ≤ M_D' := (norm_nonneg (D' t₀)).trans (hD'_ub t₀ le_rfl)
  have hD_lip_Ici : ∀ t ∈ Ici t₀, ∀ s ∈ Ici t₀,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D t - D s)‖ ≤ M_D' * |t - s| := fun t ht s hs ↦ by
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    simpa only [Real.norm_eq_abs] using
      (convex_Ici t₀).norm_image_sub_le_of_norm_hasDerivWithin_le hD_deriv hD'_ub hs ht
  have hD_cont_clm : ContinuousOn (fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D r)) (Ici t₀) := by
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro δ hδ
    refine ⟨δ / (M_D' + 1), by positivity, fun {r} hr hdist ↦ ?_⟩
    rw [dist_eq_norm]
    have habs : |r - t| < δ / (M_D' + 1) := by simpa [Real.dist_eq] using hdist
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D r) - Matrix.toEuclideanCLM (𝕜 := ℝ) (D t)‖
        = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D r - D t)‖ := by rw [map_sub]
      _ ≤ M_D' * |r - t| := hD_lip_Ici r hr t ht
      _ ≤ M_D' * (δ / (M_D' + 1)) := mul_le_mul_of_nonneg_left habs.le hMD'
      _ < (M_D' + 1) * (δ / (M_D' + 1)) := by gcongr; linarith
      _ = δ := mul_div_cancel₀ _ (by positivity)
  have hD_ub_clm : ∀ t ∈ Ici t₀, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D t)‖ ≤ M_D := fun t ht ↦ by
    rw [Matrix.l2_opNorm_toEuclideanCLM]; exact hD_ub t ht
  obtain ⟨εStar, K₁, α₁, hεStar, hK₁, hα₁, hdec⟩ :=
    exists_uniform_fast_propagator_decay_on_Ici hD_cont_clm hMD' hc₁ hD_ub_clm hD_lip_Ici hD_gap
  have hcont_clamp := (continuous_clm_clamp_of_deriv hD'_ub hD_deriv).2
  refine ⟨εStar, K₁, α₁, hεStar, hK₁, hα₁, hcont_clamp, fun ε hε hε_lt s t hst ↦ ?_⟩
  have hnorm_eq : ‖fastMatrixPropagator D t₀ ε t s‖ =
      ‖TauCeti.linearPropagator
          (fun r ↦ ε⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀))) t s‖ := by
    rw [fastMatrixPropagator_def, ← Matrix.l2_opNorm_toEuclideanCLM, StarAlgEquiv.apply_symm_apply]
  rw [hnorm_eq]
  exact hdec ε hε hε_lt s t hst

end FastMatrixPropagator

/-! ### 3. Lower Differential Sylvester Solution via Banach Fixed Point -/

section LowerSylvester

private noncomputable def clampIci (t₀ r : ℝ) : Ici t₀ := ⟨max r t₀, le_max_right r t₀⟩

private lemma continuous_clampIci (t₀ : ℝ) : Continuous (clampIci t₀) :=
  Continuous.subtype_mk (continuous_id.max continuous_const) _

private noncomputable def lowerSylvesterG {n_r n_f : ℕ}
    (A_bar : ℝ → Matrix (Fin n_r) (Fin n_r) ℝ)
    (B_bar : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ)
    (L₀_bar L₀'_bar : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ)
    (t₀ : ℝ) (W : (Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) (r : ℝ) :
    Matrix (Fin n_f) (Fin n_r) ℝ :=
  L₀'_bar r + (L₀_bar r + W (clampIci t₀ r)) *
    (A_bar r - B_bar r * (L₀_bar r + W (clampIci t₀ r)))

private lemma continuous_lowerSylvesterG {n_r n_f : ℕ}
    {A_bar : ℝ → Matrix (Fin n_r) (Fin n_r) ℝ}
    {B_bar : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ}
    {L₀_bar L₀'_bar : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ} {t₀ : ℝ}
    (hAb : Continuous A_bar) (hBb : Continuous B_bar)
    (hL₀b : Continuous L₀_bar) (hL₀'b : Continuous L₀'_bar)
    (W : (Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) :
    Continuous (lowerSylvesterG A_bar B_bar L₀_bar L₀'_bar t₀ W) := by
  have hW_bar : Continuous fun r ↦ W (clampIci t₀ r) := W.continuous.comp (continuous_clampIci t₀)
  have hL_bar : Continuous fun r ↦ L₀_bar r + W (clampIci t₀ r) := hL₀b.add hW_bar
  have hABL : Continuous fun r ↦ A_bar r - B_bar r * (L₀_bar r + W (clampIci t₀ r)) :=
    hAb.sub (continuous_rectMatMul hBb hL_bar)
  exact hL₀'b.add (continuous_rectMatMul hL_bar hABL)

private lemma norm_lowerSylvesterG_le {n_r n_f : ℕ}
    {A_bar : ℝ → Matrix (Fin n_r) (Fin n_r) ℝ}
    {B_bar : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ}
    {L₀_bar L₀'_bar : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ} {t₀ M₀ M_L₀ M_L₀' : ℝ}
    (hM₀ : 0 ≤ M₀) (hML₀ : 0 ≤ M_L₀)
    (hA_ub : ∀ r, ‖A_bar r‖ ≤ M₀) (hB_ub : ∀ r, ‖B_bar r‖ ≤ M₀)
    (hL₀_ub : ∀ r, ‖L₀_bar r‖ ≤ M_L₀) (hL₀'_ub : ∀ r, ‖L₀'_bar r‖ ≤ M_L₀')
    {W : (Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ}
    (hW : W ∈ Metric.closedBall (0 : (Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) 1) (r : ℝ) :
    ‖lowerSylvesterG A_bar B_bar L₀_bar L₀'_bar t₀ W r‖ ≤
      M_L₀' + (M_L₀ + 1) * (M₀ + M₀ * (M_L₀ + 1)) := by
  have hWr : ‖W (clampIci t₀ r)‖ ≤ 1 :=
    (W.norm_coe_le_norm (clampIci t₀ r)).trans (mem_closedBall_zero_iff.mp hW)
  have hLr : ‖L₀_bar r + W (clampIci t₀ r)‖ ≤ M_L₀ + 1 :=
    (norm_add_le _ _).trans (add_le_add (hL₀_ub r) hWr)
  have hBL : ‖B_bar r * (L₀_bar r + W (clampIci t₀ r))‖ ≤ M₀ * (M_L₀ + 1) :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (hB_ub r) hLr (norm_nonneg _) hM₀)
  have hABL : ‖A_bar r - B_bar r * (L₀_bar r + W (clampIci t₀ r))‖ ≤ M₀ + M₀ * (M_L₀ + 1) :=
    (norm_sub_le _ _).trans (add_le_add (hA_ub r) hBL)
  have hprod : ‖(L₀_bar r + W (clampIci t₀ r)) *
      (A_bar r - B_bar r * (L₀_bar r + W (clampIci t₀ r)))‖ ≤
      (M_L₀ + 1) * (M₀ + M₀ * (M_L₀ + 1)) :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hLr hABL (norm_nonneg _) (by positivity))
  exact (norm_add_le _ _).trans (add_le_add (hL₀'_ub r) hprod)

private lemma norm_lowerSylvesterG_sub_le {n_r n_f : ℕ}
    {A_bar : ℝ → Matrix (Fin n_r) (Fin n_r) ℝ}
    {B_bar : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ}
    {L₀_bar L₀'_bar : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ} {t₀ M₀ M_L₀ : ℝ}
    (hM₀ : 0 ≤ M₀) (hML₀ : 0 ≤ M_L₀)
    (hA_ub : ∀ r, ‖A_bar r‖ ≤ M₀) (hB_ub : ∀ r, ‖B_bar r‖ ≤ M₀)
    (hL₀_ub : ∀ r, ‖L₀_bar r‖ ≤ M_L₀)
    {W₁ W₂ : (Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ}
    (hW₁ : W₁ ∈ Metric.closedBall (0 : (Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) 1)
    (hW₂ : W₂ ∈ Metric.closedBall (0 : (Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) 1) (r : ℝ) :
    ‖lowerSylvesterG A_bar B_bar L₀_bar L₀'_bar t₀ W₁ r -
      lowerSylvesterG A_bar B_bar L₀_bar L₀'_bar t₀ W₂ r‖ ≤
      (M₀ + 2 * M₀ * (M_L₀ + 1)) * dist W₁ W₂ := by
  have hW₁_le : ‖W₁ (clampIci t₀ r)‖ ≤ 1 :=
    (W₁.norm_coe_le_norm _).trans (mem_closedBall_zero_iff.mp hW₁)
  have hW₂_le : ‖W₂ (clampIci t₀ r)‖ ≤ 1 :=
    (W₂.norm_coe_le_norm _).trans (mem_closedBall_zero_iff.mp hW₂)
  set L₁ := L₀_bar r + W₁ (clampIci t₀ r)
  set L₂ := L₀_bar r + W₂ (clampIci t₀ r)
  have hL₁ : ‖L₁‖ ≤ M_L₀ + 1 := (norm_add_le _ _).trans (add_le_add (hL₀_ub r) hW₁_le)
  have hL₂ : ‖L₂‖ ≤ M_L₀ + 1 := (norm_add_le _ _).trans (add_le_add (hL₀_ub r) hW₂_le)
  have hL_diff : ‖L₁ - L₂‖ ≤ dist W₁ W₂ := by
    rw [show L₁ - L₂ = W₁ (clampIci t₀ r) - W₂ (clampIci t₀ r) by simp [L₁, L₂], ← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist (clampIci t₀ r)
  have hdiff_id : lowerSylvesterG A_bar B_bar L₀_bar L₀'_bar t₀ W₁ r -
      lowerSylvesterG A_bar B_bar L₀_bar L₀'_bar t₀ W₂ r =
      (L₁ - L₂) * (A_bar r - B_bar r * L₁) - L₂ * (B_bar r * (L₁ - L₂)) := by
    simp only [lowerSylvesterG, L₁, L₂, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hABL₁ : ‖A_bar r - B_bar r * L₁‖ ≤ M₀ + M₀ * (M_L₀ + 1) :=
    (norm_sub_le _ _).trans (add_le_add (hA_ub r)
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (hB_ub r) hL₁ (norm_nonneg _) hM₀)))
  have hterm1 : ‖(L₁ - L₂) * (A_bar r - B_bar r * L₁)‖ ≤
      (M₀ + M₀ * (M_L₀ + 1)) * dist W₁ W₂ :=
    (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul hL_diff hABL₁ (norm_nonneg _) dist_nonneg).trans_eq (mul_comm _ _))
  have hBL : ‖B_bar r * (L₁ - L₂)‖ ≤ M₀ * dist W₁ W₂ :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (hB_ub r) hL_diff (norm_nonneg _) hM₀)
  have hterm2 : ‖L₂ * (B_bar r * (L₁ - L₂))‖ ≤ ((M_L₀ + 1) * M₀) * dist W₁ W₂ :=
    (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul hL₂ hBL (norm_nonneg _) (by positivity)).trans_eq (by ring))
  rw [hdiff_id]
  exact (norm_sub_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

private lemma intervalIntegral_exp_bound {K₁ α₁ ε t₀ t : ℝ}
    (hK₁ : 0 ≤ K₁) (hα₁ : 0 < α₁) (hε : 0 < ε) :
    ∫ s in t₀..t, K₁ * Real.exp (-(α₁ / ε) * (t - s)) ≤ (K₁ / α₁) * ε := by
  let ant : ℝ → ℝ := fun s ↦ (K₁ * ε / α₁) * Real.exp (-(α₁ / ε) * (t - s))
  have hder : ∀ s ∈ uIcc t₀ t, HasDerivAt ant (K₁ * Real.exp (-(α₁ / ε) * (t - s))) s :=
    fun s _ ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ -(α₁ / ε) * (t - r)) (α₁ / ε) s :=
        (((hasDerivAt_id s).const_sub t).const_mul (-(α₁ / ε))).congr_deriv (by ring)
      have hcomp := (Real.hasDerivAt_exp (-(α₁ / ε) * (t - s))).scomp s hlin
      refine (hcomp.const_mul (K₁ * ε / α₁)).congr_deriv ?_
      rw [smul_eq_mul]
      field_simp [hα₁.ne', hε.ne']
  have hint_cont : Continuous fun s ↦ K₁ * Real.exp (-(α₁ / ε) * (t - s)) :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hint_cont.intervalIntegrable t₀ t)]
  dsimp [ant]
  rw [sub_self, mul_zero, Real.exp_zero, mul_one]
  have hpos : 0 ≤ (K₁ * ε / α₁) * Real.exp (-(α₁ / ε) * (t - t₀)) := by positivity
  calc K₁ * ε / α₁ - K₁ * ε / α₁ * Real.exp (-(α₁ / ε) * (t - t₀))
      ≤ K₁ * ε / α₁ := sub_le_self _ hpos
    _ = (K₁ / α₁) * ε := by ring

private noncomputable def lowerSylvesterOpFun {n_r n_f : ℕ}
    (D : ℝ → Matrix (Fin n_f) (Fin n_f) ℝ) (t₀ ε : ℝ)
    (G : ((Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) → ℝ → Matrix (Fin n_f) (Fin n_r) ℝ)
    (W : (Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) (t : ℝ) : Matrix (Fin n_f) (Fin n_r) ℝ :=
  -∫ s in t₀..t, fastMatrixPropagator D t₀ ε t s * G W s

private lemma lowerSylvesterOpFun_eq {n_r n_f : ℕ}
    {D : ℝ → Matrix (Fin n_f) (Fin n_f) ℝ} {t₀ ε : ℝ}
    (hD_cont : Continuous fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀)))
    {G : ((Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) → ℝ → Matrix (Fin n_f) (Fin n_r) ℝ}
    (hG_cont : ∀ W, Continuous (G W))
    (W : (Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) (t : ℝ) :
    lowerSylvesterOpFun D t₀ ε G W t =
      -(fastMatrixPropagator D t₀ ε t t₀ *
        ∫ s in t₀..t, fastMatrixPropagator D t₀ ε t₀ s * G W s) := by
  dsimp [lowerSylvesterOpFun]
  congr 1
  let leftMul : Matrix (Fin n_f) (Fin n_r) ℝ →L[ℝ] Matrix (Fin n_f) (Fin n_r) ℝ :=
    rectMatMulBL n_f n_f n_r (fastMatrixPropagator D t₀ ε t t₀)
  have hPhi_right : Continuous fun s ↦ fastMatrixPropagator D t₀ ε t₀ s :=
    continuous_fastMatrixPropagator_right ε t₀ hD_cont
  have hcomp_cont : Continuous fun s ↦ fastMatrixPropagator D t₀ ε t₀ s * G W s :=
    continuous_rectMatMul hPhi_right (hG_cont W)
  have heq := leftMul.intervalIntegral_comp_comm
    (hcomp_cont.intervalIntegrable (μ := MeasureTheory.volume) t₀ t)
  refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans heq
  change fastMatrixPropagator D t₀ ε t s * G W s =
    fastMatrixPropagator D t₀ ε t t₀ * (fastMatrixPropagator D t₀ ε t₀ s * G W s)
  rw [← Matrix.mul_assoc, fastMatrixPropagator_mul hD_cont t t₀ s]

private lemma continuous_lowerSylvesterOpFun {n_r n_f : ℕ}
    {D : ℝ → Matrix (Fin n_f) (Fin n_f) ℝ} {t₀ ε : ℝ}
    (hD_cont : Continuous fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀)))
    {G : ((Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) → ℝ → Matrix (Fin n_f) (Fin n_r) ℝ}
    (hG_cont : ∀ W, Continuous (G W))
    (W : (Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) :
    Continuous (lowerSylvesterOpFun D t₀ ε G W) := by
  have heq : lowerSylvesterOpFun D t₀ ε G W = fun t ↦
      -(fastMatrixPropagator D t₀ ε t t₀ *
        ∫ s in t₀..t, fastMatrixPropagator D t₀ ε t₀ s * G W s) :=
    funext (lowerSylvesterOpFun_eq hD_cont hG_cont W)
  rw [heq]
  have hphi_left : Continuous fun t ↦ fastMatrixPropagator D t₀ ε t t₀ :=
    continuous_fastMatrixPropagator_left ε t₀ hD_cont
  have hphi_right : Continuous fun s ↦ fastMatrixPropagator D t₀ ε t₀ s :=
    continuous_fastMatrixPropagator_right ε t₀ hD_cont
  have hsub_cont : Continuous fun s ↦ fastMatrixPropagator D t₀ ε t₀ s * G W s :=
    continuous_rectMatMul hphi_right (hG_cont W)
  have hint_cont : Continuous fun t ↦ ∫ s in t₀..t, fastMatrixPropagator D t₀ ε t₀ s * G W s :=
    intervalIntegral.continuous_primitive (fun a b ↦ hsub_cont.intervalIntegrable a b) t₀
  exact (continuous_rectMatMul hphi_left hint_cont).neg

private lemma norm_lowerSylvesterOpFun_le {n_r n_f : ℕ}
    {D : ℝ → Matrix (Fin n_f) (Fin n_f) ℝ} {t₀ ε K₁ α₁ M_G : ℝ}
    (hK₁ : 0 ≤ K₁) (hα₁ : 0 < α₁) (hε : 0 < ε) (hMG : 0 ≤ M_G)
    (hD_cont : Continuous fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀)))
    (hPhi_dec : ∀ s t : ℝ, s ≤ t →
      ‖fastMatrixPropagator D t₀ ε t s‖ ≤ K₁ * Real.exp (-(α₁ / ε) * (t - s)))
    {G : ((Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) → ℝ → Matrix (Fin n_f) (Fin n_r) ℝ}
    (hG_cont : ∀ W, Continuous (G W))
    {W : (Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ} (hG_ub : ∀ r, ‖G W r‖ ≤ M_G)
    {t : ℝ} (ht : t₀ ≤ t) :
    ‖lowerSylvesterOpFun D t₀ ε G W t‖ ≤ (K₁ * M_G / α₁) * ε := by
  dsimp [lowerSylvesterOpFun]
  rw [norm_neg]
  have hPhi_right : Continuous fun s ↦ fastMatrixPropagator D t₀ ε t s :=
    continuous_fastMatrixPropagator_right ε t hD_cont
  have hsub_cont : Continuous fun s ↦ fastMatrixPropagator D t₀ ε t s * G W s :=
    continuous_rectMatMul hPhi_right (hG_cont W)
  have hrhs_cont : Continuous fun s ↦ (K₁ * Real.exp (-(α₁ / ε) * (t - s))) * M_G :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))).mul continuous_const
  have hpoint : ∀ s ∈ Icc t₀ t,
      ‖fastMatrixPropagator D t₀ ε t s * G W s‖ ≤
        (K₁ * Real.exp (-(α₁ / ε) * (t - s))) * M_G := fun s hs ↦
    (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (hPhi_dec s t hs.2) (hG_ub s) (norm_nonneg _) (by positivity))
  have hle1 := (intervalIntegral.norm_integral_le_integral_norm ht).trans
    (intervalIntegral.integral_mono_on ht
      (hsub_cont.norm.intervalIntegrable (μ := MeasureTheory.volume) t₀ t)
      (hrhs_cont.intervalIntegrable (μ := MeasureTheory.volume) t₀ t) hpoint)
  rw [intervalIntegral.integral_mul_const] at hle1
  refine hle1.trans ?_
  calc (∫ s in t₀..t, K₁ * Real.exp (-(α₁ / ε) * (t - s))) * M_G
      ≤ ((K₁ / α₁) * ε) * M_G :=
        mul_le_mul_of_nonneg_right (intervalIntegral_exp_bound hK₁ hα₁ hε) hMG
    _ = (K₁ * M_G / α₁) * ε := by ring

private lemma norm_lowerSylvesterOpFun_sub_le {n_r n_f : ℕ}
    {D : ℝ → Matrix (Fin n_f) (Fin n_f) ℝ} {t₀ ε K₁ α₁ L_lip : ℝ}
    (hK₁ : 0 ≤ K₁) (hα₁ : 0 < α₁) (hε : 0 < ε) (_hLlip : 0 ≤ L_lip)
    (hLip_le : (K₁ * L_lip / α₁) * ε ≤ 1 / 2)
    (hD_cont : Continuous fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀)))
    (hPhi_dec : ∀ s t : ℝ, s ≤ t →
      ‖fastMatrixPropagator D t₀ ε t s‖ ≤ K₁ * Real.exp (-(α₁ / ε) * (t - s)))
    {G : ((Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) → ℝ → Matrix (Fin n_f) (Fin n_r) ℝ}
    (hG_cont : ∀ W, Continuous (G W))
    {W₁ W₂ : (Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ}
    (hG_lip : ∀ r, ‖G W₁ r - G W₂ r‖ ≤ L_lip * dist W₁ W₂)
    {t : ℝ} (ht : t₀ ≤ t) :
    ‖lowerSylvesterOpFun D t₀ ε G W₁ t - lowerSylvesterOpFun D t₀ ε G W₂ t‖ ≤
      (1 / 2 : ℝ) * dist W₁ W₂ := by
  have hPhi_right : Continuous fun s ↦ fastMatrixPropagator D t₀ ε t s :=
    continuous_fastMatrixPropagator_right ε t hD_cont
  have hcont1 := continuous_rectMatMul hPhi_right (hG_cont W₁)
  have hcont2 := continuous_rectMatMul hPhi_right (hG_cont W₂)
  have hsub_eq : lowerSylvesterOpFun D t₀ ε G W₁ t - lowerSylvesterOpFun D t₀ ε G W₂ t =
      -(∫ s in t₀..t, fastMatrixPropagator D t₀ ε t s * (G W₁ s - G W₂ s)) := by
    dsimp [lowerSylvesterOpFun]
    rw [neg_sub_neg, ← neg_sub]
    congr 1
    rw [← intervalIntegral.integral_sub
      (hcont1.intervalIntegrable (μ := MeasureTheory.volume) t₀ t)
      (hcont2.intervalIntegrable (μ := MeasureTheory.volume) t₀ t)]
    exact intervalIntegral.integral_congr fun s _ ↦ by simp only [Matrix.mul_sub]
  rw [hsub_eq, norm_neg]
  have hdiff_cont : Continuous fun s ↦ fastMatrixPropagator D t₀ ε t s * (G W₁ s - G W₂ s) :=
    continuous_rectMatMul hPhi_right ((hG_cont W₁).sub (hG_cont W₂))
  have hrhs_cont : Continuous fun s ↦
      (K₁ * Real.exp (-(α₁ / ε) * (t - s))) * (L_lip * dist W₁ W₂) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))).mul continuous_const
  have hpoint : ∀ s ∈ Icc t₀ t,
      ‖fastMatrixPropagator D t₀ ε t s * (G W₁ s - G W₂ s)‖ ≤
        (K₁ * Real.exp (-(α₁ / ε) * (t - s))) * (L_lip * dist W₁ W₂) := fun s hs ↦
    (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (hPhi_dec s t hs.2) (hG_lip s) (norm_nonneg _) (by positivity))
  have hle1 := (intervalIntegral.norm_integral_le_integral_norm ht).trans
    (intervalIntegral.integral_mono_on ht
      (hdiff_cont.norm.intervalIntegrable (μ := MeasureTheory.volume) t₀ t)
      (hrhs_cont.intervalIntegrable (μ := MeasureTheory.volume) t₀ t) hpoint)
  rw [intervalIntegral.integral_mul_const] at hle1
  calc ‖∫ s in t₀..t, fastMatrixPropagator D t₀ ε t s * (G W₁ s - G W₂ s)‖
      ≤ (∫ s in t₀..t, K₁ * Real.exp (-(α₁ / ε) * (t - s))) * (L_lip * dist W₁ W₂) := hle1
    _ ≤ ((K₁ / α₁) * ε) * (L_lip * dist W₁ W₂) :=
        mul_le_mul_of_nonneg_right (intervalIntegral_exp_bound hK₁ hα₁ hε) (by positivity)
    _ = ((K₁ * L_lip / α₁) * ε) * dist W₁ W₂ := by ring
    _ ≤ (1 / 2 : ℝ) * dist W₁ W₂ := mul_le_mul_of_nonneg_right hLip_le dist_nonneg

private lemma lowerSylvesterOpFun_hasDerivAt {n_r n_f : ℕ}
    {D : ℝ → Matrix (Fin n_f) (Fin n_f) ℝ} {t₀ ε : ℝ}
    (hD_cont : Continuous fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀)))
    {G : ((Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) → ℝ → Matrix (Fin n_f) (Fin n_r) ℝ}
    (hG_cont : ∀ W, Continuous (G W))
    (W : (Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) (t : ℝ) :
    HasDerivAt (lowerSylvesterOpFun D t₀ ε G W)
      ((ε⁻¹ • D (max t t₀)) * lowerSylvesterOpFun D t₀ ε G W t - G W t) t := by
  let J : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ :=
    fun τ ↦ ∫ s in t₀..τ, fastMatrixPropagator D t₀ ε t₀ s * G W s
  have hPhi_right : Continuous fun s ↦ fastMatrixPropagator D t₀ ε t₀ s :=
    continuous_fastMatrixPropagator_right ε t₀ hD_cont
  have hJ_cont_sub : Continuous fun s ↦ fastMatrixPropagator D t₀ ε t₀ s * G W s :=
    continuous_rectMatMul hPhi_right (hG_cont W)
  have hJ_deriv : HasDerivAt J (fastMatrixPropagator D t₀ ε t₀ t * G W t) t :=
    intervalIntegral.integral_hasDerivAt_right (hJ_cont_sub.intervalIntegrable t₀ t)
      (hJ_cont_sub.stronglyMeasurableAtFilter _ _) hJ_cont_sub.continuousAt
  have hP_deriv : HasDerivAt (fun τ ↦ fastMatrixPropagator D t₀ ε τ t₀)
      ((ε⁻¹ • D (max t t₀)) * fastMatrixPropagator D t₀ ε t t₀) t :=
    hasDerivAt_fastMatrixPropagator_left hD_cont t t₀
  have hprod_deriv : HasDerivAt
      (fun τ ↦ -(fastMatrixPropagator D t₀ ε τ t₀ * J τ))
      (-(((ε⁻¹ • D (max t t₀)) * fastMatrixPropagator D t₀ ε t t₀) * J t +
        fastMatrixPropagator D t₀ ε t t₀ * (fastMatrixPropagator D t₀ ε t₀ t * G W t))) t :=
    ((rectMatMulBL n_f n_f n_r).hasDerivAt_of_bilinear
      (fun _ ↦ hP_deriv) (fun _ ↦ hJ_deriv)).neg.congr_deriv (by
      simp only [rectMatMulBL_apply]
      rw [add_comm ((fastMatrixPropagator D t₀ ε t t₀) * _)])
  refine (hprod_deriv.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
  · exact lowerSylvesterOpFun_eq hD_cont hG_cont W τ
  · rw [← Matrix.mul_assoc (fastMatrixPropagator D t₀ ε t t₀),
      fastMatrixPropagator_mul hD_cont t t₀ t, fastMatrixPropagator_self hD_cont t,
      Matrix.one_mul, neg_add, lowerSylvesterOpFun_eq hD_cont hG_cont W t]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, sub_eq_add_neg]
    abel

private lemma lowerSylvester_exists_fixedPoint {n_r n_f : ℕ}
    {t₀ R : ℝ} (hR_nn : 0 ≤ R) (hR_le1 : R ≤ 1)
    {opFun : ((Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) → ℝ → Matrix (Fin n_f) (Fin n_r) ℝ}
    (hop_cont : ∀ W, Continuous (opFun W))
    (hop_norm : ∀ W ∈ Metric.closedBall (0 : (Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) 1,
      ∀ t ∈ Ici t₀, ‖opFun W t‖ ≤ R)
    (hop_diff : ∀ W₁ ∈ Metric.closedBall (0 : (Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) 1,
      ∀ W₂ ∈ Metric.closedBall (0 : (Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) 1,
      ∀ t ∈ Ici t₀, ‖opFun W₁ t - opFun W₂ t‖ ≤ (1 / 2 : ℝ) * dist W₁ W₂) :
    ∃ W ∈ Metric.closedBall (0 : (Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) 1,
      ∀ (t : ℝ) (ht : t ∈ Ici t₀), W ⟨t, ht⟩ = opFun W t := by
  classical
  let ball₁ : Set ((Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) := Metric.closedBall 0 1
  let op : ((Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) →
      ((Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) := fun W ↦
    if hW : W ∈ ball₁ then
      BoundedContinuousFunction.ofNormedAddCommGroup (fun t : Ici t₀ ↦ opFun W t.1)
        ((hop_cont W).comp continuous_subtype_val) R fun t ↦ hop_norm W hW t.1 t.2
    else 0
  have hmaps : MapsTo op ball₁ ball₁ := fun W hW ↦ by
    have hopW : op W = BoundedContinuousFunction.ofNormedAddCommGroup
        (fun t : Ici t₀ ↦ opFun W t.1) ((hop_cont W).comp continuous_subtype_val) R
        fun t ↦ hop_norm W hW t.1 t.2 := by
      simp only [op, hW, ↓reduceDIte]
    dsimp only [ball₁]
    rw [Metric.mem_closedBall, dist_zero_right, hopW]
    exact (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hR_nn _).trans hR_le1
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict op ball₁ ball₁) := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun W₁ W₂ ↦ ?_⟩
    change dist (op W₁.1) (op W₂.1) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist W₁.1 W₂.1
    have hop1 : op W₁.1 = BoundedContinuousFunction.ofNormedAddCommGroup
        (fun t : Ici t₀ ↦ opFun W₁.1 t.1) ((hop_cont W₁.1).comp continuous_subtype_val) R
        fun t ↦ hop_norm W₁.1 W₁.2 t.1 t.2 := by simp only [op, W₁.2, ↓reduceDIte]
    have hop2 : op W₂.1 = BoundedContinuousFunction.ofNormedAddCommGroup
        (fun t : Ici t₀ ↦ opFun W₂.1 t.1) ((hop_cont W₂.1).comp continuous_subtype_val) R
        fun t ↦ hop_norm W₂.1 W₂.2 t.1 t.2 := by simp only [op, W₂.2, ↓reduceDIte]
    rw [hop1, hop2, BoundedContinuousFunction.dist_le (by positivity)]
    intro t
    simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    rw [dist_eq_norm]
    exact hop_diff W₁.1 W₁.2 W₂.1 W₂.2 t.1 t.2
  obtain ⟨W, hW_mem, hW_fix, _, _⟩ := hcontr.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmaps (Metric.mem_closedBall_self zero_le_one)
    (edist_ne_top _ _)
  refine ⟨W, hW_mem, fun t ht ↦ ?_⟩
  have h1 : (op W) ⟨t, ht⟩ = W ⟨t, ht⟩ := congrFun (congrArg DFunLike.coe hW_fix) ⟨t, ht⟩
  simp only [op, hW_mem, ↓reduceDIte, BoundedContinuousFunction.coe_ofNormedAddCommGroup] at h1
  exact h1.symm

/-- **Lower Differential Sylvester Decoupling Theorem on $[t_0, +\infty)$**:
under bounded $C^1$ block regularity of $(A, B, C, D)$ and uniform Hurwitz spectral gap $c_1 > 0$
for $D$ on $[t_0, +\infty)$, there exist $\varepsilon^* > 0$ and $K_L \ge 0$ such that for every
$\varepsilon \in (0, \varepsilon^*)$ the lower differential Sylvester equation
$$\varepsilon \dot L_\varepsilon(t) = D(t) L_\varepsilon(t) - C(t)
  - \varepsilon L_\varepsilon(t)\bigl(A(t) - B(t) L_\varepsilon(t)\bigr)$$
admits a $C^1$ solution $L_\varepsilon$ on $[t_0, +\infty)$ obeying
`‖L_\varepsilon t - (D t)⁻¹ * C t‖ ≤ K_L * ε` for all $t \in [t_0, +\infty)$. -/
theorem exists_lower_sylvester_decoupling_on_Ici {n_r n_f : ℕ}
    {A A' : ℝ → Matrix (Fin n_r) (Fin n_r) ℝ}
    {B B' : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ}
    {C C' : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ}
    {D D' : ℝ → Matrix (Fin n_f) (Fin n_f) ℝ} {t₀ M₀ c₁ : ℝ}
    (hCont : ContinuousOn A' (Ici t₀) ∧ ContinuousOn B' (Ici t₀) ∧
      ContinuousOn C' (Ici t₀) ∧ ContinuousOn D' (Ici t₀))
    (hDeriv : ∀ t ∈ Ici t₀, HasDerivWithinAt A (A' t) (Ici t₀) t ∧
      HasDerivWithinAt B (B' t) (Ici t₀) t ∧
      HasDerivWithinAt C (C' t) (Ici t₀) t ∧
      HasDerivWithinAt D (D' t) (Ici t₀) t)
    (hBound : 0 ≤ M₀ ∧ ∀ t ∈ Ici t₀,
      ‖A t‖ ≤ M₀ ∧ ‖B t‖ ≤ M₀ ∧ ‖C t‖ ≤ M₀ ∧ ‖D t‖ ≤ M₀ ∧
      ‖A' t‖ ≤ M₀ ∧ ‖B' t‖ ≤ M₀ ∧ ‖C' t‖ ≤ M₀ ∧ ‖D' t‖ ≤ M₀)
    (hGap : 0 < c₁ ∧ ∀ t ∈ Ici t₀, ∀ z : ℂ, aeval z (D t).charpoly = 0 → z.re ≤ -c₁) :
    ∃ εStar K_L : ℝ, 0 < εStar ∧ 0 ≤ K_L ∧
      ∀ ε : ℝ, 0 < ε → ε < εStar →
        ∃ L L' : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ,
          ContinuousOn L' (Ici t₀) ∧
          (∀ t ∈ Ici t₀, HasDerivWithinAt L (L' t) (Ici t₀) t) ∧
          (∀ t ∈ Ici t₀, ε • L' t = D t * L t - C t - ε • (L t * (A t - B t * L t))) ∧
          (∀ t ∈ Ici t₀, ‖L t - (D t)⁻¹ * C t‖ ≤ K_L * ε) := by
  obtain ⟨hM₀, hUb⟩ := hBound
  obtain ⟨hc₁, hD_gap⟩ := hGap
  obtain ⟨hD_unit, M_inv, hMinv, hDinv_ub⟩ :=
    uniform_inv_bound_on_Ici hc₁ (fun t ht ↦ (hUb t ht).2.2.2.1) hD_gap
  obtain ⟨hDinv_cont, hDinv_deriv⟩ :=
    hasDerivWithinAt_matrix_inv_on_Ici hD_unit hDinv_ub
      (fun t ht ↦ (hUb t ht).2.2.2.2.2.2.2) (fun t ht ↦ (hDeriv t ht).2.2.2)
  obtain ⟨ε₁, K₁, α₁, hε₁, hK₁, hα₁, hD_clamp_cont, hPhi_dec⟩ :=
    exists_uniform_fastMatrixPropagator_decay_on_Ici hc₁
      (fun t ht ↦ (hUb t ht).2.2.2.1) (fun t ht ↦ (hUb t ht).2.2.2.2.2.2.2)
      (fun t ht ↦ (hDeriv t ht).2.2.2) hD_gap
  let L₀ : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ := fun t ↦ (D t)⁻¹ * C t
  let L₀' : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ :=
    fun t ↦ -(D t)⁻¹ * D' t * (D t)⁻¹ * C t + (D t)⁻¹ * C' t
  have hL₀_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt L₀ (L₀' t) (Ici t₀) t := fun t ht ↦ by
    have hd := (rectMatMulBL n_f n_f n_r).hasDerivWithinAt_of_bilinear
      (hDinv_deriv t ht) (hDeriv t ht).2.2.1
    refine hd.congr_deriv ?_
    simp only [L₀', rectMatMulBL_apply, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  have hL₀_cont : ContinuousOn L₀ (Ici t₀) := fun t ht ↦ (hL₀_deriv t ht).continuousWithinAt
  have hL₀'_cont : ContinuousOn L₀' (Ici t₀) :=
    (continuousOn_rectMatMul
      (continuousOn_rectMatMul (continuousOn_rectMatMul hDinv_cont.neg hCont.2.2.2) hDinv_cont)
      fun t ht ↦ (hDeriv t ht).2.2.1.continuousWithinAt).add
      (continuousOn_rectMatMul hDinv_cont hCont.2.2.1)
  let M_L₀ : ℝ := M_inv * M₀
  let M_L₀' : ℝ := M_inv * M₀ * M_inv * M₀ + M_inv * M₀
  have hML₀ : 0 ≤ M_L₀ := mul_nonneg hMinv hM₀
  have hL₀_ub : ∀ t ∈ Ici t₀, ‖L₀ t‖ ≤ M_L₀ := fun t ht ↦
    (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (hDinv_ub t ht) (hUb t ht).2.2.1 (norm_nonneg _) hMinv)
  have hL₀'_ub : ∀ t ∈ Ici t₀, ‖L₀' t‖ ≤ M_L₀' := fun t ht ↦ by
    have h1a : ‖-(D t)⁻¹ * D' t * (D t)⁻¹‖ ≤ M_inv * M₀ * M_inv :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul
        ((Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul (by simpa using hDinv_ub t ht) (hUb t ht).2.2.2.2.2.2.2
            (norm_nonneg _) hMinv))
        (hDinv_ub t ht) (norm_nonneg _) (by positivity))
    have h1 : ‖-(D t)⁻¹ * D' t * (D t)⁻¹ * C t‖ ≤ M_inv * M₀ * M_inv * M₀ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul h1a (hUb t ht).2.2.1 (norm_nonneg _) (by positivity))
    have h2 : ‖(D t)⁻¹ * C' t‖ ≤ M_inv * M₀ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul (hDinv_ub t ht) (hUb t ht).2.2.2.2.2.2.1 (norm_nonneg _) hMinv)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  let M_G : ℝ := M_L₀' + (M_L₀ + 1) * (M₀ + M₀ * (M_L₀ + 1))
  let L_lip : ℝ := M₀ + 2 * M₀ * (M_L₀ + 1)
  have hMG : 0 ≤ M_G := by positivity
  have hLlip : 0 ≤ L_lip := by positivity
  let K_L : ℝ := K₁ * M_G / α₁
  have hKL : 0 ≤ K_L := by positivity
  let εStar : ℝ := min ε₁ (min (α₁ / (K₁ * (M_G + 1) + 1)) (α₁ / (2 * K₁ * (L_lip + 1))))
  have hεStar : 0 < εStar := by positivity
  refine ⟨εStar, K_L, hεStar, hKL, fun ε hε hε_lt ↦ ?_⟩
  have hε_lt1 : ε < ε₁ := hε_lt.trans_le (min_le_left _ _)
  have hε_lt2 : ε < α₁ / (K₁ * (M_G + 1) + 1) :=
    hε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε_lt3 : ε < α₁ / (2 * K₁ * (L_lip + 1)) :=
    hε_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hKL_eps_le1 : K_L * ε ≤ 1 := by
    have h1 : ε * (K₁ * (M_G + 1) + 1) < α₁ := (lt_div_iff₀ (by positivity)).mp hε_lt2
    have h2 : K₁ * M_G * ε ≤ α₁ := by nlinarith
    calc K_L * ε = (K₁ * M_G * ε) / α₁ := by dsimp [K_L]; ring
      _ ≤ α₁ / α₁ := div_le_div_of_nonneg_right h2 hα₁.le
      _ = 1 := div_self hα₁.ne'
  have hLip_eps_le : (K₁ * L_lip / α₁) * ε ≤ 1 / 2 := by
    have h1 : ε * (2 * K₁ * (L_lip + 1)) < α₁ := (lt_div_iff₀ (by positivity)).mp hε_lt3
    have h2 : K₁ * L_lip * ε ≤ α₁ / 2 := by nlinarith
    calc (K₁ * L_lip / α₁) * ε = (K₁ * L_lip * ε) / α₁ := by ring
      _ ≤ (α₁ / 2) / α₁ := div_le_div_of_nonneg_right h2 hα₁.le
      _ = 1 / 2 := by field_simp [hα₁.ne']
  let A_bar : ℝ → Matrix (Fin n_r) (Fin n_r) ℝ := fun r ↦ A (max r t₀)
  let B_bar : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ := fun r ↦ B (max r t₀)
  let L₀_bar : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ := fun r ↦ L₀ (max r t₀)
  let L₀'_bar : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ := fun r ↦ L₀' (max r t₀)
  have hA_cont : ContinuousOn A (Ici t₀) := fun t ht ↦ (hDeriv t ht).1.continuousWithinAt
  have hB_cont : ContinuousOn B (Ici t₀) := fun t ht ↦ (hDeriv t ht).2.1.continuousWithinAt
  have hAb_cont : Continuous A_bar :=
    hA_cont.comp_continuous (continuous_id.max continuous_const) fun r ↦ le_max_right r t₀
  have hBb_cont : Continuous B_bar :=
    hB_cont.comp_continuous (continuous_id.max continuous_const) fun r ↦ le_max_right r t₀
  have hL₀b_cont : Continuous L₀_bar :=
    hL₀_cont.comp_continuous (continuous_id.max continuous_const) fun r ↦ le_max_right r t₀
  have hL₀'b_cont : Continuous L₀'_bar :=
    hL₀'_cont.comp_continuous (continuous_id.max continuous_const) fun r ↦ le_max_right r t₀
  let G := lowerSylvesterG A_bar B_bar L₀_bar L₀'_bar t₀
  have hG_cont : ∀ W, Continuous (G W) :=
    continuous_lowerSylvesterG hAb_cont hBb_cont hL₀b_cont hL₀'b_cont
  have hA_ub : ∀ r, ‖A_bar r‖ ≤ M₀ := fun r ↦ (hUb _ (le_max_right r t₀)).1
  have hB_ub : ∀ r, ‖B_bar r‖ ≤ M₀ := fun r ↦ (hUb _ (le_max_right r t₀)).2.1
  have hL₀_ub' : ∀ r, ‖L₀_bar r‖ ≤ M_L₀ := fun r ↦ hL₀_ub _ (le_max_right r t₀)
  have hL₀'_ub' : ∀ r, ‖L₀'_bar r‖ ≤ M_L₀' := fun r ↦ hL₀'_ub _ (le_max_right r t₀)
  have hG_ub : ∀ W ∈ Metric.closedBall (0 : (Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) 1,
      ∀ r, ‖G W r‖ ≤ M_G := fun W hW r ↦
    norm_lowerSylvesterG_le hM₀ hML₀ hA_ub hB_ub hL₀_ub' hL₀'_ub' hW r
  have hG_lip : ∀ W₁ ∈ Metric.closedBall (0 : (Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) 1,
      ∀ W₂ ∈ Metric.closedBall (0 : (Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) 1,
      ∀ r, ‖G W₁ r - G W₂ r‖ ≤ L_lip * dist W₁ W₂ := fun W₁ hW₁ W₂ hW₂ r ↦
    norm_lowerSylvesterG_sub_le hM₀ hML₀ hA_ub hB_ub hL₀_ub' hW₁ hW₂ r
  let opFun := lowerSylvesterOpFun D t₀ ε G
  have hopFun_cont : ∀ W, Continuous (opFun W) :=
    continuous_lowerSylvesterOpFun hD_clamp_cont hG_cont
  have hopFun_norm_le : ∀ W ∈ Metric.closedBall (0 : (Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) 1,
      ∀ t ∈ Ici t₀, ‖opFun W t‖ ≤ K_L * ε := fun W hW t ht ↦
    norm_lowerSylvesterOpFun_le (zero_le_one.trans hK₁) hα₁ hε hMG hD_clamp_cont
      (hPhi_dec ε hε hε_lt1) hG_cont (hG_ub W hW) ht
  have hopFun_diff_le : ∀ W₁ ∈ Metric.closedBall (0 : (Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) 1,
      ∀ W₂ ∈ Metric.closedBall (0 : (Ici t₀) →ᵇ Matrix (Fin n_f) (Fin n_r) ℝ) 1,
      ∀ t ∈ Ici t₀, ‖opFun W₁ t - opFun W₂ t‖ ≤ (1 / 2 : ℝ) * dist W₁ W₂ :=
    fun W₁ hW₁ W₂ hW₂ t ht ↦
      norm_lowerSylvesterOpFun_sub_le (zero_le_one.trans hK₁) hα₁ hε hLlip hLip_eps_le
        hD_clamp_cont (hPhi_dec ε hε hε_lt1) hG_cont (hG_lip W₁ hW₁ W₂ hW₂) ht
  obtain ⟨W, hW_mem, hW_eq⟩ := lowerSylvester_exists_fixedPoint (mul_nonneg hKL hε.le)
    hKL_eps_le1 hopFun_cont hopFun_norm_le hopFun_diff_le
  let W_ext : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ := fun r ↦ W (clampIci t₀ r)
  let L : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ := fun r ↦ L₀ r + W_ext r
  let L' : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ :=
    fun r ↦ (ε⁻¹ • D r) * W_ext r - L r * (A r - B r * L r)
  have hW_ext_cont : Continuous W_ext := W.continuous.comp (continuous_clampIci t₀)
  have hL_cont_Ici : ContinuousOn L (Ici t₀) := hL₀_cont.add hW_ext_cont.continuousOn
  have hL'_cont_Ici : ContinuousOn L' (Ici t₀) := by
    have hD_cont_Ici : ContinuousOn D (Ici t₀) := fun t ht ↦ (hDeriv t ht).2.2.2.continuousWithinAt
    exact (continuousOn_rectMatMul (hD_cont_Ici.const_smul ε⁻¹) hW_ext_cont.continuousOn).sub
      (continuousOn_rectMatMul hL_cont_Ici
        (hA_cont.sub (continuousOn_rectMatMul hB_cont hL_cont_Ici)))
  have hW_ext_deriv : ∀ t ∈ Ici t₀,
      HasDerivWithinAt W_ext ((ε⁻¹ • D t) * W_ext t - G W t) (Ici t₀) t := fun t ht ↦ by
    have h1 :=
      (lowerSylvesterOpFun_hasDerivAt (ε := ε) hD_clamp_cont hG_cont W t).hasDerivWithinAt
        (s := Ici t₀)
    have hagree : ∀ r ∈ Ici t₀, W_ext r = opFun W r := fun r hr ↦ by
      have hclamp : clampIci t₀ r = ⟨r, hr⟩ := Subtype.ext (max_eq_left hr)
      dsimp [W_ext]; rw [hclamp, hW_eq r hr]
    have h2 : HasDerivWithinAt W_ext
        ((ε⁻¹ • D (max t t₀)) * opFun W t - G W t) (Ici t₀) t :=
      h1.congr hagree (hagree t ht)
    rwa [max_eq_left ht, ← hagree t ht] at h2
  refine ⟨L, L', hL'_cont_Ici, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · refine ((hL₀_deriv t ht).add (hW_ext_deriv t ht)).congr_deriv ?_
    have hG_at_t : G W t = L₀' t + L t * (A t - B t * L t) := by
      simp only [G, lowerSylvesterG, A_bar, B_bar, L₀_bar, L₀'_bar, L, W_ext, max_eq_left ht]
    dsimp [L']; rw [hG_at_t]; abel
  · have hD_L₀ : D t * L₀ t = C t := by
      dsimp [L₀]
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv (D t) (hD_unit t ht), Matrix.one_mul]
    have hW_eq_sub : W_ext t = L t - L₀ t := by dsimp [L]; abel
    have h1 : ε • L' t = ε • ((ε⁻¹ • D t) * W_ext t) - ε • (L t * (A t - B t * L t)) := by
      dsimp [L']; rw [smul_sub]
    rw [h1, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hε.ne', one_smul, hW_eq_sub,
      Matrix.mul_sub, hD_L₀]
  · have hclamp : clampIci t₀ t = ⟨t, ht⟩ := Subtype.ext (max_eq_left ht)
    have hdiff : L t - (D t)⁻¹ * C t = opFun W t := by
      dsimp [L, L₀, W_ext]; rw [add_sub_cancel_left, hclamp, hW_eq t ht]
    rw [hdiff]
    exact hopFun_norm_le W hW_mem t ht

/-- **Concrete $1 \times 1$ coupled lower Sylvester witness** (standard Lean axioms): for constant
blocks `A = -1`, `B = 1`, `C = 1`, `D = -2` on $[0, +\infty)$,
`ODE.exists_lower_sylvester_decoupling_on_Ici` yields $C^1$ solutions $L_\varepsilon$ solving the
Riccati-type differential Sylvester equation with uniform $O(\varepsilon)$ distance to
$D^{-1} C = -1/2$. -/
theorem exists_lower_sylvester_decoupling_fin_one :
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ -1
    let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let C : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let D : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ -2
    ∃ εStar K_L : ℝ, 0 < εStar ∧ 0 ≤ K_L ∧
      ∀ ε : ℝ, 0 < ε → ε < εStar →
        ∃ L L' : ℝ → Matrix (Fin 1) (Fin 1) ℝ,
          ContinuousOn L' (Ici 0) ∧
          (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt L (L' t) (Ici 0) t) ∧
          (∀ t ∈ Ici (0 : ℝ), ε • L' t = D t * L t - C t - ε • (L t * (A t - B t * L t))) ∧
          (∀ t ∈ Ici (0 : ℝ), ‖L t - (D t)⁻¹ * C t‖ ≤ K_L * ε) := by
  intro A B C D
  have h1_norm : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    simp
  have hCont : ContinuousOn (fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) (Ici 0) :=
    continuousOn_const
  have hDeriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt A 0 (Ici 0) t ∧
      HasDerivWithinAt B 0 (Ici 0) t ∧
      HasDerivWithinAt C 0 (Ici 0) t ∧
      HasDerivWithinAt D 0 (Ici 0) t := fun t _ ↦
    ⟨hasDerivWithinAt_const t (Ici 0) _, hasDerivWithinAt_const t (Ici 0) _,
      hasDerivWithinAt_const t (Ici 0) _, hasDerivWithinAt_const t (Ici 0) _⟩
  have hBound : (0 : ℝ) ≤ 2 ∧ ∀ t ∈ Ici (0 : ℝ),
      ‖A t‖ ≤ 2 ∧ ‖B t‖ ≤ 2 ∧ ‖C t‖ ≤ 2 ∧ ‖D t‖ ≤ 2 ∧
      ‖(0 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 2 ∧ ‖(0 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 2 ∧
      ‖(0 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 2 ∧ ‖(0 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 2 := by
    refine ⟨by norm_num, fun _ _ ↦ ?_⟩
    have hA : ‖(-1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 2 := by
      rw [norm_neg]; exact h1_norm.trans (by norm_num)
    have hD : ‖(-2 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 2 := by
      have heq : (-2 : Matrix (Fin 1) (Fin 1) ℝ) = (-2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        rw [neg_smul, two_smul, one_add_one_eq_two]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num)]
      linarith
    simp only [A, B, C, D, norm_zero]
    exact ⟨hA, h1_norm.trans (by norm_num), h1_norm.trans (by norm_num), hD,
      by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hGap : (0 : ℝ) < 2 ∧ ∀ t ∈ Ici (0 : ℝ), ∀ z : ℂ, aeval z (D t).charpoly = 0 → z.re ≤ -2 := by
    refine ⟨by norm_num, fun _ _ z hz ↦ ?_⟩
    have hdiag : (-2 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ : Fin 1 ↦ (-2 : ℝ)) := by
      rw [← Matrix.smul_one_eq_diagonal, neg_smul, two_smul, one_add_one_eq_two]
    have hcp : (-2 : Matrix (Fin 1) (Fin 1) ℝ).charpoly = Polynomial.X + Polynomial.C 2 := by
      rw [hdiag, Matrix.charpoly_diagonal]
      simp [sub_eq_add_neg]
    dsimp [D] at hz
    rw [hcp, map_add, aeval_X, aeval_C] at hz
    have hz_eq : z = -2 := by
      have : z + (2 : ℂ) = 0 := by simpa using hz
      exact eq_neg_of_add_eq_zero_left this
    rw [hz_eq]
    norm_num
  exact exists_lower_sylvester_decoupling_on_Ici
    ⟨hCont, hCont, hCont, hCont⟩ hDeriv hBound hGap

end LowerSylvester

end ODE
