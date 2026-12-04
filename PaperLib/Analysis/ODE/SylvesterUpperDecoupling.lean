module

public import PaperLib.Analysis.ODE.SylvesterLowerDecoupling

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Upper Differential Sylvester Decoupling via Improper-Integral Contraction

Contraction-mapping solution of the upper differential Sylvester equation
$$-\varepsilon \dot H_\varepsilon(t) = H_\varepsilon(t) D(t) - B(t)
  + \varepsilon H_\varepsilon(t) L(t) B(t)
  - \varepsilon \bigl(A(t) - B(t) L(t)\bigr) H_\varepsilon(t),
  \qquad t \in [t_0, +\infty),$$
for singularly perturbed linear time-varying systems under bounded $C^1$ coefficients, a uniform
Hurwitz spectral gap $\mathrm{Re}\,\lambda(D(t)) \le -c_1 < 0$, and any continuous uniformly
bounded lower decoupling matrix curve $L$ on $[t_0, +\infty)$ (Kokotović, Khalil, and O'Reilly,
*Singular Perturbation Methods in Control: Analysis and Design*, SIAM, 1999, Chapter 5, §5.3;
Chang, *SIAM J. Math. Anal.* 3 (1972), 520–526):

1. **Adjoint improper-integral Volterra operator**:
   writing $H_\varepsilon(t) = B(t) D(t)^{-1} + Z_\varepsilon(t)$, the boundary condition at
   $+\infty$ yields the improper-integral fixed-point equation
   $$Z_\varepsilon(t) = \Bigl(\int_{t_0}^{+\infty} G(Z_\varepsilon, s)\Phi_\varepsilon(s, t_0)\,ds
     - \int_{t_0}^t G(Z_\varepsilon, s)\Phi_\varepsilon(s, t_0)\,ds\Bigr)\Phi_\varepsilon(t_0, t)
     = \int_t^{+\infty} G(Z_\varepsilon, s)\Phi_\varepsilon(s, t)\,ds,$$
   factoring out the $t$-dependent improper upper tail so continuity, differentiability, $1/2$
   contraction on the closed unit ball, and uniform $O(\varepsilon)$ error bounds follow directly
   from the finite-interval FTC and `ODE.fastMatrixPropagator`.
2. **Main theorem and concrete witness (`ODE.exists_upper_sylvester_decoupling_on_Ici`,
   `ODE.exists_upper_sylvester_decoupling_fin_one`)**:
   uniform existence threshold $\varepsilon^* > 0$ and error constant $K_H \ge 0$ independent of
   the choice of uniformly bounded continuous curve $L$, plus a concrete $1 \times 1$ coupled
   witness.

## Main declarations

- `ODE.exists_upper_sylvester_decoupling_on_Ici`
- `ODE.exists_upper_sylvester_decoupling_fin_one`
-/

public section

open Filter Matrix MeasureTheory Polynomial Set
open scoped BoundedContinuousFunction Matrix.Norms.L2Operator NNReal Topology

namespace ODE

section UpperSylvester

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

private noncomputable def clampIci (t₀ r : ℝ) : Ici t₀ := ⟨max r t₀, le_max_right r t₀⟩

private lemma continuous_clampIci (t₀ : ℝ) : Continuous (clampIci t₀) :=
  Continuous.subtype_mk (continuous_id.max continuous_const) _

private noncomputable def upperSylvesterG {n_r n_f : ℕ}
    (A_bar : ℝ → Matrix (Fin n_r) (Fin n_r) ℝ)
    (B_bar : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ)
    (L_bar : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ)
    (H₀_bar H₀'_bar : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ)
    (t₀ : ℝ) (Z : (Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ) (r : ℝ) :
    Matrix (Fin n_r) (Fin n_f) ℝ :=
  H₀'_bar r + (H₀_bar r + Z (clampIci t₀ r)) * L_bar r * B_bar r -
    (A_bar r - B_bar r * L_bar r) * (H₀_bar r + Z (clampIci t₀ r))

private lemma continuous_upperSylvesterG {n_r n_f : ℕ}
    {A_bar : ℝ → Matrix (Fin n_r) (Fin n_r) ℝ}
    {B_bar : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ}
    {L_bar : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ}
    {H₀_bar H₀'_bar : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ} {t₀ : ℝ}
    (hAb : Continuous A_bar) (hBb : Continuous B_bar) (hLb : Continuous L_bar)
    (hH₀b : Continuous H₀_bar) (hH₀'b : Continuous H₀'_bar)
    (Z : (Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ) :
    Continuous (upperSylvesterG A_bar B_bar L_bar H₀_bar H₀'_bar t₀ Z) := by
  have hZ_bar : Continuous fun r ↦ Z (clampIci t₀ r) := Z.continuous.comp (continuous_clampIci t₀)
  have hH_bar : Continuous fun r ↦ H₀_bar r + Z (clampIci t₀ r) := hH₀b.add hZ_bar
  have hterm1 : Continuous fun r ↦ (H₀_bar r + Z (clampIci t₀ r)) * L_bar r * B_bar r :=
    continuous_rectMatMul (continuous_rectMatMul hH_bar hLb) hBb
  have hterm2 : Continuous fun r ↦ (A_bar r - B_bar r * L_bar r) * (H₀_bar r + Z (clampIci t₀ r)) :=
    continuous_rectMatMul (hAb.sub (continuous_rectMatMul hBb hLb)) hH_bar
  exact (hH₀'b.add hterm1).sub hterm2

private lemma norm_upperSylvesterG_le {n_r n_f : ℕ}
    {A_bar : ℝ → Matrix (Fin n_r) (Fin n_r) ℝ}
    {B_bar : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ}
    {L_bar : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ}
    {H₀_bar H₀'_bar : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ} {t₀ M₀ M_L M_H₀ M_H₀' : ℝ}
    (hM₀ : 0 ≤ M₀) (hML : 0 ≤ M_L) (hMH₀ : 0 ≤ M_H₀)
    (hA_ub : ∀ r, ‖A_bar r‖ ≤ M₀) (hB_ub : ∀ r, ‖B_bar r‖ ≤ M₀)
    (hL_ub : ∀ r, ‖L_bar r‖ ≤ M_L)
    (hH₀_ub : ∀ r, ‖H₀_bar r‖ ≤ M_H₀) (hH₀'_ub : ∀ r, ‖H₀'_bar r‖ ≤ M_H₀')
    {Z : (Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ}
    (hZ : Z ∈ Metric.closedBall (0 : (Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ) 1) (r : ℝ) :
    ‖upperSylvesterG A_bar B_bar L_bar H₀_bar H₀'_bar t₀ Z r‖ ≤
      M_H₀' + (M_H₀ + 1) * M_L * M₀ + (M₀ + M₀ * M_L) * (M_H₀ + 1) := by
  have hZr : ‖Z (clampIci t₀ r)‖ ≤ 1 :=
    (Z.norm_coe_le_norm (clampIci t₀ r)).trans (mem_closedBall_zero_iff.mp hZ)
  have hHr : ‖H₀_bar r + Z (clampIci t₀ r)‖ ≤ M_H₀ + 1 :=
    (norm_add_le _ _).trans (add_le_add (hH₀_ub r) hZr)
  have hHL : ‖(H₀_bar r + Z (clampIci t₀ r)) * L_bar r‖ ≤ (M_H₀ + 1) * M_L :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hHr (hL_ub r) (norm_nonneg _) (by positivity))
  have hHLB : ‖(H₀_bar r + Z (clampIci t₀ r)) * L_bar r * B_bar r‖ ≤ (M_H₀ + 1) * M_L * M₀ :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hHL (hB_ub r) (norm_nonneg _) (by positivity))
  have hBL : ‖B_bar r * L_bar r‖ ≤ M₀ * M_L :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (hB_ub r) (hL_ub r) (norm_nonneg _) hM₀)
  have hABL : ‖A_bar r - B_bar r * L_bar r‖ ≤ M₀ + M₀ * M_L :=
    (norm_sub_le _ _).trans (add_le_add (hA_ub r) hBL)
  have hABLH : ‖(A_bar r - B_bar r * L_bar r) * (H₀_bar r + Z (clampIci t₀ r))‖ ≤
      (M₀ + M₀ * M_L) * (M_H₀ + 1) :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hABL hHr (norm_nonneg _) (by positivity))
  exact (norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (hH₀'_ub r) hHLB)) hABLH)

private lemma norm_upperSylvesterG_sub_le {n_r n_f : ℕ}
    {A_bar : ℝ → Matrix (Fin n_r) (Fin n_r) ℝ}
    {B_bar : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ}
    {L_bar : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ}
    {H₀_bar H₀'_bar : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ} {t₀ M₀ M_L : ℝ}
    (hM₀ : 0 ≤ M₀) (hML : 0 ≤ M_L)
    (hA_ub : ∀ r, ‖A_bar r‖ ≤ M₀) (hB_ub : ∀ r, ‖B_bar r‖ ≤ M₀)
    (hL_ub : ∀ r, ‖L_bar r‖ ≤ M_L)
    (Z₁ Z₂ : (Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ) (r : ℝ) :
    ‖upperSylvesterG A_bar B_bar L_bar H₀_bar H₀'_bar t₀ Z₁ r -
      upperSylvesterG A_bar B_bar L_bar H₀_bar H₀'_bar t₀ Z₂ r‖ ≤
      (2 * M_L * M₀ + M₀) * dist Z₁ Z₂ := by
  set dZ : Matrix (Fin n_r) (Fin n_f) ℝ := Z₁ (clampIci t₀ r) - Z₂ (clampIci t₀ r)
  have hdZ_le : ‖dZ‖ ≤ dist Z₁ Z₂ := by
    rw [← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist (clampIci t₀ r)
  have hdiff_id : upperSylvesterG A_bar B_bar L_bar H₀_bar H₀'_bar t₀ Z₁ r -
      upperSylvesterG A_bar B_bar L_bar H₀_bar H₀'_bar t₀ Z₂ r =
      dZ * L_bar r * B_bar r - (A_bar r - B_bar r * L_bar r) * dZ := by
    simp only [upperSylvesterG, dZ, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub]
    abel
  have hL_dZ : ‖dZ * L_bar r‖ ≤ dist Z₁ Z₂ * M_L :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hdZ_le (hL_ub r) (norm_nonneg _) dist_nonneg)
  have hterm1 : ‖dZ * L_bar r * B_bar r‖ ≤ (M_L * M₀) * dist Z₁ Z₂ := by
    have h1 := (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul hL_dZ (hB_ub r) (norm_nonneg _) (by positivity))
    linarith
  have hBL : ‖B_bar r * L_bar r‖ ≤ M₀ * M_L :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (hB_ub r) (hL_ub r) (norm_nonneg _) hM₀)
  have hABL : ‖A_bar r - B_bar r * L_bar r‖ ≤ M₀ + M₀ * M_L :=
    (norm_sub_le _ _).trans (add_le_add (hA_ub r) hBL)
  have hterm2 : ‖(A_bar r - B_bar r * L_bar r) * dZ‖ ≤ (M₀ + M₀ * M_L) * dist Z₁ Z₂ :=
    (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul hABL hdZ_le (norm_nonneg _) (by positivity))
  rw [hdiff_id]
  exact (norm_sub_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

private noncomputable def toEuclideanCLMSymmCLM (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T ↦ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm T
      map_add' := fun T₁ T₂ ↦ map_add _ T₁ T₂
      map_smul' := fun c T ↦ map_smul _ c T }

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

private lemma intervalIntegral_exp_tail_bound {K₁ α₁ ε t T : ℝ}
    (hK₁ : 0 ≤ K₁) (hα₁ : 0 < α₁) (hε : 0 < ε) (_htT : t ≤ T) :
    ∫ s in t..T, K₁ * Real.exp (-(α₁ / ε) * (s - t)) ≤ (K₁ / α₁) * ε := by
  let ant : ℝ → ℝ := fun s ↦ -(K₁ * ε / α₁) * Real.exp (-(α₁ / ε) * (s - t))
  have hder : ∀ s ∈ uIcc t T, HasDerivAt ant (K₁ * Real.exp (-(α₁ / ε) * (s - t))) s :=
    fun s _ ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ -(α₁ / ε) * (r - t)) (-(α₁ / ε)) s := by
        simpa using ((hasDerivAt_id s).sub_const t).const_mul (-(α₁ / ε))
      have hcomp := (Real.hasDerivAt_exp (-(α₁ / ε) * (s - t))).scomp s hlin
      refine (hcomp.const_mul (-(K₁ * ε / α₁))).congr_deriv ?_
      rw [smul_eq_mul]
      field_simp [hα₁.ne', hε.ne']
  have hint_cont : Continuous fun s ↦ K₁ * Real.exp (-(α₁ / ε) * (s - t)) :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hint_cont.intervalIntegrable t T)]
  dsimp [ant]
  rw [sub_self, mul_zero, Real.exp_zero, mul_one, sub_neg_eq_add]
  have hnonpos : -(K₁ * ε / α₁) * Real.exp (-(α₁ / ε) * (T - t)) ≤ 0 := by
    have h1 : 0 ≤ (K₁ * ε / α₁) * Real.exp (-(α₁ / ε) * (T - t)) := by positivity
    linarith
  calc -(K₁ * ε / α₁) * Real.exp (-(α₁ / ε) * (T - t)) + K₁ * ε / α₁
      ≤ 0 + K₁ * ε / α₁ := add_le_add hnonpos le_rfl
    _ = (K₁ / α₁) * ε := by ring

private lemma integrableOn_G_mul_fastPropagator {n_r n_f : ℕ}
    {D : ℝ → Matrix (Fin n_f) (Fin n_f) ℝ} {t₀ ε K₁ α₁ M_G : ℝ}
    (_hK₁ : 0 ≤ K₁) (hα₁ : 0 < α₁) (hε : 0 < ε) (hMG : 0 ≤ M_G)
    (hD_cont : Continuous fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀)))
    (hPhi_dec : ∀ s t : ℝ, s ≤ t →
      ‖fastMatrixPropagator D t₀ ε t s‖ ≤ K₁ * Real.exp (-(α₁ / ε) * (t - s)))
    {g : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ}
    (hg_cont : Continuous g) (hg_ub : ∀ r, ‖g r‖ ≤ M_G) :
    IntegrableOn (fun s ↦ g s * fastMatrixPropagator D t₀ ε s t₀) (Ioi t₀) volume := by
  have hPhi_left : Continuous fun s ↦ fastMatrixPropagator D t₀ ε s t₀ :=
    continuous_fastMatrixPropagator_left ε t₀ hD_cont
  have hprod_cont : Continuous fun s ↦ g s * fastMatrixPropagator D t₀ ε s t₀ :=
    continuous_rectMatMul hg_cont hPhi_left
  let C : ℝ := M_G * K₁ * Real.exp ((α₁ / ε) * t₀)
  have hmaj : IntegrableOn (fun s : ℝ ↦ C * Real.exp (-(α₁ / ε) * s)) (Ioi t₀) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (div_pos hα₁ hε)) t₀).const_mul C
  refine hmaj.mono' hprod_cont.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hts : t₀ ≤ s := le_of_lt hs
  have hexp_eq : Real.exp (-(α₁ / ε) * (s - t₀)) =
      Real.exp ((α₁ / ε) * t₀) * Real.exp (-(α₁ / ε) * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc ‖g s * fastMatrixPropagator D t₀ ε s t₀‖
      ≤ ‖g s‖ * ‖fastMatrixPropagator D t₀ ε s t₀‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ M_G * (K₁ * Real.exp (-(α₁ / ε) * (s - t₀))) :=
        mul_le_mul (hg_ub s) (hPhi_dec t₀ s hts) (norm_nonneg _) hMG
    _ = C * Real.exp (-(α₁ / ε) * s) := by dsimp [C]; rw [hexp_eq]; ring

private noncomputable def upperSylvesterOpFun {n_r n_f : ℕ}
    (D : ℝ → Matrix (Fin n_f) (Fin n_f) ℝ) (t₀ ε : ℝ)
    (G : ((Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ) → ℝ → Matrix (Fin n_r) (Fin n_f) ℝ)
    (Z : (Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ) (t : ℝ) : Matrix (Fin n_r) (Fin n_f) ℝ :=
  ((∫ s in Ioi t₀, G Z s * fastMatrixPropagator D t₀ ε s t₀) -
    ∫ s in t₀..t, G Z s * fastMatrixPropagator D t₀ ε s t₀) *
    fastMatrixPropagator D t₀ ε t₀ t

private lemma continuous_upperSylvesterOpFun {n_r n_f : ℕ}
    {D : ℝ → Matrix (Fin n_f) (Fin n_f) ℝ} {t₀ ε : ℝ}
    (hD_cont : Continuous fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀)))
    {G : ((Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ) → ℝ → Matrix (Fin n_r) (Fin n_f) ℝ}
    (hG_cont : ∀ Z, Continuous (G Z))
    (Z : (Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ) :
    Continuous (upperSylvesterOpFun D t₀ ε G Z) := by
  have hPhi_left : Continuous fun s ↦ fastMatrixPropagator D t₀ ε s t₀ :=
    continuous_fastMatrixPropagator_left ε t₀ hD_cont
  have hPhi_right : Continuous fun t ↦ fastMatrixPropagator D t₀ ε t₀ t :=
    continuous_fastMatrixPropagator_right ε t₀ hD_cont
  have hsub_cont : Continuous fun s ↦ G Z s * fastMatrixPropagator D t₀ ε s t₀ :=
    continuous_rectMatMul (hG_cont Z) hPhi_left
  have hint_cont : Continuous fun t ↦ ∫ s in t₀..t, G Z s * fastMatrixPropagator D t₀ ε s t₀ :=
    intervalIntegral.continuous_primitive (fun a b ↦ hsub_cont.intervalIntegrable a b) t₀
  exact continuous_rectMatMul (continuous_const.sub hint_cont) hPhi_right

private lemma upperSylvesterOpFun_tendsto {n_r n_f : ℕ}
    {D : ℝ → Matrix (Fin n_f) (Fin n_f) ℝ} {t₀ ε : ℝ}
    (hD_cont : Continuous fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀)))
    {G : ((Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ) → ℝ → Matrix (Fin n_r) (Fin n_f) ℝ}
    (hG_cont : ∀ Z, Continuous (G Z))
    (Z : (Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ)
    (hInt : IntegrableOn (fun s ↦ G Z s * fastMatrixPropagator D t₀ ε s t₀) (Ioi t₀) volume)
    (t : ℝ) :
    Tendsto (fun T : ℝ ↦ ∫ s in t..T, G Z s * fastMatrixPropagator D t₀ ε s t)
      atTop (𝓝 (upperSylvesterOpFun D t₀ ε G Z t)) := by
  have hPhi_left : Continuous fun s ↦ fastMatrixPropagator D t₀ ε s t₀ :=
    continuous_fastMatrixPropagator_left ε t₀ hD_cont
  have hsub_cont : Continuous fun s ↦ G Z s * fastMatrixPropagator D t₀ ε s t₀ :=
    continuous_rectMatMul (hG_cont Z) hPhi_left
  let C_inf : Matrix (Fin n_r) (Fin n_f) ℝ :=
    ∫ s in Ioi t₀, G Z s * fastMatrixPropagator D t₀ ε s t₀
  have htend1 : Tendsto
      (fun T : ℝ ↦ ∫ s in t₀..T, G Z s * fastMatrixPropagator D t₀ ε s t₀)
      atTop (𝓝 C_inf) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi t₀ hInt tendsto_id
  have htend2 : Tendsto
      (fun T : ℝ ↦ (∫ s in t₀..T, G Z s * fastMatrixPropagator D t₀ ε s t₀) -
        ∫ s in t₀..t, G Z s * fastMatrixPropagator D t₀ ε s t₀)
      atTop (𝓝 (C_inf - ∫ s in t₀..t, G Z s * fastMatrixPropagator D t₀ ε s t₀)) :=
    htend1.sub_const _
  let rightMul : Matrix (Fin n_r) (Fin n_f) ℝ →L[ℝ] Matrix (Fin n_r) (Fin n_f) ℝ :=
    (rectMatMulBL n_r n_f n_f).flip (fastMatrixPropagator D t₀ ε t₀ t)
  have htend3 := (rightMul.continuous.tendsto _).comp htend2
  refine htend3.congr fun T ↦ ?_
  change ((∫ s in t₀..T, G Z s * fastMatrixPropagator D t₀ ε s t₀) -
      ∫ s in t₀..t, G Z s * fastMatrixPropagator D t₀ ε s t₀) *
      fastMatrixPropagator D t₀ ε t₀ t =
    ∫ s in t..T, G Z s * fastMatrixPropagator D t₀ ε s t
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hsub_cont.intervalIntegrable (μ := volume) t₀ t)
    (hsub_cont.intervalIntegrable (μ := volume) t T)
  have hsub : (∫ s in t₀..T, G Z s * fastMatrixPropagator D t₀ ε s t₀) -
      ∫ s in t₀..t, G Z s * fastMatrixPropagator D t₀ ε s t₀ =
      ∫ s in t..T, G Z s * fastMatrixPropagator D t₀ ε s t₀ :=
    sub_eq_of_eq_add' hadd.symm
  rw [hsub]
  have hcomm := rightMul.intervalIntegral_comp_comm
    (hsub_cont.intervalIntegrable (μ := volume) t T)
  change rightMul (∫ s in t..T, G Z s * fastMatrixPropagator D t₀ ε s t₀) = _
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change G Z s * fastMatrixPropagator D t₀ ε s t₀ * fastMatrixPropagator D t₀ ε t₀ t =
    G Z s * fastMatrixPropagator D t₀ ε s t
  rw [Matrix.mul_assoc, fastMatrixPropagator_mul hD_cont s t₀ t]

private lemma norm_upperSylvesterOpFun_le {n_r n_f : ℕ}
    {D : ℝ → Matrix (Fin n_f) (Fin n_f) ℝ} {t₀ ε K₁ α₁ M_G : ℝ}
    (hK₁ : 0 ≤ K₁) (hα₁ : 0 < α₁) (hε : 0 < ε) (hMG : 0 ≤ M_G)
    (hD_cont : Continuous fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀)))
    (hPhi_dec : ∀ s t : ℝ, s ≤ t →
      ‖fastMatrixPropagator D t₀ ε t s‖ ≤ K₁ * Real.exp (-(α₁ / ε) * (t - s)))
    {G : ((Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ) → ℝ → Matrix (Fin n_r) (Fin n_f) ℝ}
    (hG_cont : ∀ Z, Continuous (G Z))
    {Z : (Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ} (hG_ub : ∀ r, ‖G Z r‖ ≤ M_G) (t : ℝ) :
    ‖upperSylvesterOpFun D t₀ ε G Z t‖ ≤ (K₁ * M_G / α₁) * ε := by
  have hInt := integrableOn_G_mul_fastPropagator hK₁ hα₁ hε hMG hD_cont hPhi_dec (hG_cont Z) hG_ub
  have htend := (upperSylvesterOpFun_tendsto hD_cont hG_cont Z hInt t).norm
  have hPhi_left : Continuous fun s ↦ fastMatrixPropagator D t₀ ε s t :=
    continuous_fastMatrixPropagator_left ε t hD_cont
  have hsub_cont : Continuous fun s ↦ G Z s * fastMatrixPropagator D t₀ ε s t :=
    continuous_rectMatMul (hG_cont Z) hPhi_left
  have hrhs_cont : Continuous fun s ↦ M_G * (K₁ * Real.exp (-(α₁ / ε) * (s - t))) :=
    continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))))
  refine le_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop t] with T htT
  have hpoint : ∀ s ∈ Icc t T,
      ‖G Z s * fastMatrixPropagator D t₀ ε s t‖ ≤
        M_G * (K₁ * Real.exp (-(α₁ / ε) * (s - t))) := fun s hs ↦
    (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (hG_ub s) (hPhi_dec t s hs.1) (norm_nonneg _) hMG)
  have hle1 := (intervalIntegral.norm_integral_le_integral_norm htT).trans
    (intervalIntegral.integral_mono_on htT
      (hsub_cont.norm.intervalIntegrable (μ := volume) t T)
      (hrhs_cont.intervalIntegrable (μ := volume) t T) hpoint)
  rw [intervalIntegral.integral_const_mul] at hle1
  refine hle1.trans ?_
  calc M_G * ∫ s in t..T, K₁ * Real.exp (-(α₁ / ε) * (s - t))
      ≤ M_G * ((K₁ / α₁) * ε) :=
        mul_le_mul_of_nonneg_left (intervalIntegral_exp_tail_bound hK₁ hα₁ hε htT) hMG
    _ = (K₁ * M_G / α₁) * ε := by ring

private lemma norm_upperSylvesterOpFun_sub_le {n_r n_f : ℕ}
    {D : ℝ → Matrix (Fin n_f) (Fin n_f) ℝ} {t₀ ε K₁ α₁ M_G L_lip : ℝ}
    (hK₁ : 0 ≤ K₁) (hα₁ : 0 < α₁) (hε : 0 < ε) (hMG : 0 ≤ M_G) (_hLlip : 0 ≤ L_lip)
    (hLip_le : (K₁ * L_lip / α₁) * ε ≤ 1 / 2)
    (hD_cont : Continuous fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀)))
    (hPhi_dec : ∀ s t : ℝ, s ≤ t →
      ‖fastMatrixPropagator D t₀ ε t s‖ ≤ K₁ * Real.exp (-(α₁ / ε) * (t - s)))
    {G : ((Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ) → ℝ → Matrix (Fin n_r) (Fin n_f) ℝ}
    (hG_cont : ∀ Z, Continuous (G Z))
    {Z₁ Z₂ : (Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ}
    (hG₁_ub : ∀ r, ‖G Z₁ r‖ ≤ M_G) (hG₂_ub : ∀ r, ‖G Z₂ r‖ ≤ M_G)
    (hG_lip : ∀ r, ‖G Z₁ r - G Z₂ r‖ ≤ L_lip * dist Z₁ Z₂) (t : ℝ) :
    ‖upperSylvesterOpFun D t₀ ε G Z₁ t - upperSylvesterOpFun D t₀ ε G Z₂ t‖ ≤
      (1 / 2 : ℝ) * dist Z₁ Z₂ := by
  have hInt1 := integrableOn_G_mul_fastPropagator hK₁ hα₁ hε hMG hD_cont hPhi_dec
    (hG_cont Z₁) hG₁_ub
  have hInt2 := integrableOn_G_mul_fastPropagator hK₁ hα₁ hε hMG hD_cont hPhi_dec
    (hG_cont Z₂) hG₂_ub
  have htend1 := upperSylvesterOpFun_tendsto hD_cont hG_cont Z₁ hInt1 t
  have htend2 := upperSylvesterOpFun_tendsto hD_cont hG_cont Z₂ hInt2 t
  have hPhi_left : Continuous fun s ↦ fastMatrixPropagator D t₀ ε s t :=
    continuous_fastMatrixPropagator_left ε t hD_cont
  have hcont1 := continuous_rectMatMul (hG_cont Z₁) hPhi_left
  have hcont2 := continuous_rectMatMul (hG_cont Z₂) hPhi_left
  have hdiff_cont : Continuous fun s ↦ (G Z₁ s - G Z₂ s) * fastMatrixPropagator D t₀ ε s t :=
    continuous_rectMatMul ((hG_cont Z₁).sub (hG_cont Z₂)) hPhi_left
  have htend_diff : Tendsto
      (fun T : ℝ ↦ ∫ s in t..T, (G Z₁ s - G Z₂ s) * fastMatrixPropagator D t₀ ε s t)
      atTop (𝓝 (upperSylvesterOpFun D t₀ ε G Z₁ t - upperSylvesterOpFun D t₀ ε G Z₂ t)) := by
    refine (htend1.sub htend2).congr fun T ↦ ?_
    rw [← intervalIntegral.integral_sub
      (hcont1.intervalIntegrable (μ := volume) t T)
      (hcont2.intervalIntegrable (μ := volume) t T)]
    exact intervalIntegral.integral_congr fun s _ ↦ by simp only [Matrix.sub_mul]
  have hrhs_cont : Continuous fun s ↦
      (L_lip * dist Z₁ Z₂) * (K₁ * Real.exp (-(α₁ / ε) * (s - t))) :=
    continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))))
  refine le_of_tendsto htend_diff.norm ?_
  filter_upwards [eventually_ge_atTop t] with T htT
  have hpoint : ∀ s ∈ Icc t T,
      ‖(G Z₁ s - G Z₂ s) * fastMatrixPropagator D t₀ ε s t‖ ≤
        (L_lip * dist Z₁ Z₂) * (K₁ * Real.exp (-(α₁ / ε) * (s - t))) := fun s hs ↦
    (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (hG_lip s) (hPhi_dec t s hs.1) (norm_nonneg _) (by positivity))
  have hle1 := (intervalIntegral.norm_integral_le_integral_norm htT).trans
    (intervalIntegral.integral_mono_on htT
      (hdiff_cont.norm.intervalIntegrable (μ := volume) t T)
      (hrhs_cont.intervalIntegrable (μ := volume) t T) hpoint)
  rw [intervalIntegral.integral_const_mul] at hle1
  calc ‖∫ s in t..T, (G Z₁ s - G Z₂ s) * fastMatrixPropagator D t₀ ε s t‖
      ≤ (L_lip * dist Z₁ Z₂) * ∫ s in t..T, K₁ * Real.exp (-(α₁ / ε) * (s - t)) := hle1
    _ ≤ (L_lip * dist Z₁ Z₂) * ((K₁ / α₁) * ε) :=
        mul_le_mul_of_nonneg_left (intervalIntegral_exp_tail_bound hK₁ hα₁ hε htT) (by positivity)
    _ = ((K₁ * L_lip / α₁) * ε) * dist Z₁ Z₂ := by ring
    _ ≤ (1 / 2 : ℝ) * dist Z₁ Z₂ := mul_le_mul_of_nonneg_right hLip_le dist_nonneg

private lemma upperSylvesterOpFun_hasDerivAt {n_r n_f : ℕ}
    {D : ℝ → Matrix (Fin n_f) (Fin n_f) ℝ} {t₀ ε : ℝ}
    (hD_cont : Continuous fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D (max r t₀)))
    {G : ((Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ) → ℝ → Matrix (Fin n_r) (Fin n_f) ℝ}
    (hG_cont : ∀ Z, Continuous (G Z))
    (Z : (Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ) (t : ℝ) :
    HasDerivAt (upperSylvesterOpFun D t₀ ε G Z)
      (-(upperSylvesterOpFun D t₀ ε G Z t * (ε⁻¹ • D (max t t₀))) - G Z t) t := by
  let C_inf : Matrix (Fin n_r) (Fin n_f) ℝ :=
    ∫ s in Ioi t₀, G Z s * fastMatrixPropagator D t₀ ε s t₀
  let J : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ :=
    fun τ ↦ ∫ s in t₀..τ, G Z s * fastMatrixPropagator D t₀ ε s t₀
  have hPhi_left : Continuous fun s ↦ fastMatrixPropagator D t₀ ε s t₀ :=
    continuous_fastMatrixPropagator_left ε t₀ hD_cont
  have hJ_cont_sub : Continuous fun s ↦ G Z s * fastMatrixPropagator D t₀ ε s t₀ :=
    continuous_rectMatMul (hG_cont Z) hPhi_left
  have hJ_deriv : HasDerivAt J (G Z t * fastMatrixPropagator D t₀ ε t t₀) t :=
    intervalIntegral.integral_hasDerivAt_right (hJ_cont_sub.intervalIntegrable t₀ t)
      (hJ_cont_sub.stronglyMeasurableAtFilter _ _) hJ_cont_sub.continuousAt
  have hF_deriv : HasDerivAt (fun τ ↦ C_inf - J τ)
      (-(G Z t * fastMatrixPropagator D t₀ ε t t₀)) t :=
    hJ_deriv.const_sub C_inf
  have hP_deriv : HasDerivAt (fun τ ↦ fastMatrixPropagator D t₀ ε t₀ τ)
      (-(fastMatrixPropagator D t₀ ε t₀ t * (ε⁻¹ • D (max t t₀)))) t :=
    hasDerivAt_fastMatrixPropagator_right hD_cont t₀ t
  have hprod := (rectMatMulBL n_r n_f n_f).hasDerivAt_of_bilinear
    (fun _ ↦ hF_deriv) (fun _ ↦ hP_deriv)
  refine hprod.congr_deriv ?_
  simp only [rectMatMulBL_apply]
  change (C_inf - J t) * (-(fastMatrixPropagator D t₀ ε t₀ t * (ε⁻¹ • D (max t t₀)))) +
      (-(G Z t * fastMatrixPropagator D t₀ ε t t₀)) * fastMatrixPropagator D t₀ ε t₀ t =
    -(upperSylvesterOpFun D t₀ ε G Z t * (ε⁻¹ • D (max t t₀))) - G Z t
  rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc (C_inf - J t),
    Matrix.mul_assoc (G Z t), fastMatrixPropagator_mul hD_cont t t₀ t,
    fastMatrixPropagator_self hD_cont t, Matrix.mul_one]
  change -(upperSylvesterOpFun D t₀ ε G Z t * (ε⁻¹ • D (max t t₀))) + -G Z t =
    -(upperSylvesterOpFun D t₀ ε G Z t * (ε⁻¹ • D (max t t₀))) - G Z t
  rw [sub_eq_add_neg]

private lemma upperSylvester_exists_fixedPoint {n_r n_f : ℕ}
    {t₀ R : ℝ} (hR_nn : 0 ≤ R) (hR_le1 : R ≤ 1)
    {opFun : ((Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ) → ℝ → Matrix (Fin n_r) (Fin n_f) ℝ}
    (hop_cont : ∀ Z, Continuous (opFun Z))
    (hop_norm : ∀ Z ∈ Metric.closedBall (0 : (Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ) 1,
      ∀ t ∈ Ici t₀, ‖opFun Z t‖ ≤ R)
    (hop_diff : ∀ Z₁ ∈ Metric.closedBall (0 : (Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ) 1,
      ∀ Z₂ ∈ Metric.closedBall (0 : (Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ) 1,
      ∀ t ∈ Ici t₀, ‖opFun Z₁ t - opFun Z₂ t‖ ≤ (1 / 2 : ℝ) * dist Z₁ Z₂) :
    ∃ Z ∈ Metric.closedBall (0 : (Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ) 1,
      ∀ (t : ℝ) (ht : t ∈ Ici t₀), Z ⟨t, ht⟩ = opFun Z t := by
  classical
  let ball₁ : Set ((Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ) := Metric.closedBall 0 1
  let op : ((Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ) →
      ((Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ) := fun Z ↦
    if hZ : Z ∈ ball₁ then
      BoundedContinuousFunction.ofNormedAddCommGroup (fun t : Ici t₀ ↦ opFun Z t.1)
        ((hop_cont Z).comp continuous_subtype_val) R fun t ↦ hop_norm Z hZ t.1 t.2
    else 0
  have hmaps : MapsTo op ball₁ ball₁ := fun Z hZ ↦ by
    have hopZ : op Z = BoundedContinuousFunction.ofNormedAddCommGroup
        (fun t : Ici t₀ ↦ opFun Z t.1) ((hop_cont Z).comp continuous_subtype_val) R
        fun t ↦ hop_norm Z hZ t.1 t.2 := by
      simp only [op, hZ, ↓reduceDIte]
    dsimp only [ball₁]
    rw [Metric.mem_closedBall, dist_zero_right, hopZ]
    exact (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hR_nn _).trans hR_le1
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict op ball₁ ball₁) := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun Z₁ Z₂ ↦ ?_⟩
    change dist (op Z₁.1) (op Z₂.1) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist Z₁.1 Z₂.1
    have hop1 : op Z₁.1 = BoundedContinuousFunction.ofNormedAddCommGroup
        (fun t : Ici t₀ ↦ opFun Z₁.1 t.1) ((hop_cont Z₁.1).comp continuous_subtype_val) R
        fun t ↦ hop_norm Z₁.1 Z₁.2 t.1 t.2 := by simp only [op, Z₁.2, ↓reduceDIte]
    have hop2 : op Z₂.1 = BoundedContinuousFunction.ofNormedAddCommGroup
        (fun t : Ici t₀ ↦ opFun Z₂.1 t.1) ((hop_cont Z₂.1).comp continuous_subtype_val) R
        fun t ↦ hop_norm Z₂.1 Z₂.2 t.1 t.2 := by simp only [op, Z₂.2, ↓reduceDIte]
    rw [hop1, hop2, BoundedContinuousFunction.dist_le (by positivity)]
    intro t
    simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    rw [dist_eq_norm]
    exact hop_diff Z₁.1 Z₁.2 Z₂.1 Z₂.2 t.1 t.2
  obtain ⟨Z, hZ_mem, hZ_fix, _, _⟩ := hcontr.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmaps (Metric.mem_closedBall_self zero_le_one)
    (edist_ne_top _ _)
  refine ⟨Z, hZ_mem, fun t ht ↦ ?_⟩
  have h1 : (op Z) ⟨t, ht⟩ = Z ⟨t, ht⟩ := congrFun (congrArg DFunLike.coe hZ_fix) ⟨t, ht⟩
  simp only [op, hZ_mem, ↓reduceDIte, BoundedContinuousFunction.coe_ofNormedAddCommGroup] at h1
  exact h1.symm

/-- **Upper Differential Sylvester Decoupling Theorem on $[t_0, +\infty)$**:
under bounded $C^1$ block regularity of $(A, B, D)$ and uniform Hurwitz spectral gap $c_1 > 0$
for $D$ on $[t_0, +\infty)$, together with a uniform norm bound $M_L \ge 0$, there exist uniform
$\varepsilon^* > 0$ and $K_H \ge 0$ (independent of the specific curve $L$) such that for every
$\varepsilon \in (0, \varepsilon^*)$ and every continuous curve $L$ bounded by $M_L$ on
$[t_0, +\infty)$, the upper differential Sylvester equation
$$-\varepsilon \dot H_\varepsilon(t) = H_\varepsilon(t) D(t) - B(t)
  + \varepsilon H_\varepsilon(t) L(t) B(t)
  - \varepsilon\bigl(A(t) - B(t) L(t)\bigr) H_\varepsilon(t)$$
admits a $C^1$ solution $H_\varepsilon$ on $[t_0, +\infty)$ obeying
`‖H_\varepsilon t - B t * (D t)⁻¹‖ ≤ K_H * ε` for all $t \in [t_0, +\infty)$. -/
theorem exists_upper_sylvester_decoupling_on_Ici {n_r n_f : ℕ}
    {A A' : ℝ → Matrix (Fin n_r) (Fin n_r) ℝ}
    {B B' : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ}
    {D D' : ℝ → Matrix (Fin n_f) (Fin n_f) ℝ} {t₀ M₀ c₁ M_L : ℝ}
    (hCont : ContinuousOn A' (Ici t₀) ∧ ContinuousOn B' (Ici t₀) ∧ ContinuousOn D' (Ici t₀))
    (hDeriv : ∀ t ∈ Ici t₀, HasDerivWithinAt A (A' t) (Ici t₀) t ∧
      HasDerivWithinAt B (B' t) (Ici t₀) t ∧ HasDerivWithinAt D (D' t) (Ici t₀) t)
    (hBound : 0 ≤ M₀ ∧ ∀ t ∈ Ici t₀,
      ‖A t‖ ≤ M₀ ∧ ‖B t‖ ≤ M₀ ∧ ‖D t‖ ≤ M₀ ∧
      ‖A' t‖ ≤ M₀ ∧ ‖B' t‖ ≤ M₀ ∧ ‖D' t‖ ≤ M₀)
    (hGap : 0 < c₁ ∧ ∀ t ∈ Ici t₀, ∀ z : ℂ, aeval z (D t).charpoly = 0 → z.re ≤ -c₁)
    (hML : 0 ≤ M_L) :
    ∃ εStar K_H : ℝ, 0 < εStar ∧ 0 ≤ K_H ∧
      ∀ (ε : ℝ) (L : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ),
        0 < ε → ε < εStar → ContinuousOn L (Ici t₀) → (∀ t ∈ Ici t₀, ‖L t‖ ≤ M_L) →
        ∃ H H' : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ,
          ContinuousOn H' (Ici t₀) ∧
          (∀ t ∈ Ici t₀, HasDerivWithinAt H (H' t) (Ici t₀) t) ∧
          (∀ t ∈ Ici t₀, -ε • H' t =
            H t * D t - B t + ε • (H t * L t * B t) - ε • ((A t - B t * L t) * H t)) ∧
          (∀ t ∈ Ici t₀, ‖H t - B t * (D t)⁻¹‖ ≤ K_H * ε) := by
  obtain ⟨hM₀, hUb⟩ := hBound
  obtain ⟨hc₁, hD_gap⟩ := hGap
  obtain ⟨hD_unit, M_inv, hMinv, hDinv_ub⟩ :=
    uniform_inv_bound_on_Ici hc₁ (fun t ht ↦ (hUb t ht).2.2.1) hD_gap
  obtain ⟨hDinv_cont, hDinv_deriv⟩ :=
    hasDerivWithinAt_matrix_inv_on_Ici hD_unit hDinv_ub
      (fun t ht ↦ (hUb t ht).2.2.2.2.2) (fun t ht ↦ (hDeriv t ht).2.2)
  obtain ⟨ε₁, K₁, α₁, hε₁, hK₁, hα₁, hD_clamp_cont, hPhi_dec⟩ :=
    exists_uniform_fastMatrixPropagator_decay_on_Ici hc₁
      (fun t ht ↦ (hUb t ht).2.2.1) (fun t ht ↦ (hUb t ht).2.2.2.2.2)
      (fun t ht ↦ (hDeriv t ht).2.2) hD_gap
  let H₀ : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ := fun t ↦ B t * (D t)⁻¹
  let H₀' : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ :=
    fun t ↦ B' t * (D t)⁻¹ - B t * (D t)⁻¹ * D' t * (D t)⁻¹
  have hH₀_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt H₀ (H₀' t) (Ici t₀) t := fun t ht ↦ by
    have hd := (rectMatMulBL n_r n_f n_f).hasDerivWithinAt_of_bilinear
      (hDeriv t ht).2.1 (hDinv_deriv t ht)
    refine hd.congr_deriv ?_
    simp only [H₀', rectMatMulBL_apply, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc,
      sub_eq_add_neg]
    abel
  have hH₀_cont : ContinuousOn H₀ (Ici t₀) := fun t ht ↦ (hH₀_deriv t ht).continuousWithinAt
  have hH₀'_cont : ContinuousOn H₀' (Ici t₀) :=
    (continuousOn_rectMatMul hCont.2.1 hDinv_cont).sub
      (continuousOn_rectMatMul
        (continuousOn_rectMatMul (continuousOn_rectMatMul
          (fun t ht ↦ (hDeriv t ht).2.1.continuousWithinAt) hDinv_cont) hCont.2.2)
        hDinv_cont)
  let M_H₀ : ℝ := M₀ * M_inv
  let M_H₀' : ℝ := M₀ * M_inv + M₀ * M_inv * M₀ * M_inv
  have hMH₀ : 0 ≤ M_H₀ := mul_nonneg hM₀ hMinv
  have hH₀_ub : ∀ t ∈ Ici t₀, ‖H₀ t‖ ≤ M_H₀ := fun t ht ↦
    (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (hUb t ht).2.1 (hDinv_ub t ht) (norm_nonneg _) hM₀)
  have hH₀'_ub : ∀ t ∈ Ici t₀, ‖H₀' t‖ ≤ M_H₀' := fun t ht ↦ by
    have h1 : ‖B' t * (D t)⁻¹‖ ≤ M₀ * M_inv :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul (hUb t ht).2.2.2.2.1 (hDinv_ub t ht) (norm_nonneg _) hM₀)
    have h2a : ‖B t * (D t)⁻¹ * D' t‖ ≤ M₀ * M_inv * M₀ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul (hH₀_ub t ht) (hUb t ht).2.2.2.2.2 (norm_nonneg _) hMH₀)
    have h2 : ‖B t * (D t)⁻¹ * D' t * (D t)⁻¹‖ ≤ M₀ * M_inv * M₀ * M_inv :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul h2a (hDinv_ub t ht) (norm_nonneg _) (by positivity))
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  let M_G : ℝ := M_H₀' + (M_H₀ + 1) * M_L * M₀ + (M₀ + M₀ * M_L) * (M_H₀ + 1)
  let L_lip : ℝ := 2 * M_L * M₀ + M₀
  have hMG : 0 ≤ M_G := by positivity
  have hLlip : 0 ≤ L_lip := by positivity
  let K_H : ℝ := K₁ * M_G / α₁
  have hKH : 0 ≤ K_H := by positivity
  let εStar : ℝ := min ε₁ (min (α₁ / (K₁ * (M_G + 1) + 1)) (α₁ / (2 * K₁ * (L_lip + 1))))
  have hεStar : 0 < εStar := by positivity
  refine ⟨εStar, K_H, hεStar, hKH, fun ε L hε hε_lt hL_cont hL_ub ↦ ?_⟩
  have hε_lt1 : ε < ε₁ := hε_lt.trans_le (min_le_left _ _)
  have hε_lt2 : ε < α₁ / (K₁ * (M_G + 1) + 1) :=
    hε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε_lt3 : ε < α₁ / (2 * K₁ * (L_lip + 1)) :=
    hε_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hKH_eps_le1 : K_H * ε ≤ 1 := by
    have h1 : ε * (K₁ * (M_G + 1) + 1) < α₁ := (lt_div_iff₀ (by positivity)).mp hε_lt2
    have h2 : K₁ * M_G * ε ≤ α₁ := by nlinarith
    calc K_H * ε = (K₁ * M_G * ε) / α₁ := by dsimp [K_H]; ring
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
  let L_bar : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ := fun r ↦ L (max r t₀)
  let H₀_bar : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ := fun r ↦ H₀ (max r t₀)
  let H₀'_bar : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ := fun r ↦ H₀' (max r t₀)
  have hA_cont : ContinuousOn A (Ici t₀) := fun t ht ↦ (hDeriv t ht).1.continuousWithinAt
  have hB_cont : ContinuousOn B (Ici t₀) := fun t ht ↦ (hDeriv t ht).2.1.continuousWithinAt
  have hAb_cont : Continuous A_bar :=
    hA_cont.comp_continuous (continuous_id.max continuous_const) fun r ↦ le_max_right r t₀
  have hBb_cont : Continuous B_bar :=
    hB_cont.comp_continuous (continuous_id.max continuous_const) fun r ↦ le_max_right r t₀
  have hLb_cont : Continuous L_bar :=
    hL_cont.comp_continuous (continuous_id.max continuous_const) fun r ↦ le_max_right r t₀
  have hH₀b_cont : Continuous H₀_bar :=
    hH₀_cont.comp_continuous (continuous_id.max continuous_const) fun r ↦ le_max_right r t₀
  have hH₀'b_cont : Continuous H₀'_bar :=
    hH₀'_cont.comp_continuous (continuous_id.max continuous_const) fun r ↦ le_max_right r t₀
  let G := upperSylvesterG A_bar B_bar L_bar H₀_bar H₀'_bar t₀
  have hG_cont : ∀ Z, Continuous (G Z) :=
    continuous_upperSylvesterG hAb_cont hBb_cont hLb_cont hH₀b_cont hH₀'b_cont
  have hA_ub : ∀ r, ‖A_bar r‖ ≤ M₀ := fun r ↦ (hUb _ (le_max_right r t₀)).1
  have hB_ub : ∀ r, ‖B_bar r‖ ≤ M₀ := fun r ↦ (hUb _ (le_max_right r t₀)).2.1
  have hL_ub' : ∀ r, ‖L_bar r‖ ≤ M_L := fun r ↦ hL_ub _ (le_max_right r t₀)
  have hH₀_ub' : ∀ r, ‖H₀_bar r‖ ≤ M_H₀ := fun r ↦ hH₀_ub _ (le_max_right r t₀)
  have hH₀'_ub' : ∀ r, ‖H₀'_bar r‖ ≤ M_H₀' := fun r ↦ hH₀'_ub _ (le_max_right r t₀)
  have hG_ub : ∀ Z ∈ Metric.closedBall (0 : (Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ) 1,
      ∀ r, ‖G Z r‖ ≤ M_G := fun Z hZ r ↦
    norm_upperSylvesterG_le hM₀ hML hMH₀ hA_ub hB_ub hL_ub' hH₀_ub' hH₀'_ub' hZ r
  have hG_lip : ∀ Z₁ Z₂ : (Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ,
      ∀ r, ‖G Z₁ r - G Z₂ r‖ ≤ L_lip * dist Z₁ Z₂ := fun Z₁ Z₂ r ↦
    norm_upperSylvesterG_sub_le hM₀ hML hA_ub hB_ub hL_ub' Z₁ Z₂ r
  let opFun := upperSylvesterOpFun D t₀ ε G
  have hopFun_cont : ∀ Z, Continuous (opFun Z) :=
    continuous_upperSylvesterOpFun hD_clamp_cont hG_cont
  have hopFun_norm_le :
      ∀ Z ∈ Metric.closedBall (0 : (Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ) 1,
      ∀ t ∈ Ici t₀, ‖opFun Z t‖ ≤ K_H * ε := fun Z hZ t _ ↦
    norm_upperSylvesterOpFun_le (zero_le_one.trans hK₁) hα₁ hε hMG hD_clamp_cont
      (hPhi_dec ε hε hε_lt1) hG_cont (hG_ub Z hZ) t
  have hopFun_diff_le :
      ∀ Z₁ ∈ Metric.closedBall (0 : (Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ) 1,
      ∀ Z₂ ∈ Metric.closedBall (0 : (Ici t₀) →ᵇ Matrix (Fin n_r) (Fin n_f) ℝ) 1,
      ∀ t ∈ Ici t₀, ‖opFun Z₁ t - opFun Z₂ t‖ ≤ (1 / 2 : ℝ) * dist Z₁ Z₂ :=
    fun Z₁ hZ₁ Z₂ hZ₂ t _ ↦
      norm_upperSylvesterOpFun_sub_le (zero_le_one.trans hK₁) hα₁ hε hMG hLlip hLip_eps_le
        hD_clamp_cont (hPhi_dec ε hε hε_lt1) hG_cont (hG_ub Z₁ hZ₁) (hG_ub Z₂ hZ₂)
        (hG_lip Z₁ Z₂) t
  obtain ⟨Z, hZ_mem, hZ_eq⟩ := upperSylvester_exists_fixedPoint (mul_nonneg hKH hε.le)
    hKH_eps_le1 hopFun_cont hopFun_norm_le hopFun_diff_le
  let Z_ext : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ := fun r ↦ Z (clampIci t₀ r)
  let H : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ := fun r ↦ H₀ r + Z_ext r
  let H' : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ :=
    fun r ↦ -(Z_ext r * (ε⁻¹ • D r)) - (H r * L r * B r - (A r - B r * L r) * H r)
  have hZ_ext_cont : Continuous Z_ext := Z.continuous.comp (continuous_clampIci t₀)
  have hH_cont_Ici : ContinuousOn H (Ici t₀) := hH₀_cont.add hZ_ext_cont.continuousOn
  have hH'_cont_Ici : ContinuousOn H' (Ici t₀) := by
    have hD_cont_Ici : ContinuousOn D (Ici t₀) := fun t ht ↦ (hDeriv t ht).2.2.continuousWithinAt
    have h1 := (continuousOn_rectMatMul hZ_ext_cont.continuousOn (hD_cont_Ici.const_smul ε⁻¹)).neg
    have h2 := continuousOn_rectMatMul (continuousOn_rectMatMul hH_cont_Ici hL_cont) hB_cont
    have h3 := continuousOn_rectMatMul (hA_cont.sub (continuousOn_rectMatMul hB_cont hL_cont))
      hH_cont_Ici
    exact h1.sub (h2.sub h3)
  have hZ_ext_deriv : ∀ t ∈ Ici t₀,
      HasDerivWithinAt Z_ext (-(Z_ext t * (ε⁻¹ • D t)) - G Z t) (Ici t₀) t := fun t ht ↦ by
    have h1 :=
      (upperSylvesterOpFun_hasDerivAt (ε := ε) hD_clamp_cont hG_cont Z t).hasDerivWithinAt
        (s := Ici t₀)
    have hagree : ∀ r ∈ Ici t₀, Z_ext r = opFun Z r := fun r hr ↦ by
      have hclamp : clampIci t₀ r = ⟨r, hr⟩ := Subtype.ext (max_eq_left hr)
      dsimp [Z_ext]; rw [hclamp, hZ_eq r hr]
    have h2 : HasDerivWithinAt Z_ext
        (-(opFun Z t * (ε⁻¹ • D (max t t₀))) - G Z t) (Ici t₀) t :=
      h1.congr hagree (hagree t ht)
    rwa [max_eq_left ht, ← hagree t ht] at h2
  refine ⟨H, H', hH'_cont_Ici, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · refine ((hH₀_deriv t ht).add (hZ_ext_deriv t ht)).congr_deriv ?_
    have hG_at_t : G Z t = H₀' t + H t * L t * B t - (A t - B t * L t) * H t := by
      simp only [G, upperSylvesterG, A_bar, B_bar, L_bar, H₀_bar, H₀'_bar, H, Z_ext,
        max_eq_left ht]
    dsimp [H']; rw [hG_at_t]; abel
  · have hH₀_D : H₀ t * D t = B t := by
      dsimp [H₀]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul (D t) (hD_unit t ht), Matrix.mul_one]
    have hZ_eq_sub : Z_ext t = H t - H₀ t := by dsimp [H]; abel
    have h1 : -ε • H' t = ε • (Z_ext t * (ε⁻¹ • D t)) +
        ε • (H t * L t * B t) - ε • ((A t - B t * L t) * H t) := by
      dsimp [H']
      rw [neg_smul]
      simp only [smul_sub, smul_neg, neg_sub, sub_neg_eq_add]
      abel
    have h2 : ε • (Z_ext t * (ε⁻¹ • D t)) = H t * D t - B t := by
      rw [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hε.ne', one_smul, hZ_eq_sub,
        Matrix.sub_mul, hH₀_D]
    rw [h1, h2]
  · have hclamp : clampIci t₀ t = ⟨t, ht⟩ := Subtype.ext (max_eq_left ht)
    have hdiff : H t - B t * (D t)⁻¹ = opFun Z t := by
      dsimp [H, H₀, Z_ext]; rw [add_sub_cancel_left, hclamp, hZ_eq t ht]
    rw [hdiff]
    exact hopFun_norm_le Z hZ_mem t ht

/-- **Concrete $1 \times 1$ coupled upper Sylvester witness** (standard Lean axioms): for constant
blocks `A = -1`, `B = 1`, `D = -2`, and `M_L = 1` on $[0, +\infty)$,
`ODE.exists_upper_sylvester_decoupling_on_Ici` yields $C^1$ solutions $H_\varepsilon$ for every
continuous curve $L$ with `‖L t‖ ≤ 1`, solving the upper differential Sylvester equation with
uniform $O(\varepsilon)$ distance to $B D^{-1} = -1/2$. -/
theorem exists_upper_sylvester_decoupling_fin_one :
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ -1
    let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let D : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ -2
    ∃ εStar K_H : ℝ, 0 < εStar ∧ 0 ≤ K_H ∧
      ∀ (ε : ℝ) (L : ℝ → Matrix (Fin 1) (Fin 1) ℝ),
        0 < ε → ε < εStar → ContinuousOn L (Ici 0) → (∀ t ∈ Ici (0 : ℝ), ‖L t‖ ≤ 1) →
        ∃ H H' : ℝ → Matrix (Fin 1) (Fin 1) ℝ,
          ContinuousOn H' (Ici 0) ∧
          (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt H (H' t) (Ici 0) t) ∧
          (∀ t ∈ Ici (0 : ℝ), -ε • H' t =
            H t * D t - B t + ε • (H t * L t * B t) - ε • ((A t - B t * L t) * H t)) ∧
          (∀ t ∈ Ici (0 : ℝ), ‖H t - B t * (D t)⁻¹‖ ≤ K_H * ε) := by
  intro A B D
  have h1_norm : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    simp
  have hCont : ContinuousOn (fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) (Ici 0) :=
    continuousOn_const
  have hDeriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt A 0 (Ici 0) t ∧
      HasDerivWithinAt B 0 (Ici 0) t ∧ HasDerivWithinAt D 0 (Ici 0) t := fun t _ ↦
    ⟨hasDerivWithinAt_const t (Ici 0) _, hasDerivWithinAt_const t (Ici 0) _,
      hasDerivWithinAt_const t (Ici 0) _⟩
  have hBound : (0 : ℝ) ≤ 2 ∧ ∀ t ∈ Ici (0 : ℝ),
      ‖A t‖ ≤ 2 ∧ ‖B t‖ ≤ 2 ∧ ‖D t‖ ≤ 2 ∧
      ‖(0 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 2 ∧ ‖(0 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 2 ∧
      ‖(0 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 2 := by
    refine ⟨by norm_num, fun _ _ ↦ ?_⟩
    have hA : ‖(-1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 2 := by
      rw [norm_neg]; exact h1_norm.trans (by norm_num)
    have hD : ‖(-2 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 2 := by
      have heq : (-2 : Matrix (Fin 1) (Fin 1) ℝ) = (-2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        rw [neg_smul, two_smul, one_add_one_eq_two]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num)]
      linarith
    simp only [A, B, D, norm_zero]
    exact ⟨hA, h1_norm.trans (by norm_num), hD, by norm_num, by norm_num, by norm_num⟩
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
  exact exists_upper_sylvester_decoupling_on_Ici
    ⟨hCont, hCont, hCont⟩ hDeriv hBound hGap zero_le_one

end UpperSylvester

end ODE
