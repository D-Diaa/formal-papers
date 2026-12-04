module

public import PaperLib.Geometry.Euclidean.TubularCollar.NormalNeighborhood
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.ODE.InitialCondition

/-!
# Smooth Outward-Transversal Flows and Implicit Flow-Box Collar Coordinates

Auxiliary infrastructure for boundary collar diffeomorphisms on bounded $C^m$ domains
$\Omega \subset \mathbb{R}^n$ ($n \ge 1$, $m \ge 2$):

1. **Smooth outward-transversal vector fields**
   (`EuclideanGeometry.exists_smooth_outward_field`): patching local unit outward normals via
   exponential-power kernels produces $X \in C^\omega(\mathbb{R}^n; \mathbb{R}^n)$ globally
   Lipschitz with $\langle X(\eta), N(\eta) \rangle \ge 1/2$ for all $\eta \in \partial\Omega$.
2. **Global flow equivariance and positive Jacobian determinant**
   (`EuclideanGeometry.flow_equivariance`, `EuclideanGeometry.flow_fderiv_comp_neg`,
   `EuclideanGeometry.flow_det_fderiv_pos`): the global flow $\psi_\tau$ of $X$ satisfies
   $D_x\psi_\tau(y)\,X(y) = X(\psi_\tau(y))$ and $\det D_x\psi_\tau(x) > 0$.
3. **Normalized local boundary charts and $C^m$ implicit flow-box coordinates**
   (`EuclideanGeometry.exists_normalized_boundary_chart`,
   `EuclideanGeometry.exists_implicit_flow_collar_coords`): constructing a $C^m$ chart
   $G \colon V \to \partial\Omega$ with $DG(0) = \mathrm{id}_{T_{y_0}\partial\Omega}$ and solving
   $t_\Omega(\psi_{-\sigma(x)}(x)) = 0$ via the $C^m$ implicit function theorem.

## Main declarations

- `EuclideanGeometry.exists_smooth_outward_field`: smooth globally Lipschitz vector field
  transversal to $\partial\Omega$.
- `EuclideanGeometry.flow_equivariance`: spatial differential equivariance along flow lines.
- `EuclideanGeometry.flow_det_fderiv_pos`: strict positivity of the flow Jacobian determinant.
- `EuclideanGeometry.exists_normalized_boundary_chart`: local $C^m$ boundary parametrization
  tangent to the identity at $0$.
- `EuclideanGeometry.exists_implicit_flow_collar_coords`: $C^m$ boundary-hit time $\sigma$ and open
  flow-box collars around $\partial\Omega$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace EuclideanGeometry

section SmoothTransversalFlow

/-- Real-analytic radial exponential-power kernel $x \mapsto \exp(-(c \langle x - \xi, x - \xi
\rangle)^p)$ used to localize unit outward normals smoothly without losing analyticity or global
Lipschitz regularity. -/
private noncomputable def gaussianPowerKernel {n : ℕ} (c : ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    (p : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-((c * ⟪x - ξ, x - ξ⟫) ^ p))

private theorem contDiff_gaussianPowerKernel {n : ℕ} (c : ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    (p : ℕ) : ContDiff ℝ ⊤ (gaussianPowerKernel c ξ p) := by
  unfold gaussianPowerKernel
  have hsub : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ x - ξ) :=
    contDiff_id.sub contDiff_const
  have hq : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ c * ⟪x - ξ, x - ξ⟫) :=
    contDiff_const.mul (ContDiff.inner ℝ hsub hsub)
  exact Real.contDiff_exp.comp (hq.pow p).neg

private theorem lipschitzWith_gaussianPowerTerm {n : ℕ} {c : ℝ} (hc : 0 < c)
    (ξ v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) {p : ℕ} (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x ↦ gaussianPowerKernel c ξ p x • v) := by
  let M : ℝ := max (2 * (p : ℝ) * c ^ p) (2 * (p : ℝ))
  have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_right _ _)
  refine ⟨⟨M, hM_nn⟩, lipschitzWith_of_nnNorm_fderiv_le
    (((contDiff_gaussianPowerKernel c ξ p).smul contDiff_const).differentiable (by simp))
    (fun x ↦ ?_)⟩
  change ‖fderiv ℝ (fun x ↦ gaussianPowerKernel c ξ p x • v) x‖ ≤ M
  let q : ℝ := c * ⟪x - ξ, x - ξ⟫
  have hq_eq : q = c * ‖x - ξ‖ ^ 2 := by
    dsimp [q]
    rw [real_inner_self_eq_norm_sq]
  have hq_nn : 0 ≤ q := by
    rw [hq_eq]
    positivity
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - ξ)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_id x).sub_const ξ
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y - ξ, y - ξ⟫)
      ((fderivInnerCLM ℝ (x - ξ, x - ξ)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) x :=
    h1.inner ℝ h1
  have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ c * ⟪y - ξ, y - ξ⟫)
      (c • ((fderivInnerCLM ℝ (x - ξ, x - ξ)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))))) x :=
    h2.const_mul c
  have hd4 : HasDerivAt (fun t : ℝ ↦ -(t ^ p)) (-(↑p * q ^ (p - 1) * 1)) q :=
    ((hasDerivAt_id q).fun_pow p).neg
  have hd5 : HasDerivAt Real.exp (Real.exp (-(q ^ p))) (-(q ^ p)) :=
    Real.hasDerivAt_exp (-(q ^ p))
  have h6 := (hd5.comp_hasFDerivAt x (hd4.comp_hasFDerivAt x h3)).smul_const v
  change ‖fderiv ℝ
    (fun y ↦ (Real.exp ∘ (fun t ↦ -(t ^ p)) ∘ fun y ↦ c * ⟪y - ξ, y - ξ⟫) y • v) x‖ ≤ M
  rw [h6.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ hM_nn fun w ↦ ?_
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    fderivInnerCLM_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, hv, mul_one]
  have hexp_pos : 0 < Real.exp (-(q ^ p)) := Real.exp_pos _
  have hinner_bound : |⟪x - ξ, w⟫ + ⟪w, x - ξ⟫| ≤ 2 * ‖x - ξ‖ * ‖w‖ := by
    calc |⟪x - ξ, w⟫ + ⟪w, x - ξ⟫|
        ≤ |⟪x - ξ, w⟫| + |⟪w, x - ξ⟫| := abs_add_le _ _
      _ ≤ ‖x - ξ‖ * ‖w‖ + ‖w‖ * ‖x - ξ‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ = 2 * ‖x - ξ‖ * ‖w‖ := by ring
  have hstep1 : |Real.exp (-(q ^ p)) * (-(↑p * q ^ (p - 1)) *
      (c * (⟪x - ξ, w⟫ + ⟪w, x - ξ⟫)))| ≤
      (Real.exp (-(q ^ p)) * (2 * (p : ℝ) * q ^ (p - 1) * c * ‖x - ξ‖)) * ‖w‖ := by
    rw [abs_mul, abs_of_pos hexp_pos, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) * q ^ (p - 1)),
      abs_mul, abs_of_pos hc]
    calc Real.exp (-(q ^ p)) * ((p : ℝ) * q ^ (p - 1) * (c * |⟪x - ξ, w⟫ + ⟪w, x - ξ⟫|))
        ≤ Real.exp (-(q ^ p)) * ((p : ℝ) * q ^ (p - 1) * (c * (2 * ‖x - ξ‖ * ‖w‖))) := by
          gcongr
      _ = (Real.exp (-(q ^ p)) * (2 * (p : ℝ) * q ^ (p - 1) * c * ‖x - ξ‖)) * ‖w‖ := by ring
  refine hstep1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
  by_cases hx1 : ‖x - ξ‖ ≤ 1
  · have hq_le : q ≤ c := by
      rw [hq_eq]
      have hsq : ‖x - ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x - ξ)]
      nlinarith
    have hexp_le : Real.exp (-(q ^ p)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith [pow_nonneg hq_nn p]
    have hpow_eq : c ^ (p - 1) * c = c ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel hp]
    have h1_le : Real.exp (-(q ^ p)) * (2 * (p : ℝ) * q ^ (p - 1) * c * ‖x - ξ‖) ≤
        2 * (p : ℝ) * c ^ p := by
      calc Real.exp (-(q ^ p)) * (2 * (p : ℝ) * q ^ (p - 1) * c * ‖x - ξ‖)
          ≤ 1 * (2 * (p : ℝ) * c ^ (p - 1) * c * 1) := by
            gcongr
        _ = 2 * (p : ℝ) * c ^ p := by
            calc 1 * (2 * (p : ℝ) * c ^ (p - 1) * c * 1)
                = 2 * (p : ℝ) * (c ^ (p - 1) * c) := by ring
              _ = 2 * (p : ℝ) * c ^ p := by rw [hpow_eq]
    exact h1_le.trans (le_max_left _ _)
  · push Not at hx1
    have hnorm_sq : ‖x - ξ‖ ≤ ‖x - ξ‖ ^ 2 := by nlinarith
    have hcq : c * ‖x - ξ‖ ≤ q := by
      rw [hq_eq]
      exact mul_le_mul_of_nonneg_left hnorm_sq hc.le
    have hpow_q : q ^ (p - 1) * q = q ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel hp]
    have hexp_mul : Real.exp (-(q ^ p)) * q ^ p ≤ 1 := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (q ^ p)]
    have h2_le : Real.exp (-(q ^ p)) * (2 * (p : ℝ) * q ^ (p - 1) * c * ‖x - ξ‖) ≤
        2 * (p : ℝ) := by
      calc Real.exp (-(q ^ p)) * (2 * (p : ℝ) * q ^ (p - 1) * c * ‖x - ξ‖)
          = Real.exp (-(q ^ p)) * (2 * (p : ℝ) * q ^ (p - 1) * (c * ‖x - ξ‖)) := by ring
        _ ≤ Real.exp (-(q ^ p)) * (2 * (p : ℝ) * q ^ (p - 1) * q) := by gcongr
        _ = 2 * (p : ℝ) * (Real.exp (-(q ^ p)) * q ^ p) := by
            rw [mul_assoc (2 * (p : ℝ)), hpow_q]; ring
        _ ≤ 2 * (p : ℝ) * 1 := by gcongr
        _ = 2 * (p : ℝ) := mul_one _
    exact h2_le.trans (le_max_right _ _)

private theorem lipschitzWith_finset_sum {ι E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (s : Finset ι) {f : ι → E → F} {K : ι → ℝ≥0}
    (hf : ∀ i ∈ s, LipschitzWith (K i) (f i)) :
    LipschitzWith (∑ i ∈ s, K i) (fun x ↦ ∑ i ∈ s, f i x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, ← Finset.sum_sub_distrib, NNReal.coe_sum, Finset.sum_mul]
  refine (norm_sum_le s fun i ↦ f i x - f i y).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [← dist_eq_norm]
  exact (hf i hi).dist_le_mul x y

/-- Existence of a smooth, globally Lipschitz vector field $X \colon \mathbb{R}^n \to \mathbb{R}^n$
satisfying $\langle X(\eta), N(\eta) \rangle \ge 1/2$ for every $\eta \in \partial\Omega$. -/
theorem exists_smooth_outward_field {n : ℕ} {m : WithTop ℕ∞} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedCmDomain Ω m) :
    ∃ (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0),
      ContDiff ℝ ⊤ X ∧ LipschitzWith K X ∧
      ∀ η ∈ frontier Ω, 1 / 2 ≤ ⟪X η, boundaryOuterNormal Ω η⟫ := by
  let N := boundaryOuterNormal Ω
  have hN_cont : ContinuousOn N (frontier Ω) := hΩ.continuousOn_boundaryOuterNormal hm
  have hN_norm : ∀ ξ ∈ frontier Ω, ‖N ξ‖ = 1 :=
    fun ξ hξ ↦ IsBoundedCmDomain.norm_boundaryOuterNormal_eq_one hm hΩ hξ
  have hlocal : ∀ ξ : frontier Ω, ∃ δ > 0,
      ∀ η ∈ frontier Ω, dist η ξ.1 < δ → 3 / 4 ≤ ⟪N η, N ξ.1⟫ := by
    intro ξ
    have hcont_at : ContinuousWithinAt
        (fun η : EuclideanSpace ℝ (Fin n) ↦ ⟪N η, N ξ.1⟫) (frontier Ω) ξ.1 :=
      (hN_cont ξ.1 ξ.2).inner continuousWithinAt_const
    have hval : ⟪N ξ.1, N ξ.1⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hN_norm ξ.1 ξ.2, one_pow]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont_at (1 / 4) (by norm_num)
    refine ⟨δ, hδ_pos, fun η hη hdist ↦ ?_⟩
    have h1 := hδ hη hdist
    rw [hval, Real.dist_eq, abs_lt] at h1
    linarith
  choose δ hδ_pos hδ_bound using hlocal
  obtain ⟨s, hs⟩ := hΩ.isCompact_frontier.elim_finite_subcover
    (fun ξ : frontier Ω ↦ Metric.ball ξ.1 (δ ξ / 2)) (fun _ ↦ Metric.isOpen_ball)
    fun η hη ↦ mem_iUnion.mpr ⟨⟨η, hη⟩, Metric.mem_ball_self (half_pos (hδ_pos ⟨η, hη⟩))⟩
  let p : ℕ := 10 * s.card + 3
  have hp_ge3 : 3 ≤ p := by omega
  have hp_ge1 : 1 ≤ p := by omega
  let c : frontier Ω → ℝ := fun ξ ↦ 2 / (δ ξ) ^ 2
  have hc_pos : ∀ ξ : frontier Ω, 0 < c ξ := fun ξ ↦ by
    dsimp [c]; exact div_pos two_pos (sq_pos_of_pos (hδ_pos ξ))
  let term : frontier Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun ξ x ↦ gaussianPowerKernel (c ξ) ξ.1 p x • N ξ.1
  have hterm_C : ∀ ξ : frontier Ω, ContDiff ℝ ⊤ (term ξ) := fun ξ ↦
    (contDiff_gaussianPowerKernel (c ξ) ξ.1 p).smul contDiff_const
  have hterm_lip : ∀ ξ : frontier Ω, ∃ Kξ : ℝ≥0, LipschitzWith Kξ (term ξ) := fun ξ ↦
    lipschitzWith_gaussianPowerTerm (hc_pos ξ) ξ.1 (N ξ.1) (hN_norm ξ.1 ξ.2) hp_ge1
  choose Kterm hKterm using hterm_lip
  let X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ ∑ ξ ∈ s, term ξ x
  refine ⟨X, ∑ ξ ∈ s, Kterm ξ, ContDiff.sum fun ξ _ ↦ hterm_C ξ,
    lipschitzWith_finset_sum s fun ξ _ ↦ hKterm ξ, fun η hη ↦ ?_⟩
  obtain ⟨ξ₀, hξ₀s, hη_ball₀⟩ := mem_iUnion₂.mp (hs hη)
  have hinner_eq : ⟪X η, N η⟫ =
      ∑ ξ ∈ s, gaussianPowerKernel (c ξ) ξ.1 p η * ⟪N ξ.1, N η⟫ := by
    dsimp [X, term]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [real_inner_smul_left]
  have hξ₀_bound : 3 / 5 ≤ gaussianPowerKernel (c ξ₀) ξ₀.1 p η * ⟪N ξ₀.1, N η⟫ := by
    have hdist0 : dist η ξ₀.1 < δ ξ₀ / 2 := Metric.mem_ball.mp hη_ball₀
    have hnorm0 : ‖η - ξ₀.1‖ ≤ δ ξ₀ / 2 := by
      rw [← dist_eq_norm]; exact hdist0.le
    have hN_near : 3 / 4 ≤ ⟪N ξ₀.1, N η⟫ := by
      rw [real_inner_comm]
      exact hδ_bound ξ₀ η hη (lt_trans hdist0 (half_lt_self (hδ_pos ξ₀)))
    have hq_le : c ξ₀ * ⟪η - ξ₀.1, η - ξ₀.1⟫ ≤ 1 / 2 := by
      rw [real_inner_self_eq_norm_sq]
      dsimp [c]
      have hsq : ‖η - ξ₀.1‖ ^ 2 ≤ (δ ξ₀ / 2) ^ 2 := by nlinarith [norm_nonneg (η - ξ₀.1)]
      have hpos : 0 < (δ ξ₀) ^ 2 := sq_pos_of_pos (hδ_pos ξ₀)
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos two_pos]
      nlinarith
    have hq_nn : 0 ≤ c ξ₀ * ⟪η - ξ₀.1, η - ξ₀.1⟫ :=
      mul_nonneg (hc_pos ξ₀).le (real_inner_self_nonneg)
    have hpow_le : (c ξ₀ * ⟪η - ξ₀.1, η - ξ₀.1⟫) ^ p ≤ 1 / 5 := by
      calc (c ξ₀ * ⟪η - ξ₀.1, η - ξ₀.1⟫) ^ p
          ≤ (1 / 2 : ℝ) ^ p := pow_le_pow_left₀ hq_nn hq_le p
        _ ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hp_ge3
        _ ≤ 1 / 5 := by norm_num
    have hg_ge : 4 / 5 ≤ gaussianPowerKernel (c ξ₀) ξ₀.1 p η := by
      dsimp [gaussianPowerKernel]
      linarith [Real.add_one_le_exp (-((c ξ₀ * ⟪η - ξ₀.1, η - ξ₀.1⟫) ^ p))]
    nlinarith
  have hother_bound : ∀ ξ ∈ s,
      -(1 / (10 * (s.card : ℝ))) ≤ gaussianPowerKernel (c ξ) ξ.1 p η * ⟪N ξ.1, N η⟫ := by
    intro ξ _
    have hg_pos : 0 < gaussianPowerKernel (c ξ) ξ.1 p η := Real.exp_pos _
    by_cases hnear : dist η ξ.1 < δ ξ
    · have hN_pos : 0 ≤ ⟪N ξ.1, N η⟫ := by
        rw [real_inner_comm]
        linarith [hδ_bound ξ η hη hnear]
      have hnonneg : 0 ≤ gaussianPowerKernel (c ξ) ξ.1 p η * ⟪N ξ.1, N η⟫ :=
        mul_nonneg hg_pos.le hN_pos
      linarith [show (0 : ℝ) ≤ 1 / (10 * (s.card : ℝ)) by positivity]
    · rw [not_lt, dist_eq_norm] at hnear
      have hq_ge : 2 ≤ c ξ * ⟪η - ξ.1, η - ξ.1⟫ := by
        rw [real_inner_self_eq_norm_sq]
        dsimp [c]
        have hδp := hδ_pos ξ
        have hsq : (δ ξ) ^ 2 ≤ ‖η - ξ.1‖ ^ 2 := by nlinarith
        rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hδp)]
        nlinarith
      have h2p_ge : 10 * (s.card : ℝ) ≤ (2 : ℝ) ^ p := by
        have hnat : 10 * s.card < 2 ^ p :=
          lt_of_le_of_lt (by omega : 10 * s.card ≤ p) Nat.lt_two_pow_self
        exact_mod_cast hnat.le
      have hpow_ge : 10 * (s.card : ℝ) ≤ (c ξ * ⟪η - ξ.1, η - ξ.1⟫) ^ p :=
        h2p_ge.trans (pow_le_pow_left₀ zero_le_two hq_ge p)
      have hexp_ge : 10 * (s.card : ℝ) ≤ Real.exp ((c ξ * ⟪η - ξ.1, η - ξ.1⟫) ^ p) := by
        linarith [Real.add_one_le_exp ((c ξ * ⟪η - ξ.1, η - ξ.1⟫) ^ p)]
      have hg_le : gaussianPowerKernel (c ξ) ξ.1 p η ≤ 1 / (10 * (s.card : ℝ)) := by
        have hcard_pos : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨ξ₀, hξ₀s⟩
        dsimp [gaussianPowerKernel]
        rw [Real.exp_neg, one_div]
        exact (inv_le_inv₀ (Real.exp_pos _) (mul_pos (by norm_num) hcard_pos)).mpr hexp_ge
      have hinner_ge : -1 ≤ ⟪N ξ.1, N η⟫ := by
        have habs := abs_real_inner_le_norm (N ξ.1) (N η)
        rw [hN_norm ξ.1 ξ.2, hN_norm η hη, mul_one] at habs
        exact (abs_le.mp habs).1
      nlinarith
  rw [hinner_eq, ← Finset.add_sum_erase s _ hξ₀s]
  have hsum_er :
      ∑ ξ ∈ s.erase ξ₀, -(1 / (10 * (s.card : ℝ))) ≤
        ∑ ξ ∈ s.erase ξ₀, gaussianPowerKernel (c ξ) ξ.1 p η * ⟪N ξ.1, N η⟫ :=
    Finset.sum_le_sum fun ξ hξ ↦ hother_bound ξ (Finset.mem_of_mem_erase hξ)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_er
  have hcard_le : ((s.erase ξ₀).card : ℝ) ≤ (s.card : ℝ) := by
    exact_mod_cast Finset.card_erase_le
  have htail : -(1 / 10 : ℝ) ≤ ((s.erase ξ₀).card : ℝ) * -(1 / (10 * (s.card : ℝ))) := by
    have hpos_card : 0 < (s.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨ξ₀, hξ₀s⟩
    have h1 : ((s.erase ξ₀).card : ℝ) * (1 / (10 * (s.card : ℝ))) ≤ 1 / 10 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  linarith

/-- Spatial differential equivariance $D_x\psi_\tau(y)\,X(y) = X(\psi_\tau(y))$ along the global
flow of a smooth Lipschitz vector field $X$. -/
theorem flow_equivariance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {X : E → E} {K : ℝ≥0} (hX_C : ContDiff ℝ ⊤ X) (hX_lip : LipschitzWith K X)
    (τ : ℝ) (y : E) :
    fderiv ℝ (fun x ↦ ODE.globalSolution X hX_lip x τ) y (X y) =
      X (ODE.globalSolution X hX_lip y τ) := by
  have hX_C1 : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) X := hX_C.of_le le_top
  let ψτ : E → E := fun x ↦ ODE.globalSolution X hX_lip x τ
  have hψτ_diff : DifferentiableAt ℝ ψτ y :=
    ((ODE.contDiff_globalSolution_apply X hX_lip hX_C1 τ).differentiable (by simp)) y
  have h1 : HasDerivAt (fun s : ℝ ↦ ψτ (ODE.globalSolution X hX_lip y s))
      (fderiv ℝ ψτ y (X y)) 0 := by
    have hsol0 : HasDerivAt (ODE.globalSolution X hX_lip y) (X y) 0 := by
      simpa [ODE.globalSolution_zero] using ODE.hasDerivAt_globalSolution X hX_lip y 0
    have hfd : HasFDerivAt ψτ (fderiv ℝ ψτ y) (ODE.globalSolution X hX_lip y 0) := by
      rw [ODE.globalSolution_zero]; exact hψτ_diff.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hsol0
  have h2 : HasDerivAt (fun s : ℝ ↦ ODE.globalSolution X hX_lip (ψτ y) s) (X (ψτ y)) 0 := by
    simpa [ODE.globalSolution_zero] using ODE.hasDerivAt_globalSolution X hX_lip (ψτ y) 0
  have heq : (fun s : ℝ ↦ ψτ (ODE.globalSolution X hX_lip y s)) =
      (fun s : ℝ ↦ ODE.globalSolution X hX_lip (ψτ y) s) := by
    ext s
    dsimp [ψτ]
    rw [← ODE.globalSolution_add, ← ODE.globalSolution_add, add_comm]
  rw [heq] at h1
  exact h1.unique h2

/-- Inverse chain-rule identity
$D_x\psi_{-\tau}(\psi_\tau(x)) \circ D_x\psi_\tau(x) = \mathrm{id}$. -/
theorem flow_fderiv_comp_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {X : E → E} {K : ℝ≥0} (hX_C : ContDiff ℝ ⊤ X) (hX_lip : LipschitzWith K X)
    (τ : ℝ) (x : E) :
    (fderiv ℝ (fun z ↦ ODE.globalSolution X hX_lip z (-τ))
        (ODE.globalSolution X hX_lip x τ)).comp
      (fderiv ℝ (fun z ↦ ODE.globalSolution X hX_lip z τ) x) =
      ContinuousLinearMap.id ℝ E := by
  have hX_C1 : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) X := hX_C.of_le le_top
  let ψτ : E → E := fun z ↦ ODE.globalSolution X hX_lip z τ
  let ψm : E → E := fun z ↦ ODE.globalSolution X hX_lip z (-τ)
  have hd1 : DifferentiableAt ℝ ψτ x :=
    ((ODE.contDiff_globalSolution_apply X hX_lip hX_C1 τ).differentiable (by simp)) x
  have hd2 : DifferentiableAt ℝ ψm (ψτ x) :=
    ((ODE.contDiff_globalSolution_apply X hX_lip hX_C1 (-τ)).differentiable (by simp)) (ψτ x)
  have hcomp : HasFDerivAt (ψm ∘ ψτ)
      ((fderiv ℝ ψm (ψτ x)).comp (fderiv ℝ ψτ x)) x :=
    hd2.hasFDerivAt.comp x hd1.hasFDerivAt
  have hid : ψm ∘ ψτ = id := by
    ext z
    simp [ψm, ψτ, ← ODE.globalSolution_add]
  rw [hid] at hcomp
  exact hcomp.unique (hasFDerivAt_id x)

/-- Strict positivity of the spatial flow Jacobian determinant $\det D_x\psi_\tau(x) > 0$. -/
theorem flow_det_fderiv_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : E → E} {K : ℝ≥0} (hX_C : ContDiff ℝ ⊤ X)
    (hX_lip : LipschitzWith K X) (τ : ℝ) (x : E) :
    0 < (fderiv ℝ (fun z ↦ ODE.globalSolution X hX_lip z τ) x).det := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hX_C1 : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) X := hX_C.of_le le_top
  let g : ℝ → ℝ := fun s ↦ (fderiv ℝ (fun z ↦ ODE.globalSolution X hX_lip z s) x).det
  have hne : ∀ s : ℝ, g s ≠ 0 := by
    intro s h0
    have hcomp := congrArg ContinuousLinearMap.det (flow_fderiv_comp_neg hX_C hX_lip s x)
    change LinearMap.det ((fderiv ℝ (fun z ↦ ODE.globalSolution X hX_lip z (-s))
      (ODE.globalSolution X hX_lip x s)).toLinearMap.comp
      (fderiv ℝ (fun z ↦ ODE.globalSolution X hX_lip z s) x).toLinearMap) =
      LinearMap.det LinearMap.id at hcomp
    rw [LinearMap.det_comp, LinearMap.det_id] at hcomp
    change _ * g s = 1 at hcomp
    rw [h0, mul_zero] at hcomp
    exact zero_ne_one hcomp
  have hg0 : g 0 = 1 := by
    have hid : (fun z : E ↦ ODE.globalSolution X hX_lip z 0) = id :=
      funext (ODE.globalSolution_zero X hX_lip)
    dsimp [g]
    rw [hid, fderiv_id]
    exact LinearMap.det_id
  have hg_cont : Continuous g := by
    let Φ : E × ℝ → E := fun p ↦ ODE.globalSolution X hX_lip p.1 p.2
    have hΦ_C : ContDiff ℝ ∞ Φ := ODE.contDiff_globalSolution X hX_lip hX_C1
    have hfd_cont : Continuous (fun s : ℝ ↦
        (fderiv ℝ Φ (x, s)).comp (ContinuousLinearMap.inl ℝ E ℝ)) :=
      (((contDiff_infty_iff_fderiv.mp hΦ_C).2.continuous).comp
        (continuous_const.prodMk continuous_id)).clm_comp continuous_const
    have hg_eq : g = fun s : ℝ ↦
        ((fderiv ℝ Φ (x, s)).comp (ContinuousLinearMap.inl ℝ E ℝ)).det := by
      ext s
      have h1 : HasFDerivAt (fun z : E ↦ Φ (z, s))
          ((fderiv ℝ Φ (x, s)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x := by
        have h2 : HasFDerivAt Φ (fderiv ℝ Φ (x, s)) (x, s) :=
          ((hΦ_C.differentiable (by simp)) (x, s)).hasFDerivAt
        exact h2.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x s)
      dsimp [g]
      rw [h1.fderiv]
    rw [hg_eq]
    exact ContinuousLinearMap.continuous_det.comp hfd_cont
  by_contra hle
  push Not at hle
  have hlt : g τ < 0 := lt_of_le_of_ne hle (hne τ)
  have h0_mem : (0 : ℝ) ∈ uIcc (g 0) (g τ) := by
    rw [uIcc_of_ge (by linarith)]
    exact ⟨hlt.le, by linarith⟩
  obtain ⟨s, _, hs0⟩ := intermediate_value_uIcc hg_cont.continuousOn h0_mem
  exact hne s hs0

end SmoothTransversalFlow

/-! ### 2. Local Normalized Boundary Charts and Implicit Flow-Box Coordinates -/

section ImplicitCollarCoordinates

/-- Basic order arithmetic for regularity orders $m \in \mathbb{N}_\infty$ with $m \ge 2$. -/
theorem withTopENat_coe_ge_two {m : ℕ∞} (hm : 2 ≤ m) :
    2 ≤ (m : WithTop ℕ∞) ∧ 1 ≤ (m : WithTop ℕ∞) ∧ (m : WithTop ℕ∞) ≠ 0 ∧
      1 ≤ (m : WithTop ℕ∞) - 1 ∧ ((m : WithTop ℕ∞) - 1) + 1 = (m : WithTop ℕ∞) := by
  have hm2 : 2 ≤ (m : WithTop ℕ∞) := WithTop.coe_le_coe.mpr hm
  have hm1 : 1 ≤ (m : WithTop ℕ∞) := le_trans (by norm_num) hm2
  have hm0 : (m : WithTop ℕ∞) ≠ 0 := by rintro h; rw [h] at hm1; simp at hm1
  cases m with
  | top =>
    have htop1 : ((⊤ : ℕ∞) : WithTop ℕ∞) - 1 = ((⊤ : ℕ∞) : WithTop ℕ∞) := rfl
    refine ⟨hm2, hm1, hm0, ?_, ?_⟩ <;> rw [htop1] <;> simp
  | coe k =>
    have hk : 2 ≤ k := by exact_mod_cast hm
    have hsub : (((k : ℕ∞) : WithTop ℕ∞) - 1) = (((k - 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := rfl
    have hadd : (((k - 1 : ℕ) : ℕ∞) : WithTop ℕ∞) + 1 =
        (((k - 1 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := rfl
    refine ⟨hm2, hm1, hm0, ?_, ?_⟩
    · rw [hsub]; rw [← Nat.cast_one]; exact Nat.cast_le.mpr (by omega)
    · rw [hsub, hadd]; exact congrArg Nat.cast (by omega : (k - 1) + 1 = k)

/-- Existence of a local $C^m$ boundary parametrization $G \colon V \to \partial\Omega$ from an
open neighborhood $V$ of $0$ in $(N(\xi_0))^\perp$ with $G(0) = \xi_0$ and $DG(0)u = u$. -/
theorem exists_normalized_boundary_chart {n : ℕ} {m : ℕ∞} (hm : 2 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedCmDomain Ω (m : WithTop ℕ∞))
    {ξ₀ : EuclideanSpace ℝ (Fin n)} (hξ₀ : ξ₀ ∈ frontier Ω) :
    let N₀ := boundaryOuterNormal Ω ξ₀
    let T := (ℝ ∙ N₀)ᗮ
    ∃ (V : Set T) (G : T → EuclideanSpace ℝ (Fin n)),
      IsOpen V ∧ (0 : T) ∈ V ∧ ContDiffOn ℝ (m : WithTop ℕ∞) G V ∧ G 0 = ξ₀ ∧
      (∀ w ∈ V, G w ∈ frontier Ω) ∧ ∀ u : T, fderiv ℝ G 0 u = (u : EuclideanSpace ℝ (Fin n)) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨hm2, hm1, hm0, _, _⟩ := withTopENat_coe_ge_two hm
  obtain ⟨U₀, φ, hU₀, hξ₀U₀, hφ, hgrad₀, hΩU₀, hfrU₀⟩ := hΩ.exists_definingFun_eq_sets hm1 hξ₀
  have hd₀ : fderiv ℝ φ ξ₀ ≠ 0 := (hgrad₀ ξ₀ hξ₀U₀).2
  have hφAt : ∀ z ∈ U₀, ContDiffAt ℝ (m : WithTop ℕ∞) φ z := fun z hz ↦
    hφ.contDiffAt (hU₀.mem_nhds hz)
  have hstrict : HasStrictFDerivAt φ (fderiv ℝ φ ξ₀) ξ₀ :=
    (hφAt ξ₀ hξ₀U₀).hasStrictFDerivAt_fderiv hm0
  obtain ⟨v₀, hv₀⟩ := ContinuousLinearMap.exists_ne_zero hd₀
  have hrange : (fderiv ℝ φ ξ₀).range = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    refine ⟨(y / fderiv ℝ φ ξ₀ v₀) • v₀, ?_⟩
    simp [div_mul_cancel₀ _ hv₀]
  have hker : (fderiv ℝ φ ξ₀).ker.ClosedComplemented :=
    (fderiv ℝ φ ξ₀).ker_closedComplemented_of_finiteDimensional_range
  obtain ⟨e, hξ₀_src, he_src_sub, he_C, he_symm_C, hslice⟩ :=
    hstrict.exists_isSliceChart_preimage_zero hrange hker hU₀ hξ₀U₀ hφAt
  let K := (fderiv ℝ φ ξ₀).ker
  let N₀ := boundaryOuterNormal Ω ξ₀
  let T := (ℝ ∙ N₀)ᗮ
  have hN₀_eq : N₀ = ‖gradient φ ξ₀‖⁻¹ • gradient φ ξ₀ :=
    hΩ.boundaryOuterNormal_eq_of_definingFun hξ₀ hU₀ hξ₀U₀ (hφ.of_le hm1) hd₀ hΩU₀ hfrU₀
  have hg₀_ne : gradient φ ξ₀ ≠ 0 := by
    intro h0; apply hd₀; ext v
    have hv := DFunLike.congr_fun (congrArg (InnerProductSpace.toDual ℝ E) h0) v
    rwa [toDual_gradient, map_zero] at hv
  have hK_eq_T : K = T := by
    ext v
    rw [LinearMap.mem_ker]
    have hdual := DFunLike.congr_fun (toDual_gradient (f := φ) (x := ξ₀)) v
    rw [InnerProductSpace.toDual_apply_apply] at hdual
    change (fderiv ℝ φ ξ₀) v = 0 ↔ v ∈ T
    rw [← hdual, Submodule.mem_orthogonal_singleton_iff_inner_right, hN₀_eq, real_inner_smul_left]
    simp [inv_ne_zero (norm_ne_zero_iff.mpr hg₀_ne)]
  let emb : T → E := fun w ↦ e ξ₀ + (w : E)
  have hemb_C : ContDiff ℝ (m : WithTop ℕ∞) emb := contDiff_const.add T.subtypeL.contDiff
  let V₀ : Set T := emb ⁻¹' e.target
  have hV₀_open : IsOpen V₀ := e.open_target.preimage hemb_C.continuous
  have h0V₀ : (0 : T) ∈ V₀ := by
    change e ξ₀ + ((0 : T) : E) ∈ e.target
    simpa using e.map_source hξ₀_src
  let G₀ : T → E := fun w ↦ e.symm (emb w)
  have hG₀_C : ContDiffOn ℝ (m : WithTop ℕ∞) G₀ V₀ := fun w hw ↦
    ((he_symm_C (emb w) hw).comp w hemb_C.contDiffAt).contDiffWithinAt
  have hG₀0 : G₀ 0 = ξ₀ := by
    dsimp [G₀, emb]; simpa using e.left_inv hξ₀_src
  have hφξ₀ : φ ξ₀ = 0 := (hfrU₀ ▸ ⟨hξ₀, hξ₀U₀⟩ : ξ₀ ∈ {x ∈ U₀ | φ x = 0}).2
  have heξ₀_ker : e ξ₀ ∈ K := (hslice.mem_iff hξ₀_src).mp hφξ₀
  have hG₀V_mem : ∀ w ∈ V₀, G₀ w ∈ frontier Ω := by
    intro w hw
    have hsrc : G₀ w ∈ e.source := e.map_target hw
    have hwK : (w : E) ∈ K := by rw [hK_eq_T]; exact w.2
    have hemb_ker : emb w ∈ K := Submodule.add_mem K heξ₀_ker hwK
    have hφGw : φ (G₀ w) = 0 := by
      change G₀ w ∈ φ ⁻¹' {0}
      rw [hslice.mem_iff hsrc, e.right_inv hw]
      exact hemb_ker
    exact (hfrU₀.symm ▸ ⟨he_src_sub hsrc, hφGw⟩ : G₀ w ∈ frontier Ω ∩ U₀).1
  have hG₀_diff0 : DifferentiableAt ℝ G₀ 0 :=
    (hG₀_C.differentiableOn hm0).differentiableAt (hV₀_open.mem_nhds h0V₀)
  have hφ_diff0 : DifferentiableAt ℝ φ ξ₀ :=
    ((hφ.of_le hm1).differentiableOn one_ne_zero).differentiableAt (hU₀.mem_nhds hξ₀U₀)
  have he_diff0 : DifferentiableAt ℝ e ξ₀ := (he_C ξ₀ hξ₀_src).differentiableAt hm0
  have hG₀_T : ∀ u : T, fderiv ℝ G₀ 0 u ∈ T := by
    intro u
    suffices hK : fderiv ℝ G₀ 0 u ∈ K by rwa [hK_eq_T] at hK
    rw [LinearMap.mem_ker]
    have hev0 : (φ ∘ G₀) =ᶠ[𝓝 (0 : T)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hV₀_open.mem_nhds h0V₀] with w hw
      have hGw_fr : G₀ w ∈ frontier Ω := hG₀V_mem w hw
      have hGw_U₀ : G₀ w ∈ U₀ := he_src_sub (e.map_target hw)
      exact (hfrU₀ ▸ ⟨hGw_fr, hGw_U₀⟩ : G₀ w ∈ {x ∈ U₀ | φ x = 0}).2
    have hcomp := (hG₀0 ▸ hφ_diff0).hasFDerivAt.comp (0 : T) hG₀_diff0.hasFDerivAt
    have h0 := DFunLike.congr_fun
      ((hcomp.congr_of_eventuallyEq hev0.symm).unique (hasFDerivAt_const (0 : ℝ) (0 : T))) u
    rwa [hG₀0] at h0
  have hG₀_inj : Function.Injective (fderiv ℝ G₀ 0) := by
    have hev_id : (e ∘ G₀) =ᶠ[𝓝 (0 : T)] emb := by
      filter_upwards [hV₀_open.mem_nhds h0V₀] with w hw
      exact e.right_inv hw
    have hcomp := (hG₀0 ▸ he_diff0).hasFDerivAt.comp (0 : T) hG₀_diff0.hasFDerivAt
    have hemb_fd : HasFDerivAt emb T.subtypeL (0 : T) := by
      simpa [emb] using (hasFDerivAt_const (e ξ₀) (0 : T)).fun_add T.subtypeL.hasFDerivAt
    have heq := (hcomp.congr_of_eventuallyEq hev_id.symm).unique hemb_fd
    intro u₁ u₂ hu
    have h1 := DFunLike.congr_fun heq u₁
    have h2 := DFunLike.congr_fun heq u₂
    simp only [ContinuousLinearMap.comp_apply, hu] at h1
    apply Subtype.ext
    change T.subtypeL u₁ = T.subtypeL u₂
    rw [← h1, ← h2]
    exact (ContinuousLinearMap.comp_apply _ _ u₂).symm
  let L_sub : T →ₗ[ℝ] T :=
    { toFun := fun u ↦ ⟨fderiv ℝ G₀ 0 u, hG₀_T u⟩
      map_add' := fun u v ↦ Subtype.ext (map_add _ u v)
      map_smul' := fun c u ↦ Subtype.ext (map_smul _ c u) }
  have hL_inj : Function.Injective L_sub := fun u₁ u₂ h ↦ hG₀_inj (congrArg Subtype.val h)
  let L_equiv : T ≃L[ℝ] T :=
    (LinearEquiv.ofBijective L_sub ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
      ).toContinuousLinearEquiv
  let V : Set T := L_equiv.symm ⁻¹' V₀
  let G : T → E := fun z ↦ G₀ (L_equiv.symm z)
  refine ⟨V, G, hV₀_open.preimage L_equiv.symm.continuous,
    by change L_equiv.symm 0 ∈ V₀; simpa using h0V₀,
    hG₀_C.comp L_equiv.symm.contDiff.contDiffOn fun _ hz ↦ hz,
    by dsimp [G]; simp [hG₀0],
    fun z hz ↦ hG₀V_mem _ hz,
    fun u ↦ ?_⟩
  have hcomp : HasFDerivAt G ((fderiv ℝ G₀ 0).comp (L_equiv.symm : T →L[ℝ] T)) 0 := by
    have h0 : HasFDerivAt G₀ (fderiv ℝ G₀ 0) (L_equiv.symm 0) := by
      simpa using hG₀_diff0.hasFDerivAt
    exact h0.comp 0 L_equiv.symm.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hLu : L_sub (L_equiv.symm u) = u := L_equiv.apply_symm_apply u
  exact congrArg Subtype.val hLu

private theorem mem_nhds_prod_ball {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {S : Set (α × β)} {a : α} {b : β} (hS : S ∈ 𝓝 (a, b)) :
    ∃ δ > 0, ∃ ρ > 0, ∀ x ∈ Metric.ball a δ, ∀ y ∈ Metric.ball b ρ, (x, y) ∈ S := by
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hS
  obtain ⟨U, hU, V, hV, hUV⟩ := hS
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hV
  exact ⟨δ, hδ_pos, ρ, hρ_pos, fun x hx y hy ↦ hUV ⟨hδ_sub hx, hρ_sub hy⟩⟩

private theorem exists_flow_tube_pos_time {n : ℕ} (hn : 1 ≤ n) {m : ℕ∞} (hm : 2 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedCmDomain Ω (m : WithTop ℕ∞))
    {r : ℝ} (hr_pos : 0 < r) (hr : IsNormalNeighborhoodRadius Ω (m : WithTop ℕ∞) r)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hX_C : ContDiff ℝ ⊤ X) (hX_lip : LipschitzWith K X)
    (hX_out : ∀ η ∈ frontier Ω, 1 / 2 ≤ ⟪X η, boundaryOuterNormal Ω η⟫) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧
      ∀ y ∈ frontier Ω, ∀ τ ∈ Icc (-τ₀) τ₀,
        ODE.globalSolution X hX_lip y τ ∈ tubularNeighborhood (frontier Ω) r ∧
        1 / 4 < ⟪gradient (Metric.orientedDist Ω) (ODE.globalSolution X hX_lip y τ),
          X (ODE.globalSolution X hX_lip y τ)⟫ := by
  obtain ⟨hm2, _, _, _, _⟩ := withTopENat_coe_ge_two hm
  have hX_C1 : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) X := hX_C.of_le le_top
  have hB_open : IsOpen (tubularNeighborhood (frontier Ω) r) :=
    isOpen_tubularNeighborhood (frontier Ω) r
  have ht_Cm : ContDiffOn ℝ (m : WithTop ℕ∞) (Metric.orientedDist Ω)
      (tubularNeighborhood (frontier Ω) r) := hr.2.1.2.2.2.1
  have hψ_C : ContDiff ℝ ∞
      (Function.uncurry fun τ x ↦ ODE.globalSolution X hX_lip x τ) :=
    (ODE.contDiff_globalSolution X hX_lip hX_C1).comp (contDiff_snd.prodMk contDiff_fst)
  have hgrad_cont : ContinuousOn (gradient (Metric.orientedDist Ω))
      (tubularNeighborhood (frontier Ω) r) := by
    let toVec := (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry.toContinuousLinearMap
    have hfd_C1 : ContDiffOn ℝ 1 (fderiv ℝ (Metric.orientedDist Ω))
        (tubularNeighborhood (frontier Ω) r) :=
      (ht_Cm.of_le hm2).fderiv_of_isOpen hB_open (by norm_num)
    exact (toVec.contDiff.comp_contDiffOn hfd_C1).continuousOn
  have hloc_tube : ∀ y : frontier Ω, ∃ δ > 0, ∃ ρ > 0,
      ∀ τ ∈ Ioo (-δ) δ, ∀ x ∈ Metric.ball y.1 ρ,
        ODE.globalSolution X hX_lip x τ ∈ tubularNeighborhood (frontier Ω) r ∧
        1 / 4 < ⟪gradient (Metric.orientedDist Ω) (ODE.globalSolution X hX_lip x τ),
          X (ODE.globalSolution X hX_lip x τ)⟫ := by
    intro y
    have h1 : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin n) |
        ODE.globalSolution X hX_lip p.2 p.1 ∈ tubularNeighborhood (frontier Ω) r} :=
      hB_open.preimage hψ_C.continuous
    have hcont2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ⟪gradient (Metric.orientedDist Ω) (ODE.globalSolution X hX_lip p.2 p.1),
          X (ODE.globalSolution X hX_lip p.2 p.1)⟫)
        {p : ℝ × EuclideanSpace ℝ (Fin n) |
          ODE.globalSolution X hX_lip p.2 p.1 ∈ tubularNeighborhood (frontier Ω) r} :=
      (hgrad_cont.comp hψ_C.continuous.continuousOn fun _ hp ↦ hp).inner
        (hX_C.continuous.comp hψ_C.continuous).continuousOn
    have hS_open : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin n) |
        ODE.globalSolution X hX_lip p.2 p.1 ∈ tubularNeighborhood (frontier Ω) r ∧
        1 / 4 < ⟪gradient (Metric.orientedDist Ω) (ODE.globalSolution X hX_lip p.2 p.1),
          X (ODE.globalSolution X hX_lip p.2 p.1)⟫} :=
      hcont2.isOpen_inter_preimage h1 (isOpen_lt continuous_const continuous_id)
    have hyB : y.1 ∈ tubularNeighborhood (frontier Ω) r := by
      rw [mem_tubularNeighborhood_iff, Metric.infDist_zero_of_mem y.2]; exact hr_pos
    have hgrad_y : gradient (Metric.orientedDist Ω) y.1 = boundaryOuterNormal Ω y.1 := by
      rw [← (hr.2.2.2.2 y.1 hyB).1, hr.2.1.2.2.1 y.1 y.2]
    have h0_mem : ((0 : ℝ), y.1) ∈ {p : ℝ × EuclideanSpace ℝ (Fin n) |
        ODE.globalSolution X hX_lip p.2 p.1 ∈ tubularNeighborhood (frontier Ω) r ∧
        1 / 4 < ⟪gradient (Metric.orientedDist Ω) (ODE.globalSolution X hX_lip p.2 p.1),
          X (ODE.globalSolution X hX_lip p.2 p.1)⟫} := by
      change ODE.globalSolution X hX_lip y.1 0 ∈ tubularNeighborhood (frontier Ω) r ∧
        1 / 4 < ⟪gradient (Metric.orientedDist Ω) (ODE.globalSolution X hX_lip y.1 0),
          X (ODE.globalSolution X hX_lip y.1 0)⟫
      rw [ODE.globalSolution_zero, hgrad_y, real_inner_comm]
      exact ⟨hyB, by linarith [hX_out y.1 y.2]⟩
    obtain ⟨δ, hδ_pos, ρ, hρ_pos, hUV⟩ := mem_nhds_prod_ball (hS_open.mem_nhds h0_mem)
    refine ⟨δ, hδ_pos, ρ, hρ_pos, fun τ hτ x hx ↦ hUV τ ?_ x hx⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hτ
  choose δ_y hδ_y_pos ρ_y hρ_y_pos h_tube_y using hloc_tube
  obtain ⟨s_fr, hs_fr⟩ := hΩ.isCompact_frontier.elim_finite_subcover
    (fun y : frontier Ω ↦ Metric.ball y.1 (ρ_y y)) (fun _ ↦ Metric.isOpen_ball)
    fun η hη ↦ mem_iUnion.mpr ⟨⟨η, hη⟩, Metric.mem_ball_self (hρ_y_pos ⟨η, hη⟩)⟩
  let S_times : Finset ℝ := s_fr.image fun y ↦ δ_y y / 2
  have hS_ne : S_times.Nonempty := by
    obtain ⟨η₀, hη₀⟩ := hΩ.frontier_nonempty hn
    obtain ⟨y₀, hy₀s, _⟩ := mem_iUnion₂.mp (hs_fr hη₀)
    exact ⟨δ_y y₀ / 2, Finset.mem_image_of_mem _ hy₀s⟩
  let τ₀ : ℝ := S_times.min' hS_ne
  have hτ₀_pos : 0 < τ₀ := by
    rw [Finset.lt_min'_iff]
    intro t ht
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht
    exact half_pos (hδ_y_pos y)
  refine ⟨τ₀, hτ₀_pos, fun y hy τ hτ ↦ ?_⟩
  obtain ⟨yi, hyi_s, hy_ball⟩ := mem_iUnion₂.mp (hs_fr hy)
  have hτ₀_le : τ₀ ≤ δ_y yi / 2 :=
    Finset.min'_le S_times (δ_y yi / 2) (Finset.mem_image_of_mem _ hyi_s)
  have hδ_pos := hδ_y_pos yi
  exact h_tube_y yi τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ y hy_ball

private theorem exists_flow_tube_data {n : ℕ} (hn : 1 ≤ n) {m : ℕ∞} (hm : 2 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedCmDomain Ω (m : WithTop ℕ∞))
    {r : ℝ} (hr_pos : 0 < r) (hr : IsNormalNeighborhoodRadius Ω (m : WithTop ℕ∞) r)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hX_C : ContDiff ℝ ⊤ X) (hX_lip : LipschitzWith K X)
    (hX_out : ∀ η ∈ frontier Ω, 1 / 2 ≤ ⟪X η, boundaryOuterNormal Ω η⟫) :
    ∃ τ₀ τ₁ : ℝ,
      0 < τ₀ ∧ 0 < τ₁ ∧ τ₁ < τ₀ ∧
      (∀ y ∈ frontier Ω, ∀ τ ∈ Icc (-τ₀) τ₀,
        ODE.globalSolution X hX_lip y τ ∈ tubularNeighborhood (frontier Ω) r ∧
        1 / 4 < ⟪gradient (Metric.orientedDist Ω) (ODE.globalSolution X hX_lip y τ),
          X (ODE.globalSolution X hX_lip y τ)⟫) ∧
      (∀ y ∈ frontier Ω, ∀ τ ∈ Icc (-τ₀) τ₀,
        (τ < 0 ↔ ODE.globalSolution X hX_lip y τ ∈ Ω) ∧
        (τ = 0 ↔ ODE.globalSolution X hX_lip y τ ∈ frontier Ω) ∧
        (0 < τ ↔ ODE.globalSolution X hX_lip y τ ∈ (closure Ω)ᶜ)) ∧
      (∀ {y₁ y₂ : EuclideanSpace ℝ (Fin n)} {s₁ s₂ : ℝ},
        y₁ ∈ frontier Ω → y₂ ∈ frontier Ω →
        s₁ ∈ Ioo (-τ₁) τ₁ → s₂ ∈ Ioo (-τ₁) τ₁ →
        ODE.globalSolution X hX_lip y₁ s₁ = ODE.globalSolution X hX_lip y₂ s₂ →
        s₁ = s₂ ∧ y₁ = y₂) := by
  obtain ⟨_, hm1, _, _, _⟩ := withTopENat_coe_ge_two hm
  have hB_open : IsOpen (tubularNeighborhood (frontier Ω) r) :=
    isOpen_tubularNeighborhood (frontier Ω) r
  have ht_Cm : ContDiffOn ℝ (m : WithTop ℕ∞) (Metric.orientedDist Ω)
      (tubularNeighborhood (frontier Ω) r) := hr.2.1.2.2.2.1
  obtain ⟨τ₀, hτ₀_pos, hflow_mon⟩ :=
    exists_flow_tube_pos_time hn hm hΩ hr_pos hr hX_C hX_lip hX_out
  have ht_flow_strictMono : ∀ y ∈ frontier Ω,
      StrictMonoOn (fun τ : ℝ ↦ Metric.orientedDist Ω (ODE.globalSolution X hX_lip y τ))
        (Icc (-τ₀) τ₀) := by
    intro y hy
    have hderiv_pos : ∀ τ ∈ interior (Icc (-τ₀) τ₀),
        0 < deriv (fun s : ℝ ↦ Metric.orientedDist Ω (ODE.globalSolution X hX_lip y s)) τ := by
      intro τ hτ
      rw [interior_Icc] at hτ
      have hmemB := (hflow_mon y hy τ (Ioo_subset_Icc_self hτ)).1
      have hfd_t : HasFDerivAt (Metric.orientedDist Ω)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            (gradient (Metric.orientedDist Ω) (ODE.globalSolution X hX_lip y τ)))
          (ODE.globalSolution X hX_lip y τ) :=
        (((ht_Cm.of_le hm1).differentiableOn one_ne_zero).hasGradientAt
          (hB_open.mem_nhds hmemB)).hasFDerivAt
      have hd_comp :
          HasDerivAt (fun s : ℝ ↦ Metric.orientedDist Ω (ODE.globalSolution X hX_lip y s))
          ⟪gradient (Metric.orientedDist Ω) (ODE.globalSolution X hX_lip y τ),
            X (ODE.globalSolution X hX_lip y τ)⟫ τ := by
        simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
          hfd_t.comp_hasDerivAt τ (ODE.hasDerivAt_globalSolution X hX_lip y τ)
      rw [hd_comp.deriv]
      linarith [(hflow_mon y hy τ (Ioo_subset_Icc_self hτ)).2]
    exact strictMonoOn_of_deriv_pos (convex_Icc (-τ₀) τ₀)
      (((ht_Cm.of_le hm1).continuousOn.comp
        ((ODE.continuous_globalSolution_apply X hX_lip y).continuousOn)
        fun τ hτ ↦ (hflow_mon y hy τ hτ).1))
      hderiv_pos
  have ht_flow_signs : ∀ y ∈ frontier Ω, ∀ τ ∈ Icc (-τ₀) τ₀,
      (τ < 0 ↔ ODE.globalSolution X hX_lip y τ ∈ Ω) ∧
      (τ = 0 ↔ ODE.globalSolution X hX_lip y τ ∈ frontier Ω) ∧
      (0 < τ ↔ ODE.globalSolution X hX_lip y τ ∈ (closure Ω)ᶜ) := by
    intro y hy τ hτ
    have hmemB := (hflow_mon y hy τ hτ).1
    have h0_Icc : (0 : ℝ) ∈ Icc (-τ₀) τ₀ := ⟨by linarith, by linarith⟩
    have ht0 : Metric.orientedDist Ω (ODE.globalSolution X hX_lip y 0) = 0 := by
      rw [ODE.globalSolution_zero]; exact (hr.2.2.2.1.2.1 y hy).1
    have hmono := ht_flow_strictMono y hy
    refine ⟨?_, ?_, ?_⟩
    · rw [← (hr.1.2 _ hmemB).2.2.2.1]
      exact ⟨fun hlt ↦ by have h1 := hmono hτ h0_Icc hlt; dsimp only at h1; rwa [ht0] at h1,
        fun ht_lt ↦ by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hgt
          · linarith
          · have h1 := hmono h0_Icc hτ hgt; linarith⟩
    · rw [← (hr.1.2 _ hmemB).2.2.2.2.1]
      exact ⟨fun h0 ↦ by rw [h0, ht0],
        fun ht_eq ↦ by
          rcases lt_trichotomy τ 0 with hlt | rfl | hgt
          · have h1 := hmono hτ h0_Icc hlt; linarith
          · rfl
          · have h1 := hmono h0_Icc hτ hgt; linarith⟩
    · rw [← (hr.1.2 _ hmemB).2.2.2.2.2]
      exact ⟨fun hgt ↦ by have h1 := hmono h0_Icc hτ hgt; dsimp only at h1; rwa [ht0] at h1,
        fun ht_gt ↦ by
          by_contra hle; push Not at hle
          rcases lt_or_eq_of_le hle with hlt | rfl
          · have h1 := hmono hτ h0_Icc hlt; linarith
          · linarith⟩
  refine ⟨τ₀, τ₀ / 2, hτ₀_pos, half_pos hτ₀_pos, half_lt_self hτ₀_pos,
    hflow_mon, ht_flow_signs, ?_⟩
  intro y₁ y₂ s₁ s₂ hy₁ hy₂ hs₁ hs₂ heq
  have hy₂_eq : ODE.globalSolution X hX_lip y₁ (s₁ - s₂) = y₂ := by
    calc ODE.globalSolution X hX_lip y₁ (s₁ - s₂)
        = ODE.globalSolution X hX_lip y₁ (s₁ + -s₂) := by rw [sub_eq_add_neg]
      _ = ODE.globalSolution X hX_lip (ODE.globalSolution X hX_lip y₁ s₁) (-s₂) :=
          ODE.globalSolution_add X hX_lip y₁ s₁ (-s₂)
      _ = ODE.globalSolution X hX_lip (ODE.globalSolution X hX_lip y₂ s₂) (-s₂) := by rw [heq]
      _ = ODE.globalSolution X hX_lip y₂ (s₂ + -s₂) :=
          (ODE.globalSolution_add X hX_lip y₂ s₂ (-s₂)).symm
      _ = y₂ := by simp [ODE.globalSolution_zero]
  have hdiff_Icc : s₁ - s₂ ∈ Icc (-τ₀) τ₀ :=
    ⟨by linarith [hs₁.1, hs₂.2], by linarith [hs₁.2, hs₂.1]⟩
  have hs_eq : s₁ - s₂ = 0 :=
    ((ht_flow_signs y₁ hy₁ (s₁ - s₂) hdiff_Icc).2.1).mpr (hy₂_eq ▸ hy₂)
  refine ⟨sub_eq_zero.mp hs_eq, ?_⟩
  rw [← hy₂_eq, hs_eq, ODE.globalSolution_zero]

private theorem exists_local_implicit_hit_time {n : ℕ} {m : ℕ∞} (hm : 2 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℝ} (hr_pos : 0 < r) (hr : IsNormalNeighborhoodRadius Ω (m : WithTop ℕ∞) r)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hX_C : ContDiff ℝ ⊤ X) (hX_lip : LipschitzWith K X)
    (hX_out : ∀ η ∈ frontier Ω, 1 / 2 ≤ ⟪X η, boundaryOuterNormal Ω η⟫)
    {τ₁ : ℝ} (hτ₁_pos : 0 < τ₁) (y₀ : frontier Ω) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (σy : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen U ∧ y₀.1 ∈ U ∧ ContDiffOn ℝ (m : WithTop ℕ∞) σy U ∧
      ∀ x ∈ U,
        ODE.globalSolution X hX_lip x (-σy x) ∈ frontier Ω ∧
        ODE.globalSolution X hX_lip (ODE.globalSolution X hX_lip x (-σy x)) (σy x) = x ∧
        σy x ∈ Ioo (-τ₁) τ₁ := by
  obtain ⟨_, hm1, hm0, _, _⟩ := withTopENat_coe_ge_two hm
  have hX_C1 : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) X := hX_C.of_le le_top
  have hB_open : IsOpen (tubularNeighborhood (frontier Ω) r) :=
    isOpen_tubularNeighborhood (frontier Ω) r
  have ht_Cm : ContDiffOn ℝ (m : WithTop ℕ∞) (Metric.orientedDist Ω)
      (tubularNeighborhood (frontier Ω) r) := hr.2.1.2.2.2.1
  have hψ_C : ContDiff ℝ ∞
      (Function.uncurry fun τ x ↦ ODE.globalSolution X hX_lip x τ) :=
    (ODE.contDiff_globalSolution X hX_lip hX_C1).comp (contDiff_snd.prodMk contDiff_fst)
  let H : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun p ↦ Metric.orientedDist Ω (ODE.globalSolution X hX_lip p.1 (-p.2))
  let O_H : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    {p | ODE.globalSolution X hX_lip p.1 (-p.2) ∈ tubularNeighborhood (frontier Ω) r}
  have hO_H_open : IsOpen O_H :=
    hB_open.preimage (hψ_C.continuous.comp (continuous_snd.neg.prodMk continuous_fst))
  have hH_C : ContDiffOn ℝ (m : WithTop ℕ∞) H O_H :=
    ht_Cm.comp ((hψ_C.of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (contDiff_snd.neg.prodMk contDiff_fst)).contDiffOn fun _ hp ↦ hp
  have hy₀B : y₀.1 ∈ tubularNeighborhood (frontier Ω) r := by
    rw [mem_tubularNeighborhood_iff, Metric.infDist_zero_of_mem y₀.2]; exact hr_pos
  have hy₀_OH : (y₀.1, (0 : ℝ)) ∈ O_H := by
    change ODE.globalSolution X hX_lip y₀.1 (-0) ∈ tubularNeighborhood (frontier Ω) r
    simpa [ODE.globalSolution_zero] using hy₀B
  have hH_at : ContDiffAt ℝ (m : WithTop ℕ∞) H (y₀.1, (0 : ℝ)) :=
    hH_C.contDiffAt (hO_H_open.mem_nhds hy₀_OH)
  have hH_val : H (y₀.1, (0 : ℝ)) = 0 := by
    dsimp [H]; rw [neg_zero, ODE.globalSolution_zero]; exact (hr.2.2.2.1.2.1 y₀.1 y₀.2).1
  have hgrad_y₀ : gradient (Metric.orientedDist Ω) y₀.1 = boundaryOuterNormal Ω y₀.1 := by
    rw [← (hr.2.2.2.2 y₀.1 hy₀B).1, hr.2.1.2.2.1 y₀.1 y₀.2]
  have hd_α : HasDerivAt (fun α : ℝ ↦ H (y₀.1, α))
      (-⟪boundaryOuterNormal Ω y₀.1, X y₀.1⟫) 0 := by
    have hfd_t : HasFDerivAt (Metric.orientedDist Ω)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (gradient (Metric.orientedDist Ω) y₀.1)) y₀.1 :=
      (((ht_Cm.of_le hm1).differentiableOn one_ne_zero).hasGradientAt
        (hB_open.mem_nhds hy₀B)).hasFDerivAt
    have hd_ψneg : HasDerivAt (fun α : ℝ ↦ ODE.globalSolution X hX_lip y₀.1 (-α)) (-X y₀.1) 0 := by
      have h1 := HasDerivAt.scomp (0 : ℝ)
        (ODE.hasDerivAt_globalSolution X hX_lip y₀.1 (-(0 : ℝ)))
        (hasDerivAt_neg (0 : ℝ))
      simpa [Function.comp_def, ODE.globalSolution_zero] using h1
    have hfd_t0 : HasFDerivAt (Metric.orientedDist Ω)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (gradient (Metric.orientedDist Ω) (ODE.globalSolution X hX_lip y₀.1 (-0))))
        (ODE.globalSolution X hX_lip y₀.1 (-0)) := by
      simpa [ODE.globalSolution_zero] using hfd_t
    have hc := hfd_t0.comp_hasDerivAt (0 : ℝ) hd_ψneg
    dsimp only [H]
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply,
      neg_zero, ODE.globalSolution_zero, hgrad_y₀, inner_neg_right] using hc
  let c₀ : ℝ := -⟪boundaryOuterNormal Ω y₀.1, X y₀.1⟫
  have hc₀_ne : c₀ ≠ 0 := by
    have h1 := hX_out y₀.1 y₀.2
    rw [real_inner_comm] at h1
    dsimp [c₀]; linarith
  have h_inv : (fderiv ℝ H (y₀.1, (0 : ℝ)) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ).IsInvertible := by
    have heq_clm : fderiv ℝ H (y₀.1, (0 : ℝ)) ∘L
        ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ =
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) c₀ := by
      refine ContinuousLinearMap.ext fun α ↦ ?_
      have hcomp := ((hH_at.differentiableAt hm0).hasFDerivAt.comp (0 : ℝ)
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) y₀.1 (0 : ℝ))).unique hd_α
      have h1 := DFunLike.congr_fun hcomp α
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.inr_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul] at h1 ⊢
      dsimp [c₀]
      linarith
    rw [heq_clm]
    refine ⟨(LinearEquiv.ofBijective
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) c₀).toLinearMap
      ⟨fun a b h ↦ mul_right_cancel₀ hc₀_ne (by simpa [smul_eq_mul] using h),
       fun b ↦ ⟨b / c₀, by simp [smul_eq_mul, div_mul_cancel₀ _ hc₀_ne]⟩⟩
      ).toContinuousLinearEquiv, ?_⟩
    refine ContinuousLinearMap.ext fun α ↦ ?_
    simp [smul_eq_mul]
  obtain ⟨U₁, hU₁_open, hy₀U₁, hσy_C⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hH_C hO_H_open hy₀_OH hm0 h_inv
  let σy : EuclideanSpace ℝ (Fin n) → ℝ := hH_at.implicitFunction hm0 h_inv
  have hσy0 : σy y₀.1 = 0 := hH_at.implicitFunction_apply_self hm0 h_inv
  have hev_eq : ∀ᶠ x in 𝓝 y₀.1, H (x, σy x) = 0 := by
    simpa [hH_val, σy] using hH_at.eventually_apply_implicitFunction hm0 h_inv
  have hcont_σy : ContinuousAt σy y₀.1 :=
    (hσy_C.continuousOn).continuousAt (hU₁_open.mem_nhds hy₀U₁)
  have hev_Ioo : ∀ᶠ x in 𝓝 y₀.1, σy x ∈ Ioo (-τ₁) τ₁ :=
    hcont_σy.eventually (isOpen_Ioo.mem_nhds
      (by rw [hσy0]; exact ⟨neg_lt_zero.mpr hτ₁_pos, hτ₁_pos⟩))
  have hy₀_OH' : (id y₀.1, σy y₀.1) ∈ O_H := by simpa [hσy0] using hy₀_OH
  have hev_OH : ∀ᶠ x in 𝓝 y₀.1, (x, σy x) ∈ O_H :=
    (continuousAt_id.prodMk hcont_σy).eventually (hO_H_open.mem_nhds hy₀_OH')
  obtain ⟨U₂, hU₂_sub, hU₂_open, hy₀U₂⟩ :=
    mem_nhds_iff.mp (hev_eq.and (hev_Ioo.and hev_OH))
  refine ⟨U₁ ∩ U₂, σy, hU₁_open.inter hU₂_open, ⟨hy₀U₁, hy₀U₂⟩,
    hσy_C.mono inter_subset_left, fun x hx ↦ ?_⟩
  obtain ⟨hHx0, hσ_Ioo, h_in_OH⟩ := hU₂_sub hx.2
  have hmem_fr : ODE.globalSolution X hX_lip x (-σy x) ∈ frontier Ω :=
    ((hr.1.2 _ h_in_OH).2.2.2.2.1).mp hHx0
  refine ⟨hmem_fr, ?_, hσ_Ioo⟩
  calc ODE.globalSolution X hX_lip (ODE.globalSolution X hX_lip x (-σy x)) (σy x)
      = ODE.globalSolution X hX_lip x (-σy x + σy x) :=
        (ODE.globalSolution_add X hX_lip x (-σy x) (σy x)).symm
    _ = x := by simp [ODE.globalSolution_zero]

private theorem isOpen_flow_collar_image {n : ℕ} {m : ℕ∞} (hm : 2 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedCmDomain Ω (m : WithTop ℕ∞))
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hX_C : ContDiff ℝ ⊤ X) (hX_lip : LipschitzWith K X)
    (hX_out : ∀ η ∈ frontier Ω, 1 / 2 ≤ ⟪X η, boundaryOuterNormal Ω η⟫) (δ₁ : ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin n) |
      ∃ y ∈ frontier Ω, ∃ s ∈ Ioo (-δ₁) δ₁, x = ODE.globalSolution X hX_lip y s} := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨_, hm1, hm0, _, _⟩ := withTopENat_coe_ge_two hm
  have hX_C1 : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) X := hX_C.of_le le_top
  have hψ_C : ContDiff ℝ ∞
      (Function.uncurry fun τ x ↦ ODE.globalSolution X hX_lip x τ) :=
    (ODE.contDiff_globalSolution X hX_lip hX_C1).comp (contDiff_snd.prodMk contDiff_fst)
  rw [isOpen_iff_mem_nhds]
  rintro x₀ ⟨y₀, hy₀, s₀, hs₀, rfl⟩
  let N₀ := boundaryOuterNormal Ω y₀
  let T := (ℝ ∙ N₀)ᗮ
  obtain ⟨V_T, G, hV_open, h0V, hG_C, hG0, hGV_mem, hG_fd0⟩ :=
    exists_normalized_boundary_chart hm hΩ hy₀
  let S_Θ : Set (T × ℝ) := V_T ×ˢ Ioo (-δ₁) δ₁
  have hS_open : IsOpen S_Θ := hV_open.prod isOpen_Ioo
  have h0s₀ : ((0 : T), s₀) ∈ S_Θ := ⟨h0V, hs₀⟩
  let Θ : T × ℝ → E := fun p ↦ ODE.globalSolution X hX_lip (G p.1) p.2
  have hΘ_C : ContDiffOn ℝ (m : WithTop ℕ∞) Θ S_Θ :=
    (hψ_C.of_le (WithTop.coe_le_coe.mpr le_top)).comp_contDiffOn
      (contDiff_snd.contDiffOn.prodMk
        (hG_C.comp contDiff_fst.contDiffOn (fun _ (hp : _ ∈ S_Θ) ↦ hp.1)))
  have hG_diff0 : DifferentiableAt ℝ G 0 :=
    (hG_C.differentiableOn hm0).differentiableAt (hV_open.mem_nhds h0V)
  have hψ_diff : DifferentiableAt ℝ
      (Function.uncurry fun τ x ↦ ODE.globalSolution X hX_lip x τ) (s₀, y₀) :=
    ((hψ_C.differentiable (by simp)) (s₀, y₀))
  have hfd_Θ : fderiv ℝ Θ ((0 : T), s₀) =
      (fderiv ℝ (fun z : E ↦ ODE.globalSolution X hX_lip z s₀) y₀).comp
        ((T.subtypeL.comp (ContinuousLinearMap.fst ℝ T ℝ)) +
          (ContinuousLinearMap.snd ℝ T ℝ).smulRight (X y₀)) := by
    have hcomp : HasFDerivAt Θ
        ((fderiv ℝ (Function.uncurry fun τ x ↦ ODE.globalSolution X hX_lip x τ) (s₀, y₀)).comp
          ((ContinuousLinearMap.snd ℝ T ℝ).prod
            ((fderiv ℝ G 0).comp (ContinuousLinearMap.fst ℝ T ℝ)))) ((0 : T), s₀) := by
      have h1 : HasFDerivAt (fun p : T × ℝ ↦ (p.2, G p.1))
          ((ContinuousLinearMap.snd ℝ T ℝ).prod
            ((fderiv ℝ G 0).comp (ContinuousLinearMap.fst ℝ T ℝ))) ((0 : T), s₀) :=
        (hasFDerivAt_snd (𝕜 := ℝ)).prodMk
          (hG_diff0.hasFDerivAt.comp ((0 : T), s₀) (hasFDerivAt_fst (𝕜 := ℝ)))
      have h2 : HasFDerivAt
          (Function.uncurry fun τ x ↦ ODE.globalSolution X hX_lip x τ)
          (fderiv ℝ (Function.uncurry fun τ x ↦ ODE.globalSolution X hX_lip x τ) (s₀, y₀))
          (s₀, G 0) := by
        rw [hG0]
        exact hψ_diff.hasFDerivAt
      exact h2.comp ((0 : T), s₀) h1
    rw [hcomp.fderiv]
    refine ContinuousLinearMap.ext fun p ↦ ?_
    rcases p with ⟨u, α⟩
    have hsplit : (α, fderiv ℝ G 0 u) = α • ((1 : ℝ), (0 : E)) + ((0 : ℝ), (u : E)) := by
      ext <;> simp [hG_fd0 u]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.prod_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, Submodule.coe_subtypeL, Submodule.subtype_apply]
    change fderiv ℝ (Function.uncurry fun τ x ↦ ODE.globalSolution X hX_lip x τ)
        (s₀, y₀) (α, fderiv ℝ G 0 u) =
      fderiv ℝ (fun z : E ↦ ODE.globalSolution X hX_lip z s₀) y₀ ((u : E) + α • X y₀)
    rw [hsplit, map_add, map_smul]
    have hd_time :
        fderiv ℝ (Function.uncurry fun τ x ↦ ODE.globalSolution X hX_lip x τ)
          (s₀, y₀) ((1 : ℝ), (0 : E)) =
        X (ODE.globalSolution X hX_lip y₀ s₀) := by
      have hcurve : HasDerivAt (fun τ : ℝ ↦ (τ, y₀)) ((1 : ℝ), (0 : E)) s₀ := by
        simpa using ((hasDerivAt_id s₀).hasFDerivAt.prodMk
          (hasDerivAt_const s₀ y₀).hasFDerivAt).hasDerivAt
      have h1 : HasDerivAt
          (fun τ : ℝ ↦ (Function.uncurry fun τ' x ↦ ODE.globalSolution X hX_lip x τ') (τ, y₀))
          (fderiv ℝ (Function.uncurry fun τ' x ↦ ODE.globalSolution X hX_lip x τ')
            (s₀, y₀) ((1 : ℝ), (0 : E))) s₀ :=
        HasFDerivAt.comp_hasDerivAt (f := fun τ : ℝ ↦ (τ, y₀)) s₀ hψ_diff.hasFDerivAt hcurve
      exact h1.unique (ODE.hasDerivAt_globalSolution X hX_lip y₀ s₀)
    have hd_space :
        fderiv ℝ (Function.uncurry fun τ x ↦ ODE.globalSolution X hX_lip x τ)
          (s₀, y₀) ((0 : ℝ), (u : E)) =
        fderiv ℝ (fun z : E ↦ ODE.globalSolution X hX_lip z s₀) y₀ (u : E) := by
      have h1 : HasFDerivAt (fun z : E ↦ ODE.globalSolution X hX_lip z s₀)
          ((fderiv ℝ (Function.uncurry fun τ x ↦ ODE.globalSolution X hX_lip x τ) (s₀, y₀)).comp
            (ContinuousLinearMap.inr ℝ ℝ E)) y₀ :=
        hψ_diff.hasFDerivAt.comp y₀ (hasFDerivAt_prodMk_right (𝕜 := ℝ) s₀ y₀)
      rw [h1.fderiv]; rfl
    rw [hd_time, hd_space, ← flow_equivariance hX_C hX_lip s₀ y₀, map_add, map_smul]
    abel
  let L_base : (T × ℝ) →ₗ[ℝ] E :=
    { toFun := fun p ↦ (p.1 : E) + p.2 • X y₀
      map_add' := fun p q ↦ by simp [add_smul]; abel
      map_smul' := fun c p ↦ by simp [smul_add, mul_smul] }
  have hN₀_norm : ‖N₀‖ = 1 :=
    IsBoundedCmDomain.norm_boundaryOuterNormal_eq_one hm1 hΩ hy₀
  have hN₀_ne : N₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hN₀_norm; norm_num at hN₀_norm
  have hL_base_inj : Function.Injective L_base := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨u, α⟩ hmem
    rw [LinearMap.mem_ker] at hmem
    change (u : E) + α • X y₀ = 0 at hmem
    have hu_orth : ⟪N₀, (u : E)⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.2
    have hXN_ne : ⟪N₀, X y₀⟫ ≠ 0 := by
      have h1 := hX_out y₀ hy₀
      rw [real_inner_comm] at h1
      linarith
    have hα : α = 0 := by
      have h0 := congrArg (fun v ↦ ⟪N₀, v⟫) hmem
      simp only [inner_add_right, real_inner_smul_right, hu_orth, zero_add,
        inner_zero_right] at h0
      exact (mul_eq_zero.mp h0).resolve_right hXN_ne
    have hu : u = 0 := by
      rw [hα, zero_smul, add_zero] at hmem
      exact Subtype.ext hmem
    exact Prod.ext hu hα
  have hfin_eq : Module.finrank ℝ (T × ℝ) = Module.finrank ℝ E := by
    have horth : Module.finrank ℝ (ℝ ∙ N₀) + Module.finrank ℝ T =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
      Submodule.finrank_add_finrank_orthogonal (ℝ ∙ N₀)
    have hspan : Module.finrank ℝ (ℝ ∙ N₀) = 1 := finrank_span_singleton hN₀_ne
    rw [Module.finrank_prod, Module.finrank_self]
    change Module.finrank ℝ T + 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
    omega
  let eqv_base : (T × ℝ) ≃ₗ[ℝ] E :=
    LinearEquiv.ofBijective L_base
      ⟨hL_base_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp
        hL_base_inj⟩
  let L_space : E →ₗ[ℝ] E :=
    (fderiv ℝ (fun z : E ↦ ODE.globalSolution X hX_lip z s₀) y₀).toLinearMap
  have hL_space_inj : Function.Injective L_space := by
    intro v₁ v₂ hv
    have hcomp := flow_fderiv_comp_neg hX_C hX_lip s₀ y₀
    have h1 := DFunLike.congr_fun hcomp v₁
    have h2 := DFunLike.congr_fun hcomp v₂
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at h1 h2
    change fderiv ℝ (fun z ↦ ODE.globalSolution X hX_lip z (-s₀))
      (ODE.globalSolution X hX_lip y₀ s₀) (L_space v₁) = v₁ at h1
    change fderiv ℝ (fun z ↦ ODE.globalSolution X hX_lip z (-s₀))
      (ODE.globalSolution X hX_lip y₀ s₀) (L_space v₂) = v₂ at h2
    rw [← h1, ← h2, hv]
  let eqv_space : E ≃ₗ[ℝ] E :=
    LinearEquiv.ofBijective L_space
      ⟨hL_space_inj, LinearMap.injective_iff_surjective.mp hL_space_inj⟩
  let eqv_Θ : (T × ℝ) ≃L[ℝ] E := (eqv_base.trans eqv_space).toContinuousLinearEquiv
  have heqv_eq : (eqv_Θ : (T × ℝ) →L[ℝ] E) = fderiv ℝ Θ ((0 : T), s₀) := by
    rw [hfd_Θ]
    refine ContinuousLinearMap.ext fun p ↦ ?_
    rfl
  obtain ⟨Φ_loc, hΦ_coe, h0_src, hΦ_src_sub, _⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hΘ_C hS_open h0s₀ hm1 heqv_eq
  refine Filter.mem_of_superset (Φ_loc.open_target.mem_nhds ?_) ?_
  · have hΘ0 : Θ ((0 : T), s₀) = ODE.globalSolution X hX_lip y₀ s₀ := by simp [Θ, hG0]
    rw [← hΘ0, ← hΦ_coe]
    exact Φ_loc.map_source h0_src
  · rintro y hy
    have hmemS := hΦ_src_sub (Φ_loc.map_target hy)
    have hrt := Φ_loc.right_inv hy
    rw [hΦ_coe] at hrt
    exact ⟨G (Φ_loc.symm y).1, hGV_mem _ hmemS.1, (Φ_loc.symm y).2, hmemS.2, hrt.symm⟩

/-- Implicit $C^m$ flow-box collar coordinates $(\sigma(x), y_X(x))$ around $\partial\Omega$
along an outward-transversal flow $\psi$. -/
theorem exists_implicit_flow_collar_coords {n : ℕ} (hn : 1 ≤ n) {m : ℕ∞} (hm : 2 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedCmDomain Ω (m : WithTop ℕ∞))
    {r : ℝ} (hr_pos : 0 < r) (hr : IsNormalNeighborhoodRadius Ω (m : WithTop ℕ∞) r)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hX_C : ContDiff ℝ ⊤ X) (hX_lip : LipschitzWith K X)
    (hX_out : ∀ η ∈ frontier Ω, 1 / 2 ≤ ⟪X η, boundaryOuterNormal Ω η⟫) :
    let ψ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun τ x ↦ ODE.globalSolution X hX_lip x τ
    ∃ (τ₂ : ℝ) (W₀ : Set (EuclideanSpace ℝ (Fin n)))
        (σ : EuclideanSpace ℝ (Fin n) → ℝ),
      0 < τ₂ ∧ IsOpen W₀ ∧ W₀ ⊆ tubularNeighborhood (frontier Ω) r ∧
      ContDiffOn ℝ (m : WithTop ℕ∞) σ W₀ ∧
      (∀ x ∈ W₀, ψ (-σ x) x ∈ frontier Ω ∧ ψ (σ x) (ψ (-σ x) x) = x) ∧
      (∀ y ∈ frontier Ω, ∀ s ∈ Ioo (-τ₂) τ₂,
        ψ s y ∈ W₀ ∧ σ (ψ s y) = s ∧ ψ (-σ (ψ s y)) (ψ s y) = y ∧
        (s < 0 ↔ ψ s y ∈ Ω) ∧ (s = 0 ↔ ψ s y ∈ frontier Ω) ∧
        (0 < s ↔ ψ s y ∈ (closure Ω)ᶜ)) ∧
      ∀ δ₁ ∈ Ioc (0 : ℝ) τ₂,
        IsOpen {x | ∃ y ∈ frontier Ω, ∃ s ∈ Ioo (-δ₁) δ₁, x = ψ s y} ∧
        frontier Ω ⊆ {x | ∃ y ∈ frontier Ω, ∃ s ∈ Ioo (-δ₁) δ₁, x = ψ s y} ∧
        {x | ∃ y ∈ frontier Ω, ∃ s ∈ Ioo (-δ₁) δ₁, x = ψ s y} ⊆ W₀ := by
  classical
  obtain ⟨τ₀, τ₁, hτ₀_pos, hτ₁_pos, hτ₁_lt_τ₀, _, ht_flow_signs, hflow_inj⟩ :=
    exists_flow_tube_data hn hm hΩ hr_pos hr hX_C hX_lip hX_out
  choose U_loc σ_loc hU_loc_open hy_U_loc hσ_loc_C hσ_loc_prop using
    exists_local_implicit_hit_time hm hr_pos hr hX_C hX_lip hX_out hτ₁_pos
  obtain ⟨s_cov, hs_cov⟩ := hΩ.isCompact_frontier.elim_finite_subcover
    (fun y : frontier Ω ↦ U_loc y) (fun y ↦ hU_loc_open y)
    fun η hη ↦ mem_iUnion.mpr ⟨⟨η, hη⟩, hy_U_loc ⟨η, hη⟩⟩
  have hB_open : IsOpen (tubularNeighborhood (frontier Ω) r) :=
    isOpen_tubularNeighborhood (frontier Ω) r
  let W₀ : Set (EuclideanSpace ℝ (Fin n)) :=
    (⋃ y ∈ s_cov, U_loc y) ∩ tubularNeighborhood (frontier Ω) r
  have hW₀_open : IsOpen W₀ := (isOpen_biUnion fun y _ ↦ hU_loc_open y).inter hB_open
  have hW₀_sub : W₀ ⊆ tubularNeighborhood (frontier Ω) r := inter_subset_right
  have hfr_sub_W₀ : frontier Ω ⊆ W₀ := fun η hη ↦ ⟨hs_cov hη, by
    rw [mem_tubularNeighborhood_iff, Metric.infDist_zero_of_mem hη]; exact hr_pos⟩
  let σ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    if hx : ∃ y ∈ s_cov, x ∈ U_loc y then σ_loc hx.choose x else 0
  have hσ_agree : ∀ y ∈ s_cov, EqOn σ (σ_loc y) (U_loc y) := by
    intro y hy x hxU
    have hex : ∃ z ∈ s_cov, x ∈ U_loc z := ⟨y, hy, hxU⟩
    dsimp [σ]
    rw [dite_eq_left hex]
    have hp1 := hσ_loc_prop hex.choose x hex.choose_spec.2
    have hp2 := hσ_loc_prop y x hxU
    exact (hflow_inj hp1.1 hp2.1 hp1.2.2 hp2.2.2 (hp1.2.1.trans hp2.2.1.symm)).1
  have hσ_C : ContDiffOn ℝ (m : WithTop ℕ∞) σ W₀ := by
    intro x hx
    obtain ⟨y, hy_s, hxU⟩ := mem_iUnion₂.mp hx.1
    have hcont_at : ContDiffAt ℝ (m : WithTop ℕ∞) (σ_loc y) x :=
      (hσ_loc_C y).contDiffAt ((hU_loc_open y).mem_nhds hxU)
    have hev : σ =ᶠ[𝓝 x] σ_loc y := by
      filter_upwards [(hU_loc_open y).mem_nhds hxU] with z hz
      exact hσ_agree y hy_s hz
    exact (hcont_at.congr_of_eventuallyEq hev).contDiffWithinAt
  have hσ_prop : ∀ x ∈ W₀,
      ODE.globalSolution X hX_lip x (-σ x) ∈ frontier Ω ∧
      ODE.globalSolution X hX_lip (ODE.globalSolution X hX_lip x (-σ x)) (σ x) = x ∧
      σ x ∈ Ioo (-τ₁) τ₁ := by
    intro x hx
    obtain ⟨y, hy_s, hxU⟩ := mem_iUnion₂.mp hx.1
    rw [hσ_agree y hy_s hxU]
    exact hσ_loc_prop y x hxU
  have hX_C1 : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) X := hX_C.of_le le_top
  have hψ_C : ContDiff ℝ ∞
      (Function.uncurry fun τ x ↦ ODE.globalSolution X hX_lip x τ) :=
    (ODE.contDiff_globalSolution X hX_lip hX_C1).comp (contDiff_snd.prodMk contDiff_fst)
  have hloc_W₀ : ∀ y : frontier Ω, ∃ a > 0, ∃ b > 0,
      ∀ s ∈ Ioo (-a) a, ∀ z ∈ Metric.ball y.1 b,
        ODE.globalSolution X hX_lip z s ∈ W₀ := by
    intro y
    have h0_mem : ((0 : ℝ), y.1) ∈
        (Function.uncurry fun τ x ↦ ODE.globalSolution X hX_lip x τ) ⁻¹' W₀ := by
      change ODE.globalSolution X hX_lip y.1 0 ∈ W₀
      rw [ODE.globalSolution_zero]
      exact hfr_sub_W₀ y.2
    obtain ⟨a, ha_pos, b, hb_pos, hUV⟩ :=
      mem_nhds_prod_ball ((hW₀_open.preimage hψ_C.continuous).mem_nhds h0_mem)
    refine ⟨a, ha_pos, b, hb_pos, fun s hs z hz ↦ hUV s ?_ z hz⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hs
  choose a_W ha_W_pos b_W hb_W_pos h_in_W₀ using hloc_W₀
  obtain ⟨s_W, hs_W⟩ := hΩ.isCompact_frontier.elim_finite_subcover
    (fun y : frontier Ω ↦ Metric.ball y.1 (b_W y)) (fun _ ↦ Metric.isOpen_ball)
    fun η hη ↦ mem_iUnion.mpr ⟨⟨η, hη⟩, Metric.mem_ball_self (hb_W_pos ⟨η, hη⟩)⟩
  let a_min : ℝ := s_W.attach.inf'
    (by
      obtain ⟨η₀, hη₀⟩ := hΩ.frontier_nonempty hn
      obtain ⟨y₀, hy₀s, _⟩ := mem_iUnion₂.mp (hs_W hη₀)
      exact ⟨⟨y₀, hy₀s⟩, Finset.mem_attach _ _⟩)
    (fun y ↦ a_W y.1 / 2)
  have ha_min_pos : 0 < a_min := by
    rw [Finset.lt_inf'_iff]
    intro y _
    exact half_pos (ha_W_pos y.1)
  let τ₂ : ℝ := min (τ₁ / 2) a_min
  have hτ₂_pos : 0 < τ₂ := lt_min (half_pos hτ₁_pos) ha_min_pos
  have hτ₂_lt_τ₁ : τ₂ < τ₁ := (min_le_left _ _).trans_lt (half_lt_self hτ₁_pos)
  have hτ₂_lt_τ₀ : τ₂ < τ₀ := hτ₂_lt_τ₁.trans hτ₁_lt_τ₀
  have hflow_in_W₀ : ∀ y ∈ frontier Ω, ∀ s ∈ Ioo (-τ₂) τ₂,
      ODE.globalSolution X hX_lip y s ∈ W₀ := by
    intro y hy s hs
    obtain ⟨yi, hyi_s, hy_ball⟩ := mem_iUnion₂.mp (hs_W hy)
    have hτ₂_le : τ₂ ≤ a_W yi / 2 :=
      (min_le_right _ _).trans
        (Finset.inf'_le (fun z : s_W ↦ a_W z.1 / 2) (Finset.mem_attach s_W ⟨yi, hyi_s⟩))
    have ha_pos := ha_W_pos yi
    exact h_in_W₀ yi s ⟨by linarith [hs.1], by linarith [hs.2]⟩ y hy_ball
  refine ⟨τ₂, W₀, σ, hτ₂_pos, hW₀_open, hW₀_sub, hσ_C,
    fun x hx ↦ ⟨(hσ_prop x hx).1, (hσ_prop x hx).2.1⟩, ?_, ?_⟩
  · intro y hy s hs
    have hmemW := hflow_in_W₀ y hy s hs
    obtain ⟨hfr_p, heq_p, hσ_Ioo⟩ := hσ_prop (ODE.globalSolution X hX_lip y s) hmemW
    have hs_Ioo₁ : s ∈ Ioo (-τ₁) τ₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨hσ_eq, hy_eq⟩ := hflow_inj hfr_p hy hσ_Ioo hs_Ioo₁ heq_p
    have hs_Icc₀ : s ∈ Icc (-τ₀) τ₀ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact ⟨hmemW, hσ_eq, hy_eq, ht_flow_signs y hy s hs_Icc₀⟩
  · intro δ₁ hδ₁
    refine ⟨isOpen_flow_collar_image hm hΩ hX_C hX_lip hX_out δ₁,
      fun y hy ↦ ⟨y, hy, 0, ⟨neg_lt_zero.mpr hδ₁.1, hδ₁.1⟩,
        (ODE.globalSolution_zero X hX_lip y).symm⟩, ?_⟩
    rintro _ ⟨y, hy, s, hs, rfl⟩
    exact hflow_in_W₀ y hy s ⟨by linarith [hs.1, hδ₁.2], by linarith [hs.2, hδ₁.2]⟩

end ImplicitCollarCoordinates

end EuclideanGeometry
