/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.SemilinearControl.PropagatorGramian

import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# Regularized Gramian Resolvents and Mahmudov's Approximate Controllability Criterion

For any positive bounded operator $K \in \mathcal{L}(Z)$ on a real Hilbert space $Z$ and
regularization parameter $\beta > 0$, the Lax--Milgram theorem yields the two-sided bounded inverse
$R(\beta, K) = (\beta I + K)^{-1} \in \mathcal{L}(Z)$ with operator-norm bounds
$\|R(\beta, K)\| \le \beta^{-1}$ and $\|\beta R(\beta, K)\| \le 1$. **Mahmudov's resolvent
characterization** proves that for a positive self-adjoint operator $K \in \mathcal{L}(Z)$,
injectivity $\ker K = \{0\}$ is equivalent to strong convergence $\beta R(\beta, K) z \to 0$ as
$\beta \to 0^+$ for all $z \in Z$ (which upgrades to uniform convergence on compact subsets of $Z$
by equicontinuity of $\{\beta R(\beta, K)\}_{\beta > 0}$).

Specializing to the propagator-driven controllability Gramian $K = K_{t_0}^a$ yields the
equivalence between approximate controllability $\overline{\mathrm{ran}\,\mathcal{L}_{t_0}^a}
= Z$, triviality of $\ker K_{t_0}^a$, adjoint observability $B^* P(a - \nu)^* z = 0$ on $[t_0, a]
\implies z = 0$ (for $t_0 < a$), and strong convergence $\beta R(\beta, K_{t_0}^a) z \to 0$ as
$\beta \to 0^+$.

## Main declarations

* `PaperLib.SemilinearControl.posSelfAdjointResolvent`,
  `PaperLib.SemilinearControl.propagatorGramianResolvent`,
  `PaperLib.SemilinearControl.propagatorGramianResolvent_def`,
  `PaperLib.SemilinearControl.add_apply_posSelfAdjointResolvent`,
  `PaperLib.SemilinearControl.posSelfAdjointResolvent_add_apply`,
  `PaperLib.SemilinearControl.add_apply_propagatorGramianResolvent`,
  `PaperLib.SemilinearControl.propagatorGramianResolvent_add_apply`,
  `PaperLib.SemilinearControl.apply_posSelfAdjointResolvent_eq_sub`,
  `PaperLib.SemilinearControl.propagatorControllabilityGramian_gramianResolvent_apply`,
  `PaperLib.SemilinearControl.norm_posSelfAdjointResolvent_le`,
  `PaperLib.SemilinearControl.norm_propagatorGramianResolvent_le`,
  `PaperLib.SemilinearControl.norm_smul_posSelfAdjointResolvent_le`,
  `PaperLib.SemilinearControl.norm_smul_propagatorGramianResolvent_le`: Lax--Milgram regularized
  resolvents $R(\beta, K) = (\beta I + K)^{-1}$ and $R(\beta, K_{t_0}^a)$ with algebraic
  identities and $\beta^{-1}$ / uniform-contraction bounds.
* `PaperLib.SemilinearControl.ker_eq_bot_iff_tendsto_posSelfAdjointResolvent`,
  `PaperLib.SemilinearControl.tendsto_sup_posSelfAdjointResolvent_of_isCompact`,
  `PaperLib.SemilinearControl.dense_range_propagatorControllabilityMap_iff_ker_gramian`,
  `PaperLib.SemilinearControl.ker_propagatorControllabilityGramian_eq_bot_iff`,
  `dense_range_propagatorControllabilityMap_iff_tendsto_gramianResolvent`,
  `PaperLib.SemilinearControl.tendsto_sup_propagatorGramianResolvent_of_isCompact`: Mahmudov's
  Hilbert-space resolvent equivalence, compact-set uniform convergence, and Gramian /
  observability characterizations of approximate controllability.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal RealInnerProductSpace

namespace PaperLib.SemilinearControl

/-! ### Regularized resolvent of a positive Hilbert-space operator -/

section PosSelfAdjointResolvent

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

private noncomputable def shiftBilin (β : ℝ) (K : Z →L[ℝ] Z) : Z →L[ℝ] Z →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ Z).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (β • ContinuousLinearMap.id ℝ Z + K)

private lemma shiftBilin_apply (β : ℝ) (K : Z →L[ℝ] Z) (v w : Z) :
    shiftBilin β K v w = inner ℝ ((β • ContinuousLinearMap.id ℝ Z + K) v) w :=
  rfl

private lemma isCoercive_shiftBilin {β : ℝ} {K : Z →L[ℝ] Z} (hβ : 0 < β)
    (hK_pos : ∀ x : Z, 0 ≤ inner ℝ (K x) x) :
    IsCoercive (shiftBilin β K) := by
  refine ⟨β, hβ, fun u ↦ ?_⟩
  rw [shiftBilin_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_mul_norm, ← mul_assoc]
  exact le_add_of_nonneg_right (hK_pos u)

private lemma continuousLinearEquivOfBilin_shiftBilin_apply {β : ℝ} {K : Z →L[ℝ] Z} (hβ : 0 < β)
    (hK_pos : ∀ x : Z, 0 ≤ inner ℝ (K x) x) (v : Z) :
    (isCoercive_shiftBilin hβ hK_pos).continuousLinearEquivOfBilin v =
      (β • ContinuousLinearMap.id ℝ Z + K) v := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [IsCoercive.continuousLinearEquivOfBilin_apply, shiftBilin_apply]

/-- The **regularized resolvent** $R(\beta, K) = (\beta I + K)^{-1} \in \mathcal{L}(Z)$ of a
positive bounded operator $K \in \mathcal{L}(Z)$ at parameter $\beta > 0$, constructed via the
Lax--Milgram theorem (`IsCoercive.continuousLinearEquivOfBilin`), and defaulting to `0` outside
the domain $\beta > 0 \wedge \forall x,\, 0 \le \langle K x, x \rangle$. -/
noncomputable def posSelfAdjointResolvent (β : ℝ) (K : Z →L[ℝ] Z) : Z →L[ℝ] Z := by
  classical
  exact if h : 0 < β ∧ ∀ x : Z, 0 ≤ inner ℝ (K x) x then
    (isCoercive_shiftBilin h.1 h.2).continuousLinearEquivOfBilin.symm.toContinuousLinearMap
  else 0

/-- Right-inverse identity $(\beta I + K) R(\beta, K) z = z$ for $\beta > 0$ and positive $K$. -/
theorem add_apply_posSelfAdjointResolvent {β : ℝ} {K : Z →L[ℝ] Z} (hβ : 0 < β)
    (hK_pos : ∀ x : Z, 0 ≤ inner ℝ (K x) x) (z : Z) :
    (β • ContinuousLinearMap.id ℝ Z + K) (posSelfAdjointResolvent β K z) = z := by
  unfold posSelfAdjointResolvent
  split_ifs with h
  · rw [ContinuousLinearEquiv.coe_coe,
      ← continuousLinearEquivOfBilin_shiftBilin_apply hβ hK_pos,
      ContinuousLinearEquiv.apply_symm_apply]
  · exact False.elim (h ⟨hβ, hK_pos⟩)

/-- Left-inverse identity $R(\beta, K) (\beta I + K) z = z$ for $\beta > 0$ and positive $K$. -/
theorem posSelfAdjointResolvent_add_apply {β : ℝ} {K : Z →L[ℝ] Z} (hβ : 0 < β)
    (hK_pos : ∀ x : Z, 0 ≤ inner ℝ (K x) x) (z : Z) :
    posSelfAdjointResolvent β K ((β • ContinuousLinearMap.id ℝ Z + K) z) = z := by
  unfold posSelfAdjointResolvent
  split_ifs with h
  · rw [ContinuousLinearEquiv.coe_coe,
      ← continuousLinearEquivOfBilin_shiftBilin_apply hβ hK_pos,
      ContinuousLinearEquiv.symm_apply_apply]
  · exact False.elim (h ⟨hβ, hK_pos⟩)

/-- Resolvent defect identity $K R(\beta, K) z = z - \beta R(\beta, K) z$ for $\beta > 0$ and
positive $K$. -/
theorem apply_posSelfAdjointResolvent_eq_sub {β : ℝ} {K : Z →L[ℝ] Z} (hβ : 0 < β)
    (hK_pos : ∀ x : Z, 0 ≤ inner ℝ (K x) x) (z : Z) :
    K (posSelfAdjointResolvent β K z) = z - β • posSelfAdjointResolvent β K z := by
  have h := add_apply_posSelfAdjointResolvent hβ hK_pos z
  rw [add_apply, smul_apply, ContinuousLinearMap.id_apply] at h
  exact eq_sub_of_add_eq' h

/-- Operator-norm bound $\|R(\beta, K)\| \le \beta^{-1}$ for $\beta > 0$ and positive $K$. -/
theorem norm_posSelfAdjointResolvent_le {β : ℝ} {K : Z →L[ℝ] Z} (hβ : 0 < β)
    (hK_pos : ∀ x : Z, 0 ≤ inner ℝ (K x) x) :
    ‖posSelfAdjointResolvent β K‖ ≤ β⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hβ.le) fun z ↦ ?_
  set w := posSelfAdjointResolvent β K z
  rw [inv_mul_eq_div, le_div_iff₀' hβ]
  by_cases hw : w = 0
  · simp [hw]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    refine (mul_le_mul_iff_left₀ hw_pos).mp ?_
    calc
      β * ‖w‖ * ‖w‖ = β * inner ℝ w w := by
        rw [real_inner_self_eq_norm_mul_norm, mul_assoc]
      _ ≤ β * inner ℝ w w + inner ℝ (K w) w := le_add_of_nonneg_right (hK_pos w)
      _ = inner ℝ ((β • ContinuousLinearMap.id ℝ Z + K) w) w := by
        rw [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
          real_inner_smul_left]
      _ = inner ℝ z w := by rw [add_apply_posSelfAdjointResolvent hβ hK_pos z]
      _ ≤ ‖z‖ * ‖w‖ := real_inner_le_norm z w

/-- Uniform contraction bound $\|\beta R(\beta, K)\| \le 1$ for $\beta > 0$ and positive $K$. -/
theorem norm_smul_posSelfAdjointResolvent_le {β : ℝ} {K : Z →L[ℝ] Z} (hβ : 0 < β)
    (hK_pos : ∀ x : Z, 0 ≤ inner ℝ (K x) x) :
    ‖β • posSelfAdjointResolvent β K‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg hβ.le]
  exact (mul_le_mul_of_nonneg_left (norm_posSelfAdjointResolvent_le hβ hK_pos) hβ.le).trans_eq
    (mul_inv_cancel₀ hβ.ne')

/-! ### Mahmudov's abstract resolvent equivalence -/

private lemma tendsto_smul_posSelfAdjointResolvent_apply_self {K : Z →L[ℝ] Z}
    (hK_sa : ContinuousLinearMap.adjoint K = K) (hK_pos : ∀ x : Z, 0 ≤ inner ℝ (K x) x)
    (y : Z) :
    Filter.Tendsto (fun β : ℝ ↦ β • posSelfAdjointResolvent β K (K y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq : Filter.Tendsto (fun β : ℝ ↦ ‖β • posSelfAdjointResolvent β K (K y)‖ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (g := fun β : ℝ ↦ (β / 4) * inner ℝ (K y) y) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
      set w := posSelfAdjointResolvent β K (K y)
      have h_eq : β • w = K y - K w := by
        have h := add_apply_posSelfAdjointResolvent hβ hK_pos (K y)
        rw [add_apply, smul_apply, ContinuousLinearMap.id_apply] at h
        exact eq_sub_of_add_eq h
      have h_symm : inner ℝ (K w) y = inner ℝ (K y) w := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hK_sa, real_inner_comm]
      have h_quad : 0 ≤ inner ℝ (K (w - (1 / 2 : ℝ) • y)) (w - (1 / 2 : ℝ) • y) :=
        hK_pos (w - (1 / 2 : ℝ) • y)
      rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_left, h_symm] at h_quad
      have h_diff : inner ℝ (K y) w - inner ℝ (K w) w ≤ (1 / 4 : ℝ) * inner ℝ (K y) y := by
        linarith
      have h_beta_w : β * ‖w‖ ^ 2 = inner ℝ (K y) w - inner ℝ (K w) w := by
        calc
          β * ‖w‖ ^ 2 = inner ℝ (β • w) w := by
            rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
          _ = inner ℝ (K y - K w) w := by rw [h_eq]
          _ = inner ℝ (K y) w - inner ℝ (K w) w := inner_sub_left _ _ _
      calc
        ‖β • w‖ ^ 2 = β * (β * ‖w‖ ^ 2) := by
          rw [norm_smul, Real.norm_of_nonneg hβ.le]
          ring
        _ ≤ β * ((1 / 4 : ℝ) * inner ℝ (K y) y) :=
          mul_le_mul_of_nonneg_left (h_beta_w.trans_le h_diff) hβ.le
        _ = (β / 4) * inner ℝ (K y) y := by ring
    · have hid : Tendsto (fun β : ℝ ↦ β) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (hid.div_const 4).mul_const (inner ℝ (K y) y)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun β ↦ ?_
  exact Real.sqrt_sq (norm_nonneg _)

/-- **Mahmudov's Hilbert-space resolvent criterion**: for a positive self-adjoint bounded operator
$K \in \mathcal{L}(Z)$, the kernel of $K$ is trivial if and only if
$\beta R(\beta, K) z \to 0$ as $\beta \to 0^+$ for every $z \in Z$. -/
theorem ker_eq_bot_iff_tendsto_posSelfAdjointResolvent {K : Z →L[ℝ] Z}
    (hK_sa : ContinuousLinearMap.adjoint K = K) (hK_pos : ∀ x : Z, 0 ≤ inner ℝ (K x) x) :
    LinearMap.ker K.toLinearMap = ⊥ ↔
      ∀ z : Z, Filter.Tendsto (fun β : ℝ ↦ β • posSelfAdjointResolvent β K z)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  constructor
  · intro hker z
    have hdense : Dense (Set.range K) := by
      change Dense ((LinearMap.range K.toLinearMap : Submodule ℝ Z) : Set Z)
      rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
        ContinuousLinearMap.orthogonal_range, hK_sa]
      exact hker
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp (hdense z) (ε / 2) (half_pos hε)
    rw [dist_eq_norm] at hy
    have hKy := Metric.tendsto_nhds.mp (tendsto_smul_posSelfAdjointResolvent_apply_self hK_sa
      hK_pos y) (ε / 2) (half_pos hε)
    filter_upwards [self_mem_nhdsWithin, hKy] with β (hβ : 0 < β) hβy
    rw [dist_zero_right] at hβy ⊢
    set T := β • posSelfAdjointResolvent β K
    have hT : ‖T‖ ≤ 1 := norm_smul_posSelfAdjointResolvent_le hβ hK_pos
    have hTy : ‖T (K y)‖ < ε / 2 := by simpa [T, smul_apply] using hβy
    have hsplit : T z = T (z - K y) + T (K y) := by
      rw [← map_add, sub_add_cancel]
    calc
      ‖T z‖ = ‖T (z - K y) + T (K y)‖ := congrArg norm hsplit
      _ ≤ ‖T (z - K y)‖ + ‖T (K y)‖ := norm_add_le _ _
      _ ≤ ‖T‖ * ‖z - K y‖ + ‖T (K y)‖ := by gcongr; exact T.le_opNorm (z - K y)
      _ ≤ 1 * ‖z - K y‖ + ‖T (K y)‖ := by gcongr
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  · intro htend
    rw [LinearMap.ker_eq_bot']
    intro z hz
    have hconst : Filter.Tendsto (fun β : ℝ ↦ β • posSelfAdjointResolvent β K z)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds z) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
      have hinv := posSelfAdjointResolvent_add_apply hβ hK_pos (β⁻¹ • z)
      have hz' : (β • ContinuousLinearMap.id ℝ Z + K) (β⁻¹ • z) = z := by
        rw [add_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul,
          show K z = 0 from hz, smul_zero, add_zero, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul]
      rw [hz'] at hinv
      rw [hinv, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul]
    have : NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
    exact tendsto_nhds_unique hconst (htend z)

/-- Uniform convergence of $\beta R(\beta, K)$ to $0$ as $\beta \to 0^+$ on any compact subset
$S \subseteq Z$ when $K$ is positive, self-adjoint, and injective. -/
theorem tendsto_sup_posSelfAdjointResolvent_of_isCompact {K : Z →L[ℝ] Z}
    (hK_sa : ContinuousLinearMap.adjoint K = K) (hK_pos : ∀ x : Z, 0 ≤ inner ℝ (K x) x)
    (hker : LinearMap.ker K.toLinearMap = ⊥) {S : Set Z} (hS : IsCompact S)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β in nhdsWithin 0 (Set.Ioi 0), ∀ z ∈ S, ‖β • posSelfAdjointResolvent β K z‖ < ε := by
  have hpt := (ker_eq_bot_iff_tendsto_posSelfAdjointResolvent hK_sa hK_pos).mp hker
  obtain ⟨t, htf, hcov⟩ := Metric.totallyBounded_iff.mp hS.totallyBounded (ε / 2) (half_pos hε)
  have hfin : ∀ᶠ β in nhdsWithin 0 (Set.Ioi 0),
      ∀ y ∈ t, ‖β • posSelfAdjointResolvent β K y‖ < ε / 2 :=
    (htf.eventually_all).mpr fun y _ ↦ by
      simpa [dist_zero_right] using Metric.tendsto_nhds.mp (hpt y) (ε / 2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin, hfin] with β (hβ : 0 < β) hβt z hzS
  obtain ⟨y, hyt, hzy⟩ := Set.mem_iUnion₂.mp (hcov hzS)
  rw [Metric.mem_ball, dist_eq_norm] at hzy
  set T := β • posSelfAdjointResolvent β K
  have hT : ‖T‖ ≤ 1 := norm_smul_posSelfAdjointResolvent_le hβ hK_pos
  have hTy : ‖T y‖ < ε / 2 := by simpa [T, smul_apply] using hβt y hyt
  have hsplit : T z = T (z - y) + T y := by
    rw [← map_add, sub_add_cancel]
  calc
    ‖T z‖ = ‖T (z - y) + T y‖ := congrArg norm hsplit
    _ ≤ ‖T (z - y)‖ + ‖T y‖ := norm_add_le _ _
    _ ≤ ‖T‖ * ‖z - y‖ + ‖T y‖ := by gcongr; exact T.le_opNorm (z - y)
    _ ≤ 1 * ‖z - y‖ + ‖T y‖ := by gcongr
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

end PosSelfAdjointResolvent

/-! ### Gramian resolvent and Mahmudov's controllability characterizations -/

section GramianResolvent

variable {Z U : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- The **regularized Gramian resolvent** $R(\beta, K_{t_0}^a) = (\beta I + K_{t_0}^a)^{-1}$
associated with the propagator $P$ and input operator $B$ on $[t_0, a]$. -/
noncomputable def propagatorGramianResolvent (β : ℝ) (P : ℝ → (Z →L[ℝ] Z)) (B : U →L[ℝ] Z)
    (t₀ a : ℝ) : Z →L[ℝ] Z :=
  posSelfAdjointResolvent β (propagatorControllabilityGramian P B t₀ a)

/-- Definitional unfolding of `PaperLib.SemilinearControl.propagatorGramianResolvent`. -/
theorem propagatorGramianResolvent_def (β : ℝ) (P : ℝ → (Z →L[ℝ] Z)) (B : U →L[ℝ] Z)
    (t₀ a : ℝ) :
    propagatorGramianResolvent β P B t₀ a =
      posSelfAdjointResolvent β (propagatorControllabilityGramian P B t₀ a) := by
  rfl

/-- Right-inverse identity $(\beta I + K_{t_0}^a) R(\beta, K_{t_0}^a) z = z$ for $t_0 \le a$,
continuous $P$ on $[0, a - t_0]$, and $\beta > 0$. -/
theorem add_apply_propagatorGramianResolvent {P : ℝ → (Z →L[ℝ] Z)} {B : U →L[ℝ] Z}
    {t₀ a β : ℝ} (hta : t₀ ≤ a) (hP : ContinuousOn P (Set.Icc 0 (a - t₀))) (hβ : 0 < β)
    (z : Z) :
    (β • ContinuousLinearMap.id ℝ Z + propagatorControllabilityGramian P B t₀ a)
      (propagatorGramianResolvent β P B t₀ a z) = z := by
  rw [propagatorGramianResolvent_def]
  exact add_apply_posSelfAdjointResolvent hβ
    (inner_propagatorControllabilityGramian_self_nonneg hta hP) z

/-- Left-inverse identity $R(\beta, K_{t_0}^a) (\beta I + K_{t_0}^a) z = z$ for $t_0 \le a$,
continuous $P$ on $[0, a - t_0]$, and $\beta > 0$. -/
theorem propagatorGramianResolvent_add_apply {P : ℝ → (Z →L[ℝ] Z)} {B : U →L[ℝ] Z}
    {t₀ a β : ℝ} (hta : t₀ ≤ a) (hP : ContinuousOn P (Set.Icc 0 (a - t₀))) (hβ : 0 < β)
    (z : Z) :
    propagatorGramianResolvent β P B t₀ a
      ((β • ContinuousLinearMap.id ℝ Z + propagatorControllabilityGramian P B t₀ a) z) = z := by
  rw [propagatorGramianResolvent_def]
  exact posSelfAdjointResolvent_add_apply hβ
    (inner_propagatorControllabilityGramian_self_nonneg hta hP) z

/-- Resolvent defect identity $K_{t_0}^a R(\beta, K_{t_0}^a) z = z - \beta R(\beta, K_{t_0}^a) z$
for $t_0 \le a$, continuous $P$ on $[0, a - t_0]$, and $\beta > 0$. -/
theorem propagatorControllabilityGramian_gramianResolvent_apply {P : ℝ → (Z →L[ℝ] Z)}
    {B : U →L[ℝ] Z} {t₀ a β : ℝ} (hta : t₀ ≤ a) (hP : ContinuousOn P (Set.Icc 0 (a - t₀)))
    (hβ : 0 < β) (z : Z) :
    propagatorControllabilityGramian P B t₀ a (propagatorGramianResolvent β P B t₀ a z) =
      z - β • propagatorGramianResolvent β P B t₀ a z := by
  rw [propagatorGramianResolvent_def]
  exact apply_posSelfAdjointResolvent_eq_sub hβ
    (inner_propagatorControllabilityGramian_self_nonneg hta hP) z

/-- Operator-norm bound $\|R(\beta, K_{t_0}^a)\| \le \beta^{-1}$ for $t_0 \le a$, continuous $P$
on $[0, a - t_0]$, and $\beta > 0$. -/
theorem norm_propagatorGramianResolvent_le {P : ℝ → (Z →L[ℝ] Z)} {B : U →L[ℝ] Z} {t₀ a β : ℝ}
    (hta : t₀ ≤ a) (hP : ContinuousOn P (Set.Icc 0 (a - t₀))) (hβ : 0 < β) :
    ‖propagatorGramianResolvent β P B t₀ a‖ ≤ β⁻¹ := by
  rw [propagatorGramianResolvent_def]
  exact norm_posSelfAdjointResolvent_le hβ
    (inner_propagatorControllabilityGramian_self_nonneg hta hP)

/-- Uniform contraction bound $\|\beta R(\beta, K_{t_0}^a)\| \le 1$ for $t_0 \le a$, continuous
$P$ on $[0, a - t_0]$, and $\beta > 0$. -/
theorem norm_smul_propagatorGramianResolvent_le {P : ℝ → (Z →L[ℝ] Z)} {B : U →L[ℝ] Z}
    {t₀ a β : ℝ} (hta : t₀ ≤ a) (hP : ContinuousOn P (Set.Icc 0 (a - t₀))) (hβ : 0 < β) :
    ‖β • propagatorGramianResolvent β P B t₀ a‖ ≤ 1 := by
  rw [propagatorGramianResolvent_def]
  exact norm_smul_posSelfAdjointResolvent_le hβ
    (inner_propagatorControllabilityGramian_self_nonneg hta hP)

omit [CompleteSpace Z] in
private lemma continuousOn_propagator_sub_res {P : ℝ → (Z →L[ℝ] Z)} {t₀ a : ℝ}
    (hP : ContinuousOn P (Set.Icc 0 (a - t₀))) :
    ContinuousOn (fun ν ↦ P (a - ν)) (Set.Icc t₀ a) :=
  hP.comp (continuous_const.sub continuous_id).continuousOn fun _ hν ↦
    ⟨sub_nonneg.mpr hν.2, sub_le_sub_left hν.1 a⟩

private lemma continuousOn_adjoint_observation {P : ℝ → (Z →L[ℝ] Z)} (B : U →L[ℝ] Z) {t₀ a : ℝ}
    (hP : ContinuousOn P (Set.Icc 0 (a - t₀))) (z : Z) :
    ContinuousOn (fun ν ↦ B.adjoint ((P (a - ν)).adjoint z)) (Set.Icc t₀ a) := by
  have hPa_adj : ContinuousOn (fun ν ↦ ContinuousLinearMap.adjoint (P (a - ν))) (Set.Icc t₀ a) :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn (continuousOn_propagator_sub_res hP)
  exact B.adjoint.continuous.comp_continuousOn (hPa_adj.clm_apply continuousOn_const)

private lemma memLp_adjoint_observation {P : ℝ → (Z →L[ℝ] Z)} (B : U →L[ℝ] Z) {t₀ a : ℝ}
    (hta : t₀ ≤ a) (hP : ContinuousOn P (Set.Icc 0 (a - t₀))) (z : Z) :
    MemLp (fun ν ↦ B.adjoint ((P (a - ν)).adjoint z)) 2 (volume.restrict (Set.Icc t₀ a)) := by
  have hcont := continuousOn_adjoint_observation B hP z
  obtain ⟨ν₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hta) hcont.norm
  have : IsFiniteMeasure (volume.restrict (Set.Icc t₀ a)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  refine MemLp.of_bound (hcont.aestronglyMeasurable measurableSet_Icc)
    ‖B.adjoint ((P (a - ν₀)).adjoint z)‖ ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with ν hν using hmax hν

private lemma adjoint_observation_ae_eq_zero_of_gramian_eq_zero {P : ℝ → (Z →L[ℝ] Z)}
    {B : U →L[ℝ] Z} {t₀ a : ℝ} (hta : t₀ ≤ a) (hP : ContinuousOn P (Set.Icc 0 (a - t₀)))
    {z : Z} (hz : propagatorControllabilityGramian P B t₀ a z = 0) :
    (fun ν ↦ B.adjoint ((P (a - ν)).adjoint z)) =ᵐ[volume.restrict (Set.Icc t₀ a)] 0 := by
  have hmem := memLp_adjoint_observation B hta hP z
  set uz := hmem.toLp (fun ν ↦ B.adjoint ((P (a - ν)).adjoint z))
  have huz_inner : inner ℝ uz uz = 0 := by
    calc
      inner ℝ uz uz = ∫ ν in Set.Icc t₀ a,
          inner ℝ (B.adjoint ((P (a - ν)).adjoint z))
            (B.adjoint ((P (a - ν)).adjoint z)) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hmem.coeFn_toLp] with ν hν
        rw [hν]
      _ = inner ℝ (propagatorControllabilityGramian P B t₀ a z) z :=
        (inner_propagatorControllabilityGramian hta hP z z).symm
      _ = 0 := by rw [hz, inner_zero_left]
  have huz_zero : uz = 0 := inner_self_eq_zero.mp huz_inner
  have hcoe : uz =ᵐ[volume.restrict (Set.Icc t₀ a)] fun ν ↦ B.adjoint ((P (a - ν)).adjoint z) :=
    hmem.coeFn_toLp
  rw [huz_zero] at hcoe
  exact hcoe.symm.trans (Lp.coeFn_zero U 2 (volume.restrict (Set.Icc t₀ a)))

private noncomputable def controllabilityLinearMap {P : ℝ → (Z →L[ℝ] Z)} {B : U →L[ℝ] Z}
    {t₀ a : ℝ} (hta : t₀ ≤ a) (hP : ContinuousOn P (Set.Icc 0 (a - t₀))) :
    MeasureTheory.Lp U 2 (MeasureTheory.volume.restrict (Set.Icc t₀ a)) →ₗ[ℝ] Z where
  toFun := propagatorControllabilityMap P B t₀ a
  map_add' := propagatorControllabilityMap_add hta hP
  map_smul' := propagatorControllabilityMap_smul P B t₀ a

/-- Approximate controllability $\overline{\mathrm{ran}\,\mathcal{L}_{t_0}^a} = Z$ holds if and
only if the controllability Gramian $K_{t_0}^a$ has trivial kernel. -/
theorem dense_range_propagatorControllabilityMap_iff_ker_gramian {P : ℝ → (Z →L[ℝ] Z)}
    {B : U →L[ℝ] Z} {t₀ a : ℝ} (hta : t₀ ≤ a) (hP : ContinuousOn P (Set.Icc 0 (a - t₀))) :
    Dense (Set.range (propagatorControllabilityMap P B t₀ a)) ↔
      LinearMap.ker (propagatorControllabilityGramian P B t₀ a).toLinearMap = ⊥ := by
  let L := controllabilityLinearMap (B := B) hta hP
  change Dense (Set.range L) ↔ _
  rw [← LinearMap.coe_range, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff]
  rw [Submodule.eq_bot_iff, Submodule.eq_bot_iff]
  constructor
  · intro horth z hz
    rw [LinearMap.mem_ker] at hz
    change propagatorControllabilityGramian P B t₀ a z = 0 at hz
    refine horth z ?_
    rw [Submodule.mem_orthogonal']
    rintro _ ⟨u, rfl⟩
    have hae := adjoint_observation_ae_eq_zero_of_gramian_eq_zero hta hP hz
    change inner ℝ z (propagatorControllabilityMap P B t₀ a u) = 0
    rw [real_inner_comm, inner_propagatorControllabilityMap_eq hta hP u z]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with ν hν
    change inner ℝ (u ν) (B.adjoint ((P (a - ν)).adjoint z)) = 0
    rw [hν, Pi.zero_apply, inner_zero_right]
  · intro hker z hz
    rw [Submodule.mem_orthogonal'] at hz
    refine hker z ?_
    rw [LinearMap.mem_ker]
    change propagatorControllabilityGramian P B t₀ a z = 0
    have hmem := memLp_adjoint_observation B hta hP z
    set uz := hmem.toLp (fun ν ↦ B.adjoint ((P (a - ν)).adjoint z))
    have huz_orth : inner ℝ (propagatorControllabilityMap P B t₀ a uz) z = 0 := by
      rw [real_inner_comm]
      exact hz (L uz) ⟨uz, rfl⟩
    have huz_inner : inner ℝ uz uz = 0 := by
      calc
        inner ℝ uz uz = ∫ ν in Set.Icc t₀ a,
            inner ℝ (uz ν) (B.adjoint ((P (a - ν)).adjoint z)) := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hmem.coeFn_toLp] with ν hν
          rw [hν]
        _ = inner ℝ (propagatorControllabilityMap P B t₀ a uz) z :=
          (inner_propagatorControllabilityMap_eq hta hP uz z).symm
        _ = 0 := huz_orth
    have huz_zero : uz = 0 := inner_self_eq_zero.mp huz_inner
    have hcoe : uz =ᵐ[volume.restrict (Set.Icc t₀ a)] fun ν ↦ B.adjoint ((P (a - ν)).adjoint z) :=
      hmem.coeFn_toLp
    rw [huz_zero] at hcoe
    have hae := hcoe.symm.trans (Lp.coeFn_zero U 2 (volume.restrict (Set.Icc t₀ a)))
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [inner_zero_left, inner_propagatorControllabilityGramian hta hP z y]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with ν hν
    change inner ℝ (B.adjoint ((P (a - ν)).adjoint z)) (B.adjoint ((P (a - ν)).adjoint y)) = 0
    rw [hν, Pi.zero_apply, inner_zero_left]

/-- **Adjoint observability criterion** for $t_0 < a$: the controllability Gramian $K_{t_0}^a$ has
trivial kernel if and only if every state $z \in Z$ satisfying $B^* P(a - \nu)^* z = 0$ for all
$\nu \in [t_0, a]$ vanishes. -/
theorem ker_propagatorControllabilityGramian_eq_bot_iff {P : ℝ → (Z →L[ℝ] Z)} {B : U →L[ℝ] Z}
    {t₀ a : ℝ} (hta : t₀ < a) (hP : ContinuousOn P (Set.Icc 0 (a - t₀))) :
    LinearMap.ker (propagatorControllabilityGramian P B t₀ a).toLinearMap = ⊥ ↔
      ∀ z : Z, (∀ ν ∈ Set.Icc t₀ a, B.adjoint ((P (a - ν)).adjoint z) = 0) → z = 0 := by
  rw [LinearMap.ker_eq_bot']
  constructor
  · intro hker z hz
    refine hker z ?_
    change propagatorControllabilityGramian P B t₀ a z = 0
    rw [propagatorControllabilityGramian_apply hta.le hP z]
    exact setIntegral_eq_zero_of_forall_eq_zero fun ν hν ↦ by simp [hz ν hν]
  · intro hobs z hz
    change propagatorControllabilityGramian P B t₀ a z = 0 at hz
    have hae := adjoint_observation_ae_eq_zero_of_gramian_eq_zero hta.le hP hz
    refine hobs z fun ν hν ↦ ?_
    exact Measure.eqOn_Icc_of_ae_eq volume hta.ne hae
      (continuousOn_adjoint_observation B hP z) continuousOn_const hν

/-- **Mahmudov's resolvent characterization of approximate controllability**: for $t_0 \le a$ and
$P$ continuous on $[0, a - t_0]$, the terminal controllability map $\mathcal{L}_{t_0}^a$ has dense
range in $Z$ if and only if $\beta R(\beta, K_{t_0}^a) z \to 0$ as $\beta \to 0^+$ for every
$z \in Z$. -/
theorem dense_range_propagatorControllabilityMap_iff_tendsto_gramianResolvent
    {P : ℝ → (Z →L[ℝ] Z)} {B : U →L[ℝ] Z} {t₀ a : ℝ} (hta : t₀ ≤ a)
    (hP : ContinuousOn P (Set.Icc 0 (a - t₀))) :
    Dense (Set.range (propagatorControllabilityMap P B t₀ a)) ↔
      ∀ z : Z, Filter.Tendsto (fun β : ℝ ↦ β • propagatorGramianResolvent β P B t₀ a z)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  simp_rw [propagatorGramianResolvent_def]
  exact (dense_range_propagatorControllabilityMap_iff_ker_gramian hta hP).trans
    (ker_eq_bot_iff_tendsto_posSelfAdjointResolvent
      (adjoint_propagatorControllabilityGramian hta hP)
      (inner_propagatorControllabilityGramian_self_nonneg hta hP))

/-- Uniform convergence of $\beta R(\beta, K_{t_0}^a)$ to $0$ as $\beta \to 0^+$ on any compact
subset $S \subseteq Z$ under approximate controllability of $\mathcal{L}_{t_0}^a$. -/
theorem tendsto_sup_propagatorGramianResolvent_of_isCompact {P : ℝ → (Z →L[ℝ] Z)} {B : U →L[ℝ] Z}
    {t₀ a : ℝ} (hta : t₀ ≤ a) (hP : ContinuousOn P (Set.Icc 0 (a - t₀)))
    (hdense : Dense (Set.range (propagatorControllabilityMap P B t₀ a))) {S : Set Z}
    (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β in nhdsWithin 0 (Set.Ioi 0),
      ∀ z ∈ S, ‖β • propagatorGramianResolvent β P B t₀ a z‖ < ε := by
  simp_rw [propagatorGramianResolvent_def]
  exact tendsto_sup_posSelfAdjointResolvent_of_isCompact
    (adjoint_propagatorControllabilityGramian hta hP)
    (inner_propagatorControllabilityGramian_self_nonneg hta hP)
    ((dense_range_propagatorControllabilityMap_iff_ker_gramian hta hP).mp hdense) hS hε

end GramianResolvent

/-! ### Controllable scalar witness on $[0, 1]$ -/

section Witness

/-- **Controllable scalar witness** on $Z = U = \mathbb{R}$ and $[0, 1]$: with identity propagator
$P(\theta) = \mathrm{id}_{\mathbb{R}}$ and identity input $B = \mathrm{id}_{\mathbb{R}}$, the
terminal controllability map $\mathcal{L}_0^1$ has dense range in $\mathbb{R}$. -/
private theorem dense_range_propagatorControllabilityMap_id_witness :
    Dense (Set.range (propagatorControllabilityMap (fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
      (ContinuousLinearMap.id ℝ ℝ) 0 1)) := by
  rw [dense_range_propagatorControllabilityMap_iff_ker_gramian zero_le_one continuousOn_const,
    ker_propagatorControllabilityGramian_eq_bot_iff zero_lt_one continuousOn_const]
  intro z hz
  have h0 := hz 0 ⟨le_rfl, zero_le_one⟩
  simpa [ContinuousLinearMap.adjoint_id] using h0

end Witness

end PaperLib.SemilinearControl
