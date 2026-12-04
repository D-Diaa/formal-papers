module

public import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Inertial Krasnosel'skii–Mann Iterations for Quasi-Contractive Operators

Under standard Lean axioms, this module develops quasi-contractive operators, inertial
Krasnosel'skii–Mann (IKM) sequences, residual stopping times, stopping-precision bounds, and
Cortild–Peypouquet quantitative $L^2$ linear convergence and iteration-complexity rates on real
inner product spaces.

## Main definitions

- `PaperLib.MonotoneOperator.IsQuasiContractive`: $q$-quasi-contractiveness toward fixed points.
- `PaperLib.MonotoneOperator.inertialKMVec`: inertial Krasnosel'skii–Mann iterate sequence
  $(v_k)_{k \ge 0}$.
- `PaperLib.MonotoneOperator.inertialKMMid`: extrapolated midpoint sequence $(z_k)_{k \ge 0}$.
- `PaperLib.MonotoneOperator.inertialKMStoppingTime`: first iteration index $k \ge 1$ with
  residual $\|v_{k+1} - z_k\| \le \varepsilon$.

## Main results

- **Quasi-contractions**: `PaperLib.MonotoneOperator.isQuasiContractive_def`,
  `PaperLib.MonotoneOperator.isQuasiContractive_iff`,
  `PaperLib.MonotoneOperator.isQuasiContractive_one_iff_isQuasiNonexpansive`,
  `PaperLib.MonotoneOperator.isQuasiContractive_of_lipschitzWith`,
  `PaperLib.MonotoneOperator.IsQuasiContractive.mono`,
  `PaperLib.MonotoneOperator.IsQuasiContractive.isQuasiNonexpansive`,
  `PaperLib.MonotoneOperator.subsingleton_fixedPoints_of_isQuasiContractive`.
- **Inertial KM sequences & stopping time**: `PaperLib.MonotoneOperator.inertialKMVec_def`,
  `PaperLib.MonotoneOperator.inertialKMVec_zero`, `PaperLib.MonotoneOperator.inertialKMVec_one`,
  `PaperLib.MonotoneOperator.inertialKMVec_succ`, `PaperLib.MonotoneOperator.inertialKMMid_def`,
  `PaperLib.MonotoneOperator.inertialKMMid_zero`, `PaperLib.MonotoneOperator.inertialKMMid_one`,
  `PaperLib.MonotoneOperator.inertialKMMid_succ`,
  `PaperLib.MonotoneOperator.inertialKMStoppingTime_def`,
  `PaperLib.MonotoneOperator.inertialKMStoppingTime_pos_of_nonempty`,
  `PaperLib.MonotoneOperator.norm_inertialKMVec_stoppingTime_sub_le`,
  `PaperLib.MonotoneOperator.inertialKMStoppingTime_le_of_le`.
- **Stopping precision**: `PaperLib.MonotoneOperator.norm_sub_le_of_inertialKM_residual`,
  `PaperLib.MonotoneOperator.norm_inertialKMVec_stoppingTime_sub_le_of_nonempty`.
- **Cortild–Peypouquet linear convergence & complexity**:
  `PaperLib.MonotoneOperator.inertialKMVec_norm_sub_sq_le`,
  `PaperLib.MonotoneOperator.summable_inertialKMVec_norm_sub_sq`,
  `PaperLib.MonotoneOperator.tendsto_inertialKMVec_nhds`,
  `PaperLib.MonotoneOperator.tendsto_inertialKMMid_nhds`,
  `PaperLib.MonotoneOperator.inertialKM_residual_norm_sq_le`,
  `PaperLib.MonotoneOperator.summable_inertialKM_residual_norm_sq`,
  `PaperLib.MonotoneOperator.tendsto_inertialKM_residual_zero`,
  `PaperLib.MonotoneOperator.exists_inertialKM_residual_le`,
  `PaperLib.MonotoneOperator.inertialKM_residual_norm_le_of_bounded`,
  `PaperLib.MonotoneOperator.inertialKMStoppingTime_le_max_ceil`,
  `PaperLib.MonotoneOperator.inertialKMStoppingTime_le_ceil`.
- **Constant-parameter characterization**: `PaperLib.MonotoneOperator.constParamIneq_iff`,
  `PaperLib.MonotoneOperator.constParamIneq_le_iff`,
  `PaperLib.MonotoneOperator.exists_constParam_admissible`.

## References

- F. Alvarez and H. Attouch, "An inertial proximal method for maximal monotone operators via
  discretization of a nonlinear oscillator with damping", *Set-Valued Analysis* 9 (2001),
  3–11, DOI `10.1023/a:1011253113155`.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, Springer, 2017, DOI `10.1007/978-3-319-48311-5`.
- R. Glowinski and P. Le Tallec, *Augmented Lagrangian and Operator-Splitting Methods in
  Nonlinear Mechanics*, SIAM, 1989, DOI `10.1137/1.9781611970838`.
- Z. Opial, "Weak convergence of the sequence of successive approximations for nonexpansive
  mappings", *Bull. Amer. Math. Soc.* 73 (1967), 591–597, DOI `10.1090/s0002-9904-1967-11761-0`.
- E. K. Ryu and W. Yin, *Large-Scale Convex Optimization: Algorithms & Analyses via Monotone
  Operators*, Cambridge University Press, 2022, DOI `10.1017/9781009160865`.
-/

public section

namespace PaperLib.MonotoneOperator

open _root_.MonotoneOperator
open Filter Topology
open scoped NNReal

/-! ### Quasi-Contractive Operators -/

section QuasiContractive

section Seminormed

variable {H : Type*} [SeminormedAddCommGroup H]

/-- An operator $T : H \to H$ on a seminormed additive commutative group is *$q$-quasi-contractive*
if $\|T(x) - p\| \le q \|x - p\|$ for all $x \in H$ and all $p \in \mathrm{Fix}(T)$. -/
@[expose]
def IsQuasiContractive (q : ℝ) (T : H → H) : Prop :=
  ∀ x, ∀ p ∈ Function.fixedPoints T, ‖T x - p‖ ≤ q * ‖x - p‖

/-- Definitional equality for `PaperLib.MonotoneOperator.IsQuasiContractive`. -/
theorem isQuasiContractive_def (q : ℝ) (T : H → H) :
    IsQuasiContractive q T =
      (∀ x, ∀ p ∈ Function.fixedPoints T, ‖T x - p‖ ≤ q * ‖x - p‖) :=
  rfl

/-- Pointwise norm characterization of `PaperLib.MonotoneOperator.IsQuasiContractive`. -/
@[grind =]
theorem isQuasiContractive_iff {q : ℝ} {T : H → H} :
    IsQuasiContractive q T ↔ ∀ x, ∀ p ∈ Function.fixedPoints T, ‖T x - p‖ ≤ q * ‖x - p‖ :=
  Iff.rfl

/-- $1$-quasi-contractiveness coincides with quasi-nonexpansiveness. -/
theorem isQuasiContractive_one_iff_isQuasiNonexpansive {T : H → H} :
    IsQuasiContractive 1 T ↔ IsQuasiNonexpansive T := by
  simp only [isQuasiContractive_iff, isQuasiNonexpansive_iff, one_mul]

/-- Every $q$-Lipschitz operator on a seminormed additive commutative group is
$q$-quasi-contractive. -/
theorem isQuasiContractive_of_lipschitzWith {q : ℝ≥0} {T : H → H} (hT : LipschitzWith q T) :
    IsQuasiContractive q T := by
  intro x p hp
  have hdist := hT.dist_le_mul x p
  rw [Function.mem_fixedPoints_iff.mp hp, dist_eq_norm, dist_eq_norm] at hdist
  exact hdist

/-- Monotonicity of quasi-contractiveness in the contraction factor: if $T$ is
$q$-quasi-contractive and $q \le q'$, then $T$ is $q'$-quasi-contractive. -/
theorem IsQuasiContractive.mono {q q' : ℝ} {T : H → H} (hT : IsQuasiContractive q T)
    (hqq' : q ≤ q') : IsQuasiContractive q' T := by
  intro x p hp
  exact (hT x p hp).trans (mul_le_mul_of_nonneg_right hqq' (norm_nonneg _))

/-- Every $q$-quasi-contractive operator with $q \le 1$ is quasi-nonexpansive. -/
theorem IsQuasiContractive.isQuasiNonexpansive {q : ℝ} {T : H → H} (hT : IsQuasiContractive q T)
    (hq : q ≤ 1) : IsQuasiNonexpansive T :=
  isQuasiContractive_one_iff_isQuasiNonexpansive.mp (hT.mono hq)

end Seminormed

/-- On a normed additive commutative group, any $q$-quasi-contractive operator with $q < 1$ has
at most one fixed point. -/
theorem subsingleton_fixedPoints_of_isQuasiContractive {H : Type*} [NormedAddCommGroup H]
    {q : ℝ} {T : H → H} (hT : IsQuasiContractive q T) (hq : q < 1) :
    (Function.fixedPoints T).Subsingleton := by
  intro p₁ hp₁ p₂ hp₂
  have h1 : ‖p₁ - p₂‖ ≤ q * ‖p₁ - p₂‖ := by
    simpa only [Function.mem_fixedPoints_iff.mp hp₁] using hT p₁ p₂ hp₂
  have hle : (1 - q) * ‖p₁ - p₂‖ ≤ 0 := by linarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle (sub_pos.mpr hq)))

end QuasiContractive

/-! ### Inertial Krasnosel'skii–Mann Sequences and Stopping Time -/

section InertialKMDefs

section VectorSpace

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The inertial Krasnosel'skii–Mann (IKM) sequence $(v_k)_{k \ge 0}$ generated by operators
$(T_k)_{k \ge 1}$, inertial weights $(\tau_k)$, relaxation weights $(\theta_k)$, and initial point
$v_0 \in H$: $v_0 = v_1 = v_0$ and $v_{k+1} = (1 - \theta_k) z_k + \theta_k T_k(z_k)$ where
$z_k = v_k + \tau_k (v_k - v_{k-1})$ for $k \ge 1$. -/
@[expose]
def inertialKMVec (T : ℕ → H → H) (τ θ : ℕ → ℝ) (v₀ : H) : ℕ → H
  | 0 => v₀
  | 1 => v₀
  | k + 2 =>
    let vPrev := inertialKMVec T τ θ v₀ k
    let vCur := inertialKMVec T τ θ v₀ (k + 1)
    let z := vCur + τ (k + 1) • (vCur - vPrev)
    (1 - θ (k + 1)) • z + θ (k + 1) • T (k + 1) z

/-- The extrapolated midpoint sequence $z_k := v_k + \tau_k (v_k - v_{k-1})$ associated with
`inertialKMVec`. -/
@[expose]
def inertialKMMid (T : ℕ → H → H) (τ θ : ℕ → ℝ) (v₀ : H) (k : ℕ) : H :=
  inertialKMVec T τ θ v₀ k +
    τ k • (inertialKMVec T τ θ v₀ k - inertialKMVec T τ θ v₀ (k - 1))

/-- Stepwise definitional equality for `PaperLib.MonotoneOperator.inertialKMVec`. -/
theorem inertialKMVec_def (T : ℕ → H → H) (τ θ : ℕ → ℝ) (v₀ : H) :
    ∀ k : ℕ,
      inertialKMVec T τ θ v₀ k =
        match k with
        | 0 => v₀
        | 1 => v₀
        | m + 2 =>
          let vPrev := inertialKMVec T τ θ v₀ m
          let vCur := inertialKMVec T τ θ v₀ (m + 1)
          let z := vCur + τ (m + 1) • (vCur - vPrev)
          (1 - θ (m + 1)) • z + θ (m + 1) • T (m + 1) z
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

/-- Initial value of `inertialKMVec` at index `0`. -/
@[simp, grind =]
theorem inertialKMVec_zero (T : ℕ → H → H) (τ θ : ℕ → ℝ) (v₀ : H) :
    inertialKMVec T τ θ v₀ 0 = v₀ :=
  rfl

/-- Initial value of `inertialKMVec` at index `1`. -/
@[simp, grind =]
theorem inertialKMVec_one (T : ℕ → H → H) (τ θ : ℕ → ℝ) (v₀ : H) :
    inertialKMVec T τ θ v₀ 1 = v₀ :=
  rfl

/-- Definitional equality for `PaperLib.MonotoneOperator.inertialKMMid`. -/
theorem inertialKMMid_def (T : ℕ → H → H) (τ θ : ℕ → ℝ) (v₀ : H) (k : ℕ) :
    inertialKMMid T τ θ v₀ k =
      inertialKMVec T τ θ v₀ k +
        τ k • (inertialKMVec T τ θ v₀ k - inertialKMVec T τ θ v₀ (k - 1)) :=
  rfl

/-- Initial value of `inertialKMMid` at index `0`. -/
@[simp, grind =]
theorem inertialKMMid_zero (T : ℕ → H → H) (τ θ : ℕ → ℝ) (v₀ : H) :
    inertialKMMid T τ θ v₀ 0 = v₀ := by
  simp [inertialKMMid_def]

/-- Initial value of `inertialKMMid` at index `1`. -/
@[grind =]
theorem inertialKMMid_one (T : ℕ → H → H) (τ θ : ℕ → ℝ) (v₀ : H) :
    inertialKMMid T τ θ v₀ 1 = v₀ := by
  simp [inertialKMMid_def]

/-- Unfolding formula for `inertialKMMid` at index `k + 1`. -/
@[simp, grind =]
theorem inertialKMMid_succ (T : ℕ → H → H) (τ θ : ℕ → ℝ) (v₀ : H) (k : ℕ) :
    inertialKMMid T τ θ v₀ (k + 1) =
      inertialKMVec T τ θ v₀ (k + 1) +
        τ (k + 1) • (inertialKMVec T τ θ v₀ (k + 1) - inertialKMVec T τ θ v₀ k) :=
  rfl

/-- Recurrence relation for `inertialKMVec` at index `k + 1` whenever `1 ≤ k`:
$v_{k+1} = (1 - \theta_k) z_k + \theta_k T_k(z_k)$. -/
@[simp, grind =]
theorem inertialKMVec_succ (T : ℕ → H → H) (τ θ : ℕ → ℝ) (v₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    inertialKMVec T τ θ v₀ (k + 1) =
      (1 - θ k) • inertialKMMid T τ θ v₀ k + θ k • T k (inertialKMMid T τ θ v₀ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

end VectorSpace

section StoppingTime

variable {H : Type*} [NormedAddCommGroup H] [Module ℝ H]

/-- Stopping index $\mathbb{K}(\varepsilon) := \inf\{k \ge 1 \mid \|v_{k+1} - z_k\| \le
\varepsilon\}$ for an inertial Krasnosel'skii–Mann sequence. -/
@[expose]
noncomputable def inertialKMStoppingTime (T : ℕ → H → H) (τ θ : ℕ → ℝ) (v₀ : H)
    (ε : ℝ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ ‖inertialKMVec T τ θ v₀ (k + 1) - inertialKMMid T τ θ v₀ k‖ ≤ ε}

/-- Definitional equality for `PaperLib.MonotoneOperator.inertialKMStoppingTime`. -/
theorem inertialKMStoppingTime_def (T : ℕ → H → H) (τ θ : ℕ → ℝ) (v₀ : H) (ε : ℝ) :
    inertialKMStoppingTime T τ θ v₀ ε =
      sInf {k : ℕ | 1 ≤ k ∧ ‖inertialKMVec T τ θ v₀ (k + 1) - inertialKMMid T τ θ v₀ k‖ ≤ ε} :=
  rfl

/-- When the stopping set is nonempty, `inertialKMStoppingTime` is strictly positive (`≥ 1`). -/
theorem inertialKMStoppingTime_pos_of_nonempty {T : ℕ → H → H} {τ θ : ℕ → ℝ} {v₀ : H} {ε : ℝ}
    (hne : {k : ℕ | 1 ≤ k ∧
      ‖inertialKMVec T τ θ v₀ (k + 1) - inertialKMMid T τ θ v₀ k‖ ≤ ε}.Nonempty) :
    0 < inertialKMStoppingTime T τ θ v₀ ε := by
  rw [inertialKMStoppingTime_def]
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.sInf_mem hne).1

/-- When the stopping set is nonempty, the residual at `K = inertialKMStoppingTime` satisfies
$\|v_{K+1} - z_K\| \le \varepsilon$. -/
theorem norm_inertialKMVec_stoppingTime_sub_le {T : ℕ → H → H} {τ θ : ℕ → ℝ} {v₀ : H} {ε : ℝ}
    (hne : {k : ℕ | 1 ≤ k ∧
      ‖inertialKMVec T τ θ v₀ (k + 1) - inertialKMMid T τ θ v₀ k‖ ≤ ε}.Nonempty) :
    ‖inertialKMVec T τ θ v₀ (inertialKMStoppingTime T τ θ v₀ ε + 1) -
      inertialKMMid T τ θ v₀ (inertialKMStoppingTime T τ θ v₀ ε)‖ ≤ ε := by
  rw [inertialKMStoppingTime_def]
  exact (Nat.sInf_mem hne).2

/-- Any index `k ≥ 1` with residual norm at most `ε` bounds `inertialKMStoppingTime` from above. -/
theorem inertialKMStoppingTime_le_of_le {T : ℕ → H → H} {τ θ : ℕ → ℝ} {v₀ : H} {ε : ℝ}
    {k : ℕ} (hk : 1 ≤ k)
    (hres : ‖inertialKMVec T τ θ v₀ (k + 1) - inertialKMMid T τ θ v₀ k‖ ≤ ε) :
    inertialKMStoppingTime T τ θ v₀ ε ≤ k := by
  rw [inertialKMStoppingTime_def]
  exact Nat.sInf_le ⟨hk, hres⟩

end StoppingTime

end InertialKMDefs

/-! ### Stopping Precision Lemma -/

section StoppingPrecision

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **Stopping precision bound**: if $1 \le k$, $0 < \underline{\theta} \le \theta_k \le 1$,
$T_k$ is $q_k$-quasi-contractive with common fixed point $p$ and $0 \le q_k \le \bar{q} < 1$,
$\varepsilon \ge 0$, and $\|v_{k+1} - z_k\| \le \varepsilon$, then
$\|v_{k+1} - p\| \le \frac{\varepsilon}{\underline{\theta}}\bigl(1 - \underline{\theta} +
\frac{\bar{q}}{1 - \bar{q}}\bigr)$. -/
theorem norm_sub_le_of_inertialKM_residual
    {T : ℕ → H → H} {τ θ q : ℕ → ℝ} {v₀ p : H} {θMin qBar ε : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hθMin : 0 < θMin) (hθ_ge : θMin ≤ θ k) (hθ_le : θ k ≤ 1)
    (hT : IsQuasiContractive (q k) (T k)) (hq0 : 0 ≤ q k) (hq_le : q k ≤ qBar)
    (hqBar : qBar < 1) (hp : p ∈ Function.fixedPoints (T k)) (hε : 0 ≤ ε)
    (hres : ‖inertialKMVec T τ θ v₀ (k + 1) - inertialKMMid T τ θ v₀ k‖ ≤ ε) :
    ‖inertialKMVec T τ θ v₀ (k + 1) - p‖ ≤
      (ε / θMin) * (1 - θMin + qBar / (1 - qBar)) := by
  set zk := inertialKMMid T τ θ v₀ k
  set vk1 := inertialKMVec T τ θ v₀ (k + 1)
  have hθk_pos : 0 < θ k := hθMin.trans_le hθ_ge
  have hqBar_nn : 0 ≤ qBar := hq0.trans hq_le
  have h1q_pos : 0 < 1 - qBar := sub_pos.mpr hqBar
  have hstep : vk1 - zk = θ k • (T k zk - zk) := by
    have hsucc : vk1 = (1 - θ k) • zk + θ k • T k zk := inertialKMVec_succ T τ θ v₀ hk
    rw [hsucc, sub_smul, one_smul, smul_sub]
    abel
  have hres_op : ‖zk - T k zk‖ ≤ ε / θ k := by
    have hnorm : ‖vk1 - zk‖ = θ k * ‖zk - T k zk‖ := by
      rw [hstep, norm_smul, Real.norm_of_nonneg hθk_pos.le, norm_sub_rev]
    rw [le_div_iff₀' hθk_pos]
    linarith
  have hT_bound : ‖T k zk - p‖ ≤ qBar * ‖zk - p‖ :=
    (hT zk p hp).trans (mul_le_mul_of_nonneg_right hq_le (norm_nonneg _))
  have hzk_bound : ‖zk - p‖ ≤ (ε / θ k) / (1 - qBar) := by
    have htri : ‖zk - p‖ ≤ ‖zk - T k zk‖ + ‖T k zk - p‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (zk - T k zk) (T k zk - p)
    rw [le_div_iff₀ h1q_pos]
    linarith
  have hvk1_T : vk1 - T k zk = (1 - θ k) • (zk - T k zk) := by
    have hsucc : vk1 = (1 - θ k) • zk + θ k • T k zk := inertialKMVec_succ T τ θ v₀ hk
    rw [hsucc]
    simp only [sub_smul, one_smul, smul_sub]
    abel
  have hvk1_T_norm : ‖vk1 - T k zk‖ ≤ (1 - θ k) * (ε / θ k) := by
    rw [hvk1_T, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ_le)]
    exact mul_le_mul_of_nonneg_left hres_op (sub_nonneg.mpr hθ_le)
  have hvk1_p : ‖vk1 - p‖ ≤ ε * (1 / (θ k * (1 - qBar)) - 1) := by
    have htri : ‖vk1 - p‖ ≤ ‖vk1 - T k zk‖ + ‖T k zk - p‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (vk1 - T k zk) (T k zk - p)
    have hqzk : qBar * ‖zk - p‖ ≤ qBar * ((ε / θ k) / (1 - qBar)) :=
      mul_le_mul_of_nonneg_left hzk_bound hqBar_nn
    have hid : (1 - θ k) * (ε / θ k) + qBar * ((ε / θ k) / (1 - qBar)) =
        ε * (1 / (θ k * (1 - qBar)) - 1) := by
      field_simp [hθk_pos.ne', h1q_pos.ne']
      ring
    linarith
  have hmono : 1 / (θ k * (1 - qBar)) - 1 ≤ 1 / (θMin * (1 - qBar)) - 1 := by
    have hden_pos : 0 < θMin * (1 - qBar) := mul_pos hθMin h1q_pos
    have hden_le : θMin * (1 - qBar) ≤ θ k * (1 - qBar) :=
      mul_le_mul_of_nonneg_right hθ_ge h1q_pos.le
    linarith [one_div_le_one_div_of_le hden_pos hden_le]
  have hid_min : ε * (1 / (θMin * (1 - qBar)) - 1) =
      (ε / θMin) * (1 - θMin + qBar / (1 - qBar)) := by
    field_simp [hθMin.ne', h1q_pos.ne']
    ring
  calc ‖vk1 - p‖
      ≤ ε * (1 / (θ k * (1 - qBar)) - 1) := hvk1_p
    _ ≤ ε * (1 / (θMin * (1 - qBar)) - 1) := mul_le_mul_of_nonneg_left hmono hε
    _ = (ε / θMin) * (1 - θMin + qBar / (1 - qBar)) := hid_min

/-- Specialization of `norm_sub_le_of_inertialKM_residual` at `K = inertialKMStoppingTime` when
the stopping set is nonempty and $0 < \underline{\theta} \le \theta_k \le 1$ for all $k \ge 1$. -/
theorem norm_inertialKMVec_stoppingTime_sub_le_of_nonempty
    {T : ℕ → H → H} {τ θ q : ℕ → ℝ} {v₀ p : H} {θMin qBar ε : ℝ}
    (hne : {k : ℕ | 1 ≤ k ∧
      ‖inertialKMVec T τ θ v₀ (k + 1) - inertialKMMid T τ θ v₀ k‖ ≤ ε}.Nonempty)
    (hθMin : 0 < θMin) (hθ : ∀ k ≥ 1, θMin ≤ θ k ∧ θ k ≤ 1)
    (hT : ∀ k ≥ 1, IsQuasiContractive (q k) (T k))
    (hq0 : ∀ k ≥ 1, 0 ≤ q k) (hq_le : ∀ k ≥ 1, q k ≤ qBar) (hqBar : qBar < 1)
    (hp : ∀ k ≥ 1, p ∈ Function.fixedPoints (T k)) (hε : 0 ≤ ε) :
    ‖inertialKMVec T τ θ v₀ (inertialKMStoppingTime T τ θ v₀ ε + 1) - p‖ ≤
      (ε / θMin) * (1 - θMin + qBar / (1 - qBar)) := by
  have hK : 1 ≤ inertialKMStoppingTime T τ θ v₀ ε :=
    Nat.succ_le_of_lt (inertialKMStoppingTime_pos_of_nonempty hne)
  exact norm_sub_le_of_inertialKM_residual hK hθMin (hθ _ hK).1 (hθ _ hK).2
    (hT _ hK) (hq0 _ hK) (hq_le _ hK) hqBar (hp _ hK) hε
    (norm_inertialKMVec_stoppingTime_sub_le hne)

end StoppingPrecision

/-! ### Cortild–Peypouquet Linear Rate and Stopping-Time Complexity -/

section CortildPeypouquet

private lemma quasiContractive_norm_sub_sq_le {H : Type*} [SeminormedAddCommGroup H]
    {q : ℝ} {T : H → H} (hT : IsQuasiContractive q T) (hq0 : 0 ≤ q)
    {p : H} (hp : p ∈ Function.fixedPoints T) (x : H) :
    ‖T x - p‖ ^ 2 ≤ q ^ 2 * ‖x - p‖ ^ 2 := by
  have h1 := hT x p hp
  have hnn : 0 ≤ q * ‖x - p‖ := mul_nonneg hq0 (norm_nonneg _)
  have hsq : ‖T x - p‖ ^ 2 ≤ (q * ‖x - p‖) ^ 2 := by
    rw [sq, sq]
    exact mul_le_mul h1 h1 (norm_nonneg _) hnn
  simpa only [mul_pow] using hsq

private lemma inertialKMMid_norm_sub_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (T : ℕ → H → H) (τ θ : ℕ → ℝ) (v₀ p : H) (k : ℕ) :
    ‖inertialKMMid T τ θ v₀ k - p‖ ^ 2 =
      (1 + τ k) * ‖inertialKMVec T τ θ v₀ k - p‖ ^ 2 -
        τ k * ‖inertialKMVec T τ θ v₀ (k - 1) - p‖ ^ 2 +
        τ k * (1 + τ k) * ‖inertialKMVec T τ θ v₀ k - inertialKMVec T τ θ v₀ (k - 1)‖ ^ 2 := by
  set vk := inertialKMVec T τ θ v₀ k
  set vkPrev := inertialKMVec T τ θ v₀ (k - 1)
  have hmid : inertialKMMid T τ θ v₀ k - p =
      (1 - (-τ k)) • (vk - p) + (-τ k) • (vkPrev - p) := by
    rw [inertialKMMid_def]
    change (vk + τ k • (vk - vkPrev)) - p = _
    rw [sub_smul, one_smul, neg_smul, neg_smul, smul_sub, smul_sub, smul_sub]
    abel
  have hdiff : (vk - p) - (vkPrev - p) = vk - vkPrev := by abel
  rw [hmid, norm_one_sub_smul_add_smul_sq, hdiff]
  ring

private lemma norm_sub_smul_sq_ge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {t : ℝ} (ht : 0 ≤ t) (a b : H) :
    (1 - t) * ‖a‖ ^ 2 - t * (1 - t) * ‖b‖ ^ 2 ≤ ‖a - t • b‖ ^ 2 := by
  have h0 : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at h0
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht, real_inner_smul_right, mul_pow]
  nlinarith

private lemma inertialKM_one_step_lyapunov {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : ℕ → H → H} {τ θ q : ℕ → ℝ} (v₀ : H) {p : H} {θBar : ℝ}
    (hθBar : θBar ∈ Set.Ioo (0 : ℝ) 1) (hθ : ∀ k, θ k ∈ Set.Ioc (0 : ℝ) θBar)
    (hτ0 : ∀ k, 0 ≤ τ k) (hτ_mono : Monotone τ)
    (hT : ∀ k, IsQuasiContractive (q k) (T k)) (hp : ∀ k, p ∈ Function.fixedPoints (T k))
    (hq0 : ∀ k, 0 ≤ q k)
    (hparam : ∀ k ≥ 1,
      (1 - θ k * (1 - q k ^ 2)) * τ k * (1 + τ k) + ((θ k)⁻¹ - 1) * τ k * (1 - τ k) -
        (1 - θ k * (1 - q k ^ 2)) * ((θ (k - 1))⁻¹ - 1) * (1 - τ (k - 1)) ≤ 0)
    {k : ℕ} (hk : 1 ≤ k) :
    let v := inertialKMVec T τ θ v₀
    let Q := fun j ↦ 1 - θ j * (1 - q j ^ 2)
    let Δ := fun j ↦ ‖v j - p‖ ^ 2
    let φ := fun j ↦
      Δ j - τ (j - 1) * Δ (j - 1) +
        ((θ (j - 1))⁻¹ - 1) * (1 - τ (j - 1)) * ‖v j - v (j - 1)‖ ^ 2
    φ (k + 1) + τ k * Δ k ≤ Q k * (φ k + τ k * Δ k) := by
  intro v Q Δ φ
  set zk := inertialKMMid T τ θ v₀ k
  have hθk_pos : 0 < θ k := (hθ k).1
  have hθk_lt : θ k < 1 := (hθ k).2.trans_lt hθBar.2
  have hQk_pos : 0 < Q k := by
    have h2 : θ k * q k ^ 2 ≥ 0 := mul_nonneg hθk_pos.le (sq_nonneg _)
    dsimp only [Q]
    linarith [h2, hθk_lt]
  have hinv_sub_nn : 0 ≤ (θ k)⁻¹ - 1 := by
    have : 1 ≤ (θ k)⁻¹ := (one_le_inv₀ hθk_pos).mpr hθk_lt.le
    linarith
  have hv_split : v (k + 1) - p = (1 - θ k) • (zk - p) + θ k • (T k zk - p) := by
    change inertialKMVec T τ θ v₀ (k + 1) - p = _
    rw [inertialKMVec_succ T τ θ v₀ hk]
    change ((1 - θ k) • zk + θ k • T k zk) - p = _
    simp only [smul_sub, sub_smul, one_smul]
    abel
  have hdiff_zT : (zk - p) - (T k zk - p) = zk - T k zk := by abel
  have hres_sq : θ k * (1 - θ k) * ‖zk - T k zk‖ ^ 2 = ((θ k)⁻¹ - 1) * ‖v (k + 1) - zk‖ ^ 2 := by
    have hvz : v (k + 1) - zk = θ k • (T k zk - zk) := by
      change inertialKMVec T τ θ v₀ (k + 1) - zk = _
      rw [inertialKMVec_succ T τ θ v₀ hk]
      change ((1 - θ k) • zk + θ k • T k zk) - zk = _
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hvz, norm_smul, Real.norm_of_nonneg hθk_pos.le, norm_sub_rev (T k zk) zk, mul_pow]
    field_simp [hθk_pos.ne']
  have hT_sq : ‖T k zk - p‖ ^ 2 ≤ q k ^ 2 * ‖zk - p‖ ^ 2 :=
    quasiContractive_norm_sub_sq_le (hT k) (hq0 k) (hp k) zk
  have hΔ_succ : Δ (k + 1) ≤ Q k * ‖zk - p‖ ^ 2 - ((θ k)⁻¹ - 1) * ‖v (k + 1) - zk‖ ^ 2 := by
    change ‖v (k + 1) - p‖ ^ 2 ≤ _
    rw [hv_split, norm_one_sub_smul_add_smul_sq, hdiff_zT, hres_sq]
    have hmul : θ k * ‖T k zk - p‖ ^ 2 ≤ θ k * (q k ^ 2 * ‖zk - p‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hT_sq hθk_pos.le
    dsimp only [Q]
    linarith
  have hzk_eq : ‖zk - p‖ ^ 2 =
      (1 + τ k) * Δ k - τ k * Δ (k - 1) + τ k * (1 + τ k) * ‖v k - v (k - 1)‖ ^ 2 :=
    inertialKMMid_norm_sub_sq T τ θ v₀ p k
  have hvz_ge :
      (1 - τ k) * ‖v (k + 1) - v k‖ ^ 2 - τ k * (1 - τ k) * ‖v k - v (k - 1)‖ ^ 2 ≤
        ‖v (k + 1) - zk‖ ^ 2 := by
    have hdiff_vz : v (k + 1) - zk = (v (k + 1) - v k) - τ k • (v k - v (k - 1)) := by
      change v (k + 1) - inertialKMMid T τ θ v₀ k = _
      rw [inertialKMMid_def]
      change v (k + 1) - (v k + τ k • (v k - v (k - 1))) = _
      abel
    rw [hdiff_vz]
    exact norm_sub_smul_sq_ge (hτ0 k) (v (k + 1) - v k) (v k - v (k - 1))
  have hτ_le : τ (k - 1) ≤ τ k := hτ_mono (Nat.sub_le k 1)
  have hτ_diff : -Q k * τ k * Δ (k - 1) ≤ -Q k * τ (k - 1) * Δ (k - 1) := by
    have h1 : Q k * τ (k - 1) * Δ (k - 1) ≤ Q k * τ k * Δ (k - 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le hQk_pos.le) (sq_nonneg _)
    linarith
  have hparam_mul :
      (Q k * τ k * (1 + τ k) + ((θ k)⁻¹ - 1) * τ k * (1 - τ k)) * ‖v k - v (k - 1)‖ ^ 2 ≤
        Q k * ((θ (k - 1))⁻¹ - 1) * (1 - τ (k - 1)) * ‖v k - v (k - 1)‖ ^ 2 := by
    have hp_le : Q k * τ k * (1 + τ k) + ((θ k)⁻¹ - 1) * τ k * (1 - τ k) ≤
        Q k * ((θ (k - 1))⁻¹ - 1) * (1 - τ (k - 1)) := by
      have := hparam k hk
      dsimp only [Q]
      linarith
    exact mul_le_mul_of_nonneg_right hp_le (sq_nonneg _)
  have h1 : Q k * ‖zk - p‖ ^ 2 = Q k * ((1 + τ k) * Δ k - τ k * Δ (k - 1) +
      τ k * (1 + τ k) * ‖v k - v (k - 1)‖ ^ 2) := by rw [hzk_eq]
  have h2 : ((θ k)⁻¹ - 1) * ((1 - τ k) * ‖v (k + 1) - v k‖ ^ 2 -
      τ k * (1 - τ k) * ‖v k - v (k - 1)‖ ^ 2) ≤ ((θ k)⁻¹ - 1) * ‖v (k + 1) - zk‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hvz_ge hinv_sub_nn
  have hφ_succ : φ (k + 1) + τ k * Δ k =
      Δ (k + 1) + ((θ k)⁻¹ - 1) * (1 - τ k) * ‖v (k + 1) - v k‖ ^ 2 := by
    dsimp only [φ]
    simp only [Nat.add_sub_cancel]
    ring
  have hφ_cur : Q k * (φ k + τ k * Δ k) =
      Q k * (1 + τ k) * Δ k - Q k * τ (k - 1) * Δ (k - 1) +
        Q k * ((θ (k - 1))⁻¹ - 1) * (1 - τ (k - 1)) * ‖v k - v (k - 1)‖ ^ 2 := by
    dsimp only [φ]
    ring
  rw [hφ_succ, hφ_cur]
  linarith

private lemma inertialKM_lyapunov_QBar_step {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : ℕ → H → H} {τ θ q : ℕ → ℝ} (v₀ : H) {p : H} {θBar τBar QBar : ℝ}
    (hθBar : θBar ∈ Set.Ioo (0 : ℝ) 1) (hτBar : τBar ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : ∀ k, θ k ∈ Set.Ioc (0 : ℝ) θBar) (hτ : ∀ k, τ k ∈ Set.Icc (0 : ℝ) τBar)
    (hτ_mono : Monotone τ) (hT : ∀ k, IsQuasiContractive (q k) (T k))
    (hp : ∀ k, p ∈ Function.fixedPoints (T k)) (hq0 : ∀ k, 0 ≤ q k)
    (hQ_le : ∀ k ≥ 1, 1 - θ k * (1 - q k ^ 2) ≤ QBar) (hQBar : QBar < 1)
    (hparam : ∀ k ≥ 1,
      (1 - θ k * (1 - q k ^ 2)) * τ k * (1 + τ k) + ((θ k)⁻¹ - 1) * τ k * (1 - τ k) -
        (1 - θ k * (1 - q k ^ 2)) * ((θ (k - 1))⁻¹ - 1) * (1 - τ (k - 1)) ≤ 0)
    {k : ℕ} (hk : 1 ≤ k) :
    let v := inertialKMVec T τ θ v₀
    let Δ := fun j ↦ ‖v j - p‖ ^ 2
    let φ := fun j ↦
      Δ j - τ (j - 1) * Δ (j - 1) +
        ((θ (j - 1))⁻¹ - 1) * (1 - τ (j - 1)) * ‖v j - v (j - 1)‖ ^ 2
    Δ (k + 1) ≤ φ (k + 1) + τ k * Δ k ∧
      φ (k + 1) + τ k * Δ k ≤ QBar * (φ k + τ k * Δ k) ∧
      φ (k + 1) ≤ QBar * φ k := by
  intro v Δ φ
  set Q := fun j ↦ 1 - θ j * (1 - q j ^ 2)
  have hθk_pos : 0 < θ k := (hθ k).1
  have hθk_lt : θ k < 1 := (hθ k).2.trans_lt hθBar.2
  have hinv_nn : 0 ≤ (θ k)⁻¹ - 1 := by
    have : 1 ≤ (θ k)⁻¹ := (one_le_inv₀ hθk_pos).mpr hθk_lt.le
    linarith
  have h1τ_nn : 0 ≤ 1 - τ k := sub_nonneg.mpr ((hτ k).2.trans hτBar.2.le)
  have hQk_pos : 0 < Q k := by
    have h2 : θ k * q k ^ 2 ≥ 0 := mul_nonneg hθk_pos.le (sq_nonneg _)
    dsimp only [Q]
    linarith [h2, hθk_lt]
  have hstep := inertialKM_one_step_lyapunov v₀ hθBar hθ (fun j ↦ (hτ j).1) hτ_mono hT hp hq0
    hparam hk
  have hΔ_le : Δ (k + 1) ≤ φ (k + 1) + τ k * Δ k := by
    have hterm : 0 ≤ ((θ k)⁻¹ - 1) * (1 - τ k) * ‖v (k + 1) - v k‖ ^ 2 :=
      mul_nonneg (mul_nonneg hinv_nn h1τ_nn) (sq_nonneg _)
    have hφ_succ : φ (k + 1) + τ k * Δ k =
        Δ (k + 1) + ((θ k)⁻¹ - 1) * (1 - τ k) * ‖v (k + 1) - v k‖ ^ 2 := by
      dsimp only [φ]
      simp only [Nat.add_sub_cancel]
      ring
    linarith
  have hnonneg_cur : 0 ≤ φ k + τ k * Δ k := by
    have hpos_prod : 0 ≤ Q k * (φ k + τ k * Δ k) :=
      le_trans (sq_nonneg ‖v (k + 1) - p‖) (hΔ_le.trans hstep)
    exact nonneg_of_mul_nonneg_right hpos_prod hQk_pos
  have hQBar_step : φ (k + 1) + τ k * Δ k ≤ QBar * (φ k + τ k * Δ k) :=
    hstep.trans (mul_le_mul_of_nonneg_right (hQ_le k hk) hnonneg_cur)
  have hφ_step : φ (k + 1) ≤ QBar * φ k := by
    have hrem : 0 ≤ (1 - QBar) * (τ k * Δ k) :=
      mul_nonneg (sub_nonneg.mpr hQBar.le) (mul_nonneg (hτ k).1 (sq_nonneg _))
    linarith
  exact ⟨hΔ_le, hQBar_step, hφ_step⟩

private lemma inertialKM_QBar_pos {θ q : ℕ → ℝ} {θBar QBar : ℝ}
    (hθBar : θBar ∈ Set.Ioo (0 : ℝ) 1) (hθ : ∀ k, θ k ∈ Set.Ioc (0 : ℝ) θBar)
    (hQ_le : ∀ k ≥ 1, 1 - θ k * (1 - q k ^ 2) ≤ QBar) :
    1 - θBar ≤ QBar ∧ 0 < QBar := by
  have h1 : 1 - θBar ≤ 1 - θ 1 * (1 - q 1 ^ 2) := by
    have hq1 : 0 ≤ θ 1 * q 1 ^ 2 := mul_nonneg (hθ 1).1.le (sq_nonneg _)
    linarith [(hθ 1).2]
  have h2 : 1 - θBar ≤ QBar := h1.trans (hQ_le 1 le_rfl)
  exact ⟨h2, (sub_pos.mpr hθBar.2).trans_le h2⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Cortild–Peypouquet $L^2$-linear convergence rate**: under the Theorem hypotheses, for all
$k \ge 1$,
$\|v_k - p\|^2 \le \frac{\bar{Q}^k}{(1 - \bar{\tau})(1 - \bar{\theta})} \|v_0 - p\|^2$. -/
theorem inertialKMVec_norm_sub_sq_le
    {T : ℕ → H → H} {τ θ q : ℕ → ℝ} (v₀ : H) {p : H} {θBar τBar QBar : ℝ}
    (hθBar : θBar ∈ Set.Ioo (0 : ℝ) 1) (hτBar : τBar ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : ∀ k, θ k ∈ Set.Ioc (0 : ℝ) θBar) (hτ : ∀ k, τ k ∈ Set.Icc (0 : ℝ) τBar)
    (hτ_mono : Monotone τ) (hT : ∀ k, IsQuasiContractive (q k) (T k))
    (hp : ∀ k, p ∈ Function.fixedPoints (T k)) (hq0 : ∀ k, 0 ≤ q k)
    (hQ_le : ∀ k ≥ 1, 1 - θ k * (1 - q k ^ 2) ≤ QBar) (hQBar : QBar < 1)
    (hparam : ∀ k ≥ 1,
      (1 - θ k * (1 - q k ^ 2)) * τ k * (1 + τ k) + ((θ k)⁻¹ - 1) * τ k * (1 - τ k) -
        (1 - θ k * (1 - q k ^ 2)) * ((θ (k - 1))⁻¹ - 1) * (1 - τ (k - 1)) ≤ 0)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖inertialKMVec T τ θ v₀ k - p‖ ^ 2 ≤
      QBar ^ k / ((1 - τBar) * (1 - θBar)) * ‖v₀ - p‖ ^ 2 := by
  set v := inertialKMVec T τ θ v₀
  set Δ := fun j ↦ ‖v j - p‖ ^ 2
  set φ := fun j ↦
    Δ j - τ (j - 1) * Δ (j - 1) + ((θ (j - 1))⁻¹ - 1) * (1 - τ (j - 1)) * ‖v j - v (j - 1)‖ ^ 2
  obtain ⟨h1θ_le_Q, hQ_pos⟩ := inertialKM_QBar_pos hθBar hθ hQ_le
  have h1τ_pos : 0 < 1 - τBar := sub_pos.mpr hτBar.2
  have h1θ_pos : 0 < 1 - θBar := sub_pos.mpr hθBar.2
  have hP_antitone : ∀ m : ℕ, φ (m + 1) / QBar ^ (m + 1) ≤ Δ 0 / QBar := by
    intro m
    induction m with
    | zero =>
      have hv1 : v 1 = v₀ := inertialKMVec_one T τ θ v₀
      have hv0 : v 0 = v₀ := inertialKMVec_zero T τ θ v₀
      have hφ1 : φ 1 = (1 - τ 0) * Δ 0 := by
        dsimp only [φ, Δ]
        simp only [Nat.sub_self, hv1, hv0, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero, add_zero]
        ring
      have h1τ0 : (1 - τ 0) * Δ 0 ≤ Δ 0 :=
        mul_le_of_le_one_left (sq_nonneg _) (by linarith [(hτ 0).1])
      simpa only [zero_add, pow_one, hφ1] using div_le_div_of_nonneg_right h1τ0 hQ_pos.le
    | succ m ih =>
      have hstep := (inertialKM_lyapunov_QBar_step v₀ hθBar hτBar hθ hτ hτ_mono hT hp hq0 hQ_le
        hQBar hparam (Nat.succ_le_succ (Nat.zero_le m))).2.2
      have hQ_pow_pos : 0 < QBar ^ (m + 1) := pow_pos hQ_pos _
      have hdiv : φ (m + 2) / QBar ^ (m + 2) ≤ φ (m + 1) / QBar ^ (m + 1) := by
        rw [pow_succ', div_le_div_iff₀ (mul_pos hQ_pos hQ_pow_pos) hQ_pow_pos]
        nlinarith [mul_le_mul_of_nonneg_right hstep hQ_pow_pos.le]
      exact hdiv.trans ih
  have hB_bound : ∀ m : ℕ, Δ (m + 1) / QBar ^ (m + 1) ≤ Δ 0 / ((1 - τBar) * QBar) := by
    intro m
    induction m with
    | zero =>
      have hΔ1 : Δ 1 = Δ 0 := by
        dsimp only [Δ, v]
        rw [inertialKMVec_one, inertialKMVec_zero]
      rw [zero_add, pow_one, hΔ1]
      have hden_pos : 0 < (1 - τBar) * QBar := mul_pos h1τ_pos hQ_pos
      have hdiv_le : Δ 0 / QBar = ((1 - τBar) * Δ 0) / ((1 - τBar) * QBar) := by
        field_simp [h1τ_pos.ne', hQ_pos.ne']
      rw [hdiv_le]
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      exact mul_le_of_le_one_left (sq_nonneg _) (by linarith [hτBar.1])
    | succ m ih =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hsteps := inertialKM_lyapunov_QBar_step v₀ hθBar hτBar hθ hτ hτ_mono hT hp hq0 hQ_le
        hQBar hparam hm1
      have hQ_pow_pos : 0 < QBar ^ (m + 1) := pow_pos hQ_pos _
      have hQ_pow2_pos : 0 < QBar ^ (m + 2) := pow_pos hQ_pos _
      have hrec : Δ (m + 2) ≤ QBar * (φ (m + 1) + τ (m + 1) * Δ (m + 1)) :=
        hsteps.1.trans hsteps.2.1
      have hdiv_rec : Δ (m + 2) / QBar ^ (m + 2) ≤
          φ (m + 1) / QBar ^ (m + 1) + τ (m + 1) * (Δ (m + 1) / QBar ^ (m + 1)) := by
        refine (div_le_iff₀ hQ_pow2_pos).mpr ?_
        have heq : (φ (m + 1) / QBar ^ (m + 1) + τ (m + 1) * (Δ (m + 1) / QBar ^ (m + 1))) *
            QBar ^ (m + 2) = QBar * (φ (m + 1) + τ (m + 1) * Δ (m + 1)) := by
          rw [pow_succ']
          field_simp [hQ_pow_pos.ne']
          ring
        linarith
      have hτB : τ (m + 1) * (Δ (m + 1) / QBar ^ (m + 1)) ≤
          τBar * (Δ 0 / ((1 - τBar) * QBar)) :=
        mul_le_mul (hτ (m + 1)).2 ih (div_nonneg (sq_nonneg _) hQ_pow_pos.le) hτBar.1.le
      have hsum : Δ 0 / QBar + τBar * (Δ 0 / ((1 - τBar) * QBar)) =
          Δ 0 / ((1 - τBar) * QBar) := by
        field_simp [h1τ_pos.ne', hQ_pos.ne']
        ring
      exact hdiv_rec.trans ((add_le_add (hP_antitone m) hτB).trans_eq hsum)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hQ_pow_pos : 0 < QBar ^ (m + 1) := pow_pos hQ_pos _
  have hB := hB_bound m
  have hden_le : Δ 0 / ((1 - τBar) * QBar) ≤ Δ 0 / ((1 - τBar) * (1 - θBar)) := by
    have h1 : 0 < (1 - τBar) * (1 - θBar) := mul_pos h1τ_pos h1θ_pos
    have h2 : (1 - τBar) * (1 - θBar) ≤ (1 - τBar) * QBar :=
      mul_le_mul_of_nonneg_left h1θ_le_Q h1τ_pos.le
    exact div_le_div_of_nonneg_left (sq_nonneg _) h1 h2
  have hle : Δ (m + 1) / QBar ^ (m + 1) ≤ Δ 0 / ((1 - τBar) * (1 - θBar)) := hB.trans hden_le
  have hmul := (div_le_iff₀ hQ_pow_pos).mp hle
  have hid : Δ 0 / ((1 - τBar) * (1 - θBar)) * QBar ^ (m + 1) =
      QBar ^ (m + 1) / ((1 - τBar) * (1 - θBar)) * Δ 0 := by ring
  exact hmul.trans_eq hid

private lemma inertialKMVec_norm_sub_sq_le_all
    {T : ℕ → H → H} {τ θ q : ℕ → ℝ} (v₀ : H) {p : H} {θBar τBar QBar : ℝ}
    (hθBar : θBar ∈ Set.Ioo (0 : ℝ) 1) (hτBar : τBar ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : ∀ k, θ k ∈ Set.Ioc (0 : ℝ) θBar) (hτ : ∀ k, τ k ∈ Set.Icc (0 : ℝ) τBar)
    (hτ_mono : Monotone τ) (hT : ∀ k, IsQuasiContractive (q k) (T k))
    (hp : ∀ k, p ∈ Function.fixedPoints (T k)) (hq0 : ∀ k, 0 ≤ q k)
    (hQ_le : ∀ k ≥ 1, 1 - θ k * (1 - q k ^ 2) ≤ QBar) (hQBar : QBar < 1)
    (hparam : ∀ k ≥ 1,
      (1 - θ k * (1 - q k ^ 2)) * τ k * (1 + τ k) + ((θ k)⁻¹ - 1) * τ k * (1 - τ k) -
        (1 - θ k * (1 - q k ^ 2)) * ((θ (k - 1))⁻¹ - 1) * (1 - τ (k - 1)) ≤ 0)
    (k : ℕ) :
    ‖inertialKMVec T τ θ v₀ k - p‖ ^ 2 ≤
      QBar ^ k / ((1 - τBar) * (1 - θBar)) * ‖v₀ - p‖ ^ 2 := by
  rcases k with _ | k
  · rw [inertialKMVec_zero, pow_zero]
    have hprod_pos : 0 < (1 - τBar) * (1 - θBar) :=
      mul_pos (sub_pos.mpr hτBar.2) (sub_pos.mpr hθBar.2)
    have hprod_le : (1 - τBar) * (1 - θBar) ≤ 1 := by
      nlinarith [hτBar.1, hθBar.1, hθBar.2]
    have hone_le : 1 ≤ 1 / ((1 - τBar) * (1 - θBar)) := (one_le_div hprod_pos).mpr hprod_le
    nlinarith [sq_nonneg ‖v₀ - p‖]
  · exact inertialKMVec_norm_sub_sq_le v₀ hθBar hτBar hθ hτ hτ_mono hT hp hq0 hQ_le hQBar hparam
      (Nat.succ_le_succ (Nat.zero_le k))

/-- Summability of the squared distance errors $\sum_{k=0}^\infty \|v_k - p\|^2$ under
Cortild–Peypouquet's hypotheses. -/
theorem summable_inertialKMVec_norm_sub_sq
    {T : ℕ → H → H} {τ θ q : ℕ → ℝ} (v₀ : H) {p : H} {θBar τBar QBar : ℝ}
    (hθBar : θBar ∈ Set.Ioo (0 : ℝ) 1) (hτBar : τBar ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : ∀ k, θ k ∈ Set.Ioc (0 : ℝ) θBar) (hτ : ∀ k, τ k ∈ Set.Icc (0 : ℝ) τBar)
    (hτ_mono : Monotone τ) (hT : ∀ k, IsQuasiContractive (q k) (T k))
    (hp : ∀ k, p ∈ Function.fixedPoints (T k)) (hq0 : ∀ k, 0 ≤ q k)
    (hQ_le : ∀ k ≥ 1, 1 - θ k * (1 - q k ^ 2) ≤ QBar) (hQBar : QBar < 1)
    (hparam : ∀ k ≥ 1,
      (1 - θ k * (1 - q k ^ 2)) * τ k * (1 + τ k) + ((θ k)⁻¹ - 1) * τ k * (1 - τ k) -
        (1 - θ k * (1 - q k ^ 2)) * ((θ (k - 1))⁻¹ - 1) * (1 - τ (k - 1)) ≤ 0) :
    Summable (fun k ↦ ‖inertialKMVec T τ θ v₀ k - p‖ ^ 2) := by
  have hQ_pos : 0 < QBar := (inertialKM_QBar_pos hθBar hθ hQ_le).2
  have hgeom : Summable (fun k : ℕ ↦
      QBar ^ k / ((1 - τBar) * (1 - θBar)) * ‖v₀ - p‖ ^ 2) := by
    have hrew : (fun k : ℕ ↦ QBar ^ k / ((1 - τBar) * (1 - θBar)) * ‖v₀ - p‖ ^ 2) =
        fun k ↦ (‖v₀ - p‖ ^ 2 / ((1 - τBar) * (1 - θBar))) * QBar ^ k := by
      ext k; ring
    rw [hrew]
    exact (summable_geometric_of_lt_one hQ_pos.le hQBar).mul_left _
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (inertialKMVec_norm_sub_sq_le_all v₀ hθBar hτBar hθ hτ hτ_mono hT hp hq0 hQ_le hQBar hparam)
    hgeom

/-- Strong convergence $v_k \to p$ of the inertial Krasnosel'skii–Mann iterates under
Cortild–Peypouquet's hypotheses. -/
theorem tendsto_inertialKMVec_nhds
    {T : ℕ → H → H} {τ θ q : ℕ → ℝ} (v₀ : H) {p : H} {θBar τBar QBar : ℝ}
    (hθBar : θBar ∈ Set.Ioo (0 : ℝ) 1) (hτBar : τBar ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : ∀ k, θ k ∈ Set.Ioc (0 : ℝ) θBar) (hτ : ∀ k, τ k ∈ Set.Icc (0 : ℝ) τBar)
    (hτ_mono : Monotone τ) (hT : ∀ k, IsQuasiContractive (q k) (T k))
    (hp : ∀ k, p ∈ Function.fixedPoints (T k)) (hq0 : ∀ k, 0 ≤ q k)
    (hQ_le : ∀ k ≥ 1, 1 - θ k * (1 - q k ^ 2) ≤ QBar) (hQBar : QBar < 1)
    (hparam : ∀ k ≥ 1,
      (1 - θ k * (1 - q k ^ 2)) * τ k * (1 + τ k) + ((θ k)⁻¹ - 1) * τ k * (1 - τ k) -
        (1 - θ k * (1 - q k ^ 2)) * ((θ (k - 1))⁻¹ - 1) * (1 - τ (k - 1)) ≤ 0) :
    Tendsto (inertialKMVec T τ θ v₀) atTop (𝓝 p) := by
  have hsq : Tendsto (fun k ↦ ‖inertialKMVec T τ θ v₀ k - p‖ ^ 2) atTop (𝓝 0) :=
    (summable_inertialKMVec_norm_sub_sq v₀ hθBar hτBar hθ hτ hτ_mono hT hp hq0 hQ_le hQBar
      hparam).tendsto_atTop_zero
  have hnorm : Tendsto (fun k ↦ ‖inertialKMVec T τ θ v₀ k - p‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-- Strong convergence $z_k \to p$ of the extrapolated midpoints under Cortild–Peypouquet's
hypotheses. -/
theorem tendsto_inertialKMMid_nhds
    {T : ℕ → H → H} {τ θ q : ℕ → ℝ} (v₀ : H) {p : H} {θBar τBar QBar : ℝ}
    (hθBar : θBar ∈ Set.Ioo (0 : ℝ) 1) (hτBar : τBar ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : ∀ k, θ k ∈ Set.Ioc (0 : ℝ) θBar) (hτ : ∀ k, τ k ∈ Set.Icc (0 : ℝ) τBar)
    (hτ_mono : Monotone τ) (hT : ∀ k, IsQuasiContractive (q k) (T k))
    (hp : ∀ k, p ∈ Function.fixedPoints (T k)) (hq0 : ∀ k, 0 ≤ q k)
    (hQ_le : ∀ k ≥ 1, 1 - θ k * (1 - q k ^ 2) ≤ QBar) (hQBar : QBar < 1)
    (hparam : ∀ k ≥ 1,
      (1 - θ k * (1 - q k ^ 2)) * τ k * (1 + τ k) + ((θ k)⁻¹ - 1) * τ k * (1 - τ k) -
        (1 - θ k * (1 - q k ^ 2)) * ((θ (k - 1))⁻¹ - 1) * (1 - τ (k - 1)) ≤ 0) :
    Tendsto (inertialKMMid T τ θ v₀) atTop (𝓝 p) := by
  have hv := tendsto_inertialKMVec_nhds v₀ hθBar hτBar hθ hτ hτ_mono hT hp hq0 hQ_le hQBar hparam
  have hv_norm : Tendsto (fun k ↦ ‖inertialKMVec T τ θ v₀ k - p‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hv
  have hv_prev : Tendsto (fun k ↦ ‖inertialKMVec T τ θ v₀ (k - 1) - p‖) atTop (𝓝 0) :=
    hv_norm.comp (tendsto_sub_atTop_nat 1)
  have hrhs : Tendsto (fun k ↦
      (1 + τBar) * ‖inertialKMVec T τ θ v₀ k - p‖ +
        τBar * ‖inertialKMVec T τ θ v₀ (k - 1) - p‖) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hv_norm.const_mul (1 + τBar)).add (hv_prev.const_mul τBar)
  have hle : ∀ k : ℕ, ‖inertialKMMid T τ θ v₀ k - p‖ ≤
      (1 + τBar) * ‖inertialKMVec T τ θ v₀ k - p‖ +
        τBar * ‖inertialKMVec T τ θ v₀ (k - 1) - p‖ := by
    intro k
    have hsplit : inertialKMMid T τ θ v₀ k - p =
        (1 + τ k) • (inertialKMVec T τ θ v₀ k - p) -
          τ k • (inertialKMVec T τ θ v₀ (k - 1) - p) := by
      rw [inertialKMMid_def]
      simp only [add_smul, one_smul, smul_sub]
      abel
    have htri : ‖inertialKMMid T τ θ v₀ k - p‖ ≤
        (1 + τ k) * ‖inertialKMVec T τ θ v₀ k - p‖ +
          τ k * ‖inertialKMVec T τ θ v₀ (k - 1) - p‖ := by
      rw [hsplit]
      calc ‖(1 + τ k) • (inertialKMVec T τ θ v₀ k - p) -
              τ k • (inertialKMVec T τ θ v₀ (k - 1) - p)‖
          ≤ ‖(1 + τ k) • (inertialKMVec T τ θ v₀ k - p)‖ +
              ‖τ k • (inertialKMVec T τ θ v₀ (k - 1) - p)‖ := norm_sub_le _ _
        _ = (1 + τ k) * ‖inertialKMVec T τ θ v₀ k - p‖ +
              τ k * ‖inertialKMVec T τ θ v₀ (k - 1) - p‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [(hτ k).1]),
              Real.norm_of_nonneg (hτ k).1]
    exact htri.trans (add_le_add
      (mul_le_mul_of_nonneg_right (by linarith [(hτ k).2]) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hτ k).2 (norm_nonneg _)))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) hle hrhs)

private lemma inertialKM_residual_norm_sq_le_at_one
    {T : ℕ → H → H} {τ θ q : ℕ → ℝ} (v₀ : H) {p : H} {θBar τBar QBar : ℝ}
    (hθBar : θBar ∈ Set.Ioo (0 : ℝ) 1) (hτBar : τBar ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : ∀ k, θ k ∈ Set.Ioc (0 : ℝ) θBar) (hτ : ∀ k, τ k ∈ Set.Icc (0 : ℝ) τBar)
    (hτ_mono : Monotone τ) (hT : ∀ k, IsQuasiContractive (q k) (T k))
    (hp : ∀ k, p ∈ Function.fixedPoints (T k)) (hq0 : ∀ k, 0 ≤ q k)
    (hQ_le : ∀ k ≥ 1, 1 - θ k * (1 - q k ^ 2) ≤ QBar) (hQBar : QBar < 1)
    (hparam : ∀ k ≥ 1,
      (1 - θ k * (1 - q k ^ 2)) * τ k * (1 + τ k) + ((θ k)⁻¹ - 1) * τ k * (1 - τ k) -
        (1 - θ k * (1 - q k ^ 2)) * ((θ (k - 1))⁻¹ - 1) * (1 - τ (k - 1)) ≤ 0) :
    ‖inertialKMVec T τ θ v₀ 2 - inertialKMMid T τ θ v₀ 1‖ ^ 2 ≤
      QBar ^ 0 * (4 * (1 + τBar) ^ 2 / ((1 - τBar) * (1 - θBar))) * ‖v₀ - p‖ ^ 2 := by
  have hQ_pos : 0 < QBar := (inertialKM_QBar_pos hθBar hθ hQ_le).2
  have h1τ_pos : 0 < 1 - τBar := sub_pos.mpr hτBar.2
  have h1θ_pos : 0 < 1 - θBar := sub_pos.mpr hθBar.2
  have hden_pos : 0 < (1 - τBar) * (1 - θBar) := mul_pos h1τ_pos h1θ_pos
  have hden_le : (1 - τBar) * (1 - θBar) ≤ 1 := by
    nlinarith [hτBar.1, hθBar.1, hθBar.2]
  set M : ℝ := Real.sqrt (1 / ((1 - τBar) * (1 - θBar))) * ‖v₀ - p‖
  have hM_nn : 0 ≤ M := by
    exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hv2_sq : ‖inertialKMVec T τ θ v₀ 2 - p‖ ^ 2 ≤ M ^ 2 := by
    have h2 := inertialKMVec_norm_sub_sq_le v₀ hθBar hτBar hθ hτ hτ_mono hT hp hq0 hQ_le hQBar
      hparam (by decide : 1 ≤ 2)
    have hq2_le : QBar ^ 2 ≤ 1 := pow_le_one₀ hQ_pos.le hQBar.le
    have hle : QBar ^ 2 / ((1 - τBar) * (1 - θBar)) * ‖v₀ - p‖ ^ 2 ≤ M ^ 2 := by
      dsimp only [M]
      rw [mul_pow, Real.sq_sqrt (div_nonneg zero_le_one hden_pos.le)]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hq2_le hden_pos.le)
        (sq_nonneg _)
    exact h2.trans hle
  have hv2 : ‖inertialKMVec T τ θ v₀ 2 - p‖ ≤ M := by
    nlinarith [norm_nonneg (inertialKMVec T τ θ v₀ 2 - p)]
  have hv0 : ‖v₀ - p‖ ≤ M := by
    have hsq : ‖v₀ - p‖ ^ 2 ≤ M ^ 2 := by
      dsimp only [M]
      rw [mul_pow, Real.sq_sqrt (div_nonneg zero_le_one hden_pos.le)]
      have hone : 1 ≤ 1 / ((1 - τBar) * (1 - θBar)) := (one_le_div hden_pos).mpr hden_le
      nlinarith [sq_nonneg ‖v₀ - p‖]
    nlinarith [norm_nonneg (v₀ - p)]
  have htri : ‖inertialKMVec T τ θ v₀ 2 - inertialKMMid T τ θ v₀ 1‖ ≤ 2 * (1 + τBar) * M := by
    rw [inertialKMMid_one]
    have hsplit : inertialKMVec T τ θ v₀ 2 - v₀ =
        (inertialKMVec T τ θ v₀ 2 - p) - (v₀ - p) := by abel
    have hnorm : ‖inertialKMVec T τ θ v₀ 2 - v₀‖ ≤ 2 * M := by
      rw [hsplit]
      exact (norm_sub_le _ _).trans (by linarith)
    have hτ_le : 2 ≤ 2 * (1 + τBar) := by linarith [hτBar.1]
    exact hnorm.trans (mul_le_mul_of_nonneg_right hτ_le hM_nn)
  have hsq : ‖inertialKMVec T τ θ v₀ 2 - inertialKMMid T τ θ v₀ 1‖ ^ 2 ≤
      (2 * (1 + τBar) * M) ^ 2 := by
    rw [sq, sq]
    exact mul_le_mul htri htri (norm_nonneg _)
      (mul_nonneg (mul_nonneg zero_le_two (by linarith [hτBar.1])) hM_nn)
  have hid : (2 * (1 + τBar) * M) ^ 2 =
      QBar ^ 0 * (4 * (1 + τBar) ^ 2 / ((1 - τBar) * (1 - θBar))) * ‖v₀ - p‖ ^ 2 := by
    dsimp only [M]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg zero_le_one hden_pos.le), pow_zero]
    ring
  exact hsq.trans_eq hid

/-- Quantitative geometric decay of the squared step residual $\|v_{k+1} - z_k\|^2$ for $k \ge 2$
under Cortild–Peypouquet's hypotheses. -/
theorem inertialKM_residual_norm_sq_le
    {T : ℕ → H → H} {τ θ q : ℕ → ℝ} (v₀ : H) {p : H} {θBar τBar QBar : ℝ}
    (hθBar : θBar ∈ Set.Ioo (0 : ℝ) 1) (hτBar : τBar ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : ∀ k, θ k ∈ Set.Ioc (0 : ℝ) θBar) (hτ : ∀ k, τ k ∈ Set.Icc (0 : ℝ) τBar)
    (hτ_mono : Monotone τ) (hT : ∀ k, IsQuasiContractive (q k) (T k))
    (hp : ∀ k, p ∈ Function.fixedPoints (T k)) (hq0 : ∀ k, 0 ≤ q k)
    (hQ_le : ∀ k ≥ 1, 1 - θ k * (1 - q k ^ 2) ≤ QBar) (hQBar : QBar < 1)
    (hparam : ∀ k ≥ 1,
      (1 - θ k * (1 - q k ^ 2)) * τ k * (1 + τ k) + ((θ k)⁻¹ - 1) * τ k * (1 - τ k) -
        (1 - θ k * (1 - q k ^ 2)) * ((θ (k - 1))⁻¹ - 1) * (1 - τ (k - 1)) ≤ 0)
    {k : ℕ} (hk : 2 ≤ k) :
    ‖inertialKMVec T τ θ v₀ (k + 1) - inertialKMMid T τ θ v₀ k‖ ^ 2 ≤
      QBar ^ (k - 1) * (4 * (1 + τBar) ^ 2 / ((1 - τBar) * (1 - θBar))) * ‖v₀ - p‖ ^ 2 := by
  have hQ_pos : 0 < QBar := (inertialKM_QBar_pos hθBar hθ hQ_le).2
  have h1τ_pos : 0 < 1 - τBar := sub_pos.mpr hτBar.2
  have h1θ_pos : 0 < 1 - θBar := sub_pos.mpr hθBar.2
  have hden_pos : 0 < (1 - τBar) * (1 - θBar) := mul_pos h1τ_pos h1θ_pos
  have hfac_nn : 0 ≤ QBar ^ (k - 1) / ((1 - τBar) * (1 - θBar)) :=
    div_nonneg (pow_nonneg hQ_pos.le _) hden_pos.le
  set M := Real.sqrt (QBar ^ (k - 1) / ((1 - τBar) * (1 - θBar))) * ‖v₀ - p‖
  have hM_nn : 0 ≤ M := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hbound : ∀ j : ℕ, 1 ≤ j → k - 1 ≤ j →
      ‖inertialKMVec T τ θ v₀ j - p‖ ≤ M := by
    intro j hj1 hj
    have hj_sq := inertialKMVec_norm_sub_sq_le v₀ hθBar hτBar hθ hτ hτ_mono hT hp hq0 hQ_le hQBar
      hparam hj1
    have hpow : QBar ^ j ≤ QBar ^ (k - 1) := pow_le_pow_of_le_one hQ_pos.le hQBar.le hj
    have hsq : ‖inertialKMVec T τ θ v₀ j - p‖ ^ 2 ≤ M ^ 2 := by
      dsimp only [M]
      rw [mul_pow, Real.sq_sqrt hfac_nn]
      exact hj_sq.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hpow hden_pos.le) (sq_nonneg _))
    nlinarith [norm_nonneg (inertialKMVec T τ θ v₀ j - p)]
  have hsplit : inertialKMVec T τ θ v₀ (k + 1) - inertialKMMid T τ θ v₀ k =
      (inertialKMVec T τ θ v₀ (k + 1) - p) - (1 + τ k) • (inertialKMVec T τ θ v₀ k - p) +
        τ k • (inertialKMVec T τ θ v₀ (k - 1) - p) := by
    rw [inertialKMMid_def, add_smul, one_smul, smul_sub, smul_sub, smul_sub]
    abel
  have h1 : ‖inertialKMVec T τ θ v₀ (k + 1) - p‖ ≤ M := hbound (k + 1) (by omega) (by omega)
  have h2 : ‖inertialKMVec T τ θ v₀ k - p‖ ≤ M := hbound k (by omega) (by omega)
  have h3 : ‖inertialKMVec T τ θ v₀ (k - 1) - p‖ ≤ M := hbound (k - 1) (by omega) le_rfl
  have htri : ‖inertialKMVec T τ θ v₀ (k + 1) - inertialKMMid T τ θ v₀ k‖ ≤
      2 * (1 + τBar) * M := by
    rw [hsplit]
    calc ‖(inertialKMVec T τ θ v₀ (k + 1) - p) - (1 + τ k) • (inertialKMVec T τ θ v₀ k - p) +
            τ k • (inertialKMVec T τ θ v₀ (k - 1) - p)‖
        ≤ ‖(inertialKMVec T τ θ v₀ (k + 1) - p) - (1 + τ k) • (inertialKMVec T τ θ v₀ k - p)‖ +
            ‖τ k • (inertialKMVec T τ θ v₀ (k - 1) - p)‖ := norm_add_le _ _
      _ ≤ (‖inertialKMVec T τ θ v₀ (k + 1) - p‖ +
            ‖(1 + τ k) • (inertialKMVec T τ θ v₀ k - p)‖) +
            ‖τ k • (inertialKMVec T τ θ v₀ (k - 1) - p)‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ = ‖inertialKMVec T τ θ v₀ (k + 1) - p‖ + (1 + τ k) * ‖inertialKMVec T τ θ v₀ k - p‖ +
            τ k * ‖inertialKMVec T τ θ v₀ (k - 1) - p‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [(hτ k).1]),
            Real.norm_of_nonneg (hτ k).1]
      _ ≤ M + (1 + τ k) * M + τ k * M := by
          nlinarith [(hτ k).1]
      _ = 2 * (1 + τ k) * M := by ring
      _ ≤ 2 * (1 + τBar) * M := by
          nlinarith [(hτ k).2]
  have hsq : ‖inertialKMVec T τ θ v₀ (k + 1) - inertialKMMid T τ θ v₀ k‖ ^ 2 ≤
      (2 * (1 + τBar) * M) ^ 2 := by
    rw [sq, sq]
    exact mul_le_mul htri htri (norm_nonneg _)
      (mul_nonneg (mul_nonneg zero_le_two (by linarith [hτBar.1])) hM_nn)
  have hid : (2 * (1 + τBar) * M) ^ 2 =
      QBar ^ (k - 1) * (4 * (1 + τBar) ^ 2 / ((1 - τBar) * (1 - θBar))) * ‖v₀ - p‖ ^ 2 := by
    dsimp only [M]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hfac_nn]
    ring
  exact hsq.trans_eq hid

/-- Summability of the squared step residuals $\sum_{k=0}^\infty \|v_{k+1} - z_k\|^2$ under
Cortild–Peypouquet's hypotheses. -/
theorem summable_inertialKM_residual_norm_sq
    {T : ℕ → H → H} {τ θ q : ℕ → ℝ} (v₀ : H) {p : H} {θBar τBar QBar : ℝ}
    (hθBar : θBar ∈ Set.Ioo (0 : ℝ) 1) (hτBar : τBar ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : ∀ k, θ k ∈ Set.Ioc (0 : ℝ) θBar) (hτ : ∀ k, τ k ∈ Set.Icc (0 : ℝ) τBar)
    (hτ_mono : Monotone τ) (hT : ∀ k, IsQuasiContractive (q k) (T k))
    (hp : ∀ k, p ∈ Function.fixedPoints (T k)) (hq0 : ∀ k, 0 ≤ q k)
    (hQ_le : ∀ k ≥ 1, 1 - θ k * (1 - q k ^ 2) ≤ QBar) (hQBar : QBar < 1)
    (hparam : ∀ k ≥ 1,
      (1 - θ k * (1 - q k ^ 2)) * τ k * (1 + τ k) + ((θ k)⁻¹ - 1) * τ k * (1 - τ k) -
        (1 - θ k * (1 - q k ^ 2)) * ((θ (k - 1))⁻¹ - 1) * (1 - τ (k - 1)) ≤ 0) :
    Summable (fun k ↦ ‖inertialKMVec T τ θ v₀ (k + 1) - inertialKMMid T τ θ v₀ k‖ ^ 2) := by
  have hQ_pos : 0 < QBar := (inertialKM_QBar_pos hθBar hθ hQ_le).2
  rw [← summable_nat_add_iff 2]
  have hgeom : Summable (fun k : ℕ ↦
      QBar ^ (k + 1) * (4 * (1 + τBar) ^ 2 / ((1 - τBar) * (1 - θBar))) * ‖v₀ - p‖ ^ 2) := by
    have hrew : (fun k : ℕ ↦ QBar ^ (k + 1) * (4 * (1 + τBar) ^ 2 / ((1 - τBar) * (1 - θBar))) *
          ‖v₀ - p‖ ^ 2) =
        fun k ↦ (QBar * (4 * (1 + τBar) ^ 2 / ((1 - τBar) * (1 - θBar))) * ‖v₀ - p‖ ^ 2) *
          QBar ^ k := by
      ext k
      rw [pow_succ']
      ring
    rw [hrew]
    exact (summable_geometric_of_lt_one hQ_pos.le hQBar).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hgeom
  simpa only [Nat.add_sub_cancel_right, show k + 2 - 1 = k + 1 by omega] using
    inertialKM_residual_norm_sq_le v₀ hθBar hτBar hθ hτ hτ_mono hT hp hq0 hQ_le hQBar hparam
      (Nat.le_add_left 2 k)

/-- Asymptotic vanishing $v_{k+1} - z_k \to 0$ of the step residuals under Cortild–Peypouquet's
hypotheses. -/
theorem tendsto_inertialKM_residual_zero
    {T : ℕ → H → H} {τ θ q : ℕ → ℝ} (v₀ : H) {p : H} {θBar τBar QBar : ℝ}
    (hθBar : θBar ∈ Set.Ioo (0 : ℝ) 1) (hτBar : τBar ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : ∀ k, θ k ∈ Set.Ioc (0 : ℝ) θBar) (hτ : ∀ k, τ k ∈ Set.Icc (0 : ℝ) τBar)
    (hτ_mono : Monotone τ) (hT : ∀ k, IsQuasiContractive (q k) (T k))
    (hp : ∀ k, p ∈ Function.fixedPoints (T k)) (hq0 : ∀ k, 0 ≤ q k)
    (hQ_le : ∀ k ≥ 1, 1 - θ k * (1 - q k ^ 2) ≤ QBar) (hQBar : QBar < 1)
    (hparam : ∀ k ≥ 1,
      (1 - θ k * (1 - q k ^ 2)) * τ k * (1 + τ k) + ((θ k)⁻¹ - 1) * τ k * (1 - τ k) -
        (1 - θ k * (1 - q k ^ 2)) * ((θ (k - 1))⁻¹ - 1) * (1 - τ (k - 1)) ≤ 0) :
    Tendsto (fun k ↦ inertialKMVec T τ θ v₀ (k + 1) - inertialKMMid T τ θ v₀ k) atTop (𝓝 0) := by
  have hsq : Tendsto
      (fun k ↦ ‖inertialKMVec T τ θ v₀ (k + 1) - inertialKMMid T τ θ v₀ k‖ ^ 2) atTop (𝓝 0) :=
    (summable_inertialKM_residual_norm_sq v₀ hθBar hτBar hθ hτ hτ_mono hT hp hq0 hQ_le hQBar
      hparam).tendsto_atTop_zero
  have hnorm : Tendsto
      (fun k ↦ ‖inertialKMVec T τ θ v₀ (k + 1) - inertialKMMid T τ θ v₀ k‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Nonemptiness of the stopping set for every tolerance $\varepsilon > 0$ under
Cortild–Peypouquet's hypotheses. -/
theorem exists_inertialKM_residual_le
    {T : ℕ → H → H} {τ θ q : ℕ → ℝ} (v₀ : H) {p : H} {θBar τBar QBar : ℝ}
    (hθBar : θBar ∈ Set.Ioo (0 : ℝ) 1) (hτBar : τBar ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : ∀ k, θ k ∈ Set.Ioc (0 : ℝ) θBar) (hτ : ∀ k, τ k ∈ Set.Icc (0 : ℝ) τBar)
    (hτ_mono : Monotone τ) (hT : ∀ k, IsQuasiContractive (q k) (T k))
    (hp : ∀ k, p ∈ Function.fixedPoints (T k)) (hq0 : ∀ k, 0 ≤ q k)
    (hQ_le : ∀ k ≥ 1, 1 - θ k * (1 - q k ^ 2) ≤ QBar) (hQBar : QBar < 1)
    (hparam : ∀ k ≥ 1,
      (1 - θ k * (1 - q k ^ 2)) * τ k * (1 + τ k) + ((θ k)⁻¹ - 1) * τ k * (1 - τ k) -
        (1 - θ k * (1 - q k ^ 2)) * ((θ (k - 1))⁻¹ - 1) * (1 - τ (k - 1)) ≤ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k ≥ 1, ‖inertialKMVec T τ θ v₀ (k + 1) - inertialKMMid T τ θ v₀ k‖ ≤ ε := by
  have hres := tendsto_zero_iff_norm_tendsto_zero.mp
    (tendsto_inertialKM_residual_zero v₀ hθBar hτBar hθ hτ hτ_mono hT hp hq0 hQ_le hQBar hparam)
  have hev_lt : ∀ᶠ k in atTop,
      ‖inertialKMVec T τ θ v₀ (k + 1) - inertialKMMid T τ θ v₀ k‖ < ε :=
    (tendsto_order.mp hres).2 ε hε
  obtain ⟨k, hk1, hk_lt⟩ := ((eventually_ge_atTop 1).and hev_lt).exists
  exact ⟨k, hk1, hk_lt.le⟩

/-- Diameter-based linear residual decay bound: if $v_0, p \in D$ for a bounded set $D$, then for
all $k \ge 1$, $\|v_{k+1} - z_k\| \le \frac{2(1 + \bar{\tau})}{\sqrt{\bar{Q}(1 - \bar{\tau})
(1 - \bar{\theta})}} \mathrm{diam}(D) \cdot \bar{Q}^{k/2}$. -/
theorem inertialKM_residual_norm_le_of_bounded
    {T : ℕ → H → H} {τ θ q : ℕ → ℝ} {v₀ p : H} {θBar τBar QBar : ℝ}
    (hθBar : θBar ∈ Set.Ioo (0 : ℝ) 1) (hτBar : τBar ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : ∀ k, θ k ∈ Set.Ioc (0 : ℝ) θBar) (hτ : ∀ k, τ k ∈ Set.Icc (0 : ℝ) τBar)
    (hτ_mono : Monotone τ) (hT : ∀ k, IsQuasiContractive (q k) (T k))
    (hp : ∀ k, p ∈ Function.fixedPoints (T k)) (hq0 : ∀ k, 0 ≤ q k)
    (hQ_le : ∀ k ≥ 1, 1 - θ k * (1 - q k ^ 2) ≤ QBar) (hQBar : QBar < 1)
    (hparam : ∀ k ≥ 1,
      (1 - θ k * (1 - q k ^ 2)) * τ k * (1 + τ k) + ((θ k)⁻¹ - 1) * τ k * (1 - τ k) -
        (1 - θ k * (1 - q k ^ 2)) * ((θ (k - 1))⁻¹ - 1) * (1 - τ (k - 1)) ≤ 0)
    {D : Set H} (hv₀ : v₀ ∈ D) (hpD : p ∈ D) (hD : Bornology.IsBounded D)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖inertialKMVec T τ θ v₀ (k + 1) - inertialKMMid T τ θ v₀ k‖ ≤
      (2 * (1 + τBar) / Real.sqrt (QBar * (1 - τBar) * (1 - θBar)) * Metric.diam D) *
        QBar ^ ((k : ℝ) / 2) := by
  have hQ_pos : 0 < QBar := (inertialKM_QBar_pos hθBar hθ hQ_le).2
  have h1τ_pos : 0 < 1 - τBar := sub_pos.mpr hτBar.2
  have h1θ_pos : 0 < 1 - θBar := sub_pos.mpr hθBar.2
  have hsq : ‖inertialKMVec T τ θ v₀ (k + 1) - inertialKMMid T τ θ v₀ k‖ ^ 2 ≤
      QBar ^ (k - 1) * (4 * (1 + τBar) ^ 2 / ((1 - τBar) * (1 - θBar))) * ‖v₀ - p‖ ^ 2 := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · exact inertialKM_residual_norm_sq_le_at_one v₀ hθBar hτBar hθ hτ hτ_mono hT hp hq0 hQ_le
        hQBar hparam
    · exact inertialKM_residual_norm_sq_le v₀ hθBar hτBar hθ hτ hτ_mono hT hp hq0 hQ_le hQBar
        hparam hk2
  have hdiam : ‖v₀ - p‖ ≤ Metric.diam D := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hD hv₀ hpD
  have hdiam_sq : ‖v₀ - p‖ ^ 2 ≤ (Metric.diam D) ^ 2 := by
    rw [sq, sq]
    exact mul_le_mul hdiam hdiam (norm_nonneg _) Metric.diam_nonneg
  have hrhs_sq :
      ((2 * (1 + τBar) / Real.sqrt (QBar * (1 - τBar) * (1 - θBar)) * Metric.diam D) *
          QBar ^ ((k : ℝ) / 2)) ^ 2 =
        QBar ^ (k - 1) * (4 * (1 + τBar) ^ 2 / ((1 - τBar) * (1 - θBar))) *
          (Metric.diam D) ^ 2 := by
    have hpow_sq : (QBar ^ ((k : ℝ) / 2)) ^ 2 = QBar ^ k := by
      rw [← Real.rpow_natCast (QBar ^ ((k : ℝ) / 2)) 2, ← Real.rpow_mul hQ_pos.le]
      have hexp : (k : ℝ) / 2 * ((2 : ℕ) : ℝ) = (k : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
    have hpow_pred : QBar ^ k = QBar ^ (k - 1) * QBar := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      simp only [Nat.add_sub_cancel, pow_succ]
    have hden_pos : 0 < QBar * (1 - τBar) * (1 - θBar) := by positivity
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hden_pos.le, hpow_sq, hpow_pred]
    field_simp [hQ_pos.ne', h1τ_pos.ne', h1θ_pos.ne']
    ring
  have hcoef_nn : 0 ≤ QBar ^ (k - 1) * (4 * (1 + τBar) ^ 2 / ((1 - τBar) * (1 - θBar))) :=
    mul_nonneg (pow_nonneg hQ_pos.le _)
      (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_pos h1τ_pos h1θ_pos).le)
  have hrhs_nn : 0 ≤ (2 * (1 + τBar) / Real.sqrt (QBar * (1 - τBar) * (1 - θBar)) *
      Metric.diam D) * QBar ^ ((k : ℝ) / 2) := by
    have h1 : 0 ≤ 1 + τBar := by linarith [hτBar.1]
    exact mul_nonneg (mul_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _))
      Metric.diam_nonneg) (Real.rpow_nonneg hQ_pos.le _)
  have hsq_le : ‖inertialKMVec T τ θ v₀ (k + 1) - inertialKMMid T τ θ v₀ k‖ ^ 2 ≤
      ((2 * (1 + τBar) / Real.sqrt (QBar * (1 - τBar) * (1 - θBar)) * Metric.diam D) *
        QBar ^ ((k : ℝ) / 2)) ^ 2 := by
    rw [hrhs_sq]
    exact hsq.trans (mul_le_mul_of_nonneg_left hdiam_sq hcoef_nn)
  nlinarith [norm_nonneg (inertialKMVec T τ θ v₀ (k + 1) - inertialKMMid T τ θ v₀ k)]

/-- **Explicit stopping-time complexity bound**: under Cortild–Peypouquet's hypotheses with
$v_0, p \in D$ for a bounded set $D$, for every $\varepsilon > 0$,
$\mathbb{K}(\varepsilon) \le \max\bigl\{1,\, \lceil 2\log(C/\varepsilon) / \log(1/\bar{Q})
\rceil\bigr\}$ where $C = \frac{2(1+\bar{\tau})}{\sqrt{\bar{Q}(1-\bar{\tau})(1-\bar{\theta})}}
\mathrm{diam}(D)$. -/
theorem inertialKMStoppingTime_le_max_ceil
    {T : ℕ → H → H} {τ θ q : ℕ → ℝ} {v₀ p : H} {θBar τBar QBar : ℝ}
    (hθBar : θBar ∈ Set.Ioo (0 : ℝ) 1) (hτBar : τBar ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : ∀ k, θ k ∈ Set.Ioc (0 : ℝ) θBar) (hτ : ∀ k, τ k ∈ Set.Icc (0 : ℝ) τBar)
    (hτ_mono : Monotone τ) (hT : ∀ k, IsQuasiContractive (q k) (T k))
    (hp : ∀ k, p ∈ Function.fixedPoints (T k)) (hq0 : ∀ k, 0 ≤ q k)
    (hQ_le : ∀ k ≥ 1, 1 - θ k * (1 - q k ^ 2) ≤ QBar) (hQBar : QBar < 1)
    (hparam : ∀ k ≥ 1,
      (1 - θ k * (1 - q k ^ 2)) * τ k * (1 + τ k) + ((θ k)⁻¹ - 1) * τ k * (1 - τ k) -
        (1 - θ k * (1 - q k ^ 2)) * ((θ (k - 1))⁻¹ - 1) * (1 - τ (k - 1)) ≤ 0)
    {D : Set H} (hv₀ : v₀ ∈ D) (hpD : p ∈ D) (hD : Bornology.IsBounded D)
    {ε : ℝ} (hε : 0 < ε) :
    inertialKMStoppingTime T τ θ v₀ ε ≤
      max 1 (Nat.ceil (2 * Real.log ((2 * (1 + τBar) /
        Real.sqrt (QBar * (1 - τBar) * (1 - θBar)) * Metric.diam D) / ε) /
          Real.log (1 / QBar))) := by
  set C : ℝ := 2 * (1 + τBar) / Real.sqrt (QBar * (1 - τBar) * (1 - θBar)) * Metric.diam D
  set K : ℕ := max 1 (Nat.ceil (2 * Real.log (C / ε) / Real.log (1 / QBar)))
  have hQ_pos : 0 < QBar := (inertialKM_QBar_pos hθBar hθ hQ_le).2
  have hK1 : 1 ≤ K := le_max_left 1 _
  have hC_nn : 0 ≤ C := by
    have h1 : 0 ≤ 1 + τBar := by linarith [hτBar.1]
    exact mul_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _)) Metric.diam_nonneg
  have hrem_le : C * QBar ^ ((K : ℝ) / 2) ≤ ε := by
    rcases le_or_gt C ε with hC_le | hε_lt_C
    · have hrpow_le : QBar ^ ((K : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one hQ_pos.le hQBar.le (by positivity)
      calc C * QBar ^ ((K : ℝ) / 2) ≤ C * 1 := mul_le_mul_of_nonneg_left hrpow_le hC_nn
        _ = C := mul_one C
        _ ≤ ε := hC_le
    · have hC_pos : 0 < C := hε.trans hε_lt_C
      have hlogQ_pos : 0 < Real.log (1 / QBar) := Real.log_pos (one_lt_one_div hQ_pos hQBar)
      have hK_real : 2 * Real.log (C / ε) / Real.log (1 / QBar) ≤ (K : ℝ) := by
        have hceil := Nat.le_ceil (2 * Real.log (C / ε) / Real.log (1 / QBar))
        have hmax : (Nat.ceil (2 * Real.log (C / ε) / Real.log (1 / QBar)) : ℝ) ≤ (K : ℝ) := by
          exact_mod_cast le_max_right 1 _
        exact hceil.trans hmax
      have hmul_log : 2 * Real.log (C / ε) ≤ (K : ℝ) * Real.log (1 / QBar) :=
        (div_le_iff₀ hlogQ_pos).mp hK_real
      have hlog_step : Real.log (C * QBar ^ ((K : ℝ) / 2)) ≤ Real.log ε := by
        rw [Real.log_mul hC_pos.ne' (Real.rpow_pos_of_pos hQ_pos _).ne',
          Real.log_rpow hQ_pos]
        rw [Real.log_div hC_pos.ne' hε.ne', one_div, Real.log_inv] at hmul_log
        linarith
      have hprod_pos : 0 < C * QBar ^ ((K : ℝ) / 2) :=
        mul_pos hC_pos (Real.rpow_pos_of_pos hQ_pos _)
      rw [← Real.exp_log hprod_pos, ← Real.exp_log hε]
      exact Real.exp_le_exp.mpr hlog_step
  have hres_K := (inertialKM_residual_norm_le_of_bounded hθBar hτBar hθ hτ hτ_mono hT hp hq0
    hQ_le hQBar hparam hv₀ hpD hD hK1).trans hrem_le
  exact inertialKMStoppingTime_le_of_le hK1 hres_K

/-- Simplified ceiling bound on `inertialKMStoppingTime` when $\varepsilon < C$:
$\mathbb{K}(\varepsilon) \le \lceil 2\log(C/\varepsilon) / \log(1/\bar{Q}) \rceil$. -/
theorem inertialKMStoppingTime_le_ceil
    {T : ℕ → H → H} {τ θ q : ℕ → ℝ} {v₀ p : H} {θBar τBar QBar : ℝ}
    (hθBar : θBar ∈ Set.Ioo (0 : ℝ) 1) (hτBar : τBar ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : ∀ k, θ k ∈ Set.Ioc (0 : ℝ) θBar) (hτ : ∀ k, τ k ∈ Set.Icc (0 : ℝ) τBar)
    (hτ_mono : Monotone τ) (hT : ∀ k, IsQuasiContractive (q k) (T k))
    (hp : ∀ k, p ∈ Function.fixedPoints (T k)) (hq0 : ∀ k, 0 ≤ q k)
    (hQ_le : ∀ k ≥ 1, 1 - θ k * (1 - q k ^ 2) ≤ QBar) (hQBar : QBar < 1)
    (hparam : ∀ k ≥ 1,
      (1 - θ k * (1 - q k ^ 2)) * τ k * (1 + τ k) + ((θ k)⁻¹ - 1) * τ k * (1 - τ k) -
        (1 - θ k * (1 - q k ^ 2)) * ((θ (k - 1))⁻¹ - 1) * (1 - τ (k - 1)) ≤ 0)
    {D : Set H} (hv₀ : v₀ ∈ D) (hpD : p ∈ D) (hD : Bornology.IsBounded D)
    {ε : ℝ} (hε : 0 < ε)
    (hεC : ε < 2 * (1 + τBar) / Real.sqrt (QBar * (1 - τBar) * (1 - θBar)) * Metric.diam D) :
    inertialKMStoppingTime T τ θ v₀ ε ≤
      Nat.ceil (2 * Real.log ((2 * (1 + τBar) /
        Real.sqrt (QBar * (1 - τBar) * (1 - θBar)) * Metric.diam D) / ε) /
          Real.log (1 / QBar)) := by
  have hQ_pos : 0 < QBar := (inertialKM_QBar_pos hθBar hθ hQ_le).2
  have hlogQ_pos : 0 < Real.log (1 / QBar) := Real.log_pos (one_lt_one_div hQ_pos hQBar)
  have hlogC_pos : 0 < Real.log ((2 * (1 + τBar) /
      Real.sqrt (QBar * (1 - τBar) * (1 - θBar)) * Metric.diam D) / ε) :=
    Real.log_pos ((one_lt_div hε).mpr hεC)
  have hceil_pos : 1 ≤ Nat.ceil (2 * Real.log ((2 * (1 + τBar) /
      Real.sqrt (QBar * (1 - τBar) * (1 - θBar)) * Metric.diam D) / ε) / Real.log (1 / QBar)) :=
    Nat.ceil_pos.mpr (div_pos (mul_pos zero_lt_two hlogC_pos) hlogQ_pos)
  simpa only [max_eq_right hceil_pos] using
    inertialKMStoppingTime_le_max_ceil hθBar hτBar hθ hτ hτ_mono hT hp hq0 hQ_le hQBar hparam
      hv₀ hpD hD hε

end CortildPeypouquet

/-! ### Constant-Parameter Quadratic Characterization -/

section ConstantParameters

/-- Strict quadratic equivalence for constant parameters $(\theta, \tau, q)$ with $\theta > 0$:
the parameter inequality holds strictly if and only if
$-\tau^2(1 - 2\theta + \theta^2(1 - q^2)) + \tau(2 - (2 - q^2)\theta) -
(1 - (1 - q^2)\theta)(1 - \theta) < 0$. -/
theorem constParamIneq_iff {θ τ q : ℝ} (hθ : 0 < θ) :
    (1 - θ * (1 - q ^ 2)) * τ * (1 + τ) + (θ⁻¹ - 1) * τ * (1 - τ) -
        (1 - θ * (1 - q ^ 2)) * (θ⁻¹ - 1) * (1 - τ) < 0 ↔
      -(τ ^ 2 * (1 - 2 * θ + θ ^ 2 * (1 - q ^ 2))) + τ * (2 - (2 - q ^ 2) * θ) -
        (1 - (1 - q ^ 2) * θ) * (1 - θ) < 0 := by
  have hid :
      θ * ((1 - θ * (1 - q ^ 2)) * τ * (1 + τ) + (θ⁻¹ - 1) * τ * (1 - τ) -
          (1 - θ * (1 - q ^ 2)) * (θ⁻¹ - 1) * (1 - τ)) =
        -(τ ^ 2 * (1 - 2 * θ + θ ^ 2 * (1 - q ^ 2))) + τ * (2 - (2 - q ^ 2) * θ) -
          (1 - (1 - q ^ 2) * θ) * (1 - θ) := by
    field_simp [hθ.ne']
    ring
  rw [← hid]
  exact ⟨fun h ↦ mul_neg_of_pos_of_neg hθ h,
    fun h ↦ lt_of_not_ge fun hge ↦ (mul_nonneg hθ.le hge).not_gt h⟩

/-- Non-strict quadratic equivalence for constant parameters $(\theta, \tau, q)$ with $\theta > 0$.
-/
theorem constParamIneq_le_iff {θ τ q : ℝ} (hθ : 0 < θ) :
    (1 - θ * (1 - q ^ 2)) * τ * (1 + τ) + (θ⁻¹ - 1) * τ * (1 - τ) -
        (1 - θ * (1 - q ^ 2)) * (θ⁻¹ - 1) * (1 - τ) ≤ 0 ↔
      -(τ ^ 2 * (1 - 2 * θ + θ ^ 2 * (1 - q ^ 2))) + τ * (2 - (2 - q ^ 2) * θ) -
        (1 - (1 - q ^ 2) * θ) * (1 - θ) ≤ 0 := by
  have hid :
      θ * ((1 - θ * (1 - q ^ 2)) * τ * (1 + τ) + (θ⁻¹ - 1) * τ * (1 - τ) -
          (1 - θ * (1 - q ^ 2)) * (θ⁻¹ - 1) * (1 - τ)) =
        -(τ ^ 2 * (1 - 2 * θ + θ ^ 2 * (1 - q ^ 2))) + τ * (2 - (2 - q ^ 2) * θ) -
          (1 - (1 - q ^ 2) * θ) * (1 - θ) := by
    field_simp [hθ.ne']
    ring
  rw [← hid]
  exact ⟨fun h ↦ mul_nonpos_of_nonneg_of_nonpos hθ.le h,
    fun h ↦ nonpos_of_mul_nonpos_right h hθ⟩

/-- For any $(\theta, q) \in (0, 1) \times [0, 1)$, there exists $\bar{\tau} \in (0, 1)$ such that
$1 - \theta(1 - q^2) < 1$ and the constant-parameter inequality holds strictly for all
$\tau \in [0, \bar{\tau}]$. -/
theorem exists_constParam_admissible {θ q : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    ∃ τBar ∈ Set.Ioo (0 : ℝ) 1,
      1 - θ * (1 - q ^ 2) < 1 ∧
      ∀ τ ∈ Set.Icc (0 : ℝ) τBar,
        (1 - θ * (1 - q ^ 2)) * τ * (1 + τ) + (θ⁻¹ - 1) * τ * (1 - τ) -
          (1 - θ * (1 - q ^ 2)) * (θ⁻¹ - 1) * (1 - τ) < 0 := by
  set a : ℝ := 1 - 2 * θ + θ ^ 2 * (1 - q ^ 2)
  set b : ℝ := 2 - (2 - q ^ 2) * θ
  set c : ℝ := (1 - (1 - q ^ 2) * θ) * (1 - θ)
  have hq2_lt : q ^ 2 < 1 := by
    nlinarith [hq.1, hq.2]
  have hQ_lt : 1 - θ * (1 - q ^ 2) < 1 := by
    nlinarith [hθ.1, hq2_lt]
  have hc_pos : 0 < c := by
    have h1 : 0 < 1 - (1 - q ^ 2) * θ := by nlinarith [hθ.1, hθ.2, sq_nonneg q]
    have h2 : 0 < 1 - θ := sub_pos.mpr hθ.2
    exact mul_pos h1 h2
  set M : ℝ := |a| + |b| + 1
  have hM_pos : 0 < M := by positivity
  set τBar : ℝ := min (1 / 2) (c / (2 * M))
  have hτBar_pos : 0 < τBar := lt_min (by norm_num) (div_pos hc_pos (by positivity))
  have hτBar_lt : τBar < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨τBar, ⟨hτBar_pos, hτBar_lt⟩, hQ_lt, fun τ hτ ↦ ?_⟩
  rw [constParamIneq_iff hθ.1]
  have hτ_le_half : τ ≤ 1 / 2 := hτ.2.trans (min_le_left _ _)
  have hτ_le_bound : τ ≤ c / (2 * M) := hτ.2.trans (min_le_right _ _)
  have hτ_sq : τ ^ 2 ≤ τ := by nlinarith [hτ.1]
  have ha_le : -(τ ^ 2 * a) ≤ |a| * τ := by
    have h1 : -(τ ^ 2 * a) ≤ τ ^ 2 * |a| := by nlinarith [neg_abs_le a, sq_nonneg τ]
    have h2 : τ ^ 2 * |a| ≤ τ * |a| := mul_le_mul_of_nonneg_right hτ_sq (abs_nonneg a)
    linarith
  have hb_le : τ * b ≤ |b| * τ :=
    mul_le_mul_of_nonneg_left (le_abs_self b) hτ.1 |>.trans_eq (mul_comm _ _)
  have hM_τ : (|a| + |b|) * τ ≤ M * (c / (2 * M)) := by
    have h1 : (|a| + |b|) * τ ≤ M * τ := mul_le_mul_of_nonneg_right (by linarith) hτ.1
    exact h1.trans (mul_le_mul_of_nonneg_left hτ_le_bound hM_pos.le)
  have hMc : M * (c / (2 * M)) = c / 2 := by
    field_simp [hM_pos.ne']
  linarith

end ConstantParameters

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness**: concrete 1D realization of all hypotheses of the
Cortild–Peypouquet linear-rate theorem simultaneously ($H = \mathbb{R}$, $T_k(x) = \frac{1}{2} x$,
$\theta_k \equiv \frac{1}{2}$, $q_k \equiv \frac{1}{2}$, $\tau_k \equiv \frac{1}{8}$,
$\bar{Q} = \frac{5}{8}$, $p = 0$, $v_0 = 1$), yielding both the rate bound and convergence to $0$.
-/
private theorem exists_inertialKM_theorem_witness :
    let T : ℕ → ℝ → ℝ := fun _ x ↦ (1 / 2 : ℝ) * x
    let τ : ℕ → ℝ := fun _ ↦ (1 / 8 : ℝ)
    let θ : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let q : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let θBar : ℝ := 1 / 2
    let τBar : ℝ := 1 / 8
    let QBar : ℝ := 5 / 8
    θBar ∈ Set.Ioo (0 : ℝ) 1 ∧
      τBar ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ k, θ k ∈ Set.Ioc (0 : ℝ) θBar) ∧
      (∀ k, τ k ∈ Set.Icc (0 : ℝ) τBar) ∧
      Monotone τ ∧
      (∀ k, IsQuasiContractive (q k) (T k)) ∧
      (∀ k, (0 : ℝ) ∈ Function.fixedPoints (T k)) ∧
      (∀ k, 0 ≤ q k) ∧
      (∀ k ≥ 1, 1 - θ k * (1 - q k ^ 2) ≤ QBar) ∧
      QBar < 1 ∧
      (∀ k ≥ 1, (1 - θ k * (1 - q k ^ 2)) * τ k * (1 + τ k) +
          ((θ k)⁻¹ - 1) * τ k * (1 - τ k) -
          (1 - θ k * (1 - q k ^ 2)) * ((θ (k - 1))⁻¹ - 1) * (1 - τ (k - 1)) ≤ 0) ∧
      (∀ k ≥ 1, ‖inertialKMVec T τ θ (1 : ℝ) k - 0‖ ^ 2 ≤
        QBar ^ k / ((1 - τBar) * (1 - θBar)) * ‖(1 : ℝ) - 0‖ ^ 2) ∧
      Tendsto (inertialKMVec T τ θ (1 : ℝ)) atTop (𝓝 0) := by
  intro T τ θ q θBar τBar QBar
  have hθBar : θBar ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hτBar : τBar ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hθ : ∀ k, θ k ∈ Set.Ioc (0 : ℝ) θBar := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hτ : ∀ k, τ k ∈ Set.Icc (0 : ℝ) τBar := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hτ_mono : Monotone τ := monotone_const
  have hT : ∀ k, IsQuasiContractive (q k) (T k) := by
    intro _ x p hp
    have hp0 : p = 0 := by
      have heq : (1 / 2 : ℝ) * p = p := Function.mem_fixedPoints_iff.mp hp
      linarith
    subst hp0
    simp only [T, q, sub_zero, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      le_rfl]
  have hp : ∀ k, (0 : ℝ) ∈ Function.fixedPoints (T k) := by
    intro _
    simp [T, Function.IsFixedPt]
  have hq0 : ∀ _ : ℕ, 0 ≤ (1 / 2 : ℝ) := fun _ ↦ by norm_num
  have hQ_le : ∀ k ≥ 1, 1 - θ k * (1 - q k ^ 2) ≤ QBar := fun _ _ ↦ by
    dsimp only [θ, q, QBar]
    norm_num
  have hQBar : QBar < 1 := by norm_num
  have hparam : ∀ k ≥ 1,
      (1 - θ k * (1 - q k ^ 2)) * τ k * (1 + τ k) + ((θ k)⁻¹ - 1) * τ k * (1 - τ k) -
        (1 - θ k * (1 - q k ^ 2)) * ((θ (k - 1))⁻¹ - 1) * (1 - τ (k - 1)) ≤ 0 := by
    intro _ _
    dsimp only [θ, q, τ]
    norm_num
  exact ⟨hθBar, hτBar, hθ, hτ, hτ_mono, hT, hp, hq0, hQ_le, hQBar, hparam,
    fun _ hk ↦ inertialKMVec_norm_sub_sq_le (1 : ℝ) hθBar hτBar hθ hτ hτ_mono hT hp hq0 hQ_le
      hQBar hparam hk,
    tendsto_inertialKMVec_nhds (1 : ℝ) hθBar hτBar hθ hτ hτ_mono hT hp hq0 hQ_le hQBar hparam⟩

/-- **Sharpness witness refuting the upper-bound `θBar` stopping formula**: on $H = \mathbb{R}$
with $T_k(x) = \frac{1}{2} x$ ($q_k = \bar{q} = \frac{1}{2}$, fixed point $p = 0$),
$\theta_k \equiv \frac{1}{100} < \frac{1}{2} = \bar{\theta}$, $\tau_k \equiv 0$, $v_0 = 1$, and
$\varepsilon = \frac{1}{200}$, stopping occurs at $K = 1$ with exact error $\|v_2 - 0\| =
\frac{199}{200}$. While the lower-bound stopping formula with $\underline{\theta} = \frac{1}{100}$
holds with equality, substituting the upper bound $\bar{\theta} = \frac{1}{2}$ gives
$\frac{\varepsilon}{\bar{\theta}}(1 - \bar{\theta} + \frac{\bar{q}}{1 - \bar{q}}) =
\frac{3}{200} < \|v_2 - 0\|$. -/
private theorem exists_inertialKM_stopping_sharpness_thetaBar :
    let T : ℕ → ℝ → ℝ := fun _ x ↦ (1 / 2 : ℝ) * x
    let τ : ℕ → ℝ := fun _ ↦ 0
    let θ : ℕ → ℝ := fun _ ↦ (1 / 100 : ℝ)
    let θMin : ℝ := 1 / 100
    let θBar : ℝ := 1 / 2
    let qBar : ℝ := 1 / 2
    let ε : ℝ := 1 / 200
    θMin < θBar ∧
      inertialKMStoppingTime T τ θ (1 : ℝ) ε = 1 ∧
      ‖inertialKMVec T τ θ (1 : ℝ) (inertialKMStoppingTime T τ θ (1 : ℝ) ε + 1) - 0‖ =
        (ε / θMin) * (1 - θMin + qBar / (1 - qBar)) ∧
      (ε / θBar) * (1 - θBar + qBar / (1 - qBar)) <
        ‖inertialKMVec T τ θ (1 : ℝ) (inertialKMStoppingTime T τ θ (1 : ℝ) ε + 1) - 0‖ := by
  intro T τ θ θMin θBar qBar ε
  have hz1 : inertialKMMid T τ θ (1 : ℝ) 1 = 1 := inertialKMMid_one T τ θ (1 : ℝ)
  have hv2 : inertialKMVec T τ θ (1 : ℝ) 2 = 199 / 200 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, inertialKMVec_succ T τ θ (1 : ℝ) le_rfl, hz1]
    dsimp only [T, θ]
    norm_num
  have hres1 : ‖inertialKMVec T τ θ (1 : ℝ) (1 + 1) - inertialKMMid T τ θ (1 : ℝ) 1‖ ≤ ε := by
    rw [show (1 + 1 : ℕ) = 2 by rfl, hv2, hz1]
    norm_num [ε]
  have hK : inertialKMStoppingTime T τ θ (1 : ℝ) ε = 1 := by
    apply le_antisymm
    · exact inertialKMStoppingTime_le_of_le le_rfl hres1
    · exact Nat.succ_le_of_lt (inertialKMStoppingTime_pos_of_nonempty ⟨1, le_rfl, hres1⟩)
  refine ⟨by norm_num, hK, ?_, ?_⟩
  · rw [hK, show (1 + 1 : ℕ) = 2 by rfl, hv2]
    norm_num [ε, θMin, qBar]
  · rw [hK, show (1 + 1 : ℕ) = 2 by rfl, hv2]
    norm_num [ε, θBar, qBar]

end Witnesses

end PaperLib.MonotoneOperator
