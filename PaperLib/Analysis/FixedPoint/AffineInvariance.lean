module

public import PaperLib.Analysis.FixedPoint.TailConvergence

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Affine Translation Invariance and Linear Operator Residual Reformulation

This module develops two structural pillars of Anderson acceleration:

1. **Translation / shift invariance**: shifting the domain of a fixed-point problem
   $u = f(u) + u$ by $b \in E$ to $v = f(v - b) + v$ leaves fixed-point residuals invariant
   (`andersonResidual q₂ (x + b) = andersonResidual q₁ x`), shifts affine Anderson steps
   (`andersonStep`) by $+b$ for every unit-sum weight, transports both unconstrained
   (`IsAndersonTrajectory`) and simplex-constrained (`IsSimplexAndersonTrajectory`) trajectories
   for arbitrary bilinear forms $B$ and damping sequences $\beta$, and preserves deterministic
   `andersonMinimizer` / `simplexAndersonMinimizer` trajectories up to $+b$.
2. **Linear operator residual reformulation and contraction**:
   for an affine-linear operator $q(x) = T(x) + a$ on a real inner-product space $H$ with
   $T : H \to_L H$, an undamped ($\beta \equiv 1$) depth-$m$ Anderson trajectory satisfies
   $r_{k+1} = T(y_{k+1})$ where $y_{k+1} = \sum_j \alpha_{k,j} r_{k-j}$, orthogonality
   $\langle y_{k+1}, r_k - r_{k-i-1} \rangle = 0$ and $\langle y_{k+1}, r_k - y_{k+1} \rangle = 0$,
   Pythagoras $\|y_{k+1}\|^2 + \|r_k - y_{k+1}\|^2 = \|r_k\|^2$, residual monotonicity
   $\|r_{k+1}\| \le \|T\| \|y_{k+1}\| \le \|T\| \|r_k\|$, trajectory uniqueness independent of
   weight tie-breaking whenever $T - \mathrm{id}$ is injective, and geometric convergence
   $r_k \to 0$, $x_k \to x^*$, $\limsup_k \|x_k - x^*\|^{1/k} \le \|T\|$ when $\|T\| < 1$.

## Main declarations

- `andersonResidual_add_eq_of_shift`, `andersonResidual_add_sub_add`,
  `andersonStep_add_of_shift`, `andersonStep_add_sub_add`, `IsAndersonTrajectory.comp_shift`,
  `IsSimplexAndersonTrajectory.comp_shift`, `IsAndersonTrajectory.eq_add_of_andersonMinimizer`
- `IsAndersonMinimizer.affineComb_eq`, `andersonResidual_succ_eq_apply_affineComb`,
  `inner_affineComb_andersonResidual_sub_eq_zero`, `inner_affineComb_sub_affineComb_eq_zero`,
  `norm_affineComb_sq_add_norm_sub_sq`, `norm_andersonResidual_succ_le_opNorm_mul_affineComb`,
  `IsAndersonTrajectory.eq_of_injective_sub_id`,
  `IsAndersonTrajectory.eq_add_of_injective_sub_id`,
  `IsAndersonTrajectory.tendsto_fixedPt_of_opNorm_lt_one`,
  `IsAndersonTrajectory.limsup_root_rate_le_of_opNorm_lt_one`,
  `existsUnique_fixedPt_linear_of_opNorm_lt_one`
-/

public section

section TranslationShiftInvariance

section ResidualShift

variable {E : Type*} [AddCommGroup E]

/-- Residual shift invariance: if $q_2(x + b) = q_1(x) + b$, then the fixed-point residual of
$q_2$ at $x + b$ equals the fixed-point residual of $q_1$ at $x$. -/
lemma andersonResidual_add_eq_of_shift {q₁ q₂ : E → E} {b x : E}
    (hq : q₂ (x + b) = q₁ x + b) :
    andersonResidual q₂ (x + b) = andersonResidual q₁ x := by
  rw [andersonResidual_apply, andersonResidual_apply, hq]
  abel

/-- Shift evaluation identity: for $q_1(y) = f(y) + y$ and $q_2(y) = f(y - b) + y$, one has
$q_2(x + b) = q_1(x) + b$. -/
lemma add_sub_add_apply_eq (f : E → E) (b x : E) :
    (fun y ↦ f (y - b) + y) (x + b) = (fun y ↦ f y + y) x + b := by
  simp only [add_sub_cancel_right]
  abel

/-- Residual invariance under domain translation for $q_1(y) = f(y) + y$ and
$q_2(y) = f(y - b) + y$. -/
lemma andersonResidual_add_sub_add (f : E → E) (b x : E) :
    andersonResidual (fun y ↦ f (y - b) + y) (x + b) =
      andersonResidual (fun y ↦ f y + y) x :=
  andersonResidual_add_eq_of_shift (add_sub_add_apply_eq f b x)

end ResidualShift

section StepAndTrajectoryShift

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Shifting every vector in an $(m + 1)$-tuple by a constant $b$ shifts any unit-sum `affineComb`
by $b$. -/
lemma affineComb_add_const {m : ℕ} (v : Fin (m + 1) → E) (b : E)
    {α : Fin (m + 1) → ℝ} (hα : IsAffineWeight α) :
    affineComb (fun j ↦ v j + b) α = affineComb v α + b := by
  simp only [affineComb_def, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
    isAffineWeight_iff.mp hα, one_smul]

/-- Shift equivariance of `andersonStep`: if $\alpha$ is a unit-sum affine weight and
$q_2(x + b) = q_1(x) + b$ everywhere, then translating the history window by $+b$ translates
`andersonStep` by $+b$ for any damping $\beta \in \mathbb{R}$. -/
theorem andersonStep_add_of_shift {q₁ q₂ : E → E} {b : E}
    (hq : ∀ x, q₂ (x + b) = q₁ x + b) {m : ℕ} (v : Fin (m + 1) → E)
    {α : Fin (m + 1) → ℝ} (hα : IsAffineWeight α) (β : ℝ) :
    andersonStep q₂ (fun j ↦ v j + b) α β = andersonStep q₁ v α β + b := by
  have hres : (fun j ↦ andersonResidual q₂ (v j + b)) = fun j ↦ andersonResidual q₁ (v j) :=
    funext fun j ↦ andersonResidual_add_eq_of_shift (hq (v j))
  rw [andersonStep_eq_add_smul_residual, andersonStep_eq_add_smul_residual,
    affineComb_add_const v b hα, hres]
  abel

/-- Shift equivariance of `andersonStep` for $q_1(y) = f(y) + y$ and $q_2(y) = f(y - b) + y$. -/
theorem andersonStep_add_sub_add (f : E → E) (b : E) {m : ℕ} (v : Fin (m + 1) → E)
    {α : Fin (m + 1) → ℝ} (hα : IsAffineWeight α) (β : ℝ) :
    andersonStep (fun y ↦ f (y - b) + y) (fun j ↦ v j + b) α β =
      andersonStep (fun y ↦ f y + y) v α β + b :=
  andersonStep_add_of_shift (add_sub_add_apply_eq f b) v hα β

/-- Trajectory transport for `IsAndersonTrajectory` under a general shift relation
$q_2(x + b) = q_1(x) + b$ (for any bilinear form $B$ and damping sequence $\beta$). -/
theorem IsAndersonTrajectory.comp_shift_of_eq {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {q₁ q₂ : E → E}
    {m : ℕ} {β : ℕ → ℝ} {u : ℕ → E} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (h : IsAndersonTrajectory B q₁ m β u α) {b : E} (hq : ∀ x, q₂ (x + b) = q₁ x + b) :
    IsAndersonTrajectory B q₂ m β (fun k ↦ u k + b) α := by
  obtain ⟨hu1, hstep⟩ := isAndersonTrajectory_iff.mp h
  refine isAndersonTrajectory_iff.mpr ⟨?_, fun k hk ↦ ?_⟩
  · rw [hq (u 0), hu1]
  · obtain ⟨hmin, hu_next⟩ := hstep k hk
    have hwin_res :
        (fun j ↦ andersonResidual q₂ (andersonWindow (fun n ↦ u n + b) m k j)) =
          fun j ↦ andersonResidual q₁ (andersonWindow u m k j) :=
      funext fun j ↦ andersonResidual_add_eq_of_shift (hq (u (k - j.1)))
    refine ⟨?_, ?_⟩
    · simpa only [hwin_res] using hmin
    · have hwin : andersonWindow (fun n ↦ u n + b) m k = fun j ↦ andersonWindow u m k j + b :=
        funext fun j ↦ rfl
      rw [hwin, andersonStep_add_of_shift hq _ hmin.isAffineWeight (β k), hu_next]

/-- Trajectory transport for `IsAndersonTrajectory` from $q_1(x) = f(x) + x$ to
$q_2(x) = f(x - b) + x$. -/
theorem IsAndersonTrajectory.comp_shift {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {f : E → E} {m : ℕ}
    {β : ℕ → ℝ} {u : ℕ → E} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (h : IsAndersonTrajectory B (fun x ↦ f x + x) m β u α) (b : E) :
    IsAndersonTrajectory B (fun x ↦ f (x - b) + x) m β (fun k ↦ u k + b) α :=
  h.comp_shift_of_eq (add_sub_add_apply_eq f b)

/-- Trajectory transport for `IsSimplexAndersonTrajectory` under a general shift relation
$q_2(x + b) = q_1(x) + b$ (for any bilinear form $B$ and damping sequence $\beta$). -/
theorem IsSimplexAndersonTrajectory.comp_shift_of_eq {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {q₁ q₂ : E → E}
    {m : ℕ} {β : ℕ → ℝ} {u : ℕ → E} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (h : IsSimplexAndersonTrajectory B q₁ m β u α) {b : E} (hq : ∀ x, q₂ (x + b) = q₁ x + b) :
    IsSimplexAndersonTrajectory B q₂ m β (fun k ↦ u k + b) α := by
  obtain ⟨hu1, hstep⟩ := isSimplexAndersonTrajectory_iff.mp h
  refine isSimplexAndersonTrajectory_iff.mpr ⟨?_, fun k hk ↦ ?_⟩
  · rw [hq (u 0), hu1]
  · obtain ⟨hmin, hu_next⟩ := hstep k hk
    have hwin_res :
        (fun j ↦ andersonResidual q₂ (andersonWindow (fun n ↦ u n + b) m k j)) =
          fun j ↦ andersonResidual q₁ (andersonWindow u m k j) :=
      funext fun j ↦ andersonResidual_add_eq_of_shift (hq (u (k - j.1)))
    refine ⟨?_, ?_⟩
    · simpa only [hwin_res] using hmin
    · have hwin : andersonWindow (fun n ↦ u n + b) m k = fun j ↦ andersonWindow u m k j + b :=
        funext fun j ↦ rfl
      rw [hwin, andersonStep_add_of_shift hq _ hmin.isAffineWeight (β k), hu_next]

/-- Trajectory transport for `IsSimplexAndersonTrajectory` from $q_1(x) = f(x) + x$ to
$q_2(x) = f(x - b) + x$. -/
theorem IsSimplexAndersonTrajectory.comp_shift {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {f : E → E} {m : ℕ}
    {β : ℕ → ℝ} {u : ℕ → E} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (h : IsSimplexAndersonTrajectory B (fun x ↦ f x + x) m β u α) (b : E) :
    IsSimplexAndersonTrajectory B (fun x ↦ f (x - b) + x) m β (fun k ↦ u k + b) α :=
  h.comp_shift_of_eq (add_sub_add_apply_eq f b)

/-- Deterministic tie-breaking shift uniqueness for `andersonMinimizer`: if $u_1$ and $u_2$ are
`IsAndersonTrajectory` sequences for $q_1$ and $q_2$ with $q_2(x + b) = q_1(x) + b$, both select
weights via the canonical deterministic `andersonMinimizer hB`, and $u_2(0) = u_1(0) + b$, then
$u_2(k) = u_1(k) + b$ for all $k \in \mathbb{N}$. -/
theorem IsAndersonTrajectory.eq_add_of_andersonMinimizer {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {q₁ q₂ : E → E} {m : ℕ} {β : ℕ → ℝ}
    {u₁ u₂ : ℕ → E} {α₁ α₂ : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (h₁ : IsAndersonTrajectory B q₁ m β u₁ α₁)
    (h₂ : IsAndersonTrajectory B q₂ m β u₂ α₂)
    {b : E} (hq : ∀ x, q₂ (x + b) = q₁ x + b)
    (hα₁ : ∀ k, 1 ≤ k →
      α₁ k = andersonMinimizer hB (fun j ↦ andersonResidual q₁ (andersonWindow u₁ m k j)))
    (hα₂ : ∀ k, 1 ≤ k →
      α₂ k = andersonMinimizer hB (fun j ↦ andersonResidual q₂ (andersonWindow u₂ m k j)))
    (h0 : u₂ 0 = u₁ 0 + b) :
    ∀ k : ℕ, u₂ k = u₁ k + b := by
  obtain ⟨hu₁_1, hstep₁⟩ := isAndersonTrajectory_iff.mp h₁
  obtain ⟨hu₂_1, hstep₂⟩ := isAndersonTrajectory_iff.mp h₂
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | n
    · exact h0
    · rw [hu₂_1, h0, hq (u₁ 0), hu₁_1]
    · set k := n + 1
      have hk : 1 ≤ k := Nat.succ_pos n
      obtain ⟨hmin₁, hu₁_next⟩ := hstep₁ k hk
      obtain ⟨_, hu₂_next⟩ := hstep₂ k hk
      have hwin_eq : ∀ j : Fin (min k m + 1),
          andersonWindow u₂ m k j = andersonWindow u₁ m k j + b := fun j ↦ by
        simp only [andersonWindow_apply]
        exact ih (k - j.1) (Nat.lt_succ_of_le (Nat.sub_le k j.1))
      have hres_eq :
          (fun j ↦ andersonResidual q₂ (andersonWindow u₂ m k j)) =
            fun j ↦ andersonResidual q₁ (andersonWindow u₁ m k j) :=
        funext fun j ↦ by
          rw [hwin_eq j]
          exact andersonResidual_add_eq_of_shift (hq _)
      have hα_eq : α₂ k = α₁ k := by
        rw [hα₂ k hk, hα₁ k hk, hres_eq]
      have hwin_fn : andersonWindow u₂ m k = fun j ↦ andersonWindow u₁ m k j + b :=
        funext hwin_eq
      rw [hu₂_next, hwin_fn, hα_eq, andersonStep_add_of_shift hq _ hmin₁.isAffineWeight (β k),
        hu₁_next]

/-- Specialization of `IsAndersonTrajectory.eq_add_of_andersonMinimizer` to $q_1(x) = f(x) + x$
and $q_2(x) = f(x - b) + x$. -/
theorem IsAndersonTrajectory.eq_add_of_andersonMinimizer_shift {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {f : E → E} {b : E} {m : ℕ} {β : ℕ → ℝ}
    {u₁ u₂ : ℕ → E} {α₁ α₂ : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (h₁ : IsAndersonTrajectory B (fun x ↦ f x + x) m β u₁ α₁)
    (h₂ : IsAndersonTrajectory B (fun x ↦ f (x - b) + x) m β u₂ α₂)
    (hα₁ : ∀ k, 1 ≤ k →
      α₁ k = andersonMinimizer hB
        (fun j ↦ andersonResidual (fun x ↦ f x + x) (andersonWindow u₁ m k j)))
    (hα₂ : ∀ k, 1 ≤ k →
      α₂ k = andersonMinimizer hB
        (fun j ↦ andersonResidual (fun x ↦ f (x - b) + x) (andersonWindow u₂ m k j)))
    (h0 : u₂ 0 = u₁ 0 + b) :
    ∀ k : ℕ, u₂ k = u₁ k + b :=
  h₁.eq_add_of_andersonMinimizer hB h₂ (add_sub_add_apply_eq f b) hα₁ hα₂ h0

/-- Deterministic tie-breaking shift uniqueness for `simplexAndersonMinimizer` (EDIIS). -/
theorem IsSimplexAndersonTrajectory.eq_add_of_simplexAndersonMinimizer {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {q₁ q₂ : E → E} {m : ℕ} {β : ℕ → ℝ}
    {u₁ u₂ : ℕ → E} {α₁ α₂ : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (h₁ : IsSimplexAndersonTrajectory B q₁ m β u₁ α₁)
    (h₂ : IsSimplexAndersonTrajectory B q₂ m β u₂ α₂)
    {b : E} (hq : ∀ x, q₂ (x + b) = q₁ x + b)
    (hα₁ : ∀ k, 1 ≤ k →
      α₁ k = simplexAndersonMinimizer hB (fun j ↦ andersonResidual q₁ (andersonWindow u₁ m k j)))
    (hα₂ : ∀ k, 1 ≤ k →
      α₂ k = simplexAndersonMinimizer hB (fun j ↦ andersonResidual q₂ (andersonWindow u₂ m k j)))
    (h0 : u₂ 0 = u₁ 0 + b) :
    ∀ k : ℕ, u₂ k = u₁ k + b := by
  obtain ⟨hu₁_1, hstep₁⟩ := isSimplexAndersonTrajectory_iff.mp h₁
  obtain ⟨hu₂_1, hstep₂⟩ := isSimplexAndersonTrajectory_iff.mp h₂
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | n
    · exact h0
    · rw [hu₂_1, h0, hq (u₁ 0), hu₁_1]
    · set k := n + 1
      have hk : 1 ≤ k := Nat.succ_pos n
      obtain ⟨hmin₁, hu₁_next⟩ := hstep₁ k hk
      obtain ⟨_, hu₂_next⟩ := hstep₂ k hk
      have hwin_eq : ∀ j : Fin (min k m + 1),
          andersonWindow u₂ m k j = andersonWindow u₁ m k j + b := fun j ↦ by
        simp only [andersonWindow_apply]
        exact ih (k - j.1) (Nat.lt_succ_of_le (Nat.sub_le k j.1))
      have hres_eq :
          (fun j ↦ andersonResidual q₂ (andersonWindow u₂ m k j)) =
            fun j ↦ andersonResidual q₁ (andersonWindow u₁ m k j) :=
        funext fun j ↦ by
          rw [hwin_eq j]
          exact andersonResidual_add_eq_of_shift (hq _)
      have hα_eq : α₂ k = α₁ k := by
        rw [hα₂ k hk, hα₁ k hk, hres_eq]
      have hwin_fn : andersonWindow u₂ m k = fun j ↦ andersonWindow u₁ m k j + b :=
        funext hwin_eq
      rw [hu₂_next, hwin_fn, hα_eq, andersonStep_add_of_shift hq _ hmin₁.isAffineWeight (β k),
        hu₁_next]

/-- Specialization of `IsSimplexAndersonTrajectory.eq_add_of_simplexAndersonMinimizer` to
$q_1(x) = f(x) + x$ and $q_2(x) = f(x - b) + x$. -/
theorem IsSimplexAndersonTrajectory.eq_add_of_simplexAndersonMinimizer_shift
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) {f : E → E} {b : E} {m : ℕ}
    {β : ℕ → ℝ} {u₁ u₂ : ℕ → E} {α₁ α₂ : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (h₁ : IsSimplexAndersonTrajectory B (fun x ↦ f x + x) m β u₁ α₁)
    (h₂ : IsSimplexAndersonTrajectory B (fun x ↦ f (x - b) + x) m β u₂ α₂)
    (hα₁ : ∀ k, 1 ≤ k →
      α₁ k = simplexAndersonMinimizer hB
        (fun j ↦ andersonResidual (fun x ↦ f x + x) (andersonWindow u₁ m k j)))
    (hα₂ : ∀ k, 1 ≤ k →
      α₂ k = simplexAndersonMinimizer hB
        (fun j ↦ andersonResidual (fun x ↦ f (x - b) + x) (andersonWindow u₂ m k j)))
    (h0 : u₂ 0 = u₁ 0 + b) :
    ∀ k : ℕ, u₂ k = u₁ k + b :=
  h₁.eq_add_of_simplexAndersonMinimizer hB h₂ (add_sub_add_apply_eq f b) hα₁ hα₂ h0

end StepAndTrajectoryShift

end TranslationShiftInvariance

section LinearOperatorReformulation

section AlgebraicLinearReformulation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Uniqueness of the optimal affine residual combination `affineComb w α` for any
`IsAndersonMinimizer` under an inner-product form $B$, even when the minimizer weights $\alpha$
themselves are not unique due to linear dependence of residual differences. -/
theorem IsAndersonMinimizer.affineComb_eq {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {m : ℕ} {w : Fin (m + 1) → E} {α₁ α₂ : Fin (m + 1) → ℝ}
    (hα₁ : IsAndersonMinimizer B w α₁) (hα₂ : IsAndersonMinimizer B w α₂) :
    affineComb w α₁ = affineComb w α₂ := by
  obtain ⟨hw₁, horth₁⟩ := (isAndersonMinimizer_iff_forall_apply_sub_eq_zero hB).mp hα₁
  obtain ⟨hw₂, horth₂⟩ := (isAndersonMinimizer_iff_forall_apply_sub_eq_zero hB).mp hα₂
  set v₁ := affineComb w α₁
  set v₂ := affineComb w α₂
  have hdiff : v₁ - v₂ = ∑ i : Fin m, (α₂ i.succ - α₁ i.succ) • (w 0 - w i.succ) := by
    dsimp only [v₁, v₂]
    rw [affineComb_eq_sub_sum_sub w hw₁, affineComb_eq_sub_sum_sub w hw₂]
    simp only [sub_smul, Finset.sum_sub_distrib]
    abel
  have hself : B (v₁ - v₂) (v₁ - v₂) = 0 := by
    rw [congrArg (B (v₁ - v₂)) hdiff, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, map_sub B v₁ v₂, LinearMap.sub_apply, horth₁ i, horth₂ i,
      sub_zero, mul_zero]
  exact sub_eq_zero.mp (hB.apply_self_eq_zero_iff.mp hself)

/-- Uniqueness of the optimal simplex affine residual combination `affineComb w α` for any
`IsSimplexAndersonMinimizer` under an inner-product form $B$. -/
theorem IsSimplexAndersonMinimizer.affineComb_eq {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {m : ℕ} {w : Fin (m + 1) → E} {α₁ α₂ : Fin (m + 1) → ℝ}
    (hα₁ : IsSimplexAndersonMinimizer B w α₁) (hα₂ : IsSimplexAndersonMinimizer B w α₂) :
    affineComb w α₁ = affineComb w α₂ := by
  obtain ⟨hp₁, hvi₁⟩ := (isSimplexAndersonMinimizer_iff_forall_apply_sub_nonneg hB).mp hα₁
  obtain ⟨hp₂, hvi₂⟩ := (isSimplexAndersonMinimizer_iff_forall_apply_sub_nonneg hB).mp hα₂
  set v₁ := affineComb w α₁
  set v₂ := affineComb w α₂
  have hself_nonpos : B (v₁ - v₂) (v₁ - v₂) ≤ 0 := by
    have hcalc : B (v₁ - v₂) (v₁ - v₂) = -B v₁ (v₂ - v₁) - B v₂ (v₁ - v₂) := by
      simp only [map_sub, LinearMap.sub_apply]; ring
    linarith [hvi₁ α₂ hp₂, hvi₂ α₁ hp₁]
  exact sub_eq_zero.mp <| hB.apply_self_eq_zero_iff.mp
    (le_antisymm hself_nonpos (hB.apply_self_nonneg _))

/-- Algebraic linear-operator residual identity for an undamped affine step: if $q(x) = T(x) + a$
for a linear map $T : E \to_{\mathbb{R}} E$ and $\alpha$ is a unit-sum affine weight, then
$w(\mathcal{A}(q, v, \alpha, 1)) = T(\sum_j \alpha_j w(v_j))$. -/
theorem andersonResidual_andersonStep_one_linear (T : E →ₗ[ℝ] E) (a : E) {m : ℕ}
    (v : Fin (m + 1) → E) {α : Fin (m + 1) → ℝ} (hα : IsAffineWeight α) :
    andersonResidual (fun x ↦ T x + a) (andersonStep (fun x ↦ T x + a) v α 1) =
      T (affineComb (fun j ↦ andersonResidual (fun x ↦ T x + a) (v j)) α) := by
  set q : E → E := fun x ↦ T x + a
  set z : E := affineComb v α
  set y : E := affineComb (fun j ↦ andersonResidual q (v j)) α
  have hu_add : andersonStep q v α 1 = z + y := by
    rw [andersonStep_eq_add_smul_residual, one_smul]
  have hu_lin : andersonStep q v α 1 = T z + a := by
    rw [andersonStep_one]
    simp only [q, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
      isAffineWeight_iff.mp hα, one_smul]
    congr 1
    symm
    dsimp only [z]
    rw [affineComb_def, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]
  rw [andersonResidual_apply]
  calc
    T (andersonStep q v α 1) + a - andersonStep q v α 1
        = T (z + y) + a - (T z + a) := by
          nth_rw 1 [hu_add]
          rw [hu_lin]
    _ = T y := by rw [map_add]; abel

/-- Fixed-point linear residual identity: if $T(x^*) + a = x^*$, then for every $x \in E$ the
residual of $q(u) = T(u) + a$ satisfies $w(x) = (T - \mathrm{id})(x - x^*)$. -/
theorem andersonResidual_linear_eq_sub_id (T : E →ₗ[ℝ] E) {a xStar : E}
    (hFix : T xStar + a = xStar) (x : E) :
    andersonResidual (fun u ↦ T u + a) x = (T - (LinearMap.id : E →ₗ[ℝ] E)) (x - xStar) := by
  rw [andersonResidual_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub]
  have ha : a = xStar - T xStar := eq_sub_of_add_eq' hFix
  rw [ha]
  abel

/-- Difference of linear-operator residuals: for $q(u) = T(u) + a$,
$w(x) - w(y) = (T - \mathrm{id})(x - y)$. -/
theorem andersonResidual_linear_sub_andersonResidual (T : E →ₗ[ℝ] E) (a x y : E) :
    andersonResidual (fun u ↦ T u + a) x - andersonResidual (fun u ↦ T u + a) y =
      (T - (LinearMap.id : E →ₗ[ℝ] E)) (x - y) := by
  rw [andersonResidual_apply, andersonResidual_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_sub]
  abel

/-- Injectivity of the residual map when $T - \mathrm{id}$ is injective. -/
theorem eq_of_andersonResidual_linear_eq {T : E →ₗ[ℝ] E}
    (hinj : Function.Injective (T - (LinearMap.id : E →ₗ[ℝ] E))) (a : E) {x y : E}
    (hres : andersonResidual (fun u ↦ T u + a) x = andersonResidual (fun u ↦ T u + a) y) :
    x = y := by
  have hsub : (T - (LinearMap.id : E →ₗ[ℝ] E)) (x - y) = 0 := by
    rw [← andersonResidual_linear_sub_andersonResidual T a x y, hres, sub_self]
  exact sub_eq_zero.mp (hinj (hsub.trans (map_zero _).symm))

end AlgebraicLinearReformulation

section InnerProductLinearTrajectory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Filter Topology
open scoped InnerProductSpace

/-- At step $k = 0$, the Picard initialization of an Anderson trajectory for $q(z) = T(z) + a$
satisfies $r_1 = T(r_0)$. -/
theorem andersonResidual_one_eq_apply_linear {B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (T : H →L[ℝ] H) (a : H)
    {m : ℕ} {β : ℕ → ℝ} {x : ℕ → H} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsAndersonTrajectory B (fun z ↦ T z + a) m β x α) :
    andersonResidual (fun z ↦ T z + a) (x 1) = T (andersonResidual (fun z ↦ T z + a) (x 0)) := by
  have hx1 : x 1 = T (x 0) + a := (isAndersonTrajectory_iff.mp hTraj).1
  rw [andersonResidual_apply, andersonResidual_apply, hx1, map_sub, map_add]
  abel

/-- Linear-operator residual propagation for undamped ($\beta \equiv 1$) Anderson trajectories:
if $q(z) = T(z) + a$ and $r_k = w(x_k)$, then for every $k \ge 1$,
$r_{k+1} = T(\sum_{j=0}^{\min(k, m)} \alpha_{k,j} r_{k-j})$. -/
theorem andersonResidual_succ_eq_apply_affineComb {B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (T : H →L[ℝ] H) (a : H)
    {m : ℕ} {x : ℕ → H} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsAndersonTrajectory B (fun z ↦ T z + a) m (fun _ ↦ 1) x α)
    {k : ℕ} (hk : 1 ≤ k) :
    andersonResidual (fun z ↦ T z + a) (x (k + 1)) =
      T (affineComb (andersonWindow (fun i ↦ andersonResidual (fun z ↦ T z + a) (x i)) m k)
        (α k)) := by
  obtain ⟨hmin, hx_next⟩ := (isAndersonTrajectory_iff.mp hTraj).2 k hk
  rw [hx_next]
  exact andersonResidual_andersonStep_one_linear T.toLinearMap a (andersonWindow x m k)
    hmin.isAffineWeight

/-- Orthogonality of the optimal residual combination $y_{k+1}$ to all anchored residual
differences $r_k - r_{k-i-1}$ along an Anderson trajectory in `innerₗ H`. -/
theorem inner_affineComb_andersonResidual_sub_eq_zero {G : H → H} {m : ℕ} {β : ℕ → ℝ}
    {x : ℕ → H} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsAndersonTrajectory (innerₗ H) G m β x α)
    {k : ℕ} (hk : 1 ≤ k) (i : Fin (min k m)) :
    ⟪affineComb (andersonWindow (fun n ↦ andersonResidual G (x n)) m k) (α k),
        andersonResidual G (x k) - andersonResidual G (x (k - i.succ.1))⟫_ℝ = 0 := by
  obtain ⟨hmin, _⟩ := (isAndersonTrajectory_iff.mp hTraj).2 k hk
  have hwin : (fun j ↦ andersonResidual G (andersonWindow x m k j)) =
      andersonWindow (fun n ↦ andersonResidual G (x n)) m k := rfl
  rw [hwin] at hmin
  have horth := ((isAndersonMinimizer_iff_forall_apply_sub_eq_zero
    (isInnerProductForm_innerₗ H)).mp hmin).2 i
  rw [andersonWindow_apply, Fin.val_zero, Nat.sub_zero, andersonWindow_apply,
    innerₗ_apply_apply] at horth
  exact horth

/-- Self-orthogonality of the optimal residual combination $y_{k+1}$ to $r_k - y_{k+1}$ along an
Anderson trajectory in `innerₗ H`. -/
theorem inner_affineComb_sub_affineComb_eq_zero {G : H → H} {m : ℕ} {β : ℕ → ℝ}
    {x : ℕ → H} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsAndersonTrajectory (innerₗ H) G m β x α) {k : ℕ} (hk : 1 ≤ k) :
    ⟪affineComb (andersonWindow (fun n ↦ andersonResidual G (x n)) m k) (α k),
        andersonResidual G (x k) -
          affineComb (andersonWindow (fun n ↦ andersonResidual G (x n)) m k) (α k)⟫_ℝ = 0 := by
  obtain ⟨hmin, _⟩ := (isAndersonTrajectory_iff.mp hTraj).2 k hk
  set r : ℕ → H := fun n ↦ andersonResidual G (x n)
  set y : H := affineComb (andersonWindow r m k) (α k)
  have hdiff : r k - y = ∑ i : Fin (min k m), α k i.succ • (r k - r (k - i.succ.1)) := by
    have hy := affineComb_eq_sub_sum_sub (andersonWindow r m k) hmin.isAffineWeight
    have h0 : andersonWindow r m k 0 = r k := by simp [andersonWindow_apply]
    dsimp only [y]
    rw [hy, h0]
    simp only [andersonWindow_apply]
    abel
  rw [hdiff, inner_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [real_inner_smul_right,
      inner_affineComb_andersonResidual_sub_eq_zero hTraj hk i, mul_zero]

/-- Pythagorean identity $\|y_{k+1}\|^2 + \|r_k - y_{k+1}\|^2 = \|r_k\|^2$ for the optimal
residual combination $y_{k+1}$ along an Anderson trajectory in `innerₗ H`. -/
theorem norm_affineComb_sq_add_norm_sub_sq {G : H → H} {m : ℕ} {β : ℕ → ℝ}
    {x : ℕ → H} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsAndersonTrajectory (innerₗ H) G m β x α) {k : ℕ} (hk : 1 ≤ k) :
    ‖affineComb (andersonWindow (fun n ↦ andersonResidual G (x n)) m k) (α k)‖ ^ 2 +
        ‖andersonResidual G (x k) -
          affineComb (andersonWindow (fun n ↦ andersonResidual G (x n)) m k) (α k)‖ ^ 2 =
      ‖andersonResidual G (x k)‖ ^ 2 := by
  set r : ℕ → H := fun n ↦ andersonResidual G (x n)
  set y : H := affineComb (andersonWindow r m k) (α k)
  have horth : innerₗ H y (r k - y) = 0 :=
    inner_affineComb_sub_affineComb_eq_zero hTraj hk
  have hpyth := formNorm_add_sq_of_apply_eq_zero (isInnerProductForm_innerₗ H) horth
  have hsum : y + (r k - y) = r k := by abel
  rw [hsum, formNorm_innerₗ, formNorm_innerₗ, formNorm_innerₗ] at hpyth
  exact hpyth.symm

/-- Non-expansion of the optimal residual combination: $\|y_{k+1}\| \le \|r_k\|$ for every
$k \ge 1$ along an Anderson trajectory in `innerₗ H`. -/
theorem norm_affineComb_andersonResidual_le {G : H → H} {m : ℕ} {β : ℕ → ℝ}
    {x : ℕ → H} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsAndersonTrajectory (innerₗ H) G m β x α) {k : ℕ} (hk : 1 ≤ k) :
    ‖affineComb (andersonWindow (fun n ↦ andersonResidual G (x n)) m k) (α k)‖ ≤
      ‖andersonResidual G (x k)‖ := by
  obtain ⟨hmin, _⟩ := (isAndersonTrajectory_iff.mp hTraj).2 k hk
  have hwin : (fun j ↦ andersonResidual G (andersonWindow x m k j)) =
      andersonWindow (fun n ↦ andersonResidual G (x n)) m k := rfl
  rw [hwin] at hmin
  have hle := hmin.formNorm_affineComb_le_zero
  rw [formNorm_innerₗ, formNorm_innerₗ, andersonWindow_apply, Fin.val_zero, Nat.sub_zero] at hle
  exact hle

/-- Stepwise operator-norm residual bound $\|r_{k+1}\| \le \|T\| \|y_{k+1}\|$ for every $k \ge 1$
along an undamped Anderson trajectory for $q(z) = T(z) + a$. -/
theorem norm_andersonResidual_succ_le_opNorm_mul_affineComb (T : H →L[ℝ] H) (a : H) {m : ℕ}
    {x : ℕ → H} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsAndersonTrajectory (innerₗ H) (fun z ↦ T z + a) m (fun _ ↦ 1) x α)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖andersonResidual (fun z ↦ T z + a) (x (k + 1))‖ ≤
      ‖T‖ * ‖affineComb (andersonWindow (fun i ↦ andersonResidual (fun z ↦ T z + a) (x i)) m k)
        (α k)‖ := by
  rw [andersonResidual_succ_eq_apply_affineComb T a hTraj hk]
  exact T.le_opNorm _

/-- Unconditional single-step residual contraction $\|r_{k+1}\| \le \|T\| \|r_k\|$ for all
$k \in \mathbb{N}$ (including $k = 0$) along an undamped Anderson trajectory for
$q(z) = T(z) + a$. -/
theorem norm_andersonResidual_succ_le_opNorm_mul (T : H →L[ℝ] H) (a : H) {m : ℕ}
    {x : ℕ → H} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsAndersonTrajectory (innerₗ H) (fun z ↦ T z + a) m (fun _ ↦ 1) x α) (k : ℕ) :
    ‖andersonResidual (fun z ↦ T z + a) (x (k + 1))‖ ≤
      ‖T‖ * ‖andersonResidual (fun z ↦ T z + a) (x k)‖ := by
  rcases k with _ | k'
  · rw [andersonResidual_one_eq_apply_linear T a hTraj]
    exact T.le_opNorm _
  · exact (norm_andersonResidual_succ_le_opNorm_mul_affineComb T a hTraj
        (Nat.succ_pos k')).trans
      (mul_le_mul_of_nonneg_left
        (norm_affineComb_andersonResidual_le hTraj (Nat.succ_pos k')) (norm_nonneg T))

/-- Global geometric residual bound $\|r_k\| \le \|T\|^k \|r_0\|$ for all $k \in \mathbb{N}$
along an undamped Anderson trajectory for $q(z) = T(z) + a$. -/
theorem norm_andersonResidual_le_opNorm_pow_mul (T : H →L[ℝ] H) (a : H) {m : ℕ}
    {x : ℕ → H} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsAndersonTrajectory (innerₗ H) (fun z ↦ T z + a) m (fun _ ↦ 1) x α) (k : ℕ) :
    ‖andersonResidual (fun z ↦ T z + a) (x k)‖ ≤
      ‖T‖ ^ k * ‖andersonResidual (fun z ↦ T z + a) (x 0)‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      ‖andersonResidual (fun z ↦ T z + a) (x (k + 1))‖
          ≤ ‖T‖ * ‖andersonResidual (fun z ↦ T z + a) (x k)‖ :=
        norm_andersonResidual_succ_le_opNorm_mul T a hTraj k
      _ ≤ ‖T‖ * (‖T‖ ^ k * ‖andersonResidual (fun z ↦ T z + a) (x 0)‖) :=
        mul_le_mul_of_nonneg_left ih (norm_nonneg T)
      _ = ‖T‖ ^ (k + 1) * ‖andersonResidual (fun z ↦ T z + a) (x 0)‖ := by
        rw [pow_succ', mul_assoc]

/-- Fixed-point linear residual identity for a continuous linear operator: if $T(x^*) + a = x^*$,
then $w(u) = (T - \mathrm{id})(u - x^*)$ for all $u \in H$. -/
theorem andersonResidual_linear_eq_sub_id_fixedPt (T : H →L[ℝ] H) {a xStar : H}
    (hFix : T xStar + a = xStar) (u : H) :
    andersonResidual (fun z ↦ T z + a) u = (T - ContinuousLinearMap.id ℝ H) (u - xStar) :=
  andersonResidual_linear_eq_sub_id T.toLinearMap hFix u

/-- Lower coercivity bound $(1 - \|T\|) \|u\| \le \|(T - \mathrm{id})(u)\|$ for any continuous
linear operator $T$ on a real normed space. -/
theorem one_sub_opNorm_mul_norm_le_sub_id {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V →L[ℝ] V) (u : V) :
    (1 - ‖T‖) * ‖u‖ ≤ ‖(T - ContinuousLinearMap.id ℝ V) u‖ := by
  have h1 : ‖u‖ - ‖T u‖ ≤ ‖T u - u‖ := by
    have h := norm_sub_norm_le u (T u)
    rwa [norm_sub_rev] at h
  have h2 : ‖T u‖ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u
  rw [sub_apply, ContinuousLinearMap.id_apply]
  linarith

/-- Whenever $\|T\| < 1$, the continuous linear operator $T - \mathrm{id}$ is injective. -/
theorem injective_sub_id_of_opNorm_lt_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V →L[ℝ] V} (hT : ‖T‖ < 1) :
    Function.Injective (T - ContinuousLinearMap.id ℝ V) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hle := one_sub_opNorm_mul_norm_le_sub_id T u
  rw [hu, norm_zero] at hle
  have hpos : 0 < 1 - ‖T‖ := sub_pos.mpr hT
  have hunorm : ‖u‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hpos
  exact norm_le_zero_iff.mp hunorm

/-- Trajectory uniqueness independent of tie-breaking: for $q(z) = T(z) + a$ with
$T - \mathrm{id}$ injective, any two undamped depth-$m$ Anderson trajectories $(u_1, \alpha_1)$
and $(u_2, \alpha_2)$ in `innerₗ H` starting from $u_1(0) = u_2(0)$ coincide identically, even
when their minimizing weights $\alpha_1(k)$ and $\alpha_2(k)$ differ. -/
theorem IsAndersonTrajectory.eq_of_injective_sub_id {T : H →L[ℝ] H} {a : H}
    (hinj : Function.Injective (T - ContinuousLinearMap.id ℝ H)) {m : ℕ} {u₁ u₂ : ℕ → H}
    {α₁ α₂ : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (h₁ : IsAndersonTrajectory (innerₗ H) (fun z ↦ T z + a) m (fun _ ↦ 1) u₁ α₁)
    (h₂ : IsAndersonTrajectory (innerₗ H) (fun z ↦ T z + a) m (fun _ ↦ 1) u₂ α₂)
    (h0 : u₁ 0 = u₂ 0) :
    ∀ k : ℕ, u₁ k = u₂ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | n
    · exact h0
    · rw [(isAndersonTrajectory_iff.mp h₁).1, (isAndersonTrajectory_iff.mp h₂).1, h0]
    · set k := n + 1
      have hk : 1 ≤ k := Nat.succ_pos n
      obtain ⟨hmin₁, _⟩ := (isAndersonTrajectory_iff.mp h₁).2 k hk
      obtain ⟨hmin₂, _⟩ := (isAndersonTrajectory_iff.mp h₂).2 k hk
      have hwin : (fun j : Fin (min k m + 1) ↦
            andersonResidual (fun z ↦ T z + a) (andersonWindow u₁ m k j)) =
          fun j : Fin (min k m + 1) ↦
            andersonResidual (fun z ↦ T z + a) (andersonWindow u₂ m k j) :=
        funext fun j ↦ by
          simp only [andersonWindow_apply]
          rw [ih (k - j.1) (Nat.lt_succ_of_le (Nat.sub_le k j.1))]
      have hmin₂' :
          IsAndersonMinimizer (innerₗ H)
            (fun j ↦ andersonResidual (fun z ↦ T z + a) (andersonWindow u₁ m k j)) (α₂ k) := by
        simpa only [hwin] using hmin₂
      have hy_eq :
          affineComb (andersonWindow (fun i ↦ andersonResidual (fun z ↦ T z + a) (u₁ i)) m k)
              (α₁ k) =
            affineComb (andersonWindow (fun i ↦ andersonResidual (fun z ↦ T z + a) (u₂ i)) m k)
              (α₂ k) := by
        have hwin₁ : (fun j ↦ andersonResidual (fun z ↦ T z + a) (andersonWindow u₁ m k j)) =
            andersonWindow (fun i ↦ andersonResidual (fun z ↦ T z + a) (u₁ i)) m k := rfl
        have hwin₂ : (fun j ↦ andersonResidual (fun z ↦ T z + a) (andersonWindow u₂ m k j)) =
            andersonWindow (fun i ↦ andersonResidual (fun z ↦ T z + a) (u₂ i)) m k := rfl
        have hcomb := hmin₁.affineComb_eq (isInnerProductForm_innerₗ H) hmin₂'
        rw [hwin₁] at hcomb
        rw [← hwin₂, ← hwin, hwin₁]
        exact hcomb
      have hr_eq :
          andersonResidual (fun z ↦ T z + a) (u₁ (k + 1)) =
            andersonResidual (fun z ↦ T z + a) (u₂ (k + 1)) := by
        rw [andersonResidual_succ_eq_apply_affineComb T a h₁ hk,
          andersonResidual_succ_eq_apply_affineComb T a h₂ hk, hy_eq]
      exact eq_of_andersonResidual_linear_eq hinj a hr_eq

/-- Shift-invariant trajectory uniqueness independent of tie-breaking: if
$T(b) + a_2 = a_1 + b$ and $T - \mathrm{id}$ is injective, then any two undamped Anderson
trajectories for $q_1(z) = T(z) + a_1$ and $q_2(z) = T(z) + a_2$ with $u_2(0) = u_1(0) + b$
satisfy $u_2(k) = u_1(k) + b$ for all $k \in \mathbb{N}$ regardless of tie-breaking in $\alpha_1$
and $\alpha_2$. -/
theorem IsAndersonTrajectory.eq_add_of_injective_sub_id {T : H →L[ℝ] H} {a₁ a₂ b : H}
    (hab : T b + a₂ = a₁ + b) (hinj : Function.Injective (T - ContinuousLinearMap.id ℝ H))
    {m : ℕ} {u₁ u₂ : ℕ → H} {α₁ α₂ : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (h₁ : IsAndersonTrajectory (innerₗ H) (fun z ↦ T z + a₁) m (fun _ ↦ 1) u₁ α₁)
    (h₂ : IsAndersonTrajectory (innerₗ H) (fun z ↦ T z + a₂) m (fun _ ↦ 1) u₂ α₂)
    (h0 : u₂ 0 = u₁ 0 + b) :
    ∀ k : ℕ, u₂ k = u₁ k + b := by
  have hshift : ∀ z, (fun y ↦ T y + a₂) (z + b) = (fun y ↦ T y + a₁) z + b := fun z ↦ by
    simp only [map_add]
    rw [add_assoc (T z) (T b) a₂, hab, add_assoc]
  have h₁' := h₁.comp_shift_of_eq (q₂ := fun y ↦ T y + a₂) hshift
  exact fun k ↦ h₂.eq_of_injective_sub_id hinj h₁' h0 k

/-- Specialization of `IsAndersonTrajectory.eq_add_of_injective_sub_id` comparing
$q_1(z) = T(z) + a$ and $q_2(z) = T(z - b) + a + b$ regardless of weight tie-breaking. -/
theorem IsAndersonTrajectory.eq_add_sub_of_injective_sub_id {T : H →L[ℝ] H} {a b : H}
    (hinj : Function.Injective (T - ContinuousLinearMap.id ℝ H))
    {m : ℕ} {u₁ u₂ : ℕ → H} {α₁ α₂ : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (h₁ : IsAndersonTrajectory (innerₗ H) (fun z ↦ T z + a) m (fun _ ↦ 1) u₁ α₁)
    (h₂ : IsAndersonTrajectory (innerₗ H) (fun z ↦ T (z - b) + a + b) m (fun _ ↦ 1) u₂ α₂)
    (h0 : u₂ 0 = u₁ 0 + b) :
    ∀ k : ℕ, u₂ k = u₁ k + b := by
  have hq₂ : (fun z ↦ T (z - b) + a + b) = fun z ↦ T z + (a + b - T b) := funext fun z ↦ by
    rw [map_sub]
    abel
  rw [hq₂] at h₂
  exact h₁.eq_add_of_injective_sub_id (by abel : T b + (a + b - T b) = a + b) hinj h₂ h0

/-- Residual convergence $r_k \to 0$ when $\|T\| < 1$. -/
theorem IsAndersonTrajectory.tendsto_andersonResidual_zero_of_opNorm_lt_one {T : H →L[ℝ] H}
    (hT : ‖T‖ < 1) {a : H} {m : ℕ} {x : ℕ → H} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsAndersonTrajectory (innerₗ H) (fun z ↦ T z + a) m (fun _ ↦ 1) x α) :
    Tendsto (fun k ↦ andersonResidual (fun z ↦ T z + a) (x k)) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hpow : Tendsto (fun k : ℕ ↦ ‖T‖ ^ k * ‖andersonResidual (fun z ↦ T z + a) (x 0)‖)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg T) hT).mul_const
      ‖andersonResidual (fun z ↦ T z + a) (x 0)‖
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall (norm_andersonResidual_le_opNorm_pow_mul T a hTraj))

/-- Explicit geometric error bound $\|x_k - x^*\| \le \frac{\|r_0\|}{1 - \|T\|} \|T\|^k$ when
$\|T\| < 1$ and $T(x^*) + a = x^*$. -/
theorem IsAndersonTrajectory.norm_sub_fixedPt_le_of_opNorm_lt_one {T : H →L[ℝ] H}
    (hT : ‖T‖ < 1) {a xStar : H} (hFix : T xStar + a = xStar) {m : ℕ} {x : ℕ → H}
    {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsAndersonTrajectory (innerₗ H) (fun z ↦ T z + a) m (fun _ ↦ 1) x α) (k : ℕ) :
    ‖x k - xStar‖ ≤
      ‖andersonResidual (fun z ↦ T z + a) (x 0)‖ / (1 - ‖T‖) * ‖T‖ ^ k := by
  have hcoerc := one_sub_opNorm_mul_norm_le_sub_id T (x k - xStar)
  rw [← andersonResidual_linear_eq_sub_id_fixedPt T hFix (x k)] at hcoerc
  have hres := norm_andersonResidual_le_opNorm_pow_mul T a hTraj k
  have h1mT : 0 < 1 - ‖T‖ := sub_pos.mpr hT
  calc
    ‖x k - xStar‖ ≤ ‖andersonResidual (fun z ↦ T z + a) (x k)‖ / (1 - ‖T‖) :=
      (le_div_iff₀' h1mT).mpr hcoerc
    _ ≤ (‖T‖ ^ k * ‖andersonResidual (fun z ↦ T z + a) (x 0)‖) / (1 - ‖T‖) :=
      div_le_div_of_nonneg_right hres h1mT.le
    _ = ‖andersonResidual (fun z ↦ T z + a) (x 0)‖ / (1 - ‖T‖) * ‖T‖ ^ k := by ring

/-- Global iterate convergence $x_k \to x^*$ when $\|T\| < 1$ and $T(x^*) + a = x^*$. -/
theorem IsAndersonTrajectory.tendsto_fixedPt_of_opNorm_lt_one {T : H →L[ℝ] H} (hT : ‖T‖ < 1)
    {a xStar : H} (hFix : T xStar + a = xStar) {m : ℕ} {x : ℕ → H}
    {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsAndersonTrajectory (innerₗ H) (fun z ↦ T z + a) m (fun _ ↦ 1) x α) :
    Tendsto x atTop (𝓝 xStar) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hpow : Tendsto
      (fun k : ℕ ↦ ‖andersonResidual (fun z ↦ T z + a) (x 0)‖ / (1 - ‖T‖) * ‖T‖ ^ k)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg T) hT).const_mul
      (‖andersonResidual (fun z ↦ T z + a) (x 0)‖ / (1 - ‖T‖))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall (hTraj.norm_sub_fixedPt_le_of_opNorm_lt_one hT hFix))

private lemma eventually_pow_rpow_inv_eq {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ k : ℕ in atTop, (c ^ k) ^ ((1 : ℝ) / (k : ℝ)) = c := by
  filter_upwards [eventually_ge_atTop 1] with k hk
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [zero_pow (Nat.ne_of_gt hk),
      Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)))]
  · rw [← Real.rpow_natCast c k, ← Real.rpow_mul hc,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)), Real.rpow_one]

/-- Asymptotic root-rate bound $\limsup_k \|x_k - x^*\|^{1/k} \le \|T\|$ when $\|T\| < 1$ and
$T(x^*) + a = x^*$. -/
theorem IsAndersonTrajectory.limsup_root_rate_le_of_opNorm_lt_one {T : H →L[ℝ] H} (hT : ‖T‖ < 1)
    {a xStar : H} (hFix : T xStar + a = xStar) {m : ℕ} {x : ℕ → H}
    {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsAndersonTrajectory (innerₗ H) (fun z ↦ T z + a) m (fun _ ↦ 1) x α) :
    limsup (fun k : ℕ ↦ ‖x k - xStar‖ ^ ((1 : ℝ) / (k : ℝ))) atTop ≤ ‖T‖ := by
  let L : ℝ := (‖andersonResidual (fun z ↦ T z + a) (x 0)‖ + 1) / (1 - ‖T‖)
  have h1mT : 0 < 1 - ‖T‖ := sub_pos.mpr hT
  have hL : 0 < L := div_pos (by positivity) h1mT
  have hle : ∀ k ≥ 0, ‖x k - xStar‖ ≤ L * ‖T‖ ^ k := fun k _ ↦ by
    refine (hTraj.norm_sub_fixedPt_le_of_opNorm_lt_one hT hFix k).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg T) k)
    exact div_le_div_of_nonneg_right (by linarith) h1mT.le
  have hev : ∀ᶠ k : ℕ in atTop, (‖T‖ ^ k) ^ ((1 : ℝ) / (k : ℝ)) = ‖T‖ :=
    eventually_pow_rpow_inv_eq (norm_nonneg T)
  have hBdd : IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ (‖T‖ ^ k) ^ ((1 : ℝ) / (k : ℝ))) :=
    isBoundedUnder_of_eventually_le (hev.mono fun _ h ↦ h.le)
  have hlim := limsup_rpow_inv_le_of_mul_le (N := 0) (fun _ _ ↦ norm_nonneg _)
    (fun k _ ↦ pow_nonneg (norm_nonneg T) k) hL hle hBdd
  have hconst : limsup (fun k : ℕ ↦ (‖T‖ ^ k) ^ ((1 : ℝ) / (k : ℝ))) atTop = ‖T‖ := by
    rw [limsup_congr hev, limsup_const]
  exact hlim.trans_eq hconst

/-- Asymptotic residual root-rate bound $\limsup_k \|r_k\|^{1/k} \le \|T\|$ for any continuous
linear operator $T$ along an undamped Anderson trajectory for $q(z) = T(z) + a$. -/
theorem IsAndersonTrajectory.limsup_andersonResidual_root_rate_le_of_opNorm_lt_one (T : H →L[ℝ] H)
    (a : H) {m : ℕ} {x : ℕ → H} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsAndersonTrajectory (innerₗ H) (fun z ↦ T z + a) m (fun _ ↦ 1) x α) :
    limsup (fun k : ℕ ↦ ‖andersonResidual (fun z ↦ T z + a) (x k)‖ ^ ((1 : ℝ) / (k : ℝ))) atTop ≤
      ‖T‖ := by
  let L : ℝ := ‖andersonResidual (fun z ↦ T z + a) (x 0)‖ + 1
  have hL : 0 < L := by positivity
  have hle : ∀ k ≥ 0, ‖andersonResidual (fun z ↦ T z + a) (x k)‖ ≤ L * ‖T‖ ^ k := fun k _ ↦ by
    refine (norm_andersonResidual_le_opNorm_pow_mul T a hTraj k).trans ?_
    rw [mul_comm L (‖T‖ ^ k)]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (norm_nonneg T) k)
  have hev : ∀ᶠ k : ℕ in atTop, (‖T‖ ^ k) ^ ((1 : ℝ) / (k : ℝ)) = ‖T‖ :=
    eventually_pow_rpow_inv_eq (norm_nonneg T)
  have hBdd : IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ (‖T‖ ^ k) ^ ((1 : ℝ) / (k : ℝ))) :=
    isBoundedUnder_of_eventually_le (hev.mono fun _ h ↦ h.le)
  have hlim := limsup_rpow_inv_le_of_mul_le (N := 0) (fun _ _ ↦ norm_nonneg _)
    (fun k _ ↦ pow_nonneg (norm_nonneg T) k) hL hle hBdd
  have hconst : limsup (fun k : ℕ ↦ (‖T‖ ^ k) ^ ((1 : ℝ) / (k : ℝ))) atTop = ‖T‖ := by
    rw [limsup_congr hev, limsup_const]
  exact hlim.trans_eq hconst

/-- Existence and uniqueness of a fixed point $T(x^*) + a = x^*$ on a complete real normed space
whenever $\|T\| < 1$, via `ContractingWith`. -/
theorem existsUnique_fixedPt_linear_of_opNorm_lt_one {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {T : V →L[ℝ] V} (hT : ‖T‖ < 1) (a : V) :
    ∃! xStar : V, T xStar + a = xStar := by
  have hcontr : ContractingWith ‖T‖₊ (fun z : V ↦ T z + a) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    · exact_mod_cast hT
    · rw [dist_add_right, dist_eq_norm, dist_eq_norm, ← map_sub]
      exact T.le_opNorm (x - y)
  refine ⟨hcontr.fixedPoint (fun z : V ↦ T z + a), hcontr.fixedPoint_isFixedPt, fun y hy ↦ ?_⟩
  exact hcontr.fixedPoint_unique hy

/-- Complete-space convergence summary: when $H$ is a Hilbert space (`[CompleteSpace H]`) and
$\|T\| < 1$, $q(z) = T(z) + a$ admits a unique fixed point $x^*$, and every undamped Anderson
trajectory satisfies $r_k \to 0$, $x_k \to x^*$, and
$\limsup_k \|x_k - x^*\|^{1/k} \le \|T\|$. -/
theorem IsAndersonTrajectory.existsUnique_fixedPt_tendsto_of_opNorm_lt_one [CompleteSpace H]
    {T : H →L[ℝ] H} (hT : ‖T‖ < 1) {a : H} {m : ℕ} {x : ℕ → H}
    {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsAndersonTrajectory (innerₗ H) (fun z ↦ T z + a) m (fun _ ↦ 1) x α) :
    ∃! xStar : H, T xStar + a = xStar ∧ Tendsto x atTop (𝓝 xStar) ∧
      limsup (fun k : ℕ ↦ ‖x k - xStar‖ ^ ((1 : ℝ) / (k : ℝ))) atTop ≤ ‖T‖ := by
  obtain ⟨xStar, hFix, hUniq⟩ := existsUnique_fixedPt_linear_of_opNorm_lt_one hT a
  exact ⟨xStar, ⟨hFix, hTraj.tendsto_fixedPt_of_opNorm_lt_one hT hFix,
      hTraj.limsup_root_rate_le_of_opNorm_lt_one hT hFix⟩,
    fun y ⟨hy, _, _⟩ ↦ hUniq y hy⟩

end InnerProductLinearTrajectory

end LinearOperatorReformulation

section AffineInvarianceWitnesses

open Filter Topology

private def constOneShiftTrajOne : ℕ → ℝ := fun k ↦ (k : ℝ)

private def constOneShiftWeightsOne : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ
  | 0 => Pi.single 0 1
  | _ + 1 => Pi.single 0 1

private def constOneShiftTrajTwo : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => (n + 1 : ℝ)

private def constOneShiftWeightsTwo : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ
  | 0 => Pi.single 0 1
  | 1 => ![0, 1]
  | _ + 2 => Pi.single 0 1

private lemma isAndersonTrajectory_constOneShiftOne :
    IsAndersonTrajectory (innerₗ ℝ) (fun x : ℝ ↦ x + 1) 1 (fun _ ↦ 1)
      constOneShiftTrajOne constOneShiftWeightsOne := by
  refine isAndersonTrajectory_iff.mpr ⟨by norm_num [constOneShiftTrajOne], fun k hk ↦ ?_⟩
  rcases k with _ | n
  · omega
  · have hw_const : ∀ j : Fin (min (n + 1) 1 + 1),
        andersonResidual (fun x : ℝ ↦ x + 1) (andersonWindow constOneShiftTrajOne 1 (n + 1) j) =
          1 := fun j ↦ by
      simp [andersonResidual_apply]
    refine ⟨?_, ?_⟩
    · refine (isAndersonMinimizer_iff_forall_apply_sub_eq_zero (isInnerProductForm_innerₗ ℝ)).mpr
        ⟨?_, fun i ↦ ?_⟩
      · rw [constOneShiftWeightsOne]
        exact isAffineWeight_single_zero _
      · rw [hw_const 0, hw_const i.succ, sub_self, map_zero]
    · rw [constOneShiftWeightsOne, andersonStep_single_zero_one, andersonWindow_apply,
        Fin.val_zero, Nat.sub_zero, constOneShiftTrajOne, constOneShiftTrajOne]
      push_cast
      ring

private lemma isAndersonTrajectory_constOneShiftTwo :
    IsAndersonTrajectory (innerₗ ℝ) (fun x : ℝ ↦ x + 1) 1 (fun _ ↦ 1)
      constOneShiftTrajTwo constOneShiftWeightsTwo := by
  refine isAndersonTrajectory_iff.mpr ⟨by norm_num [constOneShiftTrajTwo], fun k hk ↦ ?_⟩
  match k with
  | 1 =>
    have hm : 2 = min 1 1 + 1 := by simp
    have hf0 : finCongr hm 0 = 0 := rfl
    have hf1 : finCongr hm 1 = 1 := rfl
    have hw_const : ∀ j : Fin (min 1 1 + 1),
        andersonResidual (fun x : ℝ ↦ x + 1) (andersonWindow constOneShiftTrajTwo 1 1 j) =
          1 := fun j ↦ by
      simp [andersonResidual_apply]
    refine ⟨?_, ?_⟩
    · refine (isAndersonMinimizer_iff_forall_apply_sub_eq_zero (isInnerProductForm_innerₗ ℝ)).mpr
        ⟨?_, fun i ↦ ?_⟩
      · rw [isAffineWeight_iff, ← (finCongr hm).sum_comp, Fin.sum_univ_two, hf0, hf1]
        norm_num [constOneShiftWeightsTwo]
      · rw [hw_const 0, hw_const i.succ, sub_self, map_zero]
    · rw [andersonStep_one, ← (finCongr hm).sum_comp, Fin.sum_univ_two, hf0, hf1]
      norm_num [constOneShiftWeightsTwo, andersonWindow_apply, constOneShiftTrajTwo]
  | n + 2 =>
    have hw_const : ∀ j : Fin (min (n + 2) 1 + 1),
        andersonResidual (fun x : ℝ ↦ x + 1)
          (andersonWindow constOneShiftTrajTwo 1 (n + 2) j) = 1 := fun j ↦ by
      simp [andersonResidual_apply]
    refine ⟨?_, ?_⟩
    · refine (isAndersonMinimizer_iff_forall_apply_sub_eq_zero (isInnerProductForm_innerₗ ℝ)).mpr
        ⟨?_, fun i ↦ ?_⟩
      · rw [constOneShiftWeightsTwo]
        exact isAffineWeight_single_zero _
      · rw [hw_const 0, hw_const i.succ, sub_self, map_zero]
    · rw [constOneShiftWeightsTwo, andersonStep_single_zero_one, andersonWindow_apply,
        Fin.val_zero, Nat.sub_zero, constOneShiftTrajTwo, constOneShiftTrajTwo]
      push_cast
      ring

/-- Sharpness counterexample for `IsAndersonTrajectory.eq_of_injective_sub_id`: on $\mathbb{R}$
with $q(x) = \mathrm{id}(x) + 1$ (so $T - \mathrm{id} = 0$ is not injective), there exist two
undamped depth-$1$ Anderson trajectories starting from $u_1(0) = u_2(0) = 0$ that diverge at step
$k = 2$ ($u_1(2) = 2 \ne 1 = u_2(2)$) due to weight tie-breaking. -/
theorem exists_ne_isAndersonTrajectory_of_not_injective_sub_id :
    ∃ (u₁ u₂ : ℕ → ℝ) (α₁ α₂ : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ),
      IsAndersonTrajectory (innerₗ ℝ)
        (fun x : ℝ ↦ ContinuousLinearMap.id ℝ ℝ x + 1) 1 (fun _ ↦ 1) u₁ α₁ ∧
      IsAndersonTrajectory (innerₗ ℝ)
        (fun x : ℝ ↦ ContinuousLinearMap.id ℝ ℝ x + 1) 1 (fun _ ↦ 1) u₂ α₂ ∧
      u₁ 0 = u₂ 0 ∧ u₁ 1 = u₂ 1 ∧ u₁ 2 ≠ u₂ 2 := by
  refine ⟨constOneShiftTrajOne, constOneShiftTrajTwo, constOneShiftWeightsOne,
    constOneShiftWeightsTwo, isAndersonTrajectory_constOneShiftOne,
    isAndersonTrajectory_constOneShiftTwo,
    by norm_num [constOneShiftTrajOne, constOneShiftTrajTwo],
    by norm_num [constOneShiftTrajOne, constOneShiftTrajTwo],
    by norm_num [constOneShiftTrajOne, constOneShiftTrajTwo]⟩

/-- Positive shift-invariance witness on $\mathbb{R}$: translating `halvingTrajectorySeq` by
$b = 3$ yields a valid Anderson trajectory for $q(x) = (x - 3)/2 + 3 = x/2 + 3/2$ converging to
$3$. -/
theorem exists_shifted_halving_isAndersonTrajectory_real :
    ∃ u : ℕ → ℝ,
      IsAndersonTrajectory (innerₗ ℝ) (fun x : ℝ ↦ (x - 3) / 2 + 3) 1 (fun _ ↦ 1)
        u halvingTrajectoryWeights ∧
      u 0 = 5 ∧ u 1 = 4 ∧ (∀ k ≥ 2, u k = 3) ∧ Tendsto u atTop (𝓝 3) := by
  have hBase : IsAndersonTrajectory (innerₗ ℝ) (fun x : ℝ ↦ (-x / 2) + x) 1 (fun _ ↦ 1)
      halvingTrajectorySeq halvingTrajectoryWeights := by
    have h := isAndersonTrajectory_halving
    have hB : (LinearMap.mul ℝ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) = innerₗ ℝ := by
      ext
      simp
    have hG : (fun x : ℝ ↦ x / 2) = fun x : ℝ ↦ (-x / 2) + x := funext fun x ↦ by ring
    rwa [hB, hG] at h
  have hShift := hBase.comp_shift (3 : ℝ)
  have hG2 : (fun x : ℝ ↦ -(x - 3) / 2 + x) = fun x : ℝ ↦ (x - 3) / 2 + 3 :=
    funext fun x ↦ by ring
  rw [hG2] at hShift
  refine ⟨fun k ↦ halvingTrajectorySeq k + 3, hShift,
    by simp; norm_num, by simp; norm_num, fun k hk ↦ ?_, ?_⟩
  · rcases k with _ | _ | n <;> [omega; omega; simp]
  · have hev : ∀ᶠ k : ℕ in atTop, halvingTrajectorySeq k + 3 = (3 : ℝ) :=
      (eventually_ge_atTop 2).mono fun k hk ↦ by
        rcases k with _ | _ | n <;> [omega; omega; simp]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

private noncomputable def twoDimTrajSeq : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[0, 0]
  | 1 => !₂[1, 2]
  | _ + 2 => !₂[2, 4]

private def twoDimTrajWeights : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ
  | 0 => Pi.single 0 1
  | 1 => ![2, -1]
  | _ + 2 => Pi.single 0 1

private noncomputable def twoDimHalfOp :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

private lemma twoDimHalfOp_apply (v : EuclideanSpace ℝ (Fin 2)) :
    twoDimHalfOp v = (1 / 2 : ℝ) • v :=
  rfl

private lemma norm_twoDimHalfOp_lt_one : ‖twoDimHalfOp‖ < 1 := by
  have hle : ‖twoDimHalfOp‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    rw [twoDimHalfOp_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith

private lemma isAndersonTrajectory_twoDimHalfOp :
    IsAndersonTrajectory (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun v ↦ twoDimHalfOp v + !₂[1, 2]) 1 (fun _ ↦ 1) twoDimTrajSeq twoDimTrajWeights := by
  refine isAndersonTrajectory_iff.mpr ⟨?_, fun k hk ↦ ?_⟩
  · ext i
    fin_cases i <;> simp [twoDimTrajSeq, twoDimHalfOp_apply]
  · match k with
    | 1 =>
      have hm : 2 = min 1 1 + 1 := by simp
      have hf0 : finCongr hm 0 = 0 := rfl
      have hf1 : finCongr hm 1 = 1 := rfl
      constructor
      · refine ⟨?_, fun α' _ ↦ ?_⟩
        · rw [isAffineWeight_iff, ← (finCongr hm).sum_comp, Fin.sum_univ_two, hf0, hf1]
          norm_num [twoDimTrajWeights]
        · have h0 :
              affineComb
                (fun j : Fin (min 1 1 + 1) ↦
                  andersonResidual (fun v ↦ twoDimHalfOp v + !₂[1, 2])
                    (andersonWindow twoDimTrajSeq 1 1 j))
                (twoDimTrajWeights 1) = 0 := by
            rw [affineComb_def, ← (finCongr hm).sum_comp, Fin.sum_univ_two, hf0, hf1]
            ext i
            fin_cases i <;>
              simp [twoDimTrajWeights, andersonWindow_apply, twoDimTrajSeq,
                andersonResidual_apply, twoDimHalfOp_apply]
          rw [h0, formNorm_zero]
          exact formNorm_nonneg _ _
      · rw [andersonStep_one, ← (finCongr hm).sum_comp, Fin.sum_univ_two, hf0, hf1]
        ext i
        fin_cases i
        · simp [twoDimTrajWeights, andersonWindow_apply, twoDimTrajSeq, twoDimHalfOp_apply]
        · simp [twoDimTrajWeights, andersonWindow_apply, twoDimTrajSeq, twoDimHalfOp_apply]
          norm_num
    | n + 2 =>
      constructor
      · refine ⟨?_, fun α' _ ↦ ?_⟩
        · rw [twoDimTrajWeights]
          exact isAffineWeight_single_zero _
        · have h0 :
              affineComb
                (fun j ↦ andersonResidual (fun v ↦ twoDimHalfOp v + !₂[1, 2])
                  (andersonWindow twoDimTrajSeq 1 (n + 2) j))
                (twoDimTrajWeights (n + 2)) = 0 := by
            rw [twoDimTrajWeights, affineComb_single_zero]
            ext i
            fin_cases i <;>
              · simp [andersonWindow_apply, twoDimTrajSeq, andersonResidual_apply,
                  twoDimHalfOp_apply]
                norm_num
          rw [h0, formNorm_zero]
          exact formNorm_nonneg _ _
      · rw [twoDimTrajWeights, andersonStep_single_zero_one]
        ext i
        fin_cases i <;>
          · simp [andersonWindow_apply, twoDimTrajSeq, twoDimHalfOp_apply]
            norm_num

/-- Positive linear-contraction convergence witness on `EuclideanSpace ℝ (Fin 2)`: for
$T = \frac{1}{2} I$ ($\|T\| < 1$) and shift $a = (1, 2)$, there exists an explicit undamped
depth-$1$ Anderson trajectory converging to the unique fixed point $x^* = (2, 4)$ with
$\limsup_k \|x_k - x^*\|^{1/k} \le \|T\|$. -/
theorem exists_linear_contraction_witness_euclideanSpace :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (a xStar : EuclideanSpace ℝ (Fin 2)) (u : ℕ → EuclideanSpace ℝ (Fin 2))
      (α : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ),
      ‖T‖ < 1 ∧ T xStar + a = xStar ∧
      IsAndersonTrajectory (innerₗ (EuclideanSpace ℝ (Fin 2))) (fun v ↦ T v + a) 1
        (fun _ ↦ 1) u α ∧
      Tendsto u atTop (𝓝 xStar) ∧
      limsup (fun k : ℕ ↦ ‖u k - xStar‖ ^ ((1 : ℝ) / (k : ℝ))) atTop ≤ ‖T‖ := by
  have hFix : twoDimHalfOp !₂[2, 4] + !₂[1, 2] = !₂[2, 4] := by
    ext i
    fin_cases i <;>
      · simp [twoDimHalfOp_apply]
        norm_num
  exact ⟨twoDimHalfOp, !₂[1, 2], !₂[2, 4], twoDimTrajSeq, twoDimTrajWeights,
    norm_twoDimHalfOp_lt_one, hFix, isAndersonTrajectory_twoDimHalfOp,
    isAndersonTrajectory_twoDimHalfOp.tendsto_fixedPt_of_opNorm_lt_one
      norm_twoDimHalfOp_lt_one hFix,
    isAndersonTrajectory_twoDimHalfOp.limsup_root_rate_le_of_opNorm_lt_one
      norm_twoDimHalfOp_lt_one hFix⟩

end AffineInvarianceWitnesses
