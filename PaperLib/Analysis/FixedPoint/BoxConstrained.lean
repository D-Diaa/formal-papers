module

public import PaperLib.Analysis.FixedPoint.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# Box-Constrained Anderson Acceleration and Obtuse-Angle Geometry

This module develops the box-constrained ($\ell^\infty$-bounded) Anderson acceleration
least-squares theory, compactness existence, first-order variational characterization,
obtuse-angle / Property (P1) descent geometry, and translation-invariant trajectories:

- `IsBoundedAndersonMinimizer`, `exists_isBoundedAndersonMinimizer`, `boundedAndersonMinimizer`:
  box-constrained affine least-squares minimization over
  $\{\alpha \in \mathbb{R}^{m+1} \mid \sum_j \alpha_j = 1,\; |\alpha_j| \le C_0\}$,
  compactness existence when $C_0 \ge 1$, variational inequality characterization, and
  uniqueness under linearly independent residual differences.
- Obtuse-angle / Property (P1) bounds: $B(y, w_0 - y) \ge 0$ and $\|y\|_B^2 \le B(y, w_0)$ for
  $y = \sum_j \alpha_j w_j$ whenever $C_0 \ge 1$, specializing on real inner-product spaces to
  $\|y\| \le \|w_0\|$, $\|y\|^2 + \|w_0 - y\|^2 \le \|w_0\|^2$,
  $\langle y, w_0 - y \rangle \ge 0$, and $\angle(0, y, w_0) \ge \pi / 2$.
- `IsBoundedAndersonTrajectory`, `IsBoundedAndersonTrajectory.comp_shift`: full sliding-window
  box-constrained Anderson trajectories and exact shift invariance under translations
  $q_1(x) = f(x) + x \mapsto q_2(x) = f(x - b) + x$.

## Main declarations

- `IsBoundedAndersonMinimizer`, `isBoundedAndersonMinimizer_iff`,
  `exists_isBoundedAndersonMinimizer`, `boundedAndersonMinimizer`,
  `isBoundedAndersonMinimizer_iff_variational`,
  `IsBoundedAndersonMinimizer.eq_of_linearIndependent`,
  `existsUnique_isBoundedAndersonMinimizer_of_linearIndependent`
- `apply_sub_affineComb_nonneg_of_isBoundedAndersonMinimizer`,
  `formNorm_affineComb_sq_le_apply_zero_of_isBoundedAndersonMinimizer`,
  `norm_sq_add_norm_sub_sq_le_of_isBoundedAndersonMinimizer`,
  `pi_div_two_le_innerAngle_neg_sub_of_isBoundedAndersonMinimizer`,
  `pi_div_two_le_euclideanAngle_of_isBoundedAndersonMinimizer`
- `IsBoundedAndersonTrajectory`, `isBoundedAndersonTrajectory_iff`,
  `isBoundedAndersonTrajectory_comp_shift_iff`, `IsBoundedAndersonTrajectory.comp_shift`,
  `IsBoundedAndersonTrajectory.shift`
-/

@[expose] public section

section BoundedAndersonMinimizer

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Box-constrained Anderson least-squares optimality: $\alpha$ is a unit-sum affine weight
satisfying $|\alpha_j| \le C_0$ for all $j$, and minimizes $\|\sum_{j=0}^{m} \alpha_j w_j\|_B$
among all unit-sum weights $\alpha'$ with $|\alpha'_j| \le C_0$ for all $j$. -/
def IsBoundedAndersonMinimizer (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (C₀ : ℝ) {m : ℕ}
    (w : Fin (m + 1) → E) (α : Fin (m + 1) → ℝ) : Prop :=
  IsAffineWeight α ∧ (∀ j : Fin (m + 1), |α j| ≤ C₀) ∧
    ∀ α' : Fin (m + 1) → ℝ, IsAffineWeight α' → (∀ j : Fin (m + 1), |α' j| ≤ C₀) →
      formNorm B (affineComb w α) ≤ formNorm B (affineComb w α')

/-- Defining equivalence unfolding `IsBoundedAndersonMinimizer`. -/
@[simp, grind =]
lemma isBoundedAndersonMinimizer_iff {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {C₀ : ℝ} {m : ℕ}
    {w : Fin (m + 1) → E} {α : Fin (m + 1) → ℝ} :
    IsBoundedAndersonMinimizer B C₀ w α ↔
      IsAffineWeight α ∧ (∀ j : Fin (m + 1), |α j| ≤ C₀) ∧
        ∀ α' : Fin (m + 1) → ℝ, IsAffineWeight α' → (∀ j : Fin (m + 1), |α' j| ≤ C₀) →
          formNorm B (affineComb w α) ≤ formNorm B (affineComb w α') :=
  Iff.rfl

private lemma abs_pi_single_one_le {m : ℕ} {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (k j : Fin (m + 1)) :
    |(Pi.single k (1 : ℝ) : Fin (m + 1) → ℝ) j| ≤ C₀ := by
  by_cases hjk : j = k
  · subst hjk
    simpa using hC₀
  · simp only [Pi.single_eq_of_ne hjk, abs_zero]
    linarith

namespace IsBoundedAndersonMinimizer

/-- Every box-constrained Anderson minimizer satisfies the unit-sum condition `IsAffineWeight`. -/
lemma isAffineWeight {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {C₀ : ℝ} {m : ℕ} {w : Fin (m + 1) → E}
    {α : Fin (m + 1) → ℝ} (hα : IsBoundedAndersonMinimizer B C₀ w α) : IsAffineWeight α :=
  hα.1

/-- Every coordinate of a box-constrained Anderson minimizer satisfies $|\alpha_j| \le C_0$. -/
lemma abs_le {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {C₀ : ℝ} {m : ℕ} {w : Fin (m + 1) → E}
    {α : Fin (m + 1) → ℝ} (hα : IsBoundedAndersonMinimizer B C₀ w α) (j : Fin (m + 1)) :
    |α j| ≤ C₀ :=
  hα.2.1 j

/-- Optimality of a box-constrained Anderson minimizer against any competing box-bounded affine
weight $\alpha'$. -/
lemma formNorm_le {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {C₀ : ℝ} {m : ℕ} {w : Fin (m + 1) → E}
    {α α' : Fin (m + 1) → ℝ} (hα : IsBoundedAndersonMinimizer B C₀ w α) (hα' : IsAffineWeight α')
    (hbd' : ∀ j : Fin (m + 1), |α' j| ≤ C₀) :
    formNorm B (affineComb w α) ≤ formNorm B (affineComb w α') :=
  hα.2.2 α' hα' hbd'

/-- $\ell^1$-bound on the weight vector of a box-constrained Anderson minimizer:
$\sum_{j=0}^{m} |\alpha_j| \le (m + 1) C_0$. -/
lemma sum_abs_le {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {C₀ : ℝ} {m : ℕ} {w : Fin (m + 1) → E}
    {α : Fin (m + 1) → ℝ} (hα : IsBoundedAndersonMinimizer B C₀ w α) :
    ∑ j : Fin (m + 1), |α j| ≤ ((m : ℝ) + 1) * C₀ := by
  have hsum : ∑ j : Fin (m + 1), |α j| ≤ ∑ _j : Fin (m + 1), C₀ :=
    Finset.sum_le_sum fun j _ ↦ hα.abs_le j
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] using hsum

/-- When $C_0 \ge 1$, a box-constrained Anderson minimizer has norm at most $\|w_k\|_B$ for every
index $k$. -/
lemma formNorm_affineComb_le_apply {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {m : ℕ}
    {w : Fin (m + 1) → E} {α : Fin (m + 1) → ℝ} (hα : IsBoundedAndersonMinimizer B C₀ w α)
    (k : Fin (m + 1)) :
    formNorm B (affineComb w α) ≤ formNorm B (w k) := by
  have hle := hα.formNorm_le (isAffineWeight_single k) (abs_pi_single_one_le hC₀ k)
  rwa [affineComb_single] at hle

/-- When $C_0 \ge 1$, a box-constrained Anderson minimizer does no worse than the latest residual
$w_0$: $\|\sum_j \alpha_j w_j\|_B \le \|w_0\|_B$. -/
lemma formNorm_affineComb_le_zero {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {m : ℕ}
    {w : Fin (m + 1) → E} {α : Fin (m + 1) → ℝ} (hα : IsBoundedAndersonMinimizer B C₀ w α) :
    formNorm B (affineComb w α) ≤ formNorm B (w 0) :=
  hα.formNorm_affineComb_le_apply hC₀ 0

/-- When $C_0 \ge 1$, any box-constrained Anderson minimizer has optimization gain
$\mathrm{andersonGain}(B, w, \alpha) \le 1$. -/
lemma andersonGain_le_one {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {m : ℕ}
    {w : Fin (m + 1) → E} {α : Fin (m + 1) → ℝ} (hα : IsBoundedAndersonMinimizer B C₀ w α) :
    andersonGain B w α ≤ 1 :=
  andersonGain_le_one_of_le (hα.formNorm_affineComb_le_zero hC₀)

end IsBoundedAndersonMinimizer

/-- Any unconstrained Anderson minimizer whose entries satisfy $|\alpha_j| \le C_0$ is a
box-constrained Anderson minimizer with bound $C_0$. -/
lemma IsAndersonMinimizer.isBoundedAndersonMinimizer {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {C₀ : ℝ} {m : ℕ}
    {w : Fin (m + 1) → E} {α : Fin (m + 1) → ℝ} (hα : IsAndersonMinimizer B w α)
    (hbd : ∀ j : Fin (m + 1), |α j| ≤ C₀) :
    IsBoundedAndersonMinimizer B C₀ w α :=
  ⟨hα.isAffineWeight, hbd, fun _ hα' _ ↦ hα.formNorm_le hα'⟩

/-- On $\mathbb{R}$ with $B(x, y) = x y$ and box bound $C_0 = 1$, the weight $(0, 1)$ is a
box-constrained Anderson minimizer for $w = (1, 0)$. -/
lemma isBoundedAndersonMinimizer_real_pair :
    IsBoundedAndersonMinimizer (LinearMap.mul ℝ ℝ) 1 ![(1 : ℝ), 0] ![0, 1] :=
  isAndersonMinimizer_real_pair.isBoundedAndersonMinimizer fun j ↦ by
    fin_cases j <;> norm_num

/-- Positive non-vacuity witness for `IsBoundedAndersonMinimizer` on $\mathbb{R}$. -/
lemma exists_isBoundedAndersonMinimizer_real :
    ∃ α : Fin 2 → ℝ, IsBoundedAndersonMinimizer (LinearMap.mul ℝ ℝ) 1 ![(1 : ℝ), 0] α :=
  ⟨![0, 1], isBoundedAndersonMinimizer_real_pair⟩

/-- Non-tautology witness: on $\mathbb{R}$ with $C_0 = 1$, the feasible weight $(1, 0)$ fails
`IsBoundedAndersonMinimizer` for $w = (1, 0)$. -/
lemma not_isBoundedAndersonMinimizer_real_pair :
    ¬ IsBoundedAndersonMinimizer (LinearMap.mul ℝ ℝ) 1 ![(1 : ℝ), 0] ![1, 0] := by
  intro h
  have hle := h.formNorm_le isBoundedAndersonMinimizer_real_pair.isAffineWeight
    isBoundedAndersonMinimizer_real_pair.abs_le
  have h1 : affineComb ![(1 : ℝ), 0] ![1, 0] = 1 := by simp [affineComb_def, Fin.sum_univ_two]
  have h0 : affineComb ![(1 : ℝ), 0] ![0, 1] = 0 := by simp [affineComb_def, Fin.sum_univ_two]
  rw [h1, h0, formNorm_zero, formNorm_def] at hle
  norm_num at hle

/-- Negative non-tautology witness for `IsBoundedAndersonMinimizer`. -/
lemma exists_not_isBoundedAndersonMinimizer :
    ∃ α : Fin 2 → ℝ, ¬ IsBoundedAndersonMinimizer (LinearMap.mul ℝ ℝ) 1 ![(1 : ℝ), 0] α :=
  ⟨![1, 0], not_isBoundedAndersonMinimizer_real_pair⟩

end BoundedAndersonMinimizer

section BoundedAndersonExistenceAndVariational

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Unconditional compactness existence of a box-constrained Anderson minimizer for every
inner-product form $B$, box bound $C_0 \ge 1$, depth $m \in \mathbb{N}$, and vector window
$w : \mathrm{Fin}(m + 1) \to E$, without any completeness or finite-dimensionality assumption on
$E$. -/
theorem exists_isBoundedAndersonMinimizer {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {m : ℕ} (w : Fin (m + 1) → E) :
    ∃ α : Fin (m + 1) → ℝ, IsBoundedAndersonMinimizer B C₀ w α := by
  let box : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-C₀) C₀
  let hyp : Set (Fin (m + 1) → ℝ) := {α | ∑ j : Fin (m + 1), α j = 1}
  let S : Set (Fin (m + 1) → ℝ) := hyp ∩ box
  have hbox_compact : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hhyp_closed : IsClosed hyp :=
    isClosed_eq (continuous_finsetSum _ fun j _ ↦ continuous_apply j) continuous_const
  have hS_compact : IsCompact S := hbox_compact.inter_left hhyp_closed
  have hS_mem_iff : ∀ α, α ∈ S ↔ IsAffineWeight α ∧ ∀ j : Fin (m + 1), |α j| ≤ C₀ := by
    intro α
    simp only [S, hyp, box, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ_pi,
      Set.mem_Icc, _root_.abs_le, isAffineWeight_iff]
  have hS_nonempty : S.Nonempty :=
    ⟨Pi.single 0 1, (hS_mem_iff _).mpr ⟨isAffineWeight_single_zero m, abs_pi_single_one_le hC₀ 0⟩⟩
  let q : (Fin (m + 1) → ℝ) → ℝ := fun α ↦ B (affineComb w α) (affineComb w α)
  have hq_eq : ∀ α, q α = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), α i * α j * B (w i) (w j) := by
    intro α
    simp only [q, affineComb_def, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hB.symm (w j) (w i)]; ring
  have hq_cont : Continuous q := by
    rw [funext hq_eq]
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    exact ((continuous_apply i).mul (continuous_apply j)).mul continuous_const
  obtain ⟨α, hαS, hmin⟩ := hS_compact.exists_isMinOn hS_nonempty hq_cont.continuousOn
  obtain ⟨hα_aff, hα_bd⟩ := (hS_mem_iff α).mp hαS
  refine ⟨α, hα_aff, hα_bd, fun α' hα' hbd' ↦ ?_⟩
  have hsq : formNorm B (affineComb w α) ^ 2 ≤ formNorm B (affineComb w α') ^ 2 := by
    rw [formNorm_sq hB, formNorm_sq hB]
    exact hmin ((hS_mem_iff α').mpr ⟨hα', hbd'⟩)
  exact nonneg_le_nonneg_of_sq_le_sq (formNorm_nonneg B _) (by simpa [sq] using hsq)

/-- Canonical choice of a box-constrained Anderson minimizer associated to an inner-product form
$B$, box bound $C_0 \ge 1$, and residual window $w$. -/
noncomputable def boundedAndersonMinimizer {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {m : ℕ} (w : Fin (m + 1) → E) : Fin (m + 1) → ℝ :=
  Classical.choose (exists_isBoundedAndersonMinimizer hB hC₀ w)

/-- Explicit formula unfolding `boundedAndersonMinimizer` to `Classical.choose` applied to
`exists_isBoundedAndersonMinimizer`. -/
lemma boundedAndersonMinimizer_def {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {m : ℕ} (w : Fin (m + 1) → E) :
    boundedAndersonMinimizer hB hC₀ w =
      Classical.choose (exists_isBoundedAndersonMinimizer hB hC₀ w) :=
  rfl

/-- `boundedAndersonMinimizer` satisfies `IsBoundedAndersonMinimizer`. -/
lemma boundedAndersonMinimizer_spec {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {m : ℕ} (w : Fin (m + 1) → E) :
    IsBoundedAndersonMinimizer B C₀ w (boundedAndersonMinimizer hB hC₀ w) :=
  Classical.choose_spec (exists_isBoundedAndersonMinimizer hB hC₀ w)

/-- `boundedAndersonMinimizer` is a unit-sum affine weight. -/
lemma isAffineWeight_boundedAndersonMinimizer {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {m : ℕ} (w : Fin (m + 1) → E) :
    IsAffineWeight (boundedAndersonMinimizer hB hC₀ w) :=
  (boundedAndersonMinimizer_spec hB hC₀ w).isAffineWeight

/-- The entries of `boundedAndersonMinimizer` sum to $1$. -/
@[simp, grind =]
lemma sum_boundedAndersonMinimizer_eq_one {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {m : ℕ} (w : Fin (m + 1) → E) :
    ∑ j : Fin (m + 1), boundedAndersonMinimizer hB hC₀ w j = 1 :=
  isAffineWeight_iff.mp (isAffineWeight_boundedAndersonMinimizer hB hC₀ w)

/-- Every coordinate of `boundedAndersonMinimizer` satisfies $|\alpha_j| \le C_0$. -/
lemma abs_boundedAndersonMinimizer_le {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {m : ℕ} (w : Fin (m + 1) → E) (j : Fin (m + 1)) :
    |boundedAndersonMinimizer hB hC₀ w j| ≤ C₀ :=
  (boundedAndersonMinimizer_spec hB hC₀ w).abs_le j

/-- First-order variational inequality characterization of box-constrained Anderson minimizers
under an inner-product form $B$: $\alpha$ minimizes $\|\sum_j \alpha_j w_j\|_B$ over unit-sum
weights with $|\alpha'_j| \le C_0$ if and only if $\sum_j \alpha_j = 1$, $|\alpha_j| \le C_0$ for
all $j$, and $B(\sum_j \alpha_j w_j, \sum_j \alpha'_j w_j - \sum_j \alpha_j w_j) \ge 0$ for all
competing box-bounded affine weights $\alpha'$. -/
theorem isBoundedAndersonMinimizer_iff_variational {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {C₀ : ℝ} {m : ℕ} {w : Fin (m + 1) → E} {α : Fin (m + 1) → ℝ} :
    IsBoundedAndersonMinimizer B C₀ w α ↔
      IsAffineWeight α ∧ (∀ j : Fin (m + 1), |α j| ≤ C₀) ∧
        ∀ α' : Fin (m + 1) → ℝ, IsAffineWeight α' → (∀ j : Fin (m + 1), |α' j| ≤ C₀) →
          0 ≤ B (affineComb w α) (affineComb w α' - affineComb w α) := by
  constructor
  · rintro ⟨hα, hbd, hmin⟩
    refine ⟨hα, hbd, fun α' hα' hbd' ↦ ?_⟩
    set r := affineComb w α
    set d := affineComb w α' - affineComb w α
    by_contra hneg
    push Not at hneg
    have hd_ne : d ≠ 0 := by intro hd0; rw [hd0, map_zero] at hneg; exact lt_irrefl 0 hneg
    have hdd_pos : 0 < B d d := hB.apply_self_pos hd_ne
    let t : ℝ := min 1 (-B r d / B d d)
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hneg) hdd_pos)
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_le_ratio : t ≤ -B r d / B d d := min_le_right _ _
    let αt : Fin (m + 1) → ℝ := (1 - t) • α + t • α'
    have hαt_aff : IsAffineWeight αt := by
      rw [isAffineWeight_iff]
      simp only [αt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, isAffineWeight_iff.mp hα, isAffineWeight_iff.mp hα']
      ring
    have hαt_bd : ∀ j : Fin (m + 1), |αt j| ≤ C₀ := fun j ↦ by
      have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht_le_one
      have h2 : 0 ≤ t := ht_pos.le
      calc
        |αt j| = |(1 - t) * α j + t * α' j| := by simp [αt]
        _ ≤ |(1 - t) * α j| + |t * α' j| := abs_add_le _ _
        _ = (1 - t) * |α j| + t * |α' j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
        _ ≤ (1 - t) * C₀ + t * C₀ := by
          gcongr
          · exact hbd j
          · exact hbd' j
        _ = C₀ := by ring
    have hcomb : affineComb w αt = r + t • d := by
      simp only [affineComb_def, αt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
        Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
      dsimp only [r, d]
      simp only [affineComb_def, sub_smul, one_smul, smul_sub]
      abel
    have hle_sq : formNorm B r ^ 2 ≤ formNorm B (r + t • d) ^ 2 :=
      pow_le_pow_left₀ (formNorm_nonneg B r) (by simpa [hcomb] using hmin αt hαt_aff hαt_bd) 2
    rw [formNorm_add_sq hB, formNorm_smul, mul_pow, sq_abs, formNorm_sq hB d] at hle_sq
    simp only [map_smul, smul_eq_mul] at hle_sq
    have htd : t * B d d ≤ -B r d := (le_div_iff₀ hdd_pos).mp ht_le_ratio
    have hquad_neg : 2 * (t * B r d) + t ^ 2 * B d d < 0 := by
      have h1 : t * (2 * B r d + t * B d d) < 0 := mul_neg_of_pos_of_neg ht_pos (by linarith)
      linarith [show 2 * (t * B r d) + t ^ 2 * B d d = t * (2 * B r d + t * B d d) by ring]
    linarith
  · rintro ⟨hα, hbd, hvi⟩
    refine ⟨hα, hbd, fun α' hα' hbd' ↦ ?_⟩
    have hdecomp : affineComb w α' = affineComb w α + (affineComb w α' - affineComb w α) := by abel
    have hsq : formNorm B (affineComb w α) ^ 2 ≤ formNorm B (affineComb w α') ^ 2 := by
      conv_rhs => rw [hdecomp]
      rw [formNorm_add_sq hB]
      linarith [hvi α' hα' hbd', sq_nonneg (formNorm B (affineComb w α' - affineComb w α))]
    exact nonneg_le_nonneg_of_sq_le_sq (formNorm_nonneg B _) (by simpa [sq] using hsq)

/-- Uniqueness of the box-constrained Anderson minimizer when the residual differences
$i \mapsto w_0 - w_{i+1}$ are linearly independent over $\mathbb{R}$. -/
theorem IsBoundedAndersonMinimizer.eq_of_linearIndependent {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {C₀ : ℝ} {m : ℕ} {w : Fin (m + 1) → E}
    (hli : LinearIndependent ℝ (fun i : Fin m ↦ w 0 - w i.succ))
    {α₁ α₂ : Fin (m + 1) → ℝ} (hα₁ : IsBoundedAndersonMinimizer B C₀ w α₁)
    (hα₂ : IsBoundedAndersonMinimizer B C₀ w α₂) : α₁ = α₂ := by
  obtain ⟨hw₁, hbd₁, hvi₁⟩ := (isBoundedAndersonMinimizer_iff_variational hB).mp hα₁
  obtain ⟨hw₂, hbd₂, hvi₂⟩ := (isBoundedAndersonMinimizer_iff_variational hB).mp hα₂
  set v₁ := affineComb w α₁
  set v₂ := affineComb w α₂
  have hself_nonpos : B (v₁ - v₂) (v₁ - v₂) ≤ 0 := by
    have hcalc : B (v₁ - v₂) (v₁ - v₂) = -B v₁ (v₂ - v₁) - B v₂ (v₁ - v₂) := by
      simp only [map_sub, LinearMap.sub_apply]; ring
    linarith [hvi₁ α₂ hw₂ hbd₂, hvi₂ α₁ hw₁ hbd₁]
  have hcomb_eq : affineComb w α₁ = affineComb w α₂ :=
    sub_eq_zero.mp <| hB.apply_self_eq_zero_iff.mp
      (le_antisymm hself_nonpos (hB.apply_self_nonneg _))
  exact eq_of_affineComb_eq_of_linearIndependent hw₁ hw₂ hcomb_eq hli

/-- Existence and uniqueness of the box-constrained Anderson minimizer when $C_0 \ge 1$ and the
residual differences $i \mapsto w_0 - w_{i+1}$ are linearly independent over $\mathbb{R}$. -/
theorem existsUnique_isBoundedAndersonMinimizer_of_linearIndependent {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {m : ℕ} {w : Fin (m + 1) → E}
    (hli : LinearIndependent ℝ (fun i : Fin m ↦ w 0 - w i.succ)) :
    ∃! α : Fin (m + 1) → ℝ, IsBoundedAndersonMinimizer B C₀ w α :=
  ⟨boundedAndersonMinimizer hB hC₀ w, boundedAndersonMinimizer_spec hB hC₀ w,
    fun _ hα ↦ hα.eq_of_linearIndependent hB hli (boundedAndersonMinimizer_spec hB hC₀ w)⟩

end BoundedAndersonExistenceAndVariational

section ObtuseAnglePropertyP1

section BilinearForm

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Property (P1) in an arbitrary inner-product form $B$: when $C_0 \ge 1$ and $\alpha$ is a
box-constrained Anderson minimizer for $(B, C_0, w)$ with $y = \sum_{j=0}^{m} \alpha_j w_j$,
testing against $e_0$ yields $B(y, w_0 - y) \ge 0$. -/
theorem apply_sub_affineComb_nonneg_of_isBoundedAndersonMinimizer
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {m : ℕ} {w : Fin (m + 1) → E} {α : Fin (m + 1) → ℝ}
    (hα : IsBoundedAndersonMinimizer B C₀ w α) :
    0 ≤ B (affineComb w α) (w 0 - affineComb w α) := by
  have hvi := ((isBoundedAndersonMinimizer_iff_variational hB).mp hα).2.2
    (Pi.single 0 1) (isAffineWeight_single_zero m) (abs_pi_single_one_le hC₀ 0)
  rwa [affineComb_single_zero] at hvi

/-- Equivalent nonpositive-inner-product form of Property (P1): $B(y, y - w_0) \le 0$ for
$y = \sum_{j=0}^{m} \alpha_j w_j$ when $C_0 \ge 1$. -/
theorem apply_affineComb_sub_nonpos_of_isBoundedAndersonMinimizer
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {m : ℕ} {w : Fin (m + 1) → E} {α : Fin (m + 1) → ℝ}
    (hα : IsBoundedAndersonMinimizer B C₀ w α) :
    B (affineComb w α) (affineComb w α - w 0) ≤ 0 := by
  have h := apply_sub_affineComb_nonneg_of_isBoundedAndersonMinimizer hB hC₀ hα
  rw [← neg_sub (affineComb w α) (w 0), map_neg] at h
  linarith

/-- Quadratic projection inequality of Property (P1): when $C_0 \ge 1$, every box-constrained
Anderson minimizer satisfies $\|y\|_B^2 \le B(y, w_0)$ for $y = \sum_{j=0}^{m} \alpha_j w_j$. -/
theorem formNorm_affineComb_sq_le_apply_zero_of_isBoundedAndersonMinimizer
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {m : ℕ} {w : Fin (m + 1) → E} {α : Fin (m + 1) → ℝ}
    (hα : IsBoundedAndersonMinimizer B C₀ w α) :
    formNorm B (affineComb w α) ^ 2 ≤ B (affineComb w α) (w 0) := by
  have h := apply_sub_affineComb_nonneg_of_isBoundedAndersonMinimizer hB hC₀ hα
  rw [map_sub] at h
  rw [formNorm_sq hB]
  linarith

/-- Obtuse-angle Pythagorean inequality in `formNorm`: when $C_0 \ge 1$, every box-constrained
Anderson minimizer satisfies $\|y\|_B^2 + \|w_0 - y\|_B^2 \le \|w_0\|_B^2$ for
$y = \sum_{j=0}^{m} \alpha_j w_j$. -/
theorem formNorm_sq_add_formNorm_sub_sq_le_of_isBoundedAndersonMinimizer
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {m : ℕ} {w : Fin (m + 1) → E} {α : Fin (m + 1) → ℝ}
    (hα : IsBoundedAndersonMinimizer B C₀ w α) :
    formNorm B (affineComb w α) ^ 2 + formNorm B (w 0 - affineComb w α) ^ 2 ≤
      formNorm B (w 0) ^ 2 := by
  have hnonneg := apply_sub_affineComb_nonneg_of_isBoundedAndersonMinimizer hB hC₀ hα
  rw [formNorm_sub_sq hB, hB.symm (w 0) (affineComb w α), formNorm_sq hB (affineComb w α)]
  rw [map_sub] at hnonneg
  linarith

end BilinearForm

section InnerProductSpace

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Property (P1) norm bound in a real inner-product space $H$: when $C_0 \ge 1$, every
box-constrained Anderson minimizer for `innerₗ H` satisfies
$\|\sum_j \alpha_j w_j\| \le \|w_0\|$. -/
theorem norm_affineComb_le_norm_zero_of_isBoundedAndersonMinimizer {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {m : ℕ} {w : Fin (m + 1) → H} {α : Fin (m + 1) → ℝ}
    (hα : IsBoundedAndersonMinimizer (innerₗ H) C₀ w α) :
    ‖affineComb w α‖ ≤ ‖w 0‖ := by
  simpa [formNorm_innerₗ] using hα.formNorm_affineComb_le_zero hC₀

/-- Property (P1) inner-product inequality in a real inner-product space $H$: when $C_0 \ge 1$,
every box-constrained Anderson minimizer for `innerₗ H` satisfies
$\langle y, w_0 - y \rangle \ge 0$ where $y = \sum_{j=0}^{m} \alpha_j w_j$. -/
theorem inner_affineComb_sub_nonneg_of_isBoundedAndersonMinimizer {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {m : ℕ} {w : Fin (m + 1) → H} {α : Fin (m + 1) → ℝ}
    (hα : IsBoundedAndersonMinimizer (innerₗ H) C₀ w α) :
    0 ≤ ⟪affineComb w α, w 0 - affineComb w α⟫_ℝ :=
  apply_sub_affineComb_nonneg_of_isBoundedAndersonMinimizer (isInnerProductForm_innerₗ H) hC₀ hα

/-- Property (P1) complementary inner-product inequality in a real inner-product space $H$:
$\langle y, y - w_0 \rangle \le 0$ for $y = \sum_{j=0}^{m} \alpha_j w_j$ when $C_0 \ge 1$. -/
theorem inner_affineComb_sub_nonpos_of_isBoundedAndersonMinimizer {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {m : ℕ} {w : Fin (m + 1) → H} {α : Fin (m + 1) → ℝ}
    (hα : IsBoundedAndersonMinimizer (innerₗ H) C₀ w α) :
    ⟪affineComb w α, affineComb w α - w 0⟫_ℝ ≤ 0 :=
  apply_affineComb_sub_nonpos_of_isBoundedAndersonMinimizer (isInnerProductForm_innerₗ H) hC₀ hα

/-- Obtuse-angle Pythagorean inequality in a real inner-product space $H$:
$\|y\|^2 + \|w_0 - y\|^2 \le \|w_0\|^2$ for $y = \sum_{j=0}^{m} \alpha_j w_j$ when
$C_0 \ge 1$. -/
theorem norm_sq_add_norm_sub_sq_le_of_isBoundedAndersonMinimizer {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {m : ℕ} {w : Fin (m + 1) → H} {α : Fin (m + 1) → ℝ}
    (hα : IsBoundedAndersonMinimizer (innerₗ H) C₀ w α) :
    ‖affineComb w α‖ ^ 2 + ‖w 0 - affineComb w α‖ ^ 2 ≤ ‖w 0‖ ^ 2 := by
  simpa [formNorm_innerₗ] using
    formNorm_sq_add_formNorm_sub_sq_le_of_isBoundedAndersonMinimizer
      (isInnerProductForm_innerₗ H) hC₀ hα

/-- Obtuse-angle characterization of Property (P1) via `InnerProductGeometry.angle`: for
$y = \sum_{j=0}^{m} \alpha_j w_j$ and $C_0 \ge 1$, the undirected angle between $-y$ and
$w_0 - y$ is at least $\pi / 2$. -/
theorem pi_div_two_le_innerAngle_neg_sub_of_isBoundedAndersonMinimizer {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {m : ℕ} {w : Fin (m + 1) → H} {α : Fin (m + 1) → ℝ}
    (hα : IsBoundedAndersonMinimizer (innerₗ H) C₀ w α) :
    Real.pi / 2 ≤ InnerProductGeometry.angle (-affineComb w α) (w 0 - affineComb w α) := by
  rw [← InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle, inner_neg_left, neg_nonpos]
  exact inner_affineComb_sub_nonneg_of_isBoundedAndersonMinimizer hC₀ hα

/-- Obtuse-angle characterization of Property (P1) via `InnerProductGeometry.angle`: for
$y = \sum_{j=0}^{m} \alpha_j w_j$ and $C_0 \ge 1$, the undirected angle between $y$ and
$y - w_0$ is at least $\pi / 2$. -/
theorem pi_div_two_le_innerAngle_sub_of_isBoundedAndersonMinimizer {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {m : ℕ} {w : Fin (m + 1) → H} {α : Fin (m + 1) → ℝ}
    (hα : IsBoundedAndersonMinimizer (innerₗ H) C₀ w α) :
    Real.pi / 2 ≤ InnerProductGeometry.angle (affineComb w α) (affineComb w α - w 0) :=
  InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mp
    (inner_affineComb_sub_nonpos_of_isBoundedAndersonMinimizer hC₀ hα)

/-- Obtuse-angle characterization of Property (P1) via `EuclideanGeometry.angle`: for
$y = \sum_{j=0}^{m} \alpha_j w_j$ and $C_0 \ge 1$, the angle $\angle(0, y, w_0)$ at $y$ is at
least $\pi / 2$ unconditionally (including degenerate cases $y = 0$ or $y = w_0$). -/
theorem pi_div_two_le_euclideanAngle_of_isBoundedAndersonMinimizer {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {m : ℕ} {w : Fin (m + 1) → H} {α : Fin (m + 1) → ℝ}
    (hα : IsBoundedAndersonMinimizer (innerₗ H) C₀ w α) :
    Real.pi / 2 ≤ EuclideanGeometry.angle (0 : H) (affineComb w α) (w 0) := by
  simpa [EuclideanGeometry.angle, vsub_eq_sub] using
    pi_div_two_le_innerAngle_neg_sub_of_isBoundedAndersonMinimizer hC₀ hα

end InnerProductSpace

end ObtuseAnglePropertyP1

section BoundedAndersonTrajectory

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Full depth-$m$ box-constrained Anderson acceleration trajectory predicate for an operator
$G : E \to E$, bilinear form $B$, box bound $C_0$, damping sequence
$\beta : \mathbb{N} \to \mathbb{R}$, iterates $u : \mathbb{N} \to E$, and weight sequence
$\alpha_k : \mathrm{Fin}(\min(k, m) + 1) \to \mathbb{R}$: $u_1 = G(u_0)$, and for every $k \ge 1$,
$\alpha_k$ satisfies `IsBoundedAndersonMinimizer B C₀` on the windowed residuals and $u_{k+1}$ is
updated by `andersonStep`. -/
def IsBoundedAndersonTrajectory (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (C₀ : ℝ) (G : E → E) (m : ℕ)
    (β : ℕ → ℝ) (u : ℕ → E) (α : ∀ k : ℕ, Fin (min k m + 1) → ℝ) : Prop :=
  u 1 = G (u 0) ∧
    ∀ k : ℕ, 1 ≤ k →
      IsBoundedAndersonMinimizer B C₀
          (fun j ↦ andersonResidual G (andersonWindow u m k j)) (α k) ∧
        u (k + 1) = andersonStep G (andersonWindow u m k) (α k) (β k)

/-- Defining equivalence unfolding `IsBoundedAndersonTrajectory`. -/
@[simp, grind =]
lemma isBoundedAndersonTrajectory_iff {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {C₀ : ℝ} {G : E → E} {m : ℕ}
    {β : ℕ → ℝ} {u : ℕ → E} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ} :
    IsBoundedAndersonTrajectory B C₀ G m β u α ↔
      u 1 = G (u 0) ∧
        ∀ k : ℕ, 1 ≤ k →
          IsBoundedAndersonMinimizer B C₀
              (fun j ↦ andersonResidual G (andersonWindow u m k j)) (α k) ∧
            u (k + 1) = andersonStep G (andersonWindow u m k) (α k) (β k) :=
  Iff.rfl

private noncomputable def boundedHalvingTrajectorySeq : ℕ → ℝ
  | 0 => 2
  | 1 => -1
  | _ + 2 => 0

private noncomputable def boundedHalvingTrajectoryWeights : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ
  | 0 => Pi.single 0 1
  | 1 => ![2 / 3, 1 / 3]
  | _ + 2 => Pi.single 0 1

private lemma isBoundedAndersonTrajectory_halving :
    IsBoundedAndersonTrajectory (LinearMap.mul ℝ ℝ) 1 (fun x : ℝ ↦ -x / 2) 1 (fun _ ↦ 1)
      boundedHalvingTrajectorySeq boundedHalvingTrajectoryWeights := by
  refine ⟨by norm_num [boundedHalvingTrajectorySeq], fun k _ ↦ ?_⟩
  match k with
  | 1 =>
    have hm : 2 = min 1 1 + 1 := by simp
    have hf0 : finCongr hm 0 = 0 := rfl
    have hf1 : finCongr hm 1 = 1 := rfl
    constructor
    · refine ⟨?_, fun j ↦ ?_, fun _ _ _ ↦ ?_⟩
      · rw [isAffineWeight_iff, ← (finCongr hm).sum_comp, Fin.sum_univ_two, hf0, hf1]
        norm_num [boundedHalvingTrajectoryWeights]
      · have hj : j = finCongr hm 0 ∨ j = finCongr hm 1 := by
          obtain ⟨i, rfl⟩ := (finCongr hm).surjective j
          fin_cases i
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hj with rfl | rfl <;> norm_num [boundedHalvingTrajectoryWeights, hf0, hf1]
      · have h0 :
            affineComb
              (fun j : Fin (min 1 1 + 1) ↦
                andersonResidual (fun x : ℝ ↦ -x / 2)
                  (andersonWindow boundedHalvingTrajectorySeq 1 1 j))
              (boundedHalvingTrajectoryWeights 1) = 0 := by
          rw [affineComb_def, ← (finCongr hm).sum_comp, Fin.sum_univ_two, hf0, hf1]
          norm_num [boundedHalvingTrajectoryWeights, andersonWindow_apply,
            boundedHalvingTrajectorySeq, andersonResidual_apply]
        rw [h0, formNorm_zero]
        exact formNorm_nonneg _ _
    · rw [andersonStep_one, ← (finCongr hm).sum_comp, Fin.sum_univ_two, hf0, hf1]
      norm_num [boundedHalvingTrajectoryWeights, andersonWindow_apply, boundedHalvingTrajectorySeq]
  | n + 2 =>
    constructor
    · refine ⟨by rw [boundedHalvingTrajectoryWeights]; exact isAffineWeight_single_zero _,
        fun j ↦ ?_, fun _ _ _ ↦ ?_⟩
      · rw [boundedHalvingTrajectoryWeights]
        exact abs_pi_single_one_le le_rfl 0 j
      · have h0 :
            affineComb
              (fun j ↦ andersonResidual (fun x : ℝ ↦ -x / 2)
                (andersonWindow boundedHalvingTrajectorySeq 1 (n + 2) j))
              (boundedHalvingTrajectoryWeights (n + 2)) = 0 := by
          rw [boundedHalvingTrajectoryWeights, affineComb_single_zero]
          norm_num [andersonWindow_apply, boundedHalvingTrajectorySeq, andersonResidual_apply]
        rw [h0, formNorm_zero]
        exact formNorm_nonneg _ _
    · rw [boundedHalvingTrajectoryWeights, andersonStep_single_zero_one]
      norm_num [andersonWindow_apply, boundedHalvingTrajectorySeq]

/-- Positive non-vacuity witness for `IsBoundedAndersonTrajectory` on $\mathbb{R}$ with
$C_0 = 1$. -/
lemma exists_isBoundedAndersonTrajectory :
    ∃ (u : ℕ → ℝ) (α : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ),
      IsBoundedAndersonTrajectory (LinearMap.mul ℝ ℝ) 1 (fun x : ℝ ↦ -x / 2) 1 (fun _ ↦ 1)
        u α :=
  ⟨boundedHalvingTrajectorySeq, boundedHalvingTrajectoryWeights,
    isBoundedAndersonTrajectory_halving⟩

private lemma not_isBoundedAndersonTrajectory_const_two :
    ¬ IsBoundedAndersonTrajectory (LinearMap.mul ℝ ℝ) 1 (fun x : ℝ ↦ -x / 2) 1 (fun _ ↦ 1)
      (fun _ : ℕ ↦ (2 : ℝ)) boundedHalvingTrajectoryWeights := by
  intro h; have h1 := h.1; norm_num at h1

/-- Negative non-tautology witness for `IsBoundedAndersonTrajectory` on $\mathbb{R}$. -/
lemma exists_not_isBoundedAndersonTrajectory :
    ∃ (u : ℕ → ℝ) (α : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ),
      ¬ IsBoundedAndersonTrajectory (LinearMap.mul ℝ ℝ) 1 (fun x : ℝ ↦ -x / 2) 1 (fun _ ↦ 1)
        u α :=
  ⟨fun _ ↦ 2, boundedHalvingTrajectoryWeights, not_isBoundedAndersonTrajectory_const_two⟩

private lemma andersonStep_shift_add_const {m : ℕ} (G : E → E) (u : Fin (m + 1) → E)
    {α : Fin (m + 1) → ℝ} (hα : IsAffineWeight α) (β : ℝ) (b : E) :
    andersonStep (fun x ↦ G (x - b) + b) (fun j ↦ u j + b) α β =
      andersonStep G u α β + b := by
  have hsum : ∀ v : Fin (m + 1) → E,
      ∑ j : Fin (m + 1), α j • (v j + b) = (∑ j : Fin (m + 1), α j • v j) + b := by
    intro v
    simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, isAffineWeight_iff.mp hα,
      one_smul]
  rw [andersonStep_def, andersonStep_def]
  simp only [add_sub_cancel_right]
  rw [hsum (fun j ↦ G (u j)), hsum u, smul_add, smul_add]
  have hb : β • b + (1 - β) • b = b := by
    rw [← add_smul, add_sub_cancel, one_smul]
  calc
    (β • ∑ j, α j • G (u j) + β • b) + ((1 - β) • ∑ j, α j • u j + (1 - β) • b)
      = (β • ∑ j, α j • G (u j) + (1 - β) • ∑ j, α j • u j) + (β • b + (1 - β) • b) := by
        abel
    _ = (β • ∑ j, α j • G (u j) + (1 - β) • ∑ j, α j • u j) + b := by rw [hb]

/-- Translation invariance of `IsBoundedAndersonTrajectory`: if $(u, \alpha)$ is a
box-constrained Anderson trajectory for $q_1(x) = f(x) + x$, then $(k \mapsto u_k + b, \alpha)$
is a box-constrained Anderson trajectory for $q_2(x) = f(x - b) + x$. -/
theorem IsBoundedAndersonTrajectory.comp_shift {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {C₀ : ℝ}
    {f : E → E} {m : ℕ} {β : ℕ → ℝ} {u : ℕ → E} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (h : IsBoundedAndersonTrajectory B C₀ (fun x ↦ f x + x) m β u α) (b : E) :
    IsBoundedAndersonTrajectory B C₀ (fun x ↦ f (x - b) + x) m β (fun k ↦ u k + b) α := by
  have hres1 : ∀ x, andersonResidual (fun y ↦ f y + y) x = f x := fun x ↦ by
    simp [andersonResidual_apply]
  have hres2 : ∀ x, andersonResidual (fun y ↦ f (y - b) + y) (x + b) = f x := fun x ↦ by
    simp [andersonResidual_apply]
  have hwin : ∀ k j, andersonWindow (fun n ↦ u n + b) m k j = andersonWindow u m k j + b :=
    fun k j ↦ rfl
  have hq2 : (fun x ↦ f (x - b) + x) = fun x ↦ (fun y ↦ f y + y) (x - b) + b := by
    ext x
    simp only [add_assoc, sub_add_cancel]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · simp only [h.1, add_sub_cancel_right, add_assoc]
  · obtain ⟨hmin, hstep⟩ := h.2 k hk
    refine ⟨?_, ?_⟩
    · simpa only [hwin, hres2, hres1] using hmin
    · rw [hq2]
      have hwin' : andersonWindow (fun n ↦ u n + b) m k = fun j ↦ andersonWindow u m k j + b :=
        rfl
      rw [hwin', andersonStep_shift_add_const (fun y ↦ f y + y) _ hmin.isAffineWeight, ← hstep]

/-- Translation invariance equivalence for `IsBoundedAndersonTrajectory`: shifting the residual
operator $f(x)$ to $f(x - b)$ with $q_1(x) = f(x) + x$ and $q_2(x) = f(x - b) + x$ shifts
trajectories by $+b$ while preserving the weight sequence $\alpha$ identically. -/
theorem isBoundedAndersonTrajectory_comp_shift_iff {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {C₀ : ℝ}
    {f : E → E} {m : ℕ} {β : ℕ → ℝ} {u : ℕ → E} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (b : E) :
    IsBoundedAndersonTrajectory B C₀ (fun x ↦ f (x - b) + x) m β (fun k ↦ u k + b) α ↔
      IsBoundedAndersonTrajectory B C₀ (fun x ↦ f x + x) m β u α := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_shift b⟩
  have hback := h.comp_shift (-b)
  simpa [sub_neg_eq_add, add_sub_cancel_right, add_assoc] using hback

/-- General operator translation invariance for `IsBoundedAndersonTrajectory`: shifting an
arbitrary fixed-point map $G$ to $x \mapsto G(x - b) + b$ shifts trajectories by $+b$ while
preserving the weight sequence $\alpha$. -/
theorem IsBoundedAndersonTrajectory.shift {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {C₀ : ℝ}
    {G : E → E} {m : ℕ} {β : ℕ → ℝ} {u : ℕ → E} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (h : IsBoundedAndersonTrajectory B C₀ G m β u α) (b : E) :
    IsBoundedAndersonTrajectory B C₀ (fun x ↦ G (x - b) + b) m β (fun k ↦ u k + b) α := by
  have hG : G = fun x ↦ andersonResidual G x + x := by
    ext x
    simp [andersonResidual_apply]
  have hG' : (fun x ↦ G (x - b) + b) = fun x ↦ andersonResidual G (x - b) + x := by
    ext x
    simp only [andersonResidual_apply]
    abel
  rw [hG']
  exact (hG ▸ h).comp_shift b

end BoundedAndersonTrajectory
