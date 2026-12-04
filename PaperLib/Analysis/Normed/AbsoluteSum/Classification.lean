module

public import PaperLib.Analysis.Normed.AbsoluteSum.AbsoluteNorm
public import PaperLib.Analysis.Normed.AbsoluteSum.UnitBallGeometry

/-!
# Payá's Classification of Absolute Norms on $\mathbb{R}^2$

This module formalizes Payá's classification of absolute norms on $\mathbb{R}^2$ into type $1$,
type $2$, and type $\infty$ according to the geometry of the unit ball at $(1, 0)$, establishes
the mutual exclusivity and trichotomy of the three types, proves the characterizations and duality
correspondences of types $1$, $2$, and $\infty$, records sharp geometric consequences for flat
faces at $(1, 0)$, classifies the concrete $\ell_p$ family ($1 \le p \le \infty$), and develops
polyhedral and quadratic ($C^{1,1}$) vertex-regularity refinements separated from general type $1$
norms by a concrete $C^{1,1/2}$ envelope norm.

## Main declarations

* `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.IsTypeOne`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.IsTypeTwo`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.IsTypeInfty`: Type $1$, type $2$, and type $\infty$
  absolute norms on $\mathbb{R}^2$, with `@[simp]` unfolding lemmas `isTypeOne_iff`,
  `isTypeTwo_iff`, and `isTypeInfty_iff`.
* `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.isTypeOne_or_isTypeTwo_or_isTypeInfty`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.IsTypeOne.not_isTypeTwo`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.IsTypeOne.not_isTypeInfty`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.IsTypeTwo.not_isTypeInfty`: Trichotomy and mutual
  exclusivity of Payá's classification.
* `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.isTypeOne_iff_exists_dual_eq_one`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.dual_one_eq_one_iff_forall_add_mul_le`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.isTypeOne_iff_exists_add_mul_le`: Algebraic and dual
  characterizations of type $1$ absolute norms.
* `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.isTypeInfty_iff_exists_apply_one_eq_one`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.apply_one_eq_one_of_le`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.apply_one_eq_one_of_abs_le`: Flat-face
  characterization of type $\infty$ absolute norms.
* `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.isTypeOne_iff_dual_isTypeInfty`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.isTypeInfty_iff_dual_isTypeOne`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.dual_isTypeTwo_iff`: Duality between types $1$,
  $\infty$, and $2$.
* `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.le_one_of_apply_one_eq_one`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.one_sub_inv_le_zero_of_apply_one_eq_one`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.apply_one_one_eq_one_iff_eq_linfty`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.dual_apply_one_one_eq_one_iff_eq_l1`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.eq_one_of_apply_eq_one_of_lt_of_apply_one_eq_one`:
  Sharp geometric lemmas for unit vectors adjacent to a flat face at $(1, 0)$.
* `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.isTypeOne_l1`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.isTypeInfty_linfty`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.isTypeTwo_l2`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.isTypeTwo_lp`: Classification of the $\ell_p$ family
  ($1 \le p \le \infty$), together with negative witnesses `not_isTypeOne_l2`,
  `not_isTypeOne_linfty`, `not_isTypeTwo_l1`, `not_isTypeTwo_linfty`, `not_isTypeInfty_l1`,
  and `not_isTypeInfty_l2`.
* `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.IsPolyhedralTypeOne`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.HasQuadTypeOneBound`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.HasQuadTypeInftyBound`: Polyhedral and quadratic
  ($C^{1,1}$) vertex-regularity refinements of type $1$ and type $\infty$ absolute norms, together
  with the non-$\ell_1$ polyhedral witness `hexNorm` ($\max(|s| + |t|/2, |s|/2 + |t|)$) and the
  $C^{1,1/2}$ witness `smoothTypeOneNorm` separating `IsTypeOne` from `HasQuadTypeOneBound`.
-/

public section

namespace PaperLib.BishopPhelpsBollobas

namespace AbsoluteNorm

open WithAbsoluteNorm

section Definitions

/-- An absolute norm $|\cdot|_a$ on $\mathbb{R}^2$ is of *type $1$* if the unit vector $(1, 0)$ is
a vertex of the closed unit ball $B_{(\mathbb{R}^2, |\cdot|_a)}$. -/
@[expose] def IsTypeOne (a : AbsoluteNorm) : Prop :=
  IsVertex ℝ (WithAbsoluteNorm a) (toNorm a (1, 0))

/-- An absolute norm $|\cdot|_a$ on $\mathbb{R}^2$ is of *type $2$* if the unit vector $(1, 0)$ is
both a smooth point and an extreme point of the closed unit ball $B_{(\mathbb{R}^2, |\cdot|_a)}$. -/
@[expose] def IsTypeTwo (a : AbsoluteNorm) : Prop :=
  IsSmoothPoint ℝ (WithAbsoluteNorm a) (toNorm a (1, 0)) ∧
    IsExtremeUnitBall (WithAbsoluteNorm a) (toNorm a (1, 0))

/-- An absolute norm $|\cdot|_a$ on $\mathbb{R}^2$ is of *type $\infty$* if the unit vector $(1, 0)$
is not an extreme point of the closed unit ball $B_{(\mathbb{R}^2, |\cdot|_a)}$. -/
@[expose] def IsTypeInfty (a : AbsoluteNorm) : Prop :=
  ¬ IsExtremeUnitBall (WithAbsoluteNorm a) (toNorm a (1, 0))

@[simp]
lemma isTypeOne_iff (a : AbsoluteNorm) :
    a.IsTypeOne ↔ IsVertex ℝ (WithAbsoluteNorm a) (toNorm a (1, 0)) :=
  Iff.rfl

@[simp]
lemma isTypeTwo_iff (a : AbsoluteNorm) :
    a.IsTypeTwo ↔
      IsSmoothPoint ℝ (WithAbsoluteNorm a) (toNorm a (1, 0)) ∧
        IsExtremeUnitBall (WithAbsoluteNorm a) (toNorm a (1, 0)) :=
  Iff.rfl

@[simp]
lemma isTypeInfty_iff (a : AbsoluteNorm) :
    a.IsTypeInfty ↔ ¬ IsExtremeUnitBall (WithAbsoluteNorm a) (toNorm a (1, 0)) :=
  Iff.rfl

end Definitions

section Characterizations

private lemma toNorm_one_zero_mem_sphere (a : AbsoluteNorm) :
    toNorm a (1, 0) ∈ Metric.sphere (0 : WithAbsoluteNorm a) 1 := by
  simp

private lemma toDualCLM_mem_normingStates_one_zero_iff (a : AbsoluteNorm) (u v : ℝ) :
    toDualCLM a (u, v) ∈ normingStates ℝ (WithAbsoluteNorm a) (toNorm a (1, 0)) ↔
      u = 1 ∧ a.dual (1, v) = 1 := by
  rw [mem_normingStates_iff, ← dual_apply]
  simp only [norm_toNorm, map_one_zero, toDualCLM_apply, toNorm_fst, toNorm_snd, mul_one, mul_zero,
    add_zero, RCLike.ofReal_real_eq_id, id_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h2 ▸ h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ h2, h1⟩⟩

private lemma toDualCLM_one_zero_mem_normingStates (a : AbsoluteNorm) :
    toDualCLM a (1, 0) ∈ normingStates ℝ (WithAbsoluteNorm a) (toNorm a (1, 0)) :=
  (toDualCLM_mem_normingStates_one_zero_iff a 1 0).mpr ⟨rfl, a.dual.map_one_zero⟩

/-- An absolute norm `a` on $\mathbb{R}^2$ is of type $1$ if and only if there exists $b_0 > 0$
such that $|(1, b_0)|_{a^*} = 1$. -/
theorem isTypeOne_iff_exists_dual_eq_one (a : AbsoluteNorm) :
    a.IsTypeOne ↔ ∃ b₀ > 0, a.dual (1, b₀) = 1 := by
  rw [isTypeOne_iff, isVertex_iff]
  refine ⟨fun ⟨_, hsep⟩ ↦ ?_,
    fun ⟨b₀, hb₀, hdual⟩ ↦ ⟨toNorm_one_zero_mem_sphere a, fun p hp ↦ ?_⟩⟩
  · by_contra! h
    have h0 : ∀ v : ℝ, a.dual (1, v) = 1 → v = 0 := by
      intro v hv
      by_contra hv0
      have hdv : a.dual (1, |v|) = 1 := by rwa [a.dual.map_abs_snd]
      exact h |v| (abs_pos.mpr hv0) hdv
    have hp : toNorm a (0, 1) = 0 := by
      refine hsep (toNorm a (0, 1)) fun f hf ↦ ?_
      rw [eq_toDualCLM a f] at hf ⊢
      obtain ⟨hu, hv⟩ := (toDualCLM_mem_normingStates_one_zero_iff a _ _).mp hf
      have hv0 : f (toNorm a (0, 1)) = 0 := h0 _ hv
      simp [hu, hv0]
    exact one_ne_zero (congrArg WithAbsoluteNorm.snd hp)
  · have hf₁ := hp (toDualCLM a (1, 0)) (toDualCLM_one_zero_mem_normingStates a)
    have hf₂ := hp (toDualCLM a (1, b₀))
      ((toDualCLM_mem_normingStates_one_zero_iff a 1 b₀).mpr ⟨rfl, hdual⟩)
    simp only [toDualCLM_apply, one_mul, zero_mul, add_zero] at hf₁ hf₂
    rw [hf₁, zero_add, mul_eq_zero] at hf₂
    exact WithAbsoluteNorm.ext hf₁ (hf₂.resolve_left hb₀.ne')

/-- For $K \ge 0$, the dual norm satisfies $|(1, K)|_{a^*} = 1$ if and only if
$|x| + K |y| \le |(x, y)|_a$ for all $x, y \in \mathbb{R}$. -/
theorem dual_one_eq_one_iff_forall_add_mul_le (a : AbsoluteNorm) {K : ℝ} (hK : 0 ≤ K) :
    a.dual (1, K) = 1 ↔ ∀ x y : ℝ, |x| + K * |y| ≤ a (x, y) := by
  have hle : 1 ≤ a.dual (1, K) := a.dual.one_le_apply_one K
  refine ⟨fun h x y ↦ ?_, fun h ↦ le_antisymm ?_ hle⟩
  · have h1 := a.abs_mul_add_abs_mul_le_mul_dual x y 1 K
    rwa [abs_one, abs_of_nonneg hK, mul_one, h, mul_one, mul_comm |y| K] at h1
  · rw [dual_le_iff a 1 K zero_le_one]
    intro x y
    calc
      |x * 1 + y * K| ≤ |x * 1| + |y * K| := abs_add_le _ _
      _ = |x| + K * |y| := by rw [mul_one, abs_mul, abs_of_nonneg hK, mul_comm |y| K]
      _ ≤ 1 * a (x, y) := by rw [one_mul]; exact h x y

/-- An absolute norm $|\cdot|_a$ on $\mathbb{R}^2$ is of type $1$ if and only if there exists
$K > 0$ such that $|x| + K |y| \le |(x, y)|_a$ for all $x, y \in \mathbb{R}$. -/
theorem isTypeOne_iff_exists_add_mul_le (a : AbsoluteNorm) :
    a.IsTypeOne ↔ ∃ K > 0, ∀ x y : ℝ, |x| + K * |y| ≤ a (x, y) := by
  rw [isTypeOne_iff_exists_dual_eq_one]
  refine exists_congr fun K ↦ and_congr_right fun hK ↦ ?_
  exact dual_one_eq_one_iff_forall_add_mul_le a hK.le

/-- An absolute norm $|\cdot|_a$ on $\mathbb{R}^2$ is of type $\infty$ if and only if there exists
$b_0 > 0$ such that $|(1, b_0)|_a = 1$. -/
theorem isTypeInfty_iff_exists_apply_one_eq_one (a : AbsoluteNorm) :
    a.IsTypeInfty ↔ ∃ b₀ > 0, a (1, b₀) = 1 := by
  rw [isTypeInfty_iff, isExtremeUnitBall_iff, mem_extremePoints_iff_left]
  simp only [Metric.mem_closedBall, dist_zero_right, norm_toNorm, map_one_zero, le_refl, true_and,
    not_forall, exists_prop]
  refine ⟨fun ⟨p₁, hp₁, p₂, hp₂, hseg, hne⟩ ↦ ?_, fun ⟨b₀, hb₀, hb₁⟩ ↦ ?_⟩
  · rcases hseg with ⟨u, v, hu, hv, huv, hcomb⟩
    have hcomb_fst : u * p₁.fst + v * p₂.fst = 1 := by
      simpa using congrArg WithAbsoluteNorm.fst hcomb
    rw [norm_eq] at hp₁ hp₂
    have hp₁_fst : p₁.fst ≤ 1 :=
      (le_abs_self p₁.fst).trans ((a.abs_fst_le p₁.fst p₁.snd).trans hp₁)
    have hp₂_fst : p₂.fst ≤ 1 :=
      (le_abs_self p₂.fst).trans ((a.abs_fst_le p₂.fst p₂.snd).trans hp₂)
    have hp₁_eq : p₁.fst = 1 := by nlinarith
    have hp₁_snd : p₁.snd ≠ 0 := by
      intro hsnd
      exact hne (WithAbsoluteNorm.ext hp₁_eq hsnd)
    refine ⟨|p₁.snd|, abs_pos.mpr hp₁_snd, le_antisymm ?_ (a.one_le_apply_one |p₁.snd|)⟩
    rw [a.map_abs_snd]
    rwa [hp₁_eq] at hp₁
  · refine ⟨toNorm a (1, b₀), by simp [hb₁], toNorm a (1, -b₀), by simp [hb₁], ?_, ?_⟩
    · refine ⟨1 / 2, 1 / 2, by positivity, by positivity, by ring, ?_⟩
      ext
      · simp only [add_fst, smul_fst, toNorm_fst, mul_one]; ring
      · simp
    · intro h
      exact hb₀.ne' (congrArg WithAbsoluteNorm.snd h)

/-- If $|(1, b_0)|_a = 1$ and $|b| \le |b_0|$, then $|(1, b)|_a = 1$. -/
theorem apply_one_eq_one_of_abs_le (a : AbsoluteNorm) {b b₀ : ℝ}
    (hbb₀ : |b| ≤ |b₀|) (hb₀ : a (1, b₀) = 1) : a (1, b) = 1 :=
  le_antisymm ((a.mono_snd 1 hbb₀).trans hb₀.le) (a.one_le_apply_one b)

/-- If $|(1, b_0)|_a = 1$ and $0 \le b \le b_0$, then $|(1, b)|_a = 1$. -/
theorem apply_one_eq_one_of_le (a : AbsoluteNorm) {b b₀ : ℝ}
    (hb : 0 ≤ b) (hbb₀ : b ≤ b₀) (hb₀ : a (1, b₀) = 1) : a (1, b) = 1 :=
  a.apply_one_eq_one_of_abs_le (by rwa [abs_of_nonneg hb, abs_of_nonneg (hb.trans hbb₀)]) hb₀

/-- Counterexample showing that the lower bound $0 \le b$ (or $|b| \le |b_0|$) cannot be omitted
from `apply_one_eq_one_of_le`: on $\ell_\infty$, $|(1, 1)|_\infty = 1$ and $-2 \le 1$, yet
$|(1, -2)|_\infty \neq 1$. -/
theorem linfty_one_neg_two_ne_one :
    linfty (1, 1) = 1 ∧ (-2 : ℝ) ≤ 1 ∧ linfty (1, -2) ≠ 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  norm_num [linfty_apply]

/-- An absolute norm $|\cdot|_a$ on $\mathbb{R}^2$ is of type $1$ if and only if its dual norm
$|\cdot|_{a^*}$ is of type $\infty$. -/
theorem isTypeOne_iff_dual_isTypeInfty (a : AbsoluteNorm) :
    a.IsTypeOne ↔ a.dual.IsTypeInfty := by
  rw [isTypeOne_iff_exists_dual_eq_one, isTypeInfty_iff_exists_apply_one_eq_one]

/-- An absolute norm $|\cdot|_a$ on $\mathbb{R}^2$ is of type $\infty$ if and only if its dual norm
$|\cdot|_{a^*}$ is of type $1$. -/
theorem isTypeInfty_iff_dual_isTypeOne (a : AbsoluteNorm) :
    a.IsTypeInfty ↔ a.dual.IsTypeOne := by
  rw [a.dual.isTypeOne_iff_dual_isTypeInfty, dual_dual]

/-- On `WithAbsoluteNorm a`, the unit vector $(1, 0)$ is a smooth point of the unit ball if and
only if `a` is not of type $1$. -/
theorem isSmoothPoint_one_zero_iff_not_isTypeOne (a : AbsoluteNorm) :
    IsSmoothPoint ℝ (WithAbsoluteNorm a) (toNorm a (1, 0)) ↔ ¬ a.IsTypeOne := by
  rw [isSmoothPoint_iff_subsingleton, isTypeOne_iff_exists_dual_eq_one]
  simp only [toNorm_one_zero_mem_sphere, true_and, not_exists, not_and]
  refine ⟨fun hsub b₀ hb₀ hdual ↦ ?_, fun h f₁ hf₁ f₂ hf₂ ↦ ?_⟩
  · have h1 := hsub ((toDualCLM_mem_normingStates_one_zero_iff a 1 b₀).mpr ⟨rfl, hdual⟩)
      (toDualCLM_one_zero_mem_normingStates a)
    exact hb₀.ne' (congrArg Prod.snd (toDualCLM_injective a h1))
  · rw [eq_toDualCLM a f₁] at hf₁ ⊢
    rw [eq_toDualCLM a f₂] at hf₂ ⊢
    obtain ⟨hu₁, hv₁⟩ := (toDualCLM_mem_normingStates_one_zero_iff a _ _).mp hf₁
    obtain ⟨hu₂, hv₂⟩ := (toDualCLM_mem_normingStates_one_zero_iff a _ _).mp hf₂
    have hv₁0 : f₁ (toNorm a (0, 1)) = 0 := by
      by_contra hv0
      exact h |f₁ (toNorm a (0, 1))| (abs_pos.mpr hv0) (by rwa [a.dual.map_abs_snd])
    have hv₂0 : f₂ (toNorm a (0, 1)) = 0 := by
      by_contra hv0
      exact h |f₂ (toNorm a (0, 1))| (abs_pos.mpr hv0) (by rwa [a.dual.map_abs_snd])
    rw [hu₁, hv₁0, hu₂, hv₂0]

/-- An absolute norm on $\mathbb{R}^2$ is of type $2$ if and only if it is neither of type $1$ nor
of type $\infty$. -/
theorem isTypeTwo_iff_not_isTypeOne_and_not_isTypeInfty (a : AbsoluteNorm) :
    a.IsTypeTwo ↔ ¬ a.IsTypeOne ∧ ¬ a.IsTypeInfty := by
  rw [isTypeTwo_iff, isSmoothPoint_one_zero_iff_not_isTypeOne, isTypeInfty_iff, not_not]

/-- An absolute norm of type $1$ is not of type $\infty$. -/
lemma IsTypeOne.not_isTypeInfty {a : AbsoluteNorm} (h : a.IsTypeOne) : ¬ a.IsTypeInfty :=
  not_not.mpr h.isExtremeUnitBall

/-- An absolute norm of type $1$ is not of type $2$. -/
lemma IsTypeOne.not_isTypeTwo {a : AbsoluteNorm} (h : a.IsTypeOne) : ¬ a.IsTypeTwo := by
  rw [isTypeTwo_iff_not_isTypeOne_and_not_isTypeInfty]
  exact fun ⟨hn, _⟩ ↦ hn h

/-- An absolute norm of type $2$ is not of type $1$. -/
lemma IsTypeTwo.not_isTypeOne {a : AbsoluteNorm} (h : a.IsTypeTwo) : ¬ a.IsTypeOne :=
  ((isTypeTwo_iff_not_isTypeOne_and_not_isTypeInfty a).mp h).1

/-- An absolute norm of type $2$ is not of type $\infty$. -/
lemma IsTypeTwo.not_isTypeInfty {a : AbsoluteNorm} (h : a.IsTypeTwo) : ¬ a.IsTypeInfty :=
  ((isTypeTwo_iff_not_isTypeOne_and_not_isTypeInfty a).mp h).2

/-- An absolute norm of type $\infty$ is not of type $1$. -/
lemma IsTypeInfty.not_isTypeOne {a : AbsoluteNorm} (h : a.IsTypeInfty) : ¬ a.IsTypeOne :=
  fun h1 ↦ h1.not_isTypeInfty h

/-- An absolute norm of type $\infty$ is not of type $2$. -/
lemma IsTypeInfty.not_isTypeTwo {a : AbsoluteNorm} (h : a.IsTypeInfty) : ¬ a.IsTypeTwo :=
  fun h2 ↦ h2.not_isTypeInfty h

/-- Trichotomy of Payá's classification: every absolute norm on $\mathbb{R}^2$ is of type $1$,
type $2$, or type $\infty$. -/
theorem isTypeOne_or_isTypeTwo_or_isTypeInfty (a : AbsoluteNorm) :
    a.IsTypeOne ∨ a.IsTypeTwo ∨ a.IsTypeInfty := by
  by_cases h1 : a.IsTypeOne
  · exact Or.inl h1
  · by_cases hinf : a.IsTypeInfty
    · exact Or.inr (Or.inr hinf)
    · exact Or.inr (Or.inl ((isTypeTwo_iff_not_isTypeOne_and_not_isTypeInfty a).mpr ⟨h1, hinf⟩))

/-- The dual of an absolute norm on $\mathbb{R}^2$ is of type $2$ if and only if the norm itself
is of type $2$. -/
theorem dual_isTypeTwo_iff (a : AbsoluteNorm) : a.dual.IsTypeTwo ↔ a.IsTypeTwo := by
  rw [isTypeTwo_iff_not_isTypeOne_and_not_isTypeInfty,
    isTypeTwo_iff_not_isTypeOne_and_not_isTypeInfty, ← isTypeInfty_iff_dual_isTypeOne,
    ← isTypeOne_iff_dual_isTypeInfty, and_comm]

end Characterizations

section SharpGeometry

/-- If $|(1, b_0)|_a = 1$ for an absolute norm `a`, then $b_0 \le 1$. -/
theorem le_one_of_apply_one_eq_one (a : AbsoluteNorm) {b₀ : ℝ} (hb₀ : a (1, b₀) = 1) :
    b₀ ≤ 1 :=
  (le_abs_self b₀).trans ((a.abs_snd_le 1 b₀).trans hb₀.le)

/-- If $b_0 > 0$ and $|(1, b_0)|_a = 1$ for an absolute norm `a`, then $1 - b_0^{-1} \le 0$. -/
theorem one_sub_inv_le_zero_of_apply_one_eq_one (a : AbsoluteNorm) {b₀ : ℝ}
    (hb₀_pos : 0 < b₀) (hb₀ : a (1, b₀) = 1) : 1 - b₀⁻¹ ≤ 0 := by
  have hle : b₀ ≤ 1 := a.le_one_of_apply_one_eq_one hb₀
  exact sub_nonpos.mpr ((one_le_inv₀ hb₀_pos).mpr hle)

/-- An absolute norm `a` satisfies $|(1, 1)|_a = 1$ if and only if `a = linfty`. -/
theorem apply_one_one_eq_one_iff_eq_linfty (a : AbsoluteNorm) :
    a (1, 1) = 1 ↔ a = linfty := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  ext s t
  apply le_antisymm _ (a.max_le s t)
  set m : ℝ := max |s| |t|
  have hm : 0 ≤ m := le_max_of_le_left (abs_nonneg s)
  calc
    a (s, t) = a (|s|, |t|) := (a.map_abs s t).symm
    _ ≤ a (m * 1, m * 1) := by
      refine a.mono_nonneg (abs_nonneg s) ?_ (abs_nonneg t) ?_
      · rw [mul_one]; exact le_max_left |s| |t|
      · rw [mul_one]; exact le_max_right |s| |t|
    _ = |m| * a (1, 1) := a.map_smul_mk m 1 1
    _ = m := by rw [abs_of_nonneg hm, h, mul_one]

/-- An absolute norm `a` satisfies $|(1, 1)|_{a^*} = 1$ if and only if `a = l1`. -/
theorem dual_apply_one_one_eq_one_iff_eq_l1 (a : AbsoluteNorm) :
    a.dual (1, 1) = 1 ↔ a = l1 := by
  rw [apply_one_one_eq_one_iff_eq_linfty]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact dual_l1⟩
  rw [← a.dual_dual, h, dual_linfty]

/-- If $b_0 > 0$, $|(1, b_0)|_a = 1$, and a unit vector $(s, t)$ in the nonnegative quadrant
satisfies $t < b_0$, then $s = 1$. -/
theorem eq_one_of_apply_eq_one_of_lt_of_apply_one_eq_one (a : AbsoluteNorm) {b₀ s t : ℝ}
    (hb₀_pos : 0 < b₀) (hb₀ : a (1, b₀) = 1) (hs : 0 ≤ s) (ht : 0 ≤ t) (ht_lt : t < b₀)
    (h1 : a (s, t) = 1) : s = 1 := by
  have hs_le : s ≤ 1 := (le_abs_self s).trans ((a.abs_fst_le s t).trans h1.le)
  by_contra hs_ne
  have hs_lt : s < 1 := lt_of_le_of_ne hs_le hs_ne
  set c : ℝ := max s (t / b₀)
  have hc_nn : 0 ≤ c := hs.trans (le_max_left s (t / b₀))
  have hc_lt : c < 1 := max_lt hs_lt ((div_lt_one hb₀_pos).mpr ht_lt)
  have hs_le_c : s ≤ c * 1 := by rw [mul_one]; exact le_max_left s (t / b₀)
  have ht_le_c : t ≤ c * b₀ := (div_le_iff₀ hb₀_pos).mp (le_max_right s (t / b₀))
  have hle : a (s, t) ≤ c := by
    calc
      a (s, t) ≤ a (c * 1, c * b₀) := a.mono_nonneg hs hs_le_c ht ht_le_c
      _ = |c| * a (1, b₀) := a.map_smul_mk c 1 b₀
      _ = c := by rw [abs_of_nonneg hc_nn, hb₀, mul_one]
  linarith

end SharpGeometry

section LpClassification

/-- The $\ell_1$ absolute norm on $\mathbb{R}^2$ is of type $1$. -/
theorem isTypeOne_l1 : l1.IsTypeOne := by
  rw [isTypeOne_iff_exists_add_mul_le]
  exact ⟨1, zero_lt_one, fun _ _ ↦ by simp⟩

/-- The $\ell_1$ absolute norm on $\mathbb{R}^2$ is not of type $\infty$. -/
theorem not_isTypeInfty_l1 : ¬ l1.IsTypeInfty :=
  isTypeOne_l1.not_isTypeInfty

/-- The $\ell_1$ absolute norm on $\mathbb{R}^2$ is not of type $2$. -/
theorem not_isTypeTwo_l1 : ¬ l1.IsTypeTwo :=
  isTypeOne_l1.not_isTypeTwo

/-- The $\ell_\infty$ absolute norm on $\mathbb{R}^2$ is of type $\infty$. -/
theorem isTypeInfty_linfty : linfty.IsTypeInfty := by
  rw [isTypeInfty_iff_exists_apply_one_eq_one]
  exact ⟨1, zero_lt_one, by simp⟩

/-- The $\ell_\infty$ absolute norm on $\mathbb{R}^2$ is not of type $1$. -/
theorem not_isTypeOne_linfty : ¬ linfty.IsTypeOne :=
  isTypeInfty_linfty.not_isTypeOne

/-- The $\ell_\infty$ absolute norm on $\mathbb{R}^2$ is not of type $2$. -/
theorem not_isTypeTwo_linfty : ¬ linfty.IsTypeTwo :=
  isTypeInfty_linfty.not_isTypeTwo

/-- For every $1 \le p < \infty$, the $\ell_p$ absolute norm on $\mathbb{R}^2$ is not of
type $\infty$. -/
theorem not_isTypeInfty_lp {p : ℝ} (hp : 1 ≤ p) : ¬ (lp p hp).IsTypeInfty := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [isTypeInfty_iff_exists_apply_one_eq_one]
  rintro ⟨b₀, hb₀, h1⟩
  rw [lp_apply, abs_one, abs_of_pos hb₀, Real.one_rpow] at h1
  have hpow : ((1 + b₀ ^ p) ^ (1 / p)) ^ p = (1 : ℝ) ^ p := congrArg (· ^ p) h1
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one,
    Real.one_rpow] at hpow
  have hb₀_pos : 0 < b₀ ^ p := Real.rpow_pos_of_pos hb₀ p
  linarith

/-- For every $1 < p < \infty$, the $\ell_p$ absolute norm on $\mathbb{R}^2$ is not of type $1$. -/
theorem not_isTypeOne_lp {p : ℝ} (hp : 1 < p) : ¬ (lp p hp.le).IsTypeOne := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  rw [isTypeOne_iff_exists_add_mul_le]
  rintro ⟨K, hK, hle⟩
  set y : ℝ := (K / 2) ^ (1 / (p - 1))
  have hy_pos : 0 < y := Real.rpow_pos_of_pos (half_pos hK) _
  have hy_sub : y ^ (p - 1) = K / 2 := by
    dsimp [y]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp1_pos.ne', Real.rpow_one]
  have hyp : y ^ p = (K / 2) * y := by
    have hsplit : p = (p - 1) + 1 := by ring
    conv_lhs => rw [hsplit, Real.rpow_add hy_pos, Real.rpow_one, hy_sub]
  have h1 := hle 1 y
  rw [lp_apply, abs_one, abs_of_pos hy_pos, Real.one_rpow] at h1
  have hpow1 : 1 + K * y ≤ (1 + K * y) ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith [mul_pos hK hy_pos]) hp.le
  have hpow2 : (1 + K * y) ^ p ≤ 1 + y ^ p := by
    have h2 := Real.rpow_le_rpow (by positivity) h1 hp_pos.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h2
  nlinarith

/-- For every $1 < p < \infty$, the $\ell_p$ absolute norm on $\mathbb{R}^2$ is of type $2$. -/
theorem isTypeTwo_lp {p : ℝ} (hp : 1 < p) : (lp p hp.le).IsTypeTwo :=
  (isTypeTwo_iff_not_isTypeOne_and_not_isTypeInfty (lp p hp.le)).mpr
    ⟨not_isTypeOne_lp hp, not_isTypeInfty_lp hp.le⟩

/-- The $\ell_2$ absolute norm on $\mathbb{R}^2$ is not of type $\infty$. -/
theorem not_isTypeInfty_l2 : ¬ l2.IsTypeInfty := by
  rw [← lp_two (by norm_num)]
  exact not_isTypeInfty_lp (by norm_num)

/-- The $\ell_2$ absolute norm on $\mathbb{R}^2$ is not of type $1$. -/
theorem not_isTypeOne_l2 : ¬ l2.IsTypeOne := by
  rw [isTypeOne_iff_dual_isTypeInfty, dual_l2]
  exact not_isTypeInfty_l2

/-- The $\ell_2$ absolute norm on $\mathbb{R}^2$ is of type $2$. -/
theorem isTypeTwo_l2 : l2.IsTypeTwo :=
  (isTypeTwo_iff_not_isTypeOne_and_not_isTypeInfty l2).mpr ⟨not_isTypeOne_l2, not_isTypeInfty_l2⟩

end LpClassification

section VertexRegularity

/-- An absolute norm `a` is *polyhedral at $(1, 0)$* (of type $1$) if there exist $b_0 > 0$ and
$r > 0$ such that $|s| + b_0 |t| \le |(s, t)|_a$ everywhere and $|(1, t)|_a = 1 + b_0 t$ on
$[0, r]$. -/
@[expose] def IsPolyhedralTypeOne (a : AbsoluteNorm) : Prop :=
  ∃ b₀ > 0, ∃ r > 0,
    (∀ s t : ℝ, |s| + b₀ * |t| ≤ a (s, t)) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) r, a (1, t) = 1 + b₀ * t

/-- An absolute norm `a` satisfies a *quadratic ($C^{1,1}$) type-$1$ vertex bound* at $(1, 0)$ if
there exist $b_0 > 0$, $C \ge 0$, and $r > 0$ such that $|s| + b_0 |t| \le |(s, t)|_a$ everywhere
and $|(1, t)|_a \le 1 + b_0 t + C t^2$ on $[0, r]$. -/
@[expose] def HasQuadTypeOneBound (a : AbsoluteNorm) : Prop :=
  ∃ b₀ > 0, ∃ C ≥ 0, ∃ r > 0,
    (∀ s t : ℝ, |s| + b₀ * |t| ≤ a (s, t)) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) r, a (1, t) ≤ 1 + b₀ * t + C * t ^ 2

/-- An absolute norm `a` satisfies a *quadratic ($C^{1,1}$) type-$\infty$ face-endpoint bound* if
its dual absolute norm `a.dual` satisfies `HasQuadTypeOneBound`. -/
@[expose] def HasQuadTypeInftyBound (a : AbsoluteNorm) : Prop :=
  a.dual.HasQuadTypeOneBound

lemma isPolyhedralTypeOne_iff (a : AbsoluteNorm) :
    a.IsPolyhedralTypeOne ↔
      ∃ b₀ > 0, ∃ r > 0,
        (∀ s t : ℝ, |s| + b₀ * |t| ≤ a (s, t)) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) r, a (1, t) = 1 + b₀ * t :=
  Iff.rfl

lemma hasQuadTypeOneBound_iff (a : AbsoluteNorm) :
    a.HasQuadTypeOneBound ↔
      ∃ b₀ > 0, ∃ C ≥ 0, ∃ r > 0,
        (∀ s t : ℝ, |s| + b₀ * |t| ≤ a (s, t)) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) r, a (1, t) ≤ 1 + b₀ * t + C * t ^ 2 :=
  Iff.rfl

@[simp]
lemma hasQuadTypeInftyBound_iff (a : AbsoluteNorm) :
    a.HasQuadTypeInftyBound ↔ a.dual.HasQuadTypeOneBound :=
  Iff.rfl

/-- Every polyhedral-at-$(1, 0)$ type-$1$ absolute norm satisfies `HasQuadTypeOneBound` (with
$C = 0$). -/
theorem IsPolyhedralTypeOne.hasQuadTypeOneBound {a : AbsoluteNorm} (ha : a.IsPolyhedralTypeOne) :
    a.HasQuadTypeOneBound := by
  rcases ha with ⟨b₀, hb₀, r, hr, hlow, heq⟩
  exact ⟨b₀, hb₀, 0, le_rfl, r, hr, hlow, fun t ht ↦ by rw [heq t ht]; linarith⟩

/-- Every absolute norm satisfying `HasQuadTypeOneBound` is of type $1$. -/
theorem HasQuadTypeOneBound.isTypeOne {a : AbsoluteNorm} (ha : a.HasQuadTypeOneBound) :
    a.IsTypeOne := by
  rcases ha with ⟨b₀, hb₀, _, _, _, _, hlow, _⟩
  exact (a.isTypeOne_iff_exists_add_mul_le).mpr ⟨b₀, hb₀, hlow⟩

/-- Every polyhedral-at-$(1, 0)$ type-$1$ absolute norm is of type $1$. -/
theorem IsPolyhedralTypeOne.isTypeOne {a : AbsoluteNorm} (ha : a.IsPolyhedralTypeOne) :
    a.IsTypeOne :=
  ha.hasQuadTypeOneBound.isTypeOne

/-- Every absolute norm satisfying `HasQuadTypeInftyBound` is of type $\infty$. -/
theorem HasQuadTypeInftyBound.isTypeInfty {a : AbsoluteNorm} (ha : a.HasQuadTypeInftyBound) :
    a.IsTypeInfty :=
  (a.isTypeInfty_iff_dual_isTypeOne).mpr ha.isTypeOne

/-- Duality between `HasQuadTypeOneBound` and `HasQuadTypeInftyBound`. -/
theorem hasQuadTypeOneBound_iff_dual_hasQuadTypeInftyBound (a : AbsoluteNorm) :
    a.HasQuadTypeOneBound ↔ a.dual.HasQuadTypeInftyBound := by
  rw [hasQuadTypeInftyBound_iff, dual_dual]

/-- The $\ell_1$ absolute norm is polyhedral of type $1$. -/
theorem isPolyhedralTypeOne_l1 : l1.IsPolyhedralTypeOne :=
  ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ ↦ by simp,
    fun t ht ↦ by simp [abs_of_nonneg ht.1]⟩

/-- The $\ell_1$ absolute norm satisfies `HasQuadTypeOneBound`. -/
theorem hasQuadTypeOneBound_l1 : l1.HasQuadTypeOneBound :=
  isPolyhedralTypeOne_l1.hasQuadTypeOneBound

/-- The $\ell_\infty$ absolute norm satisfies `HasQuadTypeInftyBound`. -/
theorem hasQuadTypeInftyBound_linfty : linfty.HasQuadTypeInftyBound := by
  rw [hasQuadTypeInftyBound_iff, dual_linfty]
  exact hasQuadTypeOneBound_l1

/-- The hexagonal absolute norm $\max(|s| + |t|/2, |s|/2 + |t|)$ on $\mathbb{R}^2$, providing a
concrete non-$\ell_1$ polyhedral type-$1$ absolute norm. -/
@[expose] noncomputable def hexNorm : AbsoluteNorm where
  toFun p := max (|p.1| + |p.2| / 2) (|p.1| / 2 + |p.2|)
  nonneg' p := le_max_of_le_left (by positivity)
  eq_zero_iff' p := by
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
    have h1 : |p.1| + |p.2| / 2 ≤ 0 := (le_max_left _ _).trans h.le
    have hp1 : |p.1| = 0 := le_antisymm (by linarith [abs_nonneg p.2]) (abs_nonneg p.1)
    have hp2 : |p.2| = 0 := le_antisymm (by linarith [abs_nonneg p.1]) (abs_nonneg p.2)
    exact Prod.ext (abs_eq_zero.mp hp1) (abs_eq_zero.mp hp2)
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul]
    rw [mul_max_of_nonneg (|p.1| + |p.2| / 2) (|p.1| / 2 + |p.2|) (abs_nonneg c)]
    congr 1 <;> ring
  add_le' p q := by
    simp only [Prod.fst_add, Prod.snd_add]
    refine _root_.max_le ?_ ?_
    · linarith [abs_add_le p.1 q.1, abs_add_le p.2 q.2,
        le_max_left (|p.1| + |p.2| / 2) (|p.1| / 2 + |p.2|),
        le_max_left (|q.1| + |q.2| / 2) (|q.1| / 2 + |q.2|)]
    · linarith [abs_add_le p.1 q.1, abs_add_le p.2 q.2,
        le_max_right (|p.1| + |p.2| / 2) (|p.1| / 2 + |p.2|),
        le_max_right (|q.1| + |q.2| / 2) (|q.1| / 2 + |q.2|)]
  map_one_zero' := by norm_num
  map_zero_one' := by norm_num
  map_abs' s t := by simp

@[simp]
lemma hexNorm_apply (s t : ℝ) :
    hexNorm (s, t) = max (|s| + |t| / 2) (|s| / 2 + |t|) := rfl

/-- `hexNorm` is polyhedral of type $1$ (with $b_0 = 1/2$ and $r = 1$). -/
theorem isPolyhedralTypeOne_hexNorm : hexNorm.IsPolyhedralTypeOne :=
  ⟨1 / 2, by positivity, 1, zero_lt_one,
    fun s t ↦ by
      rw [hexNorm_apply]
      exact (by ring : |s| + 1 / 2 * |t| = |s| + |t| / 2).trans_le (le_max_left _ _),
    fun t ht ↦ by
      rw [hexNorm_apply, abs_one, abs_of_nonneg ht.1, max_eq_left (by linarith [ht.2])]
      ring⟩

/-- `hexNorm` satisfies `HasQuadTypeOneBound`. -/
theorem hasQuadTypeOneBound_hexNorm : hexNorm.HasQuadTypeOneBound :=
  isPolyhedralTypeOne_hexNorm.hasQuadTypeOneBound

/-- `hexNorm` is strictly distinct from `l1` (`hexNorm (1, 1) = 3/2 ≠ 2`). -/
theorem hexNorm_ne_l1 : hexNorm ≠ l1 := fun h ↦ by
  have h1 : hexNorm (1, 1) = l1 (1, 1) := DFunLike.congr_fun h (1, 1)
  norm_num [hexNorm_apply, l1_apply] at h1

/-- `hexNorm.dual` satisfies `HasQuadTypeInftyBound`. -/
theorem hasQuadTypeInftyBound_dual_hexNorm : hexNorm.dual.HasQuadTypeInftyBound :=
  (hasQuadTypeOneBound_iff_dual_hasQuadTypeInftyBound hexNorm).mp hasQuadTypeOneBound_hexNorm

/-- `hexNorm.dual` is strictly distinct from `linfty`. -/
theorem dual_hexNorm_ne_linfty : hexNorm.dual ≠ linfty := fun h ↦
  hexNorm_ne_l1 (by rw [← hexNorm.dual_dual, h, dual_linfty])

/-- Supporting linear family $(1 - \frac{1}{3} u^3)|p_1| + \frac{1 + u}{2}|p_2|$ defining
`smoothTypeOneNorm`. -/
@[expose] noncomputable def smoothSupportFun (p : ℝ × ℝ) (u : ℝ) : ℝ :=
  (1 - u ^ 3 / 3) * |p.1| + (1 + u) / 2 * |p.2|

private lemma continuous_smoothSupportFun (p : ℝ × ℝ) : Continuous (smoothSupportFun p) := by
  unfold smoothSupportFun; fun_prop

private lemma bddAbove_image_smoothSupportFun (p : ℝ × ℝ) :
    BddAbove (smoothSupportFun p '' Set.Icc (0 : ℝ) 1) :=
  (isCompact_Icc.image (continuous_smoothSupportFun p)).bddAbove

private lemma nonempty_image_smoothSupportFun (p : ℝ × ℝ) :
    (smoothSupportFun p '' Set.Icc (0 : ℝ) 1).Nonempty :=
  (Set.nonempty_Icc.mpr zero_le_one).image (smoothSupportFun p)

private lemma le_sSup_smoothSupportFun (p : ℝ × ℝ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    smoothSupportFun p u ≤ sSup (smoothSupportFun p '' Set.Icc (0 : ℝ) 1) :=
  le_csSup (bddAbove_image_smoothSupportFun p) ⟨u, hu, rfl⟩

private lemma sSup_smoothSupportFun_le (p : ℝ × ℝ) {M : ℝ}
    (hM : ∀ u ∈ Set.Icc (0 : ℝ) 1, smoothSupportFun p u ≤ M) :
    sSup (smoothSupportFun p '' Set.Icc (0 : ℝ) 1) ≤ M :=
  csSup_le (nonempty_image_smoothSupportFun p) (by rintro _ ⟨u, hu, rfl⟩; exact hM u hu)

/-- The $C^{1, 1/2}$ type-$1$ absolute norm
$|(s, t)|_{a_{3/2}} = \sup_{u \in [0, 1]} ((1 - \frac{1}{3} u^3)|s| + \frac{1 + u}{2}|t|)$,
satisfying $|(1, 2 u_0^2)|_{a_{3/2}} = 1 + u_0^2 + \frac{2}{3} u_0^3$ on $[0, 1]$. -/
@[expose] noncomputable def smoothTypeOneNorm : AbsoluteNorm where
  toFun p := sSup (smoothSupportFun p '' Set.Icc (0 : ℝ) 1)
  nonneg' p := by
    exact (show 0 ≤ smoothSupportFun p 0 by unfold smoothSupportFun; positivity).trans
      (le_sSup_smoothSupportFun p ⟨le_rfl, zero_le_one⟩)
  eq_zero_iff' p := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h0 : |p.1| + |p.2| / 2 ≤ 0 := by
        have hle := (le_sSup_smoothSupportFun p ⟨le_rfl, zero_le_one⟩).trans h.le
        unfold smoothSupportFun at hle; linarith
      have hp1 : |p.1| = 0 := le_antisymm (by linarith [abs_nonneg p.2]) (abs_nonneg p.1)
      have hp2 : |p.2| = 0 := le_antisymm (by linarith [abs_nonneg p.1]) (abs_nonneg p.2)
      exact Prod.ext (abs_eq_zero.mp hp1) (abs_eq_zero.mp hp2)
    · subst h
      exact le_antisymm
        (sSup_smoothSupportFun_le 0 fun u _ ↦ by unfold smoothSupportFun; norm_num)
        ((show (0 : ℝ) ≤ smoothSupportFun 0 0 by unfold smoothSupportFun; norm_num).trans
          (le_sSup_smoothSupportFun 0 ⟨le_rfl, zero_le_one⟩))
  map_smul' c p := by
    have hmul : ∀ d : ℝ, ∀ q : ℝ × ℝ,
        sSup (smoothSupportFun (d • q) '' Set.Icc (0 : ℝ) 1) ≤
          |d| * sSup (smoothSupportFun q '' Set.Icc (0 : ℝ) 1) := fun d q ↦
      sSup_smoothSupportFun_le (d • q) fun u hu ↦ by
        have heq : smoothSupportFun (d • q) u = |d| * smoothSupportFun q u := by
          unfold smoothSupportFun; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul]
          ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left (le_sSup_smoothSupportFun q hu) (abs_nonneg d)
    rcases eq_or_ne c 0 with rfl | hc
    · refine le_antisymm ((hmul 0 p).trans (by simp)) ?_
      rw [zero_smul, abs_zero, zero_mul]
      exact (show (0 : ℝ) ≤ smoothSupportFun 0 0 by unfold smoothSupportFun; norm_num).trans
        (le_sSup_smoothSupportFun 0 ⟨le_rfl, zero_le_one⟩)
    · refine le_antisymm (hmul c p) ?_
      have hinv := hmul c⁻¹ (c • p)
      rw [inv_smul_smul₀ hc, abs_inv] at hinv
      exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mp hinv
  add_le' p q := by
    refine sSup_smoothSupportFun_le (p + q) fun u hu ↦ ?_
    have h1 : 0 ≤ 1 - u ^ 3 / 3 := by nlinarith [hu.1, hu.2, pow_nonneg hu.1 2]
    have h2 : 0 ≤ (1 + u) / 2 := by linarith [hu.1]
    have htri : smoothSupportFun (p + q) u ≤ smoothSupportFun p u + smoothSupportFun q u := by
      unfold smoothSupportFun
      simp only [Prod.fst_add, Prod.snd_add]
      nlinarith [abs_add_le p.1 q.1, abs_add_le p.2 q.2]
    exact htri.trans (add_le_add (le_sSup_smoothSupportFun p hu) (le_sSup_smoothSupportFun q hu))
  map_one_zero' := by
    exact le_antisymm
      (sSup_smoothSupportFun_le (1, 0) fun u hu ↦ by
        unfold smoothSupportFun; simp only [abs_one, abs_zero, mul_one, mul_zero, add_zero]
        nlinarith [pow_nonneg hu.1 3])
      ((show (1 : ℝ) ≤ smoothSupportFun (1, 0) 0 by unfold smoothSupportFun; norm_num).trans
        (le_sSup_smoothSupportFun (1, 0) ⟨le_rfl, zero_le_one⟩))
  map_zero_one' := by
    exact le_antisymm
      (sSup_smoothSupportFun_le (0, 1) fun u hu ↦ by
        unfold smoothSupportFun; simp only [abs_zero, abs_one, mul_zero, mul_one, zero_add]
        linarith [hu.2])
      ((show (1 : ℝ) ≤ smoothSupportFun (0, 1) 1 by unfold smoothSupportFun; norm_num).trans
        (le_sSup_smoothSupportFun (0, 1) ⟨zero_le_one, le_rfl⟩))
  map_abs' s t := by
    have heq : smoothSupportFun (|s|, |t|) = smoothSupportFun (s, t) := by
      ext u; unfold smoothSupportFun; simp
    change sSup (smoothSupportFun (|s|, |t|) '' _) = sSup (smoothSupportFun (s, t) '' _)
    rw [heq]

lemma smoothTypeOneNorm_apply (s t : ℝ) :
    smoothTypeOneNorm (s, t) = sSup (smoothSupportFun (s, t) '' Set.Icc (0 : ℝ) 1) := rfl

/-- Supporting inequality $(1 - \frac{1}{3} u^3)|s| + \frac{1 + u}{2}|t| \le |(s, t)|_{a_{3/2}}$
for every $u \in [0, 1]$. -/
lemma smoothSupportFun_le_smoothTypeOneNorm (s t : ℝ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (1 - u ^ 3 / 3) * |s| + (1 + u) / 2 * |t| ≤ smoothTypeOneNorm (s, t) := by
  rw [smoothTypeOneNorm_apply]
  exact le_sSup_smoothSupportFun (s, t) hu

/-- Lower vertex inequality $|s| + \frac{1}{2}|t| \le |(s, t)|_{a_{3/2}}$. -/
lemma abs_add_half_abs_le_smoothTypeOneNorm (s t : ℝ) :
    |s| + 1 / 2 * |t| ≤ smoothTypeOneNorm (s, t) := by
  simpa using smoothSupportFun_le_smoothTypeOneNorm s t ⟨le_rfl, zero_le_one⟩

/-- `smoothTypeOneNorm` is of type $1$ (with vertex constant $K = 1/2$). -/
theorem isTypeOne_smoothTypeOneNorm : smoothTypeOneNorm.IsTypeOne :=
  (smoothTypeOneNorm.isTypeOne_iff_exists_add_mul_le).mpr
    ⟨1 / 2, by positivity, abs_add_half_abs_le_smoothTypeOneNorm⟩

/-- Exact evaluation $|(1, 2 u_0^2)|_{a_{3/2}} = 1 + u_0^2 + \frac{2}{3} u_0^3$ for
$u_0 \in [0, 1]$, reflecting $C^{1, 1/2}$ boundary curvature at $(1, 0)$. -/
theorem smoothTypeOneNorm_one_two_mul_sq {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1) :
    smoothTypeOneNorm (1, 2 * u₀ ^ 2) = 1 + u₀ ^ 2 + 2 / 3 * u₀ ^ 3 := by
  have ht_nn : 0 ≤ 2 * u₀ ^ 2 := by positivity
  refine le_antisymm ?_ ?_
  · rw [smoothTypeOneNorm_apply]
    refine sSup_smoothSupportFun_le (1, 2 * u₀ ^ 2) fun u hu ↦ ?_
    unfold smoothSupportFun
    rw [abs_one, abs_of_nonneg ht_nn]
    have hdiff : (1 + u₀ ^ 2 + 2 / 3 * u₀ ^ 3) -
        ((1 - u ^ 3 / 3) * 1 + (1 + u) / 2 * (2 * u₀ ^ 2)) =
        (u - u₀) ^ 2 * (u + 2 * u₀) / 3 := by ring
    have hnn : 0 ≤ (u - u₀) ^ 2 * (u + 2 * u₀) / 3 :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hu.1, hu₀.1])) (by positivity)
    linarith
  · have hval : (1 - u₀ ^ 3 / 3) * |1| + (1 + u₀) / 2 * |2 * u₀ ^ 2| =
        1 + u₀ ^ 2 + 2 / 3 * u₀ ^ 3 := by
      rw [abs_one, abs_of_nonneg ht_nn]; ring
    exact hval ▸ smoothSupportFun_le_smoothTypeOneNorm 1 (2 * u₀ ^ 2) hu₀

/-- Every supporting pair $(1 - \frac{1}{3} u_0^3, \frac{1 + u_0}{2})$ ($u_0 \in [0, 1]$) has unit
dual norm in `smoothTypeOneNorm.dual`. -/
theorem dual_smoothTypeOneNorm_support {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1) :
    smoothTypeOneNorm.dual (1 - u₀ ^ 3 / 3, (1 + u₀) / 2) = 1 := by
  have hα : 0 ≤ 1 - u₀ ^ 3 / 3 := by nlinarith [hu₀.1, hu₀.2, pow_nonneg hu₀.1 2]
  have hβ : 0 ≤ (1 + u₀) / 2 := by linarith [hu₀.1]
  refine le_antisymm ?_ ?_
  · rw [smoothTypeOneNorm.dual_le_iff _ _ zero_le_one]
    intro s t
    rw [one_mul]
    calc
      |s * (1 - u₀ ^ 3 / 3) + t * ((1 + u₀) / 2)| ≤
          (1 - u₀ ^ 3 / 3) * |s| + (1 + u₀) / 2 * |t| :=
        (abs_add_le _ _).trans (by
          rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ, mul_comm |s|, mul_comm |t|])
      _ ≤ smoothTypeOneNorm (s, t) := smoothSupportFun_le_smoothTypeOneNorm s t hu₀
  · have hhold := smoothTypeOneNorm.mul_add_mul_le_mul_dual zero_le_one
      (show 0 ≤ 2 * u₀ ^ 2 by positivity) hα hβ
    rw [smoothTypeOneNorm_one_two_mul_sq hu₀] at hhold
    have hpos : 0 < 1 + u₀ ^ 2 + 2 / 3 * u₀ ^ 3 := by
      nlinarith [sq_nonneg u₀, pow_nonneg hu₀.1 3]
    have hlhs : 1 * (1 - u₀ ^ 3 / 3) + 2 * u₀ ^ 2 * ((1 + u₀) / 2) =
        1 + u₀ ^ 2 + 2 / 3 * u₀ ^ 3 := by ring
    rw [hlhs] at hhold
    exact (le_mul_iff_one_le_right hpos).mp hhold

/-- Any dual pair $(1, \beta)$ ($\beta \ge 0$) on the unit sphere of `smoothTypeOneNorm.dual`
satisfies $\beta \le 1/2$, because $(1, 0)$ has unique right slope $1/2$. -/
theorem dual_smoothTypeOneNorm_one_le_half {β : ℝ} (hβ : 0 ≤ β)
    (h1 : smoothTypeOneNorm.dual (1, β) = 1) : β ≤ 1 / 2 := by
  by_contra hgt
  push Not at hgt
  set u₀ : ℝ := min 1 ((β - 1 / 2) / 2)
  have hu₀_pos : 0 < u₀ := lt_min zero_lt_one (by linarith)
  have hu₀_mem : u₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hu₀_pos.le, min_le_left _ _⟩
  have hu₀_le : u₀ ≤ (β - 1 / 2) / 2 := min_le_right _ _
  have hhold := smoothTypeOneNorm.mul_add_mul_le_mul_dual zero_le_one
    (show 0 ≤ 2 * u₀ ^ 2 by positivity) zero_le_one hβ
  rw [smoothTypeOneNorm_one_two_mul_sq hu₀_mem, h1, mul_one] at hhold
  nlinarith [sq_pos_of_pos hu₀_pos]

/-- `smoothTypeOneNorm` fails `HasQuadTypeOneBound` (separating `IsTypeOne` from
`HasQuadTypeOneBound`). -/
theorem not_hasQuadTypeOneBound_smoothTypeOneNorm : ¬ smoothTypeOneNorm.HasQuadTypeOneBound := by
  rintro ⟨b₀, hb₀_pos, C, hC_nn, r, hr_pos, hlow, hupp⟩
  have hb₀_dual : smoothTypeOneNorm.dual (1, b₀) = 1 :=
    (smoothTypeOneNorm.dual_one_eq_one_iff_forall_add_mul_le hb₀_pos.le).mpr hlow
  have hb₀_le : b₀ ≤ 1 / 2 := dual_smoothTypeOneNorm_one_le_half hb₀_pos.le hb₀_dual
  set u₀ : ℝ := min 1 (min (Real.sqrt (r / 2)) (1 / (6 * (C + 1))))
  have hu₀_pos : 0 < u₀ :=
    lt_min zero_lt_one (lt_min (Real.sqrt_pos.mpr (half_pos hr_pos)) (by positivity))
  have hu₀_mem : u₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hu₀_pos.le, min_le_left _ _⟩
  have ht_le_r : 2 * u₀ ^ 2 ≤ r := by
    have hle : u₀ ≤ Real.sqrt (r / 2) := (min_le_right _ _).trans (min_le_left _ _)
    have hsq : u₀ ^ 2 ≤ r / 2 :=
      (pow_le_pow_left₀ hu₀_pos.le hle 2).trans_eq (Real.sq_sqrt (half_pos hr_pos).le)
    linarith
  have hu₀_C : u₀ ≤ 1 / (6 * (C + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have h1 := hupp (2 * u₀ ^ 2) ⟨by positivity, ht_le_r⟩
  rw [smoothTypeOneNorm_one_two_mul_sq hu₀_mem] at h1
  have hCu : 4 * C * u₀ ^ 4 < 2 / 3 * u₀ ^ 3 := by
    have hmul : (6 * (C + 1)) * u₀ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hu₀_C (by positivity)).trans_eq
        (mul_one_div_cancel (by positivity))
    have h4C : 4 * C * u₀ < 2 / 3 := by nlinarith
    nlinarith [pow_pos hu₀_pos 3]
  nlinarith [sq_pos_of_pos hu₀_pos]

/-- `smoothTypeOneNorm` is not polyhedral of type $1$. -/
theorem not_isPolyhedralTypeOne_smoothTypeOneNorm : ¬ smoothTypeOneNorm.IsPolyhedralTypeOne :=
  fun h ↦ not_hasQuadTypeOneBound_smoothTypeOneNorm h.hasQuadTypeOneBound

end VertexRegularity

end AbsoluteNorm

end PaperLib.BishopPhelpsBollobas
