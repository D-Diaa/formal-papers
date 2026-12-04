module

public import PaperLib.Optimization.Submodular.CorrelationGap.Basic

/-!
# Multilinear Extension Calculus and Submodular Increment Inequalities

This module develops coordinate-wise differential calculus, monotonicity, diminishing-returns
concavity, and independent-union increment bounds for the multilinear extension
`PaperLib.Optimization.multilinearExt` of a set function on a finite ground set $E$:

* **Boundary and singleton evaluations**: closed forms `indepProdDist_zero`,
  `indepProdDist_single`, `multilinearExt_zero`, and `multilinearExt_single` at the origin and
  coordinate axes.
* **Coordinate affineness and discrete partial derivatives**: conditioning decomposition
  `multilinearExt_update_eq_sum_filter_notMem`, coordinate affineness `multilinearExt_update`,
  expansion `multilinearExt_eq_update_zero_add`, step difference `multilinearExt_update_sub_update`,
  and discrete partial derivative identities `multilinearExt_update_one_sub_zero_eq` and
  `multilinearExt_update_one_sub_zero_eq_multilinearExt`.
* **Marginal utility**: `multilinearMarginal` with `multilinearMarginal_def`, factorized form
  `multilinearMarginal_eq_one_sub_mul`, expectation identity
  `multilinearMarginal_eq_expect_marginalReturn`, and nonnegativity `multilinearMarginal_nonneg` for
  monotone set functions.
* **Monotonicity, submodularity, and continuity**: `multilinearExt_mono`, antitonicity of discrete
  partial derivatives `multilinearExt_update_one_sub_zero_antitone`, diminishing returns
  `multilinearExt_add_sub_le`, ray scaling concavity `multilinearExt_div_nat_ge`, singleton
  subadditivity `multilinearExt_le_sum_singleton`, directional lower bounds
  `multilinearExt_add_ge_sum_update_one_sub_zero` and
  `multilinearExt_add_ge_sum_multilinearMarginal`, and continuity `continuous_multilinearExt`.
* **Independent-union increment bounds**: exact product-union expectation identity
  `multilinearExt_union_prob_eq` and discrete step increment lower bound
  `multilinearExt_union_prob_sub_ge` for monotone set functions.

## Main declarations

* `PaperLib.Optimization.indepProdDist_zero`, `PaperLib.Optimization.indepProdDist_single`
* `PaperLib.Optimization.multilinearExt_zero`, `PaperLib.Optimization.multilinearExt_single`
* `PaperLib.Optimization.multilinearMarginal`, `PaperLib.Optimization.multilinearMarginal_def`,
  `PaperLib.Optimization.multilinearMarginal_eq_one_sub_mul`,
  `PaperLib.Optimization.multilinearMarginal_eq_expect_marginalReturn`,
  `PaperLib.Optimization.multilinearMarginal_nonneg`
* `PaperLib.Optimization.multilinearExt_update_eq_sum_filter_notMem`,
  `PaperLib.Optimization.multilinearExt_update`,
  `PaperLib.Optimization.multilinearExt_eq_update_zero_add`,
  `PaperLib.Optimization.multilinearExt_update_sub_update`,
  `PaperLib.Optimization.multilinearExt_update_one_sub_zero_eq`,
  `PaperLib.Optimization.multilinearExt_update_one_sub_zero_nonneg`,
  `PaperLib.Optimization.multilinearExt_update_zero_le_one`,
  `PaperLib.Optimization.multilinearExt_update_one_sub_zero_eq_multilinearExt`
* `PaperLib.Optimization.multilinearExt_mono`,
  `PaperLib.Optimization.multilinearExt_update_one_sub_zero_antitone`,
  `PaperLib.Optimization.multilinearExt_add_sub_le`,
  `PaperLib.Optimization.multilinearExt_div_nat_ge`,
  `PaperLib.Optimization.multilinearExt_le_sum_singleton`,
  `PaperLib.Optimization.multilinearExt_add_ge_sum_update_one_sub_zero`,
  `PaperLib.Optimization.multilinearExt_add_ge_sum_multilinearMarginal`,
  `PaperLib.Optimization.continuous_multilinearExt`
* `PaperLib.Optimization.multilinearExt_union_prob_eq`,
  `PaperLib.Optimization.multilinearExt_union_prob_sub_ge`

All results in this module are proved under standard Lean axioms.
-/

public section

open scoped BigOperators

namespace PaperLib.Optimization

section BoundaryAndAffine

variable {E : Type*} [Fintype E]

/-- At the zero marginal vector, `indepProdDist 0` concentrates unit mass on `∅`. -/
@[simp, grind =]
theorem indepProdDist_zero [DecidableEq E] (U : Finset E) :
    indepProdDist (0 : E → ℝ) U = if U = ∅ then 1 else 0 := by
  rw [indepProdDist_eq_prod]
  by_cases hU : U = ∅
  · subst hU
    simp
  · simp only [hU, ↓reduceIte]
    rcases Finset.nonempty_iff_ne_empty.mpr hU with ⟨e, he⟩
    exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he])

/-- Along a single-coordinate vector `Function.update 0 e t`, `indepProdDist` assigns weight `t`
to `{e}`, `1 - t` to `∅`, and `0` to all other subsets. -/
@[simp, grind =]
theorem indepProdDist_single [DecidableEq E] (e : E) (t : ℝ) (U : Finset E) :
    indepProdDist (Function.update (0 : E → ℝ) e t) U =
      if U = {e} then t else if U = ∅ then 1 - t else 0 := by
  rw [indepProdDist_eq_prod]
  by_cases hsub : U ⊆ {e}
  · rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
    · have hne : (∅ : Finset E) ≠ {e} := (Finset.singleton_ne_empty e).symm
      simp only [hne, ↓reduceIte]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
      simp only [Finset.notMem_empty, ↓reduceIte, Function.update_self]
      have hrest : (∏ a ∈ Finset.univ.erase e,
          (1 - Function.update (0 : E → ℝ) e t a)) = 1 := by
        refine Finset.prod_eq_one fun a ha ↦ ?_
        have hne' : a ≠ e := Finset.ne_of_mem_erase ha
        simp [hne']
      rw [hrest, mul_one]
    · simp only [↓reduceIte]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
      simp only [Finset.mem_singleton, ↓reduceIte, Function.update_self]
      have hrest : (∏ a ∈ Finset.univ.erase e,
          (if a = e then Function.update (0 : E → ℝ) e t a
            else 1 - Function.update (0 : E → ℝ) e t a)) = 1 := by
        refine Finset.prod_eq_one fun a ha ↦ ?_
        have hne' : a ≠ e := Finset.ne_of_mem_erase ha
        simp [hne']
      rw [hrest, mul_one]
  · have hne1 : U ≠ {e} := fun h ↦ hsub (by rw [h])
    have hne2 : U ≠ ∅ := fun h ↦ hsub (by rw [h]; exact Finset.empty_subset _)
    simp only [hne1, hne2, ↓reduceIte]
    rw [Finset.not_subset] at hsub
    rcases hsub with ⟨a, haU, hae⟩
    rw [Finset.mem_singleton] at hae
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [haU, hae])

/-- Evaluating `multilinearExt h` at the zero vector yields `h ∅`. -/
@[simp, grind =]
theorem multilinearExt_zero (h : Finset E → ℝ) :
    multilinearExt h 0 = h ∅ := by
  classical
  simp [multilinearExt_def, setExpectation_def]

/-- Evaluating `multilinearExt h` along a single coordinate `Function.update 0 e t` interpolates
linearly between `h ∅` and `h {e}`. -/
@[simp, grind =]
theorem multilinearExt_single [DecidableEq E] (h : Finset E → ℝ) (e : E) (t : ℝ) :
    multilinearExt h (Function.update (0 : E → ℝ) e t) =
      (1 - t) * h ∅ + t * h {e} := by
  simp only [multilinearExt_def, setExpectation_def, indepProdDist_single]
  have hsplit : ∀ U : Finset E,
      (if U = {e} then t else if U = ∅ then 1 - t else 0) * h U =
        (if U = {e} then t * h {e} else 0) + (if U = ∅ then (1 - t) * h ∅ else 0) := by
    intro U
    by_cases h1 : U = {e}
    · subst h1
      simp [Finset.singleton_ne_empty]
    · by_cases h2 : U = ∅
      · subst h2
        simp [h1]
      · simp [h1, h2]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp
  ring

/-- The marginal utility $F(y[e \mapsto 1]) - F(y)$ of element $e$ at fractional point $y$
for the multilinear extension $F = \mathrm{multilinearExt}\,h$. -/
@[expose] noncomputable def multilinearMarginal [DecidableEq E] (h : Finset E → ℝ) (y : E → ℝ)
    (e : E) : ℝ :=
  multilinearExt h (Function.update y e 1) - multilinearExt h y

/-- Definitional formula for `PaperLib.Optimization.multilinearMarginal`. -/
theorem multilinearMarginal_def [DecidableEq E] (h : Finset E → ℝ) (y : E → ℝ) (e : E) :
    multilinearMarginal h y e =
      multilinearExt h (Function.update y e 1) - multilinearExt h y :=
  rfl

/-- `multilinearMarginal` vanishes on the zero set function. -/
@[simp, grind =]
theorem multilinearMarginal_zero_left [DecidableEq E] (y : E → ℝ) (e : E) :
    multilinearMarginal 0 y e = 0 := by
  simp [multilinearMarginal_def, multilinearExt_def]

/-- `multilinearMarginal` vanishes on any constant set function. -/
theorem multilinearMarginal_const [DecidableEq E] (c : ℝ) (y : E → ℝ) (e : E) :
    multilinearMarginal (fun _ ↦ c) y e = 0 := by
  simp [multilinearMarginal_def, multilinearExt_const]

/-- `multilinearMarginal h y e` vanishes whenever `y e = 1`. -/
@[simp, grind =]
theorem multilinearMarginal_of_apply_eq_one [DecidableEq E] (h : Finset E → ℝ) {y : E → ℝ}
    {e : E} (hy : y e = 1) :
    multilinearMarginal h y e = 0 := by
  have hupd : Function.update y e 1 = y := by
    rw [← hy, Function.update_eq_self]
  simp [multilinearMarginal_def, hupd]

private lemma indepProdDist_update_of_notMem [DecidableEq E] (x : E → ℝ) {e : E} {U : Finset E}
    (he : e ∉ U) (t : ℝ) :
    indepProdDist (Function.update x e t) U =
      (1 - t) * (∏ a ∈ U, x a) * (∏ a ∈ (Finset.univ.erase e) \ U, (1 - x a)) := by
  rw [indepProdDist_eq_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
  simp only [he, ↓reduceIte, Function.update_self]
  rw [mul_assoc]
  congr 1
  have hpart : (Finset.univ.erase e).filter (fun a ↦ a ∈ U) = U := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h ↦ h.2, fun ha ↦ ⟨fun h ↦ he (h ▸ ha), ha⟩⟩
  have hcompl : (Finset.univ.erase e).filter (fun a ↦ a ∉ U) = (Finset.univ.erase e) \ U := by
    ext a
    simp [Finset.mem_sdiff]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase e) (fun a ↦ a ∈ U)]
  rw [hpart, hcompl]
  congr 1
  · refine Finset.prod_congr rfl fun a ha ↦ ?_
    have hne : a ≠ e := fun h ↦ he (h ▸ ha)
    simp [ha, hne]
  · refine Finset.prod_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_erase] at ha
    simp [ha.2, ha.1.1]

private lemma indepProdDist_update_insert_of_notMem [DecidableEq E] (x : E → ℝ) {e : E}
    {U : Finset E} (he : e ∉ U) (t : ℝ) :
    indepProdDist (Function.update x e t) (insert e U) =
      t * (∏ a ∈ U, x a) * (∏ a ∈ (Finset.univ.erase e) \ U, (1 - x a)) := by
  rw [indepProdDist_eq_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
  simp only [Finset.mem_insert_self, ↓reduceIte, Function.update_self]
  rw [mul_assoc]
  congr 1
  have hpart : (Finset.univ.erase e).filter (fun a ↦ a ∈ insert e U) = U := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert]
    refine ⟨fun h ↦ h.2.resolve_left h.1, fun ha ↦ ⟨fun h ↦ he (h ▸ ha), Or.inr ha⟩⟩
  have hcompl : (Finset.univ.erase e).filter (fun a ↦ a ∉ insert e U) =
      (Finset.univ.erase e) \ U := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
      not_or, Finset.mem_sdiff]
    tauto
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase e) (fun a ↦ a ∈ insert e U)]
  rw [hpart, hcompl]
  congr 1
  · refine Finset.prod_congr rfl fun a ha ↦ ?_
    have hne : a ≠ e := fun h ↦ he (h ▸ ha)
    simp [ha, hne]
  · refine Finset.prod_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_erase] at ha
    simp [ha.2, ha.1.1]

/-- Coordinate decomposition of `multilinearExt h (Function.update x e t)` by conditioning on
whether $e \in U$. -/
theorem multilinearExt_update_eq_sum_filter_notMem [DecidableEq E] (h : Finset E → ℝ) (x : E → ℝ)
    (e : E) (t : ℝ) :
    multilinearExt h (Function.update x e t) =
      ∑ U ∈ Finset.univ.filter (fun U : Finset E ↦ e ∉ U),
        ((1 - t) * h U + t * h (insert e U)) *
          (∏ a ∈ U, x a) * (∏ a ∈ (Finset.univ.erase e) \ U, (1 - x a)) := by
  rw [multilinearExt_def, setExpectation_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun U : Finset E ↦ e ∉ U)]
  rw [add_comm]
  have hbij : (∑ U ∈ Finset.univ.filter (fun U : Finset E ↦ ¬e ∉ U),
      indepProdDist (Function.update x e t) U * h U) =
      ∑ U ∈ Finset.univ.filter (fun U : Finset E ↦ e ∉ U),
        indepProdDist (Function.update x e t) (insert e U) * h (insert e U) := by
    refine Finset.sum_bij (fun V _ ↦ V.erase e) ?_ ?_ ?_ ?_
    · intro V _
      simp
    · intro V₁ hV₁ V₂ hV₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hV₁ hV₂
      rw [← Finset.insert_erase hV₁, ← Finset.insert_erase hV₂, hEq]
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
      refine ⟨insert e U, by simp, Finset.erase_insert hU⟩
    · intro V hV
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hV
      rw [Finset.insert_erase hV]
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
  rw [indepProdDist_update_of_notMem x hU t, indepProdDist_update_insert_of_notMem x hU t]
  ring

/-- Coordinate affineness of `multilinearExt`:
$F(x[e \mapsto t]) = F(x[e \mapsto 0]) + t (F(x[e \mapsto 1]) - F(x[e \mapsto 0]))$. -/
theorem multilinearExt_update [DecidableEq E] (h : Finset E → ℝ) (x : E → ℝ) (e : E) (t : ℝ) :
    multilinearExt h (Function.update x e t) =
      multilinearExt h (Function.update x e 0) +
        t * (multilinearExt h (Function.update x e 1) -
          multilinearExt h (Function.update x e 0)) := by
  rw [multilinearExt_update_eq_sum_filter_notMem h x e t,
    multilinearExt_update_eq_sum_filter_notMem h x e 0,
    multilinearExt_update_eq_sum_filter_notMem h x e 1,
    ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  ring

/-- Affine expansion of `multilinearExt h x` along coordinate $e$. -/
theorem multilinearExt_eq_update_zero_add [DecidableEq E] (h : Finset E → ℝ) (x : E → ℝ)
    (e : E) :
    multilinearExt h x =
      multilinearExt h (Function.update x e 0) +
        x e * (multilinearExt h (Function.update x e 1) -
          multilinearExt h (Function.update x e 0)) := by
  conv_lhs => rw [← Function.update_eq_self e x]
  exact multilinearExt_update h x e (x e)

/-- Increment of `multilinearExt h` under replacing coordinate $e$ from $a$ to $b$. -/
theorem multilinearExt_update_sub_update [DecidableEq E] (h : Finset E → ℝ) (x : E → ℝ) (e : E)
    (a b : ℝ) :
    multilinearExt h (Function.update x e b) - multilinearExt h (Function.update x e a) =
      (b - a) * (multilinearExt h (Function.update x e 1) -
        multilinearExt h (Function.update x e 0)) := by
  rw [multilinearExt_update h x e b, multilinearExt_update h x e a]
  ring

/-- Factorized formula for `multilinearMarginal h y e` in terms of `1 - y e` and the discrete
coordinate derivative $F(y[e \mapsto 1]) - F(y[e \mapsto 0])$. -/
theorem multilinearMarginal_eq_one_sub_mul [DecidableEq E] (h : Finset E → ℝ) (y : E → ℝ) (e : E) :
    multilinearMarginal h y e =
      (1 - y e) * (multilinearExt h (Function.update y e 1) -
        multilinearExt h (Function.update y e 0)) := by
  rw [multilinearMarginal_def, multilinearExt_eq_update_zero_add h y e]
  ring

/-- Expectation formula for `multilinearMarginal`:
$F(y[e \mapsto 1]) - F(y) = \mathbb{E}_{U \sim \theta^{\mathrm{ind}}_y}[h(U \cup \{e\}) - h(U)]$.
-/
theorem multilinearMarginal_eq_expect_marginalReturn [DecidableEq E] (h : Finset E → ℝ)
    (y : E → ℝ) (e : E) :
    multilinearMarginal h y e =
      ∑ U : Finset E, indepProdDist y U * marginalReturn h e U := by
  have hExpect : (∑ U : Finset E, indepProdDist y U * h (insert e U)) =
      multilinearExt h (Function.update y e 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun U : Finset E ↦ e ∉ U)]
    have hbij : (∑ U ∈ Finset.univ.filter (fun U : Finset E ↦ ¬e ∉ U),
        indepProdDist y U * h (insert e U)) =
        ∑ U ∈ Finset.univ.filter (fun U : Finset E ↦ e ∉ U),
          indepProdDist y (insert e U) * h (insert e U) := by
      refine Finset.sum_bij (fun V _ ↦ V.erase e) ?_ ?_ ?_ ?_
      · intro V _
        simp
      · intro V₁ hV₁ V₂ hV₂ hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hV₁ hV₂
        rw [← Finset.insert_erase hV₁, ← Finset.insert_erase hV₂, hEq]
      · intro U hU
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
        refine ⟨insert e U, by simp, Finset.erase_insert hU⟩
      · intro V hV
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hV
        rw [Finset.insert_erase hV, Finset.insert_eq_of_mem hV]
    rw [hbij, ← Finset.sum_add_distrib, multilinearExt_update_eq_sum_filter_notMem h y e 1]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    have hy0 := indepProdDist_update_of_notMem y hU (y e)
    have hy1 := indepProdDist_update_insert_of_notMem y hU (y e)
    rw [Function.update_eq_self] at hy0 hy1
    rw [hy0, hy1]
    ring
  rw [multilinearMarginal_def, ← hExpect, multilinearExt_def, setExpectation_def,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [marginalReturn_def]
  ring

/-- Expansion of the discrete partial derivative $F(x[e \mapsto 1]) - F(x[e \mapsto 0])$ over
subsets $U \subseteq E \setminus \{e\}$. -/
theorem multilinearExt_update_one_sub_zero_eq [DecidableEq E] (h : Finset E → ℝ) (x : E → ℝ)
    (e : E) :
    multilinearExt h (Function.update x e 1) - multilinearExt h (Function.update x e 0) =
      ∑ U ∈ Finset.univ.filter (fun U : Finset E ↦ e ∉ U),
        (h (insert e U) - h U) *
          (∏ a ∈ U, x a) * (∏ a ∈ (Finset.univ.erase e) \ U, (1 - x a)) := by
  rw [multilinearExt_update_eq_sum_filter_notMem h x e 1,
    multilinearExt_update_eq_sum_filter_notMem h x e 0, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  ring

/-- For a monotone set function $h$ and $x \in [0, 1]^E$, every coordinate partial derivative
$F(x[e \mapsto 1]) - F(x[e \mapsto 0])$ is nonnegative. -/
theorem multilinearExt_update_one_sub_zero_nonneg [DecidableEq E] {h : Finset E → ℝ}
    (hmono : Monotone h) {x : E → ℝ} (hx0 : ∀ a, 0 ≤ x a) (hx1 : ∀ a, x a ≤ 1) (e : E) :
    0 ≤ multilinearExt h (Function.update x e 1) - multilinearExt h (Function.update x e 0) := by
  rw [multilinearExt_update_one_sub_zero_eq]
  refine Finset.sum_nonneg fun U _ ↦ ?_
  have h1 : 0 ≤ h (insert e U) - h U :=
    sub_nonneg.mpr (hmono (Finset.subset_insert e U))
  have h2 : 0 ≤ ∏ a ∈ U, x a := Finset.prod_nonneg fun a _ ↦ hx0 a
  have h3 : 0 ≤ ∏ a ∈ (Finset.univ.erase e) \ U, (1 - x a) :=
    Finset.prod_nonneg fun a _ ↦ by linarith [hx1 a]
  positivity

/-- For a monotone set function $h$ and $x \in [0, 1]^E$, every coordinate partial derivative
$F(x[e \mapsto 1]) - F(x[e \mapsto 0])$ is nonnegative (alias for
`multilinearExt_update_one_sub_zero_nonneg`). -/
theorem multilinearExt_update_zero_le_one [DecidableEq E] {h : Finset E → ℝ} (hmono : Monotone h)
    {x : E → ℝ} (hx0 : ∀ a, 0 ≤ x a) (hx1 : ∀ a, x a ≤ 1) (e : E) :
    0 ≤ multilinearExt h (Function.update x e 1) - multilinearExt h (Function.update x e 0) :=
  multilinearExt_update_one_sub_zero_nonneg hmono hx0 hx1 e

/-- For a monotone set function $h$ and $y \in [0, 1]^E$, `multilinearMarginal h y e` is
nonnegative. -/
theorem multilinearMarginal_nonneg [DecidableEq E] {h : Finset E → ℝ} (hmono : Monotone h)
    {y : E → ℝ} (hy0 : ∀ a, 0 ≤ y a) (hy1 : ∀ a, y a ≤ 1) (e : E) :
    0 ≤ multilinearMarginal h y e := by
  rw [multilinearMarginal_eq_one_sub_mul]
  exact mul_nonneg (by linarith [hy1 e])
    (multilinearExt_update_one_sub_zero_nonneg hmono hy0 hy1 e)

/-- The discrete partial derivative $F(x[e \mapsto 1]) - F(x[e \mapsto 0])$ equals the
multilinear extension of $U \mapsto h(U \cup \{e\}) - h(U \setminus \{e\})$. -/
theorem multilinearExt_update_one_sub_zero_eq_multilinearExt [DecidableEq E] (h : Finset E → ℝ)
    (x : E → ℝ) (e : E) :
    multilinearExt h (Function.update x e 1) - multilinearExt h (Function.update x e 0) =
      multilinearExt (fun U ↦ h (insert e U) - h (U.erase e)) x := by
  have hconst : multilinearExt (fun U ↦ h (insert e U) - h (U.erase e)) x =
      multilinearExt (fun U ↦ h (insert e U) - h (U.erase e)) (Function.update x e 0) := by
    rw [multilinearExt_eq_update_zero_add (fun U ↦ h (insert e U) - h (U.erase e)) x e]
    have hdiff : multilinearExt (fun U ↦ h (insert e U) - h (U.erase e)) (Function.update x e 1) -
        multilinearExt (fun U ↦ h (insert e U) - h (U.erase e)) (Function.update x e 0) = 0 := by
      rw [multilinearExt_update_one_sub_zero_eq]
      refine Finset.sum_eq_zero fun U hU ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
      simp [Finset.erase_insert hU, Finset.erase_eq_of_notMem hU]
    rw [hdiff, mul_zero, add_zero]
  rw [hconst, multilinearExt_update_one_sub_zero_eq,
    multilinearExt_update_eq_sum_filter_notMem _ x e 0]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
  simp [Finset.erase_eq_of_notMem hU]

end BoundaryAndAffine

section MonotonicityAndSubmodularity

variable {E : Type*} [Fintype E]

private lemma multilinearExt_mono_on_finset {h : Finset E → ℝ} (hmono : Monotone h) :
    ∀ (S : Finset E) {x y : E → ℝ},
      (∀ a, 0 ≤ x a) → (∀ a, y a ≤ 1) → (∀ a, x a ≤ y a) →
      (∀ a ∉ S, x a = y a) →
      multilinearExt h x ≤ multilinearExt h y := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro x y _ _ _ hEq
    have hxy : x = y := funext fun a ↦ hEq a (Finset.notMem_empty a)
    rw [hxy]
  | @insert e S heS ih =>
    intro x y hx0 hy1 hxy hEq
    let z := Function.update x e (y e)
    have hxz : multilinearExt h x ≤ multilinearExt h z := by
      have h1 : multilinearExt h z - multilinearExt h x =
          (y e - x e) * (multilinearExt h (Function.update x e 1) -
            multilinearExt h (Function.update x e 0)) := by
        simpa [z] using multilinearExt_update_sub_update h x e (x e) (y e)
      have h2 : 0 ≤ multilinearExt h (Function.update x e 1) -
          multilinearExt h (Function.update x e 0) :=
        multilinearExt_update_one_sub_zero_nonneg hmono hx0 (fun a ↦ (hxy a).trans (hy1 a)) e
      have h3 : 0 ≤ y e - x e := sub_nonneg.mpr (hxy e)
      linarith [mul_nonneg h3 h2]
    have hzy : multilinearExt h z ≤ multilinearExt h y := by
      refine ih (fun a ↦ ?_) hy1 (fun a ↦ ?_) (fun a haS ↦ ?_)
      · by_cases ha : a = e
        · subst ha
          simp only [z, Function.update_self]
          exact (hx0 a).trans (hxy a)
        · simp [z, ha, hx0 a]
      · by_cases ha : a = e
        · subst ha; simp [z]
        · simp [z, ha, hxy a]
      · by_cases ha : a = e
        · subst ha; simp [z]
        · simp only [z, ne_eq, ha, not_false_eq_true, Function.update_of_ne]
          exact hEq a (by simp [ha, haS])
    exact hxz.trans hzy

/-- Monotonicity of `multilinearExt h` on $[0, 1]^E$ for any monotone set function $h$. -/
theorem multilinearExt_mono {h : Finset E → ℝ} (hmono : Monotone h)
    {x y : E → ℝ} (hx0 : ∀ a, 0 ≤ x a) (hy1 : ∀ a, y a ≤ 1) (hxy : x ≤ y) :
    multilinearExt h x ≤ multilinearExt h y :=
  multilinearExt_mono_on_finset hmono Finset.univ hx0 hy1 hxy
    (fun _ h ↦ (h (Finset.mem_univ _)).elim)

private lemma multilinearExt_antitone_on_finset {g : Finset E → ℝ}
    (hanti : Antitone g) :
    ∀ (S : Finset E) {x y : E → ℝ},
      (∀ a, 0 ≤ x a) → (∀ a, y a ≤ 1) → (∀ a, x a ≤ y a) →
      (∀ a ∉ S, x a = y a) →
      multilinearExt g y ≤ multilinearExt g x := by
  classical
  intro S x y hx0 hy1 hxy hEq
  have hmono : Monotone (fun U ↦ -g U) := fun _ _ hUV ↦ neg_le_neg (hanti hUV)
  have hneg : ∀ w : E → ℝ, multilinearExt (fun U ↦ -g U) w = -multilinearExt g w := by
    intro w
    simp [multilinearExt_def, setExpectation_def, mul_neg, Finset.sum_neg_distrib]
  have hle := multilinearExt_mono_on_finset hmono S hx0 hy1 hxy hEq
  rw [hneg, hneg] at hle
  linarith

/-- For a submodular set function $h$, the discrete partial derivative
$F(x[e \mapsto 1]) - F(x[e \mapsto 0])$ is antitone in $x \in [0, 1]^E$. -/
theorem multilinearExt_update_one_sub_zero_antitone [DecidableEq E] {h : Finset E → ℝ}
    (hsub : TauCeti.IsSubmodular h) {x y : E → ℝ}
    (hx0 : ∀ a, 0 ≤ x a) (hy1 : ∀ a, y a ≤ 1) (hxy : x ≤ y) (e : E) :
    multilinearExt h (Function.update y e 1) - multilinearExt h (Function.update y e 0) ≤
      multilinearExt h (Function.update x e 1) - multilinearExt h (Function.update x e 0) := by
  rw [multilinearExt_update_one_sub_zero_eq_multilinearExt h y e,
    multilinearExt_update_one_sub_zero_eq_multilinearExt h x e]
  have hanti : Antitone (fun U : Finset E ↦ h (insert e U) - h (U.erase e)) := by
    intro U V hUV
    have hmr := hsub.marginalReturn_le_of_subset
      (Finset.erase_subset_erase e hUV) (Finset.notMem_erase e V)
    have hins : ∀ W : Finset E, insert e (W.erase e) = insert e W := fun W ↦ by
      ext a
      by_cases ha : a = e <;> simp [ha]
    simpa only [marginalReturn_def, hins] using hmr
  exact multilinearExt_antitone_on_finset hanti Finset.univ hx0 hy1 hxy
    (fun _ h ↦ (h (Finset.mem_univ _)).elim)

private lemma multilinearExt_add_sub_le_on_finset [DecidableEq E] {h : Finset E → ℝ}
    (hsub : TauCeti.IsSubmodular h) :
    ∀ (S : Finset E) {u v d : E → ℝ},
      (∀ a, 0 ≤ u a) → (∀ a, u a ≤ v a) → (∀ a, 0 ≤ d a) → (∀ a, v a + d a ≤ 1) →
      (∀ a ∉ S, d a = 0) →
      multilinearExt h (v + d) - multilinearExt h v ≤
        multilinearExt h (u + d) - multilinearExt h u := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro u v d _ _ _ _ hd
    have hd0 : d = 0 := funext fun a ↦ hd a (Finset.notMem_empty a)
    simp [hd0]
  | @insert e S heS ih =>
    intro u v d hu0 huv hd0 hvd1 hd
    let d' := Function.update d e 0
    have hd'_nonneg : ∀ a, 0 ≤ d' a := by
      intro a
      by_cases ha : a = e
      · subst ha; simp [d']
      · simp [d', ha, hd0 a]
    have hvd'1 : ∀ a, v a + d' a ≤ 1 := by
      intro a
      by_cases ha : a = e
      · subst ha
        simp only [d', Function.update_self, add_zero]
        linarith [hd0 a, hvd1 a]
      · simp [d', ha, hvd1 a]
    have hd'_S : ∀ a ∉ S, d' a = 0 := by
      intro a haS
      by_cases ha : a = e
      · subst ha; simp [d']
      · simp only [d', ne_eq, ha, not_false_eq_true, Function.update_of_ne]
        exact hd a (by simp [ha, haS])
    have hstep_ih := ih hu0 huv hd'_nonneg hvd'1 hd'_S
    have hupd_v : Function.update (v + d') e (v e + d e) = v + d := by
      ext a
      by_cases ha : a = e
      · subst ha; simp [d']
      · simp [d', ha]
    have hupd_v0 : Function.update (v + d') e (v e) = v + d' := by
      ext a
      by_cases ha : a = e
      · subst ha; simp [d']
      · simp [d', ha]
    have hupd_u : Function.update (u + d') e (u e + d e) = u + d := by
      ext a
      by_cases ha : a = e
      · subst ha; simp [d']
      · simp [d', ha]
    have hupd_u0 : Function.update (u + d') e (u e) = u + d' := by
      ext a
      by_cases ha : a = e
      · subst ha; simp [d']
      · simp [d', ha]
    have hdiff_v : multilinearExt h (v + d) - multilinearExt h (v + d') =
        d e * (multilinearExt h (Function.update (v + d') e 1) -
          multilinearExt h (Function.update (v + d') e 0)) := by
      have h1 := multilinearExt_update_sub_update h (v + d') e (v e) (v e + d e)
      rw [hupd_v, hupd_v0, add_sub_cancel_left] at h1
      exact h1
    have hdiff_u : multilinearExt h (u + d) - multilinearExt h (u + d') =
        d e * (multilinearExt h (Function.update (u + d') e 1) -
          multilinearExt h (Function.update (u + d') e 0)) := by
      have h1 := multilinearExt_update_sub_update h (u + d') e (u e) (u e + d e)
      rw [hupd_u, hupd_u0, add_sub_cancel_left] at h1
      exact h1
    have hanti := multilinearExt_update_one_sub_zero_antitone hsub
      (x := u + d') (y := v + d')
      (fun a ↦ add_nonneg (hu0 a) (hd'_nonneg a)) hvd'1
      (fun a ↦ add_le_add (huv a) le_rfl) e
    have hmul := mul_le_mul_of_nonneg_left hanti (hd0 e)
    linarith

/-- **Diminishing returns of `multilinearExt`**: for any submodular set function $h$, any
$0 \le u \le v$, and any nonnegative step $d \ge 0$ with $v + d \le 1$,
$F(v + d) - F(v) \le F(u + d) - F(u)$. -/
theorem multilinearExt_add_sub_le [DecidableEq E] {h : Finset E → ℝ}
    (hsub : TauCeti.IsSubmodular h) {u v d : E → ℝ}
    (hu0 : ∀ a, 0 ≤ u a) (huv : u ≤ v) (hd0 : ∀ a, 0 ≤ d a)
    (hvd1 : ∀ a, v a + d a ≤ 1) :
    multilinearExt h (v + d) - multilinearExt h v ≤
      multilinearExt h (u + d) - multilinearExt h u :=
  multilinearExt_add_sub_le_on_finset hsub Finset.univ hu0 huv hd0 hvd1
    (fun _ h ↦ (h (Finset.mem_univ _)).elim)

/-- **Ray concavity / down-scaling lower bound**: if $h$ is submodular with $h(\emptyset) \ge 0$,
then for any $x \in [0, 1]^E$ and integer $m \ge 1$, $F(x) / m \le F(x / m)$. -/
theorem multilinearExt_div_nat_ge [DecidableEq E] {h : Finset E → ℝ}
    (hsub : TauCeti.IsSubmodular h) (h0 : 0 ≤ h ∅) {x : E → ℝ}
    (hx0 : ∀ a, 0 ≤ x a) (hx1 : ∀ a, x a ≤ 1) {m : ℕ} (hm : 0 < m) :
    multilinearExt h x / (m : ℝ) ≤ multilinearExt h (fun e ↦ x e / (m : ℝ)) := by
  let d : E → ℝ := fun e ↦ x e / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hd0 : ∀ a, 0 ≤ d a := fun a ↦ div_nonneg (hx0 a) hm_pos.le
  have hstep : ∀ k : ℕ, k ≤ m →
      multilinearExt h ((k : ℝ) • d) - multilinearExt h 0 ≤
        (k : ℝ) * (multilinearExt h d - multilinearExt h 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hkm
      have hk_le : k ≤ m := Nat.le_of_succ_le hkm
      have h1 := ih hk_le
      have hkd_le : ∀ a, ((k : ℝ) • d) a + d a ≤ 1 := by
        intro a
        have hsum : ((k : ℝ) • d) a + d a = ((k + 1 : ℝ) / (m : ℝ)) * x a := by
          simp only [Pi.smul_apply, smul_eq_mul, d]
          ring
        rw [hsum]
        have hfrac : (k + 1 : ℝ) / (m : ℝ) ≤ 1 := by
          rw [div_le_iff₀ hm_pos, one_mul]
          exact_mod_cast hkm
        nlinarith [hx0 a, hx1 a]
      have h2 := multilinearExt_add_sub_le hsub (u := 0) (v := (k : ℝ) • d) (d := d)
        (fun _ ↦ le_rfl) (fun a ↦ mul_nonneg (Nat.cast_nonneg k) (hd0 a)) hd0 hkd_le
      have hrew : (k : ℝ) • d + d = (((k + 1 : ℕ) : ℝ)) • d := by
        ext a
        simp [Pi.add_apply, Pi.smul_apply, add_mul]
      rw [hrew, zero_add] at h2
      have hcast : (((k + 1 : ℕ) : ℝ) * (multilinearExt h d - multilinearExt h 0)) =
          (k : ℝ) * (multilinearExt h d - multilinearExt h 0) +
            (multilinearExt h d - multilinearExt h 0) := by
        push_cast
        ring
      rw [hcast]
      linarith
  have hm_step := hstep m le_rfl
  have hmd : (m : ℝ) • d = x := by
    ext a
    simp [d, mul_div_cancel₀ _ hm_pos.ne']
  rw [hmd, multilinearExt_zero] at hm_step
  rw [div_le_iff₀ hm_pos]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  nlinarith

private lemma multilinearExt_le_sum_singleton_on_finset [DecidableEq E] {h : Finset E → ℝ}
    (hsub : TauCeti.IsSubmodular h) :
    ∀ (S : Finset E) {x : E → ℝ},
      (∀ a, 0 ≤ x a) → (∀ a, x a ≤ 1) → (∀ a ∉ S, x a = 0) →
      multilinearExt h x - h ∅ ≤ ∑ e ∈ S, x e * (h {e} - h ∅) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro x _ _ hxS
    have hx0 : x = 0 := funext fun a ↦ hxS a (Finset.notMem_empty a)
    simp [hx0]
  | @insert e S heS ih =>
    intro x hx0 hx1 hxS
    let x' := Function.update x e 0
    let d := Function.update (0 : E → ℝ) e (x e)
    have hsplit : x' + d = x := by
      ext a
      by_cases ha : a = e
      · subst ha; simp [x', d]
      · simp [x', d, ha]
    have hx'0 : ∀ a, 0 ≤ x' a := by
      intro a
      by_cases ha : a = e
      · subst ha; simp [x']
      · simp [x', ha, hx0 a]
    have hx'1 : ∀ a, x' a ≤ 1 := by
      intro a
      by_cases ha : a = e
      · subst ha; simp [x']
      · simp [x', ha, hx1 a]
    have hx'S : ∀ a ∉ S, x' a = 0 := by
      intro a haS
      by_cases ha : a = e
      · subst ha; simp [x']
      · simp only [x', ne_eq, ha, not_false_eq_true, Function.update_of_ne]
        exact hxS a (by simp [ha, haS])
    have hd0 : ∀ a, 0 ≤ d a := by
      intro a
      by_cases ha : a = e
      · subst ha; simp [d, hx0 a]
      · simp [d, ha]
    have hxd1 : ∀ a, x' a + d a ≤ 1 := fun a ↦ by
      have ha : x' a + d a = x a := congr_fun hsplit a
      rw [ha]
      exact hx1 a
    have hstep := multilinearExt_add_sub_le hsub (u := 0) (v := x') (d := d)
      (fun _ ↦ le_rfl) hx'0 hd0 hxd1
    rw [hsplit, zero_add, multilinearExt_single, multilinearExt_zero] at hstep
    have hih := ih hx'0 hx'1 hx'S
    have hsum_eq : (∑ a ∈ S, x' a * (h {a} - h ∅)) = ∑ a ∈ S, x a * (h {a} - h ∅) := by
      refine Finset.sum_congr rfl fun a haS ↦ ?_
      have hne : a ≠ e := fun h ↦ heS (h ▸ haS)
      simp [x', hne]
    rw [hsum_eq] at hih
    rw [Finset.sum_insert heS]
    linarith

/-- **Singleton subadditivity of `multilinearExt`**: if $h$ is submodular with $h(\emptyset) = 0$,
then for any $x \in [0, 1]^E$, $F(x) \le \sum_{e \in E} x_e h(\{e\})$. -/
theorem multilinearExt_le_sum_singleton [DecidableEq E] {h : Finset E → ℝ}
    (hsub : TauCeti.IsSubmodular h) (h0 : h ∅ = 0) {x : E → ℝ}
    (hx0 : ∀ a, 0 ≤ x a) (hx1 : ∀ a, x a ≤ 1) :
    multilinearExt h x ≤ ∑ e : E, x e * h {e} := by
  have hle := multilinearExt_le_sum_singleton_on_finset hsub Finset.univ hx0 hx1
    (fun _ h ↦ (h (Finset.mem_univ _)).elim)
  simpa [h0] using hle

private lemma multilinearExt_add_ge_sum_on_finset [DecidableEq E] {h : Finset E → ℝ}
    (hsub : TauCeti.IsSubmodular h) :
    ∀ (S : Finset E) {u d : E → ℝ},
      (∀ a, 0 ≤ u a) → (∀ a, 0 ≤ d a) → (∀ a, u a + d a ≤ 1) →
      (∀ a ∉ S, d a = 0) →
      (∑ e ∈ S, d e * (multilinearExt h (Function.update (u + d) e 1) -
        multilinearExt h (Function.update (u + d) e 0))) ≤
        multilinearExt h (u + d) - multilinearExt h u := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro u d _ _ _ hd
    have hd0 : d = 0 := funext fun a ↦ hd a (Finset.notMem_empty a)
    simp [hd0]
  | @insert e S heS ih =>
    intro u d hu0 hd0 hud1 hd
    let d' := Function.update d e 0
    have hd'0 : ∀ a, 0 ≤ d' a := by
      intro a
      by_cases ha : a = e
      · subst ha; simp [d']
      · simp [d', ha, hd0 a]
    have hud'1 : ∀ a, u a + d' a ≤ 1 := by
      intro a
      by_cases ha : a = e
      · subst ha
        simp only [d', Function.update_self, add_zero]
        linarith [hd0 a, hud1 a]
      · simp [d', ha, hud1 a]
    have hd'S : ∀ a ∉ S, d' a = 0 := by
      intro a haS
      by_cases ha : a = e
      · subst ha; simp [d']
      · simp only [d', ne_eq, ha, not_false_eq_true, Function.update_of_ne]
        exact hd a (by simp [ha, haS])
    have hih := ih hu0 hd'0 hud'1 hd'S
    have hle_sum : (∑ a ∈ S, d a * (multilinearExt h (Function.update (u + d) a 1) -
        multilinearExt h (Function.update (u + d) a 0))) ≤
        ∑ a ∈ S, d' a * (multilinearExt h (Function.update (u + d') a 1) -
          multilinearExt h (Function.update (u + d') a 0)) := by
      refine Finset.sum_le_sum fun a haS ↦ ?_
      have hne : a ≠ e := fun hEq ↦ heS (hEq ▸ haS)
      have hda : d' a = d a := by simp [d', hne]
      rw [hda]
      refine mul_le_mul_of_nonneg_left ?_ (hd0 a)
      refine multilinearExt_update_one_sub_zero_antitone hsub
        (x := u + d') (y := u + d)
        (fun b ↦ add_nonneg (hu0 b) (hd'0 b)) hud1 (fun b ↦ ?_) a
      by_cases hb : b = e
      · subst hb
        simp [d', hd0 b]
      · simp [d', hb]
    have hupd_ud : Function.update (u + d') e (u e + d e) = u + d := by
      ext a
      by_cases ha : a = e
      · subst ha; simp [d']
      · simp [d', ha]
    have hupd_ud' : Function.update (u + d') e (u e) = u + d' := by
      ext a
      by_cases ha : a = e
      · subst ha; simp [d']
      · simp [d', ha]
    have hupd_1 : Function.update (u + d') e 1 = Function.update (u + d) e 1 := by
      ext a
      by_cases ha : a = e
      · subst ha; simp
      · simp [d', ha]
    have hupd_0 : Function.update (u + d') e 0 = Function.update (u + d) e 0 := by
      ext a
      by_cases ha : a = e
      · subst ha; simp
      · simp [d', ha]
    have hdiff : multilinearExt h (u + d) - multilinearExt h (u + d') =
        d e * (multilinearExt h (Function.update (u + d) e 1) -
          multilinearExt h (Function.update (u + d) e 0)) := by
      have h1 := multilinearExt_update_sub_update h (u + d') e (u e) (u e + d e)
      rw [hupd_ud, hupd_ud', hupd_1, hupd_0, add_sub_cancel_left] at h1
      exact h1
    rw [Finset.sum_insert heS]
    linarith

/-- Directional partial-derivative lower bound for submodular `multilinearExt`:
for $u, d \ge 0$ with $u + d \le 1$,
$\sum_{e \in E} d_e (F((u+d)[e \mapsto 1]) - F((u+d)[e \mapsto 0])) \le F(u + d) - F(u)$. -/
theorem multilinearExt_add_ge_sum_update_one_sub_zero [DecidableEq E] {h : Finset E → ℝ}
    (hsub : TauCeti.IsSubmodular h) {u d : E → ℝ}
    (hu0 : ∀ e, 0 ≤ u e) (hd0 : ∀ e, 0 ≤ d e) (hud1 : ∀ e, u e + d e ≤ 1) :
    (∑ e : E, d e * (multilinearExt h (Function.update (u + d) e 1) -
      multilinearExt h (Function.update (u + d) e 0))) ≤
      multilinearExt h (u + d) - multilinearExt h u :=
  multilinearExt_add_ge_sum_on_finset hsub Finset.univ hu0 hd0 hud1
    (fun _ h ↦ (h (Finset.mem_univ _)).elim)

/-- Directional marginal lower bound for monotone submodular `multilinearExt`:
for $u, d \ge 0$ with $u + d \le 1$,
$\sum_{e \in E} d_e \cdot \mathrm{multilinearMarginal}\,h\,(u + d)\,e \le F(u + d) - F(u)$. -/
theorem multilinearExt_add_ge_sum_multilinearMarginal [DecidableEq E] {h : Finset E → ℝ}
    (hmono : Monotone h) (hsub : TauCeti.IsSubmodular h) {u d : E → ℝ}
    (hu0 : ∀ e, 0 ≤ u e) (hd0 : ∀ e, 0 ≤ d e) (hud1 : ∀ e, u e + d e ≤ 1) :
    (∑ e : E, d e * multilinearMarginal h (u + d) e) ≤
      multilinearExt h (u + d) - multilinearExt h u := by
  refine (Finset.sum_le_sum fun e _ ↦ ?_).trans
    (multilinearExt_add_ge_sum_update_one_sub_zero hsub hu0 hd0 hud1)
  refine mul_le_mul_of_nonneg_left ?_ (hd0 e)
  rw [multilinearMarginal_eq_one_sub_mul]
  have hderiv : 0 ≤ multilinearExt h (Function.update (u + d) e 1) -
      multilinearExt h (Function.update (u + d) e 0) :=
    multilinearExt_update_one_sub_zero_nonneg hmono
      (fun a ↦ add_nonneg (hu0 a) (hd0 a)) hud1 e
  have h1 : 1 - (u + d) e ≤ 1 := by
    simp only [Pi.add_apply]
    linarith [hu0 e, hd0 e]
  nlinarith

/-- Continuity of `multilinearExt h : (E → ℝ) → ℝ` for every set function $h$. -/
theorem continuous_multilinearExt (h : Finset E → ℝ) :
    Continuous (multilinearExt h) := by
  classical
  have hEq : multilinearExt h = fun x : E → ℝ ↦
      ∑ U : Finset E, ((∏ e ∈ U, x e) * (∏ e ∈ Uᶜ, (1 - x e))) * h U := by
    ext x
    simp only [multilinearExt_def, setExpectation_def, indepProdDist_def]
  rw [hEq]
  fun_prop

end MonotonicityAndSubmodularity

section IndependentUnion

private lemma prod_restrict_eq_of_subset {E : Type*} [DecidableEq E] (S : Finset E) (y d : E → ℝ) :
    ∀ W : Finset E, W ⊆ S →
      (∑ U ∈ S.powerset, ∑ V ∈ S.powerset,
        if U ∪ V = W then
          (∏ e ∈ S, if e ∈ U then y e else 1 - y e) *
            (∏ e ∈ S, if e ∈ V then d e else 1 - d e)
        else 0) =
      ∏ e ∈ S, if e ∈ W then y e + d e - y e * d e else 1 - (y e + d e - y e * d e) := by
  induction S using Finset.induction_on with
  | empty =>
    intro W hW
    obtain rfl : W = ∅ := Finset.subset_empty.mp hW
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.union_self, ↓reduceIte,
      Finset.prod_empty, mul_one]
  | @insert a S ha ih =>
    intro W hW
    rw [Finset.powerset_insert, Finset.prod_insert ha]
    have hdisj : Disjoint S.powerset (S.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨T', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a T'))
    have hinj : Set.InjOn (insert a) (S.powerset : Set (Finset E)) := by
      intro T₁ hT₁ T₂ hT₂ hEq
      have ha1 : a ∉ T₁ := fun h ↦ ha (Finset.mem_powerset.mp hT₁ h)
      have ha2 : a ∉ T₂ := fun h ↦ ha (Finset.mem_powerset.mp hT₂ h)
      calc
        T₁ = (insert a T₁).erase a := (Finset.erase_insert ha1).symm
        _ = (insert a T₂).erase a := by rw [hEq]
        _ = T₂ := Finset.erase_insert ha2
    have hsplit_inner : ∀ U : Finset E,
        (∑ V ∈ S.powerset ∪ S.powerset.image (insert a),
          if U ∪ V = W then
            (∏ e ∈ insert a S, if e ∈ U then y e else 1 - y e) *
              (∏ e ∈ insert a S, if e ∈ V then d e else 1 - d e)
          else 0) =
        (∑ V ∈ S.powerset,
          if U ∪ V = W then
            (∏ e ∈ insert a S, if e ∈ U then y e else 1 - y e) *
              (∏ e ∈ insert a S, if e ∈ V then d e else 1 - d e)
          else 0) +
        ∑ V ∈ S.powerset,
          if U ∪ insert a V = W then
            (∏ e ∈ insert a S, if e ∈ U then y e else 1 - y e) *
              (∏ e ∈ insert a S, if e ∈ insert a V then d e else 1 - d e)
          else 0 := by
      intro U
      rw [Finset.sum_union hdisj, Finset.sum_image hinj]
    simp_rw [hsplit_inner]
    rw [Finset.sum_union hdisj, Finset.sum_image hinj]
    have hW' : W.erase a ⊆ S := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hxa, hxW⟩
      exact (Finset.mem_insert.mp (hW hxW)).resolve_left hxa
    have hnotMem : ∀ T ∈ S.powerset, a ∉ T := fun T hT h ↦
      ha (Finset.mem_powerset.mp hT h)
    have hprod_no : ∀ (z : E → ℝ) {T : Finset E}, a ∉ T →
        (∏ e ∈ insert a S, if e ∈ T then z e else 1 - z e) =
          (1 - z a) * ∏ e ∈ S, if e ∈ T then z e else 1 - z e := by
      intro z T haT
      rw [Finset.prod_insert ha, ite_eq_right_iff.mpr (fun h ↦ (haT h).elim)]
    have hprod_yes : ∀ (z : E → ℝ) {T : Finset E},
        (∏ e ∈ insert a S, if e ∈ insert a T then z e else 1 - z e) =
          z a * ∏ e ∈ S, if e ∈ T then z e else 1 - z e := by
      intro z T
      rw [Finset.prod_insert ha,
        ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_insert_self a T)).elim)]
      congr 1
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have hea : e ≠ a := fun h ↦ ha (h ▸ he)
      simp [hea]
    have hiff00 : ∀ {U V : Finset E}, a ∉ U → a ∉ V →
        (U ∪ V = W ↔ a ∉ W ∧ U ∪ V = W.erase a) := by
      intro U V haU haV
      constructor
      · intro hUV
        have haW : a ∉ W := by rw [← hUV]; simp [haU, haV]
        exact ⟨haW, by rw [Finset.erase_eq_of_notMem haW, ← hUV]⟩
      · rintro ⟨haW, hUV⟩
        rw [← Finset.erase_eq_of_notMem haW]
        exact hUV
    have hiff10 : ∀ {U V : Finset E}, a ∉ U → a ∉ V →
        (insert a U ∪ V = W ↔ a ∈ W ∧ U ∪ V = W.erase a) := by
      intro U V haU haV
      rw [Finset.insert_union]
      constructor
      · intro hUV
        have haW : a ∈ W := by rw [← hUV]; exact Finset.mem_insert_self a _
        refine ⟨haW, ?_⟩
        rw [← hUV, Finset.erase_insert (by simp [haU, haV])]
      · rintro ⟨haW, hUV⟩
        rw [hUV, Finset.insert_erase haW]
    have hiff01 : ∀ {U V : Finset E}, a ∉ U → a ∉ V →
        (U ∪ insert a V = W ↔ a ∈ W ∧ U ∪ V = W.erase a) := by
      intro U V haU haV
      rw [Finset.union_insert]
      constructor
      · intro hUV
        have haW : a ∈ W := by rw [← hUV]; exact Finset.mem_insert_self a _
        refine ⟨haW, ?_⟩
        rw [← hUV, Finset.erase_insert (by simp [haU, haV])]
      · rintro ⟨haW, hUV⟩
        rw [hUV, Finset.insert_erase haW]
    have hiff11 : ∀ {U V : Finset E}, a ∉ U → a ∉ V →
        (insert a U ∪ insert a V = W ↔ a ∈ W ∧ U ∪ V = W.erase a) := by
      intro U V haU haV
      rw [Finset.insert_union, Finset.union_insert, Finset.insert_idem]
      constructor
      · intro hUV
        have haW : a ∈ W := by rw [← hUV]; exact Finset.mem_insert_self a _
        refine ⟨haW, ?_⟩
        rw [← hUV, Finset.erase_insert (by simp [haU, haV])]
      · rintro ⟨haW, hUV⟩
        rw [hUV, Finset.insert_erase haW]
    by_cases haW : a ∈ W
    · simp only [haW, ↓reduceIte]
      have h00 : (∑ U ∈ S.powerset, ∑ V ∈ S.powerset,
          if U ∪ V = W then
            (∏ e ∈ insert a S, if e ∈ U then y e else 1 - y e) *
              (∏ e ∈ insert a S, if e ∈ V then d e else 1 - d e)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun U hU ↦ Finset.sum_eq_zero fun V hV ↦ ?_
        have hneg : ¬U ∪ V = W := by
          rw [hiff00 (hnotMem U hU) (hnotMem V hV)]
          exact fun h ↦ h.1 haW
        simp only [hneg, ↓reduceIte]
      have h10 : (∑ U ∈ S.powerset, ∑ V ∈ S.powerset,
          if insert a U ∪ V = W then
            (∏ e ∈ insert a S, if e ∈ insert a U then y e else 1 - y e) *
              (∏ e ∈ insert a S, if e ∈ V then d e else 1 - d e)
          else 0) =
          (y a * (1 - d a)) *
            ∏ e ∈ S, if e ∈ W.erase a then y e + d e - y e * d e
              else 1 - (y e + d e - y e * d e) := by
        rw [← ih (W.erase a) hW', Finset.mul_sum]
        refine Finset.sum_congr rfl fun U hU ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun V hV ↦ ?_
        have haU := hnotMem U hU
        have haV := hnotMem V hV
        simp only [hiff10 haU haV, haW, true_and]
        split_ifs
        · rw [hprod_yes y, hprod_no d haV]
          ring
        · ring
      have h01 : (∑ U ∈ S.powerset, ∑ V ∈ S.powerset,
          if U ∪ insert a V = W then
            (∏ e ∈ insert a S, if e ∈ U then y e else 1 - y e) *
              (∏ e ∈ insert a S, if e ∈ insert a V then d e else 1 - d e)
          else 0) =
          ((1 - y a) * d a) *
            ∏ e ∈ S, if e ∈ W.erase a then y e + d e - y e * d e
              else 1 - (y e + d e - y e * d e) := by
        rw [← ih (W.erase a) hW', Finset.mul_sum]
        refine Finset.sum_congr rfl fun U hU ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun V hV ↦ ?_
        have haU := hnotMem U hU
        have haV := hnotMem V hV
        simp only [hiff01 haU haV, haW, true_and]
        split_ifs
        · rw [hprod_no y haU, hprod_yes d]
          ring
        · ring
      have h11 : (∑ U ∈ S.powerset, ∑ V ∈ S.powerset,
          if insert a U ∪ insert a V = W then
            (∏ e ∈ insert a S, if e ∈ insert a U then y e else 1 - y e) *
              (∏ e ∈ insert a S, if e ∈ insert a V then d e else 1 - d e)
          else 0) =
          (y a * d a) *
            ∏ e ∈ S, if e ∈ W.erase a then y e + d e - y e * d e
              else 1 - (y e + d e - y e * d e) := by
        rw [← ih (W.erase a) hW', Finset.mul_sum]
        refine Finset.sum_congr rfl fun U hU ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun V hV ↦ ?_
        have haU := hnotMem U hU
        have haV := hnotMem V hV
        simp only [hiff11 haU haV, haW, true_and]
        split_ifs
        · rw [hprod_yes y, hprod_yes d]
          ring
        · ring
      have hprodS : (∏ e ∈ S, if e ∈ W then y e + d e - y e * d e
          else 1 - (y e + d e - y e * d e)) =
          ∏ e ∈ S, if e ∈ W.erase a then y e + d e - y e * d e
            else 1 - (y e + d e - y e * d e) := by
        refine Finset.prod_congr rfl fun e he ↦ ?_
        have hea : e ≠ a := fun h ↦ ha (h ▸ he)
        simp [hea]
      simp only [Finset.sum_add_distrib, h00, h10, h01, h11, hprodS]
      ring
    · simp only [haW, ↓reduceIte]
      have h00 : (∑ U ∈ S.powerset, ∑ V ∈ S.powerset,
          if U ∪ V = W then
            (∏ e ∈ insert a S, if e ∈ U then y e else 1 - y e) *
              (∏ e ∈ insert a S, if e ∈ V then d e else 1 - d e)
          else 0) =
          ((1 - y a) * (1 - d a)) *
            ∏ e ∈ S, if e ∈ W.erase a then y e + d e - y e * d e
              else 1 - (y e + d e - y e * d e) := by
        rw [← ih (W.erase a) hW', Finset.mul_sum]
        refine Finset.sum_congr rfl fun U hU ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun V hV ↦ ?_
        have haU := hnotMem U hU
        have haV := hnotMem V hV
        simp only [hiff00 haU haV, haW, not_false_eq_true, true_and]
        split_ifs
        · rw [hprod_no y haU, hprod_no d haV]
          ring
        · ring
      have h10 : (∑ U ∈ S.powerset, ∑ V ∈ S.powerset,
          if insert a U ∪ V = W then
            (∏ e ∈ insert a S, if e ∈ insert a U then y e else 1 - y e) *
              (∏ e ∈ insert a S, if e ∈ V then d e else 1 - d e)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun U hU ↦ Finset.sum_eq_zero fun V hV ↦ ?_
        have hneg : ¬insert a U ∪ V = W := by
          rw [hiff10 (hnotMem U hU) (hnotMem V hV)]
          exact fun h ↦ haW h.1
        simp only [hneg, ↓reduceIte]
      have h01 : (∑ U ∈ S.powerset, ∑ V ∈ S.powerset,
          if U ∪ insert a V = W then
            (∏ e ∈ insert a S, if e ∈ U then y e else 1 - y e) *
              (∏ e ∈ insert a S, if e ∈ insert a V then d e else 1 - d e)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun U hU ↦ Finset.sum_eq_zero fun V hV ↦ ?_
        have hneg : ¬U ∪ insert a V = W := by
          rw [hiff01 (hnotMem U hU) (hnotMem V hV)]
          exact fun h ↦ haW h.1
        simp only [hneg, ↓reduceIte]
      have h11 : (∑ U ∈ S.powerset, ∑ V ∈ S.powerset,
          if insert a U ∪ insert a V = W then
            (∏ e ∈ insert a S, if e ∈ insert a U then y e else 1 - y e) *
              (∏ e ∈ insert a S, if e ∈ insert a V then d e else 1 - d e)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun U hU ↦ Finset.sum_eq_zero fun V hV ↦ ?_
        have hneg : ¬insert a U ∪ insert a V = W := by
          rw [hiff11 (hnotMem U hU) (hnotMem V hV)]
          exact fun h ↦ haW h.1
        simp only [hneg, ↓reduceIte]
      have hprodS : (∏ e ∈ S, if e ∈ W then y e + d e - y e * d e
          else 1 - (y e + d e - y e * d e)) =
          ∏ e ∈ S, if e ∈ W.erase a then y e + d e - y e * d e
            else 1 - (y e + d e - y e * d e) := by
        refine Finset.prod_congr rfl fun e he ↦ ?_
        have hea : e ≠ a := fun h ↦ ha (h ▸ he)
        simp [hea]
      simp only [Finset.sum_add_distrib, h00, h10, h01, h11, hprodS]
      ring

private lemma sum_indepProdDist_mul_union_eq {E : Type*} [Fintype E] [DecidableEq E]
    (y d : E → ℝ) (W : Finset E) :
    (∑ U : Finset E, ∑ V : Finset E,
      if U ∪ V = W then indepProdDist y U * indepProdDist d V else 0) =
      indepProdDist (fun e ↦ y e + d e - y e * d e) W := by
  have h := prod_restrict_eq_of_subset Finset.univ y d W (Finset.subset_univ W)
  simpa only [Finset.powerset_univ, ← indepProdDist_eq_prod] using h

/-- **Independent-union product expectation identity**: sampling $U \sim \theta^{\mathrm{ind}}_y$
and $V \sim \theta^{\mathrm{ind}}_d$ independently and taking $U \cup V$ has the same law as
$\theta^{\mathrm{ind}}_{y + d - y \odot d}$, so
$\mathbb{E}_{U \sim y, V \sim d}[h(U \cup V)] = F(y + d - y \odot d)$. -/
theorem multilinearExt_union_prob_eq {E : Type*} [Fintype E] [DecidableEq E]
    (h : Finset E → ℝ) (y d : E → ℝ) :
    ∑ U : Finset E, ∑ V : Finset E,
      indepProdDist y U * indepProdDist d V * h (U ∪ V) =
      multilinearExt h (fun e ↦ y e + d e - y e * d e) := by
  have hterm : ∀ U V : Finset E,
      indepProdDist y U * indepProdDist d V * h (U ∪ V) =
        ∑ W : Finset E,
          (if U ∪ V = W then indepProdDist y U * indepProdDist d V else 0) * h W := by
    intro U V
    simp
  simp_rw [hterm]
  refine Eq.trans (Finset.sum_congr rfl fun U _ ↦ Finset.sum_comm) ?_
  rw [Finset.sum_comm, multilinearExt_def, setExpectation_def]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  simp_rw [← Finset.sum_mul]
  rw [sum_indepProdDist_mul_union_eq]

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (A : Finset ι) {f : ι → ℝ}
    (hf0 : ∀ a ∈ A, 0 ≤ f a) (hf1 : ∀ a ∈ A, f a ≤ 1) :
    1 - ∑ a ∈ A, f a ≤ ∏ a ∈ A, (1 - f a) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    have hfa0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a A)
    have hfa1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a A)
    have hfA0 : ∀ b ∈ A, 0 ≤ f b := fun b hb ↦ hf0 b (Finset.mem_insert_of_mem hb)
    have hfA1 : ∀ b ∈ A, f b ≤ 1 := fun b hb ↦ hf1 b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hih := ih hfA0 hfA1
    have h1 : 0 ≤ f a * ∑ b ∈ A, f b := mul_nonneg hfa0 (Finset.sum_nonneg hfA0)
    have h2 : (1 - f a) * (1 - ∑ b ∈ A, f b) ≤ (1 - f a) * ∏ b ∈ A, (1 - f b) :=
      mul_le_mul_of_nonneg_left hih (sub_nonneg.mpr hfa1)
    linarith

private lemma singleton_indepProdDist_ge {E : Type*} [Fintype E]
    {d : E → ℝ} (hd0 : ∀ e, 0 ≤ d e) (hd1 : ∀ e, d e ≤ 1) (e : E) :
    d e * (1 - ∑ a : E, d a) ≤ indepProdDist d {e} := by
  classical
  rw [indepProdDist_def]
  have h1 : (∏ a ∈ ({e} : Finset E), d a) = d e := Finset.prod_singleton d e
  have hsum_le : ∑ a ∈ ({e} : Finset E)ᶜ, d a ≤ ∑ a : E, d a :=
    Finset.sum_le_univ_sum_of_nonneg hd0
  have hweier : 1 - ∑ a ∈ ({e} : Finset E)ᶜ, d a ≤ ∏ a ∈ ({e} : Finset E)ᶜ, (1 - d a) :=
    one_sub_sum_le_prod_one_sub ({e} : Finset E)ᶜ (fun a _ ↦ hd0 a) (fun a _ ↦ hd1 a)
  have hprod_ge : 1 - ∑ a : E, d a ≤ ∏ a ∈ ({e} : Finset E)ᶜ, (1 - d a) := by linarith
  rw [h1]
  exact mul_le_mul_of_nonneg_left hprod_ge (hd0 e)

/-- **Discrete Continuous-Greedy increment bound**: for any monotone set function $h$, any
$y \in [0, 1]^E$, and any $d \in [0, 1]^E$ with $\sum_{e \in E} d_e \le 1$,
$(1 - \sum_{e \in E} d_e) \sum_{e \in E} d_e \cdot \mathrm{multilinearMarginal}\,h\,y\,e \le
F(y + d - y \odot d) - F(y)$. -/
theorem multilinearExt_union_prob_sub_ge {E : Type*} [Fintype E] [DecidableEq E]
    {h : Finset E → ℝ} (hmono : Monotone h)
    {y d : E → ℝ} (hy0 : ∀ e, 0 ≤ y e) (hy1 : ∀ e, y e ≤ 1)
    (hd0 : ∀ e, 0 ≤ d e) (hd1 : ∀ e, d e ≤ 1) (_hsum : ∑ e : E, d e ≤ 1) :
    (1 - ∑ e : E, d e) * ∑ e : E, d e * multilinearMarginal h y e ≤
      multilinearExt h (fun e ↦ y e + d e - y e * d e) - multilinearExt h y := by
  have hy_prob := isProbDist_indepProdDist (fun e ↦ ⟨hy0 e, hy1 e⟩)
  have hd_prob := isProbDist_indepProdDist (fun e ↦ ⟨hd0 e, hd1 e⟩)
  have hunion := multilinearExt_union_prob_eq h y d
  have hy_expand : multilinearExt h y =
      ∑ U : Finset E, ∑ V : Finset E, indepProdDist y U * indepProdDist d V * h U := by
    rw [multilinearExt_def, setExpectation_def]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    have hV1 : (∑ V : Finset E, indepProdDist d V) = 1 := hd_prob.sum_eq_one
    calc
      indepProdDist y U * h U = indepProdDist y U * (∑ V : Finset E, indepProdDist d V) * h U := by
        rw [hV1, mul_one]
      _ = ∑ V : Finset E, indepProdDist y U * indepProdDist d V * h U := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
  have hdiff : multilinearExt h (fun e ↦ y e + d e - y e * d e) - multilinearExt h y =
      ∑ U : Finset E, indepProdDist y U *
        ∑ V : Finset E, indepProdDist d V * (h (U ∪ V) - h U) := by
    rw [← hunion, hy_expand, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun V _ ↦ by ring
  have hinner_ge : ∀ U : Finset E,
      (∑ e : E, d e * (1 - ∑ a : E, d a) * marginalReturn h e U) ≤
        ∑ V : Finset E, indepProdDist d V * (h (U ∪ V) - h U) := by
    intro U
    let singletons : Finset (Finset E) := Finset.univ.image (fun e : E ↦ ({e} : Finset E))
    have hsub_sum :
        (∑ V ∈ singletons, indepProdDist d V * (h (U ∪ V) - h U)) ≤
          ∑ V : Finset E, indepProdDist d V * (h (U ∪ V) - h U) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun V _ _ ↦ ?_
      exact mul_nonneg (hd_prob.nonneg V) (sub_nonneg.mpr (hmono Finset.subset_union_left))
    have hsing_eq :
        (∑ V ∈ singletons, indepProdDist d V * (h (U ∪ V) - h U)) =
          ∑ e : E, indepProdDist d {e} * marginalReturn h e U := by
      rw [Finset.sum_image (fun _ _ _ _ hEq ↦ Finset.singleton_injective hEq)]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.union_singleton, marginalReturn_def]
    have hterm_le :
        (∑ e : E, d e * (1 - ∑ a : E, d a) * marginalReturn h e U) ≤
          ∑ e : E, indepProdDist d {e} * marginalReturn h e U := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (singleton_indepProdDist_ge hd0 hd1 e)
        (hmono.marginalReturn_nonneg e U)
    exact hterm_le.trans (hsing_eq ▸ hsub_sum)
  have hsum_ge :
      (∑ U : Finset E, indepProdDist y U *
        ∑ e : E, d e * (1 - ∑ a : E, d a) * marginalReturn h e U) ≤
        multilinearExt h (fun e ↦ y e + d e - y e * d e) - multilinearExt h y := by
    rw [hdiff]
    refine Finset.sum_le_sum fun U _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (hinner_ge U) (hy_prob.nonneg U)
  have hrearrange :
      (1 - ∑ a : E, d a) * ∑ e : E, d e * multilinearMarginal h y e =
        ∑ U : Finset E, indepProdDist y U *
          ∑ e : E, d e * (1 - ∑ a : E, d a) * marginalReturn h e U := by
    simp_rw [multilinearMarginal_eq_expect_marginalReturn, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    refine Finset.sum_congr rfl fun e _ ↦ by ring
  exact hrearrange.le.trans hsum_ge

end IndependentUnion

section SharpnessWitnesses

private def unitCapFinTwo : Finset (Fin 2) → ℝ :=
  coverageFn (fun _ : Fin 2 ↦ ({0} : Finset (Fin 1)))

private lemma unitCapFinTwo_empty : unitCapFinTwo ∅ = 0 :=
  coverageFn_empty _

private lemma unitCapFinTwo_monotone : Monotone unitCapFinTwo :=
  monotone_coverageFn _

private lemma unitCapFinTwo_submodular : TauCeti.IsSubmodular unitCapFinTwo :=
  isSubmodular_coverageFn _

private lemma unitCapFinTwo_singleton_zero : unitCapFinTwo {0} = 1 := by
  simp [unitCapFinTwo, coverageFn_def]

private lemma unitCapFinTwo_singleton_one : unitCapFinTwo {1} = 1 := by
  simp [unitCapFinTwo, coverageFn_def]

private lemma unitCapFinTwo_pair : unitCapFinTwo {0, 1} = 1 := by
  simp [unitCapFinTwo, coverageFn_def]

private lemma unitCapFinTwo_univ : unitCapFinTwo Finset.univ = 1 := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, unitCapFinTwo_pair]

private lemma multilinearExt_unitCapFinTwo_half :
    multilinearExt unitCapFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = 3 / 4 := by
  rw [multilinearExt_def, setExpectation_def]
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by
    decide
  have h01 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [indepProdDist_def, unitCapFinTwo_empty,
    unitCapFinTwo_singleton_zero, unitCapFinTwo_singleton_one, unitCapFinTwo_pair,
    Finset.prod_const, Finset.card_compl, Fintype.card_fin,
    Finset.card_empty, Finset.card_singleton, h01]
  norm_num

private lemma multilinearExt_unitCapFinTwo_one :
    multilinearExt unitCapFinTwo (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 := by
  have hind : (fun _ : Fin 2 ↦ (1 : ℝ)) =
      fun i : Fin 2 ↦ if i ∈ (Finset.univ : Finset (Fin 2)) then (1 : ℝ) else 0 := by
    ext i
    simp
  rw [hind, multilinearExt_indicator, unitCapFinTwo_univ]

/-- Strictness witness on `Fin 2` for `multilinearExt_le_sum_singleton`: there exist a monotone
submodular function $h$ with $h(\emptyset) = 0$ and $x \in [0, 1]^{\mathrm{Fin}\,2}$ such that
$F(x) < \sum_{e} x_e h(\{e\})$. -/
theorem exists_multilinearExt_lt_sum_singleton_fin_two :
    ∃ (h : Finset (Fin 2) → ℝ) (x : Fin 2 → ℝ),
      TauCeti.IsSubmodular h ∧ h ∅ = 0 ∧ (∀ e, 0 ≤ x e) ∧ (∀ e, x e ≤ 1) ∧
        multilinearExt h x < ∑ e : Fin 2, x e * h {e} := by
  refine ⟨unitCapFinTwo, fun _ ↦ 1 / 2, unitCapFinTwo_submodular, unitCapFinTwo_empty,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, ?_⟩
  rw [multilinearExt_unitCapFinTwo_half, Fin.sum_univ_two,
    unitCapFinTwo_singleton_zero, unitCapFinTwo_singleton_one]
  norm_num

/-- Strictness witness on `Fin 2` for `multilinearExt_add_sub_le`: there exist a monotone
submodular function $h$ and vectors $0 \le u \le v$, $d \ge 0$ with $v + d \le 1$ such that
$F(v + d) - F(v) < F(u + d) - F(u)$. -/
theorem exists_multilinearExt_add_sub_lt_fin_two :
    ∃ (h : Finset (Fin 2) → ℝ) (u v d : Fin 2 → ℝ),
      TauCeti.IsSubmodular h ∧ (∀ e, 0 ≤ u e) ∧ u ≤ v ∧ (∀ e, 0 ≤ d e) ∧
        (∀ e, v e + d e ≤ 1) ∧
        multilinearExt h (v + d) - multilinearExt h v <
          multilinearExt h (u + d) - multilinearExt h u := by
  refine ⟨unitCapFinTwo, 0, fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, unitCapFinTwo_submodular,
    fun _ ↦ le_rfl, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, ?_⟩
  have hvd : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) + (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) =
      fun _ : Fin 2 ↦ (1 : ℝ) := by
    ext i
    norm_num
  rw [hvd, zero_add, multilinearExt_unitCapFinTwo_one, multilinearExt_unitCapFinTwo_half,
    multilinearExt_zero, unitCapFinTwo_empty]
  norm_num

/-- Strictness witness on `Fin 2` for `multilinearExt_div_nat_ge`: there exist a submodular
function $h$ with $h(\emptyset) \ge 0$ and $x \in [0, 1]^{\mathrm{Fin}\,2}$ such that
$F(x) / 2 < F(x / 2)$. -/
theorem exists_multilinearExt_div_nat_lt_fin_two :
    ∃ (h : Finset (Fin 2) → ℝ) (x : Fin 2 → ℝ),
      TauCeti.IsSubmodular h ∧ 0 ≤ h ∅ ∧ (∀ e, 0 ≤ x e) ∧ (∀ e, x e ≤ 1) ∧
        multilinearExt h x / (2 : ℕ) < multilinearExt h (fun e ↦ x e / (2 : ℕ)) := by
  refine ⟨unitCapFinTwo, fun _ ↦ 1, unitCapFinTwo_submodular,
    unitCapFinTwo_empty.ge, fun _ ↦ zero_le_one, fun _ ↦ le_rfl, ?_⟩
  have hhalf : (fun _ : Fin 2 ↦ (1 : ℝ) / (2 : ℕ)) = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
    ext _
    norm_num
  rw [hhalf, multilinearExt_unitCapFinTwo_one, multilinearExt_unitCapFinTwo_half]
  norm_num

end SharpnessWitnesses

end PaperLib.Optimization
