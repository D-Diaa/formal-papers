module

public import PaperLib.Optimization.Convex.McCormick.Envelope
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Order.Compact

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Separable Quadratic McCormick Relaxations and Boundary Attainment

Reusable continuous McCormick relaxation theory for separable quadratic maximization over
box-constrained subsets $S \subseteq (\iota \to \mathbb{R})$.

## Main definitions

- `PaperLib.Optimization.quadLinearObj` (with `PaperLib.Optimization.quadLinearObj_def`,
  `PaperLib.Optimization.quadLinearObj_apply`): exact separable quadratic objective.
- `PaperLib.Optimization.mccormickLinearObj` (with `PaperLib.Optimization.mccormickLinearObj_def`,
  `PaperLib.Optimization.mccormickLinearObj_apply`) and `PaperLib.Optimization.mccormickLinearCLM`
  (`PaperLib.Optimization.mccormickLinearCLM_apply`): linearized McCormick objective and its
  continuous linear functional realization.
- `PaperLib.Optimization.quadMcCormickSet` (with `PaperLib.Optimization.quadMcCormickSet_def`,
  `PaperLib.Optimization.mem_quadMcCormickSet_iff`): lifted separable McCormick feasible set.

## Main results

- **Convexity, closedness, compactness, and attainment**:
  `PaperLib.Optimization.convex_quadMcCormickSet`,
  `PaperLib.Optimization.isClosed_quadMcCormickSet`,
  `PaperLib.Optimization.mem_Icc_of_mem_quadMcCormickSet`,
  `PaperLib.Optimization.isCompact_quadMcCormickSet`,
  `PaperLib.Optimization.liftSq_mem_quadMcCormickSet`,
  `PaperLib.Optimization.mccormickLinearObj_liftSq`,
  `PaperLib.Optimization.continuous_mccormickLinearObj`,
  `PaperLib.Optimization.exists_isMaxOn_mccormickLinearObj`,
  `PaperLib.Optimization.exists_isMaxOn_mccormickLinearObj_of_subset`.
- **Relaxation bounds, gap certificates, and corner exactness**:
  `PaperLib.Optimization.mccormickLinearObj_le_quadLinearObj_add`,
  `PaperLib.Optimization.sq_sub_quarter_sq_le_of_inSquareMcCormick`,
  `PaperLib.Optimization.quadLinearObj_sub_le_mccormickLinearObj`,
  `PaperLib.Optimization.quadLinearObj_le_mccormickLinearObj_of_eq_upper`,
  `PaperLib.Optimization.eq_mccormickSqUpper_of_isMaxOn`,
  `PaperLib.Optimization.quadLinearObj_le_mccormickLinearObj_of_isMaxOn`,
  `PaperLib.Optimization.quadLinearObj_le_of_isMaxOn_mccormickLinearObj`,
  `PaperLib.Optimization.isMaxOn_quadLinearObj_of_isMaxOn_mccormickLinearObj_corners`.
- **Boundary attainment and sharpness counterexample**:
  `PaperLib.Optimization.mem_frontier_of_isMaxOn_continuousLinearMap`,
  `PaperLib.Optimization.mem_frontier_quadMcCormickSet_of_isMaxOn`,
  `PaperLib.Optimization.exists_mccormickLinearObj_lt_quadLinearObj`.

## References

- Garth P. McCormick, *Computability of global solutions to factorable nonconvex programs:
  Part I - Convex underestimating problems*, Mathematical Programming (1976),
  DOI: `10.1007/bf01580665`.
- Mohit Tawarmalani and Nikolaos V. Sahinidis, *Convexification and Global Optimization in
  Continuous and Mixed-Integer Nonlinear Programming*, Springer (2002),
  DOI: `10.1007/978-1-4757-3532-1`.
-/

public section

namespace PaperLib.Optimization

/-! ### Objectives and Lifted McCormick Feasible Set -/

section Definitions

/-- Exact separable quadratic objective
$Q_c(x) = \sum_{i \in \iota} x_i^2 + \sum_{i \in \iota} c_i x_i$. -/
def quadLinearObj {ι : Type*} [Fintype ι] (c : ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i : ι, x i ^ 2 + ∑ i : ι, c i * x i

lemma quadLinearObj_def {ι : Type*} [Fintype ι] (c : ι → ℝ) (x : ι → ℝ) :
    quadLinearObj c x = ∑ i : ι, x i ^ 2 + ∑ i : ι, c i * x i := by rfl

@[simp, grind =]
lemma quadLinearObj_apply {ι : Type*} [Fintype ι] (c : ι → ℝ) (x : ι → ℝ) :
    quadLinearObj c x = ∑ i : ι, x i ^ 2 + ∑ i : ι, c i * x i := by rfl

/-- Linearized McCormick objective
$L_c(x, w) = \sum_{i \in \iota} w_i + \sum_{i \in \iota} c_i x_i$. -/
def mccormickLinearObj {ι : Type*} [Fintype ι] (c : ι → ℝ) (x w : ι → ℝ) : ℝ :=
  ∑ i : ι, w i + ∑ i : ι, c i * x i

lemma mccormickLinearObj_def {ι : Type*} [Fintype ι] (c : ι → ℝ) (x w : ι → ℝ) :
    mccormickLinearObj c x w = ∑ i : ι, w i + ∑ i : ι, c i * x i := by rfl

@[simp, grind =]
lemma mccormickLinearObj_apply {ι : Type*} [Fintype ι] (c : ι → ℝ) (x w : ι → ℝ) :
    mccormickLinearObj c x w = ∑ i : ι, w i + ∑ i : ι, c i * x i := by rfl

/-- Lifted separable McCormick feasible set
$\widehat{S}_{\alpha, \beta} = \{(x, w) \in (\iota \to \mathbb{R}) \times (\iota \to \mathbb{R}) :
x \in S \;\land\; \forall i \in \iota,\;
(x_i, w_i) \in \mathcal{M}^{\mathrm{sq}}_{[\alpha_i, \beta_i]}\}$. -/
def quadMcCormickSet {ι : Type*} (S : Set (ι → ℝ)) (α β : ι → ℝ) :
    Set ((ι → ℝ) × (ι → ℝ)) :=
  {p | p.1 ∈ S ∧ ∀ i : ι, InSquareMcCormick (α i) (β i) (p.1 i) (p.2 i)}

lemma quadMcCormickSet_def {ι : Type*} (S : Set (ι → ℝ)) (α β : ι → ℝ) :
    quadMcCormickSet S α β =
      {p | p.1 ∈ S ∧ ∀ i : ι, InSquareMcCormick (α i) (β i) (p.1 i) (p.2 i)} := by rfl

@[grind =]
lemma mem_quadMcCormickSet_iff {ι : Type*} (S : Set (ι → ℝ)) (α β : ι → ℝ)
    (p : (ι → ℝ) × (ι → ℝ)) :
    p ∈ quadMcCormickSet S α β ↔
      p.1 ∈ S ∧ ∀ i : ι, InSquareMcCormick (α i) (β i) (p.1 i) (p.2 i) := Iff.rfl

end Definitions

/-! ### Convexity, Closedness, Compactness, and Global Attainment -/

section GeometryAndAttainment

/-- Convexity transfer: if `S` is convex in `ι → ℝ`, then `quadMcCormickSet S α β` is convex
in `(ι → ℝ) × (ι → ℝ)`. -/
theorem convex_quadMcCormickSet {ι : Type*} {S : Set (ι → ℝ)} (α β : ι → ℝ)
    (hS : Convex ℝ S) : Convex ℝ (quadMcCormickSet S α β) := by
  intro p hp q hq a b ha hb hab
  rw [mem_quadMcCormickSet_iff] at hp hq ⊢
  refine ⟨hS hp.1 hq.1 ha hb hab, fun i ↦ ?_⟩
  have hi : (a • (p.1 i, p.2 i) + b • (q.1 i, q.2 i)) ∈ squareMcCormickSet (α i) (β i) :=
    convex_squareMcCormickSet (α i) (β i) ((mem_squareMcCormickSet_iff _ _ _).mpr (hp.2 i))
      ((mem_squareMcCormickSet_iff _ _ _).mpr (hq.2 i)) ha hb hab
  simpa only [mem_squareMcCormickSet_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, Pi.add_apply, Pi.smul_apply] using hi

/-- Closedness transfer: if `S` is closed in `ι → ℝ`, then `quadMcCormickSet S α β` is closed
in `(ι → ℝ) × (ι → ℝ)`. -/
theorem isClosed_quadMcCormickSet {ι : Type*} {S : Set (ι → ℝ)} (α β : ι → ℝ)
    (hS : IsClosed S) : IsClosed (quadMcCormickSet S α β) := by
  have hEq : quadMcCormickSet S α β =
      (Prod.fst ⁻¹' S) ∩
        ⋂ i : ι, (fun p : (ι → ℝ) × (ι → ℝ) ↦ (p.1 i, p.2 i)) ⁻¹'
          squareMcCormickSet (α i) (β i) := by
    ext p
    simp only [mem_quadMcCormickSet_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
      mem_squareMcCormickSet_iff]
  rw [hEq]
  refine (hS.preimage continuous_fst).inter (isClosed_iInter fun i ↦ ?_)
  exact (isClosed_squareMcCormickSet (α i) (β i)).preimage
    (((continuous_apply i).comp continuous_fst).prodMk
      ((continuous_apply i).comp continuous_snd))

/-- Automatic box and lifted-variable range recovery: if `α i < β i` for all `i`, then every
`(x, w)` in `quadMcCormickSet S α β` satisfies `x i ∈ [α i, β i]` and
`w i ∈ [min (α i ^ 2) (min (α i * β i) (β i ^ 2)), max (α i ^ 2) (β i ^ 2)]`. -/
theorem mem_Icc_of_mem_quadMcCormickSet {ι : Type*} {S : Set (ι → ℝ)} {α β : ι → ℝ}
    (hαβ : ∀ i, α i < β i) {p : (ι → ℝ) × (ι → ℝ)} (hp : p ∈ quadMcCormickSet S α β) :
    ∀ i, p.1 i ∈ Set.Icc (α i) (β i) ∧
      p.2 i ∈ Set.Icc (min (α i ^ 2) (min (α i * β i) (β i ^ 2)))
        (max (α i ^ 2) (β i ^ 2)) := by
  intro i
  have hi := ((mem_quadMcCormickSet_iff S α β p).mp hp).2 i
  exact ⟨mem_Icc_of_inSquareMcCormick (hαβ i) hi,
    min_sq_mul_le_of_inSquareMcCormick (hαβ i) hi,
    le_max_sq_of_inSquareMcCormick (hαβ i) hi⟩

/-- Compactness of `quadMcCormickSet S α β`: if `α i < β i` for all `i` and `S` is closed, then
`quadMcCormickSet S α β` is compact. -/
theorem isCompact_quadMcCormickSet {ι : Type*} {S : Set (ι → ℝ)} {α β : ι → ℝ}
    (hαβ : ∀ i, α i < β i) (hS : IsClosed S) : IsCompact (quadMcCormickSet S α β) := by
  let K₁ : Set (ι → ℝ) := Set.univ.pi fun i ↦ Set.Icc (α i) (β i)
  let K₂ : Set (ι → ℝ) :=
    Set.univ.pi fun i ↦
      Set.Icc (min (α i ^ 2) (min (α i * β i) (β i ^ 2))) (max (α i ^ 2) (β i ^ 2))
  have hK₁ : IsCompact K₁ := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK₂ : IsCompact K₂ := isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine IsCompact.of_isClosed_subset (hK₁.prod hK₂)
    (isClosed_quadMcCormickSet α β hS) fun p hp ↦ ?_
  have hmem := mem_Icc_of_mem_quadMcCormickSet hαβ hp
  exact ⟨fun i _ ↦ (hmem i).1, fun i _ ↦ (hmem i).2⟩

/-- Quadratic lifting feasibility: every `x ∈ S` lying in the box `∀ i, α i ≤ x i ∧ x i ≤ β i`
lifts to `(x, fun i ↦ x i ^ 2) ∈ quadMcCormickSet S α β`. -/
theorem liftSq_mem_quadMcCormickSet {ι : Type*} {S : Set (ι → ℝ)} {α β : ι → ℝ}
    {x : ι → ℝ} (hxS : x ∈ S) (hbox : ∀ i, α i ≤ x i ∧ x i ≤ β i) :
    (x, fun i ↦ x i ^ 2) ∈ quadMcCormickSet S α β :=
  ⟨hxS, fun i ↦ inSquareMcCormick_sq_of_mem_Icc (hbox i).1 (hbox i).2⟩

/-- Exact objective agreement along the quadratic lifting:
`mccormickLinearObj c x (fun i ↦ x i ^ 2) = quadLinearObj c x`. -/
theorem mccormickLinearObj_liftSq {ι : Type*} [Fintype ι] (c x : ι → ℝ) :
    mccormickLinearObj c x (fun i ↦ x i ^ 2) = quadLinearObj c x := by rfl

private lemma continuous_sum_univ {ι : Type*} [Fintype ι]
    (f : ι → ((ι → ℝ) × (ι → ℝ)) → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun q ↦ ∑ i : ι, f i q) := by
  classical
  have hgen : ∀ s : Finset ι, Continuous (fun q ↦ ∑ i ∈ s, f i q) := by
    intro s
    refine Finset.induction_on s continuous_const fun a s ha ih ↦ ?_
    have hadd : Continuous (fun q ↦ f a q + ∑ i ∈ s, f i q) := (hf a).add ih
    simpa only [Finset.sum_insert ha] using hadd
  exact hgen Finset.univ

/-- Continuity of the linearized McCormick objective `(x, w) ↦ mccormickLinearObj c x w`. -/
lemma continuous_mccormickLinearObj {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    Continuous (fun q : (ι → ℝ) × (ι → ℝ) ↦ mccormickLinearObj c q.1 q.2) := by
  simp only [mccormickLinearObj_apply]
  refine Continuous.add ?_ ?_
  · exact continuous_sum_univ _ fun i ↦ (continuous_apply i).comp continuous_snd
  · exact continuous_sum_univ _ fun i ↦
      continuous_const.mul ((continuous_apply i).comp continuous_fst)

/-- Global maximum attainment for the linearized McCormick objective over `quadMcCormickSet S α β`
when `S` is closed, `α i < β i` for all `i`, and `S` meets the box `∏ i, [α i, β i]`. -/
theorem exists_isMaxOn_mccormickLinearObj {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)}
    {α β : ι → ℝ} (c : ι → ℝ) (hαβ : ∀ i, α i < β i) (hS : IsClosed S)
    (hne : ∃ x ∈ S, ∀ i, α i ≤ x i ∧ x i ≤ β i) :
    ∃ p ∈ quadMcCormickSet S α β,
      IsMaxOn (fun q ↦ mccormickLinearObj c q.1 q.2) (quadMcCormickSet S α β) p := by
  rcases hne with ⟨x, hxS, hbox⟩
  have hcomp : IsCompact (quadMcCormickSet S α β) := isCompact_quadMcCormickSet hαβ hS
  have hneSet : (quadMcCormickSet S α β).Nonempty :=
    ⟨(x, fun i ↦ x i ^ 2), liftSq_mem_quadMcCormickSet hxS hbox⟩
  exact hcomp.exists_isMaxOn hneSet (continuous_mccormickLinearObj c).continuousOn

/-- Global maximum attainment for `mccormickLinearObj c` when `S` is nonempty, closed, and
contained in `Set.univ.pi (fun i ↦ Set.Icc (α i) (β i))`. -/
theorem exists_isMaxOn_mccormickLinearObj_of_subset {ι : Type*} [Fintype ι]
    {S : Set (ι → ℝ)} {α β : ι → ℝ} (c : ι → ℝ) (hαβ : ∀ i, α i < β i)
    (hS : IsClosed S) (hne : S.Nonempty)
    (hsub : S ⊆ Set.univ.pi fun i ↦ Set.Icc (α i) (β i)) :
    ∃ p ∈ quadMcCormickSet S α β,
      IsMaxOn (fun q ↦ mccormickLinearObj c q.1 q.2) (quadMcCormickSet S α β) p := by
  rcases hne with ⟨x, hxS⟩
  exact exists_isMaxOn_mccormickLinearObj c hαβ hS
    ⟨x, hxS, fun i ↦ hsub hxS i (Set.mem_univ i)⟩

end GeometryAndAttainment

/-! ### Relaxation Gap Bounds, Optimal-Value Dominance, and Corner Exactness -/

section RelaxationBoundsAndExactness

/-- Worst-case overestimation bound for the linearized McCormick objective on
`quadMcCormickSet S α β`:
`mccormickLinearObj c p.1 p.2 ≤ quadLinearObj c p.1 + (∑ i : ι, (β i - α i) ^ 2) / 4`. -/
theorem mccormickLinearObj_le_quadLinearObj_add {ι : Type*} [Fintype ι]
    {S : Set (ι → ℝ)} {α β : ι → ℝ} (c : ι → ℝ) {p : (ι → ℝ) × (ι → ℝ)}
    (hp : p ∈ quadMcCormickSet S α β) :
    mccormickLinearObj c p.1 p.2 ≤ quadLinearObj c p.1 + (∑ i : ι, (β i - α i) ^ 2) / 4 := by
  simp only [mccormickLinearObj_apply, quadLinearObj_apply]
  have hle : ∀ i ∈ (Finset.univ : Finset ι),
      p.2 i ≤ p.1 i ^ 2 + (β i - α i) ^ 2 / 4 :=
    fun i _ ↦ le_sq_add_quarter_sq_of_inSquareMcCormick (hp.2 i)
  have hsum : ∑ i : ι, p.2 i ≤ ∑ i : ι, (p.1 i ^ 2 + (β i - α i) ^ 2 / 4) :=
    Finset.sum_le_sum hle
  have hdiv : ∑ i : ι, (β i - α i) ^ 2 / 4 = (∑ i : ι, (β i - α i) ^ 2) / 4 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_add_distrib, hdiv] at hsum
  linarith

/-- Univariate lower underestimation bound for `InSquareMcCormick α β z w` on `[α, β]`:
`z ^ 2 - (β - α) ^ 2 / 4 ≤ w`. -/
theorem sq_sub_quarter_sq_le_of_inSquareMcCormick {α β z w : ℝ}
    (hz₁ : α ≤ z) (hz₂ : z ≤ β) (h : InSquareMcCormick α β z w) :
    z ^ 2 - (β - α) ^ 2 / 4 ≤ w := by
  rw [inSquareMcCormick_iff] at h
  rcases le_total (2 * z) (α + β) with hz | hz
  · have hgap : (z - α) ^ 2 ≤ (β - α) ^ 2 / 4 := by
      have hsq : (z - α) ^ 2 ≤ ((β - α) / 2) ^ 2 :=
        sq_le_sq' (by linarith) (by linarith)
      linarith
    have hid : z ^ 2 - mccormickSqLower α z = (z - α) ^ 2 := sq_sub_mccormickSqLower α z
    linarith [h.1]
  · have hgap : (β - z) ^ 2 ≤ (β - α) ^ 2 / 4 := by
      have hsq : (β - z) ^ 2 ≤ ((β - α) / 2) ^ 2 :=
        sq_le_sq' (by linarith) (by linarith)
      linarith
    have hid : z ^ 2 - mccormickSqLower β z = (β - z) ^ 2 := by
      rw [sq_sub_mccormickSqLower]
      ring
    linarith [h.2.1]

/-- Symmetric lower relaxation bound for `mccormickLinearObj c` on `quadMcCormickSet S α β`:
when `α i < β i` for all `i`,
`quadLinearObj c p.1 - (∑ i : ι, (β i - α i) ^ 2) / 4 ≤ mccormickLinearObj c p.1 p.2`. -/
theorem quadLinearObj_sub_le_mccormickLinearObj {ι : Type*} [Fintype ι]
    {S : Set (ι → ℝ)} {α β : ι → ℝ} (c : ι → ℝ) (hαβ : ∀ i, α i < β i)
    {p : (ι → ℝ) × (ι → ℝ)} (hp : p ∈ quadMcCormickSet S α β) :
    quadLinearObj c p.1 - (∑ i : ι, (β i - α i) ^ 2) / 4 ≤ mccormickLinearObj c p.1 p.2 := by
  simp only [mccormickLinearObj_apply, quadLinearObj_apply]
  have hle : ∀ i ∈ (Finset.univ : Finset ι),
      p.1 i ^ 2 - (β i - α i) ^ 2 / 4 ≤ p.2 i := by
    intro i _
    have hbox := mem_Icc_of_inSquareMcCormick (hαβ i) (hp.2 i)
    exact sq_sub_quarter_sq_le_of_inSquareMcCormick hbox.1 hbox.2 (hp.2 i)
  have hsum : ∑ i : ι, (p.1 i ^ 2 - (β i - α i) ^ 2 / 4) ≤ ∑ i : ι, p.2 i :=
    Finset.sum_le_sum hle
  have hdiv : ∑ i : ι, (β i - α i) ^ 2 / 4 = (∑ i : ι, (β i - α i) ^ 2) / 4 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_sub_distrib, hdiv] at hsum
  linarith

/-- Upper-envelope dominance: whenever `x i ∈ [α i, β i]` and
`w i = mccormickSqUpper (α i) (β i) (x i)` for all `i`, we have
`quadLinearObj c x ≤ mccormickLinearObj c x w`. -/
theorem quadLinearObj_le_mccormickLinearObj_of_eq_upper {ι : Type*} [Fintype ι]
    (α β c : ι → ℝ) {x w : ι → ℝ} (hbox : ∀ i, α i ≤ x i ∧ x i ≤ β i)
    (hw : ∀ i, w i = mccormickSqUpper (α i) (β i) (x i)) :
    quadLinearObj c x ≤ mccormickLinearObj c x w := by
  simp only [quadLinearObj_apply, mccormickLinearObj_apply]
  refine add_le_add_left (Finset.sum_le_sum fun i _ ↦ ?_) (∑ i : ι, c i * x i)
  rw [hw i]
  exact sq_le_mccormickSqUpper (hbox i).1 (hbox i).2

/-- At any maximizer `p` of `mccormickLinearObj c` over `quadMcCormickSet S α β`, every lifted
coordinate `p.2 i` saturates the secant overestimator `mccormickSqUpper (α i) (β i) (p.1 i)`. -/
theorem eq_mccormickSqUpper_of_isMaxOn {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)}
    {α β : ι → ℝ} (c : ι → ℝ) {p : (ι → ℝ) × (ι → ℝ)}
    (hp : p ∈ quadMcCormickSet S α β)
    (hmax : IsMaxOn (fun q ↦ mccormickLinearObj c q.1 q.2) (quadMcCormickSet S α β) p) :
    ∀ i, p.2 i = mccormickSqUpper (α i) (β i) (p.1 i) := by
  let w' : ι → ℝ := fun i ↦ mccormickSqUpper (α i) (β i) (p.1 i)
  have hp' : (p.1, w') ∈ quadMcCormickSet S α β := by
    refine ⟨hp.1, fun i ↦ ?_⟩
    have hi := hp.2 i
    rw [inSquareMcCormick_iff] at hi ⊢
    exact ⟨hi.1.trans hi.2.2, hi.2.1.trans hi.2.2, le_rfl⟩
  have hle : mccormickLinearObj c p.1 w' ≤ mccormickLinearObj c p.1 p.2 := hmax hp'
  simp only [mccormickLinearObj_apply] at hle
  have hsum_ge : ∑ i : ι, w' i ≤ ∑ i : ι, p.2 i := by linarith
  have hterm : ∀ i ∈ (Finset.univ : Finset ι), p.2 i ≤ w' i :=
    fun i _ ↦ ((inSquareMcCormick_iff _ _ _ _).mp (hp.2 i)).2.2
  have hsum_eq : ∑ i : ι, p.2 i = ∑ i : ι, w' i :=
    le_antisymm (Finset.sum_le_sum hterm) hsum_ge
  intro i
  exact (Finset.sum_eq_sum_iff_of_le hterm).mp hsum_eq i (Finset.mem_univ i)

/-- At any maximizer `p` of `mccormickLinearObj c` over `quadMcCormickSet S α β` with
`∀ i, α i < β i`, the relaxation value dominates `quadLinearObj c p.1`:
`quadLinearObj c p.1 ≤ mccormickLinearObj c p.1 p.2`. -/
theorem quadLinearObj_le_mccormickLinearObj_of_isMaxOn {ι : Type*} [Fintype ι]
    {S : Set (ι → ℝ)} {α β : ι → ℝ} (c : ι → ℝ) (hαβ : ∀ i, α i < β i)
    {p : (ι → ℝ) × (ι → ℝ)} (hp : p ∈ quadMcCormickSet S α β)
    (hmax : IsMaxOn (fun q ↦ mccormickLinearObj c q.1 q.2) (quadMcCormickSet S α β) p) :
    quadLinearObj c p.1 ≤ mccormickLinearObj c p.1 p.2 :=
  quadLinearObj_le_mccormickLinearObj_of_eq_upper α β c
    (fun i ↦ mem_Icc_of_inSquareMcCormick (hαβ i) (hp.2 i))
    (eq_mccormickSqUpper_of_isMaxOn c hp hmax)

/-- Global relaxation upper bound: if `p` maximizes `mccormickLinearObj c` over
`quadMcCormickSet S α β`, then `quadLinearObj c x ≤ mccormickLinearObj c p.1 p.2` for every
`x ∈ S` satisfying `∀ i, α i ≤ x i ∧ x i ≤ β i`. -/
theorem quadLinearObj_le_of_isMaxOn_mccormickLinearObj {ι : Type*} [Fintype ι]
    {S : Set (ι → ℝ)} {α β : ι → ℝ} (c : ι → ℝ) {p : (ι → ℝ) × (ι → ℝ)}
    (hmax : IsMaxOn (fun q ↦ mccormickLinearObj c q.1 q.2) (quadMcCormickSet S α β) p) :
    ∀ x ∈ S, (∀ i, α i ≤ x i ∧ x i ≤ β i) →
      quadLinearObj c x ≤ mccormickLinearObj c p.1 p.2 := by
  intro x hxS hbox
  rw [← mccormickLinearObj_liftSq c x]
  exact hmax (liftSq_mem_quadMcCormickSet hxS hbox)

/-- Corner exactness certificate: if `p ∈ quadMcCormickSet S α β` maximizes
`mccormickLinearObj c` over `quadMcCormickSet S α β` and every coordinate `p.1 i` lies at an
endpoint `α i` or `β i` (with `α i ≤ β i`), then `p.2 i = p.1 i ^ 2` for all `i` and `p.1`
maximizes `quadLinearObj c` over `S ∩ {x | ∀ i, α i ≤ x i ∧ x i ≤ β i}`. -/
theorem isMaxOn_quadLinearObj_of_isMaxOn_mccormickLinearObj_corners {ι : Type*} [Fintype ι]
    {S : Set (ι → ℝ)} {α β : ι → ℝ} (c : ι → ℝ) (hαβ : ∀ i, α i ≤ β i)
    {p : (ι → ℝ) × (ι → ℝ)} (hp : p ∈ quadMcCormickSet S α β)
    (hmax : IsMaxOn (fun q ↦ mccormickLinearObj c q.1 q.2) (quadMcCormickSet S α β) p)
    (hcor : ∀ i, p.1 i = α i ∨ p.1 i = β i) :
    (∀ i, p.2 i = p.1 i ^ 2) ∧
      IsMaxOn (quadLinearObj c) (S ∩ {x | ∀ i, α i ≤ x i ∧ x i ≤ β i}) p.1 := by
  have hw : ∀ i, p.2 i = p.1 i ^ 2 :=
    fun i ↦ eq_sq_of_inSquareMcCormick_endpoint (hαβ i) (hcor i) (hp.2 i)
  refine ⟨hw, ?_⟩
  have hobj : mccormickLinearObj c p.1 p.2 = quadLinearObj c p.1 := by
    have hp2 : p.2 = fun i ↦ p.1 i ^ 2 := funext hw
    rw [hp2, mccormickLinearObj_liftSq]
  intro x hx
  rw [← hobj]
  exact quadLinearObj_le_of_isMaxOn_mccormickLinearObj c hmax x hx.1 hx.2

end RelaxationBoundsAndExactness

/-! ### Boundary Attainment of Continuous Linear Functionals -/

section BoundaryAttainment

/-- Boundary attainment of nonzero continuous linear functionals: if `φ : E →L[ℝ] ℝ` is nonzero
on a real normed space `E` and `x ∈ K` maximizes `φ` over `K`, then `x ∈ frontier K`. -/
theorem mem_frontier_of_isMaxOn_continuousLinearMap {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {φ : E →L[ℝ] ℝ}
    (hφ : φ ≠ 0) {x : E} (hx : x ∈ K) (hmax : IsMaxOn φ K x) :
    x ∈ frontier K := by
  refine ⟨subset_closure hx, fun hxint ↦ ?_⟩
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hxint)
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.mp hφ
  simp only [zero_apply] at hu
  obtain ⟨v, hv⟩ : ∃ v : E, 0 < φ v := by
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · exact ⟨-u, by simp [hlt]⟩
    · exact ⟨u, hgt⟩
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  set t : ℝ := r / (2 * ‖v‖)
  have ht : 0 < t := div_pos hr (mul_pos two_pos hnv)
  have hyK : x + t • v ∈ K := by
    refine interior_subset (hrK ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.le]
    have hmul : t * ‖v‖ = r / 2 := by
      dsimp [t]
      field_simp
    rw [hmul]
    linarith
  have hle : φ (x + t • v) ≤ φ x := hmax hyK
  have hgt : φ x < φ (x + t • v) := by
    rw [map_add, map_smul, smul_eq_mul]
    linarith [mul_pos ht hv]
  linarith

/-- Continuous linear functional realization of `mccormickLinearObj c` on
`(ι → ℝ) × (ι → ℝ)`. -/
def mccormickLinearCLM {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    ((ι → ℝ) × (ι → ℝ)) →L[ℝ] ℝ where
  toFun q := mccormickLinearObj c q.1 q.2
  map_add' p q := by
    simp only [mccormickLinearObj_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' a p := by
    simp only [mccormickLinearObj_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    have hmul : ∑ x : ι, c x * (a * p.1 x) = a * ∑ x : ι, c x * p.1 x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [← Finset.mul_sum, hmul]
    ring
  cont := continuous_mccormickLinearObj c

@[simp, grind =]
lemma mccormickLinearCLM_apply {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (q : (ι → ℝ) × (ι → ℝ)) :
    mccormickLinearCLM c q = mccormickLinearObj c q.1 q.2 := by rfl

/-- Frontier attainment for `quadMcCormickSet S α β`: whenever `ι` is finite and nonempty, every
maximizer `p ∈ quadMcCormickSet S α β` of `mccormickLinearObj c` lies in
`frontier (quadMcCormickSet S α β)`. -/
theorem mem_frontier_quadMcCormickSet_of_isMaxOn {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : Set (ι → ℝ)} {α β : ι → ℝ} (c : ι → ℝ) {p : (ι → ℝ) × (ι → ℝ)}
    (hp : p ∈ quadMcCormickSet S α β)
    (hmax : IsMaxOn (fun q ↦ mccormickLinearObj c q.1 q.2) (quadMcCormickSet S α β) p) :
    p ∈ frontier (quadMcCormickSet S α β) := by
  have hne : mccormickLinearCLM c ≠ 0 := by
    intro h0
    have heval : mccormickLinearCLM c (0, fun _ ↦ (1 : ℝ)) = 0 := by
      rw [h0]
      rfl
    simp only [mccormickLinearCLM_apply, mccormickLinearObj_apply, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at heval
    have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    linarith
  exact mem_frontier_of_isMaxOn_continuousLinearMap hne hp hmax

end BoundaryAttainment

/-! ### Nontriviality Witnesses and Sharpness Counterexample -/

section WitnessesAndCounterexamples

/-- Corner-exactness witness on `Fin 2 → ℝ`: on `S = Set.univ` with box `[-1, 1]^2` and linear
weights `c = ![1, -2]`, the corner lift `p = (![1, -1], ![1, 1])` globally maximizes
`mccormickLinearObj c` over `quadMcCormickSet S α β`, achieves zero relaxation gap, globally
maximizes `quadLinearObj c` on `[-1, 1]^2`, and lies in `frontier (quadMcCormickSet S α β)`. -/
private theorem cornerExactness_fin2_witness :
    let S : Set (Fin 2 → ℝ) := Set.univ
    let α : Fin 2 → ℝ := fun _ ↦ -1
    let β : Fin 2 → ℝ := fun _ ↦ 1
    let c : Fin 2 → ℝ := ![1, -2]
    let p : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![1, -1], ![1, 1])
    Convex ℝ S ∧ IsClosed S ∧ (∀ i, α i < β i) ∧
      p ∈ quadMcCormickSet S α β ∧
      IsMaxOn (fun q ↦ mccormickLinearObj c q.1 q.2) (quadMcCormickSet S α β) p ∧
      (∀ i, p.1 i = α i ∨ p.1 i = β i) ∧
      mccormickLinearObj c p.1 p.2 = quadLinearObj c p.1 ∧
      IsMaxOn (quadLinearObj c) (S ∩ {x | ∀ i, α i ≤ x i ∧ x i ≤ β i}) p.1 ∧
      p ∈ frontier (quadMcCormickSet S α β) := by
  intro S α β c p
  have hp : p ∈ quadMcCormickSet S α β := by
    refine ⟨Set.mem_univ _, fun i ↦ ?_⟩
    fin_cases i <;> rw [inSquareMcCormick_neg_one_one_iff] <;> norm_num [p]
  have hmax : IsMaxOn (fun q ↦ mccormickLinearObj c q.1 q.2) (quadMcCormickSet S α β) p := by
    intro q hq
    change mccormickLinearObj c q.1 q.2 ≤ mccormickLinearObj c p.1 p.2
    have hbox := mem_Icc_of_mem_quadMcCormickSet (fun _ : Fin 2 ↦ by norm_num [α, β]) hq
    have hterm : ∀ i : Fin 2, q.2 i + c i * q.1 i ≤ p.2 i + c i * p.1 i := by
      intro i
      have hi := hbox i
      fin_cases i
      · have hx0 : q.1 0 ≤ 1 := hi.1.2
        have hw0 : q.2 0 ≤ 1 := by simpa [α, β] using hi.2.2
        simp only [c, p, Fin.zero_eta, Matrix.cons_val_zero]
        linarith
      · have hx1 : -1 ≤ q.1 1 := hi.1.1
        have hw1 : q.2 1 ≤ 1 := by simpa [α, β] using hi.2.2
        simp only [c, p, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    simpa only [Finset.sum_add_distrib, mccormickLinearObj_apply] using hsum
  have hcor : ∀ i, p.1 i = α i ∨ p.1 i = β i := by
    intro i
    fin_cases i <;> norm_num [p, α, β]
  have hcert := isMaxOn_quadLinearObj_of_isMaxOn_mccormickLinearObj_corners c
    (fun _ ↦ by norm_num [α, β]) hp hmax hcor
  have hexact : mccormickLinearObj c p.1 p.2 = quadLinearObj c p.1 := by
    simp only [mccormickLinearObj_apply, quadLinearObj_apply, Fin.sum_univ_two, c, p]
    norm_num
  have hfront : p ∈ frontier (quadMcCormickSet S α β) :=
    mem_frontier_quadMcCormickSet_of_isMaxOn c hp hmax
  exact ⟨convex_univ, isClosed_univ, fun _ ↦ by norm_num [α, β], hp, hmax, hcor, hexact,
    hcert.2, hfront⟩

/-- Strict interior-gap witness on `Fin 2 → ℝ`: on the sub-box `S = [-1/2, 1/2]^2` inside
`[-1, 1]^2` with `c = 0`, the midpoint lift `p = (0, 1)` globally maximizes
`mccormickLinearObj c` over `quadMcCormickSet S α β` with value `2`, strictly exceeding
`quadLinearObj c x` for every `x ∈ S`, attaining the full worst-case gap
`(∑ i, (β i - α i) ^ 2) / 4 = 2`, and lying in `frontier (quadMcCormickSet S α β)`. -/
private theorem interiorGap_fin2_witness :
    let S : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    let α : Fin 2 → ℝ := fun _ ↦ -1
    let β : Fin 2 → ℝ := fun _ ↦ 1
    let c : Fin 2 → ℝ := fun _ ↦ 0
    let p : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (fun _ ↦ 0, fun _ ↦ 1)
    Convex ℝ S ∧ IsClosed S ∧ (∀ i, α i < β i) ∧
      p ∈ quadMcCormickSet S α β ∧
      IsMaxOn (fun q ↦ mccormickLinearObj c q.1 q.2) (quadMcCormickSet S α β) p ∧
      quadLinearObj c p.1 < mccormickLinearObj c p.1 p.2 ∧
      mccormickLinearObj c p.1 p.2 =
        quadLinearObj c p.1 + (∑ i : Fin 2, (β i - α i) ^ 2) / 4 ∧
      (∀ x ∈ S, quadLinearObj c x < mccormickLinearObj c p.1 p.2) ∧
      p ∈ frontier (quadMcCormickSet S α β) := by
  intro S α β c p
  have hconv : Convex ℝ S := convex_pi fun _ _ ↦ convex_Icc _ _
  have hclosed : IsClosed S := isClosed_set_pi fun _ _ ↦ isClosed_Icc
  have hp : p ∈ quadMcCormickSet S α β := by
    refine ⟨fun _ _ ↦ by norm_num, fun _ ↦ ?_⟩
    rw [inSquareMcCormick_neg_one_one_iff]
    norm_num [p]
  have hmax : IsMaxOn (fun q ↦ mccormickLinearObj c q.1 q.2) (quadMcCormickSet S α β) p := by
    intro q hq
    change mccormickLinearObj c q.1 q.2 ≤ mccormickLinearObj c p.1 p.2
    have hbox := mem_Icc_of_mem_quadMcCormickSet (fun _ : Fin 2 ↦ by norm_num [α, β]) hq
    have hw : ∀ i : Fin 2, q.2 i ≤ 1 := fun i ↦ by simpa [α, β] using (hbox i).2.2
    have hsum : ∑ i : Fin 2, q.2 i ≤ ∑ _ : Fin 2, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ hw i
    simpa only [mccormickLinearObj_apply, c, p, zero_mul, Finset.sum_const_zero, add_zero]
      using hsum
  have hstrict : ∀ x ∈ S, quadLinearObj c x < mccormickLinearObj c p.1 p.2 := by
    intro x hx
    have hsq : ∀ i : Fin 2, x i ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      intro i
      have hxi := hx i (Set.mem_univ i)
      simp only [Set.mem_Icc] at hxi
      exact sq_le_sq' (by linarith) (by linarith)
    have hsum : ∑ i : Fin 2, x i ^ 2 ≤ ∑ _ : Fin 2, (1 / 2 : ℝ) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ hsq i
    have hlt : ∑ _ : Fin 2, (1 / 2 : ℝ) ^ 2 < ∑ _ : Fin 2, (1 : ℝ) := by norm_num
    simpa only [quadLinearObj_apply, mccormickLinearObj_apply, c, p, zero_mul,
      Finset.sum_const_zero, add_zero] using hsum.trans_lt hlt
  have hgap : mccormickLinearObj c p.1 p.2 =
      quadLinearObj c p.1 + (∑ i : Fin 2, (β i - α i) ^ 2) / 4 := by
    simp only [mccormickLinearObj_apply, quadLinearObj_apply, Fin.sum_univ_two, α, β, c, p]
    norm_num
  have hfront : p ∈ frontier (quadMcCormickSet S α β) :=
    mem_frontier_quadMcCormickSet_of_isMaxOn c hp hmax
  exact ⟨hconv, hclosed, fun _ ↦ by norm_num [α, β], hp, hmax, hstrict p.1 hp.1, hgap,
    hstrict, hfront⟩

/-- Counterexample witnessing that `quadLinearObj c p.1 ≤ mccormickLinearObj c p.1 p.2` fails
for general `p ∈ quadMcCormickSet S α β` even when `S` is nonempty, convex, closed, and contained
in `∏ i, [α i, β i]`, exemplified on `Fin 1` by `S = [0, 2]^1`, `c = 0`, and `p = (1, 0)`. -/
theorem exists_mccormickLinearObj_lt_quadLinearObj :
    ∃ (S : Set (Fin 1 → ℝ)) (α β c : Fin 1 → ℝ) (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)),
      Convex ℝ S ∧ IsClosed S ∧ (∀ i, α i < β i) ∧ S.Nonempty ∧
        (S ⊆ Set.univ.pi fun i ↦ Set.Icc (α i) (β i)) ∧
        p ∈ quadMcCormickSet S α β ∧ mccormickLinearObj c p.1 p.2 < quadLinearObj c p.1 := by
  refine ⟨Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 2, fun _ ↦ 0, fun _ ↦ 2, fun _ ↦ 0,
    (fun _ ↦ 1, fun _ ↦ 0), convex_pi fun _ _ ↦ convex_Icc _ _,
    isClosed_set_pi fun _ _ ↦ isClosed_Icc, fun _ ↦ by norm_num,
    ⟨fun _ ↦ 1, fun _ _ ↦ by norm_num⟩, Set.Subset.rfl, ?_, ?_⟩
  · refine ⟨fun _ _ ↦ by norm_num, fun _ ↦ ?_⟩
    rw [inSquareMcCormick_iff]
    norm_num
  · simp only [mccormickLinearObj_apply, quadLinearObj_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    norm_num

end WitnessesAndCounterexamples

end PaperLib.Optimization
