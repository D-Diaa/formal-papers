module

public import PaperLib.Algebra.Order.Positivstellensatz

import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Topology.Algebra.Polynomial

/-!
# Univariate Preorderings and Finite-Point Nichtnegativstellensatz

This module develops degree-truncated univariate polynomial preorderings $T_k(p, q)[t]$ and
univariate Positivstellensätze over $\mathbb{R}$:

1. **Univariate basic closed sets & degree-truncated preorderings**:
   `uniClosedSet ps qs`, `listProdBool ps α`, `uniPreorderingCone ps qs k`, cone closure
   (`zero_mem_uniPreorderingCone`, `one_mem_uniPreorderingCone`, `add_mem_uniPreorderingCone`,
   `mul_sq_mem_uniPreorderingCone`, `exists_mul_isSumSq_mem_uniPreorderingCone`,
   `uniPreorderingCone_mono`), pointwise nonnegativity (`eval_nonneg_of_mem_uniPreorderingCone`),
   and exact equivalence with `Subsemiring.preorderingClosure` on `MvPolynomial (Fin 1) ℝ`
   (`mem_iUnion_uniPreorderingCone_iff_mem_preorderingClosure`).
2. **Stengle empty-locus & Schmüdgen strict positivity**: uniform-order membership of all
   polynomials when `uniClosedSet ps qs = ∅` (`neg_one_mem_uniPreorderingCone_of_empty`,
   `sub_C_mem_uniPreorderingCone_of_empty`, `uniPreorderingSup_eq_top_of_empty`), and
   strict-positivity membership when `IsCompact (uniClosedSet ps qs)`
   (`mem_uniPreorderingCone_of_isCompact_of_forall_pos`).
3. **Finite-point simple-root Nichtnegativstellensatz**: if `uniClosedSet ps qs` is either empty
   or defined with a nonzero equality polynomial having only simple real roots, then every
   polynomial nonnegative on `uniClosedSet ps qs` lies in `uniPreorderingCone ps qs k` for all
   sufficiently large $k$ (`exists_mem_uniPreorderingCone_of_finite`).
4. **Sharpness counterexample**: `not_mem_uniPreorderingCone_sq_eq` shows that double real roots in
   the equality generators prevent degree-truncated preordering membership even on a singleton.

## Main declarations

- `Optimization.SumOfSquares.uniClosedSet`, `Optimization.SumOfSquares.listProdBool`,
  `Optimization.SumOfSquares.uniPreorderingCone`, `Optimization.SumOfSquares.uniPreorderingSup`,
  `Optimization.SumOfSquares.uniPreorderingLowerBound`, `Optimization.SumOfSquares.uniPolyInf`.
- `Optimization.SumOfSquares.mem_iUnion_uniPreorderingCone_iff_mem_preorderingClosure`,
  `Optimization.SumOfSquares.neg_one_mem_uniPreorderingCone_of_empty`,
  `Optimization.SumOfSquares.sub_C_mem_uniPreorderingCone_of_empty`,
  `Optimization.SumOfSquares.uniPreorderingSup_eq_top_of_empty`,
  `Optimization.SumOfSquares.mem_uniPreorderingCone_of_isCompact_of_forall_pos`,
  `Optimization.SumOfSquares.exists_mem_uniPreorderingCone_of_finite`,
  `Optimization.SumOfSquares.not_mem_uniPreorderingCone_sq_eq`.
-/

@[expose] public section

namespace Optimization.SumOfSquares

open Polynomial Set Filter
open scoped Topology

section DefinitionsAndBasicAPI

/-- The basic closed univariate semialgebraic set
$S(p, q) = \{t \in \mathbb{R} \mid \forall p_i \in ps,\; p_i(t) \ge 0 \;\land\;
\forall q_j \in qs,\; q_j(t) = 0\}$. -/
def uniClosedSet (ps qs : List ℝ[X]) : Set ℝ :=
  {t : ℝ | (∀ p ∈ ps, 0 ≤ p.eval t) ∧ (∀ q ∈ qs, q.eval t = 0)}

/-- Definitional unfolding of `uniClosedSet`. -/
lemma uniClosedSet_def (ps qs : List ℝ[X]) :
    uniClosedSet ps qs = {t : ℝ | (∀ p ∈ ps, 0 ≤ p.eval t) ∧ (∀ q ∈ qs, q.eval t = 0)} :=
  rfl

/-- Membership characterization of `uniClosedSet`. -/
@[simp, grind =]
theorem mem_uniClosedSet_iff {ps qs : List ℝ[X]} {t : ℝ} :
    t ∈ uniClosedSet ps qs ↔ (∀ p ∈ ps, 0 ≤ p.eval t) ∧ (∀ q ∈ qs, q.eval t = 0) :=
  Iff.rfl

/-- `uniClosedSet ps qs` is closed in $\mathbb{R}$. -/
theorem isClosed_uniClosedSet (ps qs : List ℝ[X]) : IsClosed (uniClosedSet ps qs) := by
  have heq : uniClosedSet ps qs =
      (⋂ p ∈ ps, {t : ℝ | 0 ≤ p.eval t}) ∩ (⋂ q ∈ qs, {t : ℝ | q.eval t = 0}) := by
    ext t; simp
  rw [heq]
  exact (isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const p.continuous).inter
    (isClosed_iInter fun q ↦ isClosed_iInter fun _ ↦
      isClosed_eq q.continuous continuous_const)

/-- The product $\prod_{i} p_i^{\alpha_i}$ of a Boolean subset of polynomials in `ps`. -/
noncomputable def listProdBool (ps : List ℝ[X]) (α : Fin ps.length → Bool) : ℝ[X] :=
  ∏ i : Fin ps.length, if α i then ps[i] else 1

/-- Definitional unfolding of `listProdBool`. -/
lemma listProdBool_def (ps : List ℝ[X]) (α : Fin ps.length → Bool) :
    listProdBool ps α = ∏ i : Fin ps.length, if α i then ps[i] else 1 :=
  rfl

/-- Evaluation of `listProdBool ps α` at `t : ℝ`. -/
@[simp, grind =]
theorem eval_listProdBool (ps : List ℝ[X]) (α : Fin ps.length → Bool) (t : ℝ) :
    (listProdBool ps α).eval t = ∏ i : Fin ps.length, if α i then ps[i].eval t else 1 := by
  simp only [listProdBool_def, eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases α i <;> simp

/-- Every `listProdBool ps α` evaluates nonnegatively on `uniClosedSet ps qs`. -/
theorem eval_listProdBool_nonneg {ps qs : List ℝ[X]} (α : Fin ps.length → Bool)
    {t : ℝ} (ht : t ∈ uniClosedSet ps qs) : 0 ≤ (listProdBool ps α).eval t := by
  rw [eval_listProdBool]
  refine Finset.prod_nonneg fun i _ ↦ ?_
  cases α i
  · simp
  · exact ht.1 ps[i] (List.getElem_mem _)

/-- The empty-selection product `listProdBool ps (fun _ ↦ false)` equals `1`. -/
@[simp]
theorem listProdBool_false (ps : List ℝ[X]) :
    listProdBool ps (fun _ ↦ false) = 1 := by
  simp [listProdBool_def]

/-- The degree-truncated univariate preordering cone $T_k(ps, qs)[t]$ consisting of polynomials
$\sum_{\alpha \in \{0,1\}^m} \sigma_\alpha p^\alpha + \sum_{j=1}^l \psi_j q_j$ with
$\sigma_\alpha \in \Sigma[t]$, $\psi_j \in \mathbb{R}[t]$, and every summand of degree at most
$2k$. -/
def uniPreorderingCone (ps qs : List ℝ[X]) (k : ℕ) : Set ℝ[X] :=
  {f : ℝ[X] | ∃ (σ : (Fin ps.length → Bool) → ℝ[X]) (ψ : Fin qs.length → ℝ[X]),
    (∀ α, IsSumSq (σ α) ∧ (σ α * listProdBool ps α).natDegree ≤ 2 * k) ∧
    (∀ j, (ψ j * qs[j]).natDegree ≤ 2 * k) ∧
    f = (∑ α, σ α * listProdBool ps α) + ∑ j, ψ j * qs[j]}

/-- Definitional unfolding of `uniPreorderingCone`. -/
lemma uniPreorderingCone_def (ps qs : List ℝ[X]) (k : ℕ) :
    uniPreorderingCone ps qs k =
      {f : ℝ[X] | ∃ (σ : (Fin ps.length → Bool) → ℝ[X]) (ψ : Fin qs.length → ℝ[X]),
        (∀ α, IsSumSq (σ α) ∧ (σ α * listProdBool ps α).natDegree ≤ 2 * k) ∧
        (∀ j, (ψ j * qs[j]).natDegree ≤ 2 * k) ∧
        f = (∑ α, σ α * listProdBool ps α) + ∑ j, ψ j * qs[j]} :=
  rfl

/-- Membership characterization of `uniPreorderingCone`. -/
theorem mem_uniPreorderingCone_iff {ps qs : List ℝ[X]} {k : ℕ} {f : ℝ[X]} :
    f ∈ uniPreorderingCone ps qs k ↔
      ∃ (σ : (Fin ps.length → Bool) → ℝ[X]) (ψ : Fin qs.length → ℝ[X]),
        (∀ α, IsSumSq (σ α) ∧ (σ α * listProdBool ps α).natDegree ≤ 2 * k) ∧
        (∀ j, (ψ j * qs[j]).natDegree ≤ 2 * k) ∧
        f = (∑ α, σ α * listProdBool ps α) + ∑ j, ψ j * qs[j] :=
  Iff.rfl

/-- Zero belongs to `uniPreorderingCone ps qs k` for every `k`. -/
@[simp]
theorem zero_mem_uniPreorderingCone (ps qs : List ℝ[X]) (k : ℕ) :
    (0 : ℝ[X]) ∈ uniPreorderingCone ps qs k :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ ⟨.zero, by simp⟩, fun _ ↦ by simp, by simp⟩

/-- One belongs to `uniPreorderingCone ps qs k` for every `k`. -/
@[simp]
theorem one_mem_uniPreorderingCone (ps qs : List ℝ[X]) (k : ℕ) :
    (1 : ℝ[X]) ∈ uniPreorderingCone ps qs k := by
  classical
  refine ⟨fun α ↦ if α = (fun _ ↦ false) then 1 else 0, fun _ ↦ 0, fun α ↦ ?_,
    fun _ ↦ by simp, ?_⟩
  · dsimp only
    split_ifs with h
    · subst h; exact ⟨.one, by simp⟩
    · exact ⟨.zero, by simp⟩
  · simp [listProdBool_false]

/-- Monotonicity of `uniPreorderingCone ps qs k` in the order `k`. -/
theorem uniPreorderingCone_mono (ps qs : List ℝ[X]) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    uniPreorderingCone ps qs k₁ ⊆ uniPreorderingCone ps qs k₂ := by
  rintro f ⟨σ, ψ, hσ, hψ, rfl⟩
  exact ⟨σ, ψ, fun α ↦ ⟨(hσ α).1, (hσ α).2.trans (by omega)⟩,
    fun j ↦ (hψ j).trans (by omega), rfl⟩

/-- Addition closure of `uniPreorderingCone ps qs k`. -/
theorem add_mem_uniPreorderingCone {ps qs : List ℝ[X]} {k : ℕ} {f g : ℝ[X]}
    (hf : f ∈ uniPreorderingCone ps qs k) (hg : g ∈ uniPreorderingCone ps qs k) :
    f + g ∈ uniPreorderingCone ps qs k := by
  rcases hf with ⟨σ₁, ψ₁, hσ₁, hψ₁, rfl⟩
  rcases hg with ⟨σ₂, ψ₂, hσ₂, hψ₂, rfl⟩
  refine ⟨fun α ↦ σ₁ α + σ₂ α, fun j ↦ ψ₁ j + ψ₂ j, fun α ↦ ?_, fun j ↦ ?_, ?_⟩
  · refine ⟨(hσ₁ α).1.add (hσ₂ α).1, ?_⟩
    rw [add_mul]
    exact (natDegree_add_le _ _).trans (max_le (hσ₁ α).2 (hσ₂ α).2)
  · rw [add_mul]
    exact (natDegree_add_le _ _).trans (max_le (hψ₁ j) (hψ₂ j))
  · simp_rw [add_mul, Finset.sum_add_distrib]
    abel

private lemma eval_nonneg_of_isSumSq {s : ℝ[X]} (hs : IsSumSq s) (t : ℝ) : 0 ≤ s.eval t := by
  induction hs with
  | zero => simp
  | sq_add a _ ih => rw [eval_add, eval_mul]; exact add_nonneg (mul_self_nonneg _) ih

/-- Every polynomial in `uniPreorderingCone ps qs k` is nonnegative on `uniClosedSet ps qs`. -/
theorem eval_nonneg_of_mem_uniPreorderingCone {ps qs : List ℝ[X]} {k : ℕ} {f : ℝ[X]}
    (hf : f ∈ uniPreorderingCone ps qs k) {t : ℝ} (ht : t ∈ uniClosedSet ps qs) :
    0 ≤ f.eval t := by
  rcases hf with ⟨σ, ψ, hσ, _, rfl⟩
  change 0 ≤ evalRingHom t ((∑ α, σ α * listProdBool ps α) + ∑ j, ψ j * qs[j])
  rw [map_add, map_sum, map_sum]
  refine add_nonneg (Finset.sum_nonneg fun α _ ↦ ?_)
    (le_of_eq (Finset.sum_eq_zero fun j _ ↦ ?_).symm)
  · simp only [map_mul, coe_evalRingHom]
    exact mul_nonneg (eval_nonneg_of_isSumSq (hσ α).1 t) (eval_listProdBool_nonneg α ht)
  · rw [map_mul, coe_evalRingHom, ht.2 qs[j] (List.getElem_mem _), mul_zero]

/-- Extended-real optimal value $\rho_k(g, ps, qs)$ of the order-$k$ univariate SOS relaxation. -/
noncomputable def uniPreorderingSup (g : ℝ[X]) (ps qs : List ℝ[X]) (k : ℕ) : EReal :=
  sSup {x : EReal | ∃ lam : ℝ, x = (lam : EReal) ∧ g - C lam ∈ uniPreorderingCone ps qs k}

/-- Definitional unfolding of `uniPreorderingSup`. -/
lemma uniPreorderingSup_def (g : ℝ[X]) (ps qs : List ℝ[X]) (k : ℕ) :
    uniPreorderingSup g ps qs k =
      sSup {x : EReal | ∃ lam : ℝ, x = (lam : EReal) ∧ g - C lam ∈ uniPreorderingCone ps qs k} :=
  rfl

/-- Real-valued order-$k$ univariate SOS lower bound
$\rho_k(g, ps, qs) = \sup\{\lambda \in \mathbb{R} \mid g - \lambda \in T_k(ps, qs)[t]\}$. -/
noncomputable def uniPreorderingLowerBound (g : ℝ[X]) (ps qs : List ℝ[X]) (k : ℕ) : ℝ :=
  sSup {lam : ℝ | g - C lam ∈ uniPreorderingCone ps qs k}

/-- Definitional unfolding of `uniPreorderingLowerBound`. -/
lemma uniPreorderingLowerBound_def (g : ℝ[X]) (ps qs : List ℝ[X]) (k : ℕ) :
    uniPreorderingLowerBound g ps qs k = sSup {lam : ℝ | g - C lam ∈ uniPreorderingCone ps qs k} :=
  rfl

/-- Optimal value $\rho^\star(g, ps, qs) = \inf_{t \in S(ps, qs)} g(t)$. -/
noncomputable def uniPolyInf (g : ℝ[X]) (ps qs : List ℝ[X]) : ℝ :=
  sInf (g.eval '' uniClosedSet ps qs)

/-- Definitional unfolding of `uniPolyInf`. -/
lemma uniPolyInf_def (g : ℝ[X]) (ps qs : List ℝ[X]) :
    uniPolyInf g ps qs = sInf (g.eval '' uniClosedSet ps qs) :=
  rfl

end DefinitionsAndBasicAPI

section PreorderingBridge

/-- Canonical embedding of univariate polynomials $\mathbb{R}[X]$ into one-variable multivariate
polynomials `MvPolynomial (Fin 1) ℝ`. -/
noncomputable def polyToMv1 : ℝ[X] →ₐ[ℝ] MvPolynomial (Fin 1) ℝ :=
  Polynomial.aeval (MvPolynomial.X 0)

/-- Definitional unfolding of `polyToMv1`. -/
lemma polyToMv1_def :
    polyToMv1 = (Polynomial.aeval (MvPolynomial.X 0) : ℝ[X] →ₐ[ℝ] MvPolynomial (Fin 1) ℝ) :=
  rfl

private noncomputable def mv1ToPoly : MvPolynomial (Fin 1) ℝ →ₐ[ℝ] ℝ[X] :=
  MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X)

private lemma mv1ToPoly_comp_polyToMv1 :
    mv1ToPoly.comp polyToMv1 = AlgHom.id ℝ ℝ[X] := by
  apply Polynomial.algHom_ext
  simp [mv1ToPoly, polyToMv1]

/-- Evaluation of `polyToMv1 p` at `x : Fin 1 → ℝ` agrees with `p.eval (x 0)`. -/
@[simp, grind =]
theorem eval_polyToMv1 (p : ℝ[X]) (x : Fin 1 → ℝ) :
    MvPolynomial.eval x (polyToMv1 p) = p.eval (x 0) := by
  have h : (MvPolynomial.eval x).comp polyToMv1.toRingHom =
      Polynomial.evalRingHom (x 0) := by
    apply Polynomial.ringHom_ext
    · intro r; simp [polyToMv1]
    · simp [polyToMv1]
  simpa using RingHom.congr_fun h p

/-- Multivariate generator set representing inequality constraints `ps` and equality constraints
`qs` in `MvPolynomial (Fin 1) ℝ`. -/
noncomputable def mvGenerators (ps qs : List ℝ[X]) : Set (MvPolynomial (Fin 1) ℝ) :=
  {polyToMv1 p | p ∈ ps} ∪ {polyToMv1 q | q ∈ qs} ∪ {-polyToMv1 q | q ∈ qs}

/-- Definitional unfolding of `mvGenerators`. -/
lemma mvGenerators_def (ps qs : List ℝ[X]) :
    mvGenerators ps qs =
      {polyToMv1 p | p ∈ ps} ∪ {polyToMv1 q | q ∈ qs} ∪ {-polyToMv1 q | q ∈ qs} :=
  rfl

/-- `MvPolynomial.basicClosedSet (mvGenerators ps qs)` is the inverse image of `uniClosedSet ps qs`
under projection to coordinate `0`. -/
@[simp, grind =]
theorem basicClosedSet_mvGenerators (ps qs : List ℝ[X]) :
    MvPolynomial.basicClosedSet (mvGenerators ps qs) =
      {x : Fin 1 → ℝ | x 0 ∈ uniClosedSet ps qs} := by
  ext x
  simp only [MvPolynomial.mem_basicClosedSet_iff, Set.mem_ofPred_eq, mem_uniClosedSet_iff,
    mvGenerators, Set.mem_union]
  constructor
  · intro h
    refine ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩
    · have h1 := h (polyToMv1 p) (Or.inl (Or.inl ⟨p, hp, rfl⟩))
      rwa [eval_polyToMv1] at h1
    · have h1 := h (polyToMv1 q) (Or.inl (Or.inr ⟨q, hq, rfl⟩))
      have h2 := h (-polyToMv1 q) (Or.inr ⟨q, hq, rfl⟩)
      rw [eval_polyToMv1] at h1
      rw [map_neg, eval_polyToMv1] at h2
      linarith
  · rintro ⟨hp_ge, hq_eq⟩ _ ((⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩)
    · rw [eval_polyToMv1]; exact hp_ge p hp
    · rw [eval_polyToMv1, hq_eq q hq]
    · rw [map_neg, eval_polyToMv1, hq_eq q hq, neg_zero]

private lemma mvGenerators_finite (ps qs : List ℝ[X]) : (mvGenerators ps qs).Finite :=
  ((ps.finite_toSet.image polyToMv1).union (qs.finite_toSet.image polyToMv1)).union
    (qs.finite_toSet.image (fun q ↦ -polyToMv1 q))

private lemma eq_quarter_sq_sub (q : ℝ[X]) :
    q = C (1 / 4 : ℝ) * (q + 1) ^ 2 + C (1 / 4 : ℝ) * (q - 1) ^ 2 * (-1) := by
  have h14 : C (1 / 4 : ℝ) * C (4 : ℝ) = 1 := by rw [← C.map_mul]; norm_num
  have h4eq : C (4 : ℝ) * q = (q + 1) ^ 2 + (q - 1) ^ 2 * (-1) := by
    rw [map_ofNat]; ring
  calc
    q = (C (1 / 4 : ℝ) * C (4 : ℝ)) * q := by rw [h14, one_mul]
    _ = C (1 / 4 : ℝ) * (C (4 : ℝ) * q) := by ring
    _ = C (1 / 4 : ℝ) * ((q + 1) ^ 2 + (q - 1) ^ 2 * (-1)) := by rw [h4eq]
    _ = C (1 / 4 : ℝ) * (q + 1) ^ 2 + C (1 / 4 : ℝ) * (q - 1) ^ 2 * (-1) := by ring

private lemma exists_k_add_mem_uniPreorderingCone {ps qs : List ℝ[X]} {f g : ℝ[X]}
    {k₁ k₂ : ℕ} (hf : f ∈ uniPreorderingCone ps qs k₁) (hg : g ∈ uniPreorderingCone ps qs k₂) :
    f + g ∈ uniPreorderingCone ps qs (max k₁ k₂) :=
  add_mem_uniPreorderingCone (uniPreorderingCone_mono ps qs (le_max_left _ _) hf)
    (uniPreorderingCone_mono ps qs (le_max_right _ _) hg)

private lemma exists_k_sum_mem_uniPreorderingCone {ι : Type*} {ps qs : List ℝ[X]}
    (s : Finset ι) (f : ι → ℝ[X]) (hf : ∀ i ∈ s, ∃ K : ℕ, f i ∈ uniPreorderingCone ps qs K) :
    ∃ K : ℕ, (∑ i ∈ s, f i) ∈ uniPreorderingCone ps qs K := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert x S hx ih =>
    obtain ⟨K₁, hK₁⟩ := hf x (Finset.mem_insert_self x S)
    obtain ⟨K₂, hK₂⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact ⟨max K₁ K₂, by
      rw [Finset.sum_insert hx]
      exact exists_k_add_mem_uniPreorderingCone hK₁ hK₂⟩

/-- Multiplying any element of `uniPreorderingCone ps qs k` by a polynomial square lands in
`uniPreorderingCone ps qs (k + s.natDegree)`. -/
theorem mul_sq_mem_uniPreorderingCone {ps qs : List ℝ[X]} {k : ℕ} {f : ℝ[X]} (s : ℝ[X])
    (hf : f ∈ uniPreorderingCone ps qs k) :
    s ^ 2 * f ∈ uniPreorderingCone ps qs (k + s.natDegree) := by
  rcases hf with ⟨σ, ψ, hσ, hψ, rfl⟩
  refine ⟨fun α ↦ s ^ 2 * σ α, fun j ↦ s ^ 2 * ψ j, fun α ↦ ?_, fun j ↦ ?_, ?_⟩
  · refine ⟨(IsSquare.sq s).isSumSq.mul (hσ α).1, ?_⟩
    rw [mul_assoc]
    refine natDegree_mul_le.trans ?_
    have hs2 : (s ^ 2).natDegree ≤ 2 * s.natDegree := natDegree_pow_le.trans (by omega)
    have hσα := (hσ α).2
    omega
  · rw [mul_assoc]
    refine natDegree_mul_le.trans ?_
    have hs2 : (s ^ 2).natDegree ≤ 2 * s.natDegree := natDegree_pow_le.trans (by omega)
    have hψj := hψ j
    omega
  · rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Multiplying any element of `uniPreorderingCone ps qs k` by a sum of squares lands in
`uniPreorderingCone ps qs k'` for some `k'`. -/
theorem exists_mul_isSumSq_mem_uniPreorderingCone {ps qs : List ℝ[X]} {k : ℕ} {f s : ℝ[X]}
    (hs : IsSumSq s) (hf : f ∈ uniPreorderingCone ps qs k) :
    ∃ K : ℕ, s * f ∈ uniPreorderingCone ps qs K := by
  induction hs with
  | zero => exact ⟨0, by simp⟩
  | @sq_add a b _ ih =>
    rcases ih with ⟨k₂, hk₂⟩
    refine ⟨max (k + a.natDegree) k₂, ?_⟩
    rw [← sq, add_mul]
    exact exists_k_add_mem_uniPreorderingCone (mul_sq_mem_uniPreorderingCone a hf) hk₂

/-- Any generator `p ∈ ps` belongs to `uniPreorderingCone ps qs k` for sufficiently large `k`. -/
theorem exists_mem_uniPreorderingCone_of_mem_ps {ps qs : List ℝ[X]} {p : ℝ[X]} (hp : p ∈ ps) :
    ∃ k : ℕ, p ∈ uniPreorderingCone ps qs k := by
  classical
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  let α₀ : Fin ps.length → Bool := fun j ↦ decide (j = ⟨i, hi⟩)
  have hprod : listProdBool ps α₀ = ps[i] := by
    rw [listProdBool_def, Finset.prod_eq_single ⟨i, hi⟩]
    · simp [α₀]
    · intro b _ hb; simp [α₀, hb]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  refine ⟨ps[i].natDegree, fun α ↦ if α = α₀ then 1 else 0, fun _ ↦ 0, fun α ↦ ?_,
    fun _ ↦ by simp, ?_⟩
  · dsimp only
    split_ifs with h
    · subst h; rw [one_mul, hprod]; exact ⟨.one, by omega⟩
    · exact ⟨.zero, by simp⟩
  · simp [hprod]

/-- Any multiple `r * q` of `q ∈ qs` belongs to `uniPreorderingCone ps qs k` for sufficiently
large `k`. -/
theorem exists_mul_mem_uniPreorderingCone_of_mem_qs {ps qs : List ℝ[X]} (r : ℝ[X])
    {q : ℝ[X]} (hq : q ∈ qs) :
    ∃ k : ℕ, r * q ∈ uniPreorderingCone ps qs k := by
  classical
  obtain ⟨j₀, hj₀, rfl⟩ := List.getElem_of_mem hq
  refine ⟨(r * qs[j₀]).natDegree, fun _ ↦ 0, fun j ↦ if j = ⟨j₀, hj₀⟩ then r else 0,
    fun _ ↦ ⟨.zero, by simp⟩, fun j ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · subst h
      change (r * qs[j₀]).natDegree ≤ 2 * (r * qs[j₀]).natDegree
      omega
    · simp
  · simp

/-- Exact equivalence between membership in `⋃ k, uniPreorderingCone ps qs k` and membership of
`polyToMv1 f` in `Subsemiring.preorderingClosure (mvGenerators ps qs)`. -/
theorem mem_iUnion_uniPreorderingCone_iff_mem_preorderingClosure (ps qs : List ℝ[X])
    (f : ℝ[X]) :
    (∃ k : ℕ, f ∈ uniPreorderingCone ps qs k) ↔
      polyToMv1 f ∈ Subsemiring.preorderingClosure (mvGenerators ps qs) := by
  constructor
  · rintro ⟨k, σ, ψ, hσ, _, rfl⟩
    have hsumSq_map : ∀ {s : ℝ[X]}, IsSumSq s →
        polyToMv1 s ∈ Subsemiring.sumSq (MvPolynomial (Fin 1) ℝ) := by
      intro s hs
      rw [Subsemiring.mem_sumSq]
      induction hs with
      | zero => simp
      | sq_add a _ ih =>
        rw [map_add, map_mul]
        exact IsSumSq.sq_add (polyToMv1 a) ih
    have hpre_prod : ∀ α, polyToMv1 (listProdBool ps α) ∈
        Subsemiring.preorderingClosure (mvGenerators ps qs) := fun α ↦ by
      rw [listProdBool_def, map_prod]
      refine prod_mem fun i _ ↦ ?_
      cases α i
      · simp
      · exact Subsemiring.subset_preorderingClosure _
          (Or.inl (Or.inl ⟨ps[i], List.getElem_mem _, rfl⟩))
    have hpre_ψ : ∀ j : Fin qs.length,
        polyToMv1 (ψ j * qs[j]) ∈ Subsemiring.preorderingClosure (mvGenerators ps qs) := fun j ↦ by
      have hrewrite : ψ j * qs[j] =
          (C (1 / 4 : ℝ) * (ψ j + 1) ^ 2) * qs[j] +
            (C (1 / 4 : ℝ) * (ψ j - 1) ^ 2) * (-qs[j]) := by
        calc
          ψ j * qs[j] = (C (1 / 4 : ℝ) * (ψ j + 1) ^ 2 +
              C (1 / 4 : ℝ) * (ψ j - 1) ^ 2 * (-1)) * qs[j] := by
            rw [← eq_quarter_sq_sub (ψ j)]
          _ = (C (1 / 4 : ℝ) * (ψ j + 1) ^ 2) * qs[j] +
                (C (1 / 4 : ℝ) * (ψ j - 1) ^ 2) * (-qs[j]) := by ring
      have hss1 : IsSumSq (C (1 / 4 : ℝ) * (ψ j + 1) ^ 2) := by
        rw [show C (1 / 4 : ℝ) * (ψ j + 1) ^ 2 = (C (1 / 2 : ℝ) * (ψ j + 1)) ^ 2 by
          rw [mul_pow, ← C.map_pow]; norm_num]
        exact (IsSquare.sq _).isSumSq
      have hss2 : IsSumSq (C (1 / 4 : ℝ) * (ψ j - 1) ^ 2) := by
        rw [show C (1 / 4 : ℝ) * (ψ j - 1) ^ 2 = (C (1 / 2 : ℝ) * (ψ j - 1)) ^ 2 by
          rw [mul_pow, ← C.map_pow]; norm_num]
        exact (IsSquare.sq _).isSumSq
      have h1_mem : polyToMv1 (C (1 / 4 : ℝ)) * polyToMv1 ((ψ j + 1) ^ 2) ∈
          Subsemiring.preorderingClosure (mvGenerators ps qs) := by
        rw [← map_mul]
        exact Subsemiring.sumSq_le_preorderingClosure _ (hsumSq_map hss1)
      have h2_mem : polyToMv1 (C (1 / 4 : ℝ)) * polyToMv1 ((ψ j - 1) ^ 2) ∈
          Subsemiring.preorderingClosure (mvGenerators ps qs) := by
        rw [← map_mul]
        exact Subsemiring.sumSq_le_preorderingClosure _ (hsumSq_map hss2)
      rw [hrewrite]
      simp only [map_add, map_mul, map_neg]
      exact add_mem
        (mul_mem h1_mem
          (Subsemiring.subset_preorderingClosure _
            (Or.inl (Or.inr ⟨qs[j], List.getElem_mem _, rfl⟩))))
        (mul_mem h2_mem
          (Subsemiring.subset_preorderingClosure _ (Or.inr ⟨qs[j], List.getElem_mem _, rfl⟩)))
    rw [map_add, map_sum, map_sum]
    refine add_mem (sum_mem fun α _ ↦ ?_) (sum_mem fun j _ ↦ hpre_ψ j)
    rw [map_mul]
    exact mul_mem (Subsemiring.sumSq_le_preorderingClosure _ (hsumSq_map (hσ α).1)) (hpre_prod α)
  · intro hf
    have hprod_mul : ∀ α β : Fin ps.length → Bool,
        ∃ s : ℝ[X], listProdBool ps α * listProdBool ps β =
          s ^ 2 * listProdBool ps (fun i ↦ xor (α i) (β i)) := by
      intro α β
      refine ⟨∏ i : Fin ps.length, if α i && β i then ps[i] else 1, ?_⟩
      rw [listProdBool_def, listProdBool_def, listProdBool_def, ← Finset.prod_pow,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases α i <;> cases β i <;> simp [sq]
    have hmul_cone : ∀ {f₁ f₂ : ℝ[X]} {k₁ k₂ : ℕ},
        f₁ ∈ uniPreorderingCone ps qs k₁ → f₂ ∈ uniPreorderingCone ps qs k₂ →
        ∃ k : ℕ, f₁ * f₂ ∈ uniPreorderingCone ps qs k := by
      have hterm_ps : ∀ (f : ℝ[X]) (k : ℕ), f ∈ uniPreorderingCone ps qs k →
          ∀ (s : ℝ[X]) (α : Fin ps.length → Bool), IsSumSq s →
          ∃ K : ℕ, (s * listProdBool ps α) * f ∈ uniPreorderingCone ps qs K := by
        intro f k ⟨σ, ψ, hσ, _, heq_f⟩ s α hs
        have hstep1 : ∀ α' : Fin ps.length → Bool,
            ∃ K : ℕ, (s * listProdBool ps α) * (σ α' * listProdBool ps α') ∈
              uniPreorderingCone ps qs K := by
          intro α'
          obtain ⟨r, hr⟩ := hprod_mul α α'
          let γ : Fin ps.length → Bool := fun i ↦ xor (α i) (α' i)
          have heq : (s * listProdBool ps α) * (σ α' * listProdBool ps α') =
              (s * σ α' * r ^ 2) * listProdBool ps γ := by
            calc
              (s * listProdBool ps α) * (σ α' * listProdBool ps α')
                  = (s * σ α') * (listProdBool ps α * listProdBool ps α') := by ring
              _ = (s * σ α' * r ^ 2) * listProdBool ps γ := by rw [hr]; ring
          have hss : IsSumSq (s * σ α' * r ^ 2) :=
            (hs.mul (hσ α').1).mul (IsSquare.sq r).isSumSq
          classical
          refine ⟨((s * σ α' * r ^ 2) * listProdBool ps γ).natDegree,
            fun β ↦ if β = γ then s * σ α' * r ^ 2 else 0, fun _ ↦ 0,
            fun β ↦ ?_, fun _ ↦ by simp, ?_⟩
          · dsimp only
            split_ifs with h
            · subst h; exact ⟨hss, by omega⟩
            · exact ⟨.zero, by simp⟩
          · simp [heq]
        have hstep2 : ∀ j : Fin qs.length,
            ∃ K : ℕ, (s * listProdBool ps α) * (ψ j * qs[j]) ∈
              uniPreorderingCone ps qs K := fun j ↦ by
          rw [show (s * listProdBool ps α) * (ψ j * qs[j]) =
            ((s * listProdBool ps α) * ψ j) * qs[j] by ring]
          exact exists_mul_mem_uniPreorderingCone_of_mem_qs (ps := ps) _ (List.getElem_mem _)
        obtain ⟨K₁, hK₁⟩ := exists_k_sum_mem_uniPreorderingCone Finset.univ
          (fun α' ↦ (s * listProdBool ps α) * (σ α' * listProdBool ps α')) fun α' _ ↦ hstep1 α'
        obtain ⟨K₂, hK₂⟩ := exists_k_sum_mem_uniPreorderingCone Finset.univ
          (fun j ↦ (s * listProdBool ps α) * (ψ j * qs[j])) fun j _ ↦ hstep2 j
        refine ⟨max K₁ K₂, ?_⟩
        rw [heq_f, mul_add, Finset.mul_sum, Finset.mul_sum]
        exact exists_k_add_mem_uniPreorderingCone hK₁ hK₂
      intro f₁ f₂ k₁ k₂ ⟨σ₁, ψ₁, hσ₁, _, heq_f₁⟩ hf₂
      obtain ⟨K₁, hK₁⟩ := exists_k_sum_mem_uniPreorderingCone Finset.univ
        (fun α ↦ (σ₁ α * listProdBool ps α) * f₂) fun α _ ↦ hterm_ps f₂ k₂ hf₂ (σ₁ α) α (hσ₁ α).1
      obtain ⟨K₂, hK₂⟩ := exists_k_sum_mem_uniPreorderingCone Finset.univ
        (fun j ↦ (ψ₁ j * qs[j]) * f₂) fun j _ ↦ by
          rw [show (ψ₁ j * qs[j]) * f₂ = (ψ₁ j * f₂) * qs[j] by ring]
          exact exists_mul_mem_uniPreorderingCone_of_mem_qs (ps := ps) _ (List.getElem_mem _)
      refine ⟨max K₁ K₂, ?_⟩
      rw [heq_f₁, add_mul, Finset.sum_mul, Finset.sum_mul]
      exact exists_k_add_mem_uniPreorderingCone hK₁ hK₂
    let U : Subsemiring (MvPolynomial (Fin 1) ℝ) :=
      { carrier := {P | ∃ k : ℕ, mv1ToPoly P ∈ uniPreorderingCone ps qs k}
        zero_mem' := ⟨0, by simp⟩
        one_mem' := ⟨0, by simp⟩
        add_mem' := fun ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ ↦ by
          change ∃ k, mv1ToPoly (_ + _) ∈ uniPreorderingCone ps qs k
          rw [map_add]
          exact ⟨max k₁ k₂, exists_k_add_mem_uniPreorderingCone h₁ h₂⟩
        mul_mem' := fun ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ ↦ by
          change ∃ k, mv1ToPoly (_ * _) ∈ uniPreorderingCone ps qs k
          rw [map_mul]
          exact hmul_cone h₁ h₂ }
    have hle : Subsemiring.preorderingClosure (mvGenerators ps qs) ≤ U := by
      rw [Subsemiring.preorderingClosure_le_iff]
      refine ⟨fun S hS ↦ ?_, fun g hg ↦ ?_⟩
      · rw [Subsemiring.mem_sumSq] at hS
        have hss : IsSumSq (mv1ToPoly S) := by
          induction hS with
          | zero => simp
          | sq_add a _ ih => rw [map_add, map_mul]; exact IsSumSq.sq_add (mv1ToPoly a) ih
        exact ⟨(mv1ToPoly S).natDegree, fun α ↦ if α = (fun _ ↦ false) then mv1ToPoly S else 0,
          fun _ ↦ 0, fun α ↦ by
            dsimp only
            split_ifs with h
            · subst h; simp only [listProdBool_false, mul_one]; exact ⟨hss, by omega⟩
            · exact ⟨.zero, by simp⟩,
          fun _ ↦ by simp, by simp [listProdBool_false]⟩
      · rcases hg with (⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
        · change ∃ k, (mv1ToPoly.comp polyToMv1) p ∈ uniPreorderingCone ps qs k
          rw [AlgHom.congr_fun mv1ToPoly_comp_polyToMv1 p]
          exact exists_mem_uniPreorderingCone_of_mem_ps hp
        · change ∃ k, (mv1ToPoly.comp polyToMv1) q ∈ uniPreorderingCone ps qs k
          rw [AlgHom.congr_fun mv1ToPoly_comp_polyToMv1 q, ← one_mul q]
          exact exists_mul_mem_uniPreorderingCone_of_mem_qs 1 hq
        · change ∃ k, mv1ToPoly (-polyToMv1 q) ∈ uniPreorderingCone ps qs k
          have hq_eq : mv1ToPoly (-polyToMv1 q) = -q := by
            rw [map_neg]
            exact congrArg Neg.neg (AlgHom.congr_fun mv1ToPoly_comp_polyToMv1 q)
          rw [hq_eq, show -q = (-1) * q by ring]
          exact exists_mul_mem_uniPreorderingCone_of_mem_qs (-1) hq
    have hfU := hle hf
    change ∃ k, (mv1ToPoly.comp polyToMv1) f ∈ uniPreorderingCone ps qs k at hfU
    rwa [AlgHom.congr_fun mv1ToPoly_comp_polyToMv1 f] at hfU

end PreorderingBridge

section StengleAndSchmudgen

/-- When `uniClosedSet ps qs = ∅`, `-1` lies in `uniPreorderingCone ps qs K` for all sufficiently
large `K`. -/
theorem neg_one_mem_uniPreorderingCone_of_empty {ps qs : List ℝ[X]}
    (hemp : uniClosedSet ps qs = ∅) :
    ∃ K : ℕ, ∀ k ≥ K, (-1 : ℝ[X]) ∈ uniPreorderingCone ps qs k := by
  have hmv_emp : MvPolynomial.basicClosedSet (mvGenerators ps qs) = ∅ := by
    rw [basicClosedSet_mvGenerators, hemp]
    ext x; simp
  have hneg1 := (MvPolynomial.basicClosedSet_eq_empty_iff_neg_one_mem_preorderingClosure
    (mvGenerators_finite ps qs)).mp hmv_emp
  rw [← map_one polyToMv1, ← map_neg,
    ← mem_iUnion_uniPreorderingCone_iff_mem_preorderingClosure] at hneg1
  rcases hneg1 with ⟨K, hK⟩
  exact ⟨K, fun k hk ↦ uniPreorderingCone_mono ps qs hk hK⟩

/-- When `uniClosedSet ps qs = ∅`, there exists a threshold `K` depending only on `(g, ps, qs)`
such that `g - C lam ∈ uniPreorderingCone ps qs k` for every `k ≥ K` and every `lam : ℝ`. -/
theorem sub_C_mem_uniPreorderingCone_of_empty (g : ℝ[X]) {ps qs : List ℝ[X]}
    (hemp : uniClosedSet ps qs = ∅) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ lam : ℝ, g - C lam ∈ uniPreorderingCone ps qs k := by
  obtain ⟨K₀, hK₀⟩ := neg_one_mem_uniPreorderingCone_of_empty hemp
  have hpos_mem : ∀ (q : ℝ[X]),
      q ∈ uniPreorderingCone ps qs (max K₀ 0 + q.natDegree + 1) := by
    intro q
    have hs1 : (C (1 / 2 : ℝ) * (q + 1)) ^ 2 = C (1 / 4 : ℝ) * (q + 1) ^ 2 := by
      rw [mul_pow, ← C.map_pow]; norm_num
    have hs2 : (C (1 / 2 : ℝ) * (q - 1)) ^ 2 = C (1 / 4 : ℝ) * (q - 1) ^ 2 := by
      rw [mul_pow, ← C.map_pow]; norm_num
    have h1 := mul_sq_mem_uniPreorderingCone (C (1 / 2 : ℝ) * (q + 1))
      (one_mem_uniPreorderingCone ps qs 0)
    have h2 := mul_sq_mem_uniPreorderingCone (C (1 / 2 : ℝ) * (q - 1)) (hK₀ K₀ le_rfl)
    rw [mul_one, hs1] at h1
    rw [hs2] at h2
    have hdeg1 : (C (1 / 2 : ℝ) * (q + 1)).natDegree ≤ q.natDegree :=
      (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (by simp))
    have hdeg2 : (C (1 / 2 : ℝ) * (q - 1)).natDegree ≤ q.natDegree :=
      (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp))
    have hmono1 : 0 + (C (1 / 2 : ℝ) * (q + 1)).natDegree ≤ max K₀ 0 + q.natDegree + 1 := by omega
    have hmono2 : K₀ + (C (1 / 2 : ℝ) * (q - 1)).natDegree ≤ max K₀ 0 + q.natDegree + 1 := by omega
    have hsum : C (1 / 4 : ℝ) * (q + 1) ^ 2 + C (1 / 4 : ℝ) * (q - 1) ^ 2 * (-1) ∈
        uniPreorderingCone ps qs (max K₀ 0 + q.natDegree + 1) :=
      add_mem_uniPreorderingCone
        (uniPreorderingCone_mono ps qs hmono1 h1)
        (uniPreorderingCone_mono ps qs hmono2 h2)
    rwa [← eq_quarter_sq_sub q] at hsum
  refine ⟨max K₀ 0 + g.natDegree + 1, fun k hk lam ↦ ?_⟩
  have hdeg : (g - C lam).natDegree ≤ g.natDegree :=
    (natDegree_sub_le _ _).trans (by simp)
  exact uniPreorderingCone_mono ps qs (by omega) (hpos_mem (g - C lam))

/-- When `uniClosedSet ps qs = ∅`, `uniPreorderingSup g ps qs k = ⊤` for all sufficiently
large `k`. -/
theorem uniPreorderingSup_eq_top_of_empty (g : ℝ[X]) {ps qs : List ℝ[X]}
    (hemp : uniClosedSet ps qs = ∅) :
    ∃ K : ℕ, ∀ k ≥ K, uniPreorderingSup g ps qs k = ⊤ := by
  obtain ⟨K, hK⟩ := sub_C_mem_uniPreorderingCone_of_empty g hemp
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [uniPreorderingSup_def, sSup_eq_top]
  intro b hb
  by_cases hb_bot : b = ⊥
  · subst hb_bot
    exact ⟨(0 : ℝ), ⟨0, rfl, hK k hk 0⟩, by simp⟩
  · have hb_eq : b = (b.toReal : EReal) := (EReal.coe_toReal hb.ne hb_bot).symm
    refine ⟨((b.toReal + 1 : ℝ) : EReal), ⟨b.toReal + 1, rfl, hK k hk (b.toReal + 1)⟩, ?_⟩
    rw [hb_eq, EReal.coe_lt_coe_iff]
    exact lt_add_one b.toReal

/-- **Univariate Schmüdgen Positivstellensatz**: if `uniClosedSet ps qs` is compact and `h` is
strictly positive on `uniClosedSet ps qs`, then `h ∈ uniPreorderingCone ps qs k` for all
sufficiently large `k`. -/
theorem mem_uniPreorderingCone_of_isCompact_of_forall_pos {ps qs : List ℝ[X]}
    (hcomp : IsCompact (uniClosedSet ps qs)) {h : ℝ[X]}
    (hpos : ∀ t ∈ uniClosedSet ps qs, 0 < h.eval t) :
    ∃ K : ℕ, ∀ k ≥ K, h ∈ uniPreorderingCone ps qs k := by
  have hmv_comp : IsCompact (MvPolynomial.basicClosedSet (mvGenerators ps qs)) := by
    rw [basicClosedSet_mvGenerators]
    let e : (Fin 1 → ℝ) ≃ₜ ℝ :=
      { toFun := fun x ↦ x 0
        invFun := fun t _ ↦ t
        left_inv := fun x ↦ funext fun i ↦ by fin_cases i; rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_apply 0
        continuous_invFun := continuous_pi fun _ ↦ continuous_id }
    have heq : {x : Fin 1 → ℝ | x 0 ∈ uniClosedSet ps qs} = e ⁻¹' uniClosedSet ps qs := rfl
    rw [heq]
    exact e.isCompact_preimage.mpr hcomp
  have hmv_pos : ∀ x ∈ MvPolynomial.basicClosedSet (mvGenerators ps qs),
      0 < MvPolynomial.eval x (polyToMv1 h) := by
    intro x hx
    rw [basicClosedSet_mvGenerators] at hx
    rw [eval_polyToMv1]
    exact hpos (x 0) hx
  have hpre := MvPolynomial.mem_preorderingClosure_of_isCompact_of_forall_eval_pos
    (mvGenerators_finite ps qs) hmv_comp hmv_pos
  rw [← mem_iUnion_uniPreorderingCone_iff_mem_preorderingClosure] at hpre
  rcases hpre with ⟨K, hK⟩
  exact ⟨K, fun k hk ↦ uniPreorderingCone_mono ps qs hk hK⟩

end StengleAndSchmudgen

section FinitePointCertificate

private lemma sum_mul_qs_mem_uniPreorderingCone {ps qs : List ℝ[X]} (q₀ : ℝ[X])
    (hq₀ : q₀ ∈ Ideal.span {q : ℝ[X] | q ∈ qs}) (r : ℝ[X]) :
    ∃ K : ℕ, r * q₀ ∈ uniPreorderingCone ps qs K := by
  let I : Ideal ℝ[X] :=
    { carrier := {f : ℝ[X] | ∃ ψ : Fin qs.length → ℝ[X], f = ∑ j, ψ j * qs[j]}
      zero_mem' := ⟨fun _ ↦ 0, by simp⟩
      add_mem' := fun ⟨ψ₁, h₁⟩ ⟨ψ₂, h₂⟩ ↦ ⟨fun j ↦ ψ₁ j + ψ₂ j, by
        rw [h₁, h₂, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring⟩
      smul_mem' := fun a _ ⟨ψ, h⟩ ↦ ⟨fun j ↦ a * ψ j, by
        rw [smul_eq_mul, h, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring⟩ }
  have hspan : Ideal.span {q : ℝ[X] | q ∈ qs} ≤ I := by
    rw [Ideal.span_le]
    intro q hq
    obtain ⟨j₀, hj₀, rfl⟩ := List.getElem_of_mem hq
    classical
    exact ⟨fun j ↦ if j = ⟨j₀, hj₀⟩ then 1 else 0, by simp⟩
  obtain ⟨ψ, hψ⟩ := hspan (Ideal.mul_mem_left _ r hq₀)
  refine ⟨Finset.univ.sup (fun j : Fin qs.length ↦ (ψ j * qs[j]).natDegree),
    fun _ ↦ 0, ψ, fun _ ↦ ⟨.zero, by simp⟩, fun j ↦ ?_, by simp [hψ]⟩
  exact (Finset.le_sup (f := fun j : Fin qs.length ↦ (ψ j * qs[j]).natDegree)
    (Finset.mem_univ j)).trans (by omega)

private lemma exists_lagrange_uniPreorderingCone {ps qs : List ℝ[X]}
    (V : Finset ℝ) (h : ℝ[X]) (hnn : ∀ t ∈ uniClosedSet ps qs, 0 ≤ h.eval t) :
    ∃ (K : ℕ) (Q : ℝ[X]), Q ∈ uniPreorderingCone ps qs K ∧ ∀ a ∈ V, Q.eval a = h.eval a := by
  classical
  have he : ∀ a ∈ V, ∃ e : ℝ[X], IsSquare e ∧ e.eval a = 1 ∧ ∀ b ∈ V, b ≠ a → e.eval b = 0 := by
    intro a _
    let u : ℝ[X] := ∏ b ∈ V.erase a, C (a - b)⁻¹ * (X - C b)
    refine ⟨u ^ 2, ⟨u, sq u⟩, ?_, fun b hb hba ↦ ?_⟩
    · simp only [u, eval_pow, eval_prod, eval_mul, eval_C, eval_sub, eval_X]
      rw [Finset.prod_eq_one (fun b hb ↦ ?_), one_pow]
      have hne : a - b ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm
      exact inv_mul_cancel₀ hne
    · simp only [u, eval_pow, eval_prod, eval_mul, eval_C, eval_sub, eval_X]
      have hb_mem : b ∈ V.erase a := Finset.mem_erase.mpr ⟨hba, hb⟩
      rw [Finset.prod_eq_zero hb_mem (by simp), zero_pow two_ne_zero]
  have hterm : ∀ a ∈ V, ∃ (k : ℕ) (Q : ℝ[X]), Q ∈ uniPreorderingCone ps qs k ∧
      Q.eval a = h.eval a ∧ ∀ b ∈ V, b ≠ a → Q.eval b = 0 := by
    intro a ha
    obtain ⟨e, ⟨u, rfl⟩, hea, heb⟩ := he a ha
    by_cases hha : 0 ≤ h.eval a
    · let s := C (Real.sqrt (h.eval a)) * u
      have hs : s ^ 2 = C (h.eval a) * (u * u) := by
        dsimp [s]; rw [mul_pow, ← C.map_pow, Real.sq_sqrt hha]; ring
      refine ⟨(s ^ 2).natDegree, s ^ 2, ?_, ?_, ?_⟩
      · refine mem_uniPreorderingCone_iff.mpr
          ⟨fun α ↦ if α = (fun _ ↦ false) then s ^ 2 else 0, fun _ ↦ 0, fun α ↦ ?_,
            fun _ ↦ by simp, by simp [listProdBool_false]⟩
        dsimp only
        split_ifs with hα
        · subst hα
          simp only [listProdBool_false, mul_one]
          exact ⟨(IsSquare.sq s).isSumSq, by omega⟩
        · exact ⟨.zero, by simp⟩
      · have hu2 : (u * u).eval a = 1 := hea
        rw [hs, eval_mul, eval_C, hu2, mul_one]
      · intro b hb hba
        have hu2 : (u * u).eval b = 0 := heb b hb hba
        rw [hs, eval_mul, eval_C, hu2, mul_zero]
    · have haS : a ∉ uniClosedSet ps qs := fun haS ↦ hha (hnn a haS)
      simp only [mem_uniClosedSet_iff, not_and_or, not_forall, not_le] at haS
      push Not at hha
      rcases haS with ⟨p, hp, hpa⟩ | ⟨q, hq, hqa⟩
      · have hc : 0 < h.eval a / p.eval a := div_pos_of_neg_of_neg hha hpa
        let s := C (Real.sqrt (h.eval a / p.eval a)) * u
        have hs : s ^ 2 = C (h.eval a / p.eval a) * (u * u) := by
          dsimp [s]; rw [mul_pow, ← C.map_pow, Real.sq_sqrt hc.le]; ring
        obtain ⟨k₁, hk₁⟩ := exists_mem_uniPreorderingCone_of_mem_ps (qs := qs) hp
        refine ⟨k₁ + s.natDegree, s ^ 2 * p, mul_sq_mem_uniPreorderingCone s hk₁, ?_, ?_⟩
        · have hu2 : (u * u).eval a = 1 := hea
          rw [eval_mul, hs, eval_mul, eval_C, hu2, mul_one, div_mul_cancel₀ _ hpa.ne]
        · intro b hb hba
          have hu2 : (u * u).eval b = 0 := heb b hb hba
          rw [eval_mul, hs, eval_mul, eval_C, hu2, mul_zero, zero_mul]
      · obtain ⟨k₁, hk₁⟩ := exists_mul_mem_uniPreorderingCone_of_mem_qs (ps := ps)
          (C (h.eval a / q.eval a) * (u * u)) hq
        refine ⟨k₁, (C (h.eval a / q.eval a) * (u * u)) * q, hk₁, ?_, fun b hb hba ↦ ?_⟩
        · rw [eval_mul, eval_mul, eval_C, hea, mul_one, div_mul_cancel₀ _ hqa]
        · rw [eval_mul, eval_mul, heb b hb hba, mul_zero, zero_mul]
  have hsum : ∀ (S : Finset ℝ), S ⊆ V →
      ∃ (K : ℕ) (Q : ℝ[X]), Q ∈ uniPreorderingCone ps qs K ∧
        (∀ a ∈ S, Q.eval a = h.eval a) ∧ (∀ b ∈ V, b ∉ S → Q.eval b = 0) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      exact ⟨0, 0, zero_mem_uniPreorderingCone ps qs 0,
        (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)),
        (fun _ _ _ ↦ by simp)⟩
    | @insert a S ha ih =>
      intro hS
      obtain ⟨K₁, Q₁, hQ₁, hQ₁_eq, hQ₁_zero⟩ := ih (Finset.insert_subset_iff.mp hS).2
      obtain ⟨K₂, Q₂, hQ₂, hQ₂_eq, hQ₂_zero⟩ := hterm a (hS (Finset.mem_insert_self a S))
      refine ⟨max K₁ K₂, Q₁ + Q₂, exists_k_add_mem_uniPreorderingCone hQ₁ hQ₂, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · rw [eval_add, hQ₁_zero x (hS (Finset.mem_insert_self x S)) ha, zero_add, hQ₂_eq]
        · have hxa : x ≠ a := fun hxa ↦ ha (hxa ▸ hxS)
          rw [eval_add, hQ₁_eq x hxS, hQ₂_zero x (hS (Finset.mem_insert_of_mem hxS)) hxa, add_zero]
      · intro b hb hbS
        have hba : b ≠ a := fun hba ↦ hbS (hba ▸ Finset.mem_insert_self a S)
        have hbS' : b ∉ S := fun hb' ↦ hbS (Finset.mem_insert_of_mem hb')
        rw [eval_add, hQ₁_zero b hb hbS', hQ₂_zero b hb hba, add_zero]
  obtain ⟨K, Q, hQ, hQ_eq, _⟩ := hsum V Finset.Subset.rfl
  exact ⟨K, Q, hQ, hQ_eq⟩

private lemma exists_isSumSq_add_mul_of_no_real_roots (q_pos h : ℝ[X])
    (hq_no : ∀ t : ℝ, q_pos.eval t ≠ 0) :
    ∃ (σ ψ : ℝ[X]), IsSumSq σ ∧ h = σ + ψ * q_pos := by
  have hemp : uniClosedSet ([] : List ℝ[X]) [q_pos] = ∅ := by
    ext t
    simp only [mem_uniClosedSet_iff, List.not_mem_nil, IsEmpty.forall_iff, forall_const,
      List.mem_singleton, forall_eq, true_and, Set.mem_empty_iff_false, iff_false]
    exact hq_no t
  obtain ⟨K, hK⟩ := sub_C_mem_uniPreorderingCone_of_empty h hemp
  obtain ⟨σ, ψ, hσ, _, heq⟩ := hK K le_rfl 0
  simp only [C_0, sub_zero] at heq
  have huniv : (Finset.univ : Finset (Fin ([] : List ℝ[X]).length → Bool)) =
      {fun i ↦ Fin.elim0 i} :=
    Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_univ _, fun α _ ↦ funext fun i ↦ Fin.elim0 i⟩
  have hσ_eq : (∑ α : Fin ([] : List ℝ[X]).length → Bool, σ α * listProdBool [] α) =
      σ (fun i ↦ Fin.elim0 i) := by
    rw [huniv, Finset.sum_singleton]
    simp [listProdBool_def]
  have hψ_eq : (∑ j : Fin ([q_pos] : List ℝ[X]).length, ψ j * ([q_pos] : List ℝ[X])[j]) =
      ψ 0 * q_pos := by
    simp
  rw [hσ_eq, hψ_eq] at heq
  exact ⟨σ (fun i ↦ Fin.elim0 i), ψ 0, (hσ _).1, heq⟩

/-- **Univariate Finite-Point Nichtnegativstellensatz**: if `S = uniClosedSet ps qs` is either
empty or has a nonzero equality polynomial `q₀ ∈ qs` with only simple real roots
(`∀ r : ℝ, q₀.rootMultiplicity r ≤ 1`), and `h` is nonnegative on `S`, then
`h ∈ uniPreorderingCone ps qs k` for all sufficiently large `k`. -/
theorem exists_mem_uniPreorderingCone_of_finite {ps qs : List ℝ[X]} {h : ℝ[X]}
    (hnn : ∀ t ∈ uniClosedSet ps qs, 0 ≤ h.eval t)
    (hqs : uniClosedSet ps qs = ∅ ∨
      ∃ q₀ ∈ qs, q₀ ≠ 0 ∧ ∀ r : ℝ, q₀.rootMultiplicity r ≤ 1) :
    ∃ K : ℕ, ∀ k ≥ K, h ∈ uniPreorderingCone ps qs k := by
  classical
  rcases hqs with hemp | ⟨q₀, hq₀_mem, hq₀_ne, hq₀_simp⟩
  · obtain ⟨K, hK⟩ := sub_C_mem_uniPreorderingCone_of_empty h hemp
    exact ⟨K, fun k hk ↦ by simpa using hK k hk 0⟩
  let V : Finset ℝ := q₀.roots.toFinset
  have hV_eval : ∀ a ∈ V, q₀.eval a = 0 := fun a ha ↦
    (Polynomial.mem_roots hq₀_ne).mp (Multiset.mem_toFinset.mp ha)
  let q_real : ℝ[X] := ∏ a ∈ V, (X - C a)
  have hq_real_dvd : q_real ∣ q₀ := by
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦ ?_) (fun a ha ↦ ?_)
    · exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit
    · exact Polynomial.dvd_iff_isRoot.mpr (hV_eval a ha)
  obtain ⟨q_pos, hq₀_eq⟩ := hq_real_dvd
  have hq_pos_no : ∀ t : ℝ, q_pos.eval t ≠ 0 := by
    intro t ht
    have ht0 : q₀.eval t = 0 := by rw [hq₀_eq, eval_mul, ht, mul_zero]
    have htV : t ∈ V := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq₀_ne).mpr ht0)
    have hsq_dvd : (X - C t) ^ 2 ∣ q₀ := by
      rw [hq₀_eq, sq]
      exact mul_dvd_mul (Finset.dvd_prod_of_mem _ htV) (Polynomial.dvd_iff_isRoot.mpr ht)
    have hmult : 2 ≤ q₀.rootMultiplicity t :=
      (Polynomial.le_rootMultiplicity_iff hq₀_ne).mpr hsq_dvd
    have := hq₀_simp t
    omega
  have hcop : IsCoprime q_real q_pos := by
    refine IsCoprime.prod_left fun a _ ↦ ?_
    exact (EuclideanDomain.dvd_or_coprime (X - C a) q_pos
      (Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_sub_C a))).resolve_left
      fun hdvd ↦ hq_pos_no a (Polynomial.dvd_iff_isRoot.mp hdvd)
  obtain ⟨u, v, huv⟩ := hcop
  let M : ℝ[X] := (v * q_pos) ^ 2
  let N : ℝ[X] := (u * q_real) ^ 2
  obtain ⟨K₁, Q_real, hQ_real, hQ_eq⟩ := exists_lagrange_uniPreorderingCone V h hnn
  obtain ⟨σ_h, ψ_pos, hσ_h, hσ_eq⟩ := exists_isSumSq_add_mul_of_no_real_roots q_pos h hq_pos_no
  have hQ_real_M : ∃ K : ℕ, Q_real * M ∈ uniPreorderingCone ps qs K := by
    rw [mul_comm]
    exact ⟨K₁ + (v * q_pos).natDegree, mul_sq_mem_uniPreorderingCone (v * q_pos) hQ_real⟩
  have hσ_N : ∃ K : ℕ, σ_h * N ∈ uniPreorderingCone ps qs K := by
    have hN_sq : IsSumSq (σ_h * N) := hσ_h.mul (IsSquare.sq (u * q_real)).isSumSq
    refine ⟨(σ_h * N).natDegree, fun α ↦ if α = (fun _ ↦ false) then σ_h * N else 0,
      fun _ ↦ 0, fun α ↦ ?_, fun _ ↦ by simp, ?_⟩
    · dsimp only
      split_ifs with hα
      · subst hα
        simp only [listProdBool_false, mul_one]
        exact ⟨hN_sq, by omega⟩
      · exact ⟨.zero, by simp⟩
    · simp [listProdBool_false]
  have hdvd_real : q_real ∣ h - Q_real := by
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit) fun a ha ↦ ?_
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, eval_sub, hQ_eq a ha, sub_self]
  obtain ⟨w₁, hw₁⟩ := hdvd_real
  have hw₂ : h - σ_h = ψ_pos * q_pos := sub_eq_of_eq_add' hσ_eq
  have hdiff_dvd : q₀ ∣ h - (Q_real * M + σ_h * N) := by
    have h1MN : 1 - M - N = 2 * u * v * q₀ := by
      calc
        1 - M - N = (u * q_real + v * q_pos) ^ 2 - (v * q_pos) ^ 2 - (u * q_real) ^ 2 := by
          rw [huv, one_pow]
        _ = 2 * u * v * (q_real * q_pos) := by ring
        _ = 2 * u * v * q₀ := by rw [← hq₀_eq]
    have hident : h - (Q_real * M + σ_h * N) =
        q₀ * (w₁ * v ^ 2 * q_pos + ψ_pos * u ^ 2 * q_real + h * (2 * u * v)) := by
      have hm1 : (h - Q_real) * M = (w₁ * v ^ 2 * q_pos) * q₀ := by
        rw [hw₁]; dsimp [M]; rw [hq₀_eq]; ring
      have hm2 : (h - σ_h) * N = (ψ_pos * u ^ 2 * q_real) * q₀ := by
        rw [hw₂]; dsimp [N]; rw [hq₀_eq]; ring
      have hm3 : h * (1 - M - N) = (h * (2 * u * v)) * q₀ := by rw [h1MN]; ring
      linear_combination hm1 + hm2 + hm3
    exact ⟨_, hident⟩
  obtain ⟨r, hr⟩ := hdiff_dvd
  have hQ₀_mem : q₀ ∈ Ideal.span {q : ℝ[X] | q ∈ qs} := Ideal.subset_span hq₀_mem
  obtain ⟨K₃, hrq⟩ := sum_mul_qs_mem_uniPreorderingCone (ps := ps) (qs := qs) q₀ hQ₀_mem r
  rcases hQ_real_M with ⟨K_m, hK_m⟩
  rcases hσ_N with ⟨K_n, hK_n⟩
  have hsum : (Q_real * M + σ_h * N) + q₀ * r ∈
      uniPreorderingCone ps qs (max (max K_m K_n) K₃) := by
    rw [mul_comm q₀ r]
    exact exists_k_add_mem_uniPreorderingCone
      (exists_k_add_mem_uniPreorderingCone hK_m hK_n) hrq
  have heq : h = (Q_real * M + σ_h * N) + q₀ * r := by linear_combination hr
  rw [← heq] at hsum
  exact ⟨max (max K_m K_n) K₃, fun k hk ↦ uniPreorderingCone_mono ps qs hk hsum⟩

end FinitePointCertificate

section SharpnessWitness

/-- Sharpness witness for multiple roots in equality constraints: for `ps = [X + 1]`,
`qs = [X ^ 2]`, and `h = X`, `uniClosedSet ps qs = {0}` is a singleton (compact, finite,
nonempty), `h ≥ 0` on `{0}`, and `ps` has only simple roots, yet `X ∉ uniPreorderingCone ps qs k`
for every `k : ℕ`. -/
theorem not_mem_uniPreorderingCone_sq_eq (k : ℕ) :
    (X : ℝ[X]) ∉ uniPreorderingCone [X + 1] [X ^ 2] k := by
  intro hmem
  rcases hmem with ⟨σ, ψ, hσ, _, heq⟩
  have heval0 := congrArg (fun p : ℝ[X] ↦ evalRingHom 0 p) heq
  rw [map_add, map_sum, map_sum] at heval0
  simp only [coe_evalRingHom, eval_X] at heval0
  have hψ0 : (∑ j : Fin ([X ^ 2] : List ℝ[X]).length,
      (ψ j * ([X ^ 2] : List ℝ[X])[j]).eval 0) = 0 := by
    simp
  rw [hψ0, add_zero] at heval0
  have hterm_nonneg : ∀ α : Fin ([X + 1] : List ℝ[X]).length → Bool,
      0 ≤ (σ α * listProdBool [X + 1] α).eval 0 := by
    intro α
    rw [eval_mul, eval_listProdBool]
    have hprod : 0 ≤ ∏ i : Fin ([X + 1] : List ℝ[X]).length,
        if α i then (([X + 1] : List ℝ[X])[i]).eval 0 else 1 := by
      refine Finset.prod_nonneg fun i _ ↦ ?_
      fin_cases i
      cases α 0 <;> norm_num
    exact mul_nonneg (eval_nonneg_of_isSumSq (hσ α).1 0) hprod
  have hα_zero : ∀ α : Fin ([X + 1] : List ℝ[X]).length → Bool, (σ α).eval 0 = 0 := by
    intro α
    have hterm0 : (σ α * listProdBool [X + 1] α).eval 0 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun β _ ↦ hterm_nonneg β).mp heval0.symm α
        (Finset.mem_univ α)
    rw [eval_mul, eval_listProdBool] at hterm0
    have hprod_pos : 0 < ∏ i : Fin ([X + 1] : List ℝ[X]).length,
        if α i then (([X + 1] : List ℝ[X])[i]).eval 0 else 1 := by
      refine Finset.prod_pos fun i _ ↦ ?_
      fin_cases i
      cases α 0 <;> norm_num
    exact (mul_eq_zero.mp hterm0).resolve_right hprod_pos.ne'
  have hX2_dvd_ss : ∀ {s : ℝ[X]}, IsSumSq s → s.eval 0 = 0 → X ^ 2 ∣ s := by
    intro s hs hs0
    induction hs with
    | zero => simp
    | @sq_add a b hb ih =>
      have ha0 : a.eval 0 ^ 2 + b.eval 0 = 0 := by simpa [eval_add, eval_mul, sq] using hs0
      have hb0_ge : 0 ≤ b.eval 0 := eval_nonneg_of_isSumSq hb 0
      have ha_zero : a.eval 0 = 0 := by nlinarith [sq_nonneg (a.eval 0)]
      have hb_zero : b.eval 0 = 0 := by nlinarith [sq_nonneg (a.eval 0)]
      have ha_dvd : X ∣ a := by simpa using Polynomial.dvd_iff_isRoot.mpr ha_zero
      have ha2_dvd : X ^ 2 ∣ a * a := by
        rw [← sq]; exact pow_dvd_pow_of_dvd ha_dvd 2
      exact dvd_add ha2_dvd (ih hb_zero)
  have hdvd_X : (X : ℝ[X]) ^ 2 ∣ X := by
    nth_rw 2 [heq]
    refine dvd_add (Finset.dvd_sum fun α _ ↦ dvd_mul_of_dvd_left
      (hX2_dvd_ss (hσ α).1 (hα_zero α)) _) (Finset.dvd_sum fun j _ ↦ ?_)
    fin_cases j
    exact dvd_mul_left _ _
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd_X X_ne_zero
  simp at hdeg

end SharpnessWitness

end Optimization.SumOfSquares
